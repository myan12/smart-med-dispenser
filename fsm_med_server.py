"""
Smart Medication Dispenser - server built around a finite state machine.

The whole device is ONE state machine with eight states (same numbering as
the report's FSM figure and table):

    1 STARTUP      self-test, load saved schedule, pair bracelet
    2 CONFIGURE    add / delete medicines on the touchscreen
    3 LOAD_PILLS   pour pills into the bin, close the lid, confirm
    4 IDLE         wait for the next dose time
    5 ALERTING     screen + LEDs + chime + bracelet; nothing is dispensed yet
    6 DISPENSING   the motor of each bin with a due medicine turns (only after the dispense
                   button is pressed) until an IR sensor sees a pill; if no pill after MAX_DISPENSE_TRIES turns -> 8
    7 TAKEN        log + confirmation feedback
    8 MISSED       log + missed feedback (pills stay in the bin, or none came out)

How "one state at a time" is guaranteed:
  * The current state is a single variable, machine.state.
  * Nothing changes it except Machine._handle(), and _handle() only ever runs
    on one thread (the dispatcher). Buttons, the web page, the motor thread
    and the clock never touch the state; they only post events to a queue.
  * Every allowed move is a row in TRANSITIONS: (state, event, guard, next
    state, action). An event with no row for the current state is ignored.
  * If two rows for the same state and event both pass their guards, that is
    a non-deterministic machine; it is logged as an error and nothing happens.

Run:   python3 fsm_med_server.py              (server + opens the page full-screen on the touchscreen)
       python3 fsm_med_server.py --demo       (short timeouts for demos, see DEMO_* below)
       python3 fsm_med_server.py --no-kiosk   (server only, don't open the screen)
       python3 fsm_med_server.py --dispense   (dispenser cycle test, both motors; --cycles N to set the count)
       python3 fsm_med_server.py --dispense 2 (cycle test on bin 2's motor only)
       python3 fsm_med_server.py --calibrate  (count wheel turns to set MOTOR_TURN_SECONDS; --calibrate 2 for bin 2)
       python3 fsm_med_server.py --sensor     (turn each bin once; report which IR sensor saw the pill)
       python3 fsm_med_server.py --sensor 2   (same, bin 2 only)
       python3 fsm_med_server.py --sensor watch  (no motor: drop pills by hand, print every beam break)
       python3 fsm_med_server.py --stop       (stop the motor, then exit)
       python3 fsm_med_server.py --buzz       (connect to the bracelet, play each pattern, then exit)
       python3 fsm_med_server.py --alert-test (LED strip + speaker: alert, taken, missed, then exit)
       python3 fsm_med_server.py --color-test (show candidate LED colours one by one, Enter for next)
"""

import asyncio
import html
import json
import math
import os
import queue
import re
import shutil
import struct
import subprocess
import sys
import threading
import time
import traceback
import uuid
import wave
import csv
from collections import namedtuple
from datetime import datetime, timedelta
from enum import Enum
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, quote, urlparse

# ---------------------------------------------------------------- pins
# GPIO numbers as printed on the speaker bonnet.
#   18, 19, 21      used by the speaker bonnet (I2S audio) - do not use
#   MOSI (GPIO 10)  LED strip data (SPI). Keep MISO / CLK / CE0 / CE1 free.
#   17              bin 1 dispense motor signal (continuous-rotation servo, driven by lgpio)
#   5               bin 2 dispense motor signal (continuous-rotation servo, driven by lgpio)
#   22, 6           IR break-beam sensor outputs (beam broken = pill falling)
#   24              dispense button (other leg to GND)
#   5V / GND        LED strip power (kept under STRIP_MAX_MA) and Touch Display 2 power
PORT = 8000
BUTTON_PIN = 24                    # the dispense button on the machine

# ---------------------------------------------------------------- LED strip
# BTF-LIGHTING WS2812B, 60 LEDs, data on MOSI (GPIO 10). Powered from the bonnet's 5V.
STRIP_ENABLED = True
STRIP_NUM_LEDS = 60
# The strip runs from the Pi's 5 V pin, so instead of one fixed brightness every
# colour is scaled to stay under STRIP_MAX_MA. Single-colour light (green, blue)
# then runs brighter than mixed colours (white), which take 2-3x the current.
STRIP_EVERY = 2                    # light every Nth LED (2 = every other, 30 of 60 lit)
STRIP_MAX_MA = 700                 # current budget for the strip on the Pi's 5 V (mA)
LED_MA_PER_CHANNEL = 20            # WS2812B: about 20 mA per colour channel at full
LED_IDLE_MA = 1                    # each LED draws about 1 mA even when dark
STRIP_FLASH_SECONDS = 0.5          # on/off time when a state flashes
STRIP_PULSE_SECONDS = 2.5          # one slow breath for the "pulse" pattern
OFF = (0, 0, 0)
GREEN = (0, 255, 0)
BLUE = (0, 0, 255)
# Seen through the dark blue acrylic housing only BLUE and GREEN read clearly:
# red is absorbed, yellow turns green, cyan and purple look blue. So the states
# use just those two colours and differ by pattern (solid / flash / alternate / pulse).


def strip_scale(color):
    """Largest brightness (0-1) for this colour that keeps the strip under STRIP_MAX_MA."""
    lit = len(range(0, STRIP_NUM_LEDS, STRIP_EVERY))
    full_ma = lit * LED_MA_PER_CHANNEL * sum(color) / 255
    if full_ma <= 0:
        return 1.0
    return max(0.0, min(1.0, (STRIP_MAX_MA - STRIP_NUM_LEDS * LED_IDLE_MA) / full_ma))


def strip_ma(color, level=1.0):
    """Estimated strip current (mA) for a colour at `level` of its allowed brightness."""
    lit = len(range(0, STRIP_NUM_LEDS, STRIP_EVERY))
    s = strip_scale(color) * level
    return STRIP_NUM_LEDS * LED_IDLE_MA + lit * LED_MA_PER_CHANNEL * sum(color) * s / 255

# ---------------------------------------------------------------- haptic bracelet (BLE)
# Seeed Studio XIAO in the bracelet, DRV2605L haptic driver on its I2C pins, coin
# vibration motor on the driver. The Pi talks to it over Bluetooth LE using the
# bleak library (pip install bleak). The bracelet firmware (bracelet_ble.ino) must
# use the same name, UUIDs and command numbers as below.
BRACELET_ENABLED = True            # False = print bracelet actions instead of using BLE
BRACELET_NAME = "MedBracelet"      # BLE name the bracelet advertises
BRACELET_ADDRESS = None            # or its address, e.g. "F1:2C:3D:4E:5F:60", to skip the name scan
BRACELET_SERVICE_UUID = "7a1c0001-3b5e-4c2a-9f61-2d8b6e4a1c00"
BRACELET_COMMAND_UUID = "7a1c0002-3b5e-4c2a-9f61-2d8b6e4a1c00"   # 1-byte command, written by the Pi
BRACELET_COMMANDS = {"stop": 0, "pulse": 1, "short": 2, "long": 3}
BRACELET_PAIR_SECONDS = 15         # how long STARTUP waits for the bracelet to connect
BRACELET_SCAN_SECONDS = 10         # length of one BLE scan
BRACELET_RETRY_SECONDS = 5         # pause between reconnect attempts

# ---------------------------------------------------------------- touchscreen
KIOSK = True                       # open the page full-screen on the Pi's screen (--no-kiosk turns off)
LID_SWITCH_PIN = None              # GPIO of a lid switch (closed = pressed); None = no switch
NUM_BINS = 2                       # pill bins (pill holders), one motor each - see BIN_MOTORS
# Each bin takes a swappable disk sized for one kind of pill. All medicines in
# the same bin must use the same disk. Shown on the setup and loading screens.
DISKS = {
    "small_capsule": {"label": "Small capsule", "plural": "small capsules", "color": "purple", "hex": "#7b3fb5"},
    "round":         {"label": "Round pill",    "plural": "round pills",    "color": "red",    "hex": "#d22f27"},
    "large_capsule": {"label": "Large capsule", "plural": "large capsules", "color": "blue",   "hex": "#1f5fd1"},
}
ALERT_SECONDS = 5 * 60             # ALERTING -> MISSED if nobody presses dispense in this time
OUTCOME_SECONDS = 5 * 60           # TAKEN / MISSED -> IDLE if nobody taps OK in this time
DEMO_MODE = True                  # True (or run with --demo) to use the short timeouts below
DEMO_ALERT_SECONDS = 60            # demo: ALERTING -> MISSED after 1 min
DEMO_OUTCOME_SECONDS = 10          # demo: TAKEN / MISSED -> IDLE after 10 s
CHECK_EVERY_S = 1                  # clock tick: how often the schedule and timers are checked
LOG_LIMIT = 200                    # history entries kept on disk
MAX_TIMES = 4                      # dose times per medication per day
VOLUME = 0.25                      # loudness of the built-in chimes, 0.0-1.0
ALERT_REPEAT_S = 4                 # pause between alert chimes / bracelet buzzes

# ---------------------------------------------------------------- dispense motor + pill sensor
MOTOR_PIN = 17                     # continuous-rotation servo signal (lgpio)
MOTOR2_PIN = 5                     # motor 2 signal (lgpio)
MOTOR_PINS = [MOTOR_PIN, MOTOR2_PIN]   # turned in this order, one after the other, never together
BIN_MOTORS = {1: MOTOR_PIN, 2: MOTOR2_PIN}   # bin number -> its motor
GPIO_CHIP = 0                      # Pi 4B: gpiochip0
MOTOR_RUN_PULSE = 1545             # us: the speed used for dispensing
MOTOR_STOP_PULSE = 1500            # us: stopped
MOTOR_TURN_SECONDS = 7            # one full turn at MOTOR_RUN_PULSE = one pill drop
MOTOR_STOP_SECONDS = 0             # hold the stop pulse this long before cutting the signal
PILL_SENSOR_PINS = [22, 6]         # IR break-beam sensors (pull-up; beam broken = activated).
                                   # A turn counts as "pill seen" if EITHER sensor trips.
PILL_FALL_SECONDS = 0.5            # after a turn, wait this long for the pill to reach the sensors
PILL_SENSOR_ENABLED = False        # False = one turn per dose, sensor only logs; True = re-turn if no pill seen
MAX_DISPENSE_TRIES = 3             # full turns to try before giving up (bin probably empty)

HERE = os.path.dirname(os.path.abspath(__file__))
SCHEDULE_FILE = os.path.join(HERE, "schedule.json")
LOG_FILE = os.path.join(HERE, "dose_log.json")
DEVICE_FILE = os.path.join(HERE, "device_state.json")   # remembers whether pills are loaded
DAY_NAMES = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"]

# ---------------------------------------------------------------- hardware
try:
    from gpiozero import Button, DigitalInputDevice

    button = Button(BUTTON_PIN, pull_up=True, bounce_time=0.05)
    lid_switch = Button(LID_SWITCH_PIN, pull_up=True) if LID_SWITCH_PIN is not None else None
    pill_sensors = {pin: DigitalInputDevice(pin, pull_up=True) for pin in PILL_SENSOR_PINS}
    HARDWARE = True
except Exception as exc:  # not on a Pi, or gpiozero missing
    print(f"GPIO not available ({exc.__class__.__name__}); running in simulation mode.")
    button = None
    lid_switch = None
    pill_sensors = {}
    HARDWARE = False

try:
    import lgpio

    chip = lgpio.gpiochip_open(GPIO_CHIP)
    lgpio.gpio_claim_output(chip, MOTOR_PIN, 0)
    lgpio.gpio_claim_output(chip, MOTOR2_PIN, 0)
except Exception as exc:  # not on a Pi, lgpio missing, or pin busy
    print(f"Motor GPIO not available ({exc.__class__.__name__}: {exc}); motor is simulated.")
    chip = None


def set_pulse(us, pin=MOTOR_PIN):
    """Servo pulse width in microseconds at 50 Hz; 0 = no signal.
    lgpio rejects a 0 us servo pulse, so "off" frees the pin (which ends the
    pulses) and claims it again as a plain low output."""
    if us:
        lgpio.tx_servo(chip, pin, us, 50)
    else:
        lgpio.gpio_free(chip, pin)
        lgpio.gpio_claim_output(chip, pin, 0)


class LedStrip:
    """WS2812B strip on SPI (MOSI / GPIO 10). One background thread draws it, so
    flashing never holds up the state machine. Without the library (e.g. on a
    laptop) the colours are printed instead."""

    def __init__(self):
        self.pixels = None
        if STRIP_ENABLED:
            try:
                import board
                import neopixel_spi
                self.pixels = neopixel_spi.NeoPixel_SPI(board.SPI(), STRIP_NUM_LEDS,
                                                        brightness=1.0, auto_write=False)
            except Exception as exc:
                print(f"LED strip not available ({exc.__class__.__name__}: {exc}); "
                      "strip colours are printed instead.")
        self._mode = ("off", OFF, 1.0)
        self._lock = threading.Lock()
        self._changed = threading.Event()
        threading.Thread(target=self._loop, daemon=True).start()

    def set(self, pattern, color=OFF, level=1.0):
        """pattern: "off", "solid", "flash", "pulse" (slow breathing) or
        "alternate" (color is then a pair, e.g. (BLUE, GREEN), swapped every flash).
        level: 0-1 of the brightest this colour may be (see strip_scale)."""
        with self._lock:
            self._mode = (pattern, color, level)
        self._changed.set()
        if self.pixels is None:
            first = color[0] if pattern == "alternate" else color
            print(f"[strip] {pattern} {color} level {level:g} (~{strip_ma(first, level):.0f} mA)")

    def _fill(self, color, level=1.0):
        if self.pixels is None:
            return
        s = strip_scale(color) * level
        c = tuple(int(v * s) for v in color)
        try:
            for i in range(STRIP_NUM_LEDS):
                self.pixels[i] = c if i % STRIP_EVERY == 0 else OFF
            self.pixels.show()
        except Exception:
            traceback.print_exc()

    def _loop(self):
        lit = False
        while True:
            self._changed.clear()
            with self._lock:
                pattern, color, level = self._mode
            if pattern == "flash":
                lit = not lit
                self._fill(color if lit else OFF, level)
                self._changed.wait(STRIP_FLASH_SECONDS)
            elif pattern == "alternate":
                lit = not lit
                self._fill(color[0] if lit else color[1], level)
                self._changed.wait(STRIP_FLASH_SECONDS)
            elif pattern == "pulse":
                phase = (time.monotonic() % STRIP_PULSE_SECONDS) / STRIP_PULSE_SECONDS
                self._fill(color, level * (0.15 + 0.85 * (0.5 - 0.5 * math.cos(2 * math.pi * phase))))
                self._changed.wait(0.05)
            else:
                lit = False
                self._fill(color if pattern == "solid" else OFF, level)
                self._changed.wait()

    def close(self):
        self.set("off")
        self._fill(OFF)


strip = LedStrip()


def lid_closed():
    """True if the lid is closed. With no lid switch fitted, assume it is."""
    return True if lid_switch is None else lid_switch.is_pressed


class Bracelet:
    """Haptic alert bracelet: a Seeed XIAO driving a coin motor through a
    DRV2605L (I2C), reached over Bluetooth LE.

    The Pi writes one byte to the bracelet's command characteristic:
        0 stop   1 pulse   2 short (taken)   3 long (alerting and missed)
    and the bracelet plays the matching DRV2605L effect sequence.

    bleak is asyncio-based, so the bracelet gets its own thread running an
    asyncio loop. That loop keeps the connection up and reconnects if the
    bracelet goes out of range or is switched off. buzz() and stop() only hand
    a command to that loop and return immediately, so the state machine is
    never held up by Bluetooth. Without bleak (e.g. on a laptop) or with
    BRACELET_ENABLED = False, actions are printed instead."""

    def __init__(self):
        self.paired = False              # True while connected (checked by the 1 -> 4 guard)
        self._loop = None                # the bracelet thread's asyncio loop
        self._lock = None                # keeps BLE writes in the order they were sent
        self._client = None
        self._connected = threading.Event()
        self.simulated = not BRACELET_ENABLED
        if BRACELET_ENABLED:
            try:
                import bleak  # noqa: F401
            except ImportError:
                print("bleak not installed (pip install bleak); bracelet actions are printed instead.")
                self.simulated = True

    # ---- called from the state machine and other threads
    def pair(self):
        """Start the BLE thread (first call only) and wait up to
        BRACELET_PAIR_SECONDS for a connection. Returns self.paired."""
        if self.simulated:
            print("[bracelet] pairing (simulated: always succeeds)")
            self.paired = True
            return True
        if self._loop is None:
            self._loop = asyncio.new_event_loop()
            self._lock = asyncio.Lock()
            threading.Thread(target=self._run, daemon=True).start()
        print(f"[bracelet] looking for {BRACELET_ADDRESS or BRACELET_NAME} "
              f"(up to {BRACELET_PAIR_SECONDS} s)")
        if not self._connected.wait(BRACELET_PAIR_SECONDS):
            print("[bracelet] not connected yet; still trying in the background")
        return self.paired

    def buzz(self, pattern):
        """pattern: "pulse", "short" or "long" (see BRACELET_COMMANDS)."""
        self._send(pattern)

    def stop(self):
        self._send("stop")

    def close(self):
        """Stop the motor and disconnect (on shutdown)."""
        if self._loop is None:
            return
        try:
            asyncio.run_coroutine_threadsafe(self._shutdown(), self._loop).result(3)
        except Exception:
            pass

    def _send(self, pattern):
        if self.simulated or self._loop is None:
            print(f"[bracelet] {pattern}")
            return
        asyncio.run_coroutine_threadsafe(self._write(pattern), self._loop)

    # ---- everything below runs on the bracelet's own asyncio thread
    def _run(self):
        asyncio.set_event_loop(self._loop)
        self._loop.run_until_complete(self._keep_connected())

    async def _find(self):
        from bleak import BleakScanner
        if BRACELET_ADDRESS:
            return await BleakScanner.find_device_by_address(BRACELET_ADDRESS,
                                                             timeout=BRACELET_SCAN_SECONDS)
        service = BRACELET_SERVICE_UUID.lower()
        return await BleakScanner.find_device_by_filter(
            lambda dev, adv: adv.local_name == BRACELET_NAME
            or service in (u.lower() for u in adv.service_uuids),
            timeout=BRACELET_SCAN_SECONDS)

    async def _keep_connected(self):
        from bleak import BleakClient
        warned = False                   # print "not found" / errors once, not every retry
        while True:
            client = None
            try:
                dev = await self._find()
                if dev is None:
                    if not warned:
                        print(f"[bracelet] {BRACELET_ADDRESS or BRACELET_NAME} not found; "
                              "is it charged and in range?")
                        warned = True
                else:
                    lost = asyncio.Event()
                    client = BleakClient(dev, disconnected_callback=lambda _c: lost.set())
                    await client.connect()
                    self._client, self.paired, warned = client, True, False
                    self._connected.set()
                    print(f"[bracelet] connected ({dev.address})")
                    await lost.wait()
                    print("[bracelet] disconnected; reconnecting")
            except Exception as exc:
                if not warned:
                    print(f"[bracelet] connection problem ({exc.__class__.__name__}: {exc})")
                    warned = True
            finally:
                self._client, self.paired = None, False
                self._connected.clear()
                if client is not None and client.is_connected:
                    try:
                        await client.disconnect()
                    except Exception:
                        pass
            await asyncio.sleep(BRACELET_RETRY_SECONDS)

    async def _write(self, pattern):
        code = BRACELET_COMMANDS.get(pattern)
        if code is None:
            print(f"[bracelet] unknown pattern '{pattern}'")
            return
        async with self._lock:
            client = self._client
            if client is None or not client.is_connected:
                if pattern != "stop":
                    print(f"[bracelet] not connected; '{pattern}' not sent")
                return
            try:
                await client.write_gatt_char(BRACELET_COMMAND_UUID, bytes([code]), response=True)
            except Exception as exc:
                print(f"[bracelet] '{pattern}' failed ({exc.__class__.__name__}: {exc})")

    async def _shutdown(self):
        client = self._client
        if client is not None and client.is_connected:
            try:
                await client.write_gatt_char(BRACELET_COMMAND_UUID,
                                             bytes([BRACELET_COMMANDS["stop"]]), response=True)
                await client.disconnect()
            except Exception:
                pass


bracelet = Bracelet()

# ---------------------------------------------------------------- dispense motor + pill sensor
_motor_lock = threading.Lock()
_pill_lock = threading.Lock()
sensor_hits = {pin: 0 for pin in PILL_SENSOR_PINS}   # beam breaks per sensor since the program started
_broken_at = {}                    # pin -> time.monotonic() when its beam broke


def _sensor_callbacks(pin):
    """gpiozero callbacks for one IR sensor (they run on gpiozero's thread).
    The 'clear after N ms' line shows how long the pill blocked the beam:
    very short times mean the pill only clipped the edge of the beam."""
    def broken():
        with _pill_lock:
            sensor_hits[pin] += 1
            n = sensor_hits[pin]
            _broken_at[pin] = time.monotonic()
        print(f"{datetime.now():%Y-%m-%d %H:%M:%S}  sensor  GPIO{pin} beam broken (#{n})")

    def clear():
        with _pill_lock:
            t0 = _broken_at.pop(pin, None)
        if t0 is not None:
            print(f"{datetime.now():%Y-%m-%d %H:%M:%S}  sensor  GPIO{pin} beam clear after "
                  f"{(time.monotonic() - t0) * 1000:.0f} ms")
    return broken, clear


for _pin, _sensor in pill_sensors.items():
    _sensor.when_activated, _sensor.when_deactivated = _sensor_callbacks(_pin)


def sensor_snapshot():
    with _pill_lock:
        return dict(sensor_hits)


def read_sensor_hits():
    """Beam breaks on all sensors together. One pill can trip one sensor or
    both, so this is only compared before/after a turn, never used as a count."""
    with _pill_lock:
        return sum(sensor_hits.values())


def motor_off(pin=None):
    """Cut the signal with no stop pulse, so the motor can't creep. pin=None: all motors."""
    pins = MOTOR_PINS if pin is None else [pin]
    if chip is None:
        print(f"[sim] motor GPIO{', GPIO'.join(map(str, pins))} off")
        return
    for p in pins:
        set_pulse(0, p)


def motor_stop(pin=MOTOR_PIN):
    """Send the stop pulse briefly, then cut the signal (used after a turn)."""
    if chip is None:
        print(f"[sim] motor GPIO{pin} stopped")
        return
    try:
        set_pulse(MOTOR_STOP_PULSE, pin)
        time.sleep(MOTOR_STOP_SECONDS)
    finally:
        set_pulse(0, pin)



def turn_once(pin=MOTOR_PIN):
    """One full turn of one motor's wheel (= one pill), blocking."""
    if chip is None:
        print(f"[sim] motor GPIO{pin} at {MOTOR_RUN_PULSE} us for {MOTOR_TURN_SECONDS} s")
        time.sleep(1)
        return
    try:
        set_pulse(MOTOR_RUN_PULSE, pin)
        time.sleep(MOTOR_TURN_SECONDS)
    finally:
        motor_stop(pin)            # also runs if something goes wrong mid-turn
        
        


def dispense(bins=None):
    """Turn the motor of each bin in `bins` (default: all) one after the other,
    never together. Each motor turns once; if no IR sensor saw a pill, it turns
    again, up to MAX_DISPENSE_TRIES. Returns (bins that gave no pill, total turns). Blocking."""
    failed, turns = [], 0
    with _motor_lock:
        for b in (bins or sorted(BIN_MOTORS)):
            pin, ok = BIN_MOTORS[b], False
            for attempt in range(1, MAX_DISPENSE_TRIES + 1):
                before = read_sensor_hits()
                print(f"{datetime.now():%Y-%m-%d %H:%M:%S}  motor   bin {b} (GPIO{pin}) "
                      f"turn {attempt} of {MAX_DISPENSE_TRIES}")
                turn_once(pin)
                turns += 1
                if not pill_sensors or not PILL_SENSOR_ENABLED:
                    ok = True                  # sensors not used: one turn = one pill
                    break
                time.sleep(PILL_FALL_SECONDS)  # give the pill time to fall past the sensors
                if read_sensor_hits() > before:
                    ok = True
                    break
                print(f"{datetime.now():%Y-%m-%d %H:%M:%S}  sensor  no pill seen (bin {b})")
            if not ok:
                failed.append(b)
    return failed, turns

# ---------------------------------------------------------------- sound
SOUND_DIR = os.path.join(HERE, "sounds")
APLAY = shutil.which("aplay")
RATE = 48000
CHIMES = {  # (frequency Hz, seconds); 0 Hz is a pause
    "alert": [(784, 0.45), (0, 0.05), (659, 0.7)],
    "taken": [(523, 0.15), (659, 0.15), (784, 0.35)],
    "missed": [(392, 0.4), (0, 0.08), (330, 0.4), (0, 0.08), (262, 0.7)],
}
_proc = None
_proc_lock = threading.Lock()


def make_chime(path, notes):
    frames = bytearray()
    fade = int(RATE * 0.01)
    for freq, secs in notes:
        n = int(RATE * secs)
        for i in range(n):
            v = 0.0
            if freq:
                env = min(1.0, i / fade, (n - i) / fade) * math.exp(-2.5 * i / n)
                v = VOLUME * env * math.sin(2 * math.pi * freq * i / RATE)
            s = int(v * 32767)
            frames += struct.pack("<hh", s, s)
    with wave.open(path, "wb") as w:
        w.setnchannels(2)
        w.setsampwidth(2)
        w.setframerate(RATE)
        w.writeframes(bytes(frames))


def setup_sounds():
    os.makedirs(SOUND_DIR, exist_ok=True)
    for name, notes in CHIMES.items():
        make_chime(os.path.join(SOUND_DIR, f"default_{name}.wav"), notes)


def sound_path(name):
    custom = os.path.join(SOUND_DIR, f"{name}.wav")
    return custom if os.path.exists(custom) else os.path.join(SOUND_DIR, f"default_{name}.wav")


def stop_sound():
    global _proc
    with _proc_lock:
        if _proc and _proc.poll() is None:
            _proc.terminate()
            try:
                _proc.wait(1)
            except subprocess.TimeoutExpired:
                _proc.kill()
        _proc = None


def play(name):
    global _proc
    stop_sound()
    if not APLAY:
        print(f"[sim] sound: {name}")
        return None
    with _proc_lock:
        _proc = subprocess.Popen([APLAY, "-q", sound_path(name)],
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        return _proc

# ---------------------------------------------------------------- stored data
data_lock = threading.RLock()  # guards meds / dose_log / device for readers on other threads
meds = []          # [{"id", "name", "dose", "times": ["HH:MM"], "days": [0-6], "bin"}]
dose_log = []      # [{"time", "med", "dose", "event", "detail"}], oldest first
device = {"pills_loaded": False}


def load_json(path, default):
    try:
        with open(path) as f:
            return json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return default


def save_json(path, data):
    """Write to a temp file, then swap it in, so a power cut can't leave a
    half-written file on the SD card."""
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def find_med(med_id):
    return next((m for m in meds if m["id"] == med_id), None)


def log_event(med, event, detail=""):
    with data_lock:
        dose_log.append({"time": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                         "med": med["name"], "dose": med.get("dose", ""),
                         "event": event, "detail": detail})
        del dose_log[:-LOG_LIMIT]
        save_json(LOG_FILE, dose_log)
    print(f"{dose_log[-1]['time']}  {event:6}  {med['name']}  {detail}")


def fmt_time(hhmm):
    return datetime.strptime(hhmm, "%H:%M").strftime("%I:%M %p").lstrip("0")


def fmt_duration(seconds):
    """60 -> '1 min', 10 -> '10 s', 300 -> '5 min'."""
    seconds = int(round(seconds))
    if seconds >= 60 and seconds % 60 == 0:
        return f"{seconds // 60} min"
    if seconds >= 60:
        return f"{seconds // 60} min {seconds % 60} s"
    return f"{seconds} s"


def dose_label(hhmm):
    return f"{fmt_time(hhmm)} dose"

# ================================================================ STATE MACHINE


class State(Enum):
    STARTUP = 1
    CONFIGURE = 2
    LOAD_PILLS = 3
    IDLE = 4
    ALERTING = 5
    DISPENSING = 6
    TAKEN = 7
    MISSED = 8


S = State

# LED strip pattern for each state (applied every time the state is entered).
# (pattern, colour, level). Only blue and green read through the dark blue
# housing, so each state has its own pattern.
STATE_LIGHTS = {
    S.STARTUP:    ("solid", BLUE, 0.3),             # dim steady blue: setting up
    S.CONFIGURE:  ("solid", BLUE, 0.3),
    S.LOAD_PILLS: ("solid", BLUE, 0.3),
    S.IDLE:       ("off", OFF, 1.0),
    S.ALERTING:   ("alternate", (BLUE, GREEN), 1.0),  # blue/green swapping: the most eye-catching
    S.DISPENSING: ("solid", BLUE, 1.0),             # bright steady blue: alert acknowledged
    S.TAKEN:      ("solid", GREEN, 1.0),            # steady green: done
    S.MISSED:     ("pulse", BLUE, 1.0),             # slow blue breathing: missed
}
# One row of the transition table. target=None means an internal transition:
# the action runs but the state does not change (no exit/entry actions).
Transition = namedtuple("Transition", "source event guard target action")


class Machine:
    def __init__(self):
        self.state = None            # the ONE current state
        self.version = 0             # bumps on every change, so the web page knows to redraw
        self.entered_at = datetime.now()
        self.alert = []              # doses in the current alert: [(med id, "HH:MM")]
        self.alert_started = None
        self.via = ""                # how dispensing was triggered ("button" / "screen")
        self.turns = 0               # motor turns the last dispense needed
        self.no_pill = False         # True if the last dispense gave up with no pill seen
        self.failed_bins = []        # bins that gave no pill in the last dispense
        self.outcome = None          # what the TAKEN / MISSED screen shows
        self.pending = []            # doses that came due while busy: [(med id, "HH:MM")]
        self.fired = set()           # (med id, "HH:MM", "YYYY-MM-DD") already handled today
        self._queue = queue.Queue()

    # ---- the only ways other threads talk to the machine
    def post(self, event, data=None):
        """Queue an event and return immediately."""
        self._queue.put((event, data, None))

    def send(self, event, data=None, timeout=3.0):
        """Queue an event and wait until it is handled. Returns True if the
        current state accepted it (a transition happened)."""
        done, box = threading.Event(), {}
        self._queue.put((event, data, (done, box)))
        done.wait(timeout)
        return box.get("accepted", False)

    # ---- dispatcher: the only thread that ever changes self.state
    def run(self):
        self._enter(S.STARTUP)
        next_tick = time.monotonic()
        while True:
            try:
                event, data, reply = self._queue.get(timeout=max(0, next_tick - time.monotonic()))
            except queue.Empty:
                event, data, reply = "tick", None, None
                next_tick = time.monotonic() + CHECK_EVERY_S
            accepted = False
            try:
                if event == "tick":
                    self._check_schedule()
                accepted = self._handle(event, data)
            except Exception:
                traceback.print_exc()
            if reply:
                reply[1]["accepted"] = accepted
                reply[0].set()

    def _handle(self, event, data):
        rows = [t for t in TRANSITIONS if t.source is self.state and t.event == event]
        passing = [t for t in rows if t.guard is None or t.guard(self, data)]
        if not passing:
            return False                       # event not allowed in this state: ignored
        if len(passing) > 1:
            raise RuntimeError(f"Non-deterministic FSM: {len(passing)} transitions "
                               f"pass for event '{event}' in state {self.state.name}")
        t = passing[0]
        if t.target is None:                   # internal transition
            if t.action and t.action(self, data) is False:
                return True                    # action says nothing visible changed
            self.version += 1
            return True
        exit_action = EXIT.get(self.state)
        if exit_action:
            exit_action(self)
        if t.action:
            t.action(self, data)
        print(f"{datetime.now():%Y-%m-%d %H:%M:%S}  state   "
              f"{self.state.value} {self.state.name} --{event}--> {t.target.value} {t.target.name}")
        self._enter(t.target)
        return True

    def _enter(self, state):
        self.state = state
        self.entered_at = datetime.now()
        self.version += 1
        strip.set(*STATE_LIGHTS.get(state, ("off", OFF, 1.0)))
        entry_action = ENTRY.get(state)
        if entry_action:
            entry_action(self)

    def _check_schedule(self):
        """Clock tick: turn scheduled dose times into 'dose_due' events."""
        now = datetime.now()
        hhmm, today = now.strftime("%H:%M"), now.strftime("%Y-%m-%d")
        due = []
        with data_lock:
            for m in meds:
                key = (m["id"], hhmm, today)
                if now.weekday() in m["days"] and hhmm in m["times"] and key not in self.fired:
                    self.fired.add(key)        # gating: "not already alerted today"
                    due.append((m["id"], hhmm))
        self.fired = {k for k in self.fired if k[2] == today}
        if due:
            self._handle("dose_due", due)

    # ---- helpers used by the web page (read-only)
    def alert_meds(self):
        with data_lock:
            return [(find_med(i), t) for i, t in self.alert if find_med(i)]

    def seconds_left(self):
        if self.alert_started is None:
            return 0
        return max(0, ALERT_SECONDS - (datetime.now() - self.alert_started).total_seconds())

# ---------------------------------------------------------------- guards


def has_meds(m, data=None):
    with data_lock:
        return bool(meds)


def can_resume(m, data=None):
    """1 -> 4: schedule saved AND pills loaded AND bracelet paired."""
    return has_meds(m) and device["pills_loaded"] and bracelet.paired


def cannot_resume(m, data=None):
    return not can_resume(m)


def can_cancel(m, data=None):
    """2 -> 4: at least one medicine exists (and its pills have been loaded)."""
    return has_meds(m) and device["pills_loaded"]


def lid_is_closed(m, data=None):
    return lid_closed()


def alert_timed_out(m, data=None):
    return (datetime.now() - m.alert_started).total_seconds() >= ALERT_SECONDS


def outcome_timed_out(m, data=None):
    return (datetime.now() - m.entered_at).total_seconds() >= OUTCOME_SECONDS

# ---------------------------------------------------------------- transition actions


def add_med(m, med):
    with data_lock:
        meds.append(med)
        save_json(SCHEDULE_FILE, meds)
        device["pills_loaded"] = False         # a new medicine has to be loaded before Idle
        save_json(DEVICE_FILE, device)


def update_med(m, med):
    """Replace an existing medicine (same id). Changing what is in the bin
    (name, amount or bin) means the pills have to be loaded again."""
    with data_lock:
        old = find_med(med["id"])
        meds[meds.index(old)] = med
        save_json(SCHEDULE_FILE, meds)
        if any(old.get(k) != med.get(k) for k in ("name", "dose", "bin", "pill_type")):
            device["pills_loaded"] = False
            save_json(DEVICE_FILE, device)


def med_exists(m, med):
    with data_lock:
        return find_med(med["id"]) is not None


def delete_med(m, med_id):
    with data_lock:
        med = find_med(med_id)
        if med:
            meds.remove(med)
            save_json(SCHEDULE_FILE, meds)


def mark_loaded(m, data=None):
    with data_lock:
        device["pills_loaded"] = True
        save_json(DEVICE_FILE, device)


def queue_dose(m, due):
    """A dose came due while the machine was busy: remember it for Idle."""
    for d in due:
        if d not in m.pending:
            m.pending.append(d)
    return False                               # nothing on screen changes


def set_alert(m, due):
    m.alert = list(due)


def merge_alert(m, due):
    """Another dose came due during an alert: add it to the same alert."""
    for d in due:
        if d not in m.alert:
            m.alert.append(d)
            med = find_med(d[0])
            if med:
                log_event(med, "alert", dose_label(d[1]))


def note_via(m, data):
    m.via = (data or {}).get("via", "")


def note_pill(m, data):
    """6 -> 7: every due bin gave a pill."""
    m.turns, m.no_pill, m.failed_bins = (data or {}).get("turns", 1), False, []


def note_no_pill(m, data):
    """6 -> 8: at least one bin gave no pill after MAX_DISPENSE_TRIES turns."""
    m.turns, m.no_pill = (data or {}).get("turns", MAX_DISPENSE_TRIES), True
    m.failed_bins = (data or {}).get("failed", [])

# ---------------------------------------------------------------- entry / exit actions


def enter_startup(m):
    setup_sounds()
    motor_off()                                # make sure the motor gets no signal (no creep)
    bracelet.pair()                            # waits up to BRACELET_PAIR_SECONDS
    m.post("boot")


def enter_idle(m):
    m.alert, m.outcome, m.no_pill, m.failed_bins = [], None, False, []
    if m.pending:                              # a dose came due while busy: alert now
        due, m.pending = m.pending, []
        m.post("dose_due", due)


def enter_alerting(m):
    m.alert_started = datetime.now()
    for med, t in m.alert_meds():
        log_event(med, "alert", dose_label(t))
    # the strip flashes (STATE_LIGHTS); the chime and bracelet buzz repeat in notify_loop() while in this state


def exit_alerting(m):
    stop_sound()
    bracelet.stop()


def enter_dispensing(m):
    """Turn only the bins that hold a medicine in this alert (one after the
    other), on its own thread. Then report back: 'pill_dropped' if every one
    gave a pill, else 'no_pill' with the bins that didn't."""
    bins = sorted({med["bin"] for med, _ in m.alert_meds()}) or [1]

    def work():
        failed, turns = list(bins), 0
        try:
            failed, turns = dispense(bins)
        except Exception:
            traceback.print_exc()
        finally:
            m.post("no_pill" if failed else "pill_dropped", {"turns": turns, "failed": failed})
    threading.Thread(target=work, daemon=True).start()


def _record_outcome(m, event, detail, bins=None):
    """Log the outcome for the alert's medicines (only those in `bins`, if given)."""
    names = []
    for med, t in m.alert_meds():
        if bins is not None and med["bin"] not in bins:
            continue
        log_event(med, event, f"{dose_label(t)}{detail}")
        names.append(med["name"])
    m.outcome = {"event": event, "meds": names, "at": datetime.now(), "no_pill": m.no_pill,
                 "bins": sorted(bins) if bins else []}


def enter_taken(m):
    detail = f", dispensed via {m.via}" if m.via else ""
    if m.turns > 1:
        detail += f" ({m.turns} turns)"
    _record_outcome(m, "taken", detail)
    play("taken")
    bracelet.buzz("short")


def enter_missed(m):
    if m.no_pill:
        failed = set(m.failed_bins)
        ok_detail = f", dispensed via {m.via}" if m.via else ""
        for med, t in m.alert_meds():         # bins that did give a pill were taken
            if med["bin"] not in failed:
                log_event(med, "taken", f"{dose_label(t)}{ok_detail}")
        where = " and ".join(f"bin {b}" for b in sorted(failed))
        detail = f", no pill came out of {where} (empty or jammed?)"
        _record_outcome(m, "missed", detail, failed)
    else:
        detail = f", not dispensed within {fmt_duration(ALERT_SECONDS)}"
        _record_outcome(m, "missed", detail)
    play("missed")
    bracelet.buzz("long")


ENTRY = {S.STARTUP: enter_startup, S.IDLE: enter_idle, S.ALERTING: enter_alerting,
         S.DISPENSING: enter_dispensing, S.TAKEN: enter_taken, S.MISSED: enter_missed}
EXIT = {S.ALERTING: exit_alerting}

# ---------------------------------------------------------------- transition table
# Matches the report's FSM figure. Rows with target None are internal
# transitions (the state does not change).
T = Transition
TRANSITIONS = [
    # 1 STARTUP
    T(S.STARTUP,    "boot",       can_resume,        S.IDLE,       None),
    T(S.STARTUP,    "boot",       cannot_resume,     S.CONFIGURE,  None),
    T(S.STARTUP,    "dose_due",   None,              None,         queue_dose),
    # 2 CONFIGURE
    T(S.CONFIGURE,  "add_med",    None,              None,         add_med),
    T(S.CONFIGURE,  "edit_med",   med_exists,        None,         update_med),
    T(S.CONFIGURE,  "delete_med", None,              None,         delete_med),
    T(S.CONFIGURE,  "save",       has_meds,          S.LOAD_PILLS, None),
    T(S.CONFIGURE,  "cancel",     can_cancel,        S.IDLE,       None),
    T(S.CONFIGURE,  "dose_due",   None,              None,         queue_dose),
    # 3 LOAD_PILLS
    T(S.LOAD_PILLS, "load_done",  lid_is_closed,     S.IDLE,       mark_loaded),
    T(S.LOAD_PILLS, "dose_due",   None,              None,         queue_dose),
    # 4 IDLE
    T(S.IDLE,       "dose_due",   None,              S.ALERTING,   set_alert),
    T(S.IDLE,       "edit",       None,              S.CONFIGURE,  None),
    # 5 ALERTING
    T(S.ALERTING,   "dispense",   None,              S.DISPENSING, note_via),
    T(S.ALERTING,   "tick",       alert_timed_out,   S.MISSED,     None),
    T(S.ALERTING,   "dose_due",   None,              None,         merge_alert),
    # 6 DISPENSING  (no "dispense" row: extra presses are ignored while the motor turns)
    T(S.DISPENSING, "pill_dropped", None,            S.TAKEN,      note_pill),
    T(S.DISPENSING, "no_pill",    None,              S.MISSED,     note_no_pill),
    T(S.DISPENSING, "dose_due",   None,              None,         queue_dose),
    # 7 TAKEN
    T(S.TAKEN,      "ok",         None,              S.IDLE,       None),
    T(S.TAKEN,      "tick",       outcome_timed_out, S.IDLE,       None),
    T(S.TAKEN,      "dose_due",   None,              S.IDLE,       queue_dose),
    # 8 MISSED
    T(S.MISSED,     "ok",         None,              S.IDLE,       None),
    T(S.MISSED,     "tick",       outcome_timed_out, S.IDLE,       None),
    T(S.MISSED,     "dose_due",   None,              S.IDLE,       queue_dose),
]

machine = Machine()


def notify_loop():
    """Repeat the chime and bracelet buzz while the machine is ALERTING.
    Only reads the state; it never changes it."""
    while True:
        if machine.state is not S.ALERTING:
            time.sleep(0.2)
            continue
        p = play("alert")
        bracelet.buzz("long")
        while p is not None and p.poll() is None and machine.state is S.ALERTING:
            time.sleep(0.1)
        for _ in range(int(ALERT_REPEAT_S * 10)):
            if machine.state is not S.ALERTING:
                break
            time.sleep(0.1)

# ================================================================ WEB PAGE
# Touchscreen interface. "/" always shows the screen for the current state;
# every page polls /state and reloads when the machine changes.

CSS = """
:root{--ink:#14201d;--muted:#4c5c57;--line:#c9d3cf;--bg:#f3f6f5;--card:#fff;
--accent:#17644f;--accent2:#e3f1ec;--alert:#a8231b;--alertbg:#fdeceb;--warn:#8a5200;--warnbg:#fff3e0}
*{box-sizing:border-box;-webkit-tap-highlight-color:transparent}
html{font-size:clamp(20px,4.6vmin,56px)}   /* Touch Display 2 (1280x720): every size below is in rem */
html,body{height:100%}
body{margin:0;background:var(--bg);color:var(--ink);font-family:system-ui,-apple-system,"Segoe UI",sans-serif;
line-height:1.3;display:flex;flex-direction:column;user-select:none;-webkit-user-select:none}
input{user-select:text;-webkit-user-select:text}
.top{display:flex;align-items:center;gap:.8rem;padding:.5rem .8rem;background:var(--card);border-bottom:2px solid var(--line)}
.top h1{font-size:1.4rem;margin:0;flex:1}
main{flex:1;overflow-y:auto;padding:.5rem .8rem .6rem;display:flex;flex-direction:column;gap:.6rem}
/* wide, high-contrast scroll bar for long lists (medicines, history) - easy to see and drag on the touchscreen */
main::-webkit-scrollbar{width:1.4rem}
main::-webkit-scrollbar-track{background:var(--line);border-radius:.7rem}
main::-webkit-scrollbar-thumb{background:var(--accent);border-radius:.7rem;border:.2rem solid var(--line);min-height:3rem}
main::-webkit-scrollbar-thumb:active{background:#0d4a3a}
h2{font-size:1.7rem;margin:0}
p{margin:0}
form{margin:0}
.muted{color:var(--muted)}
.btn{display:flex;align-items:center;justify-content:center;gap:.5rem;font:inherit;font-size:1.25rem;font-weight:700;width:100%;
min-height:3.2rem;padding:.4rem 1rem;border-radius:.6rem;border:3px solid var(--accent);background:var(--accent);color:#fff;
text-decoration:none;cursor:pointer;text-align:center;line-height:1.15}
.btn:active{transform:scale(.97);filter:brightness(.9)}
.btn:disabled{opacity:.5}
.btn.light{background:#fff;color:var(--accent)}
.btn.light[aria-pressed=true]{background:var(--accent);color:#fff}
.btn.light[aria-pressed=true]::before{content:"\\2713"}
.btn.red{background:var(--alert);border-color:var(--alert)}
.btn.redline{background:#fff;color:var(--alert);border-color:var(--alert)}
.btn.small{font-size:1.1rem;min-height:2.8rem;width:auto}
.btn.home{font-size:1.1rem;min-height:2.6rem;padding:.2rem .9rem;width:auto}
.homegrid{display:grid;grid-template-columns:repeat(auto-fit,minmax(16rem,1fr));gap:.8rem;align-items:stretch}
.clock{white-space:nowrap;font-size:3.2rem;font-weight:800;line-height:1;font-variant-numeric:tabular-nums}
.date{font-size:1.3rem;color:var(--muted);margin-top:.3rem}
.card{background:var(--card);border:2px solid var(--line);border-radius:.7rem;padding:.8rem 1rem}
.next{display:flex;flex-direction:column;justify-content:center;gap:.2rem;border-color:var(--accent)}
.next .big{font-size:1.6rem;font-weight:800}
.next .when{font-size:1.4rem;font-weight:700;color:var(--accent)}
.menu{display:grid;grid-template-columns:repeat(auto-fit,minmax(13rem,1fr));gap:.8rem}
.menu .btn{min-height:4.6rem;font-size:1.45rem}
.choices{display:grid;grid-template-columns:repeat(auto-fit,minmax(9rem,1fr));gap:.6rem}
.choices.days{grid-template-columns:repeat(auto-fit,minmax(6rem,1fr))}
.big-input{font:inherit;font-size:1.5rem;width:100%;padding:.4rem .7rem;min-height:3.2rem;border:3px solid var(--line);
border-radius:.6rem;background:#fff;color:var(--ink)}
.big-input:focus{outline:none;border-color:var(--accent)}
.err{color:var(--alert);font-weight:700;font-size:1.2rem}
.err:empty{display:none}
.step-count{font-size:1.05rem;color:var(--muted);font-weight:600}
.step{display:none;flex-direction:column;gap:.8rem}
.step.on{display:flex}
.bar{display:grid;grid-auto-flow:column;grid-auto-columns:1fr;gap:.6rem;padding:.4rem .8rem;background:var(--card);
border-top:2px solid var(--line)}
.bar .btn{min-height:3rem;font-size:1.3rem}
.wiz-nav{display:grid;grid-template-columns:1fr 1.6fr;gap:.6rem;padding:.4rem .8rem;background:var(--card);border-top:2px solid var(--line)}
.wiz-nav .btn{min-height:3rem;font-size:1.4rem}
.timeset{display:flex;align-items:center;justify-content:center;gap:.8rem;flex-wrap:wrap}
.spin{display:flex;flex-direction:column;align-items:center;gap:.15rem}
.spin .val{font-size:2.4rem;font-weight:800;min-width:2.4em;text-align:center;line-height:1.1;font-variant-numeric:tabular-nums;
background:#fff;border:2px solid var(--line);border-radius:.5rem}
.spin .btn{width:4.4rem;min-height:2.2rem;font-size:1.8rem;padding:0}
.timegrid{display:grid;grid-template-columns:1fr auto;gap:1rem;align-items:center}
.choices.presets{grid-template-columns:1fr 1fr}
.timegrid .timeset{flex-wrap:nowrap;gap:.5rem}
.timegrid .spin .btn{width:3.8rem}
.timegrid .ampm .btn{width:4.6rem}
@media (max-aspect-ratio:1/1){.timegrid{grid-template-columns:1fr}}
.colon{font-size:2.4rem;font-weight:800}
.ampm{display:flex;flex-direction:column;gap:.4rem}
.ampm .btn{width:5.6rem;min-height:2.8rem}
.ampm .btn::before{display:none}
.review p{font-size:1.4rem;padding:.25rem 0;border-bottom:1px solid var(--line)}
.review p:last-child{border-bottom:0}
.med{display:flex;flex-wrap:wrap;gap:.6rem 1rem;align-items:center}
.med .info{flex:1 1 14rem;display:flex;flex-direction:column;gap:.15rem}
.med .acts{display:flex;gap:.6rem}
.med .name{font-size:1.6rem;font-weight:800}
.med .times{font-size:1.3rem;font-weight:700;color:var(--accent)}
.hrow{display:flex;align-items:center;gap:1rem}
.ev{font-weight:800;padding:.2rem .7rem;border-radius:.4rem;white-space:nowrap;font-size:1.1rem}
.ev-taken{background:var(--accent2);color:var(--accent)}
.ev-missed{background:var(--alertbg);color:var(--alert)}
.ev-alert{background:#eef1f0;color:var(--muted)}
.hrow b{font-size:1.3rem}
.empty{font-size:1.3rem;color:var(--muted)}
.simnote{position:fixed;right:.3rem;top:.15rem;font-size:13px;line-height:1.25;opacity:.55;pointer-events:none;z-index:50;text-align:right}
.toast{position:fixed;left:50%;top:1rem;transform:translateX(-50%);background:var(--accent);color:#fff;font-size:1.3rem;
font-weight:700;padding:.6rem 1.2rem;border-radius:.6rem;z-index:40;transition:opacity .6s;max-width:90vw;text-align:center;
box-shadow:0 4px 14px rgba(0,0,0,.2)}
.ov{flex:1;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:.6rem;padding:.4rem .8rem;text-align:center}
#confirm .ov{position:fixed;inset:0;z-index:45;background:rgba(243,246,245,.97)}
.ov h2{font-size:2.2rem;line-height:1.15}
.ov .icon{font-size:2.8rem;line-height:1;font-weight:800}
.ov .btn{width:min(30rem,92vw);min-height:4rem;font-size:2rem}
.ov .medline{font-size:1.7rem}
.ov .hint{font-size:1.25rem;color:var(--muted)}
.ov-alert{background:var(--alertbg);border:.5rem solid var(--alert);animation:flash 1.4s ease-in-out infinite}
.ov-alert h2,.ov-alert .icon{color:var(--alert)}
.ov-ok{background:var(--accent2)}
.ov-ok h2,.ov-ok .icon{color:var(--accent)}
.ov-miss{background:var(--warnbg)}
.ov-miss h2,.ov-miss .icon{color:var(--warn)}
.kb{display:flex;flex-direction:column;gap:.25rem;padding:.3rem .5rem;background:var(--card);border-top:2px solid var(--line)}
.kb[hidden]{display:none}
.kb-open .step-count,.kb-open [data-step=dose] .choices{display:none}
.kb-open .step{gap:.4rem}
.kb-open .big-input{min-height:2.4rem;padding:.1rem .6rem}
.kb .row{display:flex;gap:.3rem;justify-content:center}
.kb button{flex:1 1 0;max-width:4.2rem;min-height:2rem;padding:0;font:inherit;font-size:1.3rem;font-weight:700;
border:2px solid var(--line);border-radius:.5rem;background:#fff;color:var(--ink);cursor:pointer}
.kb button:active{background:var(--accent2);transform:scale(.95)}
.kb .mid{max-width:none;flex:1.8;font-size:1.05rem}
.kb .wide{max-width:none;flex:4.5;font-size:1.05rem}
.kb .on{background:var(--accent);color:#fff;border-color:var(--accent)}
.swatch{display:inline-block;width:1.1em;height:1.1em;border-radius:50%;border:2px solid rgba(0,0,0,.35);
vertical-align:-.18em;margin-right:.25em}
.loadgrid{display:grid;grid-template-columns:repeat(auto-fit,minmax(15rem,1fr));gap:.8rem;width:100%;text-align:left}
.load{display:flex;flex-direction:column;gap:.3rem}
.binname{font-size:1.6rem;font-weight:800}
.disk .swatch{width:1.3em;height:1.3em}
#w-binuse p{font-size:1.2rem}
.load .disk{font-size:1.7rem}
.load .binname{font-size:1.9rem}
.ov[hidden],.wiz-nav[hidden]{display:none}
.ov .load .medline{font-size:1.7rem}
.load{padding:.5rem .8rem;gap:.15rem}
@keyframes flash{50%{border-color:#f0b4ae}}
@media (prefers-reduced-motion:reduce){.ov-alert{animation:none}}
"""

# Shared by every page: reload when the machine changes, clock, toast, delete confirmation.
PAGE_JS = """
(function () {
  var V = document.body.getAttribute("data-version");
  var conf = document.getElementById("confirm"), pendingForm = null;
  function poll() {
    fetch("/state", {cache: "no-store"})
      .then(function (r) { return r.json(); })
      .then(function (s) { if (String(s.version) !== V) location.href = "/"; })
      .catch(function () {});
  }
  setInterval(poll, 1500);
  document.addEventListener("click", function (ev) {
    var b = ev.target.closest("[data-confirm]");
    if (b) {
      pendingForm = b.form;
      conf.innerHTML = '<div class="ov"><h2></h2>' +
        '<button class="btn red" data-yes>Yes, delete it</button>' +
        '<button class="btn light" data-no>No, keep it</button></div>';
      conf.querySelector("h2").textContent = b.getAttribute("data-confirm");
      return;
    }
    if (ev.target.closest("[data-yes]") && pendingForm) { pendingForm.submit(); return; }
    if (ev.target.closest("[data-no]")) { conf.innerHTML = ""; pendingForm = null; }
  });
  var c = document.getElementById("clock"), d = document.getElementById("date");
  function tick() {
    var n = new Date();
    if (c) c.textContent = n.toLocaleTimeString("en-US", {hour: "numeric", minute: "2-digit"});
    if (d) d.textContent = n.toLocaleDateString("en-US", {weekday: "long", month: "long", day: "numeric"});
  }
  if (c || d) { tick(); setInterval(tick, 1000); }
  var t = document.querySelector(".toast");
  if (t) setTimeout(function () { t.style.opacity = "0"; setTimeout(function () { t.remove(); }, 700); }, 5000);
})();
"""

# The "Add a medicine" steps (only reachable in the CONFIGURE state). The answers
# stay in the page until the last step, then are sent to /add in one go.
WIZARD_JS = """
(function () {
  var wiz = document.getElementById("wizard");
  var bins = +wiz.getAttribute("data-bins");
  var DAY = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"];
  var DEFAULTS = {1: ["08:00"], 2: ["08:00", "20:00"], 3: ["08:00", "14:00", "20:00"],
                  4: ["08:00", "12:00", "16:00", "20:00"]};
  var s = {name: "", dose: "", kind: "", count: 1, times: DEFAULTS[1].slice(), every: true, days: [], bin: 1};
  var DISKS = JSON.parse(wiz.getAttribute("data-disks"));        // pill kind -> disk colour
  var USE = JSON.parse(wiz.getAttribute("data-binuse") || "{}");  // bin -> disk already in it (other medicines)
  var binTouched = false;
  var editing = wiz.getAttribute("data-med");          // JSON of the medicine being edited, if any
  if (editing) {
    var med = JSON.parse(editing);
    s.name = med.name; s.dose = med.dose; s.bin = med.bin; s.kind = med.pill_type || ""; binTouched = true;
    s.count = med.times.length;
    s.times = DEFAULTS[s.count].slice();
    med.times.forEach(function (t, i) { s.times[i] = t; });
    s.every = med.days.length === 7;
    s.days = s.every ? [] : med.days.slice();
    document.getElementById("w-name").value = s.name;
    var presets = ["1 pill", "2 pills", "Half a pill", "1 spoonful"];
    if (presets.indexOf(s.dose) < 0) document.getElementById("w-dose").value = s.dose;
  }
  var steps = [], at = 0, ti = 0;
  function $(id) { return document.getElementById(id); }
  function sec(key) { return wiz.querySelector('[data-step="' + key + '"]'); }
  function pad(n) { return (n < 10 ? "0" : "") + n; }
  function fmt(t) {
    var h = +t.slice(0, 2);
    return (h % 12 || 12) + ":" + t.slice(3) + (h < 12 ? " AM" : " PM");
  }
  function setPressed(group, val) {
    group.querySelectorAll("[data-val]").forEach(function (b) {
      b.setAttribute("aria-pressed", String(b.getAttribute("data-val") === String(val)));
    });
  }
  function build() {
    steps = ["name", "dose", "kind", "count"];
    for (var i = 0; i < s.count; i++) steps.push("time" + i);
    steps.push("days");
    if (bins > 1) steps.push("bin");
    steps.push("review");
  }
  function show() {
    var name = steps[at], key = name.indexOf("time") === 0 ? "time" : name;
    wiz.querySelectorAll(".step").forEach(function (x) { x.classList.remove("on"); });
    sec(key).classList.add("on");
    $("w-err").textContent = "";
    $("stepcount").textContent = "Step " + (at + 1) + " of " + steps.length;
    $("w-back").innerHTML = at === 0 ? "Cancel" : "&larr; Back";
    $("w-next").innerHTML = name === "review" ? "&#10003; Save" : "Next &rarr;";
    if (key === "time") {
      ti = +name.slice(4);
      $("w-time-title").textContent = s.count > 1
        ? "Dose " + (ti + 1) + " of " + s.count + ": what time?" : "What time do you take it?";
      drawTime();
    }
    if (name === "dose") setPressed(sec("dose").querySelector("[data-pick]"), s.dose);
    if (name === "count") setPressed(sec("count").querySelector("[data-pick]"), s.count);
    if (name === "days") drawDays();
    if (name === "kind") setPressed(sec("kind").querySelector("[data-pick]"), s.kind);
    if (name === "bin") drawBins();
    if (name === "review") drawReview();
    document.querySelector("main").scrollTop = 0;
    setKeyboard(name);
    if (name === "name") $("w-name").focus();
  }
  function drawTime() {
    var t = s.times[ti], h = +t.slice(0, 2);
    $("w-h").textContent = h % 12 || 12;
    $("w-m").textContent = t.slice(3);
    setPressed($("w-ampm"), h < 12 ? "AM" : "PM");
    setPressed(sec("time").querySelector("[data-pick]"), t);
  }
  function setTime(h, m) {
    h = (h + 24) % 24; m = (m + 60) % 60;
    s.times[ti] = pad(h) + ":" + pad(m);
    drawTime();
  }
  function drawDays() {
    setPressed(sec("days").querySelector("[data-pick]"), s.every ? "1" : "0");
    $("w-days").hidden = s.every;
    $("w-days").querySelectorAll("[data-day]").forEach(function (b) {
      b.setAttribute("aria-pressed", String(s.days.indexOf(+b.getAttribute("data-day")) >= 0));
    });
  }
  function drawReview() {
    var rows = [["Medicine", s.name], ["Amount", s.dose || "(not set)"],
      ["Time", s.times.slice(0, s.count).sort().map(fmt).join(", ")],
      ["Days", s.every ? "Every day" : s.days.slice().sort().map(function (d) { return DAY[d]; }).join(", ")]];
    rows.splice(2, 0, ["Pill type", diskText(s.kind)]);
    if (bins > 1) rows.push(["Bin", "Bin " + s.bin + (DISKS[s.kind] ? " (put the " + DISKS[s.kind].color + " disk in)" : "")]);
    var r = $("w-review");
    r.innerHTML = "";
    rows.forEach(function (row) {
      var p = document.createElement("p"), l = document.createElement("span"), v = document.createElement("b");
      l.className = "muted"; l.textContent = row[0] + ": "; v.textContent = row[1];
      p.appendChild(l); p.appendChild(v); r.appendChild(p);
    });
  }
  function diskText(k) {
    var d = DISKS[k];
    return d ? d.label + " (" + d.color + " disk)" : "(not set)";
  }
  function binFits(b) {               // a bin can hold only one disk size
    var u = USE[b];
    return !u || !u.type || u.type === s.kind;
  }
  function drawBins() {
    if (!binTouched && !binFits(s.bin)) {
      for (var b = 1; b <= bins; b++) if (binFits(b)) { s.bin = b; break; }
    }
    setPressed(sec("bin").querySelector("[data-pick]"), s.bin);
    var box = $("w-binuse");
    box.innerHTML = "";
    for (var i = 1; i <= bins; i++) {
      var u = USE[i], p = document.createElement("p");
      p.textContent = "Bin " + i + ": " + (u && u.type
        ? (DISKS[u.type] ? DISKS[u.type].color : "other") + " disk, for " + u.names.join(", ")
        : "empty");
      box.appendChild(p);
    }
    var tip = document.createElement("p"), b2 = document.createElement("b");
    tip.appendChild(document.createTextNode("This medicine needs the "));
    b2.textContent = DISKS[s.kind] ? DISKS[s.kind].color : "?";
    tip.appendChild(b2);
    tip.appendChild(document.createTextNode(" disk."));
    box.appendChild(tip);
  }
  function check() {
    var name = steps[at];
    if (name === "name") {
      s.name = $("w-name").value.trim();
      if (!s.name) return "Please type the name of the medicine.";
    }
    if (name === "dose") {
      var typed = $("w-dose").value.trim();
      if (typed) s.dose = typed;
      if (!s.dose) return "Please tap an amount, or type one.";
    }
    if (name.indexOf("time") === 0) {
      for (var j = 0; j < ti; j++)
        if (s.times[j] === s.times[ti]) return "That is the same time as dose " + (j + 1) + ". Please pick another time.";
    }
    if (name === "kind" && !s.kind) return "Please tap the kind of pill.";
    if (name === "days" && !s.every && !s.days.length) return "Please tap at least one day.";
    if (name === "bin" && !binFits(s.bin)) {
      var u = USE[s.bin];
      return "Bin " + s.bin + " has the " + (DISKS[u.type] ? DISKS[u.type].color : "other") +
        " disk for " + u.names.join(", ") + ". Please pick another bin.";
    }
    return "";
  }
  function save() {
    var f = $("w-form");
    f.innerHTML = "";
    function add(k, v) {
      var i = document.createElement("input");
      i.type = "hidden"; i.name = k; i.value = v; f.appendChild(i);
    }
    if (editing) add("id", JSON.parse(editing).id);
    add("name", s.name); add("dose", s.dose); add("bin", s.bin); add("pill_type", s.kind);
    for (var i = 0; i < s.count; i++) add("time" + (i + 1), s.times[i]);
    (s.every ? [0, 1, 2, 3, 4, 5, 6] : s.days).forEach(function (d) { add("days", d); });
    $("w-next").disabled = true;
    f.submit();
  }
  $("w-next").addEventListener("click", function () {
    var err = check();
    if (err) { $("w-err").textContent = err; return; }
    if (steps[at] === "review") { save(); return; }
    at++; show();
  });
  $("w-back").addEventListener("click", function () {
    if (at === 0) { location.href = "/"; return; }
    at--; show();
  });
  wiz.addEventListener("click", function (ev) {
    var b = ev.target.closest("button");
    if (!b) return;
    var t = s.times[ti], h = +t.slice(0, 2), m = +t.slice(3);
    var adj = b.getAttribute("data-adj");
    if (adj === "h+") return setTime(h + 1, m);
    if (adj === "h-") return setTime(h - 1, m);
    if (adj === "m+") return setTime(h, Math.floor(m / 5) * 5 + 5);
    if (adj === "m-") return setTime(h, Math.ceil(m / 5) * 5 - 5);
    var ap = b.getAttribute("data-ap");
    if (ap === "AM" && h >= 12) return setTime(h - 12, m);
    if (ap === "PM" && h < 12) return setTime(h + 12, m);
    if (ap) return;
    if (b.hasAttribute("data-day")) {
      var d = +b.getAttribute("data-day"), k = s.days.indexOf(d);
      if (k >= 0) s.days.splice(k, 1); else s.days.push(d);
      return drawDays();
    }
    var group = b.closest("[data-pick]");
    if (!group) return;
    var v = b.getAttribute("data-val"), kind = group.getAttribute("data-pick");
    if (kind === "dose") { s.dose = v; $("w-dose").value = ""; setPressed(group, v); kb.hidden = true; target = null; document.body.classList.remove("kb-open"); }
    if (kind === "count") { s.count = +v; s.times = DEFAULTS[s.count].slice(); build(); setPressed(group, v); $("stepcount").textContent = "Step " + (at + 1) + " of " + steps.length; }
    if (kind === "preset") { s.times[ti] = v; drawTime(); }
    if (kind === "every") { s.every = v === "1"; drawDays(); }
    if (kind === "kind") { s.kind = v; setPressed(group, v); }
    if (kind === "bin") { s.bin = +v; binTouched = true; drawBins(); }
    $("w-err").textContent = "";
  });
  $("w-dose").addEventListener("input", function () {
    s.dose = this.value.trim();
    setPressed(sec("dose").querySelector("[data-pick]"), "");
  });
  ["w-name", "w-dose"].forEach(function (id) {
    $(id).addEventListener("keydown", function (ev) { if (ev.key === "Enter") { ev.preventDefault(); $("w-next").click(); } });
  });
  // ---- built-in on-screen keyboard (the Pi's own keyboard is hidden in full-screen mode)
  var kb = $("kb"), target = null, shift = false;
  function kbBuild() {
    var rows = ["1234567890", "qwertyuiop", "asdfghjkl", "zxcvbnm"];
    var h = rows.map(function (r) {
      return '<div class="row">' + r.split("").map(function (c) {
        return '<button type="button" data-k="' + c + '">' + c + '</button>';
      }).join("") + '</div>';
    }).join("");
    h += '<div class="row"><button type="button" class="mid" data-k="shift">&#8679; ABC</button>' +
      '<button type="button" data-k="-">-</button><button type="button" data-k=".">.</button>' +
      '<button type="button" class="wide" data-k=" ">space</button>' +
      '<button type="button" class="mid" data-k="back">&#9003; Delete</button></div>';
    kb.innerHTML = h;
  }
  function capsNow() {
    return shift || (target && target.id === "w-name" && target.value.length === 0);
  }
  function kbCase() {
    var up = capsNow();
    kb.querySelectorAll("[data-k]").forEach(function (b) {
      var k = b.getAttribute("data-k");
      if (/^[a-z]$/.test(k)) b.textContent = up ? k.toUpperCase() : k;
    });
    kb.querySelector('[data-k="shift"]').classList.toggle("on", shift);
  }
  function showKeyboard(input) {
    target = input;
    kb.hidden = false;
    document.body.classList.add("kb-open");
    kbCase();
    setTimeout(function () { input.scrollIntoView({block: "nearest"}); }, 0);
  }
  function setKeyboard(step) {
    // name step: keyboard straight away; amount step: only once the "type the amount" box is tapped
    target = null;
    kb.hidden = true;
    document.body.classList.remove("kb-open");
    if (step === "name") showKeyboard($("w-name"));
  }
  $("w-dose").addEventListener("click", function () { showKeyboard(this); });
  $("w-dose").addEventListener("focus", function () { showKeyboard(this); });
  kb.addEventListener("click", function (ev) {
    var b = ev.target.closest("[data-k]");
    if (!b || !target) return;
    var k = b.getAttribute("data-k"), v = target.value;
    if (k === "shift") { shift = !shift; kbCase(); return; }
    if (k === "back") {
      v = v.slice(0, -1);
    } else if (v.length < target.maxLength) {
      v += capsNow() ? k.toUpperCase() : k;
      shift = false;
    }
    target.value = v;
    target.dispatchEvent(new Event("input"));
    $("w-err").textContent = "";
    kbCase();
  });
  kbBuild();
  build();
  show();
})();
"""

e = html.escape


def swatch(d):
    """A coloured dot matching a pill disk."""
    return f'<span class="swatch" style="background:{d["hex"]}"></span>'


def disk_html(kind):
    d = DISKS.get(kind)
    if not d:
        return "Pill type not set"
    return f'{swatch(d)}{d["label"]} &middot; {d["color"]} disk'


def fmt_days(days):
    if sorted(days) == list(range(7)):
        return "Every day"
    if sorted(days) == list(range(5)):
        return "Weekdays"
    return ", ".join(DAY_NAMES[d] for d in sorted(days))


def clock(dt):
    return dt.strftime("%I:%M %p").lstrip("0")


def next_dose(now):
    """The next scheduled dose after now, as (datetime, [meds]), or None."""
    with data_lock:
        items = [(m, t) for m in meds for t in m["times"]]
    for offset in range(8):
        day = (now + timedelta(days=offset)).date()
        best, due = None, []
        for m, t in items:
            if day.weekday() not in m["days"]:
                continue
            h, mi = map(int, t.split(":"))
            when = datetime(day.year, day.month, day.day, h, mi)
            if when <= now:
                continue
            if best is None or when < best:
                best, due = when, [m]
            elif when == best:
                due.append(m)
        if best:
            return best, due
    return None


def day_word(when, now):
    days = (when.date() - now.date()).days
    return "today" if days == 0 else "tomorrow" if days == 1 else f"on {when:%A}"


def event_button(event, label, cls="btn"):
    """A button that sends one FSM event."""
    return (f'<form method="post" action="/event"><input type="hidden" name="event" value="{event}">'
            f'<button class="{cls}">{label}</button></form>')


def page(title, body, msg="", top=True, footer="", script=""):
    head = (f'<header class="top"><a class="btn light home" href="/">&#8962; Back</a><h1>{e(title)}</h1></header>'
            if top else "")
    sim = "" if HARDWARE else '<p class="muted sim">Simulation mode: no GPIO, actions are printed in the terminal.</p>'
    if DEMO_MODE:
        sim += (f'<p class="muted sim">Demo mode: missed after {fmt_duration(ALERT_SECONDS)}, '
                f'result screen closes after {fmt_duration(OUTCOME_SECONDS)}.</p>')
    if sim:
        sim = f'<div class="simnote">{sim}</div>'   # small, in the corner: takes no room on the screen
    toast = f'<div class="toast" role="status">{e(msg)}</div>' if msg else ""
    extra = f"<script>{script}</script>" if script else ""
    return f"""<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{e(title)}</title><style>{CSS}</style></head><body data-version="{machine.version}">
{head}<main>{body}{sim}</main>{footer}{toast}
<div id="confirm"></div><script>{PAGE_JS}</script>{extra}</body></html>"""


def med_lines(pairs):
    out = []
    for m, t in pairs:
        dose = f" &mdash; {e(m['dose'])}" if m.get("dose") else ""
        where = f' <span class="muted">(bin {m["bin"]})</span>' if NUM_BINS > 1 else ""
        out.append(f'<p class="medline"><b>{e(m["name"])}</b>{dose}{where}</p>')
    return "".join(out)


# ---- one screen per state

def render_startup(msg=""):
    return page("Starting", '<div class="ov"><h2>Starting up&hellip;</h2>'
                '<p class="hint">Checking the dispenser and connecting the bracelet.</p></div>', msg, top=False)


def render_configure(msg=""):
    with data_lock:
        schedule = sorted(meds, key=lambda m: m["times"][0])
        loaded = device["pills_loaded"]
    cards = []
    for m in schedule:
        where = f" &middot; Bin {m['bin']}" if NUM_BINS > 1 else ""
        dose = f"<p>{e(m['dose'])}</p>" if m["dose"] else ""
        cards.append(f"""<section class="card med"><div class="info"><p class="name">{e(m['name'])}</p>{dose}
<p class="times">{' &middot; '.join(fmt_time(t) for t in m['times'])}</p>
<p class="muted">{disk_html(m.get('pill_type'))}</p>
<p class="muted">{fmt_days(m['days'])}{where}</p></div>
<div class="acts"><a class="btn light small" href="/add?id={m['id']}">&#9998; Edit</a>
<form method="post" action="/delete"><input type="hidden" name="id" value="{m['id']}">
<button type="button" class="btn redline small" data-confirm="Delete {e(m['name'])}?">Delete</button></form></div></section>""")
    if not cards:
        cards.append('<section class="card"><p class="empty">No medicines yet. Tap &ldquo;Add a medicine&rdquo; to start.</p></section>')
    buttons = '<a class="btn light" href="/add">&#43; Add a medicine</a>'
    if schedule:
        buttons += event_button("save", "Save and load pills &rarr;")
    if schedule and loaded:
        buttons += event_button("cancel", "Cancel", "btn light")
    body = "<h2>Your medicines</h2>" + "".join(cards)
    return page("Set up medicines", body, msg, top=False, footer=f'<footer class="bar">{buttons}</footer>')


# Two pages inside the LOAD_PILLS state (switched in the browser, so the FSM is unchanged):
#   1. put the coloured disk in each bin  -> Next
#   2. pour the pills into each bin       -> Done, lid is closed  (sends load_done)
LOAD_JS = """
(function () {
  var pages = document.querySelectorAll("[data-load]");
  function go(n) {
    pages.forEach(function (p) { p.hidden = p.getAttribute("data-load") !== String(n); });
    document.querySelector("main").scrollTop = 0;
  }
  document.addEventListener("click", function (ev) {
    var b = ev.target.closest("[data-go]");
    if (b) go(b.getAttribute("data-go"));
  });
  go(1);
})();
"""


def render_load(msg=""):
    """Loading, page 1: which coloured disk goes in each bin. Page 2: which
    pills to pour into each bin, then Done."""
    with data_lock:
        by_bin = {}
        for m in meds:
            by_bin.setdefault(m["bin"], []).append(m)
    disk_cards, pill_cards = [], []
    for b in sorted(by_bin):
        group = by_bin[b]
        d = DISKS.get(group[0].get("pill_type"))
        if d:
            disk = (f'<p class="disk">{swatch(d)}<b>{d["color"].upper()}</b> disk</p>'
                    f'<p class="muted">(the disk for {d["plural"]})</p>')
        else:
            disk = '<p class="disk">Pill type not set</p>'
        disk_cards.append(f'<section class="card load"><p class="binname">Bin {b}</p>{disk}</section>')
        names = "".join(f'<p class="medline"><b>{e(m["name"])}</b></p>' for m in group)
        pill_cards.append(f'<section class="card load"><p class="binname">Bin {b}</p>{names}</section>')
    disk_html_cards, pill_html_cards = "".join(disk_cards), "".join(pill_cards)
    lid = "" if lid_switch is None else '<p class="hint">Close the lid before tapping Done.</p>'
    body = f"""<div class="ov" data-load="1"><p class="step-count">Step 1 of 2</p><h2>Put the coloured disk in each bin</h2>
<div class="loadgrid">{disk_html_cards}</div></div>
<div class="ov" data-load="2" hidden><p class="step-count">Step 2 of 2</p><h2>Pour the pills into each bin</h2>
<div class="loadgrid">{pill_html_cards}</div>{lid}</div>"""
    footer = f"""<footer class="wiz-nav" data-load="1"><span></span>
<button type="button" class="btn" data-go="2">Next &rarr;</button></footer>
<footer class="wiz-nav" data-load="2" hidden><button type="button" class="btn light" data-go="1">&larr; Back</button>
{event_button("load_done", "&#10003; Done, lid is closed")}</footer>"""
    return page("Load pills", body, msg, top=False, footer=footer, script=LOAD_JS)


def render_idle(msg=""):
    now = datetime.now()
    nd = next_dose(now)
    if nd:
        when, due = nd
        names = " and ".join(e(m["name"]) for m in due)
        dose = f'<p class="muted">{e(due[0]["dose"])}</p>' if len(due) == 1 and due[0]["dose"] else ""
        nxt = f"""<section class="card next"><p class="muted">Next medicine</p><p class="big">{names}</p>{dose}
<p class="when">{clock(when)} {day_word(when, now)}</p></section>"""
    else:
        nxt = '<section class="card next"><p class="big">No doses scheduled</p></section>'
    body = f"""<div class="homegrid"><div class="card"><div class="clock" id="clock">{clock(now)}</div>
<div class="date" id="date">{now:%A, %B} {now.day}</div></div>{nxt}</div>
<nav class="menu">{event_button("edit", "Change medicines or refill", "btn light")}
<a class="btn light" href="/history">History</a></nav>"""
    return page("Medication Schedule", body, msg, top=False)


def render_alerting(msg=""):
    pairs = machine.alert_meds()
    word = "it" if len(pairs) == 1 else "them"
    left = machine.seconds_left()
    left_text = f"{math.ceil(left / 60)} min" if left >= 60 else f"{math.ceil(left)} s"
    body = f"""<div class="ov ov-alert" role="alert"><div class="icon">&#9888;</div>
<h2>Time to take your medicine</h2><div>{med_lines(pairs)}</div>
{event_button("dispense", f"Dispense {word}", "btn red")}
<p class="hint">Or press the button on the dispenser. About {left_text} left.</p></div>"""
    return page("Medicine time", body, msg, top=False)


def render_dispensing(msg=""):
    return page("Dispensing", '<div class="ov ov-ok"><h2>Dispensing&hellip;</h2>'
                '<p class="hint">Please wait for your pills.</p></div>', msg, top=False)


def render_outcome(msg=""):
    o = machine.outcome or {"event": "taken", "meds": [], "at": datetime.now()}
    names = " and ".join(e(n) for n in o["meds"]) or "Your medicine"
    where = " and ".join(f"bin {b}" for b in o.get("bins", [])) or "the bin"
    if o["event"] == "taken":
        body = f"""<div class="ov ov-ok" role="status"><div class="icon">&#10003;</div><h2>Thank you!</h2>
<p class="medline"><b>{names}</b> dispensed at {clock(o['at'])}.</p>{event_button("ok", "OK")}</div>"""
    elif o.get("no_pill"):
        body = f"""<div class="ov ov-miss" role="status"><div class="icon">!</div><h2>No pill came out</h2>
<p class="medline">The dispenser tried {MAX_DISPENSE_TRIES} times for <b>{names}</b>.</p>
<p class="hint">Please check that there are pills in {where}.</p>
{event_button("ok", "OK")}</div>"""
    else:
        body = f"""<div class="ov ov-miss" role="status"><div class="icon">!</div><h2>Medicine missed</h2>
<p class="medline"><b>{names}</b> was not dispensed. The pills are still in the dispenser.</p>
{event_button("ok", "OK")}</div>"""
    return page("Result", body, msg, top=False)


SCREENS = {S.STARTUP: render_startup, S.CONFIGURE: render_configure, S.LOAD_PILLS: render_load,
           S.IDLE: render_idle, S.ALERTING: render_alerting, S.DISPENSING: render_dispensing,
           S.TAKEN: render_outcome, S.MISSED: render_outcome}


def render_add(med=None):
    def choice(val, label):
        return f'<button type="button" class="btn light" data-val="{e(val)}">{label}</button>'

    doses = "".join(choice(v, v) for v in ["1 pill", "2 pills", "Half a pill", "1 spoonful"])
    counts = "".join(choice(str(n), f"{n} time{'s' if n > 1 else ''}") for n in range(1, MAX_TIMES + 1))
    presets = "".join(choice(v, f"{label}<br>{fmt_time(v)}") for v, label in
                      [("08:00", "Morning"), ("12:00", "Noon"), ("18:00", "Evening"), ("21:00", "Bedtime")])
    days = "".join(f'<button type="button" class="btn light" data-day="{i}">{d}</button>'
                   for i, d in enumerate(DAY_NAMES))
    bins = "".join(choice(str(b), f"Bin {b}") for b in range(1, NUM_BINS + 1))
    kinds = "".join(choice(k, f'<span>{swatch(d)}{d["label"]}<br><small>{d["color"].capitalize()} disk</small></span>')
                    for k, d in DISKS.items())
    bin_step = (f"""<section class="step" data-step="bin"><h2>Which bin is it in?</h2>
<div class="choices" data-pick="bin">{bins}</div><div class="muted" id="w-binuse"></div></section>""" if NUM_BINS > 1 else "")
    med_attr = f' data-med="{e(json.dumps(med))}"' if med else ""
    use = {}                                   # which disk each bin already holds (other medicines)
    with data_lock:
        for x in meds:
            if med and x["id"] == med["id"]:
                continue
            u = use.setdefault(str(x["bin"]), {"type": x.get("pill_type"), "names": []})
            u["names"].append(x["name"])
    med_attr += f' data-disks="{e(json.dumps(DISKS))}" data-binuse="{e(json.dumps(use))}"'
    body = f"""<div id="wizard" data-bins="{NUM_BINS}"{med_attr}>
<p class="step-count" id="stepcount"></p>
<section class="step" data-step="name"><h2>What is the medicine called?</h2>
<input class="big-input" id="w-name" maxlength="60" autocomplete="off" inputmode="none" placeholder="Type the name here"></section>
<section class="step" data-step="dose"><h2>How much do you take each time?</h2>
<div class="choices" data-pick="dose">{doses}</div>
<input class="big-input" id="w-dose" maxlength="40" autocomplete="off" inputmode="none" placeholder="Or type the amount"></section>
<section class="step" data-step="kind"><h2>What kind of pill is it?</h2>
<p class="muted">This picks the coloured disk that goes in the bin.</p>
<div class="choices" data-pick="kind">{kinds}</div></section>
<section class="step" data-step="count"><h2>How many times a day?</h2>
<div class="choices" data-pick="count">{counts}</div></section>
<section class="step" data-step="time"><h2 id="w-time-title">What time?</h2>
<div class="timegrid"><div class="choices presets" data-pick="preset">{presets}</div>
<div class="timeset">
<div class="spin"><button type="button" class="btn light" data-adj="h+" aria-label="Later hour">+</button>
<div class="val" id="w-h">8</div><button type="button" class="btn light" data-adj="h-" aria-label="Earlier hour">&minus;</button></div>
<div class="colon">:</div>
<div class="spin"><button type="button" class="btn light" data-adj="m+" aria-label="Later minutes">+</button>
<div class="val" id="w-m">00</div><button type="button" class="btn light" data-adj="m-" aria-label="Earlier minutes">&minus;</button></div>
<div class="ampm" id="w-ampm"><button type="button" class="btn light" data-ap="AM" data-val="AM">AM</button>
<button type="button" class="btn light" data-ap="PM" data-val="PM">PM</button></div>
</div></div></section>
<section class="step" data-step="days"><h2>Which days?</h2>
<div class="choices" data-pick="every">{choice("1", "Every day")}{choice("0", "Only some days")}</div>
<div class="choices days" id="w-days" hidden>{days}</div></section>
{bin_step}
<section class="step" data-step="review"><h2>Is this right?</h2>
<div class="card review" id="w-review"></div>
<p class="muted">Tap Back to change something, or Save to add it.</p></section>
<p class="err" id="w-err" role="alert"></p>
</div>
<form id="w-form" method="post" action="/add" hidden></form>"""
    footer = """<div class="kb" id="kb" hidden></div><footer class="wiz-nav"><button type="button" class="btn light" id="w-back">Cancel</button>
<button type="button" class="btn" id="w-next">Next &rarr;</button></footer>"""
    return page("Edit medicine" if med else "Add a medicine", body, top=False, footer=footer, script=WIZARD_JS)


def render_history(msg=""):
    labels = {"taken": "&#10003; Taken", "missed": "&#10007; Missed", "alert": "Reminder"}
    with data_lock:
        history = list(reversed(dose_log[-30:]))
    rows = []
    for h in history:
        try:
            dt = datetime.strptime(h["time"], "%Y-%m-%d %H:%M:%S")
            when = f"{dt:%a %b} {dt.day}, {clock(dt)}"
        except ValueError:
            when = e(h["time"])
        dose = f" &mdash; {e(h['dose'])}" if h.get("dose") else ""
        ev = h["event"] if h["event"] in labels else "alert"
        rows.append(f"""<section class="card hrow"><span class="ev ev-{ev}">{labels[ev]}</span>
<div><b>{e(h['med'])}</b>{dose}<p class="muted">{when}</p></div></section>""")
    if not rows:
        rows.append('<section class="card"><p class="empty">Reminders, doses taken and missed doses will show here.</p></section>')
    return page("History", "".join(rows), msg)


TIME_RE = re.compile(r"^([01]\d|2[0-3]):[0-5]\d$")
UI_EVENTS = {"save", "cancel", "load_done", "edit", "dispense", "ok"}  # events the screen may send
REJECTED = {  # shown when the current state's guard refuses the event
    "save": "Please add at least one medicine first.",
    "cancel": "Please finish setting up and load the pills first.",
    "load_done": "Please close the lid, then tap Done.",
}


class Handler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    def send_body(self, body, ctype="text/html; charset=utf-8", status=200):
        data = body.encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def redirect(self, msg="", to="/"):
        self.send_response(303)
        self.send_header("Location", to + ("?msg=" + quote(msg) if msg else ""))
        self.end_headers()

    def do_GET(self):
        url = urlparse(self.path)
        msg = parse_qs(url.query).get("msg", [""])[0][:200]
        if url.path == "/state":
            st = machine.state
            self.send_body(json.dumps({"state": st.name if st else None,
                                       "number": st.value if st else None,
                                       "version": machine.version}), "application/json")
        elif url.path == "/":
            self.send_body(SCREENS.get(machine.state, render_startup)(msg))
        elif url.path == "/add" and machine.state is S.CONFIGURE:
            med_id = parse_qs(url.query).get("id", [""])[0]
            with data_lock:
                med = find_med(med_id) if med_id else None
            if med_id and med is None:
                return self.redirect("That medicine no longer exists.")
            self.send_body(render_add(med))
        elif url.path == "/history":
            self.send_body(render_history(msg))
        else:
            self.redirect()

    def do_POST(self):
        length = min(int(self.headers.get("Content-Length") or 0), 10_000)
        form = parse_qs(self.rfile.read(length).decode("utf-8", "replace"), keep_blank_values=True)

        def field(key):
            return form.get(key, [""])[0].strip()

        path = urlparse(self.path).path

        if path == "/event":
            ev = field("event")
            if ev in UI_EVENTS and not machine.send(ev, {"via": "screen"}):
                return self.redirect(REJECTED.get(ev, ""))
            return self.redirect()

        if path == "/add":
            name, dose = field("name")[:60], field("dose")[:40]
            raw_times = [t for t in (field(f"time{i}") for i in range(1, MAX_TIMES + 1)) if t]
            try:
                bin_no = int(field("bin") or 1)
                days = sorted({int(d) for d in form.get("days", []) if 0 <= int(d) <= 6})
            except ValueError:
                return self.redirect("Something wasn't valid. Please try again.")
            if not name:
                return self.redirect("Please enter a medicine name.")
            if not raw_times or not all(TIME_RE.match(t) for t in raw_times):
                return self.redirect("Please pick at least one time.")
            if not 1 <= bin_no <= NUM_BINS:
                return self.redirect("Please pick a bin.")
            pill_type = field("pill_type")
            if pill_type not in DISKS:
                return self.redirect("Please pick the kind of pill.")
            with data_lock:                    # one disk size per bin
                clash = next((x for x in meds if x["bin"] == bin_no and x["id"] != field("id")
                              and x.get("pill_type") != pill_type), None)
            if clash:
                color = DISKS.get(clash.get("pill_type"), {}).get("color", "other")
                return self.redirect(f"Bin {bin_no} holds the {color} disk for {clash['name']}. "
                                     "Please pick another bin.")
            if not days:
                return self.redirect("Please pick at least one day.")
            times = sorted(set(raw_times))
            med = {"id": uuid.uuid4().hex[:8], "name": name, "dose": dose,
                   "times": times, "days": days, "bin": bin_no, "pill_type": pill_type}
            edit_id = field("id")
            if edit_id:
                med["id"] = edit_id
                if not machine.send("edit_med", med):
                    return self.redirect("That medicine could not be updated.")
                return self.redirect(f"Updated {name}: {', '.join(fmt_time(t) for t in times)}.")
            if not machine.send("add_med", med):
                return self.redirect("Medicines can only be changed on the setup screen.")
            return self.redirect(f"Added {name} at {', '.join(fmt_time(t) for t in times)}.")

        if path == "/delete":
            machine.send("delete_med", field("id"))
            return self.redirect()

        self.redirect()


BROWSER_FLAGS = [
    "--kiosk", "--noerrdialogs", "--disable-infobars", "--no-first-run",
    "--disable-session-crashed-bubble", "--password-store=basic",
    "--check-for-update-interval=31536000", "--ozone-platform-hint=auto",
    "--enable-wayland-ime",                   # lets the on-screen keyboard type into the page
    "--user-data-dir=/tmp/med-dispenser-kiosk",  # separate window even if Chromium is already open
]


def open_screen():
    """Open the page full-screen on the Pi's touchscreen. Works when started from
    PuTTY too: it finds the desktop session of the same user."""
    browser = shutil.which("chromium-browser") or shutil.which("chromium")
    if not browser:
        print("Chromium not found; open http://localhost:%d on the screen yourself." % PORT)
        return None
    env = os.environ.copy()
    env.setdefault("XDG_RUNTIME_DIR", f"/run/user/{os.getuid()}")
    if "WAYLAND_DISPLAY" not in env:
        for name in ("wayland-0", "wayland-1"):
            if os.path.exists(os.path.join(env["XDG_RUNTIME_DIR"], name)):
                env["WAYLAND_DISPLAY"] = name
                break
    env.setdefault("DISPLAY", ":0")
    print(f"Opening http://localhost:{PORT} on the touchscreen")
    return subprocess.Popen([browser, *BROWSER_FLAGS, f"http://localhost:{PORT}"], env=env,
                            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def alert_test(alert_seconds=10):
    """Run the lights and sounds the dispenser uses, without the state machine."""
    print("LED strip: " + ("ready" if strip.pixels is not None
                           else "NOT available - see the 'LED strip not available' message above"))
    print("Speaker:   " + (f"aplay found ({APLAY})" if APLAY else "aplay NOT found - sounds are only printed"))
    setup_sounds()

    def chime(name):
        p = play(name)
        if p is not None:
            try:
                p.wait(5)
            except subprocess.TimeoutExpired:
                stop_sound()

    try:
        print(f"1/3 ALERT: {STATE_LIGHTS[S.ALERTING][:2]} + alert chime for {alert_seconds} s")
        strip.set(*STATE_LIGHTS[S.ALERTING])
        end = time.monotonic() + alert_seconds
        while time.monotonic() < end:
            chime("alert")
            time.sleep(1)
        print(f"2/3 TAKEN: {STATE_LIGHTS[S.TAKEN][:2]} + taken chime")
        strip.set(*STATE_LIGHTS[S.TAKEN])
        chime("taken")
        time.sleep(2)
        print(f"3/3 MISSED: {STATE_LIGHTS[S.MISSED][:2]} + missed chime")
        strip.set(*STATE_LIGHTS[S.MISSED])
        chime("missed")
        time.sleep(4)
    finally:
        strip.close()
        stop_sound()
        print("Alert test done; strip off.")


COLOR_TEST = [  # (name, pattern, colour, level): the state lights plus a few alternatives
    ("blue, dim  <- SETUP / LOADING", "solid", BLUE, 0.3),
    ("blue / green alternating  <- ALERTING", "alternate", (BLUE, GREEN), 1.0),
    ("blue, bright  <- DISPENSING", "solid", BLUE, 1.0),
    ("green, solid  <- TAKEN", "solid", GREEN, 1.0),
    ("blue, slow pulse  <- MISSED", "pulse", BLUE, 1.0),
    ("alternative alert: blue fast flash", "flash", BLUE, 1.0),
    ("alternative missed: green slow pulse", "pulse", GREEN, 1.0),
]


def color_test():
    """Show each candidate colour on the strip so it can be judged through the housing."""
    lit = len(range(0, STRIP_NUM_LEDS, STRIP_EVERY))
    print(f"Colour test: {lit} of {STRIP_NUM_LEDS} LEDs lit, budget {STRIP_MAX_MA} mA.")
    if strip.pixels is None:
        print("LED strip NOT available - colours are only printed.")
    try:
        for n, (name, pattern, color, level) in enumerate(COLOR_TEST, 1):
            strip.set(pattern, color, level)
            print(f"\n{n}/{len(COLOR_TEST)}  {name}")
            first = color[0] if pattern == "alternate" else color
            print(f"     RGB {color}, {strip_scale(first) * level * 100:.0f}% brightness, "
                  f"~{strip_ma(first, level):.0f} mA")
            if input("     Enter = next, q = quit: ").strip().lower() == "q":
                break
    except (KeyboardInterrupt, EOFError):
        print()
    finally:
        strip.close()
        print("Colour test done; strip off.")


def shutdown_motor():
    motor_off()
    if chip is not None:
        for p in MOTOR_PINS:
            lgpio.gpio_free(chip, p)
        lgpio.gpiochip_close(chip)

# ---------------------------------------------------------------- dispenser cycle test (--dispense)
CYCLE_TEST_CYCLES = 200            # default number of cycles for --dispense (change with --cycles N)


def arg_value(flag, default):
    """Whole-number value after a command-line flag, e.g. --cycles 50."""
    args = sys.argv[1:]
    if flag in args:
        i = args.index(flag)
        try:
            return int(args[i + 1])
        except (IndexError, ValueError):
            print(f"{flag} needs a whole number after it; using {default}.")
    return default


def cycle_test(total, pins=None):
    """Dispensing mechanism cycle test.

    Each cycle: wait for the dispense button (or Enter in the terminal), turn the
    wheel one full turn forward, then ask the tester
    whether it worked (s / f, plus an optional note on failures). Every cycle is
    written to a CSV next to this file as soon as it is answered, so nothing is
    lost if the test is stopped part way. q + Enter at any prompt (or Ctrl+C) stops early.
    pins: the motors to turn each cycle (default: all, one after the other)."""
    pins = pins or MOTOR_PINS
    inputs = queue.Queue()             # ("key", text) from the terminal, ("button", "") from GPIO
    closed = threading.Event()         # terminal closed: stop the test

    def read_keyboard():
        for line in sys.stdin:
            inputs.put(("key", line.strip().lower()))
        closed.set()

    threading.Thread(target=read_keyboard, daemon=True).start()
    if button is not None:
        button.when_pressed = lambda: inputs.put(("button", ""))

    def next_input():
        while True:                    # short timeout so Ctrl+C is never blocked
            try:
                return inputs.get(timeout=0.5)
            except queue.Empty:
                if closed.is_set():
                    return ("key", "q")

    def drain():
        """Throw away presses / keys made while the motor was turning."""
        while not inputs.empty():
            inputs.get_nowait()

    def wait_for_trigger(n):
        drain()
        how = "press the dispense button or Enter" if button is not None else "press Enter"
        print(f"\nCycle {n}/{total}: {how} to dispense (q + Enter to stop).")
        while True:
            kind, text = next_input()
            if kind == "button":
                return "button"
            if text == "q":
                return None
            if text == "":
                return "keyboard"
            print("  Press Enter (or the button) to dispense, or q + Enter to stop.")

    def ask(prompt, valid=None):
        """Read one typed answer; button presses are ignored here."""
        drain()
        print(prompt, end="", flush=True)
        while True:
            kind, text = next_input()
            if kind == "button":
                continue
            if valid is None or text in valid:
                return text
            print(prompt, end="", flush=True)

    path = os.path.join(HERE, f"cycle_test_{datetime.now():%Y%m%d_%H%M%S}.csv")
    done = passed = 0
    print(f"Cycle test: {total} cycles on motor GPIO{', GPIO'.join(map(str, pins))}, "
          f"one full turn each ({MOTOR_TURN_SECONDS} s at {MOTOR_RUN_PULSE} us).")
    print(f"Results file: {path}")
    with open(path, "w", newline="") as f:
        out = csv.writer(f)
        out.writerow(["cycle", "time", "trigger", "result", "motor_s", "note"])
        f.flush()
        try:
            for n in range(1, total + 1):
                trigger = wait_for_trigger(n)
                if trigger is None:
                    break
                print(f"  Dispensing (via {trigger})...")
                start = time.monotonic()
                with _motor_lock:
                    for pin in pins:           # motor 1, then motor 2, never together
                        print(f"  Motor GPIO{pin}...")
                        turn_once(pin)
                motor_s = time.monotonic() - start
                answer = ask("  Result? s = success, f = failure, q = stop (this cycle not recorded): ",
                             {"s", "f", "q"})
                if answer == "q":
                    print("  Cycle not recorded.")
                    break
                result = "success" if answer == "s" else "failure"
                note = ask("  What happened? (e.g. 0 pills, 2 pills, jam; Enter to skip): ") \
                    if result == "failure" else ""
                out.writerow([n, f"{datetime.now():%Y-%m-%d %H:%M:%S}", trigger, result,
                              f"{motor_s:.1f}", note])
                f.flush()
                os.fsync(f.fileno())   # saved to the SD card right away
                done += 1
                passed += result == "success"
                print(f"  Saved. {passed}/{done} successful so far.")
        except KeyboardInterrupt:
            print("\nStopped with Ctrl+C.")
        finally:
            if button is not None:
                button.when_pressed = None

    print(f"\n==== Cycle test summary: {done} of {total} cycles recorded ====")
    if done:
        print(f"Success: {passed}  Failure: {done - passed}  Success rate: {100 * passed / done:.1f}%")
    print(f"Results saved to {path}")

# ---------------------------------------------------------------- motor calibration (--calibrate)
CALIBRATE_SECONDS = 60             # how long --calibrate runs the motor


def calibrate(seconds=CALIBRATE_SECONDS, pin=MOTOR_PIN):
    """Run at MOTOR_RUN_PULSE for a fixed time so the full turns can be counted,
    then work out MOTOR_TURN_SECONDS from the count."""
    print(f"Calibration: motor GPIO{pin} at {MOTOR_RUN_PULSE} us for {seconds} s.")
    print("Put a tape mark on the wheel and count the FULL turns (estimate the last part, e.g. 5.5).")
    input("Press Enter to start...")
    try:
        if chip is None:
            print(f"[sim] motor GPIO{pin} at {MOTOR_RUN_PULSE} us")
        else:
            set_pulse(MOTOR_RUN_PULSE, pin)
        end = time.monotonic() + seconds
        while (left := end - time.monotonic()) > 0:
            print(f"  {math.ceil(left):3d} s left", end="\r", flush=True)
            time.sleep(min(1, left))
    except KeyboardInterrupt:
        print("\nStopped early with Ctrl+C; the count would be wrong, so no result.")
        return
    finally:
        motor_off()                    # cut the signal straight away (no stop pulse)
    print("\nMotor off.")
    while True:
        text = input("How many turns did you count? (e.g. 5.5, Enter to skip): ").strip()
        if not text:
            return
        try:
            turns = float(text)
            if turns > 0:
                break
        except ValueError:
            pass
        print("  Please type a number greater than 0.")
    per_turn = seconds / turns
    print(f"{turns:g} turns in {seconds} s = {per_turn:.2f} s per turn.")
    print(f"Set MOTOR_TURN_SECONDS = {per_turn:.2f}   (currently {MOTOR_TURN_SECONDS})")


def flag_value(flag):
    """None if the flag isn't given, else the word after it ("" if none)."""
    args = sys.argv[1:]
    if flag not in args:
        return None
    i = args.index(flag)
    return args[i + 1] if i + 1 < len(args) and not args[i + 1].startswith("--") else ""


def sensor_test(arg=""):
    """Check the IR break-beam sensors: does each one see a pill fall?
        --sensor        turn each bin once and report which sensor(s) tripped
        --sensor 2      bin 2 only
        --sensor watch  no motor: drop pills through by hand, Ctrl+C to stop"""
    if not pill_sensors:
        print("Pill sensors not available (no GPIO); nothing to test.")
        return
    print("Sensors at rest (nothing falling):")
    for pin, s in pill_sensors.items():
        if s.is_active:
            print(f"  GPIO{pin}: BEAM BROKEN - not lined up, not powered, or something is in the beam. "
                  "It can't see a pill until this reads OK.")
        else:
            print(f"  GPIO{pin}: beam OK")

    if arg == "watch":
        print("\nWatching both sensors. Drop pills through the chute by hand; Ctrl+C to stop.")
        start = sensor_snapshot()
        try:
            while True:
                time.sleep(0.2)
        except KeyboardInterrupt:
            pass
        end = sensor_snapshot()
        print()
        for pin in PILL_SENSOR_PINS:
            print(f"  GPIO{pin}: {end[pin] - start[pin]} beam break(s)")
        return

    if arg and not arg.isdigit():
        print("Usage: --sensor | --sensor <bin number> | --sensor watch")
        return
    bins = [int(arg)] if arg else sorted(BIN_MOTORS)
    results = {}
    try:
        for b in bins:
            if b not in BIN_MOTORS:
                print(f"There is no bin {b} (bins: {', '.join(str(n) for n in sorted(BIN_MOTORS))}).")
                continue
            input(f"\nPut a few pills in bin {b}, then press Enter to turn it once... ")
            before = sensor_snapshot()
            with _motor_lock:
                turn_once(BIN_MOTORS[b])
            time.sleep(PILL_FALL_SECONDS)      # let a late pill finish falling
            after = sensor_snapshot()
            hits = {pin: after[pin] - before[pin] for pin in PILL_SENSOR_PINS}
            for pin, n in hits.items():
                print(f"  GPIO{pin}: {'saw it' if n else 'saw NOTHING'} ({n} beam break(s))")
            seen = [f"GPIO{pin}" for pin, n in hits.items() if n]
            if len(seen) == len(hits):
                verdict = "all sensors saw the pill"
            elif seen:
                verdict = f"only {', '.join(seen)} saw it"
            else:
                verdict = "NO sensor saw anything (no pill came out, or it fell outside the beams)"
            results[b] = verdict
            print(f"  -> bin {b}: {verdict}")
    except (KeyboardInterrupt, EOFError):
        print("\nStopped.")
    if results:
        print("\nSummary:")
        for b, verdict in results.items():
            print(f"  bin {b}: {verdict}")


def main():
    global meds, dose_log, device, DEMO_MODE, ALERT_SECONDS, OUTCOME_SECONDS
    if "--demo" in sys.argv[1:]:
        DEMO_MODE = True
    if DEMO_MODE:
        ALERT_SECONDS, OUTCOME_SECONDS = DEMO_ALERT_SECONDS, DEMO_OUTCOME_SECONDS
        print(f"DEMO MODE: missed after {fmt_duration(ALERT_SECONDS)}, "
              f"result screen closes after {fmt_duration(OUTCOME_SECONDS)}.")
    if "--stop" in sys.argv[1:]:
        shutdown_motor()
        return
    disp_arg = flag_value("--dispense")
    if disp_arg is not None:                   # dispensing mechanism cycle test
        if disp_arg and (not disp_arg.isdigit() or int(disp_arg) not in BIN_MOTORS):
            print(f"Usage: --dispense [bin], bins: {', '.join(map(str, sorted(BIN_MOTORS)))}")
            shutdown_motor()
            return
        pins = [BIN_MOTORS[int(disp_arg)]] if disp_arg else None
        try:
            cycle_test(arg_value("--cycles", CYCLE_TEST_CYCLES), pins)
        finally:
            shutdown_motor()
        return
    sensor_arg = flag_value("--sensor")
    if sensor_arg is not None:                 # IR sensor test (both sensors)
        try:
            sensor_test(sensor_arg)
        finally:
            shutdown_motor()
        return
    cal_arg = flag_value("--calibrate")
    if cal_arg is not None:                    # count turns at MOTOR_RUN_PULSE for 1 min
        try:
            calibrate(pin=BIN_MOTORS.get(int(cal_arg) if cal_arg.isdigit() else 1, MOTOR_PIN))
        finally:
            shutdown_motor()
        return
    if "--color-test" in sys.argv[1:]:         # LED colours through the housing
        color_test()
        return
    if "--alert-test" in sys.argv[1:]:         # LED strip + speaker test
        alert_test()
        return
    if "--buzz" in sys.argv[1:]:               # bracelet test: each pattern once
        if bracelet.pair():
            for pattern in ("pulse", "short", "long"):
                print(f"[bracelet] test: {pattern}")
                bracelet.buzz(pattern)
                time.sleep(2.5)
        bracelet.close()
        return
    meds = load_json(SCHEDULE_FILE, [])
    for m in meds:  # upgrade entries saved by earlier versions of this file
        if "times" not in m:
            m["times"] = [m.pop("time")]
        if "bin" not in m:
            m.pop("slot", None)
            m["bin"] = 1
        if "pill_type" not in m:               # saved before pill disks existed
            m["pill_type"] = "round"
    dose_log = load_json(LOG_FILE, [])
    device = load_json(DEVICE_FILE, {"pills_loaded": bool(meds)})
    if button is not None:
        button.when_pressed = lambda: machine.post("dispense", {"via": "button"})
    if not APLAY:
        print("aplay not found; sounds are printed instead of played.")
    threading.Thread(target=machine.run, daemon=True).start()
    threading.Thread(target=notify_loop, daemon=True).start()
    server = ThreadingHTTPServer(("0.0.0.0", PORT), Handler)
    print(f"Medication dispenser running on port {PORT}. Ctrl+C to stop.")
    print(f"Loaded {len(meds)} medication(s) from {SCHEDULE_FILE}")
    kiosk = open_screen() if KIOSK and "--no-kiosk" not in sys.argv[1:] else None
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        if kiosk is not None:
            kiosk.terminate()
        bracelet.close()
        strip.close()
        stop_sound()
        shutdown_motor()
        print("Stopped.")


if __name__ == "__main__":
    main()
