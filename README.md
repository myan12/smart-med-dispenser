# Smart Medication Dispenser

Senior design project: a medication reminder and dispenser for older adults,
run by a Raspberry Pi 4B with a Touch Display 2, two pill bins, IR pill
sensors, an LED strip, a speaker and a haptic alert bracelet.

| File | What it is |
|---|---|
| `fsm_med_server.py` | Main program on the Pi: finite state machine, touchscreen interface, motors, sensors, LEDs, sound |
| `bracelet_ble/bracelet_ble.ino` | Bracelet firmware (Seeed XIAO + DRV2605L), talks to the Pi over Bluetooth LE |

## Run (on the Pi)

    python3 fsm_med_server.py            # normal: server + full-screen touchscreen
    python3 fsm_med_server.py --no-kiosk # server only

Test flags: `--dispense [bin]`, `--calibrate [bin]`, `--sensor [bin|watch]`,
`--color-test`, `--alert-test`, `--buzz`, `--stop`. See the top of
`fsm_med_server.py` for details and the pin list.
