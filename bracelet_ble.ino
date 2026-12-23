// Haptic alert bracelet for the Smart Medication Dispenser.
//
// Board:   Seeed Studio XIAO (nRF52840 with the "Seeed nRF52 mbed-enabled" core,
//          or ESP32-C3 / ESP32-S3)
// Driver:  DRV2605L haptic driver on I2C (XIAO D4 = SDA, D5 = SCL, 3V3, GND)
// Motor:   coin (ERM) vibration motor on the DRV2605L's OUT+ / OUT-
// Libraries (Arduino Library Manager): ArduinoBLE, Adafruit DRV2605
//
// The Pi (fsm_med_server.py) connects and writes ONE byte to the command
// characteristic. Name, UUIDs and numbers must match BRACELET_* in the Python file.
//   0 stop     motor off now
//   1 pulse    alerting: three strong buzzes (the Pi repeats this every few seconds)
//   2 short    dose taken: two quick clicks
//   3 long     dose missed: one long buzz

#include <ArduinoBLE.h>
#include <Wire.h>
#include <Adafruit_DRV2605.h>

const char *DEVICE_NAME = "MedBracelet";
BLEService braceletService("7a1c0001-3b5e-4c2a-9f61-2d8b6e4a1c00");
BLEByteCharacteristic commandChar("7a1c0002-3b5e-4c2a-9f61-2d8b6e4a1c00",
                                  BLEWrite | BLEWriteWithoutResponse);

Adafruit_DRV2605 drv;

// ---- status LED (XIAO user LED is active-LOW: LOW = on)
//   slow blink  = advertising, waiting for the Pi
//   solid on    = connected to the Pi
//   fast blink  = error (DRV2605L or BLE failed to start; see Serial Monitor)
// The XIAO ESP32-C3 has no user LED, so this does nothing there.
bool connected = false;

void led(bool on) {
#ifdef LED_BUILTIN
  digitalWrite(LED_BUILTIN, on ? LOW : HIGH);
#endif
}

void fail(const char *msg) {           // print the error and blink fast forever
  Serial.println(msg);
  while (true) {
    led(true);  delay(100);
    led(false); delay(100);
  }
}

// DRV2605L ROM effect numbers (library 1, ERM). A value with bit 7 set is a
// pause of (value & 0x7F) * 10 ms. A sequence holds at most 8 entries.
const uint8_t PULSE[] = {14, 0x80 | 15, 14, 0x80 | 15, 14};   // strong buzz x3, 150 ms gaps
const uint8_t SHORT[] = {1, 0x80 | 10, 1};                    // strong click x2
const uint8_t LONG_[] = {47, 47, 47, 47, 47, 47};             // buzz 100%, back to back

void playSequence(const uint8_t *seq, uint8_t n) {
  drv.stop();
  for (uint8_t i = 0; i < n && i < 7; i++) drv.setWaveform(i, seq[i]);
  drv.setWaveform(n < 7 ? n : 7, 0);   // 0 ends the sequence
  drv.go();
}

void handleCommand(uint8_t cmd) {
  Serial.print("command ");
  Serial.println(cmd);
  switch (cmd) {
    case 0: drv.stop(); break;
    case 1: playSequence(PULSE, sizeof(PULSE)); break;
    case 2: playSequence(SHORT, sizeof(SHORT)); break;
    case 3: playSequence(LONG_, sizeof(LONG_)); break;
    default: break;                    // unknown command: ignore
  }
}

void onConnect(BLEDevice central) {
  Serial.print("connected: ");
  Serial.println(central.address());
  connected = true;
  led(true);
}

void onDisconnect(BLEDevice central) {
  Serial.println("disconnected");
  connected = false;
  drv.stop();                          // never keep buzzing without the Pi
  BLE.advertise();                     // let the Pi reconnect
}

void setup() {
  Serial.begin(115200);
#ifdef LED_BUILTIN
  pinMode(LED_BUILTIN, OUTPUT);
#endif
  led(true);                           // on during startup
  delay(1500);                         // time to open the Serial Monitor
  Wire.begin();

  if (!drv.begin()) fail("DRV2605L not found - check SDA/SCL/3V3/GND wiring");
  drv.useERM();                        // coin motor = ERM (use useLRA() for an LRA)
  drv.selectLibrary(1);
  drv.setMode(DRV2605_MODE_INTTRIG);   // effects start when go() is called

  if (!BLE.begin()) fail("BLE failed to start");
  BLE.setLocalName(DEVICE_NAME);
  BLE.setDeviceName(DEVICE_NAME);
  BLE.setAdvertisedService(braceletService);
  braceletService.addCharacteristic(commandChar);
  BLE.addService(braceletService);
  commandChar.writeValue(0);
  BLE.setEventHandler(BLEConnected, onConnect);
  BLE.setEventHandler(BLEDisconnected, onDisconnect);
  BLE.advertise();
  Serial.println("advertising as MedBracelet");

  playSequence(SHORT, sizeof(SHORT));  // power-on check: two clicks
}

void loop() {
  BLE.poll();
  if (commandChar.written()) handleCommand(commandChar.value());

  if (!connected) {                    // slow blink while advertising
    static unsigned long last = 0;
    static bool on = false;
    if (millis() - last >= 500) {
      last = millis();
      on = !on;
      led(on);
    }
  }
}
