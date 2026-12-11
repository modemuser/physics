# Lab Notes — T6: MarksPerHeat

- **Searched first:** `sims/batch21/HeatIsMarks/run.py` (`T7`), `registry.py find "crowd" "temperature"` (`CRY-870`).
- **Tested:** Whether Batch 21 `T7`'s `0.14709` (`dS_bits / (dQ / T_1)`) comes from the ratio between `T_obs = T_1` and crowd temperature `T_c`, or from `(T_1 * ln 2) / E_in` in `HeatIsMarks/run.py`.
- **Prediction:** It is `(T_1 * ln 2) / E_in = 0.1470888` exactly (ancilla starting in `|0>` gains `ln 2` nats per mark of energy `E_in`), NOT `T_1 / T_c` (since `1/T_c = 0` in empty space).
