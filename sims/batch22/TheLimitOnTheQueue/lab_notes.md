# Lab Notes — Q6: TheLimitOnTheQueue

- **Searched first:** `registry.py find "stall" "turn back"` (`CRY-1233`, `CRY-1278`, Batch 17/18 turn-back and light-stall records).
- **Tested:** Queue chain approaching `alpha = 0` (`j_H = 20`, where queue depth `D[j_H] = 12000` never empties within run) for massless (`m = 0`) and massive (`m = 0.30`, `N_0 = 0.80`, global `E_loc0 = 0.30`) packets.
- **Predictions:**
  - Massless (`m = 0`): stalls inside the `alpha = 0` horizon queue with zero reflection (`p_R = 0`) and `j_final -> j_H = 20`.
  - Massive (`m = 0.30`): hits the walk's Bragg band edge `w_loc = pi - m` at `N_turn = N_0 m / (pi - m) = 0.0845` (`j_turn = 28.45`), turning back BEFORE reaching `alpha = 0` (`p_in_horizon_queue ~ 0`).
