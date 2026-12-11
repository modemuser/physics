# Lab Notes — T2: TheCrowdTemperatureOnTheHinge

- **Searched first:** `registry.py find "crowd" "temperature"` (`CRY-858`, `CRY-870`), Batch 21 `M6`.
- **Tested:** Crowd temperature `1/T_c = ln(alpha/omega) = -2 phi` and binary entropy `S_c = -alpha ln alpha - omega ln omega` across special Hinge points and all 23 E8 `W`-rings (`plain` and `ms` shares).
- **Predictions:**
  - Empty space (`alpha = 1/2`) sits at `T_c = +-inf` (equator, max entropy `ln 2`).
  - Whole frame plain (`19/40`) is slightly cold (`T_c > 0`); among the 23 rings, `Ring 0` (`L=2`) is at `-0` (hottest), `L=3` and `L=30` rings are hot (`T_c < 0`, `omega > alpha`), `L=6` and `L=10` rings sit at `T_c = inf` (`alpha = omega = 1/2`), and `L=5, 15` rings are cold (`T_c > 0`).
