# C10 Lab Notes

Script: `sims/batch29/C10/run.py` -> `sims/batch29/C10/out.txt` (exact rational inner products on `src/python/physics/` + `sims/run1950/pdg_S007.json` guide).

Prediction check:
- Prediction 1 (`<z, z> = 5/16`, `<z, q> = 0`, `L_0` = `+1/2`, `Lbar_0` = `-1/2`, movers = `0`): **Held cleanly.** Also note line 3 printed `movers (20) = {0: 10}` because `MOV` indexes the 10 positive-direction movers (`-MOV` holds the remaining 10, all at `0`).
- Prediction 2 (`C1..C8` audit against `N_ν = 2.9963 ± 0.0074` guide): **Held.** Every structural candidate in `C1..C8` leaves all `10` `L_0` roots coupling to `Z` at `+1/2` (plus `10` `Lbar_0` at `-1/2`, `20` movers at `0`). Under `C1` (`P3_tl = W_7^4`), the 10 split `3` (inside `{1,2,3}`) + `1` (on `{4,X}`) + `6` (cross-pairs); under `C2` (`OLD`), `3` (`1..3` `ν`) + `1` (`ν_4`) + `6` (`Higgs_10_6` on `{1..4}` pairs); under `C3`, the `10` scatter `4 + 2 + 2 + 1 + 1` across `D_4 \times D_4` blocks. Without lifting the extra 7 neutral doublets by mass, no candidate has tree-level `Z`-count equal to `3`.
