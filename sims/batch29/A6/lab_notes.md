# Lab Notes: A6 — A mass from the level

## Searched first
- `.venv/bin/python -B scripts/registry.py find level climbs beat period` -> `CRY-1653`, `CRY-1556`.
- `.venv/bin/python -B scripts/seen.py "level" "beat"` -> `CRY-1653`.

## Tested and predicted
For all 180 joined pairs (`e: 30, d: 90, u: 60`), computed linear drift rate `Δv = (f_L - f_R)/30`, exact time to differ by 1 (`30/|Δf|`) and by `|f_h|` (`90/|Δf|`), ripple beat period, and exact discrete tick crossings `t_1, t_h` where `|level_L(t) - level_R(t)| ≥ 1, |f_h|`. Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Predictions 1–4 (Confirmed):** Exact linear drift differences are `e: Δf = 9` (`Δv = 3/10`, `t_1 = 10/3`, `t_h = 10`, ripple beat period `10`), `d: Δf = 1` (`Δv = 1/30`, `t_1 = 30`, `t_h = 90`, period `30`), `u: Δf = -5` (`Δv = -1/6`, `t_1 = 6`, `t_h = 18`, period `30`) — all generation-blind. By contrast, discrete first-crossing ticks `t_h_exact` depend on the ripple phase relative to `t=0` and DO take 3 values on `{4, X}` (`e: 7, 8, 10`; `d: 28, 52, 64`; `u: 8, 20`).
- **Prediction 5 (Confirmed):** Compared against PDG guide (`sims/run1926/pdg/`), `1/|Δf| = (1/9, 1/5, 1)` matches 1st-gen order `e < u < d` (and `|Δf| = (9, 5, 1)` reverses it), fails 2nd/3rd gen (`τ < b < t`), and has no generation hierarchy.

## Slips and limits
Discrete first crossings depend on the chosen starting tick `t = 0`. Standard order only.
