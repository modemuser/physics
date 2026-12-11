# Lab Notes: A5 — Amplitudes on the ring of five by place

## Searched first
- `.venv/bin/python -B scripts/registry.py find "ring of five" "phase"` (earlier) and `seen.py "ring of five" "phase"` -> `CRY-1556`, `CRY-1567`, `CRY-1649`.

## Tested and predicted
Exact `ℚ(√5)` Fourier coefficients `C_1, C_2` (`a_{5,1}^2, a_{5,2}^2`, phases `c_{5,1}, c_{5,2}`) for all 240 roots, grouped by `TL` kind and place, and exact `cos(c_{5,k}(a_L) - c_{5,k}(b_R))` for all 180 joined pairs (`e, d, u`). Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Prediction 1 (Partly FAILED):** For single-place kinds (`e^c, u^c, Q`), `(a_{5,1}^2, a_{5,2}^2) = (4/25, 4/25)` is indeed constant across all 5 places! **Failed part:** For two-place kinds (`d^c, L, nu^c/singlet`), the INDIVIDUAL amplitudes `a_{5,1}^2` and `a_{5,2}^2` are NOT constant across all 10 pairs of places! Only their SUM `a_{5,1}^2 + a_{5,2}^2 = 2 r_5` (`12/25` for `d^c, L`; `4/5` for movers) is constant; the individual `(a_{5,1}^2, a_{5,2}^2)` take **two** swapped values `(6 ± 2√5)/25` (for `d^c, L`: `(6+2√5)/25, (6-2√5)/25` on the 5 neighbour pairs `12, 23, 34, 4X, 1X`, and swapped on the 5 non-neighbour pairs!). Similarly for movers (`2/5 ± 2√5/25`).
- **Prediction 2 (Confirmed):** Phases `c_{5,1}, c_{5,2}` form an exact arithmetic ladder around the 5-cycle: `c_{5,1}/π = (-0.2, +0.2, +0.6, +1.0, -0.6)` on `(1, 2, 3, 4, X)` (steps of `+2π/5`), and likewise along each 5-cycle of pairs (`0, +0.4, +0.8, -0.8, -0.4` times `π` on the 5 neighbour pairs).
- **Prediction 3 (Confirmed):** For `h` on `{4, X}`, `cos(c_{5,1}(a_L) - c_{5,1}(b_R))` and `cos(c_{5,2}(a_L) - c_{5,2}(b_R))` take **two** values across the 3 generations (`((1,2), 3)` and `((2,3), 1)` tie at `(-0.3090, -0.8090) = ((1-√5)/4, -(1+√5)/4)`, while `((1,3), 2)` has `(+1, -1)` in both `e` and `d`). In `u`, `(4, X)` and `(X, 4)` tie at `((-1+√5)/4, -(1+√5)/4)`.

## Slips and limits
Initial script using `sp.arg` + `sp.nsimplify` timed out; replaced with exact `cos(2πm/5), sin(2πm/5)` radical table cached over the 93 distinct 5-bin sum tuples (finished in <2s). Note `sqrt(10 - 2*sqrt(5))*sqrt(2*sqrt(5) + 10)/50` simplifies algebraically to `2*sqrt(5)/25`.
