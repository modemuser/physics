# Lab Notes: B7 — The seven classes as seven heights

## Searched first
- `.venv/bin/python -B scripts/registry.py find "flux" "shares" "places" "body"` and `seen.py "CRY-1584" "shares"` -> `CRY-1700`, `CRY-1589`, `CRY-1593`.

## Tested and predicted
Computed exact `u = (Q-E)/30`, `N = E/Q`, `ψ^2 = (1+u)^2`, `ρ/M = 1/(2u)`, and `R/M = ρψ^2/M` for all 7 `(E, Q)` classes via `CRY-1700`. Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Predictions 1 & 2 (Confirmed):** Exact `ρ/M` order for `u > 0`: `W` (`u=1, ρ/M = 1/2, R/M = 2`, on the limit sphere) < `gluon` (`u=1/3, ρ/M = 3/2, R/M = 8/3`, inside the photon sphere `3M`) < `Q, Qbar` (`u=1/15, ρ/M = 15/2, R/M = 128/15 ≈ 8.533`, outside the ISCO `6M`) < `L, Lbar, X` (`u=0, ρ/M = +∞`, flat infinity). The remaining 120 roots (`d^c, u^c, singlets, e^c`) have `u < 0` (`N > 1`, faster clocks than infinity / negative `M_eff` or `ρ < 0`).

## Slips and limits
Standard order (though `(E, Q)` class counts hold in all 256 orders).
