# Lab Notes: B5 — The walk's mass

## Searched first
- `.venv/bin/python -B scripts/registry.py find "mixing angle" "sin^2 m"` -> `CRY-088` (walk dispersion relation).
- `.venv/bin/python -B scripts/seen.py "sin^2 m"` -> `CRY-088`, `CRY-1575`.

## Tested and predicted
Evaluated `tan m` for 8 candidate mixing quantities derived from A2's bit tables (`|Σ g_L g_R|/30`, normalized bit cosine, `|f_L - f_R|/30`, `|r_L - r_R|`, `c_max/30`, `Q(a_L - b_R)/30`, and direct radians) for `e, d, u` across all pairs of places. Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Predictions 1 & 2 (Confirmed):** All 8 candidates give exact algebraic values of `tan m` that are completely constant across all pairs of places (blind to generation!). E.g. normalized bit cosine (`C2`) gives `tan m = 1/3` (`e`), `9√185/185 ≈ 0.6617` (`d`), `4√41/41 ≈ 0.6247` (`u`); `|r_L - r_R|` (`C4`) gives `tan m ≈ 0.3496` (`e`), `0.1725` (`d`), `0.2582` (`u`). Units (`1/step` in `CRY-088` with `c = 1/2` cube side/step) and limits (`m → 0` massless Weyl; `m = π/2` flat band / immobile) verified.

## Slips and limits
Standard order only.
