# Lab Notes: A7 — Heights instead of counts

## Searched first
- `.venv/bin/python -B scripts/registry.py find height rapidity "ln(Q/E)"` -> `CRY-1583`, `CRY-1584`, `CRY-1312`.
- `.venv/bin/python -B scripts/seen.py "Mercator" "varphi"` -> `CRY-1583`, `CRY-1314`.

## Tested and predicted
Computed exact `e^{2φ} = Q/E` and `φ = ½ ln(Q/E)` for all 7 `(E, Q)` classes, and exact `e^{2(φ_L - φ_R)}`, `e^{φ_L - φ_R}`, `φ_L - φ_R` for `e, u, d, ν`. Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Predictions 1–3 (All confirmed):**
  - `e`: `e^{2(φ_L - φ_R)} = 4`, `e^{φ_L - φ_R} = 2`, `φ_L - φ_R = ln 2 ≈ +0.693147`.
  - `u`: `e^{2(φ_L - φ_R)} = 12/7`, `e^{φ_L - φ_R} = √(12/7) ≈ 1.309307`, `φ_L - φ_R ≈ +0.269498`.
  - `d`: `e^{2(φ_L - φ_R)} = 64/49`, `e^{φ_L - φ_R} = 8/7 ≈ 1.142857`, `φ_L - φ_R ≈ +0.133531`.
  - All 240 roots have `|φ| ≤ ln 2` (except `W` at `+∞`), completely generation-blind in `TL` and `OLD` (`gN`). Order of kinds: `d < u < e` (fails both 1st and 3rd gen PDG guide).

## Slips and limits
Logarithms `φ` reported in digits (`math.log`); ratios `e^{2φ}` and `e^{2Δφ}` are exact Fractions.
