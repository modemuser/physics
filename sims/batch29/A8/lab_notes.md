# Lab Notes: A8 — Sums of roots that are not roots

## Searched first
- `.venv/bin/python -B scripts/registry.py find "sums of roots" "not roots"` -> `CRY-118`, `CRY-059`, `CRY-1630`.
- `.venv/bin/python -B scripts/seen.py "shapes of chi" "heights"` -> `CRY-1630`, `CRY-1624`.

## Tested and predicted
Computed exact `|S|^2`, `f`, `(E, Q)` of summed bits, and `r` for: (1) all 31 nonempty subsets of `{χ_1..χ_5}` (`e^c`), (2) `χ_1 + α` for all roots `α` with `⟨χ_1, α⟩ ∈ {-1, +1, 0}`, and (3) all `C(56, 2) = 1540` triples `χ_1 + α_1 + α_2` with `⟨χ_1, α_i⟩ = -1`. Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Prediction 1 (Confirmed):** For `k = 1..5` of the five `χ`, `|S|^2 = (2, 6, 12, 20, 30)`, `f = (-6, -12, -18, -24, -30)`, `(E, Q)` of summed bits `= (24,6), (18,12), (12,18), (6,24), (0,30)`, and `r = (4/25, 6/25, 6/25, 4/25, 0)`.
- **Prediction 2 (Confirmed):** Every `α` with `⟨χ_1, α⟩ = -1` (56 roots) gives `χ_1 + α` STILL A ROOT (`|S|^2 = 2`); non-root sums arise from `⟨χ_1, α⟩ = +1` (`|S|^2 = 6`, 56 roots, `r` from `6/25` to `1001/900`) and `⟨χ_1, α⟩ = 0` (`|S|^2 = 4`, 126 roots).
- **Prediction 3 (Confirmed):** For `k = 1, 2, 3` of the five `χ`, `|S|^2 = 2, 6, 12` and `Q = 6, 12, 18` form a small linear/quadratic ladder, while `r` is `(4/25, 6/25, 6/25)` (no 3-step ladder). Triples `χ_1 + α_1 + α_2` (`⟨χ_1, α_i⟩ = -1`) give `|S|^2 ∈ {0, 2, 4, 6, 8}` with mixed `(f, (E,Q), r)`.

## Slips and limits
Fixed one integer format string bug on `Fraction` (`int(sq)`) before generating `out.txt`. Standard order only.
