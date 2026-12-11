# Lab Notes: B2 — The E8 part of a body

## Searched first
- `.venv/bin/python -B scripts/registry.py find "E8 part" "four frames" "time-like"` -> `CRY-1611`, `CRY-1612`, `CRY-1691`.
- `.venv/bin/python -B scripts/seen.py "E12" "link part"` -> `CRY-1611`, `CRY-1612`.

## Tested and predicted
Computed exact `⟨V, V⟩_{E12} = |Σ_{i=0}^3 α_i|^2_{E8} + ⟨v, v⟩_{links}` for all 240 roots under all 6 turns of four. Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Predictions 1–3 (Confirmed):**
  - On all 128 `OL` matter roots, `|Σ α_i|^2_{E8} = 20` uniformly, so `⟨V, V⟩_{E12} = 20 - m_{link}^2 ∈ {-218, -122, -50, -2, +22}` (still time-like for `ν` at `-2`!).
  - Across all 240 roots under standard `C_4`, `|Σ α_i|^2_{E8} ∈ {0, 16, 20, 32}`.
  - Adding the positive `E_8` part flips `20` roots from time-like on the links (`182` roots) to space-like in `E_{12}` (`162` time-like, `0` null, `78` space-like).
  - Across the 6 turns, the 128 `OL` matter roots + 40 non-matter keep `(E8_sq, link_sq, tot_sq)` constant, while 72 non-matter roots split 3 ways.

## Slips and limits
Aligned with `B1` by enumerating all 6 order-4 elements of `W(A_3)`. Standard order only.
