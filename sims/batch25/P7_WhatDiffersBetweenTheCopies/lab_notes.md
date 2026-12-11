# P7: WhatDiffersBetweenTheCopies

Machine side (E8 only; no masses, no E12).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- `.venv/bin/python scripts/seen.py remainder time stack level` -> `CRY-835`, `CRY-1467`, `CRY-1468`, `CRY-1495`.

## Predictions (before running)
1. Only `F` (and `R_1..R_5`, plus `latch_sum = 4 R_2`) form a true 4-copy equal-step ladder across all 16 species.
2. `ring_len`, `n_bit`, `sum_g2`, `orb_E6`, `orb_E7`, `R_6`, `R_7` vary without forming a universal monotone ladder (`carrier_ring_len = [1, 30, 15, 10]`).
3. `orb_E1..orb_E5`, `tri_total (=28)`, `tri_matter (=0)`, and `c4_sum (=4 F_min + 6)` are constant across all 4 copies.

## Results (all exact)
- All 3 predictions HELD across all `16` reading B species-colour lines (`64` positive matter roots). Full JSON table saved in `results.json`.

## Slips and limits
- Checked standard outward order `W` for `n_bit`, `sum_g2`, `ring_len`, `F`, `R_1..R_7`; `R_5 = (1.5, 0.5, -0.5, -1.5)` is universal across all 16 species.
