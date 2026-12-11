# C9 Lab Notes

Script: `sims/batch29/C9/run.py` -> `sims/batch29/C9/out.txt` (exact integer matrix group arithmetic on `src/python/physics/`).

Prediction check:
- Prediction 1 (`H_{12}` order `12` from 8 `A_2 × A_1` perpendicular roots): **Held.** Verified `|H_{12}| = 12` (`6` gluons + `2` `W`) and all 12 elements fix all 5 `χ` pointwise.
- Prediction 2 (`H_{12}`, `W_STD`, `P3_tl`, `W^{10}` actions across `C1..C8`): **Held with one crisp correction on `C6`.** Wait: I predicted `H_{12}` moves coloured `C6` extensions; indeed ALL 6 extensions are `X` (`3` colours × `2` weak signs), and `H_{12}` acts transitively as **one single orbit of size 6** (`W_STD` is one 6-cycle, `P3_tl` fixes all 6 pointwise, `W^{10}` splits them into two 3-cycles = the two `8`-sets). Also verified `C3`'s three `D_4 \times D_4` 64-root cosets are NOT preserved by `H_{12}`, `W_STD`, `P3_tl`, or `W^{10}` (nor even their 192-root union!).
