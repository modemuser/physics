# Run 1218: all pairs of paths with the delay; the budget; the waves

**Tested.** Two walkers on a line, every pair of paths written out, each with the field its bodies wrote. (1) Is it a product while nothing has arrived? (2) Is the budget (total probability) kept by a turn for each history? (3) If not, does the overlap of the fields restore it, with no number chosen? (4) A lone walker and its own field.

**Predicted before.** (1) yes. (2) I did not know. (3) yes, to rounding, or the idea is wrong. (4) own reading the same for all paths.

**Results.** (1) Held. (2) No: +0.2 k² (`run.py`); +0.0285 k² with reading and writing matched (`probe_plain.py`). (3) Held: budget − 1 below 5e-16 at k = 0.05, 0.1, 0.2, 0.4 (`waves.py`, n = 5). (4) Own reading is nothing on a line (colours), but own waves cost: purity 0.53, 0.36, 0.25, 0.17 at k = 0.05, 0.1, 0.2, 0.4 (`lone.py`, n = 9).

**Slips.** First go at an even distance: nothing read (the line's two interleaved halves). Kept as `log_first_go_even_distance.txt`.

**Not to be read into it.** Sizes on a line (the pull does not fall off; a walker zigzags at light's speed). The check `instant` and the product test are by construction.
