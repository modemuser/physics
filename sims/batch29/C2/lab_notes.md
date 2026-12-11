# C2 Lab Notes

Script: `sims/batch29/C2/run.py` -> `sims/batch29/C2/out.txt` (exact lookup over 240 roots via `src/python/physics/` and `GN_MAT`).

Prediction check:
- Prediction 1 (ten-type places -> `OL` copies): **Held cleanly.** Across ALL 6 ten-type kinds (`Q, u^c, e^c, Qbar, ubar(u), ebar`), `TL` places `1, 2, 3, 4` map bijectively onto `OLD` copies `1, 2, 3, 4` (and `-1..-4` for bars), while place `'X'` maps uniformly to `OLD` `None` (`other_triplet_or_10_6`, 10+10bar).
- Prediction 2 (five-bar 10 pairs -> 4 copies + 6 `None`): **Held with sharp detail.** The 4 `OLD` copies `1, 2, 3, 4` sit on the 4 pairs `('1','X'), ('2','X'), ('3','X'), ('4','X')` involving `'X'`; all 6 pairs strictly inside `{1, 2, 3, 4}` map to `OLD` `None` (`other_triplet_or_10_6` for `d^c/dbar`, `Higgs_10_6` for `L/Lbar`). Likewise `nu^c/singlet` splits into `8` copy singlets `('X', 1..4)` + `(1..4, 'X')` and `12` `room_carrier` movers between `{1..4}`.
- Prediction 3 (`OLD` three vs `C1` three): **Confirmed partial mismatch.** `P3_tl` (`gN^{-1} s_7 s_8 gN`) cycles `1->2->3->1` fixing `4, X`; thus on ten-types (`Q, u^c, e^c`), the older three (`OLD` copies `{1,2,3}`) coincides with `C1`'s off-`{4,X}` three (`places {1,2,3}`), whereas on five-bars (`d^c, L`), `OLD`'s copies `1,2,3` sit on `('1','X'), ('2','X'), ('3','X')` (crossing `'X'`) while `C1`'s off-`{4,X}` five-bars `('1','2'), ('1','3'), ('2','3')` are labelled `Higgs_10_6`/`other_triplet_or_10_6` (`None`) in `OLD`.
