# C7 Lab Notes

Script: `sims/batch29/C7/run.py` -> `sims/batch29/C7/out.txt` (exact integer arithmetic on `src/python/physics/`).

Prediction check:
- Prediction 1 (shapes within single `TL` matter kinds): **Held.** Every single-kind `+1`-triangle has zero zero-sums and zero root-sums (`-1_tris = 0` inside each single kind): `e^c` has `10` `+1`-triangles (`0` chains), `u^c` `35` (`120` chains), `d^c` `100` (`540` chains), `L` `60` (`240` chains), `Q` `70` (`420` chains). Under symmetries, `W_STD` fixes `0` `+1`-triangles for every kind, `P3_tl` fixes `1, 5, 10, 6, 10` (`e^c` `{1,2,3}`), and `W^{10}` fixes `10, 5, 10, 60, 10`.
- Prediction 2 (`-1`-triangles across all 240 roots & Koide 3-rings `CRY-664`): **Held cleanly.** Exactly `2,240` `A_2`-negative zero-sum triangles (`a+b+c=0`) exist across all 240 roots (all mixed-kind except `20` mover triples and `2` gluon triples, spanning `25` distinct day-sum triples). Under Sense A (`+1`-triangles whose 3 difference edges all have `f = 0`, share `(E, Q)/30 = (15/30, 15/30) = 1/2`), there are `594` triangles across all 240 roots (`10` `e^c` triangles among them), and EVERY ONE has **three equal day sums** `(f, f, f)` (`(-6,-6,-6)` for `e^c`).
