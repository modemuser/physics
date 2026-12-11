# Run 1517 Lab Notes: Turning Pockets E18_Phi12, E25_Phi18, E38_Phi30 and the 5-Rung Ladder on the Four Matter Copies

Date: 28 Nov 2026
Explorer: Wave 6 (Run 1517)

## Searched first (carried from coordinator)
1. `"E25 E38 Shapovalov billiard lockout forty-four"` -> 0 records.
2. `"Weil 256 orientations tensor entanglement Kasner epochs"` -> 0 records.
3. Prior clean-crystal records: `CRY-284`, `CRY-291` (`E18_Phi12` node 7, `N = 9, 13, 18, 25, 38` ladder), `CRY-295` (`E13_Phi8` forces a cut-independent `3 + 1` orbit split `{1, 2, 3}` vs `{4}` with 1 zero-projection root each).

## What is put in
- Clean crystal modules only: `tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`.
- Diagrams `C_N` (`N = 9, 13, 18, 21, 25, 30, 38`): `E8` nodes `1..8` in Bourbaki order, closing node `9` (the ninth mirror where the stack meets E8) on node `8`, node `10` on node `9` (making the web), and chain nodes `11..N`.
- Bipartite full turn `T_N = G_N * F_N`:
  - `F_N = {i in 1..N : i in {2, 3} or (i >= 5 and i is odd)}`
  - `G_N = {i in 1..N : i not in F_N}`
  - `T_N^{-1} = F_N * G_N`.
- Web coordinates (`N >= 10`): `x[i] = v[i] - v[8] * DELTA[i]` (`i = 0..7`), `L = v[9]`, `f_web = v[8] - v[9] + (v[10] if N >= 11 else 0)`.
- Four matter copies (`tower/standard_model.py`, reading): `C1 = (1, 0, 0)`, `C2 = (1, 1, 0)`, `C3 = (1, 1, 1)`, `C4 = (-3, -2, -1)` (and their four mirror copies `-C1..-C4`), each embedded in `Z^N` as `v_r = r + (0,) * (N - 8)`.
- Standard Model charges (`tower/charges.py`, put-in readings, marked **shape, not a result**): `weak` (`T3`), `hyper_A` (`Y`), `electric` (`Q`), `colour`.

## Pre-run predictions (written before executing `run.py`)
1. **P1 (`E18_Phi12` on the 4 copies):** Because `E18_Phi12` deletes node `7` (`E_6 + A_{11}`), and `(v[5], v[6], v[7])` differs across the four copies (`v[6] = 0, 1, 1, -2`), `E18_Phi12` will NOT leave the 4 copies equal. I predict a `3 + 1` split (`{1, 2, 3}` vs `{4}`), matching `E13_Phi8`, though `1 + 2 + 1` or `2 + 2` is a real possibility given `v[6]`.
2. **P2 (`E25_Phi18` and `E38_Phi30` lattices):**
   - `E25_Phi18` (`ker(Phi_18(T_25)) intersect Z^{25}`) will have dimension `6`, strict Euclidean signature `(6, 0, 0)`, zero node `{8}` (`E_7 + A_{17}`), `T_25^9 = -I_6`, `T_25^{18} = +I_6`, `det(Gram)` a perfect square, and `min_sq = 8` (stepping `+2` from `4` at `E13` and `6` at `E18`).
   - `E38_Phi30` (`ker(Phi_30(T_38)) intersect Z^{38}`) will have dimension `8`, strict Euclidean signature `(8, 0, 0)`, zero node `{9}` (`E_8 + A_{29}`), `T_38^{15} = -I_8`, `T_38^{30} = +I_8`, `det(Gram)` a perfect square, and `min_sq = 10` (or `12`).
3. **P3 (`E25_Phi18` and `E38_Phi30` on the 4 copies):**
   - `E25_Phi18` (zero node `{8}`) cuts at node `8`, where `r[7] = 0` on `C1, C2` and `+-1` on `C3, C4`; I predict a `2 + 2` split (`{1, 2}` vs `{3, 4}`).
   - `E38_Phi30` (zero node `{9}`) leaves all of `E_8` (`1..8`) intact and coupled to `A_{29}`; I predict it will split the 4 copies `2 + 2`.
4. **P4 (`E9_Phi5` and `E21_Phi8`):**
   - `E9_Phi5` (`N = 9`, zero node `{5}`, `A_4 + A_4`) will have `dim = 4`, signature `(4, 0, 0)`, `T_9^5 = +I_4`, and will split the 4 copies `3 + 1`.
   - `E21_Phi8` (`N = 21`, zero `{6, 14}`, `D_5 + 2*A_7`) will preserve `E13_Phi8`'s exact `3 + 1` copy split (`{1, 2, 3}` vs `{4}`), with 1 zero-projection root each in `C1, C2, C3` and 0 in `C4`.

## Results (`python3 sims/run1517/run.py`, 1.1182s)
All 7 pockets solved cleanly in exact integer / `Fraction` arithmetic and saved to `sims/run1517/results.json`:
- **`E9_Phi5` (`N = 9`, zero `{5}`, `A_4 + A_4`):** `dim = 4`, `(4, 0, 0)`, `det = 125 = 5^3`, `min_sq = 4` (`10` shortest vectors in two `5`-cycles), `T_9^5 = +I_4`. Copy split: **`2 + 2` (`{1, 2}` vs `{3, 4}`)** (`mean = 21/20` with `1` zero root each (`d` in C1, `u` in C2) vs `19/20` with `2` zero roots each (`u^c, d^c` in C3, C4)); `F_9` swaps `s_1 <-> s_2` and `s_3 <-> s_4`; `20` zero roots across all 240.
- **`E13_Phi8` (`N = 13`, zero `{6}`, `D_5 + A_7`):** `dim = 4`, `(4, 0, 0)`, `det = 196 = 14^2`, `min_sq = 4` (`8` shortest in one `8`-cycle), `T_13^4 = -I_4`. Copy split: **`3 + 1` (`{1, 2, 3}` vs `{4}`)** (`mean = 5/7` with `1` zero root each (`nu^c, e^c, d`) vs `11/7` with `0` zero roots); `s_1, s_2, s_3` lie on a single `<F_13, G_13>` orbit of size 8; `6` zero roots across all 240.
- **`E18_Phi12` (`N = 18`, zero `{7}`, `E_6 + A_{11}`):** `dim = 4`, `(4, 0, 0)`, `det = 676 = 26^2`, `min_sq = 6` (`12` shortest in one `12`-cycle), `T_18^6 = -I_4`. Copy split: **`2 + 1 + 1` (`{1, 2}` vs `{3}` vs `{4}`)**. Node-7 mirror `s_7` swaps `C1 <-> C2` while fixing `E18_Phi12`, forcing `s_1 == s_2` identically (`mean = 41/104`, `0` zeros); `C3` has `mean = 51/104` and holds the unique matter zero-projection root (`nu^c idx 185`); `C4` has `mean = 99/104` and `0` zeros; `4` zero roots across all 240 (`+-e_7`, `nu^c`, `-nu^c`). Every copy has `distinct_p = 15` (`(d^c, u^c)` collision).
- **`E25_Phi18` (`N = 25`, zero `{8}`, `E_7 + A_{17}`):** `dim = 6`, `(6, 0, 0)`, `det = 15987 = 3 * 73^2` (not a square), `min_sq = 6` (`18` shortest in one `18`-cycle), `T_25^9 = -I_6`. Copy split: **`3 + 1` (`{1, 2, 3}` vs `{4}`)**. Node-8 mirror `s_8` swaps `C2 <-> C3` while fixing `E25_Phi18`, forcing `s_2 == s_3`, and `F_{25}` swaps `s_1 <-> s_2 = s_3` (`mean = 211/438`, `0` zeros); `C4` is isolated (`mean = 331/438`, `0` zeros). Only `2` zero roots across all 240 (`+-e_8`).
- **`E38_Phi30` (`N = 38`, zero `{9}`, `E_8 + A_{29}`):** `dim = 8`, `(8, 0, 0)`, `det = 2927521 = 1711^2 = (29 * 59)^2`, `min_sq = 10` (`60` shortest in two `30`-cycles), `T_38^{15} = -I_8`. All 8 LLL basis vectors have `x_sq = 2` (E8 roots on `1..8`), and `det(b_0[:8]..b_7[:8]) = -1` (a Z-basis of `Q(E_8)`). Copy split: **`2 + 1 + 1` (`{1, 2}` vs `{3}` vs `{4}`)** because `s_9` fixes `E38_Phi30` and `F_8 = s_2 s_3 s_5 s_7` swaps `C1 <-> C2` while fixing `C3` and `C4`. Unlike earlier rungs, `C3` has the largest mean (`716/1711`), `C1, C2` tie (`679/1711`), and `C4` has the smallest (`514/1711`). `0` zero roots across all 240.
- **Periodic repeats `E21_Phi8` (`N = 21`, zero `{6, 14}`) and `E30_Phi12` (`N = 30`, zero `{7, 19}`):** Preserve the exact copy splits, zero-projection roots, and `<F, G>` orbit structures of `E13_Phi8` (`3 + 1`) and `E18_Phi12` (`2 + 1 + 1`), respectively.

## Failed predictions (reported plainly)
- **P1 (`E18_Phi12` split):** Predicted `3 + 1`. Failed: actual split is **`2 + 1 + 1` (`{1, 2}` vs `{3}` vs `{4}`)**.
- **P2 (`E25_Phi18` `det` and `min_sq`):** Predicted `det(Gram)` would be a perfect square and `min_sq = 8`. Failed: `det(Gram) = 15987 = 3 * 73^2` (not a square) and `min_sq = 6`. (`E38_Phi30` predictions `det = 1711^2` and `min_sq = 10` held.)
- **P3 (`E25_Phi18` and `E38_Phi30` splits):** Predicted `2 + 2` for both. Failed: `E25_Phi18` gives **`3 + 1` (`{1, 2, 3}` vs `{4}`)**, and `E38_Phi30` gives **`2 + 1 + 1` (`{1, 2}` vs `{3}` vs `{4}`)**.
- **P4 (`E9_Phi5` split):** Predicted `3 + 1` for `E9_Phi5`. Failed: actual split is **`2 + 2` (`{1, 2}` vs `{3, 4}`)**. (`E21_Phi8` prediction `3 + 1` held.)

## Slips caught and fixed
- Initial `run.py` asserted `len(s_sets[ci]) == 16` and `len({frozenset(st) ...}) == 8`, which failed immediately on `E9_Phi5` (`distinct_p = 12` per copy) and would also have failed on `E18_Phi12` (`distinct_p = 15`, `s_1 == s_2`) and `E25_Phi18` (`s_2 == s_3`). Fixed by tracking exact `Counter` multisets `s_multisets[1..4]` and recording `distinct_p_count`.

## Limits
- Exact integer and `Fraction` arithmetic; one round, not yet read by a hostile reader; no Lean proof.
- Covers the 5 rungs `E9_Phi5, E13_Phi8, E18_Phi12, E25_Phi18, E38_Phi30` plus the two first periodic repeats `E21_Phi8` and `E30_Phi12`.
- All Standard Model labels (`u, d, u^c, d^c, nu, e, e^c, nu^c`, `Q, Y, T3`, colour) are put-in readings from `tower/charges.py` and `tower/standard_model.py`, marked **shape, not a result**. No comparison with experimental measurements.
