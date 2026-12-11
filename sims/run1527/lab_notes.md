# Run 1527 Lab Notes: Turning-Pocket Ladder, `Spin(8)` Triality, and Tits Lift on `E13_Phi8`

Date: 28 Nov 2026
Clean crystal only: `tower/` (`e8.py`, `stack.py`, `charges.py`, `standard_model.py`, `wires.py`), `sims/run1512/run.py`, `sims/run1517/run.py`, and `Physics/SpaceTime/TitsShift.lean` / `TurnOfTwentyFour.lean`. Pure Python 3.9 stdlib (`int`, `Fraction`, `json`, `collections`, `math`). No old-map files, no venv/numpy/sympy, no git commands, no long dashes.

## Searched first (carried from coordinator)
1. `"sigma4 partition cutoff involution Clifford"` -> 0 records.
2. `"stabilizer Siegel Weyl pocket triality"` -> 0 records.
3. Prior clean-crystal context: `CRY-217` (`TurnOfTwentyFour`: `P24^8 = s_7 * s_8` fixes `D_5` and Copy 4, cycles Copies 1 -> 2 -> 3 -> 1 keeping all SM labels), `CRY-282` (`TitsShift.lean`: universal Tits lift `n_i` on `Z^{10}`, `P_F = n_2^2 * n_5^2` with `s_6` as sole 128/112 crosser), `CRY-284` / `CRY-295` / run 1517 (`E9_Phi5`, `E13_Phi8`, `E18_Phi12`, `E25_Phi18`, `E38_Phi30` turning pockets and alternating copy splits `2+2, 3+1, 2+1+1, 3+1, 2+1+1`), run 1512 (`w_tri` order-3 `Spin(8)` triality in `W(E8)` and `SO(16)`).

## What is put in
1. **5-rung Coxeter turning-pocket ladder (`sims/run1517/run.py`):** Exact LLL Z-bases, `Gram` matrices, and squared projections `||P_pocket(v_r)||^2 = p(v_r)^T Gram^{-1} p(v_r)` for `E9_Phi5`, `E13_Phi8`, `E18_Phi12`, `E25_Phi18`, `E38_Phi30` across all 240 `E8` roots (`v_r = r + (0,)*(N-8)`), partitioned by:
   - `P_F = -1` (128 matter + mirror roots) vs `P_F = +1` (112 non-matter roots), `wires.UP[1]`, `weak`, and the 7 `standard_model.py` root groups (`matter, carriers, leptoquark, slab5, weakpair, coltrip, nocharge`).
   - Inside the 64 matter roots (`LAB = [(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)]`): quarks (`u, d, u^c, d^c`) vs leptons (`nu, e, e^c, nu^c`), left weak doublets (`u, d, nu, e`) vs right singlets (`u^c, d^c, e^c, nu^c`), up-type (`u, u^c, nu, nu^c`) vs down-type (`d, d^c, e, e^c`), `SU(5)` slices (`10, 5bar, 1`), and all 8 individual SM species (`u, d, u^c, d^c, nu, e, e^c, nu^c`), both pooled (64 roots) and per copy (`C1..C4`, 16 roots each).
2. **`Spin(8)` triality `w_tri` in `W(E8)` (`sims/run1512/run.py`):** Reconstruct `w_tri` from run 1512 AND enumerate all `W(E8)` elements cycling `(alpha_2 -> alpha_3 -> alpha_5 -> alpha_2)` and fixing `alpha_4` (normalization of `D_4 = {2, 3, 4, 5}` as outer triality). Compute exact action on the 240 roots, `P_F`, the 5 `BLOCK`s, the 4 copies and 8 SM species, and the 5 pockets' E8 pairing forms `||P_pocket(w_tri(r))||^2`, comparing with `P24^8 = s_7 * s_8` (`CRY-217`) and `W(A_3) = <s_7, s_8, s_THETA>` (`S_4` on the 4 copies).
3. **Tits double-cover lift on `Z^9, Z^{11}, Z^{12}, Z^{13}, Z^{18}` and turning pockets (`E9_Phi5`, `E13_Phi8`, `E18_Phi12`, `E25_Phi18`, `E38_Phi30`, `E12_Phi3`, `E13_Phi2`):** Exact `n_i(v, sgn) = (s_i(v), sgn * (-1)^{p*(p+1)//2 + p * B_N(alpha_i, v)})` using Bourbaki + chain `B_N` upper-triangular cocycle (`TitsShift.lean`), verifying `n_i^2`, `n_i^4`, off-edge commutation, edge braids, and `P_F = n_2^2 * n_5^2`. Evaluate `tilde_T_N = tilde_G_N * tilde_F_N` (and `tilde_F_N * tilde_G_N`, `tilde_F_N^2`, `tilde_G_N^2`) on all basis vectors, shortest vectors, `Z_2^d` cosets, and `{-1,0,1}^d` combinations.

## Pre-run predictions (tested plainly)
- **P1 (Pockets vs SM species & `P_F`):**
  - P1a: Because `E13_Phi8` omits node 6 (the sole 128/112 crosser), `E13_Phi8` (and possibly `E18_Phi12`, `E25_Phi18`, `E38_Phi30`) should separate `P_F = -1` (128 roots) vs `P_F = +1` (112 roots) in `||P_pocket(r)||^2`.
  - P1b: Inside each copy (and/or pooled over 64 matter roots), `E13_Phi8` and higher pockets should separate quarks from leptons or `u/d` (up-type vs down-type, left vs right).
- **P2 (`Spin(8)` triality `w_tri` on copies and pockets):**
  - P2a: Because `w_tri` cycles `alpha_2 (weak) -> alpha_3 (colour) -> alpha_5 (storey 5) -> alpha_2`, it cannot preserve `LAB` (the 4 copies) as a closed set or preserve SM species names, and must mix `P_F = -1` with `P_F = +1` (unlike `P24^8` and `<s_7, s_8, s_THETA>` which fix `D_5` pointwise).
  - P2b: Neither `w_tri` from run 1512 nor any other order-3 `D_4` triality element in `W(E8)` preserves the 5 turning pockets' quadratic forms `||P_pocket||^2` or cycles `{C1, C2, C3}` cleanly inside `E13_Phi8` / `E25_Phi18`.
- **P3 (Tits double-cover lift on `E13_Phi8`, `E9_Phi5`, `E18_Phi12`, and `E11..E13`):**
  - P3a: Universal Tits relations (`n_i^2`, `n_i^4`, commutation, braids) and `P_F` commuting with all mirrors except `n_6` hold identically on `Z^{11}, Z^{12}, Z^{13}`.
  - P3b: On `E13_Phi8` (`T^4 = -I`), `(tilde_T_{13})^4` gives `-1` on at least some shortest/basis vectors and `(tilde_T_{13})^8 = -1` on at least some vectors (order `16`); on `E9_Phi5` (`T^5 = +I`), `(tilde_T_9)^5 = +1` (order `5`); on `E18_Phi12` (`T^6 = -I`), `(tilde_T_{18})^{12} = -1` (order `24`).

## Results (`python3 sims/run1527/run.py`, `4.2265` seconds)

### Part 1: 5-rung ladder vs `P_F` and SM species
1. **`P_F = -1` (128) vs `P_F = +1` (112) have IDENTICAL means on all 5 pockets (`E9`: `1`, `E13`: `13/14`, `E18`: `29/52`, `E25`: `241/438`, `E38`: `647/1711`), and same for `wires.UP[1]`!**
   - Reason proven (`computed` + `by hand`): `PF_minus_128` (`ratio_to_C8 = 32`) and `PF_plus_112` (`ratio_to_C8 = 28`) are EACH exact spherical 2-designs in `R^8` (`sum_{r} pair(e_i, r) pair(e_j, r) = 32 C8[i][j]` and `28 C8[i][j]`), matching `all_240` (`60 C8[i][j]`, `1/4` per root). Hence NO quadratic form on `E8` can separate `P_F = -1` from `P_F = +1` in mean! (By contrast `weak = n_2^2` is NOT isotropic and separates `weak=-1` vs `weak=+1` on all 5 pockets.)
   - Distributions and variances DO differ between `P_F = -1` and `P_F = +1`: e.g. on `E13_Phi8` (`var = 59/196` vs `341/1372`), `P_F = -1` holds all `6` zero-projection roots (`0: 6` vs `0: 0`); on `E25_Phi18`, `P_F = +1` holds the `2` zero-projection roots (`+-e_8`).
   - Across the 7 SM groups (`matter, carriers, leptoquark, slab5, weakpair, coltrip, nocharge`), every pocket separates them in mean (e.g. on `E13_Phi8`, `nocharge` is highest at `4/3`, `coltrip` is `23/21`, `matter` is `13/14`, `carriers` is `25/28`, `weakpair` is `37/42`, `leptoquark` is `9/14`, `slab5` is `22/35`).
2. **Inside the 64 matter roots (`LAB`):**
   - **Quarks vs leptons separate on ALL 5 pockets**, both pooled and inside every copy `C1..C4`:
     - `E9_Phi5`: pooled `19/20` vs `23/20` (gap `-1/5` in all 4 copies).
     - `E13_Phi8`: pooled `41/42` vs `11/14` (gap `+4/21`: `16/21` vs `4/7` in `C1..C3`, `34/21` vs `10/7` in `C4`).
     - `E18_Phi12`: pooled `57/104` vs `61/104` (gap `-1/26` in all 4 copies).
     - `E25_Phi18`: pooled `125/219` vs `107/219` (gap `+6/73` in all 4 copies).
     - `E38_Phi30`: pooled `665/1711` vs `593/1711` (gap `+72/1711` in all 4 copies).
   - **Constant quark-lepton gap theorem (`computed` + `by hand`):** Inside every copy `C_i`, the barycenter of the 12 quarks equals the barycenter of the 4 leptons identically (`quark_minus_lepton_barycenter = 0` in `Q^8`), so translating `C_i -> C_j` cancels the linear cross-term and keeps `mean(quarks) - mean(leptons)` identical across `C1, C2, C3, C4` on every pocket!
   - **Left doublets (`u,d,nu,e`) vs right singlets (`u^c,d^c,e^c,nu^c`):** Equal in `E13_Phi8` (`13/14` vs `13/14`, exact same `var = 59/196`; `5/7` vs `5/7` in `C1..C3`, `11/7` vs `11/7` in `C4`), but separate on `E9_Phi5` (`23/20` vs `17/20`), `E18_Phi12` (`5/8` vs `51/104`), `E25_Phi18` (`128/219` vs `113/219`), and `E38_Phi30` (`660/1711` vs `634/1711`).
   - **Up-type vs down-type (`u,u^c,nu,nu^c` vs `d,d^c,e,e^c`) and individual species:** Pooled over 64 roots, `up == down` in mean on all 5 pockets (`u == d`, `u^c == d^c`, `nu == e`, `e^c == nu^c`), and in `E13_Phi8` all 4 quark species pool to `41/42` while all 4 lepton species pool to `11/14`. Inside individual copies, `u` separates from `d` (e.g. `E13_Phi8` `C1`: `u = 6/7`, `d = 3/7`; `C2`: `u = 3/7`, `d = 6/7`; `C3`: `17/21` vs `2/3`; `C4`: `38/21` vs `41/21`), except when a copy is preserved by `s_2` or `s_7` (e.g. `E18_Phi12` `C1, C2` have `u = d = 6/13`, and `E38_Phi30` `C3, C4` have `u = d`).

### Part 2: `Spin(8)` triality `w_tri` in `W(E8)`
1. **Exact enumeration (`computed`):** Pointwise stabilizer of `D_4 = {alpha_2, alpha_3, alpha_4, alpha_5}` in `W(E8)` has exact size `192` (`= |W(second_four)|`). There are `192` elements in `W(E8)` cycling `(alpha_2 -> alpha_3 -> alpha_5 -> alpha_2)` and fixing `alpha_4`: `24` of order `3`, `120` of order `6`, and `48` of order `12`.
2. **Universal action of all `24` order-3 triality elements:** All `24` preserve `first four` (`24`) and `second four` (`24`) and cycle the three `64`-blocks identically: **`block 0 -> block 1 -> block 2 -> block 0`**. Because `P_F = -1` is `block 1 union block 2`, `0/24` preserve `P_F` (`+1->+1: 48, +1->-1: 64, -1->+1: 64, -1->-1: 64`) and `0/24` preserve `LAB` (the 4 copies).
3. **`M_tri_1512` on copies and pockets:** Maps half of each copy to another copy/mirror (`C1 -> 8 C4 + 8 non-copy`, `C2 -> 8 (-C3) + 8 non-copy`, `C3 -> 8 (-C2) + 8 non-copy`, `C4 -> 8 (-C1) + 8 non-copy`), mixes `D_5` (`24/40` overlap) and `A_3` (`6/12` overlap), and mixes quarks with leptons and non-copy roots. Across ALL `24` order-3 triality elements and ALL `5` pockets, **`0/24` preserve `||P_pocket||^2`**. Only `E38_Phi30` (`dim = 8`, `24/24`) and `E25_Phi18` (`{+-e_8} subset second_four`, `4/24`) preserve the zero-projection root set.
4. **Comparison with `CRY-217` (`P24^8 = s_7 * s_8`) and `W(A_3) = <s_7, s_8, s_THETA>`:** `P24^8` preserves all 5 `BLOCK`s, fixes `D_5` (`40/40`) and `C4` (`16/16`), cycles `C1 -> C2 -> C3 -> C1` preserving all SM labels, yet preserves none of the 5 pockets' `||P_pocket||^2` (whereas `s_7` alone preserves `E18_Phi12` and `s_8` alone preserves `E25_Phi18`).

### Part 3: Tits double-cover lift on `E11..E13` and turning pockets
1. **Universal Tits checks (`computed`):** All `n_i^2 = h_i(-1)`, `n_i^4 = +I`, off-edge commutation, edge braids, `P_F` commuting with `n_i` (`i != 6`), and `n_6 P_F n_6^{-1} = P_F n_6^2` pass 100% on `Z^9, Z^{11}, Z^{12}, Z^{13}, Z^{18}`.
2. **Lifted bipartite turns on pockets (`computed` + `by hand`):**
   - `E13_Phi8` (`N=13, k=8`): `(tilde_T_{13})^4` maps `X_v -> eta(v) X_{-v}` with `-1` on `b_1, b_2` and `+1` on `b_0, b_3` (`4/8` `-1` on shortest vectors, `8/15` `-1` on cosets), YET **`(tilde_T_{13})^8 = +1` identically on 100%** (`8/8` shortest, `15/15` cosets, `80/80` `box3`), so order is **`8`**, NOT `16`! Same for `tilde_F * tilde_G`. Meanwhile `P_F = +1` (`80/80`), `tilde_G_{13}^2 = +1` (`80/80`), and `tilde_F_{13}^2 = -1` on `8/8` shortest vectors (`40/80` `box3`).
   - `E9_Phi5` (`N=9, k=5`): `(tilde_T_9)^5 = +1` identically (`10/10` shortest, `15/15` cosets, `80/80` `box3`), order **`5`**.
   - `E18_Phi12` (`N=18, k=12`): `(tilde_T_{18})^6` gives `8/12` `-1` on shortest vectors (`-1` on `b_0, b_2, b_3`, `+1` on `b_1`), YET **`(tilde_T_{18})^{12} = +1` identically** (`12/12` shortest, `15/15` cosets, `80/80` `box3`), order **`12`**, NOT `24`!
   - `E25_Phi18` (`N=25, k=18`): `(tilde_T_{25})^9` gives `8/18` `-1` on shortest, **`(tilde_T_{25})^{18} = +1`** (`18/18` shortest, `63/63` cosets).
   - `E38_Phi30` (`N=38, k=30`): `(tilde_T_{38})^{15}` gives `24/60` `-1` on shortest, **`(tilde_T_{38})^{30} = +1`** (`60/60` shortest).
   - `E12_Phi3` (`k=3`): `(tilde_T_{12})^3 = +1` (`8/8` `box3`); `E13_Phi2` (`k=2`): `(tilde_T_{13})^1 = +1` and `(tilde_T_{13})^2 = +1`.
   - **Universal proof (`by hand`):** For any Tits word `W` satisfying `W(v) = -v`, `sum_t p_t = 2 sum_j v_j == 0 (mod 2)`, and since `exp_i(-v) - exp_i(v) == p_i(v) (mod 2)`, `eta(-v) == eta(v)` always, forcing `W^2(X_v) = +X_v` identically on the entire pocket lattice!

## Failed predictions (reported plainly)
- **P1a FAILED:** `P_F = -1` (128) and `P_F = +1` (112) do NOT separate in mean `||P_pocket(r)||^2` on `E13_Phi8` or ANY of the 5 pockets (`1`, `13/14`, `29/52`, `241/438`, `647/1711` identically on both halves), because both `PF_minus_128` and `PF_plus_112` are exact spherical 2-designs in `R^8`. (Only their higher moments / distributions / zero counts differ.)
- **P1b PARTIAL / NUANCE:** Quarks vs leptons DO separate on all 5 pockets, and `L` vs `R` separates on 4 of 5 (not `E13_Phi8`!); however, pooled `up` vs `down` (`u` vs `d`, `u^c` vs `d^c`, `nu` vs `e`, `e^c` vs `nu^c`) is IDENTICAL in mean on all 5 pockets (`u/d` only splits inside individual copies, and vanishes in `E18` `C1, C2` and `E38` `C3, C4`).
- **P3b FAILED for `E13_Phi8` and `E18_Phi12`:** Predicted `(tilde_T_{13})^8 = -1` (order 16) on `E13_Phi8` and `(tilde_T_{18})^{12} = -1` (order 24) on `E18_Phi12`. In reality, although the half-turn `(tilde_T_N)^{k/2}` attaches nontrivial `-1` signs on `X_v -> eta(v) X_{-v}`, squaring it always yields **`+1` identically** (`order 8` on `E13_Phi8`, `order 12` on `E18_Phi12`, `order 18` on `E25_Phi18`, `order 30` on `E38_Phi30`). Sub-prediction for `E9_Phi5` (`order 5`, `+1`) held.

## Slips caught and fixed during development
1. Leftover duplicate line `T_inv_word = [(i - 1, -1) for i in reversed(G_word)]` in `analyze_tits_on_pocket` raised `TypeError`; removed.
2. Summary loop `for label, _ in ladder_specs:` failed unpacking 3-tuple; fixed to `for label, _, _ in ladder_specs:`.
3. Python 3.9 inline `-c` inspection command hit f-string backslash syntax error; switched to `%` formatting.
4. `results.json` (`2.85s` initial, `4.23s` final) was generated after the final edit and all assertions passed cleanly.

## Limits
- Exact integer and `Fraction` pure Python 3.9 arithmetic only; no numpy/sympy; no Lean proof; one round, not yet read by a hostile reader.
- `box3` checks (`c in {-1, 0, 1}^d`) were run for `d <= 4` (`E9, E13, E18, E12_Phi3, E13_Phi2`); `coset_2^d` checks were run for `d <= 6` (up to `E25_Phi18`); `E38_Phi30` (`d = 8`) checked basis (`16`) + all `60` shortest vectors. The universal proof for even `k` (`T^{k/2} = -I => tilde_T^k = +I`) holds on all of `V_pocket`, while odd `k` (`E9_Phi5`, `E12_Phi3`) was verified on all `2^d` cosets and `box3` (`80` / `8` vectors).
- All Standard Model species and charge names (`tower/charges.py`, `tower/standard_model.py`) are put-in readings marked **shape, not a result**; no comparison with experimental measurements.
