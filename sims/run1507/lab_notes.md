# Run 1507 lab notes: Why node 6 keeps firing (N = 8..18) and auditing 2/9

Date: 28 Nov 2026. Clean crystal ONLY (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, `tower/wires.py`, and clean atlas sheets in `notes/atlas-stack-web/`). Pure Python 3.9 stdlib (`fractions.Fraction`, `math`, `itertools`, `collections`, `json`). Runtime: `16.907s`. No experimental measurements touched.

## Searched first (from coordinator)

1. "Heisenberg Clifford imaginary multiplicity Peterson node six": `CRY-282` (`P_F` fails to commute only with node 6).
2. "two ninths Lehmer reduced mass inside vector co-moving": `CRY-265` (`2/9` squared distance in three-fold part of turn), `CRY-268` (`2/9 = (1 - cos^2)/4` at `cos = 1/3`), `CRY-270` (lowest level-3 tilt has square `2/9`).

## What is put in

- **Part A (node 6 across `C_N`, `N = 8..18`):**
  - The diagram `C_N` (`N = 8..18`): nodes `1..8` from `tower/e8.py` (`EDGES = [(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8)]`), node 9 (the closing node, the ninth mirror) on node 8, node 10 on node 9, and nodes `11..N` in a straight chain `(10,11), ..., (N-1, N)`.
  - Bipartite two-colouring of `C_N`: `F_N = {i in 1..N : i in {2, 3, 5, 7, 9, 11, 13, 15, 17}}`, `G_N = {i in 1..N : i in {1, 4, 6, 8, 10, 12, 14, 16, 18}}`, and full bipartite turn `T_N = G_N * F_N`.
  - Web coordinates `(x, L, f; k_1, ..., k_{N-10})` for `N >= 10` as in `tower/stack.py` and `step-e12-and-e13.md`: `L = c[9]` (node 10), `f_web = c[8] - c[9] + (c[10] if N >= 11 else 0)` (since `y = c[:10] - k_1 * omega` with `omega[8] = -1`).
  - Matter + mirror `128` vs non-matter `112` split from `tower/standard_model.py` (`COPY` triples on nodes 6, 7, 8) and the unique mod-2 key `k = (0, 1, 0, 0, 1, 0, 0, 0)` (`e_2 + e_5`).
- **Part B (auditing `2/9`):**
  - All `256` acyclic orientations (cuts) of the 9-node tree `EDGES9 = e8.EDGES + [(0, 8)]` (node 0 = closing node, nodes `1..8` = E8 nodes), giving 256 9-mirror turns `T_9`, their E8 linear parts `W`, drift vectors `t`, day vectors `T_day`, and centre-line points `p_centre` solving `(I - W) p_centre = t_perp` with `pair8(p_centre, T_day) = 0`.
  - Light directions `(y, m, g)` (`pair8(y, y) = 2 m g`, level `m`, frame `g`) and cosine `(g - m) / (g + m)` against `d = (0, 0, 1)` seen from the middle line `(0, 1, 1)` (`the-tenth-mirror-and-the-observer.md`), alongside `tower/stack.py` `shares(run_of(m, m + g))`.
  - All `6561` cosets of `E8 / 3 E8` (`levels-two-and-three.md`) and `E12`'s `Phi_3` turning plane (`step-e12-and-e13.md`).

## Pre-run predictions (written BEFORE running `run.py`)

- **P1:** 1-node deletions matching finite Coxeter number `h` across `N = 8..18` occur only at `(N=9, j=5)` (`A4 + A4`, `h=5`), `(N=13, j=6)` (`D5 + A7`, `h=8`), and `(N=18, j=7)` (`E6 + A11`, `h=12`, creating `Phi_12` and `Phi_3` pockets in `T_18` with nonzero `(L, f)`).
- **P2:** Shared cyclotomic factors from `gcd(h_1, h_2) > 1` (e.g. `N=11, 16, 17`) produce `Phi_2` lines with nonzero `(L, f)` in `T_11, T_16, T_17`.
- **P3:** Node 6 deletion sequence across `N = 8..18` gives `D5 + A_{N-6}`, `det = 4 * (N - 5)`, `h = (8, N - 5)`, matching only at `N = 13`.
- **P4:** Among `s_1..s_8` and `s_9`, ONLY `s_6` mixes `128` and `112` (`56` roots each way), because `pair(e_2 + e_5, e_6) = -1` is odd while all others are even; the `112` roots form a closed `D_8` subsystem.
- **P5:** Across ALL `256` cuts of `EDGES9`, `charpoly(W) = Phi_1 * Phi_2 * Phi_3 * Phi_5` and `(r2^2, r3^2, r5^2) = (1/8, 2/9, 2/5)` identically (`256/256`).
- **P6:** `CRY-268` gives `m * g / (m + g)^2 = 2/9` at `(1, 2)` and `(2, 1)`; `CRY-270` gives `{0, 2/9, 4/9, 2/3, 8/9}` on `E8 / 3 E8`; `2/9` does NOT appear in E8 root projections onto `E12_Phi3` or single `A_2`.

## Results (`computed`, exact integers and Fractions)

### Part A: Node 6 across `N = 8..18` and inside E8

1. **1-node deletions matching finite Coxeter number `h` (`N = 8..18`):**
   - `(N = 9, node 5)`: `A4 + A4` (both `h = 5`, `det = 25`, no node 10).
   - `(N = 13, node 6)`: `D5 + A7` (both `h = 8`, `det = 32`, `L != 0` and `f_web != 0` in `T_13_Phi8`).
   - `(N = 18, node 7)`: `E6 + A11` (both `h = 12`, `det = 36`, `L != 0` and `f_web != 0` in `T_18_Phi12`).
   - No other `(N, j)` in `N = 8..18` matches Coxeter numbers.

2. **All cyclotomic turning subspaces of `T_N` across `N = 8..18`:**
   - `T_8`: `Phi_30` (dim 8, `E8`).
   - `T_9`: `Phi_1` (dim 1, null `E9`), `Phi_2` (`4 x A1`, drop `{1,3,4,6,8}`), `Phi_3` (`3 x A2`, drop `{2,4,7}`), `Phi_5` (`2 x A4`, drop `{5}`).
   - `T_10`: none (`rem_deg = 10`).
   - `T_11`: `Phi_2` (dim 1, `5 x A1`, drop `{1,3,4,6,8,10}`, `L = 0, f_web = 0`).
   - `T_12`: `Phi_3` (dim 2, `4 x A2`, drop `{2,4,7,10}`, `L = 0, f_web = 0`).
   - `T_13`: `Phi_2` (dim 1, `6 x A1`, drop `{1,3,4,6,8,10,12}`, `L = 0, f_web = 0`) and **`Phi_8` (dim 4, `D5 + A7`, drop `{6}`, `L != 0, f_web != 0`)**.
   - `T_14`: `Phi_5` (dim 4, `3 x A4`, drop `{5,10}`, `L = 0, f_web = 0`).
   - `T_15`: `Phi_2` (dim 1, `7 x A1`, `L = 0, f_web = 0`) and `Phi_3` (dim 2, `5 x A2`, drop `{2,4,7,10,13}`, `L = 0, f_web = 0`).
   - `T_16`: none (`rem_deg = 16`).
   - `T_17`: `Phi_2` (dim 1, `8 x A1`, `L = 0, f_web = 0`).
   - `T_18`: `Phi_3` (dim 2, `6 x A2`, drop `{2,4,7,10,13,16}`, `L = 0, f_web = 0`) and **`Phi_12` (dim 4, `E6 + A11`, drop `{7}`, `L != 0, f_web != 0`)**.
   - **Result:** In `E10..E17` (all 8 diagrams above the stack through 17 nodes), `E13_Phi8` at **node 6** is the **unique** finite turning pocket with nonzero `(L, f_web)`. The next one occurs at `N = 18` (deleting node 7, `E6 + A11`, `h = 12`).

3. **Node 6 sequence across `N = 8..18` (`D5 + A_{N-6}`):**
   - `N = 8..18`: `det = 4 * (N - 5)` (`12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52`), `h = (8, N - 5)` (`(8,3)` through `(8,13)`).
   - `N = 9` (`8` vs `4`, factor 2, `gcd = 4`), `N = 13` (`8 = 8`, unique match), `N = 17` (`8` vs `12`, `gcd = 4`).

4. **Action of `s_1..s_8` and `s_9` (`THETA`) on `128` matter+mirror vs `112` non-matter (`D8`, `det = 4`):**
   - `s_1..s_5, s_7, s_8, s_9`: each has `pair(e_2 + e_5, r)` even (`0, 2, 0, -2, 2, 0, 0, 0`), so **0** roots cross between `128` and `112` (`128 -> 128 = 128`, `112 -> 112 = 112`).
   - `s_6` (node 6, which itself sits in `128` as `nu^c` of copy `(1,0,0)`): `pair(e_2 + e_5, e_6) = -1` (odd), so **112** roots cross the cut (`128 -> 112 = 56`, `112 -> 128 = 56`, `128 -> 128 = 72`, `112 -> 112 = 56`, fixed `70` in `128` and `56` in `112`).
   - One-line algebraic reason: `e_6` is the sole simple node with odd pairing against the matter-sign key `e_2 + e_5` (at hub 4, `-1 + -1 = -2` cancels mod 2) and is the sole link disconnecting `D5` (nodes `1..5`, inside `112`) from `A3 = blind(5)` (nodes `7, 8, -THETA`, inside `112`).

### Part B: Auditing `2/9` across the clean crystal

1. **All 256 orientations (cuts) of `EDGES9` (`CRY-265`):**
   - In **256 of 256** cuts: `charpoly(W) = Phi_1 * Phi_2 * Phi_3 * Phi_5`, `|P_k(THETA)|^2 = (1/2, 2/3, 4/5)`, and the nought place `p(0)` has exact squared radii **`(r2^2, r3^2, r5^2) = (1/8, 2/9, 2/5)`** (total `269/360`).
   - Algebraic mechanism (`by hand`, verified `256/256`): `s_1..s_8` fix `p(0)`, while flipping the `(8, 9)` edge shifts `p_k` by `P_k(THETA) = (W_k^{-1} - I) p_k`, mapping `p_k -> W_k^{-1} p_k` of identical norm. In `Phi_3`, `|W_3^{-1} - I|^2 = |e^{2pi i/3} - 1|^2 = 3`, so `r3^2 = |P_3(THETA)|^2 / 3 = (2/3) / 3 = 2/9`.
   - On `Phi_5`, `((W + W^-1) u_5, u_5) = -2/5`, confirming `P_5(THETA)` splits equally (`2/5 + 2/5`) across the two golden-ratio 2-planes.
2. **`CRY-268`:** `(1 - cos^2) / 4 = m * g / (m + g)^2 = stack.shares(run_of(m, m + g))["product"]`, hitting `2/9` at `(m, g) = (1, 2)` and `(2, 1)` (`cos = +-1/3`).
3. **`CRY-270`:** Across all `6561` cosets of `E8 / 3 E8`, minimum vector squares are `{0: 1, 2: 240, 4: 2160, 6: 2240, 8: 1920}`, giving level-3 minimum tilt squares `{0: 1, 2/9: 240, 4/9: 2160, 2/3: 2240, 8/9: 1920}` (smallest nonzero tilt `|root / 3|^2 = 2/9`, shallow holes `8/9`).
4. **`E12_Phi3` and `A_2` projections:** E8 root squared projections onto `E12_Phi3` are `{0: 72, 1/2: 162, 3/2: 6}`, and onto single `A_2` (`{1,3}` or `blind(6)`) are `{0: 72, 2/3: 162, 2: 6}`. `2/9` does NOT appear in either.

## Failed predictions, slips, and limits

- **Failed prediction P2 (part 1):** Predicted `T_16` would have a `Phi_2` factor from deleting node 3 (`A_1 + A_{13}`). In fact, deleting node 3 from `C_{16}` leaves `A_1 + A_{14}` (`h = 2, 15`, `gcd = 1`), and `T_{16}` has **no** cyclotomic factors (`rem_deg = 16`).
- **Failed prediction P2 (part 2):** Predicted `Phi_2` in `T_{11}, T_{17}` (and `Phi_3` in `T_{18}`) would have nonzero `(L, f_web)`. In fact, `T_{11}, T_{13}, T_{15}, T_{17}` (`Phi_2`) all vanish on `{1,3,4,6,8,10,...}` (`L = 0, f_web = 0`), and `T_{18}`'s `Phi_3` vanishes on `{2,4,7,10,13,16}` (`L = 0, f_web = 0`, because node 10 sits at position 3 of `A_{11}` where `Phi_3` eigenvectors vanish). Only `E13_Phi8` and `E18_Phi12` have nonzero `(L, f_web)`.
- **Slips during script authoring:**
  1. First run of `run.py` hit an `AssertionError` in `identify_component` because `subC[i][i] = 2 != 0` included self-loops when scanning neighbours; fixed by adding `j != branch_idx` and `j != cur`.
  2. Initial run checked `b[8] - b[9]` for `has_f` instead of `f_web = b[8] - b[9] + (b[10] if N >= 11 else 0)`; fixed and re-run cleanly in `16.907s`.
- **Limits:** Exact integer and Fraction arithmetic; one round, not yet read by a hostile reader; no Lean proof; `T_N` checked for `N = 8..18` only.
