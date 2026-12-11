# Lab Notes: Run 1539 (Wave 12)

Date: 28 Nov 2026
Script: `sims/run1539/run.py` (`python3 sims/run1539/run.py`, pure Python 3.9 stdlib + `tower/`)
Output: `sims/run1539/results.json`

## Searched first (carried from coordinator)
1. `"chirality revival E9_Phi5 256 cuts Vinberg"` -> 0 records.
2. `"E20 entry spectral dimension return probability E61"` -> 0 records.
3. Prior clean-crystal modules and runs referenced: `tower/e8.py`, `tower/charges.py`, `tower/standard_model.py`, `sims/run1517/run.py`, `sims/run1529/run.py`, `sims/run1532/run.py`, `sims/run1534/run.py`.

## What is put in
- Clean crystal only: `tower/e8.py`, `tower/charges.py`, `tower/standard_model.py`, pure Python 3.9 stdlib (`int`, `Fraction`, `math`, `itertools`, `collections`, `random`, `json`).
- Diagrams `C_N` (`N = 9, 13, 18, 21, 30, 61`): Bourbaki `E_8` on nodes `1..8`, closing node `9` (the ninth mirror where the stack meets `E_8`) attached to `8`, web node `10` attached to `9` (for `N >= 10`), and tail path nodes `11..N`.
- Bipartite full turn `T_N = G_N * F_N` with `F_N = {i in 1..N : i in {2, 3} or (i >= 5 and i is odd)}` and `G_N = {1..N} \ F_N`.
- Four matter copies (`tower/standard_model.py`, put-in reading): `C_1 = (1, 0, 0)`, `C_2 = (1, 1, 0)`, `C_3 = (1, 1, 1)`, `C_4 = (-3, -2, -1)` (16 roots each, embedded in `Z^N` as `v_r = r + (0,) * (N - 8)`), with species names (`u, d, u^c, d^c, nu, e, e^c, nu^c`) and charges (`T3, Y, Q`, colour) from `tower/charges.py` and `tower/standard_model.py` (marked **shape, not a result**).
- Exact `E_9` orientation bit convention of `sims/run1529/run.py` and `sims/run1534/run.py`: `EDGES9_1BASED = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]`, where bit `o_k = 1` means `a -> b` (`a` acts before `b` in evaluation order) and `o_k = 0` means `b -> a`, so `o_bip = (0, 1, 0, 0, 1, 0, 1, 0)` gives `T_9 = G_9 * F_9`.

## Pre-run predictions (written before running `sims/run1539/run.py`)
1. **P1 (`E9_Phi5` all `256` cuts of `E_9`, `zero_node = 5`, `A_4 + A_4`, `dim = 4`, `T_9^5 = +I_4`, `det = 125`, `min_sq = 4`):**
   - `zero_nodes = [5]` holds on `256/256` cuts (`s5_nontrivial = 0`, because `A_4 + A_4` carries a unique `4D` `Phi_5`-module).
   - `2 + 2` (`((1, 2), (3, 4))`) holds on all `256/256` cuts (or breaks on `64/256` aligned cuts just like `E_{18}`/`E_{25}`).
2. **P2 (Periodic repeats `E21_Phi8` across `2^{20}` cuts and `E30_Phi12` across `2^{29}` cuts via `256` `E_9` cuts):**
   - By the Tail-Invariance Theorem (`sims/run1534/run.py`), all `2^{20} = 1,048,576` cuts of `E_{21}` and all `2^{29} = 536,870,912` cuts of `E_{30}` collapse on `E_8` roots to the `256` `E_9` cuts.
   - `E21_Phi8` keeps `zero_nodes = [6, 14]` and `3 + 1` (`((1, 2, 3), (4,))`) across ALL `256/256` `E_9` cuts (hence all `1,048,576` cuts of `E_{21}`), with `96` distinct `240`-root `||P||^2` vectors matching `E13_Phi8`'s exact `20` zero species triples entry-for-entry.
   - `E30_Phi12` keeps `zero_nodes = [7, 19]` across all `256/256` `E_9` cuts and matches `E18_Phi12`'s exact `192` (`2 + 1 + 1`) / `64` (`1 + 1 + 1 + 1` at `o_5 == o_6 == o_7`) split entry-for-entry across all `256` `E_9` cuts (hence all `536,870,912` cuts of `E_{30}`).
3. **P3 (All `256` `E_9` cuts of `E_{61}`'s `10D` double pocket `V_8 (+) V_{18}`):**
   - `V_8(o) perp V_{18}(o)` holds on all `256/256` cuts (`s_v` is a `C_{61}`-isometry), with `zero_nodes` invariant (`[6, 14, 22, 30, 38, 46, 54]` for `V_8` and `[8, 26, 44]` for `V_{18}`).
   - Because `V_{18}` itself breaks `3 + 1 -> 2 + 1 + 1` on `64/256` cuts (`o_5 == o_6 == o_7`), `E_{61}`'s `10D` pocket `||P_{10}||^2 = ||P_8||^2 + ||P_{18}||^2` takes at least `2` shapes across the `256` cuts (`2 + 1 + 1` and possibly `3 + 1` on cuts where `V_8` and `V_{18}` align, or `1 + 1 + 1 + 1` on `o_5 == o_6 == o_7`).

---

## Results (`python3 sims/run1539/run.py`, `8.5924` seconds)

### Part 1: Complete 5-rung ladder all-cut audit with `E9_Phi5` (`256` cuts of `E_9`, `computed`, `by hand`)
- **Lattice invariants (`256/256` cuts, `0.846s`):**
  - `dim = 4`, `det = 125 = 5^3`, `min_sq = 4` (`10` shortest vectors in two `5`-cycles), `Phi_5(T_9(o)) == 0`, `T_9(o)^5 == +I_4`, and `Gram(B(o)) == Gram(B_0)` hold on **all `256/256` cuts** (`max_e9_flip_dist = 19`).
  - **`zero_nodes = [5]` holds on `256/256` cuts** (`sv_all256_nontrivial_by_node = {5: 0}`). Thus across the entire 5-rung finite Coxeter ladder (`E9_Phi5, E13_Phi8, E18_Phi12, E25_Phi18, E38_Phi30`), `zero_nodes = [v]` (`v = 5, 6, 7, 8, 9`) is `100%` invariant across ALL `2^{N-1}` cuts!
- **Copy split and labeled pairings (`P1` CONFIRMED, `computed`):**
  - Unordered copy split **`2 + 2`** and a single unordered 4-copy `||P||^2` multiset tuple (`{0: 1, 4/5: 7, 6/5: 6, 2: 2}` x 2, `mean = 21/20` vs `{0: 2, 4/5: 6, 6/5: 7, 2: 1}` x 2, `mean = 19/20`) hold on **ALL `256/256` cuts**.
  - However, the **labeled** `2 + 2` pairing permutes across all `3` pairings of `{1, 2, 3, 4}` (`min_det_bits = [5, 6, 7]`, the tail bits `(6, 7), (7, 8), (8, 9)`):
    - `((1, 2), (3, 4))`: **`128/256` cuts**, `o_5 ^ o_6 = 1`.
    - `((1, 3), (2, 4))`: **`64/256` cuts**, `o_5 == o_6 != o_7`.
    - `((1, 4), (2, 3))`: **`64/256` cuts**, **`o_5 == o_6 == o_7`**! Here the aligned `64/256` cuts do not break `2 + 2` in shape; instead they pair `C_1` with `C_4` and `C_2` with `C_3`.
  - Under `<T_9(o), -I>` alone, all `4` copies sit in separate orbits (`1 + 1 + 1 + 1` on `256/256` cuts, `dist_vs_torbit_mismatch = 256`), because `T_9` has odd order `5` and the pairing is enforced by `F_9` (not `T_9`).
- **`240`-root vectors, zero sets, and Standard Model means (`computed`, `shape, not a result`):**
  - Distinct `240`-root `||P||^2` vectors: **`96`** (`(64 + 128) / 2 = 96`, exact same `s_5`-pairing + reversal `o <-> ~o` as `E_{13}/E_{18}/E_{25}`); `1` `240`-root multiset (`{'0': 20, '4/5': 100, '6/5': 100, '2': 20}`); **`96` distinct `240`-root zero sets**; **`22` distinct matter zero-species tuples** (`min_det_bits = [2, 3, 4, 5, 6, 7]`, independent of colour bits `o_0, o_1`).
  - Ordered per-copy `(quark_mean, lepton_mean)` takes **`6` variants** (`min_det_bits = [3, 4, 5, 6, 7]`: `3` labeled `2 + 2` pairings x `2` `o_3 ^ o_4` states: `((1, 6/5), (9/10, 11/10))` vs `((16/15, 1), (29/30, 9/10))`).
  - Pooled `(q, l, L, R, up, down)` takes **`2` variants** (`min_det_bits = [3, 4]`, controlled by `o_3 ^ o_4`):
    - `o_3 ^ o_4 = 1` (`128` cuts): `(19/20, 23/20, 23/20, 17/20, 1, 1)`.
    - `o_3 ^ o_4 = 0` (`128` cuts): `(61/60, 19/20, 21/20, 19/20, 1, 1)`.
    Both keep `up == down == 1` and show `L != R` (`23/20 != 17/20` and `21/20 != 19/20`), matching the universal `o_3 ^ o_4` toggle of `E_{18}, E_{25}, E_{38}`.

### Part 2: Periodic repeats `E21_Phi8` (`2^{20}` cuts) and `E30_Phi12` (`2^{29}` cuts) vs `E13_Phi8` and `E18_Phi12` (`computed`, `by hand`)
- **Tail-Invariance Theorem verified (`20` random `{10..N}` flip walks each, `20` distinct tail orientations each):**
  - Both `E21_Phi8` (`det = 1156 = 34^2`, `min_sq = 6`, `num_shortest = 8`, `zero_nodes = [6, 14]`) and `E30_Phi12` (`det = 5476 = 74^2`, `min_sq = 10`, `num_shortest = 12`, `zero_nodes = [7, 19]`) preserve `all_240_pair_vecs_identical = True`, `zero_nodes`, `Phi_h(T_N) = 0`, `T_N^{h/2} = -I`, and `s_{10..N}(v_r) == v_r` on all `240` roots.
- **`E21_Phi8` vs `E13_Phi8` across all `256` `E_9` cuts (covering all `1,048,576` cuts of `E_{21}`, `P2` CONFIRMED):**
  - `zero_nodes = [6, 14]` holds on `256/256` cuts (`sv_all256 = {6: 0, 14: 0}`).
  - Copy split **`3 + 1` (`((1, 2, 3), (4,))`)** holds on **`256/256` `E_9` cuts** (hence all `1,048,576` cuts of `E_{21}`!), with `96` distinct `240`-root `||P||^2` vectors, `1` `240`-root multiset, and `70` zero sets.
  - **Entry-for-entry `256/256` match (`E13_Phi8` vs `E21_Phi8`):** `split_str`, `labeled_groups`, `mean_groups`, `matter_zero_species` (`20` exact triples), `240`-root zero sets (`70` sets), `240`-root vector equivalence classes (`96` classes), `per_copy_ql` (`1` invariant: `(26/51, 6/17)` on `C_1..C_3`, `(50/51, 14/17)` on `C_4`), and `pooled_ql_lr_ud` (`(32/51, 8/17, 10/17, 10/17, 10/17, 10/17)`) all match entry-for-entry across all `256` `E_9` cuts!
- **`E30_Phi12` vs `E18_Phi12` across all `256` `E_9` cuts (covering all `536,870,912` cuts of `E_{30}`, `P2` CONFIRMED):**
  - `zero_nodes = [7, 19]` holds on `256/256` cuts (`sv_all256 = {7: 0, 19: 0}`).
  - Split shapes **`2 + 1 + 1`** on `192/256` `E_9` cuts (`128` `((1, 2), (3,), (4,))` at `o_5 ^ o_6 = 1`, `64` `((1, 3), (2,), (4,))` at `o_5 == o_6 != o_7`) and **`1 + 1 + 1 + 1`** on `64/256` `E_9` cuts (`o_5 == o_6 == o_7`), with `96` distinct `240`-root `||P||^2` vectors, `1` `240`-root multiset, and `37` zero sets.
  - **Entry-for-entry `256/256` match (`E18_Phi12` vs `E30_Phi12`):** `split_str`, `labeled_groups`, `mean_groups`, `matter_zero_species`, `240`-root zero sets (`37` sets), `240`-root vector equivalence classes (`96` classes), `per_copy_ql` (`6` variants), and `pooled_ql_lr_ud` (`2` variants toggled by `o_3 ^ o_4`: `(289/888, 103/296, 3/8, 85/296, 49/148, 49/148)` vs `(99/296, 95/296, 107/296, 89/296, 49/148, 49/148)`) all match entry-for-entry across all `256` `E_9` cuts!

### Part 3: All `256` `E_9` cuts of `E_{61}`'s `10D` double pocket (`V_8 (+) V_{18}`) (`computed`, `by hand`)
- **Invariants across all `256/256` `E_9` cuts (and `10` random `{10..61}` tail walks, `2.618s`):**
  - **`V_8(o) perp V_{18}(o)` holds on `256/256` cuts** (`orth_failures_across_256 = 0`), with `Gram_8(o) == Gram_8(0)` (`det = 64516`), `Gram_{18}(o) == Gram_{18}(0)` (`det = 3054243`), `Phi_8(T_{61}(o))(B_8) = 0`, `Phi_{18}(T_{61}(o))(B_{18}) = 0`, `zn8 = [6, 14, 22, 30, 38, 46, 54]` (`256/256`), and `zn18 = [8, 26, 44]` (`256/256`).
  - `all240_zero_count = 0` on **all `256/256` cuts** (`distinct_240_zero_sets = 1`, `matter_zeros = {0: 256}`): the zero sets of `V_8` and `V_{18}` never overlap on any of the `240` `E_8` roots at any cut.
  - Because `zero_nodes(V_8)` and `zero_nodes(V_{18})` are disjoint, no single reflection `s_v` fixes both subspaces simultaneously; only global cut reversal `o <-> ~o` pairs cuts, giving **`128` distinct `240`-root `||P_{10}||^2` vectors** (`256 / 2 = 128`, vs `96` on `V_8` alone and `96` on `V_{18}` alone) and `1` `240`-root multiset.
- **Copy splits on `||P_{10}||^2` multiset vs `||P_{10}||^2` means (`P3` PARTIALLY CONFIRMED / PARTIALLY FAILED):**
  - **NO cut restores `3 + 1` on the `10D` multiset!** Maximum symmetry on `||P_{10}||^2` multiset across all `256` `E_9` cuts (hence all `2^{60}` cuts of `E_{61}`) is **`2 + 1 + 1`** (`192/256` cuts), while the `64` aligned cuts `o_5 == o_6 == o_7` drop to **`1 + 1 + 1 + 1`**:
    1. `o_5 ^ o_6 = 1` (`128` cuts, including `o_bip`): `V_8` is `3 + 1`, `V_{18}` is `3 + 1`, `10D` multiset is **`2 + 1 + 1 ((1, 2), (3,), (4,))`**, while `10D` **copy means** are **`3 + 1 ((1, 2, 3), (4,))`**.
    2. `o_5 == o_6 != o_7` (`64` cuts): `V_8` is `3 + 1`, `V_{18}` is `3 + 1`, `10D` multiset is **`2 + 1 + 1 ((1, 3), (2,), (4,))`**, while `10D` **copy means** remain **`3 + 1 ((1, 2, 3), (4,))`**.
    3. `o_5 == o_6 == o_7` (`64` cuts): `V_8` is `3 + 1`, `V_{18}` breaks to `2 + 1 + 1 ((1, 2), (3,), (4,))`, `10D` multiset breaks to **`1 + 1 + 1 + 1 ((1,), (2,), (3,), (4,))`**, and `10D` **copy means** break to **`2 + 1 + 1 ((1, 2), (3,), (4,))`** (`mean(C_1) = mean(C_2) = 308533/768858`, `mean(C_3) = 172745/384429`, `mean(C_4) = 229898/384429`).
  - **Quark/lepton means (`shape, not a result`):** `4` ordered per-copy `(q, l)` variants (`96, 96, 32, 32`, split by `o_3 ^ o_4` and `o_5 == o_6 == o_7`), and `2` pooled `(q, l, L, R, up, down)` variants toggled by `o_3 ^ o_4`:
    - `o_3 ^ o_4 = 1` (`128` cuts): `(126413/256286, 284635/768858, 370447/768858, 340729/768858, 177794/384429, 177794/384429)`.
    - `o_3 ^ o_4 = 0` (`128` cuts): `(128191/256286, 268633/768858, 181223/384429, 174365/384429, 177794/384429, 177794/384429)`.

## Failed predictions (reported plainly)
1. **P3 PARTIALLY FAILED (`no 3 + 1 cut in E_{61}`):** Predicted `E_{61}`'s `10D` pocket would take at least `2` shapes across the `256` cuts, possibly including `3 + 1` where `V_8` and `V_{18}` align. Actual: **`3 + 1` NEVER occurs on the `10D` `||P_{10}||^2` multiset** (`0/256` cuts); instead the `2` multiset shapes are **`2 + 1 + 1` (`192/256`: `128` `((1,2),(3),(4))`, `64` `((1,3),(2),(4))`)** and **`1 + 1 + 1 + 1` (`64/256` at `o_5 == o_6 == o_7`)**, while `10D` **means** take `3 + 1` (`192/256`) and `2 + 1 + 1` (`64/256`).
2. **P1 and P2 PASSED** (`E9_Phi5` keeps `zero_nodes = [5]` and `2 + 2` on `256/256` cuts while cycling labeled `2 + 2` pairs across all `3` pairings; `E21_Phi8` matches `E13_Phi8` entry-for-entry across `256/256` cuts; `E30_Phi12` matches `E18_Phi12` entry-for-entry across `256/256` cuts).

## Slips caught and fixed
- None in `sims/run1539/run.py` (`8.5924s` total runtime; explicitly handled odd `k_phi = 5` without assuming `T^{k/2} = -I`).

## Limits
- Exact integer and `Fraction` arithmetic; one round, not yet read by a hostile reader; no Lean proof.
- All Standard Model labels (`tower/charges.py`, `tower/standard_model.py`) are put-in readings; any physics comparison is **shape, not a result**. No experimental measurement is touched.

