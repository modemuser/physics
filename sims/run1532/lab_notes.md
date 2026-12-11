# Lab Notes: Run 1532 (Wave 10)

Date: 28 Nov 2026
Script: `sims/run1532/run.py` (`python3 sims/run1532/run.py`, pure Python 3.9 stdlib + `tower/`, runtime `20.2645` seconds)
Output: `sims/run1532/results.json`

## Searched first (carried from coordinator)
1. `"weakpair halfday Yukawa E38 4096 cusp transient"` -> 0 records.
2. `"Higgs congruent neutral Steinberg 4096 pocket ladder"` -> 0 records.
3. Prior clean crystal records used: `tower/e8.py`, `tower/charges.py`, `tower/standard_model.py`, `sims/run1511/run.py`, `sims/run1517/run.py`, `CRY-291`, `CRY-295`, `CRY-299`.

## What is put in
- Clean crystal only: `tower/e8.py`, `tower/charges.py`, `tower/standard_model.py`, pure Python 3.9 stdlib (`int`, `Fraction`, `math`, `collections`, `json`).
- Diagrams `C_N` (`N = 8..80`): Bourbaki `E_8` on nodes `1..8` with tail `9..N` attached at node `8` (`(8, 9), (9, 10), ..., (N-1, N)`).
- Bipartite full turn `T_N = G_N * F_N` with `F_N = {i in 1..N : i in {2, 3} or (i >= 5 and i is odd)}` and `G_N = {1..N} \ F_N`.
- Four matter copies (`tower/standard_model.py`, put-in reading): `C1 = (1, 0, 0)`, `C2 = (1, 1, 0)`, `C3 = (1, 1, 1)`, `C4 = (-3, -2, -1)`, 16 roots each, embedded in `Z^{13}` as `v_r = r + (0, 0, 0, 0, 0)`.
- `4,096` orientations of `C_{13}`: each of the `12` edges `{f, g}` (`f in F_{13}`, `g in G_{13}`) has bit `0` for `f -> g` (earlier-acting to later-acting) and bit `1` for `g -> f`. Orientation `000000000000` is `o_bip` (`T_{13} = G_{13} * F_{13}`); orientation `111111111111` is `o_bip^op` (`T_{13}^{-1} = F_{13} * G_{13}`). A source flip at source `v` toggles all incident edge bits and sends `T -> s_v T s_v`, `V_pocket -> s_v(V_pocket)`.

## Pre-run predictions (recorded before running `sims/run1532/run.py`)
- **P1(a) (Permanent top of the 1-node finite Coxeter ladder):** Zero new 1-node deletions `v in 1..N` above `N = 38` produce all-finite ADE components with matching Coxeter number `h` (to `N = infinity` by hand, and checked on `N = 8..80`). Thus `{E9_Phi5, E13_Phi8, E18_Phi12, E25_Phi18, E38_Phi30}` (`v = 5, 6, 7, 8, 9`) is the complete 5-rung finite ladder. (Also note: deleting `v = 3` in Bourbaki `E_8` gives `A_1 + A_{N-2}`, not `A_1 + D_{N-2}`, and `h(A_1) = 2 != N - 1 = h(A_{N-2})` for `N >= 8`.)
- **P1(b) (Cyclotomic factors of `charpoly(T_N)` for `N = 41..80`):** Checking ALL cyclotomic polynomials `Phi_d(t)` with `phi(d) <= N` across `N = 8..80` (verifying `charpoly(T_N) == universal_charpoly(N)` directly against the matrix `T_N` for `N = 8..40`), ONLY `d in {1, 2, 3, 5, 8, 12, 18, 30}` appear as divisors of `charpoly(T_N)` in `N = 8..80`, at exact periodic congruences (`d = 1` at `N = 9` only; `d = 2` at odd `N`; `d = 3` at `N == 0 mod 3`; `d = 5` at `N == 4 mod 5`; `d = 8` at `N == 5 mod 8`; `d = 12` at `N == 6 mod 12`; `d = 18` at `N == 7 mod 18`; `d = 30` at `N == 8 mod 30`), with zero new non-periodic cyclotomic factors in `N = 41..80`. Only the periodic tail repeats of `Phi_8, Phi_{12}, Phi_{18}, Phi_{30}` have `node 10 != 0` (`(L, f_web) != (0, 0)`).
- **P2(a) (Pocket geometry across all 4,096 cuts of `E_{13}`):** All `4,096` acyclic orientations are reachable by Steinberg source flips from `o_bip`, and every single one has a `4D` strictly Euclidean `Phi_8` turning pocket (`dim = 4`, `signature = (4, 0, 0)`, `det(Gram) = 196`, `min_sq = 4`, `8` shortest vectors, `T(o)^4 = -I_4`). However, `zero_nodes = [6]` is NOT invariant across all `4,096` cuts: flipping node `6` after node `5` or `7` makes `b_k[5] != 0`, leaving `zero_nodes = []`.
- **P2(b) (`E_9` dependence of projections):** Across all `4,096` cuts of `C_{13}`, the pairing multisets `(s_1, s_2, s_3, s_4)` and squared projections `||P_{V(o)}(v_r)||^2` on all `64` matter roots (and all `240` E8 roots) depend ONLY on the `8` edge orientations inside `E_9` (`2^8 = 256` states), because `s_{10..13}` fix `E_8` vectors pointwise and the `16` tail orientations are connected by `{10..13}` flips.
- **P2(c) (Copy-split counts across all 4,096 cuts):** Unlike `o_bip` and `o_bip^op` (`CRY-295`), `3 + 1` (`{1, 2, 3}` vs `{4}`) does NOT hold for all `4,096` cuts. We predict `3 + 1` (`{1, 2, 3}` vs `{4}`) holds on a strict subset of cuts (around `512` or `1024` out of `4,096`, controlled by the edges around `{6, 7, 8, 9}`), while other cuts break `{1, 2, 3}` into `2 + 1 + 1`, `2 + 2`, or `1 + 1 + 1 + 1`.

---

## Results (observed in `sims/run1532/run.py`)

### Part 1: Permanent top of the 1-node finite Coxeter ladder (`N = 8..80`, `computed`, `by hand`)
- **P1(a) CONFIRMED:** Across `3,212` 1-node deletions (`v = 1..N` for `N = 8..80`), the exact by-hand classification holds at every step:
  - `v = 1`: 1 connected component `D_{N-1}` (not disconnected).
  - `v = 2`: 1 connected component `A_{N-1}` (not disconnected).
  - `v = 3`: 2 connected components `A_1` (`{1}`, `h = 2`) + `A_{N-2}` (`{2, 4..N}`, `h = N - 1 >= 7`). Never matches `h`.
  - `v = 4` (hub): 3 connected components `A_2` (`h = 3`) + `A_1` (`h = 2`) + `A_{N-4}` (`h = N - 3`). Never matches `h` (`3 != 2`), and `Phi_3` and `Phi_2` have empty intersection.
  - `v in {5, 6, 7, 8, 9}`: 2 finite components `L_v + A_{N-v}` (`L_v = A_4, D_5, E_6, E_7, E_8` with `h_L = 5, 8, 12, 18, 30`). Matching `h_L = N - v + 1` gives uniquely `N = 9, 13, 18, 25, 38` (`E9_Phi5, E13_Phi8, E18_Phi12, E25_Phi18, E38_Phi30`).
  - `v = 10`: left component is affine `tilde_E8` (`det = 0`, infinite).
  - `v >= 11`: left component is hyperbolic `E_{v-1}` (`det = 10 - v < 0`, infinite).
  Therefore `E38_Phi30` (`N = 38`, `v = 9`) is permanently the top of the 1-node finite Coxeter ladder to `N = infinity`.
- **P1(b) CONFIRMED:**
  - Verified `charpoly(T_N) == universal_charpoly(N)` directly against the `N x N` matrix `T_N` for `N = 8..40`.
  - Factored `universal_charpoly(N)` across `N = 8..80` against all `160` cyclotomic polynomials `Phi_d` with `euler_phi(d) <= 80` (`d <= 330`, verified no `d in 331..2500` has `phi(d) <= 80`).
  - Distinct `Phi_d` appearing across `N = 8..80`: **`[1, 2, 3, 5, 8, 12, 18, 30]`** ONLY (`new_ds_41_80 = []`).
  - Exact periodic congruence rules verified on `N = 8..80`: `d = 1` at `N = 9` only (alg mult `2`, geom dim `1`); `d = 2` at odd `N`; `d = 3` at `N == 0 (mod 3)`; `d = 5` at `N == 4 (mod 5)`; `d = 8` at `N == 5 (mod 8)`; `d = 12` at `N == 6 (mod 12)`; `d = 18` at `N == 7 (mod 18)`; `d = 30` at `N == 8 (mod 30)` (`N = 8, 38, 68`).
  - In `N = 41..80`, the ONLY nonzero-`(L, f_web)` pockets (`has_L = True, has_f = True`) are the periodic multi-node repeats:
    - `Phi_8` (`dim = 4`, `8 | N - 5`): `N = 45, 53, 61, 69, 77` (`zero_nodes` every 8 nodes from 6).
    - `Phi_{12}` (`dim = 4`, `12 | N - 6`): `N = 42, 54, 66, 78` (`zero_nodes` every 12 nodes from 7).
    - `Phi_{18}` (`dim = 6`, `18 | N - 7`): `N = 43, 61, 79` (`zero_nodes` every 18 nodes from 8).
    - `Phi_{30}` (`dim = 8`, `30 | N - 8`): `N = 68` (`zero_nodes = [9, 39]`).
    - Notably, `N = 61` (`13 + 6*8 = 25 + 2*18`) hosts TWO simultaneous nonzero-`(L, f_web)` pockets (`Phi_8` and `Phi_{18}`).

### Part 2: All `4,096` mirror orientations (cuts) of `E_{13}` (`computed`, `by hand`)
- BFS via Steinberg source flips from `o_bip` reached all `4,096` orientations (`max_flip_dist = 38`).
- At every single one of the `4,096` orientations `o`:
  - `T(o)^4(b) + b == 0` for all `b in B(o)` (verified directly from topological sort of `o`),
  - `Gram(B(o)) == Gram(B_0)` (`dim = 4`, `signature = (4, 0, 0)`, `det = 196`, `min_sq = 4`),
  - `T(o)^{-1}` in the moving basis `B(o)` has the exact same integer matrix `Tinv_cols_0`,
  - `s6_nontrivial_flips == 0` across the entire BFS, so **`zero_nodes == [6]` on ALL `4,096 / 4,096` cuts**,
  - **Every single one of the `4,096` cuts** splits the four matter copies **`3 + 1` (`{1, 2, 3}` vs `{4}`)**, with **zero exceptions**:
    - Copies `1, 2, 3` sit in a single `<T(o), -I>` orbit on all `4,096` cuts (`dist_vs_Torbit_mismatch = 0`), with the exact same `||P||^2` multiset `{0: 1, 3/7: 4, 4/7: 3, 5/7: 2, 6/7: 2, 8/7: 2, 9/7: 2}`, `mean = 5/7`, `1` zero root each.
    - Copy `4` sits outside the orbit on all `4,096` cuts, with the exact same `||P||^2` multiset `{4/7: 1, 5/7: 2, 8/7: 1, 10/7: 2, 11/7: 2, 12/7: 2, 13/7: 2, 15/7: 2, 16/7: 2}`, `mean = 11/7`, `0` zero roots.
    - Across all `4,096` cuts, the `240`-root `||P||^2` multiset (`6` zero roots), per-copy `(quark_mean, lepton_mean)` (`(16/21, 4/7)` on `C1..C3`, `(34/21, 10/7)` on `C4`), and pooled `(q, l, L, R, up, down) = (41/42, 11/14, 13/14, 13/14, 13/14, 13/14)` are **100% invariant**.
- **What DOES vary across the `4,096` cuts (`computed`, `by hand`):**
  - Projections depend only on the `8` `E_9` edge bits (`256` classes, each constant across all `16` tail orientations `{9..13}`).
  - Individual root projections DO vary across the `256` `E_9` cuts: there are **`96` distinct `240`-root `||P||^2` vectors** (explained by `128` cuts with `bit4 == bit5` pairing under `s_6` to `64` classes + `128` remaining classes = `192`, divided by `2` for global cut reversal `o <-> ~o` giving `192 / 2 = 96`), **`70` distinct `240`-root zero sets**, and **`20` distinct zero-projection SM species triples `(z_1, z_2, z_3)`** across `(C_1, C_2, C_3)` (top two: `(nu^c, e^c, d)` and `(nu^c, e^c, u)`, each occurring on `32` `E_9` cuts = `512` `E_{13}` cuts).

## Failed predictions (reported plainly)
1. **P2(a) part 2 FAILED:** Predicted `zero_nodes = [6]` would break on cuts where node `6` is flipped after node `5` or `7`, leaving `zero_nodes = []`. **Actual result:** `zero_nodes = [6]` holds on **all `4,096 / 4,096` cuts** (`s6_nontrivial_flips = 0`). Reason: `D_5 = {1..5}` and `A_7 = {7..13}` each carry a unique `4D` `Phi_8`-space under any orientation, coupled by `b[4] + b[6] = 0`; whenever `6` is a source or sink, `s_6` already fixes `V(o)` pointwise (`b[3] + b[7] = 0` on `B_0` is the shadow of `F_{13}` invariance).
2. **P2(c) FAILED:** Predicted `3 + 1` (`{1, 2, 3}` vs `{4}`) would hold only on a strict subset of the `4,096` cuts, with other cuts breaking `{1, 2, 3}` into `2 + 1 + 1`, `2 + 2`, or `1 + 1 + 1 + 1`. **Actual result:** **`3 + 1` (`{1, 2, 3}` vs `{4}`) holds on ALL `4,096 / 4,096` cuts**, together with the exact copy `||P||^2` distributions, `<T(o), -I>` orbit partition, zero-root counts, per-copy quark/lepton means, and pooled `L = R = up = down = 13/14`. Only the individual root values (`96` distinct `240`-root vectors) and which SM species sits at zero in `C_1, C_2, C_3` (`20` triples) vary with the cut.

## Slips caught and fixed during run 1532
1. Initial script tried `SM["copies"]` instead of `SM["COPY"]` and `SM["member"]` (`TypeError`); fixed to match `sims/run1517/run.py`.
2. Initial `run_part1()` asserted `len(qb) == alg_dim` for `(N, d) = (9, 1)`, forgetting that `T_9 - I` has a `2x2` Jordan block (`alg_dim = 2`, geometric `dim = 1`); handled explicitly for `(9, 1)`.
3. Initial script took `45.4s` (just over `45s`) due to `79 x 79` `Fraction` determinants in `identify_component` and redundant `Fraction` RREF in Part 2; streamlined both while keeping exact verification, bringing total runtime down to `20.2645s`.

## Limits
- Exact integer and `Fraction` arithmetic; no Lean proof; not yet read by a hostile reader.
- Part 1 verifies `charpoly(T_N) == universal_charpoly(N)` directly for `N = 8..40`, and tests `universal_charpoly(N)` across `N = 8..80` (for `N > 40`, `universal_charpoly` holds by the determinant recurrence of path extensions, and every `Phi_d` kernel was checked directly against `T_N` up to `N = 80`); the 1-node finite Coxeter ladder proof holds to `N = infinity` by hand.
- Part 2 tests all `4,096` cuts of `E_{13}` (`E13_Phi8`); it does not test all `2^{17}` or `2^{24}` or `2^{37}` cuts of `E_{18}`, `E_{25}`, or `E_{38}` (note: by the same `L_v + A_{N-v}` decoupling argument, `zero_nodes = [v]` should also persist across all cuts of those higher rungs, which remains open to verify).
- All Standard Model names (`tower/charges.py`, `tower/standard_model.py`) are put-in readings; any particle-physics comparison is **shape, not a result**. No experimental measurement is touched.
