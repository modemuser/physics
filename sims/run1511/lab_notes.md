# Lab Notes: Run 1511 (Wave 4: E18_Phi12, 1-node matching ladder N=8..40, E10 L=2 excess, and L=3 Peterson multiplicities)

28 Nov 2026. Clean crystal ONLY (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`). Pure Python 3.9 stdlib (`fractions.Fraction`, `math`, `json`, `collections`). No `.venv`, no `numpy`, no `sympy`. Zero long dashes.

## Searched first (carried from coordinator)
1. `"Heisenberg Clifford imaginary multiplicity Peterson node six"`: CRY-282, CRY-287 (`E13_Phi8` at node 6 is unique across `E10..E17`; `E18_Phi12` at node 7 -> `E_6 + A_{11}` is next at `N = 18`).
2. `"two ninths Lehmer reduced mass inside vector co-moving"`: CRY-288 (`E10` `L = 2` multiplicities tie `L = 1` at `m = 2` and exceed `L = 1` by `+1, +8, +43, +184, +683, +2280` for `m = 3..8`, independent of `L = 2` orbit).

## What is put in
- **Diagrams `C_N` (`N = 8..40`):** nodes `1..8` from `tower/e8.py`, node `9` (the closing node, the ninth mirror where the stack meets E8) on node `8`, node `10` on node `9` (making the web), nodes `11..N` in a straight line `(10, 11), ..., (N-1, N)`.
- **Bipartite full turns `T_N = G_N * F_N`:** `F_N = {i in 1..N : i in {2, 3, 5, 7, 9, 11, ...}}`, `G_N = {i in 1..N : i in {1, 4, 6, 8, 10, 12, ...}}`.
- **Web coordinates (`N >= 10`):** `L = c[9]`, `f_web = c[8] - c[9] + (c[10] if N >= 11 else 0)`, `x[i] = c[i] - c[8] * DELTA[i]` (`i = 0..7`), `k_j = c[9 + j]` (`j = 1..N-10`).
- **Standard Model readings (`tower/charges.py`):** `weak` (`T3`), `hyper_A` (`Y`), `electric` (`Q`), `colour` read on the `x` part of `E18_Phi12` basis and shortest vectors (shape, not a result).
- **E10 `L = 2` and `L = 3` Peterson recursion:** `Q(E8) / 2 Q(E8)` (3 orbits) and `Q(E8) / 3 Q(E8)` (5 orbits: `0, r, h2, h3, h4_shallow`, sizes `1, 240, 2160, 2240, 1920`), exact Peterson recursion using E8 shells `H[0..5]`, with `c3[(0, -9)] = 1/3` for `3 * (L = 1 real root)`.

## Pre-run predictions (written before running `run.py`)
1. **P1 (`E18_Phi12` explicit solution):**
   - `ker(Phi_12(T_18))` (`Phi_12(t) = t^4 - t^2 + 1`) will have dimension `4`, Euclidean signature `(4, 0, 0)` under `C_18`, `T_18^6 = -I` and `T_18^12 = +I`, and zero node `{7}` (leaving `E_6 + A_{11}`), with nonzero `(L, f_web)` on all basis vectors.
   - By analogy with `E13_Phi8` (`det = 196`, min sq `4`), I predict `E18_Phi12` will have minimum nonzero `C_18`-square `4`, `L = +-1` on its LLL Z-basis, and a single 4-cycle (up to sign) under `T_18`.
2. **P2 (1-node deletion ladder and intermediate `N = 19..40`):**
   - Across `N = 8..40`, exact Coxeter matches (`h_1 = h_2`) with all components finite will occur at `N = 9` (node 5: `A_4 + A_4`, `h = 5`), `N = 13` (node 6: `D_5 + A_7`, `h = 8`), `N = 18` (node 7: `E_6 + A_{11}`, `h = 12`), `N = 25` (node 8: `E_7 + A_{17}`, `h = 18`), and `N = 38` (node 9: `E_8 + A_{29}`, `h = 30`).
   - For intermediate `N = 19..40`, I predict nonzero-`(L, f_web)` cyclotomic factors from divisor matches: `Phi_8` at `N = 21, 29, 37` (from `D_5 + A_{N-6}` at node 6, `8 | N - 5`) and `Phi_12` at `N = 30` (from `E_6 + A_{23}` at node 7, `12 | N - 6`), while deleting node 8 (`E_7`) or node 9 (`E_8`) yields no intermediate nonzero-`(L, f_web)` pockets in `19..39`.
3. **P3 (`L = 2` excess generating function):**
   - Computing `xi_2(q) = sum_{m >= -1} mult_L2(m) q^{m+1}` through `m = 9` (`q^{10}`) and multiplying by `phi(q)^8 = prod_{k>=1} (1 - q^k)^8`, the excess `(xi_2(q) - xi_1(q)) * phi(q)^8` starts `q^4 - q^6 + q^8 + ...` and will match an exact closed q-series identity (in terms of `phi(q)` / Eisenstein / Lambert series).
4. **P4 (`L = 3` Peterson multiplicities and orbit splitting):**
   - All `s_10`-linked values will match `L = 1` and `L = 2`: `(0, 3, 1) = 726`, `(r, 3, 1) = 192`, `(h2, 3, 1) = 44`, `(h3, 3, 1) = 8`, `(h4, 3, 1) = 1`, `(0, 3, 2) = 22712`, `(r, 3, 2) = 7747`, `(h2, 3, 2) = 2472`.
   - At `m = -1, 0, 1, 2`, `mult_L3` will tie across orbits (`1, 8, 44, 192`), in particular `(h4, 3, 2) = (r, 3, 1) = 192`.
   - At `m = 3`, `mult_L3` will split between orbits for the first time: `orb 0` (`(0, 3, 1)`) = `726` vs `orb 3` (`(h3, 3, 2)`) = `727`.
   - At `m = 5` and `m = 6`, `orb 4` (`(h4, 3, 3)`) will exceed `orb 1` (`(r, 3, 2) = 7747`), and `orb 3` (`(h3, 3, 3)`) will exceed `orb 0` (`(0, 3, 2) = 22712`).

---

## Results (`python3 sims/run1511/run.py`, `13.221` seconds, `sims/run1511/results.json`)

1. **`E18_Phi12` exact solution (computed):**
   - `ker(Phi_12(T_18))` has dimension `4`, Euclidean signature `(4, 0, 0)`, `det(Gram) = 676 = 26^2`, minimum nonzero `C_18`-square `6`, `12` shortest vectors (`6` antipodal pairs in a single 12-cycle under `T_18`), zero node `[7]` (orthogonal to node 7, leaving `E_6 + A_{11}`), `T_18^6 = -I`, `T_18^12 = +I`, and `(T_18 + T_18^-1)^2 = 3 * I_4`.
   - LLL Z-basis `b0..b3` (all square `6`):
     * `b0 = [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0]`, `(L, f_web) = (0, -1)`, `x = e_2` (`sq = 2`, `Q = 1, Y = 0, T3 = 1, colour = (0, 0)`).
     * `b1 = [0, 1, 0, 1, 0, 0, 0, 0, 0, -1, -1, -1, 0, -1, -1, -1, 0, 0]`, `(L, f_web) = (-1, 0)`, `x = e_2 + e_4` (`sq = 2`, `Q = -1/3, Y = -5/6, T3 = 1/2, colour = (0, -1)`).
     * `b2 = [0, 0, 1, 1, 1, 0, 0, 0, -1, -1, -1, -1, -2, -1, -1, -1, -1, 0]`, `(L, f_web) = (-1, -1)`, `x = [2, 3, 5, 7, 6, 4, 3, 2]` (`sq = 4`, `Q = -1/3, Y = 1/6, T3 = -1/2, colour = (-1, 1)`).
     * `b3 = [1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1, -2, -2, -2, -1, -1, -1, -1]`, `(L, f_web) = (-1, -1)`, `x = [3, 3, 5, 7, 6, 5, 3, 1]` (`sq = 4`, `Q = -1/3, Y = 1/6, T3 = -1/2, colour = (1, 0)`).
   - `Gram = [[6, 1, -1, -3], [1, 6, -3, -1], [-1, -3, 6, 0], [-3, -1, 0, 6]]`.
   - `T_sub = [[0, 0, 1, 0], [-1, 0, 0, 1], [0, 0, 0, 1], [0, 1, 0, 0]]`, `F_sub = [[-1, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]]`, `G_sub = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]`.

2. **1-node deletion ladder and universal `charpoly(T_N)` across `N = 8..40` (computed):**
   - Verified `(t - 1) * charpoly(T_N) == t^(N+1) - t^(N-1) - t^(N-2) + t^3 + t^2 - 1` directly against `T_N` for `N = 8..26`.
   - Exact Coxeter matches (`h_1 = h_2`, all components finite) across `N = 8..40` occur exclusively at: `N = 9` (node 5: `A_4 + A_4`, `h = 5`), `N = 13` (node 6: `D_5 + A_7`, `h = 8`), `N = 18` (node 7: `E_6 + A_{11}`, `h = 12`), `N = 25` (node 8: `E_7 + A_{17}`, `h = 18`), `N = 38` (node 9: `E_8 + A_{29}`, `h = 30`).
   - Across `N = 10..40`, nonzero-`(L, f_web)` cyclotomic pockets (`has_L = True, has_f = True`) occur ONLY at: `N = 13, 21, 29, 37` (`Phi_8`, dim `4`, zero nodes `{6, 14, ...}`, `8 | N - 5`), `N = 18, 30` (`Phi_12`, dim `4`, zero nodes `{7, 19}`, `12 | N - 6`), `N = 25` (`Phi_18`, dim `6`, zero node `{8}`), `N = 38` (`Phi_30`, dim `8`, zero node `{9}`). Every `Phi_2`, `Phi_3`, and `Phi_5` pocket in `N = 10..40` kills node 10 (`L = 0, f_web = 0`).

3. **`L = 2` excess generating function (computed up to `m = 16`, i.e. `q^{17}`):**
   - `phi(q)^8 * xi_2(q) = [1, 0, 0, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -2, 0, 2, 0]` (`q^0..q^{17}`).
   - Matches the exact Kac-Moody-Wakimoto / Serre-quotient generating function:
     `xi_2(q) = (1 / (q^2 * phi(q)^8)) * (1 - prod_{k>=1} (1 - q^{4k - 2})) = (1 / (q^2 * phi(q)^8)) * (1 - 1 / prod_{k>=1} (1 + q^{2k}))`,
     and `Lambda^2(V(Lambda_0))_m - mult_L2(m) = [q^{m+3}] (1 / (phi(q)^8 * prod_{k>=1} (1 + q^{2k})))` across all `m = -1..16`.

4. **`L = 3` Peterson multiplicities across all 5 `E8 / 3 E8` orbits (`f = 0..3`, `m = -1..9`, `0.376s`):**
   - All 10 `s_10` self-checks pass (`(0,3,1)=726`, `(r,3,1)=192`, `(h2,3,1)=44`, `(h3,3,1)=8`, `(h4,3,1)=1`, `(0,3,2)=22712`, `(r,3,2)=7747`, `(h2,3,2)=2472`, `(h3,3,2)=727`, `(h4,3,2)=192`).
   - Ties at `m = -1, 0, 1, 2` (`1, 8, 44, 192`).
   - First orbit split at **`m = 3`**: `orb 0` (`(0, 3, 1)`) = **`726`** vs `orb 3` (`(h3, 3, 2)`) = **`727`** (`+1`).
   - First `L = 3` excess above `L = 2` at **`m = 5`**: `orb 4` (`(h4_shallow, 3, 3)`) = **`7749`** vs `orb 1` (`(r, 3, 2)`) = **`7747`** (`+2`).
   - At `m = 6`: `orb 3` (`(h3, 3, 3)`) = **`22725`** vs `orb 0` (`(0, 3, 2)`) = **`22712`** (`+13`).
   - At `m = 7, 8, 9` (`f = 3`): `63085` (`+65` above `L = 2`), `167099` (`+259`), `425058` (`+897`).

## Failed predictions and slips
- **Failed sub-prediction in P1:** Predicted `E18_Phi12` would have minimum nonzero square `4` and `L = +-1` on all four LLL basis vectors (by analogy with `E13_Phi8`). In fact, `min_sq = 6`, `det(Gram) = 676 = 26^2`, there are `12` shortest vectors (`6` antipodal pairs in a single 12-cycle), and `b0` has `(L, f_web) = (0, -1)` while `b1, b2, b3` have `L = -1`.
- **Nuance in P3:** Initial hand expansion of `phi(q)^8 * (xi_2(q) - xi_1(q))` up to `q^8` (`+1, 0, -1, 0, +1`) looked like `q^4 / (1 + q^2)`, which continues to `q^{12}` (`+1`) before jumping to `-2` at `q^{14}` and `+2` at `q^{16}`, revealing the exact KMW / Serre-quotient identity `(1 - q^2 - prod_{k>=1} (1 - q^{4k-2})) / q^2`.
- **Slips caught and fixed before final run:**
  1. `b[8]` out-of-range check at `N = 8` (fixed branching `N >= 10`, `N == 9`, `N == 8`).
  2. `N = 9, k = 1` (`Phi_1^2`) Jordan block has geometric dimension `1` vs algebraic multiplicity `2` (exempted `N == 9 and k == 1` from geometric=algebraic assertion).
  3. Initial `L = 3` Peterson recursion omitted `f2 = -3` (`3 * e_10`) in `(0, 3)`, `f2 = -2` (`2 * e_10`) in `(1, 2)`, and `m2 = -4` (`2 * (x0, 1, f0)`) when `f2 >= 2` in `(1, 2)` (which gave `23246/3` at `(orb=4, f=3, m=5)`). All three fixed; all values are exact integers and all 10 `s_10` checks pass.
  4. Initial `m2_max = 14` with `H[0..4]` missed `h1 = 5, h2 = 5` at `(orb=2, f=8, m=14)`; resolved by building `H[0..5]` (covering `m2_max = 16`).

## Limits
- Exact integer and `Fraction` arithmetic (`python3`, pure stdlib + `tower/`).
- One round, not yet read by a hostile reader; no Lean proof; no experimental measurement touched.
- `T_N` matrix check covers `N = 8..26`, universal formula + cyclotomic factoring covers `N = 8..40`.
- `L = 2` covers `m = -1..16` (`q^0..q^{17}`); `L = 3` covers `f = 0..3` (`m = -1..9`, missing `f >= 4` so e.g. `(orb=4, m=8)` and `(orb=2, m=10)` are not yet reached).
