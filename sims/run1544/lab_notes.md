# Run 1544 Lab Notes: `E_{10}` Census to `M^2 = 140` (`E_{21}` Entry) and Exact `E_{11}` Rank-10 Siegel-Vinberg-Nikulin Mass Test

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, plus exact `K_{10}`, billiard, and descent helpers from `sims/run1525/run.py`, `sims/run1528/run.py`, `sims/run1537/run.py`, and `sims/run1540/run.py`). Pure Python 3.9 stdlib (`int`, `fractions.Fraction`, `math`, `collections`, `json`). No `.venv`, no `numpy`, no `sympy`, no old-map files.

## Searched first

Carried from coordinator pre-run searches:
1. `"Weil Dirac dispersion A_9 level decomposition billiard entropy"` -> 0 records.
2. `"E11 Siegel mass rank 10 E21 entry 130 Poincare E12"` -> 0 records.
3. Prior clean-crystal records used directly: `CRY-309` / `sims/run1525` (partition lockout sequence and infinite `K_{11}` mass shells), `CRY-317` / `sims/run1533` (three `s_{11}` descent-failure mechanisms), `CRY-320` / `sims/run1537` (`E_{11}` positive-cone weights `7/4`, `1/3`, `384/11`, fast `enumerate_K10_orbits_fast`), and `CRY-325` / `sims/run1540` (`E_{10}` `sigma_4(m)` to `m = 60`, first `E_{20}` orbit `M108_34`, and `II_{9,1}` Siegel-Vinberg bridge).

## What is put in

1. **Diagrams, coweights, and web coordinates (`tower/e8.py`, `tower/stack.py`):**
   - `E8` in Bourbaki order (`EDGES = [(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8)]`); node `9` (the closing node, the ninth mirror where the flat stack `E9` meets `E8`) hangs on `8`; node `10` hangs on `9`; extensions `E_N` (`N >= 11`) append nodes `11..N` in a chain.
   - `C_10 = stack.C10` (`det = -1`), fundamental coweights `w_1..w_10` = columns of `W_10 = -C_10^{-1}`, fundamental chamber `K_10 = {sum a_i w_i : a_i >= 0}`.
   - Web coordinates `(x, L, f)` with `L = v[9]`, `f = v[8] - v[9]`, `x[i] = v[i] - v[8] * DELTA[i]`, `M^2 = -pair_10(v, v) = 2*L*f - pair_8(x, x) = 2*m`, `h_x = pair_8(x, x) / 2 = L*f - m`.
   - Partition cutoff for `E_{10+s}`: lifting `v10` along `d = (d_1 >= ... >= d_s >= 1)` with tail `k_j = sum_{r >= j} d_r` gives `c_N = (v10 - k_1 DELTA_10, k_1, ..., k_s)` of norm `M^2 + 2 - q_A(k)`. Thus `E_{21}` (`s = 11`) requires `q_A >= 11^2 + 11 = 132` (`M^2 >= 130`). For `M^2 <= 140`, `q_A <= 142 < 12^2 + 12 = 156`, so `E_{21}` is the highest possible entering rung.
2. **Textbook inputs for Part 2 (`L_{E_{11}}`):**
   - `L_{E_{11}} = (Z^{11}, C_{11})` is an even Lorentzian lattice of signature `(10, 1)`, determinant `-2`, and discriminant group `D(L_{E_{11}}) = L_{E_{11}}^* / L_{E_{11}} \cong Z/2Z` with quadratic form `+1/2 (mod 2Z)` (`textbook`, Nikulin 1979).
   - Siegel-Harish-Chandra reduction theory (`textbook`): `O^+(L_{E_{11}})` has finitely many orbits of primitive vectors of fixed norm `v^2 = -2m < 0`.
   - Vinberg hyperbolic Coxeter criterion (`textbook`): `K_{11}` contains the hyperbolic subdiagram `E_{10}` (wall `a_{11} = 0`) and spacelike vertex `w_{11}` (`w_{11}^2 = +1/2 > 0`), so `K_{11}` has infinite volume in `H^{10}`.
   - Smith-Minkowski-Siegel mass formula, Conway-Sloane local `p`-adic densities, and generalized Bernoulli numbers `B_{5, chi}` (`textbook`).
   - LLL lattice reduction and Fincke-Pohst exact short-vector search (`textbook`).
3. **Physics analogies marked as shape, not a result:** "mass shell", "Siegel weight", "Siegel-Minkowski mass", "null wall" (norm-0 boundary vector proportional to `DELTA_10`).

## Predictions (stated before running `sims/run1544/run.py`)

### P1: `E_{10}` census `M^2 = 122..140` (`m = 61..70`), `E_{21}` entry, and `s_{11}` descent taxonomy
- **P1a (`sigma_4(m)` and Euler product to `m = 70`):** `Omega(m) / Omega(1) == sigma_4(m)` and `Omega_prim(m) / Omega(1) == m^4 * prod_{p | m} (1 + p^{-4})` hold identically as exact `Fraction` values for ALL `m = 1..70` (`M^2 = 2..140`).
- **P1b (First `E_{21}` entry and three-mechanism exhaustiveness):** `E_{21}` enters right at `M^2 = 130` (`m = 65`) via `[1^{11}]` on an orbit with `L = 11` (analogous to `M88_29 = 3*w_1 + w_2` at `L = 9` for `E_{19}` and `M108_34 = 3*w_1 + w_3` at `L = 10` for `E_{20}`); and `0` fourth descent-failure mechanisms appear through `M^2 = 140` (all exceptional failures in `M^2 = 122..140` fall into the three mechanisms of Run 1533/1537/1540).

### P2: Exact `E_{11}` (`det(C_{11}) = -2`) rank-10 Siegel-Vinberg-Nikulin test
- **P2:**
  1. `W(E_{11})` has infinite index in `O^+(L_{E_{11}})` (verified directly at `m = 1` by an infinite family of `y_{11} < 0` orbits in `K_{11}` of norm `-2`, while `O^+(L_{E_{11}})` has finitely many norm-`-2` orbits).
  2. At `m = 1` (`M^2 = 2`), the two positive-cone orbits `w_9` (`E_8 + A_1` in `W(E_{11})`) and `w_1` (`D_{10}`) have orthogonal complements `L_{w_9} = E_8 + A_1 + A_1` (`det = 4`, `div(v) = 1`, `|O(L_v)| = 8 * |W(E_8)|`, `|O^\#(L_v)| = 4 * |W(E_8)|`, `[O^\#(L_v) : W_J] = 2`) and `L_{w_1} = D_{10}` (`det = 4`, `div(v) = 1`, `|O(L_v)| = 2 * |W(D_{10})|`, `|O^\#(L_v)| = |W(D_{10})| = |W_J|`, index `1`). Both lie in the same `10D` even genus `G` of determinant `4` and class number `h = 2`.
  3. Test whether the exact Smith-Minkowski-Siegel mass of this `10D` `det = 4` genus at `m = 1` equals `5 / (16 * |W(E_8)|)` (so `|O(q)| * mass(G) = (1/2 + 3/4) * Omega_{E_{10}}(1) = (5/4) * Omega_{E_{10}}(1)`, while `Omega_{E_{11}}^+(1) = (1 + 3/4) * Omega_{E_{10}}(1) = (7/4) * Omega_{E_{10}}(1)` because `W_J(w_9) = W(E_8 + A_1)` misses the mixed-sign norm-2 reflection `r = DELTA_{10} - e_{11}` in `O^\#(L_{w_9})`), OR whether `1/|W(E_8 + A_1)| + 1/|W(D_{10})|` matches `|O(q)| * mass(G)`. For `m = 1..6` (plus `m = 11` `A_{10}` and `m = 12` `E_8 + A_2`), `Omega_{E_{11}}^+(m)` differs from the full `O^+(L_{E_{11}})`-mass both by `[O^\#(L_v) : W_J] >= 2` overcounting on `k_1 = 0` (and any `k_1 >= 1` orbit where `R(L_v)` strictly contains `J`) and by the `y_{11} >= 0` positive-cone truncation of `y_{11} < 0` orbits.

---

## Results (computed by `python3 sims/run1544/run.py`, `7.576s`, exit code `0`)

### Part 1 (P1): `E_{10}` census `M^2 = 122..140` (`m = 61..70`), first `E_{21}` orbit, and `s_{11}` descent taxonomy (`5.643s`)
- **P1a HELD IDENTICALLY:**
  - Enumerated `1,429` total `K_{10}` orbits across `M^2 = 2..140` (`m = 1..70`), including `1,015` in `M^2 = 2..120` (matching Run 1540) and `414` new orbits in `M^2 = 122..140` (`m = 61..70`).
  - Raw orbit counts show `5` new drops in `m = 61..70` (`m = 61`: `40 -> 33`, `m = 63`: `42 -> 39`, `m = 65`: `42 -> 41`, `m = 67`: `41 -> 37`, `m = 69`: `52 -> 43`; `27` drops total across `m = 1..70`). Notably, `Omega(m)` itself also drops for the first time at `m = 65` (`17,895,697 -> 17,879,812`) and `m = 67` (`20,410,948 -> 20,151,122`), and `Omega_prim(m)` drops at `m = 67` (`20,410,948 -> 20,151,122`), so `strictly_inc_omega == False` and `strictly_inc_omega_prim == False` while `Omega(m) == sum_{d^2 | m} Omega_prim(m / d^2)` holds identically.
  - **`Omega(m) / Omega(1) == sigma_4(m)` holds identically as exact `Fraction` values for ALL `m = 1..70`** (`m = 61..70`: `13845842, 15699874, 15956486, 17895697, 17879812, 20410948, 20151122, 22801506, 22947044, 25562084`).
  - **`Omega_prim(m) / Omega(1) == m^4 * prod_{p | m} (1 + p^{-4})` holds identically for ALL `m = 1..70`**.
  - New minimum stabilizer order `|W_J|` across `m = 1..70` drops to **`240`** at **`M132_33`** (`m = 66`, `A4 + A1`).
- **P1b PARTIALLY HELD, PARTIALLY FAILED:**
  - **FIRST `E_{21}` ENTERING ORBIT HELD (`computed`):** Appears right at the `M^2 = 130` (`m = 65`) threshold: **`M130_41`** (`a = [4, 1, 0, 0, 0, 0, 0, 0, 0, 0]` = `4*w_1 + w_2`, `v10 = [23, 38, 50, 77, 66, 55, 44, 33, 22, 11]`, `L = 11`, `f = 11`, `h_x = 56`, `gcd = 1`, `u_min = 11`, `|Stab| = |W(A_8)| = 362,880`), entering `E_{21}` via `[1^{11}]` (`k = [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]`, `q_A = 132 = 130 + 2`) to the real root `c_{21} = [1, 5, 6, 11, 11, 11, 11, 11, 11, 11, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]` (`154` descent steps to `root_node = 21`). There are `0` new `E_{20}` entering orbits in `M^2 = 122..140` (`M132_34` has `[2, 1^9]` with `k_1 = 11 <= u_min = 12`, but `L = 9 < 11` and it fails via Mechanism 3).
  - Across `M^2 = 122..140` (`414` orbits): `82` enter, `313` fail `L < min k_1`, `0` fail partition existence, `19` are exceptional descent failures (`273` entering, `29` `no_partition`, `1,069` `L_lt_min_k1`, `58` exceptional across all `1,429` orbits in `M^2 = 2..140`).
  - **THREE-MECHANISM EXHAUSTIVENESS UNDER STRICT `k'_2 > k'_1` FAILED (`4` cases):** Across `60` new valid tail traces (`153` total across `M^2 = 2..140`):
    1. Mechanism 1 (`nrm = 0, gcd >= 2`): `1` new (`10` total).
    2. Mechanism 2 (step-1 `s_{11}` drops to locked `K_{10}` orbit): `42` new (`107` total).
    3. Mechanism 3 (step-1 `s_{11}` drops to entering `K_{10}` orbit with strict `k'_2 > k'_1`): `13` new (`32` total).
    4. **NEW (`4` cases in `M^2 = 128..134`):** `M128_42` (`[4,3,2,1]`, `k = [10,6,3,1] -> M48_12` with `k' = [6,6,3,1]`, fails step `57` node `14`), `M130_39` (`[5,2,1,1,1] -> M30_6` with `k' = [5,5,3,2,1]`, fails step `52` node `15`), `M130_40` (`[5,2,1,1,1] -> M30_6` with `k' = [5,5,3,2,1]`, fails step `53` node `15`), and `M134_34` (`[4,4,2] -> M54_13` with `k' = [6,6,2]`, fails step `33` node `13`). In all `4` cases, `k_1 == L` (`= 10`) gives `d'_1 = L - k_1 = 0 < d_2` (`k'_1 == k'_2`), a flat-head non-partition tail (`d' = (0, d_2, ...)`), generalizing Mechanism 3 to `d'_1 = L - k_1 < d_2` (which holds with `0` exceptions across all `153` traces).

### Part 2 (P2): Exact `E_{11}` (`det = -2`) rank-10 Siegel-Vinberg-Nikulin test (`1.929s`)
- **Infinite `[O^+(L_{E_{11}}) : W(E_{11})]` proved directly (`by hand`, `computed`):**
  - `L_{E_{11}} = II_{9,1} (+) Z r_{11}` where `r_{11} = e_{11} - DELTA_{10}` (`r_{11}^2 = 2`, `r_{11} \perp II_{9,1}`). Writing `v = v_{10} + k_1 r_{11}`, `w_{11}^2 = +1/2 > 0` (spacelike), and the infinite family `v(t) = (w_9 + t^2 w_{10}) - t r_{11}` (`t >= 0`) lies in `K_{11}` (`a = (0..0, 1, t^2, 1+2t) >= 0`) with `v(t)^2 = -2` for all `t >= 0` (verified for `t = 0..10`; `t = 1` has `W_J = E_8` vs `R(L_v) = E_8 + A_1 + A_1`, index `4`, isometric to `E11_M2_1`).
- **Killer Test at `m = 1` (`M^2 = 2`, `det = 4`):**
  - `E11_M2_1` (`k_1 = 0`, `W_J = E_8 + A_1`) has `L_v = E_8 + A_1 + A_1` (`det = 4`, `div = 1`, `|O(L_v)| = 8 * |W(E_8)|`, `|O^\#(L_v)| = |Stab_{O^+}(v)| = 4 * |W(E_8)|`, `[O^\#(L_v) : W_J] = 2`, `|Im| = 2`).
  - `E11_M2_2` (`k_1 = 1`, `W_J = D_{10}`) has `L_v = D_{10}` (`det = 4`, `div = 1`, `|O(L_v)| = 2 * |W(D_{10})|`, `|O^\#(L_v)| = |Stab_{O^+}(v)| = |W_J| = |W(D_{10})|`, index `1`, `|Im| = 2`).
  - Both share the `10D` genus `G_{4}` (`D = [2, 2]`, `q = 2_1^{+2}`), whose exact Smith-Minkowski-Siegel mass (from `C_{10, -4}^{no D} = 5 / (4 * |W(E_8)|)` and `2`-adic factor `1/4`, verified on `D_6` and Hensel counting) is **`mass(G_4) = 5 / (16 * |W(E_8)|) == 1/|O(E_8 + A_1 + A_1)| + 1/|O(D_{10})|`** (`h = 2`).
  - Hence `|O(q)| * mass(G_4) = 5 / (8 * |W(E_8)|) = (5/4) * Omega_{E_{10}}(1)` (`1/2 + 3/4 = 5/4`), whereas `Omega_{E_{11}}^+(1) = (1 + 3/4) * Omega_{E_{10}}(1) = (7/4) * Omega_{E_{10}}(1)` because `W_J(w_9)` misses the `A_1` reflection `s_{r_{11}}` (`r_{11} = e_{11} - DELTA_{10}`).
- **Exact `10D` Siegel mass and `O^+(L_{E_{11}})` saturation across `m = 1..6` (`computed`, `by hand`):**
  - Across all `27` primitive positive-cone orbits in `m = 1..6`: every `k_1 = 0` orbit has `R(L_v) = R(W_J) + A_1` and `[Stab_{O^+}(v) : W_J] = 2`; every `k_1 >= 1` orbit (plus `A_{10}` at `m = 11` with `div = 2, det = 11, |O| = 2 * 11!`) has `R(L_v) = R(W_J)` and index `1`.
  - For ALL `m = 1..6`, `y_{11} >= 0` hits ALL `div = 1` classes (`h = 2, 3, 3, 4, 5, 6`) matching exact `10D` Siegel mass (`5/16, 57/8, 44, 160, 1761/8, 3985/8` times `1/|W(E_8)|`) and `div = 2` (`m = 3`: `E_8 + A_2`, `1/(12*|W(E_8)|)`), with `|O(D)| = 2, 2, 2, 2, 4, 4`, giving `Omega_{O^+}(m) / Omega_{E_{10}}(1) = 5/4, 57/2, 529/3, 2565/4, 1761, 3985` and exact excess `Omega_{E_{11}}^+(m) - Omega_{O^+}(m) == (1/2) * sigma_4(m) * Omega_{E_{10}}(1)`!

## Failed predictions, slips, and limits

- **Failed predictions (reported plainly):**
  1. **P1b (`0` fourth descent-failure mechanisms under strict `k'_2 > k'_1`) FAILED on `4` cases in `M^2 = 128..134`:** `M128_42` (`[4,3,2,1]`), `M130_39` (`[5,2,1,1,1]`), `M130_40` (`[5,2,1,1,1]`), and `M134_34` (`[4,4,2]`) all have `k_1 == L = 10` and drop at step 1 onto an entering `K_{10}` orbit (`M48_12`, `M30_6`, `M54_13`) with flat-head tail `k'_1 == k'_2` (`d'_1 = L - k_1 = 0 < d'_2`), failing at `s_{12..15}` after `33..57` steps. Unifying Mechanism 3 as non-partition post-`s_{11}` tail `d'_1 = L - k_1 < d_2` (which requires `d'_1 <= 0` in all `36` cases observed) leaves `0` exceptions.
  2. **P2 test between `5/4` and `7/4`:** At `m = 1`, `|O(q)| * mass(G_4) = 5 / (8 * |W(E_8)|) = (5/4) * Omega_{E_{10}}(1)` (not `7/4`!), because `W(E_{11})` misses `s_{r_{11}}` on `k_1 = 0`. Moreover, for `m = 1..6`, `y_{11} >= 0` does NOT undercount `O^+(L_{E_{11}})`-orbits (it already captures all `div = 1` and `div = 2` classes and `O^+`-orbits), so `Omega_{E_{11}}^+(m)` strictly OVERCOUNTS `Omega_{O^+}(m)` by `(1/2) * sigma_4(m) * Omega_{E_{10}}(1)`!
- **Slips:** During development, `jordan_odd_p_clean` initially reduced `u` mod `p` instead of mod `p^K` (caught by `E_6` benchmark test) and `are_10d_isometric` compared unsorted ADE strings `"A9 + A1" != "A1 + A9"` (caught by `m = 5` Siegel mass test); both were fixed and re-verified on the final run (`exit 0`, `7.576s`). Also check `strictly_inc_omega` in `results.json`: `sigma_4(65) < sigma_4(64)` means `Omega(m)` is NOT strictly increasing at `m = 65` and `m = 67` (`strictly_inc_omega == False`).
- **Limits:**
  1. `E_{10}` census and `s_{11}` descent taxonomy are verified computationally through `M^2 = 140` (`m = 70`, `1,429` orbits); `E_{22}` requires `q_A >= 12^2 + 12 = 156` (`M^2 >= 154`).
  2. Exact `10D` `L_v` and Siegel mass comparison for `E_{11}` is verified exhaustively on `m = 1..6` (plus `A_{10}` at `m = 11` and `E_8 + A_2` at `m = 12`); whether `y_{11} >= 0` begins missing `O^+(L_{E_{11}})`-orbits at `m >= 7` is left open.
  3. All physics comparisons remain **shape, not a result**.

