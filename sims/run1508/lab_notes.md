# Run 1508: Imaginary Roots and Bodies in E10 (Clean Crystal)

Date: 28 Nov 2026.
Clean crystal ONLY (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, `notes/atlas-stack-web/inside-vectors.md`, `notes/atlas-stack-web/mirror-13-to-15.md`).
Pure Python 3.9 stdlib (integers and `Fraction`, no numpy/sympy).

## Searched first

Carried from coordinator pre-run searches:
1. `"Heisenberg Clifford imaginary multiplicity Peterson node six"`: found `CRY-282`.
2. `"two ninths Lehmer reduced mass inside vector co-moving"`: found `CRY-272` (inside vectors: `m = L*f - h(x)`; level-1 kind always has 240 pairs, blind to names; second kind starts at level 2) and `CRY-281` (`m_web = 1` and `m_web = 4` permanently locked out of real roots across all `E_(10+m)`).

## What is put in

1. **E10 coordinates and form (`tower/e8.py`, `tower/stack.py`):**
   - Cartan matrix `C10` (`nodes 1..8` of `E8`, node `9` closing node on node `8`, node `10` tenth node on node `9`).
   - Web coordinates `(x, L, f)`: `L = v[9]`, `f = v[8] - v[9]`, `x[i] = v[i] - v[8] * DELTA[i]`.
   - Bilinear form: `((x1, L1, f1), (x2, L2, f2)) = e8.pair(x1, x2) - L1*f2 - L2*f1`.
   - Half-square `h(x) = e8.pair(x, x) // 2`, body number `m = L*f - h(x)` (so `square = -2*m`).
   - Positive root height `(beta, rho) = sum_{i=0}^9 v[i]`.

2. **Exact Peterson recursion for `E10` (`L = 0, 1, 2`):**
   - For `beta in Q_+ \ {0}`, `c(beta) = sum_{k >= 1, beta/k in Q_+} (1/k) * mult(beta / k)`, and `(beta, beta - 2*rho) * c(beta) = sum_{gamma + gamma' = beta} (gamma, gamma') * c(gamma) * c(gamma')`.
   - Using `W(E9)` invariance of `mult` and `c`: at `L = 0`, orbits are `(0, 0, k)` and `(r, 0, k)` (`mult = 1` for real roots); at `L = 1`, `c(x, 1, f) = c_1(f - h(x))`; at `L = 2`, `Q(E8) / 2 Q(E8)` has 3 `W(E8)` orbits (`0`: 1 coset, `r`: 120 cosets, `h2`: 135 cosets), so `c(x, 2, f) = c_2(orb(x mod 2 Q(E8)), 2*f - h(x))`.
   - Note on `m < -1` at `L = 2`: `2 * (x_1, 1, h(x_1) - 1)` is twice a real root (`orb = 0`, `m = -4`, `square = +8`), which contributes `c2[(0, -4)] = 1/2` to Peterson sums even though `mult = 0`.
   - Anti-dominant representatives (`0`, `-THETA`, `-omega_1`) are used for `L = 2` so that `r = 0` (`y = d*a`, `a in POS_ROOTS`) strictly decreases `m' < m`, making `(f, m)` a strict topological ordering.
   - Exact `E8` lattice shells `H[0..3]` (`1, 240, 2160, 6720`) suffice for `(1, 1)` splittings up to `f = 5` (`m <= 8`) by pairing symmetry `min(h(x1), h(x2)) <= (f + 2) // 2 <= 3`.

3. **Direct Chevalley-Serre / Shapovalov bracket verification at `(0, 1, 0)` and `(0, 1, 1)`:**
   - Explicit `E8` Chevalley basis `{e_a (a in ROOTS), h_i (i = 1..8)}` using an explicit bilinear cocycle `epsilon(u, v)` on `Z^8` (verified against ALL `E8` Jacobi identities).
   - Loop algebra `E9` acting on lowest-weight vector `|v_0> = e_{10}` with `c = -1`, `h_i |v_0> = 0` (`i=1..8`), `e_a[0] |v_0> = 0`, `x[-k] |v_0> = 0` (`k >= 1`).
   - Exact integer Gaussian elimination for the rank of the contravariant Shapovalov Gram matrix at `(0, 1, 0)` and `(0, 1, 1)` (independent of both `p_8` and Peterson's recursion).

4. **E8 irrep decomposition and Standard Model charge census (`tower/charges.py`, `tower/standard_model.py`):**
   - Enumerate all dominant `E8` weights up to `h = 7` (`c_i >= 0`, `mu = C8^-1 c`).
   - Compute exact weight multiplicities `m_Lambda(mu)` via Freudenthal's recursion (verified against `weyl_dim_e8` and `240*sigma_3(h)`).
   - Peel `V_{L, f} = bigoplus_x g_{(x, L, f)}` (`L = 1`, `f = -1..3`; `L = 2`, `f = 0..3`) into `E8` irreps and tabulate weights and multiplicity-weighted counts by SM sector (`colour`, `weak`, `hyper_A`, `electric`, `standard_model.py` 7 groups at `h = 1`).

## Pre-run Predictions

- **P1 (L=0 and L=1 Peterson vs `p_8`):**
  - At `L = 0`, Peterson's recursion will give `mult(k * delta) = 8` for `k = 1..6`.
  - At `L = 1`, Peterson's recursion will give `mult(0, 1, m) = p_8(m + 1) = 1, 8, 44, 192, 726, 2464, 7704, 22528` for `m = -1, 0, 1, 2, 3, 4, 5, 6`.
- **P2 (Direct Shapovalov Gram rank):**
  - At `(0, 1, 0)`, the Shapovalov Gram matrix will have exact rank `8`.
  - At `(0, 1, 1)`, the Shapovalov Gram matrix on the full `284`-vector spanning set (`h_i[2]`, `h_i[1] h_j[1]`, `e_a[1] e_{-a}[1]`) will have exact rank `44` (matching the `44` Heisenberg monomials alone and `{e_a[1] e_{-a}[1]}` alone), and `e_9^2 |v_0>` will have zero norm (`0` pairing with all states).
- **P3 (L=2 Peterson `s_10` self-checks):**
  - Without assuming `s_10`, `L = 2` Peterson's recursion will give `mult(0, 2, 0) = 8`, `mult(h2, 2, 1) = 8`, `mult(r, 2, 1) = 44`, `mult(0, 2, 1) = 192`, and `mult(r, 2, 0) = 1`.
- **P4 (First-kind vs second-kind bodies at `m = 2, 3, 4`):**
  - At `m = 2` (`M^2 = 4`), `mult(h2, 2, 2)` will differ from `mult(0, 1, 2) = 192` and be strictly less than `192`.
  - At `m = 3` (`M^2 = 6`), `mult(r, 2, 2)` will be strictly less than `mult(0, 1, 3) = 726`.
  - At `m = 4` (`M^2 = 8`), the three `M^2 = 8` families `(0, 1, 4)` (`2464`), `(h2, 2, 3)` (second kind), and `(0, 2, 2) = 2*(0, 1, 1)` (double of smallest body) will have three distinct multiplicities, with both `L = 2` families strictly below `2464`.
- **P5 (E8 decompositions):**
  - `V_{1, -1} = 1`, `V_{1, 0} = 248`, `V_{1, 1} = 1 + 248 + 3875` (`dim 4124`).
  - `V_{2, 0} = 248` (`dim 248`).
  - `V_{1, 2} = V_{2, 1} = 1 + 2*248 + 3875 + 30380` (`dim 34752`).
  - `V_{2, 2}` will decompose into `E8` irreps up to `h = 5` (including `omega_1 + omega_8`, `dim 779247`) with exact zero remainder.
- **P6 (SM sectors and locked-out bodies):**
  - Within each `E8` shell `h = 1`, all 240 SM-labelled roots carry identical multiplicity.
  - Across `m_web = 1, 2, 3, 4`, Kac-Moody multiplicity `mult` will grow smoothly with `m_web` for both `L = 1` and `L = 2`, showing no drop or zero at `m_web = 1, 4` (which are locked out of real roots in `E_(10+m)`).

## Results (run 1508, 26.167s)

All outputs saved to `sims/run1508/results.json`.

1. **L = 0 and L = 1 Peterson recursion (P1 HELD):**
   - `L = 0`: `mult(k * delta) = 8` for `k = 1..10` (`c = 8, 12, 32/3, 14, 48/5, 16, 64/7, 15, ...`).
   - `L = 1`: `mult(0, 1, m) = 1, 8, 44, 192, 726, 2464, 7704, 22528, 62337` for `m = -1..7`, matching `p_8(m + 1)` exactly.

2. **Direct Chevalley-Serre / Shapovalov verification (P2 HELD):**
   - All `E8` Jacobi identities passed on the explicit cocycle Chevalley basis.
   - `(ad e_9)^2 e_{10}` norm = `0`.
   - At `(0, 1, 0)`: `128` spanning vectors (`8` Cartan `h_i[1]|v_0>` + `120` `e_a[0]e_{-a}[1]|v_0>`) give exact rank **`8`** (matching Cartan `8 x 8` rank `8`).
   - At `(0, 1, 1)`: `284` spanning vectors (`8` `h_i[2]|v_0>` + `36` `h_i[1]h_j[1]|v_0>` + `240` `e_a[1]e_{-a}[1]|v_0>`) give exact rank **`44`**. The `44` Heisenberg vectors alone have rank **`44`**, and the `240` root-pair vectors `{e_a[1] e_{-a}[1]|v_0>}` alone ALSO have exact rank **`44`**.

3. **L = 2 Peterson recursion (`m = -1..8`, P3 HELD, P4 FAILED):**
   - All `s_10` built-in checks passed: `mult(r, 2, 0) = 1`, `mult(0, 2, 0) = 8` (`c = 12`), `mult(h2, 2, 1) = 8`, `mult(r, 2, 1) = 44`, `mult(0, 2, 1) = 192`.
   - Full `L = 2` vs `L = 1` table (`m = -1..8`):
     - `m = -1` (`M^2 = -2`): `orb=1` `(r,2,0)` `mult = 1` vs `L=1`: `1` (`diff = 0`)
     - `m = 0` (`M^2 = 0`): `orb=0` `(0,2,0)` (`c=12, mult=8`), `orb=2` `(h2,2,1)` (`c=8, mult=8`) vs `L=1`: `8` (`diff = 0`)
     - `m = 1` (`M^2 = 2`): `orb=1` `(r,2,1)` `mult = 44` vs `L=1`: `44` (`diff = 0`)
     - `m = 2` (`M^2 = 4`): `orb=0` `(0,2,1)` `mult = 192`, `orb=2` `(h2,2,2)` `mult = 192` vs `L=1`: `192` (`diff = 0`)
     - `m = 3` (`M^2 = 6`): `orb=1` `(r,2,2)` `mult = 727` vs `L=1`: `726` (`diff = +1`)
     - `m = 4` (`M^2 = 8`): `orb=0` `(0,2,2)` (`c=2494, mult=2472`), `orb=2` `(h2,2,3)` (`c=2472, mult=2472`) vs `L=1`: `2464` (`diff = +8`)
     - `m = 5` (`M^2 = 10`): `orb=1` `(r,2,3)` `mult = 7747` vs `L=1`: `7704` (`diff = +43`)
     - `m = 6` (`M^2 = 12`): `orb=0` `(0,2,3)` `mult = 22712`, `orb=2` `(h2,2,4)` `mult = 22712` vs `L=1`: `22528` (`diff = +184`)
     - `m = 7` (`M^2 = 14`): `orb=1` `(r,2,4)` `mult = 63020` vs `L=1`: `62337` (`diff = +683`)
     - `m = 8` (`M^2 = 16`): `orb=0` `(0,2,4)` (`c=166936, mult=166840`), `orb=2` `(h2,2,5)` (`c=166840, mult=166840`) vs `L=1`: `164560` (`diff = +2280`)

4. **E8 irrep decompositions (P5 HELD, exact zero remainder on all 9 spaces):**
   - `V(1, -1)` (`dim 1`) = `1`
   - `V(1, 0)` (`dim 248`) = `248`
   - `V(1, 1)` (`dim 4124`) = `1 + 248 + 3875`
   - `V(1, 2)` (`dim 34752`) = `1 + 2*248 + 3875 + 30380`
   - `V(1, 3)` (`dim 213126`) = `2*1 + 3*248 + 2*3875 + 27000 + 30380 + 147250`
   - `V(2, 0)` (`dim 248`) = `248`
   - `V(2, 1)` (`dim 34752`) = `1 + 2*248 + 3875 + 30380`
   - `V(2, 2)` (`dim 1057752`) = `2*1 + 6*248 + 3*3875 + 27000 + 3*30380 + 147250 + 779247`
   - `V(2, 3)` (`dim 17367752`) = `5*1 + 13*248 + 9*3875 + 4*27000 + 9*30380 + 4*147250 + 4*779247 + 2450240 + 4096000 + 6696000`

5. **SM sector counts (P6 HELD):**
   - At `V(1, 1)` (`dim 4124`): `890` colourless, `234` no-force (`room`), `742` electrically neutral (`Q=0`), `3382` charged.
   - At `V(1, 2) = V(2, 1)` (`dim 34752`): `6240` colourless, `1372` no-force (`room`), `5642` neutral (`Q=0`), `29110` charged.
   - All 240 roots in `h = 1` carry identical multiplicity at fixed `(L, f)`. Both `m_web = 1, 4` (locked out of real roots in `E_(10+m)`) and `m_web = 2, 3` (which become real roots in `E12, E11`) have smoothly increasing `E10` imaginary root multiplicities.

## Failed predictions, slips, and limits

- **Failed prediction (P4):** I predicted `mult(h2, 2, 2) < 192` at `m = 2`, `mult(r, 2, 2) < 726` at `m = 3`, and three distinct multiplicities at `m = 4` (`mult < 2464`). **All three failed:**
  1. At `m = 2`, `(h2, 2, 2)` (second kind, `144` orthogonal roots) is NOT conjugate to `(0, 1, 2)` (`240` orthogonal roots) under `W(E10)`, yet its multiplicity is **`192`**, an exact tie!
  2. From `m = 3` onward, `L = 2` multiplicities are **strictly greater** than `L = 1` (`727 > 726`, `2472 > 2464`, `7747 > 7704`, `22712 > 22528`, `63020 > 62337`, `166840 > 164560`), not smaller!
  3. At `m = 4` (and `m = 0, 2, 6, 8`), `orb = 0` (`(0, 2, 2) = 2*(0, 1, 1)`) and `orb = 2` (`(h2, 2, 3)`) have the **exact same multiplicity `2472`**, even though `(0, 2, 2)` has a larger Peterson auxiliary coefficient `c = 2494` (because of `+(1/2)*mult(0, 1, 1) = +22`) and lies in a distinct `W(E10)` orbit. Thus `L = 2` multiplicity up to `m = 8` depends only on `m = 2f - h(x)`, not on the `E8 / 2 E8` orbit class.
- **Slips (caught by built-in self-checks and fixed before final run):**
  1. First draft of `run_peterson` omitted `c2[(0, -4)] = 1/2` (from `2 * r` where `r` is an `L = 1` real root, `m = -4`, `square = +8`), which failed the `(0, 2, 0)` self-check (`240/31` instead of `12`). Adding `(0, -4)` fixed `(0, 2, 0)` to `12` (`mult = 8`) immediately.
  2. Second draft used positive `E8` coset representatives (`node(0)`, `node(0)+node(1)`), causing `r = 0` (`a in POS_ROOTS`) to move between `(orb, m)` entries at the same `f` in non-topological order (`KeyError: (1, 1)`). Switching to anti-dominant `E8` representatives (`0, -THETA, -omega_1`) makes `m' < m` strictly on every `r = 0` term, so `(f, m)` order is strictly acyclic.
  3. Extending `m2_max` from `6` to `8` initially forgot to extend `c0_delta` beyond `k = 8` (`KeyError: 9`); fixed to `range(1, m1_max + 2)`.
- **Limits:**
  - `L = 0, 1` Peterson verified up to `m = 9` (`L = 1`); `L = 2` computed up to `m = 8` (`M^2 = 16`). `L >= 3` was not computed.
  - Explicit SM charge counts (`SM_census`) cover `V(1, -1..2)` and `V(2, 0..1)` (where `h <= 3`, using `H[0..3]`), not `V(1, 3)` (`h <= 4`) or `V(2, 2..3)` (`h <= 7`).
  - The observed pattern `mult_L2(m) - p_8(m+1) = 0, 0, 0, 0, 1, 8, 43, 184, 683, 2280` for `m = -1..8` is recorded as an exact computed sequence up to `m = 8`, not extrapolated beyond `m = 8`.
