# Run 1501: The mirror ladder E13 to E15 (5/13, 4/14, 3/15)

28 Nov 2026. Part of the atlas of the stack and the web. Clean crystal only: `tower/e8.py`, `tower/stack.py`, pure Python stdlib (`python3` integers and Fractions).

## Searched first

Searched with `python3 scripts/registry.py find` and `python3 scripts/seen.py` twice (recorded by coordinator):
1. "level two net second kind inside vector body size": found CRY-266, CRY-270, CRY-272.
2. "commutator noncommuting sign exchange spin half loop curvature": found CRY-271 and old-map records.
3. Earlier search ("mirror stack chain eleven twelve") found CRY-273 (run 1414: mirror holds for 3/15 to 8/10) and CRY-274 (run 1413: eleven nodes).

Nothing yet checks real roots, multiplicities at fixed web vector `y`, or bipartite turns for E13, E14, and E15 (the rest of the working mirror range, stopping at 15 where the plain mirror stops). Folder `sims/run1501/` verified free before creation.

## What is put in

- Diagram `C_N` for `N = 10..15`: nodes 1 to 8 are `tower/e8.py` (`CARTAN`); nodes `9..N` extend the long arm by edges `(8,9), (9,10), ..., (N-1, N)`.
- Coordinates for `N = 10 + m` (`m = 1..5`): every `N`-vector `c` splits as `(y, k_1, ..., k_m)` where `k_j = c[9 + j]` and `y = (x, L, f)` is the web part of `c[:10] - k_1 * omega`, with `omega = (-2,-3,-4,-6,-5,-4,-3,-2,-1,0)` (web coordinates `(0, 0, -1)`). Square satisfies `square(c) = square(y) + A_m(k_1, ..., k_m)` where `A_m(k) = 2*sum(k_j^2) - 2*sum(k_j * k_{j+1})`.
- Exact real-root reduction test (generalized from run 1413 to `N = 10..15`): a square-2 vector is a real root if and only if all `N` node coordinates have one sign and repeatedly reflecting in a node with positive pairing reaches a simple node root without ever hitting a mixed sign.
- Targeted forward web vectors `y`:
  - `m_web = 0` (square 0): `(0, 0, 1)`, `(0, 1, 0)`, `(r, 1, 1)`, `(x_h2, 1, 2)`, `(2*r, 2, 2)`.
  - `m_web = 1` (square -2): `(0, 1, 1)`, `(r, 1, 2)`, `(r, 2, 1)`, `(x_h3, 2, 2)`, `(x_h8, 3, 3)`.
  - `m_web = 2` (square -4): `(0, 1, 2)`, `(x_h2, 2, 2)`.
  - `m_web = 3` (square -6): `(0, 1, 3)`, `(r, 2, 2)`.
  - `m_web = 4` (square -8): `(0, 1, 4)`, `(0, 2, 2)`, `(x_h2, 2, 3)`, `(x_h5, 3, 3)`.
  Here `r = e8.ROOTS[0]` (square 2), and `x_h2, x_h3, x_h5` are sums of 2, 3, 5 pairwise orthogonal roots of E8 (`x_h4 = 2*r`, `x_h8 = 2*x_h2`).
- Bipartite two-colouring of `C_N` (`N = 10..15`): `F_N = {3, 2, 5, 7, 9, 11, 13, 15} intersect {1..N}`, `G_N = {1, 4, 6, 8, 10, 12, 14} intersect {1..N}`, turn `T_N = G_N * F_N`.

## Predictions (written before running `run.py`)

- **P1 (`A_m` squares and `m_web` values):**
  - For `m = 1` (`E11`): only squares `2` and `8` up to `10` (`m_web = 0, 3`), counts `2` and `2`.
  - For `m = 2` (`E12`): only squares `2, 6, 8` up to `10` (`m_web = 0, 2, 3`), counts `6, 6, 6` (no square `4` or `10` mod 3).
  - For `m = 3, 4, 5` (`E13, E14, E15`): all five even squares `2, 4, 6, 8, 10` (`m_web = 0, 1, 2, 3, 4`) appear. In particular square `4` (`m_web = 1`) first has `A_m` vectors at `E13`.

- **P2 (Real-root reachability of `m_web = 1` and `(0, 1, 1)`):**
  - Even though `A_m` first has vectors of square `4` at `E13` (`m = 3`), **no `m_web = 1` vector (in particular `(0, 1, 1)`) becomes a real root at `E13`, `E14`, or `E15`**.
  - Likewise `(0, 1, 2)`, `(0, 1, 3)`, `(0, 1, 4)` (level-1 kinds) and `(0, 2, 2)`, `(2*r, 2, 2)` (multiples) stay excluded (`0` real roots) across `E11..E15`.

- **P3 (Fixed-`y` multiplicity and `A_m` orbit structure):**
  - For primitive forward light-line `y` (`(0, 0, 1)`, `(0, 1, 0)`, `(r, 1, 1)`, `(x_h2, 1, 2)`), the number of real roots `(y, k)` above `y` at `E_(10+m)` is **`m` (`1, 2, 3, 4, 5`)**, formed by `k = (1, ..., 1, 0, ..., 0)` (`r = 1..m` ones), one single orbit under `s_12..s_(10+m)` (`C(m, 1)`).
  - For `m_web = 2` level-2 kind `(x_h2, 2, 2)`: `0` at `E11`, then **`C(m, 2)` (`1, 3, 6, 10`)** at `E12, E13, E14, E15`, formed by the `W(A_{m-1})`-orbit of `(2, 1, 0, ..., 0)` (`k_1 = 2`).
  - For `m_web = 3` level-2 kind `(r, 2, 2)`: **`m` (`1, 2, 3, 4, 5`)** across `E11..E15` (formed by `(2, ..., 2, 0, ..., 0)`), unless extra vectors appear at `m >= 4` from `(2, 3, 2, 1)`.
  - For `m_web = 4` level-2 kind `(x_h2, 2, 3)`: **`0`** at `E11..E15`.
  - Arrow-in-the-label rule: every reached root `(y, k)` with `k != 0` and forward `y` has `k_j >= 0` for all `j` and `k_1 >= 1`.

- **P4 (Bipartite Coxeter turns `T_N` across `N = 10..15`):**
  - `F_N^2 = I`, `G_N^2 = I`, `T_N` preserves `C_N`.
  - `det(T_N) = +1` for even `N` (`10, 12, 14`) and `-1` for odd `N` (`11, 13, 15`).
  - Eigenvalue `+1` never occurs (`det(C_N) = 9 - N != 0`).
  - Eigenvalue `-1` occurs with multiplicity `1` for odd `N` (`11, 13, 15`) and multiplicity `0` for even `N` (`10, 12, 14`).
  - Stretch factor `lambda_N` increases strictly with `N` from `10` to `15`.

- **P5 (Leave-one-out tables for `E13, E14, E15`):**
  - Dropping node `1..9` gives finite pieces with total determinant `(N - 8)` for node 9, `2(N - 7)` for node 8, `3(N - 6)` for node 7, `4(N - 5)` for node 6, `4(N - 4)` (`D4 + A_{N-5}`) for node 5, `6(N - 3)` for node 4, `2(N - 1)` for node 3, `N` for node 2, `4` for node 1.
  - Dropping node `10` gives `E9 + A_{N-10}`, total det `0`, affine.
  - Dropping node `j` (`11 <= j <= N`) gives `E_{j-1} + A_{N-j}`, total det `(10 - j)*(N - j + 1)`, indefinite.

## Results (run.py, results.json; 1.795s)

- **P1 held:** `A_m` counts at squares `(2, 4, 6, 8, 10)` (`m_web = 0, 1, 2, 3, 4`):
  - `m = 1` (`E11`): `2, 0, 0, 2, 0` (`m_web = 0, 3` only).
  - `m = 2` (`E12`): `6, 0, 6, 6, 0` (`m_web = 0, 2, 3` only).
  - `m = 3` (`E13`): `12, 6, 24, 12, 24` (all five `m_web = 0..4` have `A_3` vectors).
  - `m = 4` (`E14`): `20, 30, 60, 60, 120`.
  - `m = 5` (`E15`): `30, 90, 140, 270, 360`.
- **P2 held:** `(0, 1, 1)` and all five tested `m_web = 1` vectors (`(0, 1, 1)`, `(r, 1, 2)`, `(r, 2, 1)`, `(x_h3, 2, 2)`, `(x_h8, 3, 3)`) have **`0` real roots** at `E11, E12, E13, E14, E15`. Excluded first-kind vectors `(0, 1, 2)`, `(0, 1, 3)`, `(0, 1, 4)` and multiples `(2*r, 2, 2)`, `(0, 2, 2)` also stay at **`0` real roots** across `E11..E15`. (In addition, a side check sampling 15,000 BFS positive real roots in each of `E11..E15` saw `m_web = 1` and `m_web = 4` zero times; a by-hand proof confirms `m_web = 1` and `m_web = 4` never occur as real roots for any `m`.)
- **P3 held:**
  - Primitive light `m_web = 0` (`(0, 0, 1)`, `(0, 1, 0)`, `(r, 1, 1)`, `(x_h2, 1, 2)`): exact multiplicities `1, 2, 3, 4, 5` (`= C(m, 1)`) for `E11..E15`, one orbit under `s_12..s_(10+m)`, `k_1 = 1`.
  - `m_web = 2` second kind `(x_h2, 2, 2)`: `0, 1, 3, 6, 10` (`= C(m, 2)`) for `E11..E15`, one orbit under `s_12..s_(10+m)`, `k_1 = 2`.
  - `m_web = 3` second kind `(r, 2, 2)`: `1, 2, 3, 4, 5` (`= C(m, 1)`) for `E11..E15`, one orbit under `s_12..s_(10+m)`, `k_1 = 2`.
  - `m_web = 4` (`(0, 1, 4)`, `(0, 2, 2)`, `(x_h2, 2, 3)`, `(x_h5, 3, 3)`): `0, 0, 0, 0, 0`.
  - Arrow-in-the-label rule held on every tested vector across `E11..E15`: forward `y` gave only `k_1 >= 1` and `k_j >= 0`; opposite `-y` gave exact negated `-k`.
- **P4 held, with new cyclotomic findings:**
  - `E10`: `det_T = +1`, no cyclotomic factors, `lambda_10 ~ 1.176280818259918`.
  - `E11`: `det_T = -1`, `Phi_2` (`t + 1`), `lambda_11 ~ 1.230391434407225`.
  - `E12`: `det_T = +1`, `Phi_3` (`t^2 + t + 1`), `lambda_12 ~ 1.261230961137139`.
  - `E13`: `det_T = -1`, `Phi_2 * Phi_8` (`(t + 1)(t^4 + 1)`), degree-8 reduced factor `t^8 - t^5 - t^4 - t^3 + 1`, `lambda_13 ~ 1.280638156267758`.
  - `E14`: `det_T = +1`, `Phi_5`, `lambda_14 ~ 1.293485953125454`.
  - `E15`: `det_T = -1`, `Phi_2 * Phi_3`, `lambda_15 ~ 1.302268805094335`.
  - Exact identity verified for all `N = 10..15`: `(t - 1) * charpoly(T_N) = t^(N+1) - t^(N-1) - t^(N-2) + t^3 + t^2 - 1`. Exact integer `-1` eigenvector for `N = 11, 13, 15`: `[0, 1, 0, 0, -1, 0, 1, 0, -1, ...]`.
- **P5 partially failed (see below).**

## Failed predictions

- **P5 failed on dropping node 5:** Predicted `D4 + A_{N-5}` with determinant `4*(N-4)` (`36, 40, 44` for `E13, E14, E15`). Actual result is **`A4 + A_{N-5}`** with determinant `5*(N-4)` (`45, 50, 55`), because nodes `{1, 3, 4, 2}` form a line `1 - 3 - 4 - 2` (`A4`, determinant 5), not a branched `D4`. All other 12, 13, and 14 rows of `E13, E14, E15` matched P5 exactly.

## Slips and limits

- Two coding slips occurred during initial drafting of `run.py` and were fixed before the final run: `rng.randrange(N)` was initially inside a generator expression in the Weyl-walk self-test, and `(0, 0, 0)` was passed instead of `(0,)*8` for `x` in one self-test line.
- `run.py` retains an unused earlier draft helper `symmetric_inertia` alongside the active `symmetric_inertia_clean` (harmless).
- Real-root reachability in Part 2 was tested exhaustively over all `A_m` vectors on 18 concrete representative forward `y` vectors (and their negatives `-y`), not over an unbounded box of all `(x, L, f)`.
- Cyclotomic factorization checked all `Phi_k` for `k = 1..45` (covering all cyclotomic polynomials of degree up to `15`), confirming no hidden cyclotomic divisors; irreducibility of the remaining degree-8, 10, and 12 Salem-type factors was not separately proved.
- One round only; not yet read by a hostile reader. No Lean.
