# Run 1504 Lab Notes: Stepping twelve and thirteen nodes (T12 and T13)

Date: 28 Nov 2026
Status: Pre-run (predictions written before running `run.py`).

## Searched first

Searched with `python3 scripts/registry.py find` and `python3 scripts/seen.py` twice (carried from task brief):
1. "three directions space frame four nine eight": found CRY-128, CRY-190, CRY-246, CRY-266.
2. "energy two seats label drift double cover Tits": found CRY-269, CRY-276 (E12 same-y pairs), CRY-277 (T11 step), CRY-281 (T12 has exact Phi_3 = t^2+t+1 factor and stretch 1.2612; T13 has exact Phi_2 * Phi_8 = (t+1)(t^4+1) factor dropping reduced degree to 8 and stretch 1.2806).
Nothing yet inspects the exact invariant subspaces of Phi_3 in T12 and Phi_8 in T13, or tracks the new same-y light pairs/triplets and m=2 singlets/triplets under T12 and T13. Run folder `sims/run1504/` verified free via `ls`.

## What is put in

- Clean crystal only: `tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, pure Python 3 stdlib (`fractions.Fraction`, `math`, `json`, `collections`).
- Diagrams `C_N` (`N = 12, 13, 14, 15`): nodes 1..8 from `e8.CARTAN`, nodes 9..N extending the long arm with edges `(8,9), (9,10), ..., (N-1, N)`.
- Bipartite halves and turns (`T_N = G_N * F_N`):
  - `N = 12`: `F12 = {3, 2, 5, 7, 9, 11}`, `G12 = {1, 4, 6, 8, 10, 12}`.
  - `N = 13`: `F13 = {3, 2, 5, 7, 9, 11, 13}`, `G13 = {1, 4, 6, 8, 10, 12}`.
  - `N = 14`: `F14 = {3, 2, 5, 7, 9, 11, 13}`, `G14 = {1, 4, 6, 8, 10, 12, 14}`.
  - `N = 15`: `F15 = {3, 2, 5, 7, 9, 11, 13, 15}`, `G15 = {1, 4, 6, 8, 10, 12, 14}`.
- Coordinates `(x, L, f; k_1, ..., k_m)` for `N = 10 + m`: `k_j = c[9 + j]`, web part `y = (x, L, f)` from `c[:10] - k_1 * omega` where `omega = (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0)`, so `square(c) = pair8(x, x) - 2*L*f + A_m(k_1, ..., k_m)`.
- Named test vectors: `a_e1 = e8.ROOTS[70]` (`(1, 1, 2, 3, 2, 1, 0, 0)`, copy-1 electron), `x_h2 = e8.add(r1, r2)` where `r1 = e8.ROOTS[0]` and `r2` is the first root in `e8.ROOTS` orthogonal to `r1` (`pair8(x_h2, x_h2) = 4`), and `(0, 0, 1)` (pure frame step).
- Standard Model charges on `x` (`tower/charges.py`): `weak`, `hyper_A`, `electric`, `colour` (readings put in).

## Predictions (written BEFORE running `run.py`)

- **P1 (Characteristic polynomials and Euclidean turning subspaces):**
  `charpoly(T12) = (t^2 + t + 1)(t^10 - t^8 - t^5 - t^2 + 1)` and `charpoly(T13) = (t + 1)(t^4 + 1)(t^8 - t^5 - t^4 - t^3 + 1)`.
  The 2D nullspace of `T12^2 + T12 + I` (`T12^3 = I` on it), the 1D nullspace of `T13 + I`, the 4D nullspace of `T13^4 + I` (`T13^4 = -I`, `T13^8 = I` on it), the 4D nullspace of `Phi_5(T14)` in E14, and the 2D nullspace of `Phi_3(T15)` in E15 will all be preserved by their respective `F_N` and `G_N` half-steps, and all will have strictly positive-definite (Euclidean) Gram matrices under `C_N` (signature `(dim, 0, 0)`), because the single minus direction of `C_N` is carried by the hyperbolic `lambda_N, 1/lambda_N` real eigenspaces.
- **P2 (Shape and coordinates of the turning subspaces):**
  None of these cyclotomic turning subspaces will sit purely inside E8 (`L = f = k = 0`): all basis vectors will have nonzero components on the chain nodes (`9..N`) and nonzero `(L, f, k)` coordinates. On the 2D `Phi_3` plane of `T12`, the Z-lattice intersection will have Gram matrix proportional to `A_2` (`[[2, -1], [-1, 2]]` up to a positive integer factor), and on the 4D `Phi_8` space of `T13`, `T13` will act as two orthogonal 45-degree (or 135-degree) rotations.
- **P3 (Tracking same-`y` pairs/triplets and `q mod 3`):**
  Because `F12` includes `s_11` (`k_1 -> L + k_2 - k_1`) while `G12` includes `s_12`, `T12` will break the same-`y` relation immediately at step 1 for `(y, 1, 0)` vs `(y, 1, 1)` and for `(a_e1, 2, 2; 2, 0)` vs `(a_e1, 2, 2; 2, 2)`. Their difference `T12^n(e_12)` will stay a square-2 root of E12 whose components diverge exponentially with `lambda_12^n` rather than staying close or swapping. Similarly, in E13, the light-line triplet and `m_web = 2` triplet will lose same-`y` at step 1 and diverge exponentially under `T13`. For the `m_web = 2` singlet `(x_h2, 2, 2; 2, 1)` in E12, `q = (k_1 + k_2) mod 3 = 0` will NOT stay `0` under `T12` because `s_11` shifts `q` by `L mod 3`.
- **P4 (Dual cosets under `F_N, G_N, T_N`):**
  Because every node mirror `s_i` satisfies `s_i(w) - w = -(C_N w)_i e_i` and `C_N w` is an integer vector for any `w` in `E_N^*`, `F12`, `G12`, and `T12` will keep both `w11` and `w12` inside their own cosets (`w11 -> w11 mod Z^12`, `w12 -> w12 mod Z^12`), NOT swapping `w11 <-> w12`. Likewise `F13`, `G13`, and `T13` will fix all three non-trivial dual cosets `w1`, `2*w1`, `3*w1` modulo `Z^13`.
- **P5 (240 stack roots, arrow-in-the-label, and `-I`):**
  0 of the 240 stack roots `(a, 0, 0; 0..0)` will stay bounded under `T12` or `T13` (none sits in the cyclotomic nullspaces). Along `T12` and `T13` orbits at steps 1, 2, 5, 10, whenever `k_1 != 0`, all nonzero components of `(L, f, k_1, ..., k_m)` will share one sign (arrow-in-the-label holds dynamically). `-I` commutes with all mirrors of `C12` and `C13`, so `T12` and `T13` will never break matter-vs-mirror symmetry.

---

## Results (computed by `python3 sims/run1504/run.py`, 0.6472 seconds)

1. **Exact characteristic polynomials and cyclotomic turning subspaces (Part 1, `computed`):**
   - `charpoly(T12) = (t^2 + t + 1) * (t^10 - t^8 - t^5 - t^2 + 1)` verified exactly.
   - `charpoly(T13) = (t + 1) * (t^4 + 1) * (t^8 - t^5 - t^4 - t^3 + 1)` verified exactly.
   - `charpoly(T14) = (t^4 + t^3 + t^2 + t + 1) * (t^10 - t^8 - t^7 + t^5 - t^3 - t^2 + 1)` and `charpoly(T15) = (t + 1) * (t^2 + t + 1) * (t^12 - t^11 - t^7 + t^6 - t^5 - t + 1)` verified exactly.
   - **E12 `Phi_3` (2D order-3 plane):** Z-basis `b0 = [0, 0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0]` (`(L, f; k) = (0, 0; -1, 0)`), `b1 = [1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, -1]` (`(0, 0; 0, -1)`). Gram matrix `[[8, -4], [-4, 8]]` (`det = 48`, signature `(2, 0, 0)`, minimum nonzero square `8`, no square-2 roots inside). `T_sub = [[-1, 1], [-1, 0]]`, `T_sub^3 = I_2`, `F_sub = [[-1, 1], [0, 1]]`, `G_sub = [[1, 0], [1, -1]]`. Zero on nodes `{2, 4, 7, 10}` and orthogonal to them (four coupled `A_2` pairs `{1,3}, {5,6}, {8,9}, {11,12}`).
   - **E13 `Phi_2` (1D `-1` line):** Z-basis `[0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1]` (`(L, f; k) = (0, 0; -1, 0, 1)`), `sq = 12`, signature `(1, 0, 0)`.
   - **E13 `Phi_8` (4D order-8 4-space):** Z-basis (`L = -1` on all four!):
     - `b0 = [1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]` (`(L, f; k) = (-1, 1; 0, 0, 0)`, `x = [1,0,0,0,0,0,0,0]`, `Q=0, col=(2,-1)`),
     - `b1 = [1, 0, 1, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0]` (`(-1, -1; -1, 0, 0)`, `x = [3,3,5,6,5,4,3,2]`, `Q=0, col=(1,1)`),
     - `b2 = [0, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1, -1, 0]` (`(-1, -1; -1, -1, 0)`, `x = [2,3,5,7,5,4,3,1]`, `Q=-4/3, Y=-5/6, T3=-1/2, col=(-1,1)`),
     - `b3 = [0, 1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -1, -1]` (`(-1, -1; -1, -1, -1)`, `x = [2,4,4,7,6,4,2,1]`, `Q=2/3, Y=1/6, T3=1/2, col=(0,-1)`).
     Gram matrix `[[4, 1, -1, 0], [1, 4, 0, -1], [-1, 0, 4, -1], [0, -1, -1, 4]]`, `det = 196`, signature `(4, 0, 0)`, minimum square `4`. `T13` cycles `b0 -> b2 -> b3 -> b1 -> -b0 -> -b2 -> -b3 -> -b1 -> b0`, `T13^4 = -I`, `T13^8 = I`, `(T13 + T13^-1)^2 = 2I`. Zero on and orthogonal to **node 6 alone** (cutting `E13` into `D_5 = {1..5}` and `A_7 = {7..13}`, both Coxeter number `8`).
   - **E14 `Phi_5` (4D order-5 space):** `L = 0, f = 0` on all four Z-basis vectors (`det(Gram) = 605`, signature `(4, 0, 0)`, min square `6`). Zero on `{5, 10}` (cutting `E14` into three `A_4` chains `{1..4}, {6..9}, {11..14}`).
   - **E15 `Phi_3` (2D order-3 plane):** `L = 0, f = 0` on both Z-basis vectors (`Gram = [[10, -5], [-5, 10]]`, `det = 75`, signature `(2, 0, 0)`, min square `10`). Zero on `{2, 4, 7, 10, 13}` (five `A_2` pairs).

2. **Tracking same-`y` pairs, triplets, singlets, and dual cosets (Part 2, `computed`):**
   - **E12 light-line pairs `(y, 1, 0)` vs `(y, 1, 1)` (for `y = (0,0,1)` and `y = (a_e1, 1, 1)`):** `same_y` breaks at step 1 under both `T12` and `T12^-1`. Their difference `T12^n(e_12)` stays bounded in amplitude (`max|c| = 1` for steps `0..8`, `2` for steps `9..10`) while gliding down the chain into E8 (at steps 3 and 5 both partners share the same `(L, f; k_1, k_2)` and differ only in `x` by an E8 root of square 2), then diverges exponentially (`max|c| = 3, 4, 5, 6, 7, 9, 12, 15, 19, 24` for steps `11..20`).
   - **E12 `m_web = 3` pair `(a_e1, 2, 2; 2, 0)` vs `(a_e1, 2, 2; 2, 2)`:** differs initially by `2 * e_12`, breaks `same_y` at step 1, shares `(L, f; k_1, k_2)` with `x` differing by `2 * root` at steps 3 and 5, then diverges as `2 * T12^n(e_12)`.
   - **E12 `m_web = 2` singlet `(x_h2, 2, 2; 2, 1)`:** `q = (k_1 + k_2) mod 3` is NOT kept (`0, 1, 1, 0, 0, 0` at steps `0, 1, 2, 3, 5, 10` under `T12`; `0, 2, 2, 0, 2, 2` under `T12^-1`).
   - **E12 dual weights `w11, w12`:** `F12, G12, T12` keep `w11` in `Z^12 + 2*w12` and `w12` in `Z^12 + w12` at every step (no swap `w11 <-> w12`).
   - **E13 triplets `(y, 1, 0, 0), (y, 1, 1, 0), (y, 1, 1, 1)` and `m_web = 2` `(x_h2, 2, 2; 2, 1, 0), (2, 1, 1), (2, 2, 1)`:** at step 1 under `T13`, partners 2 and 3 still share `same_y = True` (while partner 1 splits off); at step 1 under `T13^-1`, partners 1 and 3 share `same_y = True`; from step 2 onward all three separate in `y`, and their differences `T13^n(e_13)` and `T13^n(e_12)` grow to `max|c| = 22` and `50` by step 20.
   - **E13 dual weights `w1, 2*w1, 3*w1`:** `F13, G13, T13` fix all three cosets modulo `Z^13` at every step.

3. **240 stack roots under `T12` and `T13` (Part 3, `computed`):**
   - `bounded_in_cyclotomic_subspace = 0` for both E12 and E13; all 240 grow (`step 20 max|c|` in `[5, 405]` for E12, `[4, 515]` for E13).
   - Arrow-in-the-label holds dynamically across ALL steps `1..20`: `mixed_k1_nz = 0` at every step `1..20` for `T12, T12^-1, T13, T13^-1`. When `k_1 = 0`, 2 roots hit mixed `(L, f)` (`+- (0, 1, -1; 0..0)`) at steps 4, 5, 6 in E12 and steps 5, 6 in E13.
   - `-I` commutes with all simple mirrors of `C12` and `C13`; `sixteen` and `mirror` stay exact negatives under `(k_1(T_N), k_1(T_N^-1))` at step 10.

## Failed predictions, slips, and limits

- **Failed prediction (P2, `(L, f)` of turning subspaces):** Predicted that all cyclotomic turning subspaces (`E12_Phi3`, `E13_Phi2`, `E13_Phi8`, `E14_Phi5`, `E15_Phi2`, `E15_Phi3`) would have nonzero `(L, f)` and nonzero coefficients on nodes `9..N`. In fact, ONLY `E13_Phi8` has nonzero `(L, f)` (`L = -1, f = +-1`); all five other turning subspaces (`E12_Phi3`, `E13_Phi2`, `E14_Phi5`, `E15_Phi2`, `E15_Phi3`) sit identically at `L = 0, f = 0` (`node 10 = 0`, fixed pointwise by `s_10`).
- **Nuance on P3 (E13 step 1 and E12 step 3/5):** Predicted same-`y` would break completely for all pairs at step 1. In E12 it does, though at steps 3 and 5 the partners re-converge in `(L, f; k_1, k_2)` while differing only in `x` by an E8 root; in E13, two of the three triplet members keep `same_y = True` at step 1 before all three separate from step 2 onward.
- **Slips:** None in the final computation; after the first run (0.5079s), extended `run.py` with `part1_cut_checks`, `part2b_diff_growth` (to step 20), and `mixed_k1_nz` across all steps `1..20`, then re-ran cleanly (0.6472s).
- **Limits:** Exact arithmetic over integers and Fractions; one round, not read by a hostile reader; no Lean proof; arrow-in-the-label on the 240 stack roots checked dynamically up to step 20.

