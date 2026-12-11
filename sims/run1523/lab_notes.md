# Lab Notes: Run 1523 (Weil Walks, Interference, and Day Entanglement)

Date: 2026-11-28
Status: Completed (`49.021s`, pure Python 3.9.6 stdlib, `sims/run1523/run.py`, `sims/run1523/results.json`).

## Searched first (from coordinator)
1. `"lockout shallow hole Peterson imaginary"` -> 0 records.
2. `"Weil walk interference orthogonal edge"` -> 0 records.
Prior clean crystal records: `CRY-290` (run 1510), `CRY-294` (run 1512), `CRY-296` (run 1514), `CRY-301` (run 1519).

## What is put in
- Clean crystal only: `tower/e8.py`, `tower/standard_model.py`, `tower/charges.py`, `tower/wires.py`, and exact Basis B / `U_1..U_9` / tensor-basis builders from `sims/run1506/run.py`, `sims/run1510/run.py`, `sims/run1512/run.py`, `sims/run1519/run.py`.
- Exact pure Python 3.9 stdlib arithmetic (`int`, `Fraction`, `Q(sqrt(2))`, dyadic `Z[sqrt(2)]`, `Q(sqrt(2), i)`), plus 8x8 real Jacobi eigenvalue checks verified against exact `Q(sqrt(2))` characteristic polynomials. No `numpy`, no `sympy`, no free parameters, no comparison with experimental measurements.
- All physics terms ("interference", "Hamiltonian", "entanglement", "entropy", "revival", "chirality", "stabilizer state") are marked explicitly as **shape, not a result**.

## Predictions (stated before running)

### P1: Exact interference and spectra of 16D Weil walks in `SO(16)`
1. **Symmetric vs skew parts of `U_i`:** For each `i = 1..9`, `U_i + U_i^T = +-sqrt(2) * I_16`, so `H_8 = sum_{i=1}^8 (U_i + U_i^T)` and `H_9 = sum_{i=1}^9 (U_i + U_i^T)` are pure scalar multiples of `I_16`. Meanwhile `U_i - U_i^T = +-sqrt(2) * hat{T}_i` gives the pure `2^{1+8}_+` skew-symmetric shifts.
2. **Hermitian and symmetric walk spectra:** `A_8 = i * sum_{i=1}^8 hat{T}_i` and `A_9 = i * sum_{i=1}^9 hat{T}_i` have exact integer even characteristic polynomials (symmetric `+-lambda` eigenvalues), and the real symmetric pair-walk `M_9 = (U_F9 + U_F9^T) + (U_G9 + U_G9^T)` has an exact characteristic polynomial over `Q(sqrt(2))` (or integer-scaled).
3. **Destructive interference zeros and revivals (`shape, not a result`):** Unlike the un-branched Tits root walk `(sum n_i)^k` (`CRY-296` / run 1514, which had `0` exact zeros up to `k=60`), we predict that `S_8^k`, `S_9^k`, `(U_F9 + U_G9)^k`, and `U_W9^k` acting on Basis B states `|t>` and tensor-basis states `|pf>|a>|b>` DO produce **exact destructive interference zero amplitudes** (entries reachable by individual walk words with nonzero weight whose signed sum cancels identically to `0`). We also test `U_W9^k` (`k = 0..30`) for exact periodic revivals (guaranteed at `k = 30`, checking intermediate steps `k = 6, 10, 15`).

### P2: Entanglement dynamics along the 30-step lifted day `U_W9^k` and E8 day `U_W^k` (`shape, not a result`)
1. Starting from all `16` product basis states `|pf>|a>|b>` in `(|+> (+) |->) tensor C^4_{D_5} tensor C^2_{A_3}` and all `16` product basis states `|a>|b>` in `C^4_{1..4} tensor C^4_{6..9}`, we compute exact reduced density matrices `rho(k)`, exact `Q(sqrt(2))` characteristic polynomials, Schmidt ranks, and von Neumann entropies across all four cuts: `(P_F, D_5) | A_3` (`8x2`), `D_5 | (P_F, A_3)` (`4x4`), `P_F | (D_5, A_3)` (`2x8`), and `{1..4} | {6..9}` (`4x4`).
2. **Prediction:** Unlike `U_6` alone (`rank 1` across `D_5 | (P_F, A_3)`), `U_W9^k` builds entanglement across `D_5 | (P_F, A_3)` (reaching rank `2` or `4`), as well as across `(P_F, D_5) | A_3` and `P_F | (D_5, A_3)`, and revives cleanly back to rank `1` (`S = 0`) at `k = 30`. We test whether intermediate steps (`k = 10` or `k = 15`) hit partial revivals or maximal `ln 2` / `2 ln 2` plateaus, and whether E8's `U_W^k` revives at `k = 15` or only at `k = 30` (or `60`).

### P3: 256-cut conjugation (`U_W9(bip)` vs `U_W9(hub)`) and `P_F` chirality oscillation (`shape, not a result`)
1. We compute `<psi_k | P_F | psi_k>` across `k = 0..30` starting from `V_+` (`|+>|a>|b>`) and `V_-` (`|->|a>|b>`) for both `U_W9(bip)` and `U_W9(hub)`.
2. **Prediction:** Although `U_W9(bip)` and `U_W9(hub)` are conjugate in `SO(16)`, the conjugating product of `U_j` is non-local across the tensor cuts (involving `U_6` / `U_5`), so starting from the same fixed tensor product states `|pf>|a>|b>` will produce **different** entanglement trajectories `S(k)` and `<P_F>(k)` for `U_W9(hub)` vs `U_W9(bip)`. We also predict `<psi_k | P_F | psi_k>` oscillates across `V_+ <-> V_-` with an exact period dividing `30` (`2, 6, 10, 15,` or `30`).

---

## Results (after running `sims/run1523/run.py`)

### P1 Results
- **P1a (HELD):** `U_i + U_i^T` signs of `+-sqrt(2)*I` across `i = 1..9` are `['+1', '-1', '-1', '+1', '-1', '+1', '-1', '+1', '+1']` (`-1` on `F_8 = {2, 3, 5, 7}`, `+1` on `G_8 = {1, 4, 6, 8}` and `9`). Thus **`H_8 = 0` identically**, **`H_9 = +sqrt(2) * I_16`**, and `U_i - U_i^T = +sqrt(2) * hat{T}_i` (`+1` sign for all `9`). Consequently `S_8 = K_8 / sqrt(2)` is purely skew-symmetric (`-i A_8 / sqrt(2)`), and `sqrt(2) * S_9 = I_16 + K_9`.
- **P1b (HELD):** Exact destructive interference zeros (`(|W|)^k > 0` while `W^k = 0`) occur in every walk:
  - `S_8` (Basis B): `2438` total zeros over `k = 1..20`, stabilizing at **`128`** destructive zeros per step for `k >= 5` (since `H_8 = 0` confines `K_8^k` to the `128`-entry bipartite checkerboard of Basis B). In Tensor Basis, `S_8` has `16` zeros at every odd `k >= 7` (anti-diagonal `(i, i ^ 3)` positions).
  - `S_9` (Basis B): `122` total zeros (`8, 36, 44, 28, 6` at `k = 1..5`, `0` for `k >= 6`); concrete `k = 1` witness on `|0>_B` at row `2`: `U_4 |0>_B = +sqrt(2)/2` cancels `U_8 |0>_B = -sqrt(2)/2`.
  - `U_F9 + U_G9` (Basis B): `156` total zeros (`first_k = 2` with `52` zeros; `k = 2` witness on `|0>_B` at row `4`: `U_G9 U_F9 |0>_B = +sqrt(2)/4` cancels `U_F9 U_G9 |0>_B = -sqrt(2)/4`).
  - `M_9` (Basis B): `3978` total zeros (`208` zeros for `k >= 3`, `210` at `k = 7`) because `M_9` decomposes into `4` `2 x 2` blocks (`[0,14], [2,12], [4,10], [6,8]`) and `2` `4 x 4` blocks (`[1,7,9,15], [3,5,11,13]`), leaving only `48` entries reachable (`4*4 + 2*16 = 48`).
  - `A_8` / `A_9` (Basis B): `70` / `58` destructive zeros for `k = 1..4` and `128` unreachable checkerboard zeros for `k >= 5`. In Tensor Basis, `A_9` has `16` destructive zeros at every odd `k >= 7`.
  - Unitary revivals: `U_W9(bip)` and `U_W9(hub)` revive only at **`k = 30`** (`0` permutation revivals for `k = 1..29`). E8's `U_W` has order **`15`** (`U_W^{15} = +I`, `charpoly = Phi_1^2 Phi_3 Phi_5 Phi_{15}`) and revives at **`k = 15, 30`**.
- **P1c (PARTIAL FAILURE / SURPRISE):** `charpoly(A_8)` and `charpoly(A_9)` are even integer polynomials in `y = x^2`, `det(K_8) = 256 = 16^2`, `det(K_9) = 289 = 17^2`, **HOWEVER** neither `A_8` nor `A_9` has any integer roots in `y = x^2` (`integer_roots_in_y = {}`), failing the expectation of simple integer/`sqrt(N)` eigenvalues. By contrast, `M_9` has integer characteristic polynomial factoring as `(x^2 - 2)^2 * (x^2 - 2x - 2)^2 * (x^2 - 4x + 2) * (x^6 - 14x^4 + 44x^2 - 8)`.

### P2 Results
- **HELD with three surprises:**
  - Across `k = 0..30`, ALL `16` initial product states give the **exact same** reduced-density-matrix characteristic polynomials and flat stabilizer spectra (`{1}` -> `S = 0`, `{1/2, 1/2}` -> `S = ln 2 ~ 0.6931`, `{1/4, 1/4, 1/4, 1/4}` -> `S = 2 ln 2 ~ 1.3863`) at every step `k`.
  - `U_W9(bip)` builds maximal `2 ln 2` (`rank 4`) entanglement across `D_5 | (P_F, A_3)` at `k = 6..9, 12, 22..24, 26..28`, and revives cleanly to `S = 0` at `k = 30`.
  - **Surprise 1 (full `k = 15` product-state revival before `k = 30`):** At `k = 15`, `U_W9(bip)^{15}` is a non-scalar involution (`op_rank = 2` across `(P_F, D_5)|A_3`, `D_5|(P_F, A_3)`, and `{1..4}|{6..9}`), YET maps ALL `16` `|pf>|a>|b>` states and ALL `16` `{1..4}|{6..9}` basis states to `rank 1` (`S = 0`), e.g. `U_W9(bip)^{15} |+>|0>|0> = -|+>|1>(|0>+|1>)/sqrt(2)`. Meanwhile `U_W9(hub)^{15}` gives `S = 0` on all three `(P_F, D_5, A_3)` cuts but `S = ln 2` on `{1..4}|{6..9}` (`(|1>|0> + i|3>|1>)/sqrt(2)`).
  - **Surprise 2 (`U_W` of E8 has order `15`):** `U_W^{15} = +I`, so E8 revives completely at `k = 15` (and reaches `2 ln 2` on `D_5 | (P_F, A_3)` at `k = 5, 11..13, 20, 26..28`).

### P3 Results
- **Bip vs Hub (HELD):** `U_W9(hub) = V U_W9(bip) V^T` via source/sink path `[(4, snk), (7, src), (9, src), (8, src), (9, src)]`, where `V` has operator Schmidt ranks `(2, 1, 2, 1)` across `(PFD5|A3, D5|PFA3, PF|D5A3, 14|69)`. Consequently, starting from fixed product states yields different entanglement trajectories: at `k = 1`, `U_W9(bip) |+>|0>|0>` entangles `(P_F, A_3)` (`S = ln 2`), whereas `U_W9(hub) |+>|0>|0>` is a **three-way product state** (`S = 0` across all three cuts `(P_F, D_5)|A_3`, `D_5|(P_F, A_3)`, `P_F|(D_5, A_3)`!) because `U_9 U_8 U_7` aligns the `V_+` and `V_-` `A_3`-branches after `U_6`.
- **`P_F` oscillation (FAILED sub-prediction):** Contrary to expecting `V_+ <-> V_-` hopping (`+1 <-> -1`), `<psi_k | P_F | psi_k>` equals **`0` identically for EVERY `k not in {0, 15, 30}`** on all `16` states (`bip`, `hub`, and `U_W`), returning to `+1` (`V_+`) / `-1` (`V_-`) at `k = 15` and `30` (exact period **`15`**, never inverting `V_+` to `V_-`).

## Slips fixed before final run
1. Missing `q2_mat_add` import from `sims.run1512.run` (defined locally).
2. `charpoly(-K^2) == (charpoly_in_x2(i*K))^2`, not `charpoly_in_x2(i*K)` (fixed assertion).
3. `try_rational_roots_int_poly` originally looped `1..last` on `16 x 16` determinant `~10^14` (replaced with prime-factor divisor generator `_all_divisors`).
4. `bip_orient_19 = (0, 1, 0, 0, 1, 0, 1, 0)` applies `F_9` first then `G_9`, giving `-T_bip = (-1, 0, 0, -3, 0, -2, 0, -1)` in `W(E8)` (`rev_bip19` gives `+T_bip`); updated assertion accordingly.

## Limits
- Pure Python 3.9.6 exact arithmetic (`int`, `Fraction`, `Q(sqrt(2))`, dyadic `Z[sqrt(2)]`, `Q(sqrt(2), i)`), plus 8x8 real Jacobi eigenvalues verified against exact `Q(sqrt(2))` characteristic polynomials.
- One round, not yet read by a hostile reader; no Lean proof; no comparison with experimental measurements.
