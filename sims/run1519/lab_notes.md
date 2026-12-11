# Lab Notes: Run 1519 (All 256 Lifted `EDGES9` Cuts in `SO(16)`, Exact `C^4 tensor C^2` Tensor Basis, and `U_6` Entanglement)

Date: 2026-11-28
Status: Completed (`24.814s`, Python 3.9.6, `sims/run1519/run.py`, `sims/run1519/results.json`)

## Searched first (carried from coordinator)
1. `"E25 E38 Shapovalov billiard lockout forty-four"` -> 0 records.
2. `"Weil 256 orientations tensor entanglement Kasner epochs"` -> 0 records.
3. Prior crystal records:
   - `CRY-290` (`run 1510`): explicit 16D `SO(16)` Weil representation of `G_1 / K_q ~ 2^{1+8}_+` in Basis B (`U_1..U_8`).
   - `CRY-294` (`run 1512`): lift of ninth mirror `n_9` (`U_9 = (I + hat{T}_THETA)/sqrt(2)`), `(U_W9)^30 = +I`, `charpoly(U_W9) = Phi_{15}(x) * Phi_{30}(x)`, and `V_+, V_- ~ C^4_{D_5} tensor_C C^2_{A_3}`.
   - `CRY-296` (`run 1514`): CHSH bound `2*sqrt(2)` reached by single Weil mirror `U_6 |12>` in `SO(16)`, and `(D_4, A_4)` commuting subalgebras (`nodes 1..4` and `nodes 6, 7, 8, -THETA`).
   - `CRY-298` (`run 1516`): all `256` acyclic orientations of `EDGES9` give `256` distinct day vectors `T(orient) = sum s_k u_k` along `8` mutually orthogonal edge vectors.

## What is put in
- Clean crystal only (`tower/e8.py`, `tower/standard_model.py`, `tower/charges.py`, and the exact Basis B + `U_1..U_9` construction from `sims/run1510/run.py` and `sims/run1512/run.py`).
- Zero free parameters, zero continuous angles, zero external libraries (pure Python 3.9 stdlib: exact integers, `Fraction`, `Q(sqrt(2))`, and `Q(sqrt(2), i)`).
- Every physics word ("entanglement", "Schmidt rank", "Bell state", "entropy", "spinor", "qubit", "gate") is **shape, not a result**.

## Pre-run Predictions

1. **P1 (Topological-order invariance and all-256 conjugation in `SO(16)`):**
   Every non-adjacent pair `(U_i, U_j)` in `{1..9}` commutes with `+1`. Consequently, for each of the `256` acyclic orientations of `EDGES9`, distinct topological orderings produce the exact same `U_W9(orient)` in `SO(16)`. Because every acyclic orientation of the tree `EDGES9` is connected to every other by source-to-sink flips, and flipping a source `s` to a sink conjugates `U_W9` by `U_s` in `SO(16)`, all `256` `U_W9(orient)` are conjugate in `SO(16)`: all `256` will have exact order `30`, `(U_W9)^30 = +I`, and `charpoly = Phi_{15}(x) * Phi_{30}(x)` (zero `-I` or sign-flipped charpoly classes).

2. **P2 (Distinctness of the `256` `U_W9(orient)` matrices):**
   All `256` orientations of `EDGES9` will yield `256` distinct `16 x 16` matrices `U_W9(orient)` in `SO(16)` (matching the `256` distinct day vectors `T(orient)` in `run 1516`).

3. **P3 (`U_F9` and `U_G9` orders, squares, and `V_+` vs `V_-` action):**
   `U_F9 = U_3 U_2 U_5 U_7 U_9` (all `5` factors pairwise orthogonal, `q = 5 mod 2 = 1`) will have exact order `8` (`U_F9^4 = -I`, `U_F9^8 = +I`), preserve `V_+` and `V_-` separately, and act differently on `V_+` vs `V_-` (since `U_7 U_9 = +I` on `V_+` and `U_7 U_9 = U_7^2` on `V_-`). `U_G9 = U_1 U_4 U_6 U_8` (`4` pairwise orthogonal factors, `q = 4 mod 2 = 0`) will have exact order `4` (`U_G9^4 = +I`, `U_G9^2 != +-I`) and mix `V_+` and `V_-` equally (`Frobenius norm^2 = 4` in each block).

4. **P4 (Exact `C^4_{D_5} tensor_C C^2_{A_3}` tensor basis and `U_6` entanglement, `shape, not a result`):**
   Over `Q(sqrt(2), i)`, both `V_+` and `V_-` admit an exact orthonormal basis `|a>_{D_5} tensor |b>_{A_3}` (`a = 0..3, b = 0..1`) in which `U_1..U_5` and `hat{T}_{D_5}` act as `M_{D_5} tensor I_2`, while `U_7, U_8, U_9` and `hat{T}_{A_3}` act as `I_4 tensor M_{A_3}`. Across both bipartitions `D_5 | (P_F, A_3)` and `(P_F, D_5) | A_3`, `U_6` will have **operator Schmidt rank `2`** (two equal nonzero singular values), and will map generic product basis states `|+> |a> |b>` (not aligned with `hat{T}_{alpha_6}` eigenvectors) to **Schmidt rank `2`** entangled states (entropy `ln 2`).

5. **P5 (`{1..4} | {6,7,8,9}` "`D_4 | A_4`" split of `run 1514` and `U_6 |12>`):**
   In `E8`, `{1..4}` (chain `1-3-4-2`, `A_4` subgraph called `D_4` in `run 1514`) and `{6,7,8,9}` (`A_4 = blind(4)`) are both nondegenerate `F_2^4` (`2^{1+4}_-`), factoring `R^{16} = R^4_{1..4} tensor_R R^4_{6..9}` directly. Across this bipartition, `U_6` will have **operator Schmidt rank `1`** (purely local `I_4 tensor U_6^{(4)}`), so `U_6 |12>` will have the exact same Schmidt rank (`2` or `4`) and singular values across `{1..4} | {6,7,8,9}` as `|12>` itself, whereas across `(P_F, D_5) | A_3` and `D_5 | (P_F, A_3)`, `U_6 |12>` will have Schmidt rank `2`.

6. **P6 (`2O -> S_4` homomorphism on `C^2_{A_3}` vs `4` matter copies in `E8`):**
   On `C^2_{A_3}`, `W(A_3) = <U_7, U_8, U_9>` is `2O subset SU(2)` (order `48`, `8` conjugacy classes of orders `1, 2, 3, 4 (x2), 6, 8 (x2)`). Under `2O / {+-I} -> S_4`, the generators `U_7, U_8, U_9` (order `8`, `Tr = +-sqrt(2)`) will map to **`4`-cycles** in `S_4` (NOT transpositions), `U_7^2, U_8^2, U_9^2` (`Q_8`) will map to the `3` double transpositions `V_4`, and the `12` non-`Q_8` order-`4` elements (such as `U_7 U_8 U_7`) will map to the `6` transpositions of `S_4`; whereas in `E8`, `<s_7, s_8, s_THETA>` permutes the `4` matter copies `LAB` with `s_7 = (1 2), s_8 = (2 3), s_THETA = (3 4)`.

---

## Results (computed in `sims/run1519/run.py`, `24.814s`)

- **Part 1 (All 256 cuts in `SO(16)`):**
  - All `28/28` non-adjacent pairs `(U_i, U_j)` commute with `+1`; the `7` `E8`-adjacent pairs braid with `-1`, and `(8, 9)` braids with `+1`.
  - All `256/256` orientations give the exact same `U_W9(orient)` under distinct topological tie-breaking orderings (`256/256` match).
  - The source-to-sink conjugation graph (`U_s M U_s^T` / `U_s^T M U_s`) connects all `256/256` orientations inside `SO(16)`.
  - All `256/256` `U_W9(orient)` are **distinct** `16 x 16` matrices, and ALL `256/256` have exact order `30`, `(U_W9)^30 = +I`, `(U_W9)^15 = other`, identical traces, and identical `charpoly = Phi_{15}(x) * Phi_{30}(x)`.
  - `U_F9 = U_3 U_2 U_5 U_7 U_9`: order `8`, `U_F9^4 = -I`, `U_F9^8 = +I`, `charpoly = (x^4 + 1)^4 = Phi_8(x)^4`, preserves `V_+` and `V_-` (`pp = mm = 8, pm = mp = 0`), with `UF9|_{V_+}` and `UF9|_{V_-}` both having order `8` and traces `[0, 0, 0, -8, 0, 0, 0, 8]`. (Note: on `V_+`, `U_7 U_9 = +hat{T}_{alpha_7}` while on `V_-`, `U_7 U_9 = -I`.)
  - `U_G9 = U_1 U_4 U_6 U_8`: order `4`, `U_G9^4 = +I`, `U_G9^2 != +-I` (`Tr(U_G9) = 4, Tr(U_G9^2) = 0`), `charpoly = Phi_1^6 * Phi_2^2 * Phi_4^4`, mixes `V_+` and `V_-` equally (`pp = pm = mp = mm = 4`).

- **Part 2 (Exact tensor bases and `U_6` entanglement, `shape, not a result`):**
  - Constructed exact `16 x 16` unitary matrix `P` over `Q(sqrt(2), i)` into `(|+> (+) |->) tensor C^4_{D_5} tensor C^2_{A_3}`. Verified that `U_1..U_5` and `hat{T}_{1..5}` act as `M_{D5} tensor I_2` on both `V_+` and `V_-` (identical matrices on `V_+` and `V_-` for `1..4`, distinct for `5`), and `U_7, U_8, U_9` and `hat{T}_{7,8,THETA}` act as `I_4 tensor M_{A3}` on both halves (identical for `7, 8`, conjugate for `9`).
  - Operator Schmidt ranks of `U_6`:
    - `(P_F, D_5) | A_3`: rank `2`, `gram_charpoly = x^2 (x - 8)^2` (two equal singular values `sqrt(8)`).
    - `P_F | (D_5, A_3)`: rank `2`, `gram_charpoly = x^2 (x - 8)^2`.
    - `D_5 | (P_F, A_3)`: rank `1`, `gram_charpoly = x^{15} (x - 16)`.
  - `U_6` on all `16` product basis states `|pf> |a> |b>` and on the Hadamard product state `|+> (|0>+|1>)/sqrt(2) (|0>+|1>)/sqrt(2)`: Schmidt rank `2` (`rho` charpoly `x^2 - x + 1/4`, eigenvalues `1/2, 1/2`, entropy `ln 2`) across `(P_F, D_5) | A_3`, and Schmidt rank `1` across `D_5 | (P_F, A_3)`.
  - By contrast, `U_W9` has operator Schmidt rank `4` across `(P_F, D_5) | A_3` (`gram_charpoly = (x - 4)^4`) and rank `2` across `D_5 | (P_F, A_3)` (`gram_charpoly = x^{14} (x - 8)^2`).
  - Constructed exact unitary tensor basis `P_{44}` over `Q(sqrt(2), i)` for `C^4_{1..4} tensor_C C^4_{6..9}` (`U_1..U_4` act as `M_4 tensor I_4`; `U_6..U_9` act as `I_4 tensor N_4`). Across `{1..4} | {6,7,8,9}`: `U_6` has operator Schmidt rank `1`, while `U_5` and `U_W9` have operator Schmidt rank `2`. All `16` Basis B computational states `|t>` (including `|12>`) and `U_6 |12>` have Schmidt rank `2` (`rho` eigenvalues `1/2, 1/2, 0, 0`) across `{1..4} | {6,7,8,9}`, `(P_F, D_5) | A_3`, and `D_5 | (P_F, A_3)`.

- **Part 3 (`2O -> S_4` on `C^2_{A_3}` vs `4` copies in `E8`):**
  - `<U_7, U_8, U_9>` on `C^2_{A_3}` (both `V_+` and `V_-`) has order `48`, `det = +1` (`2O subset SU(2)`), with `8` conjugacy classes of sizes `[1, 1, 8, 6, 12, 8, 6, 6]`.
  - Exact homomorphism `2O -> S_4` on the `4` Sylow-3 subgroups has kernel `{+-I}`, sending `U_7, U_8, U_9` (order `8`, `Tr = +-sqrt(2)`) to `4`-cycles; `hat{T}_{7,8,THETA}` (`Q_8`, order `4`) to `[2, 2]`; `U_7 U_8 U_7` (order `4`, `Tr = 0`, size `12`) to transpositions `[2, 1, 1]`; and order-`3, 6` elements (`U_8 U_7, U_8 U_9`) to `3`-cycles `[3, 1]`.
  - In `E8`, `<s_7, s_8, s_THETA>` permutes the `4` matter copies `LAB` via `s_7 = (1 2)`, `s_8 = (2 3)`, `s_THETA = (3 4)`, generating `S_4` (order `24`).

---

## Failed predictions, slips, and limits

- **Failed prediction (part of P4):** Predicted `U_6` would have operator Schmidt rank `2` across `D_5 | (P_F, A_3)` and map generic product states to rank `2` across `D_5 | (P_F, A_3)`. In fact, `U_6` has **operator Schmidt rank `1`** across `D_5 | (P_F, A_3)` (`I_4^{D_5} tensor U_6^{(P_F, A_3)}`) and produces **Schmidt rank `1`** on all product states across `D_5 | (P_F, A_3)`. Reason: `c_PF = alpha_2 + alpha_5` makes `D_5 / {0, c_PF} = {1..4}`, which commutes elementwise with `U_6`. So `U_6` entangles **`P_F` with `A_3`** (rank `2`), NOT `D_5` with `(P_F, A_3)`.
- **Refinement on P3:** On `V_+`, `U_7 U_9 = +hat{T}_{alpha_7}` whereas on `V_-`, `U_7 U_9 = -I`, yet `U_F9|_{V_+}` and `U_F9|_{V_-}` still share the exact same order (`8`), non-scalar square, and traces `[0, 0, 0, -8, 0, 0, 0, 8]`.
- **Refinement on P5:** Noting explicitly that `C^4_{1..4} tensor_C C^4_{6..9}` is a tensor product over `C` (`Q(i)`), not `R`, because each `2^{1+4}_-` factor is quaternionic (`FS = -1`).
- **Slips fixed before final run:**
  1. Missing `q2_div` import in `run.py`.
  2. `bip_orient_19` topological order puts node `1` before `7, 9` (since node `1` is a leaf off `3` and commutes with `2, 5, 7, 9`); replaced index-slice assertion with exact matrix equality check against `U_G9 * U_F9`.
  3. `qc_charpoly_q2_hermitian` initially converted off-diagonal complex entries of Hermitian `G` to `Q(sqrt(2))`; fixed to compute Newton traces `Tr(G^k)` over `Q(sqrt(2), i)` and convert only the real traces to `Q(sqrt(2))`.
  4. `build_tensor_basis_14_x_69` needed `& 1` mod-2 reduction when summing `e8.THETA` coordinates.
- **Limits:** Exact pure Python 3.9.6 stdlib arithmetic (`int`, `Fraction`, `Q(sqrt(2))`, `Q(sqrt(2), i)`) only; one round, not yet read by a hostile reader; no Lean proof; no comparison with experimental measurements.
