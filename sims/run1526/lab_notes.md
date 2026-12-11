# Lab Notes: Run 1526 (Weil Clifford Group, Half-Day Involution J, and M_9 Block Symmetry)

Date: 2026-11-28
Status: Completed (`59.528s`, pure Python 3.9.6 stdlib, `sims/run1526/run.py`, `sims/run1526/results.json`).

## Searched first (from coordinator)
1. `"sigma4 partition cutoff involution Clifford"` -> 0 records.
2. `"stabilizer Siegel Weyl pocket triality"` -> 0 records.

Prior clean crystal records used as base: `CRY-290` (run 1510: `U_1..U_8` and Basis B), `CRY-294` (run 1512: `U_9` and `(U_W9)^{30} = +I`), `CRY-301` (run 1519: `256` `EDGES9` cuts and `(|+> (+) |->) tensor C^4_{D_5} tensor C^2_{A_3}` tensor basis), `run 1523` (Weil walks, `M_9` blocks, and `J = U_W9(bip)^{15}`).

## What is put in
- Clean crystal only: `tower/e8.py`, `tower/stack.py`, `tower/standard_model.py`, `tower/wires.py`, plus exact builders from `sims/run1506/run.py`, `sims/run1510/run.py`, `sims/run1512/run.py`, `sims/run1519/run.py`, `sims/run1523/run.py`.
- Pure Python 3.9 stdlib only (`int`, `Fraction`, `Q(sqrt(2))`, dyadic `Z[sqrt(2)]`, `Q(sqrt(2), i)`). No `numpy`, no `sympy`, no `.venv`, no old-map files, no comparison with experimental measurements.
- Physics words ("entanglement", "stabilizer", "Pauli", "gate", "chirality", "Clifford") are marked **shape, not a result**.

## Predictions (stated before running)

### P1: Anatomy of the half-day involution `J = U_W9(bip)^{15}` and `J_hub = U_W9(hub)^{15}`
1. **Clifford normalizer outside `2^{1+8}_+`:** `J` and `J_hub` lie **outside** `2^{1+8}_+` (having `Q(sqrt(2))` entries in Basis B), yet lie **inside** the real Clifford normalizer `N_{SO(16)}(2^{1+8}_+)`, inducing an exact involution `w_J` on `F_2^8 = Q(E8)/2Q(E8)`.
2. **Comparison with classical `W_9^{15}`:** Unlike E8's `W_8^{15} = -I` (trivial mod 2), `W_9_E8^{15}` in `W(E8)` is a non-scalar involution (not `-I`), so `w_J != I_8` on `F_2^8` and `w_J = W_9_E8^{15} mod 2`. We also compute the exact affine action of `W_9^{15}` on `(x, L, f)`.
3. **Why `op_rank = 2` maps all `16` computational product states to product states (`shape, not a result`):** Because `op_rank(P_F | (D_5, A_3)) = 1`, `J` factors as `Q_{PF} tensor M_{8x8}` across `P_F | (D_5, A_3)`. Across `D_5 | A_3`, `M_{8x8}` has `op_rank = 2` and decomposes as `A_0 tensor B_0 + A_1 tensor B_1` corresponding to a controlled-Pauli gate `(U_{D_5} tensor U_{A_3}) * (Pi_0 tensor I_2 + Pi_1 tensor P_{A_3})` with computational-basis-aligned projectors `Pi_0, Pi_1` of rank `2` on `C^4_{D_5}`, mapping every `|pf>|a>|b>` to a product state (`S = 0`) while entangling superpositions.

### P2: Exact finite groups `G_E8 = <U_1..U_8>` and `G_E9 = <U_1..U_9>` in `SO(16)`
1. **Relation of `U_9` to `U_7` on `V_+` and `V_-`:** We verify the exact relation between `U_9` and `U_7` on the two `8D` `P_F` eigenspaces `V_+` and `V_-`.
2. **Induced action on `F_2^8` and kernel:** `<U_1^2, ..., U_8^2>` generates all `512` elements of `2^{1+8}_+`. The induced reflections `s_1..s_8 mod 2` generate all of `O^+(8, 2)` (exact order `348,364,800`, verified via deterministic Schreier-Sims in `GL(8, F_2)`). By Schur's lemma on the `16D` irreducible representation of `2^{1+8}_+`, the kernel `ker(G_E8 -> O^+(8, 2))` in `SO(16)` is exact `2^{1+8}_+` (order `512`).
3. **Membership of `U_9` in `G_E8`:** Building `U_THETA = U_w U_1 U_w^{-1} in G_E8` (where `w(alpha_1) = THETA` in `W(E8)`), both `U_9` and `U_THETA` induce `s_THETA` on `F_2^8`. Hence their ratio `R = U_9 * U_THETA^{-1}` induces the identity on `F_2^8`, so by Schur's lemma `R` MUST lie in `2^{1+8}_+` (`R = +- g_q(a)` for some `a in F_2^8`). Thus we predict **`U_9 in G_E8`**, **`G_E9 = G_E8`**, and **`|G_E8| = |G_E9| = |N_{SO(16)}(2^{1+8}_+)| = 512 * 348,364,800 = 178,362,777,600`**.

### P3: Pauli-frame evolution under `U_W9(bip)^k` and `M_9` Basis B block structure
1. **Observable trajectories (`k = 0..30`):** Under conjugation by `U_W9(bip)^k`, the `4` Basis A torus parities (`c_PF`, `c_UP1`, `c_weak`, `c_a7`) and the `4` Basis B diagonal Cartan parities (`L_q`) evolve through `2^{1+8}_+` cosets (`+- g_q(c_k)`). At every `k not in {0, 15, 30}`, the conjugate of `P_F` lies outside `L_q` (and outside the tensor-basis diagonal group), explaining `<psi_k | P_F | psi_k> = 0`; at `k = 15` (`J`), `J P_F J = +P_F`. We also expect `J` to map single-factor Paulis of `C^4_{D_5}` and `C^2_{A_3}` within `D_5 x A_3` via its controlled-Pauli structure.
2. **`M_9` block symmetry in Basis B:** The `t -> t ^ 14` (`1110_2`) involution on Basis B (`0^14 = 2^12 = 4^10 = 6^8 = 14`, `1^15 = 14`) corresponds to a `q=0` coset operator `g_q(c_{14})` in `2^{1+8}_+` (a product of `M_q` generators) that commutes with `M_9`, while the `t & 1` parity (`L_q[3]`) commutes with `M_9` and separates the `4 x (2x2)` blocks (`t & 1 == 0`) from the `2 x (4x4)` blocks (`t & 1 == 1`). We compute the exact `2^{1+8}_+` commutant of `M_9`, `U_F9 + U_F9^T`, and `U_G9 + U_G9^T` to identify the exact stabilizing subgroup.

---

## Results (after running `sims/run1526/run.py`)

### P1 Results (HELD, with exact gate and root identifications)
- **Outside `2^{1+8}_+`, inside `N_{SO(16)}(2^{1+8}_+)`:** Neither `J` nor `J_hub` lies in `2^{1+8}_+` (`J_bip_in_2_1_8 = False`, `J_hub_in_2_1_8 = False`). Both normalize `2^{1+8}_+`, inducing involutions `w_J` and `w_{J_hub}` on `F_2^8`.
- **Classical `W_9^{15}` is a SINGLE E8 root reflection:** `W_9(bip)^{15}` on E8 has `Tr = 6`, eigenvalues `(+1)^7, (-1)^1`, and equals the single root reflection `s_{r_bip}` for `r_bip = (1, 2, 2, 3, 2, 2, 2, 1)` (height `15`), while `W_9(hub)^{15}` equals the single root reflection `s_{r_hub}` for `r_hub = (1, 2, 2, 3, 2, 2, 1, 1)` (height `14`). Both match `w_J` and `w_{J_hub}` mod `2` identically (`True`). On `(x, L, f)`, `W_9(bip)^{15}` sends `(0, 1, 0) -> ((0, -1, -1, 0, -1, 0, -1, 0), 1, 4)` and `(0, 0, 1) -> (0, 0, 1)`, while `W_9(bip)^{30}` sends `(0, 1, 0) -> ((1, 0, 0, 3, 0, 2, 0, 1), 1, 15)`.
- **Exact controlled-Hadamard gate formula (`shape, not a result`):** In the 4-qubit tensor basis `(P_F, D_{5,0}, D_{5,1}, A_3)`:
  - `J = -1/sqrt(2) * (Z_PF I_D0 X_D1 X_A3 + Z_PF Z_D0 X_D1 Z_A3)`
    `= (-Z_PF) tensor X_D1 tensor ( |0><0|_{D0} tensor H_{A3} + |1><1|_{D0} tensor (X H X)_{A3} )` (`H = (X + Z)/sqrt(2)`).
  - `J_hub = -1/sqrt(2) * (I_PF I_D0 Y_D1 Z_A3 + I_PF Z_D0 Y_D1 Y_A3)`
    `= (-I_PF) tensor Y_D1 tensor ( |0><0|_{D0} tensor ((Z + Y)/sqrt(2))_{A3} + |1><1|_{D0} tensor ((Z - Y)/sqrt(2))_{A3} )`.
  Because `|0><0|_{D0}` and `|1><1|_{D0}` are diagonal in the `D5_0` computational basis, both `J` and `J_hub` map every computational product state `|pf>|a0, a1>|b>` to a product state (`rank = 1`, `S = 0`) while entangling superpositions across `D5_0 | A3`.

### P2 Results (HELD EVEN MORE STRONGLY THAN PREDICTED)
- **`U_9` vs `U_7`:** Verified `U_9 = -U_7` on `V_+` and `U_9 = -U_7^{-1}` on `V_-`.
- **Kernel & quotient:** `<U_1^2, ..., U_8^2>` generates all `512` elements of `2^{1+8}_+`; its `16D` commutant over `Q(sqrt(2))` has dimension `1` (Schur's lemma). Deterministic Schreier-Sims in `GL(8, F_2)` gives orbit sizes `[120, 63, 32, 12, 5, 4, 3, 2]` and exact order `|<s_1..s_8 mod 2>| = |O^+(8, 2)| = 348,364,800`, and `s_THETA mod 2` sifts to `I_8` inside `<s_1..s_8 mod 2>`.
- **Exact identity `U_9 = U_THETA`:** Using the length-`28` Weyl word `w = [3, 4, 2, 5, 4, 3, 6, 5, 4, 2, 7, 6, 5, 4, 3, 1, 8, 7, 6, 5, 4, 2, 3, 4, 5, 6, 7, 8]` mapping `alpha_1 -> THETA`, `U_THETA = U_w U_1 U_w^{-1} in G_E8` satisfies **`R = U_9 * U_THETA^{-1} = +I`** identically (`sign = +1`, `coset = (0,0,0,0,0,0,0,0)`). Therefore **`U_9 in G_E8`**, **`G_E9 = G_E8 = N_{SO(16)}(2^{1+8}_+)`**, and **`|G_E8| = |G_E9| = 512 * 348,364,800 = 178,362,777,600`**.

### P3 Results
- **P3.1 (HELD WITH REFINEMENT):**
  - `P_F` conjugates to a Tensor-Basis diagonal operator **only at `k = 0, 15, 30`**, returning to `+P_F` at `k = 15, 30`. (Wait: in Basis B, `P_F(k)` IS diagonal at `k = 0, 2, 8, 15, 17, 23, 30`! At `k = 2, 17` it equals `+g_q(L_0 ^ L_2 ^ L_3)`, and at `k = 8, 23` it equals `+g_q(L_3)`, which are Basis-B diagonal yet off-diagonal in Tensor Basis!)
  - Among the `240` root operators `hat{T}_r` under `U_W9(bip)^k`: at every `k = 0..30`, `112` commute with `P_F`, `40` have coset in `D_5`, and `12` have coset in `A_3` (since `W_9(bip)^k` bijects the `240` roots); `J` (`k = 15`) fixes `126` roots (`56` with `+1` sign, `70` with `-1` sign) and negates `2` roots (`+-r_bip`).
  - Under `J` (`k = 15`), `7/15` `D_5` Paulis remain purely on `D_5`, `15/15` commute with `P_F`, and `1/3` `A_3` Paulis (`Y_A3 -> -Y_A3`) remains purely on `A_3`, while `Z_A3 -> Z_D0 X_A3` and `X_A3 -> Z_D0 Z_A3`.
- **P3.2 (`M_9` block symmetry, PARTIAL FAILURE + EXACT EXPLANATION):**
  - **Failed sub-prediction:** `t -> t ^ 14` (`1110_2`) does **NOT** commute with `M_9`. The `2^{1+8}_+` commutant of `M_9` has size **`4`**, all diagonal in Basis B: `{I, L_1 L_2, L_3, L_1 L_2 L_3}` (with `0` anticommuting cosets).
  - **Exact mechanism:** `M_F9 = U_F9 + U_F9^T` is **purely diagonal in Basis B** (`+-sqrt(2)`), commuting with `32` cosets (`xor_mask in {0, 1}`). Meanwhile `M_G9 = U_G9 + U_G9^T` commutes with `32` cosets, including `t -> t ^ 14` (`M_0 M_1 M_2`), `t -> t ^ 8` (`M_0`), and `t -> t ^ 6` (`M_1 M_2`). On `s_3 = 0` (`t & 1 == 0`, eigenvalue `+1` of `L_3`), `M_G9` links only `t <-> t ^ 14` (`4 x (2x2)` blocks); on `s_3 = 1` (`t & 1 == 1`, eigenvalue `-1` of `L_3`), `M_G9` has `0` diagonal and links `t <-> t ^ 6` and `t <-> t ^ 8` (`2 x (4x4)` blocks). Adding diagonal `M_F9` preserves all `6` blocks while breaking the `t -> t ^ 14, t ^ 8, t ^ 6` off-diagonal symmetries (`L_1 L_2` separates `[0,14],[6,8]` from `[2,12],[4,10]` and `[1,7,9,15]` from `[3,5,11,13]`).
  - Furthermore, the `6` blocks explain `charpoly(M_9)` via `Q(sqrt(2))/Q` Galois conjugation: `[2,12]` and `[6,8]` each give `(x^2 - 2x - 2)`; `[0,14]` and `[4,10]` are Galois conjugates multiplying to `(x^2 - 2)(x^2 - 4x + 2)`; and `[1,7,9,15]` and `[3,5,11,13]` are Galois conjugates multiplying to `(x^2 - 2)(x^6 - 14x^4 + 44x^2 - 8)`.

## Failed predictions (reported plainly)
1. **P3.1 minor surprise:** `P_F(k)` becomes diagonal in Basis B at `k = 2, 8, 17, 23` as well as `0, 15, 30` (still off-diagonal in Tensor Basis at `k = 2, 8, 17, 23`, preserving `<P_F> = 0`).
2. **P3.2 (`t -> t ^ 14` symmetry of `M_9`):** Failed for `M_9` as a whole (`M_9` commutes with only `{I, L_1 L_2, L_3, L_1 L_2 L_3}`); `t -> t ^ 14` (`M_0 M_1 M_2`) is an exact symmetry of `U_G9 + U_G9^T` alone, broken by the diagonal `+-sqrt(2)` signs of `U_F9 + U_F9^T`.

## Slips fixed before final run
1. Forgot `fast_state_entanglement` import from `sims.run1523.run` (added).
2. First version exceeded 60s due to dense `16x16` `q2`/`qc` matrix multiplies in `pauli_traj` and double Schreier-Sims; replaced with `sift` check for `s_THETA`, precomputed sparse Pauli bases, `q2_mat_conj_sp` / `q2_sp_commutes`, and `2^{1+8}_+` coset evolution, bringing total runtime to `59.528s`.

## Limits
- Pure Python 3.9.6 exact arithmetic (`int`, `Fraction`, `Q(sqrt(2))`, dyadic `Z[sqrt(2)]`, `Q(sqrt(2), i)`).
- One round, not yet read by a hostile reader; no Lean proof; no comparison with experimental measurements.
