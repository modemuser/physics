# Lab Notes: Run 1512 (E9 Day in SO(16), D_5 x A_3 Decomposition, Spin(8) Triality, and E10/E11 Doubling Test)

Date: 28 Nov 2026
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, `tower/wires.py`, `sims/run1506/run.py`, `sims/run1510/run.py`, `notes/atlas-stack-web/heisenberg-16d-representation.md`).
System `python3` (Python 3.9.6, pure stdlib: integers, Fractions, exact `Q(sqrt(2))` pairs, exact dyadic `Z[sqrt(2)]`).

## Searched first (carried from coordinator)
1. "triality Weil billiard fundamental chamber Lehmer fourth copy": 0 records.
2. "Weinberg Bell CHSH interference anomaly neutral current": 0 records. (Prior sheets: CRY-286, run 1510: explicit 16D `SO(16)` Weil rep on `G_1 / K_q ~ 2^{1+8}_+` where `U_j = (+-I + hat{T}_{alpha_j})/sqrt(2)`, `U_j^4 = -I`, `U_j^8 = +I`, `U_W = U_G8 * U_F8` has order `15`, and `U_6` alone mixes the `8 + 8` `P_F` eigenspaces.)

## What is put in
- `E8`, `E9`, `E10`, `E11` Cartan matrices `C8, C9, C10, C11` from `tower/e8.py`, `tower/stack.py`, and the 11-node chain extension (`C11[9][10] = C11[10][9] = -1`).
- Basis B (real `q`-Lagrangian basis of `G_1 / K_q ~ 2^{1+8}_+` in `SO(16)`) and `U_1..U_8` from `sims/run1510/run.py`.
- Tits lifts `tilde_T_u` and `tilde_S_w` on `tilde_W(E10)` and `tilde_W(E11)`.
- Standard Model and wire labels from `tower/standard_model.py` and `tower/wires.py` (all physics words marked as **shape, not a result**).

## Pre-run predictions (written before running `run.py`)
1. **P1 (Lift of `n_9` to `U_9` in `SO(16)`):**
   - Conjugation by `n_9` in `tilde_W(E10)` preserves `K_q` (`+1` on all 8 generators) and sends `tilde_T_u -> eps_tilde(9, u) * tilde_T_{s_THETA(u)}` with constant scalar sign `eps_tilde(9, u) in {+1, -1}` across `L = 1`.
   - A unique coset `v_9 in F_2^8` (predicted `v_9 in {0, c_THETA}`, so `U_9 = (+-I + rho_B(hat{T}_THETA)) / sqrt(2)`) matches `n_9`'s conjugation on all 240 `hat{T}_u`.
   - `U_9` commutes with `U_1..U_7`, satisfies the braid relation with `U_8`, has `det(U_9) = +1`, `U_9^4 = -I`, `U_9^8 = +I`, and preserves the `8 + 8` `P_F` eigenspace split.
2. **P2 (`U_W9` and the 9-mirror day `(U_W9)^30`):**
   - In `W(E8)`, `W9_proj = s_1 s_4 s_6 s_8 * s_3 s_2 s_5 s_7 s_THETA` has `det = -1` and order dividing `30`.
   - Since `(tilde_W9)^30 = tilde_T_{T_day} * n_{T_day mod 2}^2` on `L = 1` (run 1506), both factors conjugate `hat{T}_u` by `(-1)^{pair_8(u, T_day)}` so `(tilde_W9)^30` conjugates every `hat{T}_u` to `+hat{T}_u`. Therefore `(U_W9)^30` commutes with all 240 `hat{T}_u` and must be `+I` or `-I` (predicted `+I`), NOT a non-scalar element of `2^{1+8}_+`.
   - Exact arithmetic in `Q(sqrt(2))` gives the exact order, traces, and characteristic polynomial of `U_W9`.
3. **P3 (`W(D_5) x W(A_3)` decomposition of `V_+` and `V_-`):**
   - `D_5 = {nodes 1..5}` (`40` roots) and `A_3 = blind(5) = {nodes 7, 8, -THETA}` (`12` roots) are orthogonal, and all `5 x 3 = 15` pairs `(U_i, U_j)` (`i in 1..5`, `j in 7,8,9`) commute (`+I`).
   - Over `F_2`, `D_5` has dimension `5` with 1-dimensional radical `c_PF = alpha_2 + alpha_5`, and `A_3` has dimension `3` with the SAME 1-dimensional radical `c_PF = alpha_2 + alpha_5`.
   - Thus on both `V_+` (`dim 8`) and `V_-` (`dim 8`), `<hat{T}_u : u in D_5>` acts via `2^{1+4}` (`4D` irrep) and `<hat{T}_u : u in A_3>` acts via `Q_8` (`2D` irrep), giving an exact tensor product `V_+ = C^4_{D_5} tensor C^2_{A_3}` and `V_- = C^4_{D_5} tensor C^2_{A_3}` (`8 = 4 tensor 2`).
   - Since `U_1..U_5` are supported in `D_5` and `U_7, U_8, U_9` in `A_3`, `<U_1..U_5>` acts only on the `4`-dim factor and `<U_7, U_8, U_9>` acts only on the `2`-dim factor (`2O` or a quotient/extension of `S_4`). `U_W9` (which contains `U_6`) couples `D_5` and `A_3` and mixes `V_+` and `V_-`.
4. **P4 (`W(D_4)` and `Spin(8)` triality):**
   - `D_4 = first_four = {nodes 2, 3, 4, 5}` (`24` roots) has `F_2`-rank `4` with 2-dimensional isotropic radical `<alpha_2 + alpha_5, alpha_2 + alpha_3>` (`P_F` and `wires.UP[1]`) and `2`-dimensional symplectic quotient `Q_8`.
   - `(P_F, wires.UP[1])` splits `16D` into `4 + 4 + 4 + 4`. Each `4`-block carries `2` copies of `Q_8`'s `2`-dim irrep (separated by `A_3`).
   - The order-3 triality automorphism cycling `{2, 3, 5}` (fixing hub `4`) cycles `P_F -> wires.UP[1] -> (alpha_3 + alpha_5) -> P_F`, fixing the `(+, +)` `4`-block in `V_+` and cycling the other three `4`-blocks `(+, -), (-, +), (-, -)` (`4 -> 4 -> 4`). We test whether this triality is realized inside `W(E8)` and lifted to `SO(16)`.
5. **P5 (`E10`, `E11`, and `<hat{T}_u, U_6>` doubling test):**
   - On `E10`, `[tilde_T_u, tilde_S_w]` is non-central (a hyperbolic/Lorentzian transformation on `(x, L, f)`, not `+-I`), so `<tilde_T_u, tilde_S_w>` does not form `2^{1+10}`.
   - On `E11`, `n_11` commutes with all `tilde_T_u` (`u in E8`), so adding `n_11` does not double `16 -> 32`.
   - On `SO(16)`, `<hat{T}_u, U_6>` (containing `P_F`) generates a finite group of order `1024` (`2^{1+8}_+` extended by `Z_2`), acting on `16D` without doubling to `32 = 16 + 16*` of `Cl(10)`.

---

## Results (`sims/run1512/run.py`, `28.486s`, `results.json`)

1. **Part 1 (`n_9` and `(U_W9)^30` in `SO(16)`):**
   - **P1 held:** `n_9` preserves `K_q` (`+1` on `8/8` generators), acts as constant scalar `eps_tilde(8, u)` on `L = 1`, and has unique solution **`v_9 = (0,0,0,0,0,0,0,0)`**, giving **`U_9 = (I + rho_B(hat{T}_THETA)) / sqrt(2)`** (`det = +1`, `Tr(sqrt(2)*U_9) = +16`, `U_9^4 = -I`, `U_9^8 = +I`). `U_9` commutes (`+1`) with `U_1..U_7`, braids (`+1`) with `U_8`, and preserves the `8 + 8` `P_F` eigenspaces (`pm = mp = 0`).
   - **P2 held:** In `W(E8)`, `W9_proj` has order `30` and characteristic polynomial `Phi_1 * Phi_2 * Phi_3 * Phi_5 = x^8 + 2x^7 + 2x^6 + x^5 - x^3 - 2x^2 - 2x - 1`. In `SO(16)`, **`U_W9 = U_G9 * U_F9`** has exact order **`30`**, **`(U_W9)^30 = +I`** (`240/240` direct check confirms `(tilde_W9)^30` conjugates `tilde_T_u` to `+tilde_T_u`), `(U_W9)^15` is a non-coset `SO(16)` matrix, all odd traces `Tr(U_W9^{2m+1}) = 0`, even traces `k = 2,4,...,30` are `[2, 2, -4, 2, -8, -4, 2, 2, -4, -8, 2, -4, 2, 2, 16]`, and exact characteristic polynomial is **`x^{16} - x^{14} + x^{10} - x^8 + x^6 - x^2 + 1 = Phi_{15}(x) * Phi_{30}(x)`** (so `charpoly(U_W9^2) = Phi_{15}(x)^2`).

2. **Part 2 (`W(D_5) x W(A_3)` on `V_+` and `V_-`):**
   - **P3 held, with exact quaternionic real-vs-complex detail:** All `15/15` pairs `(U_i, U_j)` (`i in 1..5`, `j in 7,8,9`) commute (`+1`). Over `F_2`, `D_5` (`dim 5`) and `A_3` (`dim 3`) share the exact 1-dimensional radical `c_PF`, and `D_5 + A_3` spans `128` cosets (`c_PF^\perp`).
   - On `V_+` (`P_F = +1`) `hat{T}_THETA = - hat{T}_{alpha_7}`, while on `V_-` (`P_F = -1`) `hat{T}_THETA = + hat{T}_{alpha_7}`. Both `W_A3` (`<U_7, U_8, U_9>`, order `48 = 2O`) representations on `V_+` and `V_-` have identical trace spectra (`{8: 1, -8: 1, 4*sqrt(2): 6, -4*sqrt(2): 6, 4: 8, -4: 8, 0: 18}`).
   - Inside BOTH `V_+` (`dim 8`) and `V_-` (`dim 8`):
     - `D5_shifts` (order `32`) and `W_D5` (`<U_1..U_5>`, order `3840`) have `commutant_dim = 4`, `center_dim = 1`, `sum m_i^2 = 4`, and **`FS_sum = -2`** (meaning over `C`, `8 = 2 * C^4` where `C^4` is **quaternionic**, `FS = -1`; over `R`, `R^8` is irreducible with commutant `H` of dim `4`).
     - `A3_shifts` (`Q_8`, order `8`) and `W_A3` (`2O`, order `48`) have `commutant_dim = 16`, `center_dim = 1`, `sum m_i^2 = 16`, and **`FS_sum = -4`** (over `C`, `8 = 4 * C^2` where `C^2` is **quaternionic**, `FS = -1`; over `R`, `R^8 = 2 * R^4 = H^2` with commutant `M_2(H)` of dim `16`).
     - `D5_x_A3_shifts` (order `128`, `sum m_i^2 = 1`, `FS = +1`) and `WD5_x_WA3` (`commutant_dim = 1`) act irreducibly (`8 = C^4 tensor_C C^2`, where the tensor product of two quaternionic irreps is real).
   - `U_W9` mixes `V_+` and `V_-` equally (`pp = 4.0, pm = 4.0`) and does not commute with `U_7, U_8, U_9` (`[False, False, False]`).

3. **Part 3 (`W(D_4)` and `Spin(8)` triality):**
   - On each of the four `4`-dimensional `(P_F, wires.UP[1])` blocks (`++`, `+-`, `-+`, `--`), `D4_shifts` (`Q_8`, order `8`) and `W_D4` (`2O`, order `48`) have `commutant_dim = 4`, `center_dim = 1`, `sum m_i^2 = 4`, `FS_sum = -2` (over `C`, `4 = 2 * C^2`, quaternionic; over `R`, irreducible `R^4 = H`).
   - Realized `Spin(8)` triality `w_tri` explicitly inside `W(E8)` (word length `142`, order `3` in `W(E8)`, mapping `(alpha_2, alpha_3, alpha_5, alpha_4) -> (alpha_3, alpha_5, alpha_2, alpha_4)`), and lifted it to `U_tri` in `SO(16)` (order `6`, `U_tri^3 = -I`).
   - `U_tri` conjugates `U_2 -> +U_3 -> +U_5 -> +U_2`, `U_4 -> +U_4`, and `P_F -> +UP[1] -> +g_q(c_{35}) -> +P_F`.
   - **Failed prediction (P4 fixed block):** P4 predicted `++` would be fixed and `(+- , -+ , --)` cycled. In fact, **`--` (`(-1, -1)`) is FIXED** and **`++ -> -+ -> +- -> ++`** is cycled! Reason: in `G_1 / K_q`, `P_F * UP[1] = - g_q(c_{35})` (`-1` sign from `hat{T}_a * hat{T}_b` ordering/phase), so `(P_F, UP[1], g_q(c_{35}))` equals `(-1, -1, -1)` on `--` (triality-symmetric) vs `(+1, +1, -1)` on `++`, `(-1, +1, +1)` on `-+`, and `(+1, -1, +1)` on `+-`.

4. **Part 4 (`E10`, `E11`, and `<hat{T}_u, U_6>` 16->32 test):**
   - **P5 held:** On `E10`, `[tilde_T_u, tilde_S_w]` fails to fix `p0` across all 5 pairings (`-2..2`) and has infinite order for `pair in {-2, -1, 1, 2}` and order `3` (trace `7`, non-central) for `pair = 0`.
   - On `E11`, `s_11(x, L, f, k) = (x, L, f + L - 2k, L - k)` commutes with all `240` `tilde_T_u` on both `k = 0` and `k = 1`, while `n_11^2 = -I` on all `240` roots at `L = 1` (`k = 0, 1`), and `[tilde_T_u, tilde_K_w]` is non-central (`trace = 16`, does not fix `r_{k1}`).
   - In `SO(16)`, `<hat{T}_1..hat{T}_8, U_6>` (which contains `P_F`) has exact order **`1024`** (`= 2 * 512`, since `U_6^2 = hat{T}_{alpha_6}`), `commutant_dim = 1`, `sum m_i^2 = 1`, `FS = +1` on `R^{16}`. No `32 = 16 + 16*` `Cl(10)` doubling appears.

## Failed predictions, slips, and limits
- **Failed prediction (P4 fixed block):** `--` (`P_F = -1, UP[1] = -1`), NOT `++`, is fixed by `U_tri`, because `P_F * UP[1] = - g_q(c_{35})` in `G_1 / K_q`.
- **Nuance on `v_9`:** Unlike `F8` nodes `{3, 2, 5, 7}` which have `v_j = alpha_j`, node `9` (in `F9`) has `v_9 = 0` (`U_9 = (+I + hat{T}_THETA)/sqrt(2)`).
- **Slip fixed before final run:** In `run_part3` initial draft, the fallback used `M_12` twice instead of testing both `M_34 * M_12` and `M_12 * M_34` for the 3-cycle in `W(E8)`; fixed cleanly and verified `order = 3` in `W(E8)` and `order = 6` (`U_tri^3 = -I`) in `SO(16)`.
- **Limits:** Exact pure Python integers, Fractions, `Q(sqrt(2))`, and dyadic `Z[sqrt(2)]` arithmetic only; `WD5_x_WA3` group order not enumerated past `2000` (its `commutant_dim = 1` already proves irreducibility); no Lean proof; no comparison with experimental measurements.
