# Run 1553 Lab Notes: Exact Rational Commutants (`E_8`, `E_6 x A_3`, `D_5 x A_4`), Place 6 Readiness Audit, and `CRY-080` Lean Check

Date: 2026-11-28
Wave: 15D (`sims/run1553`)
Standing: Clean crystal only. Pure Python 3.9.6 stdlib (`fractions.Fraction`, integer and exact rational linear algebra). No experimental comparisons. Physics labels (`E_6`, `A_3`, `Dirac`, `chirality`, `unitarity`, `Z2 gauge`, `Nielsen-Ninomiya`, `anomaly`, `spin`, `space`, `time`) are marked `shape, not a result`.

## Searched first

- Coordinator pre-run search already completed (`0` records).
- Directly read clean-crystal prerequisites:
  - `CRY-319` (`Physics/Stack/Weil16.lean`), `CRY-332` (`sims/run1543/run.py`), `CRY-335` (`sims/run1547`), `CRY-336` (`sims/run1546/run.py`), `CRY-337`, `CRY-338`, and `Physics/Billiard/WeilMatterO8C.lean`.
  - `sims/run1512/run.py` (`build_basis_B_and_U1_to_8`), `sims/run1519/run.py` (`build_U1_to_U9`, `build_tensor_basis_D5_x_A3`).
  - `Physics/Stack/Turn.lean` and `Physics/Tick/TurnIsArms.lean` (for `CRY-080`).
  - `registry/results/crystal.jsonl` (314 records total; 108 records in the 7 `"names: ..."` rungs, all currently `open`).
- Pre-check note before writing `run.py`: in `sims/run1512/run.py` Basis B, `v_list = [0, 2, 4, 0, 16, 0, 64, 0]`, so `sqrt(2) * U_k = rho_B(v_k) * (I + hatT(alpha_k))` equals `I + hatT(alpha_k)` for `k in {1, 4, 6, 8}` and has a nonzero coset shift `v_k` for `k in {2, 3, 5, 7}`, whereas `sqrt(2) * U_9 = I + hatT(THETA) = I + hatT(-THETA)` (`v_9 = 0`, and `hatT(-THETA) == hatT(THETA)`). Therefore the script will test BOTH the actual Basis B Weil mirrors `S_k = sqrt(2) * U_k` (`UB_s` and `U9_s`) AND the pure extraspecial root matrices `hatT(alpha_k)` and `hatT(-THETA)`.

## What is put in

1. Exact `16 x 16` integer matrices from `sims/run1512/run.py` (`UB_s[0..7]` and `hatT(alpha_1..alpha_8)`) and `sims/run1519/run.py` (`U9_s` and `hatT(-THETA)`), built from `tower/e8.py` and the Basis B Tits cover of `G_{E8}`.
2. Exact rational (`Fraction`) Gaussian elimination on `256` matrix variables to find exact `Q`-bases for `Comm_{M_{16}(Q)}(S)` (hence also `R`-bases and `C`-bases by scalar extension), together with exact multiplication tables, centers, and algebra structure checks.
3. Exact scan of all `314` records in `registry/results/crystal.jsonl`, auditing every Place 6 `"names: ..."` record against clean-crystal results `CRY-263..338` and existing Lean modules in `Physics/Storeys/`.
4. Direct read-only inspection of theorem names and types in `Physics/Stack/Turn.lean` and `Physics/Tick/TurnIsArms.lean` for `CRY-080`.

## Pre-run predictions

- **P1 (P4a, Schur no-go on `16D` `W(E_{10})`):**
  - P1a: Both `Comm_{M_{16}(Q)}(U_1..U_8)` and `Comm_{M_{16}(Q)}(hatT_1..hatT_8)` have exact dimension `1` (`Q * I_{16}`, hence `C * I_{16}` over `C`).
  - P1b: Consequently, NO `16 x 16` matrix `U_{10}` over `Q`, `R`, or `C` can commute with `U_1..U_8` and braid nontrivially with `U_9` (`(U_{10} U_9)^3 = +-I`), because any scalar `lambda * I_{16}` would force `U_9^3 = +-lambda^{-3} I_{16}`, contradicting `U_9` having order `8` (`U_9^4 = -I`).
- **P2 (P4b, `E_6 x A_3` `{8, 9, 10}` and `D_5 x A_4` net tests on `16D`):**
  - P2a: `Comm_{M_{16}(Q)}(hatT_1..hatT_6)` has dimension `4` (a `2^{1+2}` subalgebra of `M_{16}(Q)`). `Comm_{M_{16}(Q)}(U_1..U_6)` also has dimension `4` (or smaller if the `v_2, v_3, v_5` shifts impose extra constraints; predicted `4`).
  - P2b: Adding node `8` (`{U_1..U_6, U_8}`): `Comm_{M_{16}(Q)}(U_1..U_6, U_8)` has dimension `2`, spanned by `{I_{16}, hatT(alpha_8)}` (which is commutative, isomorphic to `Q(i)`).
  - P2c: Therefore `E_6` (`shape, not a result`) STILL obstructs an independent `10`th mirror `U_{10}` on `16D`: any matrix in `Comm(U_1..U_6, U_8)` lies in `span(I_{16}, hatT_8)` (even over `C`), so it cannot represent an independent `10`th reflection braiding with `U_9` (`(U_{10} U_9)^3 = +-I`) while remaining distinct from scalar multiples of `{I, U_8, U_8^T, hatT_8}` (test all orthogonal and unitary solutions explicitly!).
  - P2d: For `D_5` (`{U_1..U_5}`) and `D_5` + `{7, 8}` (`{U_1..U_5, U_7, U_8}`): `Comm_{M_{16}(Q)}(U_1..U_5)` has dimension `8` (split into the two `P_F = +-1` blocks, each holding a `4D` algebra containing the `A_3` `{7, 8, 9}` block), and `Comm_{M_{16}(Q)}(U_1..U_5, U_7, U_8)` has dimension `2` (`span(I_{16}, P_F)`), obstructing an independent `A_4` (`{7, 8, 9, 10}`) commuting with `D_5`.
- **P3 (P4c, Place 6 `"The names"` clean-crystal readiness audit):**
  - P3a: `crystal.jsonl` has `108` records in the 7 `"names: ..."` rungs (all `status == "open"`), out of which `89` lie in `CRY-056..165` and `19` lie in `CRY-166..188` (with `CRY-056..165` containing `106` records total).
  - P3b: `1` to `5` Place 6 records belong to Group A (mathematical core ready for a small clean-crystal Lean bridge right now, notably `CRY-080` recurrence), roughly `10` to `25` belong to Group B (concrete new clean-crystal structure exists in `CRY-263..338` with a specific named remaining gap), and the remaining `80` to `95` belong to Group C (not yet touched by clean crystal).
- **P4 (`CRY-080` Lean verification check):**
  - `Physics/Stack/Turn.lean` already contains `order_thirty`, `Mt_pow`, `thirty_is_shift`, `thirty_m`, and `never_back`, and `Physics/Tick/TurnIsArms.lean` contains `Eh_order` and `two_thirties`, so a small Lean module connecting these theorems to finite-map return and rising-count non-return closes `CRY-080`'s mathematical core on clean crystal.

## Results (run1553, 4.936s)

All results below are exact integer/rational (`Fraction`) arithmetic on `16 x 16` matrices (`256` linear variables) and exact JSON/Lean source inspection.

1. **Part 1: Exact rational commutants on `16D` (`M_{16}(Q)` and `M_{16}(C)`):**
   - **Basis B Weil mirrors vs `hatT`:** `v_list` (1-based nodes `1..9`) is `[0, 2, 4, 0, 16, 0, 64, 0, 0]`, giving `U_k^2 = +hatT(alpha_k)` for `k in {1, 4, 6, 8, 9}` and `-hatT(alpha_k)` for `k in {2, 3, 5, 7}`. Across `E_9`, all `28` non-edge pairs commute with sign `+1`, edges `(1,3)..(7,8)` satisfy `U_i U_j U_i = - U_j U_i U_j`, and `(8,9)` satisfies `U_8 U_9 U_8 = + U_9 U_8 U_9` with `(U_8 U_9)^3 = -I_{16}`.
   - **`E_8` (`U_1..U_8` and `hatT_1..hatT_8`) and `E_9` (`U_1..U_9`):**
     - `eq_rank = 255`, `dim_Q = 1`, `dim_C = 1`, `center_dim_Q = 1`: `Comm = Q * I_{16}` (`C * I_{16}` over `C`).
     - Proves strictly by Schur's lemma that NO `16 x 16` matrix `U_{10}` over `Q`, `R`, or `C` can commute with `U_1..U_8` and braid nontrivially with `U_9`: `E_{10}`'s tenth node cannot close on the `16D` Weil floor.
   - **`E_6` (`U_1..U_6` and `hatT_1..hatT_6`):**
     - `Comm(U_1..U_6) == Comm(hatT_1..hatT_6)` identically (`eq_rank = 252`, `dim_Q = 4`, `center_dim_Q = 1`, `skew_dim = 3`, `sym_dim = 1`, `trace_form_det != 0`).
     - Exact algebra: `4D` definite quaternion algebra `H_Q` (`H` over `R`, `M_2(C)` over `C`), spanned over `Q` by `{I_{16}, hatT_8, hatT_9, hatT_8 hatT_9}` (trace Gram `diag(16, -16, -16, -16)`), containing `S_8, S_9, hatT_8, hatT_9`.
   - **`E_6` + node `8` (`{U_1..U_6, U_8}` and `{hatT_1..hatT_6, hatT_8}`):**
     - `Comm(U_1..U_6, U_8) == Comm(hatT_1..hatT_6, hatT_8)` identically (`eq_rank = 254`, `dim_Q = 2`, `center_dim_Q = 2`, `skew_dim = 1`, `sym_dim = 1`), commutative algebra `Q(i)` (`C` over `R`, `C x C` over `C`) spanned by `{I_{16}, hatT_8}`. Adding `U_9` (`{U_1..U_6, U_8, U_9}`) drops `dim_Q` to `1` (`Q * I_{16}`).
     - **Algebraic obstruction of `U_{10}` (`E_6 x A_3` on `16D`):** Inside `Comm_{M_{16}(C)}(E_6, U_8) = C * I_{16} + C * hatT_8`, any `T_{10} = alpha I + beta hatT_8` with `T_{10}^2 = -I` forces `T_{10} = +-i I` (commutes with `hatT_9`) or `T_{10} = +- hatT_8` (collapses node `10` onto node `8`). Moreover, for any unitary `U_{10} = alpha I + beta hatT_8 in U(16)`, `(U_{10} U_9)^3 = c I` (`|c|=1`) forces `|Tr_{M_2}(U_{10} U_9)| = |sqrt(2) * alpha| = 1`, hence `U_{10} = e^{i phi} U_8` or `e^{i phi} U_8^T`. Thus NO independent `10`th node `U_{10}` exists on `16D` for `E_6 x A_3` (`shape, not a result`). Because no independent `U_{10}` exists, no `D_{E6xA3}(k)` matrix exists on `16D` to compare against `CRY-332/336`.
   - **`D_5` (`U_1..U_5`) and `D_5` + `{7, 8}` (`{U_1..U_5, U_7, U_8}`):**
     - `Comm(D_5_U) == Comm(D_5_hatT)`: `eq_rank = 248`, `dim_Q = 8`, `center_dim_Q = 2`, `skew_dim = 6`, `sym_dim = 2`, holding `{S_7, S_8, S_9, hatT_7, hatT_8, hatT_9, P_F}` (`H_Q x H_Q` on `P_F = +-1`).
     - `Comm(D_5, U_7, U_8) == Comm(D_5, U_7, U_8, U_9)`: `eq_rank = 254`, `dim_Q = 2`, `center_dim_Q = 2`, `skew_dim = 0`, `sym_dim = 2`, split commutative algebra `Q x Q` spanned by `{I_{16}, P_F}`. Because `U_9` commutes with `P_F`, EVERY matrix in `Comm_{M_{16}(C)}(D_5, U_7, U_8)` commutes with `U_9`, strictly obstructing `D_5 x A_4` (`{7, 8, 9, 10}`) on `16D`.

2. **Part 2: Place 6 (`"names: ..."`) diagnostic audit:**
   - `registry/results/crystal.jsonl` has `314` records total; Place 6 (`rung` starting with `"names: "`) has **`108`** records across 7 rungs (`names: quantum`: 29, `names: Einstein in time`: 17, `names: matter`: 16, `names: the horizon`: 16, `names: cosmology`: 15, `names: gravity at rest`: 9, `names: the floor`: 6), ALL `108` currently `status == "open"`. (`CRY-056..165` contains `106` records: `89` in `"names: ..."`, `16` proven/computed in `E4`/`E6`/`E7-E8`/`E9`/`frames`, `1` open `CRY-129` in `frames day after day`; `19` `"names: ..."` records lie in `CRY-166..188`.)
   - Classification of all `108` Place 6 records:
     - **Group A (ready for a small clean-crystal Lean bridge now): `1` record** (`CRY-080` recurrence and Loschmidt's paradox).
     - **Group B (concrete new clean-crystal structure exists in `CRY-263..338`, exact remaining gap named): `16` records** (`CRY-064`, `CRY-068`, `CRY-088`, `CRY-096`, `CRY-108`, `CRY-109`, `CRY-130`, `CRY-142`, `CRY-150`, `CRY-154`, `CRY-155`, `CRY-157`, `CRY-162`, `CRY-163`, `CRY-168`, `CRY-171`).
     - **Group C (not yet touched by clean crystal): `91` records** (of which `44` are not reached on either map outside Group B, `2` are withdrawn wave-five pure-math items `CRY-066`, `CRY-097`, `3` are custom multi-support items `CRY-075`, `CRY-078`, `CRY-188`, and `42` are waiting on horizon writing, rule at rest, two tables a place, order of spin with net, flow, walk, links/scattering, or quantum readings).

3. **Part 3: `CRY-080` Lean verification check:**
   - Directly verified in `Physics/Stack/Turn.lean` (`turn`, `Mt`, `order_thirty` line 247, `Mt_pow` line 238, `iter_eq` line 228, `turn_isRoot` line 217, `step9`, `thirty_is_shift` line 479, `thirty_on_root` line 487, `thirty_m` line 493, `never_back` line 506, `shift_counts` line 521) and `Physics/Tick/TurnIsArms.lean` (`Eh`, `Eh_part` line 98, `Eh_order` line 253, `two_thirties` line 262).

## Failed predictions and slips

- **Failed predictions:** None of P1, P2, P3, P4 failed. Note on P2c/Task 1(c): because `Comm_{M_{16}(C)}(E_6, U_8)` has dimension `2` (`C * I + C * hatT_8`) and allows no independent `U_{10}`, the conditional dispersion computation `D_{E6xA3}(k)` did not occur because `E_6 x A_3` does not exist on the `16D` Weil floor.
- **Coding slips caught and fixed before final run:**
  1. In initial `rational_nullspace`, the reduction loop stopped at the first non-pivot column (`while cur: ... else: break`), leaving nonzero entries in later pivot columns and failing the built-in self-check `assert mat_q_mul(B, Mq) == mat_q_mul(Mq, B)`. Fixed by iterating over all existing `pivots` (maintaining full RREF invariant where every pivot row is `0` on all other pivot columns); after the fix, all commutant basis assertions and multiplication table checks pass identically.
- **Limits:**
  - Exact rational `Fraction` arithmetic over `M_{16}(Q)` (`256` dimensions) and exact quaternion/unitary analysis over `C` inside `Comm_{M_{16}(C)}(E_6, U_8)`.
  - Place 6 readiness classification audits all `108` `"names: ..."` records conservatively without modifying `registry/results/crystal.jsonl`.

