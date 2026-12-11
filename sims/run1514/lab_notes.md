# Run 1514 Lab Notes: Tits-Walk Interference and 16D Weil-Clifford CHSH Test (28 Nov)

## Searched first (from coordinator)
1. "triality Weil billiard fundamental chamber Lehmer fourth copy": 0 records.
2. "Weinberg Bell CHSH interference anomaly neutral current": 0 records. (Prior crystal records: CRY-271: no wave interference, no Born probability, no Bell on the un-lifted atlas; CRY-282, CRY-286, run 1510: lifted shifts form `2^{1+8}_+` on `L=1` with 16D Weil matrices `U_j = (+-I + hat{T}_j)/sqrt(2)` in `SO(16)`.)

## What is put in
- Clean crystal only: `tower/e8.py`, `tower/stack.py`, `tower/sixteen.py`, `sims/run1502/run.py` / `sims/run1506/run.py` (universal Tits lift `apply_n` on `C8`, `C9`, `C10`), and `sims/run1510/run.py` (real `q`-Lagrangian Basis B of `2^{1+8}_+` and exact `16 x 16` Weil matrices `U_1..U_8` in `SO(16)`).
- No free angles, no fitted parameters, no experimental numbers.
- Part 1: Equal-weight signed walk operator `sum_{i=1}^N n_i` in the Tits group `tilde_W` for `E8` (`N = 8`, starting from `alpha_1` and from `a_e = sixteen.ELECTRON`), `E9` (`N = 9`, starting from `of_pair(alpha_1, 0)` and `of_pair(a_e, 0)`), and `E10` (`N = 10`, starting from `p(0) = alpha_10` and `(a_e, 1, 0)`), across word lengths `k = 1..4` (extended to `k = 1..10` on `E8`, `k = 1..6` on `E9` and `E10`, plus `k = 1..60` exact-zero check on `E8` and all-240-roots `k = 1..6` check on `E8`, plus distinct Weyl elements of Coxeter length `k`).
- Part 2: Exact `16 x 16` symmetric dichotomic observables (`q = 0`, `A^2 = I`, `A^T = A`) in Basis B of `2^{1+8}_+`, together with `U_1..U_8` from run 1510. Tested on: (a) commuting subalgebra search in `(D_5, A_3)` and `(D_4, A_4)`, (b) pure `2^{1+8}_+` CHSH operator `S_pure = A B + A B' + A' B - A' B'`, and (c) Weil-rotated CHSH operator `S_Weil = A (U_j B) + A (U_j^T B) + A' (U_j B) - A' (U_j^T B)` where `pair_8(B, alpha_j) = 1 mod 2`.
- Physics comparisons (wave interference, Bell state, Born expectation `<psi | S | psi>`, CHSH bound) are explicitly marked **shape, not a result**.

## Predictions (written before running `run.py`)
1. **Tits-walk interference (`k = 1..4`):**
   - At `k = 1`, every reached target root has a single path (`0` partial-destructive and `0` exact-zero targets).
   - At `k = 2`, the starting root `r_0` receives `N` paths with signs `(-1)^{pair(r_0, alpha_i)}`: for `E8` from `alpha_1`, `7 (+1)` and `1 (-1)` (net `+6`); for `E10` from `p(0)`, `9 (+1)` and `1 (-1)` (net `+8`). Every non-starting target `r_1 != r_0` at `k = 2` is constructive (`0` opposite-sign collisions).
   - At `k = 3` and `k = 4`, opposite-sign collisions occur on non-starting roots (`r_1 != r_0`), producing both partial-destructive targets and exact-zero destructive targets (roots with positive un-lifted path count whose signed Tits sum is identically `0`). Restricting to reduced Weyl elements of length `k`, distinct Weyl elements `w_1 != w_2` with `w_1(r_0) = w_2(r_0) = r_1` also exhibit opposite Tits signs by `k <= 4`.
2. **Subalgebra split `(D_5, A_3)` vs `(D_4, A_4)` for pure `2^{1+8}_+` CHSH:**
   - Inside `A_3 = blind(5) = <nodes 7, 8, -THETA>`, there is only `1` nonzero symmetric (`q = 0`) coset (`alpha_7 + THETA`), so NO anticommuting pair `(B, B')` of symmetric `+I`-square observables exists inside `A_3` alone (whereas anticommuting skew-symmetric `q = 1` pairs like `(alpha_7, alpha_8)` do exist in `A_3`).
   - Inside `(D_4, A_4)` (`<nodes 1..4>` vs `<nodes 6, 7, 8, -THETA>`), BOTH subalgebras contain anticommuting symmetric (`q = 0`) pairs, all of `D_4` commutes with all of `A_4`, and every such quadruple `(A, A'; B, B')` gives `S_pure^2 = 4 I - 4 A A' B B'` with exact eigenvalues `+2*sqrt(2)` (`x4`), `0` (`x8`), and `-2*sqrt(2)` (`x4`).
3. **Clifford/stabilizer limit on `S_pure` vs single-`U_k` saturation on `S_Weil`:**
   - On `S_pure` (four pure elements of `2^{1+8}_+`), every computational basis state `|t>` and every Clifford-evolved state `U_k |t>` (and any `U`-word `W |t>`) satisfies `|<psi | S_pure | psi>| <= 2` (since `U_k` normalizes `2^{1+8}_+` and `+2*sqrt(2)` eigenstates are non-stabilizer states).
   - On `S_Weil` (using `tilde_B = U_j B` and `tilde_B' = U_j^T B` with `pair_8(B, alpha_j) = 1 mod 2`), `S_Weil` has exact eigenvalues `+2*sqrt(2)` (`x4`), `0` (`x8`), `-2*sqrt(2)` (`x4`); every computational basis state `|t>` gives `|<t | S_Weil | t>| <= 2`; and applying a single Weil mirror `U_k` to a computational basis state `|t>` hits exact `2 * sqrt(2)` for suitable `(A, A'; B, j)`.

## Results (computed, run 1514, 6.18s)
### Part 1: Signed Tits-walk interference (`all_words` and `reduced_weyl_elements`)
- **All length-`k` words (`sum_{i=1}^N n_i`)**:
  - `E8` from `alpha_1` (`k = 1..10`): reached targets `3, 6, 11, 19, 31, 49, 70, 91, 112, 131`; constructive `3, 5, 8, 13, 20, 30, 39, 42, 42, 40`; partial-destructive `0, 1, 3, 6, 11, 19, 31, 49, 70, 91` (`partial(k) = reached(k-2)` identically!); exact-zero `0` at every `k`; L1 cancellation ratio `|signed| / unsigned` drops from `1` (`k=1`) to `863/1024` (`0.8428`, `k=4`) to `193260261/536870912` (`0.3600`, `k=10`).
  - `E8` from `a_e = (1,1,2,3,2,1,0,0)` (`k = 1..10`): reached `4, 10, 21, 34, 49, 64, 78, 89, 100, 110`; partial-destructive `0, 1, 4, 10, 21, 34, 49, 64, 78, 89`; exact-zero `0` at every `k`; L1 ratio drops from `1` (`k=1`) to `291/512` (`0.5684`, `k=4`) to `20814807/268435456` (`0.0775`, `92.25%` cancellation at `k=10`).
  - `E9` from `(alpha_1, 0)` (`k = 1..6`): reached `3, 6, 11, 19, 31, 49`; partial `0, 1, 3, 6, 11, 19`; exact-zero `0`; L1 ratio `388603/531441` (`0.7312`, `k=6`).
  - `E9` from `(a_e, 0)` (`k = 1..6`): reached `4, 10, 22, 38, 59, 82`; partial `0, 1, 4, 10, 22, 38`; exact-zero `0`; L1 ratio `185647/531441` (`0.3493`, `k=6`).
  - `E10` from `p(0)` (`k = 1..6`): reached `3, 6, 10, 15, 21, 28`; partial `0, 1, 3, 6, 10, 15`; exact-zero `0`; L1 ratio `193699/250000` (`0.7748`, `k=6`).
  - `E10` from `(a_e, 1, 0)` (`k = 1..6`): reached `6, 19, 46, 93, 163, 261`; partial `0, 1, 6, 19, 46, 93`; exact-zero `0`; L1 ratio `68299/250000` (`0.2732`, `k=6`).
  - Exhaustive check: `0` out of all `240` E8 roots have `exact_zero > 0` for `k = 1..6`, and `0` exact-zero targets occur for `k = 1..60` from `alpha_1` or `a_e` in `E8`.
- **Distinct Weyl elements `w in W` of Coxeter length `k`**:
  - `E8` from `alpha_1` (`k = 1..8`): `0` opposite-sign collisions for `k = 1..7`; first opposite-sign collisions appear at **`k = 8`** (`4` partial-destructive targets out of `91` reached, e.g. `alpha_2 + alpha_4` with `1` `+1` element vs `49` `-1` elements), `0` exact zeros.
  - `E8` from `a_e` (`k = 1..8`): opposite-sign collisions appear immediately at **`k = 3`** (`1` partial out of `21`, on `a_e` itself: `18` `+1` vs `1` `-1`) and grow to `2` (`k=4`), `7` (`k=5`), `14` (`k=6`), `25` (`k=7`), `35` (`k=8`), `0` exact zeros.
  - `E10` from `p(0)` (`k = 1..5`): `0` opposite-sign collisions for `k = 1..5`.

### Part 2: 16D Weil-Clifford CHSH test (Basis B of `2^{1+8}_+` + `U_1..U_8`)
- **Subalgebras:**
  - `(D_5, A_3)`: mutually commute (`True`), `D_5` has `11` nonzero `q=0` cosets (`40` anticommuting pairs), while `A_3 = blind(5)` has only `1` nonzero `q=0` coset (`alpha_7 + THETA`) and `0` anticommuting `q=0` pairs (`12` anticommuting `q=1` skew-symmetric pairs, giving skew-symmetric `S` with charpoly `(x^2+8)^4 x^8`).
  - `(D_4, A_4)`: mutually commute (`True`), `D_4` and `A_4 = blind(4)` each have `5` nonzero `q=0` cosets and `10` anticommuting `q=0` pairs (all `C(5,2)=10` pairs in each anticommute).
- **Test 2A (Pure `2^{1+8}_+` `S_pure` on all `100` `(D_4, A_4)` quadruples):**
  - Every quadruple satisfies `S_pure^2 = 4 I - 4 A A' B B'` with exact integer charpoly `x^8 (x^2 - 8)^4`, i.e., exact eigenvalues `+2*sqrt(2)` (`x4`), `0` (`x8`), `-2*sqrt(2)` (`x4`).
  - Exact `+2*sqrt(2)` eigenspace verified over `Q(sqrt(2))` (`dim_Q = 8`, i.e. `dim_{Q(sqrt(2))} = 4`).
  - Across all `100` `(D_4, A_4)` quadruples, every computational basis state `|t>` and every single-mirror state `U_k |t>` gives `|<S_pure>| <= 1` (never exceeding `2`).
- **Test 2B (Weil-rotated `S_Weil` using `tilde_B = U_j B`, `tilde_B' = U_j^T B`):**
  - On `D_4 vs A_4` (`60` configs) and `A_4 vs D_4` (`80` configs), `sqrt(2)*S_Weil` has exact charpoly `x^8 (x^2 - 16)^4` (eigenvalues `+-2*sqrt(2)` (`x4` each), `0` (`x8`)); computational basis states `|t>` give `|<t | S_Weil | t>| <= sqrt(2) ~ 1.4142`. From `L_q`, single-`U` and double-`U` states stay at `<= sqrt(2)`, and `F_2^8` Lagrangian BFS finds minimum depth `5` (`U_5 U_6 U_4 U_3 U_1 |t>` for `t = 4, 5, 6, 7`, where `comp_S = 0` and `depth5_S = +2*sqrt(2)`).
  - On general `2^{1+8}_+` (`39` configs tested), **one single Weil mirror `U_6`** hits exact `+2 * sqrt(2) = 2.828427...`: specifically `cA = P_F = alpha_2 + alpha_5`, `cAp = alpha_1 + alpha_6`, `cB = alpha_3 + alpha_5`, `j = 1` (`U_1 B`, `U_1^T B`), starting from `|12>` (`comp_S = sqrt(2) ~ 1.4142`) and applying `U_6 |12> = (|12> - |6>) / sqrt(2)` gives `2 * sqrt(2)` identically!

## Failed predictions, slips, and limits
- **Failed prediction 1 (exact-zero destructive targets in Part 1):** Prediction 1 predicted exact-zero destructive targets (`cp == cm > 0`) at `k = 3, 4` in the equal-weight Tits walk `sum_{i=1}^N n_i`. In fact, `exact_zero_destructive == 0` across all six tested walks (`E8` `k=1..60`, `E9` `k=1..6`, `E10` `k=1..6`, and all `240` E8 roots for `k=1..6`), even while partial destructive cancellation is huge (`92.25%` L1 cancellation at `k = 10` from `a_e` in `E8`). Reason (`by hand`): at `k = 2` on a non-simple root, `s` stabilizing simple nodes (`pair = 0`) yield `s^2` `+1` paths against `N - s` `-1` paths (`s^2 + s - N != 0` for `N = 8, 9, 10`), and the positive stabilizer drift prevents exact `cp = cm` ties.
- **Failed prediction 2 (distinct reduced Weyl elements from simple roots at `k <= 4`):** Prediction 1 predicted opposite Tits signs among distinct reduced Weyl elements of length `k <= 4` in general. That held for the interior root `a_e` (`k = 3` onward), but failed for the simple roots `alpha_1` in `E8` (first opposite signs at `k = 8`, `0` for `k = 1..7`) and `p(0)` in `E10` (`0` for `k = 1..5`).
- **Nuance on Prediction 3 (`D_4 vs A_4` single-`U` saturation):** General `2^{1+8}_+` DID hit `2 * sqrt(2)` with one single Weil mirror (`U_6 |12>`), as predicted; however, restricting strictly to `(D_4, A_4)` required `5` Weil mirrors from `L_q` (because `L_q` is polarized around `(P_F, UP[1])`, which mixes `D_4` and `A_4`, and no two nonzero `q=0` cosets in `D_4` or in `A_4` commute).
- **Coding slip fixed before final run:** On the first draft of `run.py`, the `32 x 32` rational nullspace matrix `M_32` for `S_pure (a + b*sqrt(2)) = 2*sqrt(2)(a + b*sqrt(2))` had the off-diagonal blocks `S_pure` transposed relative to `(-4I, -2I)`, triggering an immediate assertion failure on line 677; corrected to `S_pure*a = 4*b, S_pure*b = 2*a` and re-verified.
- **Limits:** Exact pure Python integers and `Fraction` arithmetic only (`k <= 60` on `E8`, `k <= 6` on `E9, E10` for all words; `k <= 8` on `E8`, `k <= 5` on `E10` for distinct Weyl elements). No Lean proof; no comparison with experimental measurements. As a physical Bell test, **shape, not a result**: the Born rule `<psi | S | psi>`, spatial separation of Alice/Bob subsystems (here `D_4` and `A_4` or general `2^{1+8}_+` pairs are commuting internal subalgebras in `R^{16}`, not separated labs), and measurement outcomes are NOT derived from the crystal.
