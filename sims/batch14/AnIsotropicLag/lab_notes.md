# Run B6: AnIsotropicLag

## Search Before Compute
Ran both required searches prior to writing or running `run.py`:
1. `.venv/bin/python scripts/registry.py find "lag" "isotropic"` & `scripts/seen.py "lag" "isotropic"`:
   - Found `CRY-1086`, `CRY-1104` (run 1859: `S_8`-conjugated right hand = `T_1 U_L(-k) T_1^T = Pi U_L(k)^-1 Pi^T`; exact mass shells at order `c^2/m`; `O(m^0 |q|^2)` anisotropy remains), `CRY-1133` (`FourthOrderDispersion`).
2. `.venv/bin/python scripts/registry.py find "X16" "walk"` & `scripts/seen.py "X16" "walk"`:
   - Found `CRY-088` (`DiracOnThePair`, `X_16` mass swap, `M(m)`), `CRY-1122` (`Batch13/TheHandLag`: `S8 (Rev D S8) S8 = S8 Rev D`, `lagged_parity_X16`), `CRY-1130` (`Batch13/TheLagBetweenTheHands`: at `m = 0.05` quadratic coefficient still differs between `[1,0,0]` and `[1,1,1]` by `7.5e-4..9.1e-3`, driven by `F_2 F_1 F_0`).

## Pre-Registered Predictions
Searching `U_R'(g; q) = O U_L(sgn_k * g_R * q)^{inv_R} O^{-1}` over:
- 8-wire hop symmetries `O` (`I, S_8, Rev, Pi, T_1, S_8 Rev, T_1 S_8, Rev T_1, S_8 T_1, ...`, plus block-conjugations of `U_L` and `U_R`),
- signs `(inv_R in {+1, -1}, sgn_k in {+1, -1})`,
- odd ring shifts `delta in {1, 3, 5}` (lagged gain sequences `g_R[t] = g_L[(t + delta) % L]` or reversed shifts),
- conjugates `Q M(m) Q^{-1}` of the mass matrix `M(m) = cos m I - i sin m X_16`:
1. **P1 (Mass shell + `X_16` parity):** Among un-shifted `(inv_R, sgn_k)` pairs with `O in <S_8, Rev, Pi, T_1>`, ONLY `(inv_R = +1, sgn_k = -1, O = T_1)` (i.e. `U_R'(q) = T_1 U_L(-q) T_1^T`) and its exact equivalence `(inv_R = -1, sgn_k = +1, O = Pi)` (since `U_L(q)^{-1} = Pi^T T_1 U_L(-q) T_1^T Pi`) both close the `|A-B|/30` linear branches into a rest-frequency mass shell on ALL `23` rings AND obey `X_16 W(k) X_16 = W(-k)`. Odd shifts `delta in {1, 3, 5}` preserve first-order sums `(A, B)` (Wait: shifting by an odd `delta` SWAPS odd-tick `A` and even-tick `B`!! So `A_L + A_R` becomes `A + B`, NOT `A - A = 0` on `A != B` rings!! Actually for odd `delta`, `A_R = B_L` and `B_R = A_L`, wait: on `U_R'(k) = T_1 U_L(-k) T_1^T`, first-order generator has `-g_R`! So `A_L * q - B_R * q = (A_L - A_L) q`?! Check exact sign of `A_L` vs `B_L`!).
2. **P2 (Exact SymPy `O(|q|^2)` isotropy at finite `m`):** With the ordered hop `F_2 F_1 F_0`, the `O(|q|^2)` dispersion along `[1,0,0]` vs `[1,1,0]` vs `[1,1,1]` fails exact `O(|q|^2)` isotropy at finite `m != 0` across ALL `(O, odd shift, Q M(m) Q^{-1})` unless `q_x q_y` cross terms vanish (`S_4`/Strang symmetrization) OR `O` cancels the `[F_a, F_b]` commutator in the 2-tick/day product; specifically we expect `X_16 W(k) X_16 = W(-k)` to hold ONLY when `Q M(m) Q^{-1}` commutes/conjugates nicely with `X_16`, and **exact `O(|q|^2)` isotropy at finite `m`** to **FAIL** for `F_2 F_1 F_0` across all constant `(O, delta in {1,3,5}, Q)` (we will verify exact `sympy` coefficients along `[1,0,0]`, `[1,1,0]`, `[1,1,1]`, `[1,-1,0]`).

## Put-ins
- Link ordering `F_2 F_1 F_0`, coin `S_8`, `Rev`, `T_1`, `X_16`, `M(m)`.
