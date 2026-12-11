# E2 MassAlongTheSeats: E8 skew bracket + E12 same-copy diagonal mass roots

Exploration; exact `248 × 248` E8 bracket matrices & E12 root arithmetic (`sympy`, `numpy`, `scipy`); not Lean.

## Searched first
- `.venv/bin/python scripts/registry.py find MassAlongTheSeats same-copy mass roots day reading circulant 2/9` and `seen.py`: 60 records (`CRY-654`, `CRY-657`, `CRY-647`, `CRY-969`).
- `.venv/bin/python scripts/registry.py find sigma_1 sigma_2 singular values skew diagonal Koide phase` and `seen.py`: 22 records (`CRY-403`, `CRY-647`, `CRY-724`).
- Free check: `ls sims/batch8/MassAlongTheSeats notes/batch8/MassAlongTheSeats.md` — both free.

## Put-ins (count: 3)
1. Batch 7's `248 × 248` E8 adjoint bracket (`sims/batch7/lib_hinge.py`, `sims/batch7/MassFromTheBracket/run.py`) evaluated on the `12` neutral Higgs roots (`6` conjugate pairs), giving the `4 × 4` copy matrix `A` (skew-symmetric `A_eq = D_copy A` in the `D_5 × A_3`-equivariant basis, raw `A` with sign flip on copy 4).
2. Run 1818's `24` same-copy mass operators per copy (`-e^c[a] + s n_k - (e_L[a] - s n_i) = -(e_L[a] + e^c[a]) + s (n_i + n_k)` with `i != k`, `s = ±1`) and their day readings `⟨b, λ_a⟩ = (-4, -2, 0, +2)` for copies `a = 1..4`.
3. Choice of diagonal Higgs/link vacuum amplitudes `D = diag(d_1, d_2, d_3, d_4)` and `3 × 3` / `4 × 4` coupling weights (none fixed dynamically; Koide's `2/9` used strictly as an un-fitted target).

## Tested
1. Verify all `24` same-copy mass operators per copy (`a = 1..4`) in `E12` (`24` real norm-2 roots at `(-s n_i, +s n_k)` with `i != k`, `s = ±1`), check `⟨b, λ_a⟩ = (-4, -2, 0, 2)`, verify the complex Schur `M_eff` at `w_6 = [-c, -ib, -c, +c, -ib, +ib]`, and compute the exact `c^{15}` action on `τ_1..τ_4` and `λ_1..λ_4`.
2. **(a) `4 × 4` copy matrix `M = D + A`**:
   - Compute singular values of `M` when `D = d I_4` (both real skew `A` and complex E8 Higgs background `A`).
   - Compute singular values when `D = diag(f(-4), f(-2), f(0), f(2))` (linear `f(r) = d_0 + d_1 r`, quadratic `d_0 + d_2 r^2`, exponential `e^{α r}`, general).
3. **(b) `3 × 3` circulant `M_3 = 1 + (u P + \bar{u} P^{-1}) / √2`**:
   - Classify all `6`-pair E8 Higgs backgrounds making the `3 × 3` block (`copies 1, 2, 3`, 4th removed) or its Schur complement (`M_3 - M_{34} d_4^{-1} M_{43}`, 4th copy heavy) a circulant, extract `u` and its phase `arg(u)` (`δ`), and compare natural values (`0`, `±π/2`, `±π/3`, rational combinations) against `2/9 = 0.22222...`.
4. **(c) Three generations & day readings `(1, 0, -1)` / `c^{15}`**:
   - Check whether a diagonal `f(r)` built linearly/even/odd from `(-4, -2, 0)` (or `(1, 0, -1)`) on copies `1..3` gives `3` distinct singular values, and compare the seat-level `c^{15}` (`τ_1 ↔ -τ_3`) against `lib_hinge` `λ_a` (`λ_1, λ_3` fixed in E8, `λ_2 ↔ -λ_4`).

## Predictions (written BEFORE running)
- **P1 (0.95)**: For `D = d I_4` with **real** skew `A` (`A^T = -A`), `M^T M = d^2 I_4 - A^2` has eigenvalues `d^2 + σ_1^2` (×2) and `d^2 + σ_2^2` (×2), so singular values stay **doubly degenerate `(√(d^2+σ_1^2), √(d^2+σ_1^2), √(d^2+σ_2^2), √(d^2+σ_2^2))`**. With **complex** `A = R + i I` (non-commuting `R, I`, or even `[R, I] = 0` via `2 i d I`), `M = d I_4 + A` is NOT `d I +` skew-Hermitian, so the `4` singular values **split** into distinct values when `Im(A) != 0` and `d != 0`!
- **P2 (0.95)**: When `D = diag(f(-4), f(-2), f(0), f(2))` breaks equality along copies (`f(-4) != f(0)` etc.), all `4` singular values generally split (`σ_1 < σ_2 < σ_3 < σ_4`). Under a purely linear odd shift symmetric about zero, copy 3 (`day = 0`, wait: on copies `1..3` day readings are `(-4, -2, 0)` which are NOT centered at `0` — copy 3 is `0`!Wait: `(e_1..e_3)` have seat day readings `(1, 0, -1)`, while `-(e_L+e^c)` have `(-4, -2, 0, +2)`!), check both!
- **P3 (0.90)**: On the `3 × 3` block (4th copy removed): E8's `3 × 3` bracket matrix `A_3` is strictly **skew-symmetric (`A_3^T = -A_3`)**. Thus `A_3` is a circulant iff the three pairs `{1,2}, {2,3}, {3,1}` carry equal coefficient `z` (`A_3 = ± z (P - P^{-1})`). Making `M_3 = 1 + (u P + \bar{u} P^{-1})/√2` **Hermitian** forces `z = i b` (`b ∈ ℝ`), i.e., **phase `arg(u) = ± π/2` ONLY** (never `2/9`)! When the 4th copy is **heavy** and integrated out (`M_eff = M_3 - M_{34} d_4^{-1} M_{43}`) with uniform `1..3 ↔ 4` coupling `c`, the Schur term adds `+(c^2/d_4)(I_3 + P + P^{-1})`, making `u = √2 (s + i b) / (d + s)`, so ANY phase `atan2(b, s)` becomes reachable if `b/s` is dialed freely, **but `2/9` is NOT singled out by E8/E12 structure**.
- **P4 (0.85)**: Because `(-4, -2, 0)` on copies `1..3` breaks `1 ↔ 3` (`-4 != 0`), linear functions of `⟨b, λ_a⟩` CAN split copies `1` and `3`, whereas any interaction symmetric under `c^{15}` (`1 ↔ 3` on seats `(1, 0, -1)`) combined with equal real off-diagonal couplings can leave `m_1` and `m_3` tied unless `c^{15}` is broken or a complex/chirality phase enters.

## Outcome (verified)
- **Same-copy E12 mass operators verified (`24` per copy):** `λ_a = -(e_L[a] + e^c[a])` has norm `4`, day readings `-4, -2, 0, +2` for copies `1..4`, and `λ_a + s(n_i + n_k)` (`i != k`, `s = ±1`) yields exact `24` real norm-2 roots per copy (`e_L[a] - s n_i → -e^c[a] + s n_k`).
- **P1 confirmed (`4 × 4` `M = D + A`):** For `D = d I_4` with real skew `A_r`, singular values remain pairwise degenerate (`[1.0962, 1.0962, 1.281237, 1.281237]` at `d=1.0`). With complex E8 Higgs `A_c` or single uniform phase `e^{0.4 i} A_r`, all 4 split (`[0.47656, 1.102654, 1.206135, 1.856398]`, `[0.92299, 1.008829, 1.245552, 1.505124]`).
- **P2 confirmed:** Any non-constant `D = diag(f(-4), f(-2), f(0), f(2))` (`0.25 r`, `1 + 0.2 r`, centered `0.3(r+1)`, quadratic `0.2(r+1)^2`, `exp(0.4 r)`) splits all 4 singular values even for real `A_r`.
- **P3 confirmed (`3 × 3` circulant & `2/9`):** In the equivariant copy basis, `3` Higgs pairs (`1, 4, 5`) act purely within `{1,2,3}` and `3` pairs (`0, 2, 3`) couple `{1,2,3}` purely to copy `4`. With copy 4 removed, Hermitian `M_3 = I_3 + (u P + \bar{u} P^{-1})/√2` forces `u` pure imaginary (`arg(u) = ±π/2`, eigenvalues `[0.133975, 1.0, 1.866025]` at `b=0.5`, never `2/9`). With heavy copy 4 (`v_4 = c(1,1,1)` from pairs `0,2,3`), Schur complement gives arbitrary `arg(u) = atan2(b, c^2/d_4)` (unit-weight `b=c=1, d_4=1..5` gives `0.785..1.373 rad`); `2/9` requires tuning `d_4 b / c^2 = tan(2/9) ≈ 0.22596`, NOT forced by structure.
- **P4 sharpened:** Even `c^{15}`-symmetric `D_3 = (1, 2, 1)` + skew `0.5(P - P^T)` splits all 3 singular values (`[1.09446, 1.263644, 2.169184]`), as does linear `(-4, -2, 0) * 0.25` (`[0.314026, 0.866025, 1.378908]`), while `(1, 0, -1) + 0.5i(P - P^T)` leaves `[0, 1.322876, 1.322876]` (`1+2`) and `(-1, -0.5, 0) + 0.5i(P - P^T)` leaves `[0.5, 0.5, 1.5]`. So 3 unequal generations CAN occur with `M = D + A`, conditional on the un-derived vacuum weights.
