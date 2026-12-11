# B9 AnIsotropicMassCoupling — Lab Notes

## Searched first
1. `.venv/bin/python scripts/registry.py find isotropic commutant cube` -> `CRY-673` (Clifford ticks on E12/E13, 16-state `V*`), `CRY-1159` (`The anisotropy of the lag`, Batch 14 B6).
2. `.venv/bin/python scripts/seen.py electron anisotropy mass shell` -> `run 1766` (closed-form `Delta_4` anisotropy `1.3e-3 nu^2` on `cos omega = cos m prod cos(k_a/2)`), `run 1847` (tick-by-tick bands), Batch 15 `TheOrderOfTheThirds` (`O(|q|^2)` anisotropy across 6 hop orders on the lagged 30-tick walk).

## Question
1. What is the exact commutant of the cube group `O_h` (and subgroups `O`, `A_4`, `S_3`) acting on the 16 wires of `U_0(q) = diag(V_L(q), V_R(q))`?
2. Which unitary mass couplings `M` in that commutant (compared against `M_0(m) = cos(m) I_16 - i sin(m) X_16`) give:
   - (i) a mass shell across the 23 `W`-rings (and Reading A vs Reading B ring gain profiles),
   - (ii) `O(|q|^2)` isotropy across all 13 cube directions (axes, face diagonals, body diagonals) both per tick and on the 30-tick day,
   - (iii) parity (`q -> -q`) and order reversal (`(0,1,2) <-> (2,1,0)`),
   - (iv) fixed hop order vs Strang-symmetrized tick step vs order-averaged day?
3. How large is the resulting electron-mass anisotropy at the physical `m_e` scale (`sims/run1877/pdg_raw.json`)?

## Predictions (written BEFORE running)
- **P1 (Commutant structure):** Finding the exact unitary intertwiners `R_g` on 8/16 wires mapping `V(q) -> V(g q)` (or symmetrized `V_sym(q) -> V_sym(g q)`), `O_h` acts as a sum of irreducible representations on `C^{16}`, so its commutant is a small matrix algebra (`dim >= 4`) containing `I_16`, chiral grading `Z_c = diag(I_8, -I_8)`, `U_0(0)`, and intertwiner `X_16` (swapping `L <-> R`). Notice also whether fixed-order `V_L(q)` is covariant under `O_h` at all (for fixed `(0,1,2)`, axes permuting needs the 6 orders permuted or Strang symmetrization, whereas `U_0(0)` has a large symmetry group).
- **P2 (Single tick vs 30-tick day & `O(|q|^2)` isotropy):** On a single tick `M_0(m) U_0(q)` with `M_0 = cos(m) I - i sin(m) X_16` (`X_16 = swapW(T_1)`), `V_L` and `V_R` match cleanly via `T_1`? Actually let's check both `U_0(q)` (`O(|q|^2)` spread on 1 tick) and the 30-tick alternating ring (`g_t`): we predict fixed hop order `(0,1,2)` on a single tick already either matches `T_1` or shows anisotropy, while on the 30-tick alternating ring `g_t in {+1,-1,0}`, ANY non-commuting order produces `O(|q|^2)` anisotropy (~`0.433` on ring 2 as seen in Batch 15) UNLESS the single tick itself is Strang-symmetrized OR `M` projects/couples only isotropic sectors! Wait: if `M` uses a generic element of the `O_h` commutant (no special tuning of chiral block ratios), does it still fail isotropy on the 30-tick ring, or is there a commutant unitary `M` (e.g. `exp(-i m X)` with `X` intertwining `L <-> R` or `A <-> B`) that cancels the `O(|q|^2)` multi-tick anisotropy? We will check the entire commutant algebra directly!
- **P3 (Parity & reversal):** Parity `q -> -q` and `(0,1,2) <-> (2,1,0)` hold at `O(|q|^2)` for `O_h`-commuting `M` on the 30-tick day (residual `< 1e-10`).
- **P4 (Electron anisotropy scale):** Using `m_e = 0.51099895 MeV` from cached `sims/run1877/pdg_raw.json`, in Planck-tick units `nu_e = m_e / M_Pl ~ 4.19e-23`, any `O(nu^2)` correction (`~ nu_e^2`) is `~ 10^{-45}`, far below `10^{-17}`, whereas an `O(1)` fractional anisotropy in `d(omega^2)/dq^2` (as in Batch 15 `frac_aniso ~ 1.85` at `O(|q|^2)`) would violate Lorentz/isotropy bounds immediately unless fixed at the tick/coupling level!
