import Mathlib
import Physics.Particles.FamilyHelix
import Physics.Masses.IslandFromTodaMasses

/-!
# The family step's shift splits `2/3 : 1/3`, its product is `2/9` (runs 1723, 1724, 1716, 1726)

**Records:** CRY-708
**Shows:**
- **Shown (exact integer arithmetic on root coordinates, as `FamilyHelix` and `IslandFromTodaMasses`, whose `C`, `pair`, `P`, `theta`, `Ntheta`, `c`, `rho` are reused; rational statements are cleared of denominators).** Notation: `ω₆ = Ntheta = θ + Pθ + P²θ` (as `FamilyHelix.Ntheta_is_omega6`, the fundamental weight in.
- `theta_P_pair`: `⟨θ,θ⟩ = 2`, `⟨θ,Pθ⟩ = 1`, `⟨θ,P²θ⟩ = 1`; `omega_sq`: `⟨ω₆,ω₆⟩ = 12`; `theta_omega`: `⟨θ,ω₆⟩ = 4`.
- The shares. The along part is `a = (⟨θ,ω₆⟩/⟨ω₆,ω₆⟩) ω₆ = ω₆/3`; the across part is `c = θ - a`. With the integer vector `3c = 3θ - ω₆` (`three_c_eq`: `= α₇ + 2α₈`): `⟨ω₆,3c⟩ = 0` (`along_across`), `⟨3c,3c⟩ = 6` (`across_sq`), so `⟨a,a⟩ = 12/9 = 4/3`, `⟨c,c⟩ = 6/9 = 2/3`, `⟨a,c⟩ = 0`.
- The helix. `θ, Pθ, P²θ` have centroid `ω₆/3 = a`: the vectors `3P^kθ - ω₆` sum to `0` and each has `⟨·,·⟩ = 6`, i.e. each point is at squared distance `6/9 = 2/3` from the centroid (`ring_points`). `2/9` is NOT that distance.
- The day's three links, `ρ_k = c^k θ` (`IslandFromTodaMasses.rho`): `P ρ₁ = ρ₀`, `P ρ₀ = ρ₂₉`, `P ρ₂₉ = ρ₁` (`P_cycle_links`); their Gram matrix is `[[2,1,1],[1,2,1],[1,1,2]]` (`links_gram`); the differences are `ρ₁ - ρ₀ = -α₈`, `ρ₂₉ - ρ₁ = -α₇`, `ρ₀ - ρ₂₉ = α₇ + α₈` (`link_differences`): two of the three differences.
**Does not show:**
- That the share product `2/9` is a phase, an angle in radians, or anything but a number (run 1724 found no area, flux, curvature or holonomy equal to it); that the step is the observer's tick; that `t_a` (the barycentres) are the barycentres (they are taken as the stated vectors; the copies' sixteen members are not.
**Rests on:** LeptonPhaseTwoNinths
-/

namespace Physics.Masses.FamilyStepShares

open Matrix Physics.Particles.FamilyHelix Physics.Masses.IslandFromTodaMasses

/-- `3c = 3θ - ω₆`: three times the across part of θ. -/
def threeC : Fin 8 → ℤ := (3 : ℤ) • theta - Ntheta

/-! ### 1. The pairings of the step -/

theorem theta_P_pair :
    pair theta theta = 2 ∧ pair theta (P *ᵥ theta) = 1 ∧ pair theta (P *ᵥ (P *ᵥ theta)) = 1 := by
  decide +kernel

theorem omega_decomp : Ntheta = theta + P *ᵥ theta + P *ᵥ (P *ᵥ theta) := rfl

theorem omega_sq : pair Ntheta Ntheta = 12 := by decide +kernel

theorem theta_omega : pair theta Ntheta = 4 := by decide +kernel

/-! ### 2. The shares -/

theorem three_c_eq : threeC = ![0, 0, 0, 0, 0, 0, 1, 2] := by decide +kernel

theorem along_across : pair Ntheta threeC = 0 := by decide +kernel

theorem across_sq : pair threeC threeC = 6 := by decide +kernel

theorem share_identities :
    pair theta Ntheta ^ 2 = 16 ∧
    pair Ntheta Ntheta * pair theta theta - pair theta Ntheta ^ 2 = 8 := by
  rw [omega_sq, theta_omega, (theta_P_pair).1]; norm_num

theorem shares_rat :
    ((pair theta Ntheta : ℚ) ^ 2 / (pair Ntheta Ntheta : ℚ)) / (pair theta theta : ℚ) = 2 / 3 ∧
    ((pair theta theta : ℚ) - (pair theta Ntheta : ℚ) ^ 2 / (pair Ntheta Ntheta : ℚ))
      / (pair theta theta : ℚ) = 1 / 3 ∧
    (((pair theta Ntheta : ℚ) ^ 2 / (pair Ntheta Ntheta : ℚ)) / (pair theta theta : ℚ)) *
      (((pair theta theta : ℚ) - (pair theta Ntheta : ℚ) ^ 2 / (pair Ntheta Ntheta : ℚ))
        / (pair theta theta : ℚ)) = 2 / 9 := by
  rw [omega_sq, theta_omega, (theta_P_pair).1]; norm_num

/-- `⟨a,a⟩⟨c,c⟩ / ⟨θ,θ⟩² = 2/9` with `⟨a,a⟩ = ⟨ω₆,ω₆⟩/9`, `⟨c,c⟩ = ⟨3c,3c⟩/9`. -/
theorem product_two_ninths :
    ((pair Ntheta Ntheta : ℚ) / 9) * ((pair threeC threeC : ℚ) / 9)
      / ((pair theta theta : ℚ) ^ 2) = 2 / 9 := by
  rw [omega_sq, across_sq, (theta_P_pair).1]; norm_num

/-! ### 3. The helix -/

/-- The three points are at squared distance `6/9 = 2/3` from their centroid `ω₆/3`. -/
theorem ring_points :
    ((3 : ℤ) • theta - Ntheta) + ((3 : ℤ) • (P *ᵥ theta) - Ntheta)
        + ((3 : ℤ) • (P *ᵥ (P *ᵥ theta)) - Ntheta) = 0 ∧
    pair ((3 : ℤ) • theta - Ntheta) ((3 : ℤ) • theta - Ntheta) = 6 ∧
    pair ((3 : ℤ) • (P *ᵥ theta) - Ntheta) ((3 : ℤ) • (P *ᵥ theta) - Ntheta) = 6 ∧
    pair ((3 : ℤ) • (P *ᵥ (P *ᵥ theta)) - Ntheta) ((3 : ℤ) • (P *ᵥ (P *ᵥ theta)) - Ntheta) = 6 := by
  decide +kernel

/-- `u₀ = 0`, `u₁ = 3c`, `u₂ = 3c + 3Pc`: three times the across parts of the real orbit `0, θ, θ + Pθ`. -/
def u1 : Fin 8 → ℤ := threeC
def u2 : Fin 8 → ℤ := threeC + P *ᵥ threeC
def s : Fin 8 → ℤ := u1 + u2

/-- Across triangle of the real orbit: `3uᵢ - s` has squared norm `18` for each of `i = 0, 1, 2`; so each
across point is at `18/81 = 2/9` from the centroid. The across side squared is `6/9`. -/
theorem across_triangle :
    pair ((3 : ℤ) • (0 : Fin 8 → ℤ) - s) ((3 : ℤ) • (0 : Fin 8 → ℤ) - s) = 18 ∧
    pair ((3 : ℤ) • u1 - s) ((3 : ℤ) • u1 - s) = 18 ∧
    pair ((3 : ℤ) • u2 - s) ((3 : ℤ) • u2 - s) = 18 ∧
    pair u1 u1 = 6 ∧ pair u2 u2 = 6 ∧ pair (u2 - u1) (u2 - u1) = 6 := by
  decide +kernel

theorem across_radius_rat :
    (18 : ℚ) / 81 = 2 / 9 ∧ (6 : ℚ) / 9 / 3 = 2 / 9 ∧ (pair theta theta : ℚ) / 9 = 2 / 9 := by
  rw [(theta_P_pair).1]; norm_num

/-! ### 4. The day's three links -/

theorem links_def : rho 29 = ![2, 3, 4, 6, 5, 4, 2, 1] ∧ rho 0 = theta ∧ rho 1 = ![2, 3, 4, 6, 5, 4, 3, 1] := by
  decide +kernel

theorem P_cycle_links :
    P *ᵥ rho 1 = rho 0 ∧ P *ᵥ rho 0 = rho 29 ∧ P *ᵥ rho 29 = rho 1 := by
  decide +kernel

theorem links_gram :
    pair (rho 29) (rho 29) = 2 ∧ pair (rho 0) (rho 0) = 2 ∧ pair (rho 1) (rho 1) = 2 ∧
    pair (rho 29) (rho 0) = 1 ∧ pair (rho 0) (rho 1) = 1 ∧ pair (rho 29) (rho 1) = 1 := by
  decide +kernel

theorem link_differences :
    rho 1 - rho 0 = -(Pi.single 7 1) ∧ rho 29 - rho 1 = -(Pi.single 6 1) ∧
    rho 0 - rho 29 = Pi.single 6 1 + Pi.single 7 1 := by
  decide +kernel

/-! ### 5. The copies against the three links -/

/-- `T_a = 4 t_a`, the barycentres of the four copies (run 1716) times four. -/
def T1 : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 0, 0]
def T2 : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 4, 0]
def T3 : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 4, 4]
def T4 : Fin 8 → ℤ := -Ntheta

theorem P_cycle_copies : P *ᵥ T1 = T2 ∧ P *ᵥ T2 = T3 ∧ P *ᵥ T3 = T1 ∧ P *ᵥ T4 = T4 := by
  decide +kernel

theorem copy_pairings :
    (pair T1 (rho 29) = 4 ∧ pair T1 (rho 0) = 0 ∧ pair T1 (rho 1) = 0) ∧
    (pair T3 (rho 29) = 0 ∧ pair T3 (rho 0) = 4 ∧ pair T3 (rho 1) = 0) ∧
    (pair T2 (rho 29) = 0 ∧ pair T2 (rho 0) = 0 ∧ pair T2 (rho 1) = 4) ∧
    (pair T4 (rho 29) = -4 ∧ pair T4 (rho 0) = -4 ∧ pair T4 (rho 1) = -4) := by
  decide +kernel

end Physics.Masses.FamilyStepShares
