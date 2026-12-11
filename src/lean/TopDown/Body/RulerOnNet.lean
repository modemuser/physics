import Mathlib
import TopDown.Dynamics.Body.MassLaw
import TopDown.Dynamics.Coupling.ForcedSource

/-!
# Mass, clock and ruler on any net: the older walks brought up to date (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-033
**Shows:**
- Formalises top-down statements including two_angle_law.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.RulerOnNet

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- **Two turn angles in turn, on any links.** -/
theorem two_angle_law (A Γ : R) (hA : A * A = 1) (ca sa cb sb : ℝ) :
    ((ca : ℂ) • (A * Γ) - (Complex.I * sa) • A) * ((cb : ℂ) • (A * Γ) - (Complex.I * sb) • A) +
      ((cb : ℂ) • (Γ * A) + (Complex.I * sb) • A) * ((ca : ℂ) • (Γ * A) + (Complex.I * sa) • A) =
    ((ca : ℂ) * cb) • (A * Γ * (A * Γ) + Γ * A * (Γ * A)) - ((2 : ℂ) * sa * sb) • (1 : R) := by
  set ka : ℂ := Complex.I * sa with hka
  set kb : ℂ := Complex.I * sb with hkb
  have hk : ka * kb = -((sa : ℂ) * sb) := by
    rw [hka, hkb]
    linear_combination ((sa : ℂ) * sb) * Complex.I_sq
  have p3 : A * (Γ * A) = A * Γ * A := (mul_assoc _ _ _).symm
  have p4 : Γ * A * A = Γ := by rw [mul_assoc, hA, mul_one]
  have p5 : A * (A * Γ) = Γ := by rw [← mul_assoc, hA, one_mul]
  have e : ((ca : ℂ) • (A * Γ) - ka • A) * ((cb : ℂ) • (A * Γ) - kb • A) +
      ((cb : ℂ) • (Γ * A) + kb • A) * ((ca : ℂ) • (Γ * A) + ka • A) =
      ((ca : ℂ) * cb) • (A * Γ * (A * Γ) + Γ * A * (Γ * A)) + ((2 : ℂ) * (ka * kb)) • (1 : R) := by
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, p3, p4, p5, hA]
    module
  rw [e, hk]
  module

end TopDown.Body.RulerOnNet
