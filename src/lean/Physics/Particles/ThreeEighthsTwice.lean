import Mathlib
import Physics.Counts.ArmsObjectIsTwoNinths
import Physics.E8.Hub
import Physics.Particles.WeinbergAngle

/-!
# Two Appearances of `3/8` (`E_{11}` Distance vs `E_4` Weak Mixing Angle) (`ThreeEighthsTwice`)

**Records:** CRY-1605
**Shows:**
- Proves the main results (three_eighths_twice) on the module's objects.
**Does not show:**
- `CRY-1513` notes explicitly: "`3/8` at `E_{11}` has the value of `sin^2 θ_W` at `E_4` (`CRY-010`) by a different definition; no identity tested." No structural vector map relating the `E_{11}` hub-to-time vector `(w_{11} - ω_4)/8` (`E_{11}`) to the `E_4` five-slot charges `(T_3, Y, Q)` (`E_4`) is claimed here: both.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ThreeEighthsTwice

open Physics.E8.Storeys
open Physics.Counts.ArmsObjectIsTwoNinths
  (cartanMat pairQ eps5Q thetaQ eps5_sub_theta_values eps5_sub_theta_norm_all norm_formula_decomp)
open Physics.E8.Hub (T3s Qs aT3 aY aQ diagLen three_eighths y_len_det)
open Physics.Particles.GaugeAnomaliesAndChirality (qT3L)
open Physics.Particles.StandardModelBase (e8Roots)
open Physics.Particles.WeinbergAngle
  (qEM WeinbergAngle_ThreeEighths_AcrossE8_And_OneLoopBetas)

/-- **Two independent derivations of `3/8` (`E_{11}` vs `E_4`, `CRY-010`, `CRY-1513`)**:
    (1) At `E_{11}`, `‖ε_5 - θ‖² = (30 - 3·2)/8² = (14 - 11)/(11 - 3) = 3/8`.
    (2) At `E_4`, weak-isospin over electric charge squared lengths `(1/2)/(4/3)` equal `3/8`, with
        `|Y|² = det E_4 / det E_3 = 5/6` and universal `Tr(T_{3L}²)/Tr(Q²) = 3/8` across `E_8`. -/
theorem three_eighths_twice :
    (pairQ (cartanMat 11) (eps5Q 11 - thetaQ 11) (eps5Q 11 - thetaQ 11) = 3 / 8 ∧
      ((30 : ℚ) - (11 - 8) * (11 - 9)) / (11 - 3) ^ 2 = 3 / 8) ∧
    ((∑ a, T3s a ^ 2) / (∑ a, Qs a ^ 2) = 3 / 8 ∧
      diagLen aT3 / diagLen aQ = 3 / 8 ∧
      diagLen aY = ((CartanMatrix.E 4).det : ℚ) / (CartanMatrix.E 3).det ∧
      (e8Roots.map fun r => qT3L r ^ 2).sum / (e8Roots.map fun r => qEM r ^ 2).sum = 3 / 8) := by
  refine ⟨⟨eps5_sub_theta_values.2.2.1, by norm_num⟩,
    ⟨three_eighths.1, three_eighths.2, y_len_det.2, ?_⟩⟩
  have hw := WeinbergAngle_ThreeEighths_AcrossE8_And_OneLoopBetas.1 e8Roots (by simp)
  exact hw.2.2.1

end Physics.Particles.ThreeEighthsTwice
