import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Physics.E8.Basic

/-!
# CentralExcess

**Records:** CRY-1263
**Shows:**
- `u_ball_continuous_at_R`, `u_ball_at_R`: interior and exterior expressions agree at `r = R` (`M / (2 * R)`).
- `u_ball_zero`: central value `u_ball M R 0 = 3 * M / (4 * R)` for `0 ≤ R`.
- `u_ball_max_at_zero`: for `M ≥ 0, R > 0, r ≥ 0`, `u_ball M R r ≤ 3 * M / (4 * R)`.
- `u_two_touching_centre_and_contact`: at `d = 2 * R`, centres (`x = ±R`) and contact (`x = 0`) all take exact value `1 * (M / R)` (`(1, 1, 1)` in units of `M / R`).
- `u_two_midpoint_overlap`: for `0 ≤ d ≤ 2 * R`, `u_two M R d 0 = (M / (2 * R)) * (3 - (d / (2 * R))^2)`.
**Does not show:**
- Does not apply the nonlinear saturation cap `u ≤ 1` (`B8`) or derive linear superposition.
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.CentralExcess

noncomputable def u_ball (M R r : ℝ) : ℝ :=
  if r ≤ R then (M / (4 * R)) * (3 - r ^ 2 / R ^ 2) else M / (2 * r)

noncomputable def u_two (M R d x : ℝ) : ℝ :=
  u_ball M R |x - d / 2| + u_ball M R |x + d / 2|

theorem u_ball_continuous_at_R (M R : ℝ) (hR : R ≠ 0) :
    (M / (4 * R)) * (3 - R ^ 2 / R ^ 2) = M / (2 * R) := by
  field_simp [hR]
  ring

theorem u_ball_at_R (M R : ℝ) (hR : R ≠ 0) :
    u_ball M R R = M / (2 * R) := by
  unfold u_ball
  rw [if_pos le_rfl]
  exact u_ball_continuous_at_R M R hR

theorem u_ball_zero (M R : ℝ) (hR : 0 ≤ R) :
    u_ball M R 0 = 3 * M / (4 * R) := by
  unfold u_ball
  rw [if_pos hR]
  ring

theorem u_ball_max_at_zero (M R r : ℝ) (hM : 0 ≤ M) (hR : 0 < R) (hr : 0 ≤ r) :
    u_ball M R r ≤ 3 * M / (4 * R) := by
  unfold u_ball
  by_cases h : r ≤ R
  · rw [if_pos h]
    have h_sq : 0 ≤ r ^ 2 / R ^ 2 := by positivity
    have h1 : (M / (4 * R)) * (3 - r ^ 2 / R ^ 2) ≤ (M / (4 * R)) * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [show (M / (4 * R)) * 3 = 3 * M / (4 * R) by ring]
  · rw [if_neg h]
    have hRr : R < r := not_le.mp h
    have h1 : M / (2 * r) ≤ M / (2 * R) :=
      div_le_div_of_nonneg_left hM (by linarith) (by linarith)
    have h2 : M / (2 * R) ≤ 3 * M / (4 * R) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans h1 h2

theorem u_two_touching_centre_and_contact (M R : ℝ) (hR : 0 < R) :
    u_two M R (2 * R) (-R) = M / R ∧
    u_two M R (2 * R) 0 = M / R ∧
    u_two M R (2 * R) R = M / R := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  refine ⟨?_, ?_, ?_⟩
  · have ha : |-R - 2 * R / 2| = 2 * R := by
      rw [show -R - 2 * R / 2 = -(2 * R) by ring, abs_neg, abs_of_pos (by linarith)]
    have hb : |-R + 2 * R / 2| = 0 := by
      rw [show -R + 2 * R / 2 = (0 : ℝ) by ring, abs_zero]
    unfold u_two u_ball
    rw [ha, hb, if_neg (by linarith), if_pos (by linarith)]
    field_simp [hR_ne]
    ring
  · have ha : |0 - 2 * R / 2| = R := by
      rw [show (0 : ℝ) - 2 * R / 2 = -R by ring, abs_neg, abs_of_pos hR]
    have hb : |0 + 2 * R / 2| = R := by
      rw [show (0 : ℝ) + 2 * R / 2 = R by ring, abs_of_pos hR]
    unfold u_two u_ball
    rw [ha, hb, if_pos le_rfl]
    field_simp [hR_ne]
    ring
  · have ha : |R - 2 * R / 2| = 0 := by
      rw [show R - 2 * R / 2 = (0 : ℝ) by ring, abs_zero]
    have hb : |R + 2 * R / 2| = 2 * R := by
      rw [show R + 2 * R / 2 = 2 * R by ring, abs_of_pos (by linarith)]
    unfold u_two u_ball
    rw [ha, hb, if_pos (by linarith), if_neg (by linarith)]
    field_simp [hR_ne]
    ring

theorem u_two_midpoint_overlap (M R d : ℝ) (hR : 0 < R) (hd0 : 0 ≤ d) (hd2 : d ≤ 2 * R) :
    u_two M R d 0 = (M / (2 * R)) * (3 - (d / (2 * R)) ^ 2) := by
  have ha : |0 - d / 2| = d / 2 := by
    rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]
  have hb : |0 + d / 2| = d / 2 := by
    rw [zero_add, abs_of_nonneg (by linarith)]
  unfold u_two u_ball
  rw [ha, hb, if_pos (by linarith)]
  field_simp [ne_of_gt hR]
  ring

theorem run1893_midpoint_table (M R : ℝ) (hR : 0 < R) :
    u_two M R (2 * R) 0 = 1 * (M / R) ∧
    u_two M R ((3 / 2) * R) 0 = (39 / 32) * (M / R) ∧
    u_two M R R 0 = (11 / 8) * (M / R) ∧
    u_two M R ((1 / 2) * R) 0 = (47 / 32) * (M / R) ∧
    u_two M R 0 0 = (3 / 2) * (M / R) := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [u_two_midpoint_overlap M R (2 * R) hR (by linarith) le_rfl]
    field_simp [hR_ne]; ring
  · rw [u_two_midpoint_overlap M R ((3 / 2) * R) hR (by linarith) (by linarith)]
    field_simp [hR_ne]; ring
  · rw [u_two_midpoint_overlap M R R hR (by linarith) (by linarith)]
    field_simp [hR_ne]; ring
  · rw [u_two_midpoint_overlap M R ((1 / 2) * R) hR (by linarith) (by linarith)]
    field_simp [hR_ne]; ring
  · rw [u_two_midpoint_overlap M R 0 hR le_rfl (by linarith)]
    field_simp [hR_ne]; ring

theorem u_two_midpoint_ge_39_32 (M R d : ℝ) (hM : 0 ≤ M) (hR : 0 < R)
    (hd0 : 0 ≤ d) (hd : d ≤ (3 / 2) * R) :
    (39 / 32) * (M / R) ≤ u_two M R d 0 := by
  rw [u_two_midpoint_overlap M R d hR hd0 (by linarith)]
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hd_frac_nonneg : 0 ≤ d / (2 * R) := by positivity
  have hd_frac_le : d / (2 * R) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h_diff_sq : 0 ≤ (3 / 4 : ℝ) ^ 2 - (d / (2 * R)) ^ 2 := by
    have hfac : (3 / 4 : ℝ) ^ 2 - (d / (2 * R)) ^ 2 =
        (3 / 4 - d / (2 * R)) * (3 / 4 + d / (2 * R)) := by ring
    rw [hfac]
    exact mul_nonneg (by linarith) (by linarith)
  have h39 : (39 / 32 : ℝ) * (M / R) = (M / (2 * R)) * (3 - (3 / 4) ^ 2) := by
    field_simp [hR_ne]; ring
  rw [h39]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

#print axioms u_ball_continuous_at_R
#print axioms u_ball_at_R
#print axioms u_ball_zero
#print axioms u_ball_max_at_zero
#print axioms u_two_touching_centre_and_contact
#print axioms u_two_midpoint_overlap
#print axioms run1893_midpoint_table
#print axioms u_two_midpoint_ge_39_32

end Physics.Gravity.CentralExcess
