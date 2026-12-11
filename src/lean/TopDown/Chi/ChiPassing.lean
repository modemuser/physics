import TopDown.Chi.ChiBoosts

/-!
# One χ passing between cells (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-071, BOT-072, MAT-036, MAT-052
**Shows:**
- Formalises top-down statements including give_det, take_det, total_kept, keeps_mass_iff, chi_det_nonneg, difference_spacelike.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.ChiPassing

open TopDown.Chi.ManyChi

/-- **What the giver keeps.** -/
theorem give_det (Pt kt : ℝ) (Px kx : Fin 3 → ℝ) :
    det4 (Pt - kt) (fun i => Px i - kx i) = det4 Pt Px + det4 kt kx - 2 * mink Pt Px kt kx := by
  unfold det4 mink dot; ring

/-- **What the taker gets.** -/
theorem take_det (Pt kt : ℝ) (Px kx : Fin 3 → ℝ) :
    det4 (Pt + kt) (fun i => Px i + kx i) = det4 Pt Px + det4 kt kx + 2 * mink Pt Px kt kx := by
  unfold det4 mink dot; ring

/-- **The two objects together are kept.** -/
theorem total_kept (At Bt kt : ℝ) (Ax Bx kx : Fin 3 → ℝ) (i : Fin 3) :
    (At - kt) + (Bt + kt) = At + Bt ∧ (Ax i - kx i) + (Bx i + kx i) = Ax i + Bx i := by
  constructor <;> ring

/-- **A giver at rest keeps its determinant** exactly when `2·M·kt = det k`. -/
theorem keeps_mass_iff (M kt : ℝ) (kx : Fin 3 → ℝ) :
    det4 (M - kt) (fun i => 0 - kx i) = det4 M (fun _ => 0) ↔ 2 * M * kt = det4 kt kx := by
  unfold det4 dot
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

/-- **A χ is never space-like**: own values that are not negative give a determinant that is
not negative. -/
theorem chi_det_nonneg (c : TopDown.Chi.Rungs.Chi) (hα : 0 ≤ c.α) (hω : 0 ≤ c.ω) :
    0 ≤ det4 c.t c.x := by
  rw [← (TopDown.Chi.Rungs.one_own_values c).2]
  exact mul_nonneg hα hω

/-- **The difference of two χ of one budget is space-like or nothing.** -/
theorem difference_spacelike (t : ℝ) (xa xb : Fin 3 → ℝ) : link t xa t xb ≤ 0 := by
  rw [equal_budget_spacelike]
  unfold dot
  nlinarith [mul_self_nonneg (xa 0 - xb 0), mul_self_nonneg (xa 1 - xb 1),
    mul_self_nonneg (xa 2 - xb 2)]

/-- **Determinant nothing: one own value nothing.** -/
theorem null_iff (c : TopDown.Chi.Rungs.Chi) : det4 c.t c.x = 0 ↔ c.α = 0 ∨ c.ω = 0 := by
  rw [← (TopDown.Chi.Rungs.one_own_values c).2]
  exact mul_eq_zero

/-- **It goes at one cell a tick**: with the lower own value nothing, `|x⃗| = t`. -/
theorem null_speed (c : TopDown.Chi.Rungs.Chi) (h : c.α = 0) : c.len = c.t := by
  unfold TopDown.Chi.Rungs.Chi.α at h; linarith

/-- **What a χ of determinant nothing meets.** -/
theorem null_meets (kt u : ℝ) (n m : Fin 3 → ℝ) :
    mink kt (fun i => kt * n i) (1 / 2) (fun i => u / 2 * m i) = kt * (1 - u * dot n m) / 2 := by
  unfold mink dot; ring

/-- Going with the χ it meets its share of ticks, `α = (1 − u)/2`. -/
theorem null_with (kt u : ℝ) (n : Fin 3 → ℝ) (hn : dot n n = 1) :
    mink kt (fun i => kt * n i) (1 / 2) (fun i => u / 2 * n i) = kt * ((1 - u) / 2) := by
  rw [null_meets, hn]; ring

/-- Going against it, its share of bits, `ω = (1 + u)/2`. -/
theorem null_against (kt u : ℝ) (n : Fin 3 → ℝ) (hn : dot n n = 1) :
    mink kt (fun i => kt * n i) (1 / 2) (fun i => u / 2 * (-n i)) = kt * ((1 + u) / 2) := by
  have h : dot n (fun i => -n i) = -1 := by unfold dot at *; linarith
  rw [null_meets]
  have e : (fun i => u / 2 * -n i) = fun i => u / 2 * (fun i => -n i) i := rfl
  unfold dot at h ⊢
  linear_combination (-kt * u / 2) * h

/-- **Joining one table: it meets the other.** -/
theorem one_table_meets_other (tp tm kt : ℝ) (xp xm kx : Fin 3 → ℝ) :
    mink (tp + kt) (fun i => xp i + kx i) tm xm - mink tp xp tm xm = mink kt kx tm xm := by
  unfold mink dot; ring

/-- **The difference of the two tables meets the charge.** -/
theorem difference_meets_charge (tp tm kt : ℝ) (xp xm kx : Fin 3 → ℝ) :
    mink (tp + kt) (fun i => xp i + kx i) (tm - kt) (fun i => xm i - kx i) - mink tp xp tm xm =
      mink kt kx (tm - tp) (fun i => xm i - xp i) - det4 kt kx := by
  unfold mink det4 dot; ring

/-- **A neutral cell does not notice light.** -/
theorem neutral_no_light (t kt : ℝ) (x kx : Fin 3 → ℝ) (hk : det4 kt kx = 0) :
    mink (t + kt) (fun i => x i + kx i) (t - kt) (fun i => x i - kx i) = mink t x t x := by
  have h := difference_meets_charge t t kt x x kx
  unfold mink det4 dot at *
  linear_combination h - hk

/-- **The sum meets the mass.** -/
theorem sum_meets_mass (tp tm kt : ℝ) (xp xm kx : Fin 3 → ℝ) :
    mink (tp + kt) (fun i => xp i + kx i) (tm + kt) (fun i => xm i + kx i) - mink tp xp tm xm =
      mink kt kx (tp + tm) (fun i => xp i + xm i) + det4 kt kx := by
  unfold mink det4 dot; ring

end TopDown.Chi.ChiPassing
