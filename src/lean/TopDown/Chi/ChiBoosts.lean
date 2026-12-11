import TopDown.Chi.Rungs

/-!
# The χ of a cell travel together (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-003, BOT-070
**Shows:**
- Formalises top-down statements including boost_keeps_meeting, boost_keeps_det, boost_keeps_link, one_alone_changes, field_is_rapidity, potential_over_clock.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.ChiBoosts

open TopDown.Chi.ManyChi Finset

/-- The ticking after a boost. -/
def boostT (c s : ℝ) (n : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ := t * c + dot n x * s

/-- The direction after a boost. -/
def boostX (c s : ℝ) (n : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => x i + n i * ((c - 1) * dot n x + t * s)

/-- **Boosted alike, two χ keep their meeting.** -/
theorem boost_keeps_meeting (c s : ℝ) (n : Fin 3 → ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (hn : dot n n = 1) (ta tb : ℝ) (xa xb : Fin 3 → ℝ) :
    mink (boostT c s n ta xa) (boostX c s n ta xa) (boostT c s n tb xb) (boostX c s n tb xb) =
      mink ta xa tb xb := by
  unfold mink boostT boostX dot at *
  linear_combination
    (ta * tb - (n 0 * xa 0 + n 1 * xa 1 + n 2 * xa 2) * (n 0 * xb 0 + n 1 * xb 1 + n 2 * xb 2)) * hcs
    - ((c - 1) * (n 0 * xa 0 + n 1 * xa 1 + n 2 * xa 2) + ta * s) *
        ((c - 1) * (n 0 * xb 0 + n 1 * xb 1 + n 2 * xb 2) + tb * s) * hn

/-- **A boost keeps a χ's determinant.** -/
theorem boost_keeps_det (c s : ℝ) (n : Fin 3 → ℝ) (hcs : c ^ 2 - s ^ 2 = 1) (hn : dot n n = 1)
    (t : ℝ) (x : Fin 3 → ℝ) :
    det4 (boostT c s n t x) (boostX c s n t x) = det4 t x := by
  have h := boost_keeps_meeting c s n hcs hn t t x x
  unfold mink at h
  unfold det4
  linear_combination h

/-- **Boosted alike, two χ keep their link.** -/
theorem boost_keeps_link (c s : ℝ) (n : Fin 3 → ℝ) (hcs : c ^ 2 - s ^ 2 = 1) (hn : dot n n = 1)
    (ta tb : ℝ) (xa xb : Fin 3 → ℝ) :
    link (boostT c s n ta xa) (boostX c s n ta xa) (boostT c s n tb xb) (boostX c s n tb xb) =
      link ta xa tb xb := by
  rw [link_cosines, link_cosines, boost_keeps_det c s n hcs hn, boost_keeps_det c s n hcs hn,
    boost_keeps_meeting c s n hcs hn]

/-- **One alone is seen**: of two equal χ at rest, one boosted alone: the meeting is `cosh φ`
times what it was. -/
theorem one_alone_changes (c s t : ℝ) (n : Fin 3 → ℝ) :
    mink t (fun _ => 0) (boostT c s n t (fun _ => 0)) (boostX c s n t (fun _ => 0)) =
      c * mink t (fun _ => 0) t (fun _ => 0) := by
  unfold mink boostT boostX dot; ring

/-- **The field of a χ is its rapidity.** -/
theorem field_is_rapidity (c s : ℝ) (n : Fin 3 → ℝ) (hc : c ≠ 0) :
    boostT c s n (1 / (2 * c)) (fun _ => 0) = 1 / 2 ∧
      ∀ i, boostX c s n (1 / (2 * c)) (fun _ => 0) i = s / c / 2 * n i := by
  unfold boostT boostX dot
  constructor
  · field_simp; ring
  · intro i; field_simp; ring

/-- **The potential over the clock is the speed of one χ against the other.** -/
theorem potential_over_clock (ca sa cb sb : ℝ) (ha : ca ≠ 0) (hb : cb ≠ 0)
    (hne : ca * cb - sa * sb ≠ 0) :
    (sa / ca - sb / cb) / (1 - sa / ca * (sb / cb)) = (sa * cb - ca * sb) / (ca * cb - sa * sb) := by
  have h : 1 - sa / ca * (sb / cb) ≠ 0 := by
    intro h0; apply hne; field_simp at h0; linear_combination h0
  field_simp

/-- **The object's determinant is the sum of all meetings.** -/
theorem group_det {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ι → Fin 3 → ℝ) :
    det4 (∑ a, t a) (fun i => ∑ a, x a i) = ∑ a, ∑ b, mink (t a) (x a) (t b) (x b) := by
  unfold det4 mink dot
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul_sum]
  ring

/-- **Boosting every χ boosts their sum.** -/
theorem boost_total {ι : Type*} [Fintype ι] (c s : ℝ) (n : Fin 3 → ℝ) (t : ι → ℝ)
    (x : ι → Fin 3 → ℝ) :
    (∑ a, boostT c s n (t a) (x a) = boostT c s n (∑ a, t a) (fun i => ∑ a, x a i)) ∧
      ∀ i, ∑ a, boostX c s n (t a) (x a) i =
        boostX c s n (∑ a, t a) (fun i => ∑ a, x a i) i := by
  unfold boostT boostX dot
  constructor
  · simp only [sum_add_distrib, ← sum_mul, mul_sum]
  · intro i
    simp only [sum_add_distrib, ← sum_mul, mul_sum, mul_add, ← mul_assoc]

/-- **From rest to drift**: a cell whose directions add to nothing, with ticking `T`, has after a
boost of all its χ the ticking `T·c` and the direction `T·s·n`: it drifts at `s/c`. -/
theorem rest_to_drift (c s T : ℝ) (n : Fin 3 → ℝ) :
    boostT c s n T (fun _ => 0) = T * c ∧ ∀ i, boostX c s n T (fun _ => 0) i = T * s * n i := by
  unfold boostT boostX dot
  constructor
  · ring
  · intro i; ring

end TopDown.Chi.ChiBoosts
