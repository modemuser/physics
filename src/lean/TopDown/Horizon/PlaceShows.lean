import TopDown.Rule.OneDemand

/-!
# What a place shows: the smallest region (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-075, WAL-076, WAL-077, WAL-078, WAL-079, WAL-080, WAL-090
**Shows:**
- Formalises top-down statements including others_get_one_number, differences_only_go_back, shares_add_to_one, share_through, share_back, quarter_turn_same_on_all_wires.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.PlaceShows

open TopDown.Rule.FourLinks

variable {A : Type*} [CommRing A]

/-- **A place shows its sum.** What a link gets beyond its own amount back is one number, the
same on all four links. -/
theorem others_get_one_number (a b : A) (x : Four A) :
    (tick a b x).1 - 4 * b * x.1 = (a - b) * total x ∧
      (tick a b x).2.1 - 4 * b * x.2.1 = (a - b) * total x ∧
      (tick a b x).2.2.1 - 4 * b * x.2.2.1 = (a - b) * total x ∧
      (tick a b x).2.2.2 - 4 * b * x.2.2.2 = (a - b) * total x := by
  rw [tick_is_rule]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **The differences only go back.** What adds to nothing comes back link by link. -/
theorem differences_only_go_back (a b : A) (x : Four A) (h : total x = 0) :
    tick a b x = (4 * b * x.1, 4 * b * x.2.1, 4 * b * x.2.2.1, 4 * b * x.2.2.2) := by
  rw [tick_is_rule, h]
  simp

/-- **The shares add to one.** One arrives on one link of `q`; `q − 1` links get `2c/q`, the
link itself gets back `2c/q − c` and `−s` (the two parts of `2c/q − e^{iθ}`). -/
theorem shares_add_to_one (q c s : ℝ) (hq : q ≠ 0) (h : c ^ 2 + s ^ 2 = 1) :
    (q - 1) * (2 * c / q) ^ 2 + ((2 * c / q - c) ^ 2 + s ^ 2) = 1 := by
  field_simp
  nlinarith [h]

/-- **The share let through** is the empty place's, `4(q − 1)/q²`, times `cos²θ`. -/
theorem share_through (q c : ℝ) (hq : q ≠ 0) :
    (q - 1) * (2 * c / q) ^ 2 = 4 * (q - 1) / q ^ 2 * c ^ 2 := by
  field_simp
  ring

/-- **The share sent back**: the empty place's, `(q − 2)²/q²`, plus `4(q − 1)/q² · sin²θ`. -/
theorem share_back (q c s : ℝ) (hq : q ≠ 0) (h : c ^ 2 + s ^ 2 = 1) :
    (2 * c / q - c) ^ 2 + s ^ 2 = (q - 2) ^ 2 / q ^ 2 + 4 * (q - 1) / q ^ 2 * s ^ 2 := by
  field_simp
  nlinarith [h]

/-- **At a quarter turn the sum and the differences get the same turn**, `−i`. -/
theorem quarter_turn_same_on_all_wires :
    Complex.exp (-(Real.pi / 2 : ℂ) * Complex.I) = -Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) ∧
      -Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = -Complex.I := by
  have h : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
  refine ⟨?_, by rw [h]⟩
  rw [h, neg_mul, Complex.exp_neg, h, Complex.inv_I]

/-- **At a quarter turn everything comes back** along its own link, turned by a quarter turn. -/
theorem quarter_turn_all_comes_back (x : Four ℂ) :
    tick (Complex.exp (-(Real.pi / 2 : ℂ) * Complex.I))
        (-Complex.exp ((Real.pi / 2 : ℂ) * Complex.I)) x =
      (4 * -Complex.I * x.1, 4 * -Complex.I * x.2.1, 4 * -Complex.I * x.2.2.1,
        4 * -Complex.I * x.2.2.2) := by
  obtain ⟨h1, h2⟩ := quarter_turn_same_on_all_wires
  rw [h1, h2, tick_is_rule]
  simp

/-- At a quarter turn nothing goes on: the share let through is nothing. -/
theorem quarter_turn_nothing_through (q : ℝ) : (q - 1) * (2 * Real.cos (Real.pi / 2) / q) ^ 2 = 0 := by
  rw [Real.cos_pi_div_two]
  simp

/-! ## Is sending back a mark? (tested 25 Nov: no)

The reading tried:
sending an amount back along its line is marking it. -/

/-- **Whatever a place does with turns can be undone.** A tick with turns `a`, `b` followed by a
tick with the turns `c`, `d` that undo them (`a·c = 1`, `b·d = 1`) gives back what went in
(sixteen times it, the events' own factor). -/
theorem turns_can_be_undone (a b c d : A) (hac : a * c = 1) (hbd : b * d = 1) (x : Four A) :
    tick c d (tick a b x) = (16 * x.1, 16 * x.2.1, 16 * x.2.2.1, 16 * x.2.2.2) := by
  rw [tick_is_rule, tick_is_rule]
  simp only [total, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (4 * x.1 + 4 * x.2.1 + 4 * x.2.2.1 + 4 * x.2.2.2) * hac +
      (12 * x.1 - 4 * x.2.1 - 4 * x.2.2.1 - 4 * x.2.2.2) * hbd
  · linear_combination (4 * x.1 + 4 * x.2.1 + 4 * x.2.2.1 + 4 * x.2.2.2) * hac +
      (12 * x.2.1 - 4 * x.1 - 4 * x.2.2.1 - 4 * x.2.2.2) * hbd
  · linear_combination (4 * x.1 + 4 * x.2.1 + 4 * x.2.2.1 + 4 * x.2.2.2) * hac +
      (12 * x.2.2.1 - 4 * x.1 - 4 * x.2.1 - 4 * x.2.2.2) * hbd
  · linear_combination (4 * x.1 + 4 * x.2.1 + 4 * x.2.2.1 + 4 * x.2.2.2) * hac +
      (12 * x.2.2.2 - 4 * x.1 - 4 * x.2.1 - 4 * x.2.2.1) * hbd

/-- **A pour is on the sum's wire alone.** An amount put evenly on the four links has, after
the two rounds, everything on the first wire and nothing on the three differences. -/
theorem pour_is_on_the_sum_wire (c : A) :
    round2 (round1 ((c, c, c, c) : Four A)) = (4 * c, 0, 0, 0) := by
  simp only [round1, round2, meet, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end TopDown.Horizon.PlaceShows
