import Mathlib
import TopDown.Rule.RuleInTime

/-!
# "The rule read backwards is the same rule", written as a statement about the rule (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-025
**Shows:**
- Formalises top-down statements including solved_form_iff, same_coefficients_iff, readsBackSame_iff_poly, readsBackSame_iff, readsBackSame_symm, cell_rule_forced_from_reading.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.RuleReadBackwards

/-- The rule forwards: the next count from the mean now, the count now, the count before. -/
def Fwd (a b c m u p n : ℝ) : Prop := n = a * m + b * u + c * p

/-- The rule as the relation on tuples `(m, u, p, n)`, read backwards with the same coefficients:
the earlier count from the mean now, the count now and the later count. -/
def Bwd (a b c m u p n : ℝ) : Prop := p = a * m + b * u + c * n

/-- Read backwards is the same rule: whatever obeys the rule forwards obeys it backwards. -/
def ReadsBackSame (a b c : ℝ) : Prop :=
  ∀ m u p n : ℝ, Fwd a b c m u p n → Bwd a b c m u p n

/-- Solving the forward relation for the earlier tick (when `c ≠ 0`). -/
lemma solved_form_iff (a b c m u p n : ℝ) (hc : c ≠ 0) :
    Fwd a b c m u p n ↔ p = (1 / c) * n + (-a / c) * m + (-b / c) * u := by
  unfold Fwd
  constructor
  · intro h; subst h; field_simp; ring
  · intro h
    have : c * p = n - a * m - b * u := by rw [h]; field_simp; ring
    linarith

/-- "The same rule": the solved relation has the coefficients `(c, a, b)`; that is the three
equations of `cell_rule_forced`. -/
theorem same_coefficients_iff (a b c : ℝ) (hc : c ≠ 0) :
    (∀ m u p n : ℝ, ((1 / c) * n + (-a / c) * m + (-b / c) * u)
        = a * m + b * u + c * n)
      ↔ (1 / c = c ∧ -a / c = a ∧ -b / c = b) := by
  constructor
  · intro h
    have h1 := h 0 0 0 1
    have h2 := h 1 0 0 0
    have h3 := h 0 1 0 0
    simp at h1 h2 h3
    exact ⟨by rw [one_div]; exact h1, by simpa using h2, by simpa using h3⟩
  · rintro ⟨h1, h2, h3⟩ m u p n
    rw [h1, h2, h3]; ring

/-- The relation form is the same as three polynomial equations. -/
theorem readsBackSame_iff_poly (a b c : ℝ) :
    ReadsBackSame a b c ↔ (c ^ 2 = 1 ∧ a * (1 + c) = 0 ∧ b * (1 + c) = 0) := by
  constructor
  · intro h
    have h1 := h 0 0 1 c (by simp [Fwd])
    have h2 := h 1 0 0 a (by simp [Fwd])
    have h3 := h 0 1 0 b (by simp [Fwd])
    simp only [Bwd] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3⟩ m u p n hf
    simp only [Fwd] at hf
    simp only [Bwd]
    subst hf
    linear_combination (-p) * h1 - m * h2 - u * h3

/-- The statement about the rule gives exactly the three equations (and `c ≠ 0`), and conversely. -/
theorem readsBackSame_iff (a b c : ℝ) :
    ReadsBackSame a b c ↔ (c ≠ 0 ∧ 1 / c = c ∧ -a / c = a ∧ -b / c = b) := by
  rw [readsBackSame_iff_poly]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hc : c ≠ 0 := by
      rintro rfl; norm_num at h1
    refine ⟨hc, ?_, ?_, ?_⟩
    · field_simp; linarith
    · field_simp; linarith
    · field_simp; linarith
  · rintro ⟨hc, h1, h2, h3⟩
    field_simp at h1 h2 h3
    refine ⟨by linarith, by linarith, by linarith⟩

/-- Read backwards is the same rule in both directions (the relation is symmetric once it holds). -/
theorem readsBackSame_symm (a b c : ℝ) (h : ReadsBackSame a b c) :
    ∀ m u p n : ℝ, Bwd a b c m u p n → Fwd a b c m u p n := by
  rw [readsBackSame_iff_poly] at h
  obtain ⟨h1, h2, h3⟩ := h
  intro m u p n hb
  simp only [Fwd, Bwd] at *
  subst hb
  linear_combination (-n) * h1 - m * h2 - u * h3

/-- `cell_rule_forced`, from the plain statement: nothing stays (`b = 0`), a level field stays
(`a + b + c = 1`), and the rule read backwards is the same rule. -/
theorem cell_rule_forced_from_reading (a b c : ℝ) (hb : b = 0) (hsum : a + b + c = 1)
    (h : ReadsBackSame a b c) :
    (a = 2 ∧ b = 0 ∧ c = -1) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by
  obtain ⟨hc, h1, ha, hb'⟩ := (readsBackSame_iff a b c).1 h
  exact TopDown.Rule.RuleInTime.cell_rule_forced a b c hb hsum hc h1 ha hb'

/-- `cell_rule_forced_moving`, from the plain statement: if the neighbours count (`a ≠ 0`), only the
rule in time. -/
theorem cell_rule_forced_moving_from_reading (a b c : ℝ) (ha0 : a ≠ 0) (hb : b = 0)
    (hsum : a + b + c = 1) (h : ReadsBackSame a b c) :
    a = 2 ∧ b = 0 ∧ c = -1 := by
  obtain ⟨hc, h1, ha, hb'⟩ := (readsBackSame_iff a b c).1 h
  exact TopDown.Rule.RuleInTime.cell_rule_forced_moving a b c ha0 hb hsum hc h1 ha hb'

/-- The two survivors do read back the same, and meet the other two requirements. -/
theorem forced_rules_read_back_same :
    ReadsBackSame 2 0 (-1) ∧ ReadsBackSame 0 0 1 := by
  constructor <;> rw [readsBackSame_iff_poly] <;> norm_num

/-- The never-turning-back rule `(q/(q-1), 0, -1/(q-1))` reads back the same exactly when `q = 2`
(`no_turn_cell_rule`, now from the plain statement). -/
theorem no_turn_reads_back_same_iff (q : ℕ) (hq : 2 ≤ q) :
    ReadsBackSame ((q : ℝ) / ((q : ℝ) - 1)) 0 (-(1 / ((q : ℝ) - 1))) ↔ q = 2 := by
  rw [readsBackSame_iff]
  exact (TopDown.Rule.RuleInTime.no_turn_cell_rule q hq).2

end TopDown.Rule.RuleReadBackwards
