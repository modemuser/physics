import TopDown.Chi.ChargeOnLines

/-!
# Lines and tables: the cross meetings of two tables on the lines of a cell (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-079, MAT-041, MAT-042
**Shows:**
- Formalises top-down statements including cross_count, swap_transposes, even_odd_count, blind_rescalings, same_line_is_even, odd_part_budget_one.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.LinesAndTables

/-- The cross meeting of the plus table's χ on line `k` with the minus table's on line `l`. -/
def crossM {ι : Type*} (c : ι → ι → ℝ) (tp xp tm xm : ι → ℝ) (k l : ι) : ℝ :=
  tp k * tm l - c k l * (xp k * xm l)

/-- **Sixteen amounts, sixteen cross meetings: only at four lines.** -/
theorem cross_count (n : ℕ) : n * n = 4 * n ↔ n = 0 ∨ n = 4 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact Or.inl h0
    · right
      have : n * n = n * 4 := by rw [h]; ring
      exact Nat.eq_of_mul_eq_mul_left hpos this
  · rintro (h | h) <;> subst h <;> decide

/-- **Swapping the tables turns the table of cross meetings over.** -/
theorem swap_transposes {ι : Type*} (c : ι → ι → ℝ) (hc : ∀ k l, c k l = c l k)
    (tp xp tm xm : ι → ℝ) (k l : ι) : crossM c tm xm tp xp k l = crossM c tp xp tm xm l k := by
  unfold crossM; rw [hc k l]; ring

/-- **Even and odd parts**: for four lines ten and six. -/
theorem even_odd_count : 4 * 4 = 4 * (4 + 1) / 2 + 4 * (4 - 1) / 2 ∧ 4 * (4 + 1) / 2 = 10 ∧
    4 * (4 - 1) / 2 = 6 := by decide

/-- **Two rescalings the cross meetings cannot see.** -/
theorem blind_rescalings {ι : Type*} (c : ι → ι → ℝ) (tp xp tm xm : ι → ℝ) (a b : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (k l : ι) :
    crossM c (fun i => a * tp i) (fun i => b * xp i) (fun i => tm i / a) (fun i => xm i / b) k l =
      crossM c tp xp tm xm k l := by
  unfold crossM; field_simp

/-- **On one line the odd part is nothing.** -/
theorem same_line_is_even {ι : Type*} (c : ι → ι → ℝ) (tp xp tm xm : ι → ℝ) (k : ι) :
    crossM c tp xp tm xm k k - crossM c tp xp tm xm k k = 0 := by ring

/-- **The odd part for χ of budget one**: the two tables' fields on two lines, crossed. -/
theorem odd_part_budget_one {ι : Type*} (c : ι → ι → ℝ) (hc : ∀ k l, c k l = c l k)
    (up um : ι → ℝ) (k l : ι) :
    crossM c (fun _ => 1 / 2) (fun i => up i / 2) (fun _ => 1 / 2) (fun i => um i / 2) k l -
        crossM c (fun _ => 1 / 2) (fun i => up i / 2) (fun _ => 1 / 2) (fun i => um i / 2) l k =
      -(c k l / 4) * (up k * um l - up l * um k) := by
  unfold crossM; rw [hc l k]; ring

/-- **One shape: no odd part.** -/
theorem one_shape_no_odd {ι : Type*} (c : ι → ι → ℝ) (hc : ∀ k l, c k l = c l k)
    (up : ι → ℝ) (lam : ℝ) (k l : ι) :
    crossM c (fun _ => 1 / 2) (fun i => up i / 2) (fun _ => 1 / 2) (fun i => lam * up i / 2) k l -
        crossM c (fun _ => 1 / 2) (fun i => up i / 2) (fun _ => 1 / 2) (fun i => lam * up i / 2) l k
      = 0 := by
  unfold crossM; rw [hc l k]; ring

end TopDown.Chi.LinesAndTables
