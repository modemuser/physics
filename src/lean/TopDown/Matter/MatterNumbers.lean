import TopDown.Matter.HubCount

/-!
# Matter from five χ and a few numbers put in (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-055, MAT-056, MAT-057
**Shows:**
- Formalises top-down statements including hyper_unique, electric_unique, electric_is_sum, five_thirds, three_eighths, generation_adds_to_nothing.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Matter.MatterNumbers

open Finset

/-- **The charge alike on the three and alike on the two** is fixed up to a multiple. -/
theorem hyper_unique (w : Fin 5 → ℚ) (hsum : ∑ a, w a = 0) (h01 : w 0 = w 1) (h12 : w 1 = w 2)
    (h34 : w 3 = w 4) : ∀ a, w a = (w 3 / 3) * (![-2, -2, -2, 3, 3] : Fin 5 → ℚ) a := by
  simp only [Fin.sum_univ_five] at hsum
  intro a
  fin_cases a <;> simp <;> linarith

/-- **The electric charge is fixed** by: adds to nothing, alike on the three, none on the fifth,
one unit on the fourth. -/
theorem electric_unique (w : Fin 5 → ℚ) (hsum : ∑ a, w a = 0) (h01 : w 0 = w 1) (h12 : w 1 = w 2)
    (h4 : w 4 = 0) (h3 : w 3 = 1) : w = ![-1 / 3, -1 / 3, -1 / 3, 1, 0] := by
  simp only [Fin.sum_univ_five] at hsum
  funext a
  fin_cases a <;> simp <;> linarith

/-- The electric charge, the charge within the two, and the charge between three and two. -/
def Q : Fin 5 → ℚ := ![-1 / 3, -1 / 3, -1 / 3, 1, 0]
def T3 : Fin 5 → ℚ := ![0, 0, 0, 1 / 2, -1 / 2]
def Y : Fin 5 → ℚ := ![-1 / 3, -1 / 3, -1 / 3, 1 / 2, 1 / 2]

/-- **`Q = T₃ + Y`.** -/
theorem electric_is_sum : ∀ a, Q a = T3 a + Y a := by
  intro a; fin_cases a <;> simp [Q, T3, Y] <;> norm_num

/-- **The tower's five thirds.** -/
theorem five_thirds : (∑ a, Y a ^ 2) / (∑ a, T3 a ^ 2) = 5 / 3 := by
  simp [Fin.sum_univ_five, Y, T3]; norm_num

/-- **TEXTBOOK: three eighths.** -/
theorem three_eighths : (∑ a, T3 a ^ 2) / (∑ a, Q a ^ 2) = 3 / 8 := by
  simp [Fin.sum_univ_five, Q, T3]; norm_num

/-- **The charges of the sixteen kinds add to nothing** (in thirds of a charge). -/
theorem generation_adds_to_nothing :
    ∑ s ∈ (univ : Finset (Fin 5)).powerset.filter (fun s => s.card % 2 = 0),
      ∑ a ∈ s, TopDown.Matter.HubCount.w5 a = 0 := by
  decide

/-- **The carriers among `n` alike things**: moves between two of them and their charges. -/
theorem carriers :
    3 * 2 + (3 - 1) = 8 ∧ 2 * 1 + (2 - 1) = 3 ∧ 8 + 3 + 1 = 12 ∧ 5 * 4 + (5 - 1) = 24 ∧
      24 - 12 = 3 * 2 * 2 := by
  decide

/-- **The count of kinds**: four keys, two faces, two hands; three generations. -/
theorem kinds_count : 4 * 2 * 2 = 16 ∧ 16 * 3 = 48 := by decide

end TopDown.Matter.MatterNumbers
