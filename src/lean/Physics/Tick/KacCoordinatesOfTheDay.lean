import Mathlib
import Physics.Stack.Nine
import Physics.Particles.ThreeAndFamilies

/-!
# Kac coordinates of the lifted tick

**Records:** CRY-1035
**Shows:**
- `marks_match_nine_delta`, `marks_sum_eq_30`: `marks9` (extending node `0` with mark `1`, then Bourbaki nodes `1..8` matching `Nine.delta 0..7`) sums to `30`.
- `kac_weighted_sum_eq_60`: `∑ i : Fin 9, marks9 i * kacS i = 60`. (Note: this holds for Bourbaki order `(1; 2, 3, 4, 6, 5, 4, 3, 2)`, matching `Nine.delta` and `run 1837`, NOT the reordered prose list `(1, 2, 3, 4, 5, 6, 4, 2, 3)` where branch node `2` is placed last.)
- `kacGrade_additive`: `kacGrade (a + c) = (kacGrade a + kacGrade c) % 60` for all `a, c : Fin 8 → ℤ`.
- `kacGrade_spectrum_counts`: the multiplicity list of `kacGrade r` over `k ∈ 0..59` on the `240` E8 roots `rl` equals `expectedHist60` (matching `sims/run1837/results.json` `second_roots_k_histogram`: e.g. `8` at `k = 0`, giving `8 + 8 = 16` with the `8` Cartan states).
**Does not show:**
- `Physics.Nine.delta` (Bourbaki-order affine marks `[2, 3, 4, 6, 5, 4, 3, 2, 1]`), `ThreeAndFamilies.rl`, and `s = (1; 0, 3, 4, 0, 5, 0, 3, 0)` from `run 1837`.
- Explicit construction of the second Cartan subalgebra `h'` inside `e₈` and diagonalisation of `w^` on `h'` (computed in `run 1837`).
- Kac's theorem that every finite-order inner automorphism of a simple Lie algebra is represented by such Kac coordinates (`CRY-1003`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.KacCoordinatesOfTheDay

open Physics.Stack.Nine (delta)
open Physics.Particles.ThreeAndFamilies (rl)

/-- Affine `E₈` marks in `(node 0; Bourbaki 1..8)` order: `(1; 2, 3, 4, 6, 5, 4, 3, 2)`. -/
def marks9 : Fin 9 → ℤ := ![1, 2, 3, 4, 6, 5, 4, 3, 2]

/-- Kac coordinates `(s₀; s₁..s₈) = (1; 0, 3, 4, 0, 5, 0, 3, 0)` from `run 1837`. -/
def kacS : Fin 9 → ℤ := ![1, 0, 3, 4, 0, 5, 0, 3, 0]

theorem marks_match_nine_delta :
    marks9 0 = delta 8 ∧ ∀ i : Fin 8, marks9 i.succ = delta i.castSucc := by
  refine ⟨by decide, ?_⟩
  intro i
  fin_cases i <;> decide

theorem marks_sum_eq_30 : (∑ i : Fin 9, marks9 i) = 30 := by decide

theorem kac_weighted_sum_eq_60 : (∑ i : Fin 9, marks9 i * kacS i) = 60 := by decide

/-- Order-`60` grading `g(α) = (∑ s_i α_i) mod 60` on E8 root coordinates. -/
def kacGrade (r : Fin 8 → ℤ) : ℤ :=
  (∑ i : Fin 8, kacS i.succ * r i) % 60

theorem kacGrade_additive (a c : Fin 8 → ℤ) :
    kacGrade (a + c) = (kacGrade a + kacGrade c) % 60 := by
  simp only [kacGrade, Pi.add_apply]
  have hsum : (∑ i : Fin 8, kacS i.succ * (a i + c i)) =
      (∑ i : Fin 8, kacS i.succ * a i) + (∑ i : Fin 8, kacS i.succ * c i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, Int.add_emod]

/-- Exact root-part spectrum of `run 1837` (`second_roots_k_histogram`, `k = 0..59`). -/
def expectedHist60 : List ℕ :=
  [8, 2, 0, 6, 6, 4, 0, 2, 6, 6, 0, 2, 13, 2, 0, 8, 6, 2, 0, 2,
   9, 6, 0, 2, 13, 4, 0, 6, 6, 2, 2, 2, 6, 6, 0, 4, 13, 2, 0, 6,
   9, 2, 0, 2, 6, 8, 0, 2, 13, 2, 0, 6, 6, 2, 0, 4, 6, 6, 0, 2]

theorem kacGrade_spectrum_counts :
    (let grades := rl.map kacGrade
     (List.range 60).map fun k => grades.count (k : ℤ)) = expectedHist60 ∧
    expectedHist60.sum = 240 ∧
    (rl.filter fun r => decide (kacGrade r = 0)).length = 8 := by
  refine ⟨by decide +kernel, by decide, by decide +kernel⟩

#print axioms marks_match_nine_delta
#print axioms marks_sum_eq_30
#print axioms kac_weighted_sum_eq_60
#print axioms kacGrade_additive
#print axioms kacGrade_spectrum_counts

end Physics.Tick.KacCoordinatesOfTheDay
