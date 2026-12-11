import Mathlib
import Physics.Stack.TheLatchTurnsInFour

/-!
# The Opposite Is The Same Turn (`TheOppositeIsTheSameTurn`)

**Records:** CRY-1478
**Shows:**
- §1 `sMatVec (-χ) = sMatVec χ` and `sVec (-χ) v = sVec χ v`: the reflection in `-χ` equals the reflection in `χ`.
- §2 `bit (-α) t = -bit α t` for every `t : ℕ`, where `bit α t = pair ((W ^ (t + 1)) *ᵥ α) theta`.
- §3 `daySum (-α) = -daySum α`: a root `χ` with its opposite `-χ` is one calculation read both ways.
**Does not show:**
- Bourbaki E8, `pair`, `W` (`TickIsThreeClocks.W`), `theta`, `dayVec`.
- Any assignment of forward/backward spatial direction or observer time to `±χ`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheOppositeIsTheSameTurn

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Tick.TickIsThreeClocks (W theta)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour

def sVec (χ v : Vec8) : Vec8 := v - (pair χ v) • χ

def sMatVec (χ : Vec8) : Mat8 :=
  1 - Matrix.of fun i j => χ i * (E8 *ᵥ χ) j

theorem pair_neg_left (u v : Vec8) : pair (-u) v = -pair u v := by
  simp only [pair, dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem pair_neg_right (u v : Vec8) : pair u (-v) = -pair u v := by
  rw [pair_symm, pair_neg_left, pair_symm]

theorem sVec_neg (χ v : Vec8) : sVec (-χ) v = sVec χ v := by
  unfold sVec
  rw [pair_neg_left, neg_smul, smul_neg, neg_neg]

theorem sMatVec_mulVec (χ v : Vec8) : sMatVec χ *ᵥ v = sVec χ v := by
  unfold sMatVec sVec
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hdot : ∑ j : Fin 8, χ i * (∑ x : Fin 8, E8 j x * χ x) * v j =
      χ i * ∑ j : Fin 8, (∑ x : Fin 8, E8 j x * χ x) * v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hpair : pair χ v = ∑ j : Fin 8, (∑ x : Fin 8, E8 j x * χ x) * v j := by
    rw [pair_symm]
    simp only [pair, dotProduct, Matrix.mulVec, mul_comm]
  rw [hdot, ← hpair]
  ring

theorem sMatVec_neg (χ : Vec8) : sMatVec (-χ) = sMatVec χ := by
  unfold sMatVec
  ext i j
  simp only [Matrix.sub_apply, Matrix.of_apply, Pi.neg_apply]
  have hE : (E8 *ᵥ (-χ)) j = -(E8 *ᵥ χ) j := by
    simp [Matrix.mulVec_neg]
  rw [hE]
  ring

def bit (α : Vec8) (t : ℕ) : ℤ :=
  pair ((W ^ (t + 1)) *ᵥ α) theta

theorem bit_neg (α : Vec8) (t : ℕ) : bit (-α) t = -bit α t := by
  unfold bit
  rw [Matrix.mulVec_neg, pair_neg_left]

theorem daySum_neg (α : Vec8) : daySum (-α) = -daySum α := by
  rw [daySum_eq_pair_dayVec, daySum_eq_pair_dayVec, pair_neg_left]

theorem opposite_is_same_turn (χ α : Vec8) :
    sMatVec (-χ) = sMatVec χ ∧
    (∀ t : ℕ, bit (-α) t = -bit α t) ∧
    daySum (-α) = -daySum α :=
  ⟨sMatVec_neg χ, fun t => bit_neg α t, daySum_neg α⟩

end Physics.Stack.TheOppositeIsTheSameTurn
