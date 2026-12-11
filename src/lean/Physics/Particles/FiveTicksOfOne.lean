import Mathlib
import Physics.Particles.TheFiveChi
import Physics.Particles.TheTickTurnsTheFive
import Physics.Stack.AChiAndItsOpposite

/-!
# Five Ticks of One χ (`FiveTicksOfOne`)

**Records:** CRY-1680
**Shows:**
- Proves the main results (W_pow_preserves_E8, W_pow_preserves_pair, W_pow_neg_chiFive, pair_W_pow_chi0, neg_fin5_bijective, abs_six_check, eBar_iff_neg_chiFive, five_ticks_of_one) on the module's objects.
**Does not show:**
- Generalizes to all `256` orders in `InAllOrders` (F8). No `sorry`, no `axiom`, no `native_decide`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.FiveTicksOfOne

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W)
open Physics.Tick.CountsOfARoot
  (Vec8 daySum)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind)
open Physics.Stack.AChiAndItsOpposite (a_chi_and_its_opposite)
open Physics.Particles.TheFiveChi (chiFive the_five_chi)

private lemma W_pow_preserves_E8 (t : Fin 5) :
    (W ^ (t : ℕ))ᵀ * E8 * (W ^ (t : ℕ)) = E8 := by
  fin_cases t <;> decide +kernel

private lemma W_pow_preserves_pair (t : Fin 5) (u v : Vec8) :
    pair ((W ^ (t : ℕ)) *ᵥ u) ((W ^ (t : ℕ)) *ᵥ v) = pair u v := by
  unfold pair
  calc ((W ^ (t : ℕ)) *ᵥ u) ⬝ᵥ (E8 *ᵥ ((W ^ (t : ℕ)) *ᵥ v))
      = (u ᵥ* (W ^ (t : ℕ))ᵀ) ⬝ᵥ (E8 *ᵥ ((W ^ (t : ℕ)) *ᵥ v)) := by rw [Matrix.vecMul_transpose]
    _ = u ⬝ᵥ ((W ^ (t : ℕ))ᵀ *ᵥ (E8 *ᵥ ((W ^ (t : ℕ)) *ᵥ v))) := by rw [← Matrix.dotProduct_mulVec]
    _ = u ⬝ᵥ (((W ^ (t : ℕ))ᵀ * E8 * (W ^ (t : ℕ))) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = u ⬝ᵥ (E8 *ᵥ v) := by rw [W_pow_preserves_E8 t]

private lemma W_pow_neg_chiFive (t : Fin 5) :
    (W ^ (t : ℕ)) *ᵥ chiFive (-t) = chiFive 0 := by
  fin_cases t <;> decide +kernel

private lemma pair_W_pow_chi0 (α : Vec8) (t : Fin 5) :
    pair ((W ^ (t : ℕ)) *ᵥ α) (chiFive 0) = pair α (chiFive (-t)) := by
  conv_lhs => rw [← W_pow_neg_chiFive t, W_pow_preserves_pair t]

private lemma neg_fin5_bijective : Function.Bijective (fun t : Fin 5 => -t) :=
  ⟨fun _ _ h => neg_inj.mp h, fun t => ⟨-t, neg_neg t⟩⟩

private lemma abs_six_check :
    (rl.all fun r => decide ((daySum r).natAbs = 6) ==
      (decide (tickKind r = .eC) || decide (tickKind r = .eBar))) = true := by
  decide +kernel

private lemma eBar_iff_neg_chiFive (r : Vec8) (hr : r ∈ rl) :
    tickKind r = .eBar ↔ ∃ k : Fin 5, r = -chiFive k := by
  have hcheck : (rl.all fun x => !decide (tickKind x = .eBar) ||
      decide (x = -chiFive 0 ∨ x = -chiFive 1 ∨ x = -chiFive 2 ∨
              x = -chiFive 3 ∨ x = -chiFive 4)) = true := by
    decide +kernel
  have hmem : ∀ k : Fin 5, tickKind (-chiFive k) = .eBar := by
    intro k; fin_cases k <;> decide +kernel
  constructor
  · intro hk
    have hx := List.all_eq_true.mp hcheck r hr
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hx
    rcases hx with hne | (h0 | h1 | h2 | h3 | h4)
    · exact absurd hk hne
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
  · rintro ⟨k, rfl⟩
    exact hmem k

/-- **Main theorem (`F5`, `CRY-1625` L5, joining `AChiAndItsOpposite`):**
    1. For every `α : Vec8`, `∑ t : Fin 5, pair ((W ^ (t : ℕ)) *ᵥ α) (chiFive 0) = -daySum α`.
    2. For every `r ∈ rl`, `(daySum r).natAbs = 6 ↔ ∃ k : Fin 5, r = chiFive k ∨ r = -chiFive k`,
       and there are `10` such roots in `rl` (`a_chi_and_its_opposite`). -/
theorem five_ticks_of_one :
    (∀ α : Vec8, ∑ t : Fin 5, pair ((W ^ (t : ℕ)) *ᵥ α) (chiFive 0) = -daySum α) ∧
    (∀ r ∈ rl, (daySum r).natAbs = 6 ↔ ∃ k : Fin 5, r = chiFive k ∨ r = -chiFive k) ∧
    (rl.filter fun r => decide ((daySum r).natAbs = 6)).length = 10 := by
  refine ⟨?_, ?_, a_chi_and_its_opposite.2.2.1⟩
  · intro α
    have hsum : (∑ t : Fin 5, pair ((W ^ (t : ℕ)) *ᵥ α) (chiFive 0)) =
        ∑ t : Fin 5, pair α (chiFive (-t)) :=
      Finset.sum_congr rfl fun t _ => pair_W_pow_chi0 α t
    have hcomp : (∑ t : Fin 5, pair α (chiFive (-t))) = ∑ k : Fin 5, pair α (chiFive k) :=
      Equiv.sum_comp (Equiv.ofBijective (fun t : Fin 5 => -t) neg_fin5_bijective)
        (fun k => pair α (chiFive k))
    rw [hsum, hcomp]
    have hd := (the_five_chi.2.2.2.2.2.2.2 α).2
    linarith
  · intro r hr
    have heq := List.all_eq_true.mp abs_six_check r hr
    have hiff : (daySum r).natAbs = 6 ↔ (tickKind r = .eC ∨ tickKind r = .eBar) := by
      have h1 : decide ((daySum r).natAbs = 6) = true ↔
          (decide (tickKind r = .eC) || decide (tickKind r = .eBar)) = true := by
        simp only [beq_iff_eq] at heq; rw [heq]
      simpa using h1
    rw [hiff, the_five_chi.2.1 r hr, eBar_iff_neg_chiFive r hr]
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · exact ⟨k, Or.inl hk⟩
      · exact ⟨k, Or.inr hk⟩
    · rintro ⟨k, hk | hk⟩
      · exact Or.inl ⟨k, hk⟩
      · exact Or.inr ⟨k, hk⟩

end Physics.Particles.FiveTicksOfOne
