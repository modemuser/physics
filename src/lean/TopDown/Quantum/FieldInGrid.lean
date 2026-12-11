import Mathlib

/-!
# The field's amounts in the table of possibilities (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-059, QUA-064
**Shows:**
- Formalises top-down statements including budget_is_total, step_keeps_total, budget_kept, loss_alone, turn_alone, alone_before_arrival.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.FieldInGrid

open Matrix

section Budget

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- What the bodies alone show: the sum over the field's possibilities. -/
def shows (ψ : α × β → ℂ) (a a' : α) : ℂ := ∑ b, ψ (a, b) * star (ψ (a', b))

omit [DecidableEq α] [DecidableEq β] in
/-- **The bodies' total probability is the total over all joint possibilities.** -/
theorem budget_is_total (ψ : α × β → ℂ) : ∑ a, shows ψ a a = star ψ ⬝ᵥ ψ := by
  simp only [shows, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- **A joint step that keeps the total.** -/
theorem step_keeps_total (U : Matrix (α × β) (α × β) ℂ) (hU : Uᴴ * U = 1) (ψ : α × β → ℂ) :
    star (U *ᵥ ψ) ⬝ᵥ (U *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU, vecMul_one]

/-- **The budget is kept**, whatever the step does between bodies and field. -/
theorem budget_kept (U : Matrix (α × β) (α × β) ℂ) (hU : Uᴴ * U = 1) (ψ : α × β → ℂ) :
    ∑ a, shows (U *ᵥ ψ) a a = ∑ a, shows ψ a a := by
  rw [budget_is_total, budget_is_total, step_keeps_total U hU]

end Budget

section Alone

variable {κ : Type*} [Fintype κ]

/-- The turn between two histories of the sources. -/
def turn (R : Matrix κ κ ℝ) (J J' : κ → ℝ) : ℝ := (J - J') ⬝ᵥ R *ᵥ (J + J')

/-- The loss between two histories of the sources. -/
def loss (C : Matrix κ κ ℝ) (J J' : κ → ℝ) : ℝ := (J - J') ⬝ᵥ C *ᵥ (J - J')

/-- **The loss holds nothing of a body whose history is the same in both.** -/
theorem loss_alone (C : Matrix κ κ ℝ) (a a' b : κ → ℝ) :
    loss C (a + b) (a' + b) = loss C a a' := by
  unfold loss
  rw [add_sub_add_right_eq_sub]

/-- **The turn holds it only through its field where the other's histories differ.** -/
theorem turn_alone (R : Matrix κ κ ℝ) (a a' b : κ → ℝ) :
    turn R (a + b) (a' + b) = turn R a a' + 2 * ((a - a') ⬝ᵥ R *ᵥ b) := by
  unfold turn
  have e : a + b + (a' + b) = (a + a') + (2 : ℝ) • b := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [add_sub_add_right_eq_sub, e, mulVec_add, mulVec_add, mulVec_smul, dotProduct_add,
    dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- **One body alone, before anything of the other has arrived.** -/
theorem alone_before_arrival (R C : Matrix κ κ ℝ) (a a' b : κ → ℝ)
    (h : (a - a') ⬝ᵥ R *ᵥ b = 0) :
    turn R (a + b) (a' + b) = turn R a a' ∧ loss C (a + b) (a' + b) = loss C a a' :=
  ⟨by rw [turn_alone, h]; ring, loss_alone C a a' b⟩

/-- **A history overlaps itself with no turn and no loss.** -/
theorem same_history (R C : Matrix κ κ ℝ) (J : κ → ℝ) : turn R J J = 0 ∧ loss C J J = 0 := by
  constructor <;> simp [turn, loss]

end Alone

end TopDown.Quantum.FieldInGrid
