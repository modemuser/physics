import TopDown.Quantum.FieldInGrid

/-!
# The turn-and-loss form and the joint step that keeps squares (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-059
**Shows:**
- Formalises top-down statements including joint_unitary, joint_budget_kept, shows_joint, shows_joint_product, overlap_self, form_self.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.TurnLossStep
open TopDown.Quantum.FieldInGrid

open Matrix Complex

section Joint

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The joint step: the field turned by `V a` (where the bodies are), then the bodies by `W`. -/
def joint (W : Matrix α α ℂ) (V : α → Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun p q => W p.1 q.1 * V q.1 p.2 q.2

/-- **The joint step keeps squares** when the bodies' step and each field step do. -/
theorem joint_unitary (W : Matrix α α ℂ) (V : α → Matrix β β ℂ) (hW : Wᴴ * W = 1)
    (hV : ∀ a, (V a)ᴴ * V a = 1) : (joint W V)ᴴ * joint W V = 1 := by
  ext p q
  have hw : ∑ a, star (W a p.1) * W a q.1 = (1 : Matrix α α ℂ) p.1 q.1 := by
    rw [← hW]; simp [mul_apply, conjTranspose_apply]
  have e : ((joint W V)ᴴ * joint W V) p q =
      (∑ a, star (W a p.1) * W a q.1) * ∑ b, star (V p.1 b p.2) * V q.1 b q.2 := by
    simp only [mul_apply, conjTranspose_apply, joint, Fintype.sum_prod_type, Finset.sum_mul_sum,
      star_mul']
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e, hw]
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  by_cases h1 : p1 = q1
  · subst h1
    have hv : ∑ b, star (V p1 b p2) * V p1 b q2 = (1 : Matrix β β ℂ) p2 q2 := by
      rw [← hV p1]; simp [mul_apply, conjTranspose_apply]
    simp only at hv ⊢
    rw [hv]
    simp [one_apply, Prod.ext_iff]
  · simp [one_apply, Prod.ext_iff, h1]

/-- The budget is kept by the joint step (with `budget_kept` of the parent). -/
theorem joint_budget_kept (W : Matrix α α ℂ) (V : α → Matrix β β ℂ) (hW : Wᴴ * W = 1)
    (hV : ∀ a, (V a)ᴴ * V a = 1) (ψ : α × β → ℂ) :
    ∑ a, shows (joint W V *ᵥ ψ) a a = ∑ a, shows ψ a a :=
  budget_kept _ (joint_unitary W V hW hV) ψ

/-- The field's amounts held with the bodies at `x`. -/
def fieldAt (ψ : α × β → ℂ) (x : α) : β → ℂ := fun b => ψ (x, b)

/-- The overlap of two states of the field, in the convention of `shows`. -/
def ov (u v : β → ℂ) : ℂ := ∑ b, u b * star (v b)

omit [DecidableEq α] [DecidableEq β] in
/-- **What the bodies alone show after the joint step**: the field enters only through the
overlap of its two states. -/
theorem shows_joint (W : Matrix α α ℂ) (V : α → Matrix β β ℂ) (ψ : α × β → ℂ) (a a' : α) :
    shows (joint W V *ᵥ ψ) a a' =
      ∑ x, ∑ x', W a x * star (W a' x') *
        ov (V x *ᵥ fieldAt ψ x) (V x' *ᵥ fieldAt ψ x') := by
  have hU : ∀ a b, (joint W V *ᵥ ψ) (a, b) = ∑ x, W a x * (V x *ᵥ fieldAt ψ x) b := by
    intro a b
    simp only [mulVec, dotProduct, joint, fieldAt, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b' _ => ?_
    ring
  have L : shows (joint W V *ᵥ ψ) a a' = ∑ b, ∑ x, ∑ x',
      W a x * (V x *ᵥ fieldAt ψ x) b * star (W a' x' * (V x' *ᵥ fieldAt ψ x') b) := by
    unfold shows
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hU, hU, star_sum, Finset.sum_mul_sum]
  rw [L, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [ov, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_mul']
  ring

omit [DecidableEq α] [DecidableEq β] in
/-- **From a start `u ⊗ φ`**: the weight of a pair is `u x · conj u x'` times the field's overlap. -/
theorem shows_joint_product (W : Matrix α α ℂ) (V : α → Matrix β β ℂ) (u : α → ℂ) (φ : β → ℂ)
    (a a' : α) :
    shows (joint W V *ᵥ fun p => u p.1 * φ p.2) a a' =
      ∑ x, ∑ x', W a x * star (W a' x') * (u x * star (u x')) * ov (V x *ᵥ φ) (V x' *ᵥ φ) := by
  rw [shows_joint]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  have hf : ∀ y, fieldAt (fun p : α × β => u p.1 * φ p.2) y = u y • φ := by
    intro y; ext b; simp [fieldAt]
  rw [hf, hf, mulVec_smul, mulVec_smul]
  simp only [ov, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **A history overlaps itself fully** under a field step that keeps squares. -/
theorem overlap_self (V : Matrix β β ℂ) (hV : Vᴴ * V = 1) (φ : β → ℂ) :
    ov (V *ᵥ φ) (V *ᵥ φ) = ov φ φ := by
  have e1 : ∀ v : β → ℂ, ov v v = star v ⬝ᵥ v := by
    intro v; simp only [ov, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [e1, e1, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hV, vecMul_one]

end Joint

section Form

variable {κ : Type*} [Fintype κ]

/-- The run's form: the turn as a phase, the loss as a fall, with `c = m k`. -/
noncomputable def form (c : ℝ) (R C : Matrix κ κ ℝ) (J J' : κ → ℝ) : ℂ :=
  exp (I * ((c / 2 * turn R J J' : ℝ) : ℂ) - ((c / 4 * loss C J J' : ℝ) : ℂ))

/-- **A history with itself gives one.** -/
theorem form_self (c : ℝ) (R C : Matrix κ κ ℝ) (J : κ → ℝ) : form c R C J J = 1 := by
  simp [form, (same_history R C J).1, (same_history R C J).2]

theorem turn_swap (R : Matrix κ κ ℝ) (J J' : κ → ℝ) : turn R J' J = - turn R J J' := by
  unfold turn
  rw [add_comm J' J, ← neg_sub J J', neg_dotProduct]

theorem loss_swap (C : Matrix κ κ ℝ) (J J' : κ → ℝ) : loss C J' J = loss C J J' := by
  unfold loss
  rw [← neg_sub J J', mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- **Swapping the histories gives the complex conjugate.** -/
theorem form_swap (c : ℝ) (R C : Matrix κ κ ℝ) (J J' : κ → ℝ) :
    form c R C J' J = star (form c R C J J') := by
  unfold form
  rw [turn_swap, loss_swap, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- **Its size is the fall `exp(−(c/4) loss)`** (and its angle the turn). -/
theorem norm_form (c : ℝ) (R C : Matrix κ κ ℝ) (J J' : κ → ℝ) :
    ‖form c R C J J'‖ = Real.exp (-(c / 4 * loss C J J')) := by
  unfold form
  rw [Complex.norm_exp]
  congr 1
  simp

/-- The bodies see the turn as a pure phase: the form is the fall times `exp(i (c/2) turn)`. -/
theorem form_eq (c : ℝ) (R C : Matrix κ κ ℝ) (J J' : κ → ℝ) :
    form c R C J J' = (Real.exp (-(c / 4 * loss C J J')) : ℂ) *
      exp (I * ((c / 2 * turn R J J' : ℝ) : ℂ)) := by
  unfold form
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **At most one**, when `c ≥ 0` and `C` gives no negative square. -/
theorem norm_form_le_one (c : ℝ) (hc : 0 ≤ c) (R C : Matrix κ κ ℝ)
    (hC : ∀ v : κ → ℝ, 0 ≤ v ⬝ᵥ C *ᵥ v) (J J' : κ → ℝ) : ‖form c R C J J'‖ ≤ 1 := by
  rw [norm_form, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (by linarith) (hC _)

/-- **The exponent split**: for `C` symmetric, one part for each history and one joint part
`(c/2)·J·(C + i(R − Rᵀ))·J'`. -/
theorem form_split (c : ℝ) (R C : Matrix κ κ ℝ) (hC : Cᵀ = C) (J J' : κ → ℝ) :
    I * ((c / 2 * turn R J J' : ℝ) : ℂ) - ((c / 4 * loss C J J' : ℝ) : ℂ) =
      (I * ((c / 2 * (J ⬝ᵥ R *ᵥ J) : ℝ) : ℂ) - ((c / 4 * (J ⬝ᵥ C *ᵥ J) : ℝ) : ℂ)) +
      star (I * ((c / 2 * (J' ⬝ᵥ R *ᵥ J') : ℝ) : ℂ) - ((c / 4 * (J' ⬝ᵥ C *ᵥ J') : ℝ) : ℂ)) +
      ((c / 2 : ℝ) : ℂ) * (((J ⬝ᵥ C *ᵥ J' : ℝ) : ℂ) +
        I * ((J ⬝ᵥ R *ᵥ J' - J' ⬝ᵥ R *ᵥ J : ℝ) : ℂ)) := by
  have hs : J' ⬝ᵥ C *ᵥ J = J ⬝ᵥ C *ᵥ J' := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hC, dotProduct_comm]
  have ht : turn R J J' = J ⬝ᵥ R *ᵥ J + J ⬝ᵥ R *ᵥ J' - J' ⬝ᵥ R *ᵥ J - J' ⬝ᵥ R *ᵥ J' := by
    unfold turn
    simp only [mulVec_add, sub_dotProduct, dotProduct_add]
    ring
  have hl : loss C J J' = J ⬝ᵥ C *ᵥ J + J' ⬝ᵥ C *ᵥ J' - 2 * (J ⬝ᵥ C *ᵥ J') := by
    unfold loss
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [hs]
    ring
  rw [ht, hl]
  simp only [star_sub, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

end Form

end TopDown.Quantum.TurnLossStep
