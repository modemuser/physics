import TopDown.Quantum.DiracInField

/-!
# Heisenberg on the lattice (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-015, QUA-016
**Shows:**
- Formalises top-down statements including shift_commutator, robertson, lattice_uncertainty, position_step.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.Heisenberg

open TopDown.Quantum.DiracInField

section Shift

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The shift along a line: what was at `n − 1` is at `n`. -/
def shift (ψ : ℤ → M) : ℤ → M := fun n => ψ (n - 1)
/-- The shift undone. -/
def shiftInv (ψ : ℤ → M) : ℤ → M := fun n => ψ (n + 1)
/-- The position: multiply by the number of the site. -/
def pos (ψ : ℤ → M) : ℤ → M := fun n => (n : ℝ) • ψ n

/-- **Position and shift**: `x·S − S·x = S` and `x·S⁻¹ − S⁻¹·x = −S⁻¹`. -/
theorem shift_commutator (ψ : ℤ → M) :
    pos (shift ψ) - shift (pos ψ) = shift ψ
      ∧ pos (shiftInv ψ) - shiftInv (pos ψ) = -shiftInv ψ := by
  constructor <;> funext n
  · simp only [pos, shift, Pi.sub_apply]
    rw [← sub_smul]
    push_cast
    rw [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, one_smul]
  · simp only [pos, shiftInv, Pi.sub_apply, Pi.neg_apply]
    rw [← sub_smul]
    push_cast
    rw [show (n : ℝ) - ((n : ℝ) + 1) = -1 by ring, neg_one_smul]

end Shift

section Robertson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **The relation of two spreads.** For `A` symmetric and `K` antisymmetric,
`|⟨ψ, (A·K − K·A) ψ⟩| ≤ 2·‖A ψ‖·‖K ψ‖`. -/
theorem robertson (A K : E →ₗ[ℝ] E) (hA : ∀ ψ φ, ⟪A ψ, φ⟫ = ⟪ψ, A φ⟫)
    (hK : ∀ ψ φ, ⟪K ψ, φ⟫ = -⟪ψ, K φ⟫) (ψ : E) :
    |⟪ψ, A (K ψ) - K (A ψ)⟫| ≤ 2 * (‖A ψ‖ * ‖K ψ‖) := by
  have h1 : ⟪ψ, A (K ψ)⟫ = ⟪A ψ, K ψ⟫ := (hA ψ (K ψ)).symm
  have h2 : ⟪ψ, K (A ψ)⟫ = -⟪A ψ, K ψ⟫ := by
    have := hK ψ (A ψ)
    rw [real_inner_comm] at this
    linarith [real_inner_comm (K ψ) (A ψ)]
  rw [inner_sub_right, h1, h2, sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)

/-- **Heisenberg on the lattice.** Let `x` be symmetric, let `S⁻¹` be the adjoint of `S`, and let
`x·S − S·x = S`, `x·S⁻¹ − S⁻¹·x = −S⁻¹`. Then for every state `ψ` and every number `a`,
`|⟨ψ, (S + S⁻¹) ψ⟩| ≤ 2·‖(x − a) ψ‖·‖(S − S⁻¹) ψ‖`. -/
theorem lattice_uncertainty (x S S' : E →ₗ[ℝ] E) (hx : ∀ ψ φ, ⟪x ψ, φ⟫ = ⟪ψ, x φ⟫)
    (hS : ∀ ψ φ, ⟪S ψ, φ⟫ = ⟪ψ, S' φ⟫) (c1 : ∀ ψ, x (S ψ) - S (x ψ) = S ψ)
    (c2 : ∀ ψ, x (S' ψ) - S' (x ψ) = -S' ψ) (a : ℝ) (ψ : E) :
    |⟪ψ, S ψ + S' ψ⟫| ≤ 2 * (‖x ψ - a • ψ‖ * ‖S ψ - S' ψ‖) := by
  have hS' : ∀ ψ φ, ⟪S' ψ, φ⟫ = ⟪ψ, S φ⟫ := fun ψ φ => by
    rw [real_inner_comm, ← hS, real_inner_comm]
  have h := robertson (x - a • (LinearMap.id : E →ₗ[ℝ] E)) (S - S')
    (fun ψ φ => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, hx]
      simp)
    (fun ψ φ => by
      simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, hS, hS']
      ring) ψ
  have e : (x - a • (LinearMap.id : E →ₗ[ℝ] E)) ((S - S') ψ)
      - (S - S') ((x - a • (LinearMap.id : E →ₗ[ℝ] E)) ψ) = S ψ + S' ψ := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul]
    have e1 := c1 ψ
    have e2 := c2 ψ
    calc x (S ψ) - a • S ψ - (x (S' ψ) - a • S' ψ) - (S (x ψ) - S' (x ψ) - a • (S ψ - S' ψ))
        = (x (S ψ) - S (x ψ)) - (x (S' ψ) - S' (x ψ)) := by rw [smul_sub]; abel
      _ = S ψ + S' ψ := by rw [e1, e2]; abel
  rw [e] at h
  simpa using h

end Robertson

end TopDown.Quantum.Heisenberg

namespace TopDown.Quantum.DiracInField.Field

variable {R : Type*} [Ring R] (G : Field R)

/-- **How far a body goes in a step does not depend on the field.** If the position `x` passes the
turns at the sites and the numbers at the sites, then a step changes it by `S⁻¹·(x·S − S·x)`:
the change of position by the move alone. -/
theorem position_step (x : R) (h0 : x * G.c0 = G.c0 * x) (hm : x * G.cm = G.cm * x)
    (hd : x * G.cd = G.cd * x) (hY : x * G.Y = G.Y * x) (hX : x * G.X = G.X * x) :
    G.W' * x * G.W - x = G.S' * (x * G.S - G.S * x) := by
  have hF : x * G.F = G.F * x := by
    unfold F
    rw [mul_add, mul_add, add_mul, add_mul, h0, ← mul_assoc, hm, mul_assoc, hY, ← mul_assoc,
      ← mul_assoc, hd, mul_assoc G.cd, hX, ← mul_assoc]
  calc G.W' * x * G.W - x = G.S' * (G.Ft * (x * G.F)) * G.S - x := by
        unfold W W'; noncomm_ring
    _ = G.S' * ((G.Ft * G.F) * x) * G.S - x := by rw [hF]; noncomm_ring
    _ = G.S' * x * G.S - G.S' * G.S * x := by rw [G.Ft_F, G.S'S]; noncomm_ring
    _ = G.S' * (x * G.S - G.S * x) := by noncomm_ring

end TopDown.Quantum.DiracInField.Field
