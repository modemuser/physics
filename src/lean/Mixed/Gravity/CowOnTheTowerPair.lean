import Mathlib
import Physics.Gravity.MatterWaveInGravity
import Physics.SpaceTime.DiracOnThePair
import Mixed.Gravity.EquivalenceOnTheTowerPair

/-!
# The Colella-Overhauser-Werner phase on the model's own pair

**Records:** CRY-746
**Shows:**
- Instantiates `MatterWaveInGravity.matter_wave_in_gravity` on the model's own 16-dimensional real pair space `E := EuclideanSpace ℝ DP.P16`, with:
- `K := Matrix.toEuclideanLin DP.Kp` (the meeting generator `pairK T1`),
- `U₀ := Matrix.toEuclideanLin DP.U0` (the zero-momentum two-hand tick `Utick 1 0 1 0 1 0 = pairU (Rev * S8) (Rev * S8)`). All four hypotheses of `matter_wave_in_gravity` are discharged from theorems on the model's matrices:
- `Kp_lin_sq`: `K * K = -1`, from `DP.Kp_sq`.
- `Kp_lin_skew`: `∀ v w, ⟪K v, w⟫ = -⟪v, K w⟫`, from `RM.pairK_transpose T1` (`Kpᵀ = -Kp`) and `Matrix.toEuclideanLin_conjTranspose_eq_adjoint`.
**Does not show:**
- `hμ : 0 ≤ μ`, `hΦ₁ : 0 ≤ Φ₁`, `hΦ₂ : 0 ≤ Φ₂`, `hgh : Φ₂ - Φ₁ = g * h` (uniform gravitational field in the weak-field regime `Φ ≥ 0`), `hn : l₁.length = l₂.length`;
- The dealing hypotheses `h₁ : (l₁.count true : ℝ) = N Φ₁ * l₁.length` and `h₂ : (l₂.count true : ℝ) = N Φ₂ * l₂.length` (the meeting acts only at advancing events, exact dealing at the clock `N(Φ)` of the two working rules `TR.N`, `TR.alpha`, `TR.omega`);
- Bodies at rest on each arm (`k = 0`, so `U(0) = DP.U0 = DP.Utick 1 0 1 0 1 0`).
- That the meeting acts only at advancing events, exact dealing, or `q = N(Φ)` (`ThreeFamiliesOneClock` and `MatterWaveInGravity` NOT-shown lists);
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.CowOnTheTowerPair

open Matrix Real
open Physics.SpaceTime.CombinedTick
open Physics.Matter.RightHandIsBackward
open Physics.Matter.RealMeeting
open Physics.SpaceTime.DiracOnThePair
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Masses.ThreeFamiliesOneClock
open Physics.Gravity.MatterWaveInGravity
open Mixed.Gravity.EquivalenceOnTheTowerPair

noncomputable section

private theorem toE_mul {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A * Matrix.toEuclideanLin B := by
  change Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ _ _ A B

private theorem toE_one {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix.toEuclideanLin (1 : Matrix n n ℝ) = (1 : Module.End ℝ (EuclideanSpace ℝ n)) := by
  change Matrix.toEuclideanLin (1 : Matrix n n ℝ) = LinearMap.id
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]

private theorem conjTranspose_eq_transpose_real {n : Type*} (A : Matrix n n ℝ) : Aᴴ = Aᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

/-- `K² = -1` for `K := Matrix.toEuclideanLin DP.Kp` on `EuclideanSpace ℝ DP.P16`. -/
theorem Kp_lin_sq :
    Matrix.toEuclideanLin Kp * Matrix.toEuclideanLin Kp =
      (-1 : Module.End ℝ (EuclideanSpace ℝ P16)) := by
  rw [← toE_mul, Kp_sq, map_neg, toE_one]

/-- `K` is skew-adjoint on `EuclideanSpace ℝ DP.P16`, from `Kpᵀ = -Kp`. -/
theorem Kp_lin_skew :
    ∀ v w : EuclideanSpace ℝ P16,
      inner ℝ (Matrix.toEuclideanLin Kp v) w = - inner ℝ v (Matrix.toEuclideanLin Kp w) := by
  intro v w
  have hadj : (Matrix.toEuclideanLin Kp).adjoint = -Matrix.toEuclideanLin Kp := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_real]
    have ht : Kpᵀ = -Kp := pairK_transpose T1
    rw [ht, map_neg]
  rw [← LinearMap.adjoint_inner_right (Matrix.toEuclideanLin Kp) v w, hadj,
    LinearMap.neg_apply, inner_neg_right]

/-- `K` and `U₀` commute as operators on `EuclideanSpace ℝ DP.P16`. -/
theorem Kp_lin_comm_U0_lin :
    Matrix.toEuclideanLin Kp * Matrix.toEuclideanLin U0 =
      Matrix.toEuclideanLin U0 * Matrix.toEuclideanLin Kp := by
  rw [← toE_mul, ← toE_mul, Kp_mul_U0]

/-- `DP.U0` is orthogonal: `U0ᵀ * U0 = 1`. -/
theorem U0_orth : U0ᵀ * U0 = 1 := by
  have hRS : (Rev * S8)ᵀ * (Rev * S8) = 1 := by
    rw [Rev_S8_transpose]
    calc (Rev * S8) * (Rev * S8)
        = Rev * (S8 * Rev) * S8 := by simp only [Matrix.mul_assoc]
      _ = Rev * (Rev * S8) * S8 := by rw [Rev_mul_S8]
      _ = (Rev * Rev) * (S8 * S8) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Rev_sq, S8_sq, Matrix.mul_one]
  exact pairU_orth (Rev * S8) (Rev * S8) hRS hRS

/-- `U₀ := Matrix.toEuclideanLin DP.U0` is an isometry on `EuclideanSpace ℝ DP.P16`. -/
theorem U0_lin_isometry :
    ∀ u : EuclideanSpace ℝ P16, ‖Matrix.toEuclideanLin U0 u‖ = ‖u‖ := by
  intro u
  have hadj : (Matrix.toEuclideanLin U0).adjoint * Matrix.toEuclideanLin U0 = 1 := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_real,
      ← toE_mul, U0_orth, toE_one]
  have hsq : ‖Matrix.toEuclideanLin U0 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_right (Matrix.toEuclideanLin U0)]
    have hcomp : (Matrix.toEuclideanLin U0).adjoint (Matrix.toEuclideanLin U0 u) = u := by
      have := congrArg (fun f : Module.End ℝ (EuclideanSpace ℝ P16) => f u) hadj
      simpa using this
    rw [hcomp]
  have h1 : 0 ≤ ‖Matrix.toEuclideanLin U0 u‖ := norm_nonneg _
  have h2 : 0 ≤ ‖u‖ := norm_nonneg _
  nlinarith

/-- **The Colella-Overhauser-Werner phase on the tower's own pair** (`cow_on_the_tower_pair`).

Instantiates `MatterWaveInGravity.matter_wave_in_gravity` on `E := EuclideanSpace ℝ DP.P16` with
the tower's own meeting generator `K := Matrix.toEuclideanLin DP.Kp` and zero-momentum two-hand
tick `U₀ := Matrix.toEuclideanLin DP.U0` (`= Matrix.toEuclideanLin (DP.Utick 1 0 1 0 1 0)`),
discharging `K² = -1`, skew-adjointness of `K`, `[K, U₀] = 0`, and `U₀` isometric from theorems
on `DP.Kp` and `DP.U0`. -/
theorem cow_on_the_tower_pair {μ : ℝ} (hμ : 0 ≤ μ) {Φ₁ Φ₂ g h : ℝ}
    (hΦ₁ : 0 ≤ Φ₁) (hΦ₂ : 0 ≤ Φ₂) (hgh : Φ₂ - Φ₁ = g * h) (l₁ l₂ : List Bool)
    (hn : l₁.length = l₂.length)
    (h₁ : (l₁.count true : ℝ) = N Φ₁ * l₁.length)
    (h₂ : (l₂.count true : ℝ) = N Φ₂ * l₂.length) :
    let K : Module.End ℝ (EuclideanSpace ℝ P16) := Matrix.toEuclideanLin Kp
    let U₀ : Module.End ℝ (EuclideanSpace ℝ P16) := Matrix.toEuclideanLin U0
    word K U₀ μ l₁ = rot K (cowPhase μ l₁.length Φ₁ Φ₂) * word K U₀ μ l₂
    ∧ (∀ v : EuclideanSpace ℝ P16,
        ‖(word K U₀ μ l₁ + word K U₀ μ l₂) v‖ ^ 2
          = 2 * ‖v‖ ^ 2 * (1 + Real.cos (cowPhase μ l₁.length Φ₁ Φ₂)))
    ∧ |cowPhase μ l₁.length Φ₁ Φ₂ - μ * g * h * l₁.length|
        ≤ μ * l₁.length * ((Φ₁ ^ 2 + Φ₂ ^ 2) / 2)
    ∧ (μ ≠ 0 → l₁.length ≠ 0 → N Φ₁ ≠ N Φ₂ → ∀ σi σj : ℝ, σj ≠ 0 →
        cowPhase (μ * σi) l₁.length Φ₁ Φ₂ / cowPhase (μ * σj) l₁.length Φ₁ Φ₂ = σi / σj) :=
  matter_wave_in_gravity (Matrix.toEuclideanLin Kp) (Matrix.toEuclideanLin U0)
    Kp_lin_sq Kp_lin_skew Kp_lin_comm_U0_lin U0_lin_isometry hμ hΦ₁ hΦ₂ hgh l₁ l₂ hn h₁ h₂

end

end Mixed.Gravity.CowOnTheTowerPair

#print axioms Mixed.Gravity.CowOnTheTowerPair.cow_on_the_tower_pair
