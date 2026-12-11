import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Physics.Counts.ThreeCoordinates
import Physics.Stack.CoilReturnsOneFrameOn

/-!
# TheCoil

**Records:** CRY-1315
**Shows:**
- Proves the main results (helix_injective, helix_proj_on_circle, helix_proj_surjective, helix_proj_fibre, exp_eq_exp_iff_add_two_pi_I, stack_proj_forgets_frame, day_acts_as_screw, thirty_turns_screw) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheCoil

open Real Complex
open Physics.Stack.Nine (ofPair wOf frameOf ext9 ofPair_inj wOf_ofPair frameOf_ofPair)
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.DayOutFromHub (turn9c)
open Physics.Tick.DayClosedForm (Tvec)
open Physics.Stack.TurnHoldsOneHop
open Physics.Stack.CoilReturnsOneFrameOn

/-! ## 1. The geometric helix covering the unit circle -/

noncomputable def helix (t : ℝ) : ℝ × ℝ × ℝ := (Real.cos t, Real.sin t, t)

def projCircle (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (p.1, p.2.1)

theorem helix_injective : Function.Injective helix := by
  intro t₁ t₂ h
  exact (Prod.mk.inj (Prod.mk.inj h).2).2

/-- The helix `{(cos t, sin t, t)}` is in bijection with `ℝ`. -/
noncomputable def helixEquiv : ℝ ≃ Set.range helix :=
  Equiv.ofInjective helix helix_injective

theorem helix_proj_on_circle (t : ℝ) :
    (projCircle (helix t)).1 ^ 2 + (projCircle (helix t)).2 ^ 2 = 1 := by
  simp [projCircle, helix, Real.cos_sq_add_sin_sq]

theorem helix_proj_surjective (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ t : ℝ, projCircle (helix t) = (x, y) := by
  set z : ℂ := ⟨x, y⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      simpa [sq] using hxy
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  refine ⟨Complex.arg z, ?_⟩
  have hcos := Complex.cos_arg hz_ne
  have hsin := Complex.sin_arg z
  rw [hz_norm, div_one] at hcos hsin
  simp only [projCircle, helix]
  ext <;> simp [hcos, hsin, z]

theorem helix_proj_fibre (t₁ t₂ : ℝ) :
    projCircle (helix t₁) = projCircle (helix t₂) ↔ ∃ k : ℤ, t₁ = t₂ + 2 * ↑k * Real.pi := by
  simp only [projCircle, helix, Prod.mk.injEq]
  constructor
  · rintro ⟨hcos, hsin⟩
    have hexp : Complex.exp (↑t₁ * I) = Complex.exp (↑t₂ * I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have him : (↑t₁ * I).im = (↑t₂ * I + ↑k * (2 * ↑Real.pi * I)).im := congrArg Complex.im hk
    simp at him
    linarith
  · rintro ⟨k, rfl⟩
    have h2pi : t₂ + 2 * ↑k * Real.pi = t₂ + ↑k * (2 * Real.pi) := by ring
    rw [h2pi, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩

/-! ## 2. Complex exponential on the fundamental strip -/

theorem exp_eq_exp_iff_add_two_pi_I (w₁ w₂ : ℂ) :
    Complex.exp w₁ = Complex.exp w₂ ↔ ∃ k : ℤ, w₁ = w₂ + 2 * ↑k * ↑Real.pi * I := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩ <;> linear_combination hk

/-- Fundamental strip `{w ∈ ℂ : -π < Im w ≤ π}` in bijection with `ℂ \ {0}` via `exp`. -/
noncomputable def expStripEquiv :
    {w : ℂ // -Real.pi < w.im ∧ w.im ≤ Real.pi} ≃ {z : ℂ // z ≠ 0} where
  toFun w := ⟨Complex.exp w.1, Complex.exp_ne_zero w.1⟩
  invFun z := ⟨Complex.log z.1, Complex.neg_pi_lt_log_im z.1, Complex.log_im_le_pi z.1⟩
  left_inv w := by
    ext1
    exact Complex.log_exp w.2.1 w.2.2
  right_inv z := by
    ext1
    exact Complex.exp_log z.2

/-! ## 3. The E9 stack coil (`CRY-830`, `CRY-835`) -/

/-- Bijection between pairs `(α, n)` (E8 vector, frame `n`) and E9 stack vectors. -/
def stackRootEquiv : V × ℤ ≃ (Fin 9 → ℤ) where
  toFun p := ofPair p.1 p.2
  invFun x := (wOf x, frameOf x)
  left_inv p := by ext <;> simp [wOf_ofPair, frameOf_ofPair]
  right_inv x := ext9 (wOf_ofPair (wOf x) (frameOf x)) (frameOf_ofPair (wOf x) (frameOf x))

theorem stack_proj_forgets_frame (α : V) (n : ℤ) :
    wOf (ofPair α n) = α :=
  wOf_ofPair α n

/-- The day acts on the E9 coil as a screw: for every E8 root `α ∈ rl` with `f = pairD Tvec α ≠ 0`,
`r = 30 / gcd(|f|, 30)` ticks return `α` to itself while shifting the frame by `∓ f / gcd(|f|, 30)`. -/
theorem day_acts_as_screw :
    ∀ α ∈ rl, pairD Tvec α ≠ 0 →
      let f := pairD Tvec α
      let k_rep := Nat.gcd f.natAbs 30
      let r := ringLen α
      (r = 30 / k_rep ∧ 1 ≤ r ∧ r ∣ 30) ∧
      (∀ n : ℤ,
        turn9c^[r] (ofPair α n) = ofPair α (n - f / (k_rep : ℤ)) ∧
        turnBack^[r] (ofPair α n) = ofPair α (n + f / (k_rep : ℤ))) := by
  intro α hα hf
  obtain ⟨h1, _, h3⟩ := coil_returns_one_frame_on α hα hf
  exact ⟨h1, h3⟩

/-- Full 30-tick day shifts every root `(α, n)` along the coil by `∓ pairD Tvec α` frames. -/
theorem thirty_turns_screw (α : V) (n : ℤ) :
    turn9c^[30] (ofPair α n) = ofPair α (n - pairD Tvec α) :=
  Physics.Stack.TurnHoldsOneHop.thirty_turns_frames α n

#print axioms helix_injective
#print axioms helixEquiv
#print axioms helix_proj_on_circle
#print axioms helix_proj_surjective
#print axioms helix_proj_fibre
#print axioms exp_eq_exp_iff_add_two_pi_I
#print axioms expStripEquiv
#print axioms stackRootEquiv
#print axioms stack_proj_forgets_frame
#print axioms day_acts_as_screw
#print axioms thirty_turns_screw

end Physics.Stack.TheCoil
