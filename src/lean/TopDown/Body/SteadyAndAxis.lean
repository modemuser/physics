import Mathlib
import TopDown.Body.MassOnNetWave
import TopDown.Dynamics.Body.MassLaw

/-!
# Three boxes: the steady phase (STA-038), the walk on an axis (BOD-015), a wave for each root (BOD-016) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-015, BOD-016, STA-038
**Shows:**
- Formalises top-down statements including mode_solves_iff, evolve_eigen, phase_same, phase_same_two_places, steady_phase, wave_eigen.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- A step by hand and put in: that the field of the redshift is such a time-independent rule and that its ticks are counted in far ticks.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.SteadyAndAxis

open Complex TopDown.Body.MassOnNet TopDown.Body.MassOnNetWave

/-! ## Part 1: a steady rule keeps one phase a step at every place -/

section Steady

variable {P : Type*}

/-- **A mode `z^t · φ` solves a time-independent linear rule exactly when `φ` is an eigenstate.** -/
theorem mode_solves_iff (R : (P → ℂ) →ₗ[ℂ] (P → ℂ)) (z : ℂ) (φ : P → ℂ) :
    (∀ t : ℕ, (fun x => z ^ (t + 1) * φ x) = R (fun x => z ^ t * φ x)) ↔ R φ = z • φ := by
  constructor
  · intro h
    have h0 := h 0
    simp only [pow_zero, one_mul, zero_add, pow_one] at h0
    exact h0.symm
  · intro h t
    have e1 : (fun x => z ^ t * φ x) = z ^ t • φ := rfl
    rw [e1, map_smul, h, smul_smul]
    funext x
    simp [pow_succ, mul_comm]

/-- **A state that starts at an eigenstate stays a mode**: `ψ (t+1) = R (ψ t)`, `R φ = z·φ`,
`ψ 0 = φ` give `ψ t = z^t · φ`. -/
theorem evolve_eigen (R : (P → ℂ) →ₗ[ℂ] (P → ℂ)) (z : ℂ) (φ : P → ℂ) (hφ : R φ = z • φ)
    (ψ : ℕ → P → ℂ) (h0 : ψ 0 = φ) (hψ : ∀ t, ψ (t + 1) = R (ψ t)) :
    ∀ t x, ψ t x = z ^ t * φ x := by
  have key : ∀ t, ψ t = z ^ t • φ := by
    intro t
    induction t with
    | zero => simp [h0]
    | succ n ih => rw [hψ, ih, map_smul, hφ, smul_smul, pow_succ, mul_comm]
  intro t x
  rw [key t]; rfl

/-- **The phase a step is the same at every place**: for a mode, `ψ (t+1) x / ψ t x = z` at every
place where the mode is not nothing, and every tick (with `z ≠ 0`). -/
theorem phase_same (z : ℂ) (hz : z ≠ 0) (φ : P → ℂ) (ψ : ℕ → P → ℂ)
    (hψ : ∀ t x, ψ t x = z ^ t * φ x) (t : ℕ) (x : P) (hx : φ x ≠ 0) :
    ψ (t + 1) x / ψ t x = z := by
  rw [hψ, hψ, pow_succ]
  have : z ^ t ≠ 0 := pow_ne_zero _ hz
  field_simp

/-- **Both ends of a path read the same phase a step.** -/
theorem phase_same_two_places (z : ℂ) (hz : z ≠ 0) (φ : P → ℂ) (ψ : ℕ → P → ℂ)
    (hψ : ∀ t x, ψ t x = z ^ t * φ x) (t : ℕ) (a b : P) (ha : φ a ≠ 0) (hb : φ b ≠ 0) :
    ψ (t + 1) a / ψ t a = ψ (t + 1) b / ψ t b := by
  rw [phase_same z hz φ ψ hψ t a ha, phase_same z hz φ ψ hψ t b hb]

/-- **The whole statement**: a time-independent linear rule, a state that starts at an eigenstate
with eigenvalue `z ≠ 0`: at every tick, and at two places where the mode is not nothing, the phase
a step is `z`. -/
theorem steady_phase (R : (P → ℂ) →ₗ[ℂ] (P → ℂ)) (z : ℂ) (hz : z ≠ 0) (φ : P → ℂ)
    (hφ : R φ = z • φ) (ψ : ℕ → P → ℂ) (h0 : ψ 0 = φ) (hψ : ∀ t, ψ (t + 1) = R (ψ t))
    (t : ℕ) (a b : P) (ha : φ a ≠ 0) (hb : φ b ≠ 0) :
    ψ (t + 1) a / ψ t a = z ∧ ψ (t + 1) b / ψ t b = z :=
  ⟨phase_same z hz φ ψ (evolve_eigen R z φ hφ ψ h0 hψ) t a ha,
   phase_same z hz φ ψ (evolve_eigen R z φ hφ ψ h0 hψ) t b hb⟩

end Steady

/-! ## The step on the amounts of a plane wave (any net) -/

section Net

variable {P κ : Type*} [Fintype κ]

/-- The step on the amounts `A` of a plane wave: what arrived on the other end of the line is
turned, and goes across the link, which multiplies by the hop factor of the link it came back on. -/
noncomputable def stepAmp (q θ : ℝ) (op : κ → κ) (w : κ → ℂ) (A : κ → ℂ) (e : κ) : ℂ :=
  w (op e) * turned q θ A (op e)

/-- **A plane wave that obeys the rule is an own vector of the step on amounts**: `z·A = stepAmp A`. -/
theorem wave_eigen (q θ : ℝ) (step : P → κ → P) (op : κ → κ)
    (hback : ∀ x e, step (step x e) (op e) = x)
    (A : κ → ℂ) (z : ℂ) (φ : P → ℂ) (w : κ → ℂ) (hφ : ∀ x e, φ (step x e) = w e * φ x)
    (x : P) (hx : φ x ≠ 0) (hr : ObeysRuleAt q θ step op (planeWave A z φ) x) (e : κ) :
    z * A e = stepAmp q θ op w A e := by
  have h := wave_link q θ step op A z φ w hφ x hx hr e
  have hw := hop_back step op hback φ w hφ x hx e
  have h' : z * w e * A e = turned q θ A (op e) := h
  unfold stepAmp
  rw [← h']
  linear_combination (z * A e) * (-hw)

/-- **The link equations give the rule at every place.** If `A` solves, link by link,
`z·w e·A e = turned A (op e)`, then the plane wave `A e · z^t · φ x` obeys the rule at every place
(the converse of `wave_link`). -/
theorem wave_of_link (q θ : ℝ) (step : P → κ → P) (op : κ → κ) (A : κ → ℂ) (z : ℂ) (φ : P → ℂ)
    (w : κ → ℂ) (hφ : ∀ x e, φ (step x e) = w e * φ x)
    (hl : ∀ e, z * w e * A e = turned q θ A (op e)) (x : P) :
    ObeysRuleAt q θ step op (planeWave A z φ) x := by
  intro t e
  have h : z * w e * A e = ((2 * Real.cos θ / q : ℝ) : ℂ) * ∑ f, A f - exp (θ * I) * A (op e) :=
    hl e
  have hs : ∑ f, planeWave A z φ f x t = (∑ f, A f) * (z ^ t * φ x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun f _ => by simp only [planeWave]; ring)
  simp only [turned]
  rw [hs]
  simp only [planeWave, hφ]
  linear_combination (z ^ t * φ x) * h

end Net

/-! ## Part 2 (BOD-015): the eight links along an axis -/

section Axis

/-- The eight links: sign vectors. -/
abbrev Link8 := Bool × Bool × Bool

/-- The other end of the line: all three signs flipped. -/
def op8 (e : Link8) : Link8 := (!e.1, !e.2.1, !e.2.2)

theorem op8_op8 (e : Link8) : op8 (op8 e) = e := by
  obtain ⟨a, b, c⟩ := e; simp [op8]

/-- The sign of a link along the axis, as a number. -/
def sg (b : Bool) : ℂ := if b then 1 else -1

/-- The hop factor along the first axis at the momentum `k`: `e^{± i k}` by the sign of the link. -/
noncomputable def w8 (k : ℝ) (e : Link8) : ℂ := exp (sg e.1 * k * I)

theorem w8_op (k : ℝ) (e : Link8) : w8 k (op8 e) * w8 k e = 1 := by
  obtain ⟨a, b, c⟩ := e
  cases a <;> simp [w8, op8, sg, ← Complex.exp_add]

theorem w8_eq (k : ℝ) (e : Link8) : w8 k e = (Real.cos k : ℂ) + sg e.1 * (Real.sin k : ℂ) * I := by
  obtain ⟨a, b, c⟩ := e
  have h := Complex.exp_mul_I ((-k : ℝ) : ℂ)
  push_cast at h
  cases a
  · simp only [w8, sg, Bool.false_eq_true, ite_false]
    have e1 : (-1 : ℂ) * k * I = -(k : ℂ) * I := by ring
    rw [e1, h, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  · simp only [w8, sg, ite_true]
    rw [one_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring

theorem sum8_one : ∑ _e : Link8, (1 : ℂ) = 8 := by
  simp

theorem sum8_sg : ∑ e : Link8, sg e.1 = 0 := by
  simp [Fintype.sum_prod_type, sg]; norm_num

theorem card8 : (Fintype.card Link8 : ℝ) = 8 := by
  simp [Link8]

/-- The matrix on the two numbers `(c, s)`, `c` the amounts' sign-free part and `s` the part with the
sign along the axis, in the letters `c = cos k`, `s = sin k`, `U = e^{iθ}`, `V = e^{-iθ}`. -/
noncomputable def axisG (c s U V : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![c * V, -(I * s) * U; -(I * s) * V, c * U]

/-- The two coefficients after one step, for amounts `α + β·(sign along the axis)`. -/
noncomputable def axisMat (θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  axisG (Real.cos k : ℂ) (Real.sin k : ℂ) (exp (θ * I)) (exp (-(θ * I)))

private theorem eexp (θ : ℝ) : exp (θ * I) * exp (-(θ * I)) = 1 := by
  rw [← Complex.exp_add]; simp

private theorem two_cos (θ : ℝ) : 2 * (Real.cos θ : ℂ) = exp (θ * I) + exp (-(θ * I)) :=
  TopDown.Dynamics.Body.OwnValues.two_cos_exp θ

/-- **The step on an axis**: the amounts `α + β·s` (`s` the sign along the axis) go to
`α' + β'·s`, with `(α', β')` the matrix `axisMat` applied to `(α, β)`. -/
theorem axis_step (θ k : ℝ) (α₀ β₀ : ℂ) :
    ∀ e : Link8,
      stepAmp 8 θ op8 (w8 k) (fun e => α₀ + β₀ * sg e.1) e =
        (axisMat θ k 0 0 * α₀ + axisMat θ k 0 1 * β₀)
          + (axisMat θ k 1 0 * α₀ + axisMat θ k 1 1 * β₀) * sg e.1 := by
  intro e
  have hS : ∑ f : Link8, (α₀ + β₀ * sg f.1) = 8 * α₀ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum8_sg, mul_zero, add_zero]
    simp
  obtain ⟨a, b, c⟩ := e
  have h8 : ((2 * Real.cos θ / (8 : ℝ) : ℝ) : ℂ) * (8 * α₀) = (exp (θ * I) + exp (-(θ * I))) * α₀ := by
    rw [← two_cos]; push_cast; ring
  have hee := eexp θ
  unfold stepAmp turned
  rw [hS, w8_eq, h8]
  cases a <;>
  · simp only [op8, axisMat, axisG, sg, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    ring

theorem axisG_pair (c s U V : ℂ) (hUV : U * V = 1) :
    axisG c s U V = V • TopDown.Dynamics.Body.MassLaw.pair c (-(I * s)) U := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisG, TopDown.Dynamics.Body.MassLaw.pair]
  · ring
  · linear_combination (-(I * s * U)) * hUV
  · ring
  · linear_combination (-(c * U)) * hUV

theorem axisG_law (c s U V a : ℂ) (hUV : U * V = 1) (h2 : c ^ 2 + s ^ 2 = 1) (hI : I ^ 2 = -1)
    (ha : 2 * a = U + V) :
    axisG c s U V * axisG c s U V - (a * c * 2) • axisG c s U V
      + (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisG]
  · linear_combination (-(c^2*V))*ha + (s^2*U*V)*hI + (-(U*V))*h2 + (-1)*hUV
  · linear_combination (I*s*U*c)*ha
  · linear_combination (I*s*V*c)*ha
  · linear_combination (-(c^2*U))*ha + (s^2*U*V)*hI + (-(U*V))*h2 + (-1)*hUV

/-- **On the axis the walk is the parent's `pair`**, up to the common phase `e^{-iθ}`:
`axisMat = e^{-iθ} · pair (cos k) (−i·sin k) e^{iθ}`. -/
theorem axis_is_pair (θ k : ℝ) :
    axisMat θ k = exp (-(θ * I)) • TopDown.Dynamics.Body.MassLaw.pair (Real.cos k : ℂ) (-(I * Real.sin k))
      (exp (θ * I)) :=
  axisG_pair _ _ _ _ (eexp θ)

/-- **The law along the axis**: with `M = axisMat`, `M² − 2·cos θ·cos k·M + 1 = 0`. So the phases of
the step along the axis are `e^{±iE}` with `cos E = cos θ·cos k`, the mass law with `θ = D/2`. -/
theorem axis_law (θ k : ℝ) :
    axisMat θ k * axisMat θ k - (2 * (Real.cos θ : ℂ) * (Real.cos k : ℂ)) • axisMat θ k
      + (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  have h2 : (Real.cos k : ℂ) ^ 2 + (Real.sin k : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq k
  have h := axisG_law (Real.cos k : ℂ) (Real.sin k : ℂ) (exp (θ * I)) (exp (-(θ * I)))
    (Real.cos θ : ℂ) (eexp θ) h2 Complex.I_sq (two_cos θ)
  unfold axisMat
  rw [show (2 * (Real.cos θ : ℂ) * (Real.cos k : ℂ)) = (Real.cos θ : ℂ) * (Real.cos k : ℂ) * 2 by ring]
  exact h

end Axis

/-! ## Part 3 (BOD-016): a wave for each root -/

section Roots

variable {κ : Type*} [Fintype κ]

/-- **For each root with `z² ≠ u²` there are link amounts that solve the rule.** -/
theorem root_has_wave (q θ : ℝ) (hq : (Fintype.card κ : ℝ) = q) (hq0 : q ≠ 0)
    (op : κ → κ) (hop : ∀ e, op (op e) = e) (w : κ → ℂ) (hww : ∀ e, w (op e) * w e = 1)
    (z : ℂ) (hz : z ^ 2 - exp (θ * I) ^ 2 ≠ 0)
    (hlaw : z ^ 2 - (exp (θ * I) + 1 / exp (θ * I)) * ((q : ℂ)⁻¹ * ∑ e, w e) * z + 1 = 0) :
    ∃ A : κ → ℂ, ∑ f, A f = 1 ∧ ∀ e, z * w e * A e = turned q θ A (op e) := by
  set u := exp (θ * I) with hu
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  set g : ℂ := ((2 * Real.cos θ / q : ℝ) : ℂ) with hg
  set k : ℂ := g / (z ^ 2 - u ^ 2) with hk
  have hkz : k * (z ^ 2 - u ^ 2) = g := by rw [hk]; field_simp
  have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have hcos : (2 * (Real.cos θ : ℂ)) = u + 1 / u := by
    rw [TopDown.Dynamics.Body.OwnValues.two_cos_exp θ, hu, one_div, ← Complex.exp_neg]
  have hgq : g * (q : ℂ) = u + 1 / u := by
    rw [hg, ← hcos]; push_cast; field_simp
  have hswap : ∑ e, w (op e) = ∑ e, w e :=
    Fintype.sum_equiv (Function.Involutive.toPerm op hop) _ _ (fun _ => rfl)
  have hsum : ∑ f, k * (z * w (op f) - u) = k * (z * ∑ e, w e - (q : ℂ) * u) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have : ((Fintype.card κ : ℕ) : ℂ) = (q : ℂ) := by exact_mod_cast hq
    rw [this]
  have hprem : z ^ 2 - u ^ 2 = (u + 1 / u) * (z * ((q : ℂ)⁻¹ * ∑ e, w e) - u) := by
    field_simp at hlaw ⊢
    linear_combination hlaw
  have hS : ∑ f, k * (z * w (op f) - u) = 1 := by
    rw [hsum]
    have e1 : k * (z * ∑ e, w e - (q : ℂ) * u)
        = k * (q : ℂ) * (z * ((q : ℂ)⁻¹ * ∑ e, w e) - u) := by field_simp
    rw [e1]
    apply mul_right_cancel₀ hz
    linear_combination ((q : ℂ) * (z * ((q : ℂ)⁻¹ * ∑ e, w e) - u)) * hkz
      + (z * ((q : ℂ)⁻¹ * ∑ e, w e) - u) * hgq - hprem
  refine ⟨fun e => k * (z * w (op e) - u), hS, ?_⟩
  intro e
  simp only [turned]
  rw [hS, hop]
  have hw := hww e
  linear_combination (k * z ^ 2) * hw + hkz

/-- **Every solution is its sum times that one.** If `z² ≠ u²` and `A` solves the link equations
`z·w e·A e = turned A (op e)`, then `(z² − u²)·A e = g·(Σ A)·(z·w (op e) − u)`: `A` is determined
by its sum. So the solutions are a single line, and one with sum nothing is nothing. -/
theorem solutions_unique (q θ : ℝ) (op : κ → κ) (hop : ∀ e, op (op e) = e) (w : κ → ℂ)
    (hww : ∀ e, w (op e) * w e = 1) (z : ℂ) (A : κ → ℂ)
    (hl : ∀ e, z * w e * A e = turned q θ A (op e)) (e : κ) :
    (z ^ 2 - exp (θ * I) ^ 2) * A e =
      ((2 * Real.cos θ / q : ℝ) : ℂ) * (∑ f, A f) * (z * w (op e) - exp (θ * I)) := by
  have h1 : z * w e * A e = ((2 * Real.cos θ / q : ℝ) : ℂ) * ∑ f, A f - exp (θ * I) * A (op e) :=
    hl e
  have h2 : z * w (op e) * A (op e)
      = ((2 * Real.cos θ / q : ℝ) : ℂ) * ∑ f, A f - exp (θ * I) * A e := by
    have := hl (op e)
    rw [hop] at this
    exact this
  have hw := hww e
  linear_combination (z * w (op e)) * h1 - exp (θ * I) * h2 - z ^ 2 * A e * hw

/-- With `z² ≠ u²` a solution with sum nothing is nothing. -/
theorem solution_sum_zero (q θ : ℝ) (op : κ → κ) (hop : ∀ e, op (op e) = e) (w : κ → ℂ)
    (hww : ∀ e, w (op e) * w e = 1) (z : ℂ) (hz : z ^ 2 - exp (θ * I) ^ 2 ≠ 0) (A : κ → ℂ)
    (hl : ∀ e, z * w e * A e = turned q θ A (op e)) (hS : ∑ f, A f = 0) (e : κ) : A e = 0 := by
  have h := solutions_unique q θ op hop w hww z A hl e
  rw [hS, mul_zero, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hz

end Roots

end TopDown.Body.SteadyAndAxis
