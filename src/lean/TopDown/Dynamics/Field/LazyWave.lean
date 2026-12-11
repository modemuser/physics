import TopDown.Statics.Green.LazyWalkCarry

/-!
# The lazy kernel iterated as a wave (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including fixed_iff, steady_fixed, steady_stays, avgL_add, avgL_const, total_step.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Field.LazyWave

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCarry
open Finset Real

noncomputable section

/-- One tick of the wave: from the present field `cur` and the previous one `old`. -/
def waveStep (c2 : ℝ) (k : Z3 → ℝ) (cur old : Z3 → ℝ) : Z3 → ℝ :=
  fun x => 2 * cur x - old x + c2 * ((1 - k x) * avgL cur x - cur x)

/-! ## Fixed points are the steady states -/

/-- A field is a fixed point of the wave exactly when it is a steady state of the hopping walk. -/
theorem fixed_iff {c2 : ℝ} (hc : c2 ≠ 0) (k τ : Z3 → ℝ) :
    waveStep c2 k τ τ = τ ↔ ∀ x, τ x = (1 - k x) * avgL τ x := by
  constructor
  · intro h x
    have hx := congrFun h x
    unfold waveStep at hx
    have : c2 * ((1 - k x) * avgL τ x - τ x) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hc
    · linarith
  · intro h
    funext x
    unfold waveStep
    rw [← h x]
    ring

/-- Every steady state of the paper's static theory is a fixed point of the wave, for any `c²`. -/
theorem steady_fixed {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ} (hs : LazySteady k lam τ η) (c2 : ℝ) :
    waveStep c2 k τ τ = τ := by
  funext x
  unfold waveStep
  rw [← hs.ticks x]
  ring

/-- Started in a steady state, the wave stays there. -/
theorem steady_stays {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ} (hs : LazySteady k lam τ η) (c2 : ℝ)
    (f : ℕ → Z3 → ℝ) (h0 : f 0 = τ) (h1 : f 1 = τ)
    (hstep : ∀ t, f (t + 2) = waveStep c2 k (f (t + 1)) (f t)) : ∀ t, f t = τ := by
  have key : ∀ t, f t = τ ∧ f (t + 1) = τ := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1⟩
    | succ t ih => exact ⟨ih.2, by rw [hstep t, ih.1, ih.2, steady_fixed hs c2]⟩
  exact fun t => (key t).1

/-! ## Heat follows ticks: the total stays uniform -/

/-- One tick of the wave for heat: heat hops like ticks and gains what the ticks lose to matter. -/
def heatStep (c2 : ℝ) (k : Z3 → ℝ) (τcur ηcur ηold : Z3 → ℝ) : Z3 → ℝ :=
  fun x => 2 * ηcur x - ηold x + c2 * (avgL ηcur x + k x * avgL τcur x - ηcur x)

lemma avgL_add (f g : Z3 → ℝ) (x : Z3) : avgL (fun y => f y + g y) x = avgL f x + avgL g x := by
  unfold avgL
  rw [← sum_add_distrib]
  exact sum_congr rfl fun d _ => by ring

lemma avgL_const (c : ℝ) (x : Z3) : avgL (fun _ => c) x = c := by
  unfold avgL
  rw [← sum_mul]
  have h : ∑ d ∈ lsteps, wt d = 1 := by
    unfold lsteps wt
    rw [← Finset.prod_univ_sum]
    have h1 : ∑ t ∈ ({-1, 0, 1} : Finset ℤ), w1 t = 1 := by simp [w1]; norm_num
    simp [h1]
  rw [h, one_mul]

/-- **The total obeys the source-free wave**, whatever the matter does. -/
theorem total_step (c2 : ℝ) (k τ1 τ0 η1 η0 : Z3 → ℝ) (x : Z3) :
    waveStep c2 k τ1 τ0 x + heatStep c2 k τ1 η1 η0 x =
      waveStep c2 0 (fun y => τ1 y + η1 y) (fun y => τ0 y + η0 y) x := by
  unfold waveStep heatStep
  rw [avgL_add]
  simp only [Pi.zero_apply]
  ring

/-- **Ticks plus heat stay uniform.** If the total is the constant `s` at two successive ticks, it is
`s` for ever, for any matter and any `c²`. So heat is `s − ticks` and `U = (η − τ)/λ` keeps its
meaning under the wave. -/
theorem total_uniform (c2 s : ℝ) (k : Z3 → ℝ) (τ η : ℕ → Z3 → ℝ)
    (hτ : ∀ t, τ (t + 2) = waveStep c2 k (τ (t + 1)) (τ t))
    (hη : ∀ t, η (t + 2) = heatStep c2 k (τ (t + 1)) (η (t + 1)) (η t))
    (h0 : ∀ x, τ 0 x + η 0 x = s) (h1 : ∀ x, τ 1 x + η 1 x = s) :
    ∀ t x, τ t x + η t x = s := by
  have key : ∀ t, (∀ x, τ t x + η t x = s) ∧ (∀ x, τ (t + 1) x + η (t + 1) x = s) := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1⟩
    | succ t ih =>
      refine ⟨ih.2, fun x => ?_⟩
      rw [hτ t, hη t, total_step]
      have e1 : (fun y => τ (t + 1) y + η (t + 1) y) = fun _ => s := funext ih.2
      have e0 : (fun y => τ t y + η t y) = fun _ => s := funext ih.1
      rw [e1, e0]
      unfold waveStep
      rw [avgL_const]
      simp only [Pi.zero_apply]
      ring
  exact fun t => (key t).1

/-! ## Labels follow the field (the vector part) -/

lemma avgL_smul (c : ℝ) (f : Z3 → ℝ) (x : Z3) : avgL (fun y => c * f y) x = c * avgL f x := by
  unfold avgL
  rw [mul_sum]
  exact sum_congr rfl fun d _ => by ring

/-- The wave step is linear: scaling both fields scales the result. -/
lemma waveStep_smul (c2 v : ℝ) (k f g : Z3 → ℝ) (x : Z3) :
    waveStep c2 k (fun y => v * f y) (fun y => v * g y) x = v * waveStep c2 k f g x := by
  unfold waveStep
  rw [avgL_smul]
  ring

/-- **Labels of uniformly moving matter, carried by the wave.** Let `E` obey the wave with a source
`s t` (any matter `k`, any `c²`), and let `W` obey the same wave with the source `v · s t`: every
unit of source is stamped with the velocity component `v` of the matter that made it (Stage 9's
label). If they start in proportion, then `W = v · E` at every tick and every cell. So the label
field of matter moving at constant velocity is its potential times its velocity, retardation
included: the wave form of `labels_follow_heat`. -/
theorem labels_follow_wave (c2 v : ℝ) (k : Z3 → ℝ) (E W s : ℕ → Z3 → ℝ)
    (hE : ∀ t x, E (t + 2) x = waveStep c2 k (E (t + 1)) (E t) x + s t x)
    (hW : ∀ t x, W (t + 2) x = waveStep c2 k (W (t + 1)) (W t) x + v * s t x)
    (h0 : ∀ x, W 0 x = v * E 0 x) (h1 : ∀ x, W 1 x = v * E 1 x) :
    ∀ t x, W t x = v * E t x := by
  have key : ∀ t, (∀ x, W t x = v * E t x) ∧ (∀ x, W (t + 1) x = v * E (t + 1) x) := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1⟩
    | succ t ih =>
      refine ⟨ih.2, fun x => ?_⟩
      rw [hW t x, hE t x, funext ih.2, funext ih.1, waveStep_smul]
      ring
  exact fun t => (key t).1

/-! ## Plane waves -/

/-- `k·x` for a wave vector `k` and a cell `x`. -/
def dot (k : Fin 3 → ℝ) (x : Z3) : ℝ := ∑ j, k j * (x j : ℝ)

lemma dot_add (k : Fin 3 → ℝ) (x d : Z3) : dot k (x + d) = dot k x + dot k d := by
  unfold dot
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have : ((x + d) j : ℤ) = x j + d j := rfl
  rw [this]; push_cast; ring

/-- The kernel's symbol `∏ᵢ cos²(kᵢ/2)`. -/
def sym (k : Fin 3 → ℝ) : ℝ := ∏ j, Real.cos (k j / 2) ^ 2

lemma sym_nonneg (k : Fin 3 → ℝ) : 0 ≤ sym k := prod_nonneg fun _ _ => sq_nonneg _

lemma sym_le_one (k : Fin 3 → ℝ) : sym k ≤ 1 := by
  unfold sym
  rw [Fin.prod_univ_three]
  have a0 := Real.cos_sq_le_one (k 0 / 2)
  have a1 := Real.cos_sq_le_one (k 1 / 2)
  have a2 := Real.cos_sq_le_one (k 2 / 2)
  have b0 := sq_nonneg (Real.cos (k 0 / 2))
  have b1 := sq_nonneg (Real.cos (k 1 / 2))
  calc Real.cos (k 0 / 2) ^ 2 * Real.cos (k 1 / 2) ^ 2 * Real.cos (k 2 / 2) ^ 2
      ≤ 1 * 1 * 1 := by gcongr
    _ = 1 := by ring

/-- One axis of the kernel acting on `e^{iκt}`. -/
lemma axis_symbol (κ : ℝ) :
    ∑ t ∈ ({-1, 0, 1} : Finset ℤ), (w1 t : ℂ) * Complex.exp ((κ * (t : ℝ) : ℝ) * Complex.I) =
      ((Real.cos (κ / 2) ^ 2 : ℝ) : ℂ) := by
  have hcos : Real.cos (κ / 2) ^ 2 = 1 / 2 + Real.cos κ / 2 := by
    rw [Real.cos_sq]; congr 2; ring
  rw [hcos]
  have h1 : (w1 (-1) : ℝ) = 1 / 4 := by norm_num [w1]
  have h2 : (w1 0 : ℝ) = 1 / 2 := by norm_num [w1]
  have h3 : (w1 1 : ℝ) = 1 / 4 := by norm_num [w1]
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, h1, h2, h3]
  apply Complex.ext
  · simp [Complex.exp_re, Complex.exp_im, Complex.cos_ofReal_re]
    try ring
  · simp [Complex.exp_re, Complex.exp_im]

/-- The kernel acting on `e^{ik·d}`, summed over the 27 hops. -/
lemma kernel_symbol (k : Fin 3 → ℝ) :
    ∑ d ∈ lsteps, (wt d : ℂ) * Complex.exp ((dot k d : ℝ) * Complex.I) = ((sym k : ℝ) : ℂ) := by
  have key : ∀ d : Z3, (wt d : ℂ) * Complex.exp ((dot k d : ℝ) * Complex.I) =
      ∏ j, ((w1 (d j) : ℂ) * Complex.exp ((k j * (d j : ℝ) : ℝ) * Complex.I)) := by
    intro d
    rw [prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    · unfold wt; push_cast; rfl
    · congr 1
      unfold dot
      push_cast
      rw [sum_mul]
  simp_rw [key]
  unfold lsteps
  rw [← Finset.prod_univ_sum (fun _ => ({-1, 0, 1} : Finset ℤ))
    (fun j t => (w1 t : ℂ) * Complex.exp ((k j * (t : ℝ) : ℝ) * Complex.I))]
  simp_rw [axis_symbol]
  unfold sym
  push_cast
  rfl

/-- **Plane waves are eigenfunctions of the kernel.** -/
theorem avgL_plane (k : Fin 3 → ℝ) (α : ℝ) (x : Z3) :
    avgL (fun y => Real.cos (dot k y + α)) x = sym k * Real.cos (dot k x + α) := by
  unfold avgL
  have hterm : ∀ d : Z3, wt d * Real.cos (dot k (x + d) + α) =
      (Complex.exp (((dot k x + α : ℝ)) * Complex.I) *
        ((wt d : ℂ) * Complex.exp ((dot k d : ℝ) * Complex.I))).re := by
    intro d
    rw [dot_add]
    have e : Complex.exp (((dot k x + α : ℝ)) * Complex.I) *
        ((wt d : ℂ) * Complex.exp ((dot k d : ℝ) * Complex.I)) =
        (wt d : ℂ) * Complex.exp (((dot k x + dot k d + α : ℝ)) * Complex.I) := by
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm]
  rw [← Complex.re_sum, ← mul_sum, kernel_symbol, mul_comm, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

/-- The coefficient of a mode: `γ = 1 − (c²/2)(1 − sym k)`. -/
def gam (c2 : ℝ) (k : Fin 3 → ℝ) : ℝ := 1 - c2 / 2 * (1 - sym k)

/-- **Modes.** An amplitude times a plane wave evolves by the scalar recurrence with `γ`. -/
theorem mode_step (c2 : ℝ) (k : Fin 3 → ℝ) (α a b : ℝ) :
    waveStep c2 0 (fun x => b * Real.cos (dot k x + α)) (fun x => a * Real.cos (dot k x + α)) =
      fun x => (2 * gam c2 k * b - a) * Real.cos (dot k x + α) := by
  funext x
  unfold waveStep gam
  rw [avgL_smul, avgL_plane]
  simp only [Pi.zero_apply]
  ring

/-- **Dispersion relation.** In empty space `cos(k·x − ω t)` solves the wave when
`cos ω = 1 − (c²/2)(1 − sym k)`. -/
theorem plane_wave (c2 : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) (hω : Real.cos ω = gam c2 k) (t : ℕ) :
    waveStep c2 0 (fun x => Real.cos (dot k x - ω * (t + 1 : ℕ))) (fun x => Real.cos (dot k x - ω * t)) =
      fun x => Real.cos (dot k x - ω * (t + 2 : ℕ)) := by
  have h2 : c2 * (sym k - 1) = 2 * Real.cos ω - 2 := by rw [hω]; unfold gam; ring
  have key : ∀ θ : ℝ, 2 * Real.cos θ - Real.cos (θ + ω) + c2 * ((1 - 0) * (sym k * Real.cos θ) - Real.cos θ) =
      Real.cos (θ - ω) := by
    intro θ
    rw [Real.cos_add, Real.cos_sub]
    linear_combination Real.cos θ * h2
  funext x
  unfold waveStep
  have h := avgL_plane k (-(ω * (t + 1 : ℕ))) x
  simp only [← sub_eq_add_neg] at h
  rw [h]
  simp only [Pi.zero_apply]
  have e1 : dot k x - ω * (t : ℝ) = (dot k x - ω * ((t + 1 : ℕ) : ℝ)) + ω := by push_cast; ring
  have e2 : dot k x - ω * ((t + 2 : ℕ) : ℝ) = (dot k x - ω * ((t + 1 : ℕ) : ℝ)) - ω := by push_cast; ring
  rw [e1, e2]
  exact key _

/-- A wave vector along the first axis. -/
def axisVec (κ : ℝ) : Fin 3 → ℝ := ![κ, 0, 0]

lemma sym_axis (κ : ℝ) : sym (axisVec κ) = Real.cos (κ / 2) ^ 2 := by
  simp [sym, axisVec, Fin.prod_univ_three]

lemma gam_axis (κ : ℝ) : gam 4 (axisVec κ) = Real.cos κ := by
  unfold gam
  rw [sym_axis, Real.cos_sq]
  have : 2 * (κ / 2) = κ := by ring
  rw [this]; ring

/-- **Speed one on an axis.** For `c² = 4`, `ω = κ` along an axis at every wavelength: the wave
`cos(κ·x₀ − κ·t)` is an exact solution. -/
theorem axis_wave (κ : ℝ) (t : ℕ) :
    waveStep 4 0 (fun x => Real.cos (dot (axisVec κ) x - κ * (t + 1 : ℕ)))
        (fun x => Real.cos (dot (axisVec κ) x - κ * t)) =
      fun x => Real.cos (dot (axisVec κ) x - κ * (t + 2 : ℕ)) :=
  plane_wave 4 (axisVec κ) κ (gam_axis κ).symm t

/-- **No wake along an axis.** For `c² = 4`, a frequency `ω ∈ [0, π]` with `cos ω = γ(k)` satisfies
`ω ≥ |k₀|` (for `|k₀| ≤ π`). So a source moving along the axis at `v < 1` is slower than every
wave it could feed. -/
theorem no_wake (k : Fin 3 → ℝ) (hk : |k 0| ≤ π) {ω : ℝ} (h0 : 0 ≤ ω) (hπ : ω ≤ π)
    (hω : Real.cos ω = gam 4 k) : |k 0| ≤ ω := by
  have hs : sym k ≤ Real.cos (k 0 / 2) ^ 2 := by
    unfold sym
    rw [Fin.prod_univ_three]
    have a1 := Real.cos_sq_le_one (k 1 / 2)
    have a2 := Real.cos_sq_le_one (k 2 / 2)
    have b0 := sq_nonneg (Real.cos (k 0 / 2))
    have b1 := sq_nonneg (Real.cos (k 1 / 2))
    have b2 := sq_nonneg (Real.cos (k 2 / 2))
    calc Real.cos (k 0 / 2) ^ 2 * Real.cos (k 1 / 2) ^ 2 * Real.cos (k 2 / 2) ^ 2
        ≤ Real.cos (k 0 / 2) ^ 2 * 1 * 1 := by gcongr
      _ = Real.cos (k 0 / 2) ^ 2 := by ring
  have hcos : Real.cos ω ≤ Real.cos |k 0| := by
    rw [Real.cos_abs, hω, ← gam_axis (k 0)]
    unfold gam
    rw [sym_axis]
    linarith
  by_contra hlt
  push Not at hlt
  have := Real.strictAntiOn_cos ⟨h0, hπ⟩ ⟨abs_nonneg _, hk⟩ hlt
  linarith

/-! ## Stability -/

/-- Below the edge every non-uniform mode has `|γ| < 1`. -/
theorem gamma_abs_lt {c2 : ℝ} (h0 : 0 < c2) (h4 : c2 < 4) {k : Fin 3 → ℝ} (hk : sym k < 1) :
    |gam c2 k| < 1 := by
  have hs := sym_nonneg k
  unfold gam
  rw [abs_lt]
  constructor <;> nlinarith

/-- **Bounded modes.** A sequence with `A(t+2) = 2γ·A(t+1) − A(t)` and `|γ| < 1` is bounded for
ever: `A(t)² ≤ E/(1 − |γ|)` with the conserved `E = A(1)² − 2γ·A(1)·A(0) + A(0)²`. -/
theorem mode_bounded {γ : ℝ} (hγ : |γ| < 1) (A : ℕ → ℝ)
    (hA : ∀ t, A (t + 2) = 2 * γ * A (t + 1) - A t) (t : ℕ) :
    A t ^ 2 ≤ (A 1 ^ 2 - 2 * γ * A 1 * A 0 + A 0 ^ 2) / (1 - |γ|) := by
  have hE : ∀ n, A (n + 1) ^ 2 - 2 * γ * A (n + 1) * A n + A n ^ 2 =
      A 1 ^ 2 - 2 * γ * A 1 * A 0 + A 0 ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [← ih, hA n]; ring
  have hpos : 0 < 1 - |γ| := by linarith
  rw [le_div_iff₀ hpos, ← hE t]
  have h1 : 2 * γ * A (t + 1) * A t ≤ |γ| * (A (t + 1) ^ 2 + A t ^ 2) := by
    have habs : γ * (A (t + 1) * A t) ≤ |γ| * |A (t + 1) * A t| := by
      calc γ * (A (t + 1) * A t) ≤ |γ * (A (t + 1) * A t)| := le_abs_self _
        _ = |γ| * |A (t + 1) * A t| := abs_mul _ _
    have hab : 2 * |A (t + 1) * A t| ≤ A (t + 1) ^ 2 + A t ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|A (t + 1)| - |A t|), sq_abs (A (t + 1)), sq_abs (A t)]
    nlinarith [abs_nonneg γ]
  nlinarith [sq_nonneg (A (t + 1)), abs_nonneg γ]

/-- The alternating wave vector `(π, 0, 0)`: the mode `(−1)^{x₀}`. -/
lemma gam_edge : gam 4 (axisVec π) = -1 := by
  rw [gam_axis, Real.cos_pi]

/-- **Growth at the edge.** For `c² = 4` the alternating mode grows linearly: the amplitudes
`A(t) = (−1)^t · t` solve its recurrence, so `τ(t, x) = (−1)^t · t · cos(π·x₀)` is a solution of the
wave in empty space, and `|A(t)| = t` is unbounded. -/
theorem edge_grows (t : ℕ) :
    waveStep 4 0 (fun x => ((-1) ^ (t + 1) * (t + 1 : ℕ)) * Real.cos (dot (axisVec π) x + 0))
        (fun x => ((-1) ^ t * (t : ℕ)) * Real.cos (dot (axisVec π) x + 0)) =
      fun x => ((-1) ^ (t + 2) * (t + 2 : ℕ)) * Real.cos (dot (axisVec π) x + 0) := by
  rw [mode_step, gam_edge]
  funext x
  congr 1
  push_cast
  ring

end

end TopDown.Dynamics.Field.LazyWave
