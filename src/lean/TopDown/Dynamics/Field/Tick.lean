import TopDown.Dynamics.Field.ScatteringWalk
import TopDown.Statics.Bodies.PotentialOnMatter

/-!
# One tick on the always-move lattice (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-009
**Shows:**
- Formalises top-down statements including fixed_iff, steady_fixed, total_tick, total_uniform, total_uniform_moving, two_ticks.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Field.Tick
open TopDown.Statics.Bodies.PotentialOnMatter

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCarry TopDown.Dynamics.Field.LazyWave
open Finset

noncomputable section

/-- One tick: from the present field `cur` and the previous one `old`. -/
def tickStep (k : Z3 → ℝ) (cur old : Z3 → ℝ) : Z3 → ℝ :=
  fun x => 2 * (1 - k x) * avg cur x - old x

/-! ## Fixed points are the steady states -/

/-- A field is a fixed point of the rule exactly when it is a steady state of the walk. -/
theorem fixed_iff (k τ : Z3 → ℝ) : tickStep k τ τ = τ ↔ ∀ x, τ x = (1 - k x) * avg τ x := by
  constructor
  · intro h x
    have hx := congrFun h x
    unfold tickStep at hx
    linarith
  · intro h
    funext x
    unfold tickStep
    linarith [h x]

/-- Every steady state of run 933 is a fixed point. -/
theorem steady_fixed {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ} (hs : BCCSteady k lam τ η) :
    tickStep k τ τ = τ :=
  (fixed_iff k τ).mpr hs.ticks

/-! ## Heat follows ticks: the total stays uniform -/

/-- One tick for heat: heat moves like ticks and gains what the ticks lose to matter. -/
def heatStep (k : Z3 → ℝ) (τcur ηcur ηold : Z3 → ℝ) : Z3 → ℝ :=
  fun x => 2 * avg ηcur x + 2 * k x * avg τcur x - ηold x

/-- **The total obeys the rule without matter**, whatever the matter does. -/
theorem total_tick (k τ1 τ0 η1 η0 : Z3 → ℝ) (x : Z3) :
    tickStep k τ1 τ0 x + heatStep k τ1 η1 η0 x =
      tickStep 0 (fun y => τ1 y + η1 y) (fun y => τ0 y + η0 y) x := by
  unfold tickStep heatStep
  rw [avg_add]
  simp only [Pi.zero_apply]
  ring

/-- **Ticks plus heat stay uniform.** -/
theorem total_uniform (s : ℝ) (k : Z3 → ℝ) (τ η : ℕ → Z3 → ℝ)
    (hτ : ∀ t, τ (t + 2) = tickStep k (τ (t + 1)) (τ t))
    (hη : ∀ t, η (t + 2) = heatStep k (τ (t + 1)) (η (t + 1)) (η t))
    (h0 : ∀ x, τ 0 x + η 0 x = s) (h1 : ∀ x, τ 1 x + η 1 x = s) :
    ∀ t x, τ t x + η t x = s := by
  have key : ∀ t, (∀ x, τ t x + η t x = s) ∧ (∀ x, τ (t + 1) x + η (t + 1) x = s) := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1⟩
    | succ t ih =>
      refine ⟨ih.2, fun x => ?_⟩
      rw [hτ t, hη t, total_tick]
      have e1 : (fun y => τ (t + 1) y + η (t + 1) y) = fun _ => s := funext ih.2
      have e0 : (fun y => τ t y + η t y) = fun _ => s := funext ih.1
      rw [e1, e0]
      unfold tickStep
      rw [avg_const]
      simp only [Pi.zero_apply]
      ring
  exact fun t => (key t).1

/-- **Ticks plus heat stay uniform, whatever the matter does.** The same with a conversion chance
that changes from step to step: matter that moves. -/
theorem total_uniform_moving (s : ℝ) (k : ℕ → Z3 → ℝ) (τ η : ℕ → Z3 → ℝ)
    (hτ : ∀ t, τ (t + 2) = tickStep (k t) (τ (t + 1)) (τ t))
    (hη : ∀ t, η (t + 2) = heatStep (k t) (τ (t + 1)) (η (t + 1)) (η t))
    (h0 : ∀ x, τ 0 x + η 0 x = s) (h1 : ∀ x, τ 1 x + η 1 x = s) :
    ∀ t x, τ t x + η t x = s := by
  have key : ∀ t, (∀ x, τ t x + η t x = s) ∧ (∀ x, τ (t + 1) x + η (t + 1) x = s) := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1⟩
    | succ t ih =>
      refine ⟨ih.2, fun x => ?_⟩
      rw [hτ t, hη t, total_tick]
      have e1 : (fun y => τ (t + 1) y + η (t + 1) y) = fun _ => s := funext ih.2
      have e0 : (fun y => τ t y + η t y) = fun _ => s := funext ih.1
      rw [e1, e0]
      unfold tickStep
      rw [avg_const]
      simp only [Pi.zero_apply]
      ring
  exact fun t => (key t).1

/-! ## Two ticks -/

/-- **Two ticks, with matter that may change.** -/
theorem two_ticks (k : ℕ → Z3 → ℝ) (u : ℕ → Z3 → ℝ)
    (hu : ∀ t, u (t + 2) = tickStep (k (t + 2)) (u (t + 1)) (u t)) (t : ℕ) (x : Z3) :
    u (t + 4) x = 4 * (1 - k (t + 2) x) * avg (fun y => (1 - k (t + 3) y) * avg (u (t + 2)) y) x
      - 2 * u (t + 2) x - u t x + 2 * (k (t + 2) x - k (t + 4) x) * avg (u (t + 3)) x := by
  have h4 : u (t + 4) x = 2 * (1 - k (t + 4) x) * avg (u (t + 3)) x - u (t + 2) x :=
    congrFun (hu (t + 2)) x
  have h3 : ∀ y, u (t + 3) y = 2 * (1 - k (t + 3) y) * avg (u (t + 2)) y - u (t + 1) y :=
    fun y => congrFun (hu (t + 1)) y
  have h2 : u (t + 2) x = 2 * (1 - k (t + 2) x) * avg (u (t + 1)) x - u t x := congrFun (hu t) x
  have ha : avg (u (t + 3)) x =
      2 * avg (fun y => (1 - k (t + 3) y) * avg (u (t + 2)) y) x - avg (u (t + 1)) x := by
    have e : u (t + 3) = fun y => 2 * ((1 - k (t + 3) y) * avg (u (t + 2)) y) - u (t + 1) y :=
      funext fun y => by rw [h3 y]; ring
    rw [e, avg_sub, avg_smul]
  rw [h4, ha]
  linear_combination h2

/-- **Two ticks, with matter fixed in time**: one step of the kernel applied twice. -/
theorem two_ticks_static (k : Z3 → ℝ) (u : ℕ → Z3 → ℝ)
    (hu : ∀ t, u (t + 2) = tickStep k (u (t + 1)) (u t)) (t : ℕ) (x : Z3) :
    u (t + 4) x = 4 * (1 - k x) * avg (fun y => (1 - k y) * avg (u (t + 2)) y) x
      - 2 * u (t + 2) x - u t x := by
  have h := two_ticks (fun _ => k) u hu t x
  simpa using h

/-- **The stay-or-move wave is this rule watched at every second tick on the even sites.** With
matter on the even sites only, `x ↦ u(2n, 2x)` obeys `LazyWave.waveStep` with `c² = 4`. -/
theorem reads_wave {k : Z3 → ℝ} (hk : ∀ y, AllOdd y → k y = 0) (u : ℕ → Z3 → ℝ)
    (hu : ∀ t, u (t + 2) = tickStep k (u (t + 1)) (u t)) (n : ℕ) :
    (fun x => u (2 * n + 4) (dbl x)) =
      waveStep 4 (fun x => k (dbl x)) (fun x => u (2 * n + 2) (dbl x))
        (fun x => u (2 * n) (dbl x)) := by
  funext x
  have h := two_ticks_static k u hu (2 * n) (dbl x)
  have h1 : avg (fun y => (1 - k y) * avg (u (2 * n + 2)) y) (dbl x) =
      avg (avg (u (2 * n + 2))) (dbl x) := by
    show (∑ e ∈ steps, (1 - k (dbl x + e)) * avg (u (2 * n + 2)) (dbl x + e)) / 8 =
      (∑ e ∈ steps, avg (u (2 * n + 2)) (dbl x + e)) / 8
    congr 1
    refine sum_congr rfl fun e he => ?_
    rw [hk _ (odd_of_even_add (even_dbl x) he)]; ring
  rw [h, h1, ← avgL_comp_dbl]
  unfold waveStep
  ring

/-! ## Events of one parity evolve by themselves -/

/-- The event `(t, x)` has `x₀ + t` even. -/
def evenEvent (t : ℕ) (x : Z3) : Prop := (x 0 + (t : ℤ)) % 2 = 0

lemma evenEvent_back {t : ℕ} {x : Z3} (h : evenEvent (t + 2) x) : evenEvent t x := by
  unfold evenEvent at *; push_cast at h; omega

lemma evenEvent_step {t : ℕ} {x e : Z3} (h : evenEvent (t + 2) x) (he : e ∈ steps) : evenEvent (t + 1) (x + e) := by
  unfold evenEvent at *
  have h0 : (x + e) 0 = x 0 + e 0 := rfl
  rw [h0]; push_cast at h ⊢
  rcases steps_mem he 0 with h' | h' <;> rw [h'] <;> omega

/-- **Events of one parity evolve by themselves.** Two solutions that agree on the events with
`x₀ + t` even at ticks 0 and 1, with matters that agree there, agree on those events for ever. -/
theorem parity_closed (k k' : ℕ → Z3 → ℝ) (u u' : ℕ → Z3 → ℝ)
    (hu : ∀ t, u (t + 2) = tickStep (k (t + 2)) (u (t + 1)) (u t))
    (hu' : ∀ t, u' (t + 2) = tickStep (k' (t + 2)) (u' (t + 1)) (u' t))
    (hk : ∀ t x, evenEvent t x → k t x = k' t x)
    (h0 : ∀ x, evenEvent 0 x → u 0 x = u' 0 x) (h1 : ∀ x, evenEvent 1 x → u 1 x = u' 1 x) :
    ∀ t x, evenEvent t x → u t x = u' t x := by
  have key : ∀ t, (∀ x, evenEvent t x → u t x = u' t x) ∧ (∀ x, evenEvent (t + 1) x → u (t + 1) x = u' (t + 1) x) := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1⟩
    | succ t ih =>
      refine ⟨ih.2, fun x hx => ?_⟩
      have hx' : evenEvent (t + 2) x := hx
      rw [show t + 1 + 1 = t + 2 from rfl, hu t, hu' t]
      unfold tickStep
      have ea : avg (u (t + 1)) x = avg (u' (t + 1)) x := by
        unfold avg
        congr 1
        exact sum_congr rfl fun e he => ih.2 _ (evenEvent_step hx' he)
      rw [ea, hk _ _ hx', ih.1 x (evenEvent_back hx')]
  exact fun t => (key t).1

/-! ## Plane waves -/

/-- The symbol of the kernel: `cos q₀·cos q₁·cos q₂`. -/
def csym (q : Fin 3 → ℝ) : ℝ := ∏ j, Real.cos (q j)

/-- One axis acting on `e^{iκt}`: the mean of `e^{iκ}` and `e^{−iκ}`. -/
lemma axis_symbol (κ : ℝ) :
    ∑ t ∈ ({1, -1} : Finset ℤ), ((1 / 2 : ℝ) : ℂ) * Complex.exp ((κ * (t : ℝ) : ℝ) * Complex.I) =
      ((Real.cos κ : ℝ) : ℂ) := by
  rw [sum_insert (by decide), sum_singleton]
  apply Complex.ext
  · simp [Complex.exp_re, Complex.exp_im, Complex.cos_ofReal_re]
    try ring
  · simp [Complex.exp_re, Complex.exp_im]

/-- The kernel acting on `e^{iq·e}`, over the eight hops. -/
lemma kernel_symbol (q : Fin 3 → ℝ) :
    ∑ e ∈ steps, ((1 / 8 : ℝ) : ℂ) * Complex.exp ((dot q e : ℝ) * Complex.I) = ((csym q : ℝ) : ℂ) := by
  have key : ∀ d : Z3, ((1 / 8 : ℝ) : ℂ) * Complex.exp ((dot q d : ℝ) * Complex.I) =
      ∏ j, (((1 / 2 : ℝ) : ℂ) * Complex.exp ((q j * (d j : ℝ) : ℝ) * Complex.I)) := by
    intro d
    rw [prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    · rw [prod_const, card_univ, Fintype.card_fin]; push_cast; norm_num
    · congr 1
      unfold dot
      push_cast
      rw [sum_mul]
  simp_rw [key]
  unfold steps
  rw [← Finset.prod_univ_sum (fun _ => ({1, -1} : Finset ℤ))
    (fun j t => ((1 / 2 : ℝ) : ℂ) * Complex.exp ((q j * (t : ℝ) : ℝ) * Complex.I))]
  simp_rw [axis_symbol]
  unfold csym
  push_cast
  rfl

/-- **Plane waves are eigenfunctions of the kernel.** -/
theorem avg_plane (q : Fin 3 → ℝ) (φ : ℝ) (x : Z3) :
    avg (fun y => Real.cos (dot q y + φ)) x = csym q * Real.cos (dot q x + φ) := by
  unfold avg
  rw [sum_div]
  have hterm : ∀ d : Z3, Real.cos (dot q (x + d) + φ) / 8 =
      (Complex.exp (((dot q x + φ : ℝ)) * Complex.I) *
        (((1 / 8 : ℝ) : ℂ) * Complex.exp ((dot q d : ℝ) * Complex.I))).re := by
    intro d
    rw [dot_add]
    have e : Complex.exp (((dot q x + φ : ℝ)) * Complex.I) *
        (((1 / 8 : ℝ) : ℂ) * Complex.exp ((dot q d : ℝ) * Complex.I)) =
        ((1 / 8 : ℝ) : ℂ) * Complex.exp (((dot q x + dot q d + φ : ℝ)) * Complex.I) := by
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  simp_rw [hterm]
  rw [← Complex.re_sum, ← mul_sum, kernel_symbol, mul_comm, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

/-- **Modes.** An amplitude times a plane wave evolves by `A(t+2) = 2·csym q·A(t+1) − A(t)`. -/
theorem mode_step (q : Fin 3 → ℝ) (φ a b : ℝ) :
    tickStep 0 (fun x => b * Real.cos (dot q x + φ)) (fun x => a * Real.cos (dot q x + φ)) =
      fun x => (2 * csym q * b - a) * Real.cos (dot q x + φ) := by
  funext x
  unfold tickStep
  rw [avg_smul, avg_plane]
  simp only [Pi.zero_apply]
  ring

/-- **Dispersion relation.** In empty space `cos(q·x − θt)` solves the rule when
`cos θ = cos q₀·cos q₁·cos q₂`. -/
theorem plane_wave (q : Fin 3 → ℝ) (θ : ℝ) (hθ : Real.cos θ = csym q) (t : ℕ) :
    tickStep 0 (fun x => Real.cos (dot q x - θ * (t + 1 : ℕ))) (fun x => Real.cos (dot q x - θ * t)) =
      fun x => Real.cos (dot q x - θ * (t + 2 : ℕ)) := by
  have key : ∀ ψ : ℝ, 2 * (1 - 0) * (csym q * Real.cos ψ) - Real.cos (ψ + θ) = Real.cos (ψ - θ) := by
    intro ψ
    rw [Real.cos_add, Real.cos_sub, ← hθ]
    ring
  funext x
  unfold tickStep
  have h := avg_plane q (-(θ * (t + 1 : ℕ))) x
  simp only [← sub_eq_add_neg] at h
  rw [h]
  simp only [Pi.zero_apply]
  have e1 : dot q x - θ * (t : ℝ) = (dot q x - θ * ((t + 1 : ℕ) : ℝ)) + θ := by push_cast; ring
  have e2 : dot q x - θ * ((t + 2 : ℕ) : ℝ) = (dot q x - θ * ((t + 1 : ℕ) : ℝ)) - θ := by push_cast; ring
  rw [e1, e2]
  exact key _

lemma csym_axis (κ : ℝ) : csym (axisVec κ) = Real.cos κ := by
  simp [csym, axisVec, Fin.prod_univ_three]

/-- **Speed one on an axis.** Along an axis `θ = q` at every wavelength: `cos(κ(x₀ − t))` is an exact
solution, one site per tick. -/
theorem axis_wave (κ : ℝ) (t : ℕ) :
    tickStep 0 (fun x => Real.cos (dot (axisVec κ) x - κ * (t + 1 : ℕ)))
        (fun x => Real.cos (dot (axisVec κ) x - κ * t)) =
      fun x => Real.cos (dot (axisVec κ) x - κ * (t + 2 : ℕ)) :=
  plane_wave (axisVec κ) κ (csym_axis κ).symm t

/-- The symbol lies between `−1` and `1`. -/
theorem abs_csym_le (q : Fin 3 → ℝ) : |csym q| ≤ 1 := by
  unfold csym
  rw [abs_prod, Fin.prod_univ_three]
  have a0 := Real.abs_cos_le_one (q 0)
  have a1 := Real.abs_cos_le_one (q 1)
  have a2 := Real.abs_cos_le_one (q 2)
  have b0 := abs_nonneg (Real.cos (q 0))
  have b1 := abs_nonneg (Real.cos (q 1))
  have b2 := abs_nonneg (Real.cos (q 2))
  calc |Real.cos (q 0)| * |Real.cos (q 1)| * |Real.cos (q 2)| ≤ 1 * 1 * 1 := by gcongr
    _ = 1 := by ring

/-- **Bounded modes.** A mode with `|csym q| < 1` stays bounded for ever. -/
theorem tick_mode_bounded {q : Fin 3 → ℝ} (hq : |csym q| < 1) (A : ℕ → ℝ)
    (hA : ∀ t, A (t + 2) = 2 * csym q * A (t + 1) - A t) (t : ℕ) :
    A t ^ 2 ≤ (A 1 ^ 2 - 2 * csym q * A 1 * A 0 + A 0 ^ 2) / (1 - |csym q|) :=
  mode_bounded hq A hA t

/-- **The uniform mode can drift**: `u(t, x) = t` is a solution in empty space. It is the only kind
of growth with `csym q = 1`; at `csym q = −1` it runs with opposite signs on the two halves of `parity_closed` (`StaggeredDrift`); it needs the two frames of a start to differ. -/
theorem drift (t : ℕ) :
    tickStep 0 (fun _ => ((t + 1 : ℕ) : ℝ)) (fun _ => (t : ℝ)) = fun _ => ((t + 2 : ℕ) : ℝ) := by
  funext x
  unfold tickStep
  rw [avg_const]
  simp only [Pi.zero_apply]
  push_cast
  ring

end

end TopDown.Dynamics.Field.Tick
