import TopDown.Einstein.LinearisedEinstein
import TopDown.Dynamics.Field.Tick

/-!
# Free waves of the field: speed one, two kinds across the way (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-130
**Shows:**
- Formalises top-down statements including tr_eq, contr_eq, kk_eq, low_zero, low_one, low_two.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.GravitationalWaves

open TopDown.Einstein.LinearisedEinstein TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild

noncomputable section

/-- The wave vector with its first index lowered: `k_μ`, minus the time part. -/
def low (k : Fin 4 → ℝ) (m : Fin 4) : ℝ := if m = 0 then -k m else k m

/-- `k² = −k₀² + k₁² + k₂² + k₃²`. -/
def kk (k : Fin 4 → ℝ) : ℝ := S4 (fun l => k l * k l)

/-- `k^μ ε_μν`. -/
def contr (ε : Fin 4 → Fin 4 → ℝ) (k : Fin 4 → ℝ) (n : Fin 4) : ℝ := ∑ m, k m * ε m n

/-- The amplitude of twice the linearised Ricci tensor of a plane wave (overall sign dropped). -/
def ricS (ε : Fin 4 → Fin 4 → ℝ) (k : Fin 4 → ℝ) (m n : Fin 4) : ℝ :=
  low k m * contr ε k n + low k n * contr ε k m - kk k * ε m n - low k m * low k n * tr ε

/-- The gauge `∂^μ h_μν = ½ ∂_ν h` for a plane wave. -/
def GaugeH (ε : Fin 4 → Fin 4 → ℝ) (k : Fin 4 → ℝ) : Prop :=
  ∀ n, contr ε k n = (1 / 2) * low k n * tr ε

/-- A gauge shift of the amplitude. -/
def shift (k : Fin 4 → ℝ) (ξ : Fin 4 → ℝ) (m n : Fin 4) : ℝ := low k m * ξ n + low k n * ξ m

lemma tr_eq (ε : Fin 4 → Fin 4 → ℝ) : tr ε = -ε 0 0 + ε 1 1 + ε 2 2 + ε 3 3 := rfl

lemma contr_eq (ε : Fin 4 → Fin 4 → ℝ) (k : Fin 4 → ℝ) (n : Fin 4) :
    contr ε k n = k 0 * ε 0 n + k 1 * ε 1 n + k 2 * ε 2 n + k 3 * ε 3 n := by
  simp [contr, Fin.sum_univ_four]

lemma kk_eq (k : Fin 4 → ℝ) : kk k = -(k 0 * k 0) + k 1 * k 1 + k 2 * k 2 + k 3 * k 3 := rfl

lemma low_zero (k : Fin 4 → ℝ) : low k 0 = -k 0 := by simp [low]
lemma low_one (k : Fin 4 → ℝ) : low k 1 = k 1 := by simp [low]
lemma low_two (k : Fin 4 → ℝ) : low k 2 = k 2 := by simp [low]
lemma low_three (k : Fin 4 → ℝ) : low k 3 = k 3 := by simp [low]

lemma ricS_add (ε δ : Fin 4 → Fin 4 → ℝ) (k : Fin 4 → ℝ) (m n : Fin 4) :
    ricS (fun a b => ε a b + δ a b) k m n = ricS ε k m n + ricS δ k m n := by
  simp only [ricS, contr_eq, tr_eq]; ring

/-- **Gauge freedom.** Adding `k_μ ξ_ν + k_ν ξ_μ` changes the Ricci amplitude by nothing. -/
theorem ricS_shift (k ξ : Fin 4 → ℝ) (m n : Fin 4) :
    ricS (shift k ξ) k m n = 0 := by
  simp only [ricS, shift, contr_eq, tr_eq, kk_eq, low_zero, low_one, low_two, low_three]
  fin_cases m <;> fin_cases n <;> simp [low] <;> ring

theorem ricS_gauge (ε : Fin 4 → Fin 4 → ℝ) (k ξ : Fin 4 → ℝ) (m n : Fin 4) :
    ricS (fun a b => ε a b + shift k ξ a b) k m n = ricS ε k m n := by
  rw [ricS_add, ricS_shift, add_zero]

/-- **In the gauge the Ricci amplitude is `−k² ε`.** -/
theorem ricS_in_gauge {ε : Fin 4 → Fin 4 → ℝ} {k : Fin 4 → ℝ} (h : GaugeH ε k) (m n : Fin 4) :
    ricS ε k m n = -(kk k * ε m n) := by
  unfold ricS
  rw [h n, h m]; ring

/-- **Speed one.** A wave in the gauge that solves the vacuum equations and is not zero has `k² = 0`:
`ω² = |k|²`, one link a tick. -/
theorem speed_one {ε : Fin 4 → Fin 4 → ℝ} {k : Fin 4 → ℝ} (h : GaugeH ε k)
    (hr : ∀ m n, ricS ε k m n = 0) (hne : ∃ m n, ε m n ≠ 0) :
    k 0 ^ 2 = k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
  obtain ⟨m, n, hmn⟩ := hne
  have h1 := ricS_in_gauge h m n
  rw [hr m n] at h1
  have h2 : kk k * ε m n = 0 := by linarith
  have h3 : kk k = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h hmn
  rw [kk_eq] at h3
  nlinarith

/-- Every amplitude in the gauge with `k² = 0` is a solution. -/
theorem ricS_zero_of_null {ε : Fin 4 → Fin 4 → ℝ} {k : Fin 4 → ℝ} (h : GaugeH ε k)
    (hk : kk k = 0) (m n : Fin 4) : ricS ε k m n = 0 := by
  rw [ricS_in_gauge h, hk]; ring

/-- When `k² = 0` the gauge shifts keep the gauge: four numbers of freedom are left over. -/
theorem gauge_residual {ε : Fin 4 → Fin 4 → ℝ} {k : Fin 4 → ℝ} (h : GaugeH ε k) (hk : kk k = 0)
    (ξ : Fin 4 → ℝ) : GaugeH (fun a b => ε a b + shift k ξ a b) k := by
  intro n
  have hn := h n
  rw [kk_eq] at hk
  simp only [contr_eq, tr_eq, shift, low_zero, low_one, low_two, low_three] at hn ⊢
  fin_cases n
  · simp [low] at hn ⊢; linear_combination hn + ξ 0 * hk
  · simp [low] at hn ⊢; linear_combination hn + ξ 1 * hk
  · simp [low] at hn ⊢; linear_combination hn + ξ 2 * hk
  · simp [low] at hn ⊢; linear_combination hn + ξ 3 * hk

/-! ## A wave along one axis: the two kinds -/

/-- The wave vector of a wave along the first axis at one link a tick, any wavelength. -/
def kax (κ : ℝ) : Fin 4 → ℝ := ![κ, κ, 0, 0]

lemma kax_null (κ : ℝ) : kk (kax κ) = 0 := by simp [kk_eq, kax]

/-- The two kinds across the way: `a` in `(2,2) = a, (3,3) = −a`, `b` in `(2,3) = (3,2) = b`. -/
def TT (a b : ℝ) (m n : Fin 4) : ℝ :=
  if m = 2 ∧ n = 2 then a else if m = 3 ∧ n = 3 then -a
  else if (m = 2 ∧ n = 3) ∨ (m = 3 ∧ n = 2) then b else 0

/-- The two numbers read off an amplitude. -/
def aOf (ε : Fin 4 → Fin 4 → ℝ) : ℝ := (ε 2 2 - ε 3 3) / 2
def bOf (ε : Fin 4 → Fin 4 → ℝ) : ℝ := ε 2 3

theorem TT_symm (a b : ℝ) (m n : Fin 4) : TT a b m n = TT a b n m := by
  fin_cases m <;> fin_cases n <;> simp [TT]

/-- Across the way: no part along time or along the path. -/
theorem TT_across (a b : ℝ) (m n : Fin 4) (h : m = 0 ∨ m = 1 ∨ n = 0 ∨ n = 1) : TT a b m n = 0 := by
  fin_cases m <;> fin_cases n <;> simp_all [TT]

theorem TT_gauge (κ a b : ℝ) : GaugeH (TT a b) (kax κ) := by
  intro n
  simp only [contr_eq, tr_eq, kax, low]
  fin_cases n <;> simp [TT]

/-- Each of the two kinds is a solution of the vacuum equations, at every wavelength. -/
theorem TT_solves (κ a b : ℝ) (m n : Fin 4) : ricS (TT a b) (kax κ) m n = 0 :=
  ricS_zero_of_null (TT_gauge κ a b) (kax_null κ) m n

/-- **Two kinds across the way.** For `κ ≠ 0`, every symmetric amplitude in the gauge is the two
kinds `TT (aOf ε) (bOf ε)` plus a gauge shift. -/
theorem two_kinds_decompose {κ : ℝ} (hκ : κ ≠ 0) {ε : Fin 4 → Fin 4 → ℝ}
    (hs : ∀ m n, ε m n = ε n m) (h : GaugeH ε (kax κ)) :
    ∃ ξ : Fin 4 → ℝ, ∀ m n, ε m n = TT (aOf ε) (bOf ε) m n + shift (kax κ) ξ m n := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [contr_eq, tr_eq, kax, low] at h0 h1 h2 h3
  simp at h0 h1 h2 h3
  refine ⟨![-ε 0 0 / (2 * κ), ε 1 1 / (2 * κ), ε 1 2 / κ, ε 1 3 / κ], ?_⟩
  have s01 := hs 0 1; have s02 := hs 0 2; have s03 := hs 0 3
  have s12 := hs 1 2; have s13 := hs 1 3; have s23 := hs 2 3
  rw [← s01] at h0
  have t01 : ε 0 1 = -(ε 0 0 + ε 1 1) / 2 := by
    have : κ * (ε 0 0 + 2 * ε 0 1 + ε 1 1) = 0 := by linear_combination h0 + h1
    have := (mul_eq_zero.mp this).resolve_left hκ
    linarith
  have t02 : ε 0 2 = -ε 1 2 := by
    have : κ * (ε 0 2 + ε 1 2) = 0 := by linear_combination h2
    have := (mul_eq_zero.mp this).resolve_left hκ
    linarith
  have t03 : ε 0 3 = -ε 1 3 := by
    have : κ * (ε 0 3 + ε 1 3) = 0 := by linear_combination h3
    have := (mul_eq_zero.mp this).resolve_left hκ
    linarith
  have t22 : ε 2 2 + ε 3 3 = 0 := by
    have : κ * (ε 2 2 + ε 3 3) = 0 := by linear_combination h0 - h1
    have := (mul_eq_zero.mp this).resolve_left hκ
    linarith
  intro m n
  fin_cases m <;> fin_cases n <;>
    simp [TT, shift, low, aOf, bOf, kax] <;> (try field_simp) <;> linarith [t01, t02, t03, t22, s01, s02, s03, s12, s13, s23]

/-- `a` and `b` do not change under gauge shifts. -/
theorem two_kinds_invariant (k ξ : Fin 4 → ℝ) (hk2 : k 2 = 0) (hk3 : k 3 = 0)
    (ε : Fin 4 → Fin 4 → ℝ) :
    aOf (fun a b => ε a b + shift k ξ a b) = aOf ε ∧ bOf (fun a b => ε a b + shift k ξ a b) = bOf ε := by
  simp [aOf, bOf, shift, low, hk2, hk3]

/-- Neither kind is pure gauge: `TT a b` is a gauge shift only if `a = b = 0`. -/
theorem TT_not_gauge (κ a b : ℝ) (ξ : Fin 4 → ℝ) (h : ∀ m n, TT a b m n = shift (kax κ) ξ m n) :
    a = 0 ∧ b = 0 := by
  have h22 := h 2 2
  have h33 := h 3 3
  have h23 := h 2 3
  simp [TT, shift, low, kax] at h22 h33 h23
  exact ⟨h22, h23⟩

/-- The form `Σ ε_ij²` of a wave of either kind is `2(a² + b²)`: positive for each kind. -/
theorem TT_energy_form (a b : ℝ) : ∑ m, ∑ n, TT a b m n ^ 2 = 2 * (a ^ 2 + b ^ 2) := by
  simp [Fin.sum_univ_four, TT]; ring

/-! ## On the net -/

/-- A constant times a solution of the net's rule is a solution (the rule is linear). -/
theorem tick_scale (c : ℝ) (f g : TopDown.Statics.Green.GreenFunction.Z3 → ℝ) :
    TopDown.Dynamics.Field.Tick.tickStep 0 (fun x => c * f x) (fun x => c * g x) = fun x => c * TopDown.Dynamics.Field.Tick.tickStep 0 f g x := by
  funext x
  unfold TopDown.Dynamics.Field.Tick.tickStep
  rw [TopDown.Statics.Green.GreenFunction.avg_smul]
  simp only [Pi.zero_apply]; ring

/-- **Each component of a wave on the net solves the net's rule.** -/
theorem net_component_wave (c : ℝ) (q : Fin 3 → ℝ) (θ : ℝ) (hθ : Real.cos θ = TopDown.Dynamics.Field.Tick.csym q) (t : ℕ) :
    TopDown.Dynamics.Field.Tick.tickStep 0 (fun x => c * Real.cos (TopDown.Dynamics.Field.LazyWave.dot q x - θ * (t + 1 : ℕ)))
        (fun x => c * Real.cos (TopDown.Dynamics.Field.LazyWave.dot q x - θ * t)) =
      fun x => c * Real.cos (TopDown.Dynamics.Field.LazyWave.dot q x - θ * (t + 2 : ℕ)) := by
  rw [tick_scale, TopDown.Dynamics.Field.Tick.plane_wave q θ hθ t]

/-- **Along an axis, at every wavelength, the net's wave vector is null exactly**, and its sixteen
components solve the net's rule: the count of kinds above holds there exactly (with the gauge read
as in the continuum). -/
theorem net_axis_wave (κ : ℝ) (c : ℝ) (t : ℕ) :
    kk (kax κ) = 0 ∧
    TopDown.Dynamics.Field.Tick.tickStep 0 (fun x => c * Real.cos (TopDown.Dynamics.Field.LazyWave.dot (TopDown.Dynamics.Field.LazyWave.axisVec κ) x - κ * (t + 1 : ℕ)))
        (fun x => c * Real.cos (TopDown.Dynamics.Field.LazyWave.dot (TopDown.Dynamics.Field.LazyWave.axisVec κ) x - κ * t)) =
      fun x => c * Real.cos (TopDown.Dynamics.Field.LazyWave.dot (TopDown.Dynamics.Field.LazyWave.axisVec κ) x - κ * (t + 2 : ℕ)) :=
  ⟨kax_null κ, net_component_wave c _ κ (TopDown.Dynamics.Field.Tick.csym_axis κ).symm t⟩

end

end TopDown.Einstein.GravitationalWaves
