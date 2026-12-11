import TopDown.Statics.Rule.Schwarzschild

/-!
# Stage 2 — pair events produce the rule (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-007, STA-024
**Shows:**
- Formalises top-down statements including rate_eq, fixed_point_unique, steady_state_attracting, steady_state, ruler_identity, chain.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Rule.PairEvents
open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.Schwarzschild

open Real Filter Topology

noncomputable section

/-- Mean-field rate of change of the node number: splits from heat–heat meetings minus merges
from any-pair meetings acting on an existing node. -/
def rate (A B h S n : ℝ) : ℝ := A * h ^ 2 - B * S ^ 2 * n

/-- The steady node number `n* = (A/B)·(h/S)²`. -/
def nstar (A B h S : ℝ) : ℝ := A / B * (h / S) ^ 2

/-- The rate is a relaxation towards `n*` at speed `B·S²`. -/
lemma rate_eq (A B h S n : ℝ) (hB : B ≠ 0) (hS : S ≠ 0) :
    rate A B h S n = B * S ^ 2 * (nstar A B h S - n) := by
  unfold rate nstar; field_simp

/-- **Fixed point is unique.** With `B > 0` and `S ≠ 0`, the node number is stationary
(`dn/dt = 0`) exactly at `n = n* = (A/B)(h/S)²`. -/
theorem fixed_point_unique {A B h S n : ℝ} (hB : 0 < B) (hS : S ≠ 0) :
    rate A B h S n = 0 ↔ n = nstar A B h S := by
  rw [rate_eq A B h S n hB.ne' hS]
  have : B * S ^ 2 ≠ 0 := by positivity
  constructor
  · intro h0
    have := (mul_eq_zero.mp h0).resolve_left this
    linarith
  · intro h0; rw [h0]; ring

/-- **The fixed point attracts every trajectory.** Any node number `n(t)` that obeys the
rate equation for all times relaxes exponentially to `n*`:
`n(t) = n* + (n(0) − n*)·exp(−B S² t)`, hence `n(t) → n*` as `t → ∞`. -/
theorem steady_state_attracting {A B h S : ℝ} (hB : 0 < B) (hS : S ≠ 0) {n : ℝ → ℝ}
    (hn : ∀ t, HasDerivAt n (rate A B h S (n t)) t) :
    (∀ t, n t = nstar A B h S + (n 0 - nstar A B h S) * exp (-(B * S ^ 2) * t)) ∧
      Tendsto n atTop (𝓝 (nstar A B h S)) := by
  set k := B * S ^ 2 with hk
  set c := nstar A B h S
  have kpos : 0 < k := by positivity
  -- g(t) = (n(t) − n*)·e^{kt} is constant
  let g : ℝ → ℝ := fun t => (n t - c) * exp (k * t)
  have hg : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h1 := ((hn t).sub_const c).mul (((hasDerivAt_id t).const_mul k).exp)
    convert h1 using 1
    · ext x; simp [g]
    · rw [rate_eq A B h S _ hB.ne' hS]
      simp only [id]
      ring
  have hconst : ∀ t, g t = g 0 :=
    fun t => is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
      (fun t => (hg t).deriv) t 0
  have formula : ∀ t, n t = c + (n 0 - c) * exp (-k * t) := by
    intro t
    have h := hconst t
    simp only [g, mul_zero, exp_zero, mul_one] at h
    have he : exp (k * t) * exp (-k * t) = 1 := by rw [← exp_add]; simp
    have : n t - c = (n 0 - c) * exp (-k * t) := by
      calc n t - c = (n t - c) * exp (k * t) * exp (-k * t) := by rw [mul_assoc, he, mul_one]
        _ = _ := by rw [h]
    linarith
  refine ⟨formula, ?_⟩
  have hexp : Tendsto (fun t => exp (-k * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t => -k * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    exact tendsto_exp_atBot.comp this
  have := (hexp.const_mul (n 0 - c)).const_add c
  simp only [mul_zero, add_zero] at this
  exact this.congr (fun t => (formula t).symm)

/-- **Stage 2, steady state.** The unique fixed point of the pair-event rate equation is
`n* = (A/B)(h/S)²`, and it is attracting. -/
theorem steady_state {A B h S : ℝ} (hB : 0 < B) (hS : S ≠ 0) :
    (∀ n, rate A B h S n = 0 ↔ n = nstar A B h S) ∧
      ∀ n : ℝ → ℝ, (∀ t, HasDerivAt n (rate A B h S (n t)) t) →
        Tendsto n atTop (𝓝 (nstar A B h S)) :=
  ⟨fun _ => fixed_point_unique hB hS, fun _ hn => (steady_state_attracting hB hS hn).2⟩

/-- **Stage 2, ruler identity.** Compare the steady node number in a cell with heat fraction
`f = h/S` to the far field, where the heat fraction is `1/2`. The ratio (the ruler) is `(2f)²`,
and with the clock read as ticks over heat, `clock = (1 − f)/f`, it equals `(2/(1 + clock))²`.
Rate constants `A, B` are the same everywhere; only the local mix of walkers changes. -/
theorem ruler_identity {A B h S h₀ S₀ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf : 0 < h / S) (hfar : h₀ / S₀ = 1 / 2) :
    nstar A B h S / nstar A B h₀ S₀ = (2 * (h / S)) ^ 2 ∧
      (2 * (h / S)) ^ 2 = (2 / (1 + (1 - h / S) / (h / S))) ^ 2 := by
  unfold nstar
  rw [hfar]
  set f := h / S
  have hf' : f ≠ 0 := hf.ne'
  refine ⟨?_, ?_⟩
  · field_simp
  · congr 1
    have : 1 + (1 - f) / f = 1 / f := by field_simp; ring
    rw [this]; field_simp

/-- **Stage 2, chain.** Feed the counts of the rule into the pair-event steady state:
heat `h = H = 1 + u/2`, total `S = T + H = 2`. Then the heat fraction is `f = H/2`, the clock
`(1 − f)/f` is `T/H = N`, and the ruler `(2f)²` is `H² = L`. -/
theorem chain (u : ℝ) :
    (1 - Hr u / (Tr u + Hr u)) / (Hr u / (Tr u + Hr u)) = Nr u ∧
      (2 * (Hr u / (Tr u + Hr u))) ^ 2 = Lr u := by
  have hS : Tr u + Hr u = 2 := by unfold Tr Hr; ring
  rw [hS]
  refine ⟨?_, ?_⟩
  · unfold Nr
    rcases eq_or_ne (Hr u) 0 with h0 | h0
    · simp [h0]
    · field_simp
      unfold Tr Hr; ring
  · unfold Lr; ring

/-- The ruler grown by pair events: the steady node number in the cell at `u`
(heat `H(u)`, total `T(u) + H(u)`) over the far-field one (heat `1`, total `2`). -/
def pairRuler (A B u : ℝ) : ℝ := nstar A B (Hr u) (Tr u + Hr u) / nstar A B 1 2

/-- The pair-event ruler is exactly the rule's ruler `H²`, at every `u`. -/
lemma pairRuler_eq {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : pairRuler A B = Lr := by
  funext u
  have hS : Tr u + Hr u = 2 := by unfold Tr Hr; ring
  unfold pairRuler nstar Lr
  rw [hS]
  field_simp

/-- **Pair events ⇒ Schwarzschild.** With any positive rate constants `A, B`, the ruler grown
by mass-action pair events (split on heat–heat meetings, merge on any-pair meetings), together
with the clock ticks/heat, satisfies both Schwarzschild conditions for `0 < u < 2`. -/
theorem pair_events_give_schwarzschild {A B M u : ℝ} (hA : 0 < A) (hB : 0 < B) (hM : 0 < M)
    (hu0 : 0 < u) (hu2 : u < 2) :
    S1 M Nr (pairRuler A B) u ∧ S2 M (pairRuler A B) u := by
  rw [pairRuler_eq hA hB]
  exact rule_is_schwarzschild hM hu0 hu2

/-! ## The bridge from lattice to rate equation, as a named assumption

Everything above is exact algebra and calculus. The one modelling step is how the counts of the
rule enter the rate equation. We name it `PairBridge` so the assumption has a place.
It is *not* proved here; run 205 tests it numerically (ruler = `(2/(1 + clock))²` in every cell,
to 1e-4).
-/

/-- **The pair-event bridge (assumption).** In the cell at field value `u`:
* the split and merge constants `A, B > 0` are the same in every cell (local physics is uniform);
* the heat density is proportional to the heat count, `h(u) = κ·H(u)`;
* the total walker density is proportional to ticks plus heat, `S(u) = κ·(T(u) + H(u))`,
with one proportionality constant `κ > 0` for the whole lattice. The far field is `u = 0`,
where `T = H = 1`. -/
structure PairBridge (A B κ : ℝ) (h S : ℝ → ℝ) : Prop where
  rates_pos : 0 < A ∧ 0 < B
  scale_pos : 0 < κ
  heat : ∀ u, h u = κ * Hr u
  total : ∀ u, S u = κ * (Tr u + Hr u)

/-- The ruler read off a lattice: the steady node number in the cell at `u` over the far-field one. -/
def bridgeRuler (A B : ℝ) (h S : ℝ → ℝ) (u : ℝ) : ℝ := nstar A B (h u) (S u) / nstar A B (h 0) (S 0)

/-- The clock read off a lattice: ticks over heat, `(1 − f)/f` with heat fraction `f = h/S`. -/
def bridgeClock (h S : ℝ → ℝ) (u : ℝ) : ℝ := (1 - h u / S u) / (h u / S u)

/-- **Under the bridge, the lattice ruler is `H²` and the lattice clock is `T/H`, at every `u`**,
whatever the rate constants and the density scale. -/
theorem bridge_gives_rule {A B κ : ℝ} {h S : ℝ → ℝ} (hb : PairBridge A B κ h S) :
    bridgeRuler A B h S = Lr ∧ bridgeClock h S = Nr := by
  obtain ⟨⟨hA, hB⟩, hκ, hh, hS⟩ := hb
  have hTH : ∀ u, Tr u + Hr u = 2 := fun u => by unfold Tr Hr; ring
  constructor
  · funext u
    unfold bridgeRuler nstar Lr
    rw [hh, hS, hh, hS, hTH, hTH]
    have h0 : Hr 0 = 1 := by unfold Hr; ring
    rw [h0]
    field_simp
  · funext u
    unfold bridgeClock Nr
    rw [hh, hS, hTH]
    rcases eq_or_ne (Hr u) 0 with h0 | h0
    · simp [h0]
    · field_simp
      unfold Tr Hr; ring

/-- **Pair events ⇒ Schwarzschild, with the assumption named.** If the lattice satisfies
`PairBridge`, its ruler and clock satisfy both Schwarzschild conditions for `0 < u < 2`. -/
theorem bridge_gives_schwarzschild {A B κ M u : ℝ} {h S : ℝ → ℝ} (hb : PairBridge A B κ h S)
    (hM : 0 < M) (hu0 : 0 < u) (hu2 : u < 2) :
    S1 M (bridgeClock h S) (bridgeRuler A B h S) u ∧ S2 M (bridgeRuler A B h S) u := by
  obtain ⟨hR, hC⟩ := bridge_gives_rule hb
  rw [hR, hC]
  exact rule_is_schwarzschild hM hu0 hu2

/-! ## Stage 2b — stochastic version

A birth–death chain on the node number `k ∈ ℕ`: births at rate `λ = A·h²` (independent of `k`),
deaths at rate `μ = B·S²` per node (total `k·μ`). A probability vector `P` is stationary when
probability flow balances at every `k` (global balance of the master equation).
-/

/-- Global balance of the master equation of the birth–death chain
(birth rate `lam`, death rate `mu` per node): the inflow to each state equals its outflow. -/
def Balanced (lam mu : ℝ) (P : ℕ → ℝ) : Prop :=
  mu * P 1 = lam * P 0 ∧
    ∀ k : ℕ, lam * P k + (k + 2) * mu * P (k + 2) = (lam + (k + 1) * mu) * P (k + 1)

/-- Global balance forces detailed balance, hence the Poisson shape:
`P(k) = P(0)·ρᵏ/k!` with `ρ = λ/μ`. -/
theorem balanced_poisson {lam mu : ℝ} (hmu : 0 < mu) {P : ℕ → ℝ} (hb : Balanced lam mu P) :
    ∀ k, P k = P 0 * (lam / mu) ^ k / k.factorial := by
  -- net flow between k and k+1 vanishes
  have flux : ∀ k : ℕ, (k + 1) * mu * P (k + 1) = lam * P k := by
    intro k
    induction k with
    | zero => simpa using hb.1
    | succ k ih =>
      have := hb.2 k
      push_cast at ih ⊢
      linarith
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hf := flux k
    rw [Nat.factorial_succ]
    push_cast at hf ⊢
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    have hmu' : mu ≠ 0 := hmu.ne'
    have : P (k + 1) = lam * P k / ((k + 1) * mu) := by
      field_simp; linarith
    rw [this, ih]
    simp only [div_pow]
    have : mu ^ k ≠ 0 := pow_ne_zero _ hmu'
    field_simp
    ring

/-- **Stage 2b.** If `P` is a stationary probability distribution of the birth–death chain
(birth `λ = A h²`, death `μ = B S²` per node), then its mean node number is exactly
`λ/μ = (A/B)(h/S)² = n*` — the mean-field steady state. -/
theorem stationary_mean {A B h S : ℝ} (hB : 0 < B) (hS : S ≠ 0) {P : ℕ → ℝ}
    (hb : Balanced (A * h ^ 2) (B * S ^ 2) P) (hsum : HasSum P 1) :
    HasSum (fun k : ℕ => (k : ℝ) * P k) (nstar A B h S) := by
  set ρ := A * h ^ 2 / (B * S ^ 2) with hρ
  have hmu : 0 < B * S ^ 2 := by positivity
  have hp := balanced_poisson hmu hb
  have hexp : HasSum (fun k : ℕ => ρ ^ k / k.factorial) (exp ρ) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ρ
    rwa [← Real.exp_eq_exp_ℝ] at this
  -- normalisation: P 0 · e^ρ = 1
  have hP : HasSum P (P 0 * exp ρ) := by
    have := hexp.mul_left (P 0)
    refine this.congr_fun ?_
    intro k; rw [hp k]; ring
  have h0 : P 0 * exp ρ = 1 := hP.unique hsum
  -- shifted series: (k+1)·P(k+1) = ρ·P(k)
  have hshift : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * P (k + 1)) (ρ * 1) := by
    refine (hsum.mul_left ρ).congr_fun ?_
    intro k
    rw [hp (k + 1), hp k, Nat.factorial_succ]
    push_cast
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have := (hasSum_nat_add_iff' (f := fun k : ℕ => (k : ℝ) * P k) 1).mp (by simpa using hshift)
  convert this using 1
  unfold nstar; rw [hρ]; field_simp

end

end TopDown.Statics.Rule.PairEvents
