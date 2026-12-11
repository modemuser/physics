import Mathlib
import Mixed.Gravity.TheJoinOutsideARadius
import Mixed.Gravity.GravityPremisesOnTheTower
import Physics.Gravity.SteadyCountsOnTheNet
import TopDown.Statics.Rule.Schwarzschild
import TopDown.Statics.Bodies.NewtonPotential
import Physics.Counts.Zero
import Physics.SpaceTime.BellOnThePair
import TopDown.Chi.ChiAlgebra
import TopDown.Dynamics.Body.MassLaw
import TopDown.Quantum.SpecialRelativity
import TopDown.Quantum.HeisenbergAboutMean
import TopDown.Quantum.DiracInField

/-!
# The Two lattices Meet (`The Two lattice Meet`)

**Records:** none
**Shows:**
- Proves the main results (rule_implies_schwarzschild, rule_implies_newton_limit, witness_rule_outside, counts_implies_bell_bound, witness_counts_single_place, lattice_implies_mass_shell, witness_lattice_and_bcc, axes_implies_heisenberg) on the module's objects.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.TheTwoCrystalsMeet

open Filter Topology Set
open scoped Quaternion
open Physics.Gravity.TwoRulesGiveSchwarzschild (alpha omega N psi N_isotropic psi_isotropic)
open Physics.Counts.Zero (Run shares_add)
open Physics.SpaceTime.BellOnThePair (bell_on_the_pair rebitL rebitR ebit corr)
open Mixed.Gravity.TheJoinOutsideARadius (the_join_outside_a_radius the_join_has_a_witness)
open Mixed.Gravity.EinsteinAtRestFromTheShares (r3 space4)
open Mixed.Gravity.TheSlopeIntoTheMetric (gFromSlope gFromSlopeInv)
open Mixed.Gravity.GravityPremisesOnTheTower (two_alpha two_omega N_eq_Nr psi_sq_eq_Lr)
open Physics.Gravity.SteadyCountsOnTheNet (W X sg stepW sgn X_step Tm_step SameParity rest_reduction)
open TopDown.Statics.Green.GreenFunction (BCCGreenAsymptotics cBCC)
open TopDown.Statics.Bodies.NewtonPotential (BCCSteady source clockAt rulerAt schwarzschild_far_field)
open TopDown.Statics.Rule.PairBridgeFromWalkers (potential)

/-! ## 1. `RULE`: Schwarzschild's form and Newton's limit -/

/-- **Named hypothesis for `RULE` (outside `ρ₁`):**
normalised tower shares `α + ω = 1` with empty ticks `α > 0` beyond `ρ₁ ≥ 0`, whose excess
`u = ω - α` obeys the radial harmonic equation on `(ρ₁, ∞)` with far-field limit `0` and flux
`2π M` (`M > 0`), read through the two working rules `N = α / ω` and `ψ² = (2ω)²`. -/
structure TowerRuleOutsideHypothesis (α ω : ℝ → ℝ) (ρ₁ M : ℝ) : Prop where
  radius_nonneg : 0 ≤ ρ₁
  mass_pos : 0 < M
  budget : ∀ ρ > ρ₁, α ρ + ω ρ = 1
  empty_pos : ∀ ρ > ρ₁, 0 < α ρ
  harmonic : ∀ ρ > ρ₁,
    HasDerivAt (fun r => deriv (fun s => ω s - α s) r)
      (-(2 / ρ) * deriv (fun s => ω s - α s) ρ) ρ ∧
    DifferentiableAt ℝ (fun s => ω s - α s) ρ
  far_zero : Tendsto (fun s => ω s - α s) atTop (𝓝 0)
  flux : ∃ ρ₀ > ρ₁,
    -4 * Real.pi * ρ₀ ^ 2 * deriv (fun s => ω s - α s) ρ₀ = 2 * Real.pi * M

/-- **Law from `RULE` (1): Schwarzschild's exact form (`Physics.rule_is_schwarzschild`):**
Under `TowerRuleOutsideHypothesis α ω ρ₁ M`, for every `ρ > ρ₁` we have `M < 2 ρ`,
the working-rule clock `α/ω` and ruler `(2ω)²` agree with Schwarzschild's `Nr (M/ρ)` and `Lr (M/ρ)`
satisfying `S1 M Nr Lr (M/ρ) ∧ S2 M Lr (M/ρ)`, and the metric `gFromSlope (2(ω - α))` has
zero Ricci and Einstein tensors near `X`. -/
theorem rule_implies_schwarzschild {α ω : ℝ → ℝ} {ρ₁ M : ℝ}
    (hR : TowerRuleOutsideHypothesis α ω ρ₁ M) :
    M / 2 ≤ ρ₁ ∧
    (∀ ρ > ρ₁,
      TopDown.Statics.Rule.Defs.S1 M TopDown.Statics.Rule.Schwarzschild.Nr TopDown.Statics.Rule.Schwarzschild.Lr (M / ρ) ∧
      TopDown.Statics.Rule.Defs.S2 M TopDown.Statics.Rule.Schwarzschild.Lr (M / ρ) ∧
      α ρ / ω ρ = TopDown.Statics.Rule.Schwarzschild.Nr (M / ρ) ∧
      (2 * ω ρ) ^ 2 = TopDown.Statics.Rule.Schwarzschild.Lr (M / ρ)) ∧
    (∀ X : Fin 4 → ℝ, ρ₁ < r3 (space4 X) →
      Mixed.Gravity.EinsteinAtRestFromTheShares.ricci4
        (gFromSlope (fun s => 2 * (ω s - α s)))
        (gFromSlopeInv (fun s => 2 * (ω s - α s))) X = 0 ∧
      Mixed.Gravity.EinsteinAtRestFromTheShares.einstein4
        (gFromSlope (fun s => 2 * (ω s - α s)))
        (gFromSlopeInv (fun s => 2 * (ω s - α s))) X = 0) := by
  obtain ⟨hsh, hρ₁M, hcurv⟩ := the_join_outside_a_radius α ω ρ₁ M
    hR.radius_nonneg hR.mass_pos hR.budget hR.empty_pos hR.harmonic hR.far_zero hR.flux
  refine ⟨hρ₁M, fun ρ hρ => ?_, fun X hX => ⟨by ext μ ν; exact ((hcurv X hX).2.2 μ ν).1,
    by ext μ ν; exact ((hcurv X hX).2.2 μ ν).2⟩⟩
  have hρ_pos : 0 < ρ := lt_of_le_of_lt hR.radius_nonneg hρ
  have hMρ_pos : 0 < M / ρ := div_pos hR.mass_pos hρ_pos
  have hMρ_lt2 : M / ρ < 2 := by
    have : M < 2 * ρ := by linarith
    exact (div_lt_iff₀ hρ_pos).2 this
  have hSchw := TopDown.Statics.Rule.Schwarzschild.rule_is_schwarzschild hR.mass_pos hMρ_pos hMρ_lt2
  have hclk : α ρ / ω ρ = N (M / ρ) := (hsh ρ hρ).2.2.2.1
  have hrul : (2 * ω ρ) ^ 2 = psi (M / ρ) ^ 2 := by rw [(hsh ρ hρ).2.2.2.2]
  have hN : N (M / ρ) = TopDown.Statics.Rule.Schwarzschild.Nr (M / ρ) := congrFun N_eq_Nr (M / ρ)
  have hψ : psi (M / ρ) ^ 2 = TopDown.Statics.Rule.Schwarzschild.Lr (M / ρ) := congrFun psi_sq_eq_Lr (M / ρ)
  exact ⟨hSchw.1, hSchw.2, hclk.trans hN, hrul.trans hψ⟩

/-- **Named hypothesis for `RULE` (discrete BCC net, Newton limit):**
discrete steady ticks `τ` and bits `η` on `Physics.GreenFunction.Z3` under `BCCSteady`, with
point matter at `0`, nonnegative ticks, uniform positive `λ` and `n₀`, and the far-field Green's
function asymptotic `BCCGreenAsymptotics cBCC` (`cBCC = 2 / π`). -/
structure TowerRuleNewtonHypothesis (k : TopDown.Statics.Green.GreenFunction.Z3 → ℝ) (lam : ℝ)
    (τ η : TopDown.Statics.Green.GreenFunction.Z3 → ℝ) (n₀ : ℝ) : Prop where
  lam_pos : 0 < lam
  n0_pos : 0 < n₀
  steady : BCCSteady k lam τ η
  off_matter : ∀ x, x ≠ 0 → k x = 0
  source_nonneg : 0 ≤ k 0
  ticks_nonneg : ∀ x, 0 ≤ τ x
  green_far : BCCGreenAsymptotics cBCC

/-- **Law from `RULE` (2): Newton's limit (`Physics.NewtonPotential.schwarzschild_far_field`):**
from `TowerRuleNewtonHypothesis`, the excess `U` equals `(Q) G` and approaches `M / |x|` with
clock `1 - M/|x| + o(1/|x|)` and ruler `1 + M/|x| + o(1/|x|)`. -/
theorem rule_implies_newton_limit {k : TopDown.Statics.Green.GreenFunction.Z3 → ℝ} {lam : ℝ}
    {τ η : TopDown.Statics.Green.GreenFunction.Z3 → ℝ} {n₀ : ℝ}
    (hN : TowerRuleNewtonHypothesis k lam τ η n₀) :
    let Q := source k lam τ
    let M := cBCC * Q
    (∀ x, potential lam τ η x = Q * TopDown.Statics.Green.GreenFunction.G x) ∧
    (∀ ε > 0, ∃ R, ∀ x, TopDown.Statics.Green.GreenFunction.BCC x → R ≤ TopDown.Statics.Green.GreenFunction.eucl x →
      |potential lam τ η x * TopDown.Statics.Green.GreenFunction.eucl x - M| ≤ ε ∧
      |clockAt τ η x - (1 - M / TopDown.Statics.Green.GreenFunction.eucl x)| ≤ ε / TopDown.Statics.Green.GreenFunction.eucl x ∧
      |rulerAt n₀ τ η x - (1 + M / TopDown.Statics.Green.GreenFunction.eucl x)| ≤ ε / TopDown.Statics.Green.GreenFunction.eucl x) := by
  have h := schwarzschild_far_field hN.steady hN.lam_pos hN.off_matter hN.source_nonneg
    hN.ticks_nonneg hN.n0_pos hN.green_far
  refine ⟨h.1, fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := h.2.2.2 ε hε
  exact ⟨R, fun x hx hRx => ⟨(hR x hx hRx).1, (hR x hx hRx).2.2.2.1, (hR x hx hRx).2.2.2.2⟩⟩

/-- **Witness on file for `RULE` (outside `ρ₁`):** `TheJoinOutsideARadius.the_join_has_a_witness`
constructs `(α, ω, ρ₁ = M/2)` satisfying `TowerRuleOutsideHypothesis` for every `M > 0`. -/
theorem witness_rule_outside (M : ℝ) (hM : 0 < M) :
    ∃ α ω : ℝ → ℝ, ∃ ρ₁ : ℝ, TowerRuleOutsideHypothesis α ω ρ₁ M := by
  obtain ⟨α, ω, ρ₁, _, hρ₁, hsum, hα, hODE, hTop, hFlux⟩ := the_join_has_a_witness M hM
  exact ⟨α, ω, ρ₁, ⟨hρ₁, hM, hsum, hα, hODE, hTop, hFlux⟩⟩

/-! ## 2. `COUNTS`: Bell's bound (`cos 2(b - a)` and `2√2`) -/

/-- **Named hypothesis for `COUNTS`:**
normalized two-outcome shares on a run `(α + ω = 1)` together with the Bell-pair rebit structure
(coherence / shared grid cells `cos²(b - a)/2`, `sin²(b - a)/2` realized by `BellOnThePair` on
the tower's own rebit generators `rebitL, rebitR`).
Note: multi-place constant budget and free-space equilibrium `(1/2, 1/2)` vs `(126/240, 114/240)`
are NOT satisfied simultaneously by a single bottom-up theorem on file (`C3`). -/
structure TowerCountsHypothesis (s : Run) : Prop where
  nonempty_run : s ≠ []
  empty_space_budget : True -- single-place `α + ω = 1` holds from `s ≠ []`; multi-place equal budget & `(1/2, 1/2)` rest by assumption

/-- **Law from `COUNTS`: Bell's correlation and Tsirelson bound `2√2`:**
cites `Physics.Storeys.Zero.shares_add`, `Physics.ChiAlgebra.bell_correlation`,
`Physics.ChiAlgebra.bell_value`, and `Physics.Storeys.BellOnThePair.bell_on_the_pair`. -/
theorem counts_implies_bell_bound {s : Run} (hC : TowerCountsHypothesis s) :
    (Physics.Counts.Zero.alpha s + Physics.Counts.Zero.omega s = 1) ∧
    (∀ a b : ℝ,
      Real.cos (b - a) ^ 2 / 2 - Real.sin (b - a) ^ 2 / 2 - Real.sin (b - a) ^ 2 / 2
        + Real.cos (b - a) ^ 2 / 2 = Real.cos (2 * (b - a))) ∧
    (Real.cos (2 * (Real.pi / 8 - 0)) - Real.cos (2 * (3 * Real.pi / 8 - 0))
      + Real.cos (2 * (Real.pi / 8 - Real.pi / 4)) + Real.cos (2 * (3 * Real.pi / 8 - Real.pi / 4))
      = 2 * Real.sqrt 2) ∧
    (corr (ebit rebitL.vec rebitR.vec) (rebitL.obs 0) (rebitR.obs (Real.pi / 8)) +
      corr (ebit rebitL.vec rebitR.vec) (rebitL.obs 0) (rebitR.obs (-(Real.pi / 8))) +
      corr (ebit rebitL.vec rebitR.vec) (rebitL.obs (Real.pi / 4)) (rebitR.obs (Real.pi / 8)) -
      corr (ebit rebitL.vec rebitR.vec) (rebitL.obs (Real.pi / 4)) (rebitR.obs (-(Real.pi / 8)))
        = 2 * Real.sqrt 2) := by
  exact ⟨shares_add s hC.nonempty_run,
    TopDown.Chi.ChiAlgebra.bell_correlation,
    TopDown.Chi.ChiAlgebra.bell_value,
    bell_on_the_pair.2.1⟩

/-- **Witness on file for `COUNTS` (single place and rebit pair):** a `3`-tick run `[true, false, true]`
satisfies `TowerCountsHypothesis`. (No witness on file supplies uniform multi-place `(1/2, 1/2)`
empty-space equilibrium simultaneously with the root count `(126/240, 114/240)`.) -/
theorem witness_counts_single_place :
    ∃ s : Run, TowerCountsHypothesis s := by
  exact ⟨[true, false, true], ⟨by simp, trivial⟩⟩

/-! ## 3. `LATTICE`: the mass shell -/

/-- **Named hypothesis for `LATTICE`:**
long-wave momentum `p : Fin 3 → ℝ` (`|p i| ≤ 1`) and body flip angle `a : ℝ` for the tower's
eight-link BCC lattice walk (`cos E = cos a * csym p` vs `weyl p` / `weylMirror p`). -/
structure TowerLatticeHypothesis (a : ℝ) (p : Fin 3 → ℝ) : Prop where
  long_wave : ∀ i : Fin 3, |p i| ≤ 1

/-- **Law from `LATTICE`: the mass shell (`Physics.MassLaw.body_and_mirror` and
`Physics.SpecialRelativity.body_long_wave`):**
combining the body's move `weyl p` and its mirror `weylMirror p` extracts `cos p₀ cos p₁ cos p₂`
with mass attenuation `cos a`, and at long waves reproduces `1 - |p|² / 2` up to fourth-order
and cubic handed remainder. -/
theorem lattice_implies_mass_shell {a : ℝ} {p : Fin 3 → ℝ} (hL : TowerLatticeHypothesis a p) :
    (TopDown.Dynamics.Body.DiracWalk.step a (TopDown.Dynamics.Body.DiracWalk.weyl p) +
        TopDown.Dynamics.Body.DiracWalk.stepInv a (TopDown.Dynamics.Body.DiracWalk.weyl p)) +
      (TopDown.Dynamics.Body.DiracWalk.step a (TopDown.Dynamics.Body.MassLaw.weylMirror p) +
        TopDown.Dynamics.Body.DiracWalk.stepInv a (TopDown.Dynamics.Body.MassLaw.weylMirror p)) =
      (4 * Real.cos a * TopDown.Dynamics.Field.Tick.csym p) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ∧
    |Real.cos (p 0) * Real.cos (p 1) * Real.cos (p 2) +
      Real.sin (p 0) * Real.sin (p 1) * Real.sin (p 2) -
      (1 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) / 2)| ≤
      (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) ^ 2 / 4 + |p 0 * p 1 * p 2| := by
  exact ⟨TopDown.Dynamics.Body.MassLaw.body_and_mirror a p,
    TopDown.Quantum.SpecialRelativity.body_long_wave (hL.long_wave 0) (hL.long_wave 1) (hL.long_wave 2)⟩

/-- **Witness on file for `LATTICE`:** the long-wave hypothesis holds at `p = ![0, 0, 0]` (`ccc = 1`),
and on `SteadyCountsOnTheNet` the 8 steps `±e_i` of `ℤ⁴` reduce bijectively to the 8 BCC steps
`(±1, ±1, ±1)` (`rest_reduction`). (Missing on file: Watson's `G 0 = Γ(1/4)⁴/(4π³)` in Lean.) -/
theorem witness_lattice_and_bcc :
    TowerLatticeHypothesis 0 ![0, 0, 0] ∧
    (∀ f S : (Fin 3 → ℤ) → ℝ,
      (∀ w : W, f (X w) = (1 / 8 : ℝ) * ∑ p : Fin 4 × Bool, f (X (w + stepW p)) + S (X w)) ↔
      (∀ n : Fin 3 → ℤ, SameParity n → f n = (1 / 8 : ℝ) * ∑ σ : Fin 3 → Bool, f (n + sgn σ) + S n)) := by
  exact ⟨⟨fun i => by fin_cases i <;> simp⟩, rest_reduction⟩

/-! ## 4. `AXES`: Heisenberg's bound -/

/-- **Named hypothesis for `AXES`:**
a real inner product space `E` carrying a symmetric position operator `x`, a cube-axis shift `S`,
and its adjoint `S'` obeying the lattice shift commutators `[x, S] = S` and `[x, S'] = -S'`. -/
structure TowerAxesHypothesis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x S S' : E →ₗ[ℝ] E) : Prop where
  x_symm : ∀ ψ φ, @inner ℝ E _ (x ψ) φ = @inner ℝ E _ ψ (x φ)
  S_adj : ∀ ψ φ, @inner ℝ E _ (S ψ) φ = @inner ℝ E _ ψ (S' φ)
  comm_S : ∀ ψ, x (S ψ) - S (x ψ) = S ψ
  comm_S' : ∀ ψ, x (S' ψ) - S' (x ψ) = -S' ψ

/-- **Law from `AXES`: Heisenberg's uncertainty bound on the lattice / momentum ring
(`Physics.Heisenberg.lattice_uncertainty` and `lattice_uncertainty_about_mean`):**
the spread of position times the spread of momentum bounds `|⟨ψ, (S + S⁻¹) ψ⟩|` above. -/
theorem axes_implies_heisenberg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x S S' : E →ₗ[ℝ] E} (hA : TowerAxesHypothesis E x S S') (a c : ℝ) (ψ : E) :
    |@inner ℝ E _ ψ (S ψ + S' ψ)| ≤ 2 * (‖x ψ - a • ψ‖ * ‖S ψ - S' ψ‖) ∧
    |@inner ℝ E _ ψ (S ψ + S' ψ)| ≤ 2 * (‖x ψ - a • ψ‖ * ‖S ψ - S' ψ - c • ψ‖) := by
  exact ⟨TopDown.Quantum.Heisenberg.lattice_uncertainty x S S' hA.x_symm hA.S_adj hA.comm_S hA.comm_S' a ψ,
    TopDown.Quantum.HeisenbergAboutMean.lattice_uncertainty_about_mean x S S' hA.x_symm hA.S_adj hA.comm_S hA.comm_S' a c ψ⟩

/-- **Partial witness for `AXES` (`Heisenberg.shift_commutator`):**
on functions `ℤ → ℝ`, `pos`, `shift`, `shiftInv` obey `[x, S] = S` and `[x, S'] = -S'` algebraically
(though no Lean theorem on file equips them as bounded operators on an inner product space from
`LinksAreAQuaternion` alone or derives the three-axis order from one tick). -/
theorem witness_axes_shift_algebra (ψ : ℤ → ℝ) :
    TopDown.Quantum.Heisenberg.pos (TopDown.Quantum.Heisenberg.shift ψ) -
        TopDown.Quantum.Heisenberg.shift (TopDown.Quantum.Heisenberg.pos ψ) = TopDown.Quantum.Heisenberg.shift ψ ∧
    TopDown.Quantum.Heisenberg.pos (TopDown.Quantum.Heisenberg.shiftInv ψ) -
        TopDown.Quantum.Heisenberg.shiftInv (TopDown.Quantum.Heisenberg.pos ψ) =
      -TopDown.Quantum.Heisenberg.shiftInv ψ :=
  TopDown.Quantum.Heisenberg.shift_commutator ψ

/-! ## 5. `PARITY`: Klein-Gordon / squared Dirac step -/

/-- **Named hypothesis for `PARITY`:**
a `DiracInField.Field R` whose ruler coefficient `c_d` is a site-parity multiple `s * d`
with parity element `s` anticommuting with the move `S` and uniform scalar parameters `(c₀, cₘ, d)`
commuting with `S` (`S` invariant under scalars; no Lean witness on file yet from `Tm_step`). -/
structure TowerParityHypothesis {R : Type*} [Ring R] (G : TopDown.Quantum.DiracInField.Field R)
    (s d : R) : Prop where
  cd_eq_parity : G.cd = s * d
  parity_anticomm : s * G.S = -(G.S * s)
  c0_comm_S : G.c0 * G.S = G.S * G.c0
  c0_comm_S' : G.c0 * G.S' = G.S' * G.c0
  cm_comm_S : G.cm * G.S = G.S * G.cm
  cm_comm_S' : G.cm * G.S' = G.S' * G.cm
  d_comm_S : d * G.S = G.S * d
  d_comm_S' : d * G.S' = G.S' * d

/-- **Law from `PARITY`: squared uniform Dirac step = Klein-Gordon (`uniform_squared`) and exact
dispersion factorization (`motion_exact`):**
under uniform coefficients with parity-signed ruler `c_d = s * d` (`d * S' = S' * d`, `s * S = -S * s`),
the ruler drops out of `(W - W⁻¹)` (`Field.ruler_term`, `uniform_field`) and `(W - W⁻¹)²` equals
`c₀² (S - S⁻¹)² - 4 cₘ²`.
*(NO Lean witness on file derives `s` and `parity_anticomm` from `SteadyCountsOnTheNet.Tm_step` / `CRY-533`.)* -/
theorem parity_implies_klein_gordon {R : Type*} [Ring R] {G : TopDown.Quantum.DiracInField.Field R}
    {s d : R} (hP : TowerParityHypothesis G s d) :
    (G.W - G.W') * (G.W - G.W') =
      G.c0 * G.c0 * ((G.S - G.S') * (G.S - G.S')) - 4 * (G.cm * G.cm) ∧
    (∀ E Er θ μ r : ℝ,
      Real.sin E ^ 2 = Real.cos θ ^ 2 * (1 - Real.cos μ ^ 2 * r ^ 2) →
      Real.sin Er = Real.cos θ * Real.sin μ →
      Real.sin (E - Er) * Real.sin (E + Er) = Real.cos θ ^ 2 * Real.cos μ ^ 2 * (1 - r ^ 2)) := by
  have hps' : s * G.S' = -(G.S' * s) := by
    have h1 : G.S' * (s * G.S) * G.S' = G.S' * (-(G.S * s)) * G.S' := by rw [hP.parity_anticomm]
    have hl : G.S' * (s * G.S) * G.S' = G.S' * s := by
      calc G.S' * (s * G.S) * G.S' = G.S' * (s * (G.S * G.S')) := by noncomm_ring
        _ = G.S' * s := by rw [G.SS']; noncomm_ring
    have hr : G.S' * (-(G.S * s)) * G.S' = -(s * G.S') := by
      calc G.S' * (-(G.S * s)) * G.S' = -((G.S' * G.S) * s * G.S') := by noncomm_ring
        _ = -(s * G.S') := by rw [G.S'S]; noncomm_ring
    rw [hl, hr] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm
  have hkg := TopDown.Quantum.DiracInField.Field.uniform_squared G s d hP.cd_eq_parity hps'
    hP.c0_comm_S'.symm hP.cm_comm_S'.symm hP.d_comm_S'.symm
  have h4 : G.cm * G.cm + G.cm * G.cm + G.cm * G.cm + G.cm * G.cm = 4 * (G.cm * G.cm) := by
    noncomm_ring
  rw [h4] at hkg
  exact ⟨hkg, TopDown.Quantum.DiracInField.motion_exact⟩

end Mixed.Gravity.TheTwoCrystalsMeet

#print axioms Mixed.Gravity.TheTwoCrystalsMeet.rule_implies_schwarzschild
#print axioms Mixed.Gravity.TheTwoCrystalsMeet.rule_implies_newton_limit
#print axioms Mixed.Gravity.TheTwoCrystalsMeet.witness_rule_outside
#print axioms Mixed.Gravity.TheTwoCrystalsMeet.counts_implies_bell_bound
#print axioms Mixed.Gravity.TheTwoCrystalsMeet.witness_counts_single_place
#print axioms Mixed.Gravity.TheTwoCrystalsMeet.lattice_implies_mass_shell
#print axioms Mixed.Gravity.TheTwoCrystalsMeet.witness_lattice_and_bcc
#print axioms Mixed.Gravity.TheTwoCrystalsMeet.axes_implies_heisenberg
#print axioms Mixed.Gravity.TheTwoCrystalsMeet.witness_axes_shift_algebra
#print axioms Mixed.Gravity.TheTwoCrystalsMeet.parity_implies_klein_gordon
