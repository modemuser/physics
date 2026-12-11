import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Gravity.CountsAreWalkers
import Physics.SpaceTime.RuleInTimeOnLinks
import TopDown.Statics.Rule.Schwarzschild
import TopDown.Statics.Rule.PairBridgeFromWalkers
import TopDown.Statics.Light.RedshiftAndDelay
import TopDown.Body.SteadyAndAxis
import TopDown.Statics.Light.LightBending

/-!
# The gravity block's premises (RULE, STEADY) for the model's own objects, and the adoptions

**Records:** CRY-738, CRY-739
**Shows:**
- the model's net (`Rule In Time On Links.chain Net`, eight links a place, `Fin 4 → ZMod n`) is an instance of the abstract net of `CountsAreWalkers` (`nbT`, `revT`, the two net conditions); stationary link counts under the model's scattering chances have the mean-value property over the eight neighbours (`chain mean.
- RULE. the model's shares `α, ω` and the old `Tr, Hr` agree: `2α = Tr`, `2ω = Hr`, `N = Nr`, `ψ² = Lr` (`two_alpha`, `two_omega`, `N_eq_Nr`, `psi_sq_eq_Lr`).
- Adoptions (old theorem applied, the model's `N`, `ψ²` in place of `Nr`, `Lr`): `chain schwarzschild` (`rule_is_schwarzschild`), `chain horizon`, `chain surface gravity`, `chain hawking temperature`, `chain schwarzschild at place` (the whole chain from stationary counts), `chain redshift`, `chain redshift shares`,.
- STEADY. the model's tick, as a ℂ-linear map `RC` on link amounts, is the complexification of the old `scatter` (`RC_ofReal`), is the same at every tick, and has the uniform mode `RC 1 = 1` (`RC_one`); hence `chain steady phase` (`Body/SteadyAndAxis.steady_phase` for `RC`): a mode has the same phase per tick at every.
**Does not show:**
- That the walk in a field (non-uniform clock and ruler) is a rule the same at every tick on the E8 construction: the model's net here is uniform, and the field enters only through the shares (STEADY in a field is carried, `hE` in `chain redshift steady`); that the budget is uniform (carried as `htot`; on a closed box.
**Rests on:** ClockAndRulerRules, HarmonicShares, LimitSpherePlaceCount, RadialHarmonicExcess
-/

namespace Mixed.Gravity.GravityPremisesOnTheTower

open Finset Physics.SpaceTime.RuleInTimeOnLinks Physics.Gravity.CountsAreWalkers
  Physics.Gravity.TwoRulesGiveSchwarzschild

set_option linter.unusedSectionVars false

section Tower

variable (n : ℕ) [NeZero n]

/-- The eight directed links at a place: direction `i`, forward or back. -/
abbrev Dir := Fin 4 × Bool

/-- Neighbour of `x` along `c`. -/
def nbT (x : Place n) (c : Dir) : Place n := x + step n c.2 c.1

/-- The link on which a walker that left `x` along `c` arrives. -/
def revT (_x : Place n) (c : Dir) : Dir := (c.1, !c.2)

lemma nbT_nbT (x : Place n) (c : Dir) : nbT n (nbT n x c) (revT n x c) = x := by
  obtain ⟨i, b⟩ := c
  simp [nbT, revT, step_not, add_assoc]

lemma revT_revT (x : Place n) (c : Dir) : revT n (nbT n x c) (revT n x c) = c := by
  obtain ⟨i, b⟩ := c
  simp [revT]

lemma qq_dir : qq Dir = 8 := by simp [qq]

lemma card_dir : Fintype.card Dir = 8 := by simp

/-- **Stationary link counts on the tower's net have the mean-value property.** -/
theorem tower_mean_value (f : Place n → Dir → ℝ) (hf : Balance (nbT n) (revT n) f) (x : Place n) :
    8 * count f x = ∑ c, count f (nbT n x c) := by
  have := stationary_mean_value (nbT_nbT n) (revT_revT n) (by rw [card_dir]; norm_num) hf x
  rwa [qq_dir] at this

/-- **A harmonic place count is the count of stationary links.** -/
theorem tower_harmonic_stationary (m : Place n → ℝ)
    (hm : ∀ x, 8 * m x = ∑ c, m (nbT n x c)) :
    Balance (nbT n) (revT n)
      (fun x c => 1 / (2 * (qq Dir - 2)) * (m (nbT n x c) + (1 - 4 / qq Dir) * m x)) ∧
    ∀ x, count (fun x c => 1 / (2 * (qq Dir - 2)) * (m (nbT n x c) + (1 - 4 / qq Dir) * m x)) x
      = m x :=
  harmonic_gives_stationary (nbT_nbT n) (revT_revT n) (by rw [card_dir]; norm_num) m
    (fun x => by rw [qq_dir]; exact hm x)

/-- The tower's hop kernel: a walker at `y` hops to `x` along one of the eight links, uniformly
(`P x y` is `1/8` times the number of links from `x` to `y`). -/
noncomputable def P (x y : Place n) : ℝ :=
  (1 / 8) * ((univ.filter (fun c : Dir => nbT n x c = y)).card : ℝ)

lemma sum_P (x : Place n) (g : Place n → ℝ) :
    ∑ y, P n x y * g y = (1 / 8) * ∑ c : Dir, g (nbT n x c) := by
  have h1 : ∀ y : Place n, ((univ.filter (fun c : Dir => nbT n x c = y)).card : ℝ) * g y =
      ∑ c ∈ univ.filter (fun c : Dir => nbT n x c = y), g (nbT n x c) := by
    intro y
    rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.1 hc).2])]
    simp
  calc ∑ y, P n x y * g y
      = (1 / 8) * ∑ y, ((univ.filter (fun c : Dir => nbT n x c = y)).card : ℝ) * g y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by unfold P; ring)
    _ = (1 / 8) * ∑ y, ∑ c ∈ univ.filter (fun c : Dir => nbT n x c = y), g (nbT n x c) := by
        rw [Finset.sum_congr rfl (fun y _ => h1 y)]
    _ = (1 / 8) * ∑ c : Dir, g (nbT n x c) := by
        rw [Finset.sum_fiberwise (univ : Finset Dir) (fun c => nbT n x c) (fun c => g (nbT n x c))]

lemma sum_P_one (x : Place n) : ∑ y, P n x y = 1 := by
  have := sum_P n x (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, card_dir, nsmul_eq_mul] at this
  rw [this]; norm_num

end Tower

/-! ## RULE: the tower's shares are the old `Tr`, `Hr` -/

section Rule

lemma two_alpha (U : ℝ) : 2 * alpha U = TopDown.Statics.Rule.Schwarzschild.Tr U := by
  unfold alpha TopDown.Statics.Rule.Schwarzschild.Tr; ring

lemma two_omega (U : ℝ) : 2 * omega U = TopDown.Statics.Rule.Schwarzschild.Hr U := by
  unfold omega TopDown.Statics.Rule.Schwarzschild.Hr; ring

/-- The tower's clock `α/ω` is the old `Nr = Tr/Hr`. -/
lemma N_eq_Nr : N = TopDown.Statics.Rule.Schwarzschild.Nr := by
  funext U
  unfold N TopDown.Statics.Rule.Schwarzschild.Nr
  rw [← two_alpha, ← two_omega]
  rw [mul_div_mul_left _ _ (two_ne_zero)]

/-- The tower's ruler `ψ²` is the old `Lr = Hr²`. -/
lemma psi_sq_eq_Lr : (fun U => psi U ^ 2) = TopDown.Statics.Rule.Schwarzschild.Lr := by
  funext U
  unfold psi TopDown.Statics.Rule.Schwarzschild.Lr
  rw [← two_omega]

variable (n : ℕ) [NeZero n]

/-- **MeanSteady from a harmonic potential.** If `U` is the mean of its eight neighbours, ticks
`λ Tr U` and bits `λ Hr U` are an exact mean steady state of the old crystal (no reservoir, no
conversion off matter) with the tower's hop kernel. -/
theorem tower_meanSteady_of_harmonic {lam : ℝ} {U : Place n → ℝ}
    (hU : ∀ x, 8 * U x = ∑ c, U (nbT n x c)) :
    TopDown.Statics.Rule.PairBridgeFromWalkers.MeanSteady (P n) (fun _ => 0) (fun _ => 0) lam
      (fun x => lam * TopDown.Statics.Rule.Schwarzschild.Tr (U x)) (fun x => lam * TopDown.Statics.Rule.Schwarzschild.Hr (U x)) := by
  have key : ∀ x, ∑ c : Dir, U (nbT n x c) = 8 * U x := fun x => (hU x).symm
  constructor
  · intro x
    simp only [zero_mul, add_zero]
    rw [show (∑ y, P n x y * (lam * TopDown.Statics.Rule.Schwarzschild.Tr (U y))) =
        lam * (∑ y, P n x y * TopDown.Statics.Rule.Schwarzschild.Tr (U y)) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by ring)]
    rw [sum_P]
    simp only [TopDown.Statics.Rule.Schwarzschild.Tr, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, card_dir, nsmul_eq_mul, key]
    push_cast; ring
  · intro x
    simp only [zero_mul, add_zero]
    rw [show (∑ y, P n x y * (lam * TopDown.Statics.Rule.Schwarzschild.Hr (U y))) =
        lam * (∑ y, P n x y * TopDown.Statics.Rule.Schwarzschild.Hr (U y)) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by ring)]
    rw [sum_P]
    simp only [TopDown.Statics.Rule.Schwarzschild.Hr, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, card_dir, nsmul_eq_mul, key]
    push_cast; ring

/-- **MeanSteady from stationary links.** Ticks and bits that are each stationary on the tower's
links under its scattering chances have place counts forming an exact mean steady state. -/
theorem tower_meanSteady_of_balance (lam : ℝ) (ft fh : Place n → Dir → ℝ)
    (hft : Balance (nbT n) (revT n) ft) (hfh : Balance (nbT n) (revT n) fh) :
    TopDown.Statics.Rule.PairBridgeFromWalkers.MeanSteady (P n) (fun _ => 0) (fun _ => 0) lam (count ft) (count fh) := by
  constructor
  · intro x
    simp only [zero_mul, add_zero]
    rw [sum_P]
    have := tower_mean_value n ft hft x
    linarith
  · intro x
    simp only [zero_mul, add_zero]
    rw [sum_P]
    have := tower_mean_value n fh hfh x
    linarith

/-- **A mean steady state of the tower's net has a harmonic potential** (old `potential_harmonic`). -/
theorem tower_harmonic_of_meanSteady {lam : ℝ} {τ η : Place n → ℝ}
    (hs : TopDown.Statics.Rule.PairBridgeFromWalkers.MeanSteady (P n) (fun _ => 0) (fun _ => 0) lam τ η) (x : Place n) :
    8 * TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam τ η x = ∑ c, TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam τ η (nbT n x c) := by
  have h := TopDown.Statics.Rule.PairBridgeFromWalkers.potential_harmonic hs (x := x) rfl
  rw [sum_P] at h
  rw [h]; ring

/-- **RULE supplied for the tower.** Stationary tick links and stationary bit links on the tower's
net (the tower's scattering chances), the budget `τ + η = 2λ` (P1, carried): then the potential
`U = (η - τ)/λ` is harmonic over the eight neighbours, ticks are `λ Tr U`, bits are `λ Hr U`,
the clock `τ/η` is the tower's `N U` and the ruler `(η/λ)²` is the tower's `ψ²`. -/
theorem tower_rule_supplied {lam : ℝ} (hlam : 0 < lam) (ft fh : Place n → Dir → ℝ)
    (hft : Balance (nbT n) (revT n) ft) (hfh : Balance (nbT n) (revT n) fh)
    (htot : ∀ x, count ft x + count fh x = 2 * lam) (x : Place n) :
    (8 * TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x =
        ∑ c, TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) (nbT n x c)) ∧
    count ft x = lam * TopDown.Statics.Rule.Schwarzschild.Tr (TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x) ∧
    count fh x = lam * TopDown.Statics.Rule.Schwarzschild.Hr (TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x) ∧
    count ft x / count fh x = N (TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x) ∧
    (count fh x / lam) ^ 2 = psi (TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x) ^ 2 := by
  have hs := tower_meanSteady_of_balance n lam ft fh hft hfh
  have hb := TopDown.Statics.Rule.PairBridgeFromWalkers.site_bridge hlam htot x
  refine ⟨tower_harmonic_of_meanSteady n hs x, hb.1, hb.2.1, ?_, ?_⟩
  · rw [hb.1, hb.2.1, mul_div_mul_left _ _ hlam.ne', N_eq_Nr]; rfl
  · rw [hb.2.1, mul_div_cancel_left₀ _ hlam.ne', psi_form]; rfl

end Rule


/-! ## Adoptions of the RULE theorems: Schwarzschild, horizon, Hawking -/

section Adoptions

lemma Nr_eq' (U : ℝ) : TopDown.Statics.Rule.Schwarzschild.Nr U = N U := (congrFun N_eq_Nr U).symm
lemma Lr_eq' (U : ℝ) : TopDown.Statics.Rule.Schwarzschild.Lr U = psi U ^ 2 := (congrFun psi_sq_eq_Lr U).symm

/-- **Schwarzschild's metric for the tower** (box CRY-188; old STA-020 `rule_is_schwarzschild`).
The tower's clock `N = α/ω` and ruler `ψ² = (2ω)²` satisfy both Schwarzschild conditions
`S1` (`N² = 1 - 2M/R`, `R = (M/u)·ψ²`) and `S2` (radial proper length) for every `0 < u < 2`,
`u = M/ρ`. Assumptions carried: the two working rules (they are the definitions of `N`, `ψ`);
that the counts have the form `α = (1 - U/2)/2` (see `tower_rule_supplied` for its derivation from
stationary links on the tower's net plus the budget). -/
theorem tower_schwarzschild {M u : ℝ} (hM : 0 < M) (hu0 : 0 < u) (hu2 : u < 2) :
    TopDown.Statics.Rule.Defs.S1 M N (fun U => psi U ^ 2) u ∧ TopDown.Statics.Rule.Defs.S2 M (fun U => psi U ^ 2) u := by
  have h := TopDown.Statics.Rule.Schwarzschild.rule_is_schwarzschild hM hu0 hu2
  rwa [← N_eq_Nr, ← psi_sq_eq_Lr] at h

/-- **The horizon of the tower** (old `horizon`): the clock stops exactly at `u = 2`, where the
areal radius `(M/2)·ψ² = 2M`. -/
theorem tower_horizon {M : ℝ} :
    (∀ u : ℝ, 0 < u → (N u = 0 ↔ u = 2)) ∧ M / 2 * psi 2 ^ 2 = 2 * M := by
  have h := @TopDown.Statics.Rule.Schwarzschild.horizon M
  simp only [Nr_eq', Lr_eq'] at h
  exact h

/-- **Surface gravity** `κ = (dN/dr)/ψ² = 1/(4M)` at the tower's horizon `r = M/2` (old
`surface_gravity`). -/
theorem tower_surface_gravity {M : ℝ} (hM : 0 < M) :
    deriv (fun r => N (M / r)) (M / 2) / psi 2 ^ 2 = 1 / (4 * M) := by
  have h := TopDown.Statics.Rule.Schwarzschild.surface_gravity hM
  simp only [Nr_eq', Lr_eq'] at h
  exact h

/-- **Hawking's temperature** `T_H = κ/(2π) = 1/(8πM)` of the tower's horizon (box CRY-082; old
`hawking_temperature`). Units `G = c = ħ = k_B = 1`; this is the surface gravity divided by `2π`
(the full turn, the model's unit), the Hawking/Unruh relation `T = κ/2π` is not derived. -/
theorem tower_hawking_temperature {M : ℝ} (hM : 0 < M) :
    deriv (fun r => N (M / r)) (M / 2) / psi 2 ^ 2 / (2 * Real.pi) = 1 / (8 * Real.pi * M) := by
  have h := TopDown.Statics.Rule.Schwarzschild.hawking_temperature hM
  simp only [Nr_eq', Lr_eq'] at h
  exact h

/-- **The chain, at a place of the tower's net.** Stationary tick and bit links on the tower's net,
the budget `τ + η = 2λ` (carried), and `0 < U < 2` at the place: the Schwarzschild conditions hold
for the tower's clock and ruler at the place's potential `U`, and the clock `τ/η` and ruler
`(η/λ)²` read off the place's counts are `N U` and `ψ² U`. -/
theorem tower_schwarzschild_at_place (n : ℕ) [NeZero n] {M lam : ℝ} (hM : 0 < M) (hlam : 0 < lam)
    (ft fh : Place n → Dir → ℝ) (hft : Balance (nbT n) (revT n) ft)
    (hfh : Balance (nbT n) (revT n) fh)
    (htot : ∀ x, count ft x + count fh x = 2 * lam) (x : Place n)
    (h0 : 0 < TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x)
    (h2 : TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x < 2) :
    count ft x / count fh x = N (TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x) ∧
    (count fh x / lam) ^ 2 = psi (TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x) ^ 2 ∧
    TopDown.Statics.Rule.Defs.S1 M N (fun U => psi U ^ 2) (TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x) ∧
    TopDown.Statics.Rule.Defs.S2 M (fun U => psi U ^ 2) (TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x) := by
  have h := tower_rule_supplied n hlam ft fh hft hfh htot x
  exact ⟨h.2.2.2.1, h.2.2.2.2, (tower_schwarzschild hM h0 h2).1, (tower_schwarzschild hM h0 h2).2⟩

/-! ## STEADY: one phase per tick, and the redshift -/

lemma N_ne_zero {U : ℝ} (h1 : -2 < U) (h2 : U < 2) : N U ≠ 0 := by
  rw [N_form h1]
  exact div_ne_zero (by linarith) (by linarith)

/-- **Redshift at the tower's clocks** (box CRY-084; old STA-037 `redshift`). Two places with
potentials `U_A`, `U_B` in `(-2, 2)` read one steady mode: its phase per tick `E_A = E_B` is the
same at both ends (STEADY, carried as `hE`; the tower's tick is the same every tick,
`tower_steady_phase`); a clock at a place runs at the tower's rate `N U`, so the read frequencies
are in the inverse ratio of the clocks. -/
theorem tower_redshift_steady {EA EB UA UB : ℝ} (hE : EA = EB) (hE0 : EA ≠ 0)
    (hA1 : -2 < UA) (hA2 : UA < 2) (hB1 : -2 < UB) (hB2 : UB < 2) :
    (EA / N UA) / (EB / N UB) = N UB / N UA := by
  subst hE
  exact TopDown.Statics.Light.RedshiftAndDelay.redshift EA (N UA) (N UB) hE0 (N_ne_zero hA1 hA2)
    (N_ne_zero hB1 hB2)

/-- The same in the tower's two shares: `(αB ωA)/(αA ωB)`. -/
theorem tower_redshift_shares {E UA UB : ℝ} (hE0 : E ≠ 0)
    (hA1 : -2 < UA) (hA2 : UA < 2) (hB1 : -2 < UB) (hB2 : UB < 2) :
    (E / N UA) / (E / N UB) = (alpha UB * omega UA) / (alpha UA * omega UB) := by
  have := TopDown.Statics.Light.RedshiftAndDelay.redshift_shares E (alpha UA) (omega UA) (alpha UB) (omega UB)
    hE0 (alpha_pos hA2).ne' (omega_pos hA1).ne' (alpha_pos hB2).ne' (omega_pos hB1).ne'
  exact this

lemma N_ne_zero_isotropic {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (h : M < 2 * ρ) :
    N (M / ρ) ≠ 0 := by
  have h2 : M / ρ < 2 := by rw [div_lt_iff₀ hρ]; linarith
  have h1 : -2 < M / ρ := by have : 0 ≤ M / ρ := by positivity
                             linarith
  exact N_ne_zero h1 h2

/-- **Redshift round one body, for the tower** (old `redshift_schwarzschild`): for light of one
steady phase per tick `E` between isotropic radii `ρ_A`, `ρ_B` outside the horizon, the squared
ratio of read frequencies is `(1 - 2M/R_B)/(1 - 2M/R_A)` with the areal radii `R = ρ ψ²`. -/
theorem tower_redshift_schwarzschild {E M ρA ρB : ℝ} (hE : E ≠ 0) (hM : 0 ≤ M)
    (hA : 0 < ρA) (hB : 0 < ρB) (hMA : M < 2 * ρA) (hMB : M < 2 * ρB) :
    ((E / N (M / ρA)) / (E / N (M / ρB))) ^ 2 =
      (1 - 2 * M / (ρB * psi (M / ρB) ^ 2)) / (1 - 2 * M / (ρA * psi (M / ρA) ^ 2)) :=
  TopDown.Statics.Light.RedshiftAndDelay.redshift_schwarzschild E (N (M / ρA)) (N (M / ρB)) M
    (ρA * psi (M / ρA) ^ 2) (ρB * psi (M / ρB) ^ 2) hE (N_ne_zero_isotropic hM hA hMA)
    (N_ne_zero_isotropic hM hB hMB) (N_sq_areal M ρA hA hM) (N_sq_areal M ρB hB hM)

/-- **Delay of light: the exact slowness of the tower** (old STA-039 `slowness_exact` at
`u = U/2`): the tower's ruler over clock, `ψ²/N`, is `1 + 2U + (U/2)²(7 + U/2)/(1 - U/2)`: first
order `2U`, half from the clock and half from the ruler. -/
theorem tower_slowness_exact {U : ℝ} (h1 : -2 < U) (h2 : U < 2) :
    psi U ^ 2 / N U = 1 + 2 * U + (U / 2) ^ 2 * (7 + U / 2) / (1 - U / 2) := by
  have hu : 1 - U / 2 ≠ 0 := by linarith
  have hu' : 1 + U / 2 ≠ 0 := by linarith
  have := TopDown.Statics.Light.RedshiftAndDelay.slowness_exact (U / 2) hu hu'
  rw [psi_form, N_form' h1]
  rw [this]; ring

/-- **Shapiro delay, first order** (box CRY-085; old `delay_first_order`): the extra time along a
straight path past the mass at distance `b`, from `a` before the nearest point to `d` after it,
with the excess slowness `2U`, `U = M/r`, `r = √(x² + b²)`, is `2M (arsinh (d/b) + arsinh (a/b))`.
The path is taken straight and the time is `∫ ψ²/N dx` (light goes at `N/ψ²`); the bending of the
path changes the time only at second order (not shown). -/
theorem tower_delay_first_order (M b a d : ℝ) (hb : 0 < b) :
    ∫ x in (-a)..d, 2 * (M / √(x ^ 2 + b ^ 2)) =
      2 * M * (Real.arsinh (d / b) + Real.arsinh (a / b)) := by
  have h : (fun x : ℝ => 2 * (M / √(x ^ 2 + b ^ 2))) = fun x => 2 * M / √(x ^ 2 + b ^ 2) :=
    funext fun x => by ring
  rw [h]
  exact TopDown.Statics.Light.RedshiftAndDelay.delay_first_order M b a d hb

/-! ### STEADY on the tower's tick -/

section Steady

variable (n : ℕ) [NeZero n] (hn : 2 ≤ n)

/-- The tower's tick as a ℂ-linear map on link amounts: `(RC f) e = (1/4) · (sum of what arrived
at the start of `e`) - f (rev e)`, the old `scatter` with `q = 8`. -/
noncomputable def RC : (Link n → ℂ) →ₗ[ℂ] (Link n → ℂ) where
  toFun f := fun e =>
    (1 / 4 : ℂ) * ∑ e' ∈ univ.filter (fun e' => (towerNet n hn).dst e' = (towerNet n hn).src e),
      f e' - f ((towerNet n hn).rev e)
  map_add' f g := by
    funext e
    simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c f := by
    funext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring

/-- `RC` is the old `scatter` (`q = 8`) on real amounts. -/
theorem RC_ofReal (f : Link n → ℝ) :
    RC n hn (fun e => (f e : ℂ)) = fun e =>
      ((Physics.Util.FiniteNet.scatter (towerNet n hn) 8 f e : ℝ) : ℂ) := by
  funext e
  simp only [RC, LinearMap.coe_mk, AddHom.coe_mk, Physics.Util.FiniteNet.scatter,
    Physics.Util.FiniteNet.Net.p]
  push_cast
  ring

/-- The uniform mode is a steady mode of the tower's tick: eigenvalue `1`. -/
theorem RC_one : RC n hn (fun _ => (1 : ℂ)) = (1 : ℂ) • (fun _ => (1 : ℂ)) := by
  funext e
  have hc : (univ.filter (fun e' => (towerNet n hn).dst e' = (towerNet n hn).src e)).card = 8 :=
    tower_deg n hn _
  simp only [RC, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_const, nsmul_eq_mul, hc,
    Pi.smul_apply, smul_eq_mul]
  push_cast; norm_num

/-- **STEADY supplied for the tower's tick** (old `Body/SteadyAndAxis.steady_phase`, applied to `RC`):
a state that starts at an eigenmode of the tower's tick, `RC φ = z φ`, `z ≠ 0`, is `z^t φ` at every
tick and the phase per tick is `z` at every link where the mode is not nothing: the same at both
ends of a path. The tick is the same at every tick (it does not depend on `t`); that is what a
field that stays the same is for the tower. -/
theorem tower_steady_phase (z : ℂ) (hz : z ≠ 0) (φ : Link n → ℂ) (hφ : RC n hn φ = z • φ)
    (ψ : ℕ → Link n → ℂ) (h0 : ψ 0 = φ) (hψ : ∀ t, ψ (t + 1) = RC n hn (ψ t))
    (t : ℕ) (a b : Link n) (ha : φ a ≠ 0) (hb : φ b ≠ 0) :
    ψ (t + 1) a / ψ t a = z ∧ ψ (t + 1) b / ψ t b = z :=
  TopDown.Body.SteadyAndAxis.steady_phase (RC n hn) z hz φ hφ ψ h0 hψ t a b ha hb

end Steady

end Adoptions

/-! ## STEP (first order): the tower's clock and ruler as the ray Hamiltonian -/

section Bending

open TopDown.Statics.Light.LightBending

/-- The tower's ray Hamiltonian at mass `M`: its clock times the body's energy of the momentum in
ruler lengths, `H = N(M/r) · E(|p|/ψ²(M/r))`, `r = |x|`. STEP (that a body follows the rays of this
`H`) is carried: it is the form of the old `LightBending.H`, with the tower's `N`, `ψ²` in place of
`√(1 - 2αM/r)`, `√(1 + 2βM/r)`. -/
noncomputable def towerH (E : ℝ → ℝ) (M X Y P Q : ℝ) : ℝ :=
  N (M / rad X Y) * E (rad P Q / psi (M / rad X Y) ^ 2)

lemma hasDerivAt_N_M {r : ℝ} (hr : 0 < r) : HasDerivAt (fun M : ℝ => N (M / r)) (-1 / r) 0 := by
  have hq : HasDerivAt (fun M : ℝ => (1 - M / r / 2) / (1 + M / r / 2)) (-1 / r) 0 := by
    have h1 : HasDerivAt (fun M : ℝ => 1 - M / r / 2) (-(1 / r / 2)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).div_const r).div_const 2).const_sub 1
    have h2 : HasDerivAt (fun M : ℝ => 1 + M / r / 2) (1 / r / 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).div_const r).div_const 2).const_add 1
    have := h1.div h2 (by norm_num)
    convert this using 1
    simp; field_simp; ring
  refine hq.congr_of_eventuallyEq ?_
  have hcont : Continuous (fun M : ℝ => M / r) := continuous_id.div_const r
  have hev : ∀ᶠ M in nhds (0 : ℝ), -2 < M / r :=
    hcont.continuousAt.eventually (lt_mem_nhds (by simp))
  filter_upwards [hev] with M hM
  rw [N_form' hM]

lemma hasDerivAt_psi_sq_M {r : ℝ} :
    HasDerivAt (fun M : ℝ => psi (M / r) ^ 2) (1 / r) 0 := by
  have : (fun M : ℝ => psi (M / r) ^ 2) = fun M => (1 + M / r / 2) ^ 2 := by
    funext M; rw [psi_form]
  rw [this]
  have h1 : HasDerivAt (fun M : ℝ => 1 + M / r / 2) (1 / r / 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).div_const r).div_const 2).const_add 1
  have := h1.pow 2
  convert this using 1
  simp; ring

/-- **The tower's first-order Hamiltonian.** `∂H/∂M` at `M = 0` is `-(E(k) + k E'(k))/r`: the
clock's first-order coefficient is `α = 1` and the ruler's is `β = 1`. -/
theorem tower_H_hasDerivAt_M {E : ℝ → ℝ} {X Y P Q v : ℝ} (hr : 0 < rad X Y)
    (hE : HasDerivAt E v (rad P Q)) :
    HasDerivAt (fun M => towerH E M X Y P Q)
      (-(1 * E (rad P Q) + 1 * rad P Q * v) / rad X Y) 0 := by
  set r := rad X Y
  set k := rad P Q
  have hA := hasDerivAt_N_M hr
  have hB := hasDerivAt_psi_sq_M (r := r)
  have hB0 : psi (0 / r) ^ 2 = 1 := by simp [psi_form]
  have hK := (hasDerivAt_const (0 : ℝ) k).div hB (by simp [psi_form])
  have hk1 : k / psi (0 / r) ^ 2 = k := by rw [hB0]; simp
  have hE' : HasDerivAt E v (k / psi (0 / r) ^ 2) := by rwa [hk1]
  have hEK := hE'.comp 0 hK
  have hprod := hA.mul hEK
  have hval : (fun M => towerH E M X Y P Q) =
      (fun M => N (M / r) * (E ∘ fun M => k / psi (M / r) ^ 2) M) := by
    funext M; simp [towerH, r, k]
  rw [hval]
  convert hprod using 1
  have hN0 : N (0 / r) = 1 := by simp [N, alpha, omega]
  simp only [hN0, hB0, Function.comp, Pi.div_apply, div_one]
  field_simp
  ring

/-- The tower's first-order Hamiltonian `H₁ = ∂H/∂M` at `M = 0`. -/
noncomputable def H1T (E : ℝ → ℝ) (X Y P Q : ℝ) : ℝ := deriv (fun M => towerH E M X Y P Q) 0

/-- It is the old `H1` with `α = β = 1`. -/
theorem H1T_eq {E : ℝ → ℝ} {X Y P Q v : ℝ} (hr : 0 < rad X Y)
    (hE : HasDerivAt E v (rad P Q)) : H1T E X Y P Q = H1 1 1 E X Y P Q := by
  rw [H1_eq 1 1 hr hE]
  exact (tower_H_hasDerivAt_M hr hE).deriv

/-- First-order transverse force from the tower's `H₁` along the unperturbed ray. -/
noncomputable def force1T (E : ℝ → ℝ) (k b t : ℝ) : ℝ :=
  -deriv (fun X => H1T E X (vGroup E k * t) 0 k) b

/-- First-order deflection from the tower's `H₁` (the impulse along the straight ray). -/
noncomputable def deflection1T (E : ℝ → ℝ) (k b M : ℝ) : ℝ :=
  -(M / k) * ∫ t, force1T E k b t

theorem force1T_eq {E : ℝ → ℝ} {k b v : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hE : HasDerivAt E v k) (t : ℝ) : force1T E k b t = force1 1 1 E k b t := by
  have hv : vGroup E k = v := hE.deriv
  have hE0 : HasDerivAt E v (rad 0 k) := by rwa [rad_zero_left hk]
  unfold force1T force1
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [lt_mem_nhds hb] with X hX
  have hr : 0 < rad X (vGroup E k * t) := Real.sqrt_pos.2 (by positivity)
  exact H1T_eq hr hE0

theorem deflection1T_eq {E : ℝ → ℝ} {k b v : ℝ} (M : ℝ) (hk : 0 < k) (hb : 0 < b)
    (hE : HasDerivAt E v k) : deflection1T E k b M = deflection1 1 1 E k b M := by
  unfold deflection1T deflection1
  simp_rw [force1T_eq hk hb hE]

/-- **Light bending by the tower's clock and ruler** (box CRY-086; old STA-041 `bending`): to first
order in `M`, light passing at impact parameter `b` turns by `(2M/b)(1 + v_phase/v_group)`, with the
force taken from the tower's own `H₁`. STEP carried: that a body follows Hamilton's rays of
`H = N·E(|p|/ψ²)` (Fermat/impulse approximation, `O(M²)` dropped; the old statement's own
assumptions). -/
theorem tower_bending (E : ℝ → ℝ) {k b v M : ℝ} (hk : 0 < k) (hb : 0 < b) (hv : 0 < v)
    (hE : HasDerivAt E v k) :
    deflection1T E k b M = (2 * M / b) * (1 + vPhase E k / vGroup E k) := by
  rw [deflection1T_eq M hk hb hE]
  exact bending E hk hb hv hE

/-- **Light bends twice Newton for the tower**: massless light (`E = |k|`) is deflected by `4M/b`;
clock alone would give half (`2M/b`, Einstein 1911). -/
theorem tower_light_bending {k b M : ℝ} (hk : 0 < k) (hb : 0 < b) :
    deflection1T (Erel 0) k b M = 4 * M / b := by
  rw [deflection1T_eq M hk hb (Erel_hasDerivAt 0 hk)]
  exact bending_light hk hb

end Bending

end Mixed.Gravity.GravityPremisesOnTheTower
