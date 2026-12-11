import Mathlib
import Physics.PutIns
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Gravity.GravityTests
import Mixed.Gravity.GravityPremisesOnTheTower
import Physics.SpaceTime.RuleInTimeOnLinks

/-!
# Tolman's law on the model's shares

**Records:** CRY-111, CRY-790
**Shows:**
- **Redshift of every frequency (`localFreq`, `localFreq_ratio_eq`, `localFreq_radial_redshift`, `N_tendsto_atTop`, `localFreq_unique_of_redshift`, `localFreq_weak_field_bound`):**
- For a steady mode (`Gravity Premises On The chain.chain steady phase`, `chain redshift steady`, `chain redshift shares`) of coordinate/asymptotic frequency `ω_inf`, the local frequency at potential `U ∈ (-2, 2)` is `localFreq U ω_inf := ω_inf / N U`, obeying `localFreq UA ω_inf / localFreq UB ω_inf = N UB / N UA =.
- For `U(ρ) = M / ρ` (`M ≥ 0`, `M ≤ r₁ ≤ r₂`), `GravityTests.redshift_ratio` gives the exact radial ratio, monotonicity (`≤ 1`), and weak-field error `(M / r₁)²`.
- As the receiver goes to infinity (`r → ∞`), `N(M / r) → N(0) = 1`, so `localFreq (M / r) ω_inf → ω_inf` and `N(M / ρ) / N(M / r) → N(M / ρ)`. Moreover, `localFreq` is the *unique* frequency assignment obeying the model's redshift ratio and tending to `ω_inf` at infinity (`localFreq_unique_of_redshift`).
- Weak-field bound for `0 ≤ M ≤ ρ`: `0 ≤ localFreq (M / ρ) ω_inf - ω_inf * (1 + M / ρ) ≤ ω_inf * (M / ρ)²`.
**Does not show:**
- Derivation of the two working rules `N = α/ω`, `ψ = 2ω` (`TwoRulesGiveSchwarzschild`), of the harmonic profile `U = M/ρ` (`RadialHarmonicOnTheShares`), or that physical radiation is in Planck/Boltzmann equilibrium rather than the finite-count ratio-of-ways balance of `Horizon/WaysBalance` (where `T = ω/α` gives `T N =.
- That a stationary field on the full inhomogeneous lattice keeps the coordinate frequency `ω_inf` constant (carried by `STEADY` / `Gravity Premises On The chain.chain redshift steady`).
- Domain outside the horizon `-2 < U x ∧ U x < 2` (or `M / 2 < ρ` for `U(ρ) = M / ρ`, `M ≥ 0`), ensuring `0 < N (U x)`.
- Positive local temperature `0 < T x` (or `T x ≠ 0` in the Boltzmann two-place identity).
**Rests on:** TolmanThermalEquilibrium
-/

namespace Mixed.Gravity.TolmanOnTheShares

open Real Filter Topology Set
open Physics.PutIns
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Gravity.GravityTests
open Mixed.Gravity.GravityPremisesOnTheTower
open Physics.SpaceTime.RuleInTimeOnLinks
open Physics.Gravity.CountsAreWalkers

noncomputable section

/-! ## Definitions anchored in the tower's clock `N` -/

/-- Local frequency measured by a clock running at the tower's rate `N U = α(U)/ω(U)` per
coordinate tick, for a steady mode whose asymptotic (coordinate) frequency is `ω_inf`. -/
def localFreq (U ω_inf : ℝ) : ℝ := ω_inf / N U

/-- Boltzmann weight `exp(-ω / T)` at local temperature `T` and local frequency `ω`. -/
def boltzmannWeight (T ω : ℝ) : ℝ := Real.exp (-ω / T)

/-- Planck (Bose–Einstein) mean mode occupation `(exp(ω / T) - 1)⁻¹` at local temperature `T`
and local frequency `ω`. -/
def planckWeight (T ω : ℝ) : ℝ := 1 / (Real.exp (ω / T) - 1)

/-- Continuum Planck spectral energy density `ω³ / (π² (exp(ω / T) - 1))` at local temperature `T`
and local frequency `ω` (in units `ħ = c = k_B = 1`). -/
def planckEnergyDensity (T ω : ℝ) : ℝ := ω ^ 3 / (Real.pi ^ 2 * (Real.exp (ω / T) - 1))

/-! ## Part 1: Redshift of every frequency from `GravityTests` and `GravityPremisesOnTheTower` -/

lemma N_pos_of_mem {U : ℝ} (h1 : -2 < U) (h2 : U < 2) : 0 < N U := by
  rw [N_form h1]
  exact div_pos (by linarith) (by linarith)

lemma N_radial_mem {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (hMρ : M < 2 * ρ) :
    -2 < M / ρ ∧ M / ρ < 2 := by
  have h0 : 0 ≤ M / ρ := div_nonneg hM hρ.le
  exact ⟨by linarith, (div_lt_iff₀ hρ).2 hMρ⟩

lemma N_radial_pos {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (hMρ : M < 2 * ρ) :
    0 < N (M / ρ) := by
  obtain ⟨h1, h2⟩ := N_radial_mem hM hρ hMρ
  exact N_pos_of_mem h1 h2

/-- **Two-place frequency redshift ratio on the tower's shares** (`tower_redshift_steady` and
`tower_redshift_shares`): for every nonzero asymptotic frequency `ω_inf`, local frequencies at
`UA, UB ∈ (-2, 2)` are in the inverse ratio of the clocks `N UB / N UA`. -/
theorem localFreq_ratio_eq {UA UB ω_inf : ℝ} (hA1 : -2 < UA) (hA2 : UA < 2)
    (hB1 : -2 < UB) (hB2 : UB < 2) (hω : ω_inf ≠ 0) :
    localFreq UA ω_inf / localFreq UB ω_inf = N UB / N UA ∧
    localFreq UA ω_inf / localFreq UB ω_inf = (alpha UB * omega UA) / (alpha UA * omega UB) := by
  refine ⟨?_, ?_⟩
  · simpa [localFreq] using tower_redshift_steady rfl hω hA1 hA2 hB1 hB2
  · simpa [localFreq] using tower_redshift_shares hω hA1 hA2 hB1 hB2

/-- **Radial redshift of every frequency** from `GravityTests.redshift_ratio` and
`GravityPremisesOnTheTower.tower_redshift_schwarzschild`. -/
theorem localFreq_radial_redshift {M r₁ r₂ ω_inf : ℝ} (hM : 0 ≤ M) (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂)
    (hMr : M ≤ r₁) (hω : 0 < ω_inf) :
    localFreq (M / r₂) ω_inf / localFreq (M / r₁) ω_inf = N (M / r₁) / N (M / r₂) ∧
    localFreq (M / r₂) ω_inf / localFreq (M / r₁) ω_inf =
      (2 * r₁ - M) * (2 * r₂ + M) / ((2 * r₁ + M) * (2 * r₂ - M)) ∧
    localFreq (M / r₂) ω_inf / localFreq (M / r₁) ω_inf ≤ 1 ∧
    localFreq (M / r₂) ω_inf ≤ localFreq (M / r₁) ω_inf ∧
    |localFreq (M / r₂) ω_inf / localFreq (M / r₁) ω_inf - (1 - M * (1 / r₁ - 1 / r₂))| ≤
      (M / r₁) ^ 2 ∧
    (localFreq (M / r₁) ω_inf / localFreq (M / r₂) ω_inf) ^ 2 =
      (1 - 2 * M / (r₂ * psi (M / r₂) ^ 2)) / (1 - 2 * M / (r₁ * psi (M / r₁) ^ 2)) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  have hMA : M < 2 * r₁ := by linarith
  have hMB : M < 2 * r₂ := by linarith
  obtain ⟨hA1, hA2⟩ := N_radial_mem hM hr₁ hMA
  obtain ⟨hB1, hB2⟩ := N_radial_mem hM hr₂ hMB
  have hratio : localFreq (M / r₂) ω_inf / localFreq (M / r₁) ω_inf = N (M / r₁) / N (M / r₂) :=
    (localFreq_ratio_eq hB1 hB2 hA1 hA2 hω.ne').1
  have hGT := redshift_ratio M r₁ r₂ hM hr₁ h12 hMr
  have hpos1 : 0 < localFreq (M / r₁) ω_inf := div_pos hω (N_radial_pos hM hr₁ hMA)
  have hle1 : localFreq (M / r₂) ω_inf / localFreq (M / r₁) ω_inf ≤ 1 := by
    rw [hratio]; exact hGT.2.1
  have hle : localFreq (M / r₂) ω_inf ≤ localFreq (M / r₁) ω_inf := (div_le_one hpos1).1 hle1
  have hschw : (localFreq (M / r₁) ω_inf / localFreq (M / r₂) ω_inf) ^ 2 =
      (1 - 2 * M / (r₂ * psi (M / r₂) ^ 2)) / (1 - 2 * M / (r₁ * psi (M / r₁) ^ 2)) := by
    simpa [localFreq] using tower_redshift_schwarzschild hω.ne' hM hr₁ hr₂ hMA hMB
  exact ⟨hratio, hratio.trans hGT.1, hle1, hle, by rw [hratio]; exact hGT.2.2, hschw⟩

/-- As `r → ∞`, the tower's clock `N(M / r)` tends to the vacuum rate `N 0 = 1`. -/
theorem N_tendsto_atTop (M : ℝ) : Tendsto (fun r : ℝ => N (M / r)) atTop (𝓝 1) := by
  have hM0 : Tendsto (fun r : ℝ => M / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun r : ℝ => (2 - M / r) / (2 + M / r)) atTop (𝓝 ((2 - 0) / (2 + 0))) :=
    (tendsto_const_nhds.sub hM0).div (tendsto_const_nhds.add hM0) (by norm_num)
  have hlim1 : Tendsto (fun r : ℝ => (2 - M / r) / (2 + M / r)) atTop (𝓝 1) := by
    simpa using hlim
  refine hlim1.congr' ?_
  filter_upwards [hM0.eventually (lt_mem_nhds (by norm_num : (-2 : ℝ) < 0))] with r hr
  exact (N_form hr).symm

/-- Taking the receiver far away (`r → ∞`) in `GravityTests.redshift_ratio`: the redshift ratio
`N(M/ρ) / N(M/r)` tends to `N(M/ρ)`, `localFreq (M/r) ω_inf` tends to `ω_inf`, and
`localFreq (M/r) ω_inf / localFreq (M/ρ) ω_inf` tends to `N(M/ρ)`. -/
theorem redshift_ratio_tendsto_atTop {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (hMρ : M < 2 * ρ)
    (ω_inf : ℝ) :
    Tendsto (fun r : ℝ => N (M / ρ) / N (M / r)) atTop (𝓝 (N (M / ρ))) ∧
    Tendsto (fun r : ℝ => localFreq (M / r) ω_inf) atTop (𝓝 ω_inf) ∧
    (ω_inf ≠ 0 →
      Tendsto (fun r : ℝ => localFreq (M / r) ω_inf / localFreq (M / ρ) ω_inf) atTop
        (𝓝 (N (M / ρ)))) := by
  have hN := N_tendsto_atTop M
  have h1 : Tendsto (fun r : ℝ => N (M / ρ) / N (M / r)) atTop (𝓝 (N (M / ρ))) := by
    have h := (tendsto_const_nhds (x := N (M / ρ))).div hN one_ne_zero
    simp only [div_one] at h
    exact h
  have h2 : Tendsto (fun r : ℝ => localFreq (M / r) ω_inf) atTop (𝓝 ω_inf) := by
    have h := (tendsto_const_nhds (x := ω_inf)).div hN one_ne_zero
    simp only [div_one] at h
    exact h
  refine ⟨h1, h2, fun hω => ?_⟩
  have hNρ : N (M / ρ) ≠ 0 := (N_radial_pos hM hρ hMρ).ne'
  have h3 : Tendsto (fun r : ℝ => localFreq (M / r) ω_inf / localFreq (M / ρ) ω_inf) atTop
      (𝓝 (ω_inf / (ω_inf / N (M / ρ)))) :=
    h2.div tendsto_const_nhds (div_ne_zero hω hNρ)
  have heq : ω_inf / (ω_inf / N (M / ρ)) = N (M / ρ) := by field_simp
  rwa [heq] at h3

/-- **Uniqueness of the local frequency `ω_inf / N(M/ρ)`**: any frequency map `f ρ ω_inf` on
`(M/2, ∞)` obeying the tower's redshift ratio and converging to `ω_inf` as `r → ∞` must equal
`localFreq (M / ρ) ω_inf = ω_inf / N (M / ρ)`. -/
theorem localFreq_unique_of_redshift {M : ℝ} (hM : 0 ≤ M) (f : ℝ → ℝ → ℝ)
    (hred : ∀ ρ₁ ρ₂ ω_inf : ℝ, M / 2 < ρ₁ → M / 2 < ρ₂ → 0 < ω_inf →
      f ρ₂ ω_inf ≠ 0 ∧ f ρ₁ ω_inf / f ρ₂ ω_inf = N (M / ρ₂) / N (M / ρ₁))
    (hinf : ∀ ω_inf : ℝ, 0 < ω_inf → Tendsto (fun r : ℝ => f r ω_inf) atTop (𝓝 ω_inf))
    {ρ ω_inf : ℝ} (hρ : M / 2 < ρ) (hω : 0 < ω_inf) :
    f ρ ω_inf = localFreq (M / ρ) ω_inf := by
  have hρpos : 0 < ρ := by linarith
  have hMρ : M < 2 * ρ := by linarith
  have hNρ : N (M / ρ) ≠ 0 := (N_radial_pos hM hρpos hMρ).ne'
  have hev : (fun r : ℝ => f r ω_inf * (N (M / r) / N (M / ρ))) =ᶠ[atTop]
      fun _ : ℝ => f ρ ω_inf := by
    filter_upwards [eventually_gt_atTop (M / 2)] with r hr
    obtain ⟨hfr, hrat⟩ := hred ρ r ω_inf hρ hr hω
    have hrpos : 0 < r := by linarith
    have hNr : N (M / r) ≠ 0 := (N_radial_pos hM hrpos (by linarith)).ne'
    calc
      f r ω_inf * (N (M / r) / N (M / ρ))
          = f r ω_inf * (f ρ ω_inf / f r ω_inf) := by rw [hrat]
      _ = f ρ ω_inf := by field_simp
  have hlim : Tendsto (fun r : ℝ => f r ω_inf * (N (M / r) / N (M / ρ))) atTop
      (𝓝 (ω_inf * (1 / N (M / ρ)))) :=
    (hinf ω_inf hω).mul ((N_tendsto_atTop M).div tendsto_const_nhds hNρ)
  have hconst : Tendsto (fun _ : ℝ => f ρ ω_inf) atTop (𝓝 (ω_inf * (1 / N (M / ρ)))) :=
    hlim.congr' hev
  have heq : f ρ ω_inf = ω_inf * (1 / N (M / ρ)) :=
    tendsto_nhds_unique tendsto_const_nhds hconst
  simpa [localFreq, div_eq_mul_inv] using heq

/-- **Weak-field bound on the local blue-shifted frequency** (`0 ≤ M ≤ ρ`, `0 ≤ ω_inf`):
`localFreq (M / ρ) ω_inf = ω_inf * (1 + M / ρ) + ω_inf * (M / ρ)² / (2 - M / ρ)`, with
explicit error `0 ≤ · ≤ ω_inf * (M / ρ)²`. -/
theorem localFreq_weak_field_bound {M ρ ω_inf : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (hMρ : M ≤ ρ)
    (hω : 0 ≤ ω_inf) :
    localFreq (M / ρ) ω_inf - ω_inf * (1 + M / ρ) =
      ω_inf * (M / ρ) ^ 2 / (2 - M / ρ) ∧
    0 ≤ localFreq (M / ρ) ω_inf - ω_inf * (1 + M / ρ) ∧
    localFreq (M / ρ) ω_inf - ω_inf * (1 + M / ρ) ≤ ω_inf * (M / ρ) ^ 2 := by
  have hu0 : 0 ≤ M / ρ := div_nonneg hM hρ.le
  have hu1 : M / ρ ≤ 1 := (div_le_one hρ).2 hMρ
  have hu_gt : -2 < M / ρ := by linarith
  have hden : 0 < 2 - M / ρ := by linarith
  have hden1 : 1 ≤ 2 - M / ρ := by linarith
  have hexact : localFreq (M / ρ) ω_inf - ω_inf * (1 + M / ρ) =
      ω_inf * (M / ρ) ^ 2 / (2 - M / ρ) := by
    have hden2 : 2 + M / ρ ≠ 0 := by linarith
    have h2m : 2 * ρ - M ≠ 0 := by linarith
    unfold localFreq
    rw [N_form hu_gt]
    field_simp [hρ.ne', hden.ne', hden2, h2m]
    ring
  refine ⟨hexact, ?_, ?_⟩
  · rw [hexact]; positivity
  · rw [hexact, div_le_iff₀ hden]
    have hsq : 0 ≤ ω_inf * (M / ρ) ^ 2 := by positivity
    nlinarith

/-! ## Part 2: Derivation of `T(x) * N(U(x)) = const` from equilibrium at every frequency -/

/-- **Two-place Boltzmann derivation of Tolman's law on the tower's shares:**
for any two places with potentials `UA, UB ∈ (-2, 2)` and nonzero temperatures `TA, TB`, the
redshifted Boltzmann weight `exp(-(ω_inf / N U) / T)` agrees at both places for EVERY frequency
`ω_inf > 0` **if and only if** `TA * N UA = TB * N UB`. -/
theorem boltzmann_same_iff_tolman {UA UB TA TB : ℝ} (hA1 : -2 < UA) (hA2 : UA < 2)
    (hB1 : -2 < UB) (hB2 : UB < 2) (hTA : TA ≠ 0) (hTB : TB ≠ 0) :
    (∀ ω_inf : ℝ, 0 < ω_inf →
      boltzmannWeight TA (localFreq UA ω_inf) = boltzmannWeight TB (localFreq UB ω_inf)) ↔
    TA * N UA = TB * N UB := by
  have hNA : N UA ≠ 0 := (N_pos_of_mem hA1 hA2).ne'
  have hNB : N UB ≠ 0 := (N_pos_of_mem hB1 hB2).ne'
  constructor
  · intro h
    have h1 := h 1 one_pos
    simp only [boltzmannWeight, localFreq, Real.exp_eq_exp] at h1
    field_simp at h1
    linarith
  · intro hTN ω_inf _
    simp only [boltzmannWeight, localFreq]
    congr 1
    rw [show -(ω_inf / N UA) / TA = -ω_inf / (TA * N UA) by ring,
      show -(ω_inf / N UB) / TB = -ω_inf / (TB * N UB) by ring, hTN]

/-- **Derivation of Tolman's law from ANY abstract local frequency obeying the tower's redshift
ratio:** without presupposing the formula `ω_inf / N U`, if `fA, fB` obey the redshift ratio
`fA ω₀ / fB ω₀ = N UB / N UA` at some `ω₀ > 0` (from `tower_redshift_steady` / `redshift_ratio`)
and `boltzmannWeight TA (fA ω) = boltzmannWeight TB (fB ω)` for every `ω > 0`, then
`TA * N UA = TB * N UB`. -/
theorem boltzmann_same_of_redshift_ratio {UA UB TA TB : ℝ} {fA fB : ℝ → ℝ}
    (hA1 : -2 < UA) (hA2 : UA < 2) (hB1 : -2 < UB) (hB2 : UB < 2) (hTA : TA ≠ 0) (hTB : TB ≠ 0)
    (hred : ∃ ω₀ : ℝ, 0 < ω₀ ∧ fA ω₀ ≠ 0 ∧ fB ω₀ ≠ 0 ∧ fA ω₀ / fB ω₀ = N UB / N UA)
    (hboltz : ∀ ω : ℝ, 0 < ω → boltzmannWeight TA (fA ω) = boltzmannWeight TB (fB ω)) :
    TA * N UA = TB * N UB := by
  obtain ⟨ω₀, hω₀, hfA, hfB, hrat⟩ := hred
  have hNA : N UA ≠ 0 := (N_pos_of_mem hA1 hA2).ne'
  have hNB : N UB ≠ 0 := (N_pos_of_mem hB1 hB2).ne'
  have hb := hboltz ω₀ hω₀
  simp only [boltzmannWeight, Real.exp_eq_exp] at hb
  have h1 : fA ω₀ * TB = fB ω₀ * TA := by
    field_simp at hb
    linarith
  have h2 : fA ω₀ * N UA = fB ω₀ * N UB := by
    field_simp at hrat
    exact hrat
  have h3 : fB ω₀ * (TA * N UA) = fB ω₀ * (TB * N UB) := by
    calc
      fB ω₀ * (TA * N UA) = (fB ω₀ * TA) * N UA := by ring
      _ = (fA ω₀ * TB) * N UA := by rw [h1]
      _ = (fA ω₀ * N UA) * TB := by ring
      _ = (fB ω₀ * N UB) * TB := by rw [h2]
      _ = fB ω₀ * (TB * N UB) := by ring
  exact mul_left_cancel₀ hfB h3

/-- **Two-place Planck (Bose–Einstein) derivation of Tolman's law on the tower's shares:**
for any two places with potentials `UA, UB ∈ (-2, 2)` and positive temperatures `0 < TA, TB`,
the redshifted Planck mode occupation `planckWeight T (localFreq U ω_inf) = 1 / (exp((ω_inf/N U)/T) - 1)`
agrees at both places for EVERY frequency `ω_inf > 0` **if and only if** `TA * N UA = TB * N UB`. -/
theorem planck_same_iff_tolman {UA UB TA TB : ℝ} (hA1 : -2 < UA) (hA2 : UA < 2)
    (hB1 : -2 < UB) (hB2 : UB < 2) (hTA : 0 < TA) (hTB : 0 < TB) :
    (∀ ω_inf : ℝ, 0 < ω_inf →
      planckWeight TA (localFreq UA ω_inf) = planckWeight TB (localFreq UB ω_inf)) ↔
    TA * N UA = TB * N UB := by
  have hNA : 0 < N UA := N_pos_of_mem hA1 hA2
  have hNB : 0 < N UB := N_pos_of_mem hB1 hB2
  constructor
  · intro h
    have h1 := h 1 one_pos
    simp only [planckWeight, localFreq] at h1
    have ha : 0 < (1 / N UA) / TA := by positivity
    have hb : 0 < (1 / N UB) / TB := by positivity
    have hdenA : Real.exp ((1 / N UA) / TA) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr ha).ne'
    have hdenB : Real.exp ((1 / N UB) / TB) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr hb).ne'
    have hexp : Real.exp ((1 / N UA) / TA) = Real.exp ((1 / N UB) / TB) := by
      have h' : Real.exp ((1 / N UA) / TA) - 1 = Real.exp ((1 / N UB) / TB) - 1 := by
        rw [div_eq_div_iff hdenA hdenB, one_mul, one_mul] at h1
        exact h1.symm
      linarith
    rw [Real.exp_eq_exp] at hexp
    field_simp at hexp
    linarith
  · intro hTN ω_inf _
    simp only [planckWeight, localFreq]
    rw [show (ω_inf / N UA) / TA = ω_inf / (TA * N UA) by ring,
      show (ω_inf / N UB) / TB = ω_inf / (TB * N UB) by ring, hTN]

/-- **Two-place Planck Liouville invariant (`u_ω / ω³`) derivation of Tolman's law:**
`planckEnergyDensity T ω / ω³ = planckWeight T ω / π²` agrees across places for every `ω_inf > 0`
if and only if `TA * N UA = TB * N UB`. -/
theorem planck_liouville_same_iff_tolman {UA UB TA TB : ℝ} (hA1 : -2 < UA) (hA2 : UA < 2)
    (hB1 : -2 < UB) (hB2 : UB < 2) (hTA : 0 < TA) (hTB : 0 < TB) :
    (∀ ω_inf : ℝ, 0 < ω_inf →
      planckEnergyDensity TA (localFreq UA ω_inf) / (localFreq UA ω_inf) ^ 3 =
      planckEnergyDensity TB (localFreq UB ω_inf) / (localFreq UB ω_inf) ^ 3) ↔
    TA * N UA = TB * N UB := by
  have hNA : 0 < N UA := N_pos_of_mem hA1 hA2
  have hNB : 0 < N UB := N_pos_of_mem hB1 hB2
  have hid : ∀ U T ω_inf : ℝ, 0 < N U → 0 < ω_inf →
      planckEnergyDensity T (localFreq U ω_inf) / (localFreq U ω_inf) ^ 3 =
        planckWeight T (localFreq U ω_inf) / Real.pi ^ 2 := by
    intro U T ω_inf hN hω
    have hloc : localFreq U ω_inf ≠ 0 := (div_pos hω hN).ne'
    unfold planckEnergyDensity planckWeight
    field_simp
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  rw [← planck_same_iff_tolman hA1 hA2 hB1 hB2 hTA hTB]
  refine ⟨fun h ω_inf hω => ?_, fun h ω_inf hω => ?_⟩
  · have h' := h ω_inf hω
    rw [hid UA TA ω_inf hNA hω, hid UB TB ω_inf hNB hω] at h'
    have h'' := congrArg (· * Real.pi ^ 2) h'
    simpa [hpi] using h''
  · rw [hid UA TA ω_inf hNA hω, hid UB TB ω_inf hNB hω, h ω_inf hω]

/-- **Field-wide Tolman theorem (Boltzmann weight):** on any nonempty set of places `X` with
potential `U x ∈ (-2, 2)` and positive temperature `T x > 0`, the redshifted Boltzmann weight
`ω_inf ↦ boltzmannWeight (T x) (localFreq (U x) ω_inf)` is the same function `F` on `(0, ∞)` at
every place `x` **if and only if** `∃ T_inf > 0, ∀ x, T x * N (U x) = T_inf`. Moreover, `F` is
uniquely forced to equal `boltzmannWeight T_inf` on `(0, ∞)`. -/
theorem tolman_boltzmann_field {X : Type*} [Nonempty X] (U T : X → ℝ)
    (hU : ∀ x, -2 < U x ∧ U x < 2) (hT : ∀ x, 0 < T x) :
    (∃ F : ℝ → ℝ, ∀ x : X, ∀ ω_inf : ℝ, 0 < ω_inf →
      boltzmannWeight (T x) (localFreq (U x) ω_inf) = F ω_inf) ↔
    (∃ T_inf : ℝ, 0 < T_inf ∧ ∀ x : X, T x * N (U x) = T_inf) := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨T x₀ * N (U x₀), mul_pos (hT x₀) (N_pos_of_mem (hU x₀).1 (hU x₀).2), fun x => ?_⟩
    have hpair : ∀ ω_inf : ℝ, 0 < ω_inf →
        boltzmannWeight (T x) (localFreq (U x) ω_inf) =
          boltzmannWeight (T x₀) (localFreq (U x₀) ω_inf) := fun ω_inf hω => by
      rw [hF x ω_inf hω, hF x₀ ω_inf hω]
    exact (boltzmann_same_iff_tolman (hU x).1 (hU x).2 (hU x₀).1 (hU x₀).2
      (hT x).ne' (hT x₀).ne').1 hpair
  · rintro ⟨T_inf, _, hTN⟩
    refine ⟨boltzmannWeight T_inf, fun x ω_inf _ => ?_⟩
    simp only [boltzmannWeight, localFreq]
    congr 1
    rw [show -(ω_inf / N (U x)) / T x = -ω_inf / (T x * N (U x)) by ring, hTN x]

/-- **Field-wide Tolman theorem (Planck occupation weight):** same derivation for `planckWeight`. -/
theorem tolman_planck_field {X : Type*} [Nonempty X] (U T : X → ℝ)
    (hU : ∀ x, -2 < U x ∧ U x < 2) (hT : ∀ x, 0 < T x) :
    (∃ F : ℝ → ℝ, ∀ x : X, ∀ ω_inf : ℝ, 0 < ω_inf →
      planckWeight (T x) (localFreq (U x) ω_inf) = F ω_inf) ↔
    (∃ T_inf : ℝ, 0 < T_inf ∧ ∀ x : X, T x * N (U x) = T_inf) := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨T x₀ * N (U x₀), mul_pos (hT x₀) (N_pos_of_mem (hU x₀).1 (hU x₀).2), fun x => ?_⟩
    have hpair : ∀ ω_inf : ℝ, 0 < ω_inf →
        planckWeight (T x) (localFreq (U x) ω_inf) =
          planckWeight (T x₀) (localFreq (U x₀) ω_inf) := fun ω_inf hω => by
      rw [hF x ω_inf hω, hF x₀ ω_inf hω]
    exact (planck_same_iff_tolman (hU x).1 (hU x).2 (hU x₀).1 (hU x₀).2
      (hT x) (hT x₀)).1 hpair
  · rintro ⟨T_inf, _, hTN⟩
    refine ⟨planckWeight T_inf, fun x ω_inf _ => ?_⟩
    simp only [planckWeight, localFreq]
    rw [show (ω_inf / N (U x)) / T x = ω_inf / (T x * N (U x)) by ring, hTN x]

/-! ## Part 3: Tower's net and radial Schwarzschild consequences -/

/-- **Tolman's law on the tower's own periodic net (`GravityPremisesOnTheTower.tower_rule_supplied`):**
for stationary tick and bit link counts `ft, fh` on `Place n` with budget `2 * lam` (`lam > 0`)
and potential `U x = Physics.potential lam (count ft) (count fh) x ∈ (-2, 2)`, Boltzmann or Planck
equilibrium at every frequency `ω_inf > 0` holds iff `T x * (count ft x / count fh x)` is constant
across all places `x : Place n` (and equal to `T x * N (U x)`). -/
theorem tolman_on_towerNet (n : ℕ) [NeZero n] {lam : ℝ} (hlam : 0 < lam)
    (ft fh : Place n → Dir → ℝ) (hft : Balance (nbT n) (revT n) ft)
    (hfh : Balance (nbT n) (revT n) fh) (htot : ∀ x, count ft x + count fh x = 2 * lam)
    (hU : ∀ x, -2 < TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x ∧
      TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x < 2)
    (T : Place n → ℝ) (hT : ∀ x, 0 < T x) :
    (∃ F : ℝ → ℝ, ∀ x : Place n, ∀ ω_inf : ℝ, 0 < ω_inf →
      boltzmannWeight (T x) (localFreq (TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x) ω_inf) =
        F ω_inf) ↔
    (∃ T_inf : ℝ, 0 < T_inf ∧ ∀ x : Place n, T x * (count ft x / count fh x) = T_inf) := by
  let U : Place n → ℝ := fun x => TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x
  have hclock : ∀ x, count ft x / count fh x = N (U x) := fun x =>
    (tower_rule_supplied n hlam ft fh hft hfh htot x).2.2.2.1
  rw [tolman_boltzmann_field U T hU hT]
  refine ⟨?_, ?_⟩
  · rintro ⟨T_inf, hTpos, hTN⟩
    exact ⟨T_inf, hTpos, fun x => by rw [hclock x]; exact hTN x⟩
  · rintro ⟨T_inf, hTpos, hTc⟩
    exact ⟨T_inf, hTpos, fun x => by rw [← hclock x]; exact hTc x⟩

/-- **Radial Schwarzschild Tolman consequences from `T ρ * N (M / ρ) = T_inf`:**
helper deriving the isotropic/areal profile, weak-field expansion with remainder, ratio bound
from `GravityTests.redshift_ratio`, asymptotic limit `T ρ → T_inf`, divergence as `ρ → (M/2)⁺`,
and Planck spectral scaling. -/
theorem tolman_radial_schwarzschild_of_const {M T_inf : ℝ} (hM : 0 ≤ M) (hT_inf : 0 < T_inf)
    (T : ℝ → ℝ) (hT : ∀ ρ : ℝ, M / 2 < ρ → 0 < T ρ)
    (hTN : ∀ ρ : ℝ, M / 2 < ρ → TolmanThermalEquilibrium (T ρ) (N (M / ρ)) T_inf) :
    (∀ ρ : ℝ, M / 2 < ρ →
      T ρ * N (M / ρ) = T_inf ∧
      T ρ * ((2 * ρ - M) / (2 * ρ + M)) = T_inf ∧
      T ρ = T_inf * (2 * ρ + M) / (2 * ρ - M) ∧
      T ρ ^ 2 * (1 - 2 * M / (ρ * psi (M / ρ) ^ 2)) = T_inf ^ 2 ∧
      T ρ ^ 4 * N (M / ρ) ^ 4 = T_inf ^ 4 ∧
      (∀ ω_inf : ℝ, 0 < ω_inf →
        N (M / ρ) ^ 3 * planckEnergyDensity (T ρ) (localFreq (M / ρ) ω_inf) =
          planckEnergyDensity T_inf ω_inf)) ∧
    (∀ ρ : ℝ, 0 < ρ → M ≤ ρ →
      T ρ - T_inf * (1 + M / ρ) = T_inf * (M / ρ) ^ 2 / (2 - M / ρ) ∧
      0 ≤ T ρ - T_inf * (1 + M / ρ) ∧
      T ρ - T_inf * (1 + M / ρ) ≤ T_inf * (M / ρ) ^ 2) ∧
    (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ → M ≤ r₁ →
      T r₂ / T r₁ = N (M / r₁) / N (M / r₂) ∧
      T r₂ / T r₁ ≤ 1 ∧
      |T r₂ / T r₁ - (1 - M * (1 / r₁ - 1 / r₂))| ≤ (M / r₁) ^ 2) ∧
    Tendsto T atTop (𝓝 T_inf) ∧
    (0 < M → Tendsto T (𝓝[>] (M / 2)) atTop) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    have hρpos : 0 < ρ := by linarith
    have hMρ : M < 2 * ρ := by linarith
    obtain ⟨hU1, _⟩ := N_radial_mem hM hρpos hMρ
    have hN_eq : N (M / ρ) = (2 * ρ - M) / (2 * ρ + M) := by
      rw [N_form hU1]; field_simp
    have hNpos : 0 < N (M / ρ) := N_radial_pos hM hρpos hMρ
    have hTNρ := hTN ρ hρ
    have hfrac : T ρ * ((2 * ρ - M) / (2 * ρ + M)) = T_inf := by
      rwa [← hN_eq]
    have h2m : 2 * ρ - M ≠ 0 := by linarith
    have h2p : 2 * ρ + M ≠ 0 := by positivity
    have hT_eq : T ρ = T_inf * (2 * ρ + M) / (2 * ρ - M) := by
      field_simp [h2m, h2p] at hfrac ⊢
      linarith
    have hsq : T ρ ^ 2 * (1 - 2 * M / (ρ * psi (M / ρ) ^ 2)) = T_inf ^ 2 := by
      rw [← N_sq_areal M ρ hρpos hM]
      calc
        T ρ ^ 2 * N (M / ρ) ^ 2 = (T ρ * N (M / ρ)) ^ 2 := by ring
        _ = T_inf ^ 2 := by rw [hTNρ]
    have hpow4 : T ρ ^ 4 * N (M / ρ) ^ 4 = T_inf ^ 4 := by
      calc
        T ρ ^ 4 * N (M / ρ) ^ 4 = (T ρ * N (M / ρ)) ^ 4 := by ring
        _ = T_inf ^ 4 := by rw [hTNρ]
    refine ⟨hTNρ, hfrac, hT_eq, hsq, hpow4, fun ω_inf hω => ?_⟩
    unfold planckEnergyDensity localFreq
    have hNne : N (M / ρ) ≠ 0 := hNpos.ne'
    have hTne : T ρ ≠ 0 := (hT ρ hρ).ne'
    rw [show (ω_inf / N (M / ρ)) / T ρ = ω_inf / (T ρ * N (M / ρ)) by ring, hTNρ]
    field_simp
  · intro ρ hρ hMρ
    have hρhalf : M / 2 < ρ := by linarith
    have hT_eq : T ρ = T_inf * (2 * ρ + M) / (2 * ρ - M) := by
      have hfrac : T ρ * ((2 * ρ - M) / (2 * ρ + M)) = T_inf := by
        have hU1 : -2 < M / ρ := by
          have : 0 ≤ M / ρ := by positivity
          linarith
        rw [← show N (M / ρ) = (2 * ρ - M) / (2 * ρ + M) by rw [N_form hU1]; field_simp]
        exact hTN ρ hρhalf
      have h2m : 2 * ρ - M ≠ 0 := by linarith
      have h2p : 2 * ρ + M ≠ 0 := by positivity
      field_simp [h2m, h2p] at hfrac ⊢
      linarith
    have hu0 : 0 ≤ M / ρ := div_nonneg hM hρ.le
    have hu1 : M / ρ ≤ 1 := (div_le_one hρ).2 hMρ
    have hden : 0 < 2 - M / ρ := by linarith
    have hden1 : 1 ≤ 2 - M / ρ := by linarith
    have hexact : T ρ - T_inf * (1 + M / ρ) = T_inf * (M / ρ) ^ 2 / (2 - M / ρ) := by
      rw [hT_eq]
      have h2m : 2 * ρ - M ≠ 0 := by linarith
      field_simp [hρ.ne', h2m, hden.ne']
      ring
    refine ⟨hexact, ?_, ?_⟩
    · rw [hexact]; positivity
    · rw [hexact, div_le_iff₀ hden]
      have hsq : 0 ≤ T_inf * (M / ρ) ^ 2 := by positivity
      nlinarith
  · intro r₁ r₂ hr₁ h12 hMr₁
    have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
    have h1half : M / 2 < r₁ := by linarith
    have h2half : M / 2 < r₂ := by linarith
    have hN1 : N (M / r₁) ≠ 0 := (N_radial_pos hM hr₁ (by linarith)).ne'
    have hN2 : N (M / r₂) ≠ 0 := (N_radial_pos hM hr₂ (by linarith)).ne'
    have hT1 : T r₁ ≠ 0 := (hT r₁ h1half).ne'
    have hTN1 := hTN r₁ h1half
    have hTN2 := hTN r₂ h2half
    have hrat : T r₂ / T r₁ = N (M / r₁) / N (M / r₂) := by
      have heq : T r₂ * N (M / r₂) = T r₁ * N (M / r₁) := by rw [hTN2, hTN1]
      field_simp [hT1, hN2]
      linarith
    have hGT := redshift_ratio M r₁ r₂ hM hr₁ h12 hMr₁
    exact ⟨hrat, by rw [hrat]; exact hGT.2.1, by rw [hrat]; exact hGT.2.2⟩
  · have hev : (fun ρ : ℝ => T_inf / N (M / ρ)) =ᶠ[atTop] T := by
      filter_upwards [eventually_gt_atTop (M / 2)] with ρ hρ
      have hNne : N (M / ρ) ≠ 0 := (N_radial_pos hM (by linarith) (by linarith)).ne'
      have := hTN ρ hρ
      field_simp [hNne] at this ⊢
      linarith
    have hlim : Tendsto (fun ρ : ℝ => T_inf / N (M / ρ)) atTop (𝓝 T_inf) := by
      have h := (tendsto_const_nhds (x := T_inf)).div (N_tendsto_atTop M) one_ne_zero
      simp only [div_one] at h
      exact h
    exact hlim.congr' hev
  · intro hMpos
    have hnum : Tendsto (fun ρ : ℝ => T_inf * (2 * ρ + M)) (𝓝[>] (M / 2))
        (𝓝 (T_inf * (2 * (M / 2) + M))) := by
      have hc : Continuous (fun ρ : ℝ => T_inf * (2 * ρ + M)) := by fun_prop
      exact hc.continuousWithinAt
    have hnum' : Tendsto (fun ρ : ℝ => T_inf * (2 * ρ + M)) (𝓝[>] (M / 2))
        (𝓝 (2 * T_inf * M)) := by
      convert hnum using 2; ring
    have hden0 : Tendsto (fun ρ : ℝ => 2 * ρ - M) (𝓝[>] (M / 2)) (𝓝 (2 * (M / 2) - M)) := by
      have hc : Continuous (fun ρ : ℝ => 2 * ρ - M) := by fun_prop
      exact hc.continuousWithinAt
    have hden_pos : ∀ᶠ ρ in 𝓝[>] (M / 2), 0 < 2 * ρ - M := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      change M / 2 < ρ at hρ
      linarith
    have hden_gt : Tendsto (fun ρ : ℝ => 2 * ρ - M) (𝓝[>] (M / 2)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by convert hden0 using 2; ring) hden_pos
    have hinv : Tendsto (fun ρ : ℝ => (2 * ρ - M)⁻¹) (𝓝[>] (M / 2)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden_gt
    have hprod : Tendsto (fun ρ : ℝ => T_inf * (2 * ρ + M) * (2 * ρ - M)⁻¹) (𝓝[>] (M / 2))
        atTop :=
      Tendsto.pos_mul_atTop (by positivity : 0 < 2 * T_inf * M) hnum' hinv
    have hev : (fun ρ : ℝ => T_inf * (2 * ρ + M) * (2 * ρ - M)⁻¹) =ᶠ[𝓝[>] (M / 2)] T := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      change M / 2 < ρ at hρ
      have hρpos : 0 < ρ := by linarith
      have hU1 : -2 < M / ρ := by
        have : 0 ≤ M / ρ := by positivity
        linarith
      have hN_eq : N (M / ρ) = (2 * ρ - M) / (2 * ρ + M) := by
        rw [N_form hU1]; field_simp
      have h2m : 2 * ρ - M ≠ 0 := by linarith
      have h2p : 2 * ρ + M ≠ 0 := by positivity
      have hTNρ := hTN ρ hρ
      rw [hN_eq] at hTNρ
      rw [← div_eq_mul_inv]
      field_simp [h2m, h2p] at hTNρ ⊢
      linarith
    exact hprod.congr' hev

/-- **Radial Schwarzschild Tolman law from Boltzmann equilibrium (`U(ρ) = M / ρ`, `M ≥ 0`,
`ρ > M / 2`).** -/
theorem tolman_radial_schwarzschild {M : ℝ} (hM : 0 ≤ M) (T : ℝ → ℝ)
    (hT : ∀ ρ : ℝ, M / 2 < ρ → 0 < T ρ)
    (hEq : ∃ F : ℝ → ℝ, ∀ ρ : ℝ, M / 2 < ρ → ∀ ω_inf : ℝ, 0 < ω_inf →
      boltzmannWeight (T ρ) (localFreq (M / ρ) ω_inf) = F ω_inf) :
    ∃ T_inf : ℝ, 0 < T_inf ∧
      (∀ ρ : ℝ, M / 2 < ρ →
        T ρ * N (M / ρ) = T_inf ∧
        T ρ * ((2 * ρ - M) / (2 * ρ + M)) = T_inf ∧
        T ρ = T_inf * (2 * ρ + M) / (2 * ρ - M) ∧
        T ρ ^ 2 * (1 - 2 * M / (ρ * psi (M / ρ) ^ 2)) = T_inf ^ 2 ∧
        T ρ ^ 4 * N (M / ρ) ^ 4 = T_inf ^ 4 ∧
        (∀ ω_inf : ℝ, 0 < ω_inf →
          N (M / ρ) ^ 3 * planckEnergyDensity (T ρ) (localFreq (M / ρ) ω_inf) =
            planckEnergyDensity T_inf ω_inf)) ∧
      (∀ ρ : ℝ, 0 < ρ → M ≤ ρ →
        T ρ - T_inf * (1 + M / ρ) = T_inf * (M / ρ) ^ 2 / (2 - M / ρ) ∧
        0 ≤ T ρ - T_inf * (1 + M / ρ) ∧
        T ρ - T_inf * (1 + M / ρ) ≤ T_inf * (M / ρ) ^ 2) ∧
      (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ → M ≤ r₁ →
        T r₂ / T r₁ = N (M / r₁) / N (M / r₂) ∧
        T r₂ / T r₁ ≤ 1 ∧
        |T r₂ / T r₁ - (1 - M * (1 / r₁ - 1 / r₂))| ≤ (M / r₁) ^ 2) ∧
      Tendsto T atTop (𝓝 T_inf) ∧
      (0 < M → Tendsto T (𝓝[>] (M / 2)) atTop) := by
  let X := Set.Ioi (M / 2)
  have : Nonempty X := ⟨⟨M / 2 + 1, Set.mem_Ioi.mpr (by linarith)⟩⟩
  let UX : X → ℝ := fun x => M / x.1
  let TX : X → ℝ := fun x => T x.1
  have hUX : ∀ x : X, -2 < UX x ∧ UX x < 2 := fun x =>
    N_radial_mem hM (by linarith [Set.mem_Ioi.mp x.2]) (by linarith [Set.mem_Ioi.mp x.2])
  have hTX : ∀ x : X, 0 < TX x := fun x => hT x.1 x.2
  have hFX : ∃ F : ℝ → ℝ, ∀ x : X, ∀ ω_inf : ℝ, 0 < ω_inf →
      boltzmannWeight (TX x) (localFreq (UX x) ω_inf) = F ω_inf := by
    obtain ⟨F, hF⟩ := hEq
    exact ⟨F, fun x ω_inf hω => hF x.1 x.2 ω_inf hω⟩
  obtain ⟨T_inf, hT_inf, hTN_X⟩ := (tolman_boltzmann_field UX TX hUX hTX).1 hFX
  have hTN : ∀ ρ : ℝ, M / 2 < ρ → T ρ * N (M / ρ) = T_inf := fun ρ hρ =>
    hTN_X ⟨ρ, hρ⟩
  exact ⟨T_inf, hT_inf, tolman_radial_schwarzschild_of_const hM hT_inf T hT hTN⟩

/-- **Radial Schwarzschild Tolman law from Planck mode-occupation equilibrium.** -/
theorem tolman_radial_schwarzschild_planck {M : ℝ} (hM : 0 ≤ M) (T : ℝ → ℝ)
    (hT : ∀ ρ : ℝ, M / 2 < ρ → 0 < T ρ)
    (hEq : ∃ F : ℝ → ℝ, ∀ ρ : ℝ, M / 2 < ρ → ∀ ω_inf : ℝ, 0 < ω_inf →
      planckWeight (T ρ) (localFreq (M / ρ) ω_inf) = F ω_inf) :
    ∃ T_inf : ℝ, 0 < T_inf ∧
      (∀ ρ : ℝ, M / 2 < ρ →
        T ρ * N (M / ρ) = T_inf ∧
        T ρ * ((2 * ρ - M) / (2 * ρ + M)) = T_inf ∧
        T ρ = T_inf * (2 * ρ + M) / (2 * ρ - M) ∧
        T ρ ^ 2 * (1 - 2 * M / (ρ * psi (M / ρ) ^ 2)) = T_inf ^ 2 ∧
        T ρ ^ 4 * N (M / ρ) ^ 4 = T_inf ^ 4 ∧
        (∀ ω_inf : ℝ, 0 < ω_inf →
          N (M / ρ) ^ 3 * planckEnergyDensity (T ρ) (localFreq (M / ρ) ω_inf) =
            planckEnergyDensity T_inf ω_inf)) ∧
      (∀ ρ : ℝ, 0 < ρ → M ≤ ρ →
        T ρ - T_inf * (1 + M / ρ) = T_inf * (M / ρ) ^ 2 / (2 - M / ρ) ∧
        0 ≤ T ρ - T_inf * (1 + M / ρ) ∧
        T ρ - T_inf * (1 + M / ρ) ≤ T_inf * (M / ρ) ^ 2) ∧
      (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ → M ≤ r₁ →
        T r₂ / T r₁ = N (M / r₁) / N (M / r₂) ∧
        T r₂ / T r₁ ≤ 1 ∧
        |T r₂ / T r₁ - (1 - M * (1 / r₁ - 1 / r₂))| ≤ (M / r₁) ^ 2) ∧
      Tendsto T atTop (𝓝 T_inf) ∧
      (0 < M → Tendsto T (𝓝[>] (M / 2)) atTop) := by
  let X := Set.Ioi (M / 2)
  have : Nonempty X := ⟨⟨M / 2 + 1, Set.mem_Ioi.mpr (by linarith)⟩⟩
  let UX : X → ℝ := fun x => M / x.1
  let TX : X → ℝ := fun x => T x.1
  have hUX : ∀ x : X, -2 < UX x ∧ UX x < 2 := fun x =>
    N_radial_mem hM (by linarith [Set.mem_Ioi.mp x.2]) (by linarith [Set.mem_Ioi.mp x.2])
  have hTX : ∀ x : X, 0 < TX x := fun x => hT x.1 x.2
  have hFX : ∃ F : ℝ → ℝ, ∀ x : X, ∀ ω_inf : ℝ, 0 < ω_inf →
      planckWeight (TX x) (localFreq (UX x) ω_inf) = F ω_inf := by
    obtain ⟨F, hF⟩ := hEq
    exact ⟨F, fun x ω_inf hω => hF x.1 x.2 ω_inf hω⟩
  obtain ⟨T_inf, hT_inf, hTN_X⟩ := (tolman_planck_field UX TX hUX hTX).1 hFX
  have hTN : ∀ ρ : ℝ, M / 2 < ρ → T ρ * N (M / ρ) = T_inf := fun ρ hρ =>
    hTN_X ⟨ρ, hρ⟩
  exact ⟨T_inf, hT_inf, tolman_radial_schwarzschild_of_const hM hT_inf T hT hTN⟩

/-! ## Collecting theorem -/

/-- **Tolman's law on the tower's shares (`CRY-111`):**
1. **Redshift of every frequency (`GravityTests.redshift_ratio`, `tower_redshift_steady`):**
   a steady mode of far frequency `ω_inf` has local frequency `localFreq U ω_inf = ω_inf / N U`,
   which is the unique assignment satisfying the tower's redshift ratio and approaching `ω_inf`
   as `r → ∞` (`N(M/r) → 1`).
2. **Derivation of `T(x) N(U(x)) = const` from equilibrium at EVERY frequency `ω_inf > 0`:**
   on any nonempty place space `X` with `U x ∈ (-2, 2)` and `T x > 0`, both Boltzmann equilibrium
   (`exp(-ω/T)`) and Planck occupation equilibrium (`(exp(ω/T) - 1)⁻¹`) at every `ω_inf > 0` hold
   **if and only if** `∃ T_inf > 0, ∀ x, T x * N (U x) = T_inf` (derived, never assumed).
   The derivation also holds for any abstract frequency map `fA, fB` obeying the tower's redshift
   ratio (`boltzmann_same_of_redshift_ratio`).
3. **Radial Schwarzschild field `U(ρ) = M / ρ` (`M ≥ 0`, `ρ > M / 2`):**
   equilibrium at every frequency `ω_inf > 0` yields `T_inf > 0` with `T ρ * N (M / ρ) = T_inf`,
   `T ρ = T_inf * (2ρ + M) / (2ρ - M)`, areal form `T ρ² (1 - 2M / (ρ ψ²)) = T_inf²`,
   weak-field expansion `0 ≤ T ρ - T_inf (1 + M/ρ) ≤ T_inf (M/ρ)²`, ratio bound from
   `GravityTests.redshift_ratio`, asymptotic limit `T ρ → T_inf` as `ρ → ∞`, and
   `T ρ → +∞` as `ρ → (M/2)⁺` when `M > 0`. -/
theorem tolman_on_the_shares :
    (∀ UA UB ω_inf : ℝ, -2 < UA → UA < 2 → -2 < UB → UB < 2 → ω_inf ≠ 0 →
      localFreq UA ω_inf / localFreq UB ω_inf = N UB / N UA ∧
      localFreq UA ω_inf / localFreq UB ω_inf = (alpha UB * omega UA) / (alpha UA * omega UB)) ∧
    (∀ M : ℝ, 0 ≤ M → ∀ f : ℝ → ℝ → ℝ,
      (∀ ρ₁ ρ₂ ω_inf : ℝ, M / 2 < ρ₁ → M / 2 < ρ₂ → 0 < ω_inf →
        f ρ₂ ω_inf ≠ 0 ∧ f ρ₁ ω_inf / f ρ₂ ω_inf = N (M / ρ₂) / N (M / ρ₁)) →
      (∀ ω_inf : ℝ, 0 < ω_inf → Tendsto (fun r : ℝ => f r ω_inf) atTop (𝓝 ω_inf)) →
      ∀ ρ ω_inf : ℝ, M / 2 < ρ → 0 < ω_inf → f ρ ω_inf = localFreq (M / ρ) ω_inf) ∧
    (∀ (X : Type) [Nonempty X] (U T : X → ℝ),
      (∀ x, -2 < U x ∧ U x < 2) → (∀ x, 0 < T x) →
      ((∃ F : ℝ → ℝ, ∀ x : X, ∀ ω_inf : ℝ, 0 < ω_inf →
          boltzmannWeight (T x) (localFreq (U x) ω_inf) = F ω_inf) ↔
        (∃ T_inf : ℝ, 0 < T_inf ∧ ∀ x : X, T x * N (U x) = T_inf)) ∧
      ((∃ F : ℝ → ℝ, ∀ x : X, ∀ ω_inf : ℝ, 0 < ω_inf →
          planckWeight (T x) (localFreq (U x) ω_inf) = F ω_inf) ↔
        (∃ T_inf : ℝ, 0 < T_inf ∧ ∀ x : X, T x * N (U x) = T_inf))) ∧
    (∀ (M : ℝ) (T : ℝ → ℝ), 0 ≤ M → (∀ ρ : ℝ, M / 2 < ρ → 0 < T ρ) →
      ((∃ F : ℝ → ℝ, ∀ ρ : ℝ, M / 2 < ρ → ∀ ω_inf : ℝ, 0 < ω_inf →
          boltzmannWeight (T ρ) (localFreq (M / ρ) ω_inf) = F ω_inf) ∨
       (∃ F : ℝ → ℝ, ∀ ρ : ℝ, M / 2 < ρ → ∀ ω_inf : ℝ, 0 < ω_inf →
          planckWeight (T ρ) (localFreq (M / ρ) ω_inf) = F ω_inf)) →
      ∃ T_inf : ℝ, 0 < T_inf ∧
        (∀ ρ : ℝ, M / 2 < ρ →
          T ρ * N (M / ρ) = T_inf ∧
          T ρ = T_inf * (2 * ρ + M) / (2 * ρ - M) ∧
          T ρ ^ 2 * (1 - 2 * M / (ρ * psi (M / ρ) ^ 2)) = T_inf ^ 2) ∧
        (∀ ρ : ℝ, 0 < ρ → M ≤ ρ →
          0 ≤ T ρ - T_inf * (1 + M / ρ) ∧
          T ρ - T_inf * (1 + M / ρ) ≤ T_inf * (M / ρ) ^ 2) ∧
        (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ → M ≤ r₁ →
          T r₂ / T r₁ = N (M / r₁) / N (M / r₂) ∧
          T r₂ / T r₁ ≤ 1 ∧
          |T r₂ / T r₁ - (1 - M * (1 / r₁ - 1 / r₂))| ≤ (M / r₁) ^ 2) ∧
        Tendsto T atTop (𝓝 T_inf) ∧
        (0 < M → Tendsto T (𝓝[>] (M / 2)) atTop)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro UA UB ω_inf hA1 hA2 hB1 hB2 hω
    exact localFreq_ratio_eq hA1 hA2 hB1 hB2 hω
  · intro M hM f hred hinf ρ ω_inf hρ hω
    exact localFreq_unique_of_redshift hM f hred hinf hρ hω
  · intro X _ U T hU hT
    exact ⟨tolman_boltzmann_field U T hU hT, tolman_planck_field U T hU hT⟩
  · intro M T hM hT hEq
    rcases hEq with hB | hP
    · obtain ⟨T_inf, hT_inf, hprof, hwf, hrat, htop, hhor⟩ :=
        tolman_radial_schwarzschild hM T hT hB
      refine ⟨T_inf, hT_inf, fun ρ hρ => ?_, fun ρ hρ hMρ => ?_, hrat, htop, hhor⟩
      · exact ⟨(hprof ρ hρ).1, (hprof ρ hρ).2.2.1, (hprof ρ hρ).2.2.2.1⟩
      · exact ⟨(hwf ρ hρ hMρ).2.1, (hwf ρ hρ hMρ).2.2⟩
    · obtain ⟨T_inf, hT_inf, hprof, hwf, hrat, htop, hhor⟩ :=
        tolman_radial_schwarzschild_planck hM T hT hP
      refine ⟨T_inf, hT_inf, fun ρ hρ => ?_, fun ρ hρ hMρ => ?_, hrat, htop, hhor⟩
      · exact ⟨(hprof ρ hρ).1, (hprof ρ hρ).2.2.1, (hprof ρ hρ).2.2.2.1⟩
      · exact ⟨(hwf ρ hρ hMρ).2.1, (hwf ρ hρ hMρ).2.2⟩

end

end Mixed.Gravity.TolmanOnTheShares

#print axioms Mixed.Gravity.TolmanOnTheShares.tolman_on_the_shares
