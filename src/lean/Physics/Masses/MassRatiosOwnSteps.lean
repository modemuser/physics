import Mathlib
import Physics.Masses.ThreeFamiliesOneClock

/-!
# Three-family mass ratios under own steps vs background clock

**Records:** CRY-909
**Shows:**
- **Body-counted invariance (`ratio_invariant_potential_and_speed`, `koide_every_potential_and_speed`):** for ALL potentials `Φ ∈ (-2, 2)`, ALL Lorentz factors `γ > 0`, and ALL nonzero `m`, `σ_j`, the three mass ratios `(restFreqInFlight m σ_i Φ γ / restFreqInFlight m σ_j Φ γ) = σ_i / σ_j` (and squared mass ratios `(σ_i.
- **Background-counted ratios shift (`background_counted_ratio_shifts_for_q_lt_one`, `background_in_flight_and_potential_shifts`):** when `δ_eff = q * δ`, for EVERY `0 < δ ≤ π / 12` and EVERY `0 ≤ q < 1` (for example, either a gravitational redshift `0 < Φ < 2` at rest `γ = 1` or a body in flight `γ > 1` at `Φ = 0`),.
**Does not show:**
- Body-counted rest frequency `restFreqInFlight m σ Φ γ := (N Φ / γ) * (m * σ)` (dealing frequency `q = N Φ / γ` combining potential `Φ` and Lorentz factor `γ`), keeping `δ` fixed per body event.
- Background-counted family angle `δ_eff = q * δ` (`bgSig q δ j := sig (Real.sqrt 2) (q * δ) j`), representing the phase advanced by a background-tick clock at rate `q`.
- Dynamical derivation of `γ` or of Koide's angle `δ = 2/9` from a multi-step scattering operator; `q = N Φ / γ` is put in by definition inside `restFreqInFlight` without a dealt-word (`word`/`rot`) or boosted-dispersion theorem.
- Section 2 proves the background-tick shift only for `0 ≤ q < 1` and the index `(0, 2)` ratio `σ₀ / σ₂` (`σ₀ > σ₂ > σ₁` for `0 < δ ≤ π / 12`); `q > 1` and ratios `(σ₂ / σ₁)`, `(σ₀ / σ₁)` are not treated here.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.MassRatiosOwnSteps

open Real
open Physics.Gravity.TwoRulesGiveSchwarzschild (N alpha omega)
open Physics.Masses.KoideFromEvents (sig sig_nonneg sum_sig sum_sig_sq_sqrt2)
open Physics.Masses.ThreeFamiliesOneClock

/-- Body-counted rest frequency in potential `Φ` and boost factor `γ`: `ω_j(Φ, γ) = (N(Φ)/γ) m σ_j`. -/
noncomputable def restFreqInFlight (m σ Φ γ : ℝ) : ℝ :=
  restPhase (N Φ / γ) m σ

/-- Background-counted Koide amplitude factor when flux advances as `δ_eff = q * δ`. -/
noncomputable def bgSig (q δ : ℝ) (j : Fin 3) : ℝ :=
  sig (sqrt 2) (q * δ) j

/-! ## §1 Body-counted mass ratios are invariant under potential and speed -/

/-- Under own-step counting (`q = N(Φ) / γ`), every family frequency ratio equals `σ_i / σ_j`,
independent of both potential `Φ ∈ (-2, 2)` and Lorentz factor `γ > 0`. -/
theorem ratio_invariant_potential_and_speed {Φ γ m : ℝ} (h1 : -2 < Φ) (h2 : Φ < 2)
    (hγ : 0 < γ) (hm : m ≠ 0) (σi σj : ℝ) (hσ : σj ≠ 0) :
    restFreqInFlight m σi Φ γ / restFreqInFlight m σj Φ γ = σi / σj ∧
    restFreqInFlight m σi Φ γ ^ 2 / restFreqInFlight m σj Φ γ ^ 2 = (σi / σj) ^ 2 := by
  have hq : N Φ / γ ≠ 0 := div_ne_zero (N_pos h1 h2).ne' hγ.ne'
  have hr : restFreqInFlight m σi Φ γ / restFreqInFlight m σj Φ γ = σi / σj :=
    ratio_independent_of_clock hq hm σi σj hσ
  refine ⟨hr, ?_⟩
  rw [← div_pow, hr]

/-- Koide's relation `(∑ M_j) / (∑ √M_j)^2 = 2 / 3` holds for ALL potentials `Φ ∈ (-2, 2)` and ALL
speeds (`γ > 0`) under own-step counting. -/
theorem koide_every_potential_and_speed {Φ γ m : ℝ} (h1 : -2 < Φ) (h2 : Φ < 2) (hγ : 0 < γ)
    (hm : 0 < m) {δ : ℝ} (hδ : |δ| ≤ π / 12) :
    let M : Fin 3 → ℝ := fun j => restFreqInFlight m (sig (sqrt 2) δ j) Φ γ ^ 2
    (M 0 + M 1 + M 2) / (sqrt (M 0) + sqrt (M 1) + sqrt (M 2)) ^ 2 = 2 / 3 := by
  intro M
  have hqpos : 0 < N Φ / γ := div_pos (N_pos h1 h2) hγ
  have hrt : ∀ j, sqrt (M j) = (N Φ / γ) * m * sig (sqrt 2) δ j := by
    intro j
    have hs := sig_nonneg hδ j
    simp only [M, restFreqInFlight, restPhase]
    rw [sqrt_sq (mul_nonneg hqpos.le (mul_nonneg hm.le hs))]
    ring
  rw [hrt 0, hrt 1, hrt 2]
  have h1' := sum_sig (sqrt 2) δ
  have h2' := sum_sig_sq_sqrt2 δ
  simp only [Fin.sum_univ_three] at h1' h2'
  set s0 := sig (sqrt 2) δ 0
  set s1 := sig (sqrt 2) δ 1
  set s2 := sig (sqrt 2) δ 2
  have hden : (N Φ / γ) * m * s0 + (N Φ / γ) * m * s1 + (N Φ / γ) * m * s2 =
      (N Φ / γ) * m * 3 := by
    rw [← h1']; ring
  have hnum : M 0 + M 1 + M 2 = ((N Φ / γ) * m) ^ 2 * 6 := by
    simp only [M, restFreqInFlight, restPhase]
    calc ((N Φ / γ) * (m * s0)) ^ 2 + ((N Φ / γ) * (m * s1)) ^ 2 + ((N Φ / γ) * (m * s2)) ^ 2
        = ((N Φ / γ) * m) ^ 2 * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) := by ring
      _ = ((N Φ / γ) * m) ^ 2 * 6 := by rw [← h2']
  rw [hden, hnum]
  have hNne : N Φ ≠ 0 := (N_pos h1 h2).ne'
  field_simp [hNne, hγ.ne', hm.ne']
  ring

/-! ## §2 Background-counted family angle `q * δ` shifts the mass ratios whenever `q ≠ 1` -/

private lemma sig_0_eq (θ : ℝ) : sig (sqrt 2) θ 0 = 1 + sqrt 2 * cos θ := by
  simp [sig]

private lemma sig_0_anti {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (hlt : θ₁ < θ₂) (hpi : θ₂ ≤ π / 12) :
    sig (sqrt 2) θ₂ 0 < sig (sqrt 2) θ₁ 0 := by
  rw [sig_0_eq, sig_0_eq]
  have hcos : cos θ₂ < cos θ₁ :=
    Real.strictAntiOn_cos ⟨h0, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩ hlt
  have hs2 : 0 < sqrt 2 := by positivity
  linarith [mul_lt_mul_of_pos_left hcos hs2]

private lemma sig_2_mono {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (hlt : θ₁ < θ₂) (hpi : θ₂ ≤ π / 12) :
    sig (sqrt 2) θ₁ 2 < sig (sqrt 2) θ₂ 2 := by
  have hcast : ((2 : Fin 3) : ℕ) = 2 := rfl
  simp only [sig, hcast]
  have heq : ∀ θ : ℝ, cos (θ + 2 * π * (2 : ℕ) / 3) = cos (2 * π / 3 - θ) := fun θ => by
    have hsub : θ + 2 * π * (2 : ℕ) / 3 = 2 * π - (2 * π / 3 - θ) := by
      push_cast; ring
    rw [hsub, Real.cos_two_pi_sub]
  rw [heq θ₁, heq θ₂]
  have hlo : π / 2 ≤ 2 * π / 3 - θ₂ := by linarith [Real.pi_pos]
  have hhi : 2 * π / 3 - θ₁ ≤ π := by linarith [Real.pi_pos]
  have hcos : cos (2 * π / 3 - θ₁) < cos (2 * π / 3 - θ₂) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hs2 : 0 < sqrt 2 := by positivity
  linarith [mul_lt_mul_of_pos_left hcos hs2]

/-- Under background-tick counting (`δ_eff = q * δ`), for every `0 < δ ≤ π / 12` (including `δ = 2 / 9`)
and every `0 ≤ q < 1`, BOTH the amplitude ratio `σ₀ / σ₂` and the mass ratio `(σ₀ / σ₂)^2`
strictly increase (`σ₀(qδ) / σ₂(qδ) > σ₀(δ) / σ₂(δ)`). -/
theorem background_counted_ratio_shifts_for_q_lt_one {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hδ0 : 0 < δ) (hδpi : δ ≤ π / 12) :
    sig (sqrt 2) δ 0 / sig (sqrt 2) δ 2 < bgSig q δ 0 / bgSig q δ 2 ∧
    (sig (sqrt 2) δ 0 / sig (sqrt 2) δ 2) ^ 2 < (bgSig q δ 0 / bgSig q δ 2) ^ 2 := by
  have hqδ0 : 0 ≤ q * δ := mul_nonneg hq0 hδ0.le
  have hqδlt : q * δ < δ := mul_lt_of_lt_one_left hδ0 hq1
  have h0_lt : sig (sqrt 2) δ 0 < bgSig q δ 0 := sig_0_anti hqδ0 hqδlt hδpi
  have h2_lt : bgSig q δ 2 < sig (sqrt 2) δ 2 := sig_2_mono hqδ0 hqδlt hδpi
  have h0_2_pos : 0 < sig (sqrt 2) 0 2 := by
    have h2eq : sig (sqrt 2) 0 2 = 1 - sqrt 2 / 2 := by
      have hc : cos (0 + 2 * π * ((2 : Fin 3) : ℕ) / 3) = -1 / 2 := by
        have hcast : ((2 : Fin 3) : ℕ) = 2 := rfl
        have hsub : (0 : ℝ) + 2 * π * (2 : ℕ) / 3 = 2 * π - (π - π / 3) := by push_cast; ring
        rw [hcast, hsub, Real.cos_two_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
      unfold sig
      rw [hc]; ring
    rw [h2eq]
    have hsq : sqrt 2 < 2 := by
      have hs := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [sqrt_nonneg 2]
    linarith
  have h2_pos : 0 < bgSig q δ 2 := by
    rcases eq_or_lt_of_le hqδ0 with h0 | hpos
    · simpa [bgSig, ← h0] using h0_2_pos
    · exact h0_2_pos.trans (sig_2_mono le_rfl hpos (by linarith))
  have hs2_pos : 0 < sig (sqrt 2) δ 2 := h2_pos.trans h2_lt
  have h0_pos : 0 < sig (sqrt 2) δ 0 := by
    rw [sig_0_eq]
    have hcos : 0 ≤ cos δ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsq : 0 ≤ sqrt 2 := sqrt_nonneg 2
    nlinarith
  have hr1 : sig (sqrt 2) δ 0 / sig (sqrt 2) δ 2 < bgSig q δ 0 / bgSig q δ 2 :=
    (div_lt_div_iff₀ hs2_pos h2_pos).mpr (by nlinarith)
  have hlo0 : 0 ≤ sig (sqrt 2) δ 0 / sig (sqrt 2) δ 2 := div_nonneg h0_pos.le hs2_pos.le
  have hr2 : (sig (sqrt 2) δ 0 / sig (sqrt 2) δ 2) ^ 2 < (bgSig q δ 0 / bgSig q δ 2) ^ 2 :=
    sq_lt_sq' (by linarith) hr1
  exact ⟨hr1, hr2⟩

/-- **Specialization to gravitational redshift & bodies in flight (`CRY-723`):**
For any potential `Φ ∈ (0, 2)` and Lorentz factor `γ ≥ 1` (so `q = N(Φ)/γ < 1`), or purely in
flight (`Φ = 0`, `γ > 1`), background-counted mass ratios shift (`≠`), whereas own-step counting
keeps all mass ratios fixed. -/
theorem background_in_flight_and_potential_shifts {Φ γ δ : ℝ} (h0 : 0 ≤ Φ) (h2 : Φ < 2)
    (h1γ : 1 ≤ γ) (hne : 0 < Φ ∨ 1 < γ) (hδ0 : 0 < δ) (hδpi : δ ≤ π / 12) :
    (bgSig (N Φ / γ) δ 0 / bgSig (N Φ / γ) δ 2) ^ 2 >
      (sig (sqrt 2) δ 0 / sig (sqrt 2) δ 2) ^ 2 := by
  have hNpos : 0 < N Φ := N_pos (by linarith) h2
  have hNle : N Φ ≤ 1 := by
    unfold N alpha omega
    rw [div_le_one (by linarith)]
    linarith
  have hq0 : 0 ≤ N Φ / γ := div_nonneg hNpos.le (by linarith)
  have hq1 : N Φ / γ < 1 := by
    rw [div_lt_one (by linarith)]
    rcases hne with hΦ | hγ
    · have hNlt : N Φ < 1 := by
        unfold N alpha omega
        rw [div_lt_one (by linarith)]
        linarith
      linarith
    · exact lt_of_le_of_lt hNle hγ
  exact (background_counted_ratio_shifts_for_q_lt_one hq0 hq1 hδ0 hδpi).2

#print axioms ratio_invariant_potential_and_speed
#print axioms koide_every_potential_and_speed
#print axioms background_counted_ratio_shifts_for_q_lt_one
#print axioms background_in_flight_and_potential_shifts

end Physics.Masses.MassRatiosOwnSteps
