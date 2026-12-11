import Physics.E8.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# ObserversSphereCorollaries

**Records:** CRY-1288
**Shows:**
- `u2_crowd_inv_temp`: `log (exp (-2 * φ)) = -2 * φ`.
- `u2_legendre_chart`: `ω * log N - log α = -φ * sin (gd φ) - log (cos (gd φ)) + log 2`.
- `u3_staircase_phi_N`: `exp (-2 * ((1/2) * log ((B - k)/k))) = k / (B - k)`.
- `u4_two_ninths_iff`: for `-1 ≤ u ≤ 1`, `((1 - u)/2) * ((1 + u)/2) = 2/9 ↔ u = 1/3 ∨ u = -1/3`.
- `u4_koide_amplitude_and_phase`: at `u = 1/3`, `α * ω = 2/9 ∧ ω / α = 2`.
**Does not show:**
- Does not prove any dynamical selection of `B`, `Q/M`, or Koide's mass formula.
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.ObserversSphereCorollaries

open Real

-- U2
theorem u2_crowd_inv_temp (φ : ℝ) : Real.log (Real.exp (-2 * φ)) = -2 * φ :=
  Real.log_exp (-2 * φ)

private lemma gd_cos_sq (φ : ℝ) :
    Real.cos (Real.arcsin (Real.tanh φ)) ^ 2 = (Real.cosh φ)⁻¹ ^ 2 := by
  rw [Real.cos_arcsin]
  have hch : 0 < Real.cosh φ := Real.cosh_pos φ
  have hid : 1 - Real.tanh φ ^ 2 = (Real.cosh φ)⁻¹ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hch2 : Real.cosh φ ^ 2 - Real.sinh φ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq φ
    field_simp [hch.ne']
    linarith
  rw [hid, Real.sq_sqrt (by positivity)]

theorem u2_legendre_chart (φ : ℝ) :
    ((1 + Real.tanh φ) / 2) * Real.log (Real.exp (-2 * φ)) - Real.log ((1 - Real.tanh φ) / 2) =
      -φ * Real.sin (Real.arcsin (Real.tanh φ)) -
        Real.log (Real.cos (Real.arcsin (Real.tanh φ))) + Real.log 2 := by
  have hch : 0 < Real.cosh φ := Real.cosh_pos φ
  have ht_lt : Real.tanh φ < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one hch, Real.sinh_eq, Real.cosh_eq]
    have : 0 < Real.exp (-φ) := Real.exp_pos (-φ)
    linarith
  have ht_gt : -1 < Real.tanh φ := by
    rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ hch, Real.sinh_eq, Real.cosh_eq]
    have : 0 < Real.exp φ := Real.exp_pos φ
    linarith
  have hsin : Real.sin (Real.arcsin (Real.tanh φ)) = Real.tanh φ :=
    Real.sin_arcsin ht_gt.le ht_lt.le
  have hcos_pos : 0 < Real.cos (Real.arcsin (Real.tanh φ)) := by
    rw [Real.cos_arcsin]
    exact Real.sqrt_pos.mpr (by nlinarith)
  have h1mt_pos : 0 < 1 - Real.tanh φ := by linarith
  have h1mt_eq : (1 - Real.tanh φ) = 2 * Real.exp (-φ) / (Real.exp φ + Real.exp (-φ)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hden : Real.exp φ + Real.exp (-φ) ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hcos_eq : Real.cos (Real.arcsin (Real.tanh φ)) = 2 / (Real.exp φ + Real.exp (-φ)) := by
    have hsq := gd_cos_sq φ
    have h2 : (2 / (Real.exp φ + Real.exp (-φ))) ^ 2 = (Real.cosh φ)⁻¹ ^ 2 := by
      rw [Real.cosh_eq]
      have hden : Real.exp φ + Real.exp (-φ) ≠ 0 := by positivity
      field_simp [hden]
    have hpos2 : 0 < 2 / (Real.exp φ + Real.exp (-φ)) := by positivity
    exact (sq_eq_sq₀ hcos_pos.le hpos2.le).mp (hsq.trans h2.symm)
  have h_alpha_eq : (1 - Real.tanh φ) / 2 =
      Real.cos (Real.arcsin (Real.tanh φ)) * Real.exp (-φ) / 2 := by
    rw [h1mt_eq, hcos_eq]
    have hden : Real.exp φ + Real.exp (-φ) ≠ 0 := by positivity
    field_simp [hden]
  rw [Real.log_exp, hsin, h_alpha_eq]
  have hce : Real.cos (Real.arcsin (Real.tanh φ)) * Real.exp (-φ) ≠ 0 :=
    mul_ne_zero hcos_pos.ne' (Real.exp_pos (-φ)).ne'
  rw [Real.log_div hce (by norm_num), Real.log_mul hcos_pos.ne' (Real.exp_pos (-φ)).ne',
    Real.log_exp]
  ring

-- U3
theorem u3_staircase_phi_N (B k : ℝ) (hk : 0 < k) (hkB : k < B) :
    Real.exp (-2 * (Real.log ((B - k) / k) / 2)) = k / (B - k) := by
  have hBk : 0 < B - k := by linarith
  rw [show -2 * (Real.log ((B - k) / k) / 2) = -Real.log ((B - k) / k) by ring,
    Real.exp_neg, Real.exp_log (div_pos hBk hk)]
  field_simp [hk.ne', hBk.ne']

-- U4
theorem u4_two_ninths_iff (u : ℝ) :
    ((1 - u) / 2) * ((1 + u) / 2) = 2 / 9 ↔ u = 1 / 3 ∨ u = -(1 / 3) := by
  have hfac : ((1 - u) / 2) * ((1 + u) / 2) - 2 / 9 = -((u - 1 / 3) * (u + 1 / 3)) / 4 := by ring
  constructor
  · intro h
    have h0 : (u - 1 / 3) * (u + 1 / 3) = 0 := by linarith [h, hfac]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · left; linarith
    · right; linarith
  · intro h
    rcases h with rfl | rfl <;> norm_num

theorem u4_koide_amplitude_and_phase :
    ((1 - (1 / 3 : ℝ)) / 2) * ((1 + (1 / 3 : ℝ)) / 2) = 2 / 9 ∧
      ((1 + (1 / 3 : ℝ)) / 2) / ((1 - (1 / 3 : ℝ)) / 2) = 2 := by
  norm_num

-- U5
noncomputable def rn_psi_sq (M Q ρ : ℝ) : ℝ :=
  (1 + (M + Q) / (2 * ρ)) * (1 + (M - Q) / (2 * ρ))

noncomputable def rn_N (M Q ρ : ℝ) : ℝ :=
  (1 - ((M + Q) / (2 * ρ)) * ((M - Q) / (2 * ρ))) / rn_psi_sq M Q ρ

theorem u5_charged_inversion_N_neg (M Q ρ : ℝ)
    (_hM : 0 < M) (hQ : |Q| < M) (hρ : 0 < ρ) :
    let ρ' := (M ^ 2 - Q ^ 2) / (4 * ρ)
    rn_N M Q ρ' = -rn_N M Q ρ := by
  have hMQ : M ^ 2 - Q ^ 2 > 0 := by
    have h1 := abs_lt.mp hQ
    nlinarith
  have hMQ_ne : M ^ 2 - Q ^ 2 ≠ 0 := hMQ.ne'
  have hMpQ : 0 < M + Q := by linarith [abs_lt.mp hQ]
  have hMmQ : 0 < M - Q := by linarith [abs_lt.mp hQ]
  set ρ' : ℝ := (M ^ 2 - Q ^ 2) / (4 * ρ)
  have hρ' : 0 < ρ' := by positivity
  have hpsi1 : rn_psi_sq M Q ρ ≠ 0 := by unfold rn_psi_sq; positivity
  have hpsi2 : rn_psi_sq M Q ρ' ≠ 0 := by unfold rn_psi_sq; positivity
  unfold rn_N rn_psi_sq at *
  dsimp only [ρ'] at *
  field_simp [hρ.ne', hMQ_ne, hpsi1, hpsi2]
  ring

theorem u5_charged_inversion_ruler (M Q ρ : ℝ)
    (_hM : 0 < M) (hQ : |Q| < M) (hρ : 0 < ρ) :
    let ρ' := (M ^ 2 - Q ^ 2) / (4 * ρ)
    rn_psi_sq M Q ρ' ^ 2 * (-((M ^ 2 - Q ^ 2) / (4 * ρ ^ 2))) ^ 2 = rn_psi_sq M Q ρ ^ 2 := by
  have hMQ : M ^ 2 - Q ^ 2 > 0 := by
    have h1 := abs_lt.mp hQ
    nlinarith
  have hMQ_ne : M ^ 2 - Q ^ 2 ≠ 0 := hMQ.ne'
  unfold rn_psi_sq
  field_simp [hρ.ne', hMQ_ne]
  ring

-- U6: two-source conformal Kelvin image (constant 1 maps to point mass, point masses map to images)
theorem u6_two_point_sources_kelvin (c M₁ M₂ r d₁ d₂ r₁ r₂ d₁' d₂' : ℝ)
    (hc : 0 < c) (hr : 0 < r) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (h₁ : d₁' * r₁ * r = c ^ 2 * d₁) (h₂ : d₂' * r₂ * r = c ^ 2 * d₂) :
    (c / r) * (1 + M₁ / (2 * d₁') + M₂ / (2 * d₂')) =
      c / r + (M₁ * r₁ / (2 * c)) / d₁ + (M₂ * r₂ / (2 * c)) / d₂ := by
  have hd₁_sol : d₁' = c ^ 2 * d₁ / (r₁ * r) :=
    eq_div_of_mul_eq (mul_ne_zero hr₁.ne' hr.ne') (by linear_combination h₁)
  have hd₂_sol : d₂' = c ^ 2 * d₂ / (r₂ * r) :=
    eq_div_of_mul_eq (mul_ne_zero hr₂.ne' hr.ne') (by linear_combination h₂)
  rw [hd₁_sol, hd₂_sol]
  field_simp [hc.ne', hr.ne', hr₁.ne', hr₂.ne', hd₁.ne', hd₂.ne']

-- U8
theorem u8_photon_sphere_at_3M (M : ℝ) (_hM : 0 < M) :
    let u := 2 - Real.sqrt 3
    M * (1 + u) ^ 2 / (2 * u) = 3 * M ∧ (1 - u) / (1 + u) = 1 / Real.sqrt 3 := by
  set u : ℝ := 2 - Real.sqrt 3
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lt : Real.sqrt 3 < 2 := by
    have h3 : Real.sqrt 3 ^ 2 < 2 ^ 2 := by nlinarith [hs3_sq]
    have hnonneg : 0 ≤ Real.sqrt 3 := by positivity
    nlinarith
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have h1pu : 1 + u ≠ 0 := by linarith
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  constructor
  · dsimp only [u]
    field_simp [hu_pos.ne']
    nlinarith [hs3_sq]
  · dsimp only [u]
    field_simp [h1pu, hs3_ne]
    nlinarith [hs3_sq]

theorem u8_isco_at_6M (M : ℝ) (_hM : 0 < M) :
    let u := 5 - 2 * Real.sqrt 6
    M * (1 + u) ^ 2 / (2 * u) = 6 * M ∧ (1 - u) / (1 + u) = Real.sqrt (2 / 3) := by
  set u : ℝ := 5 - 2 * Real.sqrt 6
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_lt : 2 * Real.sqrt 6 < 5 := by
    have h24 : (2 * Real.sqrt 6) ^ 2 < 5 ^ 2 := by nlinarith [hs6_sq]
    have hnonneg : 0 ≤ 2 * Real.sqrt 6 := by positivity
    nlinarith
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have h1pu : 1 + u ≠ 0 := by linarith
  constructor
  · dsimp only [u]
    field_simp [hu_pos.ne']
    nlinarith [hs6_sq]
  · have h_lhs_nonneg : 0 ≤ (1 - u) / (1 + u) := by
      have h1mu : 0 ≤ 1 - u := by
        dsimp only [u]
        have h_gt : 4 < 2 * Real.sqrt 6 := by
          have h16 : 4 ^ 2 < (2 * Real.sqrt 6) ^ 2 := by nlinarith [hs6_sq]
          have hnonneg : 0 ≤ 2 * Real.sqrt 6 := by positivity
          nlinarith
        linarith
      positivity
    have hsq : ((1 - u) / (1 + u)) ^ 2 = 2 / 3 := by
      dsimp only [u]
      field_simp [h1pu]
      nlinarith [hs6_sq]
    rw [← Real.sqrt_sq h_lhs_nonneg, hsq]

#print axioms u2_crowd_inv_temp
#print axioms u2_legendre_chart
#print axioms u3_staircase_phi_N
#print axioms u4_two_ninths_iff
#print axioms u4_koide_amplitude_and_phase
#print axioms u5_charged_inversion_N_neg
#print axioms u5_charged_inversion_ruler
#print axioms u6_two_point_sources_kelvin
#print axioms u8_photon_sphere_at_3M
#print axioms u8_isco_at_6M

end Physics.Counts.ObserversSphereCorollaries
