import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.SpinorAndDirac
import Physics.SpaceTime.WebBoostAndDwell
import Reached.Photon
import Reached.NewtonAndRedshift
import Reached.FCCDiracWalk3D
import Reached.DoubleSlitAndSternGerlach
import Reached.GravitationalWaves
import Reached.Why3Plus1SpinStatisticsAndEverettLoopholes

/-!
# Clean-lattice Equivalence Principle Turn Rules (`CRY-160`, `CRY-103`) and Spin-Statistics Closure

**Records:** CRY-103, CRY-160, CRY-163, CRY-488
**Shows:**
- **Section 1 (`CRY-160`: `WeightEqualsInertia_DwellFlip8D_FCCDiracCayley_CRY160`):**
- Exact `WebBoostAndDwell.W_8d` real-part identity `(1 / 2) * (W_8d k mu 0 0 + (W_8d k mu 0 0)^H) = (cos k * cos mu) * P_8d`, connecting `DwellFlip_8D` directly to the dispersion `E_walk th k = arccos (cos th * cos k)`.
- Exact rest derivatives of `E_walk th`: `E_walk th 0 = th`, first derivative `0`, and exact inverse inertial mass `d^2 E_walk / dk^2 |_{k=0} = cot th = cos th / sin th`.
- Exact `CRY-160` rest WEP dichotomy: naive linear phase `th(x) = mu * N(x)` suffers mass-dependent droop `-(mu / tan mu) * N' != -N'` at `N = 1`, whereas forced `sin(th)` clock scaling `sin(th x) = sin mu * N x` restores exact mass-independent `-N' / N`.
- Exact `3D` `FCCDiracWalk3D` contrast: continuous-time `H_FCC_W4` gives exact rest acceleration `-gPhi` at `Phi(x_0) = 0` for all `m > 0, r4` under `m_eff(x) = m * sqrt(1 + 2 * Phi x)`, whereas its rational Cayley unitary `W_Cayley_W4` (`E_cayley_W4 = 2 * arctan(fccEnergyW4 / 2)`) suffers double Cayley droop `-(1 / (1.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/EquivalencePrincipleTurnRulesAndSpinStatistics, Reached/Quantum Completion And Moduli Inflation] is a top-down target specification (continuum GR/QFT/thermo template or.
**Rests on:** none (mathematics only)
-/

namespace Reached.EquivalencePrincipleTurnRulesAndSpinStatistics

open Physics.SpaceTime Physics.Gravity Physics.Particles

open Matrix BigOperators Filter Topology Set
open scoped Kronecker
open Physics.SpaceTime.Core
open Physics.Particles.SpinorAndDirac
open Physics.SpaceTime.WebBoostAndDwell
open Reached.Photon
open Reached.FCCDiracWalk3D
open Reached.Why3Plus1SpinStatisticsAndEverettLoopholes

/-! ## §0 Elementary Case-Split, Analytic, and Trigonometric Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma hasDerivAt_comp_val {f g : ℝ → ℝ} {x0 y0 f' g' : ℝ}
    (hf : HasDerivAt f f' y0) (hg : HasDerivAt g g' x0) (hgy : g x0 = y0) :
    HasDerivAt (fun s => f (g s)) (f' * g') x0 := by
  have hf' : HasDerivAt f f' (g x0) := by rw [hgy]; exact hf
  exact hf'.comp x0 hg

private lemma cexp_I_mul_real (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    mul_comm Complex.I (Real.sin θ : ℂ)]

private lemma cexp_neg_I_mul_real (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  rw [show -Complex.I * (θ : ℂ) = (((-θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private lemma sin_lt_id_and_mul_cos_lt_sin {μ : ℝ} (hμ0 : 0 < μ) (hμπ : μ < Real.pi / 2) :
    Real.sin μ < μ ∧ μ * Real.cos μ < Real.sin μ := by
  let f : ℝ → ℝ := fun t => t - Real.sin t
  have hf_der : ∀ t : ℝ, HasDerivAt f (1 - Real.cos t) t := fun t => by
    have hid := hasDerivAt_id' t
    simpa using hid.fun_sub hid.sin
  have hf_mono : StrictMonoOn f (Set.Icc 0 (Real.pi / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (continuous_id.sub Real.continuous_sin).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨ht0, htpi⟩ := ht
    change 0 < deriv f t
    rw [(hf_der t).deriv]
    have hct : Real.cos t < 1 := by
      simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) ht0
    linarith
  have hf0 : f 0 < f μ :=
    hf_mono (Set.left_mem_Icc.mpr (by positivity)) ⟨hμ0.le, hμπ.le⟩ hμ0
  simp only [f, Real.sin_zero, sub_zero] at hf0
  let g : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hg_der : ∀ t : ℝ, HasDerivAt g (t * Real.sin t) t := fun t => by
    have hid := hasDerivAt_id' t
    refine (hid.sin.fun_sub (hid.fun_mul hid.cos)).congr_deriv ?_
    ring
  have hg_mono : StrictMonoOn g (Set.Icc 0 (Real.pi / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨ht0, htpi⟩ := ht
    change 0 < deriv g t
    rw [(hg_der t).deriv]
    exact mul_pos ht0 (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith))
  have hg0 : g 0 < g μ :=
    hg_mono (Set.left_mem_Icc.mpr (by positivity)) ⟨hμ0.le, hμπ.le⟩ hμ0
  simp only [g, Real.sin_zero, zero_mul, sub_zero] at hg0
  exact ⟨by linarith, by linarith⟩

private lemma isConst_of_hasDerivAt_zero_Ioo {a b : ℝ} {q : ℝ → ℝ}
    (hq : ∀ x ∈ Set.Ioo a b, HasDerivAt q 0 x) {x x0 : ℝ}
    (hx : x ∈ Set.Ioo a b) (hx0 : x0 ∈ Set.Ioo a b) : q x = q x0 := by
  have hdiff : DifferentiableOn ℝ q (Set.Ioo a b) := fun y hy =>
    (hq y hy).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn q (Set.Ioo a b) := hdiff.continuousOn
  have hmono : MonotoneOn q (Set.Ioo a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo a b) hcont
    · rw [interior_Ioo]; exact hdiff
    · rw [interior_Ioo]; intro y hy; rw [(hq y hy).deriv]
  have hanti : MonotoneOn (fun y => -q y) (Set.Ioo a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo a b) hcont.neg
    · rw [interior_Ioo]; exact fun y hy => (hq y hy).fun_neg.differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]; intro y hy; change 0 ≤ deriv (fun i => -q i) y; rw [(hq y hy).fun_neg.deriv]; simp
  rcases le_total x x0 with hle | hle
  · have h1 : q x ≤ q x0 := hmono hx hx0 hle
    have h2 : -q x ≤ -q x0 := hanti hx hx0 hle
    linarith
  · have h1 : q x0 ≤ q x := hmono hx0 hx hle
    have h2 : -q x0 ≤ -q x := hanti hx0 hx hle
    linarith


/-! ## §1 Weight Equals Inertia (`CRY-160`): `DwellFlip_8D`, Forced `sin(θ)`, and Double Cayley Droop -/

private def P8_reZ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, -1]

private def M8_imZ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 0, 0]

private def G0_imZ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 0, 0, 0, 0, 0]

private lemma P_8d_eq_giC : P_8d = giC P8_reZ 0 := by
  unfold P_8d
  congr 1
  exact mat_eq_of_bool (by decide +kernel)

private lemma M_8d_eq_giC : M_8d = giC 0 M8_imZ := by
  unfold M_8d
  congr 1
  exact mat_eq_of_bool (by decide +kernel)

private lemma G0_8d_eq_giC : G0_8d = giC 0 G0_imZ := by
  unfold G0_8d
  congr 1
  exact mat_eq_of_bool (by decide +kernel)

private lemma dwell8d_basic_alg :
    P_8dᴴ = P_8d ∧ M_8dᴴ = M_8d ∧ G0_8dᴴ = G0_8d ∧
    M_8d * M_8d = 1 ∧ G0_8d * G0_8d = 1 ∧
    M_8d * G0_8d = -(G0_8d * M_8d) ∧
    P_8d * M_8d = M_8d * P_8d ∧ P_8d * G0_8d = G0_8d * P_8d := by
  rw [P_8d_eq_giC, M_8d_eq_giC, G0_8d_eq_giC]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [giC_dag]; congr 1; exact mat_eq_of_bool (by decide +kernel)
  · rw [giC_dag]; congr 1; exact mat_eq_of_bool (by decide +kernel)
  · rw [giC_dag]; congr 1; exact mat_eq_of_bool (by decide +kernel)
  · rw [giC_mul, ← giC_one]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  · rw [giC_mul, ← giC_one]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  · rw [giC_mul, giC_mul, giC_neg]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  · rw [giC_mul, giC_mul]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  · rw [giC_mul, giC_mul]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)

/-- Exact `DwellFlip_8D` real-part identity:
`(1 / 2) * (W_8d k μ 0 0 + (W_8d k μ 0 0)ᴴ) = (cos k * cos μ) * P_8d`. -/
theorem W_8d_cos_part (k μ : ℝ) :
    (1 / 2 : ℂ) • (W_8d k μ 0 0 + (W_8d k μ 0 0)ᴴ) =
      ((Real.cos k * Real.cos μ : ℝ) : ℂ) • P_8d := by
  obtain ⟨hPh, hMh, hG0h, hM2, _, hMG0, hPM, hPG0⟩ := dwell8d_basic_alg
  have hDm0 : Dm_8d 0 = 1 := by simp [Dm_8d, Real.cos_zero, Real.sin_zero]
  have hDs0 : Ds_8d 0 = 1 := by simp [Ds_8d, Real.cos_zero, Real.sin_zero]
  have hFm_dag : (Fm_8d μ)ᴴ =
      (Real.cos (μ / 2) : ℂ) • 1 + (Complex.I * (Real.sin (μ / 2) : ℂ)) • M_8d := by
    simp only [Fm_8d, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hMh, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul,
      sub_neg_eq_add]
  have hFm_u1 : (Fm_8d μ)ᴴ * Fm_8d μ = 1 := by
    have hcs : ((Real.cos (μ / 2) : ℂ) * (Real.cos (μ / 2) : ℂ) +
        (Real.sin (μ / 2) : ℂ) * (Real.sin (μ / 2) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
        Real.cos_sq_add_sin_sq]
      norm_num
    rw [hFm_dag, Fm_8d]
    exact (unitary_cos_sin_herm M_8d hM2 (Real.cos (μ / 2)) (Real.sin (μ / 2)) hcs).1
  have hFm_G0_Fm : Fm_8d μ * G0_8d * Fm_8d μ = G0_8d := by
    have hcomm : Fm_8d μ * G0_8d = G0_8d * (Fm_8d μ)ᴴ := by
      rw [hFm_dag, Fm_8d]
      simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hMG0,
        smul_neg, sub_neg_eq_add]
    rw [hcomm, mul_assoc, hFm_u1, mul_one]
  have hFm_sq : Fm_8d μ * Fm_8d μ = (Real.cos μ : ℂ) • 1 - (Complex.I * (Real.sin μ : ℂ)) • M_8d := by
    have hc2 : (Real.cos (μ / 2) : ℂ) * (Real.cos (μ / 2) : ℂ) -
        (Real.sin (μ / 2) : ℂ) * (Real.sin (μ / 2) : ℂ) = (Real.cos μ : ℂ) := by
      have hr := Real.cos_two_mul' (μ / 2)
      rw [show 2 * (μ / 2) = μ by ring] at hr
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← sq, ← sq, ← hr]
    have hs2 : 2 * (Real.sin (μ / 2) : ℂ) * (Real.cos (μ / 2) : ℂ) = (Real.sin μ : ℂ) := by
      have hr := Real.sin_two_mul (μ / 2)
      rw [show 2 * (μ / 2) = μ by ring] at hr
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← hr]
    have hi : (Complex.I * (Real.sin (μ / 2) : ℂ)) * (Complex.I * (Real.sin (μ / 2) : ℂ)) =
        -((Real.sin (μ / 2) : ℂ) * (Real.sin (μ / 2) : ℂ)) := by
      calc (Complex.I * (Real.sin (μ / 2) : ℂ)) * (Complex.I * (Real.sin (μ / 2) : ℂ))
          = (Complex.I * Complex.I) * ((Real.sin (μ / 2) : ℂ) * (Real.sin (μ / 2) : ℂ)) := by ring
        _ = -((Real.sin (μ / 2) : ℂ) * (Real.sin (μ / 2) : ℂ)) := by rw [Complex.I_mul_I]; ring
    have hcs1 : (Real.cos (μ / 2) : ℂ) * (Complex.I * (Real.sin (μ / 2) : ℂ)) =
        Complex.I * (Real.sin (μ / 2) : ℂ) * (Real.cos (μ / 2) : ℂ) := by ring
    have h2s : Complex.I * (2 * (Real.sin (μ / 2) : ℂ) * (Real.cos (μ / 2) : ℂ)) =
        Complex.I * (Real.sin (μ / 2) : ℂ) * (Real.cos (μ / 2) : ℂ) +
          Complex.I * (Real.sin (μ / 2) : ℂ) * (Real.cos (μ / 2) : ℂ) := by ring
    unfold Fm_8d
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one, hM2,
      hi, hcs1, neg_smul, sub_neg_eq_add]
    rw [← hc2, ← hs2, sub_smul, h2s, add_smul]
    abel
  have hU_eq : Fm_8d μ * Sx_8d k * Fm_8d μ =
      (Real.cos k * Real.cos μ : ℂ) • 1 -
        (Complex.I * (Real.cos k * Real.sin μ : ℂ)) • M_8d -
        (Complex.I * (Real.sin k : ℂ)) • G0_8d := by
    unfold Sx_8d
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, hFm_sq, hFm_G0_Fm, smul_sub, smul_smul, smul_smul,
      show (Real.cos k : ℂ) * (Complex.I * (Real.sin μ : ℂ)) =
        Complex.I * ((Real.cos k : ℂ) * (Real.sin μ : ℂ)) by ring]
  have hW_eq : W_8d k μ 0 0 =
      (Real.cos k * Real.cos μ : ℂ) • P_8d -
        (Complex.I * (Real.cos k * Real.sin μ : ℂ)) • (P_8d * M_8d) -
        (Complex.I * (Real.sin k : ℂ)) • (P_8d * G0_8d) := by
    unfold W_8d
    rw [hDm0, hDs0, mul_one, mul_one, mul_assoc P_8d (Fm_8d μ) (Sx_8d k),
      mul_assoc P_8d _ (Fm_8d μ), hU_eq]
    simp only [mul_sub, Matrix.mul_smul, mul_one]
  have hPM_h : (P_8d * M_8d)ᴴ = P_8d * M_8d := by
    rw [Matrix.conjTranspose_mul, hMh, hPh, hPM]
  have hPG0_h : (P_8d * G0_8d)ᴴ = P_8d * G0_8d := by
    rw [Matrix.conjTranspose_mul, hG0h, hPh, hPG0]
  have hW_dag : (W_8d k μ 0 0)ᴴ =
      (Real.cos k * Real.cos μ : ℂ) • P_8d +
        (Complex.I * (Real.cos k * Real.sin μ : ℂ)) • (P_8d * M_8d) +
        (Complex.I * (Real.sin k : ℂ)) • (P_8d * G0_8d) := by
    rw [hW_eq]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hPh, hPM_h, hPG0_h,
      Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul]
    abel
  rw [hW_dag, hW_eq]
  have hsum : (Real.cos k * Real.cos μ : ℂ) • P_8d -
        (Complex.I * (Real.cos k * Real.sin μ : ℂ)) • (P_8d * M_8d) -
        (Complex.I * (Real.sin k : ℂ)) • (P_8d * G0_8d) +
      ((Real.cos k * Real.cos μ : ℂ) • P_8d +
        (Complex.I * (Real.cos k * Real.sin μ : ℂ)) • (P_8d * M_8d) +
        (Complex.I * (Real.sin k : ℂ)) • (P_8d * G0_8d)) =
      (2 * ((Real.cos k * Real.cos μ : ℝ) : ℂ)) • P_8d := by
    rw [show (2 * ((Real.cos k * Real.cos μ : ℝ) : ℂ)) =
        (Real.cos k * Real.cos μ : ℂ) + (Real.cos k * Real.cos μ : ℂ) by push_cast; ring,
      add_smul]
    abel
  rw [hsum, smul_smul]
  congr 1
  ring

/-- Positive-branch `1D` `DwellFlip_8D` walk quasienergy dispersion `arccos (cos th * cos k)`. -/
noncomputable def E_walk (th k : ℝ) : ℝ :=
  Real.arccos (Real.cos th * Real.cos k)

/-- Phase-shifted `1D` walk quasienergy `phi + E_walk th k`. -/
noncomputable def E_walk_phi (th phi k : ℝ) : ℝ :=
  phi + E_walk th k

private lemma cos_th_pos_and_lt_one {th : ℝ} (hth0 : 0 < th) (hthpi : th < Real.pi / 2) :
    0 < Real.cos th ∧ Real.cos th < 1 := by
  have hcpos : 0 < Real.cos th := Real.cos_pos_of_mem_Ioo ⟨by linarith, hthpi⟩
  have hclt : Real.cos th < 1 := by
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hth0
  exact ⟨hcpos, hclt⟩

private lemma sin_th_pos_and_lt_one {th : ℝ} (hth0 : 0 < th) (hthpi : th < Real.pi / 2) :
    0 < Real.sin th ∧ Real.sin th < 1 := by
  have hspos : 0 < Real.sin th := Real.sin_pos_of_pos_of_lt_pi hth0 (by linarith)
  have hslt : Real.sin th < 1 := by
    have hc := (cos_th_pos_and_lt_one hth0 hthpi).1
    have hsq : Real.sin th ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq th]
    nlinarith
  exact ⟨hspos, hslt⟩

private lemma abs_cos_mul_cos_lt_one {th : ℝ} (hth0 : 0 < th) (hthpi : th < Real.pi / 2) (k : ℝ) :
    |Real.cos th * Real.cos k| < 1 := by
  obtain ⟨hcpos, hclt⟩ := cos_th_pos_and_lt_one hth0 hthpi
  rw [abs_mul, abs_of_pos hcpos]
  calc Real.cos th * |Real.cos k| ≤ Real.cos th * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one k) hcpos.le
    _ = Real.cos th := mul_one _
    _ < 1 := hclt

private lemma one_sub_cos_sq_mul_cos_sq_pos {th : ℝ} (hth0 : 0 < th) (hthpi : th < Real.pi / 2)
    (k : ℝ) :
    0 < 1 - (Real.cos th * Real.cos k) ^ 2 := by
  have habs := abs_cos_mul_cos_lt_one hth0 hthpi k
  have hsq : (Real.cos th * Real.cos k) ^ 2 < 1 := by
    nlinarith [abs_lt.mp habs]
  linarith

private lemma E_walk_hasDerivAt_k {th : ℝ} (hth0 : 0 < th) (hthpi : th < Real.pi / 2) (k : ℝ) :
    HasDerivAt (E_walk th)
      (Real.cos th * Real.sin k / Real.sqrt (1 - (Real.cos th * Real.cos k) ^ 2)) k := by
  have habs := abs_lt.mp (abs_cos_mul_cos_lt_one hth0 hthpi k)
  have harc : HasDerivAt Real.arccos
      (-(1 / Real.sqrt (1 - (Real.cos th * Real.cos k) ^ 2))) (Real.cos th * Real.cos k) :=
    Real.hasDerivAt_arccos (by linarith) (by linarith)
  have hinner : HasDerivAt (fun q : ℝ => Real.cos th * Real.cos q) (-(Real.cos th * Real.sin k)) k := by
    refine ((hasDerivAt_id' k).cos.const_mul (Real.cos th)).congr_deriv ?_
    ring
  have hcomp := hasDerivAt_comp_val harc hinner rfl
  refine hcomp.congr_deriv ?_
  ring

private lemma E_walk_deriv_k_hasDerivAt {th : ℝ} (hth0 : 0 < th) (hthpi : th < Real.pi / 2) (k : ℝ) :
    HasDerivAt (fun q => Real.cos th * Real.sin q / Real.sqrt (1 - (Real.cos th * Real.cos q) ^ 2))
      (Real.cos th * Real.cos k * Real.sin th ^ 2 /
        (Real.sqrt (1 - (Real.cos th * Real.cos k) ^ 2)) ^ 3) k := by
  let S : ℝ → ℝ := fun q => Real.sqrt (1 - (Real.cos th * Real.cos q) ^ 2)
  have hrad_pos : 0 < 1 - (Real.cos th * Real.cos k) ^ 2 :=
    one_sub_cos_sq_mul_cos_sq_pos hth0 hthpi k
  have hS_pos : 0 < S k := Real.sqrt_pos.mpr hrad_pos
  have hS_sq : S k ^ 2 = 1 - (Real.cos th * Real.cos k) ^ 2 := Real.sq_sqrt hrad_pos.le
  have hnum : HasDerivAt (fun q => Real.cos th * Real.sin q) (Real.cos th * Real.cos k) k :=
    ((hasDerivAt_id' k).sin.const_mul (Real.cos th)).congr_deriv (by ring)
  have hrad : HasDerivAt (fun q => 1 - (Real.cos th * Real.cos q) ^ 2)
      (2 * Real.cos th ^ 2 * Real.cos k * Real.sin k) k := by
    have hinner : HasDerivAt (fun q => Real.cos th * Real.cos q) (-(Real.cos th * Real.sin k)) k := by
      refine ((hasDerivAt_id' k).cos.const_mul (Real.cos th)).congr_deriv ?_
      ring
    have hpow := hinner.fun_pow 2
    refine ((hasDerivAt_const k (1 : ℝ)).fun_sub hpow).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hden : HasDerivAt S
      (Real.cos th ^ 2 * Real.cos k * Real.sin k / S k) k := by
    refine (hrad.sqrt hrad_pos.ne').congr_deriv ?_
    change (2 * Real.cos th ^ 2 * Real.cos k * Real.sin k) / (2 * S k) = _
    field_simp [hS_pos.ne']
  have hq := hnum.fun_div hden hS_pos.ne'
  refine hq.congr_deriv ?_
  have htrig : 1 - (Real.cos th * Real.cos k) ^ 2 - Real.cos th ^ 2 * Real.sin k ^ 2 =
      Real.sin th ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq th
    have h2 := Real.sin_sq_add_cos_sq k
    nlinarith
  change (Real.cos th * Real.cos k * S k -
      Real.cos th * Real.sin k * (Real.cos th ^ 2 * Real.cos k * Real.sin k / S k)) / S k ^ 2 =
    Real.cos th * Real.cos k * Real.sin th ^ 2 / S k ^ 3
  field_simp [hS_pos.ne']
  rw [hS_sq]
  linear_combination Real.cos th * Real.cos k * htrig

/-- First and second `k`-derivatives of `E_walk th` at `k = 0` for `th ∈ (0, π / 2)`:
`E_walk th 0 = th`, `HasDerivAt (E_walk th) 0 0`, and exact inverse inertial mass `cot th`. -/
theorem E_walk_rest_derivatives (th : ℝ) (hth0 : 0 < th) (hthpi : th < Real.pi / 2) :
    E_walk th 0 = th ∧
    HasDerivAt (E_walk th) 0 0 ∧
    HasDerivAt (fun k => Real.cos th * Real.sin k / Real.sqrt (1 - (Real.cos th * Real.cos k) ^ 2))
      (Real.cos th / Real.sin th) 0 ∧
    HasDerivAt (fun s => deriv (E_walk th) s) (Real.cos th / Real.sin th) 0 := by
  have hs_pos : 0 < Real.sin th := (sin_th_pos_and_lt_one hth0 hthpi).1
  have h0 : E_walk th 0 = th := by
    unfold E_walk
    rw [Real.cos_zero, mul_one]
    exact Real.arccos_cos hth0.le (by linarith)
  have hd1 : HasDerivAt (E_walk th) 0 0 := by
    simpa [Real.sin_zero] using E_walk_hasDerivAt_k hth0 hthpi 0
  have hderiv_eq : (fun s => deriv (E_walk th) s) =
      fun s => Real.cos th * Real.sin s / Real.sqrt (1 - (Real.cos th * Real.cos s) ^ 2) := by
    funext s
    exact (E_walk_hasDerivAt_k hth0 hthpi s).deriv
  have hd2_expl : HasDerivAt
      (fun k => Real.cos th * Real.sin k / Real.sqrt (1 - (Real.cos th * Real.cos k) ^ 2))
      (Real.cos th / Real.sin th) 0 := by
    have h := E_walk_deriv_k_hasDerivAt hth0 hthpi 0
    have hsq : 1 - Real.cos th ^ 2 = Real.sin th ^ 2 := by linarith [Real.sin_sq_add_cos_sq th]
    have hrt : Real.sqrt (1 - Real.cos th ^ 2) = Real.sin th := by
      rw [hsq, Real.sqrt_sq hs_pos.le]
    refine h.congr_deriv ?_
    rw [Real.cos_zero, mul_one, hrt]
    field_simp [hs_pos.ne']
  refine ⟨h0, hd1, hd2_expl, ?_⟩
  rw [hderiv_eq]
  exact hd2_expl

private lemma fccDispSqW4_axis_eq (r4 m : ℝ) (i : Fin 3) (t : ℝ) :
    FCCDiracWalk3D.fccDispSqW4 r4 m (Function.update (0 : Fin 3 → ℝ) i t) =
      Real.sin t ^ 2 + (m + 16 * r4 * (1 - Real.cos t) ^ 2) ^ 2 := by
  have hsin : ∑ j : Fin 3, (FCCDiracWalk3D.fccSinVec (Function.update (0 : Fin 3 → ℝ) i t) j) ^ 2 =
      Real.sin t ^ 2 := by
    have h0 : ∀ k : Fin 3 → ℝ, FCCDiracWalk3D.fccSinVec k 0 =
        (1 / 2 : ℝ) * Real.sin (k 0) * (Real.cos (k 1) + Real.cos (k 2)) := by
      intro k
      simp only [FCCDiracWalk3D.fccSinVec, Fin.sum_univ_six, FCCDiracWalk3D.fccEdge6,
        dot3R, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hs1 : Real.sin (k 0 * 1 + k 1 * 1 + k 2 * 0) +
          Real.sin (k 0 * 1 + k 1 * (-1) + k 2 * 0) = 2 * Real.sin (k 0) * Real.cos (k 1) := by
        rw [show k 0 * 1 + k 1 * 1 + k 2 * 0 = k 0 + k 1 by ring,
          show k 0 * 1 + k 1 * (-1) + k 2 * 0 = k 0 - k 1 by ring, Real.sin_add, Real.sin_sub]
        ring
      have hs2 : Real.sin (k 0 * 1 + k 1 * 0 + k 2 * 1) +
          Real.sin (k 0 * 1 + k 1 * 0 + k 2 * (-1)) = 2 * Real.sin (k 0) * Real.cos (k 2) := by
        rw [show k 0 * 1 + k 1 * 0 + k 2 * 1 = k 0 + k 2 by ring,
          show k 0 * 1 + k 1 * 0 + k 2 * (-1) = k 0 - k 2 by ring, Real.sin_add, Real.sin_sub]
        ring
      linarith
    have h1 : ∀ k : Fin 3 → ℝ, FCCDiracWalk3D.fccSinVec k 1 =
        (1 / 2 : ℝ) * Real.sin (k 1) * (Real.cos (k 0) + Real.cos (k 2)) := by
      intro k
      simp only [FCCDiracWalk3D.fccSinVec, Fin.sum_univ_six, FCCDiracWalk3D.fccEdge6,
        dot3R, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hs1 : Real.sin (k 0 * 1 + k 1 * 1 + k 2 * 0) -
          Real.sin (k 0 * 1 + k 1 * (-1) + k 2 * 0) = 2 * Real.cos (k 0) * Real.sin (k 1) := by
        rw [show k 0 * 1 + k 1 * 1 + k 2 * 0 = k 0 + k 1 by ring,
          show k 0 * 1 + k 1 * (-1) + k 2 * 0 = k 0 - k 1 by ring, Real.sin_add, Real.sin_sub]
        ring
      have hs2 : Real.sin (k 1 * 1 + k 2 * 1 + k 0 * 0) +
          Real.sin (k 1 * 1 + k 2 * (-1) + k 0 * 0) = 2 * Real.sin (k 1) * Real.cos (k 2) := by
        rw [show k 1 * 1 + k 2 * 1 + k 0 * 0 = k 1 + k 2 by ring,
          show k 1 * 1 + k 2 * (-1) + k 0 * 0 = k 1 - k 2 by ring, Real.sin_add, Real.sin_sub]
        ring
      have ha1 : k 0 * 0 + k 1 * 1 + k 2 * 1 = k 1 * 1 + k 2 * 1 + k 0 * 0 := by ring
      have ha2 : k 0 * 0 + k 1 * 1 + k 2 * (-1) = k 1 * 1 + k 2 * (-1) + k 0 * 0 := by ring
      rw [ha1, ha2] at *
      linarith
    have h2 : ∀ k : Fin 3 → ℝ, FCCDiracWalk3D.fccSinVec k 2 =
        (1 / 2 : ℝ) * Real.sin (k 2) * (Real.cos (k 0) + Real.cos (k 1)) := by
      intro k
      simp only [FCCDiracWalk3D.fccSinVec, Fin.sum_univ_six, FCCDiracWalk3D.fccEdge6,
        dot3R, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hs1 : Real.sin (k 0 * 1 + k 1 * 0 + k 2 * 1) -
          Real.sin (k 0 * 1 + k 1 * 0 + k 2 * (-1)) = 2 * Real.cos (k 0) * Real.sin (k 2) := by
        rw [show k 0 * 1 + k 1 * 0 + k 2 * 1 = k 0 + k 2 by ring,
          show k 0 * 1 + k 1 * 0 + k 2 * (-1) = k 0 - k 2 by ring, Real.sin_add, Real.sin_sub]
        ring
      have hs2 : Real.sin (k 0 * 0 + k 1 * 1 + k 2 * 1) -
          Real.sin (k 0 * 0 + k 1 * 1 + k 2 * (-1)) = 2 * Real.cos (k 1) * Real.sin (k 2) := by
        rw [show k 0 * 0 + k 1 * 1 + k 2 * 1 = k 1 + k 2 by ring,
          show k 0 * 0 + k 1 * 1 + k 2 * (-1) = k 1 - k 2 by ring, Real.sin_add, Real.sin_sub]
        ring
      linarith
    rw [Fin.sum_univ_three, h0, h1, h2]
    fin_cases i <;> simp <;> ring
  have hlap : (∑ a : Fin 6, (1 - Real.cos (dot3R (Function.update (0 : Fin 3 → ℝ) i t)
      (FCCDiracWalk3D.fccEdge6 a)))) = 4 * (1 - Real.cos t) := by
    rw [FCCDiracWalk3D.fccLap_closed]
    fin_cases i <;> simp <;> ring
  unfold FCCDiracWalk3D.fccDispSqW4 FCCDiracWalk3D.fccWilson4
  rw [hsin, hlap]
  ring

/-- Cayley eigenphase of `FCCDiracWalk3D.W_Cayley_W4`:
`E_cayley_W4 r4 m k = 2 * arctan (fccEnergyW4 r4 m k / 2)`. -/
noncomputable def E_cayley_W4 (r4 m : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  2 * Real.arctan (FCCDiracWalk3D.fccEnergyW4 r4 m k / 2)

private lemma cayley_W4_derivatives (r4 m : ℝ) (hm : 0 < m) (i : Fin 3) :
    E_cayley_W4 r4 m 0 = 2 * Real.arctan (m / 2) ∧
    HasDerivAt (fun u => E_cayley_W4 r4 u 0) (1 / (1 + m ^ 2 / 4)) m ∧
    HasDerivAt (fun t => E_cayley_W4 r4 m (Function.update 0 i t)) 0 0 ∧
    HasDerivAt (fun s => deriv (fun t => E_cayley_W4 r4 m (Function.update 0 i t)) s)
      ((1 / m) / (1 + m ^ 2 / 4)) 0 := by
  have h0 : E_cayley_W4 r4 m 0 = 2 * Real.arctan (m / 2) := by
    unfold E_cayley_W4
    rw [FCCDiracWalk3D.fccEnergyW4_zero r4 m hm.le]
  have hU_m : (fun u => E_cayley_W4 r4 u 0) =ᶠ[𝓝 m] (fun u => 2 * Real.arctan (u / 2)) := by
    filter_upwards [Ioi_mem_nhds hm] with u hu
    unfold E_cayley_W4
    rw [FCCDiracWalk3D.fccEnergyW4_zero r4 u hu.le]
  have hdm : HasDerivAt (fun u => E_cayley_W4 r4 u 0) (1 / (1 + m ^ 2 / 4)) m := by
    have harc := ((hasDerivAt_id' m).div_const (2 : ℝ)).arctan.const_mul (2 : ℝ)
    refine (harc.congr_of_eventuallyEq hU_m).congr_deriv ?_
    have hpos : 0 < 1 + m ^ 2 / 4 := by positivity
    field_simp [hpos.ne']
    ring
  let g : ℝ → ℝ := fun t => Real.sin t ^ 2 + (m + 16 * r4 * (1 - Real.cos t) ^ 2) ^ 2
  let g' : ℝ → ℝ := fun t =>
    2 * Real.sin t * Real.cos t +
      2 * (m + 16 * r4 * (1 - Real.cos t) ^ 2) * (32 * r4 * (1 - Real.cos t) * Real.sin t)
  have hg_der : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have hsin := (hasDerivAt_id' t).sin
    have h1mc : HasDerivAt (fun u : ℝ => 1 - Real.cos u) (Real.sin t) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t).cos).congr_deriv (by ring)
    have h1mc2 : HasDerivAt (fun u : ℝ => (1 - Real.cos u) ^ 2) (2 * (1 - Real.cos t) * Real.sin t) t :=
      (h1mc.fun_pow 2).congr_deriv (by simp)
    have hw : HasDerivAt (fun u : ℝ => m + 16 * r4 * (1 - Real.cos u) ^ 2)
        (32 * r4 * (1 - Real.cos t) * Real.sin t) t :=
      ((h1mc2.const_mul (16 * r4)).const_add m).congr_deriv (by ring)
    exact ((hsin.fun_pow 2).fun_add (hw.fun_pow 2)).congr_deriv (by dsimp only [g']; simp)
  have hg0 : g 0 = m ^ 2 := by simp [g, Real.sin_zero, Real.cos_zero]
  have hf_eq : (fun t => FCCDiracWalk3D.fccEnergyW4 r4 m (Function.update 0 i t)) =
      fun t => Real.sqrt (g t) := by
    funext t
    unfold FCCDiracWalk3D.fccEnergyW4
    rw [fccDispSqW4_axis_eq r4 m i t]
  have hU_open : IsOpen {s : ℝ | 0 < g s} :=
    isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun t => (hg_der t).continuousAt)
  have h0U : (0 : ℝ) ∈ {s : ℝ | 0 < g s} := by
    change 0 < g 0; rw [hg0]; positivity
  have hf_der_nhds : ∀ s ∈ ({s : ℝ | 0 < g s} : Set ℝ),
      HasDerivAt (fun t => FCCDiracWalk3D.fccEnergyW4 r4 m (Function.update 0 i t))
        (g' s / (2 * Real.sqrt (g s))) s := by
    intro s hs
    rw [hf_eq]
    exact (hg_der s).sqrt hs.ne'
  have hE_der_nhds : ∀ s ∈ ({s : ℝ | 0 < g s} : Set ℝ),
      HasDerivAt (fun t => E_cayley_W4 r4 m (Function.update 0 i t))
        ((1 / (1 + (FCCDiracWalk3D.fccEnergyW4 r4 m (Function.update 0 i s)) ^ 2 / 4)) *
          (g' s / (2 * Real.sqrt (g s)))) s := by
    intro s hs
    have hf_s := hf_der_nhds s hs
    have harc := ((hf_s.div_const (2 : ℝ)).arctan).const_mul (2 : ℝ)
    refine harc.congr_deriv ?_
    set E := FCCDiracWalk3D.fccEnergyW4 r4 m (Function.update 0 i s)
    have hden : 0 < 1 + (E / 2) ^ 2 := by positivity
    have hden2 : 0 < 1 + E ^ 2 / 4 := by positivity
    have hsqE : 1 + (E / 2) ^ 2 = 1 + E ^ 2 / 4 := by ring
    change 2 * (1 / (1 + (E / 2) ^ 2) * (g' s / (2 * Real.sqrt (g s)) / 2)) =
      1 / (1 + E ^ 2 / 4) * (g' s / (2 * Real.sqrt (g s)))
    rw [hsqE]
    ring
  have hd1_k : HasDerivAt (fun t => E_cayley_W4 r4 m (Function.update 0 i t)) 0 0 := by
    have h := hE_der_nhds 0 h0U
    refine h.congr_deriv ?_
    simp [g', Real.sin_zero]
  have hev_deriv : (fun s => deriv (fun t => E_cayley_W4 r4 m (Function.update 0 i t)) s) =ᶠ[𝓝 0]
      fun s => (1 / (1 + (FCCDiracWalk3D.fccEnergyW4 r4 m (Function.update 0 i s)) ^ 2 / 4)) *
        deriv (fun t => FCCDiracWalk3D.fccEnergyW4 r4 m (Function.update 0 i t)) s := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds h0U) fun s hs => ?_
    dsimp only
    rw [(hE_der_nhds s hs).deriv, (hf_der_nhds s hs).deriv]
  have h1_der : HasDerivAt
      (fun s => 1 / (1 + (FCCDiracWalk3D.fccEnergyW4 r4 m (Function.update 0 i s)) ^ 2 / 4)) 0 0 := by
    have hf0_der : HasDerivAt (fun t => FCCDiracWalk3D.fccEnergyW4 r4 m (Function.update 0 i t)) 0 0 := by
      have h := hf_der_nhds 0 h0U
      refine h.congr_deriv ?_
      simp [g', Real.sin_zero]
    have hden_der : HasDerivAt
        (fun s => 1 + (FCCDiracWalk3D.fccEnergyW4 r4 m (Function.update 0 i s)) ^ 2 / 4) 0 0 := by
      have hsq := (hf0_der.fun_pow 2).div_const (4 : ℝ)
      refine (hsq.const_add (1 : ℝ)).congr_deriv ?_
      simp
    have hden0 : 1 + (FCCDiracWalk3D.fccEnergyW4 r4 m (Function.update 0 i 0)) ^ 2 / 4 = 1 + m ^ 2 / 4 := by
      have hupd : Function.update (0 : Fin 3 → ℝ) i 0 = 0 := by
        ext j; by_cases hj : j = i <;> simp [hj]
      rw [hupd, FCCDiracWalk3D.fccEnergyW4_zero r4 m hm.le]
    have hq := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hden_der (by rw [hden0]; positivity)
    refine hq.congr_deriv ?_
    simp
  have h2_der := FCCDiracWalk3D.fccEnergyW4_second_deriv_at_zero r4 m hm i
  have hprod := h1_der.fun_mul h2_der
  have hd2_k : HasDerivAt (fun s => deriv (fun t => E_cayley_W4 r4 m (Function.update 0 i t)) s)
      ((1 / m) / (1 + m ^ 2 / 4)) 0 := by
    refine (hprod.congr_of_eventuallyEq hev_deriv).congr_deriv ?_
    have hupd : Function.update (0 : Fin 3 → ℝ) i 0 = 0 := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [hupd, FCCDiracWalk3D.fccEnergyW4_zero r4 m hm.le, FCCDiracWalk3D.fccEnergyW4_first_deriv_at_zero r4 m hm i]
    ring
  exact ⟨h0, hdm, hd1_k, hd2_k⟩

/-- **Section 1 Headline Theorem (`WeightEqualsInertia_DwellFlip8D_FCCDiracCayley_CRY160`, `CRY-160`, `shape, not a result`):**
Proves exact rest-limit Weight Equals Inertia across `DwellFlip_8D` and `3D` `FCCDiracWalk3D`:
1. `W_8d_cos_part`: `(1/2)(W_8d k μ 0 0 + W_8dᴴ) = (cos k * cos μ) P_8d` and `Hsin_8d^2 = (1 - (cos μ cos k)^2) I_8`.
2. `E_walk_rest_derivatives`: `E_walk θ 0 = θ`, `deriv_k E_walk |_{k=0} = 0`, `deriv_k^2 E_walk |_{k=0} = cot θ = 1 / tan θ`.
3. Naive linear clock coupling `θ(x) = μ * N(x)` droops below free fall at `N = 1`: `-(μ / tan μ) * N' ≠ -N'`
   (`0 < μ / tan μ < 1`) for all `μ ∈ (0, π / 2)`.
4. Forced `sin(θ)` clock coupling `θ(x) = arcsin(sin μ * N x)` achieves exact mass-independent free fall
   `-cot(θ x) * θ'(x) = -N'(x) / N(x)` identically for all `μ ∈ (0, π / 2)` (`0 < sin μ * N x < 1`).
5. `3D` `FCCDiracWalk3D` rest WEP vs Double Cayley Droop: `H_FCC_W4` gives exact `-gPhi` at
   `Phi(x_0) = 0` under `m_eff(x) = m * sqrt(1 + 2 * Phi x)`, whereas Cayley phase `E_cayley_W4`
   with `m_eff = m * N` gives double droop `-(1 / (1 + m^2 / 4)^2) * N' ≠ -N'` at `N = 1`, and
   slope-forced `m_eff'(x) = m * (1 + m^2 / 4)^2 * N'(x)` restores `-N'`. -/
theorem WeightEqualsInertia_DwellFlip8D_FCCDiracCayley_CRY160 :
    (∀ k μ : ℝ,
      (1 / 2 : ℂ) • (W_8d k μ 0 0 + (W_8d k μ 0 0)ᴴ) =
        ((Real.cos k * Real.cos μ : ℝ) : ℂ) • P_8d ∧
      (Hsin_8d k μ 0 0) ^ 2 = ((1 - (Real.cos μ * Real.cos k) ^ 2 : ℝ) : ℂ) • 1) ∧
    (∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
      E_walk θ 0 = θ ∧
      HasDerivAt (E_walk θ) 0 0 ∧
      HasDerivAt (fun k => Real.cos θ * Real.sin k / Real.sqrt (1 - (Real.cos θ * Real.cos k) ^ 2))
        (Real.cos θ / Real.sin θ) 0 ∧
      HasDerivAt (fun s => deriv (E_walk θ) s) (Real.cos θ / Real.sin θ) 0) ∧
    (∀ (μ : ℝ) (N : ℝ → ℝ) (x0 gN : ℝ),
      0 < μ → μ < Real.pi / 2 → N x0 = 1 → HasDerivAt N gN x0 →
        let θ := fun x => μ * N x
        HasDerivAt θ (μ * gN) x0 ∧
        -(Real.cos (θ x0) / Real.sin (θ x0)) * (μ * gN) = -(μ / Real.tan μ) * gN ∧
        0 < μ / Real.tan μ ∧ μ / Real.tan μ < 1 ∧
        (gN ≠ 0 → -(Real.cos (θ x0) / Real.sin (θ x0)) * (μ * gN) ≠ -gN)) ∧
    (∀ (μ : ℝ) (N : ℝ → ℝ) (x gN : ℝ),
      0 < μ → μ < Real.pi / 2 → 0 < N x → Real.sin μ * N x < 1 → HasDerivAt N gN x →
        let θ := fun u => Real.arcsin (Real.sin μ * N u)
        let θ' := Real.sin μ * gN / Real.sqrt (1 - (Real.sin μ * N x) ^ 2)
        0 < θ x ∧ θ x < Real.pi / 2 ∧
        Real.sin (θ x) = Real.sin μ * N x ∧
        HasDerivAt θ θ' x ∧
        -(Real.cos (θ x) / Real.sin (θ x)) * θ' = -gN / N x) ∧
    ((∀ (r4 m : ℝ) (Phi : ℝ → ℝ) (x0 gPhi : ℝ) (i : Fin 3),
        0 < m → Phi x0 = 0 → HasDerivAt Phi gPhi x0 →
          -(deriv (fun s => deriv (fun t => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x0))
            (Function.update 0 i t)) s) 0) *
            deriv (fun x => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x)) 0) x0 = -gPhi) ∧
      (∀ (r4 m : ℝ) (N : ℝ → ℝ) (x0 gN : ℝ) (i : Fin 3),
        0 < m → N x0 = 1 → HasDerivAt N gN x0 →
          HasDerivAt (fun u => E_cayley_W4 r4 u 0) (1 / (1 + m ^ 2 / 4)) m ∧
          HasDerivAt (fun s => deriv (fun t => E_cayley_W4 r4 m (Function.update 0 i t)) s)
            ((1 / m) / (1 + m ^ 2 / 4)) 0 ∧
          HasDerivAt (fun x => E_cayley_W4 r4 (m * N x) 0) (m * gN / (1 + m ^ 2 / 4)) x0 ∧
          -(deriv (fun s => deriv (fun t => E_cayley_W4 r4 (m * N x0) (Function.update 0 i t)) s) 0) *
            deriv (fun x => E_cayley_W4 r4 (m * N x) 0) x0 = -(1 / (1 + m ^ 2 / 4) ^ 2) * gN ∧
          0 < 1 / (1 + m ^ 2 / 4) ^ 2 ∧ 1 / (1 + m ^ 2 / 4) ^ 2 < 1 ∧
          (gN ≠ 0 → -(1 / (1 + m ^ 2 / 4) ^ 2) * gN ≠ -gN) ∧
          (∀ (m_eff : ℝ → ℝ), m_eff x0 = m →
            HasDerivAt m_eff (m * (1 + m ^ 2 / 4) ^ 2 * gN) x0 →
              -(deriv (fun s => deriv (fun t => E_cayley_W4 r4 (m_eff x0)
                (Function.update 0 i t)) s) 0) *
                deriv (fun x => E_cayley_W4 r4 (m_eff x) 0) x0 = -gN))) := by
  refine ⟨?_, E_walk_rest_derivatives, ?_, ?_, ?_⟩
  · intro k μ
    refine ⟨W_8d_cos_part k μ, ?_⟩
    have hdisp := DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2 k μ 0 0
    have hsq := hdisp.2.2.2.1
    rw [hsq]
    congr 1
    congr 1
    have h1 := Real.sin_sq_add_cos_sq k
    have h2 := Real.sin_sq_add_cos_sq μ
    simp only [Real.cos_zero, one_mul]
    nlinarith
  · intro μ N x0 gN hμ0 hμπ hN1 hND
    obtain ⟨_, hmc⟩ := sin_lt_id_and_mul_cos_lt_sin hμ0 hμπ
    have hs_pos : 0 < Real.sin μ := (sin_th_pos_and_lt_one hμ0 hμπ).1
    have hc_pos : 0 < Real.cos μ := (cos_th_pos_and_lt_one hμ0 hμπ).1
    have ht_pos : 0 < Real.tan μ := by rw [Real.tan_eq_sin_div_cos]; positivity
    have hD : HasDerivAt (fun x => μ * N x) (μ * gN) x0 := hND.const_mul μ
    have heq : -(Real.cos (μ * N x0) / Real.sin (μ * N x0)) * (μ * gN) =
        -(μ / Real.tan μ) * gN := by
      rw [hN1, mul_one, Real.tan_eq_sin_div_cos]
      field_simp [hs_pos.ne', hc_pos.ne']
    have hlt : μ / Real.tan μ < 1 := by
      rw [div_lt_one ht_pos, Real.tan_eq_sin_div_cos, lt_div_iff₀ hc_pos]
      exact hmc
    refine ⟨hD, heq, div_pos hμ0 ht_pos, hlt, fun hg => ?_⟩
    rw [heq]
    intro hbad
    have h1 : -(μ / Real.tan μ) * gN + gN = 0 := by linarith
    have h2 : (1 - μ / Real.tan μ) * gN = 0 := by linarith
    rcases mul_eq_zero.mp h2 with hz | hz
    · linarith
    · exact hg hz
  · intro μ N x gN hμ0 hμπ hNx hlt1 hND
    have hsμ : 0 < Real.sin μ := (sin_th_pos_and_lt_one hμ0 hμπ).1
    have hprod_pos : 0 < Real.sin μ * N x := mul_pos hsμ hNx
    have hθ0 : 0 < Real.arcsin (Real.sin μ * N x) := Real.arcsin_pos.mpr hprod_pos
    have hθpi : Real.arcsin (Real.sin μ * N x) < Real.pi / 2 :=
      Real.arcsin_lt_pi_div_two.mpr hlt1
    have hsin_eq : Real.sin (Real.arcsin (Real.sin μ * N x)) = Real.sin μ * N x :=
      Real.sin_arcsin (by linarith) hlt1.le
    have hcos_eq : Real.cos (Real.arcsin (Real.sin μ * N x)) =
        Real.sqrt (1 - (Real.sin μ * N x) ^ 2) := Real.cos_arcsin _
    have hinner : HasDerivAt (fun u => Real.sin μ * N u) (Real.sin μ * gN) x :=
      hND.const_mul (Real.sin μ)
    have harc : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (Real.sin μ * N x) ^ 2))
        (Real.sin μ * N x) :=
      Real.hasDerivAt_arcsin (by linarith) hlt1.ne
    have hcomp : HasDerivAt (fun u => Real.arcsin (Real.sin μ * N u))
        (Real.sin μ * gN / Real.sqrt (1 - (Real.sin μ * N x) ^ 2)) x :=
      (hasDerivAt_comp_val harc hinner rfl).congr_deriv (by ring)
    have hrad_pos : 0 < 1 - (Real.sin μ * N x) ^ 2 := by nlinarith
    have hrt_pos : 0 < Real.sqrt (1 - (Real.sin μ * N x) ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hacc : -(Real.cos (Real.arcsin (Real.sin μ * N x)) /
          Real.sin (Real.arcsin (Real.sin μ * N x))) *
          (Real.sin μ * gN / Real.sqrt (1 - (Real.sin μ * N x) ^ 2)) = -gN / N x := by
      rw [hcos_eq, hsin_eq]
      calc -(Real.sqrt (1 - (Real.sin μ * N x) ^ 2) / (Real.sin μ * N x)) *
            (Real.sin μ * gN / Real.sqrt (1 - (Real.sin μ * N x) ^ 2))
          = -(Real.sqrt (1 - (Real.sin μ * N x) ^ 2) / Real.sqrt (1 - (Real.sin μ * N x) ^ 2)) *
              ((Real.sin μ / Real.sin μ) * (gN / N x)) := by ring
        _ = -1 * (1 * (gN / N x)) := by rw [div_self hrt_pos.ne', div_self hsμ.ne']
        _ = -gN / N x := by ring
    exact ⟨hθ0, hθpi, hsin_eq, hcomp, hacc⟩
  · refine ⟨?_, ?_⟩
    · intro r4 m Phi x0 gPhi i hm hPhi0 hPhiD
      exact (FCCDiracWalk3D.fccEnergyW4_grav_weq_exact r4 m Phi x0 gPhi hm hPhi0 hPhiD i).2.2
    · intro r4 m N x0 gN i hm hN1 hND
      obtain ⟨_, hdm, _, hdk2⟩ := cayley_W4_derivatives r4 m hm i
      have hdm_N : HasDerivAt (fun x => E_cayley_W4 r4 (m * N x) 0)
          (m * gN / (1 + m ^ 2 / 4)) x0 := by
        have hcomp := hasDerivAt_comp_val hdm (hND.const_mul m) (by rw [hN1, mul_one])
        refine hcomp.congr_deriv ?_
        ring
      have hm_pos2 : 0 < m ^ 2 := sq_pos_of_pos hm
      have hden_gt : 1 < 1 + m ^ 2 / 4 := by linarith
      have hsq_gt : 1 < (1 + m ^ 2 / 4) ^ 2 := by nlinarith
      have hdroop_pos : 0 < 1 / (1 + m ^ 2 / 4) ^ 2 := by positivity
      have hdroop_lt : 1 / (1 + m ^ 2 / 4) ^ 2 < 1 := by
        rw [div_lt_one (by positivity)]; exact hsq_gt
      have hdroop_acc : -(deriv (fun s => deriv (fun t => E_cayley_W4 r4 (m * N x0)
            (Function.update 0 i t)) s) 0) *
          deriv (fun x => E_cayley_W4 r4 (m * N x) 0) x0 = -(1 / (1 + m ^ 2 / 4) ^ 2) * gN := by
        rw [hN1, mul_one, hdk2.deriv, hdm_N.deriv]
        have hd_pos : 0 < 1 + m ^ 2 / 4 := by positivity
        field_simp [hm.ne', hd_pos.ne']
      refine ⟨hdm, hdk2, hdm_N, hdroop_acc, hdroop_pos, hdroop_lt, fun hg => ?_, ?_⟩
      · intro hbad
        have h1 : (1 - 1 / (1 + m ^ 2 / 4) ^ 2) * gN = 0 := by linarith
        rcases mul_eq_zero.mp h1 with hz | hz
        · linarith
        · exact hg hz
      · intro m_eff hm_eff0 hm_effD
        have hcomp := hasDerivAt_comp_val hdm hm_effD hm_eff0
        rw [hm_eff0, hdk2.deriv, hcomp.deriv]
        have hd_pos : 0 < 1 + m ^ 2 / 4 := by positivity
        field_simp [hm.ne', hd_pos.ne']


/-! ## §2 Weight Against Inertia for Every Turn Rule (`CRY-103`): Forced Rest Slope & Speed No-Go -/

private lemma E_walk_phi_deriv_x {th phi : ℝ → ℝ} {x th' phi' k : ℝ}
    (hth0 : 0 < th x) (hthpi : th x < Real.pi / 2)
    (hthD : HasDerivAt th th' x) (hphiD : HasDerivAt phi phi' x) :
    HasDerivAt (fun u => E_walk_phi (th u) (phi u) k)
      (phi' + Real.sin (th x) * Real.cos k /
        Real.sqrt (1 - (Real.cos (th x) * Real.cos k) ^ 2) * th') x := by
  have habs := abs_lt.mp (abs_cos_mul_cos_lt_one hth0 hthpi k)
  have harc : HasDerivAt Real.arccos
      (-(1 / Real.sqrt (1 - (Real.cos (th x) * Real.cos k) ^ 2)))
      (Real.cos (th x) * Real.cos k) :=
    Real.hasDerivAt_arccos (by linarith) (by linarith)
  have hcos_th : HasDerivAt (fun u => Real.cos (th u)) (-Real.sin (th x) * th') x := by
    have h := hasDerivAt_comp_val (hasDerivAt_id' (th x)).cos hthD rfl
    refine h.congr_deriv ?_
    ring
  have hinner : HasDerivAt (fun u => Real.cos (th u) * Real.cos k)
      (-Real.sin (th x) * Real.cos k * th') x :=
    (hcos_th.mul_const (Real.cos k)).congr_deriv (by ring)
  have hwalk := hasDerivAt_comp_val harc hinner rfl
  refine (hphiD.fun_add hwalk).congr_deriv ?_
  ring

private lemma E_walk_phi_deriv_xk {th phi : ℝ → ℝ} {x th' k : ℝ}
    (hth0 : 0 < th x) (hthpi : th x < Real.pi / 2) (hthD : HasDerivAt th th' x) :
    HasDerivAt (fun u => deriv (fun q => E_walk_phi (th u) (phi u) q) k)
      (-(Real.sin (th x) * Real.sin k * th') /
        (Real.sqrt (1 - (Real.cos (th x) * Real.cos k) ^ 2)) ^ 3) x := by
  have hev : (fun u => deriv (fun q => E_walk_phi (th u) (phi u) q) k) =ᶠ[𝓝 x]
      fun u => Real.cos (th u) * Real.sin k /
        Real.sqrt (1 - (Real.cos (th u) * Real.cos k) ^ 2) := by
    have hnhds : ∀ᶠ u in 𝓝 x, th u ∈ Set.Ioo 0 (Real.pi / 2) :=
      hthD.continuousAt.eventually (Ioo_mem_nhds hth0 hthpi)
    refine hnhds.mono fun u hu => ?_
    have hq : HasDerivAt (fun q => E_walk_phi (th u) (phi u) q)
        (Real.cos (th u) * Real.sin k / Real.sqrt (1 - (Real.cos (th u) * Real.cos k) ^ 2)) k :=
      ((hasDerivAt_const k (phi u)).fun_add (E_walk_hasDerivAt_k hu.1 hu.2 k)).congr_deriv (by ring)
    exact hq.deriv
  let S : ℝ → ℝ := fun u => Real.sqrt (1 - (Real.cos (th u) * Real.cos k) ^ 2)
  have hrad_pos : 0 < 1 - (Real.cos (th x) * Real.cos k) ^ 2 :=
    one_sub_cos_sq_mul_cos_sq_pos hth0 hthpi k
  have hS_pos : 0 < S x := Real.sqrt_pos.mpr hrad_pos
  have hS_sq : S x ^ 2 = 1 - (Real.cos (th x) * Real.cos k) ^ 2 := Real.sq_sqrt hrad_pos.le
  have hcos_th : HasDerivAt (fun u => Real.cos (th u)) (-Real.sin (th x) * th') x := by
    have h := hasDerivAt_comp_val (hasDerivAt_id' (th x)).cos hthD rfl
    refine h.congr_deriv ?_
    ring
  have hnum : HasDerivAt (fun u => Real.cos (th u) * Real.sin k)
      (-Real.sin (th x) * Real.sin k * th') x :=
    (hcos_th.mul_const (Real.sin k)).congr_deriv (by ring)
  have hrad : HasDerivAt (fun u => 1 - (Real.cos (th u) * Real.cos k) ^ 2)
      (2 * Real.cos (th x) * Real.sin (th x) * Real.cos k ^ 2 * th') x := by
    have hpow := (hcos_th.mul_const (Real.cos k)).fun_pow 2
    refine ((hasDerivAt_const x (1 : ℝ)).fun_sub hpow).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hden : HasDerivAt S
      (Real.cos (th x) * Real.sin (th x) * Real.cos k ^ 2 * th' / S x) x := by
    refine (hrad.sqrt hrad_pos.ne').congr_deriv ?_
    change (2 * Real.cos (th x) * Real.sin (th x) * Real.cos k ^ 2 * th') / (2 * S x) = _
    field_simp [hS_pos.ne']
  have hq := (hnum.fun_div hden hS_pos.ne').congr_of_eventuallyEq hev
  refine hq.congr_deriv ?_
  change ((-Real.sin (th x) * Real.sin k * th') * S x -
      Real.cos (th x) * Real.sin k *
        (Real.cos (th x) * Real.sin (th x) * Real.cos k ^ 2 * th' / S x)) / S x ^ 2 =
    -(Real.sin (th x) * Real.sin k * th') / S x ^ 3
  field_simp [hS_pos.ne']
  rw [hS_sq]
  ring

/-- Exact semiclassical Hamilton-Jacobi acceleration for `E_walk_phi (th x) (phi x) k`:
`a(x, k) = (∂²E / ∂x ∂k) * (∂E / ∂k) - (∂²E / ∂k²) * (∂E / ∂x)` simplifies identically to
`-(sin θ cos θ / S^2) * θ' - (cos θ sin^2 θ cos k / S^3) * φ'`. -/
theorem E_walk_phi_exact_accel
    (th phi : ℝ → ℝ) (x th' phi' k : ℝ)
    (hth0 : 0 < th x) (hthpi : th x < Real.pi / 2)
    (hthD : HasDerivAt th th' x) (hphiD : HasDerivAt phi phi' x) :
    let S := Real.sqrt (1 - (Real.cos (th x) * Real.cos k) ^ 2);
    -(Real.sin (th x) * Real.cos (th x) / S ^ 2) * th' -
      (Real.cos (th x) * Real.sin (th x) ^ 2 * Real.cos k / S ^ 3) * phi' =
      (deriv (fun u => deriv (fun q => E_walk_phi (th u) (phi u) q) k) x) *
        (deriv (fun q => E_walk_phi (th x) (phi x) q) k) -
      (deriv (fun q => deriv (fun q' => E_walk_phi (th x) (phi x) q') q) k) *
        (deriv (fun u => E_walk_phi (th u) (phi u) k) x) := by
  intro S
  have hd_k : deriv (fun q => E_walk_phi (th x) (phi x) q) k =
      Real.cos (th x) * Real.sin k / S := by
    have h := (hasDerivAt_const k (phi x)).fun_add (E_walk_hasDerivAt_k hth0 hthpi k)
    simpa [E_walk_phi, zero_add] using h.deriv
  have hd_kk : deriv (fun q => deriv (fun q' => E_walk_phi (th x) (phi x) q') q) k =
      Real.cos (th x) * Real.cos k * Real.sin (th x) ^ 2 / S ^ 3 := by
    have hfun : (fun q => deriv (fun q' => E_walk_phi (th x) (phi x) q') q) =
        fun q => Real.cos (th x) * Real.sin q / Real.sqrt (1 - (Real.cos (th x) * Real.cos q) ^ 2) := by
      funext q
      have h := (hasDerivAt_const q (phi x)).fun_add (E_walk_hasDerivAt_k hth0 hthpi q)
      simpa [E_walk_phi, zero_add] using h.deriv
    rw [hfun]
    exact (E_walk_deriv_k_hasDerivAt hth0 hthpi k).deriv
  have hd_x : deriv (fun u => E_walk_phi (th u) (phi u) k) x =
      phi' + Real.sin (th x) * Real.cos k / S * th' :=
    (E_walk_phi_deriv_x hth0 hthpi hthD hphiD).deriv
  have hd_xk : deriv (fun u => deriv (fun q => E_walk_phi (th u) (phi u) q) k) x =
      -(Real.sin (th x) * Real.sin k * th') / S ^ 3 :=
    (E_walk_phi_deriv_xk hth0 hthpi hthD).deriv
  rw [hd_xk, hd_k, hd_kk, hd_x]
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (one_sub_cos_sq_mul_cos_sq_pos hth0 hthpi k)
  have hS_sq : S ^ 2 = 1 - (Real.cos (th x) * Real.cos k) ^ 2 :=
    Real.sq_sqrt (one_sub_cos_sq_mul_cos_sq_pos hth0 hthpi k).le
  have htrig : Real.sin k ^ 2 + Real.sin (th x) ^ 2 * Real.cos k ^ 2 =
      1 - (Real.cos (th x) * Real.cos k) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq k
    have h2 := Real.sin_sq_add_cos_sq (th x)
    nlinarith
  have hterm1 : -(Real.sin (th x) * Real.cos (th x) / S ^ 2) * th' =
      -(Real.sin (th x) * Real.sin k * th') / S ^ 3 * (Real.cos (th x) * Real.sin k / S) -
        Real.cos (th x) * Real.cos k * Real.sin (th x) ^ 2 / S ^ 3 *
          (Real.sin (th x) * Real.cos k / S * th') := by
    have hs4 : (S ^ 2) * (S ^ 2) = S ^ 4 := by ring
    calc -(Real.sin (th x) * Real.cos (th x) / S ^ 2) * th'
        = -((Real.sin (th x) * Real.cos (th x) * th') * (S ^ 2) / (S ^ 2 * S ^ 2)) := by
            rw [← mul_div_mul_right _ _ (pow_ne_zero 2 hS_pos.ne')]; ring
      _ = -((Real.sin (th x) * Real.cos (th x) * th') *
            (Real.sin k ^ 2 + Real.sin (th x) ^ 2 * Real.cos k ^ 2) / S ^ 4) := by
            rw [hs4, hS_sq, ← htrig]
      _ = -(Real.sin (th x) * Real.sin k * th') / S ^ 3 * (Real.cos (th x) * Real.sin k / S) -
            Real.cos (th x) * Real.cos k * Real.sin (th x) ^ 2 / S ^ 3 *
              (Real.sin (th x) * Real.cos k / S * th') := by ring
  rw [hterm1]
  ring

/-- `CRY-103` Part 1 (Forced slope at rest):
For any local turn rule `θ(μ, N)` and scalar phase `φ(μ, N)` with `θ(μ, 1) = μ`,
rest WEP `a(x0, 0) = -g` at `N x0 = 1` (`g ≠ 0`) holds iff `α μ + β μ = tan μ`.
Moreover, for pure turn rules (`φ ≡ 0`) obeying rest WEP on an open interval around `x0`,
`sin (θ x) = sin μ * N x` uniquely. -/
theorem turn_rule_slope_forced_at_rest :
    (∀ (θ φ : ℝ → ℝ → ℝ) (N : ℝ → ℝ) (μ x0 g α β : ℝ),
      0 < μ → μ < Real.pi / 2 → N x0 = 1 → g ≠ 0 →
      θ μ 1 = μ →
      HasDerivAt (θ μ) α 1 → HasDerivAt (φ μ) β 1 → HasDerivAt N g x0 →
      (((deriv (fun u => deriv (fun q => E_walk_phi (θ μ (N u)) (φ μ (N u)) q) 0) x0) *
          (deriv (fun q => E_walk_phi (θ μ (N x0)) (φ μ (N x0)) q) 0) -
        (deriv (fun q => deriv (fun q' => E_walk_phi (θ μ (N x0)) (φ μ (N x0)) q') q) 0) *
          (deriv (fun u => E_walk_phi (θ μ (N u)) (φ μ (N u)) 0) x0) = -g) ↔
      α + β = Real.tan μ)) ∧
    (∀ (th N th' N' : ℝ → ℝ) (a b x0 μ : ℝ),
      0 < μ → μ < Real.pi / 2 → x0 ∈ Set.Ioo a b →
      th x0 = μ → N x0 = 1 →
      (∀ x ∈ Set.Ioo a b, 0 < th x ∧ th x < Real.pi / 2 ∧ 0 < N x) →
      (∀ x ∈ Set.Ioo a b, HasDerivAt th (th' x) x ∧ HasDerivAt N (N' x) x) →
      (∀ x ∈ Set.Ioo a b, -(Real.cos (th x) / Real.sin (th x)) * th' x = -N' x / N x) →
      ∀ x ∈ Set.Ioo a b, Real.sin (th x) = Real.sin μ * N x) := by
  constructor
  · intro θ φ N μ x0 g α β hμ0 hμπ hN1 hg hθ1 hα hβ hND
    have hθD : HasDerivAt (fun u => θ μ (N u)) (α * g) x0 :=
      hasDerivAt_comp_val hα hND hN1
    have hφD : HasDerivAt (fun u => φ μ (N u)) (β * g) x0 :=
      hasDerivAt_comp_val hβ hND hN1
    have hθx0 : θ μ (N x0) = μ := by rw [hN1, hθ1]
    have hacc := E_walk_phi_exact_accel (fun u => θ μ (N u)) (fun u => φ μ (N u))
      x0 (α * g) (β * g) 0 (by rw [hθx0]; exact hμ0) (by rw [hθx0]; exact hμπ) hθD hφD
    have hs_pos : 0 < Real.sin μ := (sin_th_pos_and_lt_one hμ0 hμπ).1
    have hc_pos : 0 < Real.cos μ := (cos_th_pos_and_lt_one hμ0 hμπ).1
    have hS : Real.sqrt (1 - (Real.cos μ * Real.cos 0) ^ 2) = Real.sin μ := by
      rw [Real.cos_zero, mul_one]
      have hsq : 1 - Real.cos μ ^ 2 = Real.sin μ ^ 2 := by linarith [Real.sin_sq_add_cos_sq μ]
      rw [hsq, Real.sqrt_sq hs_pos.le]
    rw [← hacc, hθx0, hS, Real.cos_zero]
    have hsimp : -(Real.sin μ * Real.cos μ / Real.sin μ ^ 2) * (α * g) -
        (Real.cos μ * Real.sin μ ^ 2 * 1 / Real.sin μ ^ 3) * (β * g) =
        -(Real.cos μ / Real.sin μ) * (α + β) * g := by
      field_simp [hs_pos.ne']
      ring
    rw [hsimp]
    constructor
    · intro heq
      have h1 : (-(Real.cos μ / Real.sin μ) * (α + β) + 1) * g = 0 := by linarith
      have h2 : -(Real.cos μ / Real.sin μ) * (α + β) + 1 = 0 :=
        (mul_eq_zero.mp h1).resolve_right hg
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hs_pos.ne', hc_pos.ne']
      field_simp [hs_pos.ne'] at h2
      linear_combination -h2
    · intro hsum
      rw [hsum, Real.tan_eq_sin_div_cos]
      field_simp [hs_pos.ne', hc_pos.ne']
  · intro th N th' N' a b x0 μ hμ0 hμπ hx0 hthx0 hNx0 hbd hD hwep x hx
    let q : ℝ → ℝ := fun u => Real.sin (th u) / N u
    have hq_der : ∀ u ∈ Set.Ioo a b, HasDerivAt q 0 u := by
      intro u hu
      obtain ⟨hu0, hupi, hNu⟩ := hbd u hu
      obtain ⟨hthu, hNuD⟩ := hD u hu
      have hsin_pos : 0 < Real.sin (th u) := (sin_th_pos_and_lt_one hu0 hupi).1
      have hsin_der : HasDerivAt (fun s => Real.sin (th s)) (Real.cos (th u) * th' u) u := by
        exact (hasDerivAt_comp_val (hasDerivAt_id' (th u)).sin hthu rfl).congr_deriv (by ring)
      have hdiv := hsin_der.fun_div hNuD hNu.ne'
      have hrel := hwep u hu
      have hnum0 : Real.cos (th u) * th' u * N u - Real.sin (th u) * N' u = 0 := by
        have hmul := congrArg (fun z => z * (Real.sin (th u) * N u)) hrel
        have hL : -(Real.cos (th u) / Real.sin (th u)) * th' u * (Real.sin (th u) * N u) =
            -(Real.cos (th u) * th' u * N u) := by
          field_simp [hsin_pos.ne']
        have hR : -N' u / N u * (Real.sin (th u) * N u) = -(Real.sin (th u) * N' u) := by
          field_simp [hNu.ne']
        linarith
      refine hdiv.congr_deriv ?_
      rw [hnum0, zero_div]
    have hconst := isConst_of_hasDerivAt_zero_Ioo hq_der hx hx0
    have hNx : 0 < N x := (hbd x hx).2.2
    have hq0 : q x0 = Real.sin μ := by simp [q, hthx0, hNx0]
    change q x = q x0 at hconst
    rw [hq0] at hconst
    exact (div_eq_iff hNx.ne').mp hconst

/-- Normalized dimensionless turn-rule acceleration function `-a(μ, k) / (-N')` with `y = cos k`
at `N = 1`, where `α(μ) = ∂_N θ(μ, 1)` and `β(μ) = ∂_N φ(μ, 1)`. -/
noncomputable def accelNorm (μ y α β : ℝ) : ℝ :=
  -(Real.sin μ * Real.cos μ / (1 - (Real.cos μ * y) ^ 2)) * α -
    (Real.cos μ * Real.sin μ ^ 2 * y / (Real.sqrt (1 - (Real.cos μ * y) ^ 2)) ^ 3) * β

/-- **`CRY-103` Part 2 (Exact Algebraic Turn-Rule No-Go at Speed `k ≠ 0`):**
If `accelNorm μ (Real.cos k) (α μ) (β μ) = C k` is independent of rest mass `μ ∈ (0, π / 2)`
for all `k ∈ (-π, π)`, then `α μ = 0`, `β μ = 0`, and `C k = 0` identically (zero gravity). -/
theorem turn_rule_speed_mass_nogo_CRY103
    (α β C : ℝ → ℝ)
    (hInd : ∀ μ ∈ Set.Ioo 0 (Real.pi / 2), ∀ k ∈ Set.Ioo (-Real.pi) Real.pi,
      accelNorm μ (Real.cos k) (α μ) (β μ) = C k) :
    (∀ μ ∈ Set.Ioo 0 (Real.pi / 2), α μ = 0 ∧ β μ = 0) ∧
    (∀ k ∈ Set.Ioo (-Real.pi) Real.pi, C k = 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_pi2 : Real.pi / 2 ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hk_pi3 : Real.pi / 3 ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hk_2pi3 : 2 * Real.pi / 3 ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hk_pi4 : Real.pi / 4 ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hμ_pi6 : Real.pi / 6 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hμ_pi3 : Real.pi / 3 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hC0_rel : ∀ μ ∈ Set.Ioo 0 (Real.pi / 2),
      -(Real.sin μ * Real.cos μ) * α μ = C (Real.pi / 2) := by
    intro μ hμ
    have h := hInd μ hμ (Real.pi / 2) hk_pi2
    simpa [accelNorm, Real.cos_pi_div_two] using h
  have hEven : ∀ μ ∈ Set.Ioo 0 (Real.pi / 2),
      2 * C (Real.pi / 2) / (1 - Real.cos μ ^ 2 / 4) = C (Real.pi / 3) + C (2 * Real.pi / 3) := by
    intro μ hμ
    have h1 := hInd μ hμ (Real.pi / 3) hk_pi3
    have h2 := hInd μ hμ (2 * Real.pi / 3) hk_2pi3
    rw [Real.cos_pi_div_three] at h1
    rw [hcos_2pi3] at h2
    have hadd : accelNorm μ (1 / 2) (α μ) (β μ) + accelNorm μ (-1 / 2) (α μ) (β μ) =
        C (Real.pi / 3) + C (2 * Real.pi / 3) := by linarith
    unfold accelNorm at hadd
    have hsq1 : (Real.cos μ * (1 / 2 : ℝ)) ^ 2 = Real.cos μ ^ 2 / 4 := by ring
    have hsq2 : (Real.cos μ * (-1 / 2 : ℝ)) ^ 2 = Real.cos μ ^ 2 / 4 := by ring
    rw [hsq1, hsq2] at hadd
    have hcancel : 2 * (-(Real.sin μ * Real.cos μ) * α μ) / (1 - Real.cos μ ^ 2 / 4) =
        C (Real.pi / 3) + C (2 * Real.pi / 3) := by
      have hnum : -(Real.sin μ * Real.cos μ / (1 - Real.cos μ ^ 2 / 4)) * α μ -
          Real.cos μ * Real.sin μ ^ 2 * (1 / 2) /
            Real.sqrt (1 - Real.cos μ ^ 2 / 4) ^ 3 * β μ +
          (-(Real.sin μ * Real.cos μ / (1 - Real.cos μ ^ 2 / 4)) * α μ -
          Real.cos μ * Real.sin μ ^ 2 * (-1 / 2) /
            Real.sqrt (1 - Real.cos μ ^ 2 / 4) ^ 3 * β μ) =
          2 * (-(Real.sin μ * Real.cos μ) * α μ) / (1 - Real.cos μ ^ 2 / 4) := by
        ring
      linarith
    rw [← hC0_rel μ hμ]
    exact hcancel
  have hC0_eq : C (Real.pi / 2) = 0 := by
    have h1 := hEven (Real.pi / 6) hμ_pi6
    have h2 := hEven (Real.pi / 3) hμ_pi3
    have hcs1 : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
      rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hcs2 : Real.cos (Real.pi / 3) ^ 2 = 1 / 4 := by
      rw [Real.cos_pi_div_three]; norm_num
    rw [hcs1] at h1
    rw [hcs2] at h2
    have hdiff : 2 * C (Real.pi / 2) / (1 - (3 / 4 : ℝ) / 4) -
        2 * C (Real.pi / 2) / (1 - (1 / 4 : ℝ) / 4) = 0 := by linarith
    have hid : 2 * C (Real.pi / 2) / (1 - (3 / 4 : ℝ) / 4) -
        2 * C (Real.pi / 2) / (1 - (1 / 4 : ℝ) / 4) = (64 / 195 : ℝ) * C (Real.pi / 2) := by ring
    rw [hid] at hdiff
    linarith
  have hα_zero : ∀ μ ∈ Set.Ioo 0 (Real.pi / 2), α μ = 0 := by
    intro μ hμ
    have h := hC0_rel μ hμ
    rw [hC0_eq] at h
    have hs : 0 < Real.sin μ := (sin_th_pos_and_lt_one hμ.1 hμ.2).1
    have hc : 0 < Real.cos μ := (cos_th_pos_and_lt_one hμ.1 hμ.2).1
    rcases mul_eq_zero.mp h with hsc | hα
    · exfalso; linarith [mul_pos hs hc]
    · exact hα
  let A : ℝ → ℝ := fun μ => -(Real.cos μ * Real.sin μ ^ 2 * β μ)
  have hA_eq : ∀ μ ∈ Set.Ioo 0 (Real.pi / 2), ∀ k ∈ Set.Ioo (-Real.pi) Real.pi,
      A μ * Real.cos k / (Real.sqrt (1 - (Real.cos μ * Real.cos k) ^ 2)) ^ 3 = C k := by
    intro μ hμ k hk
    have h := hInd μ hμ k hk
    rw [← h, hα_zero μ hμ]
    simp only [accelNorm, A]
    ring
  have hC_pi3_sq : ∀ μ ∈ Set.Ioo 0 (Real.pi / 2),
      A μ ^ 2 * (1 / 4 : ℝ) / (1 - Real.cos μ ^ 2 / 4) ^ 3 = C (Real.pi / 3) ^ 2 := by
    intro μ hμ
    have h := hA_eq μ hμ (Real.pi / 3) hk_pi3
    rw [Real.cos_pi_div_three] at h
    have hsq : 1 - (Real.cos μ * (1 / 2 : ℝ)) ^ 2 = 1 - Real.cos μ ^ 2 / 4 := by ring
    have hpos : 0 ≤ 1 - Real.cos μ ^ 2 / 4 := by
      have hle : Real.cos μ ^ 2 ≤ 1 := Real.cos_sq_le_one μ
      linarith
    have hrt : (Real.sqrt (1 - Real.cos μ ^ 2 / 4) ^ 3) ^ 2 = (1 - Real.cos μ ^ 2 / 4) ^ 3 := by
      rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hpos]
    rw [hsq] at h
    have h2 := congrArg (· ^ 2) h
    rw [div_pow, mul_pow, hrt] at h2
    nlinarith
  have hC_pi4_sq : ∀ μ ∈ Set.Ioo 0 (Real.pi / 2),
      A μ ^ 2 * (1 / 2 : ℝ) / (1 - Real.cos μ ^ 2 / 2) ^ 3 = C (Real.pi / 4) ^ 2 := by
    intro μ hμ
    have h := hA_eq μ hμ (Real.pi / 4) hk_pi4
    rw [Real.cos_pi_div_four] at h
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq : 1 - (Real.cos μ * (Real.sqrt 2 / 2)) ^ 2 = 1 - Real.cos μ ^ 2 / 2 := by
      rw [mul_pow, hsq2]; ring
    have hpos : 0 ≤ 1 - Real.cos μ ^ 2 / 2 := by
      have hle : Real.cos μ ^ 2 ≤ 1 := Real.cos_sq_le_one μ
      linarith
    have hrt : (Real.sqrt (1 - Real.cos μ ^ 2 / 2) ^ 3) ^ 2 = (1 - Real.cos μ ^ 2 / 2) ^ 3 := by
      rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hpos]
    rw [hsq] at h
    have h2 := congrArg (· ^ 2) h
    rw [div_pow, mul_pow, hsq2, hrt] at h2
    exact h2
  have hA1_zero : A (Real.pi / 6) = 0 := by
    have hp1 := hC_pi3_sq (Real.pi / 6) hμ_pi6
    have hp2 := hC_pi3_sq (Real.pi / 3) hμ_pi3
    have hq1 := hC_pi4_sq (Real.pi / 6) hμ_pi6
    have hq2 := hC_pi4_sq (Real.pi / 3) hμ_pi3
    have hcs1 : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
      rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hcs2 : Real.cos (Real.pi / 3) ^ 2 = 1 / 4 := by
      rw [Real.cos_pi_div_three]; norm_num
    rw [hcs1] at hp1 hq1
    rw [hcs2] at hp2 hq2
    have hp : A (Real.pi / 6) ^ 2 * (1 / 4 : ℝ) / (1 - (3 / 4 : ℝ) / 4) ^ 3 -
        A (Real.pi / 3) ^ 2 * (1 / 4 : ℝ) / (1 - (1 / 4 : ℝ) / 4) ^ 3 = 0 := by linarith
    have hq : A (Real.pi / 6) ^ 2 * (1 / 2 : ℝ) / (1 - (3 / 4 : ℝ) / 2) ^ 3 -
        A (Real.pi / 3) ^ 2 * (1 / 2 : ℝ) / (1 - (1 / 4 : ℝ) / 2) ^ 3 = 0 := by linarith
    have hp_id : A (Real.pi / 6) ^ 2 * (1 / 4 : ℝ) / (1 - (3 / 4 : ℝ) / 4) ^ 3 -
        A (Real.pi / 3) ^ 2 * (1 / 4 : ℝ) / (1 - (1 / 4 : ℝ) / 4) ^ 3 =
        (1024 / 2197 : ℝ) * A (Real.pi / 6) ^ 2 - (1024 / 3375 : ℝ) * A (Real.pi / 3) ^ 2 := by ring
    have hq_id : A (Real.pi / 6) ^ 2 * (1 / 2 : ℝ) / (1 - (3 / 4 : ℝ) / 2) ^ 3 -
        A (Real.pi / 3) ^ 2 * (1 / 2 : ℝ) / (1 - (1 / 4 : ℝ) / 2) ^ 3 =
        (256 / 125 : ℝ) * A (Real.pi / 6) ^ 2 - (256 / 343 : ℝ) * A (Real.pi / 3) ^ 2 := by ring
    rw [hp_id] at hp
    rw [hq_id] at hq
    have hA1_sq : A (Real.pi / 6) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hA1_sq
  have hC_pi3_zero : C (Real.pi / 3) = 0 := by
    have h := hA_eq (Real.pi / 6) hμ_pi6 (Real.pi / 3) hk_pi3
    rw [hA1_zero, zero_mul, zero_div] at h
    exact h.symm
  have hβ_zero : ∀ μ ∈ Set.Ioo 0 (Real.pi / 2), β μ = 0 := by
    intro μ hμ
    have h := hA_eq μ hμ (Real.pi / 3) hk_pi3
    rw [hC_pi3_zero, Real.cos_pi_div_three] at h
    have hrad_pos : 0 < 1 - (Real.cos μ * (1 / 2 : ℝ)) ^ 2 := by
      have hle : Real.cos μ ^ 2 ≤ 1 := Real.cos_sq_le_one μ
      nlinarith
    have hrt_pos : 0 < Real.sqrt (1 - (Real.cos μ * (1 / 2 : ℝ)) ^ 2) ^ 3 := by positivity
    have hA_z : A μ = 0 := by
      have hm := congrArg (· * Real.sqrt (1 - (Real.cos μ * (1 / 2 : ℝ)) ^ 2) ^ 3) h
      rw [div_mul_cancel₀ _ hrt_pos.ne', zero_mul] at hm
      linarith
    have hs : 0 < Real.sin μ := (sin_th_pos_and_lt_one hμ.1 hμ.2).1
    have hc : 0 < Real.cos μ := (cos_th_pos_and_lt_one hμ.1 hμ.2).1
    have hprod : Real.cos μ * Real.sin μ ^ 2 * β μ = 0 := by
      dsimp only [A] at hA_z; linarith
    rcases mul_eq_zero.mp hprod with hsc | hβ
    · exfalso
      have hpos_sc : 0 < Real.cos μ * Real.sin μ ^ 2 := by positivity
      linarith
    · exact hβ
  refine ⟨fun μ hμ => ⟨hα_zero μ hμ, hβ_zero μ hμ⟩, fun k hk => ?_⟩
  have h := hInd (Real.pi / 3) hμ_pi3 k hk
  rw [hα_zero _ hμ_pi3, hβ_zero _ hμ_pi3] at h
  simp only [accelNorm, mul_zero, sub_zero] at h
  exact h.symm

/-- Fixed-`v_g` nuance for pure forced-slope turn rule (`φ = 0`, `sin θ(x) = sin μ * N(x)`):
at fixed group velocity `v_g`, `μ` cancels algebraically inside `a = -(N' / N)(1 - v_g^2)`,
yet universality at speed still fails because `|v_g| < cos μ < 1` depends on `μ` and the
factor `(1 - v_g^2)` lacks the relativistic `2 v_g^2` spatial-curvature piece. -/
theorem pure_forced_walk_fixed_vg
    (μ : ℝ) (N : ℝ → ℝ) (x gN k : ℝ)
    (hμ0 : 0 < μ) (hμπ : μ < Real.pi / 2)
    (hNx : 0 < N x) (hlt1 : Real.sin μ * N x < 1) (_hND : HasDerivAt N gN x) :
    let th := fun u => Real.arcsin (Real.sin μ * N u)
    let S := Real.sqrt (1 - (Real.cos (th x) * Real.cos k) ^ 2)
    let vg := Real.cos (th x) * Real.sin k / S
    let th' := Real.sin μ * gN / Real.sqrt (1 - (Real.sin μ * N x) ^ 2)
    1 - vg ^ 2 = Real.sin (th x) ^ 2 / S ^ 2 ∧
    vg ^ 2 ≤ Real.cos (th x) ^ 2 ∧
    -(Real.sin (th x) * Real.cos (th x) / S ^ 2) * th' = -(gN / N x) * (1 - vg ^ 2) := by
  intro th S vg th'
  have hsμ : 0 < Real.sin μ := (sin_th_pos_and_lt_one hμ0 hμπ).1
  have hθ0 : 0 < th x := Real.arcsin_pos.mpr (mul_pos hsμ hNx)
  have hθpi : th x < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hlt1
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (one_sub_cos_sq_mul_cos_sq_pos hθ0 hθpi k)
  have hS_sq : S ^ 2 = 1 - (Real.cos (th x) * Real.cos k) ^ 2 :=
    Real.sq_sqrt (one_sub_cos_sq_mul_cos_sq_pos hθ0 hθpi k).le
  have h1mv : 1 - vg ^ 2 = Real.sin (th x) ^ 2 / S ^ 2 := by
    dsimp only [vg]
    rw [div_pow]
    field_simp [hS_pos.ne']
    rw [hS_sq]
    have h1 := Real.sin_sq_add_cos_sq (th x)
    have h2 := Real.sin_sq_add_cos_sq k
    nlinarith
  have hvg_le : vg ^ 2 ≤ Real.cos (th x) ^ 2 := by
    have hsub : Real.cos (th x) ^ 2 - vg ^ 2 =
        Real.cos (th x) ^ 2 * Real.cos k ^ 2 * Real.sin (th x) ^ 2 / S ^ 2 := by
      dsimp only [vg]
      rw [div_pow]
      field_simp [hS_pos.ne']
      rw [hS_sq]
      have h1 := Real.sin_sq_add_cos_sq (th x)
      have h2 := Real.sin_sq_add_cos_sq k
      nlinarith
    have hnn : 0 ≤ Real.cos (th x) ^ 2 * Real.cos k ^ 2 * Real.sin (th x) ^ 2 / S ^ 2 := by
      positivity
    linarith
  have hprod_nn : 0 ≤ Real.sin μ * N x := (mul_pos hsμ hNx).le
  have hsin_eq : Real.sin (th x) = Real.sin μ * N x := Real.sin_arcsin (by linarith) hlt1.le
  have hcos_eq : Real.cos (th x) = Real.sqrt (1 - (Real.sin μ * N x) ^ 2) := Real.cos_arcsin _
  have hrad_pos : 0 < 1 - (Real.sin μ * N x) ^ 2 := by nlinarith
  have hrt_pos : 0 < Real.sqrt (1 - (Real.sin μ * N x) ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hacc : -(Real.sin (th x) * Real.cos (th x) / S ^ 2) * th' =
      -(gN / N x) * (1 - vg ^ 2) := by
    rw [h1mv, hcos_eq, hsin_eq]
    dsimp only [th']
    calc -((Real.sin μ * N x) * Real.sqrt (1 - (Real.sin μ * N x) ^ 2) / S ^ 2) *
          (Real.sin μ * gN / Real.sqrt (1 - (Real.sin μ * N x) ^ 2))
        = -(Real.sqrt (1 - (Real.sin μ * N x) ^ 2) / Real.sqrt (1 - (Real.sin μ * N x) ^ 2)) *
            ((Real.sin μ * N x * (Real.sin μ * gN)) / S ^ 2) := by ring
      _ = -1 * ((Real.sin μ * N x * (Real.sin μ * gN)) / S ^ 2) := by
          rw [div_self hrt_pos.ne']
      _ = -((N x / N x) * (gN * Real.sin μ ^ 2 * N x / S ^ 2)) := by
          rw [div_self hNx.ne']; ring
      _ = -(gN / N x) * ((Real.sin μ * N x) ^ 2 / S ^ 2) := by ring
  exact ⟨h1mv, hvg_le, hacc⟩

/-- Continuum clock-rescaled Hamiltonian `E_conf(N, m, k) = N * sqrt(m^2 + k^2)`. -/
noncomputable def E_conf (N m k : ℝ) : ℝ :=
  N * Real.sqrt (m ^ 2 + k ^ 2)

/-- Weak-field (conformal) isotropic Schwarzschild Hamiltonian (`g_00 = N^2`, `g_ij = -N^{-2} delta_ij`):
`E_iso(N, m, kx, ky) = N * sqrt(m^2 + N^2 * (kx^2 + ky^2))`. -/
noncomputable def E_iso (N m kx ky : ℝ) : ℝ :=
  N * Real.sqrt (m ^ 2 + N ^ 2 * (kx ^ 2 + ky ^ 2))

/-- Continuum contrast (`CRY-103` Part 3):
1. `E_conf`: longitudinal acceleration equals `-N * N' * (1 - 2 * v_loc^2)` (exact `m`-independence
   at fixed `v_loc`, and `+N * N'` for massless photons `m = 0, k ≠ 0`), transverse equals `-N * N'`.
2. `E_iso`: longitudinal equals `-N^3 * N' * (1 - 3 * v_iso^2)` and transverse equals
   `-N^3 * N' * (1 + v_iso_t^2)`, giving exact `2x` photon light deflection `-2 * N^3 * N'` at `m = 0`. -/
theorem continuum_conf_and_iso_exact_WEP :
    (∀ (N : ℝ → ℝ) (x gN m k : ℝ),
      0 < N x → 0 ≤ m → 0 < m ^ 2 + k ^ 2 → HasDerivAt N gN x →
        let v_loc := k / Real.sqrt (m ^ 2 + k ^ 2)
        (deriv (fun u => deriv (fun q => E_conf (N u) m q) k) x) *
            (deriv (fun q => E_conf (N x) m q) k) -
          (deriv (fun q => deriv (fun q' => E_conf (N x) m q') q) k) *
            (deriv (fun u => E_conf (N u) m k) x) =
          -(N x) * gN * (1 - 2 * v_loc ^ 2)) ∧
    (∀ (N : ℝ → ℝ) (x gN k : ℝ),
      0 < N x → k ≠ 0 → HasDerivAt N gN x →
        (deriv (fun u => deriv (fun q => E_conf (N u) 0 q) k) x) *
            (deriv (fun q => E_conf (N x) 0 q) k) -
          (deriv (fun q => deriv (fun q' => E_conf (N x) 0 q') q) k) *
            (deriv (fun u => E_conf (N u) 0 k) x) = N x * gN) ∧
    (∀ (N : ℝ → ℝ) (x gN m kx : ℝ),
      0 < N x → 0 ≤ m → 0 < m ^ 2 + N x ^ 2 * kx ^ 2 → HasDerivAt N gN x →
        let v_iso := N x * kx / Real.sqrt (m ^ 2 + N x ^ 2 * kx ^ 2)
        (deriv (fun u => deriv (fun q => E_iso (N u) m q 0) kx) x) *
            (deriv (fun q => E_iso (N x) m q 0) kx) -
          (deriv (fun q => deriv (fun q' => E_iso (N x) m q' 0) q) kx) *
            (deriv (fun u => E_iso (N u) m kx 0) x) =
          -(N x ^ 3) * gN * (1 - 3 * v_iso ^ 2)) ∧
    (∀ (N : ℝ → ℝ) (x gN m ky : ℝ),
      0 < N x → 0 ≤ m → 0 < m ^ 2 + N x ^ 2 * ky ^ 2 → HasDerivAt N gN x →
        let v_iso_t := N x * ky / Real.sqrt (m ^ 2 + N x ^ 2 * ky ^ 2);
        -(deriv (fun q => deriv (fun q' => E_iso (N x) m q' ky) q) 0) *
            (deriv (fun u => E_iso (N u) m 0 ky) x) =
          -(N x ^ 3) * gN * (1 + v_iso_t ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N x gN m k hNx hm hpos hND
    have hE0_pos : 0 < Real.sqrt (m ^ 2 + k ^ 2) := Real.sqrt_pos.mpr hpos
    have hE0_sq : Real.sqrt (m ^ 2 + k ^ 2) ^ 2 = m ^ 2 + k ^ 2 := Real.sq_sqrt hpos.le
    have hdk_all : ∀ (u q : ℝ), 0 < m ^ 2 + q ^ 2 →
        HasDerivAt (fun s => E_conf (N u) m s) (N u * q / Real.sqrt (m ^ 2 + q ^ 2)) q := by
      intro u q hq
      have hrad : HasDerivAt (fun s => m ^ 2 + s ^ 2) (2 * q) q := by
        refine ((hasDerivAt_const q (m ^ 2)).fun_add ((hasDerivAt_id' q).fun_pow 2)).congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      have hrt := (hrad.sqrt hq.ne').const_mul (N u)
      refine hrt.congr_deriv ?_
      have hrt_pos : 0 < Real.sqrt (m ^ 2 + q ^ 2) := Real.sqrt_pos.mpr hq
      field_simp [hrt_pos.ne']
    have hd_k : deriv (fun q => E_conf (N x) m q) k = N x * k / Real.sqrt (m ^ 2 + k ^ 2) :=
      (hdk_all x k hpos).deriv
    have hd_x : deriv (fun u => E_conf (N u) m k) x = gN * Real.sqrt (m ^ 2 + k ^ 2) :=
      (hND.mul_const (Real.sqrt (m ^ 2 + k ^ 2))).deriv
    have hd_xk : deriv (fun u => deriv (fun q => E_conf (N u) m q) k) x =
        gN * k / Real.sqrt (m ^ 2 + k ^ 2) := by
      have hfun : (fun u => deriv (fun q => E_conf (N u) m q) k) =
          fun u => N u * (k / Real.sqrt (m ^ 2 + k ^ 2)) := by
        funext u
        rw [(hdk_all u k hpos).deriv]
        ring
      rw [hfun]
      rw [(hND.mul_const (k / Real.sqrt (m ^ 2 + k ^ 2))).deriv]
      ring
    have hd_kk : deriv (fun q => deriv (fun q' => E_conf (N x) m q') q) k =
        N x * m ^ 2 / (Real.sqrt (m ^ 2 + k ^ 2)) ^ 3 := by
      have hU : IsOpen {q : ℝ | 0 < m ^ 2 + q ^ 2} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_id.pow 2))
      have hev : (fun q => deriv (fun q' => E_conf (N x) m q') q) =ᶠ[𝓝 k]
          fun q => N x * q / Real.sqrt (m ^ 2 + q ^ 2) :=
        Filter.eventually_of_mem (hU.mem_nhds hpos) fun q hq => (hdk_all x q hq).deriv
      have hnum : HasDerivAt (fun q => N x * q) (N x) k := by
        simpa using (hasDerivAt_id' k).const_mul (N x)
      have hrad : HasDerivAt (fun q => m ^ 2 + q ^ 2) (2 * k) k := by
        refine ((hasDerivAt_const k (m ^ 2)).fun_add ((hasDerivAt_id' k).fun_pow 2)).congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      have hden : HasDerivAt (fun q => Real.sqrt (m ^ 2 + q ^ 2)) (k / Real.sqrt (m ^ 2 + k ^ 2)) k := by
        refine (hrad.sqrt hpos.ne').congr_deriv ?_
        field_simp [hE0_pos.ne']
      have hq := (hnum.fun_div hden hE0_pos.ne').congr_of_eventuallyEq hev
      refine hq.deriv.trans ?_
      field_simp [hE0_pos.ne']
      rw [hE0_sq]
      ring
    rw [hd_xk, hd_k, hd_kk, hd_x]
    field_simp [hE0_pos.ne']
    rw [hE0_sq]
    ring
  · intro N x gN k hNx hk hND
    have hpos : 0 < (0 : ℝ) ^ 2 + k ^ 2 := by positivity
    have hk_ne : Real.sqrt ((0 : ℝ) ^ 2 + k ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    have hsq : Real.sqrt ((0 : ℝ) ^ 2 + k ^ 2) ^ 2 = k ^ 2 := by
      rw [Real.sq_sqrt hpos.le]; ring
    have hdk_all : ∀ (u q : ℝ), 0 < (0 : ℝ) ^ 2 + q ^ 2 →
        HasDerivAt (fun s => E_conf (N u) 0 s) (N u * q / Real.sqrt ((0 : ℝ) ^ 2 + q ^ 2)) q := by
      intro u q hq
      have hrad : HasDerivAt (fun s => (0 : ℝ) ^ 2 + s ^ 2) (2 * q) q := by
        refine ((hasDerivAt_const q ((0 : ℝ) ^ 2)).fun_add ((hasDerivAt_id' q).fun_pow 2)).congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      have hrt := (hrad.sqrt hq.ne').const_mul (N u)
      refine hrt.congr_deriv ?_
      have hrt_pos : 0 < Real.sqrt ((0 : ℝ) ^ 2 + q ^ 2) := Real.sqrt_pos.mpr hq
      field_simp [hrt_pos.ne']
    have hd_k : deriv (fun q => E_conf (N x) 0 q) k = N x * k / Real.sqrt ((0 : ℝ) ^ 2 + k ^ 2) :=
      (hdk_all x k hpos).deriv
    have hd_x : deriv (fun u => E_conf (N u) 0 k) x = gN * Real.sqrt ((0 : ℝ) ^ 2 + k ^ 2) :=
      (hND.mul_const (Real.sqrt ((0 : ℝ) ^ 2 + k ^ 2))).deriv
    have hd_xk : deriv (fun u => deriv (fun q => E_conf (N u) 0 q) k) x =
        gN * k / Real.sqrt ((0 : ℝ) ^ 2 + k ^ 2) := by
      have hfun : (fun u => deriv (fun q => E_conf (N u) 0 q) k) =
          fun u => N u * (k / Real.sqrt ((0 : ℝ) ^ 2 + k ^ 2)) := by
        funext u; rw [(hdk_all u k hpos).deriv]; ring
      rw [hfun]
      rw [(hND.mul_const (k / Real.sqrt ((0 : ℝ) ^ 2 + k ^ 2))).deriv]
      ring
    have hd_kk : deriv (fun q => deriv (fun q' => E_conf (N x) 0 q') q) k = 0 := by
      have hU : IsOpen {q : ℝ | 0 < (0 : ℝ) ^ 2 + q ^ 2} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_id.pow 2))
      have hev : (fun q => deriv (fun q' => E_conf (N x) 0 q') q) =ᶠ[𝓝 k]
          fun q => N x * q / Real.sqrt ((0 : ℝ) ^ 2 + q ^ 2) :=
        Filter.eventually_of_mem (hU.mem_nhds hpos) fun q hq => (hdk_all x q hq).deriv
      have hnum : HasDerivAt (fun q => N x * q) (N x) k := by
        simpa using (hasDerivAt_id' k).const_mul (N x)
      have hrad : HasDerivAt (fun q => (0 : ℝ) ^ 2 + q ^ 2) (2 * k) k := by
        refine ((hasDerivAt_const k ((0 : ℝ) ^ 2)).fun_add ((hasDerivAt_id' k).fun_pow 2)).congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      have hden : HasDerivAt (fun q => Real.sqrt ((0 : ℝ) ^ 2 + q ^ 2))
          (k / Real.sqrt ((0 : ℝ) ^ 2 + k ^ 2)) k := by
        refine (hrad.sqrt hpos.ne').congr_deriv ?_
        field_simp [hk_ne]
      have hq := (hnum.fun_div hden hk_ne).congr_of_eventuallyEq hev
      refine hq.deriv.trans ?_
      field_simp [hk_ne]
      rw [hsq]
      ring
    rw [hd_xk, hd_k, hd_kk, hd_x, zero_mul, sub_zero]
    field_simp [hk_ne]
    rw [hsq]
  · intro N x gN m kx hNx hm hpos hND
    have hE0_pos : 0 < Real.sqrt (m ^ 2 + N x ^ 2 * kx ^ 2) := Real.sqrt_pos.mpr hpos
    have hE0_sq : Real.sqrt (m ^ 2 + N x ^ 2 * kx ^ 2) ^ 2 = m ^ 2 + N x ^ 2 * kx ^ 2 :=
      Real.sq_sqrt hpos.le
    have hdk_all : ∀ (u q : ℝ), 0 < m ^ 2 + N u ^ 2 * q ^ 2 →
        HasDerivAt (fun s => E_iso (N u) m s 0)
          (N u ^ 3 * q / Real.sqrt (m ^ 2 + N u ^ 2 * q ^ 2)) q := by
      intro u q hq
      have hrad : HasDerivAt (fun s => m ^ 2 + N u ^ 2 * (s ^ 2 + 0 ^ 2)) (2 * N u ^ 2 * q) q := by
        have hp := (((hasDerivAt_id' q).fun_pow 2).add_const (0 ^ 2)).const_mul (N u ^ 2)
        refine (hp.const_add (m ^ 2)).congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      have hrt := (hrad.sqrt (by simpa using hq.ne')).const_mul (N u)
      refine hrt.congr_deriv ?_
      have hq' : 0 < Real.sqrt (m ^ 2 + N u ^ 2 * (q ^ 2 + 0 ^ 2)) := by simpa using Real.sqrt_pos.mpr hq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hq' ⊢
      field_simp [hq'.ne']
    have hd_k : deriv (fun q => E_iso (N x) m q 0) kx =
        N x ^ 3 * kx / Real.sqrt (m ^ 2 + N x ^ 2 * kx ^ 2) :=
      (hdk_all x kx hpos).deriv
    have hd_x : deriv (fun u => E_iso (N u) m kx 0) x =
        gN * (m ^ 2 + 2 * N x ^ 2 * kx ^ 2) / Real.sqrt (m ^ 2 + N x ^ 2 * kx ^ 2) := by
      have hrad : HasDerivAt (fun u => m ^ 2 + N u ^ 2 * (kx ^ 2 + 0 ^ 2))
          (2 * N x * gN * kx ^ 2) x := by
        have hp := ((hND.fun_pow 2).mul_const (kx ^ 2 + 0 ^ 2)).const_add (m ^ 2)
        refine hp.congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      have hrt := hND.fun_mul (hrad.sqrt (by simpa using hpos.ne'))
      refine hrt.deriv.trans ?_
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      field_simp [hE0_pos.ne']
      rw [hE0_sq]
      ring
    have hd_xk : deriv (fun u => deriv (fun q => E_iso (N u) m q 0) kx) x =
        gN * N x ^ 2 * kx * (3 * m ^ 2 + 2 * N x ^ 2 * kx ^ 2) /
          (Real.sqrt (m ^ 2 + N x ^ 2 * kx ^ 2)) ^ 3 := by
      have hnhds : ∀ᶠ u in 𝓝 x, 0 < m ^ 2 + N u ^ 2 * kx ^ 2 := by
        have hc : ContinuousAt (fun u => m ^ 2 + N u ^ 2 * kx ^ 2) x :=
          continuousAt_const.add ((hND.continuousAt.pow 2).mul continuousAt_const)
        exact hc.eventually (Ioi_mem_nhds hpos)
      have hev : (fun u => deriv (fun q => E_iso (N u) m q 0) kx) =ᶠ[𝓝 x]
          fun u => N u ^ 3 * kx / Real.sqrt (m ^ 2 + N u ^ 2 * kx ^ 2) :=
        hnhds.mono fun u hu => (hdk_all u kx hu).deriv
      have hnum : HasDerivAt (fun u => N u ^ 3 * kx) (3 * N x ^ 2 * gN * kx) x := by
        refine ((hND.fun_pow 3).mul_const kx).congr_deriv ?_
        simp
      have hrad : HasDerivAt (fun u => m ^ 2 + N u ^ 2 * kx ^ 2) (2 * N x * gN * kx ^ 2) x := by
        refine ((hND.fun_pow 2).mul_const (kx ^ 2)).const_add (m ^ 2) |>.congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      have hden : HasDerivAt (fun u => Real.sqrt (m ^ 2 + N u ^ 2 * kx ^ 2))
          (N x * gN * kx ^ 2 / Real.sqrt (m ^ 2 + N x ^ 2 * kx ^ 2)) x := by
        refine (hrad.sqrt hpos.ne').congr_deriv ?_
        field_simp [hE0_pos.ne']
      have hq := (hnum.fun_div hden hE0_pos.ne').congr_of_eventuallyEq hev
      refine hq.deriv.trans ?_
      field_simp [hE0_pos.ne']
      rw [hE0_sq]
      ring
    have hd_kk : deriv (fun q => deriv (fun q' => E_iso (N x) m q' 0) q) kx =
        N x ^ 3 * m ^ 2 / (Real.sqrt (m ^ 2 + N x ^ 2 * kx ^ 2)) ^ 3 := by
      have hU : IsOpen {q : ℝ | 0 < m ^ 2 + N x ^ 2 * q ^ 2} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))
      have hev : (fun q => deriv (fun q' => E_iso (N x) m q' 0) q) =ᶠ[𝓝 kx]
          fun q => N x ^ 3 * q / Real.sqrt (m ^ 2 + N x ^ 2 * q ^ 2) :=
        Filter.eventually_of_mem (hU.mem_nhds hpos) fun q hq => (hdk_all x q hq).deriv
      have hnum : HasDerivAt (fun q => N x ^ 3 * q) (N x ^ 3) kx := by
        simpa using (hasDerivAt_id' kx).const_mul (N x ^ 3)
      have hrad : HasDerivAt (fun q => m ^ 2 + N x ^ 2 * q ^ 2) (2 * N x ^ 2 * kx) kx := by
        refine (((hasDerivAt_id' kx).fun_pow 2).const_mul (N x ^ 2)).const_add (m ^ 2) |>.congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      have hden : HasDerivAt (fun q => Real.sqrt (m ^ 2 + N x ^ 2 * q ^ 2))
          (N x ^ 2 * kx / Real.sqrt (m ^ 2 + N x ^ 2 * kx ^ 2)) kx := by
        refine (hrad.sqrt hpos.ne').congr_deriv ?_
        field_simp [hE0_pos.ne']
      have hq := (hnum.fun_div hden hE0_pos.ne').congr_of_eventuallyEq hev
      refine hq.deriv.trans ?_
      field_simp [hE0_pos.ne']
      rw [hE0_sq]
      ring
    rw [hd_xk, hd_k, hd_kk, hd_x]
    field_simp [hE0_pos.ne']
    rw [hE0_sq]
    ring
  · intro N x gN m ky hNx hm hpos hND
    have hE0_pos : 0 < Real.sqrt (m ^ 2 + N x ^ 2 * ky ^ 2) := Real.sqrt_pos.mpr hpos
    have hE0_sq : Real.sqrt (m ^ 2 + N x ^ 2 * ky ^ 2) ^ 2 = m ^ 2 + N x ^ 2 * ky ^ 2 :=
      Real.sq_sqrt hpos.le
    have hdk_all : ∀ q : ℝ, 0 < m ^ 2 + N x ^ 2 * (q ^ 2 + ky ^ 2) →
        HasDerivAt (fun s => E_iso (N x) m s ky)
          (N x ^ 3 * q / Real.sqrt (m ^ 2 + N x ^ 2 * (q ^ 2 + ky ^ 2))) q := by
      intro q hq
      have hrad : HasDerivAt (fun s => m ^ 2 + N x ^ 2 * (s ^ 2 + ky ^ 2)) (2 * N x ^ 2 * q) q := by
        have hp := (((hasDerivAt_id' q).fun_pow 2).add_const (ky ^ 2)).const_mul (N x ^ 2)
        refine (hp.const_add (m ^ 2)).congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      have hrt := (hrad.sqrt hq.ne').const_mul (N x)
      refine hrt.congr_deriv ?_
      have hrt_pos : 0 < Real.sqrt (m ^ 2 + N x ^ 2 * (q ^ 2 + ky ^ 2)) := Real.sqrt_pos.mpr hq
      field_simp [hrt_pos.ne']
    have hd_kk : deriv (fun q => deriv (fun q' => E_iso (N x) m q' ky) q) 0 =
        N x ^ 3 / Real.sqrt (m ^ 2 + N x ^ 2 * ky ^ 2) := by
      have hU : IsOpen {q : ℝ | 0 < m ^ 2 + N x ^ 2 * (q ^ 2 + ky ^ 2)} :=
        isOpen_lt continuous_const
          (continuous_const.add (continuous_const.mul ((continuous_id.pow 2).add continuous_const)))
      have h0_pos : 0 < m ^ 2 + N x ^ 2 * ((0 : ℝ) ^ 2 + ky ^ 2) := by simpa using hpos
      have hev : (fun q => deriv (fun q' => E_iso (N x) m q' ky) q) =ᶠ[𝓝 0]
          fun q => N x ^ 3 * q / Real.sqrt (m ^ 2 + N x ^ 2 * (q ^ 2 + ky ^ 2)) :=
        Filter.eventually_of_mem (hU.mem_nhds h0_pos) fun q hq => (hdk_all q hq).deriv
      have hnum : HasDerivAt (fun q => N x ^ 3 * q) (N x ^ 3) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (N x ^ 3)
      have hrad : HasDerivAt (fun q => m ^ 2 + N x ^ 2 * (q ^ 2 + ky ^ 2)) 0 0 := by
        refine (((((hasDerivAt_id' (0 : ℝ)).fun_pow 2).add_const (ky ^ 2)).const_mul (N x ^ 2)).const_add (m ^ 2)).congr_deriv ?_
        simp
      have hden : HasDerivAt (fun q => Real.sqrt (m ^ 2 + N x ^ 2 * (q ^ 2 + ky ^ 2))) 0 0 := by
        refine (hrad.sqrt h0_pos.ne').congr_deriv ?_
        simp
      have hq := (hnum.fun_div hden (by simpa using hE0_pos.ne')).congr_of_eventuallyEq hev
      refine hq.deriv.trans ?_
      simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add]
      have hrt2 : Real.sqrt (m ^ 2 + N x ^ 2 * ky ^ 2) ^ 2 =
          Real.sqrt (m ^ 2 + N x ^ 2 * ky ^ 2) * Real.sqrt (m ^ 2 + N x ^ 2 * ky ^ 2) := sq _
      rw [hrt2, mul_div_mul_right _ _ hE0_pos.ne']
    have hd_x : deriv (fun u => E_iso (N u) m 0 ky) x =
        gN * (m ^ 2 + 2 * N x ^ 2 * ky ^ 2) / Real.sqrt (m ^ 2 + N x ^ 2 * ky ^ 2) := by
      have hrad : HasDerivAt (fun u => m ^ 2 + N u ^ 2 * ((0 : ℝ) ^ 2 + ky ^ 2))
          (2 * N x * gN * ky ^ 2) x := by
        refine ((hND.fun_pow 2).mul_const ((0 : ℝ) ^ 2 + ky ^ 2)).const_add (m ^ 2) |>.congr_deriv ?_
        norm_num
      have hrt := hND.fun_mul (hrad.sqrt (by simpa using hpos.ne'))
      refine hrt.deriv.trans ?_
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      field_simp [hE0_pos.ne']
      rw [hE0_sq]
      ring
    rw [hd_kk, hd_x]
    field_simp [hE0_pos.ne']
    rw [hE0_sq]
    ring


/-! ## §3 Spin-Statistics Closure (`CRY-163`): Spectral Projectors, Multi-Mode Fock Fields, Krein Operator, General-`L` Non-Vanishing, and `SL(2, ℂ)` `PT` Dichotomy -/

/-! ### §3a Spectral Projectors from `H_FCC_W4` & `dirac1D_H` and Multi-Mode Fock Field Derivations -/

/-- Positive-energy spectral projector `P_+(k) = (1 / 2) * (I_4 + H_FCC_W4(k) / E(k))`
derived directly from `FCCDiracWalk3D.H_FCC_W4` and `fccEnergyW4`. -/
noncomputable def fccProjP (r4 m : ℝ) (k : Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + ((FCCDiracWalk3D.fccEnergyW4 r4 m k)⁻¹ : ℂ) •
    FCCDiracWalk3D.H_FCC_W4 r4 m k)

/-- Negative-energy spectral projector `P_-(k) = (1 / 2) * (I_4 - H_FCC_W4(k) / E(k))`
derived directly from `FCCDiracWalk3D.H_FCC_W4` and `fccEnergyW4`. -/
noncomputable def fccProjM (r4 m : ℝ) (k : Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 - ((FCCDiracWalk3D.fccEnergyW4 r4 m k)⁻¹ : ℂ) •
    FCCDiracWalk3D.H_FCC_W4 r4 m k)

/-- Positive-energy spectral projector `P_+(k) = (1 / 2) * (I_2 + dirac1D_H(k) / omega(k))`. -/
noncomputable def dirac1DProjP (m k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + ((dirac1D_omega m k)⁻¹ : ℂ) • dirac1D_H m k)

/-- Negative-energy spectral projector `P_-(k) = (1 / 2) * (I_2 - dirac1D_H(k) / omega(k))`. -/
noncomputable def dirac1DProjM (m k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 - ((dirac1D_omega m k)⁻¹ : ℂ) • dirac1D_H m k)

private lemma spectralProj_laws {n : Type*} [Fintype n] [DecidableEq n]
    (H Pp Pm : Matrix n n ℂ) (E : ℝ) (hE : E ≠ 0)
    (hHerm : Hᴴ = H) (hSq : H * H = ((E ^ 2 : ℝ) : ℂ) • 1)
    (hPp : Pp = ((1 / 2 : ℝ) : ℂ) • (1 + (E⁻¹ : ℂ) • H))
    (hPm : Pm = ((1 / 2 : ℝ) : ℂ) • (1 - (E⁻¹ : ℂ) • H)) :
    Ppᴴ = Pp ∧ Pmᴴ = Pm ∧
    Pp + Pm = 1 ∧
    Pp - Pm = (E⁻¹ : ℂ) • H ∧
    Pp * Pp = Pp ∧ Pm * Pm = Pm ∧
    Pp * Pm = 0 ∧ Pm * Pp = 0 ∧
    H * Pp = (E : ℂ) • Pp ∧ H * Pm = (-(E : ℝ) : ℂ) • Pm := by
  subst hPp hPm
  have hEC : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE
  have hinv_sq : (E : ℂ)⁻¹ * (E : ℂ)⁻¹ * ((E ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast; field_simp [hEC]
  have hinv_E : (E : ℂ) * (E : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hEC
  have hNormSq : ((E⁻¹ : ℂ) • H) * ((E⁻¹ : ℂ) • H) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hSq, smul_smul, smul_smul, hinv_sq, one_smul]
  have hhalf_star : star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hinv_star : star (E : ℂ)⁻¹ = (E : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hhalf2 : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by push_cast; norm_num
  have hhalf4 : ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast; norm_num
  have hPp_h : (((1 / 2 : ℝ) : ℂ) • (1 + (E⁻¹ : ℂ) • H))ᴴ =
      ((1 / 2 : ℝ) : ℂ) • (1 + (E⁻¹ : ℂ) • H) := by
    rw [Matrix.conjTranspose_smul, hhalf_star, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hinv_star, hHerm]
  have hPm_h : (((1 / 2 : ℝ) : ℂ) • (1 - (E⁻¹ : ℂ) • H))ᴴ =
      ((1 / 2 : ℝ) : ℂ) • (1 - (E⁻¹ : ℂ) • H) := by
    rw [Matrix.conjTranspose_smul, hhalf_star, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hinv_star, hHerm]
  have hAdd : ((1 / 2 : ℝ) : ℂ) • (1 + (E⁻¹ : ℂ) • H) +
      ((1 / 2 : ℝ) : ℂ) • (1 - (E⁻¹ : ℂ) • H) = 1 := by
    rw [← smul_add, show (1 + (E⁻¹ : ℂ) • H) + (1 - (E⁻¹ : ℂ) • H) =
      (2 : ℂ) • (1 : Matrix n n ℂ) by module,
      smul_smul, hhalf2, one_smul]
  have hSub : ((1 / 2 : ℝ) : ℂ) • (1 + (E⁻¹ : ℂ) • H) -
      ((1 / 2 : ℝ) : ℂ) • (1 - (E⁻¹ : ℂ) • H) = (E⁻¹ : ℂ) • H := by
    rw [← smul_sub, show (1 + (E⁻¹ : ℂ) • H) - (1 - (E⁻¹ : ℂ) • H) =
      (2 : ℂ) • ((E⁻¹ : ℂ) • H) by module,
      smul_smul, hhalf2, one_smul]
  have hPp_sq : (((1 / 2 : ℝ) : ℂ) • (1 + (E⁻¹ : ℂ) • H)) *
      (((1 / 2 : ℝ) : ℂ) • (1 + (E⁻¹ : ℂ) • H)) =
      ((1 / 2 : ℝ) : ℂ) • (1 + (E⁻¹ : ℂ) • H) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul : (1 + (E⁻¹ : ℂ) • H) * (1 + (E⁻¹ : ℂ) • H) =
        (2 : ℂ) • (1 + (E⁻¹ : ℂ) • H) := by
      simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hNormSq]
      module
    rw [hmul, smul_smul, hhalf4]
  have hPm_sq : (((1 / 2 : ℝ) : ℂ) • (1 - (E⁻¹ : ℂ) • H)) *
      (((1 / 2 : ℝ) : ℂ) • (1 - (E⁻¹ : ℂ) • H)) =
      ((1 / 2 : ℝ) : ℂ) • (1 - (E⁻¹ : ℂ) • H) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul : (1 - (E⁻¹ : ℂ) • H) * (1 - (E⁻¹ : ℂ) • H) =
        (2 : ℂ) • (1 - (E⁻¹ : ℂ) • H) := by
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hNormSq]
      module
    rw [hmul, smul_smul, hhalf4]
  have hPM : (((1 / 2 : ℝ) : ℂ) • (1 + (E⁻¹ : ℂ) • H)) *
      (((1 / 2 : ℝ) : ℂ) • (1 - (E⁻¹ : ℂ) • H)) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul : (1 + (E⁻¹ : ℂ) • H) * (1 - (E⁻¹ : ℂ) • H) = 0 := by
      simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hNormSq]
      module
    rw [hmul, smul_zero]
  have hMP : (((1 / 2 : ℝ) : ℂ) • (1 - (E⁻¹ : ℂ) • H)) *
      (((1 / 2 : ℝ) : ℂ) • (1 + (E⁻¹ : ℂ) • H)) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul : (1 - (E⁻¹ : ℂ) • H) * (1 + (E⁻¹ : ℂ) • H) = 0 := by
      simp only [sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hNormSq]
      module
    rw [hmul, smul_zero]
  have hHP : H * (((1 / 2 : ℝ) : ℂ) • (1 + (E⁻¹ : ℂ) • H)) =
      (E : ℂ) • (((1 / 2 : ℝ) : ℂ) • (1 + (E⁻¹ : ℂ) • H)) := by
    rw [Matrix.mul_smul, smul_smul, mul_comm (E : ℂ) ((1 / 2 : ℝ) : ℂ), ← smul_smul]
    congr 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hSq, smul_smul,
      show (E : ℂ)⁻¹ * ((E ^ 2 : ℝ) : ℂ) = (E : ℂ) by push_cast; field_simp [hEC],
      smul_add, smul_smul, hinv_E, one_smul, add_comm]
  have hHM : H * (((1 / 2 : ℝ) : ℂ) • (1 - (E⁻¹ : ℂ) • H)) =
      (-(E : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) • (1 - (E⁻¹ : ℂ) • H)) := by
    rw [Matrix.mul_smul, smul_smul, mul_comm (-(E : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ), ← smul_smul]
    congr 1
    have hsc : (-(E : ℝ) : ℂ) * (E : ℂ)⁻¹ = -1 := by field_simp [hEC]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hSq, smul_smul,
      show (E : ℂ)⁻¹ * ((E ^ 2 : ℝ) : ℂ) = (E : ℂ) by push_cast; field_simp [hEC],
      smul_sub, smul_smul, hsc, neg_one_smul]
    module
  exact ⟨hPp_h, hPm_h, hAdd, hSub, hPp_sq, hPm_sq, hPM, hMP, hHP, hHM⟩

lemma fccProj_spectral_laws (r4 m : ℝ) (hr4 : 0 ≤ r4) (hm : 0 < m) (k : Fin 3 → ℝ) :
    0 < FCCDiracWalk3D.fccEnergyW4 r4 m k ∧
    (fccProjP r4 m k)ᴴ = fccProjP r4 m k ∧
    (fccProjM r4 m k)ᴴ = fccProjM r4 m k ∧
    fccProjP r4 m k + fccProjM r4 m k = 1 ∧
    fccProjP r4 m k - fccProjM r4 m k =
      ((FCCDiracWalk3D.fccEnergyW4 r4 m k)⁻¹ : ℂ) • FCCDiracWalk3D.H_FCC_W4 r4 m k ∧
    fccProjP r4 m k * fccProjP r4 m k = fccProjP r4 m k ∧
    fccProjM r4 m k * fccProjM r4 m k = fccProjM r4 m k ∧
    fccProjP r4 m k * fccProjM r4 m k = 0 ∧
    fccProjM r4 m k * fccProjP r4 m k = 0 ∧
    FCCDiracWalk3D.H_FCC_W4 r4 m k * fccProjP r4 m k =
      (FCCDiracWalk3D.fccEnergyW4 r4 m k : ℂ) • fccProjP r4 m k ∧
    FCCDiracWalk3D.H_FCC_W4 r4 m k * fccProjM r4 m k =
      (-(FCCDiracWalk3D.fccEnergyW4 r4 m k : ℝ) : ℂ) • fccProjM r4 m k := by
  have hw_nn : 0 ≤ FCCDiracWalk3D.fccWilson4 r4 k := by
    unfold FCCDiracWalk3D.fccWilson4
    exact mul_nonneg hr4 (sq_nonneg _)
  have hdisp_pos : 0 < FCCDiracWalk3D.fccDispSqW4 r4 m k := by
    unfold FCCDiracWalk3D.fccDispSqW4
    have h1 : 0 ≤ ∑ i : Fin 3, FCCDiracWalk3D.fccSinVec k i ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 < (m + FCCDiracWalk3D.fccWilson4 r4 k) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have hE_pos : 0 < FCCDiracWalk3D.fccEnergyW4 r4 m k := Real.sqrt_pos.mpr hdisp_pos
  have hE_sq : FCCDiracWalk3D.fccEnergyW4 r4 m k ^ 2 = FCCDiracWalk3D.fccDispSqW4 r4 m k :=
    Real.sq_sqrt hdisp_pos.le
  have hH_sq : FCCDiracWalk3D.H_FCC_W4 r4 m k * FCCDiracWalk3D.H_FCC_W4 r4 m k =
      ((FCCDiracWalk3D.fccEnergyW4 r4 m k ^ 2 : ℝ) : ℂ) • 1 := by
    rw [hE_sq]
    exact FCCDiracWalk3D.H_FCC_W4_sq r4 m k
  exact ⟨hE_pos, spectralProj_laws (FCCDiracWalk3D.H_FCC_W4 r4 m k) (fccProjP r4 m k) (fccProjM r4 m k)
    (FCCDiracWalk3D.fccEnergyW4 r4 m k) hE_pos.ne' (FCCDiracWalk3D.H_FCC_W4_hermitian r4 m k)
    hH_sq rfl rfl⟩

private lemma dirac1D_H_herm_and_sq (m k : ℝ) :
    (dirac1D_H m k)ᴴ = dirac1D_H m k ∧
    dirac1D_H m k * dirac1D_H m k = ((Real.sin k ^ 2 + m ^ 2 : ℝ) : ℂ) • 1 := by
  refine ⟨?_, ?_⟩
  · ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [dirac1D_H, Matrix.conjTranspose_apply] <;>
      (try rw [← Complex.ofReal_sin, Complex.conj_ofReal])
  · ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [dirac1D_H, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma dirac1DProj_spectral_laws (m k : ℝ) (hm : m ≠ 0) :
    0 < dirac1D_omega m k ∧
    (dirac1DProjP m k)ᴴ = dirac1DProjP m k ∧
    (dirac1DProjM m k)ᴴ = dirac1DProjM m k ∧
    dirac1DProjP m k + dirac1DProjM m k = 1 ∧
    dirac1DProjP m k - dirac1DProjM m k = ((dirac1D_omega m k)⁻¹ : ℂ) • dirac1D_H m k ∧
    dirac1DProjP m k * dirac1DProjP m k = dirac1DProjP m k ∧
    dirac1DProjM m k * dirac1DProjM m k = dirac1DProjM m k ∧
    dirac1DProjP m k * dirac1DProjM m k = 0 ∧
    dirac1DProjM m k * dirac1DProjP m k = 0 ∧
    dirac1D_H m k * dirac1DProjP m k = (dirac1D_omega m k : ℂ) • dirac1DProjP m k ∧
    dirac1D_H m k * dirac1DProjM m k = (-(dirac1D_omega m k : ℝ) : ℂ) • dirac1DProjM m k := by
  have hdisp_pos : 0 < Real.sin k ^ 2 + m ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hm)
  have hE_pos : 0 < dirac1D_omega m k := Real.sqrt_pos.mpr hdisp_pos
  have hE_sq : dirac1D_omega m k ^ 2 = Real.sin k ^ 2 + m ^ 2 := Real.sq_sqrt hdisp_pos.le
  obtain ⟨hherm, hsq⟩ := dirac1D_H_herm_and_sq m k
  rw [← hE_sq] at hsq
  exact ⟨hE_pos, spectralProj_laws (dirac1D_H m k) (dirac1DProjP m k) (dirac1DProjM m k)
    (dirac1D_omega m k) hE_pos.ne' hherm hsq rfl rfl⟩

/-- Multi-mode bosonic Fock space `(M → ℕ) → ℂ`. -/
abbrev MultiBosonFock (M : Type*) := (M → ℕ) → ℂ

/-- Multi-mode bosonic Fock basis state `|occ⟩`. -/
noncomputable def ketMultiBoson {M : Type*} [DecidableEq M] (occ : M → ℕ) : MultiBosonFock M :=
  letI := Classical.propDecidable
  fun occ' => if occ' = occ then 1 else 0

/-- Multi-mode bosonic annihilation operator `b_m` on `MultiBosonFock M`. -/
noncomputable def bAnnMulti {M : Type*} [DecidableEq M] (m : M)
    (ψ : MultiBosonFock M) : MultiBosonFock M :=
  fun occ => (Real.sqrt ((occ m + 1 : ℕ) : ℝ) : ℂ) * ψ (Function.update occ m (occ m + 1))

/-- Multi-mode bosonic creation operator `b†_m` on `MultiBosonFock M`. -/
noncomputable def bDagMulti {M : Type*} [DecidableEq M] (m : M)
    (ψ : MultiBosonFock M) : MultiBosonFock M :=
  fun occ => match occ m with
    | 0 => 0
    | k + 1 => (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * ψ (Function.update occ m k)

/-- Linear combination of multi-mode bosonic annihilation operators `∑ m, u m • bAnnMulti m`. -/
noncomputable def linBosonAnn {M : Type*} [Fintype M] [DecidableEq M]
    (u : M → ℂ) (ψ : MultiBosonFock M) : MultiBosonFock M :=
  ∑ m : M, u m • bAnnMulti m ψ

/-- Linear combination of multi-mode bosonic creation operators `∑ m, v m • bDagMulti m`. -/
noncomputable def linBosonDag {M : Type*} [Fintype M] [DecidableEq M]
    (v : M → ℂ) (ψ : MultiBosonFock M) : MultiBosonFock M :=
  ∑ m : M, v m • bDagMulti m ψ

private lemma sqrt_nat_mul_self_C' (m : ℕ) :
    (Real.sqrt (m : ℝ) : ℂ) * (Real.sqrt (m : ℝ) : ℂ) = (m : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]

private lemma bAnnMulti_smul {M : Type*} [DecidableEq M] (m : M) (c : ℂ) (ψ : MultiBosonFock M) :
    bAnnMulti m (c • ψ) = c • bAnnMulti m ψ := by
  ext occ; simp [bAnnMulti]; ring

private lemma bAnnMulti_add {M : Type*} [DecidableEq M] (m : M) (φ ψ : MultiBosonFock M) :
    bAnnMulti m (φ + ψ) = bAnnMulti m φ + bAnnMulti m ψ := by
  ext occ; simp [bAnnMulti]; ring

private lemma bAnnMulti_sum {M ι : Type*} [DecidableEq M] (s : Finset ι)
    (m : M) (f : ι → MultiBosonFock M) :
    bAnnMulti m (∑ i ∈ s, f i) = ∑ i ∈ s, bAnnMulti m (f i) := by
  ext occ
  simp only [bAnnMulti, Finset.sum_apply, Finset.mul_sum]

private lemma bDagMulti_smul {M : Type*} [DecidableEq M] (m : M) (c : ℂ) (ψ : MultiBosonFock M) :
    bDagMulti m (c • ψ) = c • bDagMulti m ψ := by
  ext occ; cases h : occ m <;> simp [bDagMulti, h]; ring

private lemma bDagMulti_add {M : Type*} [DecidableEq M] (m : M) (φ ψ : MultiBosonFock M) :
    bDagMulti m (φ + ψ) = bDagMulti m φ + bDagMulti m ψ := by
  ext occ; cases h : occ m <;> simp [bDagMulti, h]; ring

private lemma bDagMulti_sum {M ι : Type*} [DecidableEq M] (s : Finset ι)
    (m : M) (f : ι → MultiBosonFock M) :
    bDagMulti m (∑ i ∈ s, f i) = ∑ i ∈ s, bDagMulti m (f i) := by
  ext occ
  simp only [Finset.sum_apply]
  cases h : occ m
  · simp [bDagMulti, h]
  · simp [bDagMulti, h, Finset.mul_sum]

private lemma bAnnMulti_ccr_laws {M : Type*} [DecidableEq M] (m1 m2 : M) (ψ : MultiBosonFock M) :
    (bAnnMulti m1 (bDagMulti m2 ψ) - bDagMulti m2 (bAnnMulti m1 ψ) =
      if m1 = m2 then ψ else 0) ∧
    (bAnnMulti m1 (bAnnMulti m2 ψ) = bAnnMulti m2 (bAnnMulti m1 ψ)) ∧
    (bDagMulti m1 (bDagMulti m2 ψ) = bDagMulti m2 (bDagMulti m1 ψ)) := by
  by_cases hm : m1 = m2
  · subst hm
    refine ⟨?_, rfl, rfl⟩
    ext occ
    simp only [↓reduceIte, Pi.sub_apply]
    cases hocc : occ m1 with
    | zero =>
      simp only [bAnnMulti, bDagMulti, hocc, Nat.zero_add, Function.update_self, sub_zero]
      rw [← mul_assoc, sqrt_nat_mul_self_C', Nat.cast_one, one_mul,
        Function.update_idem, ← hocc, Function.update_eq_self]
    | succ k =>
      simp only [bAnnMulti, bDagMulti, hocc, Function.update_self]
      have hup : Function.update occ m1 (k + 1) = occ := by
        rw [← hocc, Function.update_eq_self]
      rw [← mul_assoc, ← mul_assoc, sqrt_nat_mul_self_C' (k + 2), sqrt_nat_mul_self_C' (k + 1),
        Function.update_idem, Function.update_idem, hup]
      push_cast; ring
  · refine ⟨?_, ?_, ?_⟩
    · simp only [hm, ↓reduceIte]
      ext occ
      simp only [Pi.sub_apply, Pi.zero_apply]
      have hcomm : ∀ a b : ℕ, Function.update (Function.update occ m1 a) m2 b =
          Function.update (Function.update occ m2 b) m1 a :=
        fun a b => Function.update_comm hm a b occ
      cases h2 : occ m2 with
      | zero =>
        simp only [bAnnMulti, bDagMulti, Function.update_of_ne (Ne.symm hm), h2,
          mul_zero, sub_zero]
      | succ k2 =>
        simp only [bAnnMulti, bDagMulti, Function.update_of_ne (Ne.symm hm),
          Function.update_of_ne hm, h2, hcomm]
        ring
    · ext occ
      have hcomm : Function.update (Function.update occ m1 (occ m1 + 1)) m2 (occ m2 + 1) =
          Function.update (Function.update occ m2 (occ m2 + 1)) m1 (occ m1 + 1) :=
        Function.update_comm hm _ _ occ
      simp only [bAnnMulti, Function.update_of_ne (Ne.symm hm), Function.update_of_ne hm, hcomm]
      ring
    · ext occ
      cases h1 : occ m1 with
      | zero =>
        cases h2 : occ m2 with
        | zero => simp [bDagMulti, h1, h2]
        | succ k2 => simp [bDagMulti, hm, h1, h2]
      | succ k1 =>
        cases h2 : occ m2 with
        | zero => simp [bDagMulti, Ne.symm hm, h1, h2]
        | succ k2 =>
          have hcomm : Function.update (Function.update occ m1 k1) m2 k2 =
              Function.update (Function.update occ m2 k2) m1 k1 :=
            Function.update_comm hm k1 k2 occ
          simp [bDagMulti, hm, Ne.symm hm, h1, h2, hcomm]
          ring

private lemma linBosonOp_comm {M : Type*} [Fintype M] [DecidableEq M]
    (u1 v1 u2 v2 : M → ℂ) (ψ : MultiBosonFock M) :
    (linBosonAnn u1 (linBosonAnn u2 ψ + linBosonDag v2 ψ) +
       linBosonDag v1 (linBosonAnn u2 ψ + linBosonDag v2 ψ)) -
    (linBosonAnn u2 (linBosonAnn u1 ψ + linBosonDag v1 ψ) +
       linBosonDag v2 (linBosonAnn u1 ψ + linBosonDag v1 ψ)) =
      (∑ m : M, (u1 m * v2 m - v1 m * u2 m)) • ψ := by
  have hAA : ∀ a b : M → ℂ, linBosonAnn a (linBosonAnn b ψ) = linBosonAnn b (linBosonAnn a ψ) := by
    intro a b
    unfold linBosonAnn
    simp only [bAnnMulti_sum, bAnnMulti_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul, mul_comm (a j) (b i), (bAnnMulti_ccr_laws j i ψ).2.1]
  have hDD : ∀ a b : M → ℂ, linBosonDag a (linBosonDag b ψ) = linBosonDag b (linBosonDag a ψ) := by
    intro a b
    unfold linBosonDag
    simp only [bDagMulti_sum, bDagMulti_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul, mul_comm (a j) (b i), (bAnnMulti_ccr_laws j i ψ).2.2]
  have hAD : ∀ a b : M → ℂ,
      linBosonAnn a (linBosonDag b ψ) - linBosonDag b (linBosonAnn a ψ) =
        (∑ m : M, a m * b m) • ψ := by
    intro a b
    unfold linBosonAnn linBosonDag
    simp only [bAnnMulti_sum, bAnnMulti_smul, bDagMulti_sum, bDagMulti_smul, Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i => b j • a i • bDagMulti j (bAnnMulti i ψ)), ← Finset.sum_sub_distrib]
    have hinner : ∀ i : M,
        (∑ j : M, a i • b j • bAnnMulti i (bDagMulti j ψ) -
          ∑ j : M, b j • a i • bDagMulti j (bAnnMulti i ψ)) = (a i * b i) • ψ := by
      intro i
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : M,
          (a i • b j • bAnnMulti i (bDagMulti j ψ) - b j • a i • bDagMulti j (bAnnMulti i ψ)) =
          if i = j then (a i * b i) • ψ else 0 := by
        intro j
        rw [smul_smul, smul_smul, mul_comm (b j) (a i), ← smul_sub, (bAnnMulti_ccr_laws i j ψ).1]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner, ← Finset.sum_smul]
  have hexp : ∀ a b c d : M → ℂ,
      linBosonAnn a (linBosonAnn c ψ + linBosonDag d ψ) +
        linBosonDag b (linBosonAnn c ψ + linBosonDag d ψ) =
      linBosonAnn a (linBosonAnn c ψ) + linBosonAnn a (linBosonDag d ψ) +
        (linBosonDag b (linBosonAnn c ψ) + linBosonDag b (linBosonDag d ψ)) := by
    intro a b c d
    unfold linBosonAnn linBosonDag
    simp only [bAnnMulti_add, bDagMulti_add, smul_add, Finset.sum_add_distrib]
  rw [hexp u1 v1 u2 v2, hexp u2 v2 u1 v1]
  have hcancel1 := hAA u1 u2
  have hcancel2 := hDD v1 v2
  have h1 := hAD u1 v2
  have h2 := hAD u2 v1
  have hsum_sub : (∑ m : M, u1 m * v2 m) • ψ - (∑ m : M, u2 m * v1 m) • ψ =
      (∑ m : M, (u1 m * v2 m - v1 m * u2 m)) • ψ := by
    rw [← sub_smul, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [← hsum_sub, ← h1, ← h2]
  rw [hcancel1, hcancel2]
  abel

/-- Multi-mode fermionic Fock space `(Fin N → Bool) → ℂ`. -/
abbrev MultiFermiFock (N : ℕ) := (Fin N → Bool) → ℂ

/-- Multi-mode fermionic basis state `|occ⟩`. -/
def ketMultiFermi {N : ℕ} (occ : Fin N → Bool) : MultiFermiFock N :=
  fun occ' => if occ' = occ then 1 else 0

/-- Jordan-Wigner parity sign `(-1)^{#{i < m | occ i = true}}` on `Fin N → Bool`. -/
def jwSign {N : ℕ} (occ : Fin N → Bool) (m : Fin N) : ℂ :=
  (-1 : ℂ) ^ (Finset.univ.filter (fun i : Fin N => i < m ∧ occ i = true)).card

/-- Multi-mode fermionic annihilation operator `f_m` on `MultiFermiFock N`. -/
def fAnnMulti {N : ℕ} (m : Fin N) (ψ : MultiFermiFock N) : MultiFermiFock N :=
  fun occ => if occ m = true then 0 else jwSign occ m * ψ (Function.update occ m true)

/-- Multi-mode fermionic creation operator `f†_m` on `MultiFermiFock N`. -/
def fDagMulti {N : ℕ} (m : Fin N) (ψ : MultiFermiFock N) : MultiFermiFock N :=
  fun occ => if occ m = false then 0 else jwSign occ m * ψ (Function.update occ m false)

/-- Linear combination of multi-mode fermionic annihilation operators `∑ m, u m • fAnnMulti m`. -/
def linFermiAnn {N : ℕ} (u : Fin N → ℂ) (ψ : MultiFermiFock N) : MultiFermiFock N :=
  ∑ m : Fin N, u m • fAnnMulti m ψ

/-- Linear combination of multi-mode fermionic creation operators `∑ m, v m • fDagMulti m`. -/
def linFermiDag {N : ℕ} (v : Fin N → ℂ) (ψ : MultiFermiFock N) : MultiFermiFock N :=
  ∑ m : Fin N, v m • fDagMulti m ψ

private lemma jwSign_sq {N : ℕ} (occ : Fin N → Bool) (m : Fin N) :
    jwSign occ m * jwSign occ m = 1 := by
  unfold jwSign
  rw [← sq, ← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma jwSign_update_self {N : ℕ} (occ : Fin N → Bool) (m : Fin N) (b : Bool) :
    jwSign (Function.update occ m b) m = jwSign occ m := by
  unfold jwSign
  congr 1
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hi, hb⟩
    exact ⟨hi, by rwa [Function.update_of_ne hi.ne] at hb⟩
  · rintro ⟨hi, hb⟩
    exact ⟨hi, by rwa [Function.update_of_ne hi.ne]⟩

private lemma jwSign_update_gt {N : ℕ} (occ : Fin N → Bool) {m1 m2 : Fin N}
    (h12 : m1 < m2) (b : Bool) :
    jwSign (Function.update occ m2 b) m1 = jwSign occ m1 := by
  unfold jwSign
  congr 1
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hi, hb⟩
    have hne : i ≠ m2 := ne_of_lt (lt_trans hi h12)
    exact ⟨hi, by rwa [Function.update_of_ne hne] at hb⟩
  · rintro ⟨hi, hb⟩
    have hne : i ≠ m2 := ne_of_lt (lt_trans hi h12)
    exact ⟨hi, by rwa [Function.update_of_ne hne]⟩

private lemma jwSign_update_lt_flip {N : ℕ} (occ : Fin N → Bool) {m1 m2 : Fin N}
    (h12 : m1 < m2) {b : Bool} (hdiff : occ m1 ≠ b) :
    jwSign (Function.update occ m1 b) m2 = -jwSign occ m2 := by
  let S := Finset.univ.filter (fun i : Fin N => i < m2 ∧ occ i = true)
  let S' := Finset.univ.filter (fun i : Fin N => i < m2 ∧ Function.update occ m1 b i = true)
  have hS_cases : (b = true ∧ occ m1 = false) ∨ (b = false ∧ occ m1 = true) := by
    cases hb : b <;> cases ho : occ m1 <;> simp_all
  rcases hS_cases with ⟨rfl, hm1⟩ | ⟨rfl, hm1⟩
  · have hm1_notin : m1 ∉ S := by simp [S, hm1]
    have hS'_eq : S' = insert m1 S := by
      ext i
      simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = m1
      · subst hi; simp [h12, hm1]
      · simp [hi]
    unfold jwSign
    change (-1 : ℂ) ^ S'.card = -((-1 : ℂ) ^ S.card)
    rw [hS'_eq, Finset.card_insert_of_notMem hm1_notin, pow_succ]
    ring
  · have hm1_notin : m1 ∉ S' := by simp [S']
    have hS_eq : S = insert m1 S' := by
      ext i
      simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = m1
      · subst hi; simp [h12, hm1]
      · simp [hi]
    unfold jwSign
    change (-1 : ℂ) ^ S'.card = -((-1 : ℂ) ^ S.card)
    rw [hS_eq, Finset.card_insert_of_notMem hm1_notin, pow_succ]
    ring

private lemma fAnnMulti_smul {N : ℕ} (m : Fin N) (c : ℂ) (ψ : MultiFermiFock N) :
    fAnnMulti m (c • ψ) = c • fAnnMulti m ψ := by
  ext occ; by_cases h : occ m = true <;> simp [fAnnMulti, h]; ring

private lemma fAnnMulti_add {N : ℕ} (m : Fin N) (φ ψ : MultiFermiFock N) :
    fAnnMulti m (φ + ψ) = fAnnMulti m φ + fAnnMulti m ψ := by
  ext occ; by_cases h : occ m = true <;> simp [fAnnMulti, h]; ring

private lemma fAnnMulti_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (m : Fin N) (f : ι → MultiFermiFock N) :
    fAnnMulti m (∑ i ∈ s, f i) = ∑ i ∈ s, fAnnMulti m (f i) := by
  ext occ
  simp only [Finset.sum_apply]
  by_cases h : occ m = true
  · simp [fAnnMulti, h]
  · simp [fAnnMulti, h, Finset.mul_sum]

private lemma fDagMulti_smul {N : ℕ} (m : Fin N) (c : ℂ) (ψ : MultiFermiFock N) :
    fDagMulti m (c • ψ) = c • fDagMulti m ψ := by
  ext occ; by_cases h : occ m = false <;> simp [fDagMulti, h]; ring

private lemma fDagMulti_add {N : ℕ} (m : Fin N) (φ ψ : MultiFermiFock N) :
    fDagMulti m (φ + ψ) = fDagMulti m φ + fDagMulti m ψ := by
  ext occ; by_cases h : occ m = false <;> simp [fDagMulti, h]; ring

private lemma fDagMulti_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (m : Fin N) (f : ι → MultiFermiFock N) :
    fDagMulti m (∑ i ∈ s, f i) = ∑ i ∈ s, fDagMulti m (f i) := by
  ext occ
  simp only [Finset.sum_apply]
  by_cases h : occ m = false
  · simp [fDagMulti, h]
  · simp [fDagMulti, h, Finset.mul_sum]

private lemma fAnnMulti_car_laws {N : ℕ} (m1 m2 : Fin N) (ψ : MultiFermiFock N) :
    (fAnnMulti m1 (fDagMulti m2 ψ) + fDagMulti m2 (fAnnMulti m1 ψ) =
      if m1 = m2 then ψ else 0) ∧
    (fAnnMulti m1 (fAnnMulti m2 ψ) + fAnnMulti m2 (fAnnMulti m1 ψ) = 0) ∧
    (fDagMulti m1 (fDagMulti m2 ψ) + fDagMulti m2 (fDagMulti m1 ψ) = 0) := by
  by_cases hm : m1 = m2
  · subst hm
    refine ⟨?_, ?_, ?_⟩
    · ext occ
      simp only [↓reduceIte, Pi.add_apply]
      have hup : ∀ (b : Bool), occ m1 = b → Function.update occ m1 b = occ := fun b hb => by
        ext i; by_cases hi : i = m1 <;> simp [hi, hb]
      cases hocc : occ m1
      · simp only [fAnnMulti, fDagMulti, hocc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          Function.update_self, jwSign_update_self, Function.update_idem, hup false hocc, add_zero]
        rw [← mul_assoc, jwSign_sq, one_mul]
      · simp only [fAnnMulti, fDagMulti, hocc, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
          Function.update_self, jwSign_update_self, Function.update_idem, hup true hocc, zero_add]
        rw [← mul_assoc, jwSign_sq, one_mul]
    · ext occ
      cases hocc : occ m1 <;> simp [fAnnMulti, hocc]
    · ext occ
      cases hocc : occ m1 <;> simp [fDagMulti, hocc]
  · refine ⟨?_, ?_, ?_⟩
    · simp only [hm, ↓reduceIte]
      ext occ
      simp only [Pi.add_apply, Pi.zero_apply]
      have hcomm : ∀ a b : Bool, Function.update (Function.update occ m1 a) m2 b =
          Function.update (Function.update occ m2 b) m1 a :=
        fun a b => Function.update_comm hm a b occ
      cases h1 : occ m1 <;> cases h2 : occ m2
      · simp [fAnnMulti, fDagMulti, h1, h2, Ne.symm hm]
      · simp only [fAnnMulti, fDagMulti, h1, h2, Function.update_of_ne hm,
          Function.update_of_ne (Ne.symm hm), Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false,
          hcomm]
        rcases lt_or_gt_of_ne hm with h12 | h21
        · rw [jwSign_update_lt_flip occ h12 (by simp [h1]), jwSign_update_gt occ h12 false]
          ring
        · rw [jwSign_update_gt occ h21 true, jwSign_update_lt_flip occ h21 (by simp [h2])]
          ring
      · simp [fAnnMulti, fDagMulti, h1, h2]
      · simp [fAnnMulti, fDagMulti, h1, h2, hm]
    · ext occ
      simp only [Pi.add_apply, Pi.zero_apply]
      have hcomm : Function.update (Function.update occ m1 true) m2 true =
          Function.update (Function.update occ m2 true) m1 true :=
        Function.update_comm hm true true occ
      cases h1 : occ m1 <;> cases h2 : occ m2
      · simp only [fAnnMulti, h1, h2, Function.update_of_ne hm, Function.update_of_ne (Ne.symm hm),
          Bool.false_eq_true, ↓reduceIte, hcomm]
        rcases lt_or_gt_of_ne hm with h12 | h21
        · rw [jwSign_update_lt_flip occ h12 (by simp [h1]), jwSign_update_gt occ h12 true]
          ring
        · rw [jwSign_update_gt occ h21 true, jwSign_update_lt_flip occ h21 (by simp [h2])]
          ring
      · simp [fAnnMulti, h1, h2, Ne.symm hm]
      · simp [fAnnMulti, h1, h2, hm]
      · simp [fAnnMulti, h1, h2]
    · ext occ
      simp only [Pi.add_apply, Pi.zero_apply]
      have hcomm : Function.update (Function.update occ m1 false) m2 false =
          Function.update (Function.update occ m2 false) m1 false :=
        Function.update_comm hm false false occ
      cases h1 : occ m1 <;> cases h2 : occ m2
      · simp [fDagMulti, h1, h2]
      · simp [fDagMulti, h1, h2, hm]
      · simp [fDagMulti, h1, h2, Ne.symm hm]
      · simp only [fDagMulti, h1, h2, Function.update_of_ne hm, Function.update_of_ne (Ne.symm hm),
          Bool.true_eq_false, ↓reduceIte, hcomm]
        rcases lt_or_gt_of_ne hm with h12 | h21
        · rw [jwSign_update_lt_flip occ h12 (by simp [h1]), jwSign_update_gt occ h12 false]
          ring
        · rw [jwSign_update_gt occ h21 false, jwSign_update_lt_flip occ h21 (by simp [h2])]
          ring

private lemma linFermiOp_acomm {N : ℕ} (u1 v1 u2 v2 : Fin N → ℂ) (ψ : MultiFermiFock N) :
    (linFermiAnn u1 (linFermiAnn u2 ψ + linFermiDag v2 ψ) +
       linFermiDag v1 (linFermiAnn u2 ψ + linFermiDag v2 ψ)) +
    (linFermiAnn u2 (linFermiAnn u1 ψ + linFermiDag v1 ψ) +
       linFermiDag v2 (linFermiAnn u1 ψ + linFermiDag v1 ψ)) =
      (∑ m : Fin N, (u1 m * v2 m + v1 m * u2 m)) • ψ := by
  have hAA : ∀ a b : Fin N → ℂ,
      linFermiAnn a (linFermiAnn b ψ) + linFermiAnn b (linFermiAnn a ψ) = 0 := by
    intro a b
    unfold linFermiAnn
    simp only [fAnnMulti_sum, fAnnMulti_smul, Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i => b j • a i • fAnnMulti j (fAnnMulti i ψ)), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_smul, smul_smul, mul_comm (b j) (a i), ← smul_add,
      (fAnnMulti_car_laws i j ψ).2.1, smul_zero]
  have hDD : ∀ a b : Fin N → ℂ,
      linFermiDag a (linFermiDag b ψ) + linFermiDag b (linFermiDag a ψ) = 0 := by
    intro a b
    unfold linFermiDag
    simp only [fDagMulti_sum, fDagMulti_smul, Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i => b j • a i • fDagMulti j (fDagMulti i ψ)), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_smul, smul_smul, mul_comm (b j) (a i), ← smul_add,
      (fAnnMulti_car_laws i j ψ).2.2, smul_zero]
  have hAD : ∀ a b : Fin N → ℂ,
      linFermiAnn a (linFermiDag b ψ) + linFermiDag b (linFermiAnn a ψ) =
        (∑ m : Fin N, a m * b m) • ψ := by
    intro a b
    unfold linFermiAnn linFermiDag
    simp only [fAnnMulti_sum, fAnnMulti_smul, fDagMulti_sum, fDagMulti_smul, Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i => b j • a i • fDagMulti j (fAnnMulti i ψ)), ← Finset.sum_add_distrib]
    have hinner : ∀ i : Fin N,
        (∑ j : Fin N, a i • b j • fAnnMulti i (fDagMulti j ψ) +
          ∑ j : Fin N, b j • a i • fDagMulti j (fAnnMulti i ψ)) = (a i * b i) • ψ := by
      intro i
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin N,
          (a i • b j • fAnnMulti i (fDagMulti j ψ) + b j • a i • fDagMulti j (fAnnMulti i ψ)) =
          if i = j then (a i * b i) • ψ else 0 := by
        intro j
        rw [smul_smul, smul_smul, mul_comm (b j) (a i), ← smul_add, (fAnnMulti_car_laws i j ψ).1]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner, ← Finset.sum_smul]
  have hexp : ∀ a b c d : Fin N → ℂ,
      linFermiAnn a (linFermiAnn c ψ + linFermiDag d ψ) +
        linFermiDag b (linFermiAnn c ψ + linFermiDag d ψ) =
      linFermiAnn a (linFermiAnn c ψ) + linFermiAnn a (linFermiDag d ψ) +
        (linFermiDag b (linFermiAnn c ψ) + linFermiDag b (linFermiDag d ψ)) := by
    intro a b c d
    unfold linFermiAnn linFermiDag
    simp only [fAnnMulti_add, fDagMulti_add, smul_add, Finset.sum_add_distrib]
  rw [hexp u1 v1 u2 v2, hexp u2 v2 u1 v1]
  have hre : (linFermiAnn u1 (linFermiAnn u2 ψ) + linFermiAnn u1 (linFermiDag v2 ψ) +
        (linFermiDag v1 (linFermiAnn u2 ψ) + linFermiDag v1 (linFermiDag v2 ψ))) +
      (linFermiAnn u2 (linFermiAnn u1 ψ) + linFermiAnn u2 (linFermiDag v1 ψ) +
        (linFermiDag v2 (linFermiAnn u1 ψ) + linFermiDag v2 (linFermiDag v1 ψ))) =
      (linFermiAnn u1 (linFermiAnn u2 ψ) + linFermiAnn u2 (linFermiAnn u1 ψ)) +
      (linFermiDag v1 (linFermiDag v2 ψ) + linFermiDag v2 (linFermiDag v1 ψ)) +
      (linFermiAnn u1 (linFermiDag v2 ψ) + linFermiDag v2 (linFermiAnn u1 ψ)) +
      (linFermiAnn u2 (linFermiDag v1 ψ) + linFermiDag v1 (linFermiAnn u2 ψ)) := by abel
  rw [hre, hAA u1 u2, hDD v1 v2, zero_add, zero_add, hAD u1 v2, hAD u2 v1, ← add_smul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => by ring

/-- Canonical bijection `(Fin 3 → Fin L) ≃ Fin (L * L * L)`. -/
def kIdx3 (L : ℕ) : (Fin 3 → Fin L) ≃ Fin (L * L * L) :=
  let e1 : (Fin 3 → Fin L) ≃ (Fin L × Fin L) × Fin L :=
    ⟨fun m => ((m 0, m 1), m 2), fun p => ![p.1.1, p.1.2, p.2],
      fun m => by ext a; fin_cases a <;> rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
  e1.trans ((finProdFinEquiv.prodCongr (Equiv.refl (Fin L))).trans finProdFinEquiv)

/-- Canonical bijection `((Fin 3 → Fin L) × Fin 2) ≃ Fin (L * L * L * 2)`. -/
def photonModeEquiv (L : ℕ) : ((Fin 3 → Fin L) × Fin 2) ≃ Fin (L * L * L * 2) :=
  ((kIdx3 L).prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv

/-- Canonical bijection `(Fin L × Fin 2 × Fin 2) ≃ Fin (L * 4)`. -/
def dirac1DModeEquiv (L : ℕ) : (Fin L × Fin 2 × Fin 2) ≃ Fin (L * 4) :=
  ((Equiv.refl (Fin L)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- Canonical bijection `((Fin 3 → Fin L) × Fin 2 × (Fin 2 × Fin 2)) ≃ Fin (L * L * L * 8)`. -/
def fccDiracModeEquiv (L : ℕ) :
    ((Fin 3 → Fin L) × Fin 2 × (Fin 2 × Fin 2)) ≃ Fin (L * L * L * 8) :=
  let eSpin : (Fin 2 × (Fin 2 × Fin 2)) ≃ Fin 8 :=
    ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans finProdFinEquiv
  ((kIdx3 L).prodCongr eSpin).trans finProdFinEquiv

/-- Wrong fermionic CAR `FCC12` `ttPol5` equal-time transverse photon anticommutator `{A_i(x), A_j(y)}_+`. -/
noncomputable def photonCAR3 (L : ℕ) (ω : (Fin 3 → Fin L) → ℝ) (x : Fin 3 → ℝ)
    (i j : Fin 5) : ℂ :=
  ((∑ p : Fin 2, Photon.ttPol5 p i * Photon.ttPol5 p j : ℚ) : ℂ) * deltaCAR3 L ω x

private noncomputable def photonModeCoeff (L : ℕ) (ω : (Fin 3 → Fin L) → ℝ) (x : Fin 3 → ℝ)
    (i : Fin 5) (mp : (Fin 3 → Fin L) × Fin 2) : ℂ :=
  ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
    if ω mp.1 = 0 then 0
    else ((1 / Real.sqrt (2 * ω mp.1) : ℝ) : ℂ) * (Photon.ttPol5 mp.2 i : ℂ) *
      Complex.exp (Complex.I * ((dot3R (kGrid3 L mp.1) x : ℝ) : ℂ))

/-- Multi-mode bosonic `FCC12` `ttPol5` photon Fock field operator `A_i(x)` on `MultiBosonFock`. -/
noncomputable def photonField3D_CCR (L : ℕ) (ω : (Fin 3 → Fin L) → ℝ) (x : Fin 3 → ℝ)
    (i : Fin 5) (ψ : MultiBosonFock ((Fin 3 → Fin L) × Fin 2)) :
    MultiBosonFock ((Fin 3 → Fin L) × Fin 2) :=
  linBosonAnn (photonModeCoeff L ω x i) ψ +
    linBosonDag (fun mp => star (photonModeCoeff L ω x i mp)) ψ

/-- Wrong fermionic multi-mode `FCC12` `ttPol5` photon Fock field operator `A_i(x)` on `MultiFermiFock`. -/
noncomputable def photonField3D_CAR (L : ℕ) (ω : (Fin 3 → Fin L) → ℝ) (x : Fin 3 → ℝ)
    (i : Fin 5) (ψ : MultiFermiFock (L * L * L * 2)) :
    MultiFermiFock (L * L * L * 2) :=
  linFermiAnn (fun idx => photonModeCoeff L ω x i ((photonModeEquiv L).symm idx)) ψ +
    linFermiDag (fun idx => star (photonModeCoeff L ω x i ((photonModeEquiv L).symm idx))) ψ

private lemma star_cexp_I_real (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [cexp_I_mul_real, cexp_neg_I_mul_real, Complex.star_def, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma cexp_int_mul_two_pi_I (n : ℤ) :
    Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
  Complex.exp_eq_one_iff.mpr ⟨n, rfl⟩

private lemma photonField_coeff_pair (L : ℕ) (hL : 0 < L) (ω : (Fin 3 → Fin L) → ℝ)
    (hω : ∀ m, 0 ≤ ω m) (x y : Fin 3 → ℝ) (i j : Fin 5) (mp : (Fin 3 → Fin L) × Fin 2) :
    (photonModeCoeff L ω x i mp * star (photonModeCoeff L ω y j mp) : ℂ) =
      ((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) *
        (if ω mp.1 = 0 then 0
        else ((1 / (2 * ω mp.1) : ℝ) : ℂ) *
          ((Photon.ttPol5 mp.2 i * Photon.ttPol5 mp.2 j : ℚ) : ℂ) *
          Complex.exp (Complex.I * ((dot3R (kGrid3 L mp.1) (x - y) : ℝ) : ℂ))) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  have hL_sq : ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
      ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) = ((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hL_pos.le]
  have hL_star : star ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) =
      ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  unfold photonModeCoeff
  by_cases h0 : ω mp.1 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hω_pos : 0 < ω mp.1 := lt_of_le_of_ne (hω mp.1) (Ne.symm h0)
    have h2ω_sq : ((1 / Real.sqrt (2 * ω mp.1) : ℝ) : ℂ) *
        ((1 / Real.sqrt (2 * ω mp.1) : ℝ) : ℂ) = ((1 / (2 * ω mp.1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by linarith)]
    have hdot : dot3R (kGrid3 L mp.1) x - dot3R (kGrid3 L mp.1) y =
        dot3R (kGrid3 L mp.1) (x - y) := by
      simp [dot3R, Fin.sum_univ_three]; ring
    have hexp : Complex.exp (Complex.I * ((dot3R (kGrid3 L mp.1) x : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((dot3R (kGrid3 L mp.1) y : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((dot3R (kGrid3 L mp.1) (x - y) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← hdot]
      congr 1
      push_cast; ring
    simp only [star_mul', hL_star, star_cexp_I_real]
    simp only [Complex.star_def, Complex.conj_ofReal, map_ratCast]
    calc ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
            (((1 / Real.sqrt (2 * ω mp.1) : ℝ) : ℂ) * (Photon.ttPol5 mp.2 i : ℂ) *
              Complex.exp (Complex.I * ((dot3R (kGrid3 L mp.1) x : ℝ) : ℂ))) *
          (((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
            (((1 / Real.sqrt (2 * ω mp.1) : ℝ) : ℂ) * (Photon.ttPol5 mp.2 j : ℂ) *
              Complex.exp (-Complex.I * ((dot3R (kGrid3 L mp.1) y : ℝ) : ℂ))))
        = (((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
            ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ)) *
          ((((1 / Real.sqrt (2 * ω mp.1) : ℝ) : ℂ) *
            ((1 / Real.sqrt (2 * ω mp.1) : ℝ) : ℂ)) *
            ((Photon.ttPol5 mp.2 i : ℂ) * (Photon.ttPol5 mp.2 j : ℂ)) *
            (Complex.exp (Complex.I * ((dot3R (kGrid3 L mp.1) x : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((dot3R (kGrid3 L mp.1) y : ℝ) : ℂ)))) := by ring
      _ = ((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) *
            (((1 / (2 * ω mp.1) : ℝ) : ℂ) *
              ((Photon.ttPol5 mp.2 i * Photon.ttPol5 mp.2 j : ℚ) : ℂ) *
              Complex.exp (Complex.I * ((dot3R (kGrid3 L mp.1) (x - y) : ℝ) : ℂ))) := by
          rw [hL_sq, h2ω_sq, hexp]; push_cast; ring

theorem photonField3D_derivations (L : ℕ) (hL : 0 < L) (ω : (Fin 3 → Fin L) → ℝ)
    (hω : ∀ m, 0 ≤ ω m) (x y : Fin 3 → ℝ) (i j : Fin 5) :
    (∀ ψ : MultiBosonFock ((Fin 3 → Fin L) × Fin 2),
      photonField3D_CCR L ω x i (photonField3D_CCR L ω y j ψ) -
        photonField3D_CCR L ω y j (photonField3D_CCR L ω x i ψ) =
      photonCCR3 L ω (x - y) i j • ψ) ∧
    (∀ ψ : MultiFermiFock (L * L * L * 2),
      photonField3D_CAR L ω x i (photonField3D_CAR L ω y j ψ) +
        photonField3D_CAR L ω y j (photonField3D_CAR L ω x i ψ) =
      photonCAR3 L ω (x - y) i j • ψ) := by
  have hsum_eq : ∀ s : ℤ, (hs : s = 1 ∨ s = -1) →
      (∑ mp : (Fin 3 → Fin L) × Fin 2,
        (photonModeCoeff L ω x i mp * star (photonModeCoeff L ω y j mp) +
         (s : ℂ) * (star (photonModeCoeff L ω x i mp) * photonModeCoeff L ω y j mp))) =
      ((∑ p : Fin 2, Photon.ttPol5 p i * Photon.ttPol5 p j : ℚ) : ℂ) *
        (((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) * ∑ m : Fin 3 → Fin L,
          if ω m = 0 then 0
          else ((1 / (2 * ω m) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((dot3R (kGrid3 L m) (x - y) : ℝ) : ℂ)) +
              (s : ℂ) * Complex.exp (-Complex.I * ((dot3R (kGrid3 L m) (x - y) : ℝ) : ℂ)))) := by
    intro s hs
    have hswap : ∀ mp : (Fin 3 → Fin L) × Fin 2,
        star (photonModeCoeff L ω x i mp) * photonModeCoeff L ω y j mp =
          ((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) *
            (if ω mp.1 = 0 then 0
            else ((1 / (2 * ω mp.1) : ℝ) : ℂ) *
              ((Photon.ttPol5 mp.2 i * Photon.ttPol5 mp.2 j : ℚ) : ℂ) *
              Complex.exp (-Complex.I * ((dot3R (kGrid3 L mp.1) (x - y) : ℝ) : ℂ))) := by
      intro mp
      have h1 := photonField_coeff_pair L hL ω hω y x j i mp
      have hst : star (photonModeCoeff L ω x i mp) * photonModeCoeff L ω y j mp =
          photonModeCoeff L ω y j mp * star (photonModeCoeff L ω x i mp) := mul_comm _ _
      rw [hst, h1]
      by_cases h0 : ω mp.1 = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hdot : dot3R (kGrid3 L mp.1) (y - x) = -(dot3R (kGrid3 L mp.1) (x - y)) := by
          simp [dot3R, Fin.sum_univ_three]; ring
        rw [hdot]
        congr 1
        congr 1
        · congr 1
          push_cast; ring
        · congr 1
          push_cast; ring
    simp_rw [photonField_coeff_pair L hL ω hω x y i j, hswap, Fintype.sum_prod_type]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h0 : ω m = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hfactor : ∀ p : Fin 2,
          ((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) * (((1 / (2 * ω m) : ℝ) : ℂ) *
            ((Photon.ttPol5 p i * Photon.ttPol5 p j : ℚ) : ℂ) *
            Complex.exp (Complex.I * ((dot3R (kGrid3 L m) (x - y) : ℝ) : ℂ))) +
          (s : ℂ) * (((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) * (((1 / (2 * ω m) : ℝ) : ℂ) *
            ((Photon.ttPol5 p i * Photon.ttPol5 p j : ℚ) : ℂ) *
            Complex.exp (-Complex.I * ((dot3R (kGrid3 L m) (x - y) : ℝ) : ℂ)))) =
          ((Photon.ttPol5 p i * Photon.ttPol5 p j : ℚ) : ℂ) *
            (((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) * (((1 / (2 * ω m) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((dot3R (kGrid3 L m) (x - y) : ℝ) : ℂ)) +
                (s : ℂ) * Complex.exp (-Complex.I * ((dot3R (kGrid3 L m) (x - y) : ℝ) : ℂ))))) := by
        intro p; ring
      have hsum_p : (∑ p : Fin 2,
          (((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) * (((1 / (2 * ω m) : ℝ) : ℂ) *
            ((Photon.ttPol5 p i * Photon.ttPol5 p j : ℚ) : ℂ) *
            Complex.exp (Complex.I * ((dot3R (kGrid3 L m) (x - y) : ℝ) : ℂ))) +
          (s : ℂ) * (((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) * (((1 / (2 * ω m) : ℝ) : ℂ) *
            ((Photon.ttPol5 p i * Photon.ttPol5 p j : ℚ) : ℂ) *
            Complex.exp (-Complex.I * ((dot3R (kGrid3 L m) (x - y) : ℝ) : ℂ)))))) =
          (∑ p : Fin 2, ((Photon.ttPol5 p i * Photon.ttPol5 p j : ℚ) : ℂ)) *
            (((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) * (((1 / (2 * ω m) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((dot3R (kGrid3 L m) (x - y) : ℝ) : ℂ)) +
                (s : ℂ) * Complex.exp (-Complex.I * ((dot3R (kGrid3 L m) (x - y) : ℝ) : ℂ))))) := by
        simp_rw [hfactor, ← Finset.sum_mul]
      rw [hsum_p, Rat.cast_sum]
  constructor
  · intro ψ
    unfold photonField3D_CCR
    rw [linBosonOp_comm]
    have hm := hsum_eq (-1) (Or.inr rfl)
    congr 1
    calc ∑ mp : (Fin 3 → Fin L) × Fin 2,
          (photonModeCoeff L ω x i mp * star (photonModeCoeff L ω y j mp) -
           star (photonModeCoeff L ω x i mp) * photonModeCoeff L ω y j mp)
        = ∑ mp : (Fin 3 → Fin L) × Fin 2,
            (photonModeCoeff L ω x i mp * star (photonModeCoeff L ω y j mp) +
             ((-1 : ℤ) : ℂ) * (star (photonModeCoeff L ω x i mp) * photonModeCoeff L ω y j mp)) := by
          refine Finset.sum_congr rfl fun mp _ => by norm_num; ring
      _ = photonCCR3 L ω (x - y) i j := by
          rw [hm]
          unfold photonCCR3 deltaCCR3
          congr 1; congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> [rfl; (push_cast; ring)]
  · intro ψ
    unfold photonField3D_CAR
    rw [linFermiOp_acomm]
    have hre := Equiv.sum_comp (photonModeEquiv L) (fun idx =>
      photonModeCoeff L ω x i ((photonModeEquiv L).symm idx) *
        star (photonModeCoeff L ω y j ((photonModeEquiv L).symm idx)) +
      star (photonModeCoeff L ω x i ((photonModeEquiv L).symm idx)) *
        photonModeCoeff L ω y j ((photonModeEquiv L).symm idx))
    simp only [Equiv.symm_apply_apply] at hre
    have hm := hsum_eq 1 (Or.inl rfl)
    congr 1
    rw [← hre]
    calc ∑ mp : (Fin 3 → Fin L) × Fin 2,
          (photonModeCoeff L ω x i mp * star (photonModeCoeff L ω y j mp) +
           star (photonModeCoeff L ω x i mp) * photonModeCoeff L ω y j mp)
        = ∑ mp : (Fin 3 → Fin L) × Fin 2,
            (photonModeCoeff L ω x i mp * star (photonModeCoeff L ω y j mp) +
             ((1 : ℤ) : ℂ) * (star (photonModeCoeff L ω x i mp) * photonModeCoeff L ω y j mp)) := by
          refine Finset.sum_congr rfl fun mp _ => by norm_num
      _ = photonCAR3 L ω (x - y) i j := by
          rw [hm]
          unfold photonCAR3 deltaCAR3
          congr 1; congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> [rfl; (push_cast; ring)]

private lemma cexp_kGrid1_sub (L : ℕ) (hL : 0 < L) (j x y : Fin L) :
    Complex.exp (Complex.I * ((kGrid1 L j * (x.val : ℝ) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((kGrid1 L j * (y.val : ℝ) : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((kGrid1 L j * ((x - y).val : ℝ) : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  have hvZ := Fin.intCast_val_sub_eq_sub_add_ite x y
  have hv : ((x - y).val : ℝ) = (x.val : ℝ) - (y.val : ℝ) + if y ≤ x then 0 else (L : ℝ) := by
    have hvR := congrArg (Int.cast : ℤ → ℝ) hvZ
    simpa using hvR
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  split_ifs at hv with hyx
  · rw [add_zero] at hv
    congr 1; rw [hv]; push_cast; ring
  · have hdiff : Complex.I * ((kGrid1 L j * (x.val : ℝ) : ℝ) : ℂ) +
        -Complex.I * ((kGrid1 L j * (y.val : ℝ) : ℝ) : ℂ) =
        ((-(j.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          Complex.I * ((kGrid1 L j * ((x - y).val : ℝ) : ℝ) : ℂ) := by
      rw [hv, kGrid1]
      push_cast
      field_simp [hLne]
      ring
    rw [hdiff, Complex.exp_add, cexp_int_mul_two_pi_I, one_mul]

private lemma cexp_kGrid3_sub (L : ℕ) (hL : 0 < L) (k x y : Fin 3 → Fin L) :
    Complex.exp (Complex.I * ((∑ a : Fin 3, kGrid3 L k a * ((x a).val : ℝ) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((∑ a : Fin 3, kGrid3 L k a * ((y a).val : ℝ) : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((∑ a : Fin 3, kGrid3 L k a * (((x - y) a).val : ℝ) : ℝ) : ℂ)) := by
  have hk_eq : ∀ a : Fin 3, kGrid3 L k a = kGrid1 L (k a) := fun _ => rfl
  simp_rw [Fin.sum_univ_three, hk_eq, Complex.ofReal_add, mul_add, Complex.exp_add, Pi.sub_apply]
  rw [show ∀ a b c d e f : ℂ, (a * b * c) * (d * e * f) = (a * d) * (b * e) * (c * f) by
      intro a b c d e f; ring,
    cexp_kGrid1_sub L hL (k 0) (x 0) (y 0),
    cexp_kGrid1_sub L hL (k 1) (x 1) (y 1),
    cexp_kGrid1_sub L hL (k 2) (x 2) (y 2)]

private noncomputable def dirac1D_uCoeff (L : ℕ) (m : ℝ) (x : Fin L) (a : Fin 2)
    (jpc : Fin L × Fin 2 × Fin 2) : ℂ :=
  if jpc.2.1 = 0 then
    ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((kGrid1 L jpc.1 * (x.val : ℝ) : ℝ) : ℂ)) *
      dirac1DProjP m (kGrid1 L jpc.1) a jpc.2.2
  else 0

private noncomputable def dirac1D_vCoeff (L : ℕ) (hL : 0 < L) (m : ℝ) (x : Fin L) (a : Fin 2)
    (jpc : Fin L × Fin 2 × Fin 2) : ℂ :=
  if jpc.2.1 = 1 then
    ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((kGrid1 L jpc.1 * (x.val : ℝ) : ℝ) : ℂ)) *
      dirac1DProjM m (kGrid1 L (negFinEquiv L hL jpc.1)) a jpc.2.2
  else 0

/-- Multi-mode fermionic `1+1D` Dirac field `ψ(x)_a` and `ψ†(y)_b` on `MultiFermiFock (L * 4)`. -/
noncomputable def dirac1DField_CAR (L : ℕ) (hL : 0 < L) (m : ℝ) (x : Fin L) (a : Fin 2)
    (ψ : MultiFermiFock (L * 4)) : MultiFermiFock (L * 4) :=
  linFermiAnn (fun idx => dirac1D_uCoeff L m x a ((dirac1DModeEquiv L).symm idx)) ψ +
    linFermiDag (fun idx => dirac1D_vCoeff L hL m x a ((dirac1DModeEquiv L).symm idx)) ψ

noncomputable def dirac1DFieldDag_CAR (L : ℕ) (hL : 0 < L) (m : ℝ) (y : Fin L) (b : Fin 2)
    (ψ : MultiFermiFock (L * 4)) : MultiFermiFock (L * 4) :=
  linFermiAnn (fun idx => star (dirac1D_vCoeff L hL m y b ((dirac1DModeEquiv L).symm idx))) ψ +
    linFermiDag (fun idx => star (dirac1D_uCoeff L m y b ((dirac1DModeEquiv L).symm idx))) ψ

/-- Wrong positive-norm bosonic `1+1D` Dirac field `ψ(x)_a` and `ψ†(y)_b` on `MultiBosonFock`. -/
noncomputable def dirac1DField_CCR (L : ℕ) (hL : 0 < L) (m : ℝ) (x : Fin L) (a : Fin 2)
    (ψ : MultiBosonFock (Fin L × Fin 2 × Fin 2)) : MultiBosonFock (Fin L × Fin 2 × Fin 2) :=
  linBosonAnn (dirac1D_uCoeff L m x a) ψ + linBosonDag (dirac1D_vCoeff L hL m x a) ψ

noncomputable def dirac1DFieldDag_CCR (L : ℕ) (hL : 0 < L) (m : ℝ) (y : Fin L) (b : Fin 2)
    (ψ : MultiBosonFock (Fin L × Fin 2 × Fin 2)) : MultiBosonFock (Fin L × Fin 2 × Fin 2) :=
  linBosonAnn (fun jpc => star (dirac1D_vCoeff L hL m y b jpc)) ψ +
    linBosonDag (fun jpc => star (dirac1D_uCoeff L m y b jpc)) ψ

private lemma dirac1DField_coeff_sums (L : ℕ) (hL : 0 < L) (m : ℝ) (hm : m ≠ 0)
    (x y : Fin L) (a b : Fin 2) :
    (∑ jpc : Fin L × Fin 2 × Fin 2,
      dirac1D_uCoeff L m x a jpc * star (dirac1D_uCoeff L m y b jpc)) =
      ((1 / (L : ℝ) : ℝ) : ℂ) * ∑ j : Fin L,
        Complex.exp (Complex.I * ((kGrid1 L j * ((x - y).val : ℝ) : ℝ) : ℂ)) *
          dirac1DProjP m (kGrid1 L j) a b ∧
    (∑ jpc : Fin L × Fin 2 × Fin 2,
      dirac1D_vCoeff L hL m x a jpc * star (dirac1D_vCoeff L hL m y b jpc)) =
      ((1 / (L : ℝ) : ℝ) : ℂ) * ∑ j : Fin L,
        Complex.exp (Complex.I * ((kGrid1 L j * ((x - y).val : ℝ) : ℝ) : ℂ)) *
          dirac1DProjM m (kGrid1 L j) a b := by
  have hL_sq : ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) =
      ((1 / (L : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg L)]
  have hL_star : star ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) = ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  constructor
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [dirac1D_uCoeff, Fin.isValue, ↓reduceIte,
      show ((1 : Fin 2) = 0) = False from by decide, mul_zero, star_zero,
      Finset.sum_const_zero, add_zero]
    have hsp := dirac1DProj_spectral_laws m (kGrid1 L j) hm
    have hP_proj : ∑ c : Fin 2, dirac1DProjP m (kGrid1 L j) a c *
        star (dirac1DProjP m (kGrid1 L j) b c) = dirac1DProjP m (kGrid1 L j) a b := by
      have hconj : ∀ c : Fin 2, star (dirac1DProjP m (kGrid1 L j) b c) =
          dirac1DProjP m (kGrid1 L j) c b := fun c => by
        have h := congrFun (congrFun hsp.2.1 c) b
        simpa [Matrix.conjTranspose_apply] using h
      simp_rw [hconj]
      change (dirac1DProjP m (kGrid1 L j) * dirac1DProjP m (kGrid1 L j)) a b =
        dirac1DProjP m (kGrid1 L j) a b
      rw [hsp.2.2.2.2.2.1]
    simp only [star_mul', hL_star, star_cexp_I_real]
    refine (Finset.sum_congr rfl fun c _ => show _ =
        (((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((kGrid1 L j * (x.val : ℝ) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((kGrid1 L j * (y.val : ℝ) : ℝ) : ℂ)))) *
          (dirac1DProjP m (kGrid1 L j) a c * star (dirac1DProjP m (kGrid1 L j) b c)) by ring).trans ?_
    rw [← Finset.mul_sum, hL_sq, cexp_kGrid1_sub L hL j x y, hP_proj, mul_assoc]
  · rw [Fintype.sum_prod_type]
    have hcollapse : ∀ j : Fin L,
        (∑ pc : Fin 2 × Fin 2, dirac1D_vCoeff L hL m x a (j, pc) *
          star (dirac1D_vCoeff L hL m y b (j, pc))) =
        ∑ c : Fin 2,
          ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((kGrid1 L j * (x.val : ℝ) : ℝ) : ℂ)) *
            dirac1DProjM m (kGrid1 L (negFinEquiv L hL j)) a c *
          star (((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((kGrid1 L j * (y.val : ℝ) : ℝ) : ℂ)) *
            dirac1DProjM m (kGrid1 L (negFinEquiv L hL j)) b c) := by
      intro j
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [dirac1D_vCoeff, Fin.isValue, show ((0 : Fin 2) = 1) = False from by decide,
        ↓reduceIte, zero_mul, star_zero, Finset.sum_const_zero, zero_add]
    simp_rw [hcollapse]
    have hcomp : ∀ j : Fin L,
        (∑ c : Fin 2,
          ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((kGrid1 L j * (x.val : ℝ) : ℝ) : ℂ)) *
            dirac1DProjM m (kGrid1 L (negFinEquiv L hL j)) a c *
          star (((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((kGrid1 L j * (y.val : ℝ) : ℝ) : ℂ)) *
            dirac1DProjM m (kGrid1 L (negFinEquiv L hL j)) b c)) =
        ((1 / (L : ℝ) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((kGrid1 L (negFinEquiv L hL j) * ((x - y).val : ℝ) : ℝ) : ℂ)) *
            dirac1DProjM m (kGrid1 L (negFinEquiv L hL j)) a b) := by
      intro j
      set j' := negFinEquiv L hL j
      have hsp := dirac1DProj_spectral_laws m (kGrid1 L j') hm
      have hM_proj : ∑ c : Fin 2, dirac1DProjM m (kGrid1 L j') a c *
          star (dirac1DProjM m (kGrid1 L j') b c) = dirac1DProjM m (kGrid1 L j') a b := by
        have hconj : ∀ c : Fin 2, star (dirac1DProjM m (kGrid1 L j') b c) =
            dirac1DProjM m (kGrid1 L j') c b := fun c => by
          have h := congrFun (congrFun hsp.2.2.1 c) b
          simpa [Matrix.conjTranspose_apply] using h
        simp_rw [hconj]
        change (dirac1DProjM m (kGrid1 L j') * dirac1DProjM m (kGrid1 L j')) a b =
          dirac1DProjM m (kGrid1 L j') a b
        rw [hsp.2.2.2.2.2.2.1]
      have hneg_exp : ∀ z : Fin L,
          Complex.exp (-Complex.I * ((kGrid1 L j * (z.val : ℝ) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((kGrid1 L j' * (z.val : ℝ) : ℝ) : ℂ)) := by
        intro z
        have hval : (j'.val : ℝ) = if j.val = 0 then 0 else (L : ℝ) - (j.val : ℝ) := by
          dsimp only [j', negFinEquiv, Equiv.coe_fn_mk]
          split_ifs with hz
          · simp [hz]
          · have hlt : L - j.val < L := by have := j.isLt; omega
            rw [Nat.mod_eq_of_lt hlt, Nat.cast_sub j.isLt.le]
        by_cases hz : j.val = 0
        · simp [kGrid1, hval, hz]
        · have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
          have hsplit : Complex.I * ((kGrid1 L j' * (z.val : ℝ) : ℝ) : ℂ) =
              ((z.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
                (-Complex.I * ((kGrid1 L j * (z.val : ℝ) : ℝ) : ℂ)) := by
            rw [kGrid1, kGrid1, hval]
            simp only [hz, ↓reduceIte]
            push_cast
            field_simp [hLne]
            ring
          rw [hsplit, Complex.exp_add, cexp_int_mul_two_pi_I, one_mul]
      have hstar_exp : star (Complex.exp (-Complex.I * ((kGrid1 L j * (y.val : ℝ) : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * ((kGrid1 L j' * (y.val : ℝ) : ℝ) : ℂ)) := by
        rw [hneg_exp y, star_cexp_I_real]
      simp only [star_mul', hL_star, hstar_exp]
      rw [hneg_exp x]
      refine (Finset.sum_congr rfl fun c _ => show _ =
          (((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((kGrid1 L j' * (x.val : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((kGrid1 L j' * (y.val : ℝ) : ℝ) : ℂ)))) *
            (dirac1DProjM m (kGrid1 L j') a c * star (dirac1DProjM m (kGrid1 L j') b c)) by ring).trans ?_
      rw [← Finset.mul_sum, hL_sq, cexp_kGrid1_sub L hL j' x y, hM_proj, mul_assoc]
    simp_rw [hcomp]
    rw [Equiv.sum_comp (negFinEquiv L hL) (fun j => ((1 / (L : ℝ) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((kGrid1 L j * ((x - y).val : ℝ) : ℝ) : ℂ)) *
        dirac1DProjM m (kGrid1 L j) a b)), Finset.mul_sum]

/-- **Derived `1+1D` Dirac Equal-Time Field Anticommutator / Commutator (`CQ Blocker 1`):**
Derives `dirac1D_CAR_t0` from `P_+ + P_- = I_2` and `dirac1D_CCR_t0` from `P_+ - P_- = H / ω`
directly on multi-mode Fock field operators. -/
theorem dirac1DField_derivations (L : ℕ) (hL : 0 < L) (m : ℝ) (hm : m ≠ 0)
    (x y : Fin L) (a b : Fin 2) :
    (∀ ψ : MultiFermiFock (L * 4),
      dirac1DField_CAR L hL m x a (dirac1DFieldDag_CAR L hL m y b ψ) +
        dirac1DFieldDag_CAR L hL m y b (dirac1DField_CAR L hL m x a ψ) =
      dirac1D_CAR_t0 L (x - y) a b • ψ) ∧
    (∀ ψ : MultiBosonFock (Fin L × Fin 2 × Fin 2),
      dirac1DField_CCR L hL m x a (dirac1DFieldDag_CCR L hL m y b ψ) -
        dirac1DFieldDag_CCR L hL m y b (dirac1DField_CCR L hL m x a ψ) =
      dirac1D_CCR_t0 L m (x - y) a b • ψ) := by
  obtain ⟨hu, hv⟩ := dirac1DField_coeff_sums L hL m hm x y a b
  constructor
  · intro ψ
    unfold dirac1DField_CAR dirac1DFieldDag_CAR
    rw [linFermiOp_acomm]
    have hre := Equiv.sum_comp (dirac1DModeEquiv L) (fun idx =>
      dirac1D_uCoeff L m x a ((dirac1DModeEquiv L).symm idx) *
        star (dirac1D_uCoeff L m y b ((dirac1DModeEquiv L).symm idx)) +
      dirac1D_vCoeff L hL m x a ((dirac1DModeEquiv L).symm idx) *
        star (dirac1D_vCoeff L hL m y b ((dirac1DModeEquiv L).symm idx)))
    simp only [Equiv.symm_apply_apply] at hre
    congr 1
    rw [← hre, Finset.sum_add_distrib, hu, hv, ← mul_add, ← Finset.sum_add_distrib]
    unfold dirac1D_CAR_t0
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hadd := (dirac1DProj_spectral_laws m (kGrid1 L j) hm).2.2.2.1
    have hadd_ab := congrFun (congrFun hadd a) b
    simp only [Matrix.add_apply] at hadd_ab
    rw [← mul_add, hadd_ab]
  · intro ψ
    unfold dirac1DField_CCR dirac1DFieldDag_CCR
    rw [linBosonOp_comm]
    congr 1
    rw [Finset.sum_sub_distrib, hu, hv, ← mul_sub, ← Finset.sum_sub_distrib]
    unfold dirac1D_CCR_t0
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub := (dirac1DProj_spectral_laws m (kGrid1 L j) hm).2.2.2.2.1
    have hsub_ab := congrFun (congrFun hsub a) b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hsub_ab
    rw [← mul_sub, hsub_ab]
    ring

private noncomputable def fccDirac_uCoeff (L : ℕ) (r4 m : ℝ) (x : Fin 3 → Fin L)
    (a : Fin 2 × Fin 2) (kpc : (Fin 3 → Fin L) × Fin 2 × (Fin 2 × Fin 2)) : ℂ :=
  if kpc.2.1 = 0 then
    ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((∑ i : Fin 3, kGrid3 L kpc.1 i * ((x i).val : ℝ) : ℝ) : ℂ)) *
      fccProjP r4 m (kGrid3 L kpc.1) a kpc.2.2
  else 0

private noncomputable def fccDirac_vCoeff (L : ℕ) (hL : 0 < L) (r4 m : ℝ) (x : Fin 3 → Fin L)
    (a : Fin 2 × Fin 2) (kpc : (Fin 3 → Fin L) × Fin 2 × (Fin 2 × Fin 2)) : ℂ :=
  if kpc.2.1 = 1 then
    ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((∑ i : Fin 3, kGrid3 L kpc.1 i * ((x i).val : ℝ) : ℝ) : ℂ)) *
      fccProjM r4 m (kGrid3 L (negFin3Equiv L hL kpc.1)) a kpc.2.2
  else 0

/-- Multi-mode fermionic `3+1D` `FCC` Dirac field `ψ(x)_a` and `ψ†(y)_b` built from `fccProjP/M`. -/
noncomputable def fccDiracField_CAR (L : ℕ) (hL : 0 < L) (r4 m : ℝ) (x : Fin 3 → Fin L)
    (a : Fin 2 × Fin 2) (ψ : MultiFermiFock (L * L * L * 8)) : MultiFermiFock (L * L * L * 8) :=
  linFermiAnn (fun idx => fccDirac_uCoeff L r4 m x a ((fccDiracModeEquiv L).symm idx)) ψ +
    linFermiDag (fun idx => fccDirac_vCoeff L hL r4 m x a ((fccDiracModeEquiv L).symm idx)) ψ

noncomputable def fccDiracFieldDag_CAR (L : ℕ) (hL : 0 < L) (r4 m : ℝ) (y : Fin 3 → Fin L)
    (b : Fin 2 × Fin 2) (ψ : MultiFermiFock (L * L * L * 8)) : MultiFermiFock (L * L * L * 8) :=
  linFermiAnn (fun idx => star (fccDirac_vCoeff L hL r4 m y b ((fccDiracModeEquiv L).symm idx))) ψ +
    linFermiDag (fun idx => star (fccDirac_uCoeff L r4 m y b ((fccDiracModeEquiv L).symm idx))) ψ

/-- Wrong positive-norm bosonic `3+1D` `FCC` Dirac field `ψ(x)_a` and `ψ†(y)_b` on `MultiBosonFock`. -/
noncomputable def fccDiracField_CCR (L : ℕ) (hL : 0 < L) (r4 m : ℝ) (x : Fin 3 → Fin L)
    (a : Fin 2 × Fin 2) (ψ : MultiBosonFock ((Fin 3 → Fin L) × Fin 2 × (Fin 2 × Fin 2))) :
    MultiBosonFock ((Fin 3 → Fin L) × Fin 2 × (Fin 2 × Fin 2)) :=
  linBosonAnn (fccDirac_uCoeff L r4 m x a) ψ + linBosonDag (fccDirac_vCoeff L hL r4 m x a) ψ

noncomputable def fccDiracFieldDag_CCR (L : ℕ) (hL : 0 < L) (r4 m : ℝ) (y : Fin 3 → Fin L)
    (b : Fin 2 × Fin 2) (ψ : MultiBosonFock ((Fin 3 → Fin L) × Fin 2 × (Fin 2 × Fin 2))) :
    MultiBosonFock ((Fin 3 → Fin L) × Fin 2 × (Fin 2 × Fin 2)) :=
  linBosonAnn (fun kpc => star (fccDirac_vCoeff L hL r4 m y b kpc)) ψ +
    linBosonDag (fun kpc => star (fccDirac_uCoeff L r4 m y b kpc)) ψ

private lemma fccDiracField_coeff_sums (L : ℕ) (hL : 0 < L) (r4 m : ℝ) (hr4 : 0 ≤ r4) (hm : 0 < m)
    (x y : Fin 3 → Fin L) (a b : Fin 2 × Fin 2) :
    (∑ kpc : (Fin 3 → Fin L) × Fin 2 × (Fin 2 × Fin 2),
      fccDirac_uCoeff L r4 m x a kpc * star (fccDirac_uCoeff L r4 m y b kpc)) =
      ((1 / (L : ℝ) ^ 3 : ℝ) : ℂ) * ∑ k : Fin 3 → Fin L,
        Complex.exp (Complex.I * ((∑ i : Fin 3, kGrid3 L k i * (((x - y) i).val : ℝ) : ℝ) : ℂ)) *
          fccProjP r4 m (kGrid3 L k) a b ∧
    (∑ kpc : (Fin 3 → Fin L) × Fin 2 × (Fin 2 × Fin 2),
      fccDirac_vCoeff L hL r4 m x a kpc * star (fccDirac_vCoeff L hL r4 m y b kpc)) =
      ((1 / (L : ℝ) ^ 3 : ℝ) : ℂ) * ∑ k : Fin 3 → Fin L,
        Complex.exp (Complex.I * ((∑ i : Fin 3, kGrid3 L k i * (((x - y) i).val : ℝ) : ℝ) : ℂ)) *
          fccProjM r4 m (kGrid3 L k) a b := by
  have hL_pos : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  have hL_sq : ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
      ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) = ((1 / (L : ℝ) ^ 3 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hL_pos.le]
  have hL_star : star ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) =
      ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  constructor
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [fccDirac_uCoeff, Fin.isValue, ↓reduceIte,
      show ((1 : Fin 2) = 0) = False from by decide, mul_zero, star_zero,
      Finset.sum_const_zero, add_zero]
    have hsp := fccProj_spectral_laws r4 m hr4 hm (kGrid3 L k)
    have hP_proj : ∑ c : Fin 2 × Fin 2, fccProjP r4 m (kGrid3 L k) a c *
        star (fccProjP r4 m (kGrid3 L k) b c) = fccProjP r4 m (kGrid3 L k) a b := by
      have hconj : ∀ c : Fin 2 × Fin 2, star (fccProjP r4 m (kGrid3 L k) b c) =
          fccProjP r4 m (kGrid3 L k) c b := fun c => by
        have h := congrFun (congrFun hsp.2.1 c) b
        simpa [Matrix.conjTranspose_apply] using h
      simp_rw [hconj]
      change (fccProjP r4 m (kGrid3 L k) * fccProjP r4 m (kGrid3 L k)) a b =
        fccProjP r4 m (kGrid3 L k) a b
      rw [hsp.2.2.2.2.2.1]
    simp only [star_mul', hL_star, star_cexp_I_real]
    refine (Finset.sum_congr rfl fun c _ => show _ =
        (((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
          ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((∑ i : Fin 3, kGrid3 L k i * ((x i).val : ℝ) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((∑ i : Fin 3, kGrid3 L k i * ((y i).val : ℝ) : ℝ) : ℂ)))) *
          (fccProjP r4 m (kGrid3 L k) a c * star (fccProjP r4 m (kGrid3 L k) b c)) by ring).trans ?_
    rw [← Finset.mul_sum, hL_sq, cexp_kGrid3_sub L hL k x y, hP_proj, mul_assoc]
  · rw [Fintype.sum_prod_type]
    have hcollapse : ∀ k : Fin 3 → Fin L,
        (∑ pc : Fin 2 × (Fin 2 × Fin 2), fccDirac_vCoeff L hL r4 m x a (k, pc) *
          star (fccDirac_vCoeff L hL r4 m y b (k, pc))) =
        ∑ c : Fin 2 × Fin 2,
          ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((∑ i : Fin 3, kGrid3 L k i * ((x i).val : ℝ) : ℝ) : ℂ)) *
            fccProjM r4 m (kGrid3 L (negFin3Equiv L hL k)) a c *
          star (((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((∑ i : Fin 3, kGrid3 L k i * ((y i).val : ℝ) : ℝ) : ℂ)) *
            fccProjM r4 m (kGrid3 L (negFin3Equiv L hL k)) b c) := by
      intro k
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [fccDirac_vCoeff, Fin.isValue, show ((0 : Fin 2) = 1) = False from by decide,
        ↓reduceIte, zero_mul, star_zero, Finset.sum_const_zero, zero_add]
    simp_rw [hcollapse]
    have hcomp : ∀ k : Fin 3 → Fin L,
        (∑ c : Fin 2 × Fin 2,
          ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((∑ i : Fin 3, kGrid3 L k i * ((x i).val : ℝ) : ℝ) : ℂ)) *
            fccProjM r4 m (kGrid3 L (negFin3Equiv L hL k)) a c *
          star (((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((∑ i : Fin 3, kGrid3 L k i * ((y i).val : ℝ) : ℝ) : ℂ)) *
            fccProjM r4 m (kGrid3 L (negFin3Equiv L hL k)) b c)) =
        ((1 / (L : ℝ) ^ 3 : ℝ) : ℂ) *
          (Complex.exp (Complex.I *
              ((∑ i : Fin 3, kGrid3 L (negFin3Equiv L hL k) i * (((x - y) i).val : ℝ) : ℝ) : ℂ)) *
            fccProjM r4 m (kGrid3 L (negFin3Equiv L hL k)) a b) := by
      intro k
      set k' := negFin3Equiv L hL k
      have hsp := fccProj_spectral_laws r4 m hr4 hm (kGrid3 L k')
      have hM_proj : ∑ c : Fin 2 × Fin 2, fccProjM r4 m (kGrid3 L k') a c *
          star (fccProjM r4 m (kGrid3 L k') b c) = fccProjM r4 m (kGrid3 L k') a b := by
        have hconj : ∀ c : Fin 2 × Fin 2, star (fccProjM r4 m (kGrid3 L k') b c) =
            fccProjM r4 m (kGrid3 L k') c b := fun c => by
          have h := congrFun (congrFun hsp.2.2.1 c) b
          simpa [Matrix.conjTranspose_apply] using h
        simp_rw [hconj]
        change (fccProjM r4 m (kGrid3 L k') * fccProjM r4 m (kGrid3 L k')) a b =
          fccProjM r4 m (kGrid3 L k') a b
        rw [hsp.2.2.2.2.2.2.1]
      have hneg_exp : ∀ z : Fin 3 → Fin L,
          Complex.exp (-Complex.I * ((∑ i : Fin 3, kGrid3 L k i * ((z i).val : ℝ) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((∑ i : Fin 3, kGrid3 L k' i * ((z i).val : ℝ) : ℝ) : ℂ)) := by
        intro z
        have hax : ∀ i : Fin 3,
            Complex.exp (-Complex.I * ((kGrid3 L k i * ((z i).val : ℝ) : ℝ) : ℂ)) =
              Complex.exp (Complex.I * ((kGrid3 L k' i * ((z i).val : ℝ) : ℝ) : ℂ)) := by
          intro i
          have hval : ((k' i).val : ℝ) =
              if (k i).val = 0 then 0 else (L : ℝ) - ((k i).val : ℝ) := by
            change ((negFinEquiv L hL (k i)).val : ℝ) = _
            dsimp only [negFinEquiv, Equiv.coe_fn_mk]
            split_ifs with hz
            · simp [hz]
            · have hlt : L - (k i).val < L := by have := (k i).isLt; omega
              rw [Nat.mod_eq_of_lt hlt, Nat.cast_sub (k i).isLt.le]
          by_cases hz : (k i).val = 0
          · simp [kGrid3, hval, hz]
          · have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
            have hsplit : Complex.I * ((kGrid3 L k' i * ((z i).val : ℝ) : ℝ) : ℂ) =
                (((z i).val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
                  (-Complex.I * ((kGrid3 L k i * ((z i).val : ℝ) : ℝ) : ℂ)) := by
              rw [kGrid3, kGrid3, hval]
              simp only [hz, ↓reduceIte]
              push_cast
              field_simp [hLne]
              ring
            rw [hsplit, Complex.exp_add, cexp_int_mul_two_pi_I, one_mul]
        simp only [Fin.sum_univ_three, Complex.ofReal_add, mul_add, Complex.exp_add, hax]
      have hstar_exp : star (Complex.exp (-Complex.I *
            ((∑ i : Fin 3, kGrid3 L k i * ((y i).val : ℝ) : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * ((∑ i : Fin 3, kGrid3 L k' i * ((y i).val : ℝ) : ℝ) : ℂ)) := by
        rw [hneg_exp y, star_cexp_I_real]
      simp only [star_mul', hL_star, hstar_exp]
      rw [hneg_exp x]
      refine (Finset.sum_congr rfl fun c _ => show _ =
          (((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
            ((1 / Real.sqrt ((L : ℝ) ^ 3) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((∑ i : Fin 3, kGrid3 L k' i * ((x i).val : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((∑ i : Fin 3, kGrid3 L k' i * ((y i).val : ℝ) : ℝ) : ℂ)))) *
            (fccProjM r4 m (kGrid3 L k') a c * star (fccProjM r4 m (kGrid3 L k') b c)) by ring).trans ?_
      rw [← Finset.mul_sum, hL_sq, cexp_kGrid3_sub L hL k' x y, hM_proj, mul_assoc]
    simp_rw [hcomp]
    rw [Equiv.sum_comp (negFin3Equiv L hL) (fun k => ((1 / (L : ℝ) ^ 3 : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((∑ i : Fin 3, kGrid3 L k i * (((x - y) i).val : ℝ) : ℝ) : ℂ)) *
        fccProjM r4 m (kGrid3 L k) a b)), Finset.mul_sum]

/-- **Derived `3+1D` `FCC` Dirac Equal-Time Field Anticommutator / Commutator (`CQ Blocker 1`):**
Derives `fccDirac_CAR_t0` from `fccProjP + fccProjM = I_4` and `fccDirac_CCR_t0` from
`fccProjP - fccProjM = H_FCC_W4 / fccEnergyW4` directly on multi-mode Fock field operators. -/
theorem fccDiracField_derivations (L : ℕ) (hL : 0 < L) (r4 m : ℝ) (hr4 : 0 ≤ r4) (hm : 0 < m)
    (x y : Fin 3 → Fin L) (a b : Fin 2 × Fin 2) :
    (∀ ψ : MultiFermiFock (L * L * L * 8),
      fccDiracField_CAR L hL r4 m x a (fccDiracFieldDag_CAR L hL r4 m y b ψ) +
        fccDiracFieldDag_CAR L hL r4 m y b (fccDiracField_CAR L hL r4 m x a ψ) =
      fccDirac_CAR_t0 L (x - y) a b • ψ) ∧
    (∀ ψ : MultiBosonFock ((Fin 3 → Fin L) × Fin 2 × (Fin 2 × Fin 2)),
      fccDiracField_CCR L hL r4 m x a (fccDiracFieldDag_CCR L hL r4 m y b ψ) -
        fccDiracFieldDag_CCR L hL r4 m y b (fccDiracField_CCR L hL r4 m x a ψ) =
      fccDirac_CCR_t0 L r4 m (x - y) a b • ψ) := by
  obtain ⟨hu, hv⟩ := fccDiracField_coeff_sums L hL r4 m hr4 hm x y a b
  constructor
  · intro ψ
    unfold fccDiracField_CAR fccDiracFieldDag_CAR
    rw [linFermiOp_acomm]
    have hre := Equiv.sum_comp (fccDiracModeEquiv L) (fun idx =>
      fccDirac_uCoeff L r4 m x a ((fccDiracModeEquiv L).symm idx) *
        star (fccDirac_uCoeff L r4 m y b ((fccDiracModeEquiv L).symm idx)) +
      fccDirac_vCoeff L hL r4 m x a ((fccDiracModeEquiv L).symm idx) *
        star (fccDirac_vCoeff L hL r4 m y b ((fccDiracModeEquiv L).symm idx)))
    simp only [Equiv.symm_apply_apply] at hre
    congr 1
    rw [← hre, Finset.sum_add_distrib, hu, hv, ← mul_add, ← Finset.sum_add_distrib]
    unfold fccDirac_CAR_t0
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hadd := (fccProj_spectral_laws r4 m hr4 hm (kGrid3 L k)).2.2.2.1
    have hadd_ab := congrFun (congrFun hadd a) b
    simp only [Matrix.add_apply] at hadd_ab
    rw [← mul_add, hadd_ab]
  · intro ψ
    unfold fccDiracField_CCR fccDiracFieldDag_CCR
    rw [linBosonOp_comm]
    congr 1
    rw [Finset.sum_sub_distrib, hu, hv, ← mul_sub, ← Finset.sum_sub_distrib]
    unfold fccDirac_CCR_t0
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub := (fccProj_spectral_laws r4 m hr4 hm (kGrid3 L k)).2.2.2.2.1
    have hsub_ab := congrFun (congrFun hsub a) b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hsub_ab
    rw [← mul_sub, hsub_ab]
    ring


/-! ### §3b Single Krein Indefinite-Metric Operator (`[d, d^#] = -1`) and General-`L` Non-Vanishing (`CQ Blocker 2`) -/

/-- Krein indefinite-metric parity operator `η |n_b, n_d⟩ = (-1)^{n_d} |n_b, n_d⟩`
on `Why3Plus1SpinStatisticsAndEverettLoopholes.BoseDiracFock`. -/
def kreinEta (ψ : BoseDiracFock) : BoseDiracFock :=
  fun nb nd => ((-1 : ℂ) ^ nd) * ψ nb nd

/-- Truncated Krein indefinite-metric inner product `⟨φ, η ψ⟩` on `BoseDiracFock`. -/
def kreinInner (M : ℕ) (φ ψ : BoseDiracFock) : ℂ :=
  ∑ nb ∈ Finset.range (M + 1), ∑ nd ∈ Finset.range (M + 1),
    star (φ nb nd) * kreinEta ψ nb nd

/-- Single Krein adjoint operator `d^# = η ∘ d^† ∘ η` on `BoseDiracFock`. -/
noncomputable def dKreinSharp (ψ : BoseDiracFock) : BoseDiracFock :=
  kreinEta (dDagBose (kreinEta ψ))

/-- One shared bosonic Dirac mode Hamiltonian `H(d^#) = ω (b† b - d^# d)` on `BoseDiracFock`:
plugging in standard `dDagBose` yields `H_CCR_std` (unbounded below), while plugging in
`dKreinSharp` (`[d, d^#] = -1`) yields non-negative energy `ω (n_b + n_d)` and `ghostNorm n = (-1)^n n!`. -/
noncomputable def H_dirac_shared (ω : ℝ) (dSharp : BoseDiracFock → BoseDiracFock)
    (ψ : BoseDiracFock) : BoseDiracFock :=
  fun nb nd => (ω : ℂ) * (bDagBose (bAnnBose ψ) nb nd - dSharp (dAnnBose ψ) nb nd)

private lemma kreinEta_inv (ψ : BoseDiracFock) : kreinEta (kreinEta ψ) = ψ := by
  ext nb nd
  simp only [kreinEta]
  rw [← mul_assoc, ← mul_pow]
  norm_num

private lemma dKreinSharp_eq_neg_dDag (ψ : BoseDiracFock) : dKreinSharp ψ = -dDagBose ψ := by
  ext nb nd
  cases nd with
  | zero => simp [dKreinSharp, kreinEta, dDagBose]
  | succ k =>
    have hneg1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    simp only [dKreinSharp, kreinEta, dDagBose, Pi.neg_apply, pow_succ]
    calc (-1 : ℂ) ^ k * -1 * ((Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * ((-1 : ℂ) ^ k * ψ nb k))
        = -(((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * ψ nb k)) := by ring
      _ = -((Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * ψ nb k) := by rw [hneg1, one_mul]

private lemma krein_adjoint_law_clean (M : ℕ) (φ ψ : BoseDiracFock)
    (hsupp : ∀ nb : ℕ, φ nb (M + 1) = 0) :
    ∑ nb ∈ Finset.range (M + 1), ∑ nd ∈ Finset.range (M + 1),
      star (dAnnBose φ nb nd) * kreinEta ψ nb nd =
    ∑ nb ∈ Finset.range (M + 1), ∑ nd ∈ Finset.range (M + 2),
      star (φ nb nd) * kreinEta (dKreinSharp ψ) nb nd := by
  refine Finset.sum_congr rfl fun nb _ => ?_
  rw [Finset.sum_range_succ (fun nd => star (dAnnBose φ nb nd) * kreinEta ψ nb nd) M]
  have hM_lhs : star (dAnnBose φ nb M) * kreinEta ψ nb M = 0 := by
    simp [dAnnBose, hsupp nb]
  rw [hM_lhs, add_zero, show M + 2 = (M + 1) + 1 by omega,
    Finset.sum_range_succ' (fun nd => star (φ nb nd) * kreinEta (dKreinSharp ψ) nb nd) (M + 1)]
  have h0 : star (φ nb 0) * kreinEta (dKreinSharp ψ) nb 0 = 0 := by
    simp [dKreinSharp_eq_neg_dDag, kreinEta, dDagBose]
  rw [h0, add_zero, Finset.sum_range_succ _ M]
  have hM_rhs : star (φ nb (M + 1)) * kreinEta (dKreinSharp ψ) nb (M + 1) = 0 := by
    simp [hsupp nb]
  rw [hM_rhs, add_zero]
  refine Finset.sum_congr rfl fun nd _ => ?_
  simp only [dAnnBose, kreinEta, dKreinSharp_eq_neg_dDag, dDagBose, Pi.neg_apply,
    star_mul', Complex.star_def, Complex.conj_ofReal, pow_succ]
  ring

private lemma bDag_bAnn_ketBose (nb nd : ℕ) :
    bDagBose (bAnnBose (ketBose nb nd)) = (nb : ℂ) • ketBose nb nd := by
  ext m p
  cases m with
  | zero =>
    simp only [bDagBose, ketBose, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : (0 : ℕ) = nb ∧ p = nd
    · simp [← h0.1, h0.2]
    · simp [h0]
  | succ k =>
    simp only [bDagBose, bAnnBose, ketBose, Pi.smul_apply, smul_eq_mul]
    by_cases h : k + 1 = nb ∧ p = nd
    · obtain ⟨hk, hp⟩ := h; subst hk hp
      simp only [and_self, ↓reduceIte, mul_one]
      exact sqrt_nat_mul_self_C' (k + 1)
    · simp [h]

private lemma dDag_dAnn_ketBose (nb nd : ℕ) :
    dDagBose (dAnnBose (ketBose nb nd)) = (nd : ℂ) • ketBose nb nd := by
  ext m p
  cases p with
  | zero =>
    simp only [dDagBose, ketBose, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : m = nb ∧ (0 : ℕ) = nd
    · simp [h0.1, ← h0.2]
    · simp [h0]
  | succ k =>
    simp only [dDagBose, dAnnBose, ketBose, Pi.smul_apply, smul_eq_mul]
    by_cases h : m = nb ∧ k + 1 = nd
    · obtain ⟨hm, hk⟩ := h; subst hm hk
      simp only [and_self, ↓reduceIte, mul_one]
      exact sqrt_nat_mul_self_C' (k + 1)
    · simp [h]

private lemma dKreinSharp_iter_ketBose (n : ℕ) :
    dKreinSharp^[n] (ketBose 0 0) =
      ((-1 : ℂ) ^ n * (Real.sqrt (Nat.factorial n : ℝ) : ℂ)) • ketBose 0 n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext m p
    rw [dKreinSharp_eq_neg_dDag]
    cases p with
    | zero => simp [dDagBose, ketBose]
    | succ q =>
      simp only [Pi.neg_apply, dDagBose, Pi.smul_apply, smul_eq_mul, ketBose]
      by_cases h : m = 0 ∧ q = k
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, ↓reduceIte, mul_one]
        rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
          Complex.ofReal_mul, pow_succ]
        ring
      · simp [h]

theorem krein_operator_closure (ω : ℝ) :
    (∀ ψ : BoseDiracFock, kreinEta (kreinEta ψ) = ψ) ∧
    (∀ (M : ℕ) (φ ψ : BoseDiracFock), (∀ nb : ℕ, φ nb (M + 1) = 0) →
      ∑ nb ∈ Finset.range (M + 1), ∑ nd ∈ Finset.range (M + 1),
        star (dAnnBose φ nb nd) * kreinEta ψ nb nd =
      ∑ nb ∈ Finset.range (M + 1), ∑ nd ∈ Finset.range (M + 2),
        star (φ nb nd) * kreinEta (dKreinSharp ψ) nb nd) ∧
    (∀ ψ : BoseDiracFock, dAnnBose (dKreinSharp ψ) - dKreinSharp (dAnnBose ψ) = -ψ) ∧
    (∀ ψ : BoseDiracFock, H_dirac_shared ω dDagBose ψ = H_CCR_std ω ψ) ∧
    (∀ nb nd : ℕ, H_dirac_shared ω dKreinSharp (ketBose nb nd) =
      ((ω * ((nb : ℝ) + (nd : ℝ)) : ℝ) : ℂ) • ketBose nb nd) ∧
    (∀ n : ℕ, kreinInner n (dKreinSharp^[n] (ketBose 0 0)) (dKreinSharp^[n] (ketBose 0 0)) =
      (ghostNorm n : ℂ) ∧
      ghostNorm n = (-1 : ℝ) ^ n * (Nat.factorial n : ℝ)) ∧
    (∀ k : ℕ, (kreinInner (2 * k + 1) (dKreinSharp^[2 * k + 1] (ketBose 0 0))
      (dKreinSharp^[2 * k + 1] (ketBose 0 0))).re < 0) := by
  have hccr_d : ∀ ψ : BoseDiracFock, dAnnBose (dDagBose ψ) - dDagBose (dAnnBose ψ) = ψ := by
    intro ψ; ext nb nd
    cases nd with
    | zero => simp [dAnnBose, dDagBose]
    | succ k =>
      simp only [Pi.sub_apply, dAnnBose, dDagBose]
      rw [← mul_assoc, ← mul_assoc, sqrt_nat_mul_self_C' (k + 2), sqrt_nat_mul_self_C' (k + 1)]
      push_cast; ring
  have hkrein_ccr : ∀ ψ : BoseDiracFock,
      dAnnBose (dKreinSharp ψ) - dKreinSharp (dAnnBose ψ) = -ψ := by
    intro ψ
    rw [dKreinSharp_eq_neg_dDag ψ, dKreinSharp_eq_neg_dDag (dAnnBose ψ)]
    have h1 : dAnnBose (-dDagBose ψ) = -dAnnBose (dDagBose ψ) := by
      ext nb nd; simp [dAnnBose]
    rw [h1]
    have h2 := hccr_d ψ
    ext nb nd
    have h2' := congrFun (congrFun h2 nb) nd
    simp only [Pi.sub_apply, Pi.neg_apply] at h2' ⊢
    linear_combination -h2'
  have hH_eig : ∀ nb nd : ℕ, H_dirac_shared ω dKreinSharp (ketBose nb nd) =
      ((ω * ((nb : ℝ) + (nd : ℝ)) : ℝ) : ℂ) • ketBose nb nd := by
    intro nb nd
    ext m p
    have hd1 : dKreinSharp (dAnnBose (ketBose nb nd)) = -((nd : ℂ) • ketBose nb nd) := by
      rw [dKreinSharp_eq_neg_dDag, dDag_dAnn_ketBose]
    simp only [H_dirac_shared, bDag_bAnn_ketBose, hd1, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    push_cast; ring
  have hghost_eq : ∀ n : ℕ, ghostNorm n = (-1 : ℝ) ^ n * (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero => simp [ghostNorm]
    | succ k ih =>
      rw [ghostNorm, ih, Nat.factorial_succ]; push_cast; rw [pow_succ]; ring
  have hnorm_n : ∀ n : ℕ,
      kreinInner n (dKreinSharp^[n] (ketBose 0 0)) (dKreinSharp^[n] (ketBose 0 0)) =
        (ghostNorm n : ℂ) := by
    intro n
    rw [dKreinSharp_iter_ketBose n, hghost_eq n]
    unfold kreinInner kreinEta
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single n]
      · simp only [ketBose, and_self, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_one,
          star_mul', Complex.star_def, Complex.conj_ofReal, map_pow, map_neg, map_one]
        have hfac : (Real.sqrt (Nat.factorial n : ℝ) : ℂ) *
            (Real.sqrt (Nat.factorial n : ℝ) : ℂ) = ((Nat.factorial n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        have hpow3 : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := by
          calc (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n)
              = ((-1 : ℂ) * (-1 : ℂ)) ^ n * (-1 : ℂ) ^ n := by rw [← mul_pow]; ring
            _ = 1 ^ n * (-1 : ℂ) ^ n := by norm_num
            _ = (-1 : ℂ) ^ n := by simp
        calc (-1 : ℂ) ^ n * (Real.sqrt (Nat.factorial n : ℝ) : ℂ) *
              ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (Real.sqrt (Nat.factorial n : ℝ) : ℂ)))
            = ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n)) *
                ((Real.sqrt (Nat.factorial n : ℝ) : ℂ) *
                  (Real.sqrt (Nat.factorial n : ℝ) : ℂ)) := by ring
          _ = (-1 : ℂ) ^ n * ((Nat.factorial n : ℝ) : ℂ) := by rw [hpow3, hfac]
          _ = (((-1 : ℝ) ^ n * (Nat.factorial n : ℝ) : ℝ) : ℂ) := by push_cast; ring
      · intro nd _ hne; simp [ketBose, hne]
      · intro hnin; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnin
    · intro nb _ hne; refine Finset.sum_eq_zero fun nd _ => ?_; simp [ketBose, hne]
    · intro hnin; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hnin
  refine ⟨kreinEta_inv, krein_adjoint_law_clean, hkrein_ccr, fun ψ => rfl, hH_eig,
    fun n => ⟨hnorm_n n, hghost_eq n⟩, fun k => ?_⟩
  rw [hnorm_n (2 * k + 1), hghost_eq (2 * k + 1), Complex.ofReal_re]
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [hodd.neg_one_pow]
  have hfac : (0 : ℝ) < (Nat.factorial (2 * k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  linarith

/-- **General-`L` non-vanishing of `dirac1D_CCR_t0` for ALL `L ≥ 3` and ALL `m : ℝ` (`CQ Blocker 2`):** -/
theorem dirac1D_CCR_t0_general_L (L : ℕ) (hL : 3 ≤ L) (m : ℝ) :
    0 < (dirac1D_CCR_t0 L m ⟨1, by omega⟩ 0 1).im ∧
    dirac1D_CCR_t0 L m ⟨1, by omega⟩ ≠ 0 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have him_entry : (dirac1D_CCR_t0 L m ⟨1, by omega⟩ 0 1).im =
      (1 / (L : ℝ)) * ∑ j : Fin L,
        (Real.sin (kGrid1 L j) ^ 2 / dirac1D_omega m (kGrid1 L j)) := by
    unfold dirac1D_CCR_t0
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hH01 : dirac1D_H m (kGrid1 L j) 0 1 = (Real.sin (kGrid1 L j) : ℂ) := by
      simp [dirac1D_H]
    rw [hH01, Nat.cast_one, mul_one, cexp_I_mul_real]
    have hcalc : ((Real.cos (kGrid1 L j) : ℂ) + Complex.I * (Real.sin (kGrid1 L j) : ℂ)) /
          (dirac1D_omega m (kGrid1 L j) : ℂ) * (Real.sin (kGrid1 L j) : ℂ) =
        ((Real.cos (kGrid1 L j) * Real.sin (kGrid1 L j) / dirac1D_omega m (kGrid1 L j) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (kGrid1 L j) ^ 2 / dirac1D_omega m (kGrid1 L j) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    rw [hcalc]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  have hterm_nn : ∀ j : Fin L, 0 ≤ Real.sin (kGrid1 L j) ^ 2 / dirac1D_omega m (kGrid1 L j) := by
    intro j
    exact div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  let j1 : Fin L := ⟨1, by omega⟩
  have hk1_pos : 0 < kGrid1 L j1 := by
    unfold kGrid1; dsimp [j1]; positivity
  have hk1_lt : kGrid1 L j1 < Real.pi := by
    unfold kGrid1; dsimp [j1]
    have h3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    rw [Nat.cast_one, mul_one, div_lt_iff₀ hL_pos]
    nlinarith [Real.pi_pos, h3]
  have hs1_pos : 0 < Real.sin (kGrid1 L j1) := Real.sin_pos_of_pos_of_lt_pi hk1_pos hk1_lt
  have hw1_pos : 0 < dirac1D_omega m (kGrid1 L j1) := by
    unfold dirac1D_omega
    exact Real.sqrt_pos.mpr (by positivity)
  have hj1_pos : 0 < Real.sin (kGrid1 L j1) ^ 2 / dirac1D_omega m (kGrid1 L j1) :=
    div_pos (sq_pos_of_pos hs1_pos) hw1_pos
  have hsum_pos : 0 < ∑ j : Fin L, Real.sin (kGrid1 L j) ^ 2 / dirac1D_omega m (kGrid1 L j) :=
    lt_of_lt_of_le hj1_pos (Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ j1))
  have him_pos : 0 < (dirac1D_CCR_t0 L m ⟨1, by omega⟩ 0 1).im := by
    rw [him_entry]
    exact mul_pos (one_div_pos.mpr hL_pos) hsum_pos
  refine ⟨him_pos, ?_⟩
  intro h0
  have he := congrArg Complex.im (congrFun (congrFun h0 0) 1)
  rw [Matrix.zero_apply, Complex.zero_im] at he
  linarith

private lemma H_FCC_W4_entry_00_11 (r4 m : ℝ) (k : Fin 3 → ℝ) :
    FCCDiracWalk3D.H_FCC_W4 r4 m k (0, 0) (1, 1) =
      -Complex.I * (FCCDiracWalk3D.fccSinVec k 0 : ℂ) := by
  have hprod0 : t10_4 * t11_4 * t12_4 =
      giC (-((matI2Z ⊗ₖ matJ2Z) * (matSZZ ⊗ₖ matSZZ) * (matSXZ ⊗ₖ matI2Z))) 0 := by
    simp only [t10_4, t11_4, t12_4, giC_mul, Matrix.zero_mul, Matrix.mul_zero, zero_sub,
      add_zero, sub_zero]
  have he0 : (-((matI2Z ⊗ₖ matJ2Z) * (matSZZ ⊗ₖ matSZZ) * (matSXZ ⊗ₖ matI2Z))) (0, 0) (1, 1) = -1 := by
    decide
  have ha0 : FCCDiracWalk3D.diracAlpha 0 (0, 0) (1, 1) = -Complex.I := by
    rw [FCCDiracWalk3D.diracAlpha, K_boost, smul_smul,
      show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul, Matrix.smul_apply, smul_eq_mul, hprod0]
    simp only [giC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply,
      smul_eq_mul, he0]
    norm_num
  have he1 : (matI2Z ⊗ₖ matJ2Z) (0, 0) (1, 1) = 0 := by decide
  have ha1 : FCCDiracWalk3D.diracAlpha 1 (0, 0) (1, 1) = 0 := by
    rw [FCCDiracWalk3D.diracAlpha, K_boost, smul_smul,
      show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul, Matrix.smul_apply, smul_eq_mul, t10_4]
    simp only [giC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply,
      smul_eq_mul, he1]
    norm_num
  have hprod2 : t10_4 * t11_4 = giC 0 ((matI2Z ⊗ₖ matJ2Z) * (matSZZ ⊗ₖ matSZZ)) := by
    simp only [t10_4, t11_4, giC_mul, Matrix.zero_mul, Matrix.mul_zero, sub_zero, add_zero]
  have he2 : ((matI2Z ⊗ₖ matJ2Z) * (matSZZ ⊗ₖ matSZZ)) (0, 0) (1, 1) = 0 := by decide
  have ha2 : FCCDiracWalk3D.diracAlpha 2 (0, 0) (1, 1) = 0 := by
    rw [FCCDiracWalk3D.diracAlpha, K_boost, smul_smul,
      show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul, Matrix.smul_apply, smul_eq_mul, hprod2]
    simp only [giC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply,
      smul_eq_mul, he2]
    norm_num
  have heb : (matI2Z ⊗ₖ matSZZ) (0, 0) (1, 1) = 0 := by decide
  have hbeta : FCCDiracWalk3D.diracBeta (0, 0) (1, 1) = 0 := by
    rw [FCCDiracWalk3D.diracBeta, gamma0_p]
    simp only [giC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply,
      smul_eq_mul, heb]
    norm_num
  simp only [FCCDiracWalk3D.H_FCC_W4, Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_three,
    smul_eq_mul, ha0, ha1, ha2, hbeta, mul_zero, add_zero]
  ring

private lemma fccSinVec_components (k : Fin 3 → ℝ) :
    FCCDiracWalk3D.fccSinVec k 0 = (1 / 2 : ℝ) * Real.sin (k 0) * (Real.cos (k 1) + Real.cos (k 2)) ∧
    FCCDiracWalk3D.fccSinVec k 1 = (1 / 2 : ℝ) * Real.sin (k 1) * (Real.cos (k 0) + Real.cos (k 2)) ∧
    FCCDiracWalk3D.fccSinVec k 2 = (1 / 2 : ℝ) * Real.sin (k 2) * (Real.cos (k 0) + Real.cos (k 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [FCCDiracWalk3D.fccSinVec, Fin.sum_univ_six, FCCDiracWalk3D.fccEdge6,
      dot3R, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hs1 : Real.sin (k 0 * 1 + k 1 * 1 + k 2 * 0) +
        Real.sin (k 0 * 1 + k 1 * (-1) + k 2 * 0) = 2 * Real.sin (k 0) * Real.cos (k 1) := by
      rw [show k 0 * 1 + k 1 * 1 + k 2 * 0 = k 0 + k 1 by ring,
        show k 0 * 1 + k 1 * (-1) + k 2 * 0 = k 0 - k 1 by ring, Real.sin_add, Real.sin_sub]; ring
    have hs2 : Real.sin (k 0 * 1 + k 1 * 0 + k 2 * 1) +
        Real.sin (k 0 * 1 + k 1 * 0 + k 2 * (-1)) = 2 * Real.sin (k 0) * Real.cos (k 2) := by
      rw [show k 0 * 1 + k 1 * 0 + k 2 * 1 = k 0 + k 2 by ring,
        show k 0 * 1 + k 1 * 0 + k 2 * (-1) = k 0 - k 2 by ring, Real.sin_add, Real.sin_sub]; ring
    linarith
  · simp only [FCCDiracWalk3D.fccSinVec, Fin.sum_univ_six, FCCDiracWalk3D.fccEdge6,
      dot3R, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hs1 : Real.sin (k 0 * 1 + k 1 * 1 + k 2 * 0) -
        Real.sin (k 0 * 1 + k 1 * (-1) + k 2 * 0) = 2 * Real.cos (k 0) * Real.sin (k 1) := by
      rw [show k 0 * 1 + k 1 * 1 + k 2 * 0 = k 0 + k 1 by ring,
        show k 0 * 1 + k 1 * (-1) + k 2 * 0 = k 0 - k 1 by ring, Real.sin_add, Real.sin_sub]; ring
    have hs2 : Real.sin (k 0 * 0 + k 1 * 1 + k 2 * 1) +
        Real.sin (k 0 * 0 + k 1 * 1 + k 2 * (-1)) = 2 * Real.sin (k 1) * Real.cos (k 2) := by
      rw [show k 0 * 0 + k 1 * 1 + k 2 * 1 = k 1 + k 2 by ring,
        show k 0 * 0 + k 1 * 1 + k 2 * (-1) = k 1 - k 2 by ring, Real.sin_add, Real.sin_sub]; ring
    linarith
  · simp only [FCCDiracWalk3D.fccSinVec, Fin.sum_univ_six, FCCDiracWalk3D.fccEdge6,
      dot3R, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hs1 : Real.sin (k 0 * 1 + k 1 * 0 + k 2 * 1) -
        Real.sin (k 0 * 1 + k 1 * 0 + k 2 * (-1)) = 2 * Real.cos (k 0) * Real.sin (k 2) := by
      rw [show k 0 * 1 + k 1 * 0 + k 2 * 1 = k 0 + k 2 by ring,
        show k 0 * 1 + k 1 * 0 + k 2 * (-1) = k 0 - k 2 by ring, Real.sin_add, Real.sin_sub]; ring
    have hs2 : Real.sin (k 0 * 0 + k 1 * 1 + k 2 * 1) -
        Real.sin (k 0 * 0 + k 1 * 1 + k 2 * (-1)) = 2 * Real.cos (k 1) * Real.sin (k 2) := by
      rw [show k 0 * 0 + k 1 * 1 + k 2 * 1 = k 1 + k 2 by ring,
        show k 0 * 0 + k 1 * 1 + k 2 * (-1) = k 1 - k 2 by ring, Real.sin_add, Real.sin_sub]; ring
    linarith

private lemma fcc_2orbit_vel_diff
    (c0 c1 c2 : ℝ) (_hc0 : |c0| ≤ 1) (hc10 : 0 ≤ c1) (hc12 : c1 ≤ c2) (hc21 : c2 ≤ 1) :
    0 ≤ (c1 + c2) ^ 2 *
        ((1 / 4 : ℝ) * (1 - c1 ^ 2) * (c0 + c2) ^ 2 + (1 / 4 : ℝ) * (1 - c2 ^ 2) * (c0 - c1) ^ 2) -
      (c2 - c1) ^ 2 *
        ((1 / 4 : ℝ) * (1 - c1 ^ 2) * (c0 + c2) ^ 2 + (1 / 4 : ℝ) * (1 - c2 ^ 2) * (c0 + c1) ^ 2) := by
  have hc20 : 0 ≤ c2 := le_trans hc10 hc12
  have hu0 : 0 ≤ c1 ^ 2 := sq_nonneg c1
  have hv0 : 0 ≤ c2 ^ 2 := sq_nonneg c2
  have huv : c1 ^ 2 ≤ c2 ^ 2 := by simpa [sq] using mul_self_le_mul_self hc10 hc12
  have hv1 : c2 ^ 2 ≤ 1 := by
    have h : c2 ^ 2 ≤ 1 ^ 2 := by simpa [sq] using mul_self_le_mul_self hc20 hc21
    linarith
  have hu1 : c1 ^ 2 ≤ 1 := le_trans huv hv1
  let A := 4 * c1 * c2 * (2 - c1 ^ 2 - c2 ^ 2)
  let B := 4 * c1 * (c2 ^ 2 - c1 ^ 2) * (1 + c2 ^ 2)
  let C := 4 * c1 * c2 * (c1 ^ 2 + c2 ^ 2 - 2 * c1 ^ 2 * c2 ^ 2)
  have hQ : 4 * ((c1 + c2) ^ 2 *
        ((1 / 4 : ℝ) * (1 - c1 ^ 2) * (c0 + c2) ^ 2 + (1 / 4 : ℝ) * (1 - c2 ^ 2) * (c0 - c1) ^ 2) -
        (c2 - c1) ^ 2 *
        ((1 / 4 : ℝ) * (1 - c1 ^ 2) * (c0 + c2) ^ 2 + (1 / 4 : ℝ) * (1 - c2 ^ 2) * (c0 + c1) ^ 2)) =
      A * c0 ^ 2 + B * c0 + C := by
    dsimp only [A, B, C]; ring
  have hdisc : 4 * A * C - B ^ 2 =
      16 * c1 ^ 2 * (1 - c2 ^ 2) *
        ((c2 ^ 2) ^ 2 * (7 + c2 ^ 2) + 10 * c1 ^ 2 * c2 ^ 2 * (1 - c2 ^ 2) -
          (c1 ^ 2) ^ 2 * (1 + 7 * c2 ^ 2)) := by
    dsimp only [A, B, C]; ring
  have hpoly : 0 ≤ (c2 ^ 2) ^ 2 * (7 + c2 ^ 2) + 10 * c1 ^ 2 * c2 ^ 2 * (1 - c2 ^ 2) -
      (c1 ^ 2) ^ 2 * (1 + 7 * c2 ^ 2) := by
    have h1 : (c1 ^ 2) ^ 2 * (1 + 7 * c2 ^ 2) ≤ (c2 ^ 2) ^ 2 * (1 + 7 * c2 ^ 2) :=
      mul_le_mul_of_nonneg_right (by simpa [sq] using mul_self_le_mul_self hu0 huv) (by positivity)
    have h2 : 0 ≤ 10 * c1 ^ 2 * c2 ^ 2 * (1 - c2 ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hu0) hv0) (by linarith)
    have h3 : (c2 ^ 2) ^ 2 * (7 + c2 ^ 2) - (c2 ^ 2) ^ 2 * (1 + 7 * c2 ^ 2) =
        6 * (c2 ^ 2) ^ 2 * (1 - c2 ^ 2) := by ring
    have h4 : 0 ≤ 6 * (c2 ^ 2) ^ 2 * (1 - c2 ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hdisc_nn : 0 ≤ 4 * A * C - B ^ 2 := by
    rw [hdisc]
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) hpoly
  have hA_nn : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hc10) hc20) (by linarith)
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hp : (4 * c1 * c2) * (2 - c1 ^ 2 - c2 ^ 2) = 0 := by dsimp only [A] at hA0; linarith
    rcases mul_eq_zero.mp hp with hp1 | h2uv
    · rcases mul_eq_zero.mp hp1 with hp0 | hc2z
      · have hc1z : c1 = 0 := by linarith
        have hQ0 : A * c0 ^ 2 + B * c0 + C = 0 := by dsimp only [A, B, C]; rw [hc1z]; ring
        linarith
      · have hc1z : c1 = 0 := by linarith
        have hQ0 : A * c0 ^ 2 + B * c0 + C = 0 := by dsimp only [A, B, C]; rw [hc1z]; ring
        linarith
    · have h1 : c1 ^ 2 = 1 ∧ c2 ^ 2 = 1 := ⟨by linarith, by linarith⟩
      have hB0 : B = 0 := by dsimp only [B]; rw [h1.1, h1.2]; ring
      have hC0 : C = 0 := by dsimp only [C]; rw [h1.1, h1.2]; ring
      rw [← hA0, hB0, hC0] at hQ
      linarith
  · have h4A_Q : 4 * A * (A * c0 ^ 2 + B * c0 + C) = (2 * A * c0 + B) ^ 2 + (4 * A * C - B ^ 2) := by
      ring
    have hprod_nn : 0 ≤ 4 * A * (A * c0 ^ 2 + B * c0 + C) := by
      rw [h4A_Q]; exact add_nonneg (sq_nonneg _) hdisc_nn
    have hQ_nn : 0 ≤ A * c0 ^ 2 + B * c0 + C := by
      by_contra hlt
      push Not at hlt
      have hneg : 4 * A * (A * c0 ^ 2 + B * c0 + C) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hlt
      linarith
    linarith

private lemma fcc_2orbit_mass_diff
    (r4 m c0 c1 c2 : ℝ) (hr4 : 0 ≤ r4) (hm : 0 < m)
    (hc0 : |c0| ≤ 1) (hc10 : 0 ≤ c1) (hc12 : c1 ≤ c2) (hc21 : c2 ≤ 1) :
    0 ≤ (c1 + c2) ^ 2 * (m + r4 * (6 - 2 * (-c0 * c1 + c0 * c2 - c1 * c2)) ^ 2) ^ 2 -
      (c2 - c1) ^ 2 * (m + r4 * (6 - 2 * (c0 * c1 + c0 * c2 + c1 * c2)) ^ 2) ^ 2 := by
  have hc20 : 0 ≤ c2 := le_trans hc10 hc12
  let lapA := 6 - 2 * (c0 * c1 + c0 * c2 + c1 * c2)
  let lapB := 6 - 2 * (-c0 * c1 + c0 * c2 - c1 * c2)
  have hsq_diff : 0 ≤ (c1 + c2) * lapB ^ 2 - (c2 - c1) * lapA ^ 2 := by
    have hid : (c1 + c2) * lapB ^ 2 - (c2 - c1) * lapA ^ 2 =
        8 * c1 * ((3 - c0 * c2) * (3 + c0 * c2 + 2 * c2 ^ 2) + c1 ^ 2 * (c0 + c2) ^ 2) := by
      dsimp only [lapA, lapB]; ring
    rw [hid]
    have habs_p : |c0 * c2| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hc20]
      nlinarith [abs_le.mp hc0]
    have h3m : 0 ≤ 3 - c0 * c2 := by linarith [(abs_le.mp habs_p).2]
    have h3p : 0 ≤ 3 + c0 * c2 + 2 * c2 ^ 2 := by
      have : 0 ≤ c2 ^ 2 := sq_nonneg c2
      linarith [(abs_le.mp habs_p).1]
    exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg h3m h3p) (by positivity))
  have hsq_pos : 0 ≤ (c1 + c2) * (m + r4 * lapB ^ 2) - (c2 - c1) * (m + r4 * lapA ^ 2) := by
    calc (c1 + c2) * (m + r4 * lapB ^ 2) - (c2 - c1) * (m + r4 * lapA ^ 2)
        = 2 * c1 * m + r4 * ((c1 + c2) * lapB ^ 2 - (c2 - c1) * lapA ^ 2) := by ring
      _ ≥ 0 := add_nonneg (by positivity) (mul_nonneg hr4 hsq_diff)
  have hsum_nn : 0 ≤ (c1 + c2) * (m + r4 * lapB ^ 2) + (c2 - c1) * (m + r4 * lapA ^ 2) :=
    add_nonneg
      (mul_nonneg (by linarith) (add_nonneg hm.le (mul_nonneg hr4 (sq_nonneg _))))
      (mul_nonneg (by linarith) (add_nonneg hm.le (mul_nonneg hr4 (sq_nonneg _))))
  have hprod : ((c1 + c2) * (m + r4 * lapB ^ 2) - (c2 - c1) * (m + r4 * lapA ^ 2)) *
      ((c1 + c2) * (m + r4 * lapB ^ 2) + (c2 - c1) * (m + r4 * lapA ^ 2)) =
      (c1 + c2) ^ 2 * (m + r4 * lapB ^ 2) ^ 2 - (c2 - c1) ^ 2 * (m + r4 * lapA ^ 2) ^ 2 := by
    ring
  rw [← hprod]
  exact mul_nonneg hsq_pos hsum_nn

private lemma fcc_2orbit_algebraic_nonneg
    (r4 m c0 c1 c2 : ℝ) (hr4 : 0 ≤ r4) (hm : 0 < m)
    (hc0 : |c0| ≤ 1) (hc10 : 0 ≤ c1) (hc12 : c1 ≤ c2) (hc21 : c2 ≤ 1) :
    let EA2 := (1 / 4 : ℝ) * (1 - c0 ^ 2) * (c1 + c2) ^ 2 +
      (1 / 4 : ℝ) * (1 - c1 ^ 2) * (c0 + c2) ^ 2 + (1 / 4 : ℝ) * (1 - c2 ^ 2) * (c0 + c1) ^ 2 +
      (m + r4 * (6 - 2 * (c0 * c1 + c0 * c2 + c1 * c2)) ^ 2) ^ 2
    let EB2 := (1 / 4 : ℝ) * (1 - c0 ^ 2) * (c2 - c1) ^ 2 +
      (1 / 4 : ℝ) * (1 - c1 ^ 2) * (c0 + c2) ^ 2 + (1 / 4 : ℝ) * (1 - c2 ^ 2) * (c0 - c1) ^ 2 +
      (m + r4 * (6 - 2 * (-c0 * c1 + c0 * c2 - c1 * c2)) ^ 2) ^ 2
    0 ≤ c1 * (c1 + c2) / Real.sqrt EA2 + (-c1) * (-c1 + c2) / Real.sqrt EB2 := by
  intro EA2 EB2
  have hc20 : 0 ≤ c2 := le_trans hc10 hc12
  have hc02 : c0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hc0]
  have hc1_sq : c1 ^ 2 ≤ 1 := by
    have h : c1 ^ 2 ≤ 1 ^ 2 := by simpa [sq] using mul_self_le_mul_self hc10 (le_trans hc12 hc21)
    linarith
  have hc2_sq : c2 ^ 2 ≤ 1 := by
    have h : c2 ^ 2 ≤ 1 ^ 2 := by simpa [sq] using mul_self_le_mul_self hc20 hc21
    linarith
  have hEA2_pos : 0 < EA2 := by
    have hs1 : 0 ≤ (1 - c0 ^ 2) * (c1 + c2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hs2 : 0 ≤ (1 - c1 ^ 2) * (c0 + c2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hs3 : 0 ≤ (1 - c2 ^ 2) * (c0 + c1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hm2 : 0 < (m + r4 * (6 - 2 * (c0 * c1 + c0 * c2 + c1 * c2)) ^ 2) ^ 2 :=
      sq_pos_of_pos (by linarith [mul_nonneg hr4 (sq_nonneg (6 - 2 * (c0 * c1 + c0 * c2 + c1 * c2)))])
    dsimp only [EA2]; linarith
  have hEB2_pos : 0 < EB2 := by
    have hs1 : 0 ≤ (1 - c0 ^ 2) * (c2 - c1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hs2 : 0 ≤ (1 - c1 ^ 2) * (c0 + c2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hs3 : 0 ≤ (1 - c2 ^ 2) * (c0 - c1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hm2 : 0 < (m + r4 * (6 - 2 * (-c0 * c1 + c0 * c2 - c1 * c2)) ^ 2) ^ 2 :=
      sq_pos_of_pos (by linarith [mul_nonneg hr4 (sq_nonneg (6 - 2 * (-c0 * c1 + c0 * c2 - c1 * c2)))])
    dsimp only [EB2]; linarith
  have hEA_pos : 0 < Real.sqrt EA2 := Real.sqrt_pos.mpr hEA2_pos
  have hEB_pos : 0 < Real.sqrt EB2 := Real.sqrt_pos.mpr hEB2_pos
  have hdiff_vel := fcc_2orbit_vel_diff c0 c1 c2 hc0 hc10 hc12 hc21
  have hdiff_mass := fcc_2orbit_mass_diff r4 m c0 c1 c2 hr4 hm hc0 hc10 hc12 hc21
  have hsv0_cancel : (c1 + c2) ^ 2 * ((1 / 4 : ℝ) * (1 - c0 ^ 2) * (c2 - c1) ^ 2) -
      (c2 - c1) ^ 2 * ((1 / 4 : ℝ) * (1 - c0 ^ 2) * (c1 + c2) ^ 2) = 0 := by ring
  have htot : 0 ≤ (c1 + c2) ^ 2 * EB2 - (c2 - c1) ^ 2 * EA2 := by
    have hsplit : (c1 + c2) ^ 2 * EB2 - (c2 - c1) ^ 2 * EA2 =
        ((c1 + c2) ^ 2 * ((1 / 4 : ℝ) * (1 - c0 ^ 2) * (c2 - c1) ^ 2) -
          (c2 - c1) ^ 2 * ((1 / 4 : ℝ) * (1 - c0 ^ 2) * (c1 + c2) ^ 2)) +
        ((c1 + c2) ^ 2 *
            ((1 / 4 : ℝ) * (1 - c1 ^ 2) * (c0 + c2) ^ 2 + (1 / 4 : ℝ) * (1 - c2 ^ 2) * (c0 - c1) ^ 2) -
          (c2 - c1) ^ 2 *
            ((1 / 4 : ℝ) * (1 - c1 ^ 2) * (c0 + c2) ^ 2 + (1 / 4 : ℝ) * (1 - c2 ^ 2) * (c0 + c1) ^ 2)) +
        ((c1 + c2) ^ 2 * (m + r4 * (6 - 2 * (-c0 * c1 + c0 * c2 - c1 * c2)) ^ 2) ^ 2 -
          (c2 - c1) ^ 2 * (m + r4 * (6 - 2 * (c0 * c1 + c0 * c2 + c1 * c2)) ^ 2) ^ 2) := by
      dsimp only [EA2, EB2]; ring
    rw [hsplit, hsv0_cancel, zero_add]
    exact add_nonneg hdiff_vel hdiff_mass
  have hEB_EA : ((c2 - c1) * Real.sqrt EA2) ^ 2 ≤ ((c1 + c2) * Real.sqrt EB2) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hEA2_pos.le, Real.sq_sqrt hEB2_pos.le]
    linarith
  have hrt_le : (c2 - c1) * Real.sqrt EA2 ≤ (c1 + c2) * Real.sqrt EB2 := by
    have hR_nn : 0 ≤ (c1 + c2) * Real.sqrt EB2 := mul_nonneg (by linarith) hEB_pos.le
    rcases le_or_gt ((c2 - c1) * Real.sqrt EA2) ((c1 + c2) * Real.sqrt EB2) with hle | hgt
    · exact hle
    · exfalso
      have hsq : ((c1 + c2) * Real.sqrt EB2) ^ 2 < ((c2 - c1) * Real.sqrt EA2) ^ 2 := by
        simpa [sq] using mul_self_lt_mul_self hR_nn hgt
      linarith
  have hcomb : 0 ≤ (c1 + c2) / Real.sqrt EA2 - (c2 - c1) / Real.sqrt EB2 := by
    rw [sub_nonneg, div_le_div_iff₀ hEB_pos hEA_pos]
    exact hrt_le
  have heq : c1 * (c1 + c2) / Real.sqrt EA2 + (-c1) * (-c1 + c2) / Real.sqrt EB2 =
      c1 * ((c1 + c2) / Real.sqrt EA2 - (c2 - c1) / Real.sqrt EB2) := by ring
  rw [heq]
  exact mul_nonneg hc10 hcomb

private lemma fcc_2orbit_general_nonneg
    (r4 m c0 c1 c2 : ℝ) (hr4 : 0 ≤ r4) (hm : 0 < m)
    (hc0 : |c0| ≤ 1) (hc1 : |c1| ≤ 1) (hc2 : |c2| ≤ 1) :
    let EA2 := (1 / 4 : ℝ) * (1 - c0 ^ 2) * (c1 + c2) ^ 2 +
      (1 / 4 : ℝ) * (1 - c1 ^ 2) * (c0 + c2) ^ 2 + (1 / 4 : ℝ) * (1 - c2 ^ 2) * (c0 + c1) ^ 2 +
      (m + r4 * (6 - 2 * (c0 * c1 + c0 * c2 + c1 * c2)) ^ 2) ^ 2
    let EB2 := (1 / 4 : ℝ) * (1 - c0 ^ 2) * (c2 - c1) ^ 2 +
      (1 / 4 : ℝ) * (1 - c1 ^ 2) * (c0 + c2) ^ 2 + (1 / 4 : ℝ) * (1 - c2 ^ 2) * (c0 - c1) ^ 2 +
      (m + r4 * (6 - 2 * (-c0 * c1 + c0 * c2 - c1 * c2)) ^ 2) ^ 2
    0 ≤ c1 * (c1 + c2) / Real.sqrt EA2 + (-c1) * (-c1 + c2) / Real.sqrt EB2 := by
  intro EA2 EB2
  by_cases hge : |c2| ≤ |c1|
  · have h1 : 0 ≤ c1 * (c1 + c2) := by
      have ha1 := abs_le.mp hc1
      have ha2 := abs_le.mp hc2
      have hsq : c2 ^ 2 ≤ c1 ^ 2 := sq_le_sq.mpr hge
      nlinarith
    have h2 : 0 ≤ (-c1) * (-c1 + c2) := by
      have hsq : c2 ^ 2 ≤ c1 ^ 2 := sq_le_sq.mpr hge
      nlinarith
    exact add_nonneg (div_nonneg h1 (Real.sqrt_nonneg _)) (div_nonneg h2 (Real.sqrt_nonneg _))
  · push Not at hge
    by_cases hprod : 0 ≤ c1 * c2
    · by_cases hc1p : 0 ≤ c1
      · by_cases hc1z : c1 = 0
        · simp [hc1z]
        · have hc1_pos : 0 < c1 := lt_of_le_of_ne hc1p (Ne.symm hc1z)
          have hc2p : 0 ≤ c2 := nonneg_of_mul_nonneg_right hprod hc1_pos
          have hc12 : c1 ≤ c2 := by
            rw [abs_of_nonneg hc1p, abs_of_nonneg hc2p] at hge; exact hge.le
          exact fcc_2orbit_algebraic_nonneg r4 m c0 c1 c2 hr4 hm hc0 hc1p hc12 (abs_le.mp hc2).2
      · push Not at hc1p
        have hc2n : c2 ≤ 0 := by nlinarith
        have hc0' : |-c0| ≤ 1 := by simpa using hc0
        have hc1'0 : 0 ≤ -c1 := by linarith
        have hc12' : -c1 ≤ -c2 := by
          rw [abs_of_neg hc1p, abs_of_nonpos hc2n] at hge; linarith
        have hc2'1 : -c2 ≤ 1 := by linarith [(abs_le.mp hc2).1]
        have h := fcc_2orbit_algebraic_nonneg r4 m (-c0) (-c1) (-c2) hr4 hm hc0' hc1'0 hc12' hc2'1
        have heqA : EA2 = ((1 / 4 : ℝ) * (1 - (-c0) ^ 2) * ((-c1) + (-c2)) ^ 2 +
            (1 / 4 : ℝ) * (1 - (-c1) ^ 2) * ((-c0) + (-c2)) ^ 2 +
            (1 / 4 : ℝ) * (1 - (-c2) ^ 2) * ((-c0) + (-c1)) ^ 2 +
            (m + r4 * (6 - 2 * ((-c0) * (-c1) + (-c0) * (-c2) + (-c1) * (-c2))) ^ 2) ^ 2) := by
          dsimp only [EA2]; ring_nf
        have heqB : EB2 = ((1 / 4 : ℝ) * (1 - (-c0) ^ 2) * ((-c2) - (-c1)) ^ 2 +
            (1 / 4 : ℝ) * (1 - (-c1) ^ 2) * ((-c0) + (-c2)) ^ 2 +
            (1 / 4 : ℝ) * (1 - (-c2) ^ 2) * ((-c0) - (-c1)) ^ 2 +
            (m + r4 * (6 - 2 * (-(-c0) * (-c1) + (-c0) * (-c2) - (-c1) * (-c2))) ^ 2) ^ 2) := by
          dsimp only [EB2]; ring_nf
        have hn1 : c1 * (c1 + c2) = (-c1) * (-c1 + -c2) := by ring
        have hn2 : (-c1) * (-c1 + c2) = -(-c1) * (-(-c1) + -c2) := by ring
        rw [← heqA, ← heqB] at h
        rw [hn1, hn2]
        exact h
    · push Not at hprod
      by_cases hc1p : 0 ≤ c1
      · have hc2n : c2 < 0 := by nlinarith
        have h := fcc_2orbit_algebraic_nonneg r4 m (-c0) c1 (-c2) hr4 hm (by simpa using hc0)
          hc1p (by rw [abs_of_nonneg hc1p, abs_of_neg hc2n] at hge; linarith)
          (by linarith [(abs_le.mp hc2).1])
        have h1 : (-c1) * (-c1 + c2) = c1 * (c1 + (-c2)) := by ring
        have h2 : c1 * (c1 + c2) = (-c1) * (-c1 + (-c2)) := by ring
        have heqA : EB2 = ((1 / 4 : ℝ) * (1 - (-c0) ^ 2) * (c1 + (-c2)) ^ 2 +
            (1 / 4 : ℝ) * (1 - c1 ^ 2) * ((-c0) + (-c2)) ^ 2 +
            (1 / 4 : ℝ) * (1 - (-c2) ^ 2) * ((-c0) + c1) ^ 2 +
            (m + r4 * (6 - 2 * ((-c0) * c1 + (-c0) * (-c2) + c1 * (-c2))) ^ 2) ^ 2) := by
          dsimp only [EB2]; ring_nf
        have heqB : EA2 = ((1 / 4 : ℝ) * (1 - (-c0) ^ 2) * ((-c2) - c1) ^ 2 +
            (1 / 4 : ℝ) * (1 - c1 ^ 2) * ((-c0) + (-c2)) ^ 2 +
            (1 / 4 : ℝ) * (1 - (-c2) ^ 2) * ((-c0) - c1) ^ 2 +
            (m + r4 * (6 - 2 * (-(-c0) * c1 + (-c0) * (-c2) - c1 * (-c2))) ^ 2) ^ 2) := by
          dsimp only [EA2]; ring_nf
        rw [← heqA, ← heqB] at h
        rw [add_comm, h1, h2]
        exact h
      · push Not at hc1p
        have hc2p : 0 < c2 := by nlinarith
        have h := fcc_2orbit_algebraic_nonneg r4 m c0 (-c1) c2 hr4 hm hc0 (by linarith)
          (by rw [abs_of_neg hc1p, abs_of_pos hc2p] at hge; linarith) (abs_le.mp hc2).2
        have heqA : EB2 = ((1 / 4 : ℝ) * (1 - c0 ^ 2) * ((-c1) + c2) ^ 2 +
            (1 / 4 : ℝ) * (1 - (-c1) ^ 2) * (c0 + c2) ^ 2 +
            (1 / 4 : ℝ) * (1 - c2 ^ 2) * (c0 + (-c1)) ^ 2 +
            (m + r4 * (6 - 2 * (c0 * (-c1) + c0 * c2 + (-c1) * c2)) ^ 2) ^ 2) := by
          dsimp only [EB2]; ring_nf
        have heqB : EA2 = ((1 / 4 : ℝ) * (1 - c0 ^ 2) * (c2 - (-c1)) ^ 2 +
            (1 / 4 : ℝ) * (1 - (-c1) ^ 2) * (c0 + c2) ^ 2 +
            (1 / 4 : ℝ) * (1 - c2 ^ 2) * (c0 - (-c1)) ^ 2 +
            (m + r4 * (6 - 2 * (-c0 * (-c1) + c0 * c2 - (-c1) * c2)) ^ 2) ^ 2) := by
          dsimp only [EA2]; ring_nf
        rw [← heqA, ← heqB] at h
        rw [add_comm]
        simpa [show (-c1) * (-c1 + c2) = (-c1) * (-c1 + c2) by ring,
          show -(-c1) * (-(-c1) + c2) = c1 * (c1 + c2) by ring] using h

/-- **General-`L` non-vanishing of `fccDirac_CCR_t0` for ALL even `L ≥ 4`, `r4 ≥ 0`, `m > 0` (`CQ Blocker 2`):** -/
theorem fccDirac_CCR_t0_even_L (L : ℕ) (hL4 : 4 ≤ L) (hLeven : Even L)
    (r4 m : ℝ) (hr4 : 0 ≤ r4) (hm : 0 < m) :
    0 < (fccDirac_CCR_t0 L r4 m ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] (0, 0) (1, 1)).re ∧
    fccDirac_CCR_t0 L r4 m ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] ≠ 0 := by
  have hL : 0 < L := by omega
  have hre_entry : (fccDirac_CCR_t0 L r4 m ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] (0, 0) (1, 1)).re =
      (1 / (L : ℝ) ^ 3) * ∑ j : Fin 3 → Fin L,
        (FCCDiracWalk3D.fccSinVec (kGrid3 L j) 0 * Real.sin (kGrid3 L j 0 + kGrid3 L j 1)) /
          FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 L j) := by
    unfold fccDirac_CCR_t0
    simp only [Matrix.smul_apply, Matrix.sum_apply, H_FCC_W4_entry_00_11, smul_eq_mul]
    have hsc : ∀ z : ℂ, (((1 / (L : ℝ) ^ 3 : ℝ) : ℂ) * z).re = (1 / (L : ℝ) ^ 3) * z.re := by
      intro z; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hsc, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have harg : (∑ a : Fin 3, kGrid3 L j a *
          ((![(⟨1, by omega⟩ : Fin L), ⟨1, by omega⟩, ⟨0, by omega⟩] a).val : ℝ)) =
        kGrid3 L j 0 + kGrid3 L j 1 := by
      simp [Fin.sum_univ_three]
    rw [harg, cexp_I_mul_real]
    have hE_pos := (fccProj_spectral_laws r4 m hr4 hm (kGrid3 L j)).1
    have hE_ne : (FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 L j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hE_pos.ne'
    have hcalc : ((Real.cos (kGrid3 L j 0 + kGrid3 L j 1) : ℂ) +
          Complex.I * (Real.sin (kGrid3 L j 0 + kGrid3 L j 1) : ℂ)) /
          (FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 L j) : ℂ) *
          (-Complex.I * (FCCDiracWalk3D.fccSinVec (kGrid3 L j) 0 : ℂ)) =
        ((FCCDiracWalk3D.fccSinVec (kGrid3 L j) 0 * Real.sin (kGrid3 L j 0 + kGrid3 L j 1) /
          FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 L j) : ℝ) : ℂ) +
        Complex.I * ((-(FCCDiracWalk3D.fccSinVec (kGrid3 L j) 0 *
          Real.cos (kGrid3 L j 0 + kGrid3 L j 1) /
          FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 L j)) : ℝ) : ℂ) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul]
      field_simp [hE_ne]
      linear_combination -(FCCDiracWalk3D.fccSinVec (kGrid3 L j) 0 : ℂ) *
        (Real.sin (kGrid3 L j 0 + kGrid3 L j 1) : ℂ) * hI2
    rw [hcalc]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
  let fRaw : (Fin 3 → Fin L) → ℝ := fun j =>
    (FCCDiracWalk3D.fccSinVec (kGrid3 L j) 0 * Real.sin (kGrid3 L j 0 + kGrid3 L j 1)) /
      FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 L j)
  have hneg_inv : ∀ i : Fin L, negFinEquiv L hL (negFinEquiv L hL i) = i :=
    fun i => (negFinEquiv L hL).apply_symm_apply i
  let flip0 : Equiv.Perm (Fin 3 → Fin L) :=
    { toFun := fun j => ![negFinEquiv L hL (j 0), j 1, j 2]
      invFun := fun j => ![negFinEquiv L hL (j 0), j 1, j 2]
      left_inv := fun j => by ext a; fin_cases a <;> simp [hneg_inv]
      right_inv := fun j => by ext a; fin_cases a <;> simp [hneg_inv] }
  have hk_neg0 : ∀ i : Fin L,
      Real.cos (kGrid1 L (negFinEquiv L hL i)) = Real.cos (kGrid1 L i) ∧
      Real.sin (kGrid1 L (negFinEquiv L hL i)) = -Real.sin (kGrid1 L i) := by
    intro i
    dsimp only [negFinEquiv, Equiv.coe_fn_mk]
    by_cases hi : i.val = 0
    · simp [kGrid1, hi]
    · have hlt : L - i.val < L := by have := i.isLt; omega
      simp only [kGrid1]
      rw [Nat.mod_eq_of_lt hlt, Nat.cast_sub i.isLt.le]
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      rw [show 2 * Real.pi * ((L : ℝ) - (i.val : ℝ)) / (L : ℝ) =
        2 * Real.pi - 2 * Real.pi * (i.val : ℝ) / (L : ℝ) by field_simp [hLne]]
      exact ⟨Real.cos_two_pi_sub _, Real.sin_two_pi_sub _⟩
  have hE_flip0 : ∀ j : Fin 3 → Fin L,
      FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 L (flip0 j)) =
        FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 L j) := by
    intro j
    have hk0 : kGrid3 L (flip0 j) 0 = kGrid1 L (negFinEquiv L hL (j 0)) := rfl
    have hk1 : kGrid3 L (flip0 j) 1 = kGrid3 L j 1 := rfl
    have hk2 : kGrid3 L (flip0 j) 2 = kGrid3 L j 2 := rfl
    obtain ⟨hc, hs⟩ := hk_neg0 (j 0)
    have hc0 : Real.cos (kGrid3 L (flip0 j) 0) = Real.cos (kGrid3 L j 0) := by
      rw [hk0, hc]; rfl
    have hs0 : Real.sin (kGrid3 L (flip0 j) 0) = -Real.sin (kGrid3 L j 0) := by
      rw [hk0, hs]; rfl
    unfold FCCDiracWalk3D.fccEnergyW4 FCCDiracWalk3D.fccDispSqW4 FCCDiracWalk3D.fccWilson4
    rw [Fin.sum_univ_three, Fin.sum_univ_three,
      (fccSinVec_components _).1, (fccSinVec_components _).2.1, (fccSinVec_components _).2.2,
      (fccSinVec_components _).1, (fccSinVec_components _).2.1, (fccSinVec_components _).2.2,
      FCCDiracWalk3D.fccLap_closed, FCCDiracWalk3D.fccLap_closed, hc0, hs0, hk1, hk2]
    ring_nf
  let gOrb : (Fin 3 → Fin L) → ℝ := fun j =>
    Real.sin (kGrid3 L j 0) ^ 2 * Real.cos (kGrid3 L j 1) *
      (Real.cos (kGrid3 L j 1) + Real.cos (kGrid3 L j 2)) /
      FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 L j)
  have h2sum : 2 * ∑ j : Fin 3 → Fin L, fRaw j = ∑ j : Fin 3 → Fin L, gOrb j := by
    have hcomp := Equiv.sum_comp flip0 fRaw
    rw [two_mul]
    nth_rw 2 [← hcomp]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk0 : kGrid3 L (flip0 j) 0 = kGrid1 L (negFinEquiv L hL (j 0)) := rfl
    have hk1 : kGrid3 L (flip0 j) 1 = kGrid3 L j 1 := rfl
    have hk2 : kGrid3 L (flip0 j) 2 = kGrid3 L j 2 := rfl
    obtain ⟨hc, hs⟩ := hk_neg0 (j 0)
    have hc0 : Real.cos (kGrid3 L (flip0 j) 0) = Real.cos (kGrid3 L j 0) := by rw [hk0, hc]; rfl
    have hs0 : Real.sin (kGrid3 L (flip0 j) 0) = -Real.sin (kGrid3 L j 0) := by rw [hk0, hs]; rfl
    dsimp only [fRaw, gOrb]
    rw [hE_flip0 j, (fccSinVec_components _).1, (fccSinVec_components _).1, Real.sin_add, Real.sin_add,
      hc0, hs0, hk1, hk2]
    ring
  obtain ⟨K, hLK⟩ := hLeven
  have hLK2 : L = K + K := hLK
  let shift1 : Equiv.Perm (Fin 3 → Fin L) :=
    { toFun := fun j => ![j 0, ⟨((j 1).val + K) % L, Nat.mod_lt _ hL⟩, j 2]
      invFun := fun j => ![j 0, ⟨((j 1).val + K) % L, Nat.mod_lt _ hL⟩, j 2]
      left_inv := fun j => by
        ext a; fin_cases a
        · rfl
        · change (((j 1).val + K) % L + K) % L = (j 1).val
          have hj1 := (j 1).isLt
          by_cases hlt : (j 1).val < K
          · have h1 : (j 1).val + K < L := by omega
            rw [Nat.mod_eq_of_lt h1]
            have h2 : (j 1).val + K + K = (j 1).val + L := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj1]
          · have hge : K ≤ (j 1).val := by omega
            have hsub : (j 1).val + K - L < L := by omega
            have h1 : ((j 1).val + K) % L = (j 1).val - K := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]; omega
            rw [h1, show (j 1).val - K + K = (j 1).val by omega, Nat.mod_eq_of_lt hj1]
        · rfl
      right_inv := fun j => by
        ext a; fin_cases a
        · rfl
        · change (((j 1).val + K) % L + K) % L = (j 1).val
          have hj1 := (j 1).isLt
          by_cases hlt : (j 1).val < K
          · have h1 : (j 1).val + K < L := by omega
            rw [Nat.mod_eq_of_lt h1]
            have h2 : (j 1).val + K + K = (j 1).val + L := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj1]
          · have hge : K ≤ (j 1).val := by omega
            have hsub : (j 1).val + K - L < L := by omega
            have h1 : ((j 1).val + K) % L = (j 1).val - K := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]; omega
            rw [h1, show (j 1).val - K + K = (j 1).val by omega, Nat.mod_eq_of_lt hj1]
        · rfl }
  have hk_shift1 : ∀ j : Fin 3 → Fin L,
      Real.cos (kGrid3 L (shift1 j) 1) = -Real.cos (kGrid3 L j 1) ∧
      Real.sin (kGrid3 L (shift1 j) 1) = -Real.sin (kGrid3 L j 1) := by
    intro j
    have hpi : 2 * Real.pi * (K : ℝ) / (L : ℝ) = Real.pi := by
      have hKL : (L : ℝ) = 2 * (K : ℝ) := by exact_mod_cast (by omega : L = 2 * K)
      calc 2 * Real.pi * (K : ℝ) / (L : ℝ)
          = Real.pi * (2 * (K : ℝ)) / (2 * (K : ℝ)) := by rw [hKL]; ring
        _ = Real.pi := mul_div_cancel_right₀ Real.pi (by exact_mod_cast (by omega : 2 * K ≠ 0))
    change Real.cos (2 * Real.pi * ((((j 1).val + K) % L : ℕ) : ℝ) / (L : ℝ)) = _ ∧
      Real.sin (2 * Real.pi * ((((j 1).val + K) % L : ℕ) : ℝ) / (L : ℝ)) = _
    by_cases hlt : (j 1).val < K
    · rw [Nat.mod_eq_of_lt (by omega : (j 1).val + K < L), Nat.cast_add]
      have harg : 2 * Real.pi * (((j 1).val : ℝ) + (K : ℝ)) / (L : ℝ) =
          kGrid3 L j 1 + Real.pi := by
        calc 2 * Real.pi * (((j 1).val : ℝ) + (K : ℝ)) / (L : ℝ)
            = kGrid3 L j 1 + 2 * Real.pi * (K : ℝ) / (L : ℝ) := by unfold kGrid3; ring
          _ = kGrid3 L j 1 + Real.pi := by rw [hpi]
      rw [harg]
      exact ⟨Real.cos_add_pi _, Real.sin_add_pi _⟩
    · have hge : K ≤ (j 1).val := by omega
      have hsub : (j 1).val + K - L < L := by omega
      have hmod : ((j 1).val + K) % L = (j 1).val - K := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]; omega
      rw [hmod, Nat.cast_sub hge]
      have harg : 2 * Real.pi * (((j 1).val : ℝ) - (K : ℝ)) / (L : ℝ) =
          kGrid3 L j 1 - Real.pi := by
        calc 2 * Real.pi * (((j 1).val : ℝ) - (K : ℝ)) / (L : ℝ)
            = kGrid3 L j 1 - 2 * Real.pi * (K : ℝ) / (L : ℝ) := by unfold kGrid3; ring
          _ = kGrid3 L j 1 - Real.pi := by rw [hpi]
      rw [harg]
      exact ⟨Real.cos_sub_pi _, Real.sin_sub_pi _⟩
  have hE_eq_ab : ∀ j : Fin 3 → Fin L,
      let c0 := Real.cos (kGrid3 L j 0)
      let c1 := Real.cos (kGrid3 L j 1)
      let c2 := Real.cos (kGrid3 L j 2)
      FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 L j) = Real.sqrt (
        (1 / 4 : ℝ) * (1 - c0 ^ 2) * (c1 + c2) ^ 2 +
        (1 / 4 : ℝ) * (1 - c1 ^ 2) * (c0 + c2) ^ 2 +
        (1 / 4 : ℝ) * (1 - c2 ^ 2) * (c0 + c1) ^ 2 +
        (m + r4 * (6 - 2 * (c0 * c1 + c0 * c2 + c1 * c2)) ^ 2) ^ 2) ∧
      FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 L (shift1 j)) = Real.sqrt (
        (1 / 4 : ℝ) * (1 - c0 ^ 2) * (c2 - c1) ^ 2 +
        (1 / 4 : ℝ) * (1 - c1 ^ 2) * (c0 + c2) ^ 2 +
        (1 / 4 : ℝ) * (1 - c2 ^ 2) * (c0 - c1) ^ 2 +
        (m + r4 * (6 - 2 * (-c0 * c1 + c0 * c2 - c1 * c2)) ^ 2) ^ 2) := by
    intro j c0 c1 c2
    have hk0 : kGrid3 L (shift1 j) 0 = kGrid3 L j 0 := rfl
    have hk2 : kGrid3 L (shift1 j) 2 = kGrid3 L j 2 := rfl
    obtain ⟨hc1, hs1⟩ := hk_shift1 j
    have hs0sq : Real.sin (kGrid3 L j 0) ^ 2 = 1 - c0 ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (kGrid3 L j 0)]
    have hs1sq : Real.sin (kGrid3 L j 1) ^ 2 = 1 - c1 ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (kGrid3 L j 1)]
    have hs2sq : Real.sin (kGrid3 L j 2) ^ 2 = 1 - c2 ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (kGrid3 L j 2)]
    constructor
    · unfold FCCDiracWalk3D.fccEnergyW4 FCCDiracWalk3D.fccDispSqW4 FCCDiracWalk3D.fccWilson4
      rw [Fin.sum_univ_three, (fccSinVec_components _).1, (fccSinVec_components _).2.1,
        (fccSinVec_components _).2.2, FCCDiracWalk3D.fccLap_closed]
      congr 1
      calc ((1 / 2 : ℝ) * Real.sin (kGrid3 L j 0) * (c1 + c2)) ^ 2 +
            ((1 / 2 : ℝ) * Real.sin (kGrid3 L j 1) * (c0 + c2)) ^ 2 +
            ((1 / 2 : ℝ) * Real.sin (kGrid3 L j 2) * (c0 + c1)) ^ 2 +
            (m + r4 * (6 - 2 * (c0 * c1 + c0 * c2 + c1 * c2)) ^ 2) ^ 2
          = (1 / 4 : ℝ) * Real.sin (kGrid3 L j 0) ^ 2 * (c1 + c2) ^ 2 +
            (1 / 4 : ℝ) * Real.sin (kGrid3 L j 1) ^ 2 * (c0 + c2) ^ 2 +
            (1 / 4 : ℝ) * Real.sin (kGrid3 L j 2) ^ 2 * (c0 + c1) ^ 2 +
            (m + r4 * (6 - 2 * (c0 * c1 + c0 * c2 + c1 * c2)) ^ 2) ^ 2 := by ring
        _ = _ := by rw [hs0sq, hs1sq, hs2sq]
    · unfold FCCDiracWalk3D.fccEnergyW4 FCCDiracWalk3D.fccDispSqW4 FCCDiracWalk3D.fccWilson4
      rw [Fin.sum_univ_three, (fccSinVec_components _).1, (fccSinVec_components _).2.1,
        (fccSinVec_components _).2.2, FCCDiracWalk3D.fccLap_closed, hk0, hk2, hc1, hs1]
      congr 1
      calc ((1 / 2 : ℝ) * Real.sin (kGrid3 L j 0) * (-c1 + c2)) ^ 2 +
            ((1 / 2 : ℝ) * (-Real.sin (kGrid3 L j 1)) * (c0 + c2)) ^ 2 +
            ((1 / 2 : ℝ) * Real.sin (kGrid3 L j 2) * (c0 + -c1)) ^ 2 +
            (m + r4 * (6 - 2 * (c0 * -c1 + c0 * c2 + -c1 * c2)) ^ 2) ^ 2
          = (1 / 4 : ℝ) * Real.sin (kGrid3 L j 0) ^ 2 * (c2 - c1) ^ 2 +
            (1 / 4 : ℝ) * Real.sin (kGrid3 L j 1) ^ 2 * (c0 + c2) ^ 2 +
            (1 / 4 : ℝ) * Real.sin (kGrid3 L j 2) ^ 2 * (c0 - c1) ^ 2 +
            (m + r4 * (6 - 2 * (-c0 * c1 + c0 * c2 - c1 * c2)) ^ 2) ^ 2 := by ring
        _ = _ := by rw [hs0sq, hs1sq, hs2sq]
  have hpair_nn : ∀ j : Fin 3 → Fin L, 0 ≤ gOrb j + gOrb (shift1 j) := by
    intro j
    obtain ⟨hEA, hEB⟩ := hE_eq_ab j
    have hk0 : kGrid3 L (shift1 j) 0 = kGrid3 L j 0 := rfl
    have hk2 : kGrid3 L (shift1 j) 2 = kGrid3 L j 2 := rfl
    obtain ⟨hc1, _⟩ := hk_shift1 j
    have hcalc : gOrb j + gOrb (shift1 j) = Real.sin (kGrid3 L j 0) ^ 2 *
        (Real.cos (kGrid3 L j 1) * (Real.cos (kGrid3 L j 1) + Real.cos (kGrid3 L j 2)) /
          FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 L j) +
        (-Real.cos (kGrid3 L j 1)) * (-Real.cos (kGrid3 L j 1) + Real.cos (kGrid3 L j 2)) /
          FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 L (shift1 j))) := by
      dsimp only [gOrb]; rw [hk0, hk2, hc1]; ring
    rw [hcalc, hEA, hEB]
    exact mul_nonneg (sq_nonneg _)
      (fcc_2orbit_general_nonneg r4 m _ _ _ hr4 hm
        (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
  let j0 : Fin 3 → Fin L := ![⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
  have hj0_pos : 0 < gOrb j0 + gOrb (shift1 j0) := by
    have hk0_val : kGrid3 L j0 0 = 2 * Real.pi / (L : ℝ) := by
      simp [j0, kGrid3]
    have hk1_val : kGrid3 L j0 1 = 0 := by simp [j0, kGrid3]
    have hk2_val : kGrid3 L j0 2 = 0 := by simp [j0, kGrid3]
    have h4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    have hs0_pos : 0 < Real.sin (2 * Real.pi / (L : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ hL_pos]; nlinarith [Real.pi_pos]
    have hE0_pos := (fccProj_spectral_laws r4 m hr4 hm (kGrid3 L j0)).1
    have h0_pos : 0 < gOrb j0 := by
      dsimp only [gOrb]
      rw [hk0_val, hk1_val, hk2_val, Real.cos_zero]
      exact div_pos (by positivity) hE0_pos
    have hshift_zero : gOrb (shift1 j0) = 0 := by
      dsimp only [gOrb]
      have hk2' : kGrid3 L (shift1 j0) 2 = 0 := hk2_val
      have hc1' : Real.cos (kGrid3 L (shift1 j0) 1) = -1 := by
        rw [(hk_shift1 j0).1, hk1_val, Real.cos_zero]
      rw [hk2', hc1', Real.cos_zero]
      ring
    linarith
  have h2g : 2 * ∑ j : Fin 3 → Fin L, gOrb j = ∑ j : Fin 3 → Fin L, (gOrb j + gOrb (shift1 j)) := by
    have hcomp := Equiv.sum_comp shift1 gOrb
    rw [two_mul]
    nth_rw 2 [← hcomp]
    rw [← Finset.sum_add_distrib]
  have hsum_g_pos : 0 < ∑ j : Fin 3 → Fin L, (gOrb j + gOrb (shift1 j)) :=
    lt_of_lt_of_le hj0_pos
      (Finset.single_le_sum (fun j _ => hpair_nn j) (Finset.mem_univ j0))
  have hf_sum_pos : 0 < ∑ j : Fin 3 → Fin L, fRaw j := by linarith
  have hre_pos : 0 < (fccDirac_CCR_t0 L r4 m ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] (0, 0) (1, 1)).re := by
    rw [hre_entry]
    have hL_pos : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
    exact mul_pos (one_div_pos.mpr hL_pos) hf_sum_pos
  refine ⟨hre_pos, ?_⟩
  intro h0
  have he := congrArg Complex.re (congrFun (congrFun h0 (0, 0)) (1, 1))
  rw [Matrix.zero_apply, Complex.zero_re] at he
  linarith

private noncomputable def carTerm3 (L : ℕ) (m : Fin 3 → Fin L) : ℝ :=
  if 3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) = 0
  then 0
  else Real.cos (kGrid3 L m 0 + kGrid3 L m 1) /
    Real.sqrt (3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))

private noncomputable def carCosTerm3 (L : ℕ) (m : Fin 3 → Fin L) : ℝ :=
  if 3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) = 0
  then 0
  else Real.cos (kGrid3 L m 0) * Real.cos (kGrid3 L m 1) /
    Real.sqrt (3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))

private noncomputable def orb4 (a b c : ℝ) : ℝ :=
  let p := a * b
  let q := a * c
  let r := b * c
  let d1 := 3 - p - q - r
  let d2 := 3 - p + q + r
  let d3 := 3 + p - q + r
  let d4 := 3 + p + q - r
  p * (1 / Real.sqrt d1 + 1 / Real.sqrt d2 - 1 / Real.sqrt d3 - 1 / Real.sqrt d4)

private lemma orb4_nonneg {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1)
    (hlt : a < 1 ∨ b < 1 ∨ c < 1) :
    0 ≤ orb4 a b c := by
  set p := a * b
  set q := a * c
  set r := b * c
  set d1 := 3 - p - q - r
  set d2 := 3 - p + q + r
  set d3 := 3 + p - q + r
  set d4 := 3 + p + q - r
  have hp0 : 0 ≤ p := mul_nonneg ha0 hb0
  have hp1 : p ≤ 1 := by dsimp only [p]; nlinarith
  have hq0 : 0 ≤ q := mul_nonneg ha0 hc0
  have hq1 : q ≤ 1 := by dsimp only [q]; nlinarith
  have hr0 : 0 ≤ r := mul_nonneg hb0 hc0
  have hr1 : r ≤ 1 := by dsimp only [r]; nlinarith
  have hsum_lt : p + q + r < 3 := by
    rcases hlt with ha | hb | hc
    · have h1 : a * b ≤ a := mul_le_of_le_one_right ha0 hb1
      have h2 : a * c ≤ a := mul_le_of_le_one_right ha0 hc1
      linarith
    · have h1 : a * b ≤ b := mul_le_of_le_one_left hb0 ha1
      have h2 : b * c ≤ b := mul_le_of_le_one_right hb0 hc1
      linarith
    · have h1 : a * c ≤ c := mul_le_of_le_one_left hc0 ha1
      have h2 : b * c ≤ c := mul_le_of_le_one_left hc0 hb1
      linarith
  have hd1 : 0 < d1 := by dsimp only [d1]; linarith
  have hd2 : 0 < d2 := by dsimp only [d2]; linarith
  have hd3 : 0 < d3 := by dsimp only [d3]; nlinarith
  have hd4 : 0 < d4 := by dsimp only [d4]; nlinarith
  have hprod_le : d1 * d2 ≤ d3 * d4 := by
    have hid : d3 * d4 - d1 * d2 = 4 * a * b * (3 + c ^ 2) := by
      dsimp only [d1, d2, d3, d4, p, q, r]; ring
    have hnn : 0 ≤ 4 * a * b * (3 + c ^ 2) := by positivity
    linarith
  have hharm_le : (3 + p) * (d1 * d2) ≤ (3 - p) * (d3 * d4) := by
    have hid : (3 - p) * (d3 * d4) - (3 + p) * (d1 * d2) =
        2 * a * b * (9 - a ^ 2 * b ^ 2 + 6 * c ^ 2 + c ^ 2 * (a ^ 2 + b ^ 2)) := by
      dsimp only [d1, d2, d3, d4, p, q, r]; ring
    have ha2b2 : a ^ 2 * b ^ 2 ≤ 1 := by nlinarith
    have hnn : 0 ≤ 2 * a * b * (9 - a ^ 2 * b ^ 2 + 6 * c ^ 2 + c ^ 2 * (a ^ 2 + b ^ 2)) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ha0) hb0) ?_
      have h1 : 0 ≤ 9 - a ^ 2 * b ^ 2 := by linarith
      have h2 : 0 ≤ 6 * c ^ 2 := by positivity
      have h3 : 0 ≤ c ^ 2 * (a ^ 2 + b ^ 2) := by positivity
      linarith
    linarith
  have hinv_prod : 1 / Real.sqrt (d3 * d4) ≤ 1 / Real.sqrt (d1 * d2) := by
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hd1 hd2))
    exact Real.sqrt_le_sqrt hprod_le
  have hinv_sum : 1 / d3 + 1 / d4 ≤ 1 / d1 + 1 / d2 := by
    have hL : 1 / d3 + 1 / d4 = 2 * (3 + p) / (d3 * d4) := by
      field_simp [hd3.ne', hd4.ne']; dsimp only [d3, d4]; ring
    have hR : 1 / d1 + 1 / d2 = 2 * (3 - p) / (d1 * d2) := by
      field_simp [hd1.ne', hd2.ne']; dsimp only [d1, d2]; ring
    rw [hL, hR, div_le_div_iff₀ (mul_pos hd3 hd4) (mul_pos hd1 hd2)]
    linarith
  have hsq_sum : (1 / Real.sqrt d3 + 1 / Real.sqrt d4) ^ 2 ≤
      (1 / Real.sqrt d1 + 1 / Real.sqrt d2) ^ 2 := by
    have h1 : (1 / Real.sqrt d3 + 1 / Real.sqrt d4) ^ 2 =
        1 / d3 + 1 / d4 + 2 * (1 / Real.sqrt (d3 * d4)) := by
      rw [add_sq, div_pow, div_pow, one_pow, Real.sq_sqrt hd3.le, Real.sq_sqrt hd4.le,
        mul_assoc 2, div_mul_div_comm, one_mul, ← Real.sqrt_mul hd3.le]
      ring
    have h2 : (1 / Real.sqrt d1 + 1 / Real.sqrt d2) ^ 2 =
        1 / d1 + 1 / d2 + 2 * (1 / Real.sqrt (d1 * d2)) := by
      rw [add_sq, div_pow, div_pow, one_pow, Real.sq_sqrt hd1.le, Real.sq_sqrt hd2.le,
        mul_assoc 2, div_mul_div_comm, one_mul, ← Real.sqrt_mul hd1.le]
      ring
    rw [h1, h2]
    linarith
  have hlin : 1 / Real.sqrt d3 + 1 / Real.sqrt d4 ≤ 1 / Real.sqrt d1 + 1 / Real.sqrt d2 := by
    have ha_nn : 0 ≤ 1 / Real.sqrt d3 + 1 / Real.sqrt d4 := by positivity
    have hb_nn : 0 ≤ 1 / Real.sqrt d1 + 1 / Real.sqrt d2 := by positivity
    nlinarith
  dsimp only [orb4]
  exact mul_nonneg hp0 (by linarith)

private lemma orb4_axial_bounds {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t < 1) :
    (1 / 2 : ℝ) * (1 - 1 / Real.sqrt 3) ≤ orb4 t 1 1 ∧
    1 / Real.sqrt 3 ≤ orb4 1 1 t := by
  have ht0 : 0 < t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have h2t1 : 0 < 2 * (1 - t) := by linarith
  have h2t2 : 0 < 2 * (1 + t) := by linarith
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hb1 : (1 / 2 : ℝ) * (1 - 1 / Real.sqrt 3) ≤ orb4 t 1 1 := by
    have hval : orb4 t 1 1 = t * (1 / Real.sqrt (2 * (1 - t)) - 1 / Real.sqrt (2 * (1 + t))) := by
      unfold orb4
      dsimp only
      have h4 : Real.sqrt (3 - t * 1 + t * 1 + 1 * 1) = 2 := by
        rw [show (3 - t * 1 + t * 1 + 1 * 1 : ℝ) = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
      have h4' : Real.sqrt (3 + t * 1 - t * 1 + 1 * 1) = 2 := by
        rw [show (3 + t * 1 - t * 1 + 1 * 1 : ℝ) = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
      have hd1 : 3 - t * 1 - t * 1 - 1 * 1 = 2 * (1 - t) := by ring
      have hd4 : 3 + t * 1 + t * 1 - 1 * 1 = 2 * (1 + t) := by ring
      rw [hd1, hd4, h4, h4']
      ring
    have h1 : 1 ≤ 1 / Real.sqrt (2 * (1 - t)) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr h2t1), one_mul]
      have hle : 2 * (1 - t) ≤ 1 := by linarith
      calc Real.sqrt (2 * (1 - t)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
        _ = 1 := Real.sqrt_one
    have h2 : -(1 / Real.sqrt 3) ≤ -(1 / Real.sqrt (2 * (1 + t))) := by
      have hle : (3 : ℝ) ≤ 2 * (1 + t) := by linarith
      have hs : Real.sqrt 3 ≤ Real.sqrt (2 * (1 + t)) := Real.sqrt_le_sqrt hle
      have hdiv := one_div_le_one_div_of_le hs3_pos hs
      linarith
    have hdiff_nn : 0 ≤ 1 - 1 / Real.sqrt 3 := by
      have : (1 : ℝ) ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have : 1 / Real.sqrt 3 ≤ 1 := (div_le_one hs3_pos).mpr this
      linarith
    have hbracket : 1 - 1 / Real.sqrt 3 ≤ 1 / Real.sqrt (2 * (1 - t)) - 1 / Real.sqrt (2 * (1 + t)) := by
      linarith
    rw [hval]
    exact mul_le_mul ht1 hbracket hdiff_nn (by linarith)
  have hb2 : 1 / Real.sqrt 3 ≤ orb4 1 1 t := by
    have hval : orb4 1 1 t = 1 / Real.sqrt (2 * (1 - t)) + 1 / Real.sqrt (2 * (1 + t)) - 1 := by
      unfold orb4
      dsimp only
      have hd1 : 3 - 1 * 1 - 1 * t - 1 * t = 2 * (1 - t) := by ring
      have hd2 : 3 - 1 * 1 + 1 * t + 1 * t = 2 * (1 + t) := by ring
      have hd3 : Real.sqrt (3 + 1 * 1 - 1 * t + 1 * t) = 2 := by
        rw [show (3 + 1 * 1 - 1 * t + 1 * t : ℝ) = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
      have hd4 : Real.sqrt (3 + 1 * 1 + 1 * t - 1 * t) = 2 := by
        rw [show (3 + 1 * 1 + 1 * t - 1 * t : ℝ) = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
      rw [hd1, hd2, hd3, hd4]
      ring
    have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
    have h1mt2_le : 1 - t ^ 2 ≤ 3 / 4 := by nlinarith
    have hsq_ge : (1 + 1 / Real.sqrt 3) ^ 2 ≤
        (1 / Real.sqrt (2 * (1 - t)) + 1 / Real.sqrt (2 * (1 + t))) ^ 2 := by
      have hLHS : (1 + 1 / Real.sqrt 3) ^ 2 = 4 / 3 + 2 / Real.sqrt 3 := by
        rw [add_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring
      have hRHS : (1 / Real.sqrt (2 * (1 - t)) + 1 / Real.sqrt (2 * (1 + t))) ^ 2 =
          1 / (1 - t ^ 2) + 1 / Real.sqrt (1 - t ^ 2) := by
        have hmul : (2 * (1 - t)) * (2 * (1 + t)) = 4 * (1 - t ^ 2) := by ring
        have heq1 : 1 / (2 * (1 - t)) + 1 / (2 * (1 + t)) = 1 / (1 - t ^ 2) := by
          field_simp [h1mt.ne', h1pt.ne']; ring
        have heq2 : 2 * (1 / Real.sqrt (2 * (1 - t))) * (1 / Real.sqrt (2 * (1 + t))) =
            1 / Real.sqrt (1 - t ^ 2) := by
          rw [mul_assoc 2, div_mul_div_comm, one_mul, ← Real.sqrt_mul h2t1.le, hmul,
            Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          field_simp [Real.sqrt_ne_zero'.mpr h1mt2_pos]
        rw [add_sq, div_pow, div_pow, one_pow, Real.sq_sqrt h2t1.le, Real.sq_sqrt h2t2.le, heq2]
        linarith
      have hc1 : 4 / 3 ≤ 1 / (1 - t ^ 2) := by
        rw [show (4 / 3 : ℝ) = 1 / (3 / 4) by norm_num]
        exact one_div_le_one_div_of_le h1mt2_pos h1mt2_le
      have hc2 : 2 / Real.sqrt 3 ≤ 1 / Real.sqrt (1 - t ^ 2) := by
        have hs_le : Real.sqrt (1 - t ^ 2) ≤ Real.sqrt 3 / 2 := by
          have h := Real.sqrt_le_sqrt h1mt2_le
          rwa [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
        have hinv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1mt2_pos) hs_le
        rwa [one_div_div] at hinv
      rw [hLHS, hRHS]
      linarith
    have hsum_ge : 1 + 1 / Real.sqrt 3 ≤ 1 / Real.sqrt (2 * (1 - t)) + 1 / Real.sqrt (2 * (1 + t)) := by
      have hL : 0 ≤ 1 + 1 / Real.sqrt 3 := by positivity
      have hR : 0 ≤ 1 / Real.sqrt (2 * (1 - t)) + 1 / Real.sqrt (2 * (1 + t)) := by positivity
      nlinarith
    rw [hval]
    linarith
  exact ⟨hb1, hb2⟩

private lemma abs_cos_kGrid_lt_one {L : ℕ} (hL : 0 < L) (_hLeven : Even L)
    (j : Fin L) (hj0 : j.val ≠ 0) (hjhalf : j.val ≠ L / 2) :
    |Real.cos (2 * Real.pi * (j.val : ℝ) / (L : ℝ))| < 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  set θ := 2 * Real.pi * (j.val : ℝ) / (L : ℝ)
  have hθ0 : 0 < θ := by
    have hj_pos : (0 : ℝ) < (j.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
    positivity
  have hθ2 : θ < 2 * Real.pi := by
    have hj_lt : (j.val : ℝ) < (L : ℝ) := by exact_mod_cast j.isLt
    rw [show θ = 2 * Real.pi * ((j.val : ℝ) / (L : ℝ)) by ring]
    have hdiv : (j.val : ℝ) / (L : ℝ) < 1 := (div_lt_one hL_pos).mpr hj_lt
    nlinarith [Real.pi_pos]
  have hno1 : Real.cos θ ≠ 1 := by
    intro h1
    by_cases hpi : θ ≤ Real.pi
    · have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi hθ0
      rw [Real.cos_zero] at hlt
      linarith
    · have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith : 0 < 2 * Real.pi - θ)
      rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt
      linarith
  have hnom1 : Real.cos θ ≠ -1 := by
    intro hm1
    have hpi_ne : θ ≠ Real.pi := by
      intro heq
      have hmul := congrArg (· * (L : ℝ)) heq
      have h1 : 2 * Real.pi * (j.val : ℝ) = Real.pi * (L : ℝ) := by
        calc 2 * Real.pi * (j.val : ℝ) = θ * (L : ℝ) := by dsimp [θ]; field_simp [hL_pos.ne']
          _ = Real.pi * (L : ℝ) := hmul
      have h2j : (2 * j.val : ℝ) = (L : ℝ) := by
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        nlinarith
      have h2j_nat : 2 * j.val = L := by exact_mod_cast h2j
      exact hjhalf (by omega)
    rcases lt_or_gt_of_ne hpi_ne with hlt | hgt
    · have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hlt
      rw [Real.cos_pi] at hc
      linarith
    · have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * Real.pi - θ)
        le_rfl (by linarith : 2 * Real.pi - θ < Real.pi)
      rw [Real.cos_two_pi_sub, Real.cos_pi] at hc
      linarith
  have hle := Real.abs_cos_le_one θ
  rcases hle.eq_or_lt with heq | hlt
  · exfalso
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp heq with h1 | hm1
    · exact hno1 h1
    · exact hnom1 hm1
  · exact hlt

private lemma orb4_sign_eq (a0 a1 a2 : ℝ) :
    ∀ s0 s1 s2 : ℝ, s0 = 1 ∨ s0 = -1 → s1 = 1 ∨ s1 = -1 → s2 = 1 ∨ s2 = -1 →
      ∀ u0 u1 u2 : ℝ, u0 = s0 * a0 → u1 = s1 * a1 → u2 = s2 * a2 →
        u0 * u1 / Real.sqrt (3 - (u0 * u1 + u0 * u2 + u1 * u2)) +
        u0 * u1 / Real.sqrt (3 - (u0 * u1 - u0 * u2 - u1 * u2)) -
        u0 * u1 / Real.sqrt (3 - (-u0 * u1 + u0 * u2 - u1 * u2)) -
        u0 * u1 / Real.sqrt (3 - (-u0 * u1 - u0 * u2 + u1 * u2)) = orb4 a0 a1 a2 := by
  intro s0 s1 s2 hs0 hs1 hs2 u0 u1 u2 hu0 hu1 hu2
  rw [hu0, hu1, hu2]
  unfold orb4
  rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
    ring_nf

private lemma three_mul_fccDisp (x y z : ℝ) :
    3 * QuantumMotionAndTunnelling.fccDisp x y z =
      3 - (Real.cos x * Real.cos y + Real.cos x * Real.cos z + Real.cos y * Real.cos z) := by
  rw [QuantumMotionAndTunnelling.CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1]
  ring

private def shKFin {L : ℕ} (hL : 0 < L) (K : ℕ) (j : Fin L) : Fin L :=
  ⟨(j.val + K) % L, Nat.mod_lt _ hL⟩

private lemma shKFin_invol {L K : ℕ} (hL : 0 < L) (hLK : L = 2 * K) (j : Fin L) :
    shKFin hL K (shKFin hL K j) = j := by
  apply Fin.ext
  have hj := j.isLt
  by_cases hlt : j.val < K
  · have h1 : j.val + K < L := by omega
    dsimp [shKFin]
    rw [Nat.mod_eq_of_lt h1]
    have h2 : j.val + K + K = j.val + L := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have hge : K ≤ j.val := by omega
    have hsub : j.val + K - L < L := by omega
    dsimp [shKFin]
    have h1 : (j.val + K) % L = j.val - K := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]; omega
    rw [h1, show j.val - K + K = j.val by omega, Nat.mod_eq_of_lt hj]

private lemma cos_kGrid1_shKFin {L K : ℕ} (hL : 0 < L) (_hK : 0 < K) (hLK : L = 2 * K) (j : Fin L) :
    Real.cos (kGrid1 L (shKFin hL K j)) = -Real.cos (kGrid1 L j) := by
  have hpi : 2 * Real.pi * (K : ℝ) / (L : ℝ) = Real.pi := by
    have hKL : (L : ℝ) = 2 * (K : ℝ) := by exact_mod_cast hLK
    calc 2 * Real.pi * (K : ℝ) / (L : ℝ)
        = Real.pi * (2 * (K : ℝ)) / (2 * (K : ℝ)) := by rw [hKL]; ring
      _ = Real.pi := mul_div_cancel_right₀ Real.pi (by exact_mod_cast (by omega : 2 * K ≠ 0))
  simp only [shKFin, kGrid1, Fin.val_mk]
  by_cases hlt : j.val < K
  · rw [Nat.mod_eq_of_lt (by omega : j.val + K < L), Nat.cast_add]
    have harg : 2 * Real.pi * ((j.val : ℝ) + (K : ℝ)) / (L : ℝ) =
        2 * Real.pi * (j.val : ℝ) / (L : ℝ) + Real.pi := by
      calc 2 * Real.pi * ((j.val : ℝ) + (K : ℝ)) / (L : ℝ)
          = 2 * Real.pi * (j.val : ℝ) / (L : ℝ) + 2 * Real.pi * (K : ℝ) / (L : ℝ) := by ring
        _ = 2 * Real.pi * (j.val : ℝ) / (L : ℝ) + Real.pi := by rw [hpi]
    rw [harg]
    exact Real.cos_add_pi _
  · have hge : K ≤ j.val := by omega
    have hsub : j.val + K - L < L := by omega
    have hmod : (j.val + K) % L = j.val - K := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]; omega
    rw [hmod, Nat.cast_sub hge]
    have harg : 2 * Real.pi * ((j.val : ℝ) - (K : ℝ)) / (L : ℝ) =
        2 * Real.pi * (j.val : ℝ) / (L : ℝ) - Real.pi := by
      calc 2 * Real.pi * ((j.val : ℝ) - (K : ℝ)) / (L : ℝ)
          = 2 * Real.pi * (j.val : ℝ) / (L : ℝ) - 2 * Real.pi * (K : ℝ) / (L : ℝ) := by ring
        _ = 2 * Real.pi * (j.val : ℝ) / (L : ℝ) - Real.pi := by rw [hpi]
    rw [harg]
    exact Real.cos_sub_pi _

private lemma carTerm3_sum_eq_carCosTerm3_sum (L : ℕ) (hL : 0 < L) :
    ∑ m : Fin 3 → Fin L, carTerm3 L m = ∑ m : Fin 3 → Fin L, carCosTerm3 L m := by
  have hneg_inv : ∀ i : Fin L, negFinEquiv L hL (negFinEquiv L hL i) = i :=
    fun i => (negFinEquiv L hL).apply_symm_apply i
  let flip0 : Equiv.Perm (Fin 3 → Fin L) :=
    { toFun := fun m => ![negFinEquiv L hL (m 0), m 1, m 2]
      invFun := fun m => ![negFinEquiv L hL (m 0), m 1, m 2]
      left_inv := fun m => by ext a; fin_cases a <;> simp [hneg_inv]
      right_inv := fun m => by ext a; fin_cases a <;> simp [hneg_inv] }
  have hk_neg0 : ∀ i : Fin L,
      Real.cos (kGrid1 L (negFinEquiv L hL i)) = Real.cos (kGrid1 L i) ∧
      Real.sin (kGrid1 L (negFinEquiv L hL i)) = -Real.sin (kGrid1 L i) := by
    intro i
    dsimp only [negFinEquiv, Equiv.coe_fn_mk]
    by_cases hi : i.val = 0
    · simp [kGrid1, hi]
    · have hlt : L - i.val < L := by have := i.isLt; omega
      simp only [kGrid1]
      rw [Nat.mod_eq_of_lt hlt, Nat.cast_sub i.isLt.le]
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      rw [show 2 * Real.pi * ((L : ℝ) - (i.val : ℝ)) / (L : ℝ) =
        2 * Real.pi - 2 * Real.pi * (i.val : ℝ) / (L : ℝ) by field_simp [hLne]]
      exact ⟨Real.cos_two_pi_sub _, Real.sin_two_pi_sub _⟩
  have h2 : 2 * ∑ m : Fin 3 → Fin L, carTerm3 L m = 2 * ∑ m : Fin 3 → Fin L, carCosTerm3 L m := by
    have hcomp := Equiv.sum_comp flip0 (carTerm3 L)
    rw [two_mul]
    nth_rw 2 [← hcomp]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hk0 : kGrid3 L (flip0 m) 0 = kGrid1 L (negFinEquiv L hL (m 0)) := rfl
    have hk1 : kGrid3 L (flip0 m) 1 = kGrid3 L m 1 := rfl
    have hk2 : kGrid3 L (flip0 m) 2 = kGrid3 L m 2 := rfl
    obtain ⟨hc, hs⟩ := hk_neg0 (m 0)
    have hc0 : Real.cos (kGrid3 L (flip0 m) 0) = Real.cos (kGrid3 L m 0) := by rw [hk0, hc]; rfl
    have hs0 : Real.sin (kGrid3 L (flip0 m) 0) = -Real.sin (kGrid3 L m 0) := by rw [hk0, hs]; rfl
    have hdisp_eq : 3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L (flip0 m) 0)
          (kGrid3 L (flip0 m) 1) (kGrid3 L (flip0 m) 2) =
        3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) := by
      rw [three_mul_fccDisp, three_mul_fccDisp, hc0, hk1, hk2]
    dsimp only [carTerm3, carCosTerm3]
    rw [hdisp_eq]
    by_cases hz : 3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      rw [Real.cos_add, Real.cos_add, hc0, hs0, hk1]
      ring
  linarith

private def permS12 {L : ℕ} (hL : 0 < L) (K : ℕ) (hLK : L = 2 * K) :
    Equiv.Perm (Fin 3 → Fin L) where
  toFun m := ![shKFin hL K (m 0), shKFin hL K (m 1), m 2]
  invFun m := ![shKFin hL K (m 0), shKFin hL K (m 1), m 2]
  left_inv m := by ext a; fin_cases a <;> simp [shKFin_invol hL hLK]
  right_inv m := by ext a; fin_cases a <;> simp [shKFin_invol hL hLK]

private def permS02 {L : ℕ} (hL : 0 < L) (K : ℕ) (hLK : L = 2 * K) :
    Equiv.Perm (Fin 3 → Fin L) where
  toFun m := ![shKFin hL K (m 0), m 1, shKFin hL K (m 2)]
  invFun m := ![shKFin hL K (m 0), m 1, shKFin hL K (m 2)]
  left_inv m := by ext a; fin_cases a <;> simp [shKFin_invol hL hLK]
  right_inv m := by ext a; fin_cases a <;> simp [shKFin_invol hL hLK]

private def permS01 {L : ℕ} (hL : 0 < L) (K : ℕ) (hLK : L = 2 * K) :
    Equiv.Perm (Fin 3 → Fin L) where
  toFun m := ![m 0, shKFin hL K (m 1), shKFin hL K (m 2)]
  invFun m := ![m 0, shKFin hL K (m 1), shKFin hL K (m 2)]
  left_inv m := by ext a; fin_cases a <;> simp [shKFin_invol hL hLK]
  right_inv m := by ext a; fin_cases a <;> simp [shKFin_invol hL hLK]

private noncomputable def H4Orb {L : ℕ} (hL : 0 < L) (K : ℕ) (hLK : L = 2 * K)
    (m : Fin 3 → Fin L) : ℝ :=
  carCosTerm3 L m + carCosTerm3 L (permS12 hL K hLK m) +
    carCosTerm3 L (permS02 hL K hLK m) + carCosTerm3 L (permS01 hL K hLK m)

private lemma H4Orb_eq_orb4 {L K : ℕ} (hL : 0 < L) (hK : 0 < K) (hLK : L = 2 * K)
    (m : Fin 3 → Fin L) (hnc : ¬ (∀ a : Fin 3, (m a).val = 0 ∨ (m a).val = K)) :
    H4Orb hL K hLK m =
      orb4 |Real.cos (kGrid3 L m 0)| |Real.cos (kGrid3 L m 1)| |Real.cos (kGrid3 L m 2)| := by
  have hlt_one : |Real.cos (kGrid3 L m 0)| < 1 ∨ |Real.cos (kGrid3 L m 1)| < 1 ∨
      |Real.cos (kGrid3 L m 2)| < 1 := by
    by_contra hnot
    push Not at hnot
    apply hnc
    intro a
    have ha : ¬ |Real.cos (kGrid3 L m a)| < 1 := by fin_cases a <;> simp [hnot]
    dsimp only [kGrid3] at ha
    by_contra h0K
    push Not at h0K
    exact ha (abs_cos_kGrid_lt_one hL ⟨K, by omega⟩ (m a) h0K.1 (by omega))
  set c0 := Real.cos (kGrid3 L m 0)
  set c1 := Real.cos (kGrid3 L m 1)
  set c2 := Real.cos (kGrid3 L m 2)
  set a0 := |c0|
  set a1 := |c1|
  set a2 := |c2|
  have hsum_lt : a0 * a1 + a0 * a2 + a1 * a2 < 3 := by
    have ha0 : a0 ≤ 1 := Real.abs_cos_le_one _
    have ha1 : a1 ≤ 1 := Real.abs_cos_le_one _
    have ha2 : a2 ≤ 1 := Real.abs_cos_le_one _
    rcases hlt_one with h | h | h
    · nlinarith [abs_nonneg c0, abs_nonneg c1, abs_nonneg c2]
    · nlinarith [abs_nonneg c0, abs_nonneg c1, abs_nonneg c2]
    · nlinarith [abs_nonneg c0, abs_nonneg c1, abs_nonneg c2]
  have hk_s12_0 : kGrid3 L (permS12 hL K hLK m) 0 = kGrid1 L (shKFin hL K (m 0)) := rfl
  have hk_s12_1 : kGrid3 L (permS12 hL K hLK m) 1 = kGrid1 L (shKFin hL K (m 1)) := rfl
  have hk_s12_2 : kGrid3 L (permS12 hL K hLK m) 2 = kGrid3 L m 2 := rfl
  have hk_s02_0 : kGrid3 L (permS02 hL K hLK m) 0 = kGrid1 L (shKFin hL K (m 0)) := rfl
  have hk_s02_1 : kGrid3 L (permS02 hL K hLK m) 1 = kGrid3 L m 1 := rfl
  have hk_s02_2 : kGrid3 L (permS02 hL K hLK m) 2 = kGrid1 L (shKFin hL K (m 2)) := rfl
  have hk_s01_0 : kGrid3 L (permS01 hL K hLK m) 0 = kGrid3 L m 0 := rfl
  have hk_s01_1 : kGrid3 L (permS01 hL K hLK m) 1 = kGrid1 L (shKFin hL K (m 1)) := rfl
  have hk_s01_2 : kGrid3 L (permS01 hL K hLK m) 2 = kGrid1 L (shKFin hL K (m 2)) := rfl
  have hc0' : Real.cos (kGrid1 L (shKFin hL K (m 0))) = -c0 := cos_kGrid1_shKFin hL hK hLK (m 0)
  have hc1' : Real.cos (kGrid1 L (shKFin hL K (m 1))) = -c1 := cos_kGrid1_shKFin hL hK hLK (m 1)
  have hc2' : Real.cos (kGrid1 L (shKFin hL K (m 2))) = -c2 := cos_kGrid1_shKFin hL hK hLK (m 2)
  have hdisp_vals :
      3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) =
        3 - (c0 * c1 + c0 * c2 + c1 * c2) ∧
      3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L (permS12 hL K hLK m) 0)
          (kGrid3 L (permS12 hL K hLK m) 1) (kGrid3 L (permS12 hL K hLK m) 2) =
        3 - (c0 * c1 - c0 * c2 - c1 * c2) ∧
      3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L (permS02 hL K hLK m) 0)
          (kGrid3 L (permS02 hL K hLK m) 1) (kGrid3 L (permS02 hL K hLK m) 2) =
        3 - (-c0 * c1 + c0 * c2 - c1 * c2) ∧
      3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L (permS01 hL K hLK m) 0)
          (kGrid3 L (permS01 hL K hLK m) 1) (kGrid3 L (permS01 hL K hLK m) 2) =
        3 - (-c0 * c1 - c0 * c2 + c1 * c2) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [three_mul_fccDisp]
    · rw [three_mul_fccDisp, hk_s12_0, hk_s12_1, hk_s12_2, hc0', hc1']
      dsimp only [c0, c1, c2]; ring
    · rw [three_mul_fccDisp, hk_s02_0, hk_s02_1, hk_s02_2, hc0', hc2']
      dsimp only [c0, c1, c2]; ring
    · rw [three_mul_fccDisp, hk_s01_0, hk_s01_1, hk_s01_2, hc1', hc2']
      dsimp only [c0, c1, c2]; ring
  have hnz_all : ∀ x0 x1 x2 : ℝ, |x0| = a0 → |x1| = a1 → |x2| = a2 →
      0 < 3 - (x0 * x1 + x0 * x2 + x1 * x2) := by
    intro x0 x1 x2 hx0 hx1 hx2
    have h1 : x0 * x1 ≤ a0 * a1 := by rw [← hx0, ← hx1, ← abs_mul]; exact le_abs_self _
    have h2 : x0 * x2 ≤ a0 * a2 := by rw [← hx0, ← hx2, ← abs_mul]; exact le_abs_self _
    have h3 : x1 * x2 ≤ a1 * a2 := by rw [← hx1, ← hx2, ← abs_mul]; exact le_abs_self _
    linarith
  have hd_nz0 : (3 - (c0 * c1 + c0 * c2 + c1 * c2)) ≠ 0 :=
    (hnz_all c0 c1 c2 rfl rfl rfl).ne'
  have hd_nz1 : (3 - (c0 * c1 - c0 * c2 - c1 * c2)) ≠ 0 := by
    have hpos := hnz_all (-c0) (-c1) c2 (abs_neg c0) (abs_neg c1) rfl
    have heq : 3 - ((-c0) * (-c1) + (-c0) * c2 + (-c1) * c2) = 3 - (c0 * c1 - c0 * c2 - c1 * c2) := by ring
    linarith
  have hd_nz2 : (3 - (-c0 * c1 + c0 * c2 - c1 * c2)) ≠ 0 := by
    have hpos := hnz_all (-c0) c1 (-c2) (abs_neg c0) rfl (abs_neg c2)
    have heq : 3 - ((-c0) * c1 + (-c0) * (-c2) + c1 * (-c2)) = 3 - (-c0 * c1 + c0 * c2 - c1 * c2) := by ring
    linarith
  have hd_nz3 : (3 - (-c0 * c1 - c0 * c2 + c1 * c2)) ≠ 0 := by
    have hpos := hnz_all c0 (-c1) (-c2) rfl (abs_neg c1) (abs_neg c2)
    have heq : 3 - (c0 * (-c1) + c0 * (-c2) + (-c1) * (-c2)) = 3 - (-c0 * c1 - c0 * c2 + c1 * c2) := by ring
    linarith
  have hH4_c : H4Orb hL K hLK m = c0 * c1 / Real.sqrt (3 - (c0 * c1 + c0 * c2 + c1 * c2)) +
      c0 * c1 / Real.sqrt (3 - (c0 * c1 - c0 * c2 - c1 * c2)) -
      c0 * c1 / Real.sqrt (3 - (-c0 * c1 + c0 * c2 - c1 * c2)) -
      c0 * c1 / Real.sqrt (3 - (-c0 * c1 - c0 * c2 + c1 * c2)) := by
    dsimp only [H4Orb, carCosTerm3]
    rw [hdisp_vals.1, hdisp_vals.2.1, hdisp_vals.2.2.1, hdisp_vals.2.2.2]
    simp only [hd_nz0, hd_nz1, hd_nz2, hd_nz3, ↓reduceIte]
    have h01' : Real.cos (kGrid3 L (permS12 hL K hLK m) 0) *
        Real.cos (kGrid3 L (permS12 hL K hLK m) 1) = c0 * c1 := by
      rw [hk_s12_0, hk_s12_1, hc0', hc1']; ring
    have h02' : Real.cos (kGrid3 L (permS02 hL K hLK m) 0) *
        Real.cos (kGrid3 L (permS02 hL K hLK m) 1) = -(c0 * c1) := by
      rw [hk_s02_0, hk_s02_1, hc0']; dsimp only [c1]; ring
    have h12' : Real.cos (kGrid3 L (permS01 hL K hLK m) 0) *
        Real.cos (kGrid3 L (permS01 hL K hLK m) 1) = -(c0 * c1) := by
      rw [hk_s01_0, hk_s01_1, hc1']; dsimp only [c0]; ring
    rw [h01', h02', h12']
    ring
  rw [hH4_c]
  have hsign : ∀ x : ℝ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ x = s * |x| := fun x => by
    rcases le_total 0 x with hp | hn
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg hp]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos hn]; ring⟩
  obtain ⟨s0, hs0, hx0⟩ := hsign c0
  obtain ⟨s1, hs1, hx1⟩ := hsign c1
  obtain ⟨s2, hs2, hx2⟩ := hsign c2
  exact orb4_sign_eq a0 a1 a2 s0 s1 s2 hs0 hs1 hs2 c0 c1 c2 hx0 hx1 hx2

private def cPtFin {L : ℕ} (hL6 : 6 ≤ L) (K : ℕ) (hLK : L = 2 * K) (i : Fin 2) : Fin L :=
  if i = 0 then ⟨0, by omega⟩ else ⟨K, by omega⟩

private def aPtFin {L : ℕ} (hL6 : 6 ≤ L) (i : Fin 2) : Fin L :=
  if i = 0 then ⟨1, by omega⟩ else ⟨L - 1, by omega⟩

private def mapCornerL {L : ℕ} (hL6 : 6 ≤ L) (K : ℕ) (hLK : L = 2 * K)
    (t : Fin 2 × Fin 2 × Fin 2) : Fin 3 → Fin L :=
  ![cPtFin hL6 K hLK t.1, cPtFin hL6 K hLK t.2.1, cPtFin hL6 K hLK t.2.2]

private def mapAx0L {L : ℕ} (hL6 : 6 ≤ L) (K : ℕ) (hLK : L = 2 * K)
    (t : Fin 2 × Fin 2 × Fin 2) : Fin 3 → Fin L :=
  ![aPtFin hL6 t.1, cPtFin hL6 K hLK t.2.1, cPtFin hL6 K hLK t.2.2]

private def mapAx1L {L : ℕ} (hL6 : 6 ≤ L) (K : ℕ) (hLK : L = 2 * K)
    (t : Fin 2 × Fin 2 × Fin 2) : Fin 3 → Fin L :=
  ![cPtFin hL6 K hLK t.1, aPtFin hL6 t.2.1, cPtFin hL6 K hLK t.2.2]

private def mapAx2L {L : ℕ} (hL6 : 6 ≤ L) (K : ℕ) (hLK : L = 2 * K)
    (t : Fin 2 × Fin 2 × Fin 2) : Fin 3 → Fin L :=
  ![cPtFin hL6 K hLK t.1, cPtFin hL6 K hLK t.2.1, aPtFin hL6 t.2.2]

private lemma cPtFin_inj {L K : ℕ} (hL6 : 6 ≤ L) (hLK : L = 2 * K) :
    Function.Injective (cPtFin hL6 K hLK) := by
  intro i j hij
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · rfl
  · simp only [cPtFin, ↓reduceIte, show ((1 : Fin 2) = 0) = False from by decide,
      Fin.ext_iff] at hij; omega
  · simp only [cPtFin, show ((1 : Fin 2) = 0) = False from by decide, ↓reduceIte,
      Fin.ext_iff] at hij; omega
  · rfl

private lemma aPtFin_inj {L : ℕ} (hL6 : 6 ≤ L) :
    Function.Injective (aPtFin hL6) := by
  intro i j hij
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · rfl
  · simp only [aPtFin, ↓reduceIte, show ((1 : Fin 2) = 0) = False from by decide,
      Fin.ext_iff] at hij; omega
  · simp only [aPtFin, show ((1 : Fin 2) = 0) = False from by decide, ↓reduceIte,
      Fin.ext_iff] at hij; omega
  · rfl

private lemma cPtFin_ne_aPtFin {L K : ℕ} (hL6 : 6 ≤ L) (hLK : L = 2 * K) (i j : Fin 2) :
    cPtFin hL6 K hLK i ≠ aPtFin hL6 j := by
  intro h
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    (simp only [cPtFin, aPtFin, ↓reduceIte, show ((1 : Fin 2) = 0) = False from by decide,
      Fin.ext_iff] at h; omega)

private lemma mem_cornerSet_iff {L K : ℕ} (hL6 : 6 ≤ L) (hLK : L = 2 * K) (m : Fin 3 → Fin L) :
    m ∈ Finset.univ.image (mapCornerL hL6 K hLK) ↔
      ∀ a : Fin 3, (m a).val = 0 ∨ (m a).val = K := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩ a
    fin_cases a
    · rcases fin2_cases t.1 with h | h <;>
        simp [mapCornerL, cPtFin, h, show ((1 : Fin 2) = 0) = False from by decide]
    · rcases fin2_cases t.2.1 with h | h <;>
        simp [mapCornerL, cPtFin, h, show ((1 : Fin 2) = 0) = False from by decide]
    · rcases fin2_cases t.2.2 with h | h <;>
        simp [mapCornerL, cPtFin, h, show ((1 : Fin 2) = 0) = False from by decide]
  · intro hm
    have pick : ∀ j : Fin L, (j.val = 0 ∨ j.val = K) → ∃ i : Fin 2, cPtFin hL6 K hLK i = j := by
      intro j hj
      rcases hj with h0 | hK
      · exact ⟨0, Fin.ext (by simp [cPtFin, h0])⟩
      · exact ⟨1, Fin.ext (by simp [cPtFin, show ((1 : Fin 2) = 0) = False from by decide, hK])⟩
    obtain ⟨i0, hi0⟩ := pick (m 0) (hm 0)
    obtain ⟨i1, hi1⟩ := pick (m 1) (hm 1)
    obtain ⟨i2, hi2⟩ := pick (m 2) (hm 2)
    refine ⟨(i0, i1, i2), ?_⟩
    ext a; fin_cases a <;> simp [mapCornerL, hi0, hi1, hi2]

private lemma cos_cPtFin {L K : ℕ} (hL6 : 6 ≤ L) (hLK : L = 2 * K) (i : Fin 2) :
    Real.cos (kGrid1 L (cPtFin hL6 K hLK i)) = if i = 0 then 1 else -1 := by
  rcases fin2_cases i with rfl | rfl
  · simp [cPtFin, kGrid1]
  · simp only [cPtFin, show ((1 : Fin 2) = 0) = False from by decide, ↓reduceIte, kGrid1, Fin.val_mk]
    have hpi : 2 * Real.pi * (K : ℝ) / (L : ℝ) = Real.pi := by
      have hKL : (L : ℝ) = 2 * (K : ℝ) := by exact_mod_cast hLK
      calc 2 * Real.pi * (K : ℝ) / (L : ℝ)
          = Real.pi * (2 * (K : ℝ)) / (2 * (K : ℝ)) := by rw [hKL]; ring
        _ = Real.pi := mul_div_cancel_right₀ Real.pi (by exact_mod_cast (by omega : 2 * K ≠ 0))
    rw [hpi, Real.cos_pi]

private lemma cos_aPtFin {L : ℕ} (hL6 : 6 ≤ L) (i : Fin 2) :
    Real.cos (kGrid1 L (aPtFin hL6 i)) = Real.cos (2 * Real.pi / (L : ℝ)) := by
  rcases fin2_cases i with rfl | rfl
  · simp [aPtFin, kGrid1]
  · simp only [aPtFin, show ((1 : Fin 2) = 0) = False from by decide, ↓reduceIte, kGrid1, Fin.val_mk]
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show 2 * Real.pi * ((L : ℝ) - 1) / (L : ℝ) = 2 * Real.pi - 2 * Real.pi / (L : ℝ) by
      field_simp [hLne]]
    exact Real.cos_two_pi_sub _

private lemma H4Orb_corner_sum {L K : ℕ} (hL6 : 6 ≤ L) (_hK : 0 < K) (hLK : L = 2 * K) :
    ∑ m ∈ Finset.univ.image (mapCornerL hL6 K hLK), H4Orb (by omega) K hLK m = -4 := by
  have hL : 0 < L := by omega
  let cornerSet := Finset.univ.image (mapCornerL hL6 K hLK)
  have hshK_corner : ∀ j : Fin L, (j.val = 0 ∨ j.val = K) →
      ((shKFin hL K j).val = 0 ∨ (shKFin hL K j).val = K) := by
    intro j hj
    rcases hj with h0 | hK0
    · right; dsimp [shKFin]; rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · left; dsimp [shKFin]; rw [hK0, show K + K = L by omega, Nat.mod_self]
  have hs12_c : ∀ m ∈ cornerSet, permS12 hL K hLK m ∈ cornerSet := fun m hm => by
    dsimp only [cornerSet] at hm ⊢
    rw [mem_cornerSet_iff hL6 hLK] at hm ⊢
    intro a; fin_cases a
    · exact hshK_corner _ (hm 0)
    · exact hshK_corner _ (hm 1)
    · exact hm 2
  have hs02_c : ∀ m ∈ cornerSet, permS02 hL K hLK m ∈ cornerSet := fun m hm => by
    dsimp only [cornerSet] at hm ⊢
    rw [mem_cornerSet_iff hL6 hLK] at hm ⊢
    intro a; fin_cases a
    · exact hshK_corner _ (hm 0)
    · exact hm 1
    · exact hshK_corner _ (hm 2)
  have hs01_c : ∀ m ∈ cornerSet, permS01 hL K hLK m ∈ cornerSet := fun m hm => by
    dsimp only [cornerSet] at hm ⊢
    rw [mem_cornerSet_iff hL6 hLK] at hm ⊢
    intro a; fin_cases a
    · exact hm 0
    · exact hshK_corner _ (hm 1)
    · exact hshK_corner _ (hm 2)
  have hinv : ∀ s : Equiv.Perm (Fin 3 → Fin L),
      (∀ m ∈ cornerSet, s m ∈ cornerSet) → (∀ m, s.symm m = s m) →
      ∑ m ∈ cornerSet, carCosTerm3 L (s m) = ∑ m ∈ cornerSet, carCosTerm3 L m := by
    intro s hs hsymm
    exact Finset.sum_bij (fun m _ => s m) (fun m hm => hs m hm)
      (fun a _ b _ hab => s.injective hab)
      (fun m hm => ⟨s.symm m, by rw [hsymm]; exact hs m hm, s.apply_symm_apply m⟩)
      (fun _ _ => rfl)
  have hH4_split : ∑ m ∈ cornerSet, H4Orb hL K hLK m = 4 * ∑ m ∈ cornerSet, carCosTerm3 L m := by
    dsimp only [H4Orb]
    simp_rw [Finset.sum_add_distrib]
    rw [hinv _ hs12_c (fun _ => rfl), hinv _ hs02_c (fun _ => rfl), hinv _ hs01_c (fun _ => rfl)]
    ring
  have hinj_c : Function.Injective (mapCornerL hL6 K hLK) := by
    intro a b hab
    have h0 := cPtFin_inj hL6 hLK (congrFun hab 0)
    have h1 := cPtFin_inj hL6 hLK (congrFun hab 1)
    have h2 := cPtFin_inj hL6 hLK (congrFun hab 2)
    exact Prod.ext h0 (Prod.ext h1 h2)
  have hbase : ∑ m ∈ cornerSet, carCosTerm3 L m = -1 := by
    dsimp only [cornerSet]
    rw [Finset.sum_image (fun a _ b _ hab => hinj_c hab)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hterm_c : ∀ i0 i1 i2 : Fin 2,
        carCosTerm3 L (mapCornerL hL6 K hLK (i0, i1, i2)) =
          if 3 - ((if i0 = 0 then (1 : ℝ) else -1) * (if i1 = 0 then 1 else -1) +
              (if i0 = 0 then 1 else -1) * (if i2 = 0 then 1 else -1) +
              (if i1 = 0 then 1 else -1) * (if i2 = 0 then 1 else -1)) = 0 then 0
          else (if i0 = 0 then (1 : ℝ) else -1) * (if i1 = 0 then 1 else -1) /
            Real.sqrt (3 - ((if i0 = 0 then (1 : ℝ) else -1) * (if i1 = 0 then 1 else -1) +
              (if i0 = 0 then 1 else -1) * (if i2 = 0 then 1 else -1) +
              (if i1 = 0 then 1 else -1) * (if i2 = 0 then 1 else -1))) := by
      intro i0 i1 i2
      dsimp only [carCosTerm3, mapCornerL]
      have hc0 : Real.cos (kGrid3 L ![cPtFin hL6 K hLK i0, cPtFin hL6 K hLK i1,
          cPtFin hL6 K hLK i2] 0) = if i0 = 0 then 1 else -1 := cos_cPtFin hL6 hLK i0
      have hc1 : Real.cos (kGrid3 L ![cPtFin hL6 K hLK i0, cPtFin hL6 K hLK i1,
          cPtFin hL6 K hLK i2] 1) = if i1 = 0 then 1 else -1 := cos_cPtFin hL6 hLK i1
      have hc2 : Real.cos (kGrid3 L ![cPtFin hL6 K hLK i0, cPtFin hL6 K hLK i1,
          cPtFin hL6 K hLK i2] 2) = if i2 = 0 then 1 else -1 := cos_cPtFin hL6 hLK i2
      rw [three_mul_fccDisp, hc0, hc1, hc2]
    simp only [hterm_c, ↓reduceIte, show ((1 : Fin 2) = 0) = False from by decide]
    norm_num
  rw [hH4_split, hbase]
  ring

private lemma H4Orb_compl_ge8 {L K : ℕ} (hL6 : 6 ≤ L) (hK : 0 < K) (hLK : L = 2 * K) :
    8 ≤ ∑ m ∈ (Finset.univ.image (mapCornerL hL6 K hLK))ᶜ, H4Orb (by omega) K hLK m := by
  have hL : 0 < L := by omega
  let cornerSet := Finset.univ.image (mapCornerL hL6 K hLK)
  let ax0Set := Finset.univ.image (mapAx0L hL6 K hLK)
  let ax1Set := Finset.univ.image (mapAx1L hL6 K hLK)
  let ax2Set := Finset.univ.image (mapAx2L hL6 K hLK)
  have hinj_a0 : Function.Injective (mapAx0L hL6 K hLK) := by
    intro a b hab
    have h0 := aPtFin_inj hL6 (congrFun hab 0)
    have h1 := cPtFin_inj hL6 hLK (congrFun hab 1)
    have h2 := cPtFin_inj hL6 hLK (congrFun hab 2)
    exact Prod.ext h0 (Prod.ext h1 h2)
  have hinj_a1 : Function.Injective (mapAx1L hL6 K hLK) := by
    intro a b hab
    have h0 := cPtFin_inj hL6 hLK (congrFun hab 0)
    have h1 := aPtFin_inj hL6 (congrFun hab 1)
    have h2 := cPtFin_inj hL6 hLK (congrFun hab 2)
    exact Prod.ext h0 (Prod.ext h1 h2)
  have hinj_a2 : Function.Injective (mapAx2L hL6 K hLK) := by
    intro a b hab
    have h0 := cPtFin_inj hL6 hLK (congrFun hab 0)
    have h1 := cPtFin_inj hL6 hLK (congrFun hab 1)
    have h2 := aPtFin_inj hL6 (congrFun hab 2)
    exact Prod.ext h0 (Prod.ext h1 h2)
  have hdisj_sets :
      Disjoint cornerSet ax0Set ∧ Disjoint cornerSet ax1Set ∧ Disjoint cornerSet ax2Set ∧
      Disjoint ax0Set ax1Set ∧ Disjoint ax0Set ax2Set ∧ Disjoint ax1Set ax2Set := by
    have hca : ∀ t1 t2 : Fin 2 × Fin 2 × Fin 2,
        mapCornerL hL6 K hLK t1 ≠ mapAx0L hL6 K hLK t2 ∧
        mapCornerL hL6 K hLK t1 ≠ mapAx1L hL6 K hLK t2 ∧
        mapCornerL hL6 K hLK t1 ≠ mapAx2L hL6 K hLK t2 := by
      intro t1 t2
      refine ⟨fun h => cPtFin_ne_aPtFin hL6 hLK t1.1 t2.1 (congrFun h 0),
        fun h => cPtFin_ne_aPtFin hL6 hLK t1.2.1 t2.2.1 (congrFun h 1),
        fun h => cPtFin_ne_aPtFin hL6 hLK t1.2.2 t2.2.2 (congrFun h 2)⟩
    have haa : ∀ t1 t2 : Fin 2 × Fin 2 × Fin 2,
        mapAx0L hL6 K hLK t1 ≠ mapAx1L hL6 K hLK t2 ∧
        mapAx0L hL6 K hLK t1 ≠ mapAx2L hL6 K hLK t2 ∧
        mapAx1L hL6 K hLK t1 ≠ mapAx2L hL6 K hLK t2 := by
      intro t1 t2
      refine ⟨fun h => cPtFin_ne_aPtFin hL6 hLK t2.1 t1.1 (congrFun h 0).symm,
        fun h => cPtFin_ne_aPtFin hL6 hLK t2.1 t1.1 (congrFun h 0).symm,
        fun h => cPtFin_ne_aPtFin hL6 hLK t2.2.1 t1.2.1 (congrFun h 1).symm⟩
    simp only [Finset.disjoint_left, cornerSet, ax0Set, ax1Set, ax2Set, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro m ⟨t1, rfl⟩ ⟨t2, ht2⟩; exact (hca t1 t2).1 ht2.symm
    · rintro m ⟨t1, rfl⟩ ⟨t2, ht2⟩; exact (hca t1 t2).2.1 ht2.symm
    · rintro m ⟨t1, rfl⟩ ⟨t2, ht2⟩; exact (hca t1 t2).2.2 ht2.symm
    · rintro m ⟨t1, rfl⟩ ⟨t2, ht2⟩; exact (haa t1 t2).1 ht2.symm
    · rintro m ⟨t1, rfl⟩ ⟨t2, ht2⟩; exact (haa t1 t2).2.1 ht2.symm
    · rintro m ⟨t1, rfl⟩ ⟨t2, ht2⟩; exact (haa t1 t2).2.2 ht2.symm
  let tK : ℝ := Real.cos (2 * Real.pi / (L : ℝ))
  have htK_bounds : 1 / 2 ≤ tK ∧ tK < 1 := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    have h6 : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL6
    have hpos : 0 < 2 * Real.pi / (L : ℝ) := by positivity
    have hle : 2 * Real.pi / (L : ℝ) ≤ Real.pi / 3 := by
      rw [div_le_div_iff₀ hL_pos (by norm_num)]; nlinarith [Real.pi_pos]
    have hb1 : 1 / 2 ≤ tK := by
      dsimp only [tK]
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith [Real.pi_pos]) hle
    have hb2 : tK < 1 := by
      dsimp only [tK]
      simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hpos
    exact ⟨hb1, hb2⟩
  have htK_pos : 0 ≤ tK := by linarith [htK_bounds.1]
  have hc_abs : ∀ i : Fin 2, |Real.cos (kGrid1 L (cPtFin hL6 K hLK i))| = 1 := fun i => by
    rw [cos_cPtFin hL6 hLK i]; split_ifs <;> norm_num
  have ha_abs : ∀ i : Fin 2, |Real.cos (kGrid1 L (aPtFin hL6 i))| = tK := fun i => by
    rw [cos_aPtFin hL6 i, abs_of_nonneg htK_pos]
  have hax0_sum : ∑ m ∈ ax0Set, H4Orb hL K hLK m = 8 * orb4 tK 1 1 := by
    dsimp only [ax0Set]
    rw [Finset.sum_image (fun a _ b _ hab => hinj_a0 hab)]
    have hterm : ∀ t : Fin 2 × Fin 2 × Fin 2, H4Orb hL K hLK (mapAx0L hL6 K hLK t) = orb4 tK 1 1 := by
      intro t
      have hnc : ¬ (∀ a : Fin 3, (mapAx0L hL6 K hLK t a).val = 0 ∨ (mapAx0L hL6 K hLK t a).val = K) := by
        rw [← mem_cornerSet_iff hL6 hLK]
        intro hmem
        exact Finset.disjoint_left.mp hdisj_sets.1 hmem (Finset.mem_image_of_mem _ (Finset.mem_univ t))
      rw [H4Orb_eq_orb4 hL hK hLK (mapAx0L hL6 K hLK t) hnc]
      change orb4 |Real.cos (kGrid1 L (aPtFin hL6 t.1))|
          |Real.cos (kGrid1 L (cPtFin hL6 K hLK t.2.1))|
          |Real.cos (kGrid1 L (cPtFin hL6 K hLK t.2.2))| = orb4 tK 1 1
      rw [ha_abs t.1, hc_abs t.2.1, hc_abs t.2.2]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hax1_sum : ∑ m ∈ ax1Set, H4Orb hL K hLK m = 8 * orb4 tK 1 1 := by
    dsimp only [ax1Set]
    rw [Finset.sum_image (fun a _ b _ hab => hinj_a1 hab)]
    have hswap : orb4 1 tK 1 = orb4 tK 1 1 := by
      unfold orb4; dsimp only
      have h1 : 3 - 1 * tK - 1 * 1 - tK * 1 = 3 - tK * 1 - tK * 1 - 1 * 1 := by ring
      have h2 : 3 - 1 * tK + 1 * 1 + tK * 1 = 3 - tK * 1 + tK * 1 + 1 * 1 := by ring
      have h3 : 3 + 1 * tK - 1 * 1 + tK * 1 = 3 + tK * 1 + tK * 1 - 1 * 1 := by ring
      have h4 : 3 + 1 * tK + 1 * 1 - tK * 1 = 3 + tK * 1 - tK * 1 + 1 * 1 := by ring
      rw [h1, h2, h3, h4]; ring
    have hterm : ∀ t : Fin 2 × Fin 2 × Fin 2, H4Orb hL K hLK (mapAx1L hL6 K hLK t) = orb4 tK 1 1 := by
      intro t
      have hnc : ¬ (∀ a : Fin 3, (mapAx1L hL6 K hLK t a).val = 0 ∨ (mapAx1L hL6 K hLK t a).val = K) := by
        rw [← mem_cornerSet_iff hL6 hLK]
        intro hmem
        exact Finset.disjoint_left.mp hdisj_sets.2.1 hmem (Finset.mem_image_of_mem _ (Finset.mem_univ t))
      rw [H4Orb_eq_orb4 hL hK hLK (mapAx1L hL6 K hLK t) hnc]
      change orb4 |Real.cos (kGrid1 L (cPtFin hL6 K hLK t.1))|
          |Real.cos (kGrid1 L (aPtFin hL6 t.2.1))|
          |Real.cos (kGrid1 L (cPtFin hL6 K hLK t.2.2))| = orb4 tK 1 1
      rw [hc_abs t.1, ha_abs t.2.1, hc_abs t.2.2, hswap]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hax2_sum : ∑ m ∈ ax2Set, H4Orb hL K hLK m = 8 * orb4 1 1 tK := by
    dsimp only [ax2Set]
    rw [Finset.sum_image (fun a _ b _ hab => hinj_a2 hab)]
    have hterm : ∀ t : Fin 2 × Fin 2 × Fin 2, H4Orb hL K hLK (mapAx2L hL6 K hLK t) = orb4 1 1 tK := by
      intro t
      have hnc : ¬ (∀ a : Fin 3, (mapAx2L hL6 K hLK t a).val = 0 ∨ (mapAx2L hL6 K hLK t a).val = K) := by
        rw [← mem_cornerSet_iff hL6 hLK]
        intro hmem
        exact Finset.disjoint_left.mp hdisj_sets.2.2.1 hmem (Finset.mem_image_of_mem _ (Finset.mem_univ t))
      rw [H4Orb_eq_orb4 hL hK hLK (mapAx2L hL6 K hLK t) hnc]
      change orb4 |Real.cos (kGrid1 L (cPtFin hL6 K hLK t.1))|
          |Real.cos (kGrid1 L (cPtFin hL6 K hLK t.2.1))|
          |Real.cos (kGrid1 L (aPtFin hL6 t.2.2))| = orb4 1 1 tK
      rw [hc_abs t.1, hc_abs t.2.1, ha_abs t.2.2]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  obtain ⟨hb1, hb2⟩ := orb4_axial_bounds htK_bounds.1 htK_bounds.2
  have hax_tot : 8 ≤ ∑ m ∈ ax0Set ∪ ax1Set ∪ ax2Set, H4Orb hL K hLK m := by
    have h12 : Disjoint (ax0Set ∪ ax1Set) ax2Set :=
      Finset.disjoint_union_left.mpr ⟨hdisj_sets.2.2.2.2.1, hdisj_sets.2.2.2.2.2⟩
    rw [Finset.sum_union h12, Finset.sum_union hdisj_sets.2.2.2.1, hax0_sum, hax1_sum, hax2_sum]
    linarith
  have hnoncorner_nn : ∀ m ∈ cornerSetᶜ, 0 ≤ H4Orb hL K hLK m := by
    intro m hm
    dsimp only [cornerSet] at hm
    rw [Finset.mem_compl, mem_cornerSet_iff hL6 hLK] at hm
    rw [H4Orb_eq_orb4 hL hK hLK m hm]
    have hlt_one : |Real.cos (kGrid3 L m 0)| < 1 ∨ |Real.cos (kGrid3 L m 1)| < 1 ∨
        |Real.cos (kGrid3 L m 2)| < 1 := by
      by_contra hnot; push Not at hnot; apply hm
      intro a
      have ha : ¬ |Real.cos (kGrid3 L m a)| < 1 := by fin_cases a <;> simp [hnot]
      dsimp only [kGrid3] at ha
      by_contra h0K; push Not at h0K
      exact ha (abs_cos_kGrid_lt_one hL ⟨K, by omega⟩ (m a) h0K.1 (by omega))
    exact orb4_nonneg (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
      (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) hlt_one
  have hsub_ax : ax0Set ∪ ax1Set ∪ ax2Set ⊆ cornerSetᶜ := by
    intro m hm
    rw [Finset.mem_compl]
    simp only [Finset.mem_union] at hm
    rcases hm with (hm | hm) | hm
    · exact fun hc => Finset.disjoint_left.mp hdisj_sets.1 hc hm
    · exact fun hc => Finset.disjoint_left.mp hdisj_sets.2.1 hc hm
    · exact fun hc => Finset.disjoint_left.mp hdisj_sets.2.2.1 hc hm
  exact le_trans hax_tot
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_ax fun m hm _ => hnoncorner_nn m hm)

private lemma photonCAR3_even_ge6 (L : ℕ) (hL6 : 6 ≤ L) (hLeven : Even L) :
    1 / (L : ℝ) ^ 3 ≤
      (photonCAR3 L (fun m => Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))
        (intVec3R ![1, 1, 0]) 0 0).re := by
  have hL : 0 < L := by omega
  obtain ⟨K, hLK⟩ := hLeven
  have hK : 0 < K := by omega
  have hLK2 : L = 2 * K := by omega
  have hpol0 : ((∑ p : Fin 2, Photon.ttPol5 p 0 * Photon.ttPol5 p 0 : ℚ) : ℂ) = 1 := by
    have hq := CleanCrystal_SpinStatistics_FockPositivity_Microcausality_And_2PiPhase.2.1.2.2.1 0 0
    simp only [and_self, Fin.val_zero, Nat.ofNat_pos, ↓reduceIte] at hq
    rw [hq]; norm_num
  have h_eadd : ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ)) =
      ((2 * Real.cos θ : ℝ) : ℂ) := fun θ => by
    rw [cexp_I_mul_real, cexp_neg_I_mul_real]; push_cast; ring
  have hre_car : (photonCAR3 L (fun m => Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))
      (intVec3R ![1, 1, 0]) 0 0).re = (1 / (L : ℝ) ^ 3) * ∑ m : Fin 3 → Fin L, carTerm3 L m := by
    unfold photonCAR3
    rw [hpol0, one_mul]
    unfold deltaCAR3
    have hterm : ∀ m : Fin 3 → Fin L,
        (if Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) = 0 then (0 : ℂ)
        else ((1 / (2 * Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2)) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((dot3R (kGrid3 L m) (intVec3R ![1, 1, 0]) : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * ((dot3R (kGrid3 L m) (intVec3R ![1, 1, 0]) : ℝ) : ℂ)))) =
        ((carTerm3 L m : ℝ) : ℂ) := by
      intro m
      have hdot : dot3R (kGrid3 L m) (intVec3R ![1, 1, 0]) = kGrid3 L m 0 + kGrid3 L m 1 := by
        simp [dot3R, intVec3R, Fin.sum_univ_three]
      rw [hdot, h_eadd]
      have hd_nn : 0 ≤ 3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) := by
        rw [three_mul_fccDisp]
        have h0 := abs_le.mp (Real.abs_cos_le_one (kGrid3 L m 0))
        have h1 := abs_le.mp (Real.abs_cos_le_one (kGrid3 L m 1))
        have h2 := abs_le.mp (Real.abs_cos_le_one (kGrid3 L m 2))
        nlinarith
      have hom_z : Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) = 0 ↔
          3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) = 0 := by
        unfold Photon.omegaFCC; exact Real.sqrt_eq_zero hd_nn
      dsimp only [carTerm3]
      by_cases hz : 3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) = 0
      · simp [hom_z.mpr hz, hz]
      · have hsq_ne : Real.sqrt (3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2)) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hd_nn (Ne.symm hz))
        have hnz : Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) ≠ 0 :=
          fun h => hz (hom_z.mp h)
        simp only [hnz, hz, ↓reduceIte]
        unfold Photon.omegaFCC
        rw [← Complex.ofReal_mul]
        congr 1
        field_simp [hsq_ne]
    simp_rw [hterm, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h4sum : 4 * ∑ m : Fin 3 → Fin L, carCosTerm3 L m =
      ∑ m : Fin 3 → Fin L, H4Orb hL K hLK2 m := by
    have h1 := Equiv.sum_comp (permS12 hL K hLK2) (carCosTerm3 L)
    have h2 := Equiv.sum_comp (permS02 hL K hLK2) (carCosTerm3 L)
    have h3 := Equiv.sum_comp (permS01 hL K hLK2) (carCosTerm3 L)
    dsimp only [H4Orb]
    simp_rw [Finset.sum_add_distrib, h1, h2, h3]
    ring
  have hcorner := H4Orb_corner_sum hL6 hK hLK2
  have hcompl := H4Orb_compl_ge8 hL6 hK hLK2
  have hfull_split : ∑ m : Fin 3 → Fin L, H4Orb hL K hLK2 m =
      (∑ m ∈ Finset.univ.image (mapCornerL hL6 K hLK2), H4Orb hL K hLK2 m) +
      ∑ m ∈ (Finset.univ.image (mapCornerL hL6 K hLK2))ᶜ, H4Orb hL K hLK2 m :=
    (Finset.sum_add_sum_compl _ _).symm
  have hH4_ge4 : 4 ≤ ∑ m : Fin 3 → Fin L, H4Orb hL K hLK2 m := by linarith
  have hcos_ge1 : 1 ≤ ∑ m : Fin 3 → Fin L, carCosTerm3 L m := by linarith
  rw [hre_car, carTerm3_sum_eq_carCosTerm3_sum L hL]
  have hL_pos : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  calc 1 / (L : ℝ) ^ 3 = (1 / (L : ℝ) ^ 3) * 1 := (mul_one _).symm
    _ ≤ (1 / (L : ℝ) ^ 3) * ∑ m : Fin 3 → Fin L, carCosTerm3 L m :=
        mul_le_mul_of_nonneg_left hcos_ge1 (one_div_nonneg.mpr hL_pos.le)

/-- **General-`L` non-vanishing of `photonCAR3` (`FCC12` `ttPol5`-projected) for ALL even `L ≥ 4`
vs exact vanishing at off-`FCC` `[1, 0, 0]` (`CQ Blocker 2`):** -/
theorem photonCAR3_even_L :
    (photonCAR3 4 (fun m => Photon.omegaFCC (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2))
        (intVec3R ![1, 1, 0]) 0 0 = (((2 * Real.sqrt 2 - 3) / 64 : ℝ) : ℂ) ∧
      (2 * Real.sqrt 2 - 3) / 64 < 0) ∧
    (∀ (L : ℕ), 6 ≤ L → Even L →
      1 / (L : ℝ) ^ 3 ≤
        (photonCAR3 L (fun m => Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))
          (intVec3R ![1, 1, 0]) 0 0).re) ∧
    (∀ (L : ℕ), 4 ≤ L → Even L →
      photonCAR3 L (fun m => Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))
        (intVec3R ![1, 1, 0]) 0 0 ≠ 0) ∧
    (∀ (L : ℕ), 2 ≤ L → Even L →
      photonCAR3 L (fun m => Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))
        (intVec3R ![1, 0, 0]) 0 0 = 0) := by
  have hpol0 : ((∑ p : Fin 2, Photon.ttPol5 p 0 * Photon.ttPol5 p 0 : ℚ) : ℂ) = 1 := by
    have hq := CleanCrystal_SpinStatistics_FockPositivity_Microcausality_And_2PiPhase.2.1.2.2.1 0 0
    simp only [and_self, Fin.val_zero, Nat.ofNat_pos, ↓reduceIte] at hq
    rw [hq]; norm_num
  have hL4_val := CleanCrystal_SpinStatistics_FockPositivity_Microcausality_And_2PiPhase.2.1.2.2.2.1
  have hL4_nz := CleanCrystal_SpinStatistics_FockPositivity_Microcausality_And_2PiPhase.2.1.2.2.2.2
  have hL4_neg : (2 * Real.sqrt 2 - 3) / 64 < 0 := by
    have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
      have : (2 * Real.sqrt 2) ^ 2 = 8 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have h2 : 2 * Real.sqrt 2 < 3 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hL4_eq : photonCAR3 4 (fun m => Photon.omegaFCC (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2))
      (intVec3R ![1, 1, 0]) 0 0 = (((2 * Real.sqrt 2 - 3) / 64 : ℝ) : ℂ) := by
    unfold photonCAR3; rw [hpol0, one_mul]; exact hL4_val
  refine ⟨⟨hL4_eq, hL4_neg⟩, photonCAR3_even_ge6, ?_, ?_⟩
  · intro L hL4 hLeven
    rcases eq_or_lt_of_le hL4 with rfl | hgt4
    · unfold photonCAR3; rw [hpol0, one_mul]; exact hL4_nz
    · have h6 : 6 ≤ L := by
        obtain ⟨K, hLK⟩ := hLeven
        omega
      have hre := photonCAR3_even_ge6 L h6 hLeven
      have hpos : 0 < (photonCAR3 L
          (fun m => Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))
          (intVec3R ![1, 1, 0]) 0 0).re := by
        have hL_pos : (0 : ℝ) < 1 / (L : ℝ) ^ 3 := by
          have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
          positivity
        linarith
      intro h0
      have hr := congrArg Complex.re h0
      rw [Complex.zero_re] at hr
      linarith
  · intro L hL2 hLeven
    have hL : 0 < L := by omega
    obtain ⟨K, hLK⟩ := hLeven
    have hK_pos : 0 < K := by omega
    have hLK2 : L = 2 * K := by omega
    let bccShift : Equiv.Perm (Fin 3 → Fin L) :=
      { toFun := fun m a => shKFin hL K (m a)
        invFun := fun m a => shKFin hL K (m a)
        left_inv := fun m => funext fun a => shKFin_invol hL hLK2 (m a)
        right_inv := fun m => funext fun a => shKFin_invol hL hLK2 (m a) }
    have hcf := QuantumMotionAndTunnelling.CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1
    have hom_bcc : ∀ m : Fin 3 → Fin L,
        Photon.omegaFCC (kGrid3 L (bccShift m) 0) (kGrid3 L (bccShift m) 1) (kGrid3 L (bccShift m) 2) =
        Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) := by
      intro m
      unfold Photon.omegaFCC
      have hd : QuantumMotionAndTunnelling.fccDisp (kGrid3 L (bccShift m) 0)
            (kGrid3 L (bccShift m) 1) (kGrid3 L (bccShift m) 2) =
          QuantumMotionAndTunnelling.fccDisp (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) := by
        rw [hcf, hcf]
        have hc0 : Real.cos (kGrid3 L (bccShift m) 0) = -Real.cos (kGrid3 L m 0) :=
          cos_kGrid1_shKFin hL hK_pos hLK2 (m 0)
        have hc1 : Real.cos (kGrid3 L (bccShift m) 1) = -Real.cos (kGrid3 L m 1) :=
          cos_kGrid1_shKFin hL hK_pos hLK2 (m 1)
        have hc2 : Real.cos (kGrid3 L (bccShift m) 2) = -Real.cos (kGrid3 L m 2) :=
          cos_kGrid1_shKFin hL hK_pos hLK2 (m 2)
        rw [hc0, hc1, hc2]
        ring
      rw [hd]
    let gTerm : (Fin 3 → Fin L) → ℂ := fun m =>
      if Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) = 0 then (0 : ℂ)
      else ((1 / (2 * Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2)) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((dot3R (kGrid3 L m) (intVec3R ![1, 0, 0]) : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((dot3R (kGrid3 L m) (intVec3R ![1, 0, 0]) : ℝ) : ℂ)))
    let S : ℂ := ∑ m : Fin 3 → Fin L, gTerm m
    have hS_neg : S = -S := by
      have hcomp : ∑ m : Fin 3 → Fin L, gTerm (bccShift m) = S :=
        Equiv.sum_comp bccShift gTerm
      calc S = ∑ m : Fin 3 → Fin L, gTerm (bccShift m) := hcomp.symm
        _ = ∑ m : Fin 3 → Fin L, -gTerm m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp only [gTerm]
          rw [hom_bcc m]
          have hdot1 : dot3R (kGrid3 L (bccShift m)) (intVec3R ![1, 0, 0]) =
              kGrid1 L (shKFin hL K (m 0)) := by
            simp [dot3R, intVec3R, Fin.sum_univ_three]
            rfl
          have hdot2 : dot3R (kGrid3 L m) (intVec3R ![1, 0, 0]) = kGrid1 L (m 0) := by
            simp [dot3R, intVec3R, Fin.sum_univ_three]
            rfl
          rw [hdot1, hdot2, cexp_I_mul_real, cexp_neg_I_mul_real, cexp_I_mul_real, cexp_neg_I_mul_real,
            cos_kGrid1_shKFin hL hK_pos hLK2 (m 0)]
          split_ifs <;> (push_cast; ring)
        _ = -S := by dsimp only [S]; rw [← Finset.sum_neg_distrib]
    have hS0 : S = 0 := by
      have h2 : (2 : ℂ) * S = 0 := by
        calc (2 : ℂ) * S = S + S := by ring
          _ = S + (-S) := by nth_rw 2 [hS_neg]
          _ = 0 := add_neg_cancel S
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    unfold photonCAR3 deltaCAR3
    rw [hpol0, one_mul]
    change ((1 / (L : ℝ) ^ 3 : ℝ) : ℂ) * S = 0
    rw [hS0, mul_zero]


/-! ### §3c Explicit `SL(2, ℂ)` `PT` Continuation, Spin-Statistics Dichotomy, and Fock Exchange (`CQ Blocker 3`) -/

/-- Complexified `SL(2, ℂ)` boost along `z` with rapidity `η : ℂ`. -/
noncomputable def sl2cBoostZ (η : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (η / 2), 0; 0, Complex.exp (-η / 2)]

/-- Complexified `SL(2, ℂ)` `(1/2, 0)` rotation around `z` with angle `φ : ℂ`. -/
noncomputable def sl2cRotL (φ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-Complex.I * φ / 2), 0; 0, Complex.exp (Complex.I * φ / 2)]

/-- Complexified `SL(2, ℂ)` `(0, 1/2)` conjugate rotation around `z` with angle `φ : ℂ`. -/
noncomputable def sl2cRotR (φ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * φ / 2), 0; 0, Complex.exp (-Complex.I * φ / 2)]

/-- Complexified `SL(2, ℂ)` `PT` continuation `(η = i π, φ = -π)` on `(1/2, 0)` and `(0, 1/2)`. -/
noncomputable def sl2c_PT_L : Matrix (Fin 2) (Fin 2) ℂ :=
  sl2cBoostZ (Complex.I * Real.pi) * sl2cRotL (-Real.pi)

noncomputable def sl2c_PT_R : Matrix (Fin 2) (Fin 2) ℂ :=
  sl2cRotR (-Real.pi) * sl2cBoostZ (Complex.I * Real.pi)

/-- Finite-dimensional `(j_L, j_R)` spinor tensor representation space (`twoJL = 2 j_L, twoJR = 2 j_R`). -/
abbrev SpinorTensor (twoJL twoJR : ℕ) : Type :=
  (Fin twoJL → Fin 2) × (Fin twoJR → Fin 2) → ℂ

/-- Explicit `(SL(2, ℂ) × SL(2, ℂ))` action `(A_L, A_R)` on `SpinorTensor twoJL twoJR`. -/
def actSL2C (twoJL twoJR : ℕ) (AL AR : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : SpinorTensor twoJL twoJR) : SpinorTensor twoJL twoJR :=
  fun idx =>
    ∑ idx' : (Fin twoJL → Fin 2) × (Fin twoJR → Fin 2),
      (∏ a : Fin twoJL, AL (idx.1 a) (idx'.1 a)) *
      (∏ b : Fin twoJR, AR (idx.2 b) (idx'.2 b)) * ψ idx'

private lemma actSL2C_diag_scalar (twoJL twoJR : ℕ) (cL cR : ℂ) (ψ : SpinorTensor twoJL twoJR) :
    actSL2C twoJL twoJR (cL • 1) (cR • 1) ψ = (cL ^ twoJL * cR ^ twoJR) • ψ := by
  ext idx
  unfold actSL2C
  rw [Finset.sum_eq_single idx]
  · simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.smul_apply]
  · intro idx' _ hne
    by_cases h1 : idx.1 = idx'.1
    · have h2 : idx.2 ≠ idx'.2 := fun heq => hne (Prod.ext h1 heq).symm
      have hex : ∃ b : Fin twoJR, idx.2 b ≠ idx'.2 b := by
        by_contra hall; push Not at hall; exact h2 (funext hall)
      obtain ⟨b, hb⟩ := hex
      have hp : (∏ k : Fin twoJR, (cR • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (idx.2 k) (idx'.2 k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])
      rw [hp, mul_zero, zero_mul]
    · have hex : ∃ a : Fin twoJL, idx.1 a ≠ idx'.1 a := by
        by_contra hall; push Not at hall; exact h1 (funext hall)
      obtain ⟨a, ha⟩ := hex
      have hp : (∏ k : Fin twoJL, (cL • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (idx.1 k) (idx'.1 k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
      rw [hp, zero_mul, zero_mul]
  · intro hnin; exact absurd (Finset.mem_univ idx) hnin

/-- **Explicit `SL(2, ℂ)` `PT` / `2 π` Spin-Statistics Connection & Pauli-Jost-Wightman Dichotomy (`CQ Blocker 3`):**
1. `sl2cBoostZ, sl2cRotL, sl2cRotR` have `det = 1`; `sl2c_PT_L = -1`, `sl2c_PT_R = 1` (`det = 1`),
   and `sl2c_PT_L * hermMink t x y z * sl2c_PT_R = hermMink (-t) (-x) (-y) (-z)`.
2. On `SpinorTensor twoJL twoJR` (`twoS := twoJL + twoJR`), BOTH `2 π` rotation `(sl2cRotL (2*π), sl2cRotR (2*π))`
   AND the complexified `PT` action on `Φ ⊗ Φ†` (`(j_L, j_R) ⊗ (j_R, j_L)`) scale by exact phase `(-1 : ℂ) ^ twoS`.
3. Pauli-Jost-Wightman dichotomy: for any two-point kernel `W` with `PT` parity `W (-x) = (-1)^twoS * W x`
   and `W x ≠ 0` at spacelike `x`, microcausality `W x - ε * W (-x) = 0` (`ε = ±1`) holds **iff**
   `ε = (-1 : ℂ) ^ twoS` (`Even twoS ↔ ε = 1` CCR; `Odd twoS ↔ ε = -1` CAR).
4. Graded two-particle Fock exchange `C(p2, p1) = (-1)^twoS • C(p1, p2)` forces Pauli exclusion
   `C(p, p) = 0` for `Odd twoS` (realized on `MultiFermiFock`), vs symmetric Bose exchange and
   unbounded occupation `(bDagMulti m)^[n] |0⟩ ≠ 0` for `Even twoS` (realized on `MultiBosonFock`). -/
theorem sl2c_spin_statistics_dichotomy :
    ((∀ η : ℂ, (sl2cBoostZ η).det = 1) ∧
      (∀ φ : ℂ, (sl2cRotL φ).det = 1 ∧ (sl2cRotR φ).det = 1) ∧
      sl2c_PT_L = -1 ∧ sl2c_PT_R = 1 ∧ sl2c_PT_L.det = 1 ∧ sl2c_PT_R.det = 1 ∧
      sl2cRotL (2 * Real.pi) = -1 ∧ sl2cRotR (2 * Real.pi) = -1 ∧
      (∀ t x y z : ℝ, sl2c_PT_L * hermMink t x y z * sl2c_PT_R = hermMink (-t) (-x) (-y) (-z))) ∧
    (∀ (twoJL twoJR : ℕ) (Φ : SpinorTensor twoJL twoJR) (Φdag : SpinorTensor twoJR twoJL),
      actSL2C twoJL twoJR (sl2cRotL (2 * Real.pi)) (sl2cRotR (2 * Real.pi)) Φ =
        ((-1 : ℂ) ^ (twoJL + twoJR)) • Φ ∧
      actSL2C twoJL twoJR sl2c_PT_L sl2c_PT_R Φ = ((-1 : ℂ) ^ twoJL) • Φ ∧
      actSL2C twoJR twoJL sl2c_PT_L sl2c_PT_R Φdag = ((-1 : ℂ) ^ twoJR) • Φdag ∧
      ((-1 : ℂ) ^ twoJL) * ((-1 : ℂ) ^ twoJR) = (-1 : ℂ) ^ (twoJL + twoJR)) ∧
    (∀ (twoS : ℕ) (ε : ℂ) (W : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ),
      (ε = 1 ∨ ε = -1) → W x ≠ 0 → W (-x) = (-1 : ℂ) ^ twoS * W x →
        ((W x - ε * W (-x) = 0 ↔ ε = (-1 : ℂ) ^ twoS) ∧
         (W x - ε * W (-x) = 0 → (Even twoS ↔ ε = 1) ∧ (Odd twoS ↔ ε = -1)))) ∧
    ((∀ (P V : Type) [AddCommGroup V] [Module ℂ V]
        (C : P → P → V) (twoS : ℕ),
        (∀ p q : P, C p q = ((-1 : ℂ) ^ twoS) • C q p) →
        (∀ p1 p2 : P, C p2 p1 = ((-1 : ℂ) ^ twoS) • C p1 p2) ∧
        (Odd twoS → ∀ p : P, C p p = 0)) ∧
      (∀ {N : ℕ} (m1 m2 : Fin N) (ψ : MultiFermiFock N),
        fDagMulti m1 (fDagMulti m2 ψ) = (-1 : ℂ) • fDagMulti m2 (fDagMulti m1 ψ) ∧
        fDagMulti m1 (fDagMulti m1 ψ) = 0) ∧
      (∀ {M : Type} [DecidableEq M] (m1 m2 : M) (ψ : MultiBosonFock M) (n : ℕ),
        bDagMulti m1 (bDagMulti m2 ψ) = bDagMulti m2 (bDagMulti m1 ψ) ∧
        (bDagMulti m1)^[n] (ketMultiBoson (M := M) (fun _ => 0)) ≠ 0)) := by
  have hdet_b : ∀ η : ℂ, (sl2cBoostZ η).det = 1 := fun η => by
    rw [sl2cBoostZ, Matrix.det_fin_two_of]
    simp only [mul_zero, sub_zero, ← Complex.exp_add]
    rw [neg_div, add_neg_cancel, Complex.exp_zero]
  have hdet_r : ∀ φ : ℂ, (sl2cRotL φ).det = 1 ∧ (sl2cRotR φ).det = 1 := fun φ => by
    refine ⟨?_, ?_⟩
    · rw [sl2cRotL, Matrix.det_fin_two_of]
      simp only [mul_zero, sub_zero, ← Complex.exp_add]
      rw [show -Complex.I * φ / 2 + Complex.I * φ / 2 = 0 by ring, Complex.exp_zero]
    · rw [sl2cRotR, Matrix.det_fin_two_of]
      simp only [mul_zero, sub_zero, ← Complex.exp_add]
      rw [show Complex.I * φ / 2 + -Complex.I * φ / 2 = 0 by ring, Complex.exp_zero]
  have hPT_L : sl2c_PT_L = -1 := by
    have hL : sl2c_PT_L 0 0 = -1 ∧ sl2c_PT_L 1 1 = -1 := by
      unfold sl2c_PT_L sl2cBoostZ sl2cRotL
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero, zero_add]
      refine ⟨?_, ?_⟩
      · rw [← Complex.exp_add]
        trans Complex.exp ((Real.pi : ℂ) * Complex.I)
        · congr 1; ring
        · exact Complex.exp_pi_mul_I
      · rw [← Complex.exp_add]
        trans Complex.exp (-((Real.pi : ℂ) * Complex.I))
        · congr 1; ring
        · exact Complex.exp_neg_pi_mul_I
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact hL.1.trans (by simp)
    · simp [sl2c_PT_L, sl2cBoostZ, sl2cRotL, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [sl2c_PT_L, sl2cBoostZ, sl2cRotL, Matrix.mul_apply, Fin.sum_univ_two]
    · exact hL.2.trans (by simp)
  have hPT_R : sl2c_PT_R = 1 := by
    have hR : sl2c_PT_R 0 0 = 1 ∧ sl2c_PT_R 1 1 = 1 := by
      unfold sl2c_PT_R sl2cBoostZ sl2cRotR
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero, zero_add]
      refine ⟨?_, ?_⟩
      · rw [← Complex.exp_add]
        trans Complex.exp (0 : ℂ)
        · congr 1; ring
        · exact Complex.exp_zero
      · rw [← Complex.exp_add]
        trans Complex.exp (0 : ℂ)
        · congr 1; ring
        · exact Complex.exp_zero
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact hR.1.trans (by simp)
    · simp [sl2c_PT_R, sl2cBoostZ, sl2cRotR, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [sl2c_PT_R, sl2cBoostZ, sl2cRotR, Matrix.mul_apply, Fin.sum_univ_two]
    · exact hR.2.trans (by simp)
  have hR2pi_L : sl2cRotL (2 * Real.pi) = -1 := by
    have hL : sl2cRotL (2 * Real.pi) 0 0 = -1 ∧ sl2cRotL (2 * Real.pi) 1 1 = -1 := by
      unfold sl2cRotL
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨?_, ?_⟩
      · trans Complex.exp (-((Real.pi : ℂ) * Complex.I))
        · congr 1; ring
        · exact Complex.exp_neg_pi_mul_I
      · trans Complex.exp ((Real.pi : ℂ) * Complex.I)
        · congr 1; ring
        · exact Complex.exp_pi_mul_I
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact hL.1.trans (by simp)
    · simp [sl2cRotL]
    · simp [sl2cRotL]
    · exact hL.2.trans (by simp)
  have hR2pi_R : sl2cRotR (2 * Real.pi) = -1 := by
    have hR : sl2cRotR (2 * Real.pi) 0 0 = -1 ∧ sl2cRotR (2 * Real.pi) 1 1 = -1 := by
      unfold sl2cRotR
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨?_, ?_⟩
      · trans Complex.exp ((Real.pi : ℂ) * Complex.I)
        · congr 1; ring
        · exact Complex.exp_pi_mul_I
      · trans Complex.exp (-((Real.pi : ℂ) * Complex.I))
        · congr 1; ring
        · exact Complex.exp_neg_pi_mul_I
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact hR.1.trans (by simp)
    · simp [sl2cRotR]
    · simp [sl2cRotR]
    · exact hR.2.trans (by simp)
  have hPT_mink : ∀ t x y z : ℝ,
      sl2c_PT_L * hermMink t x y z * sl2c_PT_R = hermMink (-t) (-x) (-y) (-z) := by
    intro t x y z
    rw [hPT_L, hPT_R, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul]
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [hermMink, Complex.ofReal_neg] <;> ring
  refine ⟨⟨hdet_b, hdet_r, hPT_L, hPT_R,
      by rw [hPT_L]; simp [Matrix.det_fin_two],
      by rw [hPT_R]; simp,
      hR2pi_L, hR2pi_R, hPT_mink⟩, ?_, ?_, ?_⟩
  · intro twoJL twoJR Φ Φdag
    refine ⟨?_, ?_, ?_, (pow_add (-1 : ℂ) twoJL twoJR).symm⟩
    · rw [hR2pi_L, hR2pi_R]
      simpa only [neg_one_smul, ← pow_add] using
        actSL2C_diag_scalar twoJL twoJR (-1 : ℂ) (-1 : ℂ) Φ
    · rw [hPT_L, hPT_R]
      simpa only [neg_one_smul, one_smul, one_pow, mul_one] using
        actSL2C_diag_scalar twoJL twoJR (-1 : ℂ) (1 : ℂ) Φ
    · rw [hPT_L, hPT_R]
      simpa only [neg_one_smul, one_smul, one_pow, mul_one] using
        actSL2C_diag_scalar twoJR twoJL (-1 : ℂ) (1 : ℂ) Φdag
  · intro twoS ε W x hε hWx hPT
    have hpow_sq : ((-1 : ℂ) ^ twoS) * ((-1 : ℂ) ^ twoS) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have heq_iff : W x - ε * W (-x) = 0 ↔ ε = (-1 : ℂ) ^ twoS := by
      rw [hPT, show W x - ε * ((-1 : ℂ) ^ twoS * W x) = (1 - ε * (-1 : ℂ) ^ twoS) * W x by ring,
        mul_eq_zero]
      constructor
      · intro h
        rcases h with h1 | h0
        · have hmul : ε * (-1 : ℂ) ^ twoS = 1 := by linear_combination -h1
          calc ε = ε * (((-1 : ℂ) ^ twoS) * ((-1 : ℂ) ^ twoS)) := by rw [hpow_sq, mul_one]
            _ = (ε * (-1 : ℂ) ^ twoS) * (-1 : ℂ) ^ twoS := by ring
            _ = (-1 : ℂ) ^ twoS := by rw [hmul, one_mul]
        · exact absurd h0 hWx
      · intro he
        left
        rw [he, hpow_sq, sub_self]
    refine ⟨heq_iff, fun hmc => ?_⟩
    have he := heq_iff.mp hmc
    rw [he]
    constructor
    · constructor
      · intro hev; exact hev.neg_one_pow
      · intro h1
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        rw [hodd.neg_one_pow] at h1
        norm_num at h1
    · constructor
      · intro hodd; exact hodd.neg_one_pow
      · intro hm1
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev
        rw [hev.neg_one_pow] at hm1
        norm_num at hm1
  · refine ⟨?_, ?_, ?_⟩
    · intro P V _ _ C twoS hsymm
      refine ⟨fun p1 p2 => hsymm p2 p1, fun hodd p => ?_⟩
      have h1 := hsymm p p
      rw [hodd.neg_one_pow, neg_one_smul] at h1
      have h2 : (2 : ℂ) • C p p = 0 := by
        calc (2 : ℂ) • C p p = C p p + C p p := two_smul ℂ _
          _ = C p p + (-C p p) := by nth_rw 2 [h1]
          _ = 0 := add_neg_cancel _
      have hinv := congrArg (fun v => ((1 / 2 : ℂ)) • v) h2
      simpa [smul_smul] using hinv
    · intro N m1 m2 ψ
      refine ⟨?_, ?_⟩
      · have h := (fAnnMulti_car_laws m1 m2 ψ).2.2
        ext occ
        have h' := congrFun h occ
        simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, neg_one_smul] at h' ⊢
        linear_combination h'
      · have h := (fAnnMulti_car_laws m1 m1 ψ).2.2
        ext occ
        have h' := congrFun h occ
        simp only [Pi.add_apply, Pi.zero_apply] at h' ⊢
        have h2 : (2 : ℂ) * fDagMulti m1 (fDagMulti m1 ψ) occ = 0 := by linear_combination h'
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · intro M _ m1 m2 ψ n
      refine ⟨(bAnnMulti_ccr_laws m1 m2 ψ).2.2, ?_⟩
      have hval : ∀ k : ℕ,
          (bDagMulti m1)^[k] (ketMultiBoson (M := M) (fun _ => 0))
            (Function.update (fun _ : M => (0 : ℕ)) m1 k) =
          (Real.sqrt (Nat.factorial k : ℝ) : ℂ) := by
        intro k
        induction k with
        | zero =>
          simp [ketMultiBoson]
        | succ q ih =>
          rw [Function.iterate_succ_apply']
          dsimp only [bDagMulti]
          rw [Function.update_self]
          dsimp only
          rw [Function.update_idem, ih, Nat.factorial_succ, Nat.cast_mul,
            Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
      intro h0
      have hev := congrFun h0 (Function.update (fun _ : M => (0 : ℕ)) m1 n)
      rw [hval n, Pi.zero_apply] at hev
      have hfac_pos : (0 : ℝ) < Real.sqrt (Nat.factorial n : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
      have hC := Complex.ofReal_injective (by simpa using hev :
        (Real.sqrt (Nat.factorial n : ℝ) : ℂ) = ((0 : ℝ) : ℂ))
      linarith


/-! ## §4 Bundled Headline Theorems (`CRY-160`, `CRY-103`, `CRY-163`) and `#print axioms` -/

/-- **Headline Theorem 2 (`WeightAgainstInertia_TurnRuleForcedSlope_And_SpeedNoGo_CRY103`, `CRY-103`, `shape, not a result`):**
Proves all four pillars of `CRY-103` (Weight Against Inertia for Every Turn Rule):
1. Exact closed-form semiclassical Hamilton-Jacobi acceleration for arbitrary `(θ(x), φ(x))`.
2. Forced slope at rest (`N = 1`): `a(0) = -g` iff `α(μ) + β(μ) = tan μ`, and for pure turn rules
   (`φ = 0`), rest WEP uniquely integrates to `sin(θ x) = sin μ * N x`.
3. Exact algebraic no-go at nonzero momentum `k ≠ 0`: no `(α(μ), β(μ))` can remove mass
   dependence of `accelNorm μ (cos k) (α μ) (β μ)` across `(0, π/2) × (-π, π)` unless `α = β = 0`.
4. Fixed-`v_g` nuance (`a = -(N'/N)(1 - v_g^2)` cancels `μ` only for `|v_g| ≤ cos(θ x) < 1`)
   contrasted with continuum clock-rescaled `E_conf` and isotropic Schwarzschild `E_iso`. -/
theorem WeightAgainstInertia_TurnRuleForcedSlope_And_SpeedNoGo_CRY103 :
    (∀ (th phi : ℝ → ℝ) (x th' phi' k : ℝ),
      0 < th x → th x < Real.pi / 2 → HasDerivAt th th' x → HasDerivAt phi phi' x →
        let S := Real.sqrt (1 - (Real.cos (th x) * Real.cos k) ^ 2);
        -(Real.sin (th x) * Real.cos (th x) / S ^ 2) * th' -
          (Real.cos (th x) * Real.sin (th x) ^ 2 * Real.cos k / S ^ 3) * phi' =
          (deriv (fun u => deriv (fun q => E_walk_phi (th u) (phi u) q) k) x) *
            (deriv (fun q => E_walk_phi (th x) (phi x) q) k) -
          (deriv (fun q => deriv (fun q' => E_walk_phi (th x) (phi x) q') q) k) *
            (deriv (fun u => E_walk_phi (th u) (phi u) k) x)) ∧
    ((∀ (θ φ : ℝ → ℝ → ℝ) (N : ℝ → ℝ) (μ x0 g α β : ℝ),
        0 < μ → μ < Real.pi / 2 → N x0 = 1 → g ≠ 0 →
        θ μ 1 = μ → HasDerivAt (θ μ) α 1 → HasDerivAt (φ μ) β 1 → HasDerivAt N g x0 →
        (((deriv (fun u => deriv (fun q => E_walk_phi (θ μ (N u)) (φ μ (N u)) q) 0) x0) *
            (deriv (fun q => E_walk_phi (θ μ (N x0)) (φ μ (N x0)) q) 0) -
          (deriv (fun q => deriv (fun q' => E_walk_phi (θ μ (N x0)) (φ μ (N x0)) q') q) 0) *
            (deriv (fun u => E_walk_phi (θ μ (N u)) (φ μ (N u)) 0) x0) = -g) ↔
        α + β = Real.tan μ)) ∧
      (∀ (th N th' N' : ℝ → ℝ) (a b x0 μ : ℝ),
        0 < μ → μ < Real.pi / 2 → x0 ∈ Set.Ioo a b →
        th x0 = μ → N x0 = 1 →
        (∀ x ∈ Set.Ioo a b, 0 < th x ∧ th x < Real.pi / 2 ∧ 0 < N x) →
        (∀ x ∈ Set.Ioo a b, HasDerivAt th (th' x) x ∧ HasDerivAt N (N' x) x) →
        (∀ x ∈ Set.Ioo a b, -(Real.cos (th x) / Real.sin (th x)) * th' x = -N' x / N x) →
        ∀ x ∈ Set.Ioo a b, Real.sin (th x) = Real.sin μ * N x)) ∧
    (∀ (α β C : ℝ → ℝ),
      (∀ μ ∈ Set.Ioo 0 (Real.pi / 2), ∀ k ∈ Set.Ioo (-Real.pi) Real.pi,
        accelNorm μ (Real.cos k) (α μ) (β μ) = C k) →
      (∀ μ ∈ Set.Ioo 0 (Real.pi / 2), α μ = 0 ∧ β μ = 0) ∧
      (∀ k ∈ Set.Ioo (-Real.pi) Real.pi, C k = 0)) ∧
    ((∀ (μ : ℝ) (N : ℝ → ℝ) (x gN k : ℝ),
        0 < μ → μ < Real.pi / 2 → 0 < N x → Real.sin μ * N x < 1 → HasDerivAt N gN x →
          let th := fun u => Real.arcsin (Real.sin μ * N u);
          let S := Real.sqrt (1 - (Real.cos (th x) * Real.cos k) ^ 2);
          let vg := Real.cos (th x) * Real.sin k / S;
          let th' := Real.sin μ * gN / Real.sqrt (1 - (Real.sin μ * N x) ^ 2);
          1 - vg ^ 2 = Real.sin (th x) ^ 2 / S ^ 2 ∧
          vg ^ 2 ≤ Real.cos (th x) ^ 2 ∧
          -(Real.sin (th x) * Real.cos (th x) / S ^ 2) * th' = -(gN / N x) * (1 - vg ^ 2)) ∧
      (∀ (N : ℝ → ℝ) (x gN m k : ℝ),
        0 < N x → 0 ≤ m → 0 < m ^ 2 + k ^ 2 → HasDerivAt N gN x →
          let v_loc := k / Real.sqrt (m ^ 2 + k ^ 2);
          (deriv (fun u => deriv (fun q => E_conf (N u) m q) k) x) *
              (deriv (fun q => E_conf (N x) m q) k) -
            (deriv (fun q => deriv (fun q' => E_conf (N x) m q') q) k) *
              (deriv (fun u => E_conf (N u) m k) x) = -(N x) * gN * (1 - 2 * v_loc ^ 2)) ∧
      (∀ (N : ℝ → ℝ) (x gN m ky : ℝ),
        0 < N x → 0 ≤ m → 0 < m ^ 2 + N x ^ 2 * ky ^ 2 → HasDerivAt N gN x →
          let v_iso_t := N x * ky / Real.sqrt (m ^ 2 + N x ^ 2 * ky ^ 2);
          -(deriv (fun q => deriv (fun q' => E_iso (N x) m q' ky) q) 0) *
              (deriv (fun u => E_iso (N u) m 0 ky) x) = -(N x ^ 3) * gN * (1 + v_iso_t ^ 2))) :=
  ⟨E_walk_phi_exact_accel, turn_rule_slope_forced_at_rest, turn_rule_speed_mass_nogo_CRY103,
    ⟨pure_forced_walk_fixed_vg, continuum_conf_and_iso_exact_WEP.1,
      continuum_conf_and_iso_exact_WEP.2.2.2⟩⟩

/-- **Headline Theorem 3 (`SpinStatistics_SpectralProjectors_KreinOperator_GeneralL_And_SL2CPTDichotomy_CRY163`, `CRY-163`, `shape, not a result`):**
Closes all three Audit CQ blockers on spin and statistics alongside `Why3Plus1`:
1. **Blocker 1 (Spectral projectors & multi-mode Fock field expansions):** `fccProjP/M` and
   `dirac1DProjP/M` satisfy all projector laws from `H_FCC_W4` and `dirac1D_H`, and multi-mode
   field operators (`photonField3D_CCR/CAR`, `dirac1DField_CAR/CCR`, `fccDiracField_CAR/CCR`)
   derive equal-time `(anti)commutators` equal to `photonCCR3`, `photonCAR3`, `dirac1D_CAR_t0`,
   `dirac1D_CCR_t0`, `fccDirac_CAR_t0`, and `fccDirac_CCR_t0`.
2. **Blocker 2 (Single Krein operator `[d, d^#] = -1` & general-`L` non-vanishing):**
   `kreinEta` & `dKreinSharp` satisfy exact `[d, d^#] = -1` on `BoseDiracFock`, deriving
   `H_CCR_std` vs bounded `H_Krein` (`ω(nb + nd) ≥ 0`) and `ghostNorm n = (-1)^n n!` from one
   shared operator `H_dirac_shared`; and `dirac1D_CCR_t0` (`L ≥ 3`), `fccDirac_CCR_t0` (even `L ≥ 4`),
   and `ttPol5`-projected `photonCAR3` (even `L ≥ 4` at `[1,1,0]`, vs `0` at `[1,0,0]`) are proved
   nonzero for general lattice sizes `L`.
3. **Partial Blocker 3 (Explicit `SL(2, ℂ)` `PT` / `2π` spin-statistics dichotomy & Fock exchange):**
   `sl2c_PT_L = -1`, `sl2c_PT_R = 1` inverts `hermMink x` to `hermMink (-x)` and scales
   `SpinorTensor twoJL twoJR` bilinears by `(-1)^{2s}`, and isolates the algebraic dichotomy
   `W x - ε W(-x) = 0 ↔ ε = (-1)^{2s}` under the assumed `PT`/Hall-Wightman bridge hypothesis
   `W(-x) = (-1)^{2s} W(x)`, paired with two-particle Fock exchange `|p2, p1⟩ = (-1)^{2s} |p1, p2⟩`,
   Pauli exclusion for `Odd twoS`, and `E_{12}` `(U64 10 * U64 11)^3 = -1` / `R_SG_E12 (2π) = -1` vs `rotZ3 (2π) = 1`. -/
theorem SpinStatistics_SpectralProjectors_KreinOperator_GeneralL_And_SL2CPTDichotomy_CRY163 :
    ((∀ (r4 m : ℝ), 0 ≤ r4 → 0 < m → ∀ (k : Fin 3 → ℝ),
        0 < FCCDiracWalk3D.fccEnergyW4 r4 m k ∧
        (fccProjP r4 m k)ᴴ = fccProjP r4 m k ∧ (fccProjM r4 m k)ᴴ = fccProjM r4 m k ∧
        fccProjP r4 m k + fccProjM r4 m k = 1 ∧
        fccProjP r4 m k - fccProjM r4 m k =
          ((FCCDiracWalk3D.fccEnergyW4 r4 m k)⁻¹ : ℂ) • FCCDiracWalk3D.H_FCC_W4 r4 m k ∧
        fccProjP r4 m k * fccProjP r4 m k = fccProjP r4 m k ∧
        fccProjM r4 m k * fccProjM r4 m k = fccProjM r4 m k ∧
        fccProjP r4 m k * fccProjM r4 m k = 0 ∧
        FCCDiracWalk3D.H_FCC_W4 r4 m k * fccProjP r4 m k =
          (FCCDiracWalk3D.fccEnergyW4 r4 m k : ℂ) • fccProjP r4 m k ∧
        FCCDiracWalk3D.H_FCC_W4 r4 m k * fccProjM r4 m k =
          (-(FCCDiracWalk3D.fccEnergyW4 r4 m k : ℝ) : ℂ) • fccProjM r4 m k) ∧
      (∀ (L : ℕ), 0 < L → ∀ (ω : (Fin 3 → Fin L) → ℝ), (∀ m, 0 ≤ ω m) →
        ∀ (x y : Fin 3 → ℝ) (i j : Fin 5),
        (∀ ψ, photonField3D_CCR L ω x i (photonField3D_CCR L ω y j ψ) -
            photonField3D_CCR L ω y j (photonField3D_CCR L ω x i ψ) =
          photonCCR3 L ω (x - y) i j • ψ) ∧
        (∀ ψ, photonField3D_CAR L ω x i (photonField3D_CAR L ω y j ψ) +
            photonField3D_CAR L ω y j (photonField3D_CAR L ω x i ψ) =
          photonCAR3 L ω (x - y) i j • ψ)) ∧
      (∀ (L : ℕ) (hL : 0 < L) (m : ℝ), m ≠ 0 → ∀ (x y : Fin L) (a b : Fin 2),
        (∀ ψ, dirac1DField_CAR L hL m x a (dirac1DFieldDag_CAR L hL m y b ψ) +
            dirac1DFieldDag_CAR L hL m y b (dirac1DField_CAR L hL m x a ψ) =
          dirac1D_CAR_t0 L (x - y) a b • ψ) ∧
        (∀ ψ, dirac1DField_CCR L hL m x a (dirac1DFieldDag_CCR L hL m y b ψ) -
            dirac1DFieldDag_CCR L hL m y b (dirac1DField_CCR L hL m x a ψ) =
          dirac1D_CCR_t0 L m (x - y) a b • ψ)) ∧
      (∀ (L : ℕ) (hL : 0 < L) (r4 m : ℝ), 0 ≤ r4 → 0 < m →
        ∀ (x y : Fin 3 → Fin L) (a b : Fin 2 × Fin 2),
        (∀ ψ, fccDiracField_CAR L hL r4 m x a (fccDiracFieldDag_CAR L hL r4 m y b ψ) +
            fccDiracFieldDag_CAR L hL r4 m y b (fccDiracField_CAR L hL r4 m x a ψ) =
          fccDirac_CAR_t0 L (x - y) a b • ψ) ∧
        (∀ ψ, fccDiracField_CCR L hL r4 m x a (fccDiracFieldDag_CCR L hL r4 m y b ψ) -
            fccDiracFieldDag_CCR L hL r4 m y b (fccDiracField_CCR L hL r4 m x a ψ) =
          fccDirac_CCR_t0 L r4 m (x - y) a b • ψ))) ∧
    ((∀ ω : ℝ,
        (∀ ψ : BoseDiracFock, kreinEta (kreinEta ψ) = ψ) ∧
        (∀ (M : ℕ) (φ ψ : BoseDiracFock), (∀ nb : ℕ, φ nb (M + 1) = 0) →
          ∑ nb ∈ Finset.range (M + 1), ∑ nd ∈ Finset.range (M + 1),
            star (dAnnBose φ nb nd) * kreinEta ψ nb nd =
          ∑ nb ∈ Finset.range (M + 1), ∑ nd ∈ Finset.range (M + 2),
            star (φ nb nd) * kreinEta (dKreinSharp ψ) nb nd) ∧
        (∀ ψ : BoseDiracFock, dAnnBose (dKreinSharp ψ) - dKreinSharp (dAnnBose ψ) = -ψ) ∧
        (∀ ψ : BoseDiracFock, H_dirac_shared ω dDagBose ψ = H_CCR_std ω ψ) ∧
        (∀ nb nd : ℕ, H_dirac_shared ω dKreinSharp (ketBose nb nd) =
          ((ω * ((nb : ℝ) + (nd : ℝ)) : ℝ) : ℂ) • ketBose nb nd) ∧
        (∀ n : ℕ, kreinInner n (dKreinSharp^[n] (ketBose 0 0)) (dKreinSharp^[n] (ketBose 0 0)) =
          (ghostNorm n : ℂ) ∧ ghostNorm n = (-1 : ℝ) ^ n * (Nat.factorial n : ℝ)) ∧
        (∀ k : ℕ, (kreinInner (2 * k + 1) (dKreinSharp^[2 * k + 1] (ketBose 0 0))
          (dKreinSharp^[2 * k + 1] (ketBose 0 0))).re < 0)) ∧
      (∀ (L : ℕ) (hL : 3 ≤ L) (m : ℝ),
        0 < (dirac1D_CCR_t0 L m ⟨1, by omega⟩ 0 1).im ∧
        dirac1D_CCR_t0 L m ⟨1, by omega⟩ ≠ 0) ∧
      (∀ (L : ℕ) (hL4 : 4 ≤ L), Even L → ∀ r4 m : ℝ, 0 ≤ r4 → 0 < m →
        0 < (fccDirac_CCR_t0 L r4 m ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] (0, 0) (1, 1)).re ∧
        fccDirac_CCR_t0 L r4 m ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] ≠ 0) ∧
      ((photonCAR3 4 (fun m => Photon.omegaFCC (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2))
          (intVec3R ![1, 1, 0]) 0 0 = (((2 * Real.sqrt 2 - 3) / 64 : ℝ) : ℂ) ∧
        (2 * Real.sqrt 2 - 3) / 64 < 0) ∧
      (∀ (L : ℕ), 6 ≤ L → Even L →
        1 / (L : ℝ) ^ 3 ≤
          (photonCAR3 L (fun m => Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))
            (intVec3R ![1, 1, 0]) 0 0).re) ∧
      (∀ (L : ℕ), 4 ≤ L → Even L →
        photonCAR3 L (fun m => Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))
          (intVec3R ![1, 1, 0]) 0 0 ≠ 0) ∧
      (∀ (L : ℕ), 2 ≤ L → Even L →
        photonCAR3 L (fun m => Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))
          (intVec3R ![1, 0, 0]) 0 0 = 0))) ∧
    (((∀ η : ℂ, (sl2cBoostZ η).det = 1) ∧
        (∀ φ : ℂ, (sl2cRotL φ).det = 1 ∧ (sl2cRotR φ).det = 1) ∧
        sl2c_PT_L = -1 ∧ sl2c_PT_R = 1 ∧ sl2c_PT_L.det = 1 ∧ sl2c_PT_R.det = 1 ∧
        sl2cRotL (2 * Real.pi) = -1 ∧ sl2cRotR (2 * Real.pi) = -1 ∧
        (∀ t x y z : ℝ, sl2c_PT_L * hermMink t x y z * sl2c_PT_R = hermMink (-t) (-x) (-y) (-z))) ∧
      (∀ (twoJL twoJR : ℕ) (Φ : SpinorTensor twoJL twoJR) (Φdag : SpinorTensor twoJR twoJL),
        actSL2C twoJL twoJR (sl2cRotL (2 * Real.pi)) (sl2cRotR (2 * Real.pi)) Φ =
          ((-1 : ℂ) ^ (twoJL + twoJR)) • Φ ∧
        actSL2C twoJL twoJR sl2c_PT_L sl2c_PT_R Φ = ((-1 : ℂ) ^ twoJL) • Φ ∧
        actSL2C twoJR twoJL sl2c_PT_L sl2c_PT_R Φdag = ((-1 : ℂ) ^ twoJR) • Φdag ∧
        ((-1 : ℂ) ^ twoJL) * ((-1 : ℂ) ^ twoJR) = (-1 : ℂ) ^ (twoJL + twoJR)) ∧
      (∀ (twoS : ℕ) (ε : ℂ) (W : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ),
        (ε = 1 ∨ ε = -1) → W x ≠ 0 → W (-x) = (-1 : ℂ) ^ twoS * W x →
          ((W x - ε * W (-x) = 0 ↔ ε = (-1 : ℂ) ^ twoS) ∧
           (W x - ε * W (-x) = 0 → (Even twoS ↔ ε = 1) ∧ (Odd twoS ↔ ε = -1)))) ∧
      ((∀ (P V : Type) [AddCommGroup V] [Module ℂ V] (C : P → P → V) (twoS : ℕ),
          (∀ p q : P, C p q = ((-1 : ℂ) ^ twoS) • C q p) →
          (∀ p1 p2 : P, C p2 p1 = ((-1 : ℂ) ^ twoS) • C p1 p2) ∧
          (Odd twoS → ∀ p : P, C p p = 0)) ∧
        (∀ {N : ℕ} (m1 m2 : Fin N) (ψ : MultiFermiFock N),
          fDagMulti m1 (fDagMulti m2 ψ) = (-1 : ℂ) • fDagMulti m2 (fDagMulti m1 ψ) ∧
          fDagMulti m1 (fDagMulti m1 ψ) = 0) ∧
        (∀ {M : Type} [DecidableEq M] (m1 m2 : M) (ψ : MultiBosonFock M) (n : ℕ),
          bDagMulti m1 (bDagMulti m2 ψ) = bDagMulti m2 (bDagMulti m1 ψ) ∧
          (bDagMulti m1)^[n] (ketMultiBoson (M := M) (fun _ => 0)) ≠ 0)) ∧
      ((U64 10 * U64 11) ^ 3 = -1 ∧
        (∀ n : Fin 3 → ℝ, dot3R n n = 1 →
          DoubleSlitAndSternGerlach.R_SG_E12 n (2 * Real.pi) = -1) ∧
        rotZ3 (2 * Real.pi) = 1 ∧
        GravitationalWaves.rotZ4 (2 * Real.pi) * GravitationalWaves.epsPlus4 *
          (GravitationalWaves.rotZ4 (2 * Real.pi))ᵀ = GravitationalWaves.epsPlus4)) := by
  have h2pi := CleanCrystal_SpinStatistics_FockPositivity_Microcausality_And_2PiPhase.2.2.2
  have hSS := sl2c_spin_statistics_dichotomy
  refine ⟨⟨fun r4 m hr4 hm k => ?_, photonField3D_derivations, dirac1DField_derivations,
      fccDiracField_derivations⟩,
    ⟨krein_operator_closure, dirac1D_CCR_t0_general_L, fccDirac_CCR_t0_even_L, photonCAR3_even_L⟩,
    ⟨hSS.1, hSS.2.1, hSS.2.2.1, hSS.2.2.2,
      ⟨h2pi.1.1, fun n hn => (h2pi.1.2.1 n hn).1, h2pi.2.2.1, h2pi.2.2.2.1⟩⟩⟩
  have hf := fccProj_spectral_laws r4 m hr4 hm k
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2⟩

/-- **Combined Master Theorem (`EquivalencePrinciple_TurnRules_And_SpinStatistics_master`, `CRY-160`, `CRY-103`, `CRY-163`, `shape, not a result`):**
Bundles all three green-box closures in pure clean-crystal Lean 4. -/
theorem EquivalencePrinciple_TurnRules_And_SpinStatistics_master :
    (∀ k μ : ℝ,
      (1 / 2 : ℂ) • (W_8d k μ 0 0 + (W_8d k μ 0 0)ᴴ) =
        ((Real.cos k * Real.cos μ : ℝ) : ℂ) • P_8d ∧
      (Hsin_8d k μ 0 0) ^ 2 = ((1 - (Real.cos μ * Real.cos k) ^ 2 : ℝ) : ℂ) • 1) ∧
    (∀ (α β C : ℝ → ℝ),
      (∀ μ ∈ Set.Ioo 0 (Real.pi / 2), ∀ k ∈ Set.Ioo (-Real.pi) Real.pi,
        accelNorm μ (Real.cos k) (α μ) (β μ) = C k) →
      (∀ μ ∈ Set.Ioo 0 (Real.pi / 2), α μ = 0 ∧ β μ = 0) ∧
      (∀ k ∈ Set.Ioo (-Real.pi) Real.pi, C k = 0)) ∧
    (∀ (twoS : ℕ) (ε : ℂ) (W : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ),
      (ε = 1 ∨ ε = -1) → W x ≠ 0 → W (-x) = (-1 : ℂ) ^ twoS * W x →
        ((W x - ε * W (-x) = 0 ↔ ε = (-1 : ℂ) ^ twoS) ∧
         (W x - ε * W (-x) = 0 → (Even twoS ↔ ε = 1) ∧ (Odd twoS ↔ ε = -1)))) ∧
    (∀ (L : ℕ), 4 ≤ L → Even L →
      photonCAR3 L (fun m => Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))
        (intVec3R ![1, 1, 0]) 0 0 ≠ 0) ∧
    (∀ (L : ℕ) (hL4 : 4 ≤ L), Even L → ∀ r4 m : ℝ, 0 ≤ r4 → 0 < m →
      0 < (fccDirac_CCR_t0 L r4 m ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] (0, 0) (1, 1)).re) ∧
    (∀ (L : ℕ) (hL : 3 ≤ L) (m : ℝ), 0 < (dirac1D_CCR_t0 L m ⟨1, by omega⟩ 0 1).im) :=
  ⟨WeightEqualsInertia_DwellFlip8D_FCCDiracCayley_CRY160.1,
   WeightAgainstInertia_TurnRuleForcedSlope_And_SpeedNoGo_CRY103.2.2.1,
   SpinStatistics_SpectralProjectors_KreinOperator_GeneralL_And_SL2CPTDichotomy_CRY163.2.2.2.2.1,
   SpinStatistics_SpectralProjectors_KreinOperator_GeneralL_And_SL2CPTDichotomy_CRY163.2.1.2.2.2.2.2.1,
   fun L hL4 hLe r4 m hr4 hm =>
     (SpinStatistics_SpectralProjectors_KreinOperator_GeneralL_And_SL2CPTDichotomy_CRY163.2.1.2.2.1 L hL4 hLe r4 m hr4 hm).1,
   fun L hL3 m =>
     (SpinStatistics_SpectralProjectors_KreinOperator_GeneralL_And_SL2CPTDichotomy_CRY163.2.1.2.1 L hL3 m).1⟩

#print axioms WeightEqualsInertia_DwellFlip8D_FCCDiracCayley_CRY160
#print axioms WeightAgainstInertia_TurnRuleForcedSlope_And_SpeedNoGo_CRY103
#print axioms SpinStatistics_SpectralProjectors_KreinOperator_GeneralL_And_SL2CPTDichotomy_CRY163
#print axioms EquivalencePrinciple_TurnRules_And_SpinStatistics_master

end Reached.EquivalencePrincipleTurnRulesAndSpinStatistics

