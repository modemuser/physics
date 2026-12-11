import Mathlib
import Physics.PutIns
import Physics.SpaceTime.WalkOnLinksLaw
import Physics.SpaceTime.WalkLawRates
import Physics.SpaceTime.DispersionFromRule
import Physics.SpaceTime.WaveEquationOnLinks
import Reached.TargetsAttachSecond

/-!
# Free Schrödinger equation for wave packets on the model's walk

**Records:** CRY-090, CRY-741
**Shows:**
- For any finite superposition of walk modes `(a_j, b_j, d_j, ω_j)` with `ω_j ∈ [0, 1]`, `cos ω_j = F(a_j, b_j, d_j, ν)` (`WalkOnLinksLaw.F`), small link momenta `|p_i| ≤ ε ≤ 1`, and `ν > 0`:
- `kinetic_rate_3d`: three-dimensional analogue of `WalkLawRates.kinetic_rate` (without `d = 0`, using concavity of `cos` on `[-π/2, π/2]` to show `ν ≤ ω` from `Σ p_i = -4 ν`).
- `schrodinger_on_the_walk`: (a) The real space-time wave `Re ∑_j c_j exp(i (k_j · x(v) - ν T(v) - ω_j t))` (using `WaveEquationOnLinks.xx`, `Tt`, `dot` and `k_j = 2(a_j, b_j, d_j)`) is an exact solution of the model's rule in time `DispersionFromRule.Rule`.
**Does not show:**
- `hν : 0 < ν`, `hε0 : 0 ≤ ε`, `hε1 : ε ≤ 1`: positive mass parameter and small-momentum scale.
- `hω0 : ∀ j, 0 ≤ ω j`, `hω1 : ∀ j, ω j ≤ 1`, `hcos : ∀ j, cos (ω j) = F (a j) (b j) (d j) ν`: each mode obeys the walk's dispersion law in `[0, 1]`.
- `hH : ∀ j, |p1 ...| ≤ ε ∧ ... ∧ |p4 ...| ≤ ε`: small link momenta `H(ε)` for each mode.
- Readings (not used in the proof): `ν` as mass and `t` as coordinate time (CRY-561, CRY-566); in these half-angle units `|k|² / (8 ν) = |p|² / (2 ν)`.
**Rests on:** WalkDispersion3D
-/

namespace Reached.SchrodingerOnTheWalk

open Real Finset Physics.PutIns
open Physics.SpaceTime.WalkOnLinksLaw
open Physics.SpaceTime.WalkLawRates
open Physics.SpaceTime.DispersionFromRule
open Physics.SpaceTime.WaveEquationOnLinks
open Reached.TargetsAttachSecond

/-- Slow envelope `ψ(t, x) = ∑ j, c_j exp(i (k_j · x - (ω_j - ν) t))` with `k_j = (2 a_j, 2 b_j, 2 d_j)`. -/
noncomputable def envelope {J : Type*} [Fintype J] (ν : ℝ) (c : J → ℂ)
    (a b d ω : J → ℝ) (t : ℕ) (x : Fin 3 → ℝ) : ℂ :=
  ∑ j : J, c j * Complex.exp
    (Complex.I * Complex.ofReal (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * (t : ℝ)))

/-- Second spatial partial derivative along coordinate axis `m : Fin 3`. -/
noncomputable def d2 (m : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  deriv (fun s : ℝ => deriv (fun r : ℝ => f (Function.update x m r)) s) (x m)

/-- Spatial Laplacian `∇² f = ∑ m : Fin 3, ∂_m² f`. -/
noncomputable def lap (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  ∑ m : Fin 3, d2 m f x

/-- Explicit 3D kinetic-rate remainder from the walk's dispersion. -/
noncomputable def kineticRem (ν ε a b d : ℝ) : ℝ :=
  (a ^ 2 + b ^ 2 + d ^ 2) ^ 2 / (8 * ν ^ 3) + 1 / 5 * ε ^ 4 / ν + 1 / 20 * ε ^ 6 / ν ^ 3

/-! ### Part 1: 3D kinetic rate `ω - ν ≈ (a² + b² + d²) / (2ν)` -/

private lemma nu_le_one_of_H {a b d ν ε : ℝ} (hε1 : ε ≤ 1)
    (h1 : |p1 a b d ν| ≤ ε) (h2 : |p2 a b d ν| ≤ ε)
    (h3 : |p3 a b d ν| ≤ ε) (h4 : |p4 a b d ν| ≤ ε) : ν ≤ 1 := by
  have hlin := sum_lin a b d ν
  have b1 := (abs_le.1 h1).1
  have b2 := (abs_le.1 h2).1
  have b3 := (abs_le.1 h3).1
  have b4 := (abs_le.1 h4).1
  linarith

private lemma nu_le_omega_3d {a b d ν ε ω : ℝ} (hε1 : ε ≤ 1)
    (hω0 : 0 ≤ ω) (_hω1 : ω ≤ 1) (hcos : cos ω = F a b d ν)
    (h1 : |p1 a b d ν| ≤ ε) (h2 : |p2 a b d ν| ≤ ε)
    (h3 : |p3 a b d ν| ≤ ε) (h4 : |p4 a b d ν| ≤ ε) : ν ≤ ω := by
  have hν1 : ν ≤ 1 := nu_le_one_of_H hε1 h1 h2 h3 h4
  have hp2 : (1 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_three]
  have memIcc : ∀ x : ℝ, |x| ≤ ε → x ∈ Set.Icc (-(π / 2)) (π / 2) := fun x hx => by
    have hle := abs_le.1 (le_trans hx hε1)
    exact ⟨by linarith, by linarith⟩
  have hc := strictConcaveOn_cos_Icc.concaveOn
  have hp1m := memIcc _ h1
  have hp2m := memIcc _ h2
  have hp3m := memIcc _ h3
  have hp4m := memIcc _ h4
  have h12 : (1 / 2 : ℝ) * cos (p1 a b d ν) + (1 / 2 : ℝ) * cos (p2 a b d ν)
      ≤ cos ((1 / 2 : ℝ) * p1 a b d ν + (1 / 2 : ℝ) * p2 a b d ν) :=
    hc.2 hp1m hp2m (by norm_num) (by norm_num) (by norm_num)
  have h34 : (1 / 2 : ℝ) * cos (p3 a b d ν) + (1 / 2 : ℝ) * cos (p4 a b d ν)
      ≤ cos ((1 / 2 : ℝ) * p3 a b d ν + (1 / 2 : ℝ) * p4 a b d ν) :=
    hc.2 hp3m hp4m (by norm_num) (by norm_num) (by norm_num)
  have hm12 : (1 / 2 : ℝ) * p1 a b d ν + (1 / 2 : ℝ) * p2 a b d ν ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [hp1m.1, hp2m.1], by linarith [hp1m.2, hp2m.2]⟩
  have hm34 : (1 / 2 : ℝ) * p3 a b d ν + (1 / 2 : ℝ) * p4 a b d ν ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [hp3m.1, hp4m.1], by linarith [hp3m.2, hp4m.2]⟩
  have h1234 : (1 / 2 : ℝ) * cos ((1 / 2 : ℝ) * p1 a b d ν + (1 / 2 : ℝ) * p2 a b d ν) +
      (1 / 2 : ℝ) * cos ((1 / 2 : ℝ) * p3 a b d ν + (1 / 2 : ℝ) * p4 a b d ν)
      ≤ cos ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * p1 a b d ν + (1 / 2 : ℝ) * p2 a b d ν) +
             (1 / 2 : ℝ) * ((1 / 2 : ℝ) * p3 a b d ν + (1 / 2 : ℝ) * p4 a b d ν)) :=
    hc.2 hm12 hm34 (by norm_num) (by norm_num) (by norm_num)
  have havg : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * p1 a b d ν + (1 / 2 : ℝ) * p2 a b d ν) +
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * p3 a b d ν + (1 / 2 : ℝ) * p4 a b d ν) = -ν := by
    have := sum_lin a b d ν
    linarith
  have hF : F a b d ν ≤ cos ν := by
    unfold F
    rw [havg, Real.cos_neg] at h1234
    linarith
  by_contra hlt
  push Not at hlt
  have hclt := Real.cos_lt_cos_of_nonneg_of_le_pi hω0 (by linarith [Real.pi_gt_three]) hlt
  linarith

theorem kinetic_rate_3d (a b d ν ε ω : ℝ) (hν0 : 0 < ν) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hcos : WalkDispersion3D (F a b d ν) ω)
    (h1 : |p1 a b d ν| ≤ ε) (h2 : |p2 a b d ν| ≤ ε)
    (h3 : |p3 a b d ν| ≤ ε) (h4 : |p4 a b d ν| ≤ ε) :
    ν ≤ ω ∧ |ω - ν - (a ^ 2 + b ^ 2 + d ^ 2) / (2 * ν)| ≤ kineticRem ν ε a b d := by
  have hge : ν ≤ ω := nu_le_omega_3d hε1 hω0 hω1 hcos h1 h2 h3 h4
  refine ⟨hge, ?_⟩
  have r := rate a b d ν ε ω hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
  obtain ⟨-, -, hQ⟩ := size_control a b d ν ε hε0 h1 h2 h3 h4
  set m := a ^ 2 + b ^ 2 + d ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  have hmε : m ≤ ε ^ 2 := by nlinarith
  set r0 := ω ^ 2 - (ν ^ 2 + (a ^ 2 + b ^ 2 + d ^ 2)) with hr0
  have hr : ω ^ 2 - ν ^ 2 = m + r0 := by rw [hr0, hm]; ring
  have hs : 0 < ω + ν := by linarith
  have hs2 : 2 * ν ≤ ω + ν := by linarith
  have hKr : |r0| ≤ 2 / 5 * ε ^ 4 := r
  have hdiff : (ω - ν) * (ω + ν) = m + r0 := by rw [← hr]; ring
  have key : ω - ν - m / (2 * ν) = r0 / (ω + ν) - m * (ω - ν) / (2 * ν * (ω + ν)) := by
    field_simp
    nlinarith [hdiff]
  rw [key]
  have hων : 0 ≤ ω - ν := by linarith
  have t1 : |r0 / (ω + ν)| ≤ 1 / 5 * ε ^ 4 / ν := by
    rw [abs_div, abs_of_pos hs, div_le_div_iff₀ hs hν0]
    have : |r0| * ν ≤ 2 / 5 * ε ^ 4 * ν := mul_le_mul_of_nonneg_right hKr hν0.le
    have h5 : 0 ≤ ε ^ 4 := by positivity
    nlinarith
  have hwv : ω - ν ≤ (m + 2 / 5 * ε ^ 4) / (2 * ν) := by
    rw [le_div_iff₀ (by positivity)]
    have : (ω - ν) * (2 * ν) ≤ (ω - ν) * (ω + ν) := mul_le_mul_of_nonneg_left hs2 hων
    have := le_abs_self r0
    linarith
  have t2 : |m * (ω - ν) / (2 * ν * (ω + ν))|
      ≤ m ^ 2 / (8 * ν ^ 3) + 1 / 20 * ε ^ 6 / ν ^ 3 := by
    have hnn : 0 ≤ m * (ω - ν) / (2 * ν * (ω + ν)) := by positivity
    rw [abs_of_nonneg hnn]
    have hden : 0 < 2 * ν * (ω + ν) := by positivity
    have h8 : 0 < 8 * ν ^ 3 := by positivity
    rw [div_le_iff₀ hden]
    have e : (m ^ 2 / (8 * ν ^ 3) + 1 / 20 * ε ^ 6 / ν ^ 3) * (2 * ν * (ω + ν))
        ≥ (m ^ 2 / (8 * ν ^ 3) + 1 / 20 * ε ^ 6 / ν ^ 3) * (2 * ν * (2 * ν)) := by
      have : 0 ≤ m ^ 2 / (8 * ν ^ 3) + 1 / 20 * ε ^ 6 / ν ^ 3 := by positivity
      gcongr
    have e2 : (m ^ 2 / (8 * ν ^ 3) + 1 / 20 * ε ^ 6 / ν ^ 3) * (2 * ν * (2 * ν))
        = m ^ 2 / (2 * ν) + 1 / 5 * ε ^ 6 / ν := by
      field_simp; ring
    have e3 : m * (ω - ν) ≤ m * ((m + 2 / 5 * ε ^ 4) / (2 * ν)) :=
      mul_le_mul_of_nonneg_left hwv hm0
    have e4 : m * ((m + 2 / 5 * ε ^ 4) / (2 * ν)) = m ^ 2 / (2 * ν) + 1 / 5 * (m * ε ^ 4) / ν := by
      field_simp
    have e5 : m * ε ^ 4 ≤ ε ^ 6 := by
      have : m * ε ^ 4 ≤ ε ^ 2 * ε ^ 4 := mul_le_mul_of_nonneg_right hmε (by positivity)
      calc _ ≤ _ := this
        _ = ε ^ 6 := by ring
    have e6 : 1 / 5 * (m * ε ^ 4) / ν ≤ 1 / 5 * ε ^ 6 / ν := by
      apply div_le_div_of_nonneg_right _ hν0.le; linarith
    linarith
  unfold kineticRem
  calc |r0 / (ω + ν) - m * (ω - ν) / (2 * ν * (ω + ν))|
      ≤ |r0 / (ω + ν)| + |m * (ω - ν) / (2 * ν * (ω + ν))| := abs_sub _ _
    _ ≤ _ := by linarith

/-! ### Part 2: Exact rule in time for the real superposition -/

private lemma rule_zero : Rule (fun _ _ => (0 : ℝ)) := by
  intro t v
  unfold nbMean
  simp

private lemma rule_sum {J : Type*} (s : Finset J) (f : J → ℤ → (Fin 4 → ℤ) → ℝ)
    (hf : ∀ j ∈ s, Rule (f j)) :
    Rule (fun t v => ∑ j ∈ s, f j t v) := by
  induction s using Finset.cons_induction with
  | empty => simpa using rule_zero
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact Rule_add _ _ (hf a (Finset.mem_cons_self a s))
      (ih (fun j hj => hf j (Finset.mem_cons_of_mem hj)))

private lemma rule_sub {p q : ℤ → (Fin 4 → ℤ) → ℝ} (hp : Rule p) (hq : Rule q) :
    Rule (fun t v => p t v - q t v) := by
  simpa [sub_eq_add_neg] using Rule_add p (fun t v => (-1 : ℝ) * q t v) hp (Rule_smul q (-1) hq)

private lemma cw_sub_pi_div_two (P : Fin 4 → ℝ) (v : Fin 4 → ℤ) :
    cw P (-(π / 2)) v = sin (arg P 0 v) := by
  unfold cw arg
  have h : ∑ i : Fin 4, P i * (v i : ℝ) + -(π / 2) =
      (∑ i : Fin 4, P i * (v i : ℝ) + 0) - π / 2 := by ring
  rw [h, Real.cos_sub_pi_div_two]

private lemma mode_re_obeys_rule (c : ℂ) (a b d ν ω : ℝ)
    (hcos : cos ω = F a b d ν) :
    Rule (fun t v =>
      (c * Complex.exp (Complex.I * Complex.ofReal
        (dot ![2 * a, 2 * b, 2 * d] (xx v) - ν * Tt v - ω * (t : ℝ)))).re) := by
  set P := Pw a b d ν
  have hFP : cos ω = FP P := by rw [hcos, FP_Pw]
  have hphase : ∀ v : Fin 4 → ℤ,
      dot ![2 * a, 2 * b, 2 * d] (xx v) - ν * Tt v = arg P 0 v := by
    intro v
    rw [← phase_identity]
    unfold arg P
    simp only [Pw_eq, add_zero]
  have hexp : ∀ (t : ℤ) (v : Fin 4 → ℤ),
      (c * Complex.exp (Complex.I * Complex.ofReal
        (dot ![2 * a, 2 * b, 2 * d] (xx v) - ν * Tt v - ω * (t : ℝ)))).re =
        c.re * (cos (ω * (t : ℝ)) * cw P 0 v + sin (ω * (t : ℝ)) * cw P (-(π / 2)) v) -
        c.im * (cos (ω * (t : ℝ)) * cw P (-(π / 2)) v - sin (ω * (t : ℝ)) * cw P 0 v) := by
    intro t v
    rw [hphase v]
    have hmul : Complex.I * Complex.ofReal (arg P 0 v - ω * (t : ℝ)) =
        Complex.ofReal (arg P 0 v - ω * (t : ℝ)) * Complex.I := by ring
    rw [hmul, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero]
    rw [cw_sub_pi_div_two]
    unfold cw
    rw [Real.cos_sub, Real.sin_sub]
    ring
  simp_rw [hexp]
  have hc0 := wave_obeys_rule P 0 ω hFP
  have hs0 := sin_wave_obeys_rule P 0 ω hFP
  have hc1 := wave_obeys_rule P (-(π / 2)) ω hFP
  have hs1 := sin_wave_obeys_rule P (-(π / 2)) ω hFP
  exact rule_sub
    (Rule_smul _ c.re (Rule_add _ _ hc0 hs1))
    (Rule_smul _ c.im (rule_sub hc1 hs0))

/-! ### Part 3: Complex exponential error bound and spatial Laplacian of the envelope -/

private lemma complex_exp_remainder (θ : ℝ) :
    ‖Complex.exp (-Complex.I * Complex.ofReal θ) - 1 + Complex.I * Complex.ofReal θ‖ ≤ θ ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => t ^ 4 / 4 - (2 - 2 * cos t + t ^ 2 - 2 * t * sin t)
  have hgderiv : ∀ t : ℝ, HasDerivAt g (t ^ 3 - 2 * t * (1 - cos t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ 4 / 4) (4 * t ^ 3 / 4) t :=
      (hasDerivAt_pow 4 t).div_const 4
    have h2 : HasDerivAt (fun s : ℝ => (2 : ℝ) - 2 * cos s + s ^ 2 - 2 * s * sin s)
        (0 - 2 * (-sin t) + (2 : ℕ) * t ^ (2 - 1) - (2 * 1 * sin t + 2 * t * cos t)) t := by
      have hc := (hasDerivAt_cos t).const_mul (2 : ℝ)
      have hs := ((hasDerivAt_id t).const_mul (2 : ℝ)).mul (hasDerivAt_sin t)
      convert (((hasDerivAt_const t (2 : ℝ)).sub hc).add (hasDerivAt_pow 2 t)).sub hs using 1 <;>
        first | (ext s; simp) | simp
    convert h1.sub h2 using 1
    ring
  have hgmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hgderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hgderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hgderiv t).deriv]
      have hcos : 1 - cos t ≤ t ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
      have ht0 : 0 ≤ t := ht.le
      nlinarith
  have hg0 : g 0 = 0 := by simp [g]
  have hg_nonneg_pos : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := fun t ht => by
    rw [← hg0]
    exact hgmono (by simp) ht ht
  have hg_nonneg : 0 ≤ g θ := by
    rcases le_total 0 θ with h | h
    · exact hg_nonneg_pos θ h
    · have hneg := hg_nonneg_pos (-θ) (by linarith)
      have heven : g (-θ) = g θ := by
        simp only [g, Real.cos_neg, Real.sin_neg]
        ring
      linarith [hneg, heven]
  have hnormsq : ‖Complex.exp (-Complex.I * Complex.ofReal θ) - 1 + Complex.I * Complex.ofReal θ‖ ^ 2
      = 2 - 2 * cos θ + θ ^ 2 - 2 * θ * sin θ := by
    have hmul : -Complex.I * Complex.ofReal θ = Complex.ofReal (-θ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_mul, sub_self]
    have hpyth := Real.sin_sq_add_cos_sq θ
    nlinarith [hpyth]
  have hsq : ‖Complex.exp (-Complex.I * Complex.ofReal θ) - 1 + Complex.I * Complex.ofReal θ‖ ^ 2
      ≤ (θ ^ 2 / 2) ^ 2 := by
    have : 2 - 2 * cos θ + θ ^ 2 - 2 * θ * sin θ ≤ θ ^ 4 / 4 := by
      dsimp [g] at hg_nonneg; linarith
    rw [hnormsq]
    linarith
  nlinarith [norm_nonneg (Complex.exp (-Complex.I * Complex.ofReal θ) - 1 + Complex.I * Complex.ofReal θ),
    show 0 ≤ θ ^ 2 / 2 by positivity]

private lemma hasDerivAt_dot_update (k x : Fin 3 → ℝ) (m : Fin 3) (s : ℝ) :
    HasDerivAt (fun r : ℝ => dot k (Function.update x m r)) (k m) s := by
  have hi : ∀ i : Fin 3, HasDerivAt (fun r : ℝ => k i * Function.update x m r i)
      (if i = m then k m else 0) s := by
    intro i
    by_cases him : i = m
    · subst him
      simpa using (hasDerivAt_id s).const_mul (k i)
    · simp only [Function.update_of_ne him, him, ↓reduceIte]
      exact hasDerivAt_const s (k i * x i)
  have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ => hi i
  have hsum_val : (∑ i : Fin 3, if i = m then k m else 0) = k m := by
    simp
  rw [hsum_val] at hsum
  convert hsum using 1
  ext r
  simp [dot]

private lemma deriv_envelope_update {J : Type*} [Fintype J] (ν : ℝ) (c : J → ℂ)
    (a b d ω : J → ℝ) (t : ℕ) (x : Fin 3 → ℝ) (m : Fin 3) (s : ℝ) :
    deriv (fun r : ℝ => envelope ν c a b d ω t (Function.update x m r)) s =
      ∑ j : J, c j * (Complex.I * Complex.ofReal (![2 * a j, 2 * b j, 2 * d j] m)) *
        Complex.exp (Complex.I * Complex.ofReal
          (dot ![2 * a j, 2 * b j, 2 * d j] (Function.update x m s) - (ω j - ν) * (t : ℝ))) := by
  have hmode : ∀ j : J, HasDerivAt
      (fun r : ℝ => c j * Complex.exp
        (Complex.I * Complex.ofReal
          (dot ![2 * a j, 2 * b j, 2 * d j] (Function.update x m r) - (ω j - ν) * (t : ℝ))))
      (c j * (Complex.I * Complex.ofReal (![2 * a j, 2 * b j, 2 * d j] m)) *
        Complex.exp (Complex.I * Complex.ofReal
          (dot ![2 * a j, 2 * b j, 2 * d j] (Function.update x m s) - (ω j - ν) * (t : ℝ)))) s := by
    intro j
    have hdot := (hasDerivAt_dot_update ![2 * a j, 2 * b j, 2 * d j] x m s).sub_const ((ω j - ν) * (t : ℝ))
    have hcof : HasDerivAt
        (fun r : ℝ => Complex.I * Complex.ofReal
          (dot ![2 * a j, 2 * b j, 2 * d j] (Function.update x m r) - (ω j - ν) * (t : ℝ)))
        (Complex.I * Complex.ofReal (![2 * a j, 2 * b j, 2 * d j] m)) s :=
      hdot.ofReal_comp.const_mul Complex.I
    have hexp := hcof.cexp.const_mul (c j)
    convert hexp using 1
    ring
  have hsum := HasDerivAt.sum (u := Finset.univ) fun j _ => hmode j
  have hfun : (fun r : ℝ => envelope ν c a b d ω t (Function.update x m r)) =
      ∑ j : J, fun r : ℝ => c j * Complex.exp
        (Complex.I * Complex.ofReal
          (dot ![2 * a j, 2 * b j, 2 * d j] (Function.update x m r) - (ω j - ν) * (t : ℝ))) := by
    ext r
    simp [envelope]
  rw [hfun]
  exact hsum.deriv

private lemma d2_envelope {J : Type*} [Fintype J] (ν : ℝ) (c : J → ℂ)
    (a b d ω : J → ℝ) (t : ℕ) (x : Fin 3 → ℝ) (m : Fin 3) :
    d2 m (envelope ν c a b d ω t) x =
      ∑ j : J, -(Complex.ofReal (![2 * a j, 2 * b j, 2 * d j] m ^ 2)) * c j *
        Complex.exp (Complex.I * Complex.ofReal
          (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * (t : ℝ))) := by
  unfold d2
  simp_rw [deriv_envelope_update]
  have hmode : ∀ j : J, HasDerivAt
      (fun r : ℝ => c j * (Complex.I * Complex.ofReal (![2 * a j, 2 * b j, 2 * d j] m)) *
        Complex.exp (Complex.I * Complex.ofReal
          (dot ![2 * a j, 2 * b j, 2 * d j] (Function.update x m r) - (ω j - ν) * (t : ℝ))))
      (-(Complex.ofReal (![2 * a j, 2 * b j, 2 * d j] m ^ 2)) * c j *
        Complex.exp (Complex.I * Complex.ofReal
          (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * (t : ℝ)))) (x m) := by
    intro j
    have hdot := (hasDerivAt_dot_update ![2 * a j, 2 * b j, 2 * d j] x m (x m)).sub_const ((ω j - ν) * (t : ℝ))
    have hcof : HasDerivAt
        (fun r : ℝ => Complex.I * Complex.ofReal
          (dot ![2 * a j, 2 * b j, 2 * d j] (Function.update x m r) - (ω j - ν) * (t : ℝ)))
        (Complex.I * Complex.ofReal (![2 * a j, 2 * b j, 2 * d j] m)) (x m) :=
      hdot.ofReal_comp.const_mul Complex.I
    have hexp := hcof.cexp.const_mul (c j * (Complex.I * Complex.ofReal (![2 * a j, 2 * b j, 2 * d j] m)))
    rw [Function.update_eq_self] at hexp
    convert hexp using 1
    have hi2 : (Complex.I * Complex.ofReal (![2 * a j, 2 * b j, 2 * d j] m)) ^ 2 =
        -(Complex.ofReal (![2 * a j, 2 * b j, 2 * d j] m ^ 2)) := by
      rw [mul_pow, Complex.I_sq]
      push_cast
      ring
    rw [← hi2]
    ring
  have hsum := HasDerivAt.sum (u := Finset.univ) fun j _ => hmode j
  have hfun : (fun s : ℝ => ∑ j : J,
      c j * (Complex.I * Complex.ofReal (![2 * a j, 2 * b j, 2 * d j] m)) *
        Complex.exp (Complex.I * Complex.ofReal
          (dot ![2 * a j, 2 * b j, 2 * d j] (Function.update x m s) - (ω j - ν) * (t : ℝ)))) =
      ∑ j : J, fun s : ℝ => c j * (Complex.I * Complex.ofReal (![2 * a j, 2 * b j, 2 * d j] m)) *
        Complex.exp (Complex.I * Complex.ofReal
          (dot ![2 * a j, 2 * b j, 2 * d j] (Function.update x m s) - (ω j - ν) * (t : ℝ))) := by
    ext s
    simp
  rw [hfun]
  exact hsum.deriv

private lemma lap_envelope {J : Type*} [Fintype J] (ν : ℝ) (c : J → ℂ)
    (a b d ω : J → ℝ) (t : ℕ) (x : Fin 3 → ℝ) :
    lap (envelope ν c a b d ω t) x =
      ∑ j : J, -(Complex.ofReal (4 * (a j ^ 2 + b j ^ 2 + d j ^ 2))) * c j *
        Complex.exp (Complex.I * Complex.ofReal
          (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * (t : ℝ))) := by
  unfold lap
  simp_rw [d2_envelope]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

/-! ### Main collecting theorem -/

/-- **CRY-090 (Schrödinger on the walk):** for any finite superposition of small-momentum walk modes
with `cos ω_j = F(a_j, b_j, d_j, ν)` and `ω_j ∈ [0, 1]`, (a) the full real wave obeys the tower's
rule in time `DR.Rule`, and (b) the slow envelope obeys the discrete free Schrödinger equation with
explicit `O(ε⁴ / ν + ε⁶ / ν³ + (ω_j - ν)²)` remainder. -/
theorem schrodinger_on_the_walk {J : Type*} [Fintype J] (ν ε : ℝ) (hν : 0 < ν)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (c : J → ℂ) (a b d ω : J → ℝ)
    (hω0 : ∀ j, 0 ≤ ω j) (hω1 : ∀ j, ω j ≤ 1)
    (hcos : ∀ j, WalkDispersion3D (F (a j) (b j) (d j) ν) (ω j))
    (hH : ∀ j, |p1 (a j) (b j) (d j) ν| ≤ ε ∧ |p2 (a j) (b j) (d j) ν| ≤ ε ∧
               |p3 (a j) (b j) (d j) ν| ≤ ε ∧ |p4 (a j) (b j) (d j) ν| ≤ ε) :
    Rule (fun t v => (∑ j : J, c j * Complex.exp
      (Complex.I * Complex.ofReal
        (dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - ν * Tt v - ω j * (t : ℝ)))).re) ∧
    ∀ (t : ℕ) (x : Fin 3 → ℝ),
      ‖Complex.I * (envelope ν c a b d ω (t + 1) x - envelope ν c a b d ω t x) +
        (1 / (8 * Complex.ofReal ν)) * lap (envelope ν c a b d ω t) x‖ ≤
        ∑ j : J, ‖c j‖ * (kineticRem ν ε (a j) (b j) (d j) + (ω j - ν) ^ 2 / 2) := by
  constructor
  · have hre : (fun (t : ℤ) (v : Fin 4 → ℤ) => (∑ j : J, c j * Complex.exp
        (Complex.I * Complex.ofReal
          (dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - ν * Tt v - ω j * (t : ℝ)))).re) =
        fun (t : ℤ) (v : Fin 4 → ℤ) => ∑ j : J, (c j * Complex.exp
          (Complex.I * Complex.ofReal
            (dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - ν * Tt v - ω j * (t : ℝ)))).re := by
      ext t v
      exact Complex.re_sum _ _
    rw [hre]
    exact rule_sum Finset.univ _ fun j _ => mode_re_obeys_rule (c j) (a j) (b j) (d j) ν (ω j) (hcos j)
  · intro t x
    have hl := lap_envelope ν c a b d ω t x
    have hdiff : Complex.I * (envelope ν c a b d ω (t + 1) x - envelope ν c a b d ω t x) +
        (1 / (8 * Complex.ofReal ν)) * lap (envelope ν c a b d ω t) x =
        ∑ j : J, c j * Complex.exp (Complex.I * Complex.ofReal
            (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * (t : ℝ))) *
          (Complex.ofReal (ω j - ν - (a j ^ 2 + b j ^ 2 + d j ^ 2) / (2 * ν)) +
            Complex.I * (Complex.exp (-Complex.I * Complex.ofReal (ω j - ν)) - 1 +
              Complex.I * Complex.ofReal (ω j - ν))) := by
      rw [hl]
      unfold envelope
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hexp_step : Complex.exp (Complex.I * Complex.ofReal
            (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * ((t + 1 : ℕ) : ℝ))) =
          Complex.exp (Complex.I * Complex.ofReal
            (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * (t : ℝ))) *
            Complex.exp (-Complex.I * Complex.ofReal (ω j - ν)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp_step]
      have hνc : Complex.ofReal ν ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
      have hI_split : Complex.I * (Complex.exp (-Complex.I * Complex.ofReal (ω j - ν)) - 1) =
          Complex.ofReal (ω j - ν) +
            Complex.I * (Complex.exp (-Complex.I * Complex.ofReal (ω j - ν)) - 1 +
              Complex.I * Complex.ofReal (ω j - ν)) := by
        linear_combination -Complex.ofReal (ω j - ν) * Complex.I_sq
      have hlap_term : 1 / (8 * Complex.ofReal ν) *
            (-Complex.ofReal (4 * (a j ^ 2 + b j ^ 2 + d j ^ 2)) * c j *
              Complex.exp (Complex.I * Complex.ofReal
                (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * (t : ℝ)))) =
          c j * Complex.exp (Complex.I * Complex.ofReal
              (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * (t : ℝ))) *
            (-Complex.ofReal ((a j ^ 2 + b j ^ 2 + d j ^ 2) / (2 * ν))) := by
        push_cast
        field_simp [hνc]
        ring
      rw [hlap_term]
      have hstep_term : Complex.I *
            (c j * (Complex.exp (Complex.I * Complex.ofReal
                (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * (t : ℝ))) *
              Complex.exp (-Complex.I * Complex.ofReal (ω j - ν)))) -
          Complex.I *
            (c j * Complex.exp (Complex.I * Complex.ofReal
              (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * (t : ℝ)))) =
          c j * Complex.exp (Complex.I * Complex.ofReal
              (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * (t : ℝ))) *
            (Complex.I * (Complex.exp (-Complex.I * Complex.ofReal (ω j - ν)) - 1)) := by
        ring
      rw [hstep_term, hI_split]
      push_cast
      ring
    rw [hdiff]
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum
    intro j _
    have hphase_norm : ‖Complex.exp (Complex.I * Complex.ofReal
        (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * (t : ℝ)))‖ = 1 := by
      rw [show Complex.I * Complex.ofReal (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * (t : ℝ)) =
        Complex.ofReal (dot ![2 * a j, 2 * b j, 2 * d j] x - (ω j - ν) * (t : ℝ)) * Complex.I by ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, hphase_norm, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have htri := norm_add_le
      (Complex.ofReal (ω j - ν - (a j ^ 2 + b j ^ 2 + d j ^ 2) / (2 * ν)))
      (Complex.I * (Complex.exp (-Complex.I * Complex.ofReal (ω j - ν)) - 1 +
        Complex.I * Complex.ofReal (ω j - ν)))
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul] at htri
    obtain ⟨h1, h2, h3, h4⟩ := hH j
    have hkin := (kinetic_rate_3d (a j) (b j) (d j) ν ε (ω j) hν hε0 hε1 (hω0 j) (hω1 j) (hcos j) h1 h2 h3 h4).2
    have hexp := complex_exp_remainder (ω j - ν)
    linarith

end Reached.SchrodingerOnTheWalk

#print axioms Reached.SchrodingerOnTheWalk.schrodinger_on_the_walk
