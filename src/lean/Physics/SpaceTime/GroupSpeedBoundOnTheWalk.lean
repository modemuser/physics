import Mathlib
import Physics.SpaceTime.WalkOnLinksLaw

/-!
# Group speed bound on the model's 3D walk

**Records:** CRY-744
**Shows:**
- For the model's full three-dimensional walk law `F a b c ν = (cos p₁ + cos p₂ + cos p₃ + cos p₄) / 4` (`WalkOnLinksLaw.F`, with link momenta `p₁..p₄` from `WalkOnLinksLaw`):
- `hasDerivAt_F_a`, `hasDerivAt_F_b`, `hasDerivAt_F_c` : exact partial derivatives `dFa`, `dFb`, `dFc` of `F` in `(a, b, c)`.
- `F_grad_identity` : exact four-squares identity `1 - F² - (dFa² + dFb² + dFc²) = ((c₁+c₂-c₃-c₄)² + (c₁-c₂+c₃-c₄)² + (c₁-c₂-c₃+c₄)² + (s₁+s₂+s₃+s₄)²) / 16` where `cᵢ = cos pᵢ`, `sᵢ = sin pᵢ`.
- `F_grad_sq_le` : unconditionally for all `(a, b, c, ν) : ℝ⁴`, `(∂_a F)² + (∂_b F)² + (∂_c F)² ≤ 1 - F²`.
- `hasDerivAt_arccos_F_*`, `arccos_F_grad_sq_le_one` : wherever `|F a b c ν| < 1`, the phase `ω(a, b, c, ν) = arccos (F a b c ν)` is differentiable in `(a, b, c)` and its group velocity satisfies `|∇_(a,b,c) ω|² ≤ 1` (i.e.
**Does not show:**
- That the model's 8x8 scattering walk has dispersion `cos ω = F` (`WalkOnLinksLaw` NOT-shown list); localized wave packets on the lattice; behaviour at the caustic `|F| = 1` where `arccos` is not differentiable.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.GroupSpeedBoundOnTheWalk

open Real
open Physics.SpaceTime.WalkOnLinksLaw

/-- Explicit partial derivative `∂F/∂a` in terms of `WalkOnLinksLaw.p1..p4`. -/
noncomputable def dFa (a b c ν : ℝ) : ℝ :=
  -(sin (p1 a b c ν) + sin (p2 a b c ν) - sin (p3 a b c ν) - sin (p4 a b c ν)) / 4

/-- Explicit partial derivative `∂F/∂b` in terms of `WalkOnLinksLaw.p1..p4`. -/
noncomputable def dFb (a b c ν : ℝ) : ℝ :=
  -(sin (p1 a b c ν) - sin (p2 a b c ν) + sin (p3 a b c ν) - sin (p4 a b c ν)) / 4

/-- Explicit partial derivative `∂F/∂c` in terms of `WalkOnLinksLaw.p1..p4`. -/
noncomputable def dFc (a b c ν : ℝ) : ℝ :=
  -(sin (p1 a b c ν) - sin (p2 a b c ν) - sin (p3 a b c ν) + sin (p4 a b c ν)) / 4

private lemma hasDerivAt_cos_linear (u : ℝ → ℝ) (u₀ s : ℝ) (hu : HasDerivAt u s u₀) :
    HasDerivAt (fun x => cos (u x)) (-sin (u u₀) * s) u₀ :=
  (Real.hasDerivAt_cos (u u₀)).comp u₀ hu

theorem hasDerivAt_F_a (a b c ν : ℝ) : HasDerivAt (fun x => F x b c ν) (dFa a b c ν) a := by
  have hp1 : HasDerivAt (fun x => p1 x b c ν) 1 a := by
    unfold p1
    simpa using (((hasDerivAt_id a).add_const b).add_const c).sub_const ν
  have hp2 : HasDerivAt (fun x => p2 x b c ν) 1 a := by
    unfold p2
    simpa using (((hasDerivAt_id a).sub_const b).sub_const c).sub_const ν
  have hp3 : HasDerivAt (fun x => p3 x b c ν) (-1) a := by
    unfold p3
    simpa using (((hasDerivAt_id a).neg.add_const b).sub_const c).sub_const ν
  have hp4 : HasDerivAt (fun x => p4 x b c ν) (-1) a := by
    unfold p4
    simpa using (((hasDerivAt_id a).neg.sub_const b).add_const c).sub_const ν
  have hsum := (((hasDerivAt_cos_linear _ a 1 hp1).add
    (hasDerivAt_cos_linear _ a 1 hp2)).add
    (hasDerivAt_cos_linear _ a (-1) hp3)).add
    (hasDerivAt_cos_linear _ a (-1) hp4)
  have hdiv := hsum.div_const 4
  refine hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
  · unfold F; simp only [Pi.add_apply]
  · unfold dFa; ring

theorem hasDerivAt_F_b (a b c ν : ℝ) : HasDerivAt (fun x => F a x c ν) (dFb a b c ν) b := by
  have hp1 : HasDerivAt (fun x => p1 a x c ν) 1 b := by
    unfold p1
    simpa using (((hasDerivAt_id b).const_add a).add_const c).sub_const ν
  have hp2 : HasDerivAt (fun x => p2 a x c ν) (-1) b := by
    unfold p2
    simpa using (((hasDerivAt_id b).const_sub a).sub_const c).sub_const ν
  have hp3 : HasDerivAt (fun x => p3 a x c ν) 1 b := by
    unfold p3
    simpa using (((hasDerivAt_id b).const_add (-a)).sub_const c).sub_const ν
  have hp4 : HasDerivAt (fun x => p4 a x c ν) (-1) b := by
    unfold p4
    simpa using (((hasDerivAt_id b).const_sub (-a)).add_const c).sub_const ν
  have hsum := (((hasDerivAt_cos_linear _ b 1 hp1).add
    (hasDerivAt_cos_linear _ b (-1) hp2)).add
    (hasDerivAt_cos_linear _ b 1 hp3)).add
    (hasDerivAt_cos_linear _ b (-1) hp4)
  have hdiv := hsum.div_const 4
  refine hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
  · unfold F; simp only [Pi.add_apply]
  · unfold dFb; ring

theorem hasDerivAt_F_c (a b c ν : ℝ) : HasDerivAt (fun x => F a b x ν) (dFc a b c ν) c := by
  have hp1 : HasDerivAt (fun x => p1 a b x ν) 1 c := by
    unfold p1
    simpa using ((hasDerivAt_id c).const_add (a + b)).sub_const ν
  have hp2 : HasDerivAt (fun x => p2 a b x ν) (-1) c := by
    unfold p2
    simpa using ((hasDerivAt_id c).const_sub (a - b)).sub_const ν
  have hp3 : HasDerivAt (fun x => p3 a b x ν) (-1) c := by
    unfold p3
    simpa using ((hasDerivAt_id c).const_sub (-a + b)).sub_const ν
  have hp4 : HasDerivAt (fun x => p4 a b x ν) 1 c := by
    unfold p4
    simpa using ((hasDerivAt_id c).const_add (-a - b)).sub_const ν
  have hsum := (((hasDerivAt_cos_linear _ c 1 hp1).add
    (hasDerivAt_cos_linear _ c (-1) hp2)).add
    (hasDerivAt_cos_linear _ c (-1) hp3)).add
    (hasDerivAt_cos_linear _ c 1 hp4)
  have hdiv := hsum.div_const 4
  refine hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
  · unfold F; simp only [Pi.add_apply]
  · unfold dFc; ring

theorem deriv_F_a (a b c ν : ℝ) : deriv (fun x => F x b c ν) a = dFa a b c ν :=
  (hasDerivAt_F_a a b c ν).deriv

theorem deriv_F_b (a b c ν : ℝ) : deriv (fun x => F a x c ν) b = dFb a b c ν :=
  (hasDerivAt_F_b a b c ν).deriv

theorem deriv_F_c (a b c ν : ℝ) : deriv (fun x => F a b x ν) c = dFc a b c ν :=
  (hasDerivAt_F_c a b c ν).deriv

/-- Exact four-squares identity for the gap `(1 - F²) - |∇F|²`. -/
theorem F_grad_identity (a b c ν : ℝ) :
    (1 - F a b c ν ^ 2) - (dFa a b c ν ^ 2 + dFb a b c ν ^ 2 + dFc a b c ν ^ 2) =
      ((cos (p1 a b c ν) + cos (p2 a b c ν) - cos (p3 a b c ν) - cos (p4 a b c ν)) ^ 2 +
       (cos (p1 a b c ν) - cos (p2 a b c ν) + cos (p3 a b c ν) - cos (p4 a b c ν)) ^ 2 +
       (cos (p1 a b c ν) - cos (p2 a b c ν) - cos (p3 a b c ν) + cos (p4 a b c ν)) ^ 2 +
       (sin (p1 a b c ν) + sin (p2 a b c ν) + sin (p3 a b c ν) + sin (p4 a b c ν)) ^ 2) / 16 := by
  have h1 := sin_sq_add_cos_sq (p1 a b c ν)
  have h2 := sin_sq_add_cos_sq (p2 a b c ν)
  have h3 := sin_sq_add_cos_sq (p3 a b c ν)
  have h4 := sin_sq_add_cos_sq (p4 a b c ν)
  unfold F dFa dFb dFc
  linarith [show (
      (1 - ((cos (p1 a b c ν) + cos (p2 a b c ν) + cos (p3 a b c ν) + cos (p4 a b c ν)) / 4) ^ 2) -
      ((-(sin (p1 a b c ν) + sin (p2 a b c ν) - sin (p3 a b c ν) - sin (p4 a b c ν)) / 4) ^ 2 +
       (-(sin (p1 a b c ν) - sin (p2 a b c ν) + sin (p3 a b c ν) - sin (p4 a b c ν)) / 4) ^ 2 +
       (-(sin (p1 a b c ν) - sin (p2 a b c ν) - sin (p3 a b c ν) + sin (p4 a b c ν)) / 4) ^ 2)) -
      ((cos (p1 a b c ν) + cos (p2 a b c ν) - cos (p3 a b c ν) - cos (p4 a b c ν)) ^ 2 +
       (cos (p1 a b c ν) - cos (p2 a b c ν) + cos (p3 a b c ν) - cos (p4 a b c ν)) ^ 2 +
       (cos (p1 a b c ν) - cos (p2 a b c ν) - cos (p3 a b c ν) + cos (p4 a b c ν)) ^ 2 +
       (sin (p1 a b c ν) + sin (p2 a b c ν) + sin (p3 a b c ν) + sin (p4 a b c ν)) ^ 2) / 16 =
      ((1 - (sin (p1 a b c ν) ^ 2 + cos (p1 a b c ν) ^ 2)) +
       (1 - (sin (p2 a b c ν) ^ 2 + cos (p2 a b c ν) ^ 2)) +
       (1 - (sin (p3 a b c ν) ^ 2 + cos (p3 a b c ν) ^ 2)) +
       (1 - (sin (p4 a b c ν) ^ 2 + cos (p4 a b c ν) ^ 2))) / 4 by ring]

theorem F_grad_sq_le (a b c ν : ℝ) :
    dFa a b c ν ^ 2 + dFb a b c ν ^ 2 + dFc a b c ν ^ 2 ≤ 1 - F a b c ν ^ 2 := by
  have hid := F_grad_identity a b c ν
  have hnonneg : 0 ≤ (1 - F a b c ν ^ 2) - (dFa a b c ν ^ 2 + dFb a b c ν ^ 2 + dFc a b c ν ^ 2) := by
    rw [hid]; positivity
  linarith

theorem hasDerivAt_arccos_F_a {a b c ν : ℝ} (hF : |F a b c ν| < 1) :
    HasDerivAt (fun x => Real.arccos (F x b c ν))
      (-dFa a b c ν / sqrt (1 - F a b c ν ^ 2)) a := by
  have hlt := abs_lt.mp hF
  have harc := Real.hasDerivAt_arccos (by linarith) (by linarith)
  have hcomp := harc.comp a (hasDerivAt_F_a a b c ν)
  exact hcomp.congr_deriv (by ring)

theorem hasDerivAt_arccos_F_b {a b c ν : ℝ} (hF : |F a b c ν| < 1) :
    HasDerivAt (fun x => Real.arccos (F a x c ν))
      (-dFb a b c ν / sqrt (1 - F a b c ν ^ 2)) b := by
  have hlt := abs_lt.mp hF
  have harc := Real.hasDerivAt_arccos (by linarith) (by linarith)
  have hcomp := harc.comp b (hasDerivAt_F_b a b c ν)
  exact hcomp.congr_deriv (by ring)

theorem hasDerivAt_arccos_F_c {a b c ν : ℝ} (hF : |F a b c ν| < 1) :
    HasDerivAt (fun x => Real.arccos (F a b x ν))
      (-dFc a b c ν / sqrt (1 - F a b c ν ^ 2)) c := by
  have hlt := abs_lt.mp hF
  have harc := Real.hasDerivAt_arccos (by linarith) (by linarith)
  have hcomp := harc.comp c (hasDerivAt_F_c a b c ν)
  exact hcomp.congr_deriv (by ring)

private lemma one_sub_F_sq_pos {a b c ν : ℝ} (hF : |F a b c ν| < 1) :
    0 < 1 - F a b c ν ^ 2 := by
  have hlt := abs_lt.mp hF
  nlinarith

theorem arccos_F_grad_sq_eq {a b c ν : ℝ} (hF : |F a b c ν| < 1) :
    (-dFa a b c ν / sqrt (1 - F a b c ν ^ 2)) ^ 2 +
      (-dFb a b c ν / sqrt (1 - F a b c ν ^ 2)) ^ 2 +
      (-dFc a b c ν / sqrt (1 - F a b c ν ^ 2)) ^ 2 =
      (dFa a b c ν ^ 2 + dFb a b c ν ^ 2 + dFc a b c ν ^ 2) / (1 - F a b c ν ^ 2) := by
  have hpos := one_sub_F_sq_pos hF
  rw [div_pow, div_pow, div_pow, sq_sqrt hpos.le]
  ring

theorem arccos_F_grad_sq_le_one {a b c ν : ℝ} (hF : |F a b c ν| < 1) :
    (-dFa a b c ν / sqrt (1 - F a b c ν ^ 2)) ^ 2 +
      (-dFb a b c ν / sqrt (1 - F a b c ν ^ 2)) ^ 2 +
      (-dFc a b c ν / sqrt (1 - F a b c ν ^ 2)) ^ 2 ≤ 1 := by
  rw [arccos_F_grad_sq_eq hF]
  exact div_le_one_of_le₀ (F_grad_sq_le a b c ν) (one_sub_F_sq_pos hF).le

private lemma cos_add_pair {u v : ℝ} (hc : cos u = cos v) (hs : sin v = -sin u) :
    cos (u + v) = 1 ∧ sin (u + v) = 0 := by
  rw [Real.cos_add, Real.sin_add, hc, hs]
  have hsc := sin_sq_add_cos_sq v
  have hsu : sin u ^ 2 = sin v ^ 2 := by rw [hs]; ring
  rw [sq] at hsc hsu
  constructor <;> nlinarith only [hsc, hsu]

private lemma cos_sum_four_eq_one (q1 q2 q3 q4 : ℝ)
    (h0 : (cos q1 + cos q2 - cos q3 - cos q4) ^ 2 +
          (cos q1 - cos q2 + cos q3 - cos q4) ^ 2 +
          (cos q1 - cos q2 - cos q3 + cos q4) ^ 2 +
          (sin q1 + sin q2 + sin q3 + sin q4) ^ 2 = 0)
    (hpos : cos q1 ^ 2 < 1) :
    cos (q1 + q2 + q3 + q4) = 1 := by
  have hn1 : 0 ≤ (cos q1 + cos q2 - cos q3 - cos q4) ^ 2 := sq_nonneg _
  have hn2 : 0 ≤ (cos q1 - cos q2 + cos q3 - cos q4) ^ 2 := sq_nonneg _
  have hn3 : 0 ≤ (cos q1 - cos q2 - cos q3 + cos q4) ^ 2 := sq_nonneg _
  have hn4 : 0 ≤ (sin q1 + sin q2 + sin q3 + sin q4) ^ 2 := sq_nonneg _
  have hz1 : cos q1 + cos q2 - cos q3 - cos q4 = 0 :=
    sq_eq_zero_iff.mp (by linarith only [h0, hn1, hn2, hn3, hn4])
  have hz2 : cos q1 - cos q2 + cos q3 - cos q4 = 0 :=
    sq_eq_zero_iff.mp (by linarith only [h0, hn1, hn2, hn3, hn4])
  have hz3 : cos q1 - cos q2 - cos q3 + cos q4 = 0 :=
    sq_eq_zero_iff.mp (by linarith only [h0, hn1, hn2, hn3, hn4])
  have hysum : sin q1 + sin q2 + sin q3 + sin q4 = 0 :=
    sq_eq_zero_iff.mp (by linarith only [h0, hn1, hn2, hn3, hn4])
  have hc12 : cos q1 = cos q2 := by linarith only [hz1, hz2, hz3]
  have hc13 : cos q1 = cos q3 := by linarith only [hz1, hz2, hz3]
  have hc14 : cos q1 = cos q4 := by linarith only [hz1, hz2, hz3]
  have hsc1 := sin_sq_add_cos_sq q1
  have hsc2 := sin_sq_add_cos_sq q2
  have hsc3 := sin_sq_add_cos_sq q3
  have hsc4 := sin_sq_add_cos_sq q4
  have hy1_ne : sin q1 ≠ 0 := by
    intro hy0
    have : cos q1 ^ 2 = 1 := by nlinarith only [hsc1, hy0]
    linarith only [this, hpos]
  have h12 : sin q2 = sin q1 ∨ sin q2 = -sin q1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← hc12] at hsc2; linarith only [hsc1, hsc2])
  have h13 : sin q3 = sin q1 ∨ sin q3 = -sin q1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← hc13] at hsc3; linarith only [hsc1, hsc3])
  have h14 : sin q4 = sin q1 ∨ sin q4 = -sin q1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← hc14] at hsc4; linarith only [hsc1, hsc4])
  rcases h12 with h2p | h2n
  · rcases h13 with h3p | h3n
    · rcases h14 with h4p | h4n
      · exfalso; apply hy1_ne; linarith only [hysum, h2p, h3p, h4p]
      · have hp14 := cos_add_pair hc14 h4n
        have hp23 := cos_add_pair (hc12.symm.trans hc13) (by linarith only [hysum, h4n])
        rw [show q1 + q2 + q3 + q4 = (q1 + q4) + (q2 + q3) by ring,
          Real.cos_add, hp14.1, hp14.2, hp23.1, hp23.2]
        ring
    · have hp13 := cos_add_pair hc13 h3n
      have hp24 := cos_add_pair (hc12.symm.trans hc14) (by linarith only [hysum, h3n])
      rw [show q1 + q2 + q3 + q4 = (q1 + q3) + (q2 + q4) by ring,
        Real.cos_add, hp13.1, hp13.2, hp24.1, hp24.2]
      ring
  · have hp12 := cos_add_pair hc12 h2n
    have hp34 := cos_add_pair (hc13.symm.trans hc14) (by linarith only [hysum, h2n])
    rw [show q1 + q2 + q3 + q4 = (q1 + q2) + (q3 + q4) by ring,
      Real.cos_add, hp12.1, hp12.2, hp34.1, hp34.2]
    ring

/-- Attaining speed `1` at a smooth point `|F| < 1` forces `cos (4 * ν) = 1`. -/
theorem cos_four_nu_eq_one_of_grad_eq {a b c ν : ℝ} (hF : |F a b c ν| < 1)
    (heq : dFa a b c ν ^ 2 + dFb a b c ν ^ 2 + dFc a b c ν ^ 2 = 1 - F a b c ν ^ 2) :
    cos (4 * ν) = 1 := by
  have hpos := one_sub_F_sq_pos hF
  have hid := F_grad_identity a b c ν
  rw [heq, sub_self] at hid
  have h0 : (cos (p1 a b c ν) + cos (p2 a b c ν) - cos (p3 a b c ν) - cos (p4 a b c ν)) ^ 2 +
      (cos (p1 a b c ν) - cos (p2 a b c ν) + cos (p3 a b c ν) - cos (p4 a b c ν)) ^ 2 +
      (cos (p1 a b c ν) - cos (p2 a b c ν) - cos (p3 a b c ν) + cos (p4 a b c ν)) ^ 2 +
      (sin (p1 a b c ν) + sin (p2 a b c ν) + sin (p3 a b c ν) + sin (p4 a b c ν)) ^ 2 = 0 := by
    linarith only [hid]
  have hcq1 : cos (p1 a b c ν) = F a b c ν := by
    have hn1 : 0 ≤ (cos (p1 a b c ν) + cos (p2 a b c ν) - cos (p3 a b c ν) - cos (p4 a b c ν)) ^ 2 := sq_nonneg _
    have hn2 : 0 ≤ (cos (p1 a b c ν) - cos (p2 a b c ν) + cos (p3 a b c ν) - cos (p4 a b c ν)) ^ 2 := sq_nonneg _
    have hn3 : 0 ≤ (cos (p1 a b c ν) - cos (p2 a b c ν) - cos (p3 a b c ν) + cos (p4 a b c ν)) ^ 2 := sq_nonneg _
    have hn4 : 0 ≤ (sin (p1 a b c ν) + sin (p2 a b c ν) + sin (p3 a b c ν) + sin (p4 a b c ν)) ^ 2 := sq_nonneg _
    have hz1 : cos (p1 a b c ν) + cos (p2 a b c ν) - cos (p3 a b c ν) - cos (p4 a b c ν) = 0 :=
      sq_eq_zero_iff.mp (by linarith only [h0, hn1, hn2, hn3, hn4])
    have hz2 : cos (p1 a b c ν) - cos (p2 a b c ν) + cos (p3 a b c ν) - cos (p4 a b c ν) = 0 :=
      sq_eq_zero_iff.mp (by linarith only [h0, hn1, hn2, hn3, hn4])
    have hz3 : cos (p1 a b c ν) - cos (p2 a b c ν) - cos (p3 a b c ν) + cos (p4 a b c ν) = 0 :=
      sq_eq_zero_iff.mp (by linarith only [h0, hn1, hn2, hn3, hn4])
    unfold F
    linarith only [hz1, hz2, hz3]
  have hcos_sum := cos_sum_four_eq_one (p1 a b c ν) (p2 a b c ν) (p3 a b c ν) (p4 a b c ν) h0
    (by rw [hcq1]; linarith only [hpos])
  have hlin := sum_lin a b c ν
  rw [show p1 a b c ν + p2 a b c ν + p3 a b c ν + p4 a b c ν = -(4 * ν) by linarith only [hlin],
    Real.cos_neg] at hcos_sum
  exact hcos_sum

private lemma cos_lt_one_of_Ioo (x : ℝ) (hx0 : 0 < x) (hx2pi : x < 2 * π) : cos x < 1 := by
  by_cases hle : x ≤ π
  · simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle hx0
  · push Not at hle
    have h0 : 0 < 2 * π - x := by linarith
    have hpi : 2 * π - x ≤ π := by linarith
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi h0
    simpa [Real.cos_two_pi_sub, Real.cos_zero] using hlt

/-- Massive states below the zone edge (`0 < ν < π/2`) move strictly slower than light. -/
theorem arccos_F_grad_sq_lt_one_of_nu {a b c ν : ℝ} (hF : |F a b c ν| < 1)
    (hν0 : 0 < ν) (hνpi : ν < π / 2) :
    (-dFa a b c ν / sqrt (1 - F a b c ν ^ 2)) ^ 2 +
      (-dFb a b c ν / sqrt (1 - F a b c ν ^ 2)) ^ 2 +
      (-dFc a b c ν / sqrt (1 - F a b c ν ^ 2)) ^ 2 < 1 := by
  rw [arccos_F_grad_sq_eq hF, div_lt_one (one_sub_F_sq_pos hF)]
  refine lt_of_le_of_ne (F_grad_sq_le a b c ν) ?_
  intro heq
  have hcos1 := cos_four_nu_eq_one_of_grad_eq hF heq
  have hcos_lt := cos_lt_one_of_Ioo (4 * ν) (by linarith) (by linarith)
  linarith

/-- Massless modes (`ν = 0`) along any coordinate axis travel at exact light speed `1`. -/
theorem arccos_F_grad_sq_eq_one_massless_axis {a b c ν : ℝ} (hF : |F a b c ν| < 1)
    (hν : ν = 0) (haxis : (b = 0 ∧ c = 0) ∨ (a = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0)) :
    (-dFa a b c ν / sqrt (1 - F a b c ν ^ 2)) ^ 2 +
      (-dFb a b c ν / sqrt (1 - F a b c ν ^ 2)) ^ 2 +
      (-dFc a b c ν / sqrt (1 - F a b c ν ^ 2)) ^ 2 = 1 := by
  rw [arccos_F_grad_sq_eq hF]
  have hpos := one_sub_F_sq_pos hF
  have heq : dFa a b c ν ^ 2 + dFb a b c ν ^ 2 + dFc a b c ν ^ 2 = 1 - F a b c ν ^ 2 := by
    rcases haxis with ⟨hb, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hb⟩
    · subst hν hb hc
      unfold F dFa dFb dFc p1 p2 p3 p4
      simp only [add_zero, sub_zero, Real.sin_neg]
      have hsc := sin_sq_add_cos_sq a
      linarith [show (-(sin a + sin a - -sin a - -sin a) / 4) ^ 2 +
          (-(sin a - sin a + -sin a - -sin a) / 4) ^ 2 +
          (-(sin a - sin a - -sin a + -sin a) / 4) ^ 2 = sin a ^ 2 by ring,
        show 1 - ((cos a + cos a + cos (-a) + cos (-a)) / 4) ^ 2 = 1 - cos a ^ 2 by
          rw [Real.cos_neg]; ring]
    · subst hν ha hc
      unfold F dFa dFb dFc p1 p2 p3 p4
      simp only [add_zero, sub_zero, zero_sub, zero_add, neg_zero, Real.sin_neg]
      have hsc := sin_sq_add_cos_sq b
      linarith [show (-(sin b + sin (-b) - sin b - sin (-b)) / 4) ^ 2 +
          (-(sin b - sin (-b) + sin b - sin (-b)) / 4) ^ 2 +
          (-(sin b - sin (-b) - sin b + sin (-b)) / 4) ^ 2 = sin b ^ 2 by
          rw [Real.sin_neg]; ring,
        show 1 - ((cos b + cos (-b) + cos b + cos (-b)) / 4) ^ 2 = 1 - cos b ^ 2 by
          rw [Real.cos_neg]; ring]
    · subst hν ha hb
      unfold F dFa dFb dFc p1 p2 p3 p4
      simp only [add_zero, sub_zero, zero_sub, zero_add, neg_zero, Real.sin_neg]
      have hsc := sin_sq_add_cos_sq c
      linarith [show (-(sin c + sin (-c) - sin (-c) - sin c) / 4) ^ 2 +
          (-(sin c - sin (-c) + sin (-c) - sin c) / 4) ^ 2 +
          (-(sin c - sin (-c) - sin (-c) + sin c) / 4) ^ 2 = sin c ^ 2 by
          rw [Real.sin_neg]; ring,
        show 1 - ((cos c + cos (-c) + cos (-c) + cos c) / 4) ^ 2 = 1 - cos c ^ 2 by
          rw [Real.cos_neg]; ring]
  rw [heq, div_self hpos.ne']

/-- **Collecting theorem (`GroupSpeedBoundOnTheWalk`, CRY-094 / CRY-065):**
1. Unconditionally for all `(a, b, c, ν) : ℝ⁴`, the gradient of the walk law `F` satisfies
   `(∂_a F)² + (∂_b F)² + (∂_c F)² ≤ 1 - F²`.
2. At every non-caustic point `|F a b c ν| < 1`, the walk phase `ω = arccos (F a b c ν)` has
   partial derivatives `(ωa, ωb, ωc)` with group speed bounded by light speed:
   `ωa² + ωb² + ωc² ≤ 1` (`≤ 1/2` cube side per tick in `(k_x, k_y, k_z)` units).
3. For massive modes below the zone edge (`0 < ν < π / 2`), the group speed is strictly below `1`.
4. For massless modes (`ν = 0`) on any coordinate axis, the group speed equals `1`. -/
theorem group_speed_bound (a b c ν : ℝ) :
    (deriv (fun x => F x b c ν) a) ^ 2 +
      (deriv (fun x => F a x c ν) b) ^ 2 +
      (deriv (fun x => F a b x ν) c) ^ 2 ≤ 1 - F a b c ν ^ 2 ∧
    (|F a b c ν| < 1 →
      ∃ ωa ωb ωc : ℝ,
        HasDerivAt (fun x => Real.arccos (F x b c ν)) ωa a ∧
        HasDerivAt (fun x => Real.arccos (F a x c ν)) ωb b ∧
        HasDerivAt (fun x => Real.arccos (F a b x ν)) ωc c ∧
        ωa ^ 2 + ωb ^ 2 + ωc ^ 2 ≤ 1 ∧
        ((0 < ν ∧ ν < π / 2) → ωa ^ 2 + ωb ^ 2 + ωc ^ 2 < 1) ∧
        ((ν = 0 ∧ ((b = 0 ∧ c = 0) ∨ (a = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0))) →
          ωa ^ 2 + ωb ^ 2 + ωc ^ 2 = 1)) := by
  refine ⟨?_, fun hF => ?_⟩
  · rw [deriv_F_a, deriv_F_b, deriv_F_c]
    exact F_grad_sq_le a b c ν
  · refine ⟨-dFa a b c ν / sqrt (1 - F a b c ν ^ 2),
      -dFb a b c ν / sqrt (1 - F a b c ν ^ 2),
      -dFc a b c ν / sqrt (1 - F a b c ν ^ 2),
      hasDerivAt_arccos_F_a hF,
      hasDerivAt_arccos_F_b hF,
      hasDerivAt_arccos_F_c hF,
      arccos_F_grad_sq_le_one hF,
      fun ⟨hν0, hνpi⟩ => arccos_F_grad_sq_lt_one_of_nu hF hν0 hνpi,
      fun ⟨hν0, hax⟩ => arccos_F_grad_sq_eq_one_massless_axis hF hν0 hax⟩

#print axioms group_speed_bound

end Physics.SpaceTime.GroupSpeedBoundOnTheWalk
