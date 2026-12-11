import Mathlib
import Physics.PutIns
import Physics.SpaceTime.WalkOnLinksLaw
import Physics.SpaceTime.WalkLawRates

/-!
# Leading Lorentz violation on the four-link walk

**Records:** CRY-168, CRY-748
**Shows:**
- From the four-link dispersion law `cos ω = F a b c ν` (`WalkOnLinksLaw`) under the small-momentum condition `H(ε)` (`0 ≤ ε ≤ 1`, `0 ≤ ω ≤ 1`, `|pᵢ| ≤ ε`):
- `cos_sixth_bound` : globally on `ℝ`, `|cos x - (1 - x^2/2 + x^4/24)| ≤ |x|^6 / 720`, proved from monotonicity/derivatives since Mathlib's `Real.cos_bound` stops at fourth order.
- `delta4_eq_poly` : the exact algebraic identity `(ν^2 + a^2 + b^2 + c^2)^2 / 12 - (p₁^4 + p₂^4 + p₃^4 + p₄^4) / 48 = Δ₄(a, b, c, ν)`, where `Δ₄(a, b, c, ν) = 2 a b c ν - (a^2 b^2 + b^2 c^2 + c^2 a^2 + ν^2 (a^2 + b^2 + c^2)) / 3`.
- `lorentz_violation_rate` : isolating the quartic term with an explicit sixth-order remainder, `|ω^2 - (ν^2 + a^2 + b^2 + c^2) - Δ₄(a, b, c, ν)| ≤ (55 / 576) * ε^6`.
- `delta4_axis_vs_diag`, `delta4_handed_flip`, `walk_states_handed_split`, `walk_states_axis_vs_plane_split` : direction dependence and handedness (`2 a b c ν`), both algebraically for `(s, 0, 0)` vs `(±s/√3, s/√3, s/√3)` and for explicit walk states with equal `ν` and `|p|`, different `Δ₄`, and distinct walk.
**Does not show:**
- That the model's 8×8 walk has the dispersion `cos ω = F a b c ν` (shown separately in `Reached/DispersionFromRule`, `Reached/ChainOnTheBox`); continuum Lorentz invariance beyond quartic order; any physical identification of `(a, b, c) = k / 2` and `ν` beyond the walk's link-momentum parameters.
- `hε0 : 0 ≤ ε`, `hε1 : ε ≤ 1` (lattice scale parameter in `[0, 1]`),
- `hω0 : 0 ≤ ω`, `hω1 : ω ≤ 1` (principal-branch walk frequency in `[0, 1]`),
- `hcos : Real.cos ω = F a b c ν` (the walk's dispersion law),
**Rests on:** WalkDispersion3D
-/

namespace Physics.SpaceTime.LeadingLorentzViolationOnTheWalk

open Real Physics.PutIns
open Physics.SpaceTime.WalkOnLinksLaw
open Physics.SpaceTime.WalkLawRates

/-- Leading quartic Lorentz-violating correction on the four-link walk:
`Δ₄(a, b, c, ν) = 2 a b c ν - (a²b² + b²c² + c²a² + ν²(a² + b² + c²)) / 3`. -/
noncomputable def Delta4 (a b c ν : ℝ) : ℝ :=
  2 * a * b * c * ν -
    (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 + ν ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2)) / 3

/-! ### Sixth-order cosine remainder -/

private lemma cos_lt_one_sub_sq_add_quartic {x : ℝ} (hx : 0 < x) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hderiv : ∀ t : ℝ, deriv f t = Real.sin t - (t - t ^ 3 / 6) := by
    intro t
    simp (disch := fun_prop) [f]
    ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv t]
    exact sub_pos.mpr (Real.sin_gt_sub_cube ht)
  have h0 : f 0 < f x := hmono (by simp) hx.le hx
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, add_zero, Real.cos_zero] at h0
  linarith

private lemma sin_lt_sub_cube_add_five {x : ℝ} (hx : 0 < x) :
    Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hderiv : ∀ t : ℝ, deriv g t = (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by
    intro t
    simp (disch := fun_prop) [g]
    ring
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv t]
    exact sub_pos.mpr (cos_lt_one_sub_sq_add_quartic ht)
  have h0 : g 0 < g x := hmono (by simp) hx.le hx
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, add_zero, Real.sin_zero] at h0
  linarith

private lemma one_sub_sq_add_quartic_sub_six_lt_cos {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 < Real.cos x := by
  let h : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hderiv : ∀ t : ℝ, deriv h t = (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by
    intro t
    simp (disch := fun_prop) [h]
    ring
  have hmono : StrictMonoOn h (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv t]
    exact sub_pos.mpr (sin_lt_sub_cube_add_five ht)
  have h0 : h 0 < h x := hmono (by simp) hx.le hx
  simp only [h, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, add_zero] at h0
  linarith

/-- Sixth-order remainder bound for cosine, valid for all `x : ℝ`. -/
theorem cos_sixth_bound (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ |x| ^ 6 / 720 := by
  have h6 : |x| ^ 6 = x ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [h6]
  have hpos : ∀ y : ℝ, 0 < y → |Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24)| ≤ y ^ 6 / 720 := by
    intro y hy
    have hup := cos_lt_one_sub_sq_add_quartic hy
    have hlo := one_sub_sq_add_quartic_sub_six_lt_cos hy
    rw [abs_le]
    constructor <;> linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := hpos (-x) (neg_pos.mpr hx)
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    have h6' : (-x) ^ 6 = x ^ 6 := by ring
    simpa [Real.cos_neg, h2, h4, h6'] using h
  · simp [Real.cos_zero]
  · exact hpos x hx

/-! ### Exact quartic identity and O(ε⁶) dispersion expansion -/

/-- The quartic combination `Q² / 12 - (Σ pᵢ⁴) / 48` equals `Delta4 a b c ν` identically. -/
theorem delta4_eq_poly (a b c ν : ℝ) :
    (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 / 12 -
        (p1 a b c ν ^ 4 + p2 a b c ν ^ 4 + p3 a b c ν ^ 4 + p4 a b c ν ^ 4) / 48 =
      Delta4 a b c ν := by
  unfold p1 p2 p3 p4 Delta4
  ring

/-- Leading Lorentz-violating correction on the four-link walk with explicit `O(ε⁶)` remainder. -/
theorem lorentz_violation_rate (a b c ν ε ω : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε)
    (h3 : |p3 a b c ν| ≤ ε) (h4 : |p4 a b c ν| ≤ ε) :
    |ω ^ 2 - (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2)) - Delta4 a b c ν| ≤ (55 / 576 : ℝ) * ε ^ 6 := by
  set Q := ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2) with hQ_def
  set q1 := p1 a b c ν
  set q2 := p2 a b c ν
  set q3 := p3 a b c ν
  set q4 := p4 a b c ν
  let δ : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)
  have hcos_eq : ∀ x : ℝ, Real.cos x = 1 - x ^ 2 / 2 + x ^ 4 / 24 + δ x := fun x => by
    simp only [δ]; ring
  have hF_expand :
      F a b c ν =
        1 - Q / 2 + (q1 ^ 4 + q2 ^ 4 + q3 ^ 4 + q4 ^ 4) / 96 +
          (δ q1 + δ q2 + δ q3 + δ q4) / 4 := by
    have hsq := sum_sq a b c ν
    have hsq' : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 + q4 ^ 2 = 4 * Q := by
      simpa [q1, q2, q3, q4, Q] using (by linarith [hsq] : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 + q4 ^ 2 = 4 * (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2)))
    unfold F
    change (Real.cos q1 + Real.cos q2 + Real.cos q3 + Real.cos q4) / 4 = _
    rw [hcos_eq q1, hcos_eq q2, hcos_eq q3, hcos_eq q4]
    linarith [hsq']
  have hω_expand : Real.cos ω = 1 - ω ^ 2 / 2 + ω ^ 4 / 24 + δ ω := hcos_eq ω
  have h_err_eq :
      ω ^ 2 - Q - Delta4 a b c ν =
        (ω ^ 4 - Q ^ 2) / 12 + 2 * δ ω - (δ q1 + δ q2 + δ q3 + δ q4) / 2 := by
    have hd := delta4_eq_poly a b c ν
    change Q ^ 2 / 12 - (q1 ^ 4 + q2 ^ 4 + q3 ^ 4 + q4 ^ 4) / 48 = Delta4 a b c ν at hd
    linarith [hcos, hF_expand, hω_expand, hd]
  have h_rate := rate a b c ν ε ω hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
  have h_ω2 := omega_sq_le a b c ν ε ω hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
  obtain ⟨-, -, h_Qle⟩ := size_control a b c ν ε hε0 h1 h2 h3 h4
  change |ω ^ 2 - Q| ≤ 2 / 5 * ε ^ 4 at h_rate
  change Q ≤ ε ^ 2 at h_Qle
  have hQ0 : 0 ≤ Q := by unfold Q; positivity
  have hω2_0 : 0 ≤ ω ^ 2 := sq_nonneg ω
  have h_diff_sq : |ω ^ 4 - Q ^ 2| / 12 ≤ (1 / 12 : ℝ) * ε ^ 6 := by
    have hfac : ω ^ 4 - Q ^ 2 = (ω ^ 2 - Q) * (ω ^ 2 + Q) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg hω2_0 hQ0)]
    have hsum_le : ω ^ 2 + Q ≤ 5 / 2 * ε ^ 2 := by linarith
    have hprod : |ω ^ 2 - Q| * (ω ^ 2 + Q) ≤ (2 / 5 * ε ^ 4) * (5 / 2 * ε ^ 2) :=
      mul_le_mul h_rate hsum_le (add_nonneg hω2_0 hQ0) (by positivity)
    linarith
  have h_δ_pow6 : ∀ x : ℝ, |x| ≤ ε → |δ x| ≤ ε ^ 6 / 720 := by
    intro x hx
    have hb := cos_sixth_bound x
    have hp : |x| ^ 6 ≤ ε ^ 6 := pow_le_pow_left₀ (abs_nonneg x) hx 6
    change |δ x| ≤ |x| ^ 6 / 720 at hb
    linarith
  have h_δω : 2 * |δ ω| ≤ (3 / 320 : ℝ) * ε ^ 6 := by
    have hb := cos_sixth_bound ω
    have h6 : |ω| ^ 6 = (ω ^ 2) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs]
    have hp : (ω ^ 2) ^ 3 ≤ (3 / 2 * ε ^ 2) ^ 3 :=
      pow_le_pow_left₀ hω2_0 h_ω2 3
    change |δ ω| ≤ |ω| ^ 6 / 720 at hb
    rw [h6] at hb
    linarith
  have h_δq : |δ q1 + δ q2 + δ q3 + δ q4| / 2 ≤ (1 / 360 : ℝ) * ε ^ 6 := by
    have b1 := h_δ_pow6 q1 h1
    have b2 := h_δ_pow6 q2 h2
    have b3 := h_δ_pow6 q3 h3
    have b4 := h_δ_pow6 q4 h4
    have htri : |δ q1 + δ q2 + δ q3 + δ q4| ≤ |δ q1| + |δ q2| + |δ q3| + |δ q4| := by
      calc |δ q1 + δ q2 + δ q3 + δ q4|
          ≤ |δ q1 + δ q2 + δ q3| + |δ q4| := abs_add_le _ _
        _ ≤ |δ q1 + δ q2| + |δ q3| + |δ q4| := by gcongr; exact abs_add_le _ _
        _ ≤ |δ q1| + |δ q2| + |δ q3| + |δ q4| := by gcongr; exact abs_add_le _ _
    linarith
  rw [h_err_eq]
  have htri :
      |(ω ^ 4 - Q ^ 2) / 12 + 2 * δ ω - (δ q1 + δ q2 + δ q3 + δ q4) / 2| ≤
        |ω ^ 4 - Q ^ 2| / 12 + 2 * |δ ω| + |δ q1 + δ q2 + δ q3 + δ q4| / 2 := by
    calc |(ω ^ 4 - Q ^ 2) / 12 + 2 * δ ω - (δ q1 + δ q2 + δ q3 + δ q4) / 2|
        ≤ |(ω ^ 4 - Q ^ 2) / 12 + 2 * δ ω| + |(δ q1 + δ q2 + δ q3 + δ q4) / 2| := abs_sub _ _
      _ ≤ |(ω ^ 4 - Q ^ 2) / 12| + |2 * δ ω| + |(δ q1 + δ q2 + δ q3 + δ q4) / 2| := by
          gcongr; exact abs_add_le _ _
      _ = |ω ^ 4 - Q ^ 2| / 12 + 2 * |δ ω| + |δ q1 + δ q2 + δ q3 + δ q4| / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-! ### Direction dependence and the handed term -/

/-- Exact comparison between an axis direction `(s, 0, 0)` and the diagonal directions
`(±s/√3, s/√3, s/√3)` at equal `|p| = |s|` and `ν`. -/
theorem delta4_axis_vs_diag (s ν : ℝ) :
    s ^ 2 + 0 ^ 2 + 0 ^ 2 = (s / √3) ^ 2 + (s / √3) ^ 2 + (s / √3) ^ 2 ∧
    s ^ 2 + 0 ^ 2 + 0 ^ 2 = (-s / √3) ^ 2 + (s / √3) ^ 2 + (s / √3) ^ 2 ∧
    Delta4 s 0 0 ν = -(ν ^ 2 * s ^ 2) / 3 ∧
    Delta4 (s / √3) (s / √3) (s / √3) ν =
      2 * s ^ 3 * ν / (3 * √3) - s ^ 4 / 9 - ν ^ 2 * s ^ 2 / 3 ∧
    Delta4 (-s / √3) (s / √3) (s / √3) ν =
      -(2 * s ^ 3 * ν / (3 * √3)) - s ^ 4 / 9 - ν ^ 2 * s ^ 2 / 3 := by
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hne]; rw [hsq]; ring
  · field_simp [hne]; rw [hsq]; ring
  · unfold Delta4; ring
  · unfold Delta4
    have h4 : (s / √3) ^ 2 = s ^ 2 / 3 := by rw [div_pow, hsq]
    have h3 : (s / √3) * (s / √3) * (s / √3) = s ^ 3 / (3 * √3) := by
      calc (s / √3) * (s / √3) * (s / √3)
          = s ^ 3 / (√3 ^ 2 * √3) := by ring
        _ = s ^ 3 / (3 * √3) := by rw [hsq]
    calc 2 * (s / √3) * (s / √3) * (s / √3) * ν -
          ((s / √3) ^ 2 * (s / √3) ^ 2 + (s / √3) ^ 2 * (s / √3) ^ 2 +
            (s / √3) ^ 2 * (s / √3) ^ 2 +
            ν ^ 2 * ((s / √3) ^ 2 + (s / √3) ^ 2 + (s / √3) ^ 2)) / 3
        = 2 * ((s / √3) * (s / √3) * (s / √3)) * ν -
            (3 * (s ^ 2 / 3) ^ 2 + ν ^ 2 * (3 * (s ^ 2 / 3))) / 3 := by rw [h4]; ring
      _ = 2 * s ^ 3 * ν / (3 * √3) - s ^ 4 / 9 - ν ^ 2 * s ^ 2 / 3 := by rw [h3]; ring
  · unfold Delta4
    have h4p : (s / √3) ^ 2 = s ^ 2 / 3 := by rw [div_pow, hsq]
    have h4n : (-s / √3) ^ 2 = s ^ 2 / 3 := by rw [div_pow, neg_sq, hsq]
    have h3n : (-s / √3) * (s / √3) * (s / √3) = -(s ^ 3 / (3 * √3)) := by
      calc (-s / √3) * (s / √3) * (s / √3)
          = -(s ^ 3 / (√3 ^ 2 * √3)) := by ring
        _ = -(s ^ 3 / (3 * √3)) := by rw [hsq]
    calc 2 * (-s / √3) * (s / √3) * (s / √3) * ν -
          ((-s / √3) ^ 2 * (s / √3) ^ 2 + (s / √3) ^ 2 * (s / √3) ^ 2 +
            (s / √3) ^ 2 * (-s / √3) ^ 2 +
            ν ^ 2 * ((-s / √3) ^ 2 + (s / √3) ^ 2 + (s / √3) ^ 2)) / 3
        = 2 * ((-s / √3) * (s / √3) * (s / √3)) * ν -
            (3 * (s ^ 2 / 3) ^ 2 + ν ^ 2 * (3 * (s ^ 2 / 3))) / 3 := by
            rw [h4p, h4n]; ring
      _ = -(2 * s ^ 3 * ν / (3 * √3)) - s ^ 4 / 9 - ν ^ 2 * s ^ 2 / 3 := by rw [h3n]; ring

/-- Flipping one spatial component preserves `|p|²` and isolates the handed term `2 a b c ν`. -/
theorem delta4_handed_flip (a b c ν : ℝ) :
    (-a) ^ 2 + b ^ 2 + c ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧
    Delta4 a b c ν - Delta4 (-a) b c ν = 4 * a * b * c * ν := by
  unfold Delta4
  constructor <;> ring

private lemma F_abs_le_one (a b c ν : ℝ) : |F a b c ν| ≤ 1 := by
  unfold F
  have h1 := Real.abs_cos_le_one (p1 a b c ν)
  have h2 := Real.abs_cos_le_one (p2 a b c ν)
  have h3 := Real.abs_cos_le_one (p3 a b c ν)
  have h4 := Real.abs_cos_le_one (p4 a b c ν)
  rw [abs_le] at *
  constructor <;> linarith

private lemma arccos_F_le_one {a b c ν : ℝ} (hQ : ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2) ≤ 1 / 10) :
    Real.arccos (F a b c ν) ≤ 1 := by
  have hF_le : 1 - F a b c ν ≤ (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2)) / 2 := by
    have h1 := one_sub_F_le a b c ν
    have h2 := sum_sq a b c ν
    linarith
  have hF_ge : 19 / 20 ≤ F a b c ν := by linarith
  have hcos1 : Real.cos 1 < 13 / 24 := by
    have := cos_lt_one_sub_sq_add_quartic zero_lt_one
    linarith
  have hcos_lt : Real.cos 1 < Real.cos (Real.arccos (F a b c ν)) := by
    rw [Real.cos_arccos (abs_le.mp (F_abs_le_one a b c ν)).1
      (abs_le.mp (F_abs_le_one a b c ν)).2]
    linarith
  by_contra hlt
  push Not at hlt
  have hle : Real.cos (Real.arccos (F a b c ν)) ≤ Real.cos 1 :=
    Real.cos_le_cos_of_nonneg_of_le_pi zero_le_one (Real.arccos_le_pi _) hlt.le
  linarith

/-- Explicit walk states `(1/100, 1/100, 1/100)` and `(-1/100, 1/100, 1/100)` at `ν = 1/100`
have identical `ν` and `|p|`, satisfy `H(4/100)`, and have different `Δ₄` and different walk
frequencies `ω₁ ≠ ω₂` due to the handed term `2 a b c ν`. -/
theorem walk_states_handed_split :
    ∃ ω₁ ω₂ : ℝ,
      0 ≤ ω₁ ∧ ω₁ ≤ 1 ∧ Real.cos ω₁ = F (1 / 100) (1 / 100) (1 / 100) (1 / 100) ∧
      0 ≤ ω₂ ∧ ω₂ ≤ 1 ∧ Real.cos ω₂ = F (-1 / 100) (1 / 100) (1 / 100) (1 / 100) ∧
      (1 / 100 : ℝ) ^ 2 + (1 / 100) ^ 2 + (1 / 100) ^ 2 =
        (-1 / 100 : ℝ) ^ 2 + (1 / 100) ^ 2 + (1 / 100) ^ 2 ∧
      Delta4 (1 / 100) (1 / 100) (1 / 100) (1 / 100) ≠
        Delta4 (-1 / 100) (1 / 100) (1 / 100) (1 / 100) ∧
      ω₁ ≠ ω₂ := by
  let ω₁ := Real.arccos (F (1 / 100) (1 / 100) (1 / 100) (1 / 100))
  let ω₂ := Real.arccos (F (-1 / 100) (1 / 100) (1 / 100) (1 / 100))
  have hF1 := abs_le.mp (F_abs_le_one (1 / 100) (1 / 100) (1 / 100) (1 / 100))
  have hF2 := abs_le.mp (F_abs_le_one (-1 / 100) (1 / 100) (1 / 100) (1 / 100))
  have hcos1 : Real.cos ω₁ = F (1 / 100) (1 / 100) (1 / 100) (1 / 100) :=
    Real.cos_arccos hF1.1 hF1.2
  have hcos2 : Real.cos ω₂ = F (-1 / 100) (1 / 100) (1 / 100) (1 / 100) :=
    Real.cos_arccos hF2.1 hF2.2
  have hω₁0 : 0 ≤ ω₁ := Real.arccos_nonneg _
  have hω₂0 : 0 ≤ ω₂ := Real.arccos_nonneg _
  have hω₁1 : ω₁ ≤ 1 := arccos_F_le_one (by norm_num)
  have hω₂1 : ω₂ ≤ 1 := arccos_F_le_one (by norm_num)
  have hr1 := lorentz_violation_rate (1 / 100) (1 / 100) (1 / 100) (1 / 100) (4 / 100) ω₁
    (by norm_num) (by norm_num) hω₁0 hω₁1 hcos1
    (by norm_num [p1]) (by norm_num [p2]) (by norm_num [p3]) (by norm_num [p4])
  have hr2 := lorentz_violation_rate (-1 / 100) (1 / 100) (1 / 100) (1 / 100) (4 / 100) ω₂
    (by norm_num) (by norm_num) hω₂0 hω₂1 hcos2
    (by norm_num [p1]) (by norm_num [p2]) (by norm_num [p3]) (by norm_num [p4])
  have hΔ1 : Delta4 (1 / 100) (1 / 100) (1 / 100) (1 / 100) = 0 := by unfold Delta4; norm_num
  have hΔ2 : Delta4 (-1 / 100) (1 / 100) (1 / 100) (1 / 100) = -4 / 100000000 := by
    unfold Delta4; norm_num
  have hneq : ω₁ ≠ ω₂ := by
    intro h
    rw [h] at hr1
    rw [abs_le] at hr1 hr2
    norm_num [hΔ1, hΔ2] at hr1 hr2
    linarith
  refine ⟨ω₁, ω₂, hω₁0, hω₁1, hcos1, hω₂0, hω₂1, hcos2, by norm_num, ?_, hneq⟩
  rw [hΔ1, hΔ2]; norm_num

/-- Explicit walk states `(5/100, 0, 0)` and `(3/100, 4/100, 0)` at `ν = 1/100` also have equal
`ν` and `|p|`, zero handed term `2 a b c ν = 0`, different `Δ₄`, and different `ω₁ ≠ ω₂`. -/
theorem walk_states_axis_vs_plane_split :
    ∃ ω₁ ω₂ : ℝ,
      0 ≤ ω₁ ∧ ω₁ ≤ 1 ∧ Real.cos ω₁ = F (5 / 100) 0 0 (1 / 100) ∧
      0 ≤ ω₂ ∧ ω₂ ≤ 1 ∧ Real.cos ω₂ = F (3 / 100) (4 / 100) 0 (1 / 100) ∧
      (5 / 100 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (3 / 100 : ℝ) ^ 2 + (4 / 100) ^ 2 + 0 ^ 2 ∧
      Delta4 (5 / 100) 0 0 (1 / 100) ≠ Delta4 (3 / 100) (4 / 100) 0 (1 / 100) ∧
      ω₁ ≠ ω₂ := by
  let ω₁ := Real.arccos (F (5 / 100) 0 0 (1 / 100))
  let ω₂ := Real.arccos (F (3 / 100) (4 / 100) 0 (1 / 100))
  have hF1 := abs_le.mp (F_abs_le_one (5 / 100) 0 0 (1 / 100))
  have hF2 := abs_le.mp (F_abs_le_one (3 / 100) (4 / 100) 0 (1 / 100))
  have hcos1 : Real.cos ω₁ = F (5 / 100) 0 0 (1 / 100) := Real.cos_arccos hF1.1 hF1.2
  have hcos2 : Real.cos ω₂ = F (3 / 100) (4 / 100) 0 (1 / 100) := Real.cos_arccos hF2.1 hF2.2
  have hω₁0 : 0 ≤ ω₁ := Real.arccos_nonneg _
  have hω₂0 : 0 ≤ ω₂ := Real.arccos_nonneg _
  have hω₁1 : ω₁ ≤ 1 := arccos_F_le_one (by norm_num)
  have hω₂1 : ω₂ ≤ 1 := arccos_F_le_one (by norm_num)
  have hr1 := lorentz_violation_rate (5 / 100) 0 0 (1 / 100) (8 / 100) ω₁
    (by norm_num) (by norm_num) hω₁0 hω₁1 hcos1
    (by norm_num [p1]) (by norm_num [p2]) (by norm_num [p3]) (by norm_num [p4])
  have hr2 := lorentz_violation_rate (3 / 100) (4 / 100) 0 (1 / 100) (8 / 100) ω₂
    (by norm_num) (by norm_num) hω₂0 hω₂1 hcos2
    (by norm_num [p1]) (by norm_num [p2]) (by norm_num [p3]) (by norm_num [p4])
  have hΔ1 : Delta4 (5 / 100) 0 0 (1 / 100) = -25 / 300000000 := by unfold Delta4; norm_num
  have hΔ2 : Delta4 (3 / 100) (4 / 100) 0 (1 / 100) = -169 / 300000000 := by
    unfold Delta4; norm_num
  have hneq : ω₁ ≠ ω₂ := by
    intro h
    rw [h] at hr1
    rw [abs_le] at hr1 hr2
    norm_num [hΔ1, hΔ2] at hr1 hr2
    linarith
  refine ⟨ω₁, ω₂, hω₁0, hω₁1, hcos1, hω₂0, hω₂1, hcos2, by norm_num, ?_, hneq⟩
  rw [hΔ1, hΔ2]; norm_num

/-! ### Collecting theorem -/

/-- **Leading Lorentz violation on the four-link walk (CRY-168).**
Under `H(ε)`, the walk dispersion `cos ω = F a b c ν` expands to
`ω² = ν² + |p|² + Δ₄(a, b, c, ν) + O(ε⁶)` with explicit remainder `(55 / 576) ε⁶`, where
`Δ₄ = 2 a b c ν - (a²b² + b²c² + c²a² + ν²(a² + b² + c²)) / 3`; moreover, `Δ₄` and the
actual walk frequencies depend on the spatial direction at fixed `ν` and `|p|`. -/
theorem leading_lorentz_violation (a b c ν ε ω : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε)
    (h3 : |p3 a b c ν| ≤ ε) (h4 : |p4 a b c ν| ≤ ε) :
    |ω ^ 2 - (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2)) -
        (2 * a * b * c * ν -
          (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 +
            ν ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2)) / 3)| ≤ (55 / 576 : ℝ) * ε ^ 6 ∧
    (∃ ω₁ ω₂ : ℝ,
      0 ≤ ω₁ ∧ ω₁ ≤ 1 ∧ Real.cos ω₁ = F (1 / 100) (1 / 100) (1 / 100) (1 / 100) ∧
      0 ≤ ω₂ ∧ ω₂ ≤ 1 ∧ Real.cos ω₂ = F (-1 / 100) (1 / 100) (1 / 100) (1 / 100) ∧
      (1 / 100 : ℝ) ^ 2 + (1 / 100) ^ 2 + (1 / 100) ^ 2 =
        (-1 / 100 : ℝ) ^ 2 + (1 / 100) ^ 2 + (1 / 100) ^ 2 ∧
      Delta4 (1 / 100) (1 / 100) (1 / 100) (1 / 100) ≠
        Delta4 (-1 / 100) (1 / 100) (1 / 100) (1 / 100) ∧
      ω₁ ≠ ω₂) ∧
    (∀ s ν' : ℝ, 0 < s → 0 ≤ ν' →
      s ^ 2 + 0 ^ 2 + 0 ^ 2 =
        (-s / Real.sqrt 3) ^ 2 + (s / Real.sqrt 3) ^ 2 + (s / Real.sqrt 3) ^ 2 ∧
      Delta4 (-s / Real.sqrt 3) (s / Real.sqrt 3) (s / Real.sqrt 3) ν' ≠ Delta4 s 0 0 ν') := by
  refine ⟨?_, walk_states_handed_split, fun s ν' hs hν' => ?_⟩
  · simpa [Delta4] using lorentz_violation_rate a b c ν ε ω hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
  · obtain ⟨-, hnorm, hax, -, hdiag⟩ := delta4_axis_vs_diag s ν'
    refine ⟨hnorm, ?_⟩
    rw [hax, hdiag]
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hterm1 : 0 ≤ 2 * s ^ 3 * ν' / (3 * Real.sqrt 3) := by positivity
    have hterm2 : 0 < s ^ 4 / 9 := by positivity
    linarith

end Physics.SpaceTime.LeadingLorentzViolationOnTheWalk

#print axioms Physics.SpaceTime.LeadingLorentzViolationOnTheWalk.leading_lorentz_violation
