import Mathlib
import Physics.PutIns
import Physics.SpaceTime.WalkOnLinksLaw
import Physics.Matter.SphericalPythagoras

/-!
# The walk on the four links: rates for Einstein's relation

**Records:** CRY-149, CRY-574, CRY-592
**Shows:**
- Let `Q = ν² + a² + b² + c²` (half-angle variables; `a = kx/2` etc., so `Q = ν² + |k|²/4`). Hypotheses `H(ε)`: `0 ≤ ε ≤ 1`, all four link momenta `|pᵢ| ≤ ε`; `0 ≤ ω ≤ 1`, `cos ω = F a b c ν`.
- `size_control` : `Σ pᵢ² ≤ 4ε²`, `Σ pᵢ⁴ ≤ 4ε⁴`, `Q ≤ ε²`.
- `omega_sq_le` : under `H(ε)`, `ω² ≤ (3/2) ε²`.
- `rate` : under `H(ε)`, `|ω² - Q| ≤ (2/5) ε⁴`.
- `relative_rate` : if also `0 < ε` and `δ ε² ≤ Q` (`0 < δ`): `|ω²/Q - 1| ≤ (2/(5δ)) ε²`.
**Does not show:**
- That the model's walk has this dispersion (computed, run 1628, not derived here); the handed term's size off the coordinate planes (run 1632 gives `ν kx ky kz/4` at fourth order: it lies inside the bound `rate`, not isolated); anything about wave packets; the on-axis quartic term.
**Rests on:** WalkDispersion3D
-/

namespace Physics.SpaceTime.WalkLawRates

open Real Physics.PutIns Physics.SpaceTime.WalkOnLinksLaw

/-- Size control. -/
theorem size_control (a b c ν ε : ℝ) (hε0 : 0 ≤ ε)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε) (h3 : |p3 a b c ν| ≤ ε)
    (h4 : |p4 a b c ν| ≤ ε) :
    p1 a b c ν ^ 2 + p2 a b c ν ^ 2 + p3 a b c ν ^ 2 + p4 a b c ν ^ 2 ≤ 4 * ε ^ 2 ∧
    p1 a b c ν ^ 4 + p2 a b c ν ^ 4 + p3 a b c ν ^ 4 + p4 a b c ν ^ 4 ≤ 4 * ε ^ 4 ∧
    ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2) ≤ ε ^ 2 := by
  have s2 : ∀ x : ℝ, |x| ≤ ε → x ^ 2 ≤ ε ^ 2 := fun x hx => by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have s4 : ∀ x : ℝ, |x| ≤ ε → x ^ 4 ≤ ε ^ 4 := fun x hx => by
    have := s2 x hx
    have e : x ^ 4 = (x ^ 2) ^ 2 := by ring
    have e' : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
    rw [e, e']; exact pow_le_pow_left₀ (sq_nonneg x) this 2
  have hq := sum_sq a b c ν
  have := s2 _ h1; have := s2 _ h2; have := s2 _ h3; have := s2 _ h4
  have := s4 _ h1; have := s4 _ h2; have := s4 _ h3; have := s4 _ h4
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith

theorem omega_sq_le (a b c ν ε ω : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε) (h3 : |p3 a b c ν| ≤ ε)
    (h4 : |p4 a b c ν| ≤ ε) : ω ^ 2 ≤ 3 / 2 * ε ^ 2 := by
  obtain ⟨s2, -, -⟩ := size_control a b c ν ε hε0 h1 h2 h3 h4
  have hu := one_sub_F_le a b c ν
  have hω := cos_ge (x := ω) (by rw [abs_of_nonneg hω0]; exact hω1)
  rw [hcos] at hω
  have : ω ^ 4 ≤ ω ^ 2 := by
    have : ω ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ω]
  nlinarith

/-- The rate: `|ω² - Q| ≤ (2/5) ε⁴`. -/
theorem rate (a b c ν ε ω : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε) (h3 : |p3 a b c ν| ≤ ε)
    (h4 : |p4 a b c ν| ≤ ε) :
    |ω ^ 2 - (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2))| ≤ 2 / 5 * ε ^ 4 := by
  have hw := walk_law a b c ν ω hω0 hω1 hcos
    (le_trans h1 hε1) (le_trans h2 hε1) (le_trans h3 hε1) (le_trans h4 hε1)
  obtain ⟨-, s4, -⟩ := size_control a b c ν ε hε0 h1 h2 h3 h4
  have o := omega_sq_le a b c ν ε ω hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
  have e : ω ^ 4 = (ω ^ 2) ^ 2 := by ring
  have e' : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
  have : ω ^ 4 ≤ 9 / 4 * ε ^ 4 := by
    rw [e, e']; nlinarith [sq_nonneg ω, sq_nonneg ε]
  refine le_trans hw ?_
  clear e e' o
  have : 0 ≤ ε ^ 4 := by positivity
  linarith [this, s4]

theorem relative_rate (a b c ν ε ω δ : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω)
    (hω1 : ω ≤ 1) (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε) (h3 : |p3 a b c ν| ≤ ε)
    (h4 : |p4 a b c ν| ≤ ε) (hδ : 0 < δ) (hQ : δ * ε ^ 2 ≤ ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2)) :
    |ω ^ 2 / (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2)) - 1| ≤ 2 / (5 * δ) * ε ^ 2 := by
  have r := rate a b c ν ε ω hε0.le hε1 hω0 hω1 hcos h1 h2 h3 h4
  have hQp : 0 < ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2) := lt_of_lt_of_le (by positivity) hQ
  have : ω ^ 2 / (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2)) - 1
      = (ω ^ 2 - (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2))) / (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2)) := by
    field_simp
  rw [this, abs_div, abs_of_pos hQp, div_le_iff₀ hQp]
  have : 2 / (5 * δ) * ε ^ 2 * (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2)) ≥
      2 / (5 * δ) * ε ^ 2 * (δ * ε ^ 2) := by gcongr
  have e : 2 / (5 * δ) * ε ^ 2 * (δ * ε ^ 2) = 2 / 5 * ε ^ 4 := by
    field_simp
  linarith

lemma p1_scale (a b c ν ε : ℝ) : p1 (ε * a) (ε * b) (ε * c) (ε * ν) = ε * p1 a b c ν := by
  unfold p1; ring
lemma p2_scale (a b c ν ε : ℝ) : p2 (ε * a) (ε * b) (ε * c) (ε * ν) = ε * p2 a b c ν := by
  unfold p2; ring
lemma p3_scale (a b c ν ε : ℝ) : p3 (ε * a) (ε * b) (ε * c) (ε * ν) = ε * p3 a b c ν := by
  unfold p3; ring
lemma p4_scale (a b c ν ε : ℝ) : p4 (ε * a) (ε * b) (ε * c) (ε * ν) = ε * p4 a b c ν := by
  unfold p4; ring

theorem scaling_rate (a b c ν M : ℝ) (hM : 0 < M) (hS : |a| + |b| + |c| + |ν| ≤ M)
    (ω : ℝ → ℝ) (hω0 : ∀ ε, 0 < ε → ε ≤ 1 / M → 0 ≤ ω ε)
    (hω1 : ∀ ε, 0 < ε → ε ≤ 1 / M → ω ε ≤ 1)
    (hcos : ∀ ε, 0 < ε → ε ≤ 1 / M → cos (ω ε) = F (ε * a) (ε * b) (ε * c) (ε * ν))
    (ε : ℝ) (hε : 0 < ε) (hεM : ε ≤ 1 / M) :
    |ω ε ^ 2 / ε ^ 2 - (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2))| ≤ 2 / 5 * M ^ 4 * ε ^ 2 := by
  have hεM' : ε * M ≤ 1 := by
    rw [le_div_iff₀ hM] at hεM; exact hεM
  have pb : ∀ q : ℝ, (|q| ≤ |a| + |b| + |c| + |ν|) → |ε * q| ≤ ε * M := fun q hq => by
    rw [abs_mul, abs_of_pos hε]; exact mul_le_mul_of_nonneg_left (le_trans hq hS) hε.le
  have ha := abs_nonneg a; have hb := abs_nonneg b; have hc := abs_nonneg c
  have hn := abs_nonneg ν
  have t1 : |p1 a b c ν| ≤ |a| + |b| + |c| + |ν| := by
    unfold p1
    rw [abs_le]; constructor <;>
      cases abs_cases a <;> cases abs_cases b <;> cases abs_cases c <;> cases abs_cases ν <;>
      linarith
  have t2 : |p2 a b c ν| ≤ |a| + |b| + |c| + |ν| := by
    unfold p2
    rw [abs_le]; constructor <;>
      cases abs_cases a <;> cases abs_cases b <;> cases abs_cases c <;> cases abs_cases ν <;>
      linarith
  have t3 : |p3 a b c ν| ≤ |a| + |b| + |c| + |ν| := by
    unfold p3
    rw [abs_le]; constructor <;>
      cases abs_cases a <;> cases abs_cases b <;> cases abs_cases c <;> cases abs_cases ν <;>
      linarith
  have t4 : |p4 a b c ν| ≤ |a| + |b| + |c| + |ν| := by
    unfold p4
    rw [abs_le]; constructor <;>
      cases abs_cases a <;> cases abs_cases b <;> cases abs_cases c <;> cases abs_cases ν <;>
      linarith
  have r := rate (ε * a) (ε * b) (ε * c) (ε * ν) (ε * M) (ω ε) (by positivity) hεM'
    (hω0 ε hε hεM) (hω1 ε hε hεM) (hcos ε hε hεM)
    (by rw [p1_scale]; exact pb _ t1) (by rw [p2_scale]; exact pb _ t2)
    (by rw [p3_scale]; exact pb _ t3) (by rw [p4_scale]; exact pb _ t4)
  have e : ω ε ^ 2 / ε ^ 2 - (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2))
      = (ω ε ^ 2 - ((ε * ν) ^ 2 + ((ε * a) ^ 2 + (ε * b) ^ 2 + (ε * c) ^ 2))) / ε ^ 2 := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : 0 < ε ^ 2), div_le_iff₀ (by positivity)]
  calc _ ≤ 2 / 5 * (ε * M) ^ 4 := r
    _ = _ := by ring

theorem scaling_tendsto (a b c ν M : ℝ) (hM : 0 < M) (hS : |a| + |b| + |c| + |ν| ≤ M)
    (ω : ℝ → ℝ) (hω0 : ∀ ε, 0 < ε → ε ≤ 1 / M → 0 ≤ ω ε)
    (hω1 : ∀ ε, 0 < ε → ε ≤ 1 / M → ω ε ≤ 1)
    (hcos : ∀ ε, 0 < ε → ε ≤ 1 / M → cos (ω ε) = F (ε * a) (ε * b) (ε * c) (ε * ν)) :
    Filter.Tendsto (fun ε => ω ε ^ 2 / ε ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε ∧ ε ≤ 1 / M := by
    have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
    have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ≤ 1 / M :=
      nhdsWithin_le_nhds (Filter.mem_of_superset (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / M))
        (fun x (hx : x < 1 / M) => (le_of_lt hx : x ≤ 1 / M)))
    exact h1.and h2
  have hc : Filter.Tendsto (fun ε : ℝ => 2 / 5 * M ^ 4 * ε ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have : Filter.Tendsto (fun ε : ℝ => 2 / 5 * M ^ 4 * ε ^ 2) (nhds 0) (nhds (2 / 5 * M ^ 4 * 0 ^ 2)) :=
      (continuous_const.mul (continuous_pow 2)).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
  filter_upwards [hev] with ε hε
  rw [Real.norm_eq_abs]
  exact scaling_rate a b c ν M hM hS ω hω0 hω1 hcos ε hε.1 hε.2

/-- Nonrelativistic rate in a coordinate plane (`c = 0`): `ω ≥ ν`, and
`ω - ν = (a²+b²)/(2ν)` up to an explicit remainder. -/
theorem kinetic_rate (a b ν ε ω : ℝ) (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hcos : WalkDispersion3D (F a b 0 ν) ω)
    (h1 : |p1 a b 0 ν| ≤ ε) (h2 : |p2 a b 0 ν| ≤ ε) (h3 : |p3 a b 0 ν| ≤ ε)
    (h4 : |p4 a b 0 ν| ≤ ε) :
    ν ≤ ω ∧
    |ω - ν - (a ^ 2 + b ^ 2) / (2 * ν)|
      ≤ (a ^ 2 + b ^ 2) ^ 2 / (8 * ν ^ 3) + 1 / 5 * ε ^ 4 / ν + 1 / 20 * ε ^ 6 / ν ^ 3 := by
  have hge : ν ≤ ω := by
    by_contra hlt
    push Not at hlt
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hω0 (by linarith [Real.pi_gt_three]) hlt
    rw [hcos, plane_F] at hc
    have hcn : 0 ≤ cos ν := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by
      linarith [Real.pi_gt_three]⟩
    have : cos a * cos b ≤ 1 := by
      have := Real.abs_cos_le_one a; have := Real.abs_cos_le_one b
      calc _ ≤ |cos a * cos b| := le_abs_self _
        _ = |cos a| * |cos b| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul ‹_› ‹_› (abs_nonneg _) zero_le_one
        _ = 1 := by norm_num
    nlinarith
  refine ⟨hge, ?_⟩
  have r := rate a b 0 ν ε ω hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
  obtain ⟨-, -, hQ⟩ := size_control a b 0 ν ε hε0 h1 h2 h3 h4
  set m := a ^ 2 + b ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  have hmε : m ≤ ε ^ 2 := by nlinarith
  set r0 := ω ^ 2 - (ν ^ 2 + (a ^ 2 + b ^ 2 + 0 ^ 2)) with hr0
  have hr : ω ^ 2 - ν ^ 2 = m + r0 := by rw [hr0, hm]; ring
  have hs : 0 < ω + ν := by linarith
  have hs2 : 2 * ν ≤ ω + ν := by linarith
  have hKr : |r0| ≤ 2 / 5 * ε ^ 4 := r
  have hdiff : (ω - ν) * (ω + ν) = m + r0 := by rw [← hr]; ring
  -- identity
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
    have hb : (ω - ν) * (2 * ν) ≤ m + 2 / 5 * ε ^ 4 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * ν)).1 hwv; linarith
    have hεm : 0 ≤ ε ^ 6 := by positivity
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
  calc _ ≤ |r0 / (ω + ν)| + |m * (ω - ν) / (2 * ν * (ω + ν))| := abs_sub _ _
    _ ≤ _ := by linarith

end Physics.SpaceTime.WalkLawRates
