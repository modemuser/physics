import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Mixed.Gravity.GravityPremisesOnTheTower
import Mixed.Gravity.EquivalenceEveryPath
import Mixed.Gravity.WeightEqualsInertia

/-!
# The walk's Hamiltonian in a field is the model's `H` up to the lattice term

**Records:** CRY-828
**Shows:**
- `walk_H_leading` (and `arccos_close`): for `0 < m ≤ 1/2`, `|q| ≤ 1/2`, `|arccos (cos m cos q) − √(m² + q²)| ≤ 4 m² q² / √(m² + q²)`.
- `walk_force_at_rest`: at `p = 0`, `Hwalk = N(U) · m` exactly (`0 ≤ m ≤ π`), so `∂ₓ Hwalk = m ∂ₓ N`, equal to `∂ₓ HP` at rest (the force of `WeightEqualsInertia`, `restForceX m M x 0 = -∂ₓHwalk`).
- `walk_inertia_at_rest`: for `0 < m < π`, `q ↦ arccos(cos m cos q)` has derivative `0` at `0` and second derivative `cot m = cos m / sin m` there (`hasDerivAt_g_deriv`, `hasDerivAt_g1_zero`), against `1/m` for `√(m²+q²)`.
- `clock_on_mass_angle_only_fails`: for the other reading `w' = arccos(cos(m N) cos q)`, at `m = 0` the function is `|q|` for `|q| ≤ π`, for every `N`: it does not depend on `N`; light speed `1/ψ²` (not `N/ψ²`). For `Hwalk` itself at `m = 0` the speed is `N/ψ²` (`light_speed_walk`, `light_speed_alt`).
**Does not show:**
- This is the Hamiltonian, not the motion of a walk: that the tick `exp(-iH)` (Weyl ordered, with the clock slowing the whole event) moves a packet by Hamilton's equations is not shown here. The clock slowing the whole tick, and the shell seeing momentum per place, are put in (not derived).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.WalkMovesByTowerH

open Real Filter Topology Set
open Physics.Gravity.TwoRulesGiveSchwarzschild
open TopDown.Statics.Light.LightBending
open Mixed.Gravity.GravityPremisesOnTheTower
open Mixed.Gravity.EquivalenceEveryPath
open Mixed.Gravity.WeightEqualsInertia

noncomputable section

/-- NEW (put in): the walk's Hamiltonian in the field of `M`, along one line:
`N(U) · w` with `cos w = cos m cos q`, `q = p / ψ(U)²`, `U = M/|x|`. -/
def Hwalk (m M x p : ℝ) : ℝ :=
  N (M / rad x 0) * arccos (cos m * cos (p / psi (M / rad x 0) ^ 2))

/-! ## Elementary trigonometric bounds -/

lemma cos_sub_sinc {s : ℝ} (h0 : 0 < s) : |cos s - sin s / s| ≤ s ^ 2 / 2 := by
  have h1 : sin s ≤ s := Real.sin_le h0.le
  have h2 : s - s ^ 3 / 6 < sin s := Real.sin_gt_sub_cube h0
  have h3 : 1 - s ^ 2 / 2 ≤ cos s := Real.one_sub_sq_div_two_le_cos
  have h4 : cos s ≤ 1 := Real.cos_le_one s
  have hq1 : sin s / s ≤ 1 := (div_le_one h0).2 h1
  have hq2 : 1 - s ^ 2 / 6 ≤ sin s / s := by
    rw [le_div_iff₀ h0]; nlinarith
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  rw [abs_le]; constructor <;> linarith

lemma abs_cos_sub_cos {x s : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) :
    |cos s - cos x| ≤ (s ^ 2 - x ^ 2) / 2 := by
  rw [Real.cos_sub_cos]
  have ha := Real.abs_sin_le_abs (x := (s + x) / 2)
  have hb := Real.abs_sin_le_abs (x := (s - x) / 2)
  have ha0 : 0 ≤ (s + x) / 2 := by linarith
  have hb0 : 0 ≤ (s - x) / 2 := by linarith
  rw [abs_of_nonneg ha0] at ha
  rw [abs_of_nonneg hb0] at hb
  have hprod : |sin ((s + x) / 2)| * |sin ((s - x) / 2)| ≤ (s + x) / 2 * ((s - x) / 2) :=
    mul_le_mul ha hb (abs_nonneg _) ha0
  have : |-2 * sin ((s + x) / 2) * sin ((s - x) / 2)|
      = 2 * (|sin ((s + x) / 2)| * |sin ((s - x) / 2)|) := by
    rw [abs_mul, abs_mul]; norm_num; ring
  rw [this]; nlinarith

/-! ## The second-order estimate -/

lemma mono_of_hasDeriv {g g' : ℝ → ℝ} {m : ℝ}
    (hd : ∀ x ∈ Icc 0 m, HasDerivAt g (g' x) x) (hnn : ∀ x ∈ Icc 0 m, 0 ≤ g' x) :
    MonotoneOn g (Icc 0 m) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 m)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_)
  rw [(hd x (interior_subset hx)).deriv]
  exact hnn x (interior_subset hx)

lemma second_order {f f1 f2 : ℝ → ℝ} {K m : ℝ} (hm : 0 ≤ m)
    (hd : ∀ x ∈ Icc 0 m, HasDerivAt f (f1 x) x)
    (hd1 : ∀ x ∈ Icc 0 m, HasDerivAt f1 (f2 x) x)
    (h0 : f 0 = 0) (h10 : f1 0 = 0) (hK : ∀ x ∈ Icc 0 m, |f2 x| ≤ K) :
    |f m| ≤ K * m ^ 2 / 2 := by
  have key : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → 0 ≤ K * m ^ 2 / 2 + ε * f m := by
    intro ε hε
    have hεK : ∀ x ∈ Icc 0 m, 0 ≤ K + ε * f2 x := by
      intro x hx
      have := hK x hx
      rw [abs_le] at this
      rcases hε with rfl | rfl <;> linarith [this.1, this.2]
    have hm1 : MonotoneOn (fun x => K * x + ε * f1 x) (Icc 0 m) := by
      refine mono_of_hasDeriv (g' := fun x => K * 1 + ε * f2 x) (fun x hx => ?_)
        (fun x hx => by simpa using hεK x hx)
      exact ((hasDerivAt_id x).const_mul K).add ((hd1 x hx).const_mul ε)
    have hnn : ∀ x ∈ Icc 0 m, 0 ≤ K * x + ε * f1 x := by
      intro x hx
      have := hm1 (left_mem_Icc.2 hm) hx hx.1
      simpa [h10] using this
    have hm2 : MonotoneOn (fun x => K * (x ^ 2 / 2) + ε * f x) (Icc 0 m) := by
      refine mono_of_hasDeriv (g' := fun x => K * x + ε * f1 x) (fun x hx => ?_) hnn
      have := ((hasDerivAt_pow 2 x).div_const 2).const_mul K
      have h2 := this.add ((hd x hx).const_mul ε)
      refine h2.congr_deriv ?_
      simp
    have := hm2 (left_mem_Icc.2 hm) (right_mem_Icc.2 hm) hm
    simp [h0] at this
    nlinarith
  have a := key 1 (Or.inl rfl)
  have b := key (-1) (Or.inr rfl)
  rw [abs_le]; constructor <;> nlinarith

/-- `f(x) = cos √(x²+q²) − cos x cos q`. -/
def ff (q x : ℝ) : ℝ := cos (√(x ^ 2 + q ^ 2)) - cos x * cos q

def ff1 (q x : ℝ) : ℝ :=
  -(sin (√(x ^ 2 + q ^ 2)) * (x / √(x ^ 2 + q ^ 2))) + sin x * cos q

def ff2 (q x : ℝ) : ℝ :=
  -(cos (√(x ^ 2 + q ^ 2)) * (x / √(x ^ 2 + q ^ 2)) * (x / √(x ^ 2 + q ^ 2)))
    - sin (√(x ^ 2 + q ^ 2)) * ((1 * √(x ^ 2 + q ^ 2) - x * (x / √(x ^ 2 + q ^ 2)))
        / √(x ^ 2 + q ^ 2) ^ 2) + cos x * cos q

lemma hasDerivAt_s {q : ℝ} (hq : 0 < q) (x : ℝ) :
    HasDerivAt (fun x => √(x ^ 2 + q ^ 2)) (x / √(x ^ 2 + q ^ 2)) x := by
  have hpos : x ^ 2 + q ^ 2 ≠ 0 := by positivity
  have h := ((hasDerivAt_pow 2 x).add_const (q ^ 2)).sqrt hpos
  refine h.congr_deriv ?_
  have : 0 < √(x ^ 2 + q ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp
  simp

lemma hasDerivAt_ff {q : ℝ} (hq : 0 < q) (x : ℝ) : HasDerivAt (ff q) (ff1 q x) x := by
  have h1 := (hasDerivAt_s hq x).cos
  have h2 := (hasDerivAt_cos x).mul_const (cos q)
  have h3 := h1.sub h2
  unfold ff ff1
  refine h3.congr_deriv ?_
  ring

lemma hasDerivAt_ff1 {q : ℝ} (hq : 0 < q) (x : ℝ) : HasDerivAt (ff1 q) (ff2 q x) x := by
  have hs := hasDerivAt_s hq x
  have hne : √(x ^ 2 + q ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hr : HasDerivAt (fun x => x / √(x ^ 2 + q ^ 2))
      ((1 * √(x ^ 2 + q ^ 2) - x * (x / √(x ^ 2 + q ^ 2))) / √(x ^ 2 + q ^ 2) ^ 2) x :=
    (hasDerivAt_id x).div hs hne
  have h1 := (hasDerivAt_s hq x).sin
  have h2 := h1.mul hr
  have h3 := h2.neg
  have h4 := (hasDerivAt_sin x).mul_const (cos q)
  have h5 := h3.add h4
  unfold ff1 ff2
  refine h5.congr_deriv ?_
  ring

lemma ff2_identity {q : ℝ} (hq : 0 < q) (x : ℝ) :
    ff2 q x = -ff q x +
      q ^ 2 / (x ^ 2 + q ^ 2) * (cos (√(x ^ 2 + q ^ 2)) - sin (√(x ^ 2 + q ^ 2)) / √(x ^ 2 + q ^ 2)) := by
  have hs0 : 0 < √(x ^ 2 + q ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(x ^ 2 + q ^ 2) ^ 2 = x ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  unfold ff2 ff
  set s := √(x ^ 2 + q ^ 2) with hs
  rw [← hs2]
  have hs0' : s ≠ 0 := hs0.ne'
  field_simp
  have : x ^ 2 = s ^ 2 - q ^ 2 := by rw [hs2]; ring
  rw [this]
  ring

lemma abs_ff_le {q x : ℝ} (hq : 0 < q) (hx0 : 0 ≤ x) : |ff q x| ≤ q ^ 2 := by
  have hxs : x ≤ √(x ^ 2 + q ^ 2) := by
    calc x = √(x ^ 2) := (Real.sqrt_sq hx0).symm
      _ ≤ √(x ^ 2 + q ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h1 := abs_cos_sub_cos hx0 hxs
  rw [Real.sq_sqrt (by positivity)] at h1
  have h2 : 1 - q ^ 2 / 2 ≤ cos q := Real.one_sub_sq_div_two_le_cos
  have h3 : cos q ≤ 1 := Real.cos_le_one q
  have h4 : |cos x| ≤ 1 := Real.abs_cos_le_one x
  have : ff q x = (cos (√(x ^ 2 + q ^ 2)) - cos x) + cos x * (1 - cos q) := by unfold ff; ring
  rw [this]
  have h5 : |cos x * (1 - cos q)| ≤ q ^ 2 / 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - cos q)]
    calc |cos x| * (1 - cos q) ≤ 1 * (q ^ 2 / 2) :=
          mul_le_mul h4 (by linarith) (by linarith) (by norm_num)
      _ = q ^ 2 / 2 := one_mul _
  have h6 := abs_add_le (cos (√(x ^ 2 + q ^ 2)) - cos x) (cos x * (1 - cos q))
  have : (x ^ 2 + q ^ 2 - x ^ 2) / 2 = q ^ 2 / 2 := by ring
  linarith

lemma abs_ff2_le {q x : ℝ} (hq : 0 < q) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hq1 : q ≤ 1 / 2) :
    |ff2 q x| ≤ 3 / 2 * q ^ 2 := by
  rw [ff2_identity hq x]
  have hs0 : 0 < √(x ^ 2 + q ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(x ^ 2 + q ^ 2) ^ 2 = x ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have hcs := cos_sub_sinc hs0
  rw [hs2] at hcs
  have hA := abs_ff_le hq hx0
  have hpos : 0 < x ^ 2 + q ^ 2 := by positivity
  have hB : |q ^ 2 / (x ^ 2 + q ^ 2) *
      (cos (√(x ^ 2 + q ^ 2)) - sin (√(x ^ 2 + q ^ 2)) / √(x ^ 2 + q ^ 2))| ≤ q ^ 2 / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ q ^ 2 / (x ^ 2 + q ^ 2))]
    calc q ^ 2 / (x ^ 2 + q ^ 2) *
          |cos (√(x ^ 2 + q ^ 2)) - sin (√(x ^ 2 + q ^ 2)) / √(x ^ 2 + q ^ 2)|
        ≤ q ^ 2 / (x ^ 2 + q ^ 2) * ((x ^ 2 + q ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = q ^ 2 / 2 := by field_simp
  have := abs_add_le (-ff q x) (q ^ 2 / (x ^ 2 + q ^ 2) *
      (cos (√(x ^ 2 + q ^ 2)) - sin (√(x ^ 2 + q ^ 2)) / √(x ^ 2 + q ^ 2)))
  rw [abs_neg] at this
  linarith

/-- `|cos √(m²+q²) − cos m cos q| ≤ (3/4) m² q²` for `0 ≤ m ≤ 1/2`, `0 < q ≤ 1/2`. -/
theorem abs_F_le {m q : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1 / 2) (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
    |cos (√(m ^ 2 + q ^ 2)) - cos m * cos q| ≤ 3 / 4 * m ^ 2 * q ^ 2 := by
  have h := second_order (f := ff q) (f1 := ff1 q) (f2 := ff2 q) (K := 3 / 2 * q ^ 2) (m := m) hm0
    (fun x _ => hasDerivAt_ff hq0 x) (fun x _ => hasDerivAt_ff1 hq0 x)
    (by unfold ff; simp [Real.sqrt_sq hq0.le]) (by unfold ff1; simp)
    (fun x hx => abs_ff2_le hq0 hx.1 (hx.2.trans hm) hq)
  unfold ff at h
  have : 3 / 2 * q ^ 2 * m ^ 2 / 2 = 3 / 4 * m ^ 2 * q ^ 2 := by ring
  linarith

/-! ## (1) the leading term -/

theorem arccos_close_pos {m q : ℝ} (hm0 : 0 < m) (hm : m ≤ 1 / 2) (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
    |arccos (cos m * cos q) - √(m ^ 2 + q ^ 2)| ≤ 4 * m ^ 2 * q ^ 2 / √(m ^ 2 + q ^ 2) := by
  set s := √(m ^ 2 + q ^ 2) with hs
  set w := arccos (cos m * cos q) with hw
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = m ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have hs1 : s ≤ 1 := by nlinarith
  have hπ3 := Real.pi_gt_three
  have hπ4 : π < 3.15 := Real.pi_lt_d2
  have hcm : 0 ≤ cos m := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcq : 0 ≤ cos q := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hprod0 : 0 ≤ cos m * cos q := mul_nonneg hcm hcq
  have hprod1 : cos m * cos q ≤ 1 :=
    mul_le_one₀ (Real.cos_le_one m) hcq (Real.cos_le_one q)
  have hcosw : cos w = cos m * cos q := Real.cos_arccos (by linarith) hprod1
  have hw0 : 0 ≤ w := Real.arccos_nonneg _
  have hw1 : w ≤ π / 2 := Real.arccos_le_pi_div_two.2 hprod0
  have hF := abs_F_le hm0.le hm hq0 hq
  rw [← hcosw, ← hs] at hF
  -- cos s - cos w = -2 sin a sin b
  have hrw := Real.cos_sub_cos (x := s) (y := w)
  set a := (s + w) / 2 with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have ha1 : a ≤ π / 2 := by rw [ha]; linarith
  have hsin_a : 63 / 100 * a ≤ sin a := by
    have := Real.mul_le_sin ha0 ha1
    have h2 : (63 / 100 : ℝ) ≤ 2 / π := by
      rw [le_div_iff₀ (by linarith)]; norm_num at hπ4 ⊢; linarith
    nlinarith
  set d := |s - w| / 2 with hd
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hd1 : d ≤ π / 2 := by
    rw [hd]
    have : |s - w| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hsin_d : 63 / 100 * d ≤ sin d := by
    have := Real.mul_le_sin hd0 hd1
    have h2 : (63 / 100 : ℝ) ≤ 2 / π := by
      rw [le_div_iff₀ (by linarith)]; norm_num at hπ4 ⊢; linarith
    nlinarith
  have habs_b : |sin ((s - w) / 2)| = sin d := by
    rcases le_total w s with h | h
    · have : (s - w) / 2 = d := by rw [hd, abs_of_nonneg (by linarith)]
      rw [this, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith))]
    · have h' : (s - w) / 2 = -d := by rw [hd, abs_of_nonpos (by linarith)]; ring
      rw [h', Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith))]
  have hsa : 0 ≤ sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith)
  have habs : |cos s - cos w| = 2 * (sin a * sin d) := by
    rw [hrw, abs_mul, abs_mul, habs_b, abs_of_nonneg hsa]; norm_num; ring
  have hprod : (63 / 100 * a) * (63 / 100 * d) ≤ sin a * sin d :=
    mul_le_mul hsin_a hsin_d (by positivity) hsa
  have has : s / 2 ≤ a := by rw [ha]; linarith
  have key : 63 / 100 * (63 / 100) * (s / 2) * d * 2 ≤ 3 / 4 * m ^ 2 * q ^ 2 := by
    have h1 : 63 / 100 * (63 / 100) * (s / 2) * d ≤ 63 / 100 * (63 / 100) * a * d := by
      have : 0 ≤ 63 / 100 * (63 / 100) * d := by positivity
      nlinarith
    have h2 : 63 / 100 * (63 / 100) * a * d = (63 / 100 * a) * (63 / 100 * d) := by ring
    have := hF.trans_eq' (by rw [habs] : _ = _)
    nlinarith [this]
  have hfin : |w - s| * s ≤ 4 * m ^ 2 * q ^ 2 := by
    have : |w - s| = |s - w| := abs_sub_comm _ _
    rw [this]
    have hd2 : |s - w| = 2 * d := by rw [hd]; ring
    rw [hd2]
    have hmq : 0 ≤ m ^ 2 * q ^ 2 := by positivity
    nlinarith
  rw [le_div_iff₀ hs0]
  exact hfin

theorem arccos_close {m q : ℝ} (hm0 : 0 < m) (hm : m ≤ 1 / 2) (hq : |q| ≤ 1 / 2) :
    |arccos (cos m * cos q) - √(m ^ 2 + q ^ 2)| ≤ 4 * m ^ 2 * q ^ 2 / √(m ^ 2 + q ^ 2) := by
  rcases eq_or_lt_of_le (abs_nonneg q) with h0 | h0
  · have hq0 : q = 0 := abs_eq_zero.1 h0.symm
    subst hq0
    simp [Real.arccos_cos hm0.le (by linarith [Real.pi_gt_three] : m ≤ π), Real.sqrt_sq hm0.le]
  · have := arccos_close_pos hm0 hm h0 hq
    rw [Real.cos_abs, sq_abs] at this
    exact this

/-! ## The tower's Hamiltonian along the line -/

theorem HP_line (m M x p : ℝ) :
    HP m M x 0 p 0 = N (M / rad x 0) * √(m ^ 2 + (p / psi (M / rad x 0) ^ 2) ^ 2) := by
  unfold HP towerH
  dsimp only
  congr 2
  unfold rad
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
  ring

lemma N_nonneg_of_le {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hMr : M ≤ 2 * r) : 0 ≤ N (M / r) := by
  have hU : -2 < M / r := by
    have : 0 ≤ M / r := by positivity
    linarith
  rw [N_form hU]
  have h1 : 0 ≤ 2 - M / r := by
    rw [sub_nonneg, div_le_iff₀ hr]; linarith
  have h2 : 0 < 2 + M / r := by linarith
  exact div_nonneg h1 h2.le

lemma psi_pos_of {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) : 0 < psi (M / r) := by
  rw [psi_form]
  have : 0 ≤ M / r := by positivity
  linarith

/-- (1) The walk's Hamiltonian is the tower's `H` up to `N · 4 m² q² / √(m² + q²)`, `q = p/ψ²`. -/
theorem walk_H_leading {m M x p : ℝ} (hm0 : 0 < m) (hm : m ≤ 1 / 2) (hM0 : 0 ≤ M)
    (hM : M ≤ 2 * rad x 0) (hr : 0 < rad x 0)
    (hq : |p / psi (M / rad x 0) ^ 2| ≤ 1 / 2) :
    |Hwalk m M x p - HP m M x 0 p 0| ≤
      N (M / rad x 0) *
        (4 * m ^ 2 * (p / psi (M / rad x 0) ^ 2) ^ 2 /
          √(m ^ 2 + (p / psi (M / rad x 0) ^ 2) ^ 2)) := by
  have hN := N_nonneg_of_le hM0 hr hM
  rw [HP_line]
  unfold Hwalk
  rw [← mul_sub, abs_mul, abs_of_nonneg hN]
  exact mul_le_mul_of_nonneg_left (arccos_close hm0 hm hq) hN

/-! ## (2) the force at rest -/

theorem Hwalk_rest {m : ℝ} (hm0 : 0 ≤ m) (hmπ : m ≤ π) (M x : ℝ) :
    Hwalk m M x 0 = N (M / rad x 0) * m := by
  unfold Hwalk
  simp [Real.arccos_cos hm0 hmπ]

theorem walk_force_at_rest {m M x : ℝ} (hm : 0 < m) (hmπ : m ≤ π) (hM : 0 ≤ M)
    (hr : 0 < rad x 0) :
    HasDerivAt (fun x' => Hwalk m M x' 0)
      (m * ((4 * M / (2 * rad x 0 + M) ^ 2) * (x / rad x 0))) x ∧
    HasDerivAt (fun x' => HP m M x' 0 0 0)
      (m * ((4 * M / (2 * rad x 0 + M) ^ 2) * (x / rad x 0))) x ∧
    deriv (fun x' => Hwalk m M x' 0) x = deriv (fun x' => HP m M x' 0 0 0) x ∧
    restForceX m M x 0 = -deriv (fun x' => Hwalk m M x' 0) x := by
  have h1 : HasDerivAt (fun x' => Hwalk m M x' 0)
      (m * ((4 * M / (2 * rad x 0 + M) ^ 2) * (x / rad x 0))) x := by
    have hfun : (fun x' => Hwalk m M x' 0) = fun x' => m * N (M / rad x' 0) := by
      funext x'; rw [Hwalk_rest hm.le hmπ]; ring
    rw [hfun]
    exact (hasDerivAt_N_rad_left (y := 0) hM hr).const_mul m
  have h2 := hasDerivAt_HP_rest_x hm hM hr
  refine ⟨h1, h2, by rw [h1.deriv, h2.deriv], ?_⟩
  unfold restForceX
  have : deriv (fun x' => HP m M x' 0 0 0) x = deriv (fun x' => Hwalk m M x' 0) x := by
    rw [h1.deriv, h2.deriv]
  rw [this]

/-! ## (3) inertia at rest -/

lemma cos_sq_lt_one {m : ℝ} (hm0 : 0 < m) (hmπ : m < π) : cos m ^ 2 < 1 := by
  have := Real.sin_pos_of_pos_of_lt_pi hm0 hmπ
  nlinarith [Real.sin_sq_add_cos_sq m]

lemma hasDerivAt_g {m : ℝ} (hm0 : 0 < m) (hmπ : m < π) (q : ℝ) :
    HasDerivAt (fun q => arccos (cos m * cos q))
      (cos m * sin q / √(1 - (cos m * cos q) ^ 2)) q := by
  have hc := cos_sq_lt_one hm0 hmπ
  have hcq : cos q ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq q]
  have hsq : (cos m * cos q) ^ 2 < 1 := by
    rw [mul_pow]; nlinarith [sq_nonneg (cos m), sq_nonneg (cos q)]
  have h1 : cos m * cos q ≠ -1 := fun h => by rw [h] at hsq; norm_num at hsq
  have h2 : cos m * cos q ≠ 1 := fun h => by rw [h] at hsq; norm_num at hsq
  have hin : HasDerivAt (fun q => cos m * cos q) (cos m * -sin q) q :=
    (hasDerivAt_cos q).const_mul _
  have := (Real.hasDerivAt_arccos h1 h2).comp q hin
  refine this.congr_deriv ?_
  ring

/-- First derivative of `q ↦ arccos(cos m cos q)` at `0` is `0`. -/
theorem hasDerivAt_g_deriv {m : ℝ} (hm0 : 0 < m) (hmπ : m < π) :
    HasDerivAt (fun q => arccos (cos m * cos q)) 0 0 := by
  simpa using hasDerivAt_g hm0 hmπ 0

lemma hasDerivAt_g1_zero {m : ℝ} (hm0 : 0 < m) (hmπ : m < π) :
    HasDerivAt (fun q => cos m * sin q / √(1 - (cos m * cos q) ^ 2)) (cos m / sin m) 0 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hm0 hmπ
  have hD0 : √(1 - (cos m * cos 0) ^ 2) = sin m := by
    have : 1 - (cos m * cos 0) ^ 2 = sin m ^ 2 := by
      simp; nlinarith [Real.sin_sq_add_cos_sq m]
    rw [this, Real.sqrt_sq hs.le]
  have hne : 1 - (cos m * cos 0) ^ 2 ≠ 0 := by
    have : 0 < √(1 - (cos m * cos 0) ^ 2) := by rw [hD0]; exact hs
    intro h; rw [h] at this; simp at this
  have hin : HasDerivAt (fun q => 1 - (cos m * cos q) ^ 2)
      (-(2 * (cos m * cos 0) * (cos m * -sin 0))) 0 := by
    have := (((hasDerivAt_cos (0 : ℝ)).const_mul (cos m)).pow 2).const_sub 1
    refine this.congr_deriv ?_
    simp
  have hD := hin.sqrt hne
  have hnum : HasDerivAt (fun q => cos m * sin q) (cos m * cos 0) 0 :=
    (hasDerivAt_sin 0).const_mul _
  have := hnum.div hD (by rw [hD0]; exact hs.ne')
  refine this.congr_deriv ?_
  rw [hD0]
  simp
  field_simp

/-- `q ↦ arccos(cos m cos q)` has second derivative `cot m` at `0`. -/
theorem walk_g_second {m : ℝ} (hm0 : 0 < m) (hmπ : m < π) :
    deriv (deriv (fun q => arccos (cos m * cos q))) 0 = cos m / sin m := by
  have hfun : deriv (fun q => arccos (cos m * cos q)) =
      fun q => cos m * sin q / √(1 - (cos m * cos q) ^ 2) := by
    funext q; exact (hasDerivAt_g hm0 hmπ q).deriv
  rw [hfun]
  exact (hasDerivAt_g1_zero hm0 hmπ).deriv

/-- `∂Hwalk/∂p` for all `p`. -/
lemma hasDerivAt_Hwalk_p {m M x : ℝ} (hm0 : 0 < m) (hmπ : m < π) (p : ℝ) :
    HasDerivAt (fun p' => Hwalk m M x p')
      (N (M / rad x 0) *
        (cos m * sin (p / psi (M / rad x 0) ^ 2) /
          √(1 - (cos m * cos (p / psi (M / rad x 0) ^ 2)) ^ 2) / psi (M / rad x 0) ^ 2)) p := by
  set c := psi (M / rad x 0) ^ 2
  have hin : HasDerivAt (fun p' : ℝ => p' / c) (1 / c) p := (hasDerivAt_id p).div_const c
  have := ((hasDerivAt_g hm0 hmπ (p / c)).comp p hin).const_mul (N (M / rad x 0))
  unfold Hwalk
  refine this.congr_deriv ?_
  simp only [mul_one_div]

theorem walk_inertia_at_rest {m M x : ℝ} (hm0 : 0 < m) (hmπ : m < π) (hM : 0 ≤ M)
    (hr : 0 < rad x 0) :
    HasDerivAt (fun p => Hwalk m M x p) 0 0 ∧
    HasDerivAt (fun p => deriv (fun p' => Hwalk m M x p') p)
      (N (M / rad x 0) * (cos m / sin m) / psi (M / rad x 0) ^ 4) 0 ∧
    HasDerivAt (fun p => velX m M x 0 p 0) (N (M / rad x 0) / (m * psi (M / rad x 0) ^ 4)) 0 ∧
    deriv (fun p => deriv (fun p' => Hwalk m M x p') p) 0 =
      (m * (cos m / sin m)) *
        deriv (fun p => velX m M x 0 p 0) 0 := by
  have hpsi : 0 < psi (M / rad x 0) := psi_pos_of hM hr
  set c := psi (M / rad x 0) ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hfun : (fun p => deriv (fun p' => Hwalk m M x p') p) = fun p =>
      N (M / rad x 0) * (cos m * sin (p / c) / √(1 - (cos m * cos (p / c)) ^ 2) / c) := by
    funext p; exact (hasDerivAt_Hwalk_p hm0 hmπ p).deriv
  have h1 : HasDerivAt (fun p => Hwalk m M x p) 0 0 := by
    have := hasDerivAt_Hwalk_p (M := M) (x := x) hm0 hmπ 0
    simpa [c] using this
  have h2 : HasDerivAt (fun p => deriv (fun p' => Hwalk m M x p') p)
      (N (M / rad x 0) * (cos m / sin m) / psi (M / rad x 0) ^ 4) 0 := by
    rw [hfun]
    have hin : HasDerivAt (fun p' : ℝ => p' / c) (1 / c) 0 := (hasDerivAt_id 0).div_const c
    have hg1 := hasDerivAt_g1_zero hm0 hmπ
    have hg1' : HasDerivAt (fun q => cos m * sin q / √(1 - (cos m * cos q) ^ 2))
        (cos m / sin m) (0 / c) := by simpa using hg1
    have := (((hg1'.comp 0 hin).div_const c).const_mul (N (M / rad x 0)))
    refine this.congr_deriv ?_
    rw [hc]
    field_simp
  have h3 := hasDerivAt_velX_zero (y := 0) hm0 hM hr
  refine ⟨h1, h2, h3, ?_⟩
  rw [h2.deriv, h3.deriv]
  have : m ≠ 0 := hm0.ne'
  have : psi (M / rad x 0) ≠ 0 := hpsi.ne'
  field_simp

/-! ## (4) the clock on the mass angle only fails for light -/

/-- The other reading: the clock multiplies only the mass angle, `w' = arccos(cos(m N) cos q)`. -/
def wAlt (m n q : ℝ) : ℝ := arccos (cos (m * n) * cos q)

lemma arccos_cos_abs {q : ℝ} (hq : |q| ≤ π) : arccos (cos q) = |q| := by
  rcases le_total 0 q with h | h
  · rw [abs_of_nonneg h]; exact Real.arccos_cos h ((le_abs_self q).trans hq)
  · rw [abs_of_nonpos h, ← Real.cos_neg]
    exact Real.arccos_cos (by linarith) ((neg_le_abs q).trans hq)

/-- (4) At `m = 0` the alternative reading does not depend on the clock `N`: it is `|q|`
(`ν N` with `ν = 0`), so light would not feel the clock. -/
theorem clock_on_mass_angle_only_fails {q : ℝ} (hq : |q| ≤ π) :
    (∀ n n' : ℝ, wAlt 0 n q = wAlt 0 n' q) ∧ (∀ n : ℝ, wAlt 0 n q = |q|) := by
  have h : ∀ n : ℝ, wAlt 0 n q = |q| := by
    intro n; unfold wAlt; simp [arccos_cos_abs hq]
  exact ⟨fun n n' => by rw [h, h], h⟩

private lemma eventually_Ioo {p c : ℝ} (hc : 0 < c) (hp0 : 0 < p) (hp : p / c < π) :
    ∀ᶠ p' in 𝓝 p, 0 < p' / c ∧ p' / c < π := by
  have hlt : p < π * c := by rwa [div_lt_iff₀ hc] at hp
  filter_upwards [Ioo_mem_nhds hp0 hlt] with p' hp'
  exact ⟨div_pos hp'.1 hc, by rw [div_lt_iff₀ hc]; exact hp'.2⟩

/-- Light in the walk's Hamiltonian (reading A: the whole tick slowed): speed `N/ψ²`. -/
theorem light_speed_walk {M x p : ℝ} (hM : 0 ≤ M) (hr : 0 < rad x 0)
    (hp0 : 0 < p) (hp : p / psi (M / rad x 0) ^ 2 < π) :
    HasDerivAt (fun p' => Hwalk 0 M x p') (N (M / rad x 0) / psi (M / rad x 0) ^ 2) p := by
  have hc : 0 < psi (M / rad x 0) ^ 2 := by have := psi_pos_of hM hr; positivity
  set c := psi (M / rad x 0) ^ 2
  have hlin : HasDerivAt (fun p' : ℝ => N (M / rad x 0) * (p' / c)) (N (M / rad x 0) / c) p := by
    have := ((hasDerivAt_id p).div_const c).const_mul (N (M / rad x 0))
    refine this.congr_deriv ?_
    simp [div_eq_mul_inv]
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [eventually_Ioo hc hp0 hp] with p' hp'
  unfold Hwalk
  simp only [zero_mul, cos_zero, one_mul]
  rw [arccos_cos_abs (by rw [abs_of_pos hp'.1]; exact hp'.2.le), abs_of_pos hp'.1]

/-- Light in the other reading (clock on the mass angle only): speed `1/ψ²`, for every `N`. -/
theorem light_speed_alt {M x p n : ℝ} (hM : 0 ≤ M) (hr : 0 < rad x 0)
    (hp0 : 0 < p) (hp : p / psi (M / rad x 0) ^ 2 < π) :
    HasDerivAt (fun p' => wAlt 0 n (p' / psi (M / rad x 0) ^ 2)) (1 / psi (M / rad x 0) ^ 2) p := by
  have hc : 0 < psi (M / rad x 0) ^ 2 := by have := psi_pos_of hM hr; positivity
  set c := psi (M / rad x 0) ^ 2
  have hlin : HasDerivAt (fun p' : ℝ => p' / c) (1 / c) p := (hasDerivAt_id p).div_const c
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [eventually_Ioo hc hp0 hp] with p' hp'
  unfold wAlt
  simp only [zero_mul, cos_zero, one_mul]
  rw [arccos_cos_abs (by rw [abs_of_pos hp'.1]; exact hp'.2.le), abs_of_pos hp'.1]

/-! ## Collected -/

/-- The walk moves by the tower's `H` (as a Hamiltonian): (1) the leading term with the bound
`N · 4 m² q² / √(m²+q²)`; (2) the same force at rest; (3) inertia at rest reduced by `m cot m`;
(4) the clock on the mass angle only leaves light's speed at `1/ψ²`. -/
theorem walk_moves_by_tower_H {m M x p : ℝ} (hm0 : 0 < m) (hm : m ≤ 1 / 2) (hM0 : 0 ≤ M)
    (hM : M ≤ 2 * rad x 0) (hr : 0 < rad x 0)
    (hq : |p / psi (M / rad x 0) ^ 2| ≤ 1 / 2) :
    -- (1)
    (|Hwalk m M x p - HP m M x 0 p 0| ≤
      N (M / rad x 0) *
        (4 * m ^ 2 * (p / psi (M / rad x 0) ^ 2) ^ 2 /
          √(m ^ 2 + (p / psi (M / rad x 0) ^ 2) ^ 2))) ∧
    -- (2)
    (HasDerivAt (fun x' => Hwalk m M x' 0)
        (m * ((4 * M / (2 * rad x 0 + M) ^ 2) * (x / rad x 0))) x ∧
      deriv (fun x' => Hwalk m M x' 0) x = deriv (fun x' => HP m M x' 0 0 0) x ∧
      restForceX m M x 0 = -deriv (fun x' => Hwalk m M x' 0) x) ∧
    -- (3)
    (deriv (fun p => deriv (fun p' => Hwalk m M x p') p) 0 =
        (m * (cos m / sin m)) * deriv (fun p => velX m M x 0 p 0) 0 ∧
      HasDerivAt (fun q => arccos (cos m * cos q)) 0 0 ∧
      deriv (deriv (fun q => arccos (cos m * cos q))) 0 = cos m / sin m) ∧
    -- (4)
    (∀ q : ℝ, |q| ≤ π → (∀ n n' : ℝ, wAlt 0 n q = wAlt 0 n' q) ∧ (∀ n : ℝ, wAlt 0 n q = |q|)) := by
  have hmπ : m < π := by linarith [Real.pi_gt_three]
  have h2 := walk_force_at_rest hm0 hmπ.le hM0 hr
  have h3 := walk_inertia_at_rest hm0 hmπ hM0 hr
  exact ⟨walk_H_leading hm0 hm hM0 hM hr hq, ⟨h2.1, h2.2.2.1, h2.2.2.2⟩,
    ⟨h3.2.2.2, hasDerivAt_g_deriv hm0 hmπ, walk_g_second hm0 hmπ⟩,
    fun q hq' => clock_on_mass_angle_only_fails hq'⟩

end

#print axioms walk_moves_by_tower_H
#print axioms light_speed_walk
#print axioms light_speed_alt

end Mixed.Gravity.WalkMovesByTowerH
