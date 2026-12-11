import TopDown.Statics.Rule.Schwarzschild
import TopDown.Horizon.AreaOverFour
import TopDown.Horizon.HorizonWays

/-!
# The Bekenstein bound: what the rule gives, and the one premise it needs (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-198, WAL-199
**Shows:**
- **Shown (one body, `G = 1`, the rule `T = 1 − u/2`, `H = 1 + u/2`, `N = T/H`, `L = H²`, `u = M/r`, all from `Statics/Rule/Schwarzschild`).**
- `areal_sub_two_M`, `two_M_le_areal`: every sphere round a body of mass `M` on which the rule holds has areal radius `R = (M/u)·L` at least `2M`; `R − 2M = M·T²/u`, the key identity `H² − 2u = T²` again; equality exactly at `u = 2`, where `T = 0`: all bits, the horizon.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Not derived: the generalised second law is put in (debt below); the slope 2 pi/kappa rests on W and R (WAL-050, WAL-051, WAL-049); that the energy delivered is the mass gained is WAL-052; that a box's entropy is the same kind of count as.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.BekensteinBound

open Real

/-! ## A body is never smaller than its horizon -/

/-- `R − 2M = M·T²/u` for the sphere at strength `u`: the key identity `H² − 2u = T²`. -/
theorem areal_sub_two_M (M u : ℝ) (hu : u ≠ 0) :
    M / u * TopDown.Statics.Rule.Schwarzschild.Lr u - 2 * M = M * TopDown.Statics.Rule.Schwarzschild.Tr u ^ 2 / u := by
  have h := TopDown.Statics.Rule.Schwarzschild.Hr_sq_sub u
  unfold TopDown.Statics.Rule.Schwarzschild.Lr
  field_simp
  linear_combination M * h

/-- **Every level of the rule's one-body field has areal radius at least `2M`**, and exactly `2M`
only at `u = 2`, where the ticks are none (`T = 0`): the horizon. -/
theorem two_M_le_areal (M u : ℝ) (hM : 0 < M) (hu : 0 < u) :
    2 * M ≤ M / u * TopDown.Statics.Rule.Schwarzschild.Lr u ∧ (M / u * TopDown.Statics.Rule.Schwarzschild.Lr u = 2 * M ↔ TopDown.Statics.Rule.Schwarzschild.Tr u = 0) := by
  have h := areal_sub_two_M M u hu.ne'
  have hnn : 0 ≤ M * TopDown.Statics.Rule.Schwarzschild.Tr u ^ 2 / u := by positivity
  refine ⟨by linarith, ?_⟩
  constructor
  · intro he
    have h0 : M * TopDown.Statics.Rule.Schwarzschild.Tr u ^ 2 / u = 0 := by rw [← h, he]; ring
    rw [div_eq_zero_iff, or_iff_left hu.ne'] at h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hM.ne'
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h1
  · intro hT
    have : M * TopDown.Statics.Rule.Schwarzschild.Tr u ^ 2 / u = 0 := by rw [hT]; ring
    linarith

/-! ## The clock above the horizon is at most the pull times the length -/

/-- The ruler length from the horizon `r = M/2` up to the level `r`. -/
noncomputable def ell (M r : ℝ) : ℝ := r - M ^ 2 / (4 * r) + M * Real.log (2 * r / M)

theorem ell_at_wall (M : ℝ) (hM : M ≠ 0) : ell M (M / 2) = 0 := by
  unfold ell
  have h : 2 * (M / 2) / M = 1 := by field_simp
  rw [h, Real.log_one]
  field_simp
  ring

/-- Its slope is the ruler `(1 + M/(2r))²`. -/
theorem ell_deriv (M r : ℝ) (hM : 0 < M) (hr : 0 < r) :
    HasDerivAt (ell M) ((1 + M / (2 * r)) ^ 2) r := by
  have h2 : HasDerivAt (fun x : ℝ => M ^ 2 / 4 * x⁻¹) (M ^ 2 / 4 * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr.ne').const_mul (M ^ 2 / 4)
  have hlin : HasDerivAt (fun x : ℝ => 2 * x / M) (2 / M) r := by
    simpa using ((hasDerivAt_id r).const_mul 2).div_const M
  have hne : 2 * r / M ≠ 0 := by positivity
  have hlog := hlin.log hne
  have hall := ((hasDerivAt_id r).sub h2).add (hlog.const_mul M)
  convert hall using 1
  · funext x
    simp only [ell, Pi.add_apply, Pi.sub_apply, id]
    rw [div_eq_mul_inv (M ^ 2) (4 * x), mul_inv]
    ring
  · field_simp
    ring

/-- **The clock at ruler length `ℓ` above the horizon is at most `κℓ`**, `κ = 1/(4M)`, exactly. -/
theorem clock_le_pull_times_length (M r : ℝ) (hM : 0 < M) (hr : M / 2 ≤ r) :
    (2 * r - M) / (2 * r + M) ≤ ell M r / (4 * M) := by
  set g : ℝ → ℝ := fun x => ell M x / (4 * M) - (2 * x - M) / (2 * x + M) with hg
  set g' : ℝ → ℝ := fun x => (1 + M / (2 * x)) ^ 2 / (4 * M) - 4 * M / (2 * x + M) ^ 2
  have hd : ∀ x, 0 < x → HasDerivAt g (g' x) x := by
    intro x hx
    exact ((ell_deriv M x hM hx).div_const (4 * M)).sub
      (AreaOverFour.clock_slope M x (by positivity))
  have hpos : ∀ x, 0 < x → 0 ≤ g' x := by
    intro x hx
    have hfp := AreaOverFour.far_pull_eq M x hx.ne' (by positivity)
    have hle := (AreaOverFour.far_pull_greatest_at_wall M x hM hx).1
    have hL : 0 < (1 + M / (2 * x)) ^ 2 := by positivity
    have heq : 4 * M / (2 * x + M) ^ 2 = AreaOverFour.farPull M x * (1 + M / (2 * x)) ^ 2 := by
      rw [← hfp]; field_simp
    have : AreaOverFour.farPull M x * (1 + M / (2 * x)) ^ 2 ≤ 1 / (4 * M) * (1 + M / (2 * x)) ^ 2 :=
      mul_le_mul_of_nonneg_right hle hL.le
    simp only [g']
    rw [heq]
    have h4 : (1 + M / (2 * x)) ^ 2 / (4 * M) = 1 / (4 * M) * (1 + M / (2 * x)) ^ 2 := by ring
    linarith
  have hg0 : g (M / 2) = 0 := by
    simp only [hg, ell_at_wall M hM.ne']
    have : 2 * (M / 2) - M = 0 := by ring
    rw [this]; simp
  have key : 0 ≤ g r := by
    rcases hr.eq_or_lt with h | h
    · rw [← h, hg0]
    · have hM2 : 0 < M / 2 := by positivity
      have hgc : ContinuousOn g (Set.Icc (M / 2) r) := fun x hx =>
        (hd x (lt_of_lt_of_le hM2 hx.1)).continuousAt.continuousWithinAt
      have hgd : ∀ x ∈ Set.Ioo (M / 2) r, HasDerivAt g (g' x) x := fun x hx =>
        hd x (lt_trans hM2 hx.1)
      obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope g g' h hgc hgd
      have hc0 : 0 < c := lt_trans hM2 hc.1
      have hgc' := hpos c hc0
      rw [e, hg0, sub_zero] at hgc'
      have hden : 0 < r - M / 2 := by linarith
      exact (div_nonneg_iff.mp hgc').elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hden))
  simp only [hg] at key
  linarith

/-! ## Bekenstein's lowering, given the generalised second law -/

/-- **Bekenstein to first order.** GIVEN the generalised second law to first order (the box's
entropy `Sb` is at most what the horizon gains, its slope `2π/κ` times the energy `E·N` it gets),
a box of energy `E ≥ 0` let go at the level `r` held at most `2πEℓ`. The first-order hypothesis drops the positive term `4π(EN)²`, so it is a little stronger than the second law itself; `bekenstein_exact` takes the law as it is. -/
theorem bekenstein_first_order (M r E Sb : ℝ) (hM : 0 < M) (hr : M / 2 ≤ r) (hE : 0 ≤ E)
    (hgsl : Sb ≤ 2 * π / HorizonWays.pull M * (E * ((2 * r - M) / (2 * r + M)))) :
    Sb ≤ 2 * π * E * ell M r := by
  have hc := clock_le_pull_times_length M r hM hr
  have hk : 2 * π / HorizonWays.pull M = 8 * π * M := by
    unfold HorizonWays.pull; field_simp; ring
  rw [hk] at hgsl
  have h8 : 0 ≤ 8 * π * M * E := by positivity
  have := mul_le_mul_of_nonneg_left hc h8
  have he : 8 * π * M * E * (ell M r / (4 * M)) = 2 * π * E * ell M r := by
    field_simp; ring
  nlinarith [this, he]

/-- **Bekenstein with the area over four exactly.** GIVEN `Sb + 4πM² ≤ 4π(M + E·N)²` (the box
falls in and the horizon's entropy, its area over four, grows by at least the box's), the box held
at most `2πEℓ + 4π(EN)²`. -/
theorem bekenstein_exact (M r E Sb : ℝ) (hM : 0 < M) (hr : M / 2 ≤ r) (hE : 0 ≤ E)
    (hgsl : Sb + 4 * π * M ^ 2 ≤ 4 * π * (M + E * ((2 * r - M) / (2 * r + M))) ^ 2) :
    Sb ≤ 2 * π * E * ell M r + 4 * π * (E * ((2 * r - M) / (2 * r + M))) ^ 2 := by
  have hc := clock_le_pull_times_length M r hM hr
  have h8 : 0 ≤ 8 * π * M * E := by positivity
  have := mul_le_mul_of_nonneg_left hc h8
  have he : 8 * π * M * E * (ell M r / (4 * M)) = 2 * π * E * ell M r := by
    field_simp; ring
  nlinarith [this, he]

/-! ## The area form, the horizon, and a premise that is too strong -/

/-- **The area form**: with `2E ≤ R` (a body not smaller than its horizon), `2πER ≤ 4πR²/4`. -/
theorem spherical_from_bekenstein (E R : ℝ) (hE : 0 ≤ E) (h : 2 * E ≤ R) :
    2 * π * E * R ≤ 4 * π * R ^ 2 / 4 := by
  have hR : 0 ≤ R := by linarith
  have hp := pi_pos
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hp.le hR)]

/-- **The horizon meets both with equality**: `4πM² = 2π·M·(2M) = 4π(2M)²/4`. -/
theorem horizon_meets_both (M : ℝ) :
    4 * π * M ^ 2 = 2 * π * M * (2 * M) ∧ 4 * π * M ^ 2 = 4 * π * (2 * M) ^ 2 / 4 := by
  constructor <;> ring

/-- **"At most the horizon of the same mass" is strictly stronger than Bekenstein** wherever the
body is larger than its horizon: `4πM² < 2πMR` when `2M < R`. -/
theorem same_mass_is_stronger (M R : ℝ) (hM : 0 < M) (h : 2 * M < R) :
    4 * π * M ^ 2 < 2 * π * M * R := by
  have hp := pi_pos
  nlinarith [mul_lt_mul_of_pos_left h (mul_pos hp hM)]

end TopDown.Horizon.BekensteinBound
