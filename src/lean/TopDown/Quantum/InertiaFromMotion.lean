import TopDown.Quantum.SchrodingerRemainder
import TopDown.Body.MassOnNet

/-!
# Inertia from motion: `tan m` is the curvature of the phase in the wave number (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-026, QUA-080
**Shows:**
- Formalises top-down statements including phase_curvature, meanCos_hasDerivAt, meanCos_deriv_hasDerivAt, meanCos_zero, meanCos_abs_le, net_phase_curvature.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- QUA-080: narrowed 28 Nov (TopDown/Body/WeightInertiaUnique, proven; run 1326, computed; hostile read batch-read-h).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.InertiaFromMotion

open Real

/-- **The phase's curvature in the wave number.** For the law `cos E = cos m·C(k)` with
`|C| ≤ 1`, `C(0) = 1`, `C'(0) = 0`, `C''(0) = c''`, the root `E = arccos (cos m·C)` has a derivative
everywhere, and that derivative has the derivative `−c''/tan m` at `k = 0`. -/
theorem phase_curvature (m : ℝ) (hm0 : 0 < m) (hm1 : m < π / 2)
    (C C' : ℝ → ℝ) (c'' : ℝ) (hC : ∀ k, HasDerivAt C (C' k) k) (hC' : HasDerivAt C' c'' 0)
    (h0 : C 0 = 1) (h0' : C' 0 = 0) (hb : ∀ k, |C k| ≤ 1) :
    (∀ k, HasDerivAt (fun k => arccos (cos m * C k))
        (-(cos m * C' k) / √(1 - (cos m * C k) ^ 2)) k) ∧
    HasDerivAt (fun k => -(cos m * C' k) / √(1 - (cos m * C k) ^ 2)) (-c'' / tan m) 0 := by
  have hcos : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith, hm1⟩
  have hsin : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 (by linarith [pi_pos])
  have hcos1 : cos m < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [pi_pos]) hm0
    rwa [cos_zero] at this
  have hg : ∀ k, |cos m * C k| < 1 := fun k => by
    rw [abs_mul, abs_of_pos hcos]
    calc cos m * |C k| ≤ cos m * 1 := mul_le_mul_of_nonneg_left (hb k) hcos.le
      _ < 1 := by linarith
  have hpos : ∀ k, 0 < 1 - (cos m * C k) ^ 2 := fun k => by
    have := hg k
    have h2 : (cos m * C k) ^ 2 < 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (cos m * C k)]
    linarith
  refine ⟨fun k => ?_, ?_⟩
  · have hne1 : cos m * C k ≠ -1 := fun h => by have := hg k; rw [h] at this; norm_num at this
    have hne2 : cos m * C k ≠ 1 := fun h => by have := hg k; rw [h] at this; norm_num at this
    have := (hasDerivAt_arccos hne1 hne2).comp k ((hC k).const_mul (cos m))
    exact this.congr_deriv (by ring)
  · have hu : HasDerivAt (fun k => -(cos m * C' k)) (-(cos m * c'')) 0 :=
      (hC'.const_mul (cos m)).neg
    have hin : HasDerivAt (fun k => 1 - (cos m * C k) ^ 2)
        (-((2 : ℕ) * (cos m * C 0) ^ (2 - 1) * (cos m * C' 0))) 0 :=
      (((hC 0).const_mul (cos m)).pow 2).const_sub 1
    have hv := hin.sqrt (hpos 0).ne'
    have hv0 : √(1 - (cos m * C 0) ^ 2) ≠ 0 := (sqrt_pos.mpr (hpos 0)).ne'
    have := hu.div hv hv0
    convert this using 1
    have hs : √(1 - (cos m * C 0) ^ 2) = sin m := by
      rw [h0, mul_one, ← sin_sq]; exact sqrt_sq hsin.le
    rw [hs, h0', tan_eq_sin_div_cos]
    field_simp
    ring

/-- The parent's `C`: the mean over the lines of `cos(a_i·k)`. -/
noncomputable def meanCos {ι : Type*} [Fintype ι] (a : ι → ℝ) (k : ℝ) : ℝ :=
  (∑ i, cos (a i * k)) / Fintype.card ι

theorem meanCos_hasDerivAt {ι : Type*} [Fintype ι] (a : ι → ℝ) (k : ℝ) :
    HasDerivAt (meanCos a) (-(∑ i, a i * sin (a i * k)) / Fintype.card ι) k := by
  unfold meanCos
  have h : HasDerivAt (fun k => ∑ i, cos (a i * k)) (∑ i, -(a i * sin (a i * k))) k := by
    have := HasDerivAt.sum (u := Finset.univ) (A := fun i k => cos (a i * k))
      (A' := fun i => -(a i * sin (a i * k))) (x := k) (fun i _ => by
        have := ((hasDerivAt_id k).const_mul (a i)).cos
        convert this using 1 <;> simp [mul_comm])
    convert this using 1
    funext y; simp
  convert h.div_const (Fintype.card ι : ℝ) using 1
  rw [Finset.sum_neg_distrib]

theorem meanCos_deriv_hasDerivAt {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    HasDerivAt (fun k => -(∑ i, a i * sin (a i * k)) / Fintype.card ι)
      (-(∑ i, a i ^ 2) / Fintype.card ι) 0 := by
  have h : HasDerivAt (fun k => ∑ i, a i * sin (a i * k)) (∑ i, a i ^ 2) 0 := by
    have := HasDerivAt.sum (u := Finset.univ) (A := fun i k => a i * sin (a i * k))
      (A' := fun i => a i ^ 2) (x := 0) (fun i _ => by
        have := (((hasDerivAt_id (0 : ℝ)).const_mul (a i)).sin).const_mul (a i)
        exact this.congr_deriv (by simp only [id, mul_zero, cos_zero]; ring))
    convert this using 1
    funext y; simp
  exact h.neg.div_const _

theorem meanCos_zero {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) : meanCos a 0 = 1 := by
  unfold meanCos
  simp

theorem meanCos_abs_le {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (k : ℝ) :
    |meanCos a k| ≤ 1 := by
  unfold meanCos
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [abs_div, abs_of_pos hn, div_le_one hn]
  calc |∑ i, cos (a i * k)| ≤ ∑ i, |cos (a i * k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => abs_cos_le_one _
    _ = Fintype.card ι := by simp

/-- **On a net.** With `C` the mean over the lines of `cos(a_i·k)`, the phase a tick
`E(k) = arccos (cos m·C(k))` has `E''(0) = c₂/tan m`, `c₂` the mean of `a_i²`. -/
theorem net_phase_curvature {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ)
    (m : ℝ) (hm0 : 0 < m) (hm1 : m < π / 2) :
    arccos (cos m * meanCos a 0) = m ∧
    deriv (fun k => arccos (cos m * meanCos a k)) 0 = 0 ∧
    deriv (deriv (fun k => arccos (cos m * meanCos a k))) 0
      = ((∑ i, a i ^ 2) / Fintype.card ι) / tan m := by
  obtain ⟨h1, h2⟩ := phase_curvature m hm0 hm1 (meanCos a)
    (fun k => -(∑ i, a i * sin (a i * k)) / Fintype.card ι) (-(∑ i, a i ^ 2) / Fintype.card ι)
    (meanCos_hasDerivAt a) (meanCos_deriv_hasDerivAt a) (meanCos_zero a) (by simp)
    (meanCos_abs_le a)
  have hd : deriv (fun k => arccos (cos m * meanCos a k))
      = fun k => -(cos m * (-(∑ i, a i * sin (a i * k)) / Fintype.card ι))
          / √(1 - (cos m * meanCos a k) ^ 2) := funext fun k => (h1 k).deriv
  refine ⟨?_, ?_, ?_⟩
  · rw [meanCos_zero, mul_one]
    exact arccos_cos hm0.le (by linarith [pi_pos])
  · rw [hd]; simp
  · rw [hd, h2.deriv]; ring

/-- **On one line** (`C = cos k`): `E''(0) = 1/tan m`. -/
theorem line_phase_curvature (m : ℝ) (hm0 : 0 < m) (hm1 : m < π / 2) :
    deriv (deriv (fun k => arccos (cos m * cos k))) 0 = 1 / tan m := by
  have := (net_phase_curvature (ι := Unit) (fun _ => 1) m hm0 hm1).2.2
  simp only [meanCos, one_mul, Finset.univ_unique, Finset.sum_singleton, Fintype.card_unit,
    Nat.cast_one, div_one, one_pow] at this
  exact this

/-- **The inertial mass from motion.** The curvature of the phase is the net's number over
`motion_exact`'s mass at no field, `M = sin 2m/(2 cos² m)`, which is `tan m` (`inertial_mass`). -/
theorem net_inertial_mass {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ)
    (m : ℝ) (hm0 : 0 < m) (hm1 : m < π / 2) :
    deriv (deriv (fun k => arccos (cos m * meanCos a k))) 0
      = ((∑ i, a i ^ 2) / Fintype.card ι) / (sin (2 * m) / (2 * cos m ^ 2)) := by
  rw [(net_phase_curvature a m hm0 hm1).2.2,
    SchrodingerRemainder.inertial_mass m (cos_pos_of_mem_Ioo ⟨by linarith, hm1⟩).ne']

/-- **The join to `motion_exact`.** On the root `E = arccos (cos m·C)` with `|C| ≤ 1`, the
hypotheses of `DiracInField.motion_exact` hold at no field (`θ = 0`, `μ = E_r = m`, `r = C`) with
nothing more assumed, and it gives `sin (E − m)·sin (E + m) = cos² m·(1 − C²)`. -/
theorem join_motion_exact (m C : ℝ) (hb : |C| ≤ 1) :
    sin (arccos (cos m * C) - m) * sin (arccos (cos m * C) + m) = cos m ^ 2 * (1 - C ^ 2) := by
  have hx : |cos m * C| ≤ 1 := by
    rw [abs_mul]
    calc |cos m| * |C| ≤ 1 * 1 :=
          mul_le_mul (abs_cos_le_one m) hb (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hE : sin (arccos (cos m * C)) ^ 2 = cos 0 ^ 2 * (1 - cos m ^ 2 * C ^ 2) := by
    rw [sin_sq, cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2, cos_zero]; ring
  have hr : sin m = cos 0 * sin m := by rw [cos_zero, one_mul]
  have := DiracInField.motion_exact (arccos (cos m * C)) m 0 m C hE hr
  rw [this, cos_zero]; ring

end TopDown.Quantum.InertiaFromMotion
