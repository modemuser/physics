import TopDown.Quantum.NewtonOnSites
import TopDown.Dynamics.Body.DwellFlip
import TopDown.Dynamics.Coupling.ForcedSource

/-!
# The mass angle knot, cut: one law, two ways of writing it (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-079, QUA-080, WAL-111
**Shows:**
- `traceA_law`, `traceB_law`: both are `1 − 2·(S² cos² k + c² sin² k)` (`lawSq`), with light `c = cos θ` in both, and the rest sine `S = cos θ·sin μ` in A, `S = sin μ` in B. One family.
- `A_is_B`: step A with the mass angle `μ_A` and step B with `sin μ_B = cos θ·sin μ_A` have the same half trace at every `k`. So A and B are one step written two ways (the same phases; a change of the mass angle, not of the law).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- QUA-080: narrowed 28 Nov (TopDown/Body/WeightInertiaUnique, proven; run 1326, computed; hostile read batch-read-h).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.MassAngleKnot

open Real

/-- Half trace of two steps of A along a line (`DwellFlip.dwell3_axis`). -/
noncomputable def traceA (μ θ k : ℝ) : ℝ := 1 - 2 * cos θ ^ 2 * (1 - (cos μ * cos k) ^ 2)

/-- Half trace of two ticks of B (`ForcedSource.two_angle_dispersion`). -/
noncomputable def traceB (μ θ k : ℝ) : ℝ :=
  cos (μ + θ) * cos (μ - θ) * cos (2 * k) - sin (μ + θ) * sin (μ - θ)

/-- The one law: `sin² E = S² cos² k + c² sin² k`, with `S` the rest sine and `c` light's speed. -/
noncomputable def lawSq (S c k : ℝ) : ℝ := S ^ 2 * cos k ^ 2 + c ^ 2 * sin k ^ 2

theorem traceB_law (μ θ k : ℝ) : traceB μ θ k = 1 - 2 * lawSq (sin μ) (cos θ) k := by
  have h := TopDown.Dynamics.Coupling.ForcedSource.two_angle_dispersion μ θ k
  unfold traceB lawSq; linarith

theorem traceA_law (μ θ k : ℝ) : traceA μ θ k = 1 - 2 * lawSq (cos θ * sin μ) (cos θ) k := by
  unfold traceA lawSq
  have h1 := sin_sq_add_cos_sq μ
  have h2 := sin_sq_add_cos_sq k
  have e : sin μ ^ 2 = 1 - cos μ ^ 2 := by linarith
  have e2 : sin k ^ 2 = 1 - cos k ^ 2 := by linarith
  simp only [mul_pow]; rw [e, e2]; ring

/-- **A and B are one step.** A with `μ_A`, B with `sin μ_B = cos θ·sin μ_A`: equal half traces. -/
theorem A_is_B (μA μB θ k : ℝ) (h : sin μB = cos θ * sin μA) : traceB μB θ k = traceA μA θ k := by
  rw [traceB_law, traceA_law, h]

/-- The law fixes the squares of the rest sine and of light's speed. -/
theorem law_determines (S c S' c' : ℝ) (h : ∀ k, lawSq S c k = lawSq S' c' k) :
    S ^ 2 = S' ^ 2 ∧ c ^ 2 = c' ^ 2 := by
  have h0 := h 0
  have h1 := h (π / 2)
  simp [lawSq] at h0 h1
  exact ⟨h0, h1⟩

/-- At no field (`S = sin m`, `c = 1`): `cos 2E = 2 (cos m cos k)² − 1`, i.e. `cos E = cos m cos k`. -/
theorem free_law (m k : ℝ) : 1 - 2 * lawSq (sin m) 1 k = 2 * (cos m * cos k) ^ 2 - 1 := by
  unfold lawSq
  have h1 := sin_sq_add_cos_sq m
  have h2 := sin_sq_add_cos_sq k
  have e : sin m ^ 2 = 1 - cos m ^ 2 := by linarith
  have e2 : sin k ^ 2 = 1 - cos k ^ 2 := by linarith
  rw [e, e2]; ring

/-- Without mass: `sin² E = c² sin² k`, light at `c`. -/
theorem light_law (c k : ℝ) : lawSq 0 c k = (c * sin k) ^ 2 := by unfold lawSq; ring

/-- B's rest phase is `μ` exactly, whatever the ruler angle. -/
theorem restB (μ θ : ℝ) : traceB μ θ 0 = cos (2 * μ) := by
  unfold traceB
  rw [mul_zero, cos_zero, mul_one, ← cos_add]; ring_nf

lemma sin_eq_of_sq {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) (hy : 0 ≤ y) (hy' : y ≤ π / 2)
    (h : sin x ^ 2 = sin y ^ 2) : x = y := by
  have sx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
  have sy : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy (by linarith [pi_pos])
  have : sin x = sin y := by
    have := (sq_eq_sq₀ sx sy).1 h; exact this
  exact injOn_sin ⟨by linarith [pi_pos], hx'⟩ ⟨by linarith [pi_pos], hy'⟩ this

/-- **B is forced.** With rest phase `m N` and light `N/L` asked of B's law at every `k`, and the
mass angle in the first quarter turn, the mass angle is `m N` and `cos² θ = (N/L)²`. -/
theorem forced_B (μ θ mN c : ℝ) (hμ : 0 ≤ μ) (hμ' : μ ≤ π / 2) (hm : 0 ≤ mN) (hm' : mN ≤ π / 2)
    (h : ∀ k, traceB μ θ k = 1 - 2 * lawSq (sin mN) c k) :
    μ = mN ∧ cos θ ^ 2 = c ^ 2 := by
  have h' : ∀ k, lawSq (sin μ) (cos θ) k = lawSq (sin mN) c k := by
    intro k; have := h k; rw [traceB_law] at this; linarith
  obtain ⟨a, b⟩ := law_determines _ _ _ _ h'
  exact ⟨sin_eq_of_sq hμ hμ' hm hm' a, b⟩

/-- **What A must have.** The same requirements on A's law give `cos² θ = (N/L)²` and
`(cos θ·sin μ)² = sin²(m N)`. -/
theorem forced_A (μ θ mN c : ℝ) (h : ∀ k, traceA μ θ k = 1 - 2 * lawSq (sin mN) c k) :
    (cos θ * sin μ) ^ 2 = sin mN ^ 2 ∧ cos θ ^ 2 = c ^ 2 := by
  have h' : ∀ k, lawSq (cos θ * sin μ) (cos θ) k = lawSq (sin mN) c k := by
    intro k; have := h k; rw [traceA_law] at this; linarith
  exact law_determines _ _ _ _ h'

/-- **Newton's weight, exactly.** The forced rest phase `m·N(U)` has slope `−m` at no field. -/
theorem forced_weight (m : ℝ) :
    HasDerivAt (fun U : ℝ => m * ((1 - U / 2) / (1 + U / 2))) (-m) 0 := by
  have hid : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
  have hp : HasDerivAt (fun u : ℝ => 1 + u / 2) (1 / 2) 0 := hid.const_add 1
  have hq : HasDerivAt (fun u : ℝ => 1 - u / 2) (-(1 / 2)) 0 := hid.const_sub 1
  have hN := (hq.div hp (by norm_num)).const_mul m
  convert hN using 1
  norm_num

/-- The paper's rest sine `(N/L)·sin(m L)` has slope `m cos m − 2 sin m` at no field. -/
theorem paper_rest_sine_slope (m : ℝ) :
    HasDerivAt (TopDown.Quantum.NewtonOnSites.restSin m) (m * cos m - 2 * sin m) 0 := by
  have hid : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
  have hp : HasDerivAt (fun u : ℝ => 1 + u / 2) (1 / 2) 0 := hid.const_add 1
  have hq : HasDerivAt (fun u : ℝ => 1 - u / 2) (-(1 / 2)) 0 := hid.const_sub 1
  have hg := hq.div (hp.pow 3) (by norm_num)
  have hin : HasDerivAt (fun u : ℝ => m * (1 + u / 2) ^ 2) (m * (2 * (1 + (0 : ℝ) / 2) ^ 1 * (1 / 2))) 0 := by
    have := (hp.pow 2).const_mul m
    simpa using this
  have hsin := (hasDerivAt_sin (m * (1 + (0 : ℝ) / 2) ^ 2)).comp 0 hin
  have hf := hg.mul hsin
  convert hf using 1
  · funext U
    simp only [TopDown.Quantum.NewtonOnSites.restSin, Pi.mul_apply, Pi.div_apply, Pi.pow_apply,
      Function.comp_apply]
  · norm_num
    ring

/-- **The paper's weight.** Its rest phase `arcsin((N/L) sin(m L))` has slope `m − 2 tan m`. -/
theorem paper_rest_slope (m : ℝ) (h0 : 0 < m) (h1 : m < π / 2) :
    HasDerivAt (fun U => arcsin (TopDown.Quantum.NewtonOnSites.restSin m U)) (m - 2 * tan m) 0 := by
  have r0 : TopDown.Quantum.NewtonOnSites.restSin m 0 = sin m := by simp [TopDown.Quantum.NewtonOnSites.restSin]
  have cpos : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have spos : 0 < sin m := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have s1 : sin m < 1 := by
    have := sin_sq_add_cos_sq m; nlinarith
  have harc : HasDerivAt arcsin (1 / sqrt (1 - (TopDown.Quantum.NewtonOnSites.restSin m 0) ^ 2))
      (TopDown.Quantum.NewtonOnSites.restSin m 0) := by
    rw [r0]; exact hasDerivAt_arcsin (by linarith) (ne_of_lt s1)
  have ha := harc.comp 0 (paper_rest_sine_slope m)
  refine ha.congr_deriv ?_
  rw [r0]
  have e : sqrt (1 - sin m ^ 2) = cos m := by
    rw [← cos_sq']; exact sqrt_sq cpos.le
  rw [e, tan_eq_sin_div_cos]
  field_simp

/-- For `0 < m < π/2` the paper's slope `m − 2 tan m` is strictly below Newton's `−m`. -/
theorem paper_weight (m : ℝ) (h0 : 0 < m) (h1 : m < π / 2) : m - 2 * tan m < -m := by
  have := lt_tan h0 h1; linarith

/-- **The clash.** Weight `m` (rest phase `m N`) and inertia `tan m` (free law) differ. -/
theorem equal_fall_clash (m : ℝ) (h0 : 0 < m) (h1 : m < π / 2) : m < tan m := lt_tan h0 h1

/-- Below no field there is no ruler angle: `N/L > 1` for `−2 < U < 0`. -/
theorem no_ruler_angle_below (U : ℝ) (h0 : -2 < U) (h1 : U < 0) :
    1 < (1 - U / 2) / (1 + U / 2) ^ 3 := by
  have p : 0 < 1 + U / 2 := by linarith
  rw [lt_div_iff₀ (by positivity)]
  set v := U / 2 with hv
  have v0 : v < 0 := by rw [hv]; linarith
  have v1 : -1 < v := by rw [hv]; linarith
  nlinarith [mul_pos (neg_pos.2 v0) (by nlinarith : (0:ℝ) < 4 + 3 * v + v ^ 2)]

/-- **The ruler angle grows like a root.** Any `θ` with `cos θ = N/L` has `θ² ≥ 2U` on
`0 ≤ U ≤ 1/2`: in A and in B alike. -/
theorem ruler_angle_root (θ U : ℝ) (h0 : 0 ≤ U) (h1 : U ≤ 1 / 2)
    (h : cos θ = (1 - U / 2) / (1 + U / 2) ^ 3) : 2 * U ≤ θ ^ 2 := by
  have hc := one_sub_sq_div_two_le_cos (x := θ)
  have p : 0 < 1 + U / 2 := by linarith
  have key : (1 - U / 2) / (1 + U / 2) ^ 3 ≤ 1 - U := by
    rw [div_le_iff₀ (by positivity)]
    set v := U / 2 with hv
    have v0 : 0 ≤ v := by rw [hv]; linarith
    have v1 : v ≤ 1 / 4 := by rw [hv]; linarith
    have e : U = 2 * v := by rw [hv]; ring
    rw [e]
    nlinarith [mul_nonneg v0 (by nlinarith : (0:ℝ) ≤ 2 - 3 * v - 5 * v ^ 2 - 2 * v ^ 3)]
  linarith

/-- The law needs only `(N/L)²`, smooth through no field, slope `−4` there. -/
theorem ruler_sq_slope :
    HasDerivAt (fun U : ℝ => ((1 - U / 2) / (1 + U / 2) ^ 3) ^ 2) (-4) 0 := by
  have hid : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
  have hp : HasDerivAt (fun u : ℝ => 1 + u / 2) (1 / 2) 0 := hid.const_add 1
  have hq : HasDerivAt (fun u : ℝ => 1 - u / 2) (-(1 / 2)) 0 := hid.const_sub 1
  have hg := (hq.div (hp.pow 3) (by norm_num)).pow 2
  convert hg using 1
  norm_num

end TopDown.Body.MassAngleKnot
