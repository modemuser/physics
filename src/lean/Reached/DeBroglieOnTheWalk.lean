import Mathlib
import Physics.SpaceTime.WalkOnLinksLaw
import Physics.SpaceTime.DispersionFromRule
import Physics.SpaceTime.WaveEquationOnLinks
import Reached.TargetsAttachFirst
import Reached.SpecialRelativity

/-!
# De Broglie momentum-velocity relation on the model's walk

**Records:** CRY-743
**Shows:**
- On a coordinate line (`b = c = 0`), the model's walk dispersion `cos ω = F a 0 0 ν = cos ν cos a` (`WalkOnLinksLaw.F`, `Targets target First.ωT`) with half-angle `a = kx / 2` and time momentum `ν` satisfies the exact lattice de Broglie momentum-velocity relation and its continuum scaling limit:
- `de_broglie_wave_obeys_rule`: the travelling wave `cos(ω t - 2 a x₀ + ν T)` solves `DispersionFromRule.Rule` for `ω = ωT ν a` (wave number `k = 2 a`).
- `de_broglie_hasDerivAt`: for `0 < ν < π / 2` and `|a| < π / 2`, `0 < sin (ωT ν a)` and `HasDerivAt (fun x => ωT ν x) (cos ν * sin a / sin (ωT ν a)) a`, matching `Targets target First.v g lat ν a` (in `(ω; a)` units where light speed is `c = 1`, or `1/2` cube side per tick in `k = 2 a`).
- `de_broglie_lattice_identities`: with `v := deriv (fun x => ωT ν x) a` (the group velocity `∂ωT/∂a`, not a separate definition), `1 - v² = sin² ν / sin² ω` and `tan ν · (v / √(1 - v²)) = sin a` identically on the lattice (lattice momentum `sin a`, lattice mass `tan ν`, Lorentz factor `γ = (1 - v²)^(-1/2)`).
- `de_broglie_scaling_limit`: for any `m > 0` and `p : ℝ`, under `(ν, a) = (ε m, ε p)` as `ε → 0⁺`, `∂ωT/∂a → v := p / √(m² + p²)`, `ωT(ε m, ε p) / ε → E := √(m² + p²)`, `tan(ε m) / ε → m`, `sin(ε p) / ε → p`, with `m · (v / √(1 - v²)) = p` (`p = γ m v`) and `v · E = p` (`v_g ω = p`).
**Does not show:**
- That the walk's 8×8 coin matrix produces `cos ω = F` (`WalkOnLinksLaw` NOT-shown list); off-axis 3D directions (`b ≠ 0` or `c ≠ 0`); Planck's constant `ℏ` (set to `1` in radian units per tick/link, `CRY-101`); that `ν` is a body's rest mass and `a` is momentum (readings).
- `h1`, `h2` (`0 < ν < π / 2`) and `h3`, `h4` (`0 < a < π / 2`): principal branch domain for the coordinate-line walk frequency `ωT ν a`.
- Readings (not used in proofs): `ν` as rest mass, `a = kx / 2` as momentum in `(ω; a)` units (`c = 1`, vs `c = 1/2` cube side per tick in `k = 2a`, distinct from `KinematicsOnTheWalk.c = √3/2`), and the tick `t` as coordinate time.
**Rests on:** none (mathematics only)
-/

namespace Reached.DeBroglieOnTheWalk

open Real Filter Topology
open Physics.SpaceTime.WalkOnLinksLaw
open Physics.SpaceTime.DispersionFromRule
open Physics.SpaceTime.WaveEquationOnLinks
open Reached.TargetsAttachFirst
open Reached.SpecialRelativity
open Physics.SpaceTime.Core

lemma cos_ωT (ν a : ℝ) : Real.cos (ωT ν a) = F a 0 0 ν := by
  unfold ωT
  rw [F_line]
  apply Real.cos_arccos
  · nlinarith [Real.neg_one_le_cos ν, Real.cos_le_one ν, Real.neg_one_le_cos a, Real.cos_le_one a]
  · nlinarith [Real.neg_one_le_cos ν, Real.cos_le_one ν, Real.neg_one_le_cos a, Real.cos_le_one a]

/-- The coordinate-line travelling plane wave with wave number `k = 2a` and frequency `ωT ν a`
solves the tower's `DispersionFromRule.Rule`. -/
theorem de_broglie_wave_obeys_rule (ν a : ℝ) :
    Real.cos (ωT ν a) = F a 0 0 ν ∧
    Rule (fun t v => Real.cos (ωT ν a * (t : ℝ) - 2 * a * xx v 0 + ν * Tt v)) := by
  refine ⟨cos_ωT ν a, ?_⟩
  have hcos : Real.cos (ωT ν a) = FP (Pw a 0 0 ν) := by
    rw [cos_ωT, FP_Pw]
  have hr := travelling_obeys_rule (Pw a 0 0 ν) (ωT ν a) hcos
  have hphase : ∀ v : Fin 4 → ℤ,
      ∑ i : Fin 4, Pw a 0 0 ν i * (v i : ℝ) = 2 * a * xx v 0 - ν * Tt v := by
    intro v
    have hpw : ∀ i, Pw a 0 0 ν i = Pk ![2 * a, 0, 0] ν i := fun i => by rw [Pw_eq]; simp
    simp_rw [hpw]
    rw [phase_identity]
    unfold dot
    simp [Fin.sum_univ_three]
  have hfun : (fun (t : ℤ) (v : Fin 4 → ℤ) => Real.cos (ωT ν a * (t : ℝ) - 2 * a * xx v 0 + ν * Tt v)) =
      (fun (t : ℤ) (v : Fin 4 → ℤ) => Real.cos (ωT ν a * (t : ℝ) - ∑ i : Fin 4, Pw a 0 0 ν i * (v i : ℝ))) := by
    funext t v
    rw [hphase v]
    ring_nf
  rw [hfun]
  exact hr

/-- Group velocity `∂ωT/∂a` on the coordinate line for `0 < ν < π / 2` and `|a| < π / 2`. -/
theorem de_broglie_hasDerivAt (ν a : ℝ) (hν1 : 0 < ν) (hν2 : ν < Real.pi / 2)
    (ha : |a| < Real.pi / 2) :
    0 < Real.sin (ωT ν a) ∧
    HasDerivAt (fun x => ωT ν x) (Real.cos ν * Real.sin a / Real.sin (ωT ν a)) a ∧
    Real.cos ν * Real.sin a / Real.sin (ωT ν a) = v_g_lat ν a := by
  have hcosν_pos : 0 < Real.cos ν :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hν2⟩
  have hcosν_lt : Real.cos ν < 1 := by
    simpa [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hν1
  have hcosa_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo (abs_lt.mp ha)
  have hcosa_le : Real.cos a ≤ 1 := Real.cos_le_one a
  have hprod_pos : 0 < Real.cos ν * Real.cos a := mul_pos hcosν_pos hcosa_pos
  have hprod_lt : Real.cos ν * Real.cos a < 1 := by nlinarith
  have hsin_sq : Real.sin (ωT ν a) ^ 2 = 1 - (Real.cos ν * Real.cos a) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (ωT ν a)
    rw [cos_ωT, F_line] at h1
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (ωT ν a) := by
    unfold ωT
    exact Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hsin_sq_pos : 0 < Real.sin (ωT ν a) ^ 2 := by
    rw [hsin_sq]
    nlinarith
  have hsin_pos : 0 < Real.sin (ωT ν a) :=
    lt_of_le_of_ne hsin_nonneg (fun h => by rw [← h] at hsin_sq_pos; norm_num at hsin_sq_pos)
  have hsqrt : Real.sqrt (1 - (Real.cos ν * Real.cos a) ^ 2) = Real.sin (ωT ν a) := by
    rw [← hsin_sq, Real.sqrt_sq hsin_nonneg]
  have harc := Real.hasDerivAt_arccos (by linarith : Real.cos ν * Real.cos a ≠ -1) hprod_lt.ne
  have hin : HasDerivAt (fun x => Real.cos ν * Real.cos x) (Real.cos ν * (-Real.sin a * 1)) a :=
    ((hasDerivAt_id a).cos).const_mul (Real.cos ν)
  have hcomp := harc.comp a hin
  change HasDerivAt (fun x => Real.arccos (Real.cos ν * Real.cos x)) _ a at hcomp
  have hfun : (fun x => Real.arccos (Real.cos ν * Real.cos x)) = (fun x => ωT ν x) := by
    funext x; unfold ωT; rw [F_line]
  rw [hfun, hsqrt] at hcomp
  have hder : HasDerivAt (fun x => ωT ν x) (Real.cos ν * Real.sin a / Real.sin (ωT ν a)) a := by
    convert hcomp using 1
    ring
  refine ⟨hsin_pos, hder, ?_⟩
  rw [sin_ωT]
  unfold v_g_lat
  rfl

/-- Exact lattice de Broglie relations in terms of the derivative `v = ∂ωT/∂a`. -/
theorem de_broglie_lattice_identities (ν a : ℝ) (hν1 : 0 < ν) (hν2 : ν < Real.pi / 2)
    (ha : |a| < Real.pi / 2) :
    let ω := ωT ν a
    1 - deriv (fun x => ωT ν x) a ^ 2 = Real.sin ν ^ 2 / Real.sin ω ^ 2 ∧
    Real.tan ν * (deriv (fun x => ωT ν x) a /
      Real.sqrt (1 - deriv (fun x => ωT ν x) a ^ 2)) = Real.sin a := by
  obtain ⟨hsin_pos, hder, _⟩ := de_broglie_hasDerivAt ν a hν1 hν2 ha
  have hv : deriv (fun x => ωT ν x) a = Real.cos ν * Real.sin a / Real.sin (ωT ν a) := hder.deriv
  have hsin_sq : Real.sin (ωT ν a) ^ 2 = 1 - (Real.cos ν * Real.cos a) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (ωT ν a)
    rw [cos_ωT, F_line] at h1
    linarith
  have hnum : Real.sin (ωT ν a) ^ 2 - (Real.cos ν * Real.sin a) ^ 2 = Real.sin ν ^ 2 := by
    rw [hsin_sq]
    nlinarith [Real.sin_sq_add_cos_sq ν, Real.sin_sq_add_cos_sq a]
  have h1v : 1 - deriv (fun x => ωT ν x) a ^ 2 = Real.sin ν ^ 2 / Real.sin (ωT ν a) ^ 2 := by
    rw [hv, div_pow, one_sub_div (sq_pos_of_pos hsin_pos).ne', hnum]
  have hsinν_pos : 0 < Real.sin ν :=
    Real.sin_pos_of_pos_of_lt_pi hν1 (by linarith [Real.pi_pos])
  have hcosν_pos : 0 < Real.cos ν :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hν2⟩
  have hsqrt : Real.sqrt (1 - deriv (fun x => ωT ν x) a ^ 2) =
      Real.sin ν / Real.sin (ωT ν a) := by
    rw [h1v, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hsinν_pos.le, Real.sqrt_sq hsin_pos.le]
  refine ⟨h1v, ?_⟩
  rw [hsqrt, hv, Real.tan_eq_sin_div_cos]
  field_simp [hcosν_pos.ne', hsinν_pos.ne', hsin_pos.ne']

/-- Continuum scaling limit `(ν, a) = (ε m, ε p)` as `ε → 0⁺`. -/
theorem de_broglie_scaling_limit (m p : ℝ) (hm : 0 < m) :
    let v := p / Real.sqrt (m ^ 2 + p ^ 2)
    let E := Real.sqrt (m ^ 2 + p ^ 2)
    Tendsto (fun ε : ℝ => deriv (fun x => ωT (ε * m) x) (ε * p)) (𝓝[>] 0) (𝓝 v) ∧
    Tendsto (fun ε : ℝ => ωT (ε * m) (ε * p) / ε) (𝓝[>] 0) (𝓝 E) ∧
    Tendsto (fun ε : ℝ => Real.tan (ε * m) / ε) (𝓝[>] 0) (𝓝 m) ∧
    Tendsto (fun ε : ℝ => Real.sin (ε * p) / ε) (𝓝[>] 0) (𝓝 p) ∧
    m * (v / Real.sqrt (1 - v ^ 2)) = p ∧
    v * E = p := by
  intro v E
  have hsin_slope : ∀ q : ℝ, Tendsto (fun ε : ℝ => Real.sin (ε * q) / ε) (𝓝[>] 0) (𝓝 q) := by
    intro q
    have hd : HasDerivAt (fun ε : ℝ => Real.sin (ε * q)) q 0 := by
      simpa [zero_mul, Real.cos_zero] using ((hasDerivAt_id (0 : ℝ)).mul_const q).sin
    exact hd.tendsto_slope_zero_right.congr fun ε => by simp [div_eq_inv_mul]
  have hcos_lim : ∀ q : ℝ, Tendsto (fun ε : ℝ => Real.cos (ε * q)) (𝓝[>] 0) (𝓝 1) := by
    intro q
    have hc : Continuous (fun ε : ℝ => Real.cos (ε * q)) :=
      Real.continuous_cos.comp (continuous_id.mul continuous_const)
    simpa [zero_mul, Real.cos_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hδ_pos : 0 < min ((Real.pi / 2) / m) ((Real.pi / 2) / (|p| + 1)) :=
    lt_min (div_pos Real.pi_div_two_pos hm) (div_pos Real.pi_div_two_pos (by positivity))
  have hsmall : ∀ ε ∈ Set.Ioo (0 : ℝ) (min ((Real.pi / 2) / m) ((Real.pi / 2) / (|p| + 1))),
      0 < ε * m ∧ ε * m < Real.pi / 2 ∧ |ε * p| < Real.pi / 2 := by
    intro ε ⟨hε0, hε1⟩
    have hεm : ε * m < Real.pi / 2 := by
      have h1 : ε < (Real.pi / 2) / m := lt_of_lt_of_le hε1 (min_le_left _ _)
      exact (lt_div_iff₀ hm).mp h1
    have hεp : |ε * p| < Real.pi / 2 := by
      have h1 : ε < (Real.pi / 2) / (|p| + 1) := lt_of_lt_of_le hε1 (min_le_right _ _)
      have h2 : ε * (|p| + 1) < Real.pi / 2 := (lt_div_iff₀ (by positivity)).mp h1
      rw [abs_mul, abs_of_pos hε0]
      nlinarith
    exact ⟨mul_pos hε0 hm, hεm, hεp⟩
  have hvg : Tendsto (fun ε : ℝ => deriv (fun x => ωT (ε * m) x) (ε * p)) (𝓝[>] 0) (𝓝 v) := by
    have htc := (tower_clock.2 m p hm).1
    refine htc.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
    obtain ⟨h1, h2, h3⟩ := hsmall ε hε
    obtain ⟨_, hder, hvg_eq⟩ := de_broglie_hasDerivAt (ε * m) (ε * p) h1 h2 h3
    rw [← hvg_eq, hder.deriv]
  have hmp_pos : 0 < m ^ 2 + p ^ 2 := by positivity
  have hE_pos : 0 < E := Real.sqrt_pos.mpr hmp_pos
  have hsin_ω_div :
      Tendsto (fun ε : ℝ => Real.sin (ωT (ε * m) (ε * p)) / ε) (𝓝[>] 0) (𝓝 E) := by
    have hdisp :
        Tendsto (fun ε : ℝ => dispSq (ε * p) (ε * m) / ε ^ 2) (𝓝[>] 0) (𝓝 (m ^ 2 + p ^ 2)) := by
      have h1 := ((hsin_slope p).pow 2).add (((hcos_lim p).pow 2).mul ((hsin_slope m).pow 2))
      rw [one_pow, one_mul, add_comm] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      unfold dispSq
      field_simp [hε.ne']
    refine hdisp.sqrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [sin_ωT]
    have hnn : 0 ≤ dispSq (ε * p) (ε * m) := by unfold dispSq; positivity
    rw [Real.sqrt_div hnn, Real.sqrt_sq hε.le]
  have hω_lim : Tendsto (fun ε : ℝ => ωT (ε * m) (ε * p)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => ωT (ε * m) (ε * p)) := by
      have : (fun ε : ℝ => ωT (ε * m) (ε * p)) =
          (fun ε : ℝ => Real.arccos (Real.cos (ε * m) * Real.cos (ε * p))) := by
        funext ε; unfold ωT; rw [F_line]
      rw [this]
      exact Real.continuous_arccos.comp
        ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const)))
    have h0 : ωT 0 0 = 0 := by
      unfold ωT; rw [F_line]; simp
    have ht : Tendsto (fun ε : ℝ => ωT (ε * m) (ε * p)) (𝓝 0) (𝓝 0) := by
      simpa [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  have hω_ne : Tendsto (fun ε : ℝ => ωT (ε * m) (ε * p)) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hω_lim, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
    obtain ⟨h1, h2, h3⟩ := hsmall ε hε
    have hsin_pos := (de_broglie_hasDerivAt (ε * m) (ε * p) h1 h2 h3).1
    intro h0
    rw [h0, Real.sin_zero] at hsin_pos
    exact lt_irrefl 0 hsin_pos
  have hid_div_sin : Tendsto (fun x : ℝ => x / Real.sin x) (𝓝[≠] 0) (𝓝 1) := by
    have hd : HasDerivAt Real.sin 1 0 := by simpa [Real.cos_zero] using Real.hasDerivAt_sin 0
    have hsin_div : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) :=
      hd.tendsto_slope_zero.congr fun x => by simp [div_eq_inv_mul]
    have hinv := hsin_div.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [inv_div]
  have hω_div_sin :
      Tendsto (fun ε : ℝ => ωT (ε * m) (ε * p) / Real.sin (ωT (ε * m) (ε * p))) (𝓝[>] 0) (𝓝 1) :=
    hid_div_sin.comp hω_ne
  have hω_div_ε : Tendsto (fun ε : ℝ => ωT (ε * m) (ε * p) / ε) (𝓝[>] 0) (𝓝 E) := by
    have hmul := hω_div_sin.mul hsin_ω_div
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
    obtain ⟨h1, h2, h3⟩ := hsmall ε hε
    have hsin_pos := (de_broglie_hasDerivAt (ε * m) (ε * p) h1 h2 h3).1
    field_simp [hsin_pos.ne']
  have htan_lim : Tendsto (fun ε : ℝ => Real.tan (ε * m) / ε) (𝓝[>] 0) (𝓝 m) := by
    have hdiv := (hsin_slope m).div (hcos_lim m) one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
    obtain ⟨h1, h2, _⟩ := hsmall ε hε
    have hcm : Real.cos (ε * m) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩).ne'
    rw [Real.tan_eq_sin_div_cos]
    simp only [Pi.div_apply]
    field_simp [hcm]
  have h1v2 : 1 - v ^ 2 = m ^ 2 / (m ^ 2 + p ^ 2) := by
    dsimp only [v]
    rw [div_pow, Real.sq_sqrt hmp_pos.le]
    field_simp [hmp_pos.ne']
    ring
  have hsqrt_1v2 : Real.sqrt (1 - v ^ 2) = m / E := by
    rw [h1v2, Real.sqrt_div (sq_nonneg m), Real.sqrt_sq hm.le]
  have hpmv : m * (v / Real.sqrt (1 - v ^ 2)) = p := by
    rw [hsqrt_1v2]
    dsimp only [v, E]
    field_simp [hm.ne', hE_pos.ne']
  have hvE : v * E = p := by
    dsimp only [v, E]
    field_simp [hE_pos.ne']
  exact ⟨hvg, hω_div_ε, htan_lim, hsin_slope p, hpmv, hvE⟩

/-- Collecting theorem (`CRY-094` / `CRY-173`): de Broglie momentum-velocity relation on the
tower's coordinate-line walk (`cos ω = F a 0 0 ν`, `v = ∂ωT/∂a`) and its continuum scaling limit. -/
theorem de_broglie_on_the_walk (ν a : ℝ)
    (h1 : 0 < ν) (h2 : ν < Real.pi / 2) (h3 : 0 < a) (h4 : a < Real.pi / 2) :
    let ω := ωT ν a
    Real.cos ω = F a 0 0 ν ∧
    0 < Real.sin ω ∧
    HasDerivAt (fun x => ωT ν x) (Real.cos ν * Real.sin a / Real.sin ω) a ∧
    1 - deriv (fun x => ωT ν x) a ^ 2 = Real.sin ν ^ 2 / Real.sin ω ^ 2 ∧
    Real.tan ν * (deriv (fun x => ωT ν x) a /
      Real.sqrt (1 - deriv (fun x => ωT ν x) a ^ 2)) = Real.sin a ∧
    Rule (fun t v => Real.cos (ω * (t : ℝ) - 2 * a * xx v 0 + ν * Tt v)) ∧
    (∀ m p : ℝ, 0 < m →
      let v := p / Real.sqrt (m ^ 2 + p ^ 2)
      let E := Real.sqrt (m ^ 2 + p ^ 2)
      Tendsto (fun ε : ℝ => deriv (fun x => ωT (ε * m) x) (ε * p)) (𝓝[>] 0) (𝓝 v) ∧
      Tendsto (fun ε : ℝ => ωT (ε * m) (ε * p) / ε) (𝓝[>] 0) (𝓝 E) ∧
      Tendsto (fun ε : ℝ => Real.tan (ε * m) / ε) (𝓝[>] 0) (𝓝 m) ∧
      Tendsto (fun ε : ℝ => Real.sin (ε * p) / ε) (𝓝[>] 0) (𝓝 p) ∧
      m * (v / Real.sqrt (1 - v ^ 2)) = p ∧
      v * E = p) := by
  have ha : |a| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [Real.pi_pos], h4⟩
  obtain ⟨hsin, hder, _⟩ := de_broglie_hasDerivAt ν a h1 h2 ha
  obtain ⟨h1v, hdb⟩ := de_broglie_lattice_identities ν a h1 h2 ha
  obtain ⟨hcos, hrule⟩ := de_broglie_wave_obeys_rule ν a
  exact ⟨hcos, hsin, hder, h1v, hdb, hrule, fun m p hm => de_broglie_scaling_limit m p hm⟩

end Reached.DeBroglieOnTheWalk

#print axioms Reached.DeBroglieOnTheWalk.de_broglie_on_the_walk
