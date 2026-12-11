import Mathlib
import Physics.SpaceTime.WalkOnLinksLaw
import Physics.SpaceTime.GroupSpeedBoundOnTheWalk
import Physics.SpaceTime.TwoTimes

/-!
# Half cube side a tick as the walk's light cone and link body speed `√3 / 2`

**Records:** CRY-914
**Shows:**
- **Half-cube-side speed limit (`walk_wave_speed_bound`):** At every smooth point `|F (kx/2) (ky/2) (kz/2) ν| < 1`, the group velocity `(vx, vy, vz) = ∇_k walkOmega` satisfies `vx^2 + vy^2 + vz^2 ≤ 1 / 4` (`≤ 1 / 2` cube side per tick), strictly `< 1 / 4` for `0 < ν < π / 2`, and attains exact equality `vx^2 + vy^2 +.
- **Exact proper-time velocity identity (`walk_proper_time_velocity_identity`, `rest_velocity_unit`, `single_link_wave_family`):**
- Writing `u = ∂_ν walkOmega` and `(vx, vy, vz) = ∇_k walkOmega`, `u^2 + 4 * (vx^2 + vy^2 + vz^2) = 1 - varCos / sin(walkOmega)^2 ≤ 1` (`varCos` = variance of `cos p_i`).
- At rest (`k = 0`, `0 < ν < π`), `(u, vx, vy, vz) = (1, 0, 0, 0)`.
- Along the single-link wave family `k = 4 ν • sv i` (`0 < ν < π/2`, every `i : Fin 4`), `walkOmega = 2 * ν`, `(u, vx, vy, vz) = (1/2, (1/2) * sv i) = (T (halfLink i), x (halfLink i))`, and `u^2 + 4 * |v|^2 = 1`.
**Does not show:**
- The walk dispersion frequency in `(tick count, cube-side space)` coordinates: `walkOmega kx ky kz ν := Real.arccos (F (kx / 2) (ky / 2) (kz / 2) ν)`.
- The per-tick single-link worldline step `halfLink i := (1/2 : ℝ) • e i` (`dt = 1`, `(dT, dx) = (1/2)(1, s_i)`), the rest worldline `k = 0`, and the dispersion wave family `k = 4 ν • s_i`.
- Real-space discrete hull convex polyhedron for `t ≤ 6` or `CRY-656`'s five-link `E₁₃` extension.
- Reading the tick count `t` as observer coordinate time and lattice time `T` as proper time along arbitrary off-shell wave packets (only the dispersion partials `(∂_ν ω, ∇_k ω)` at rest `k = 0` and on the single-link wave family `k = 4 ν • sv i` are derived in Lean).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.WalkSpeedHalfCubeSide

open Real
open Physics.SpaceTime.WalkOnLinksLaw
open Physics.SpaceTime.GroupSpeedBoundOnTheWalk
open Physics.SpaceTime.TwoTimes

/-- Dispersion frequency in cube-side momentum `(kx, ky, kz)` (`F` evaluated at `(kx/2, ky/2, kz/2)`). -/
noncomputable def walkOmega (kx ky kz ν : ℝ) : ℝ :=
  arccos (F (kx / 2) (ky / 2) (kz / 2) ν)

private lemma hasDerivAt_half_comp {g : ℝ → ℝ} {k0 g' : ℝ}
    (hg : HasDerivAt g g' (k0 / 2)) :
    HasDerivAt (fun k => g (k / 2)) (g' / 2) k0 := by
  have hd : HasDerivAt (fun k : ℝ => k / 2) (1 / 2) k0 :=
    (hasDerivAt_id' k0).div_const 2
  refine (hg.comp k0 hd).congr_deriv ?_
  ring

/-- **Wave speed limit `≤ 1/2` cube side a tick (`HL-18.1`):**
For every non-caustic momentum `(kx, ky, kz)` (`|F (kx/2) (ky/2) (kz/2) ν| < 1`), the group
velocity `(vx, vy, vz)` satisfies `vx^2 + vy^2 + vz^2 ≤ 1/4` (`‖v_g‖ ≤ 1/2`), strictly `< 1/4` for
`0 < ν < π/2`, and equals `1/4` along every coordinate axis at `ν = 0`. -/
theorem walk_wave_speed_bound (kx ky kz ν : ℝ)
    (hF : |F (kx / 2) (ky / 2) (kz / 2) ν| < 1) :
    ∃ vx vy vz : ℝ,
      HasDerivAt (fun x => walkOmega x ky kz ν) vx kx ∧
      HasDerivAt (fun y => walkOmega kx y kz ν) vy ky ∧
      HasDerivAt (fun z => walkOmega kx ky z ν) vz kz ∧
      vx ^ 2 + vy ^ 2 + vz ^ 2 ≤ 1 / 4 ∧
      ((0 < ν ∧ ν < π / 2) → vx ^ 2 + vy ^ 2 + vz ^ 2 < 1 / 4) ∧
      ((ν = 0 ∧ ((ky = 0 ∧ kz = 0) ∨ (kx = 0 ∧ kz = 0) ∨ (kx = 0 ∧ ky = 0))) →
        vx ^ 2 + vy ^ 2 + vz ^ 2 = 1 / 4) := by
  obtain ⟨-, hspec⟩ := group_speed_bound (kx / 2) (ky / 2) (kz / 2) ν
  obtain ⟨ωa, ωb, ωc, ha, hb, hc, hle, hlt, hax⟩ := hspec hF
  refine ⟨ωa / 2, ωb / 2, ωc / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [walkOmega] using hasDerivAt_half_comp ha
  · simpa [walkOmega] using hasDerivAt_half_comp hb
  · simpa [walkOmega] using hasDerivAt_half_comp hc
  · linarith [show (ωa / 2) ^ 2 + (ωb / 2) ^ 2 + (ωc / 2) ^ 2 =
      (ωa ^ 2 + ωb ^ 2 + ωc ^ 2) / 4 by ring]
  · intro hν
    linarith [hlt hν, show (ωa / 2) ^ 2 + (ωb / 2) ^ 2 + (ωc / 2) ^ 2 =
      (ωa ^ 2 + ωb ^ 2 + ωc ^ 2) / 4 by ring]
  · rintro ⟨hν0, hk⟩
    have hk2 : (ky / 2 = 0 ∧ kz / 2 = 0) ∨ (kx / 2 = 0 ∧ kz / 2 = 0) ∨
        (kx / 2 = 0 ∧ ky / 2 = 0) := by
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have heq := hax ⟨hν0, hk2⟩
    linarith [show (ωa / 2) ^ 2 + (ωb / 2) ^ 2 + (ωc / 2) ^ 2 =
      (ωa ^ 2 + ωb ^ 2 + ωc ^ 2) / 4 by ring]

/-- **`∂F/∂ν` on `WalkOnLinksLaw.F` (`(1/4) Σ sin pᵢ`).** -/
noncomputable def dFnu (a b c ν : ℝ) : ℝ :=
  (sin (p1 a b c ν) + sin (p2 a b c ν) + sin (p3 a b c ν) + sin (p4 a b c ν)) / 4

/-- Variance `(1/4) Σ (cos pᵢ - F)²` of the link cosines. -/
noncomputable def varCos (a b c ν : ℝ) : ℝ :=
  let m := F a b c ν
  ((cos (p1 a b c ν) - m) ^ 2 + (cos (p2 a b c ν) - m) ^ 2 +
   (cos (p3 a b c ν) - m) ^ 2 + (cos (p4 a b c ν) - m) ^ 2) / 4

lemma varCos_eq_hadamard (a b c ν : ℝ) :
    varCos a b c ν =
      ((cos (p1 a b c ν) + cos (p2 a b c ν) - cos (p3 a b c ν) - cos (p4 a b c ν)) ^ 2 +
       (cos (p1 a b c ν) - cos (p2 a b c ν) + cos (p3 a b c ν) - cos (p4 a b c ν)) ^ 2 +
       (cos (p1 a b c ν) - cos (p2 a b c ν) - cos (p3 a b c ν) + cos (p4 a b c ν)) ^ 2) / 16 := by
  unfold varCos F
  ring

private lemma varCos_nonneg (a b c ν : ℝ) : 0 ≤ varCos a b c ν := by
  unfold varCos
  positivity

private lemma hasDerivAt_cos_sub (k ν : ℝ) :
    HasDerivAt (fun t => cos (k - t)) (sin (k - ν)) ν := by
  have hlin : HasDerivAt (fun t => k - t) (-1) ν :=
    ((hasDerivAt_const ν k).fun_sub (hasDerivAt_id' ν)).congr_deriv (by norm_num)
  refine ((Real.hasDerivAt_cos (k - ν)).comp ν hlin).congr_deriv ?_
  ring

theorem hasDerivAt_F_nu (a b c ν : ℝ) :
    HasDerivAt (fun t => F a b c t) (dFnu a b c ν) ν := by
  have h1 := hasDerivAt_cos_sub (a + b + c) ν
  have h2 := hasDerivAt_cos_sub (a - b - c) ν
  have h3 := hasDerivAt_cos_sub (-a + b - c) ν
  have h4 := hasDerivAt_cos_sub (-a - b + c) ν
  have hsum := ((h1.add h2).add h3).add h4
  have hdiv := hsum.div_const 4
  refine hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
  · unfold F p1 p2 p3 p4
    rfl
  · unfold dFnu p1 p2 p3 p4
    ring

private lemma hasDerivAt_walkOmega_nu {kx ky kz ν : ℝ}
    (hF : |F (kx / 2) (ky / 2) (kz / 2) ν| < 1) :
    HasDerivAt (fun t => walkOmega kx ky kz t)
      (-dFnu (kx / 2) (ky / 2) (kz / 2) ν / sqrt (1 - F (kx / 2) (ky / 2) (kz / 2) ν ^ 2)) ν := by
  have hlt := abs_lt.mp hF
  have harc := Real.hasDerivAt_arccos (by linarith) (by linarith)
  have hcomp := harc.comp ν (hasDerivAt_F_nu (kx / 2) (ky / 2) (kz / 2) ν)
  exact hcomp.congr_deriv (by ring)

/-- **Proper-time vs space velocity identity (`ExactClaimsToLean` #25, `CRY-656`):**
For `u = ∂_ν walkOmega` and `(vx, vy, vz) = ∇_k walkOmega`,
`u² + 4 (vx² + vy² + vz²) = 1 - varCos / sin(walkOmega)² ≤ 1`. -/
theorem walk_proper_time_velocity_identity (kx ky kz ν : ℝ)
    (hF : |F (kx / 2) (ky / 2) (kz / 2) ν| < 1) :
    ∃ u vx vy vz : ℝ,
      HasDerivAt (fun t => walkOmega kx ky kz t) u ν ∧
      HasDerivAt (fun x => walkOmega x ky kz ν) vx kx ∧
      HasDerivAt (fun y => walkOmega kx y kz ν) vy ky ∧
      HasDerivAt (fun z => walkOmega kx ky z ν) vz kz ∧
      u ^ 2 + 4 * (vx ^ 2 + vy ^ 2 + vz ^ 2) =
        1 - varCos (kx / 2) (ky / 2) (kz / 2) ν / sin (walkOmega kx ky kz ν) ^ 2 ∧
      u ^ 2 + 4 * (vx ^ 2 + vy ^ 2 + vz ^ 2) ≤ 1 := by
  set a := kx / 2
  set b := ky / 2
  set c := kz / 2
  set den := sqrt (1 - F a b c ν ^ 2)
  have hpos : 0 < 1 - F a b c ν ^ 2 := by
    have hlt := abs_lt.mp hF
    nlinarith
  have hden2 : den ^ 2 = 1 - F a b c ν ^ 2 := sq_sqrt hpos.le
  have hsin2 : sin (walkOmega kx ky kz ν) ^ 2 = 1 - F a b c ν ^ 2 := by
    rw [walkOmega, Real.sin_arccos, sq_sqrt hpos.le]
  have hfg := F_grad_identity a b c ν
  have hvar := varCos_eq_hadamard a b c ν
  refine ⟨-dFnu a b c ν / den,
    (-dFa a b c ν / den) / 2, (-dFb a b c ν / den) / 2, (-dFc a b c ν / den) / 2,
    hasDerivAt_walkOmega_nu hF,
    hasDerivAt_half_comp (hasDerivAt_arccos_F_a hF),
    hasDerivAt_half_comp (hasDerivAt_arccos_F_b hF),
    hasDerivAt_half_comp (hasDerivAt_arccos_F_c hF), ?_, ?_⟩
  · have hsum : dFnu a b c ν ^ 2 + dFa a b c ν ^ 2 + dFb a b c ν ^ 2 + dFc a b c ν ^ 2 =
        (1 - F a b c ν ^ 2) - varCos a b c ν := by
      unfold dFnu at *
      linarith [hfg, hvar]
    rw [hsin2]
    have hlhs : (-dFnu a b c ν / den) ^ 2 +
        4 * (((-dFa a b c ν / den) / 2) ^ 2 + ((-dFb a b c ν / den) / 2) ^ 2 +
          ((-dFc a b c ν / den) / 2) ^ 2) =
        (dFnu a b c ν ^ 2 + dFa a b c ν ^ 2 + dFb a b c ν ^ 2 + dFc a b c ν ^ 2) / den ^ 2 := by
      ring
    rw [hlhs, hden2, hsum]
    field_simp [hpos.ne']
  · have hvarnn := varCos_nonneg a b c ν
    have hsin2_nn : 0 ≤ sin (walkOmega kx ky kz ν) ^ 2 := sq_nonneg _
    have hdiv_nn : 0 ≤ varCos a b c ν / sin (walkOmega kx ky kz ν) ^ 2 :=
      div_nonneg hvarnn hsin2_nn
    have hsum : dFnu a b c ν ^ 2 + dFa a b c ν ^ 2 + dFb a b c ν ^ 2 + dFc a b c ν ^ 2 =
        (1 - F a b c ν ^ 2) - varCos a b c ν := by
      unfold dFnu at *
      linarith [hfg, hvar]
    have hlhs : (-dFnu a b c ν / den) ^ 2 +
        4 * (((-dFa a b c ν / den) / 2) ^ 2 + ((-dFb a b c ν / den) / 2) ^ 2 +
          ((-dFc a b c ν / den) / 2) ^ 2) =
        1 - varCos a b c ν / sin (walkOmega kx ky kz ν) ^ 2 := by
      rw [hsin2]
      calc (-dFnu a b c ν / den) ^ 2 +
          4 * (((-dFa a b c ν / den) / 2) ^ 2 + ((-dFb a b c ν / den) / 2) ^ 2 +
            ((-dFc a b c ν / den) / 2) ^ 2)
          = (dFnu a b c ν ^ 2 + dFa a b c ν ^ 2 + dFb a b c ν ^ 2 + dFc a b c ν ^ 2) / den ^ 2 := by ring
        _ = ((1 - F a b c ν ^ 2) - varCos a b c ν) / (1 - F a b c ν ^ 2) := by rw [hden2, hsum]
        _ = 1 - varCos a b c ν / (1 - F a b c ν ^ 2) := by field_simp [hpos.ne']
    linarith

/-- **Rest velocity `(u, v) = (1, 0)` at `k = 0` (`CRY-656`):**
For `0 < ν < π`, `walkOmega 0 0 0 ν = ν` and `(∂_ν ω, ∇_k ω) = (1, 0, 0, 0)`. -/
theorem rest_velocity_unit {ν : ℝ} (h0 : 0 < ν) (hpi : ν < π) :
    walkOmega 0 0 0 ν = ν ∧
    HasDerivAt (fun t => walkOmega 0 0 0 t) 1 ν ∧
    HasDerivAt (fun x => walkOmega x 0 0 ν) 0 0 ∧
    HasDerivAt (fun y => walkOmega 0 y 0 ν) 0 0 ∧
    HasDerivAt (fun z => walkOmega 0 0 z ν) 0 0 := by
  have hsin : 0 < sin ν := sin_pos_of_pos_of_lt_pi h0 hpi
  have hF0 : F (0 / 2) (0 / 2) (0 / 2) ν = cos ν := by
    simp [F, p1, p2, p3, p4, cos_neg]; ring
  have hF : |F (0 / 2) (0 / 2) (0 / 2) ν| < 1 := by
    rw [hF0, abs_lt]
    have hcos_lt : cos ν < 1 := by
      have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi.le h0
      simpa using this
    have hcos_gt : -1 < cos ν := by
      have := cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hpi
      simpa using this
    exact ⟨hcos_gt, hcos_lt⟩
  have hden : sqrt (1 - F (0 / 2) (0 / 2) (0 / 2) ν ^ 2) = sin ν := by
    rw [hF0, ← Real.sin_sq, sqrt_sq hsin.le]
  have hdnu : dFnu (0 / 2) (0 / 2) (0 / 2) ν = -sin ν := by
    simp [dFnu, p1, p2, p3, p4, sin_neg]; ring
  have hda : dFa (0 / 2) (0 / 2) (0 / 2) ν = 0 := by simp [dFa, p1, p2, p3, p4]
  have hdb : dFb (0 / 2) (0 / 2) (0 / 2) ν = 0 := by simp [dFb, p1, p2, p3, p4]
  have hdc : dFc (0 / 2) (0 / 2) (0 / 2) ν = 0 := by simp [dFc, p1, p2, p3, p4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [walkOmega, hF0, arccos_cos h0.le hpi.le]
  · refine (hasDerivAt_walkOmega_nu hF).congr_deriv ?_
    rw [hden, hdnu]
    field_simp [hsin.ne']
  · refine (hasDerivAt_half_comp (hasDerivAt_arccos_F_a hF)).congr_deriv ?_
    rw [hda]; ring
  · refine (hasDerivAt_half_comp (hasDerivAt_arccos_F_b hF)).congr_deriv ?_
    rw [hdb]; ring
  · refine (hasDerivAt_half_comp (hasDerivAt_arccos_F_c hF)).congr_deriv ?_
    rw [hdc]; ring

/-- **Single-link dispersion wave family `k = 4 ν • sv i` (`CRY-656` part 4):**
For every link `i : Fin 4` and `0 < ν < π / 2`, `walkOmega = 2 * ν` and the dispersion group
velocity matches `halfLink i = (1/2 : ℝ) • e i` identically:
`u = 1/2 = T (halfLink i)`, `v = (1/2) * sv i = x (halfLink i)`, and `u² + 4 |v|² = 1`. -/
theorem single_link_wave_family (i : Fin 4) {ν : ℝ} (h0 : 0 < ν) (hpi : ν < π / 2) :
    let kx := 4 * ν * sv i 0
    let ky := 4 * ν * sv i 1
    let kz := 4 * ν * sv i 2
    let halfLink : Fin 4 → ℝ := (1 / 2 : ℝ) • e i
    walkOmega kx ky kz ν = 2 * ν ∧
    HasDerivAt (fun t => walkOmega kx ky kz t) (T halfLink) ν ∧
    HasDerivAt (fun X => walkOmega X ky kz ν) (x halfLink 0) kx ∧
    HasDerivAt (fun Y => walkOmega kx Y kz ν) (x halfLink 1) ky ∧
    HasDerivAt (fun Z => walkOmega kx ky Z ν) (x halfLink 2) kz ∧
    T halfLink ^ 2 + 4 * (x halfLink 0 ^ 2 + x halfLink 1 ^ 2 + x halfLink 2 ^ 2) = 1 := by
  intro kx ky kz halfLink
  have h2pos : 0 < 2 * ν := by linarith
  have h2pi : 2 * ν < π := by linarith
  have hsin : 0 < sin (2 * ν) := sin_pos_of_pos_of_lt_pi h2pos h2pi
  have hFval : F (kx / 2) (ky / 2) (kz / 2) ν = cos (2 * ν) := by
    fin_cases i <;>
    · simp [kx, ky, kz, sv, F, p1, p2, p3, p4]
      ring_nf
      rw [cos_neg]
      ring
  have hF : |F (kx / 2) (ky / 2) (kz / 2) ν| < 1 := by
    rw [hFval, abs_lt]
    exact ⟨by simpa using cos_lt_cos_of_nonneg_of_le_pi h2pos.le le_rfl h2pi,
      by simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl h2pi.le h2pos⟩
  have hden : sqrt (1 - F (kx / 2) (ky / 2) (kz / 2) ν ^ 2) = sin (2 * ν) := by
    rw [hFval, ← Real.sin_sq, sqrt_sq hsin.le]
  have hdnu : dFnu (kx / 2) (ky / 2) (kz / 2) ν = -sin (2 * ν) / 2 := by
    fin_cases i <;>
    · simp [kx, ky, kz, sv, dFnu, p1, p2, p3, p4]
      ring_nf
      rw [sin_neg]
      ring
  have hda : dFa (kx / 2) (ky / 2) (kz / 2) ν = -(sv i 0) * sin (2 * ν) := by
    fin_cases i <;>
    · simp [kx, ky, kz, sv, dFa, p1, p2, p3, p4]
      ring_nf
      rw [sin_neg]
      ring
  have hdb : dFb (kx / 2) (ky / 2) (kz / 2) ν = -(sv i 1) * sin (2 * ν) := by
    fin_cases i <;>
    · simp [kx, ky, kz, sv, dFb, p1, p2, p3, p4]
      ring_nf
      rw [sin_neg]
      ring
  have hdc : dFc (kx / 2) (ky / 2) (kz / 2) ν = -(sv i 2) * sin (2 * ν) := by
    fin_cases i <;>
    · simp [kx, ky, kz, sv, dFc, p1, p2, p3, p4]
      ring_nf
      rw [sin_neg]
      ring
  have hT : T halfLink = 1 / 2 := by
    have he : T halfLink = (1 / 2 : ℝ) * T (e i) := by
      simp only [halfLink, T, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [he, link_T]; ring
  have hx : ∀ j : Fin 3, x halfLink j = (1 / 2 : ℝ) * sv i j := by
    intro j
    fin_cases i <;> fin_cases j <;>
    · simp [halfLink, x, e, sv]
  have hxx : x halfLink 0 ^ 2 + x halfLink 1 ^ 2 + x halfLink 2 ^ 2 = 3 / 16 := by
    rw [hx 0, hx 1, hx 2]
    fin_cases i <;> simp [sv] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [walkOmega, hFval, arccos_cos h2pos.le h2pi.le]
  · rw [hT]
    have hraw := hasDerivAt_walkOmega_nu hF
    rw [hden, hdnu] at hraw
    refine hraw.congr_deriv ?_
    field_simp [hsin.ne']
  · rw [hx 0]
    have hraw := hasDerivAt_half_comp (hasDerivAt_arccos_F_a hF)
    rw [hden, hda] at hraw
    refine hraw.congr_deriv ?_
    field_simp [hsin.ne']
  · rw [hx 1]
    have hraw := hasDerivAt_half_comp (hasDerivAt_arccos_F_b hF)
    rw [hden, hdb] at hraw
    refine hraw.congr_deriv ?_
    field_simp [hsin.ne']
  · rw [hx 2]
    have hraw := hasDerivAt_half_comp (hasDerivAt_arccos_F_c hF)
    rw [hden, hdc] at hraw
    refine hraw.congr_deriv ?_
    field_simp [hsin.ne']
  · rw [hT, hxx]; norm_num

/-- **A link is the path of a body at `√3 / 2` of the walk's light speed (`CRY-656`):**
For the single-link step `halfLink i := (1 / 2 : ℝ) • e i` (`dt = 1`, `(dT, dx) = (1/2)(1, s_i)`):
- `T (halfLink i) = 1 / 2` (`dt = 1` vs `dT = 1/2`, Lorentz factor `γ = 1 / √(1 - 3/4) = 2`);
- `xx (halfLink i) = 3 / 16 = (sqrt 3 / 2 * (1 / 2)) ^ 2` (`speed = √3 / 2` of light speed `1 / 2`);
- `QE (halfLink i) = 0` (`E₁₂` null) while the `(dt, dx)` walk cone interval is
  `xx (halfLink i) - (1 : ℝ) ^ 2 / 4 = -1 / 16 < 0` (distinct from `TwoTimes.QW (halfLink i) = 1 / 8`);
- `T (halfLink i) ^ 2 = 1 ^ 2 - 4 * xx (halfLink i)` (`dT² = dt² - 4 |dx|²`). -/
theorem link_body_at_sqrt3_over_2_light (i : Fin 4) :
    let halfLink : Fin 4 → ℝ := (1 / 2 : ℝ) • e i
    T halfLink = 1 / 2 ∧
    xx halfLink = (sqrt 3 / 2 * (1 / 2)) ^ 2 ∧
    QE halfLink = 0 ∧
    xx halfLink - (1 : ℝ) ^ 2 / 4 = -1 / 16 ∧
    (1 : ℝ) / sqrt (1 - (sqrt 3 / 2) ^ 2) = 2 ∧
    T halfLink ^ 2 = (1 : ℝ) ^ 2 - 4 * xx halfLink := by
  intro halfLink
  have hT : T halfLink = 1 / 2 := by
    have he : T halfLink = (1 / 2 : ℝ) * T (e i) := by
      simp only [halfLink, T, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [he, link_T]; ring
  have hxx : xx halfLink = 3 / 16 := by
    have he : xx halfLink = (1 / 4 : ℝ) * xx (e i) := by
      simp only [halfLink, xx, x, Pi.smul_apply, smul_eq_mul]
      have hx : ∀ k : Fin 3, (∑ j : Fin 4, 1 / 2 * e i j * sv j k) =
          (1 / 2) * ∑ j : Fin 4, e i j * sv j k := by
        intro k
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hx, mul_pow, ← Finset.mul_sum]
      ring
    rw [he, link_xx]; ring
  have hQE : QE halfLink = 0 := by
    rw [QE_eq, hxx, hT]; norm_num
  have hcone : xx halfLink - (1 : ℝ) ^ 2 / 4 = -1 / 16 := by
    rw [hxx]; norm_num
  have hgamma : (1 : ℝ) / sqrt (1 - (sqrt 3 / 2) ^ 2) = 2 := by
    have hsq3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
    have hsub : 1 - (sqrt 3 / 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      calc 1 - (sqrt 3 / 2) ^ 2 = 1 - sqrt 3 ^ 2 / 4 := by ring
        _ = 1 - 3 / 4 := by rw [hsq3]
        _ = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hsub, sqrt_sq (by norm_num)]
    norm_num
  have hsq3' : (sqrt 3 / 2 * (1 / 2)) ^ 2 = 3 / 16 := by
    have hsq3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
    calc (sqrt 3 / 2 * (1 / 2)) ^ 2 = sqrt 3 ^ 2 / 16 := by ring
      _ = 3 / 16 := by rw [hsq3]
  refine ⟨hT, by rw [hxx, hsq3'], hQE, hcone, hgamma, ?_⟩
  rw [hT, hxx]; norm_num

/-- Collecting `HL-18.1` theorem: wave speed bound `≤ 1/2` cube side per tick, proper-time velocity
bound `u² + 4 |v|² ≤ 1`, `E₁₂` vs `(T, x)` quadratic-form identities (`GW = -Smat`, `GW * GW = 1`,
`TwoTimes.QW_null_iff`), and single-link body speed `√3 / 2` of light. -/
theorem walk_cone_and_link_speed (kx ky kz ν : ℝ)
    (hF : |F (kx / 2) (ky / 2) (kz / 2) ν| < 1) (i : Fin 4) :
    (∃ vx vy vz : ℝ,
      HasDerivAt (fun x => walkOmega x ky kz ν) vx kx ∧
      HasDerivAt (fun y => walkOmega kx y kz ν) vy ky ∧
      HasDerivAt (fun z => walkOmega kx ky z ν) vz kz ∧
      vx ^ 2 + vy ^ 2 + vz ^ 2 ≤ 1 / 4) ∧
    (∃ u vx vy vz : ℝ,
      HasDerivAt (fun t => walkOmega kx ky kz t) u ν ∧
      HasDerivAt (fun x => walkOmega x ky kz ν) vx kx ∧
      HasDerivAt (fun y => walkOmega kx y kz ν) vy ky ∧
      HasDerivAt (fun z => walkOmega kx ky z ν) vz kz ∧
      u ^ 2 + 4 * (vx ^ 2 + vy ^ 2 + vz ^ 2) =
        1 - varCos (kx / 2) (ky / 2) (kz / 2) ν / sin (walkOmega kx ky kz ν) ^ 2 ∧
      u ^ 2 + 4 * (vx ^ 2 + vy ^ 2 + vz ^ 2) ≤ 1) ∧
    (GW = -Smat ∧ GW * GW = 1 ∧ (∀ a : Fin 4 → ℝ, QW a = 0 ↔ xx a = T a ^ 2 / 4)) ∧
    xx ((1 / 2 : ℝ) • e i) = (sqrt 3 / 2 * (1 / 2)) ^ 2 := by
  obtain ⟨vx, vy, vz, hvx, hvy, hvz, hle, -, -⟩ := walk_wave_speed_bound kx ky kz ν hF
  exact ⟨⟨vx, vy, vz, hvx, hvy, hvz, hle⟩,
    walk_proper_time_velocity_identity kx ky kz ν hF,
    ⟨GW_eq_neg_S, GW_sq, fun a => QW_null_iff a⟩,
    (link_body_at_sqrt3_over_2_light i).2.1⟩

#print axioms walk_wave_speed_bound
#print axioms walk_proper_time_velocity_identity
#print axioms rest_velocity_unit
#print axioms single_link_wave_family
#print axioms link_body_at_sqrt3_over_2_light
#print axioms walk_cone_and_link_speed

end Physics.SpaceTime.WalkSpeedHalfCubeSide
