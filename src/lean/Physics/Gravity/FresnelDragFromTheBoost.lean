import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.SpaceTime.KinematicsOnTheWalk

/-!
# Gravitational Fresnel drag from E12's boost and the model's clock and ruler

**Records:** CRY-762
**Shows:**
- In a region of potential `U` (`-2 < U < 2`), the model's clock `N = α/ω` and ruler `ψ = 2ω` (`TwoRulesGiveSchwarzschild`, abbreviated `TR`) give crossing time `τ(U) = ψ(U)² ω(U) / α(U)` and coordinate light speed `C(U) = 1 / τ(U) = N(U) / ψ(U)²` in units where the vacuum coordinate light speed is `C(0) = 1` (and local.
- `C_pos`, `C_le_one`, `one_le_tau`: for `-2 < U < 2`, `0 < C(U)`; for attractive potentials `0 ≤ U < 2`, `0 < C(U) ≤ 1` and effective refractive index `n(U) := τ(U) = 1 / C(U) ≥ 1`.
- `denom_pos_of_nonneg`: for `0 ≤ U < 2`, `0 < 1 - |tanh ψ| ≤ 1 + C(U) tanh ψ` for all `ψ`.
- `hasDerivAt_velAdd`: at `v = 0`, `d/dv ((u + v)/(1 + u v)) = 1 - u²`; for `u = C(U) = 1 / τ(U)`, the drag coefficient is `1 - C(U)² = 1 - 1 / τ(U)²`.
- `velAdd_remainder_eq`, `velAdd_remainder_bound`: exact remainder `(u + v)/(1 + u v) - u - v(1 - u²) = -u v² (1 - u²)/(1 + u v)`, bounded in magnitude for `0 ≤ U < 2` by `C(U) (1 - C(U)²) (tanh ψ)² / (1 - |tanh ψ|)`.
**Does not show:**
- That a moving region of gravitational potential `U` is a dielectric medium: `TR.C U` is the coordinate light speed in a static gravitational potential (`n = τ(U) = 1 / C(U)` is an effective gravitational optical index, not a polarizable material medium).
- Why the coordinate-tick speed ratio `TR.C U / TR.C 0 = TR.C U` (measured per coordinate tick `t`, where the walk's speed is `1/2` cube side per tick) couples directly to E12's flat `(T, x)` boost `(KW.boostT, KW.boostX)` (whose invariant speed is `KW.c = √3/2` per unit of lattice time `T`), or a dynamical derivation.
- The two working rules themselves (`TR.N`, `TR.psi`, `TR.tau`, `TR.C`) and the harmonic profile `U`.
- `-2 < U` (`h1`), `U < 2` (`h2`): potential below the horizon `U = 2`.
**Rests on:** ClockAndRulerRules, HarmonicShares, RaySpeedRule
-/

namespace Physics.Gravity.FresnelDragFromTheBoost

open Real
open Physics.SpaceTime Physics.Gravity Physics.Tick

theorem C_pos {U : ℝ} (h1 : -2 < U) (h2 : U < 2) : 0 < TwoRulesGiveSchwarzschild.C U := by
  rw [TwoRulesGiveSchwarzschild.C_eq_alpha h1 h2]
  exact div_pos (TwoRulesGiveSchwarzschild.alpha_pos h2)
    (mul_pos (by norm_num) (pow_pos (TwoRulesGiveSchwarzschild.omega_pos h1) 3))

theorem C_le_one {U : ℝ} (h0 : 0 ≤ U) (h2 : U < 2) : TwoRulesGiveSchwarzschild.C U ≤ 1 := by
  have h1 : -2 < U := by linarith
  have hden : 0 < (2 + U) ^ 3 := pow_pos (by linarith) 3
  have hdiff : 1 - TwoRulesGiveSchwarzschild.C U = U * (16 + 6 * U + U ^ 2) / (2 + U) ^ 3 := by
    rw [TwoRulesGiveSchwarzschild.C_eq_N_div h1 h2, TwoRulesGiveSchwarzschild.N_form h1,
      TwoRulesGiveSchwarzschild.psi_form]
    have hne : 2 + U ≠ 0 := by linarith
    field_simp
    ring
  have hnonneg : 0 ≤ 1 - TwoRulesGiveSchwarzschild.C U := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg h0 (by nlinarith [sq_nonneg U])) hden.le
  linarith

theorem one_le_tau {U : ℝ} (h0 : 0 ≤ U) (h2 : U < 2) : 1 ≤ TwoRulesGiveSchwarzschild.tau U := by
  have h1 : -2 < U := by linarith
  have hCpos : 0 < TwoRulesGiveSchwarzschild.C U := C_pos h1 h2
  have hCle : TwoRulesGiveSchwarzschild.C U ≤ 1 := C_le_one h0 h2
  have htau : TwoRulesGiveSchwarzschild.tau U = 1 / TwoRulesGiveSchwarzschild.C U := by
    unfold TwoRulesGiveSchwarzschild.C
    rw [one_div_one_div]
  rw [htau]
  exact one_le_one_div hCpos hCle

theorem denom_pos_of_nonneg {U : ℝ} (h0 : 0 ≤ U) (h2 : U < 2) (ψ : ℝ) :
    0 < 1 - |Real.tanh ψ| ∧ 1 - |Real.tanh ψ| ≤ 1 + TwoRulesGiveSchwarzschild.C U * Real.tanh ψ := by
  have h1 : -2 < U := by linarith
  have hCpos : 0 < TwoRulesGiveSchwarzschild.C U := C_pos h1 h2
  have hCle : TwoRulesGiveSchwarzschild.C U ≤ 1 := C_le_one h0 h2
  have ht : |Real.tanh ψ| < 1 := Real.abs_tanh_lt_one ψ
  have hmul : TwoRulesGiveSchwarzschild.C U * |Real.tanh ψ| ≤ |Real.tanh ψ| :=
    mul_le_of_le_one_left (abs_nonneg _) hCle
  have hneg : -|Real.tanh ψ| ≤ TwoRulesGiveSchwarzschild.C U * Real.tanh ψ := by
    have hle : -(TwoRulesGiveSchwarzschild.C U * |Real.tanh ψ|) ≤
        TwoRulesGiveSchwarzschild.C U * Real.tanh ψ := by
      have h1' : TwoRulesGiveSchwarzschild.C U * |Real.tanh ψ| =
          |TwoRulesGiveSchwarzschild.C U * Real.tanh ψ| := by
        rw [abs_mul, abs_of_pos hCpos]
      rw [h1']
      exact neg_abs_le (TwoRulesGiveSchwarzschild.C U * Real.tanh ψ)
    linarith
  exact ⟨by linarith, by linarith⟩

theorem hasDerivAt_velAdd (u : ℝ) :
    HasDerivAt (fun v : ℝ => (u + v) / (1 + u * v)) (1 - u ^ 2) 0 := by
  have hf : HasDerivAt (fun v : ℝ => u + v) 1 0 := (hasDerivAt_id 0).const_add u
  have hg : HasDerivAt (fun v : ℝ => 1 + u * v) u 0 := by
    simpa using ((hasDerivAt_id 0).const_mul u).const_add 1
  have hdiv := hf.div hg (by simp)
  change HasDerivAt (fun v : ℝ => (u + v) / (1 + u * v))
    ((1 * (1 + u * 0) - (u + 0) * u) / (1 + u * 0) ^ 2) 0 at hdiv
  convert hdiv using 1
  ring

theorem velAdd_remainder_eq (u v : ℝ) (hu : 1 + u * v ≠ 0) :
    (u + v) / (1 + u * v) - u - v * (1 - u ^ 2) =
      -(u * v ^ 2 * (1 - u ^ 2)) / (1 + u * v) := by
  field_simp
  ring

theorem velAdd_remainder_bound {U : ℝ} (h0 : 0 ≤ U) (h2 : U < 2) (ψ : ℝ) :
    |(TwoRulesGiveSchwarzschild.C U + Real.tanh ψ) /
        (1 + TwoRulesGiveSchwarzschild.C U * Real.tanh ψ) -
      TwoRulesGiveSchwarzschild.C U -
      Real.tanh ψ * (1 - TwoRulesGiveSchwarzschild.C U ^ 2)| ≤
      TwoRulesGiveSchwarzschild.C U * (1 - TwoRulesGiveSchwarzschild.C U ^ 2) *
        Real.tanh ψ ^ 2 / (1 - |Real.tanh ψ|) := by
  have h1 : -2 < U := by linarith
  have hCpos : 0 < TwoRulesGiveSchwarzschild.C U := C_pos h1 h2
  have hCle : TwoRulesGiveSchwarzschild.C U ≤ 1 := C_le_one h0 h2
  have hone : 0 ≤ 1 - TwoRulesGiveSchwarzschild.C U ^ 2 := by
    nlinarith [sq_nonneg (TwoRulesGiveSchwarzschild.C U)]
  obtain ⟨hden0, hden_le⟩ := denom_pos_of_nonneg h0 h2 ψ
  have hden_pos : 0 < 1 + TwoRulesGiveSchwarzschild.C U * Real.tanh ψ := lt_of_lt_of_le hden0 hden_le
  rw [velAdd_remainder_eq (TwoRulesGiveSchwarzschild.C U) (Real.tanh ψ) hden_pos.ne']
  rw [abs_div, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hCpos.le (sq_nonneg _)) hone),
    abs_of_pos hden_pos]
  have hnum :
      TwoRulesGiveSchwarzschild.C U * Real.tanh ψ ^ 2 * (1 - TwoRulesGiveSchwarzschild.C U ^ 2) =
      TwoRulesGiveSchwarzschild.C U * (1 - TwoRulesGiveSchwarzschild.C U ^ 2) *
        Real.tanh ψ ^ 2 := by
    ring
  rw [hnum]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (mul_nonneg hCpos.le hone) (sq_nonneg _)) hden0 hden_le

/-- **Gravitational Fresnel drag from E12's boost and the tower's clock and ruler (`CRY-072`).**
In a field region of potential `U ∈ (-2, 2)`, light travels at coordinate speed `TR.C U = TR.N U / TR.psi U ^ 2`
(effective refractive index `n = TR.tau U = 1 / TR.C U`, local speed `TR.psi U ^ 2 / (TR.tau U * TR.N U) = 1`).
Along a ray `y₀ = KW.c * TR.C U * T` in a region boosted by rapidity `ψ` (`v = tanh ψ` in units of
`KW.c = √3/2`):
1. `KW.velocity_addition_worldline` yields `(TR.C U + tanh ψ) / (1 + TR.C U * tanh ψ)`;
2. the derivative at `v = 0` is `1 - TR.C U ^ 2 = 1 - 1 / TR.tau U ^ 2` (Fresnel's `1 - 1/n²`);
3. the exact remainder is `-TR.C U * (tanh ψ)² * (1 - TR.C U ^ 2) / (1 + TR.C U * tanh ψ)`,
   bounded for `0 ≤ U < 2` by `TR.C U * (1 - TR.C U ^ 2) * (tanh ψ)² / (1 - |tanh ψ|)`. -/
theorem fresnel_drag_from_the_boost (U : ℝ) (h1 : -2 < U) (h2 : U < 2) (ψ : ℝ) (T : ℝ)
    (y : Fin 3 → ℝ) (hy : y 0 = KinematicsOnTheWalk.c * TwoRulesGiveSchwarzschild.C U * T)
    (hT : T ≠ 0) (hu : 1 + TwoRulesGiveSchwarzschild.C U * Real.tanh ψ ≠ 0) :
    KinematicsOnTheWalk.boostX ψ T y 0 / KinematicsOnTheWalk.c /
        KinematicsOnTheWalk.boostT ψ T y =
      (TwoRulesGiveSchwarzschild.C U + Real.tanh ψ) /
        (1 + TwoRulesGiveSchwarzschild.C U * Real.tanh ψ) ∧
    HasDerivAt
      (fun v : ℝ => (TwoRulesGiveSchwarzschild.C U + v) / (1 + TwoRulesGiveSchwarzschild.C U * v))
      (1 - TwoRulesGiveSchwarzschild.C U ^ 2) 0 ∧
    (1 - TwoRulesGiveSchwarzschild.C U ^ 2 = 1 - 1 / TwoRulesGiveSchwarzschild.tau U ^ 2 ∧
      TwoRulesGiveSchwarzschild.C U =
        TwoRulesGiveSchwarzschild.N U / TwoRulesGiveSchwarzschild.psi U ^ 2 ∧
      TwoRulesGiveSchwarzschild.psi U ^ 2 /
        (TwoRulesGiveSchwarzschild.tau U * TwoRulesGiveSchwarzschild.N U) = 1) ∧
    (KinematicsOnTheWalk.boostX ψ T y 0 / KinematicsOnTheWalk.c /
          KinematicsOnTheWalk.boostT ψ T y -
        TwoRulesGiveSchwarzschild.C U -
        Real.tanh ψ * (1 - TwoRulesGiveSchwarzschild.C U ^ 2) =
      -(TwoRulesGiveSchwarzschild.C U * Real.tanh ψ ^ 2 *
          (1 - TwoRulesGiveSchwarzschild.C U ^ 2)) /
        (1 + TwoRulesGiveSchwarzschild.C U * Real.tanh ψ)) ∧
    (0 ≤ U →
      |KinematicsOnTheWalk.boostX ψ T y 0 / KinematicsOnTheWalk.c /
            KinematicsOnTheWalk.boostT ψ T y -
          TwoRulesGiveSchwarzschild.C U -
          Real.tanh ψ * (1 - TwoRulesGiveSchwarzschild.C U ^ 2)| ≤
        TwoRulesGiveSchwarzschild.C U * (1 - TwoRulesGiveSchwarzschild.C U ^ 2) *
          Real.tanh ψ ^ 2 / (1 - |Real.tanh ψ|)) := by
  have hvel : KinematicsOnTheWalk.boostX ψ T y 0 / KinematicsOnTheWalk.c /
      KinematicsOnTheWalk.boostT ψ T y =
      (TwoRulesGiveSchwarzschild.C U + Real.tanh ψ) /
        (1 + TwoRulesGiveSchwarzschild.C U * Real.tanh ψ) :=
    KinematicsOnTheWalk.velocity_addition_worldline ψ (TwoRulesGiveSchwarzschild.C U) T y hy hT hu
  have htau_id : 1 - TwoRulesGiveSchwarzschild.C U ^ 2 =
      1 - 1 / TwoRulesGiveSchwarzschild.tau U ^ 2 := by
    unfold TwoRulesGiveSchwarzschild.C
    rw [one_div_pow]
  refine ⟨hvel, hasDerivAt_velAdd (TwoRulesGiveSchwarzschild.C U),
    ⟨htau_id, TwoRulesGiveSchwarzschild.C_eq_N_div h1 h2,
      TwoRulesGiveSchwarzschild.local_speed h1 h2⟩,
    ?_, ?_⟩
  · rw [hvel]
    exact velAdd_remainder_eq (TwoRulesGiveSchwarzschild.C U) (Real.tanh ψ) hu
  · intro h0
    rw [hvel]
    exact velAdd_remainder_bound h0 h2 ψ

end Physics.Gravity.FresnelDragFromTheBoost

#print axioms Physics.Gravity.FresnelDragFromTheBoost.fresnel_drag_from_the_boost
