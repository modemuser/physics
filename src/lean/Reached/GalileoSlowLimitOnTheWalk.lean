import Mathlib
import Physics.PutIns
import Physics.SpaceTime.WalkOnLinksLaw
import Physics.SpaceTime.WalkLawRates
import Physics.SpaceTime.DispersionFromRule
import Reached.TargetsAttachFirst
import Reached.TargetsAttachSecond

/-!
# Slow-speed Galilean boost limit on the model's walk

**Records:** CRY-742
**Shows:**
- For the model's walk in a coordinate plane (`c = 0`, `cos ω = F a b 0 ν` from `WalkOnLinksLaw`), a Galilean momentum boost `(a, b, ν) ↦ (a + ν u, b, ν)` shifts the frequency according to the slow-limit energy transformation `ω' - ω ≈ u a + ½ ν u²`:
- `galileo_boost_waves_obey_rule`: both the original wave `(a, b, 0, ν, ω)` and the boosted wave `(a + ν u, b, 0, ν, ω')` yield exact travelling-wave solutions of `DispersionFromRule.Rule` that keep their link momenta `Pw` and advance in phase at constant rates `ω`, `ω'`.
- `galileo_group_velocity_limit`: on a coordinate line (`b = 0`), by `Targets target First.chain clock`, the group velocity difference `v_g_lat (ε m) (ε (p + m u)) - v_g_lat (ε m) (ε p)` converges as `ε → 0⁺` to the relativistic continuum difference `(p + m u)/√(m² + (p + m u)²) - p/√(m² + p²)`, which differs from `u`.
- `galileo_scaling_rate`: for `(a, b, ν) = (ε px, ε py, ε m)`, dividing by `ε` isolates the special-relativistic `p⁴/(8 m³)` terms from the `O(ε²)` lattice discretization error.
- `galileo_on_the_walk` (collecting theorem): for any two coordinate-plane walk states `(a, b, ν, ω)` and `(a + ν u, b, ν, ω')` under `H(ε)`, `|(ω' - ω) - (u a + ½ ν u²)| ≤ rem(a, b, ν, ε) + rem(a + ν u, b, ν, ε)`, where `rem` is the explicit `O(ε⁴/ν)` remainder of `WalkLawRates.kinetic_rate` and the quadratic shift.
**Does not show:**
- Motion off the coordinate planes (`c ≠ 0`, since `WalkLawRates.kinetic_rate` is for `c = 0` only); localized wave packets or bodies (only plane-wave dispersion and single plane-wave solutions of `Rule` are covered here); that a boosted state remains inside `H(ε)` without assuming `H(ε)` for the boosted momenta.
- `hν0`, `hν1`: `0 < ν ≤ 1` (positive mass parameter in the small-angle regime).
- `hε0`, `hε1`: `0 ≤ ε ≤ 1` (small link-momentum scale).
- `hω0`, `hω1`, `hcos`, `h1`..`h4`: the unboosted walk state satisfies `H(ε)` with `cos ω = F a b 0 ν`.
**Rests on:** WalkDispersion3D
-/

namespace Reached.GalileoSlowLimitOnTheWalk

open Real Filter Topology Physics.PutIns
open Physics.SpaceTime.WalkOnLinksLaw
open Physics.SpaceTime.WalkLawRates
open Physics.SpaceTime.DispersionFromRule
open Reached.TargetsAttachFirst
open Reached.TargetsAttachSecond
open Reached.SpecialRelativity

/-- Both the unboosted and boosted plane waves satisfy the tower's `Rule` in time, keep their
link momenta `Pw`, and turn in phase at constant rates `ω` and `ω'`. -/
theorem galileo_boost_waves_obey_rule (a b u ν ω ω' : ℝ)
    (hcos : WalkDispersion3D (F a b 0 ν) ω) (hcos' : WalkDispersion3D (F (a + ν * u) b 0 ν) ω') :
    (Rule (fun t v => cos (ω * t - ∑ i : Fin 4, Pw a b 0 ν i * (v i : ℝ))) ∧
      ∀ (s t : ℤ) (v : Fin 4 → ℤ),
        cos (ω * ((t + s : ℤ) : ℝ) - ∑ i : Fin 4, Pw a b 0 ν i * (v i : ℝ)) =
          cos ((ω * t - ∑ i : Fin 4, Pw a b 0 ν i * (v i : ℝ)) + ω * s)) ∧
    (Rule (fun t v => cos (ω' * t - ∑ i : Fin 4, Pw (a + ν * u) b 0 ν i * (v i : ℝ))) ∧
      ∀ (s t : ℤ) (v : Fin 4 → ℤ),
        cos (ω' * ((t + s : ℤ) : ℝ) - ∑ i : Fin 4, Pw (a + ν * u) b 0 ν i * (v i : ℝ)) =
          cos ((ω' * t - ∑ i : Fin 4, Pw (a + ν * u) b 0 ν i * (v i : ℝ)) + ω' * s)) := by
  have hP : cos ω = FP (Pw a b 0 ν) := by rw [FP_Pw]; exact hcos
  have hP' : cos ω' = FP (Pw (a + ν * u) b 0 ν) := by rw [FP_Pw]; exact hcos'
  exact ⟨free_wave_keeps_momentum (Pw a b 0 ν) ω hP,
    free_wave_keeps_momentum (Pw (a + ν * u) b 0 ν) ω' hP'⟩

private lemma rel_vel_slow_bound (m p : ℝ) (hm : 0 < m) :
    |p / sqrt (m ^ 2 + p ^ 2) - p / m| ≤ |p / m| ^ 3 / 2 := by
  have hm0 : m ≠ 0 := hm.ne'
  have hs_pos : 0 < sqrt (m ^ 2 + p ^ 2) := sqrt_pos.mpr (by positivity)
  have hm_le_s : m ≤ sqrt (m ^ 2 + p ^ 2) := by
    calc m = sqrt (m ^ 2) := (sqrt_sq hm.le).symm
      _ ≤ sqrt (m ^ 2 + p ^ 2) := sqrt_le_sqrt (by linarith [sq_nonneg p])
  have hdiff : p / sqrt (m ^ 2 + p ^ 2) - p / m
      = -(p ^ 3 / (m * sqrt (m ^ 2 + p ^ 2) * (m + sqrt (m ^ 2 + p ^ 2)))) := by
    have hsq : sqrt (m ^ 2 + p ^ 2) ^ 2 = m ^ 2 + p ^ 2 := sq_sqrt (by positivity)
    have hden : m + sqrt (m ^ 2 + p ^ 2) ≠ 0 := by linarith
    field_simp
    linear_combination -p * hsq
  rw [hdiff, abs_neg, abs_div]
  have hden_pos : 0 < m * sqrt (m ^ 2 + p ^ 2) * (m + sqrt (m ^ 2 + p ^ 2)) := by positivity
  rw [abs_of_pos hden_pos]
  have hden_ge : 2 * m ^ 3 ≤ m * sqrt (m ^ 2 + p ^ 2) * (m + sqrt (m ^ 2 + p ^ 2)) := by
    have h1 : m * m ≤ m * sqrt (m ^ 2 + p ^ 2) := mul_le_mul_of_nonneg_left hm_le_s hm.le
    have h2 : 2 * m ≤ m + sqrt (m ^ 2 + p ^ 2) := by linarith
    calc 2 * m ^ 3 = (m * m) * (2 * m) := by ring
      _ ≤ (m * sqrt (m ^ 2 + p ^ 2)) * (m + sqrt (m ^ 2 + p ^ 2)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [abs_pow p 3, div_le_div_iff₀ hden_pos (by positivity)]
  have habs : |p / m| ^ 3 = |p| ^ 3 / m ^ 3 := by
    rw [abs_div, abs_of_pos hm, div_pow]
  rw [habs]
  have h0 : 0 ≤ |p| ^ 3 := by positivity
  calc |p| ^ 3 * 2 = (|p| ^ 3 / m ^ 3) * (2 * m ^ 3) := by field_simp
    _ ≤ (|p| ^ 3 / m ^ 3) * (m * sqrt (m ^ 2 + p ^ 2) * (m + sqrt (m ^ 2 + p ^ 2))) := by
      gcongr

/-- On a coordinate line (`b = 0`), the continuum limit of the lattice group velocity shift under
`p ↦ p + m u` is the relativistic velocity difference, which equals `u` up to third-order slow-speed
terms `(|(p + m u)/m|³ + |p/m|³)/2`. -/
theorem galileo_group_velocity_limit (m p u : ℝ) (hm : 0 < m) :
    Tendsto (fun ε : ℝ => v_g_lat (ε * m) (ε * (p + m * u)) - v_g_lat (ε * m) (ε * p))
      (𝓝[>] 0)
      (𝓝 ((p + m * u) / sqrt (m ^ 2 + (p + m * u) ^ 2) - p / sqrt (m ^ 2 + p ^ 2))) ∧
    |((p + m * u) / sqrt (m ^ 2 + (p + m * u) ^ 2) - p / sqrt (m ^ 2 + p ^ 2)) - u|
      ≤ (|(p + m * u) / m| ^ 3 + |p / m| ^ 3) / 2 := by
  have h1 := (tower_clock.2 m p hm).1
  have h2 := (tower_clock.2 m (p + m * u) hm).1
  refine ⟨h2.sub h1, ?_⟩
  have hm0 : m ≠ 0 := hm.ne'
  have hu : (p + m * u) / m - p / m = u := by field_simp; ring
  have hsplit : ((p + m * u) / sqrt (m ^ 2 + (p + m * u) ^ 2) - p / sqrt (m ^ 2 + p ^ 2)) - u
      = ((p + m * u) / sqrt (m ^ 2 + (p + m * u) ^ 2) - (p + m * u) / m)
        - (p / sqrt (m ^ 2 + p ^ 2) - p / m) := by
    linarith [hu]
  rw [hsplit]
  have b1 := rel_vel_slow_bound m p hm
  have b2 := rel_vel_slow_bound m (p + m * u) hm
  linarith [abs_sub ((p + m * u) / sqrt (m ^ 2 + (p + m * u) ^ 2) - (p + m * u) / m)
    (p / sqrt (m ^ 2 + p ^ 2) - p / m)]

private lemma abs_p_le_sum (a b ν : ℝ) :
    |p1 a b 0 ν| ≤ |a| + |b| + |ν| ∧
    |p2 a b 0 ν| ≤ |a| + |b| + |ν| ∧
    |p3 a b 0 ν| ≤ |a| + |b| + |ν| ∧
    |p4 a b 0 ν| ≤ |a| + |b| + |ν| := by
  unfold p1 p2 p3 p4
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [abs_le]; constructor <;>
      cases abs_cases a <;> cases abs_cases b <;> cases abs_cases ν <;> linarith)

private lemma galileo_energy_shift_core (a b u ν ε ω ω' : ℝ)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hcos : cos ω = F a b 0 ν)
    (h1 : |p1 a b 0 ν| ≤ ε) (h2 : |p2 a b 0 ν| ≤ ε)
    (h3 : |p3 a b 0 ν| ≤ ε) (h4 : |p4 a b 0 ν| ≤ ε)
    (hω0' : 0 ≤ ω') (hω1' : ω' ≤ 1) (hcos' : cos ω' = F (a + ν * u) b 0 ν)
    (h1' : |p1 (a + ν * u) b 0 ν| ≤ ε) (h2' : |p2 (a + ν * u) b 0 ν| ≤ ε)
    (h3' : |p3 (a + ν * u) b 0 ν| ≤ ε) (h4' : |p4 (a + ν * u) b 0 ν| ≤ ε) :
    |(ω' - ω) - (u * a + ν * u ^ 2 / 2)| ≤
      ((a ^ 2 + b ^ 2) ^ 2 / (8 * ν ^ 3) + 1 / 5 * ε ^ 4 / ν + 1 / 20 * ε ^ 6 / ν ^ 3) +
      (((a + ν * u) ^ 2 + b ^ 2) ^ 2 / (8 * ν ^ 3) + 1 / 5 * ε ^ 4 / ν + 1 / 20 * ε ^ 6 / ν ^ 3) := by
  have hk := (kinetic_rate a b ν ε ω hν0 hν1 hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4).2
  have hk' := (kinetic_rate (a + ν * u) b ν ε ω' hν0 hν1 hε0 hε1 hω0' hω1' hcos' h1' h2' h3' h4').2
  have hquad : ((a + ν * u) ^ 2 + b ^ 2) / (2 * ν) - (a ^ 2 + b ^ 2) / (2 * ν)
      = u * a + ν * u ^ 2 / 2 := by
    field_simp
    ring
  have hsplit : (ω' - ω) - (u * a + ν * u ^ 2 / 2)
      = (ω' - ν - ((a + ν * u) ^ 2 + b ^ 2) / (2 * ν)) - (ω - ν - (a ^ 2 + b ^ 2) / (2 * ν)) := by
    linarith [hquad]
  rw [hsplit]
  have htri := abs_sub (ω' - ν - ((a + ν * u) ^ 2 + b ^ 2) / (2 * ν))
    (ω - ν - (a ^ 2 + b ^ 2) / (2 * ν))
  linarith

/-- Continuum scaling of `galileo_on_the_walk` at `(a, b, ν) = (ε px, ε py, ε m)`: dividing by `ε`
leaves the relativistic quartic term `(|p|⁴ + |p'|⁴)/(8 m³)` plus an `O(ε²)` lattice error. -/
theorem galileo_scaling_rate (px py m u M ε ω ω' : ℝ)
    (hm : 0 < m) (hM : 0 < M)
    (hS : |px| + |py| + |m| ≤ M) (hS' : |px + m * u| + |py| + |m| ≤ M)
    (hε : 0 < ε) (hεM : ε * M ≤ 1)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hcos : WalkDispersion3D (F (ε * px) (ε * py) 0 (ε * m)) ω)
    (hω0' : 0 ≤ ω') (hω1' : ω' ≤ 1) (hcos' : WalkDispersion3D (F (ε * (px + m * u)) (ε * py) 0 (ε * m)) ω') :
    |(ω' - ω) / ε - (u * px + m * u ^ 2 / 2)| ≤
      ((px ^ 2 + py ^ 2) ^ 2 / (8 * m ^ 3) + ((px + m * u) ^ 2 + py ^ 2) ^ 2 / (8 * m ^ 3)) +
      ε ^ 2 * (2 * M ^ 4 / (5 * m) + M ^ 6 / (10 * m ^ 3)) := by
  have hν0 : 0 < ε * m := mul_pos hε hm
  have hν1 : ε * m ≤ 1 := by
    have : m ≤ M := le_trans (by linarith [abs_nonneg px, abs_nonneg py, le_abs_self m]) hS
    nlinarith [hε.le]
  have hε0 : 0 ≤ ε * M := by positivity
  have hsc : ∀ x y z : ℝ, |x| + |y| + |z| ≤ M →
      |p1 (ε * x) (ε * y) 0 (ε * z)| ≤ ε * M ∧
      |p2 (ε * x) (ε * y) 0 (ε * z)| ≤ ε * M ∧
      |p3 (ε * x) (ε * y) 0 (ε * z)| ≤ ε * M ∧
      |p4 (ε * x) (ε * y) 0 (ε * z)| ≤ ε * M := by
    intro x y z hxyz
    have hp := abs_p_le_sum x y z
    have hs1 : p1 (ε * x) (ε * y) 0 (ε * z) = ε * p1 x y 0 z := by unfold p1; ring
    have hs2 : p2 (ε * x) (ε * y) 0 (ε * z) = ε * p2 x y 0 z := by unfold p2; ring
    have hs3 : p3 (ε * x) (ε * y) 0 (ε * z) = ε * p3 x y 0 z := by unfold p3; ring
    have hs4 : p4 (ε * x) (ε * y) 0 (ε * z) = ε * p4 x y 0 z := by unfold p4; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs1, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (le_trans hp.1 hxyz) hε.le
    · rw [hs2, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (le_trans hp.2.1 hxyz) hε.le
    · rw [hs3, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (le_trans hp.2.2.1 hxyz) hε.le
    · rw [hs4, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (le_trans hp.2.2.2 hxyz) hε.le
  obtain ⟨h1, h2, h3, h4⟩ := hsc px py m hS
  obtain ⟨h1', h2', h3', h4'⟩ := hsc (px + m * u) py m hS'
  have hshift : ε * px + ε * m * u = ε * (px + m * u) := by ring
  rw [← hshift] at hcos' h1' h2' h3' h4'
  have hg := galileo_energy_shift_core (ε * px) (ε * py) u (ε * m) (ε * M) ω ω'
    hν0 hν1 hε0 hεM hω0 hω1 hcos h1 h2 h3 h4 hω0' hω1' hcos' h1' h2' h3' h4'
  rw [hshift] at hg
  have hlhs : (ω' - ω) / ε - (u * px + m * u ^ 2 / 2)
      = ((ω' - ω) - (u * (ε * px) + (ε * m) * u ^ 2 / 2)) / ε := by
    field_simp
  rw [hlhs, abs_div, abs_of_pos hε, div_le_iff₀ hε]
  have hrhs : (((px ^ 2 + py ^ 2) ^ 2 / (8 * m ^ 3) +
        ((px + m * u) ^ 2 + py ^ 2) ^ 2 / (8 * m ^ 3)) +
        ε ^ 2 * (2 * M ^ 4 / (5 * m) + M ^ 6 / (10 * m ^ 3))) * ε
      = (((ε * px) ^ 2 + (ε * py) ^ 2) ^ 2 / (8 * (ε * m) ^ 3) +
          1 / 5 * (ε * M) ^ 4 / (ε * m) + 1 / 20 * (ε * M) ^ 6 / (ε * m) ^ 3) +
        (((ε * (px + m * u)) ^ 2 + (ε * py) ^ 2) ^ 2 / (8 * (ε * m) ^ 3) +
          1 / 5 * (ε * M) ^ 4 / (ε * m) + 1 / 20 * (ε * M) ^ 6 / (ε * m) ^ 3) := by
    have hm0 : m ≠ 0 := hm.ne'
    have hε0' : ε ≠ 0 := hε.ne'
    field_simp
    ring
  rw [hrhs]
  exact hg

/-- Collecting theorem: slow-speed Galilean energy shift for two walk states `(a, b, ν, ω)` and
`(a + ν u, b, ν, ω')` in a coordinate plane (`c = 0`) under `H(ε)`. -/
theorem galileo_on_the_walk (a b u ν ε ω ω' : ℝ)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hcos : WalkDispersion3D (F a b 0 ν) ω)
    (h1 : |p1 a b 0 ν| ≤ ε) (h2 : |p2 a b 0 ν| ≤ ε)
    (h3 : |p3 a b 0 ν| ≤ ε) (h4 : |p4 a b 0 ν| ≤ ε)
    (hω0' : 0 ≤ ω') (hω1' : ω' ≤ 1) (hcos' : WalkDispersion3D (F (a + ν * u) b 0 ν) ω')
    (h1' : |p1 (a + ν * u) b 0 ν| ≤ ε) (h2' : |p2 (a + ν * u) b 0 ν| ≤ ε)
    (h3' : |p3 (a + ν * u) b 0 ν| ≤ ε) (h4' : |p4 (a + ν * u) b 0 ν| ≤ ε) :
    |(ω' - ω) - (u * a + ν * u ^ 2 / 2)| ≤
      ((a ^ 2 + b ^ 2) ^ 2 / (8 * ν ^ 3) + 1 / 5 * ε ^ 4 / ν + 1 / 20 * ε ^ 6 / ν ^ 3) +
      (((a + ν * u) ^ 2 + b ^ 2) ^ 2 / (8 * ν ^ 3) + 1 / 5 * ε ^ 4 / ν + 1 / 20 * ε ^ 6 / ν ^ 3) :=
  galileo_energy_shift_core a b u ν ε ω ω' hν0 hν1 hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
    hω0' hω1' hcos' h1' h2' h3' h4'

#print axioms galileo_on_the_walk

end Reached.GalileoSlowLimitOnTheWalk
