import Mathlib
import Physics.SpaceTime.BellAndSpeedLimit
import Physics.SpaceTime.Core
import Reached.CoulombAndPeierls
import Reached.DiscreteMaxwellFCC
import Reached.NewtonAndRedshift
import Reached.PathIntegralAndAharonovBohm
import Reached.Photon

/-!
# The Hydrogen Atom (`CRY-165` / `QUA-108`): 3D Radial Eigenstates, Infeld-Hull `SO(4)` Factorization, Rydberg Photon Coupling, and `FCC12` Periodic-Poisson (`green0FCC`) Bound States

**Records:** CRY-165, CRY-442, CRY-448
**Shows:**
- Proves the main results (poly2_exp_hasDerivAt, radial_states_hasDerivAt, int_r_pow_exp_neg, integrable_r_pow_exp_neg, Hydrogen_Radial_Eigenstates_And_SO4_Degeneracy, u_circ_hasDerivAt, shell_orbital_sum, Hydrogen_InfeldHull_Factorization_And_ShellDegeneracy) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/Hydrogen Atom] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the bottom-up.
**Rests on:** none (mathematics only)
-/

namespace Reached.HydrogenAtom

open Matrix BigOperators Filter Topology MeasureTheory Set
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair Physics.Billiard.WebMotion
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Stack.RecurrenceAndLadder
open Physics.SpaceTime.BellAndSpeedLimit
open Physics.SpaceTime.Core
open Reached.CoulombAndPeierls
open Reached.DiscreteMaxwellFCC
open Reached.NewtonAndRedshift
open Reached.PathIntegralAndAharonovBohm
open Physics.Particles.StandardModelBase
open Physics.Particles.WeinbergAngle
open Reached.HiggsAndPhoton
open Reached.Photon

/-! ## §1a 3D Radial Coulomb-Schrodinger Eigenstates (`n = 1, 2, 3`), `SO(4)` Degeneracy, and Virial Integrals (`CRY-165`) -/

/-- 3D radial Coulomb-Schrodinger operator `H_rad` in atomic units (`hbar = m_e = e = 1`). -/
noncomputable def H_rad (Z : ℝ) (l : ℕ) (f f' f'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (f'' r + (2 / r) * f' r) + ((l * ((l : ℝ) + 1) : ℝ) / (2 * r ^ 2) - Z / r) * f r

/-- Bohr-Balmer Coulomb bound-state eigenvalue `E_n(Z, n) = -Z^2 / (2 n^2)` (atomic units). -/
noncomputable def E_n (Z : ℝ) (n : ℕ) : ℝ :=
  -(Z ^ 2) / (2 * (n : ℝ) ^ 2)

/-- Unnormalized `1s` radial wavefunction `R_{1,0}(r) = exp(-Z r)`. -/
noncomputable def R_1s (Z r : ℝ) : ℝ := Real.exp (-Z * r)
noncomputable def R_1s' (Z r : ℝ) : ℝ := -Z * Real.exp (-Z * r)
noncomputable def R_1s'' (Z r : ℝ) : ℝ := Z ^ 2 * Real.exp (-Z * r)

/-- Unnormalized `2s` radial wavefunction `R_{2,0}(r) = (1 - Z r / 2) exp(-Z r / 2)`. -/
noncomputable def R_2s (Z r : ℝ) : ℝ := (1 - Z * r / 2) * Real.exp (-Z * r / 2)
noncomputable def R_2s' (Z r : ℝ) : ℝ := (-Z + Z ^ 2 * r / 4) * Real.exp (-Z * r / 2)
noncomputable def R_2s'' (Z r : ℝ) : ℝ := (3 * Z ^ 2 / 4 - Z ^ 3 * r / 8) * Real.exp (-Z * r / 2)

/-- Unnormalized `2p` radial wavefunction `R_{2,1}(r) = r exp(-Z r / 2)`. -/
noncomputable def R_2p (Z r : ℝ) : ℝ := r * Real.exp (-Z * r / 2)
noncomputable def R_2p' (Z r : ℝ) : ℝ := (1 - Z * r / 2) * Real.exp (-Z * r / 2)
noncomputable def R_2p'' (Z r : ℝ) : ℝ := (-Z + Z ^ 2 * r / 4) * Real.exp (-Z * r / 2)

/-- Unnormalized `3s` radial wavefunction `R_{3,0}(r) = (1 - 2 Z r / 3 + 2 Z^2 r^2 / 27) exp(-Z r / 3)`. -/
noncomputable def R_3s (Z r : ℝ) : ℝ :=
  (1 - 2 * Z * r / 3 + 2 * Z ^ 2 * r ^ 2 / 27) * Real.exp (-Z * r / 3)
noncomputable def R_3s' (Z r : ℝ) : ℝ :=
  (-Z + 10 * Z ^ 2 * r / 27 - 2 * Z ^ 3 * r ^ 2 / 81) * Real.exp (-Z * r / 3)
noncomputable def R_3s'' (Z r : ℝ) : ℝ :=
  (19 * Z ^ 2 / 27 - 14 * Z ^ 3 * r / 81 + 2 * Z ^ 4 * r ^ 2 / 243) * Real.exp (-Z * r / 3)

/-- Unnormalized `3p` radial wavefunction `R_{3,1}(r) = r (1 - Z r / 6) exp(-Z r / 3)`. -/
noncomputable def R_3p (Z r : ℝ) : ℝ :=
  r * (1 - Z * r / 6) * Real.exp (-Z * r / 3)
noncomputable def R_3p' (Z r : ℝ) : ℝ :=
  (1 - 2 * Z * r / 3 + Z ^ 2 * r ^ 2 / 18) * Real.exp (-Z * r / 3)
noncomputable def R_3p'' (Z r : ℝ) : ℝ :=
  (-Z + Z ^ 2 * r / 3 - Z ^ 3 * r ^ 2 / 54) * Real.exp (-Z * r / 3)

/-- Unnormalized `3d` radial wavefunction `R_{3,2}(r) = r^2 exp(-Z r / 3)`. -/
noncomputable def R_3d (Z r : ℝ) : ℝ := r ^ 2 * Real.exp (-Z * r / 3)
noncomputable def R_3d' (Z r : ℝ) : ℝ := (2 * r - Z * r ^ 2 / 3) * Real.exp (-Z * r / 3)
noncomputable def R_3d'' (Z r : ℝ) : ℝ := (2 - 4 * Z * r / 3 + Z ^ 2 * r ^ 2 / 9) * Real.exp (-Z * r / 3)

private lemma poly2_exp_hasDerivAt (a b c α r : ℝ) :
    HasDerivAt
      (fun x : ℝ => (a + b * x + c * x ^ 2) * Real.exp (-α * x))
      (((b - α * a) + (2 * c - α * b) * r + (-α * c) * r ^ 2) * Real.exp (-α * r)) r := by
  have hid : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  have hlin : HasDerivAt (fun x : ℝ => a + b * x) b r := by
    have hb : HasDerivAt (fun x : ℝ => b * x) (b * 1) r := hid.const_mul b
    exact ((hasDerivAt_const r a).add hb).congr_deriv (by ring)
  have hquad : HasDerivAt (fun x : ℝ => c * x ^ 2) (2 * c * r) r := by
    have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℝ) * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
    have hmul : HasDerivAt (fun x : ℝ => c * x ^ 2) (c * ((2 : ℝ) * r ^ (2 - 1))) r := hx2.const_mul c
    exact hmul.congr_deriv (by simp; ring)
  have hp : HasDerivAt (fun x : ℝ => a + b * x + c * x ^ 2) (b + 2 * c * r) r := hlin.add hquad
  have he : HasDerivAt (fun x : ℝ => Real.exp (-α * x)) (-α * Real.exp (-α * r)) r := by
    have harg : HasDerivAt (fun x : ℝ => -α * x) (-α) r :=
      (hid.const_mul (-α)).congr_deriv (by ring)
    exact harg.exp.congr_deriv (by ring)
  exact (hp.mul he).congr_deriv (by ring)

private lemma radial_states_hasDerivAt (Z r : ℝ) :
    (HasDerivAt (R_1s Z) (R_1s' Z r) r ∧ HasDerivAt (R_1s' Z) (R_1s'' Z r) r) ∧
    (HasDerivAt (R_2s Z) (R_2s' Z r) r ∧ HasDerivAt (R_2s' Z) (R_2s'' Z r) r) ∧
    (HasDerivAt (R_2p Z) (R_2p' Z r) r ∧ HasDerivAt (R_2p' Z) (R_2p'' Z r) r) ∧
    (HasDerivAt (R_3s Z) (R_3s' Z r) r ∧ HasDerivAt (R_3s' Z) (R_3s'' Z r) r) ∧
    (HasDerivAt (R_3p Z) (R_3p' Z r) r ∧ HasDerivAt (R_3p' Z) (R_3p'' Z r) r) ∧
    (HasDerivAt (R_3d Z) (R_3d' Z r) r ∧ HasDerivAt (R_3d' Z) (R_3d'' Z r) r) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hf : R_1s Z = fun x => (1 + 0 * x + 0 * x ^ 2) * Real.exp (-Z * x) := by
      funext x; unfold R_1s; ring
    rw [hf]
    exact (poly2_exp_hasDerivAt 1 0 0 Z r).congr_deriv (by unfold R_1s'; ring)
  · have hf : R_1s' Z = fun x => (-Z + 0 * x + 0 * x ^ 2) * Real.exp (-Z * x) := by
      funext x; unfold R_1s'; ring
    rw [hf]
    exact (poly2_exp_hasDerivAt (-Z) 0 0 Z r).congr_deriv (by unfold R_1s''; ring)
  · have hf : R_2s Z = fun x => (1 + (-Z / 2) * x + 0 * x ^ 2) * Real.exp (-(Z / 2) * x) := by
      funext x; unfold R_2s; congr 1 <;> ring
    rw [hf]
    exact (poly2_exp_hasDerivAt 1 (-Z / 2) 0 (Z / 2) r).congr_deriv (by
      unfold R_2s'; rw [show -(Z / 2) * r = -Z * r / 2 by ring]; ring)
  · have hf : R_2s' Z = fun x => (-Z + (Z ^ 2 / 4) * x + 0 * x ^ 2) * Real.exp (-(Z / 2) * x) := by
      funext x; unfold R_2s'; congr 1 <;> ring
    rw [hf]
    exact (poly2_exp_hasDerivAt (-Z) (Z ^ 2 / 4) 0 (Z / 2) r).congr_deriv (by
      unfold R_2s''; rw [show -(Z / 2) * r = -Z * r / 2 by ring]; ring)
  · have hf : R_2p Z = fun x => (0 + 1 * x + 0 * x ^ 2) * Real.exp (-(Z / 2) * x) := by
      funext x; unfold R_2p; congr 1 <;> ring
    rw [hf]
    exact (poly2_exp_hasDerivAt 0 1 0 (Z / 2) r).congr_deriv (by
      unfold R_2p'; rw [show -(Z / 2) * r = -Z * r / 2 by ring]; ring)
  · have hf : R_2p' Z = fun x => (1 + (-Z / 2) * x + 0 * x ^ 2) * Real.exp (-(Z / 2) * x) := by
      funext x; unfold R_2p'; congr 1 <;> ring
    rw [hf]
    exact (poly2_exp_hasDerivAt 1 (-Z / 2) 0 (Z / 2) r).congr_deriv (by
      unfold R_2p''; rw [show -(Z / 2) * r = -Z * r / 2 by ring]; ring)
  · have hf : R_3s Z =
        fun x => (1 + (-2 * Z / 3) * x + (2 * Z ^ 2 / 27) * x ^ 2) * Real.exp (-(Z / 3) * x) := by
      funext x; unfold R_3s; congr 1 <;> ring
    rw [hf]
    exact (poly2_exp_hasDerivAt 1 (-2 * Z / 3) (2 * Z ^ 2 / 27) (Z / 3) r).congr_deriv (by
      unfold R_3s'; rw [show -(Z / 3) * r = -Z * r / 3 by ring]; ring)
  · have hf : R_3s' Z =
        fun x => (-Z + (10 * Z ^ 2 / 27) * x + (-2 * Z ^ 3 / 81) * x ^ 2) * Real.exp (-(Z / 3) * x) := by
      funext x; unfold R_3s'; congr 1 <;> ring
    rw [hf]
    exact (poly2_exp_hasDerivAt (-Z) (10 * Z ^ 2 / 27) (-2 * Z ^ 3 / 81) (Z / 3) r).congr_deriv (by
      unfold R_3s''; rw [show -(Z / 3) * r = -Z * r / 3 by ring]; ring)
  · have hf : R_3p Z = fun x => (0 + 1 * x + (-Z / 6) * x ^ 2) * Real.exp (-(Z / 3) * x) := by
      funext x; unfold R_3p; congr 1 <;> ring
    rw [hf]
    exact (poly2_exp_hasDerivAt 0 1 (-Z / 6) (Z / 3) r).congr_deriv (by
      unfold R_3p'; rw [show -(Z / 3) * r = -Z * r / 3 by ring]; ring)
  · have hf : R_3p' Z =
        fun x => (1 + (-2 * Z / 3) * x + (Z ^ 2 / 18) * x ^ 2) * Real.exp (-(Z / 3) * x) := by
      funext x; unfold R_3p'; congr 1 <;> ring
    rw [hf]
    exact (poly2_exp_hasDerivAt 1 (-2 * Z / 3) (Z ^ 2 / 18) (Z / 3) r).congr_deriv (by
      unfold R_3p''; rw [show -(Z / 3) * r = -Z * r / 3 by ring]; ring)
  · have hf : R_3d Z = fun x => (0 + 0 * x + 1 * x ^ 2) * Real.exp (-(Z / 3) * x) := by
      funext x; unfold R_3d; congr 1 <;> ring
    rw [hf]
    exact (poly2_exp_hasDerivAt 0 0 1 (Z / 3) r).congr_deriv (by
      unfold R_3d'; rw [show -(Z / 3) * r = -Z * r / 3 by ring]; ring)
  · have hf : R_3d' Z = fun x => (0 + 2 * x + (-Z / 3) * x ^ 2) * Real.exp (-(Z / 3) * x) := by
      funext x; unfold R_3d'; congr 1 <;> ring
    rw [hf]
    exact (poly2_exp_hasDerivAt 0 2 (-Z / 3) (Z / 3) r).congr_deriv (by
      unfold R_3d''; rw [show -(Z / 3) * r = -Z * r / 3 by ring]; ring)

private lemma int_r_pow_exp_neg (k : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-(c * r))) = (Nat.factorial k : ℝ) / c ^ (k + 1) := by
  have hpow : Set.EqOn
      (fun r : ℝ => r ^ (((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-(c * r)))
      (fun r : ℝ => r ^ k * Real.exp (-(c * r))) (Set.Ioi 0) := by
    intro r _
    dsimp only
    rw [show (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpow,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hc]
  have hG : Real.Gamma ((k + 1 : ℕ) : ℝ) = (Nat.factorial k : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial k]
  have hp : (1 / c) ^ ((k + 1 : ℕ) : ℝ) = 1 / c ^ (k + 1) := by
    rw [Real.rpow_natCast, _root_.one_div_pow]
  rw [hG, hp]
  ring

private lemma integrable_r_pow_exp_neg (k : ℕ) {c : ℝ} (hc : 0 < c) :
    MeasureTheory.Integrable (fun r : ℝ => r ^ k * Real.exp (-(c * r)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine MeasureTheory.Integrable.of_integral_ne_zero ?_
  change (∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-(c * r))) ≠ 0
  rw [int_r_pow_exp_neg k hc]
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  positivity

/-- **Theorem 1 (`Hydrogen_Radial_Eigenstates_And_SO4_Degeneracy`, `CRY-165`):**
Explicit `n = 1, 2, 3` (`l < n`) 3D radial Coulomb eigenstates (`1s, 2s, 2p, 3s, 3p, 3d`) with verified
`HasDerivAt` 1st and 2nd derivatives, exact Coulomb eigenvalues `-Z^2 / (2 n^2)` (`SO(4)` accidental
`2s = 2p` and `3s = 3p = 3d` shell degeneracies), radial nodes, exact `1s` normalization `1 / (4 Z^3)`,
`⟨1/r⟩_{1s} = Z`, Virial theorem `⟨T⟩_{1s} = Z^2/2 = -E_1` and `⟨V⟩_{1s} = -Z^2 = 2 E_1`, and
`⟨1s | 2s⟩ = 0` orthogonality. -/
theorem Hydrogen_Radial_Eigenstates_And_SO4_Degeneracy :
    (∀ Z r : ℝ,
      (HasDerivAt (R_1s Z) (R_1s' Z r) r ∧ HasDerivAt (R_1s' Z) (R_1s'' Z r) r) ∧
      (HasDerivAt (R_2s Z) (R_2s' Z r) r ∧ HasDerivAt (R_2s' Z) (R_2s'' Z r) r) ∧
      (HasDerivAt (R_2p Z) (R_2p' Z r) r ∧ HasDerivAt (R_2p' Z) (R_2p'' Z r) r) ∧
      (HasDerivAt (R_3s Z) (R_3s' Z r) r ∧ HasDerivAt (R_3s' Z) (R_3s'' Z r) r) ∧
      (HasDerivAt (R_3p Z) (R_3p' Z r) r ∧ HasDerivAt (R_3p' Z) (R_3p'' Z r) r) ∧
      (HasDerivAt (R_3d Z) (R_3d' Z r) r ∧ HasDerivAt (R_3d' Z) (R_3d'' Z r) r)) ∧
    (∀ Z r : ℝ, 0 < Z → 0 < r →
      H_rad Z 0 (R_1s Z) (R_1s' Z) (R_1s'' Z) r = E_n Z 1 * R_1s Z r ∧
      H_rad Z 0 (R_2s Z) (R_2s' Z) (R_2s'' Z) r = E_n Z 2 * R_2s Z r ∧
      H_rad Z 1 (R_2p Z) (R_2p' Z) (R_2p'' Z) r = E_n Z 2 * R_2p Z r ∧
      H_rad Z 0 (R_3s Z) (R_3s' Z) (R_3s'' Z) r = E_n Z 3 * R_3s Z r ∧
      H_rad Z 1 (R_3p Z) (R_3p' Z) (R_3p'' Z) r = E_n Z 3 * R_3p Z r ∧
      H_rad Z 2 (R_3d Z) (R_3d' Z) (R_3d'' Z) r = E_n Z 3 * R_3d Z r ∧
      E_n Z 2 = -(Z ^ 2 / 8) ∧ E_n Z 3 = -(Z ^ 2 / 18) ∧
      0 < R_1s Z r ∧ 0 < R_2p Z r ∧ 0 < R_3d Z r) ∧
    (∀ Z : ℝ, 0 < Z →
      R_2s Z (2 / Z) = 0 ∧ R_3p Z (6 / Z) = 0 ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (R_1s Z r) ^ 2) = 1 / (4 * Z ^ 3) ∧
      (4 * Z ^ 3) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (1 / r) * (R_1s Z r) ^ 2) = Z ∧
      (4 * Z ^ 3) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (-Z / r) * (R_1s Z r) ^ 2) = 2 * E_n Z 1 ∧
      (4 * Z ^ 3) * (∫ r in Set.Ioi (0 : ℝ),
        r ^ 2 * R_1s Z r * (-(1 / 2 : ℝ) * (R_1s'' Z r + (2 / r) * R_1s' Z r))) = -E_n Z 1 ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * R_1s Z r * R_2s Z r) = 0) := by
  refine ⟨radial_states_hasDerivAt, fun Z r hZ hr => ?_, fun Z hZ => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold H_rad E_n R_1s R_1s' R_1s''; push_cast; field_simp [hr.ne']; ring
    · unfold H_rad E_n R_2s R_2s' R_2s''; push_cast; field_simp [hr.ne']; ring
    · unfold H_rad E_n R_2p R_2p' R_2p''; push_cast; field_simp [hr.ne']; ring
    · unfold H_rad E_n R_3s R_3s' R_3s''; push_cast; field_simp [hr.ne']; ring
    · unfold H_rad E_n R_3p R_3p' R_3p''; push_cast; field_simp [hr.ne']; ring
    · unfold H_rad E_n R_3d R_3d' R_3d''; push_cast; field_simp [hr.ne']; ring
    · unfold E_n; norm_num; ring
    · unfold E_n; norm_num; ring
    · unfold R_1s; exact Real.exp_pos _
    · unfold R_2p; exact mul_pos hr (Real.exp_pos _)
    · unfold R_3d; exact mul_pos (pow_pos hr 2) (Real.exp_pos _)
  · have h2s_node : R_2s Z (2 / Z) = 0 := by
      unfold R_2s
      rw [show Z * (2 / Z) / 2 = 1 by field_simp [hZ.ne'], sub_self, zero_mul]
    have h3p_node : R_3p Z (6 / Z) = 0 := by
      unfold R_3p
      rw [show Z * (6 / Z) / 6 = 1 by field_simp [hZ.ne'], sub_self, mul_zero, zero_mul]
    have hc2 : 0 < 2 * Z := by positivity
    have hc32 : 0 < (3 / 2 : ℝ) * Z := by positivity
    have hexp2 (r : ℝ) : Real.exp (-Z * r) ^ 2 = Real.exp (-((2 * Z) * r)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hnorm_eq : Set.EqOn
        (fun r : ℝ => r ^ 2 * (R_1s Z r) ^ 2)
        (fun r : ℝ => r ^ 2 * Real.exp (-((2 * Z) * r))) (Set.Ioi 0) := by
      intro r _
      dsimp only
      unfold R_1s
      rw [hexp2]
    have hnorm : (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (R_1s Z r) ^ 2) = 1 / (4 * Z ^ 3) := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hnorm_eq, int_r_pow_exp_neg 2 hc2]
      norm_num [Nat.factorial]; ring
    have hinv_eq : Set.EqOn
        (fun r : ℝ => r ^ 2 * (1 / r) * (R_1s Z r) ^ 2)
        (fun r : ℝ => r ^ 1 * Real.exp (-((2 * Z) * r))) (Set.Ioi 0) := by
      intro r hr
      dsimp only
      have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
      unfold R_1s
      rw [hexp2]
      field_simp [hr0]
    have hinv : (4 * Z ^ 3) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (1 / r) * (R_1s Z r) ^ 2) = Z := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hinv_eq, int_r_pow_exp_neg 1 hc2]
      norm_num [Nat.factorial]; field_simp [hZ.ne']; ring
    have hV_eq : Set.EqOn
        (fun r : ℝ => r ^ 2 * (-Z / r) * (R_1s Z r) ^ 2)
        (fun r : ℝ => (-Z) * (r ^ 1 * Real.exp (-((2 * Z) * r)))) (Set.Ioi 0) := by
      intro r hr
      dsimp only
      have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
      unfold R_1s
      rw [hexp2]
      field_simp [hr0]
    have hV : (4 * Z ^ 3) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (-Z / r) * (R_1s Z r) ^ 2) = 2 * E_n Z 1 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hV_eq,
        MeasureTheory.integral_const_mul, int_r_pow_exp_neg 1 hc2]
      unfold E_n
      norm_num [Nat.factorial]
      field_simp [hZ.ne']; ring
    have hT_eq : Set.EqOn
        (fun r : ℝ => r ^ 2 * R_1s Z r * (-(1 / 2 : ℝ) * (R_1s'' Z r + (2 / r) * R_1s' Z r)))
        (fun r : ℝ => Z * (r ^ 1 * Real.exp (-((2 * Z) * r))) -
          (Z ^ 2 / 2) * (r ^ 2 * Real.exp (-((2 * Z) * r)))) (Set.Ioi 0) := by
      intro r hr
      dsimp only
      have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
      unfold R_1s R_1s' R_1s''
      have hexp : Real.exp (-Z * r) * Real.exp (-Z * r) = Real.exp (-((2 * Z) * r)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc r ^ 2 * Real.exp (-Z * r) *
            (-(1 / 2 : ℝ) * (Z ^ 2 * Real.exp (-Z * r) + (2 / r) * (-Z * Real.exp (-Z * r))))
          = (r ^ 2 * (-(1 / 2 : ℝ) * (Z ^ 2 - 2 * Z / r))) *
              (Real.exp (-Z * r) * Real.exp (-Z * r)) := by ring
        _ = (Z * r - (Z ^ 2 / 2) * r ^ 2) * Real.exp (-((2 * Z) * r)) := by
              rw [hexp]; field_simp [hr0]; ring
        _ = Z * (r ^ 1 * Real.exp (-((2 * Z) * r))) -
              (Z ^ 2 / 2) * (r ^ 2 * Real.exp (-((2 * Z) * r))) := by ring
    have hT : (4 * Z ^ 3) * (∫ r in Set.Ioi (0 : ℝ),
          r ^ 2 * R_1s Z r * (-(1 / 2 : ℝ) * (R_1s'' Z r + (2 / r) * R_1s' Z r))) = -E_n Z 1 := by
      have hi1 := (integrable_r_pow_exp_neg 1 hc2).const_mul Z
      have hi2 := (integrable_r_pow_exp_neg 2 hc2).const_mul (Z ^ 2 / 2)
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hT_eq,
        MeasureTheory.integral_sub hi1 hi2, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, int_r_pow_exp_neg 1 hc2, int_r_pow_exp_neg 2 hc2]
      unfold E_n
      norm_num [Nat.factorial]
      field_simp [hZ.ne']; ring
    have horth_eq : Set.EqOn
        (fun r : ℝ => r ^ 2 * R_1s Z r * R_2s Z r)
        (fun r : ℝ => (1 : ℝ) * (r ^ 2 * Real.exp (-(((3 / 2 : ℝ) * Z) * r))) -
          (Z / 2) * (r ^ 3 * Real.exp (-(((3 / 2 : ℝ) * Z) * r)))) (Set.Ioi 0) := by
      intro r _
      dsimp only
      unfold R_1s R_2s
      have hexp : Real.exp (-Z * r) * Real.exp (-Z * r / 2) = Real.exp (-(((3 / 2 : ℝ) * Z) * r)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc r ^ 2 * Real.exp (-Z * r) * ((1 - Z * r / 2) * Real.exp (-Z * r / 2))
          = (r ^ 2 * (1 - Z * r / 2)) * (Real.exp (-Z * r) * Real.exp (-Z * r / 2)) := by ring
        _ = (1 * r ^ 2 - (Z / 2) * r ^ 3) * Real.exp (-(((3 / 2 : ℝ) * Z) * r)) := by rw [hexp]; ring
        _ = (1 : ℝ) * (r ^ 2 * Real.exp (-(((3 / 2 : ℝ) * Z) * r))) -
              (Z / 2) * (r ^ 3 * Real.exp (-(((3 / 2 : ℝ) * Z) * r))) := by ring
    have horth : (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * R_1s Z r * R_2s Z r) = 0 := by
      have hi1 := (integrable_r_pow_exp_neg 2 hc32).const_mul (1 : ℝ)
      have hi2 := (integrable_r_pow_exp_neg 3 hc32).const_mul (Z / 2)
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi horth_eq,
        MeasureTheory.integral_sub hi1 hi2, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, int_r_pow_exp_neg 2 hc32, int_r_pow_exp_neg 3 hc32]
      norm_num [Nat.factorial]
      field_simp [hZ.ne']; ring
    exact ⟨h2s_node, h3p_node, hnorm, hinv, hV, hT, horth⟩


/-! ## §1b General Infeld-Hull / Coulomb SUSY Factorization and Shell Capacities (`2 n^2`) -/

/-- Reduced radial Coulomb Hamiltonian `H_u = -(1/2) u'' + (l(l+1)/(2 r^2) - Z/r) u` (`u = r R`). -/
noncomputable def H_u (Z : ℝ) (l : ℕ) (u u'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * u'' r + ((l * ((l : ℝ) + 1) : ℝ) / (2 * r ^ 2) - Z / r) * u r

/-- Infeld-Hull superpotential `w(r) = (l + 1)/r - Z/(l + 1)`. -/
noncomputable def w_IH (Z : ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  ((l : ℝ) + 1) / r - Z / ((l : ℝ) + 1)

/-- Derivative `w'(r) = -(l + 1)/r^2` of the Infeld-Hull superpotential. -/
noncomputable def w'_IH (l : ℕ) (r : ℝ) : ℝ :=
  -((l : ℝ) + 1) / r ^ 2

/-- First-order Infeld-Hull ladder lowering operator `A_l u = u' - w_l u = u' + (Z/(l+1) - (l+1)/r) u`. -/
noncomputable def A_lad (Z : ℝ) (l : ℕ) (u u' : ℝ → ℝ) (r : ℝ) : ℝ :=
  u' r - w_IH Z l r * u r

/-- Formal adjoint Infeld-Hull raising operator `A_l† v = -v' - w_l v = -v' + (Z/(l+1) - (l+1)/r) v`. -/
noncomputable def Adag_lad (Z : ℝ) (l : ℕ) (v v' : ℝ → ℝ) (r : ℝ) : ℝ :=
  -v' r - w_IH Z l r * v r

/-- Pointwise derivative of `A_lad Z l u u'` at `r ≠ 0`. -/
noncomputable def A_lad_deriv (Z : ℝ) (l : ℕ) (u u' u'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  u'' r - (w'_IH l r * u r + w_IH Z l r * u' r)

/-- Pointwise derivative of `Adag_lad Z l v v'` at `r ≠ 0`. -/
noncomputable def Adag_lad_deriv (Z : ℝ) (l : ℕ) (v v' v'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  -v'' r - (w'_IH l r * v r + w_IH Z l r * v' r)

/-- Maximal-`l` (`n = l + 1`) reduced circular ground state `u_{l+1, l}(r) = r^{l+1} exp(-Z r / (l + 1))`. -/
noncomputable def u_circ (Z : ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  r ^ (l + 1) * Real.exp (-Z * r / ((l : ℝ) + 1))

noncomputable def u_circ' (Z : ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  (((l : ℝ) + 1) * r ^ l + (-Z / ((l : ℝ) + 1)) * r ^ (l + 1)) * Real.exp (-Z * r / ((l : ℝ) + 1))

noncomputable def u_circ'' (Z : ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  ((l : ℝ) * ((l : ℝ) + 1) * r ^ (l - 1) - 2 * Z * r ^ l +
    (Z ^ 2 / ((l : ℝ) + 1) ^ 2) * r ^ (l + 1)) * Real.exp (-Z * r / ((l : ℝ) + 1))

private lemma u_circ_hasDerivAt (Z : ℝ) (l : ℕ) (r : ℝ) :
    HasDerivAt (u_circ Z l) (u_circ' Z l r) r ∧
    HasDerivAt (u_circ' Z l) (u_circ'' Z l r) r := by
  have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
  have hexp_eq : (fun x : ℝ => Real.exp (-Z * x / ((l : ℝ) + 1))) =
      fun x => Real.exp ((-Z / ((l : ℝ) + 1)) * x) := by
    funext x; congr 1; ring
  have he : HasDerivAt (fun x : ℝ => Real.exp (-Z * x / ((l : ℝ) + 1)))
      ((-Z / ((l : ℝ) + 1)) * Real.exp (-Z * r / ((l : ℝ) + 1))) r := by
    rw [hexp_eq]
    have hid : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
    have ha : HasDerivAt (fun x : ℝ => (-Z / ((l : ℝ) + 1)) * x) (-Z / ((l : ℝ) + 1)) r :=
      (hid.const_mul (-Z / ((l : ℝ) + 1))).congr_deriv (by ring)
    exact ha.exp.congr_deriv (by
      rw [show (-Z / ((l : ℝ) + 1)) * r = -Z * r / ((l : ℝ) + 1) by ring]; ring)
  have hp1 : HasDerivAt (fun x : ℝ => x ^ (l + 1)) (((l : ℝ) + 1) * r ^ l) r := by
    have h0 := hasDerivAt_pow (l + 1) r
    exact h0.congr_deriv (by rw [Nat.add_sub_cancel]; push_cast; ring)
  have hd1 : HasDerivAt (u_circ Z l) (u_circ' Z l r) r := by
    unfold u_circ
    exact (hp1.mul he).congr_deriv (by unfold u_circ'; ring)
  have hp2a : HasDerivAt (fun x : ℝ => ((l : ℝ) + 1) * x ^ l)
      (((l : ℝ) + 1) * ((l : ℝ) * r ^ (l - 1))) r :=
    (hasDerivAt_pow l r).const_mul ((l : ℝ) + 1)
  have hp2b : HasDerivAt (fun x : ℝ => (-Z / ((l : ℝ) + 1)) * x ^ (l + 1))
      ((-Z / ((l : ℝ) + 1)) * (((l : ℝ) + 1) * r ^ l)) r :=
    hp1.const_mul (-Z / ((l : ℝ) + 1))
  have hp2 : HasDerivAt
      (fun x : ℝ => ((l : ℝ) + 1) * x ^ l + (-Z / ((l : ℝ) + 1)) * x ^ (l + 1))
      ((l : ℝ) * ((l : ℝ) + 1) * r ^ (l - 1) - Z * r ^ l) r := by
    refine (hp2a.add hp2b).congr_deriv ?_
    field_simp [hl1]; ring
  have hd2 : HasDerivAt (u_circ' Z l) (u_circ'' Z l r) r := by
    unfold u_circ'
    refine (hp2.mul he).congr_deriv ?_
    unfold u_circ''
    field_simp [hl1]; ring
  exact ⟨hd1, hd2⟩

private lemma shell_orbital_sum (n : ℕ) :
    (∑ l ∈ Finset.range n, (2 * l + 1)) = n ^ 2 ∧
    (2 * ∑ l ∈ Finset.range n, (2 * l + 1)) = 2 * n ^ 2 := by
  have hs : (∑ l ∈ Finset.range n, (2 * l + 1)) = n ^ 2 := by
    induction n with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  exact ⟨hs, by rw [hs]⟩

/-- **Theorem 2 (`Hydrogen_InfeldHull_Factorization_And_ShellDegeneracy`, `CRY-165`):**
Proves the general Coulomb SUSY / Infeld-Hull factorization `(1/2) A_l† A_l - Z^2 / (2 (l+1)^2) = H_u(l)`
and intertwined partner `(1/2) A_l A_l† - Z^2 / (2 (l+1)^2) = H_u(l+1)` for ALL `l : ℕ`, `Z > 0`, `r > 0`,
exact reduced-to-3D identity `H_u(r f) = r H_rad(f)`, annihilation `A_l u_{l+1, l} = 0` giving
`-Z^2 / (2 (l+1)^2)` for every `n = l + 1 >= 1`, and exact shell capacity `2 n^2` (`2, 8, 18, 32, ...`). -/
theorem Hydrogen_InfeldHull_Factorization_And_ShellDegeneracy :
    (∀ (f f' f'' : ℝ → ℝ) (Z : ℝ) (l : ℕ) (r : ℝ), 0 < r →
      (HasDerivAt f (f' r) r → HasDerivAt f' (f'' r) r →
        HasDerivAt (fun x => x * f x) (f r + r * f' r) r ∧
        HasDerivAt (fun x => f x + x * f' x) (2 * f' r + r * f'' r) r) ∧
      H_u Z l (fun x => x * f x) (fun x => 2 * f' x + x * f'' x) r = r * H_rad Z l f f' f'' r) ∧
    (∀ (Z : ℝ) (l : ℕ) (u u' u'' : ℝ → ℝ) (r : ℝ), 0 < r →
      (HasDerivAt u (u' r) r → HasDerivAt u' (u'' r) r →
        HasDerivAt (A_lad Z l u u') (A_lad_deriv Z l u u' u'' r) r ∧
        HasDerivAt (Adag_lad Z l u u') (Adag_lad_deriv Z l u u' u'' r) r) ∧
      (1 / 2 : ℝ) * Adag_lad Z l (A_lad Z l u u') (A_lad_deriv Z l u u' u'') r -
        Z ^ 2 / (2 * ((l : ℝ) + 1) ^ 2) * u r = H_u Z l u u'' r ∧
      (1 / 2 : ℝ) * A_lad Z l (Adag_lad Z l u u') (Adag_lad_deriv Z l u u' u'') r -
        Z ^ 2 / (2 * ((l : ℝ) + 1) ^ 2) * u r = H_u Z (l + 1) u u'' r) ∧
    (∀ (Z : ℝ) (l : ℕ) (r : ℝ), 0 < r →
      HasDerivAt (u_circ Z l) (u_circ' Z l r) r ∧
      HasDerivAt (u_circ' Z l) (u_circ'' Z l r) r ∧
      A_lad Z l (u_circ Z l) (u_circ' Z l) r = 0 ∧
      H_u Z l (u_circ Z l) (u_circ'' Z l) r = E_n Z (l + 1) * u_circ Z l r) ∧
    (∀ n : ℕ, (∑ l ∈ Finset.range n, (2 * l + 1)) = n ^ 2 ∧
      (2 * ∑ l ∈ Finset.range n, (2 * l + 1)) = 2 * n ^ 2) ∧
    ((2 * ∑ l ∈ Finset.range 1, (2 * l + 1)) = 2 ∧
     (2 * ∑ l ∈ Finset.range 2, (2 * l + 1)) = 8 ∧
     (2 * ∑ l ∈ Finset.range 3, (2 * l + 1)) = 18 ∧
     (2 * ∑ l ∈ Finset.range 4, (2 * l + 1)) = 32) := by
  refine ⟨fun f f' f'' Z l r hr => ?_, fun Z l u u' u'' r hr => ?_, fun Z l r hr => ?_,
    shell_orbital_sum, ?_⟩
  · have hid : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
    refine ⟨fun hf hf' => ⟨?_, ?_⟩, ?_⟩
    · exact (hid.mul hf).congr_deriv (by ring)
    · exact (hf.add (hid.mul hf')).congr_deriv (by ring)
    · unfold H_u H_rad; field_simp [hr.ne']; ring
  · have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
    have hid : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
    have hw : HasDerivAt (w_IH Z l) (w'_IH l r) r := by
      unfold w_IH w'_IH
      have hdiv := (hasDerivAt_const r ((l : ℝ) + 1)).fun_div hid hr.ne'
      exact (hdiv.sub_const (Z / ((l : ℝ) + 1))).congr_deriv (by ring)
    refine ⟨fun hu hu' => ⟨?_, ?_⟩, ?_, ?_⟩
    · unfold A_lad A_lad_deriv; exact hu'.sub (hw.mul hu)
    · unfold Adag_lad Adag_lad_deriv; exact hu'.neg.sub (hw.mul hu)
    · unfold Adag_lad A_lad A_lad_deriv w_IH w'_IH H_u
      field_simp [hr.ne', hl1]; ring
    · unfold A_lad Adag_lad Adag_lad_deriv w_IH w'_IH H_u
      push_cast; field_simp [hr.ne', hl1]; ring
  · obtain ⟨hd1, hd2⟩ := u_circ_hasDerivAt Z l r
    have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
    have hA0 : A_lad Z l (u_circ Z l) (u_circ' Z l) r = 0 := by
      unfold A_lad w_IH u_circ u_circ'
      cases l with
      | zero => simp; field_simp [hr.ne']; ring
      | succ m =>
          rw [show r ^ (m + 1 + 1) = r * r ^ (m + 1) by rw [pow_succ']]
          field_simp [hr.ne', hl1]; ring
    have hEig : H_u Z l (u_circ Z l) (u_circ'' Z l) r = E_n Z (l + 1) * u_circ Z l r := by
      unfold H_u E_n u_circ u_circ''
      cases l with
      | zero => simp; field_simp [hr.ne']; ring
      | succ m =>
          have hpow1 : r ^ (m + 1) = r * r ^ m := pow_succ' r m
          have hpow2 : r ^ (m + 1 + 1) = r ^ 2 * r ^ m := by rw [pow_succ', hpow1]; ring
          rw [show m + 1 - 1 = m by omega, hpow1, hpow2]
          push_cast; field_simp [hr.ne', hl1]; ring
    exact ⟨hd1, hd2, hA0, hEig⟩
  · exact ⟨by norm_num [Finset.sum_range_succ], by norm_num [Finset.sum_range_succ],
      by norm_num [Finset.sum_range_succ], by norm_num [Finset.sum_range_succ]⟩


/-! ## §1c Rydberg Photon Transitions (Jaynes-Cummings `Photon.lean`) & `FCC12` Coulomb Bound State -/

/-- Rydberg transition photon energy `omegaRydberg Z n1 n2 = E_n Z n2 - E_n Z n1`. -/
noncomputable def omegaRydberg (Z : ℝ) (n1 n2 : ℕ) : ℝ :=
  E_n Z n2 - E_n Z n1

/-- Discrete `864`-site `FCC12` attractive Coulomb Hamiltonian `H_Coulomb_FCC g = -lapFCC - g * phiPoint0FCC`. -/
noncomputable def H_Coulomb_FCC (g : ℝ) (ψ : FCC12 → ℝ) (x : FCC12) : ℝ :=
  -lapFCC ψ x - g * phiPoint0FCC x * ψ x

/-- Real quadratic expectation `⟨ψ, H ψ⟩_{FCC12} = ∑ x, ψ x * (H ψ x)`. -/
def fccEnergyR (H : (FCC12 → ℝ) → (FCC12 → ℝ)) (ψ : FCC12 → ℝ) : ℝ :=
  ∑ x : FCC12, ψ x * H ψ x

/-- Real `L^2` squared norm `∑ x : FCC12, (ψ x)^2`. -/
def fccNormSqR (ψ : FCC12 → ℝ) : ℝ :=
  ∑ x : FCC12, ψ x * ψ x

/-- Site-`0` localized trial wavefunction `delta_0` on `FCC12`. -/
def delta0FCC : FCC12 → ℝ := Pi.single (0 : FCC12) (1 : ℝ)

/-- Constant `k = 0` delocalized state `x ↦ 1` on `FCC12`. -/
def const1FCC : FCC12 → ℝ := fun _ => 1

/-- **Theorem 3 (`Hydrogen_Rydberg_PhotonTransitions_And_FCC12_CoulombBoundState`, `CRY-165`):**
1. Rydberg photon transition spectrum (`Z > 0`, `1 <= n1 < n2`): positive energy
   `omegaRydberg Z n1 n2 = (Z^2 / 2)(1/n1^2 - 1/n2^2)`, exact Ritz combination law, Lyman-alpha
   `3/8 Z^2`, Balmer-alpha `5/72 Z^2`, and ratio `27/5`.
2. Direct link to `Photon.SinglePhoton_Absorption_Emission_JaynesCummings`: instantiates `H_JC` and
   `U_JC_block` at `ω = omegaRydberg Z n1 n2` proving exact `100%` single-photon absorption and emission.
3. Direct discrete `FCC12` (`864`-site) Coulomb bound state via `lapFCC` and `phiPoint0FCC`
   (`CoulombAndPeierls`): free (`g = 0`) kinetic energy is `>= 0` (zero iff constant), whereas
   `H_Coulomb_FCC g` on `delta0FCC` has Rayleigh quotient `12 - g`, strictly `< 0` for `g > 12` and
   strictly below the delocalized `k = 0` state `-g / 864` for `g > 10368 / 863`. -/
theorem Hydrogen_Rydberg_PhotonTransitions_And_FCC12_CoulombBoundState :
    (∀ (Z : ℝ) (n1 n2 n3 : ℕ),
      omegaRydberg Z n1 n2 = (Z ^ 2 / 2) * (1 / (n1 : ℝ) ^ 2 - 1 / (n2 : ℝ) ^ 2) ∧
      omegaRydberg Z n1 n3 = omegaRydberg Z n1 n2 + omegaRydberg Z n2 n3) ∧
    (∀ (Z : ℝ) (n1 n2 : ℕ), 0 < Z → 1 ≤ n1 → n1 < n2 →
      0 < omegaRydberg Z n1 n2 ∧
      omegaRydberg Z 1 2 = (3 / 8 : ℝ) * Z ^ 2 ∧
      omegaRydberg Z 2 3 = (5 / 72 : ℝ) * Z ^ 2 ∧
      omegaRydberg Z 1 2 / omegaRydberg Z 2 3 = (27 / 5 : ℝ) ∧
      (∀ (n : ℕ) (g_c t : ℝ), 0 < g_c →
        let ω := omegaRydberg Z n1 n2
        let t_abs := Real.pi / (2 * (g_c * Real.sqrt ((n + 1 : ℕ) : ℝ)))
        let t_em := Real.pi / (2 * g_c)
        (U_JC_block n ω g_c t)ᴴ * U_JC_block n ω g_c t = 1 ∧
        ‖(U_JC_block n ω g_c t_abs *ᵥ ![1, 0]) 1‖ ^ 2 = 1 ∧
        ‖(U_JC_block 0 ω g_c t_em *ᵥ ![0, 1]) 0‖ ^ 2 = 1 ∧
        expVal (H_spin_E12 ω) (U_JC_block 0 ω g_c t_em *ᵥ ![1, 0]) = ω)) ∧
    ((∀ ψ : FCC12 → ℝ,
        0 ≤ fccEnergyR (H_Coulomb_FCC 0) ψ ∧
        (fccEnergyR (H_Coulomb_FCC 0) ψ = 0 ↔ ∃ c : ℝ, ∀ x : FCC12, ψ x = c)) ∧
      (∀ (g : ℝ) (ψ : FCC12 → ℝ),
        fccEnergyR (H_Coulomb_FCC g) ψ = fccEnergyR (H_Coulomb_FCC 0) ψ - g * (ψ 0) ^ 2) ∧
      (∀ g : ℝ,
        fccNormSqR delta0FCC = 1 ∧
        fccEnergyR (H_Coulomb_FCC g) delta0FCC = 12 - g ∧
        fccNormSqR const1FCC = 864 ∧
        fccEnergyR (H_Coulomb_FCC g) const1FCC = -g ∧
        (12 < g → fccEnergyR (H_Coulomb_FCC g) delta0FCC / fccNormSqR delta0FCC < 0) ∧
        (10368 / 863 < g →
          fccEnergyR (H_Coulomb_FCC g) delta0FCC / fccNormSqR delta0FCC <
            fccEnergyR (H_Coulomb_FCC g) const1FCC / fccNormSqR const1FCC))) := by
  refine ⟨fun Z n1 n2 n3 => ⟨?_, ?_⟩, fun Z n1 n2 hZ hn1 h12 => ?_, ⟨?_, ?_, ?_⟩⟩
  · unfold omegaRydberg E_n; ring
  · unfold omegaRydberg E_n; ring
  · have hn1_r : (0 : ℝ) < (n1 : ℝ) := by positivity
    have hn12_r : (n1 : ℝ) < (n2 : ℝ) := by exact_mod_cast h12
    have hsq : (n1 : ℝ) ^ 2 < (n2 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hn12_r
    have hinv : 1 / (n2 : ℝ) ^ 2 < 1 / (n1 : ℝ) ^ 2 := one_div_lt_one_div_of_lt (by positivity) hsq
    have hom_pos : 0 < omegaRydberg Z n1 n2 := by
      rw [show omegaRydberg Z n1 n2 = (Z ^ 2 / 2) * (1 / (n1 : ℝ) ^ 2 - 1 / (n2 : ℝ) ^ 2) from by
        unfold omegaRydberg E_n; ring]
      exact mul_pos (by positivity) (sub_pos.mpr hinv)
    have hly : omegaRydberg Z 1 2 = (3 / 8 : ℝ) * Z ^ 2 := by
      unfold omegaRydberg E_n; norm_num; ring
    have hba : omegaRydberg Z 2 3 = (5 / 72 : ℝ) * Z ^ 2 := by
      unfold omegaRydberg E_n; norm_num; ring
    have hrat : omegaRydberg Z 1 2 / omegaRydberg Z 2 3 = (27 / 5 : ℝ) := by
      rw [hly, hba]; field_simp [hZ.ne']; norm_num
    refine ⟨hom_pos, hly, hba, hrat, fun n g_c t hg => ?_⟩
    have hJC := SinglePhoton_Absorption_Emission_JaynesCummings
    have hU := hJC.2.2.1 n (omegaRydberg Z n1 n2) g_c t 0 0
    have hR := hJC.2.2.2 n (omegaRydberg Z n1 n2) g_c t
    exact ⟨hU.2.1, (hR.2.2.1 hg).1, (hR.2.2.2 hg).1, (hR.2.2.2 hg).2.2.2.2⟩
  · intro ψ
    have hPoi := CleanCrystal_LorentzForce_PeierlsFlux_BorisPush_And_FCC12_CoulombPoisson.2.2.1
    have h0eq : fccEnergyR (H_Coulomb_FCC 0) ψ = ∑ x : FCC12, ψ x * (-lapFCC ψ x) := by
      unfold fccEnergyR H_Coulomb_FCC
      refine Finset.sum_congr rfl fun x _ => by ring
    refine ⟨?_, ?_⟩
    · rw [h0eq]; exact hPoi.2.1 ψ
    · rw [h0eq]
      constructor
      · intro hz
        have hgreen := hPoi.1 ψ ψ
        rw [hz] at hgreen
        have hedge : edgeInner (d0FCC ψ) (d0FCC ψ) = 0 := by linarith
        have hxe : ∀ x : FCC12, ∀ e : Fin 12, d0FCC ψ x e = 0 := by
          unfold edgeInner at hedge
          have houter := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
            Finset.sum_nonneg fun e _ => mul_self_nonneg (d0FCC ψ x e)).mp hedge
          intro x e
          have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ =>
            mul_self_nonneg (d0FCC ψ x e')).mp (houter x (Finset.mem_univ x))
          exact mul_self_eq_zero.mp (hinner e (Finset.mem_univ e))
        have hlap0 : ∀ x : FCC12, lapFCC ψ x = lapFCC (fun _ => (0 : ℝ)) x := fun x => by
          unfold lapFCC divFCC
          have h1 : (∑ e : Fin 12, d0FCC ψ x e) = 0 :=
            Finset.sum_eq_zero fun e _ => hxe x e
          have h2 : (∑ e : Fin 12, d0FCC (fun _ => (0 : ℝ)) x e) = 0 := by
            unfold d0FCC; simp
          rw [h1, h2]
        obtain ⟨c, hc⟩ := hPoi.2.2.2.1 ψ (fun _ => 0) hlap0
        exact ⟨c, fun x => by simpa using hc x⟩
      · rintro ⟨c, hc⟩
        have hd0 : ∀ x e, d0FCC ψ x e = 0 := fun x e => by
          unfold d0FCC; rw [hc (x + fccShiftVec e), hc x, sub_self]
        rw [hPoi.1 ψ ψ]
        unfold edgeInner
        simp [hd0]
  · intro g ψ
    have hsplit : fccEnergyR (H_Coulomb_FCC g) ψ =
        (∑ x : FCC12, ψ x * (-lapFCC ψ x)) - ∑ x : FCC12, g * phiPoint0FCC x * (ψ x * ψ x) := by
      unfold fccEnergyR H_Coulomb_FCC
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have h0eq : fccEnergyR (H_Coulomb_FCC 0) ψ = ∑ x : FCC12, ψ x * (-lapFCC ψ x) := by
      unfold fccEnergyR H_Coulomb_FCC; refine Finset.sum_congr rfl fun x _ => by ring
    have hdelta : (∑ x : FCC12, g * phiPoint0FCC x * (ψ x * ψ x)) = g * (ψ 0) ^ 2 := by
      rw [Finset.sum_eq_single (0 : FCC12)]
      · unfold phiPoint0FCC; rw [Pi.single_eq_same]; ring
      · intro x _ hx; unfold phiPoint0FCC; rw [Pi.single_eq_of_ne hx, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ (0 : FCC12)) h
    rw [hsplit, h0eq, hdelta]
  · intro g
    have hPoi := CleanCrystal_LorentzForce_PeierlsFlux_BorisPush_And_FCC12_CoulombPoisson.2.2.1
    have hcard : Fintype.card FCC12 = 864 :=
      CleanCrystal_Feynman_SumOverPaths_FCC12_And_BCC12.2.2.1.1.1
    have hdn : fccNormSqR delta0FCC = 1 := by
      unfold fccNormSqR delta0FCC
      rw [Finset.sum_eq_single (0 : FCC12)]
      · simp
      · intro x _ hx; rw [Pi.single_eq_of_ne hx, mul_zero]
      · intro h; exact absurd (Finset.mem_univ (0 : FCC12)) h
    have hde : fccEnergyR (H_Coulomb_FCC g) delta0FCC = 12 - g := by
      unfold fccEnergyR H_Coulomb_FCC delta0FCC
      rw [Finset.sum_eq_single (0 : FCC12)]
      · have hphi : (Pi.single (0 : FCC12) (1 : ℝ) : FCC12 → ℝ) = phiPoint0FCC := rfl
        rw [Pi.single_eq_same, one_mul, hphi, hPoi.2.2.2.2.1]
        unfold phiPoint0FCC
        rw [Pi.single_eq_same]
        ring
      · intro x _ hx; rw [Pi.single_eq_of_ne hx, zero_mul]
      · intro h; exact absurd (Finset.mem_univ (0 : FCC12)) h
    have hcn : fccNormSqR const1FCC = 864 := by
      unfold fccNormSqR const1FCC
      rw [show (∑ _x : FCC12, (1 : ℝ) * 1) = (Fintype.card FCC12 : ℝ) by
        simp [Finset.sum_const, Finset.card_univ]]
      exact_mod_cast hcard
    have hce : fccEnergyR (H_Coulomb_FCC g) const1FCC = -g := by
      have h0c : fccEnergyR (H_Coulomb_FCC 0) const1FCC = 0 := by
        have hlap : ∀ x : FCC12, lapFCC const1FCC x = 0 := fun x => by
          unfold lapFCC divFCC d0FCC const1FCC; simp
        unfold fccEnergyR H_Coulomb_FCC
        simp only [zero_mul, sub_zero]
        exact Finset.sum_eq_zero fun x _ => by rw [hlap x, neg_zero, mul_zero]
      have hsplit : fccEnergyR (H_Coulomb_FCC g) const1FCC =
          fccEnergyR (H_Coulomb_FCC 0) const1FCC - g * (const1FCC 0) ^ 2 := by
        unfold fccEnergyR H_Coulomb_FCC
        have he1 : (∑ x : FCC12, const1FCC x * (-lapFCC const1FCC x - g * phiPoint0FCC x * const1FCC x)) =
            (∑ x : FCC12, const1FCC x * (-lapFCC const1FCC x)) -
              ∑ x : FCC12, g * phiPoint0FCC x * (const1FCC x * const1FCC x) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
        have he2 : (∑ x : FCC12, const1FCC x * (-lapFCC const1FCC x - 0 * phiPoint0FCC x * const1FCC x)) =
            ∑ x : FCC12, const1FCC x * (-lapFCC const1FCC x) :=
          Finset.sum_congr rfl fun _ _ => by ring
        have hB : (∑ x : FCC12, g * phiPoint0FCC x * (const1FCC x * const1FCC x)) =
            g * (const1FCC 0) ^ 2 := by
          rw [Finset.sum_eq_single (0 : FCC12)]
          · unfold phiPoint0FCC const1FCC; rw [Pi.single_eq_same]; ring
          · intro x _ hx; unfold phiPoint0FCC; rw [Pi.single_eq_of_ne hx, mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ (0 : FCC12)) h
        rw [he1, he2, hB]
      rw [hsplit, h0c]
      unfold const1FCC; ring
    refine ⟨hdn, hde, hcn, hce, fun hg => ?_, fun hg => ?_⟩
    · rw [hde, hdn, div_one]; linarith
    · rw [hde, hdn, hce, hcn, div_one]; linarith

/-- **Headline Wave 8A Hydrogen Atom Theorem (`CRY-165` / `QUA-108`, `shape, not a result`):**
Combines explicit `1s..3d` 3D radial Coulomb eigenstates (`SO(4)` accidental degeneracy, `1s` norm,
Virial theorem, `1s-2s` orthogonality), general `l : ℕ` Infeld-Hull SUSY factorization & `2 n^2` shell
capacity, Rydberg Jaynes-Cummings single-photon transitions, and the discrete `FCC12` (`864`-site)
Coulomb bound state below the free continuum floor `0`. -/
theorem HydrogenAtom_RadialCoulombSpectrum_SO4Factorization_RydbergPhoton_And_FCC12BoundState :
    (∀ Z r : ℝ,
      (HasDerivAt (R_1s Z) (R_1s' Z r) r ∧ HasDerivAt (R_1s' Z) (R_1s'' Z r) r) ∧
      (HasDerivAt (R_2s Z) (R_2s' Z r) r ∧ HasDerivAt (R_2s' Z) (R_2s'' Z r) r) ∧
      (HasDerivAt (R_2p Z) (R_2p' Z r) r ∧ HasDerivAt (R_2p' Z) (R_2p'' Z r) r) ∧
      (HasDerivAt (R_3s Z) (R_3s' Z r) r ∧ HasDerivAt (R_3s' Z) (R_3s'' Z r) r) ∧
      (HasDerivAt (R_3p Z) (R_3p' Z r) r ∧ HasDerivAt (R_3p' Z) (R_3p'' Z r) r) ∧
      (HasDerivAt (R_3d Z) (R_3d' Z r) r ∧ HasDerivAt (R_3d' Z) (R_3d'' Z r) r)) ∧
    (∀ Z r : ℝ, 0 < Z → 0 < r →
      H_rad Z 0 (R_1s Z) (R_1s' Z) (R_1s'' Z) r = E_n Z 1 * R_1s Z r ∧
      H_rad Z 0 (R_2s Z) (R_2s' Z) (R_2s'' Z) r = E_n Z 2 * R_2s Z r ∧
      H_rad Z 1 (R_2p Z) (R_2p' Z) (R_2p'' Z) r = E_n Z 2 * R_2p Z r ∧
      H_rad Z 0 (R_3s Z) (R_3s' Z) (R_3s'' Z) r = E_n Z 3 * R_3s Z r ∧
      H_rad Z 1 (R_3p Z) (R_3p' Z) (R_3p'' Z) r = E_n Z 3 * R_3p Z r ∧
      H_rad Z 2 (R_3d Z) (R_3d' Z) (R_3d'' Z) r = E_n Z 3 * R_3d Z r) ∧
    (∀ Z : ℝ, 0 < Z →
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (R_1s Z r) ^ 2) = 1 / (4 * Z ^ 3) ∧
      (4 * Z ^ 3) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (1 / r) * (R_1s Z r) ^ 2) = Z ∧
      (4 * Z ^ 3) * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (-Z / r) * (R_1s Z r) ^ 2) = 2 * E_n Z 1 ∧
      (4 * Z ^ 3) * (∫ r in Set.Ioi (0 : ℝ),
        r ^ 2 * R_1s Z r * (-(1 / 2 : ℝ) * (R_1s'' Z r + (2 / r) * R_1s' Z r))) = -E_n Z 1 ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * R_1s Z r * R_2s Z r) = 0) ∧
    (∀ (Z : ℝ) (l : ℕ) (u u' u'' : ℝ → ℝ) (r : ℝ), 0 < r →
      (1 / 2 : ℝ) * Adag_lad Z l (A_lad Z l u u') (A_lad_deriv Z l u u' u'') r -
        Z ^ 2 / (2 * ((l : ℝ) + 1) ^ 2) * u r = H_u Z l u u'' r ∧
      (1 / 2 : ℝ) * A_lad Z l (Adag_lad Z l u u') (Adag_lad_deriv Z l u u' u'') r -
        Z ^ 2 / (2 * ((l : ℝ) + 1) ^ 2) * u r = H_u Z (l + 1) u u'' r ∧
      A_lad Z l (u_circ Z l) (u_circ' Z l) r = 0 ∧
      H_u Z l (u_circ Z l) (u_circ'' Z l) r = E_n Z (l + 1) * u_circ Z l r) ∧
    (∀ n : ℕ, (2 * ∑ l ∈ Finset.range n, (2 * l + 1)) = 2 * n ^ 2) ∧
    (∀ (Z : ℝ) (n1 n2 : ℕ), 0 < Z → 1 ≤ n1 → n1 < n2 →
      0 < omegaRydberg Z n1 n2 ∧
      omegaRydberg Z 1 2 / omegaRydberg Z 2 3 = (27 / 5 : ℝ) ∧
      (∀ g_c : ℝ, 0 < g_c →
        let ω := omegaRydberg Z n1 n2
        let t_em := Real.pi / (2 * g_c)
        expVal (H_spin_E12 ω) (U_JC_block 0 ω g_c t_em *ᵥ ![1, 0]) = ω)) ∧
    ((∀ ψ : FCC12 → ℝ,
        0 ≤ fccEnergyR (H_Coulomb_FCC 0) ψ ∧
        (fccEnergyR (H_Coulomb_FCC 0) ψ = 0 ↔ ∃ c : ℝ, ∀ x : FCC12, ψ x = c)) ∧
      (∀ g : ℝ, fccNormSqR delta0FCC = 1 ∧ fccEnergyR (H_Coulomb_FCC g) delta0FCC = 12 - g ∧
        (12 < g → fccEnergyR (H_Coulomb_FCC g) delta0FCC / fccNormSqR delta0FCC < 0))) := by
  have h1 := Hydrogen_Radial_Eigenstates_And_SO4_Degeneracy
  have h2 := Hydrogen_InfeldHull_Factorization_And_ShellDegeneracy
  have h3 := Hydrogen_Rydberg_PhotonTransitions_And_FCC12_CoulombBoundState
  refine ⟨h1.1, fun Z r hZ hr => ?_, fun Z hZ => ?_, fun Z l u u' u'' r hr => ?_,
    fun n => (h2.2.2.2.1 n).2, fun Z n1 n2 hZ hn1 h12 => ?_, ⟨h3.2.2.1, fun g => ?_⟩⟩
  · have hh := h1.2.1 Z r hZ hr
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1⟩
  · have hi := h1.2.2 Z hZ
    exact ⟨hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2⟩
  · have hf := h2.2.1 Z l u u' u'' r hr
    have hc := h2.2.2.1 Z l r hr
    exact ⟨hf.2.1, hf.2.2, hc.2.2.1, hc.2.2.2⟩
  · have hr := h3.2.1 Z n1 n2 hZ hn1 h12
    refine ⟨hr.1, hr.2.2.2.1, fun g_c hg => (hr.2.2.2.2 0 g_c 0 hg).2.2.2⟩
  · have hb := h3.2.2.2.2 g
    exact ⟨hb.1, hb.2.1, hb.2.2.2.2.1⟩

/-! ## §6 Bridge A1 Upgrade: Periodic-Poisson `green0FCC` Lattice Hydrogen, All-`g > 0` `1s` (`A_1g`) Bound State, Exact `O_h` `2p` (`T_1u`) Triplet, and `FCC` Continuum `3 / (2 * pi * r)` Prefactor -/

/-! ### §6a Zero-Mean `green0FCC` Lattice Hydrogen Hamiltonian (`H_Green_FCC`) -/

/-- Discrete `864`-site `FCC12` periodic-Poisson Hydrogen Hamiltonian
`H_Green_FCC g = -lapFCC - g * green0FCC` (`NewtonAndRedshift.green0FCC`). -/
noncomputable def H_Green_FCC (g : ℝ) (ψ : FCC12 → ℝ) (x : FCC12) : ℝ :=
  -lapFCC ψ x - g * green0FCC x * ψ x

/-- Real quadratic energy expectation `⟨ψ, H_Green_FCC g ψ⟩_{FCC12}` for `H_Green_FCC`. -/
noncomputable def fccGreenEnergy (g : ℝ) (ψ : FCC12 → ℝ) : ℝ :=
  ∑ x : FCC12, ψ x * H_Green_FCC g ψ x

/-- Real `L^2` inner product `∑ x : FCC12, φ x * ψ x` on `FCC12`. -/
def fccInnerR (φ ψ : FCC12 → ℝ) : ℝ :=
  ∑ x : FCC12, φ x * ψ x

/-- `L^2` squared sum `S_2 = ∑ x : FCC12, (green0FCC x)^2`. -/
noncomputable def green0SqSum : ℝ :=
  ∑ x : FCC12, green0FCC x ^ 2

/-- Cubic moment sum `S_3 = ∑ x : FCC12, (green0FCC x)^3`. -/
noncomputable def green0CubeSum : ℝ :=
  ∑ x : FCC12, green0FCC x ^ 3

/-- All-`g > 0` `A_1g` `1s` variational mixing amplitude
`eps1sGreen g = g * S_2 / (12 * green0FCC 0 + g * |S_3| + 1)`. -/
noncomputable def eps1sGreen (g : ℝ) : ℝ :=
  g * green0SqSum / (12 * green0FCC 0 + g * |green0CubeSum| + 1)

/-- All-`g > 0` `A_1g` `1s` variational trial state `x ↦ 1 + eps * green0FCC x`. -/
noncomputable def psi1sGreen (eps : ℝ) (x : FCC12) : ℝ :=
  1 + eps * green0FCC x

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma green0Nat_zero_val :
    green0Nat ((0 : FCC12).1 0).val ((0 : FCC12).1 1).val ((0 : FCC12).1 2).val =
      (106067118693367229 : ℤ) := by
  decide +kernel

private lemma green0Nat_shift_val :
    ∀ e : Fin 12,
      green0Nat ((fccShiftVec e).1 0).val ((fccShiftVec e).1 1).val ((fccShiftVec e).1 2).val =
        (20021554888987049 : ℤ) := by
  decide +kernel

private lemma green0FCC_sum_zero' : ∑ x : FCC12, green0FCC x = 0 :=
  FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall.2.1.1.2.1

private lemma green0FCC_poisson_eq' (x : FCC12) :
    -lapFCC green0FCC x = 12 * (if x = 0 then (1 : ℝ) else 0) - 12 / 864 := by
  have hN := FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall.2.1.1
  by_cases hx : x = 0
  · subst hx
    have h0 := hN.2.2.1
    simp only [↓reduceIte]
    linarith
  · have hx' := hN.2.2.2.1 x hx
    simp only [hx, ↓reduceIte]
    linarith

private lemma green0FCC_zero_eq :
    green0FCC 0 = (106067118693367229 : ℝ) / (86145268976807040 : ℝ) := by
  unfold green0FCC
  rw [green0Nat_zero_val]
  unfold greenDenom
  norm_num

private lemma green0FCC_zero_pos : 0 < green0FCC 0 := by
  rw [green0FCC_zero_eq]
  norm_num

private lemma green0FCC_shift_eq (e : Fin 12) :
    green0FCC (fccShiftVec e) = (20021554888987049 : ℝ) / (86145268976807040 : ℝ) := by
  unfold green0FCC
  rw [green0Nat_shift_val e]
  unfold greenDenom
  norm_num

private lemma green0FCC_shift0_pos : 0 < green0FCC (fccShiftVec 0) := by
  rw [green0FCC_shift_eq 0]
  norm_num

private lemma green0FCC_zero_sub_shift0 :
    green0FCC 0 - green0FCC (fccShiftVec 0) = (863 / 864 : ℝ) := by
  rw [green0FCC_zero_eq, green0FCC_shift_eq 0]
  norm_num

private lemma fccGreenEnergy_const1 (g : ℝ) :
    fccGreenEnergy g const1FCC = 0 := by
  have hlap : ∀ x : FCC12, lapFCC const1FCC x = 0 := fun x => by
    unfold lapFCC divFCC d0FCC const1FCC; simp
  unfold fccGreenEnergy H_Green_FCC
  calc ∑ x : FCC12, const1FCC x * (-lapFCC const1FCC x - g * green0FCC x * const1FCC x)
      = ∑ x : FCC12, (-g) * green0FCC x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hlap x]; unfold const1FCC; ring
    _ = (-g) * ∑ x : FCC12, green0FCC x := (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [green0FCC_sum_zero', mul_zero]

private lemma H_Green_FCC_symm (g : ℝ) (φ ψ : FCC12 → ℝ) :
    ∑ x : FCC12, φ x * H_Green_FCC g ψ x = ∑ x : FCC12, H_Green_FCC g φ x * ψ x := by
  have hPoi := CleanCrystal_LorentzForce_PeierlsFlux_BorisPush_And_FCC12_CoulombPoisson.2.2.1
  have hlap : ∑ x : FCC12, φ x * (-lapFCC ψ x) = ∑ x : FCC12, (-lapFCC φ x) * ψ x := by
    calc ∑ x : FCC12, φ x * (-lapFCC ψ x)
        = (1 / 2 : ℝ) * edgeInner (d0FCC φ) (d0FCC ψ) := hPoi.1 φ ψ
      _ = (1 / 2 : ℝ) * edgeInner (d0FCC ψ) (d0FCC φ) := by
            congr 1
            unfold edgeInner
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ x : FCC12, ψ x * (-lapFCC φ x) := (hPoi.1 ψ φ).symm
      _ = ∑ x : FCC12, (-lapFCC φ x) * ψ x := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hL : (∑ x : FCC12, φ x * H_Green_FCC g ψ x) =
      (∑ x : FCC12, φ x * (-lapFCC ψ x)) - ∑ x : FCC12, g * green0FCC x * (φ x * ψ x) := by
    unfold H_Green_FCC
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : (∑ x : FCC12, H_Green_FCC g φ x * ψ x) =
      (∑ x : FCC12, (-lapFCC φ x) * ψ x) - ∑ x : FCC12, g * green0FCC x * (φ x * ψ x) := by
    unfold H_Green_FCC
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, hR, hlap]

/-! ### §6b All-`g > 0` `1s` (`A_1g`) Bound-State Witness (`psi1sGreen`) and Localized `delta0FCC` -/

private lemma green0SqSum_pos : 0 < green0SqSum := by
  have h0 : 0 < green0FCC 0 ^ 2 := sq_pos_of_pos green0FCC_zero_pos
  have hle : green0FCC 0 ^ 2 ≤ green0SqSum :=
    Finset.single_le_sum (fun x _ => sq_nonneg (green0FCC x)) (Finset.mem_univ (0 : FCC12))
  exact lt_of_lt_of_le h0 hle

private lemma lapFCC_const_add_mul (c eps : ℝ) (φ : FCC12 → ℝ) (x : FCC12) :
    lapFCC (fun y => c + eps * φ y) x = eps * lapFCC φ x := by
  unfold lapFCC divFCC d0FCC
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma psi1sGreen_kinetic (eps : ℝ) :
    ∑ x : FCC12, psi1sGreen eps x * (-lapFCC (psi1sGreen eps) x) = eps ^ 2 * (12 * green0FCC 0) := by
  have hlap_eps : ∀ x : FCC12, -lapFCC (psi1sGreen eps) x = eps * (-lapFCC green0FCC x) := fun x => by
    have h1 := lapFCC_const_add_mul 1 eps green0FCC x
    change -lapFCC (fun y => 1 + eps * green0FCC y) x = _
    rw [h1]; ring
  have hsum_lap0 : ∑ x : FCC12, (-lapFCC green0FCC x) = 0 :=
    CleanCrystal_LorentzForce_PeierlsFlux_BorisPush_And_FCC12_CoulombPoisson.2.2.1.2.2.1 green0FCC
  have hG_lap : ∑ x : FCC12, green0FCC x * (-lapFCC green0FCC x) = 12 * green0FCC 0 := by
    have hterm : ∀ x : FCC12,
        green0FCC x * (-lapFCC green0FCC x) =
          (if x = 0 then 12 * green0FCC 0 else 0) - (12 / 864 : ℝ) * green0FCC x := fun x => by
      rw [green0FCC_poisson_eq' x]
      by_cases hx : x = 0
      · subst hx; simp only [↓reduceIte]; ring
      · simp only [hx, ↓reduceIte]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, green0FCC_sum_zero', mul_zero, sub_zero]
    rw [Finset.sum_eq_single (0 : FCC12)]
    · simp only [↓reduceIte]
    · intro x _ hx; simp only [hx, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ (0 : FCC12)) h
  calc ∑ x : FCC12, psi1sGreen eps x * (-lapFCC (psi1sGreen eps) x)
      = ∑ x : FCC12, (eps * (-lapFCC green0FCC x) +
          eps ^ 2 * (green0FCC x * (-lapFCC green0FCC x))) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hlap_eps x]; unfold psi1sGreen; ring
    _ = eps * (∑ x : FCC12, (-lapFCC green0FCC x)) +
          eps ^ 2 * (∑ x : FCC12, green0FCC x * (-lapFCC green0FCC x)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = eps ^ 2 * (12 * green0FCC 0) := by
          rw [hsum_lap0, hG_lap]; ring

private lemma psi1sGreen_potential (g eps : ℝ) :
    ∑ x : FCC12, psi1sGreen eps x * (g * green0FCC x * psi1sGreen eps x) =
      g * (2 * eps * green0SqSum + eps ^ 2 * green0CubeSum) := by
  have hterm : ∀ x : FCC12,
      psi1sGreen eps x * (g * green0FCC x * psi1sGreen eps x) =
        g * green0FCC x + (2 * g * eps) * green0FCC x ^ 2 + (g * eps ^ 2) * green0FCC x ^ 3 :=
    fun x => by unfold psi1sGreen; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, green0FCC_sum_zero', mul_zero, zero_add]
  unfold green0SqSum green0CubeSum
  ring

private lemma fccGreenEnergy_psi1sGreen (g eps : ℝ) :
    fccGreenEnergy g (psi1sGreen eps) =
      eps ^ 2 * (12 * green0FCC 0) - g * (2 * eps * green0SqSum + eps ^ 2 * green0CubeSum) := by
  have hsplit : fccGreenEnergy g (psi1sGreen eps) =
      (∑ x : FCC12, psi1sGreen eps x * (-lapFCC (psi1sGreen eps) x)) -
        ∑ x : FCC12, psi1sGreen eps x * (g * green0FCC x * psi1sGreen eps x) := by
    unfold fccGreenEnergy H_Green_FCC
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit, psi1sGreen_kinetic, psi1sGreen_potential]

private lemma fccNormSqR_psi1sGreen (eps : ℝ) :
    fccNormSqR (psi1sGreen eps) = 864 + eps ^ 2 * green0SqSum := by
  have hcard : Fintype.card FCC12 = 864 :=
    FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall.2.1.1.1
  have h1 : (∑ _x : FCC12, (1 : ℝ)) = 864 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  have hterm : ∀ x : FCC12,
      psi1sGreen eps x * psi1sGreen eps x =
        1 + (2 * eps) * green0FCC x + eps ^ 2 * green0FCC x ^ 2 :=
    fun x => by unfold psi1sGreen; ring
  unfold fccNormSqR
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, green0FCC_sum_zero', mul_zero, add_zero]
  rw [h1]
  rfl

private lemma psi1sGreen_bound_all_pos (g : ℝ) (hg : 0 < g) :
    0 < eps1sGreen g ∧
    0 < fccNormSqR (psi1sGreen (eps1sGreen g)) ∧
    fccGreenEnergy g (psi1sGreen (eps1sGreen g)) < 0 ∧
    fccGreenEnergy g (psi1sGreen (eps1sGreen g)) / fccNormSqR (psi1sGreen (eps1sGreen g)) < 0 := by
  have hG0 : 0 < green0FCC 0 := green0FCC_zero_pos
  have hS2 : 0 < green0SqSum := green0SqSum_pos
  have hden : 0 < 12 * green0FCC 0 + g * |green0CubeSum| + 1 := by
    have habs : 0 ≤ g * |green0CubeSum| := mul_nonneg hg.le (abs_nonneg green0CubeSum)
    linarith
  have heps : 0 < eps1sGreen g := div_pos (mul_pos hg hS2) hden
  have hnorm : 0 < fccNormSqR (psi1sGreen (eps1sGreen g)) := by
    rw [fccNormSqR_psi1sGreen]
    have : 0 ≤ eps1sGreen g ^ 2 * green0SqSum := mul_nonneg (sq_nonneg _) hS2.le
    linarith
  have hcoeff_lt : 12 * green0FCC 0 - g * green0CubeSum <
      12 * green0FCC 0 + g * |green0CubeSum| + 1 := by
    have hle : -green0CubeSum ≤ |green0CubeSum| := neg_le_abs green0CubeSum
    have hmul : g * (-green0CubeSum) ≤ g * |green0CubeSum| :=
      mul_le_mul_of_nonneg_left hle hg.le
    linarith
  have hprod : eps1sGreen g * (12 * green0FCC 0 - g * green0CubeSum) < g * green0SqSum := by
    calc eps1sGreen g * (12 * green0FCC 0 - g * green0CubeSum)
        < eps1sGreen g * (12 * green0FCC 0 + g * |green0CubeSum| + 1) :=
            mul_lt_mul_of_pos_left hcoeff_lt heps
      _ = g * green0SqSum := by
            unfold eps1sGreen
            exact div_mul_cancel₀ (g * green0SqSum) hden.ne'
  have heneg : fccGreenEnergy g (psi1sGreen (eps1sGreen g)) < 0 := by
    rw [fccGreenEnergy_psi1sGreen]
    have hfac : eps1sGreen g ^ 2 * (12 * green0FCC 0) -
        g * (2 * eps1sGreen g * green0SqSum + eps1sGreen g ^ 2 * green0CubeSum) =
        eps1sGreen g * (eps1sGreen g * (12 * green0FCC 0 - g * green0CubeSum) -
          2 * g * green0SqSum) := by ring
    rw [hfac]
    have hbr : eps1sGreen g * (12 * green0FCC 0 - g * green0CubeSum) - 2 * g * green0SqSum < 0 := by
      have hgS2 : 0 < g * green0SqSum := mul_pos hg hS2
      linarith
    exact mul_neg_of_pos_of_neg heps hbr
  exact ⟨heps, hnorm, heneg, div_neg_of_neg_of_pos heneg hnorm⟩

private lemma fccGreenEnergy_delta0 (g : ℝ) :
    fccGreenEnergy g delta0FCC = 12 - g * green0FCC 0 := by
  have hPoi := CleanCrystal_LorentzForce_PeierlsFlux_BorisPush_And_FCC12_CoulombPoisson.2.2.1
  unfold fccGreenEnergy H_Green_FCC delta0FCC
  rw [Finset.sum_eq_single (0 : FCC12)]
  · have hphi : (Pi.single (0 : FCC12) (1 : ℝ) : FCC12 → ℝ) = phiPoint0FCC := rfl
    rw [Pi.single_eq_same, one_mul, mul_one, hphi, hPoi.2.2.2.2.1]
  · intro x _ hx
    rw [Pi.single_eq_of_ne hx, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (0 : FCC12)) h

/-! ### §6c Exact `O_h` Cubic Symmetries and `2p` (`T_1u`) Triplet on `FCC12` -/

/-- Axis-reflection map `(x_a ↦ -x_a)` on `Grid12`. -/
def negAxisGrid (a : Fin 3) (p : Grid12) : Grid12 :=
  fun i => if i = a then -p i else p i

/-- Cyclic axis permutation `(x_0, x_1, x_2) ↦ (x_1, x_2, x_0)` on `Grid12`. -/
def cycAxisGrid (p : Grid12) : Grid12 :=
  ![p 1, p 2, p 0]

/-- Inverse cyclic axis permutation `(x_0, x_1, x_2) ↦ (x_2, x_0, x_1)` on `Grid12`. -/
def cycAxisInvGrid (p : Grid12) : Grid12 :=
  ![p 2, p 0, p 1]

private lemma zmod2_neg_eq : ∀ y : ZMod 2, -y = y := by
  decide

private lemma halfMod12_neg (z : ZMod 12) : halfMod12 (-z) = halfMod12 z := by
  unfold halfMod12
  rw [map_neg, zmod2_neg_eq]

private lemma negAxisGrid_mem (a : Fin 3) (x : FCC12) :
    negAxisGrid a x.1 ∈ fccSumHom.ker := by
  show halfMod12 (negAxisGrid a x.1 0 + negAxisGrid a x.1 1 + negAxisGrid a x.1 2) = 0
  have hx : halfMod12 (x.1 0 + x.1 1 + x.1 2) = 0 := x.2
  have hmap : ∀ u v w : ZMod 12,
      halfMod12 (u + v + w) = halfMod12 u + halfMod12 v + halfMod12 w := fun u v w => by
    unfold halfMod12; simp only [map_add]
  rw [hmap] at hx ⊢
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp [negAxisGrid, halfMod12_neg, hx]

private lemma cycAxisGrid_mem (x : FCC12) : cycAxisGrid x.1 ∈ fccSumHom.ker := by
  show halfMod12 (cycAxisGrid x.1 0 + cycAxisGrid x.1 1 + cycAxisGrid x.1 2) = 0
  have hx : halfMod12 (x.1 0 + x.1 1 + x.1 2) = 0 := x.2
  have heq : cycAxisGrid x.1 0 + cycAxisGrid x.1 1 + cycAxisGrid x.1 2 =
      x.1 0 + x.1 1 + x.1 2 := by
    simp only [cycAxisGrid, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [heq]
  exact hx

private lemma cycAxisInvGrid_mem (x : FCC12) : cycAxisInvGrid x.1 ∈ fccSumHom.ker := by
  show halfMod12 (cycAxisInvGrid x.1 0 + cycAxisInvGrid x.1 1 + cycAxisInvGrid x.1 2) = 0
  have hx : halfMod12 (x.1 0 + x.1 1 + x.1 2) = 0 := x.2
  have heq : cycAxisInvGrid x.1 0 + cycAxisInvGrid x.1 1 + cycAxisInvGrid x.1 2 =
      x.1 0 + x.1 1 + x.1 2 := by
    simp only [cycAxisInvGrid, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [heq]
  exact hx

/-- Exact `FCC12` axis-reflection involution `(x_a ↦ -x_a mod 12)`. -/
def negAxisFCC (a : Fin 3) : FCC12 ≃ FCC12 where
  toFun x := ⟨negAxisGrid a x.1, negAxisGrid_mem a x⟩
  invFun x := ⟨negAxisGrid a x.1, negAxisGrid_mem a x⟩
  left_inv x := by
    ext i
    simp only [negAxisGrid]
    split_ifs <;> simp
  right_inv x := by
    ext i
    simp only [negAxisGrid]
    split_ifs <;> simp

/-- Exact `FCC12` cyclic axis-permutation bijection `(x, y, z) ↦ (y, z, x)`. -/
def cycAxisFCC : FCC12 ≃ FCC12 where
  toFun x := ⟨cycAxisGrid x.1, cycAxisGrid_mem x⟩
  invFun x := ⟨cycAxisInvGrid x.1, cycAxisInvGrid_mem x⟩
  left_inv x := by
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [cycAxisGrid, cycAxisInvGrid]
  right_inv x := by
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [cycAxisGrid, cycAxisInvGrid]

/-- Axis-reflection-even (`A_1g`-compatible) predicate on `FCC12` states. -/
def IsAxisEvenFCC (φ : FCC12 → ℝ) : Prop :=
  ∀ a : Fin 3, ∀ x : FCC12, φ (negAxisFCC a x) = φ x

/-- `8`-site nearest-neighbor `T_1u` `2p_x` dipole on `FCC12`: `+1` on the four `x = +1`
nearest neighbors of `0` (`fccShiftVec 0..3`), `-1` on the four `x = -1` nearest neighbors
(`fccShiftVec 6..9`), and `0` elsewhere. -/
def psi2pX (x : FCC12) : ℝ :=
  if x = fccShiftVec 0 ∨ x = fccShiftVec 1 ∨ x = fccShiftVec 2 ∨ x = fccShiftVec 3 then 1
  else if x = fccShiftVec 6 ∨ x = fccShiftVec 7 ∨ x = fccShiftVec 8 ∨ x = fccShiftVec 9 then -1
  else 0

/-- `T_1u` `2p_y` partner `psi2pX ∘ cycAxisFCC` on `FCC12`. -/
def psi2pY (x : FCC12) : ℝ := psi2pX (cycAxisFCC x)

/-- `T_1u` `2p_z` partner `psi2pY ∘ cycAxisFCC` on `FCC12`. -/
def psi2pZ (x : FCC12) : ℝ := psi2pY (cycAxisFCC x)

private lemma fold12_neg_zmod12 :
    ∀ z : ZMod 12, fold12 (-z).val = fold12 z.val := by
  decide +kernel

private lemma fold12_lt_seven (k : ℕ) : fold12 k < 7 := by
  unfold fold12
  have hm : k % 12 < 12 := Nat.mod_lt k (by decide)
  dsimp only
  split_ifs <;> omega

private lemma fold12_idem (k : ℕ) : fold12 (fold12 k) = fold12 k := by
  have hlt : fold12 k < 7 := fold12_lt_seven k
  have h0 : ∀ n : ℕ, n < 7 → fold12 n = n := fun n hn => by
    unfold fold12
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega : n < 12)]
    simp [show n ≤ 6 by omega]
  exact h0 (fold12 k) hlt

private lemma green0Nat_cyc_fin7 :
    ∀ a b c : Fin 7, green0Nat b.val c.val a.val = green0Nat a.val b.val c.val := by
  decide +kernel

private lemma green0Nat_cyc (i j k : ℕ) :
    green0Nat j k i = green0Nat i j k := by
  have hfold : ∀ u v w : ℕ, green0Nat (fold12 u) (fold12 v) (fold12 w) = green0Nat u v w := by
    intro u v w; unfold green0Nat; simp only [fold12_idem]
  rw [← hfold j k i, ← hfold i j k]
  exact green0Nat_cyc_fin7 ⟨fold12 i, fold12_lt_seven i⟩
    ⟨fold12 j, fold12_lt_seven j⟩ ⟨fold12 k, fold12_lt_seven k⟩

private lemma green0FCC_negAxis (a : Fin 3) (x : FCC12) :
    green0FCC (negAxisFCC a x) = green0FCC x := by
  have hnat : green0Nat ((negAxisFCC a x).1 0).val ((negAxisFCC a x).1 1).val
      ((negAxisFCC a x).1 2).val =
      green0Nat (x.1 0).val (x.1 1).val (x.1 2).val := by
    rcases fin3_cases a with rfl | rfl | rfl
    · have h0 : (negAxisFCC 0 x).1 0 = -x.1 0 := by simp [negAxisFCC, negAxisGrid]
      have h1 : (negAxisFCC 0 x).1 1 = x.1 1 := by simp [negAxisFCC, negAxisGrid]
      have h2 : (negAxisFCC 0 x).1 2 = x.1 2 := by simp [negAxisFCC, negAxisGrid]
      rw [h0, h1, h2]; unfold green0Nat; simp only [fold12_neg_zmod12]
    · have h0 : (negAxisFCC 1 x).1 0 = x.1 0 := by simp [negAxisFCC, negAxisGrid]
      have h1 : (negAxisFCC 1 x).1 1 = -x.1 1 := by simp [negAxisFCC, negAxisGrid]
      have h2 : (negAxisFCC 1 x).1 2 = x.1 2 := by simp [negAxisFCC, negAxisGrid]
      rw [h0, h1, h2]; unfold green0Nat; simp only [fold12_neg_zmod12]
    · have h0 : (negAxisFCC 2 x).1 0 = x.1 0 := by simp [negAxisFCC, negAxisGrid]
      have h1 : (negAxisFCC 2 x).1 1 = x.1 1 := by simp [negAxisFCC, negAxisGrid]
      have h2 : (negAxisFCC 2 x).1 2 = -x.1 2 := by simp [negAxisFCC, negAxisGrid]
      rw [h0, h1, h2]; unfold green0Nat; simp only [fold12_neg_zmod12]
  unfold green0FCC
  rw [hnat]

private lemma green0FCC_cycAxis (x : FCC12) :
    green0FCC (cycAxisFCC x) = green0FCC x := by
  have h0 : (cycAxisFCC x).1 0 = x.1 1 := by simp [cycAxisFCC, cycAxisGrid]
  have h1 : (cycAxisFCC x).1 1 = x.1 2 := by simp [cycAxisFCC, cycAxisGrid]
  have h2 : (cycAxisFCC x).1 2 = x.1 0 := by simp [cycAxisFCC, cycAxisGrid]
  unfold green0FCC
  rw [h0, h1, h2, green0Nat_cyc]

private lemma negAxisFCC_zero (a : Fin 3) : negAxisFCC a 0 = 0 := by
  ext i
  simp [negAxisFCC, negAxisGrid]

private lemma axisEven_standard (eps : ℝ) :
    IsAxisEvenFCC const1FCC ∧
    IsAxisEvenFCC delta0FCC ∧
    IsAxisEvenFCC green0FCC ∧
    IsAxisEvenFCC (psi1sGreen eps) := by
  refine ⟨fun _ _ => rfl, ?_, green0FCC_negAxis, fun a x => ?_⟩
  · intro a x
    have hiff : negAxisFCC a x = 0 ↔ x = 0 := by
      constructor
      · intro h
        have hinv : negAxisFCC a (negAxisFCC a x) = x := (negAxisFCC a).left_inv x
        rw [← hinv, h, negAxisFCC_zero]
      · intro h; rw [h, negAxisFCC_zero]
    unfold delta0FCC
    by_cases hx : x = 0
    · rw [hiff.mpr hx, hx]
    · have hnx : negAxisFCC a x ≠ 0 := fun h => hx (hiff.mp h)
      rw [Pi.single_eq_of_ne hnx, Pi.single_eq_of_ne hx]
  · unfold psi1sGreen
    rw [green0FCC_negAxis]

private lemma cycAxisFCC_add (x y : FCC12) :
    cycAxisFCC (x + y) = cycAxisFCC x + cycAxisFCC y := by
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [cycAxisFCC, cycAxisGrid]

private lemma cycAxisFCC_negAxis (x : FCC12) :
    cycAxisFCC (negAxisFCC 0 x) = negAxisFCC 2 (cycAxisFCC x) ∧
    cycAxisFCC (negAxisFCC 1 x) = negAxisFCC 0 (cycAxisFCC x) ∧
    cycAxisFCC (negAxisFCC 2 x) = negAxisFCC 1 (cycAxisFCC x) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [cycAxisFCC, cycAxisGrid, negAxisFCC, negAxisGrid])

private def cycShift12Fun : Fin 12 → Fin 12 := ![2, 9, 4, 11, 0, 1, 8, 3, 10, 5, 6, 7]
private def cycShift12InvFun : Fin 12 → Fin 12 := ![4, 5, 0, 7, 2, 9, 10, 11, 6, 1, 8, 3]

private def cycShift12 : Fin 12 ≃ Fin 12 where
  toFun := cycShift12Fun
  invFun := cycShift12InvFun
  left_inv := by decide
  right_inv := by decide

private lemma cycAxisFCC_shift (e : Fin 12) :
    cycAxisFCC (fccShiftVec e) = fccShiftVec (cycShift12 e) := by
  apply Subtype.ext
  change cycAxisGrid (fccShifts12 e) = fccShifts12 (cycShift12Fun e)
  fin_cases e <;> decide

private lemma lapFCC_comp_cycAxis (ψ : FCC12 → ℝ) (x : FCC12) :
    lapFCC (fun y => ψ (cycAxisFCC y)) x = lapFCC ψ (cycAxisFCC x) := by
  unfold lapFCC divFCC d0FCC
  calc ∑ e : Fin 12, (ψ (cycAxisFCC (x + fccShiftVec e)) - ψ (cycAxisFCC x))
      = ∑ e : Fin 12, (ψ (cycAxisFCC x + fccShiftVec (cycShift12 e)) - ψ (cycAxisFCC x)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [cycAxisFCC_add, cycAxisFCC_shift]
    _ = ∑ e : Fin 12, (ψ (cycAxisFCC x + fccShiftVec e) - ψ (cycAxisFCC x)) :=
          Equiv.sum_comp cycShift12 (fun e => ψ (cycAxisFCC x + fccShiftVec e) - ψ (cycAxisFCC x))

private lemma H_Green_FCC_comp_cycAxis (g : ℝ) (ψ : FCC12 → ℝ) (x : FCC12) :
    H_Green_FCC g (fun y => ψ (cycAxisFCC y)) x = H_Green_FCC g ψ (cycAxisFCC x) := by
  unfold H_Green_FCC
  rw [lapFCC_comp_cycAxis, green0FCC_cycAxis]

private lemma fccGreenEnergy_comp_cycAxis (g : ℝ) (ψ : FCC12 → ℝ) :
    fccGreenEnergy g (fun y => ψ (cycAxisFCC y)) = fccGreenEnergy g ψ := by
  unfold fccGreenEnergy
  simp_rw [H_Green_FCC_comp_cycAxis]
  exact Equiv.sum_comp cycAxisFCC (fun y => ψ y * H_Green_FCC g ψ y)

private lemma fccNormSqR_comp_cycAxis (ψ : FCC12 → ℝ) :
    fccNormSqR (fun y => ψ (cycAxisFCC y)) = fccNormSqR ψ := by
  unfold fccNormSqR
  exact Equiv.sum_comp cycAxisFCC (fun y => ψ y * ψ y)

private def psi2pXGrid (p : Grid12) : ℤ :=
  if p = fccShifts12 0 ∨ p = fccShifts12 1 ∨ p = fccShifts12 2 ∨ p = fccShifts12 3 then 1
  else if p = fccShifts12 6 ∨ p = fccShifts12 7 ∨ p = fccShifts12 8 ∨ p = fccShifts12 9 then -1
  else 0

private lemma psi2pX_eq_cast (x : FCC12) : psi2pX x = (psi2pXGrid x.1 : ℝ) := by
  have heq : ∀ k : Fin 12, (x = fccShiftVec k) ↔ (x.1 = fccShifts12 k) := fun k =>
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  unfold psi2pX psi2pXGrid
  simp only [heq]
  split_ifs <;> norm_num

private lemma fccShiftVec_inj' : Function.Injective fccShiftVec := by
  intro a b h
  have h1 : fccShifts12 a = fccShifts12 b := congrArg Subtype.val h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h1 (by decide)

private lemma negAxisGrid_invol (a : Fin 3) (p : Grid12) :
    negAxisGrid a (negAxisGrid a p) = p := by
  ext i
  unfold negAxisGrid
  split_ifs <;> simp

private lemma negAxisGrid_eq_iff (a : Fin 3) (p : Grid12) (k m : Fin 12)
    (hkm : negAxisGrid a (fccShifts12 k) = fccShifts12 m) :
    (negAxisGrid a p = fccShifts12 k) ↔ (p = fccShifts12 m) := by
  constructor
  · intro hp; rw [← negAxisGrid_invol a p, hp, hkm]
  · intro hp; rw [hp, ← hkm, negAxisGrid_invol a]

private lemma negAxisGrid0_shifts :
    negAxisGrid 0 (fccShifts12 0) = fccShifts12 7 ∧
    negAxisGrid 0 (fccShifts12 1) = fccShifts12 6 ∧
    negAxisGrid 0 (fccShifts12 2) = fccShifts12 9 ∧
    negAxisGrid 0 (fccShifts12 3) = fccShifts12 8 ∧
    negAxisGrid 0 (fccShifts12 6) = fccShifts12 1 ∧
    negAxisGrid 0 (fccShifts12 7) = fccShifts12 0 ∧
    negAxisGrid 0 (fccShifts12 8) = fccShifts12 3 ∧
    negAxisGrid 0 (fccShifts12 9) = fccShifts12 2 := by
  decide

private lemma negAxisGrid1_shifts :
    negAxisGrid 1 (fccShifts12 0) = fccShifts12 1 ∧
    negAxisGrid 1 (fccShifts12 1) = fccShifts12 0 ∧
    negAxisGrid 1 (fccShifts12 2) = fccShifts12 2 ∧
    negAxisGrid 1 (fccShifts12 3) = fccShifts12 3 ∧
    negAxisGrid 1 (fccShifts12 6) = fccShifts12 7 ∧
    negAxisGrid 1 (fccShifts12 7) = fccShifts12 6 ∧
    negAxisGrid 1 (fccShifts12 8) = fccShifts12 8 ∧
    negAxisGrid 1 (fccShifts12 9) = fccShifts12 9 := by
  decide

private lemma negAxisGrid2_shifts :
    negAxisGrid 2 (fccShifts12 0) = fccShifts12 0 ∧
    negAxisGrid 2 (fccShifts12 1) = fccShifts12 1 ∧
    negAxisGrid 2 (fccShifts12 2) = fccShifts12 3 ∧
    negAxisGrid 2 (fccShifts12 3) = fccShifts12 2 ∧
    negAxisGrid 2 (fccShifts12 6) = fccShifts12 6 ∧
    negAxisGrid 2 (fccShifts12 7) = fccShifts12 7 ∧
    negAxisGrid 2 (fccShifts12 8) = fccShifts12 9 ∧
    negAxisGrid 2 (fccShifts12 9) = fccShifts12 8 := by
  decide

private lemma or4_swap_pairs {A B C D : Prop} :
    (B ∨ A ∨ D ∨ C) ↔ (A ∨ B ∨ C ∨ D) := by
  tauto

private lemma or4_swap_first {A B C D : Prop} :
    (B ∨ A ∨ C ∨ D) ↔ (A ∨ B ∨ C ∨ D) := by
  tauto

private lemma or4_swap_last {A B C D : Prop} :
    (A ∨ B ∨ D ∨ C) ↔ (A ∨ B ∨ C ∨ D) := by
  tauto

private lemma ite_nested_eq_of_iff {A B A' B' : Prop} [Decidable A] [Decidable B]
    [Decidable A'] [Decidable B'] (hA : A ↔ A') (hB : B ↔ B') (x y z : ℤ) :
    (if A then x else if B then y else z) = (if A' then x else if B' then y else z) := by
  by_cases ha : A
  · have ha' : A' := hA.mp ha
    simp only [ha, ha', ↓reduceIte]
  · have ha' : ¬ A' := fun h => ha (hA.mpr h)
    by_cases hb : B
    · have hb' : B' := hB.mp hb
      simp only [ha, ha', hb, hb', ↓reduceIte]
    · have hb' : ¬ B' := fun h => hb (hB.mpr h)
      simp only [ha, ha', hb, hb', ↓reduceIte]

private lemma ite_nested_neg_of_iff {A B A' B' : Prop} [Decidable A] [Decidable B]
    [Decidable A'] [Decidable B'] (hA : A ↔ B') (hB : B ↔ A') (hdisj : ¬ (A' ∧ B')) :
    (if A then (1 : ℤ) else if B then -1 else 0) =
      -(if A' then (1 : ℤ) else if B' then -1 else 0) := by
  by_cases ha' : A'
  · have hb' : ¬ B' := fun h => hdisj ⟨ha', h⟩
    have ha : ¬ A := fun h => hb' (hA.mp h)
    have hb : B := hB.mpr ha'
    simp only [ha, hb, ha', ↓reduceIte]
  · by_cases hb' : B'
    · have ha : A := hA.mpr hb'
      simp only [ha, ha', hb', ↓reduceIte, neg_neg]
    · have ha : ¬ A := fun h => hb' (hA.mp h)
      have hb : ¬ B := fun h => ha' (hB.mp h)
      simp only [ha, hb, ha', hb', ↓reduceIte, neg_zero]

private lemma psi2pXGrid_negAxis (p : Grid12) :
    psi2pXGrid (negAxisGrid 0 p) = -psi2pXGrid p ∧
    psi2pXGrid (negAxisGrid 1 p) = psi2pXGrid p ∧
    psi2pXGrid (negAxisGrid 2 p) = psi2pXGrid p := by
  have hdisj : ¬ ((p = fccShifts12 0 ∨ p = fccShifts12 1 ∨ p = fccShifts12 2 ∨ p = fccShifts12 3) ∧
      (p = fccShifts12 6 ∨ p = fccShifts12 7 ∨ p = fccShifts12 8 ∨ p = fccShifts12 9)) := by
    rintro ⟨h1 | h1 | h1 | h1, h2 | h2 | h2 | h2⟩ <;>
      rw [h1] at h2 <;> exact absurd h2 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have s0 := negAxisGrid0_shifts
    have hp1 : (negAxisGrid 0 p = fccShifts12 0 ∨ negAxisGrid 0 p = fccShifts12 1 ∨
        negAxisGrid 0 p = fccShifts12 2 ∨ negAxisGrid 0 p = fccShifts12 3) ↔
        (p = fccShifts12 6 ∨ p = fccShifts12 7 ∨ p = fccShifts12 8 ∨ p = fccShifts12 9) := by
      rw [negAxisGrid_eq_iff 0 p 0 7 s0.1, negAxisGrid_eq_iff 0 p 1 6 s0.2.1,
          negAxisGrid_eq_iff 0 p 2 9 s0.2.2.1, negAxisGrid_eq_iff 0 p 3 8 s0.2.2.2.1]
      exact or4_swap_pairs
    have hp2 : (negAxisGrid 0 p = fccShifts12 6 ∨ negAxisGrid 0 p = fccShifts12 7 ∨
        negAxisGrid 0 p = fccShifts12 8 ∨ negAxisGrid 0 p = fccShifts12 9) ↔
        (p = fccShifts12 0 ∨ p = fccShifts12 1 ∨ p = fccShifts12 2 ∨ p = fccShifts12 3) := by
      rw [negAxisGrid_eq_iff 0 p 6 1 s0.2.2.2.2.1, negAxisGrid_eq_iff 0 p 7 0 s0.2.2.2.2.2.1,
          negAxisGrid_eq_iff 0 p 8 3 s0.2.2.2.2.2.2.1, negAxisGrid_eq_iff 0 p 9 2 s0.2.2.2.2.2.2.2]
      exact or4_swap_pairs
    unfold psi2pXGrid
    exact ite_nested_neg_of_iff hp1 hp2 hdisj
  · have s1 := negAxisGrid1_shifts
    have hp1 : (negAxisGrid 1 p = fccShifts12 0 ∨ negAxisGrid 1 p = fccShifts12 1 ∨
        negAxisGrid 1 p = fccShifts12 2 ∨ negAxisGrid 1 p = fccShifts12 3) ↔
        (p = fccShifts12 0 ∨ p = fccShifts12 1 ∨ p = fccShifts12 2 ∨ p = fccShifts12 3) := by
      rw [negAxisGrid_eq_iff 1 p 0 1 s1.1, negAxisGrid_eq_iff 1 p 1 0 s1.2.1,
          negAxisGrid_eq_iff 1 p 2 2 s1.2.2.1, negAxisGrid_eq_iff 1 p 3 3 s1.2.2.2.1]
      exact or4_swap_first
    have hp2 : (negAxisGrid 1 p = fccShifts12 6 ∨ negAxisGrid 1 p = fccShifts12 7 ∨
        negAxisGrid 1 p = fccShifts12 8 ∨ negAxisGrid 1 p = fccShifts12 9) ↔
        (p = fccShifts12 6 ∨ p = fccShifts12 7 ∨ p = fccShifts12 8 ∨ p = fccShifts12 9) := by
      rw [negAxisGrid_eq_iff 1 p 6 7 s1.2.2.2.2.1, negAxisGrid_eq_iff 1 p 7 6 s1.2.2.2.2.2.1,
          negAxisGrid_eq_iff 1 p 8 8 s1.2.2.2.2.2.2.1, negAxisGrid_eq_iff 1 p 9 9 s1.2.2.2.2.2.2.2]
      exact or4_swap_first
    unfold psi2pXGrid
    exact ite_nested_eq_of_iff hp1 hp2 1 (-1) 0
  · have s2 := negAxisGrid2_shifts
    have hp1 : (negAxisGrid 2 p = fccShifts12 0 ∨ negAxisGrid 2 p = fccShifts12 1 ∨
        negAxisGrid 2 p = fccShifts12 2 ∨ negAxisGrid 2 p = fccShifts12 3) ↔
        (p = fccShifts12 0 ∨ p = fccShifts12 1 ∨ p = fccShifts12 2 ∨ p = fccShifts12 3) := by
      rw [negAxisGrid_eq_iff 2 p 0 0 s2.1, negAxisGrid_eq_iff 2 p 1 1 s2.2.1,
          negAxisGrid_eq_iff 2 p 2 3 s2.2.2.1, negAxisGrid_eq_iff 2 p 3 2 s2.2.2.2.1]
      exact or4_swap_last
    have hp2 : (negAxisGrid 2 p = fccShifts12 6 ∨ negAxisGrid 2 p = fccShifts12 7 ∨
        negAxisGrid 2 p = fccShifts12 8 ∨ negAxisGrid 2 p = fccShifts12 9) ↔
        (p = fccShifts12 6 ∨ p = fccShifts12 7 ∨ p = fccShifts12 8 ∨ p = fccShifts12 9) := by
      rw [negAxisGrid_eq_iff 2 p 6 6 s2.2.2.2.2.1, negAxisGrid_eq_iff 2 p 7 7 s2.2.2.2.2.2.1,
          negAxisGrid_eq_iff 2 p 8 9 s2.2.2.2.2.2.2.1, negAxisGrid_eq_iff 2 p 9 8 s2.2.2.2.2.2.2.2]
      exact or4_swap_last
    unfold psi2pXGrid
    exact ite_nested_eq_of_iff hp1 hp2 1 (-1) 0

private lemma psi2pX_negAxis (x : FCC12) :
    psi2pX (negAxisFCC 0 x) = -psi2pX x ∧
    psi2pX (negAxisFCC 1 x) = psi2pX x ∧
    psi2pX (negAxisFCC 2 x) = psi2pX x := by
  have hgrid := psi2pXGrid_negAxis x.1
  refine ⟨?_, ?_, ?_⟩
  · rw [psi2pX_eq_cast, psi2pX_eq_cast]
    change (psi2pXGrid (negAxisGrid 0 x.1) : ℝ) = -(psi2pXGrid x.1 : ℝ)
    rw [hgrid.1, Int.cast_neg]
  · rw [psi2pX_eq_cast, psi2pX_eq_cast]
    change (psi2pXGrid (negAxisGrid 1 x.1) : ℝ) = (psi2pXGrid x.1 : ℝ)
    rw [hgrid.2.1]
  · rw [psi2pX_eq_cast, psi2pX_eq_cast]
    change (psi2pXGrid (negAxisGrid 2 x.1) : ℝ) = (psi2pXGrid x.1 : ℝ)
    rw [hgrid.2.2]

private lemma psi2pY_negAxis (x : FCC12) :
    psi2pY (negAxisFCC 0 x) = psi2pY x ∧
    psi2pY (negAxisFCC 1 x) = -psi2pY x ∧
    psi2pY (negAxisFCC 2 x) = psi2pY x := by
  have hc := cycAxisFCC_negAxis x
  have hx := psi2pX_negAxis (cycAxisFCC x)
  unfold psi2pY
  rw [hc.1, hc.2.1, hc.2.2]
  exact ⟨hx.2.2, hx.1, hx.2.1⟩

private lemma psi2pZ_negAxis (x : FCC12) :
    psi2pZ (negAxisFCC 0 x) = psi2pZ x ∧
    psi2pZ (negAxisFCC 1 x) = psi2pZ x ∧
    psi2pZ (negAxisFCC 2 x) = -psi2pZ x := by
  have hc := cycAxisFCC_negAxis x
  have hy := psi2pY_negAxis (cycAxisFCC x)
  unfold psi2pZ
  rw [hc.1, hc.2.1, hc.2.2]
  exact ⟨hy.2.2, hy.1, hy.2.1⟩

private lemma fccInnerR_eq_zero_of_even_odd (a : Fin 3) (φ ψ : FCC12 → ℝ)
    (heven : ∀ x : FCC12, φ (negAxisFCC a x) = φ x)
    (hodd : ∀ x : FCC12, ψ (negAxisFCC a x) = -ψ x) :
    fccInnerR φ ψ = 0 := by
  have hneg : fccInnerR φ ψ = -fccInnerR φ ψ := by
    unfold fccInnerR
    calc ∑ x : FCC12, φ x * ψ x
        = ∑ x : FCC12, φ (negAxisFCC a x) * ψ (negAxisFCC a x) :=
            (Equiv.sum_comp (negAxisFCC a) (fun y => φ y * ψ y)).symm
      _ = ∑ x : FCC12, -(φ x * ψ x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [heven x, hodd x]; ring
      _ = -∑ x : FCC12, φ x * ψ x := by rw [Finset.sum_neg_distrib]
  linarith

private lemma fcc_sum_supp2pX (F : FCC12 → ℝ)
    (hzero : ∀ x : FCC12,
      x ≠ fccShiftVec 0 → x ≠ fccShiftVec 1 → x ≠ fccShiftVec 2 → x ≠ fccShiftVec 3 →
      x ≠ fccShiftVec 6 → x ≠ fccShiftVec 7 → x ≠ fccShiftVec 8 → x ≠ fccShiftVec 9 →
      F x = 0) :
    (∑ x : FCC12, F x) =
      F (fccShiftVec 0) + F (fccShiftVec 1) + F (fccShiftVec 2) + F (fccShiftVec 3) +
      F (fccShiftVec 6) + F (fccShiftVec 7) + F (fccShiftVec 8) + F (fccShiftVec 9) := by
  have hsub : ∑ x ∈ ({0, 1, 2, 3, 6, 7, 8, 9} : Finset (Fin 12)).image fccShiftVec, F x =
      ∑ x : FCC12, F x := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    apply hzero x <;> intro h <;> apply hx <;> rw [h] <;>
      exact Finset.mem_image_of_mem fccShiftVec (by decide)
  rw [← hsub, Finset.sum_image (fun a _ b _ h => fccShiftVec_inj' h)]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  all_goals decide

private lemma psi2pXGrid_vals :
    psi2pXGrid (fccShifts12 0) = 1 ∧ psi2pXGrid (fccShifts12 1) = 1 ∧
    psi2pXGrid (fccShifts12 2) = 1 ∧ psi2pXGrid (fccShifts12 3) = 1 ∧
    psi2pXGrid (fccShifts12 6) = -1 ∧ psi2pXGrid (fccShifts12 7) = -1 ∧
    psi2pXGrid (fccShifts12 8) = -1 ∧ psi2pXGrid (fccShifts12 9) = -1 := by
  decide

private lemma psi2pXGrid_lap_check :
    ∀ k : Fin 12,
      12 * psi2pXGrid (fccShifts12 k) -
        ((List.finRange 12).map fun e : Fin 12 => psi2pXGrid (fccShifts12 k + fccShifts12 e)).sum =
        10 * psi2pXGrid (fccShifts12 k) := by
  decide +kernel

private lemma psi2pX_vals :
    psi2pX (fccShiftVec 0) = 1 ∧ psi2pX (fccShiftVec 1) = 1 ∧
    psi2pX (fccShiftVec 2) = 1 ∧ psi2pX (fccShiftVec 3) = 1 ∧
    psi2pX (fccShiftVec 6) = -1 ∧ psi2pX (fccShiftVec 7) = -1 ∧
    psi2pX (fccShiftVec 8) = -1 ∧ psi2pX (fccShiftVec 9) = -1 := by
  have hv := psi2pXGrid_vals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [psi2pX_eq_cast]; change (psi2pXGrid (fccShifts12 0) : ℝ) = 1; rw [hv.1]; norm_num
  · rw [psi2pX_eq_cast]; change (psi2pXGrid (fccShifts12 1) : ℝ) = 1; rw [hv.2.1]; norm_num
  · rw [psi2pX_eq_cast]; change (psi2pXGrid (fccShifts12 2) : ℝ) = 1; rw [hv.2.2.1]; norm_num
  · rw [psi2pX_eq_cast]; change (psi2pXGrid (fccShifts12 3) : ℝ) = 1; rw [hv.2.2.2.1]; norm_num
  · rw [psi2pX_eq_cast]; change (psi2pXGrid (fccShifts12 6) : ℝ) = -1; rw [hv.2.2.2.2.1]; norm_num
  · rw [psi2pX_eq_cast]; change (psi2pXGrid (fccShifts12 7) : ℝ) = -1; rw [hv.2.2.2.2.2.1]; norm_num
  · rw [psi2pX_eq_cast]; change (psi2pXGrid (fccShifts12 8) : ℝ) = -1; rw [hv.2.2.2.2.2.2.1]; norm_num
  · rw [psi2pX_eq_cast]; change (psi2pXGrid (fccShifts12 9) : ℝ) = -1; rw [hv.2.2.2.2.2.2.2]; norm_num

private lemma psi2pX_eq_zero_off_supp (x : FCC12)
    (h0 : x ≠ fccShiftVec 0) (h1 : x ≠ fccShiftVec 1)
    (h2 : x ≠ fccShiftVec 2) (h3 : x ≠ fccShiftVec 3)
    (h6 : x ≠ fccShiftVec 6) (h7 : x ≠ fccShiftVec 7)
    (h8 : x ≠ fccShiftVec 8) (h9 : x ≠ fccShiftVec 9) :
    psi2pX x = 0 := by
  have hA : ¬ (x = fccShiftVec 0 ∨ x = fccShiftVec 1 ∨ x = fccShiftVec 2 ∨ x = fccShiftVec 3) := by
    rintro (rfl | rfl | rfl | rfl) <;> contradiction
  have hB : ¬ (x = fccShiftVec 6 ∨ x = fccShiftVec 7 ∨ x = fccShiftVec 8 ∨ x = fccShiftVec 9) := by
    rintro (rfl | rfl | rfl | rfl) <;> contradiction
  unfold psi2pX
  simp only [hA, hB, ↓reduceIte]

private lemma neg_lapFCC_psi2pX_shift (k : Fin 12) :
    -lapFCC psi2pX (fccShiftVec k) = 10 * psi2pX (fccShiftVec k) := by
  have hlap : -lapFCC psi2pX (fccShiftVec k) =
      12 * psi2pX (fccShiftVec k) - ∑ e : Fin 12, psi2pX (fccShiftVec k + fccShiftVec e) := by
    unfold lapFCC divFCC d0FCC
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hlap]
  simp_rw [psi2pX_eq_cast]
  have hadd : ∀ e : Fin 12, (fccShiftVec k + fccShiftVec e).1 = fccShifts12 k + fccShifts12 e :=
    fun _ => rfl
  simp_rw [hadd]
  have hk : (fccShiftVec k).1 = fccShifts12 k := rfl
  rw [hk, ← Int.cast_sum, Fin.sum_univ_def]
  have hcast := congrArg (Int.cast : ℤ → ℝ) (psi2pXGrid_lap_check k)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hcast
  exact hcast

private lemma psi2pX_norm_and_energy (g : ℝ) :
    fccNormSqR psi2pX = 8 ∧
    (∑ x : FCC12, psi2pX x * (-lapFCC psi2pX x)) = 80 ∧
    fccGreenEnergy g psi2pX = 80 - 8 * g * green0FCC (fccShiftVec 0) := by
  have hv := psi2pX_vals
  have hnorm : fccNormSqR psi2pX = 8 := by
    unfold fccNormSqR
    rw [fcc_sum_supp2pX (fun x => psi2pX x * psi2pX x) fun x h0 h1 h2 h3 h6 h7 h8 h9 => by
      rw [psi2pX_eq_zero_off_supp x h0 h1 h2 h3 h6 h7 h8 h9, zero_mul]]
    rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2]
    norm_num
  have hkin : (∑ x : FCC12, psi2pX x * (-lapFCC psi2pX x)) = 80 := by
    rw [fcc_sum_supp2pX (fun x => psi2pX x * (-lapFCC psi2pX x)) fun x h0 h1 h2 h3 h6 h7 h8 h9 => by
      rw [psi2pX_eq_zero_off_supp x h0 h1 h2 h3 h6 h7 h8 h9, zero_mul]]
    simp_rw [neg_lapFCC_psi2pX_shift]
    rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2]
    norm_num
  have hpot : (∑ x : FCC12, psi2pX x * (g * green0FCC x * psi2pX x)) =
      8 * g * green0FCC (fccShiftVec 0) := by
    rw [fcc_sum_supp2pX (fun x => psi2pX x * (g * green0FCC x * psi2pX x))
      fun x h0 h1 h2 h3 h6 h7 h8 h9 => by
        rw [psi2pX_eq_zero_off_supp x h0 h1 h2 h3 h6 h7 h8 h9, zero_mul]]
    simp_rw [green0FCC_shift_eq]
    rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2]
    ring
  have htot : fccGreenEnergy g psi2pX = 80 - 8 * g * green0FCC (fccShiftVec 0) := by
    have hsplit : fccGreenEnergy g psi2pX =
        (∑ x : FCC12, psi2pX x * (-lapFCC psi2pX x)) -
          ∑ x : FCC12, psi2pX x * (g * green0FCC x * psi2pX x) := by
      unfold fccGreenEnergy H_Green_FCC
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, hkin, hpot]
  exact ⟨hnorm, hkin, htot⟩

/-! ### §6d Exact `FCC` Dispersion `O(|k|^2)` Isotropy and Continuum Poisson Prefactor `3 / (2 * pi * r)` -/

/-- The `6` positive `FCC` nearest-neighbor edge vectors in `ℝ^3` matching `fccShifts12` (`0..5`). -/
def fccEdge6 : Fin 6 → Fin 3 → ℝ
  | ⟨0, _⟩ => ![1, 1, 0]
  | ⟨1, _⟩ => ![1, -1, 0]
  | ⟨2, _⟩ => ![1, 0, 1]
  | ⟨3, _⟩ => ![1, 0, -1]
  | ⟨4, _⟩ => ![0, 1, 1]
  | ⟨5, _⟩ => ![0, 1, -1]

/-- Normalized `FCC` lattice Laplacian dispersion symbol
`lambdaFCC k = (1 / 12) * ∑ a : Fin 6, 2 * (1 - cos (k · e_a))` matching `(1 / 12) * (-lapFCC)`. -/
noncomputable def lambdaFCC (k : Fin 3 → ℝ) : ℝ :=
  (1 / 12 : ℝ) * ∑ a : Fin 6, 2 * (1 - Real.cos (dot3R k (fccEdge6 a)))

/-- Continuum `FCC` Poisson Green's function `G_FCC_cont r = 3 / (2 * pi * r) = 6 / (4 * pi * r)`
arising from normalized dispersion `|k|^2 / 3` and `FCC` site volume `V_site = 2` (`2 / (1/3) = 6`). -/
noncomputable def G_FCC_cont (r : ℝ) : ℝ :=
  3 / (2 * Real.pi * r)

/-- First radial derivative `-3 / (2 * pi * r^2)` of `G_FCC_cont`. -/
noncomputable def G_FCC_cont' (r : ℝ) : ℝ :=
  -3 / (2 * Real.pi * r ^ 2)

/-- Second radial derivative `3 / (pi * r^3)` of `G_FCC_cont`. -/
noncomputable def G_FCC_cont'' (r : ℝ) : ℝ :=
  3 / (Real.pi * r ^ 3)

/-- `3D` Cartesian slice `a ↦ 3 / (2 * pi * sqrt(a^2 + b^2 + c^2))` of `G_FCC_cont`. -/
noncomputable def G_FCC_cont_x (b c a : ℝ) : ℝ :=
  (3 / (2 * Real.pi)) * invR_x b c a

private lemma nonneg_on_Ici_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : 0 ≤ f 0) (hf' : ∀ t, 0 ≤ t → 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hdiff : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn hdiff.differentiableOn
      fun t ht => by
        rw [interior_Ici] at ht
        rw [(hf t).deriv]
        exact hf' t ht.le
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h : 0 ≤ x - Real.sin x :=
    nonneg_on_Ici_of_deriv_nonneg
      (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
      (fun t => by
        have hsin : HasDerivAt Real.sin (Real.cos t) t := by simpa using (hasDerivAt_id t).sin
        exact (hasDerivAt_id t).sub hsin)
      (by simp) (fun t _ => sub_nonneg.mpr (Real.cos_le_one t)) hx
  linarith

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hnn : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.cos u - (1 - u ^ 2 / 2) := fun u hu =>
    nonneg_on_Ici_of_deriv_nonneg
      (f := fun t => Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - Real.sin t)
      (fun t => by
        have hcos : HasDerivAt Real.cos (-Real.sin t) t := by simpa using (hasDerivAt_id t).cos
        have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
          simp
        have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
          refine ((hasDerivAt_const t (1 : ℝ)).sub hp).congr_deriv ?_
          ring
        exact (hcos.sub h1).congr_deriv (by ring))
      (by simp) (fun t ht => sub_nonneg.mpr (sin_le_self_of_nonneg ht)) hu
  rcases le_total 0 x with hx | hx
  · linarith [hnn x hx]
  · have h := hnn (-x) (by linarith)
    rw [Real.cos_neg, show (-x) ^ 2 = x ^ 2 by ring] at h
    linarith

private lemma sub_cube_le_sin_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h : 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
    nonneg_on_Ici_of_deriv_nonneg
      (f := fun t => Real.sin t - (t - t ^ 3 / 6)) (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
      (fun t => by
        have hsin : HasDerivAt Real.sin (Real.cos t) t := by simpa using (hasDerivAt_id t).sin
        have hp : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
          refine ((hasDerivAt_pow 3 t).div_const 6).congr_deriv ?_
          simp; ring
        exact (hsin.sub ((hasDerivAt_id t).sub hp)).congr_deriv (by ring))
      (by simp) (fun t _ => sub_nonneg.mpr (one_sub_sq_div_two_le_cos t)) hx
  linarith

private lemma cos_le_one_sub_sq_add_quartic (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hnn : ∀ u : ℝ, 0 ≤ u → 0 ≤ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u := fun u hu =>
    nonneg_on_Ici_of_deriv_nonneg
      (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
      (fun t => by
        have hcos : HasDerivAt Real.cos (-Real.sin t) t := by simpa using (hasDerivAt_id t).cos
        have hp2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
          simp
        have hp4 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (t ^ 3 / 6) t := by
          refine ((hasDerivAt_pow 4 t).div_const 24).congr_deriv ?_
          simp; ring
        have hpoly : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t := by
          refine (((hasDerivAt_const t (1 : ℝ)).sub hp2).add hp4).congr_deriv ?_
          ring
        exact (hpoly.sub hcos).congr_deriv (by ring))
      (by simp) (fun t ht => sub_nonneg.mpr (sub_cube_le_sin_of_nonneg ht)) hu
  rcases le_total 0 x with hx | hx
  · linarith [hnn x hx]
  · have h := hnn (-x) (by linarith)
    rw [Real.cos_neg, show (-x) ^ 2 = x ^ 2 by ring, show (-x) ^ 4 = x ^ 4 by ring] at h
    linarith

private lemma dot3R_fccEdge6 (k : Fin 3 → ℝ) :
    dot3R k (fccEdge6 0) = k 0 + k 1 ∧
    dot3R k (fccEdge6 1) = k 0 - k 1 ∧
    dot3R k (fccEdge6 2) = k 0 + k 2 ∧
    dot3R k (fccEdge6 3) = k 0 - k 2 ∧
    dot3R k (fccEdge6 4) = k 1 + k 2 ∧
    dot3R k (fccEdge6 5) = k 1 - k 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [dot3R, fccEdge6, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)

private lemma fccShiftsZ_pos_check (a : Fin 6) (i : Fin 3) :
    fccShiftsZ ⟨a.val, by omega⟩ i =
      match a with
      | ⟨0, _⟩ => (![1, 1, 0] : Fin 3 → ℤ) i
      | ⟨1, _⟩ => (![1, -1, 0] : Fin 3 → ℤ) i
      | ⟨2, _⟩ => (![1, 0, 1] : Fin 3 → ℤ) i
      | ⟨3, _⟩ => (![1, 0, -1] : Fin 3 → ℤ) i
      | ⟨4, _⟩ => (![0, 1, 1] : Fin 3 → ℤ) i
      | ⟨5, _⟩ => (![0, 1, -1] : Fin 3 → ℤ) i := by
  fin_cases a <;> fin_cases i <;> decide

private lemma fccShiftsZ_opp_check (a : Fin 6) (i : Fin 3) :
    fccShiftsZ ⟨a.val + 6, by omega⟩ i = -fccShiftsZ ⟨a.val, by omega⟩ i := by
  fin_cases a <;> fin_cases i <;> decide

private lemma fccShiftsZ_cast_edge6 (a : Fin 6) :
    (fun i : Fin 3 => (fccShiftsZ ⟨a.val, by omega⟩ i : ℝ)) = fccEdge6 a := by
  ext i
  rw [fccShiftsZ_pos_check a i]
  fin_cases a <;> fin_cases i <;> simp [fccEdge6]

private lemma lambdaFCC_eq_sum12_and_cosProd (k : Fin 3 → ℝ) :
    (∑ e : Fin 12, (1 - Real.cos (dot3R k (fun i => (fccShiftsZ e i : ℝ))))) =
      12 * lambdaFCC k ∧
    lambdaFCC k = 1 - (1 / 3 : ℝ) *
      (Real.cos (k 0) * Real.cos (k 1) + Real.cos (k 1) * Real.cos (k 2) +
        Real.cos (k 2) * Real.cos (k 0)) := by
  have h12 : (∑ e : Fin 12, (1 - Real.cos (dot3R k (fun i => (fccShiftsZ e i : ℝ))))) =
      12 * lambdaFCC k := by
    have hopp : ∀ a : Fin 6,
        dot3R k (fun i => (fccShiftsZ ⟨a.val + 6, by omega⟩ i : ℝ)) = -dot3R k (fccEdge6 a) := by
      intro a
      rw [← fccShiftsZ_cast_edge6 a]
      unfold dot3R
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [fccShiftsZ_opp_check a i, Int.cast_neg]
      ring
    have hpos : ∀ a : Fin 6,
        dot3R k (fun i => (fccShiftsZ ⟨a.val, by omega⟩ i : ℝ)) = dot3R k (fccEdge6 a) := fun a => by
      rw [fccShiftsZ_cast_edge6 a]
    let f : Fin 12 → ℝ := fun e => 1 - Real.cos (dot3R k (fun i => (fccShiftsZ e i : ℝ)))
    have hpair : (∑ e : Fin 12, f e) =
        ∑ a : Fin 6, (f ⟨a.val, by omega⟩ + f ⟨a.val + 6, by omega⟩) := by
      rw [sum_univ_12, Fin.sum_univ_six]
      change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + f 11)))))))))) =
        (f 0 + f 6) + (f 1 + f 7) + (f 2 + f 8) + (f 3 + f 9) + (f 4 + f 10) + (f 5 + f 11)
      ring
    change (∑ e : Fin 12, f e) = 12 * lambdaFCC k
    rw [hpair]
    unfold lambdaFCC
    rw [show (12 : ℝ) * ((1 / 12 : ℝ) * ∑ a : Fin 6, 2 * (1 - Real.cos (dot3R k (fccEdge6 a)))) =
        ∑ a : Fin 6, 2 * (1 - Real.cos (dot3R k (fccEdge6 a))) by ring]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [f]
    rw [hpos a, hopp a, Real.cos_neg]
    ring
  have hcos : lambdaFCC k = 1 - (1 / 3 : ℝ) *
      (Real.cos (k 0) * Real.cos (k 1) + Real.cos (k 1) * Real.cos (k 2) +
        Real.cos (k 2) * Real.cos (k 0)) := by
    have hd := dot3R_fccEdge6 k
    unfold lambdaFCC
    rw [Fin.sum_univ_six, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2,
        Real.cos_add, Real.cos_sub, Real.cos_add, Real.cos_sub, Real.cos_add, Real.cos_sub]
    ring
  exact ⟨h12, hcos⟩

private lemma lambdaFCC_taylor_bounds (k : Fin 3 → ℝ) :
    (∑ a : Fin 6, (dot3R k (fccEdge6 a)) ^ 2) = 4 * dot3R k k ∧
    (1 / 12 : ℝ) * (∑ a : Fin 6, (dot3R k (fccEdge6 a)) ^ 2) = (1 / 3 : ℝ) * dot3R k k ∧
    0 ≤ (1 / 3 : ℝ) * dot3R k k - lambdaFCC k ∧
    (1 / 3 : ℝ) * dot3R k k - lambdaFCC k ≤ (1 / 24 : ℝ) * (dot3R k k) ^ 2 := by
  have hd := dot3R_fccEdge6 k
  have hquad : (∑ a : Fin 6, (dot3R k (fccEdge6 a)) ^ 2) = 4 * dot3R k k := by
    rw [Fin.sum_univ_six, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]
    unfold dot3R
    rw [Fin.sum_univ_three]
    ring
  have hquad3 : (1 / 12 : ℝ) * (∑ a : Fin 6, (dot3R k (fccEdge6 a)) ^ 2) = (1 / 3 : ℝ) * dot3R k k := by
    rw [hquad]; ring
  have hquart : (∑ a : Fin 6, (dot3R k (fccEdge6 a)) ^ 4) ≤ 6 * (dot3R k k) ^ 2 := by
    rw [Fin.sum_univ_six, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]
    unfold dot3R
    rw [Fin.sum_univ_three]
    have hdiff : 6 * (k 0 * k 0 + k 1 * k 1 + k 2 * k 2) ^ 2 -
        ((k 0 + k 1) ^ 4 + (k 0 - k 1) ^ 4 + (k 0 + k 2) ^ 4 + (k 0 - k 2) ^ 4 +
          (k 1 + k 2) ^ 4 + (k 1 - k 2) ^ 4) =
        2 * (k 0 ^ 4 + k 1 ^ 4 + k 2 ^ 4) := by ring
    have hnn : 0 ≤ 2 * (k 0 ^ 4 + k 1 ^ 4 + k 2 ^ 4) := by positivity
    linarith
  have hdiff_eq : (1 / 3 : ℝ) * dot3R k k - lambdaFCC k =
      (1 / 6 : ℝ) * ∑ a : Fin 6,
        ((dot3R k (fccEdge6 a)) ^ 2 / 2 - (1 - Real.cos (dot3R k (fccEdge6 a)))) := by
    rw [← hquad3]
    unfold lambdaFCC
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have hlo : 0 ≤ (1 / 3 : ℝ) * dot3R k k - lambdaFCC k := by
    rw [hdiff_eq]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => ?_)
    linarith [one_sub_sq_div_two_le_cos (dot3R k (fccEdge6 a))]
  have hhi : (1 / 3 : ℝ) * dot3R k k - lambdaFCC k ≤ (1 / 24 : ℝ) * (dot3R k k) ^ 2 := by
    rw [hdiff_eq]
    have hsum_le : (∑ a : Fin 6,
        ((dot3R k (fccEdge6 a)) ^ 2 / 2 - (1 - Real.cos (dot3R k (fccEdge6 a))))) ≤
        ∑ a : Fin 6, (dot3R k (fccEdge6 a)) ^ 4 / 24 :=
      Finset.sum_le_sum fun a _ => by linarith [cos_le_one_sub_sq_add_quartic (dot3R k (fccEdge6 a))]
    rw [← Finset.sum_div] at hsum_le
    linarith
  exact ⟨hquad, hquad3, hlo, hhi⟩

private lemma lambdaFCC_isotropy_and_limit (k : Fin 3 → ℝ) :
    (∑ a : Fin 6, (dot3R k (fccEdge6 a)) ^ 2) = 4 * dot3R k k ∧
    (1 / 12 : ℝ) * (∑ a : Fin 6, (dot3R k (fccEdge6 a)) ^ 2) = (1 / 3 : ℝ) * dot3R k k ∧
    0 ≤ (1 / 3 : ℝ) * dot3R k k - lambdaFCC k ∧
    (1 / 3 : ℝ) * dot3R k k - lambdaFCC k ≤ (1 / 24 : ℝ) * (dot3R k k) ^ 2 ∧
    Tendsto (fun t : ℝ => lambdaFCC (fun i => t * k i) / t ^ 2)
      (𝓝[≠] 0) (𝓝 ((1 / 3 : ℝ) * dot3R k k)) := by
  have hb0 := lambdaFCC_taylor_bounds k
  have hbound_scale : ∀ t : ℝ, t ≠ 0 →
      0 ≤ (1 / 3 : ℝ) * dot3R k k - lambdaFCC (fun i => t * k i) / t ^ 2 ∧
      (1 / 3 : ℝ) * dot3R k k - lambdaFCC (fun i => t * k i) / t ^ 2 ≤
        ((1 / 24 : ℝ) * (dot3R k k) ^ 2) * t ^ 2 := by
    intro t ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    have hdk : dot3R (fun i => t * k i) (fun i => t * k i) = t ^ 2 * dot3R k k := by
      unfold dot3R; simp only [Fin.sum_univ_three]; ring
    have hbt := lambdaFCC_taylor_bounds (fun i => t * k i)
    have hlo_t : 0 ≤ (1 / 3 : ℝ) * (t ^ 2 * dot3R k k) - lambdaFCC (fun i => t * k i) := by
      rw [← hdk]; exact hbt.2.2.1
    have hhi_t : (1 / 3 : ℝ) * (t ^ 2 * dot3R k k) - lambdaFCC (fun i => t * k i) ≤
        ((1 / 24 : ℝ) * (dot3R k k) ^ 2) * t ^ 2 * t ^ 2 := by
      have h1 := hbt.2.2.2
      rw [hdk] at h1
      have hpow : (1 / 24 : ℝ) * (t ^ 2 * dot3R k k) ^ 2 =
          ((1 / 24 : ℝ) * (dot3R k k) ^ 2) * t ^ 2 * t ^ 2 := by ring
      linarith
    have heq_div : (1 / 3 : ℝ) * dot3R k k - lambdaFCC (fun i => t * k i) / t ^ 2 =
        ((1 / 3 : ℝ) * (t ^ 2 * dot3R k k) - lambdaFCC (fun i => t * k i)) / t ^ 2 := by
      field_simp [ht2.ne']
    rw [heq_div]
    exact ⟨div_nonneg hlo_t ht2.le, (div_le_iff₀ ht2).mpr hhi_t⟩
  have hlim_diff : Tendsto
      (fun t : ℝ => (1 / 3 : ℝ) * dot3R k k - lambdaFCC (fun i => t * k i) / t ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hupper : Tendsto (fun t : ℝ => ((1 / 24 : ℝ) * (dot3R k k) ^ 2) * t ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => ((1 / 24 : ℝ) * (dot3R k k) ^ 2) * t ^ 2) :=
        continuous_const.mul (continuous_pow 2)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hbound_scale t ht).1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hbound_scale t ht).2
  have hlim : Tendsto (fun t : ℝ => lambdaFCC (fun i => t * k i) / t ^ 2)
      (𝓝[≠] 0) (𝓝 ((1 / 3 : ℝ) * dot3R k k)) := by
    have hconst : Tendsto (fun _ : ℝ => (1 / 3 : ℝ) * dot3R k k)
        (𝓝[≠] 0) (𝓝 ((1 / 3 : ℝ) * dot3R k k)) := tendsto_const_nhds
    have hsub := hconst.sub hlim_diff
    rw [sub_zero] at hsub
    exact hsub.congr fun t => by ring
  exact ⟨hb0.1, hb0.2.1, hb0.2.2.1, hb0.2.2.2, hlim⟩

private lemma G_FCC_cont_harmonic_and_gauss :
    (∀ r : ℝ, 0 < r →
      G_FCC_cont r = Phi_coul 6 r ∧
      HasDerivAt G_FCC_cont (G_FCC_cont' r) r ∧
      HasDerivAt G_FCC_cont' (G_FCC_cont'' r) r ∧
      G_FCC_cont'' r + (2 / r) * G_FCC_cont' r = 0 ∧
      4 * Real.pi * r ^ 2 * (-G_FCC_cont' r) = 6 ∧
      (1 / 3 : ℝ) * (4 * Real.pi * r ^ 2 * (-G_FCC_cont' r)) = 2) ∧
    (∀ x y z : ℝ, 0 < x ^ 2 + y ^ 2 + z ^ 2 →
      deriv^[2] (G_FCC_cont_x y z) x +
      deriv^[2] (G_FCC_cont_x x z) y +
      deriv^[2] (G_FCC_cont_x x y) z = 0) ∧
    (∀ (g : ℝ) (n : ℕ),
      8 * E_n (3 * g / (16 * Real.pi)) n = -(9 * g ^ 2) / (64 * Real.pi ^ 2 * (n : ℝ) ^ 2)) := by
  refine ⟨fun r hr => ?_, fun x y z hxyz => ?_, fun g n => ?_⟩
  · have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hphi : G_FCC_cont r = Phi_coul 6 r := by
      unfold G_FCC_cont Phi_coul
      field_simp [hr.ne', hpi.ne']
      ring
    have hd1 : HasDerivAt G_FCC_cont (G_FCC_cont' r) r := by
      have hden : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) r := by
        simpa using (hasDerivAt_id r).const_mul (2 * Real.pi)
      have hdiv := (hasDerivAt_const r (3 : ℝ)).fun_div hden (by positivity)
      have hfun : (fun u : ℝ => (3 : ℝ) / (2 * Real.pi * u)) = G_FCC_cont := rfl
      rw [hfun] at hdiv
      refine hdiv.congr_deriv ?_
      unfold G_FCC_cont'
      field_simp [hr.ne', hpi.ne']
      ring
    have hd2 : HasDerivAt G_FCC_cont' (G_FCC_cont'' r) r := by
      have hpow : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_id r).fun_pow 2
      have hden : HasDerivAt (fun u : ℝ => 2 * Real.pi * u ^ 2) (2 * Real.pi * (2 * r)) r :=
        hpow.const_mul (2 * Real.pi)
      have hdiv := (hasDerivAt_const r (-3 : ℝ)).fun_div hden (by positivity)
      have hfun : (fun u : ℝ => (-3 : ℝ) / (2 * Real.pi * u ^ 2)) = G_FCC_cont' := rfl
      rw [hfun] at hdiv
      refine hdiv.congr_deriv ?_
      unfold G_FCC_cont''
      field_simp [hr.ne', hpi.ne']
      ring
    have hrad : G_FCC_cont'' r + (2 / r) * G_FCC_cont' r = 0 := by
      unfold G_FCC_cont' G_FCC_cont''
      field_simp [hr.ne', hpi.ne']
      ring
    have hflux : 4 * Real.pi * r ^ 2 * (-G_FCC_cont' r) = 6 := by
      unfold G_FCC_cont'
      field_simp [hr.ne', hpi.ne']
      ring
    have hvol : (1 / 3 : ℝ) * (4 * Real.pi * r ^ 2 * (-G_FCC_cont' r)) = 2 := by
      rw [hflux]; norm_num
    exact ⟨hphi, hd1, hd2, hrad, hflux, hvol⟩
  · have hfeq : ∀ b c : ℝ,
        (fun u : ℝ => Phi_N_x (-(3 / (2 * Real.pi))) 1 b c u) = G_FCC_cont_x b c := by
      intro b c; funext u; unfold Phi_N_x G_FCC_cont_x; ring
    have hharm := NewtonGravity_InverseSquare_Gauss_KeplerLRL_And_WEP.2.1
      (-(3 / (2 * Real.pi))) 1 x y z hxyz
    simpa only [hfeq] using hharm
  · unfold E_n
    by_cases hn : (n : ℝ) = 0
    · simp [hn]
    · field_simp [Real.pi_ne_zero, hn]
      ring

/-- **Upgraded Headline Theorem (`HydrogenAtom_FCC12Green0BoundStates_AllG1s_OrthogonalT1u2p_And_FCCContinuumPrefactor`, Bridge A1, `shape, not a result`):**
Upgrades `FCC12` lattice Hydrogen from the single-site `phiPoint0FCC` impurity to the exact `44`-orbit
periodic zero-mean Poisson Green's function `green0FCC` (`NewtonAndRedshift`), proving:
1. **Zero-mean `H_Green_FCC` Hamiltonian:** `const1FCC` has exact zero energy `fccGreenEnergy g const1FCC = 0`
   for all `g : ℝ` (eliminating the `-g / 864` constant-mode artifact), and `H_Green_FCC g` is symmetric.
2. **All-`g > 0` `1s` (`A_1g`) bound state & localized `delta0FCC`:** `psi1sGreen (eps1sGreen g)` achieves
   strictly negative energy and Rayleigh quotient `< 0 = fccGreenEnergy g const1FCC / fccNormSqR const1FCC`
   for EVERY `g > 0` (computed in `O(1)` from `green0FCC_sum_zero` and the periodic Poisson identity), while
   `delta0FCC` has exact energy `12 - g * green0FCC 0 < 0` for all `g > 12 / green0FCC 0`.
3. **Exact `O_h` cubic `2p` (`T_1u`) triplet `{psi2pX, psi2pY, psi2pZ}`:** `green0FCC` is invariant under
   all three axis reflections `negAxisFCC a` and cyclic permutation `cycAxisFCC`; `{psi2pX, psi2pY, psi2pZ}`
   are strictly orthogonal to EVERY axis-even (`A_1g`) state (including `const1FCC`, `delta0FCC`,
   `green0FCC`, and `psi1sGreen`), pairwise mutually orthogonal, exact `3`-fold degenerate with Rayleigh
   quotient `10 - g * green0FCC (fccShiftVec 0)` (`< 0` for all `g > 10 / green0FCC (fccShiftVec 0)`), and
   strictly above `1s` (`E_1s < E_2p` for `delta0FCC` whenever `g > 1728 / 863`, and via an `A_1g` bound
   witness for EVERY `g > 0`).
4. **Exact `FCC` continuum Poisson prefactor `3 / (2 * pi * r)` & `O(|k|^2)` isotropy:** normalized `FCC`
   dispersion `lambdaFCC k` equals `|k|^2 / 3` up to `0 <= |k|^2 / 3 - lambdaFCC k <= |k|^4 / 24` with
   isotropic limit `|k|^2 / 3`, and `G_FCC_cont r = 3 / (2 * pi * r)` is 3D harmonic with exact Gauss
   sphere flux `6 = 3 * V_site` (`V_site = 2 = 12^3 / 864`) and Bohr energy scaling
   `8 * E_n (3 * g / (16 * pi)) n = -9 * g^2 / (64 * pi^2 * n^2)`. -/
theorem HydrogenAtom_FCC12Green0BoundStates_AllG1s_OrthogonalT1u2p_And_FCCContinuumPrefactor :
    ((∑ x : FCC12, green0FCC x = 0) ∧
      (∀ x : FCC12, -lapFCC green0FCC x = 12 * (if x = 0 then (1 : ℝ) else 0) - 12 / 864) ∧
      green0FCC 0 = (106067118693367229 : ℝ) / (86145268976807040 : ℝ) ∧
      green0FCC (fccShiftVec 0) = (20021554888987049 : ℝ) / (86145268976807040 : ℝ) ∧
      green0FCC 0 - green0FCC (fccShiftVec 0) = (863 / 864 : ℝ) ∧
      (∀ g : ℝ, fccGreenEnergy g const1FCC = 0) ∧
      (∀ (g : ℝ) (φ ψ : FCC12 → ℝ),
        ∑ x : FCC12, φ x * H_Green_FCC g ψ x = ∑ x : FCC12, H_Green_FCC g φ x * ψ x)) ∧
    ((0 < green0SqSum) ∧
      (∀ (g eps : ℝ),
        fccNormSqR (psi1sGreen eps) = 864 + eps ^ 2 * green0SqSum ∧
        fccGreenEnergy g (psi1sGreen eps) =
          eps ^ 2 * (12 * green0FCC 0) - g * (2 * eps * green0SqSum + eps ^ 2 * green0CubeSum)) ∧
      (∀ g : ℝ, 0 < g →
        0 < eps1sGreen g ∧
        0 < fccNormSqR (psi1sGreen (eps1sGreen g)) ∧
        fccGreenEnergy g (psi1sGreen (eps1sGreen g)) < 0 ∧
        fccGreenEnergy g (psi1sGreen (eps1sGreen g)) / fccNormSqR (psi1sGreen (eps1sGreen g)) <
          fccGreenEnergy g const1FCC / fccNormSqR const1FCC) ∧
      (∀ g : ℝ,
        fccGreenEnergy g delta0FCC = 12 - g * green0FCC 0 ∧
        (12 / green0FCC 0 < g → fccGreenEnergy g delta0FCC < 0))) ∧
    (((∀ (a : Fin 3) (x : FCC12), green0FCC (negAxisFCC a x) = green0FCC x) ∧
        (∀ x : FCC12, green0FCC (cycAxisFCC x) = green0FCC x)) ∧
      (∀ eps : ℝ,
        IsAxisEvenFCC const1FCC ∧ IsAxisEvenFCC delta0FCC ∧
        IsAxisEvenFCC green0FCC ∧ IsAxisEvenFCC (psi1sGreen eps)) ∧
      (∀ φ : FCC12 → ℝ, IsAxisEvenFCC φ →
        fccInnerR φ psi2pX = 0 ∧ fccInnerR φ psi2pY = 0 ∧ fccInnerR φ psi2pZ = 0) ∧
      (fccInnerR psi2pX psi2pY = 0 ∧ fccInnerR psi2pY psi2pZ = 0 ∧ fccInnerR psi2pZ psi2pX = 0) ∧
      (fccNormSqR psi2pX = 8 ∧ fccNormSqR psi2pY = 8 ∧ fccNormSqR psi2pZ = 8) ∧
      (∀ g : ℝ,
        fccGreenEnergy g psi2pX = 80 - 8 * g * green0FCC (fccShiftVec 0) ∧
        fccGreenEnergy g psi2pY = fccGreenEnergy g psi2pX ∧
        fccGreenEnergy g psi2pZ = fccGreenEnergy g psi2pX ∧
        fccGreenEnergy g psi2pX / fccNormSqR psi2pX = 10 - g * green0FCC (fccShiftVec 0) ∧
        (10 / green0FCC (fccShiftVec 0) < g →
          fccGreenEnergy g psi2pX < 0 ∧
          fccGreenEnergy g delta0FCC / fccNormSqR delta0FCC <
            fccGreenEnergy g psi2pX / fccNormSqR psi2pX ∧
          fccGreenEnergy g psi2pX / fccNormSqR psi2pX < 0) ∧
        (1728 / 863 < g →
          fccGreenEnergy g delta0FCC / fccNormSqR delta0FCC <
            fccGreenEnergy g psi2pX / fccNormSqR psi2pX)) ∧
      (∀ g : ℝ, 0 < g →
        ∃ ψ1s : FCC12 → ℝ, IsAxisEvenFCC ψ1s ∧ 0 < fccNormSqR ψ1s ∧
          fccGreenEnergy g ψ1s / fccNormSqR ψ1s < 0 ∧
          fccGreenEnergy g ψ1s / fccNormSqR ψ1s <
            fccGreenEnergy g psi2pX / fccNormSqR psi2pX)) ∧
    ((∀ k : Fin 3 → ℝ,
        (∑ e : Fin 12, (1 - Real.cos (dot3R k (fun i => (fccShiftsZ e i : ℝ))))) =
          12 * lambdaFCC k ∧
        lambdaFCC k = 1 - (1 / 3 : ℝ) *
          (Real.cos (k 0) * Real.cos (k 1) + Real.cos (k 1) * Real.cos (k 2) +
            Real.cos (k 2) * Real.cos (k 0)) ∧
        (1 / 12 : ℝ) * (∑ a : Fin 6, (dot3R k (fccEdge6 a)) ^ 2) = (1 / 3 : ℝ) * dot3R k k ∧
        0 ≤ (1 / 3 : ℝ) * dot3R k k - lambdaFCC k ∧
        (1 / 3 : ℝ) * dot3R k k - lambdaFCC k ≤ (1 / 24 : ℝ) * (dot3R k k) ^ 2 ∧
        Tendsto (fun t : ℝ => lambdaFCC (fun i => t * k i) / t ^ 2)
          (𝓝[≠] 0) (𝓝 ((1 / 3 : ℝ) * dot3R k k))) ∧
      (∀ r : ℝ, 0 < r →
        G_FCC_cont r = Phi_coul 6 r ∧
        HasDerivAt G_FCC_cont (G_FCC_cont' r) r ∧
        HasDerivAt G_FCC_cont' (G_FCC_cont'' r) r ∧
        G_FCC_cont'' r + (2 / r) * G_FCC_cont' r = 0 ∧
        4 * Real.pi * r ^ 2 * (-G_FCC_cont' r) = 6 ∧
        (1 / 3 : ℝ) * (4 * Real.pi * r ^ 2 * (-G_FCC_cont' r)) = 2) ∧
      (∀ x y z : ℝ, 0 < x ^ 2 + y ^ 2 + z ^ 2 →
        deriv^[2] (G_FCC_cont_x y z) x +
        deriv^[2] (G_FCC_cont_x x z) y +
        deriv^[2] (G_FCC_cont_x x y) z = 0) ∧
      (∀ (g : ℝ) (n : ℕ),
        8 * E_n (3 * g / (16 * Real.pi)) n = -(9 * g ^ 2) / (64 * Real.pi ^ 2 * (n : ℝ) ^ 2))) := by
  have hdn : fccNormSqR delta0FCC = 1 :=
    (Hydrogen_Rydberg_PhotonTransitions_And_FCC12_CoulombBoundState.2.2.2.2 0).1
  have h2p0 := psi2pX_norm_and_energy 0
  have hnormY : fccNormSqR psi2pY = 8 := by
    unfold psi2pY
    rw [fccNormSqR_comp_cycAxis, h2p0.1]
  have hnormZ : fccNormSqR psi2pZ = 8 := by
    unfold psi2pZ
    rw [fccNormSqR_comp_cycAxis, hnormY]
  have hcont := G_FCC_cont_harmonic_and_gauss
  refine ⟨⟨green0FCC_sum_zero', green0FCC_poisson_eq', green0FCC_zero_eq,
      green0FCC_shift_eq 0, green0FCC_zero_sub_shift0, fccGreenEnergy_const1, H_Green_FCC_symm⟩,
    ⟨green0SqSum_pos, fun g eps => ⟨fccNormSqR_psi1sGreen eps, fccGreenEnergy_psi1sGreen g eps⟩,
      fun g hg => ?_, fun g => ?_⟩,
    ⟨⟨green0FCC_negAxis, green0FCC_cycAxis⟩, axisEven_standard, fun φ hφ => ?_, ?_,
      ⟨h2p0.1, hnormY, hnormZ⟩, fun g => ?_, fun g hg => ?_⟩,
    ⟨fun k => ?_, hcont.1, hcont.2.1, hcont.2.2⟩⟩
  · have hb := psi1sGreen_bound_all_pos g hg
    refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_⟩
    rw [fccGreenEnergy_const1, zero_div]
    exact hb.2.2.2
  · refine ⟨fccGreenEnergy_delta0 g, fun hg => ?_⟩
    rw [fccGreenEnergy_delta0]
    have hlt : 12 < g * green0FCC 0 := (div_lt_iff₀ green0FCC_zero_pos).mp hg
    linarith
  · exact ⟨fccInnerR_eq_zero_of_even_odd 0 φ psi2pX (hφ 0) (fun x => (psi2pX_negAxis x).1),
      fccInnerR_eq_zero_of_even_odd 1 φ psi2pY (hφ 1) (fun x => (psi2pY_negAxis x).2.1),
      fccInnerR_eq_zero_of_even_odd 2 φ psi2pZ (hφ 2) (fun x => (psi2pZ_negAxis x).2.2)⟩
  · exact ⟨fccInnerR_eq_zero_of_even_odd 1 psi2pX psi2pY
        (fun x => (psi2pX_negAxis x).2.1) (fun x => (psi2pY_negAxis x).2.1),
      fccInnerR_eq_zero_of_even_odd 2 psi2pY psi2pZ
        (fun x => (psi2pY_negAxis x).2.2) (fun x => (psi2pZ_negAxis x).2.2),
      fccInnerR_eq_zero_of_even_odd 0 psi2pZ psi2pX
        (fun x => (psi2pZ_negAxis x).1) (fun x => (psi2pX_negAxis x).1)⟩
  · have h2p := psi2pX_norm_and_energy g
    have hEY : fccGreenEnergy g psi2pY = fccGreenEnergy g psi2pX := by
      unfold psi2pY; exact fccGreenEnergy_comp_cycAxis g psi2pX
    have hEZ : fccGreenEnergy g psi2pZ = fccGreenEnergy g psi2pX := by
      unfold psi2pZ; rw [fccGreenEnergy_comp_cycAxis g psi2pY, hEY]
    have hray2p : fccGreenEnergy g psi2pX / fccNormSqR psi2pX =
        10 - g * green0FCC (fccShiftVec 0) := by
      rw [h2p.2.2, h2p.1]; ring
    have hord : 1728 / 863 < g →
        fccGreenEnergy g delta0FCC / fccNormSqR delta0FCC <
          fccGreenEnergy g psi2pX / fccNormSqR psi2pX := by
      intro hg
      rw [fccGreenEnergy_delta0, hdn, div_one, hray2p]
      have hsub : g * green0FCC 0 - g * green0FCC (fccShiftVec 0) = g * (863 / 864 : ℝ) := by
        calc g * green0FCC 0 - g * green0FCC (fccShiftVec 0)
            = g * (green0FCC 0 - green0FCC (fccShiftVec 0)) := by ring
          _ = g * (863 / 864 : ℝ) := by rw [green0FCC_zero_sub_shift0]
      linarith
    refine ⟨h2p.2.2, hEY, hEZ, hray2p, fun hg => ?_, hord⟩
    have hlt10 : 10 < g * green0FCC (fccShiftVec 0) := (div_lt_iff₀ green0FCC_shift0_pos).mp hg
    have hgt_gap : (1728 / 863 : ℝ) < g := by
      have hcmp : (1728 / 863 : ℝ) < 10 / green0FCC (fccShiftVec 0) := by
        rw [green0FCC_shift_eq 0]; norm_num
      exact lt_trans hcmp hg
    refine ⟨by rw [h2p.2.2]; linarith, hord hgt_gap, by rw [hray2p]; linarith⟩
  · have h2p := psi2pX_norm_and_energy g
    have hray2p : fccGreenEnergy g psi2pX / fccNormSqR psi2pX =
        10 - g * green0FCC (fccShiftVec 0) := by
      rw [h2p.2.2, h2p.1]; ring
    by_cases hle : g ≤ 10 / green0FCC (fccShiftVec 0)
    · have hb := psi1sGreen_bound_all_pos g hg
      have h2p_nn : 0 ≤ fccGreenEnergy g psi2pX / fccNormSqR psi2pX := by
        rw [hray2p]
        have : g * green0FCC (fccShiftVec 0) ≤ 10 :=
          (le_div_iff₀ green0FCC_shift0_pos).mp hle
        linarith
      exact ⟨psi1sGreen (eps1sGreen g), (axisEven_standard (eps1sGreen g)).2.2.2,
        hb.2.1, hb.2.2.2, lt_of_lt_of_le hb.2.2.2 h2p_nn⟩
    · push Not at hle
      have hlt10 : 10 < g * green0FCC (fccShiftVec 0) := (div_lt_iff₀ green0FCC_shift0_pos).mp hle
      have hcmp : (1728 / 863 : ℝ) < 10 / green0FCC (fccShiftVec 0) := by
        rw [green0FCC_shift_eq 0]; norm_num
      have hgt_gap : (1728 / 863 : ℝ) < g := lt_trans hcmp hle
      have hsub : g * green0FCC 0 - g * green0FCC (fccShiftVec 0) = g * (863 / 864 : ℝ) := by
        calc g * green0FCC 0 - g * green0FCC (fccShiftVec 0)
            = g * (green0FCC 0 - green0FCC (fccShiftVec 0)) := by ring
          _ = g * (863 / 864 : ℝ) := by rw [green0FCC_zero_sub_shift0]
      have hlt12 : fccGreenEnergy g delta0FCC / fccNormSqR delta0FCC <
          fccGreenEnergy g psi2pX / fccNormSqR psi2pX := by
        rw [fccGreenEnergy_delta0, hdn, div_one, hray2p]
        linarith
      have h2p_neg : fccGreenEnergy g psi2pX / fccNormSqR psi2pX < 0 := by
        rw [hray2p]; linarith
      exact ⟨delta0FCC, (axisEven_standard 0).2.1, by rw [hdn]; norm_num,
        lt_trans hlt12 h2p_neg, hlt12⟩
  · have h1 := lambdaFCC_eq_sum12_and_cosProd k
    have h2 := lambdaFCC_isotropy_and_limit k
    exact ⟨h1.1, h1.2, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩

end Reached.HydrogenAtom

#print axioms Reached.HydrogenAtom.HydrogenAtom_RadialCoulombSpectrum_SO4Factorization_RydbergPhoton_And_FCC12BoundState
#print axioms Reached.HydrogenAtom.HydrogenAtom_FCC12Green0BoundStates_AllG1s_OrthogonalT1u2p_And_FCCContinuumPrefactor
