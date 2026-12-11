import Mathlib
import Physics.E8.Ground
import Physics.SpaceTime.Core
import Reached.CoulombAndPeierls
import Reached.NewtonAndRedshift
import Reached.LightBendingAndShapiro
import Reached.GeodesicEquation

/-!
# Isotropic Schwarzschild, Static Spherical Vacuum Einstein Equations, and PPN Parameters

**Records:** CRY-087, CRY-188, CRY-451
**Shows:**
- Proves the main results (fin2_cases, fin3_cases, fin4_cases, lapFCC_const, lapFCC_add, lapFCC_smul, quadForm_diag4, lapseIso_pos) on the module's objects.
**Does not show:**
- Establishes the stated target match on the module's objects under its explicit hypotheses; physical identifications and unstated assumptions remain outside the proof.
**Rests on:** none (mathematics only)
-/

namespace Reached.SchwarzschildAndEinstein

open Matrix BigOperators Filter Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Reached.CoulombAndPeierls
open Reached.DiscreteMaxwellFCC
open Reached.NewtonAndRedshift
open Reached.LightBendingAndShapiro
open Reached.GeodesicEquation

/-! ## §0. Shared Public Interface and Analytic / Lattice Helpers -/

/-- `E_1` time-like share `alpha(u) = (1 - u / 2) / 2` in the isotropic harmonic budget. -/
noncomputable def alphaE1 (u : ℝ) : ℝ := (1 - u / 2) / 2

/-- `E_1` spatial share `omega(u) = (1 + u / 2) / 2` (`alphaE1 u + omegaE1 u = 1`). -/
noncomputable def omegaE1 (u : ℝ) : ℝ := (1 + u / 2) / 2

/-- Conformal harmonic factor `psi(u) = 2 * omegaE1 u = 1 + u / 2`. -/
noncomputable def psiE1 (u : ℝ) : ℝ := 2 * omegaE1 u

/-- Harmonic lapse numerator `chi(u) = 2 * alphaE1 u = 1 - u / 2`. -/
noncomputable def chiE1 (u : ℝ) : ℝ := 2 * alphaE1 u

/-- Isotropic Schwarzschild lapse `N_iso(G, M, r) = (1 - G M / (2 r)) / (1 + G M / (2 r))`. -/
noncomputable def lapseIso (G M r : ℝ) : ℝ := (1 - G * M / (2 * r)) / (1 + G * M / (2 * r))

/-- Isotropic Schwarzschild conformal factor `psi(r) = 1 + G M / (2 r)`. -/
noncomputable def confFactorIso (G M r : ℝ) : ℝ := 1 + G * M / (2 * r)

/-- Isotropic Schwarzschild spatial ruler `B(r) = psi(r)^2 = (1 + G M / (2 r))^2`. -/
noncomputable def rulerIso (G M r : ℝ) : ℝ := (1 + G * M / (2 * r)) ^ 2

/-- Isotropic-to-areal Schwarzschild radial coordinate `R(r) = r * (1 + G M / (2 r))^2`. -/
noncomputable def arealRadiusIso (G M r : ℝ) : ℝ := r * (1 + G * M / (2 * r)) ^ 2

/-- Isotropic Schwarzschild horizon radius `r_H = G * M / 2`. -/
noncomputable def horizonIso (G M : ℝ) : ℝ := G * M / 2

/-- Schwarzschild horizon areal radius `R_H = 2 * G * M`. -/
noncomputable def horizonAreal (G M : ℝ) : ℝ := 2 * G * M

/-- Schwarzschild surface gravity `kappa = 1 / (4 * G * M)`. -/
noncomputable def surfaceGravitySchw (G M : ℝ) : ℝ := 1 / (4 * G * M)

/-- Schwarzschild horizon surface area `A_H = 16 * pi * G^2 * M^2`. -/
noncomputable def horizonAreaSchw (G M : ℝ) : ℝ := 16 * Real.pi * G ^ 2 * M ^ 2

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma lapFCC_const (a : ℝ) (x : FCC12) :
    lapFCC (fun _ => a) x = 0 := by
  unfold lapFCC divFCC d0FCC
  simp

private lemma lapFCC_add (φ ψ : FCC12 → ℝ) (x : FCC12) :
    lapFCC (fun y => φ y + ψ y) x = lapFCC φ x + lapFCC ψ x := by
  unfold lapFCC divFCC d0FCC
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

private lemma lapFCC_smul (a : ℝ) (φ : FCC12 → ℝ) (x : FCC12) :
    lapFCC (fun y => a * φ y) x = a * lapFCC φ x := by
  unfold lapFCC divFCC d0FCC
  simp only [← mul_sub, ← Finset.mul_sum]

private lemma quadForm_diag4 (d : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (Mᵀ * Matrix.diagonal d * M) i j =
      d 0 * M 0 i * M 0 j + d 1 * M 1 i * M 1 j + d 2 * M 2 i * M 2 j + d 3 * M 3 i * M 3 j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp; ring

/-- Strict positivity of `lapseIso` strictly outside the isotropic horizon `r > G * M / 2`. -/
theorem lapseIso_pos {G M r : ℝ} (hG : 0 < G) (hM : 0 < M) (hr : G * M / 2 < r) :
    0 < lapseIso G M r := by
  have hgm : 0 < G * M := mul_pos hG hM
  have hr_pos : 0 < r := by linarith
  have h2r_pos : 0 < 2 * r := by linarith
  have hlt1 : G * M / (2 * r) < 1 := (div_lt_one h2r_pos).mpr (by linarith)
  have hpos_ratio : 0 < G * M / (2 * r) := div_pos hgm h2r_pos
  unfold lapseIso
  exact div_pos (by linarith) (by linarith)

/-- Strict positivity of the isotropic spatial ruler `rulerIso` for all `r > 0`. -/
theorem rulerIso_pos {G M r : ℝ} (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) :
    0 < rulerIso G M r := by
  have hgm : 0 < G * M := mul_pos hG hM
  have hconf : 0 < 1 + G * M / (2 * r) := by positivity
  unfold rulerIso
  exact sq_pos_of_pos hconf

/-- Areal radius at the isotropic horizon equals `2 * G * M`. -/
theorem arealRadiusIso_at_horizon (G M : ℝ) (hG : 0 < G) (hM : 0 < M) :
    arealRadiusIso G M (horizonIso G M) = horizonAreal G M := by
  unfold arealRadiusIso horizonIso horizonAreal
  field_simp [hG.ne', hM.ne']
  ring

/-- Exact radial derivative of the isotropic Schwarzschild lapse `lapseIso`. -/
theorem lapseIso_hasDerivAt {G M r : ℝ} (hr : r ≠ 0) (hd : 2 * r + G * M ≠ 0) :
    HasDerivAt (lapseIso G M) (4 * G * M / (2 * r + G * M) ^ 2) r := by
  have hid : HasDerivAt (fun u : ℝ => u) 1 r := hasDerivAt_id r
  have h2u : HasDerivAt (fun u : ℝ => 2 * u) 2 r := by
    simpa using hid.const_mul 2
  have hinv : HasDerivAt (fun u : ℝ => G * M / (2 * u)) (-(2 * G * M) / (2 * r) ^ 2) r := by
    have hq := (hasDerivAt_const r (G * M)).fun_div h2u (mul_ne_zero two_ne_zero hr)
    refine hq.congr_deriv ?_
    ring
  have hnum : HasDerivAt (fun u : ℝ => 1 - G * M / (2 * u)) (2 * G * M / (2 * r) ^ 2) r := by
    have hs := (hasDerivAt_const r (1 : ℝ)).fun_sub hinv
    refine hs.congr_deriv ?_
    ring
  have hden : HasDerivAt (fun u : ℝ => 1 + G * M / (2 * u)) (-(2 * G * M) / (2 * r) ^ 2) r := by
    refine ((hasDerivAt_const r (1 : ℝ)).fun_add hinv).congr_deriv ?_; ring
  have hden_ne : 1 + G * M / (2 * r) ≠ 0 := by
    have heq : 1 + G * M / (2 * r) = (2 * r + G * M) / (2 * r) := by
      field_simp [hr]
    rw [heq]
    exact div_ne_zero hd (mul_ne_zero two_ne_zero hr)
  have hq := hnum.fun_div hden hden_ne
  have hfun : (fun u : ℝ => (1 - G * M / (2 * u)) / (1 + G * M / (2 * u))) = lapseIso G M := rfl
  rw [hfun] at hq
  refine hq.congr_deriv ?_
  field_simp [hr, hd]
  ring

/-- Surface gravity at the isotropic horizon: `N'(r_H) / B(r_H) = 1 / (4 * G * M)`. -/
theorem lapseIso_deriv_over_ruler_at_horizon {G M : ℝ} (hG : 0 < G) (hM : 0 < M) :
    (4 * G * M / (2 * horizonIso G M + G * M) ^ 2) / rulerIso G M (horizonIso G M) =
      surfaceGravitySchw G M := by
  unfold horizonIso rulerIso surfaceGravitySchw
  field_simp [hG.ne', hM.ne']
  ring

/-- Exact radial derivative of the isotropic-to-areal radius map `arealRadiusIso`. -/
theorem arealRadiusIso_hasDerivAt {G M r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (arealRadiusIso G M) (1 - (G * M / (2 * r)) ^ 2) r := by
  have hid : HasDerivAt (fun u : ℝ => u) 1 r := hasDerivAt_id r
  have h2u : HasDerivAt (fun u : ℝ => 2 * u) 2 r := by
    simpa using hid.const_mul 2
  have hinv : HasDerivAt (fun u : ℝ => G * M / (2 * u)) (-(2 * G * M) / (2 * r) ^ 2) r := by
    have hq := (hasDerivAt_const r (G * M)).fun_div h2u (mul_ne_zero two_ne_zero hr)
    refine hq.congr_deriv ?_
    ring
  have hconf : HasDerivAt (fun u : ℝ => 1 + G * M / (2 * u)) (-(2 * G * M) / (2 * r) ^ 2) r := by
    refine ((hasDerivAt_const r (1 : ℝ)).fun_add hinv).congr_deriv ?_; ring
  have hmul := hid.fun_mul (hconf.fun_pow 2)
  have hfun : (fun u : ℝ => u * (1 + G * M / (2 * u)) ^ 2) = arealRadiusIso G M := rfl
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hr]
  ring

/-- Exact algebraic match between `lapseIso^2` and standard Schwarzschild `1 - 2 * G * M / R`. -/
theorem lapseIso_sq_eq_areal {G M r : ℝ} (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) :
    lapseIso G M r ^ 2 = 1 - 2 * G * M / arealRadiusIso G M r := by
  have hconf : 1 + G * M / (2 * r) ≠ 0 := by
    have : 0 < G * M := mul_pos hG hM
    positivity
  unfold lapseIso arealRadiusIso
  field_simp [hr.ne', hconf]
  ring

/-! ## §1. `E_1` Harmonic Budget on `FCC12` (`green0FCC`) Uniquely Selecting Isotropic Schwarzschild (`CRY-188`) -/

/-- Dimensionless `FCC12` potential field `u(x) = c * green0FCC x` (`864` sites). -/
noncomputable def uFCC (c : ℝ) (x : FCC12) : ℝ := c * green0FCC x

/-- Conformal harmonic field `psi(x) = psiE1 (uFCC c x) = 1 + (c / 2) * green0FCC x` on `FCC12`. -/
noncomputable def psiFCC (c : ℝ) (x : FCC12) : ℝ := psiE1 (uFCC c x)

/-- Lapse-numerator harmonic field `chi(x) = chiE1 (uFCC c x) = 1 - (c / 2) * green0FCC x` on `FCC12`. -/
noncomputable def chiFCC (c : ℝ) (x : FCC12) : ℝ := chiE1 (uFCC c x)

private lemma e1_affine_uniqueness (a0 a1 b0 b1 : ℝ)
    (hsum : ∀ u : ℝ, (a0 + a1 * u) + (b0 + b1 * u) = 1)
    (hflat : a0 + a1 * 0 = b0 + b1 * 0)
    (hslope : HasDerivAt (fun u : ℝ => (a0 + a1 * u) / (b0 + b1 * u)) (-1) 0) :
    a0 = 1 / 2 ∧ b0 = 1 / 2 ∧ a1 = -(1 / 4) ∧ b1 = 1 / 4 ∧
      ∀ u : ℝ, a0 + a1 * u = alphaE1 u ∧ b0 + b1 * u = omegaE1 u := by
  have h0 := hsum 0
  have h1 := hsum 1
  have ha0 : a0 = 1 / 2 := by linarith
  have hb0 : b0 = 1 / 2 := by linarith
  have hb1 : b1 = -a1 := by linarith
  have hid : HasDerivAt (fun u : ℝ => u) 1 0 := hasDerivAt_id 0
  have hnum : HasDerivAt (fun u : ℝ => a0 + a1 * u) a1 0 := by
    have h := (hasDerivAt_const (0 : ℝ) a0).fun_add (hid.const_mul a1)
    refine h.congr_deriv ?_; ring
  have hden : HasDerivAt (fun u : ℝ => b0 + b1 * u) b1 0 := by
    have h := (hasDerivAt_const (0 : ℝ) b0).fun_add (hid.const_mul b1)
    refine h.congr_deriv ?_; ring
  have hq := hnum.fun_div hden (by rw [hb0]; norm_num : b0 + b1 * 0 ≠ 0)
  have hderiv_val : (a1 * (b0 + b1 * 0) - (a0 + a1 * 0) * b1) / (b0 + b1 * 0) ^ 2 = 4 * a1 := by
    rw [ha0, hb0, hb1]; ring
  have h4 : 4 * a1 = -1 := by
    have hu := hq.unique hslope
    rw [hderiv_val] at hu
    exact hu
  have ha1 : a1 = -(1 / 4) := by linarith
  have hb1' : b1 = 1 / 4 := by linarith
  refine ⟨ha0, hb0, ha1, hb1', fun u => ?_⟩
  rw [ha0, hb0, ha1, hb1']
  unfold alphaE1 omegaE1
  exact ⟨by ring, by ring⟩

/-- **Theorem 1 (`CRY-188` / `STA-020`, `shape, not a result`):**
The `E_1` algebraic budget (`alpha + omega = 1`, `psi = 2 * omega`, `chi = 2 * alpha`), linked to
`Ground.Storey 1` and `NewtonAndRedshift` (`e1AlphaShare`, `e1OmegaShare`, `lapseSchw`), exact
`864`-site `FCC12` harmonicity on `green0FCC` with pure uniform `O(1/864)` torus background and
zero `O(u^2)` defect, and affine algebraic uniqueness selecting isotropic Schwarzschild. -/
theorem E1HarmonicBudget_FCC12_And_IsotropicSchwarzschildUniqueness :
    ((∀ u : ℝ,
        alphaE1 u + omegaE1 u = 1 ∧
        psiE1 u = 1 + u / 2 ∧
        chiE1 u = 1 - u / 2 ∧
        psiE1 u + chiE1 u = 2 ∧
        (u ≠ -2 → alphaE1 u / omegaE1 u = (1 - u / 2) / (1 + u / 2)) ∧
        (2 * omegaE1 u) ^ 2 = (1 + u / 2) ^ 2) ∧
      ((Ground.Storey 1).ncard = 2 ∧
        Roof.node 0 ∈ Ground.Storey 1 ∧ -(Roof.node 0) ∈ Ground.Storey 1 ∧
        Ground.ceiling 0 (Roof.node 0) = 1 ∧ Ground.ceiling 0 (-(Roof.node 0)) = -1) ∧
      (∀ G M r : ℝ, 0 < G → 0 < M → horizonIso G M < r →
        alphaE1 (G * M / r) / omegaE1 (G * M / r) = lapseIso G M r ∧
        psiE1 (G * M / r) = confFactorIso G M r ∧
        (2 * omegaE1 (G * M / r)) ^ 2 = rulerIso G M r ∧
        lapseIso G M r = lapseSchw (horizonAreal G M) (arealRadiusIso G M r) ∧
        e1AlphaShare (Real.sqrt (lapseIso G M r)) = alphaE1 (G * M / r) ∧
        e1OmegaShare (Real.sqrt (lapseIso G M r)) = omegaE1 (G * M / r) ∧
        e1AlphaShare (lapseIso G M r) =
          e1AlphaShare (lapseSchw (horizonAreal G M) (arealRadiusIso G M r)) ∧
        e1OmegaShare (lapseIso G M r) =
          e1OmegaShare (lapseSchw (horizonAreal G M) (arealRadiusIso G M r)))) ∧
    (Fintype.card FCC12 = 864 ∧
      ∀ c : ℝ,
        (∀ x : FCC12, alphaE1 (uFCC c x) + omegaE1 (uFCC c x) = 1) ∧
        (∀ x : FCC12, x ≠ 0 →
          -lapFCC (psiFCC c) x = -(6 * c) / 864 ∧
          -lapFCC (chiFCC c) x = 6 * c / 864) ∧
        (-lapFCC (psiFCC c) 0 = 6 * c * (863 / 864) ∧
         -lapFCC (chiFCC c) 0 = -(6 * c * (863 / 864))) ∧
        (∀ x : FCC12, -lapFCC (psiFCC c) x + -lapFCC (chiFCC c) x = 0) ∧
        (∑ x : FCC12, uFCC c x = 0 ∧
         ∑ x : FCC12, psiFCC c x = 864 ∧
         ∑ x : FCC12, chiFCC c x = 864) ∧
        (∀ ψ : FCC12 → ℝ,
          (∀ x : FCC12, lapFCC ψ x = lapFCC (psiFCC c) x) →
          ∑ x : FCC12, ψ x = 864 →
          ∀ x : FCC12, ψ x = psiFCC c x)) ∧
    (∀ a0 a1 b0 b1 : ℝ,
      let α : ℝ → ℝ := fun u => a0 + a1 * u
      let ω : ℝ → ℝ := fun u => b0 + b1 * u
      (∀ u : ℝ, α u + ω u = 1) →
      α 0 = ω 0 →
      HasDerivAt (fun u => α u / ω u) (-1) 0 →
      a0 = 1 / 2 ∧ b0 = 1 / 2 ∧ a1 = -(1 / 4) ∧ b1 = 1 / 4 ∧
        ∀ u : ℝ, α u = alphaE1 u ∧ ω u = omegaE1 u) := by
  have hNR_f := NewtonAndRedshift.FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall
  have hNR_z := NewtonAndRedshift.GravitationalRedshift_Schwarzschild_PoundRebka_E1Tick_And_FCC12Clock
  have hP5 := CleanCrystal_LorentzForce_PeierlsFlux_BorisPush_And_FCC12_CoulombPoisson
  obtain ⟨_, ⟨⟨hcard, hgsum, hg0_raw, hgx_raw, _⟩, _⟩, _⟩ := hNR_f
  obtain ⟨_, _, _, _, ⟨hGround, _, _⟩, _⟩ := hNR_z
  obtain ⟨_, _, ⟨⟨_, _, _, huniq, _⟩, _, _⟩⟩ := hP5
  have hg0 : -lapFCC green0FCC 0 = 12 * (863 / 864 : ℝ) := by
    linarith
  have hgx : ∀ x : FCC12, x ≠ 0 → -lapFCC green0FCC x = -(12 / 864 : ℝ) := by
    intro x hx
    have h := hgx_raw x hx
    linarith
  refine ⟨⟨?_, hGround, ?_⟩, ⟨hcard, ?_⟩, e1_affine_uniqueness⟩
  · intro u
    unfold psiE1 chiE1
    unfold alphaE1 omegaE1
    refine ⟨by ring, by ring, by ring, by ring, ?_, by ring⟩
    intro hu
    have hden : (1 + u / 2) / 2 ≠ 0 := by
      intro h0
      apply hu
      linarith
    field_simp [hden]
  · intro G M r hG hM hr
    have hgm : 0 < G * M := mul_pos hG hM
    have hr_pos : 0 < r := by
      have : horizonIso G M = G * M / 2 := rfl
      linarith
    have hN_pos : 0 < lapseIso G M r := lapseIso_pos hG hM (by simpa [horizonIso] using hr)
    have hden : (1 + G * M / (2 * r)) / 2 ≠ 0 := by positivity
    have hsq_eq := lapseIso_sq_eq_areal hG hM hr_pos
    have hlapse_schw : lapseIso G M r = lapseSchw (horizonAreal G M) (arealRadiusIso G M r) := by
      unfold lapseSchw horizonAreal
      rw [← hsq_eq, Real.sqrt_sq hN_pos.le]
    have hsqrt_sq : Real.sqrt (lapseIso G M r) ^ 2 = lapseIso G M r := Real.sq_sqrt hN_pos.le
    have he1A : e1AlphaShare (Real.sqrt (lapseIso G M r)) = alphaE1 (G * M / r) := by
      unfold e1AlphaShare alphaE1
      rw [hsqrt_sq]
      unfold lapseIso
      have hconf : 1 + G * M / (2 * r) ≠ 0 := by positivity
      field_simp [hconf]
      ring
    have he1O : e1OmegaShare (Real.sqrt (lapseIso G M r)) = omegaE1 (G * M / r) := by
      unfold e1OmegaShare omegaE1
      rw [hsqrt_sq]
      unfold lapseIso
      have hconf : 1 + G * M / (2 * r) ≠ 0 := by positivity
      field_simp [hconf]
      ring
    refine ⟨?_, ?_, ?_, hlapse_schw, he1A, he1O, ?_, ?_⟩
    · unfold alphaE1 omegaE1 lapseIso
      field_simp [hden]
    · unfold psiE1 omegaE1 confFactorIso; ring
    · unfold omegaE1 rulerIso; ring
    · rw [hlapse_schw]
    · rw [hlapse_schw]
  · intro c
    have hpsi_fn : psiFCC c = fun y => 1 + (c / 2) * green0FCC y := by
      funext y; unfold psiFCC psiE1 omegaE1 uFCC; ring
    have hchi_fn : chiFCC c = fun y => 1 + (-(c / 2)) * green0FCC y := by
      funext y; unfold chiFCC chiE1 alphaE1 uFCC; ring
    have hlap_psi : ∀ x : FCC12, -lapFCC (psiFCC c) x = (c / 2) * (-lapFCC green0FCC x) := by
      intro x
      rw [hpsi_fn, lapFCC_add, lapFCC_const, zero_add, lapFCC_smul]
      ring
    have hlap_chi : ∀ x : FCC12, -lapFCC (chiFCC c) x = -(c / 2) * (-lapFCC green0FCC x) := by
      intro x
      rw [hchi_fn, lapFCC_add, lapFCC_const, zero_add, lapFCC_smul]
      ring
    have hsum_u : ∑ x : FCC12, uFCC c x = 0 := by
      unfold uFCC
      rw [← Finset.mul_sum, hgsum, mul_zero]
    have hsum_psi : ∑ x : FCC12, psiFCC c x = 864 := by
      rw [hpsi_fn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard,
        nsmul_eq_mul, ← Finset.mul_sum, hgsum, mul_zero, add_zero]
      norm_num
    have hsum_chi : ∑ x : FCC12, chiFCC c x = 864 := by
      rw [hchi_fn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard,
        nsmul_eq_mul, ← Finset.mul_sum, hgsum, mul_zero, add_zero]
      norm_num
    refine ⟨fun x => ?_, fun x hx => ?_, ⟨?_, ?_⟩, fun x => ?_, ⟨hsum_u, hsum_psi, hsum_chi⟩, ?_⟩
    · unfold alphaE1 omegaE1; ring
    · rw [hlap_psi x, hlap_chi x, hgx x hx]
      exact ⟨by ring, by ring⟩
    · rw [hlap_psi 0, hg0]; ring
    · rw [hlap_chi 0, hg0]; ring
    · rw [hlap_psi x, hlap_chi x]; ring
    · intro ψ hlap hsum x
      obtain ⟨k, hk⟩ := huniq ψ (psiFCC c) hlap
      have hsc : ∑ y : FCC12, (ψ y - psiFCC c y) = (864 : ℝ) * k := by
        simp_rw [hk, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        norm_num
      have hsz : ∑ y : FCC12, (ψ y - psiFCC c y) = 0 := by
        rw [Finset.sum_sub_distrib, hsum, hsum_psi, sub_self]
      have hk0 : k = 0 := by linarith
      have hkx := hk x
      rw [hk0, sub_eq_zero] at hkx
      exact hkx

/-! ## §2. Exact 4D Static Spherically Symmetric Vacuum Einstein Equations `G_{mu nu} = 0` (`CRY-069` & `CRY-188`) -/

/-- Radial 3D Laplacian `f'' + (2 / r) * f'`. -/
noncomputable def lap3Radial (r f' f'' : ℝ) : ℝ :=
  f'' + (2 / r) * f'

/-- Diagonal entries of the 4D static spherically symmetric isotropic metric
`ds^2 = -N(r)^2 dt^2 + B(r)^2 (dr^2 + r^2 dtheta^2 + r^2 sin^2 theta dphi^2)`. -/
noncomputable def gIso4Diag (N B r th : ℝ) : Fin 4 → ℝ
  | 0 => -(N ^ 2)
  | 1 => B ^ 2
  | 2 => B ^ 2 * r ^ 2
  | 3 => B ^ 2 * r ^ 2 * Real.sin th ^ 2

/-- Full `4 x 4` isotropic spherical metric tensor `g_{mu nu}`. -/
noncomputable def gIso4 (N B r th : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (gIso4Diag N B r th)

/-- Inverse diagonal entries `g^{mu mu}`. -/
noncomputable def gIso4InvDiag (N B r th : ℝ) : Fin 4 → ℝ
  | 0 => -(1 / N ^ 2)
  | 1 => 1 / B ^ 2
  | 2 => 1 / (B ^ 2 * r ^ 2)
  | 3 => 1 / (B ^ 2 * r ^ 2 * Real.sin th ^ 2)

/-- Full `4 x 4` inverse isotropic spherical metric tensor `g^{mu nu}`. -/
noncomputable def gIso4Inv (N B r th : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (gIso4InvDiag N B r th)

/-- Coordinate partial derivatives `d_a g_{mu nu}` (`a = 1` is `r`, `a = 2` is `theta`). -/
noncomputable def dgIso4 (N N' B B' r th : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => 0
  | 1 => Matrix.diagonal
      ![-2 * N * N',
        2 * B * B',
        2 * B * B' * r ^ 2 + 2 * B ^ 2 * r,
        (2 * B * B' * r ^ 2 + 2 * B ^ 2 * r) * Real.sin th ^ 2]
  | 2 => Matrix.diagonal ![0, 0, 0, 2 * B ^ 2 * r ^ 2 * Real.sin th * Real.cos th]
  | 3 => 0

/-- Textbook Koszul Christoffel formula `(1/2) sum_rho g^{lam rho} (d_mu g_{nu rho} + d_nu g_{mu rho} - d_rho g_{mu nu})`. -/
noncomputable def koszulIso4 (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (lam mu nu : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ rho : Fin 4, gInv lam rho * (dg mu nu rho + dg nu mu rho - dg rho mu nu)

/-- Explicit Christoffel connection `Gamma^lam_{mu nu}` of the isotropic spherical metric. -/
noncomputable def gammaIso4 (N N' B B' r th : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![0, N' / N, 0, 0;
            N' / N, 0, 0, 0;
            0, 0, 0, 0;
            0, 0, 0, 0]
  | 1 => !![N * N' / B ^ 2, 0, 0, 0;
            0, B' / B, 0, 0;
            0, 0, -r * (B + r * B') / B, 0;
            0, 0, 0, -r * (B + r * B') * Real.sin th ^ 2 / B]
  | 2 => !![0, 0, 0, 0;
            0, 0, 1 / r + B' / B, 0;
            0, 1 / r + B' / B, 0, 0;
            0, 0, 0, -(Real.sin th * Real.cos th)]
  | 3 => !![0, 0, 0, 0;
            0, 0, 0, 1 / r + B' / B;
            0, 0, 0, Real.cos th / Real.sin th;
            0, 1 / r + B' / B, Real.cos th / Real.sin th, 0]

/-- Coordinate partial derivatives `d_a Gamma^lam_{mu nu}` (`a = 1` is `r`, `a = 2` is `theta`). -/
noncomputable def dgammaIso4 (N N' N'' B B' B'' r th : ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0, _ => 0
  | 1, 0 => !![0, (N * N'' - N' ^ 2) / N ^ 2, 0, 0;
               (N * N'' - N' ^ 2) / N ^ 2, 0, 0, 0;
               0, 0, 0, 0;
               0, 0, 0, 0]
  | 1, 1 => !![(N * N'' + N' ^ 2) / B ^ 2 - 2 * N * N' * B' / B ^ 3, 0, 0, 0;
               0, (B * B'' - B' ^ 2) / B ^ 2, 0, 0;
               0, 0, -1 - 2 * r * B' / B - r ^ 2 * (B * B'' - B' ^ 2) / B ^ 2, 0;
               0, 0, 0, (-1 - 2 * r * B' / B - r ^ 2 * (B * B'' - B' ^ 2) / B ^ 2) * Real.sin th ^ 2]
  | 1, 2 => !![0, 0, 0, 0;
               0, 0, -1 / r ^ 2 + (B * B'' - B' ^ 2) / B ^ 2, 0;
               0, -1 / r ^ 2 + (B * B'' - B' ^ 2) / B ^ 2, 0, 0;
               0, 0, 0, 0]
  | 1, 3 => !![0, 0, 0, 0;
               0, 0, 0, -1 / r ^ 2 + (B * B'' - B' ^ 2) / B ^ 2;
               0, 0, 0, 0;
               0, -1 / r ^ 2 + (B * B'' - B' ^ 2) / B ^ 2, 0, 0]
  | 2, 0 => 0
  | 2, 1 => !![0, 0, 0, 0;
               0, 0, 0, 0;
               0, 0, 0, 0;
               0, 0, 0, -r * (B + r * B') * (2 * Real.sin th * Real.cos th) / B]
  | 2, 2 => !![0, 0, 0, 0;
               0, 0, 0, 0;
               0, 0, 0, 0;
               0, 0, 0, -(Real.cos th ^ 2 - Real.sin th ^ 2)]
  | 2, 3 => !![0, 0, 0, 0;
               0, 0, 0, 0;
               0, 0, 0, -(1 / Real.sin th ^ 2);
               0, 0, -(1 / Real.sin th ^ 2), 0]
  | 3, _ => 0

/-- Full 4D Ricci tensor `R_{mu nu}` contracted from `Gamma` and `d_a Gamma`. -/
noncomputable def ricciTensor4 (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (mu nu : Fin 4) : ℝ :=
  ∑ lam : Fin 4,
    (dgamma lam lam mu nu - dgamma nu lam mu lam +
      ∑ sig : Fin 4, (gamma lam lam sig * gamma sig mu nu - gamma lam nu sig * gamma sig mu lam))

/-- Full 4D Ricci scalar `R = sum_{mu, nu} g^{mu nu} R_{mu nu}`. -/
noncomputable def ricciScalar4 (gInv R : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ mu : Fin 4, ∑ nu : Fin 4, gInv mu nu * R mu nu

/-- Full 4D Einstein tensor `G_{mu nu} = R_{mu nu} - (1/2) g_{mu nu} R`. -/
noncomputable def einsteinTensor4 (g R : Matrix (Fin 4) (Fin 4) ℝ) (Rscal : ℝ) (mu nu : Fin 4) : ℝ :=
  R mu nu - (1 / 2 : ℝ) * g mu nu * Rscal

/-- Closed-form spherical Ricci component `R_{tt}`. -/
noncomputable def ricciTT_iso (N N' N'' B B' r : ℝ) : ℝ :=
  (N / B ^ 3) * (B * N'' + B' * N' + (2 / r) * B * N')

/-- Closed-form spherical Ricci component `R_{rr}`. -/
noncomputable def ricciRR_iso (N N' N'' B B' B'' r : ℝ) : ℝ :=
  -N'' / N + N' * B' / (N * B) - 2 * B'' / B + 2 * B' ^ 2 / B ^ 2 - 2 * B' / (r * B)

/-- Closed-form spherical Ricci component `R_{theta theta}`. -/
noncomputable def ricciThTh_iso (N N' B B' B'' r : ℝ) : ℝ :=
  r ^ 2 * (-B'' / B - 3 * B' / (r * B) - N' / (r * N) - N' * B' / (N * B))

/-- Closed-form spherical Ricci scalar `R`. -/
noncomputable def ricciScalar_iso (N N' N'' B B' B'' r : ℝ) : ℝ :=
  -ricciTT_iso N N' N'' B B' r / N ^ 2 +
  ricciRR_iso N N' N'' B B' B'' r / B ^ 2 +
  2 * ricciThTh_iso N N' B B' B'' r / (B ^ 2 * r ^ 2)

/-- Spherical Einstein component `G_{tt} = R_{tt} - (1/2) (-N^2) R`. -/
noncomputable def einsteinTT_iso (N N' N'' B B' B'' r : ℝ) : ℝ :=
  ricciTT_iso N N' N'' B B' r - (1 / 2 : ℝ) * (-(N ^ 2)) * ricciScalar_iso N N' N'' B B' B'' r

/-- Spherical Einstein component `G_{rr} = R_{rr} - (1/2) B^2 R`. -/
noncomputable def einsteinRR_iso (N N' N'' B B' B'' r : ℝ) : ℝ :=
  ricciRR_iso N N' N'' B B' B'' r - (1 / 2 : ℝ) * (B ^ 2) * ricciScalar_iso N N' N'' B B' B'' r

/-- Spherical Einstein component `G_{theta theta} = R_{theta theta} - (1/2) B^2 r^2 R`. -/
noncomputable def einsteinThTh_iso (N N' N'' B B' B'' r : ℝ) : ℝ :=
  ricciThTh_iso N N' B B' B'' r - (1 / 2 : ℝ) * (B ^ 2 * r ^ 2) * ricciScalar_iso N N' N'' B B' B'' r

/-- Weak-field linearized Hamiltonian constraint operator `-4 N^2 (U'' + (2/r) U') / 2`. -/
noncomputable def einsteinTT_lin (N U' U'' r : ℝ) : ℝ :=
  -4 * N ^ 2 * (lap3Radial r U' U'' / 2)

/-- First radial derivative of `confFactorIso G M`. -/
noncomputable def confFactorIso' (G M r : ℝ) : ℝ := -(G * M) / (2 * r ^ 2)

/-- Second radial derivative of `confFactorIso G M`. -/
noncomputable def confFactorIso'' (G M r : ℝ) : ℝ := G * M / r ^ 3

/-- Harmonic lapse numerator `chiIso G M r = 1 - G * M / (2 * r)`. -/
noncomputable def chiIso (G M r : ℝ) : ℝ := 1 - G * M / (2 * r)

/-- First radial derivative of `chiIso G M`. -/
noncomputable def chiIso' (G M r : ℝ) : ℝ := G * M / (2 * r ^ 2)

/-- Second radial derivative of `chiIso G M`. -/
noncomputable def chiIso'' (G M r : ℝ) : ℝ := -(G * M) / r ^ 3

/-- First radial derivative of `lapseIso G M`. -/
noncomputable def lapseIso' (G M r : ℝ) : ℝ := 4 * G * M / (2 * r + G * M) ^ 2

/-- Second radial derivative of `lapseIso G M`. -/
noncomputable def lapseIso'' (G M r : ℝ) : ℝ := -16 * G * M / (2 * r + G * M) ^ 3

/-- First radial derivative of `rulerIso G M`. -/
noncomputable def rulerIso' (G M r : ℝ) : ℝ := -(G * M * (2 * r + G * M)) / (2 * r ^ 3)

/-- Second radial derivative of `rulerIso G M`. -/
noncomputable def rulerIso'' (G M r : ℝ) : ℝ := G * M * (4 * r + 3 * G * M) / (2 * r ^ 4)

/-- Candidate 1 & 2 lapse `N(r) = 1 - G * M / r`. -/
noncomputable def N_cand1 (G M r : ℝ) : ℝ := 1 - G * M / r

/-- First radial derivative of `N_cand1 G M`. -/
noncomputable def N_cand1' (G M r : ℝ) : ℝ := G * M / r ^ 2

/-- Second radial derivative of `N_cand1 G M`. -/
noncomputable def N_cand1'' (G M r : ℝ) : ℝ := -(2 * G * M) / r ^ 3

/-- Candidate 2 conformal spatial factor `B_2(r) = 1 + G * M / r`. -/
noncomputable def B_cand2 (G M r : ℝ) : ℝ := 1 + G * M / r

/-- First radial derivative of `B_cand2 G M`. -/
noncomputable def B_cand2' (G M r : ℝ) : ℝ := -(G * M) / r ^ 2

/-- Second radial derivative of `B_cand2 G M`. -/
noncomputable def B_cand2'' (G M r : ℝ) : ℝ := 2 * G * M / r ^ 3

private lemma gIso4_mul_inv {N B r th : ℝ} (hN : N ≠ 0) (hB : B ≠ 0) (hr : r ≠ 0)
    (hs : Real.sin th ≠ 0) :
    gIso4 N B r th * gIso4Inv N B r th = 1 := by
  ext i j
  simp only [gIso4, gIso4Inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [gIso4Diag, gIso4InvDiag]
  · field_simp [hN]
  · field_simp [hB]
  · field_simp [hB, hr]
  · field_simp [hB, hr, hs]

private lemma gIso4_hasDerivAt_r {N B N' B' : ℝ → ℝ} {r th : ℝ}
    (hN : HasDerivAt N (N' r) r) (hB : HasDerivAt B (B' r) r) (mu nu : Fin 4) :
    HasDerivAt (fun r' => gIso4 (N r') (B r') r' th mu nu)
      (dgIso4 (N r) (N' r) (B r) (B' r) r th 1 mu nu) r := by
  have hid : HasDerivAt (fun r' : ℝ => r') 1 r := hasDerivAt_id r
  fin_cases mu <;> fin_cases nu <;>
    simp [gIso4, dgIso4, gIso4Diag] <;>
    try exact hasDerivAt_const r _
  · exact ((hN.fun_pow 2).neg).congr_deriv (by simp)
  · exact (hB.fun_pow 2).congr_deriv (by simp)
  · exact ((hB.fun_pow 2).fun_mul (hid.fun_pow 2)).congr_deriv (by simp; ring)
  · exact (((hB.fun_pow 2).fun_mul (hid.fun_pow 2)).mul_const (Real.sin th ^ 2)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)

private lemma gIso4_hasDerivAt_th {N B N' B' : ℝ → ℝ} {r th : ℝ} (mu nu : Fin 4) :
    HasDerivAt (fun th' => gIso4 (N r) (B r) r th' mu nu)
      (dgIso4 (N r) (N' r) (B r) (B' r) r th 2 mu nu) th := by
  have hid : HasDerivAt (fun th' : ℝ => th') 1 th := hasDerivAt_id th
  fin_cases mu <;> fin_cases nu <;>
    simp [gIso4, dgIso4, gIso4Diag] <;>
    try exact hasDerivAt_const th _
  · exact ((hid.sin.fun_pow 2).const_mul (B r ^ 2 * r ^ 2)).congr_deriv (by simp; ring)

private lemma koszulIso4_eq_gammaIso4 {N N' B B' r th : ℝ}
    (hN : N ≠ 0) (hB : B ≠ 0) (hr : r ≠ 0) (hs : Real.sin th ≠ 0) (lam mu nu : Fin 4) :
    koszulIso4 (gIso4Inv N B r th) (dgIso4 N N' B B' r th) lam mu nu =
      gammaIso4 N N' B B' r th lam mu nu := by
  fin_cases lam
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszulIso4, Fin.sum_univ_four, gIso4Inv, gIso4InvDiag, dgIso4, gammaIso4] <;>
      (try field_simp [hN]) <;> ring
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszulIso4, Fin.sum_univ_four, gIso4Inv, gIso4InvDiag, dgIso4, gammaIso4] <;>
      (try field_simp [hB, hr, hs]) <;> ring
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszulIso4, Fin.sum_univ_four, gIso4Inv, gIso4InvDiag, dgIso4, gammaIso4] <;>
      (try field_simp [hB, hr, hs]) <;> ring
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszulIso4, Fin.sum_univ_four, gIso4Inv, gIso4InvDiag, dgIso4, gammaIso4] <;>
      (try field_simp [hB, hr, hs]) <;> ring

private lemma gammaIso4_hasDerivAt_r {N N' N'' B B' B'' : ℝ → ℝ} {r th : ℝ}
    (hN : HasDerivAt N (N' r) r) (hN' : HasDerivAt N' (N'' r) r)
    (hB : HasDerivAt B (B' r) r) (hB' : HasDerivAt B' (B'' r) r)
    (hN0 : N r ≠ 0) (hB0 : B r ≠ 0) (hr : r ≠ 0) (lam mu nu : Fin 4) :
    HasDerivAt (fun r' => gammaIso4 (N r') (N' r') (B r') (B' r') r' th lam mu nu)
      (dgammaIso4 (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r th 1 lam mu nu) r := by
  have hid : HasDerivAt (fun r' : ℝ => r') 1 r := hasDerivAt_id r
  have hneg_id : HasDerivAt (fun r' : ℝ => -r') (-1) r := hid.fun_neg
  have hNN : HasDerivAt (fun r' => N' r' / N r') ((N r * N'' r - N' r ^ 2) / N r ^ 2) r := by
    refine (hN'.fun_div hN hN0).congr_deriv ?_; ring
  have hNNB : HasDerivAt (fun r' => N r' * N' r' / B r' ^ 2)
      ((N r * N'' r + N' r ^ 2) / B r ^ 2 - 2 * N r * N' r * B' r / B r ^ 3) r := by
    refine ((hN.fun_mul hN').fun_div (hB.fun_pow 2) (pow_ne_zero 2 hB0)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hB0]; ring
  have hBB : HasDerivAt (fun r' => B' r' / B r') ((B r * B'' r - B' r ^ 2) / B r ^ 2) r := by
    refine (hB'.fun_div hB hB0).congr_deriv ?_; ring
  have hBr22 : HasDerivAt (fun r' => -r' * (B r' + r' * B' r') / B r')
      (-1 - 2 * r * B' r / B r - r ^ 2 * (B r * B'' r - B' r ^ 2) / B r ^ 2) r := by
    have hnum := hneg_id.fun_mul (hB.fun_add (hid.fun_mul hB'))
    refine (hnum.fun_div hB hB0).congr_deriv ?_
    field_simp [hB0]; ring
  have hBr33 : HasDerivAt (fun r' => -r' * (B r' + r' * B' r') * Real.sin th ^ 2 / B r')
      ((-1 - 2 * r * B' r / B r - r ^ 2 * (B r * B'' r - B' r ^ 2) / B r ^ 2) * Real.sin th ^ 2) r := by
    have hmul := (hneg_id.fun_mul (hB.fun_add (hid.fun_mul hB'))).mul_const (Real.sin th ^ 2)
    refine (hmul.fun_div hB hB0).congr_deriv ?_
    field_simp [hB0]; ring
  have hrB : HasDerivAt (fun r' => 1 / r' + B' r' / B r')
      (-1 / r ^ 2 + (B r * B'' r - B' r ^ 2) / B r ^ 2) r := by
    have hinv := (hasDerivAt_const r (1 : ℝ)).fun_div hid hr
    refine (hinv.fun_add hBB).congr_deriv ?_
    field_simp [hr, hB0]; ring
  fin_cases lam
  · fin_cases mu <;> fin_cases nu <;> simp [gammaIso4, dgammaIso4] <;>
      try exact hasDerivAt_const r _
    · exact (hNN.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
    · exact (hNN.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
  · fin_cases mu <;> fin_cases nu <;> simp [gammaIso4, dgammaIso4] <;>
      try exact hasDerivAt_const r _
    · exact (hNNB.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
    · exact (hBB.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
    · exact (hBr22.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
    · exact (hBr33.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
  · fin_cases mu <;> fin_cases nu <;> simp [gammaIso4, dgammaIso4] <;>
      try exact hasDerivAt_const r _
    · exact (hrB.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
    · exact (hrB.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
  · fin_cases mu <;> fin_cases nu <;> simp [gammaIso4, dgammaIso4] <;>
      try exact hasDerivAt_const r _
    · exact (hrB.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
    · exact (hrB.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)

private lemma gammaIso4_hasDerivAt_th {N N' B B' N'' B'' : ℝ → ℝ} {r th : ℝ}
    (hB0 : B r ≠ 0) (hs0 : Real.sin th ≠ 0) (lam mu nu : Fin 4) :
    HasDerivAt (fun th' => gammaIso4 (N r) (N' r) (B r) (B' r) r th' lam mu nu)
      (dgammaIso4 (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r th 2 lam mu nu) th := by
  have hid : HasDerivAt (fun th' : ℝ => th') 1 th := hasDerivAt_id th
  have h133 : HasDerivAt (fun th' => -r * (B r + r * B' r) * Real.sin th' ^ 2 / B r)
      (-r * (B r + r * B' r) * (2 * Real.sin th * Real.cos th) / B r) th := by
    have h := ((hid.sin.fun_pow 2).const_mul (-r * (B r + r * B' r))).div_const (B r)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hB0]
  have h233 : HasDerivAt (fun th' => -(Real.sin th' * Real.cos th'))
      (-(Real.cos th ^ 2 - Real.sin th ^ 2)) th := by
    have h := (hid.sin.fun_mul hid.cos).neg
    refine h.congr_deriv ?_; ring
  have h323 : HasDerivAt (fun th' => Real.cos th' / Real.sin th') (-(1 / Real.sin th ^ 2)) th := by
    have h := hid.cos.fun_div hid.sin hs0
    refine h.congr_deriv ?_
    field_simp [hs0]
    rw [← Real.sin_sq_add_cos_sq th]
    ring
  fin_cases lam
  · fin_cases mu <;> fin_cases nu <;> simp [gammaIso4, dgammaIso4] <;> exact hasDerivAt_const th _
  · fin_cases mu <;> fin_cases nu <;> simp [gammaIso4, dgammaIso4] <;>
      try exact hasDerivAt_const th _
    · exact (h133.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
  · fin_cases mu <;> fin_cases nu <;> simp [gammaIso4, dgammaIso4] <;>
      try exact hasDerivAt_const th _
    · exact (h233.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
  · fin_cases mu <;> fin_cases nu <;> simp [gammaIso4, dgammaIso4] <;>
      try exact hasDerivAt_const th _
    · exact (h323.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
    · exact (h323.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)

private lemma ricciIso4_offdiag (N N' N'' B B' B'' r th : ℝ)
    (mu nu : Fin 4) (hne : mu ≠ nu) :
    ricciTensor4 (gammaIso4 N N' B B' r th) (dgammaIso4 N N' N'' B B' B'' r th) mu nu = 0 := by
  fin_cases mu <;> fin_cases nu <;>
    first | exact absurd rfl hne |
      (simp only [ricciTensor4, Fin.sum_univ_four, gammaIso4, dgammaIso4]; simp; try ring)

private lemma ricciIso4_00 {N N' N'' B B' B'' r th : ℝ} (hN : N ≠ 0) (hB : B ≠ 0) (hr : r ≠ 0) :
    ricciTensor4 (gammaIso4 N N' B B' r th) (dgammaIso4 N N' N'' B B' B'' r th) 0 0 =
      ricciTT_iso N N' N'' B B' r := by
  simp only [ricciTensor4, Fin.sum_univ_four, gammaIso4, dgammaIso4]
  simp
  unfold ricciTT_iso
  field_simp [hN, hB, hr]
  ring

private lemma ricciIso4_11 {N N' N'' B B' B'' r th : ℝ} (hN : N ≠ 0) (hB : B ≠ 0) (hr : r ≠ 0) :
    ricciTensor4 (gammaIso4 N N' B B' r th) (dgammaIso4 N N' N'' B B' B'' r th) 1 1 =
      ricciRR_iso N N' N'' B B' B'' r := by
  simp only [ricciTensor4, Fin.sum_univ_four, gammaIso4, dgammaIso4]
  simp
  unfold ricciRR_iso
  field_simp [hN, hB, hr]
  ring

private lemma ricciIso4_22 {N N' N'' B B' B'' r th : ℝ}
    (hN : N ≠ 0) (hB : B ≠ 0) (hr : r ≠ 0) (hs : Real.sin th ≠ 0) :
    ricciTensor4 (gammaIso4 N N' B B' r th) (dgammaIso4 N N' N'' B B' B'' r th) 2 2 =
      ricciThTh_iso N N' B B' B'' r := by
  simp only [ricciTensor4, Fin.sum_univ_four, gammaIso4, dgammaIso4]
  simp
  unfold ricciThTh_iso
  have hcos2 : Real.cos th ^ 2 = 1 - Real.sin th ^ 2 := by linarith [Real.sin_sq_add_cos_sq th]
  have hcos_mul : Real.cos th * Real.cos th = 1 - Real.sin th ^ 2 := by linarith [Real.sin_sq_add_cos_sq th]
  field_simp [hN, hB, hr, hs]
  simp only [hcos2, hcos_mul]
  ring

private lemma ricciIso4_33 {N N' N'' B B' B'' r th : ℝ}
    (hN : N ≠ 0) (hB : B ≠ 0) (hr : r ≠ 0) (hs : Real.sin th ≠ 0) :
    ricciTensor4 (gammaIso4 N N' B B' r th) (dgammaIso4 N N' N'' B B' B'' r th) 3 3 =
      Real.sin th ^ 2 * ricciThTh_iso N N' B B' B'' r := by
  simp only [ricciTensor4, Fin.sum_univ_four, gammaIso4, dgammaIso4]
  simp
  unfold ricciThTh_iso
  field_simp [hN, hB, hr, hs]
  ring

private lemma einstein_simplified_forms {N N' N'' B B' B'' r : ℝ}
    (hN : N ≠ 0) (hB : B ≠ 0) (hr : r ≠ 0) :
    einsteinTT_iso N N' N'' B B' B'' r =
      -(N ^ 2 / B ^ 4) * (2 * B * B'' - B' ^ 2 + (4 / r) * B * B') ∧
    einsteinRR_iso N N' N'' B B' B'' r =
      B' ^ 2 / B ^ 2 + 2 * B' / (r * B) + 2 * N' * B' / (N * B) + 2 * N' / (r * N) ∧
    einsteinThTh_iso N N' N'' B B' B'' r =
      r ^ 2 * (N'' / N + B'' / B - B' ^ 2 / B ^ 2 + B' / (r * B) + N' / (r * N)) := by
  unfold einsteinTT_iso einsteinRR_iso einsteinThTh_iso ricciScalar_iso
    ricciTT_iso ricciRR_iso ricciThTh_iso
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hN, hB, hr]; ring
  · field_simp [hN, hB, hr]; ring
  · field_simp [hN, hB, hr]; ring

private lemma psi_chi_einstein_factorization
    (psi psi' psi'' chi chi' chi'' r : ℝ)
    (hpsi : psi ≠ 0) (hchi : chi ≠ 0) (hr : r ≠ 0) :
    let B := psi ^ 2
    let B' := 2 * psi * psi'
    let B'' := 2 * psi' ^ 2 + 2 * psi * psi''
    let N := chi / psi
    let N' := (chi' * psi - chi * psi') / psi ^ 2
    let N'' := (chi'' * psi ^ 2 - 2 * chi' * psi * psi' + 2 * chi * psi' ^ 2 - chi * psi * psi'') / psi ^ 3
    einsteinTT_iso N N' N'' B B' B'' r =
      -4 * N ^ 2 / psi ^ 5 * lap3Radial r psi' psi'' ∧
    ricciTT_iso N N' N'' B B' r =
      (N / psi ^ 5) * (lap3Radial r chi' chi'' - N * lap3Radial r psi' psi'') := by
  intro B B' B'' N N' N''
  have hN0 : N ≠ 0 := div_ne_zero hchi hpsi
  have hB0 : B ≠ 0 := pow_ne_zero 2 hpsi
  have hsimp := (einstein_simplified_forms (N := N) (N' := N') (N'' := N'')
    (B := B) (B' := B') (B'' := B'') (r := r) hN0 hB0 hr).1
  refine ⟨?_, ?_⟩
  · rw [hsimp]
    dsimp only [B, B', B'', N]
    unfold lap3Radial
    field_simp [hpsi, hchi, hr]
    ring
  · unfold ricciTT_iso lap3Radial
    dsimp only [B, B', N, N', N'']
    field_simp [hpsi, hchi, hr]
    ring

private lemma schw_iso_derivs {G M r : ℝ} (hG : 0 < G) (hM : 0 < M) (hr : horizonIso G M < r) :
    let psi := confFactorIso G M
    let psi' := confFactorIso' G M
    let chi := chiIso G M
    let chi' := chiIso' G M
    let N := lapseIso G M
    let N' := lapseIso' G M
    let B := rulerIso G M
    let B' := rulerIso' G M
    0 < r ∧ 0 < psi r ∧ 0 < chi r ∧ 0 < N r ∧ 0 < B r ∧
    HasDerivAt psi (psi' r) r ∧ HasDerivAt psi' (confFactorIso'' G M r) r ∧
    HasDerivAt chi (chi' r) r ∧ HasDerivAt chi' (chiIso'' G M r) r ∧
    HasDerivAt N (N' r) r ∧ HasDerivAt N' (lapseIso'' G M r) r ∧
    HasDerivAt B (B' r) r ∧ HasDerivAt B' (rulerIso'' G M r) r ∧
    B r = psi r ^ 2 ∧ B' r = 2 * psi r * psi' r ∧
    rulerIso'' G M r = 2 * psi' r ^ 2 + 2 * psi r * confFactorIso'' G M r ∧
    N r = chi r / psi r ∧
    N' r = (chi' r * psi r - chi r * psi' r) / psi r ^ 2 ∧
    lapseIso'' G M r =
      (chiIso'' G M r * psi r ^ 2 - 2 * chi' r * psi r * psi' r +
        2 * chi r * psi' r ^ 2 - chi r * psi r * confFactorIso'' G M r) / psi r ^ 3 := by
  intro psi psi' chi chi' N N' B B'
  have hgm : 0 < G * M := mul_pos hG hM
  have hr_pos : 0 < r := by
    have : horizonIso G M = G * M / 2 := rfl
    linarith
  have h2r_gm : 2 * r + G * M ≠ 0 := by linarith
  have hpsi_pos : 0 < psi r := by unfold psi confFactorIso; positivity
  have hchi_pos : 0 < chi r := by
    unfold chi chiIso
    have hr' : G * M < 2 * r := by unfold horizonIso at hr; linarith
    have hlt1 : G * M / (2 * r) < 1 := (div_lt_one (by linarith)).mpr hr'
    linarith
  have hN_pos : 0 < N r := lapseIso_pos hG hM (by simpa [horizonIso] using hr)
  have hB_pos : 0 < B r := rulerIso_pos hG hM hr_pos
  have hid : HasDerivAt (fun u : ℝ => u) 1 r := hasDerivAt_id r
  have h2u : HasDerivAt (fun u : ℝ => 2 * u) 2 r := by simpa using hid.const_mul 2
  have hinv2u : HasDerivAt (fun u : ℝ => G * M / (2 * u)) (-(G * M) / (2 * r ^ 2)) r := by
    have hq := (hasDerivAt_const r (G * M)).fun_div h2u (mul_ne_zero two_ne_zero hr_pos.ne')
    refine hq.congr_deriv ?_; ring
  have hd_psi : HasDerivAt psi (psi' r) r := by
    have h := (hasDerivAt_const r (1 : ℝ)).fun_add hinv2u
    have hfun : (fun u : ℝ => 1 + G * M / (2 * u)) = psi := rfl
    rw [hfun] at h
    refine h.congr_deriv ?_; unfold psi' confFactorIso'; ring
  have hd_psi' : HasDerivAt psi' (confFactorIso'' G M r) r := by
    have hq := (hasDerivAt_const r (-(G * M))).fun_div
      ((hid.fun_pow 2).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr_pos.ne'))
    have hfun : (fun u : ℝ => -(G * M) / (2 * u ^ 2)) = psi' := rfl
    rw [hfun] at hq
    refine hq.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, confFactorIso'']
    field_simp [hr_pos.ne']; ring
  have hd_chi : HasDerivAt chi (chi' r) r := by
    have hs := (hasDerivAt_const r (1 : ℝ)).fun_sub hinv2u
    have hfun : (fun u : ℝ => 1 - G * M / (2 * u)) = chi := rfl
    rw [hfun] at hs
    refine hs.congr_deriv ?_; unfold chi' chiIso'; ring
  have hd_chi' : HasDerivAt chi' (chiIso'' G M r) r := by
    have hq := (hasDerivAt_const r (G * M)).fun_div
      ((hid.fun_pow 2).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr_pos.ne'))
    have hfun : (fun u : ℝ => G * M / (2 * u ^ 2)) = chi' := rfl
    rw [hfun] at hq
    refine hq.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, chiIso'']
    field_simp [hr_pos.ne']; ring
  have hd_N : HasDerivAt N (N' r) r := lapseIso_hasDerivAt hr_pos.ne' h2r_gm
  have hd_N' : HasDerivAt N' (lapseIso'' G M r) r := by
    have hlin : HasDerivAt (fun u : ℝ => 2 * u + G * M) 2 r := by
      simpa using h2u.add_const (G * M)
    have hq := (hasDerivAt_const r (4 * G * M)).fun_div (hlin.fun_pow 2) (pow_ne_zero 2 h2r_gm)
    have hfun : (fun u : ℝ => 4 * G * M / (2 * u + G * M) ^ 2) = N' := rfl
    rw [hfun] at hq
    refine hq.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, lapseIso'']
    field_simp [h2r_gm]; ring
  have hd_B : HasDerivAt B (B' r) r := by
    have hp := hd_psi.fun_pow 2
    have hfun : (fun u : ℝ => psi u ^ 2) = B := rfl
    rw [hfun] at hp
    refine hp.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    dsimp only [B', rulerIso', psi, confFactorIso, psi', confFactorIso']
    field_simp [hr_pos.ne']
    try ring
  have hd_B' : HasDerivAt B' (rulerIso'' G M r) r := by
    have hnum := (h2u.add_const (G * M)).const_mul (-(G * M))
    have hden := (hid.fun_pow 3).const_mul 2
    have hq := hnum.fun_div hden (mul_ne_zero two_ne_zero (pow_ne_zero 3 hr_pos.ne'))
    exact (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
      dsimp [B', rulerIso']; ring)).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, rulerIso'']
        field_simp [hr_pos.ne']; try ring)
  refine ⟨hr_pos, hpsi_pos, hchi_pos, hN_pos, hB_pos, hd_psi, hd_psi', hd_chi, hd_chi',
    hd_N, hd_N', hd_B, hd_B', rfl, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [B', rulerIso', psi, confFactorIso, psi', confFactorIso']; field_simp [hr_pos.ne']; try ring
  · dsimp only [rulerIso'', psi, confFactorIso, psi', confFactorIso', confFactorIso'']; field_simp [hr_pos.ne']; try ring
  · rfl
  · dsimp only [N', lapseIso', chi, chiIso, chi', chiIso', psi, confFactorIso, psi', confFactorIso']
    field_simp [hr_pos.ne', h2r_gm]; try ring
  · dsimp only [lapseIso'', chi, chiIso, chi', chiIso', chiIso'', psi, confFactorIso, psi', confFactorIso', confFactorIso'']
    field_simp [hr_pos.ne', h2r_gm]; try ring

private lemma cand12_derivs {G M r : ℝ} (hG : 0 < G) (hM : 0 < M) (hr : G * M < r) :
    0 < r ∧ 0 < N_cand1 G M r ∧ 0 < B_cand2 G M r ∧
    HasDerivAt (N_cand1 G M) (N_cand1' G M r) r ∧
    HasDerivAt (N_cand1' G M) (N_cand1'' G M r) r ∧
    HasDerivAt (B_cand2 G M) (B_cand2' G M r) r ∧
    HasDerivAt (B_cand2' G M) (B_cand2'' G M r) r := by
  have hgm : 0 < G * M := mul_pos hG hM
  have hr_pos : 0 < r := by linarith
  have hN_pos : 0 < N_cand1 G M r := by
    unfold N_cand1
    have : G * M / r < 1 := (div_lt_one hr_pos).mpr hr
    linarith
  have hB_pos : 0 < B_cand2 G M r := by unfold B_cand2; positivity
  have hid : HasDerivAt (fun u : ℝ => u) 1 r := hasDerivAt_id r
  have hinv : HasDerivAt (fun u : ℝ => G * M / u) (-(G * M) / r ^ 2) r := by
    have hq := (hasDerivAt_const r (G * M)).fun_div hid hr_pos.ne'
    refine hq.congr_deriv ?_; ring
  have hN : HasDerivAt (N_cand1 G M) (N_cand1' G M r) r := by
    have h := (hasDerivAt_const r (1 : ℝ)).fun_sub hinv
    have hfun : (fun u => 1 - G * M / u) = N_cand1 G M := rfl
    rw [hfun] at h
    refine h.congr_deriv ?_; unfold N_cand1'; ring
  have hN' : HasDerivAt (N_cand1' G M) (N_cand1'' G M r) r := by
    have hq := (hasDerivAt_const r (G * M)).fun_div (hid.fun_pow 2) (pow_ne_zero 2 hr_pos.ne')
    have hfun : (fun u => G * M / u ^ 2) = N_cand1' G M := rfl
    rw [hfun] at hq
    refine hq.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, N_cand1'']; field_simp [hr_pos.ne']; ring
  have hB : HasDerivAt (B_cand2 G M) (B_cand2' G M r) r := by
    have h := (hasDerivAt_const r (1 : ℝ)).fun_add hinv
    have hfun : (fun u => 1 + G * M / u) = B_cand2 G M := rfl
    rw [hfun] at h
    refine h.congr_deriv ?_; unfold B_cand2'; ring
  have hB' : HasDerivAt (B_cand2' G M) (B_cand2'' G M r) r := by
    have hq := (hasDerivAt_const r (-(G * M))).fun_div (hid.fun_pow 2) (pow_ne_zero 2 hr_pos.ne')
    have hfun : (fun u => -(G * M) / u ^ 2) = B_cand2' G M := rfl
    rw [hfun] at hq
    refine hq.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, B_cand2'']; field_simp [hr_pos.ne']; ring
  exact ⟨hr_pos, hN_pos, hB_pos, hN, hN', hB, hB'⟩

private lemma birkhoff_harmonic_uniqueness (G M a b c d : ℝ)
    (hG : 0 < G) (hM : 0 < M)
    (psi chi : ℝ → ℝ)
    (hpsi_def : ∀ r : ℝ, 0 < r → psi r = a + b / r)
    (hchi_def : ∀ r : ℝ, 0 < r → chi r = c + d / r)
    (hpsi_lim : Tendsto psi atTop (𝓝 1))
    (hchi_lim : Tendsto chi atTop (𝓝 1))
    (hbudget : ∀ r : ℝ, 0 < r → psi r + chi r = 2)
    (hnewt : Tendsto (fun r : ℝ => r * (chi r / psi r - 1)) atTop (𝓝 (-(G * M)))) :
    a = 1 ∧ c = 1 ∧ b = G * M / 2 ∧ d = -(G * M / 2) ∧
      ∀ r : ℝ, 0 < r →
        psi r = confFactorIso G M r ∧
        psi r ^ 2 = rulerIso G M r ∧
        chi r / psi r = lapseIso G M r := by
  have hlim_ab : Tendsto (fun r : ℝ => a + b / r) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (tendsto_const_nhds.div_atTop tendsto_id)
  have hlim_cd : Tendsto (fun r : ℝ => c + d / r) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add (tendsto_const_nhds.div_atTop tendsto_id)
  have hpsi_ev : psi =ᶠ[atTop] fun r => a + b / r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact hpsi_def r hr
  have hchi_ev : chi =ᶠ[atTop] fun r => c + d / r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact hchi_def r hr
  have ha : a = 1 := tendsto_nhds_unique (hlim_ab.congr' hpsi_ev.symm) hpsi_lim
  have hc : c = 1 := tendsto_nhds_unique (hlim_cd.congr' hchi_ev.symm) hchi_lim
  have hb1 := hbudget 1 one_pos
  rw [hpsi_def 1 one_pos, hchi_def 1 one_pos, ha, hc, div_one, div_one] at hb1
  have hbd : b + d = 0 := by linarith
  have hnewt_lim : Tendsto (fun r : ℝ => (d - b) / (1 + b / r)) atTop (𝓝 (d - b)) := by
    have hden : Tendsto (fun r : ℝ => 1 + b / r) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)
    have hq : Tendsto (fun r : ℝ => (d - b) / (1 + b / r)) atTop (𝓝 ((d - b) / 1)) :=
      (tendsto_const_nhds (x := d - b)).div hden one_ne_zero
    rwa [div_one] at hq
  have hnewt_ev : (fun r : ℝ => r * (chi r / psi r - 1)) =ᶠ[atTop] fun r => (d - b) / (1 + b / r) := by
    filter_upwards [eventually_gt_atTop (max 0 (-b))] with r hr
    have hr0 : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
    have hrb : -b < r := lt_of_le_of_lt (le_max_right _ _) hr
    have hrb_ne : r + b ≠ 0 := by linarith
    have hden0 : 1 + b / r ≠ 0 := by
      have : 0 < 1 + b / r := by
        rw [show 1 + b / r = (r + b) / r by field_simp [hr0.ne']]
        exact div_pos (by linarith) hr0
      exact this.ne'
    rw [hpsi_def r hr0, hchi_def r hr0, ha, hc]
    field_simp [hr0.ne', hden0, hrb_ne]
    ring
  have hdb : d - b = -(G * M) :=
    tendsto_nhds_unique (hnewt_lim.congr' hnewt_ev.symm) hnewt
  have hb : b = G * M / 2 := by linarith
  have hd : d = -(G * M / 2) := by linarith
  refine ⟨ha, hc, hb, hd, fun r hr => ?_⟩
  rw [hpsi_def r hr, hchi_def r hr, ha, hc, hb, hd]
  unfold confFactorIso rulerIso lapseIso
  refine ⟨by ring, by ring, ?_⟩
  have hconf : 1 + G * M / (2 * r) ≠ 0 := by
    have := mul_pos hG hM; positivity
  field_simp [hr.ne', hconf]
  ring

private lemma iso_metric_koszul_einstein_general
    (N N' N'' B B' B'' : ℝ → ℝ) (r th : ℝ)
    (hN : HasDerivAt N (N' r) r) (hN' : HasDerivAt N' (N'' r) r)
    (hB : HasDerivAt B (B' r) r) (hB' : HasDerivAt B' (B'' r) r)
    (hN0 : N r ≠ 0) (hB0 : B r ≠ 0) (hr0 : r ≠ 0) (hs0 : Real.sin th ≠ 0) :
    gIso4 (N r) (B r) r th * gIso4Inv (N r) (B r) r th = 1 ∧
    (∀ mu nu : Fin 4,
      HasDerivAt (fun r' => gIso4 (N r') (B r') r' th mu nu)
        (dgIso4 (N r) (N' r) (B r) (B' r) r th 1 mu nu) r ∧
      HasDerivAt (fun th' => gIso4 (N r) (B r) r th' mu nu)
        (dgIso4 (N r) (N' r) (B r) (B' r) r th 2 mu nu) th) ∧
    (∀ lam mu nu : Fin 4,
      koszulIso4 (gIso4Inv (N r) (B r) r th) (dgIso4 (N r) (N' r) (B r) (B' r) r th) lam mu nu =
        gammaIso4 (N r) (N' r) (B r) (B' r) r th lam mu nu ∧
      HasDerivAt (fun r' => gammaIso4 (N r') (N' r') (B r') (B' r') r' th lam mu nu)
        (dgammaIso4 (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r th 1 lam mu nu) r ∧
      HasDerivAt (fun th' => gammaIso4 (N r) (N' r) (B r) (B' r) r th' lam mu nu)
        (dgammaIso4 (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r th 2 lam mu nu) th) ∧
    (let gam := gammaIso4 (N r) (N' r) (B r) (B' r) r th
     let dgam := dgammaIso4 (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r th
     let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensor4 gam dgam)
     let Rscal := ricciScalar4 (gIso4Inv (N r) (B r) r th) Rmat
     let Gmat : Matrix (Fin 4) (Fin 4) ℝ :=
       Matrix.of (einsteinTensor4 (gIso4 (N r) (B r) r th) Rmat Rscal)
     Rscal = ricciScalar_iso (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r ∧
     (∀ mu nu : Fin 4, mu ≠ nu → Rmat mu nu = 0 ∧ Gmat mu nu = 0) ∧
     Gmat 0 0 = einsteinTT_iso (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r ∧
     Gmat 1 1 = einsteinRR_iso (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r ∧
     Gmat 2 2 = einsteinThTh_iso (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r ∧
     Gmat 3 3 = Real.sin th ^ 2 * einsteinThTh_iso (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r) := by
  refine ⟨gIso4_mul_inv hN0 hB0 hr0 hs0,
    fun mu nu => ⟨gIso4_hasDerivAt_r hN hB mu nu, gIso4_hasDerivAt_th mu nu⟩,
    fun lam mu nu => ⟨koszulIso4_eq_gammaIso4 hN0 hB0 hr0 hs0 lam mu nu,
      gammaIso4_hasDerivAt_r hN hN' hB hB' hN0 hB0 hr0 lam mu nu,
      gammaIso4_hasDerivAt_th hB0 hs0 lam mu nu⟩, ?_⟩
  intro gam dgam Rmat Rscal Gmat
  have hR00 : Rmat 0 0 = ricciTT_iso (N r) (N' r) (N'' r) (B r) (B' r) r :=
    ricciIso4_00 hN0 hB0 hr0
  have hR11 : Rmat 1 1 = ricciRR_iso (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r :=
    ricciIso4_11 hN0 hB0 hr0
  have hR22 : Rmat 2 2 = ricciThTh_iso (N r) (N' r) (B r) (B' r) (B'' r) r :=
    ricciIso4_22 hN0 hB0 hr0 hs0
  have hR33 : Rmat 3 3 = Real.sin th ^ 2 * ricciThTh_iso (N r) (N' r) (B r) (B' r) (B'' r) r :=
    ricciIso4_33 hN0 hB0 hr0 hs0
  have hRoff : ∀ mu nu : Fin 4, mu ≠ nu → Rmat mu nu = 0 :=
    fun mu nu hne => ricciIso4_offdiag _ _ _ _ _ _ _ _ mu nu hne
  have hRscal : Rscal = ricciScalar_iso (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r := by
    dsimp only [Rscal]
    simp only [ricciScalar4, Fin.sum_univ_four, gIso4Inv, Matrix.diagonal_apply, gIso4InvDiag]
    simp [hR00, hR11, hR22, hR33]
    unfold ricciScalar_iso
    field_simp [hN0, hB0, hr0, hs0]
    ring
  refine ⟨hRscal, fun mu nu hne => ⟨hRoff mu nu hne, ?_⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only [Gmat]
    simp only [Matrix.of_apply, einsteinTensor4, hRoff mu nu hne, zero_sub]
    have hg0 : gIso4 (N r) (B r) r th mu nu = 0 := by
      unfold gIso4; simp [hne]
    rw [hg0]; ring
  · dsimp only [Gmat]
    simp only [Matrix.of_apply, einsteinTensor4, hR00, hRscal]
    unfold gIso4; simp [gIso4Diag, einsteinTT_iso]
  · dsimp only [Gmat]
    simp only [Matrix.of_apply, einsteinTensor4, hR11, hRscal]
    unfold gIso4; simp [gIso4Diag, einsteinRR_iso]
  · dsimp only [Gmat]
    simp only [Matrix.of_apply, einsteinTensor4, hR22, hRscal]
    unfold gIso4; simp [gIso4Diag, einsteinThTh_iso]
  · dsimp only [Gmat]
    simp only [Matrix.of_apply, einsteinTensor4, hR33, hRscal]
    unfold gIso4; simp [gIso4Diag, einsteinThTh_iso]; ring

private lemma einsteinTensor4_zero_of_ricci_zero
    {N N' N'' B B' B'' r th : ℝ}
    (hN : N ≠ 0) (hB : B ≠ 0) (hr : r ≠ 0) (hs0 : Real.sin th ≠ 0)
    (hR00 : ricciTT_iso N N' N'' B B' r = 0)
    (hR11 : ricciRR_iso N N' N'' B B' B'' r = 0)
    (hR22 : ricciThTh_iso N N' B B' B'' r = 0) :
    let gam := gammaIso4 N N' B B' r th
    let dgam := dgammaIso4 N N' N'' B B' B'' r th
    let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensor4 gam dgam)
    let Rscal := ricciScalar4 (gIso4Inv N B r th) Rmat
    ∀ mu nu : Fin 4, einsteinTensor4 (gIso4 N B r th) Rmat Rscal mu nu = 0 := by
  intro gam dgam Rmat Rscal
  have hR0 : ∀ mu nu : Fin 4, Rmat mu nu = 0 := by
    intro mu nu
    dsimp only [Rmat, gam, dgam]
    simp only [Matrix.of_apply]
    fin_cases mu <;> fin_cases nu <;>
      first
      | exact ricciIso4_offdiag N N' N'' B B' B'' r th _ _ (by decide)
      | exact (@ricciIso4_00 N N' N'' B B' B'' r th hN hB hr).trans hR00
      | exact (@ricciIso4_11 N N' N'' B B' B'' r th hN hB hr).trans hR11
      | exact (@ricciIso4_22 N N' N'' B B' B'' r th hN hB hr hs0).trans hR22
      | exact (@ricciIso4_33 N N' N'' B B' B'' r th hN hB hr hs0).trans (by rw [hR22, mul_zero])
  have hRscal0 : Rscal = 0 := by
    dsimp only [Rscal, ricciScalar4]
    simp [hR0]
  intro mu nu
  unfold einsteinTensor4
  rw [hR0 mu nu, hRscal0]
  ring

private lemma schw_iso_vacuum_gmunu_zero (G M r : ℝ) (hG : 0 < G) (hM : 0 < M)
    (hr : horizonIso G M < r) :
    let N := lapseIso G M r
    let N' := lapseIso' G M r
    let N'' := lapseIso'' G M r
    let B := rulerIso G M r
    let B' := rulerIso' G M r
    let B'' := rulerIso'' G M r
    HasDerivAt (confFactorIso G M) (confFactorIso' G M r) r ∧
    HasDerivAt (confFactorIso' G M) (confFactorIso'' G M r) r ∧
    HasDerivAt (chiIso G M) (chiIso' G M r) r ∧
    HasDerivAt (chiIso' G M) (chiIso'' G M r) r ∧
    HasDerivAt (lapseIso G M) N' r ∧ HasDerivAt (lapseIso' G M) N'' r ∧
    HasDerivAt (rulerIso G M) B' r ∧ HasDerivAt (rulerIso' G M) B'' r ∧
    HasDerivAt (arealRadiusIso G M) (1 - (G * M / (2 * r)) ^ 2) r ∧
    lap3Radial r (confFactorIso' G M r) (confFactorIso'' G M r) = 0 ∧
    lap3Radial r (chiIso' G M r) (chiIso'' G M r) = 0 ∧
    ricciTT_iso N N' N'' B B' r = 0 ∧
    ricciRR_iso N N' N'' B B' B'' r = 0 ∧
    ricciThTh_iso N N' B B' B'' r = 0 ∧
    ricciScalar_iso N N' N'' B B' B'' r = 0 ∧
    einsteinTT_iso N N' N'' B B' B'' r = 0 ∧
    einsteinRR_iso N N' N'' B B' B'' r = 0 ∧
    einsteinThTh_iso N N' N'' B B' B'' r = 0 ∧
    (∀ th : ℝ, Real.sin th ≠ 0 →
      let gam := gammaIso4 N N' B B' r th
      let dgam := dgammaIso4 N N' N'' B B' B'' r th
      let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensor4 gam dgam)
      let Rscal := ricciScalar4 (gIso4Inv N B r th) Rmat
      ∀ mu nu : Fin 4, einsteinTensor4 (gIso4 N B r th) Rmat Rscal mu nu = 0) ∧
    N ^ 2 = 1 - 2 * G * M / arealRadiusIso G M r ∧
    (B / (1 - (G * M / (2 * r)) ^ 2)) ^ 2 = (1 - 2 * G * M / arealRadiusIso G M r)⁻¹ ∧
    arealRadiusIso G M (horizonIso G M) = horizonAreal G M ∧
    (4 * G * M / (2 * horizonIso G M + G * M) ^ 2) / rulerIso G M (horizonIso G M) =
      surfaceGravitySchw G M := by
  obtain ⟨hr_pos, hpsi_pos, hchi_pos, hN_pos, hB_pos, hd_psi, hd_psi', hd_chi, hd_chi',
    hd_N, hd_N', hd_B, hd_B', hB_eq, hBp_eq, hBpp_eq, hN_eq, hNp_eq, hNpp_eq⟩ :=
    schw_iso_derivs hG hM hr
  intro N N' N'' B B' B''
  have hgm : 0 < G * M := mul_pos hG hM
  have h2r_gm : 2 * r + G * M ≠ 0 := by linarith
  have h2r_gm' : G * M + r * 2 ≠ 0 := by linarith
  have hsub : 2 * r - G * M ≠ 0 := by unfold horizonIso at hr; linarith
  have hsub' : -(G * M) + r * 2 ≠ 0 := by intro h; apply hsub; linarith only [h]
  have hconf_ne : 1 + G * M / (2 * r) ≠ 0 := hpsi_pos.ne'
  have hchi_ne : 1 - G * M / (2 * r) ≠ 0 := hchi_pos.ne'
  have hlap_psi : lap3Radial r (confFactorIso' G M r) (confFactorIso'' G M r) = 0 := by
    unfold lap3Radial confFactorIso' confFactorIso''
    field_simp [hr_pos.ne']; ring
  have hlap_chi : lap3Radial r (chiIso' G M r) (chiIso'' G M r) = 0 := by
    unfold lap3Radial chiIso' chiIso''
    field_simp [hr_pos.ne']; ring
  have hfac := psi_chi_einstein_factorization
    (confFactorIso G M r) (confFactorIso' G M r) (confFactorIso'' G M r)
    (chiIso G M r) (chiIso' G M r) (chiIso'' G M r) r
    hpsi_pos.ne' hchi_pos.ne' hr_pos.ne'
  dsimp only at hfac
  rw [← hNpp_eq, ← hNp_eq, ← hN_eq, ← hBpp_eq, ← hBp_eq, ← hB_eq] at hfac
  have hG00 : einsteinTT_iso N N' N'' B B' B'' r = 0 := by
    rw [hfac.1, hlap_psi, mul_zero]
  have hR00 : ricciTT_iso N N' N'' B B' r = 0 := by
    rw [hfac.2, hlap_chi, hlap_psi]; ring
  have hsimp := @einstein_simplified_forms (lapseIso G M r) (lapseIso' G M r)
    (lapseIso'' G M r) (rulerIso G M r) (rulerIso' G M r) (rulerIso'' G M r) r
    hN_pos.ne' hB_pos.ne' hr_pos.ne'
  have hG11 : einsteinRR_iso N N' N'' B B' B'' r = 0 := by
    rw [hsimp.2.1]
    dsimp only [N, N', B, B', lapseIso, lapseIso', rulerIso, rulerIso']
    field_simp [hr_pos.ne', h2r_gm, h2r_gm', hsub, hsub', hconf_ne, hchi_ne]
    try ring
  have hN_rat : N = (2 * r - G * M) / (2 * r + G * M) := by
    dsimp only [N, lapseIso]
    field_simp [hr_pos.ne', h2r_gm, hconf_ne]
    try ring
  have hB_rat : B = (2 * r + G * M) ^ 2 / (4 * r ^ 2) := by
    dsimp only [B, rulerIso]
    field_simp [hr_pos.ne']
    try ring
  have hB_rat_ne : (2 * r + G * M) ^ 2 / (4 * r ^ 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 h2r_gm) (by positivity)
  have hN_term : N'' / N + N' / (r * N) = -4 * G * M / (r * (2 * r + G * M) ^ 2) := by
    have hcomb : N'' / N + N' / (r * N) = (N'' + N' / r) / N := by
      rw [← div_div, ← add_div]
    have hN_ne : N ≠ 0 := hN_pos.ne'
    rw [hcomb, div_eq_iff hN_ne, hN_rat]
    dsimp only [N', N'', lapseIso', lapseIso'']
    field_simp [hr_pos.ne', h2r_gm]
    try ring
  have hG22 : einsteinThTh_iso N N' N'' B B' B'' r = 0 := by
    rw [hsimp.2.2]
    have hre : r ^ 2 * (N'' / N + N' / (r * N) + (B'' / B - B' ^ 2 / B ^ 2 + B' / (r * B))) =
        r ^ 2 * (N'' / N + B'' / B - B' ^ 2 / B ^ 2 + B' / (r * B) + N' / (r * N)) := by ring
    rw [← hre, hN_term, hB_rat]
    dsimp only [B', B'', rulerIso', rulerIso'']
    field_simp [hr_pos.ne', h2r_gm, hB_rat_ne]
    try ring
  have hRscal : ricciScalar_iso N N' N'' B B' B'' r = 0 := by
    have he := hG00
    unfold einsteinTT_iso at he
    rw [hR00] at he
    have hN2_pos : 0 < N ^ 2 := sq_pos_of_pos hN_pos
    nlinarith only [he, hN2_pos]
  have hR11 : ricciRR_iso N N' N'' B B' B'' r = 0 := by
    have he := hG11
    unfold einsteinRR_iso at he
    rw [hRscal] at he
    linarith only [he]
  have hR22 : ricciThTh_iso N N' B B' B'' r = 0 := by
    have he := hG22
    unfold einsteinThTh_iso at he
    rw [hRscal] at he
    linarith only [he]
  have hGmat_zero : ∀ th : ℝ, Real.sin th ≠ 0 →
      let gam := gammaIso4 N N' B B' r th
      let dgam := dgammaIso4 N N' N'' B B' B'' r th
      let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensor4 gam dgam)
      let Rscal := ricciScalar4 (gIso4Inv N B r th) Rmat
      ∀ mu nu : Fin 4, einsteinTensor4 (gIso4 N B r th) Rmat Rscal mu nu = 0 :=
    fun th hs0 =>
      @einsteinTensor4_zero_of_ricci_zero N N' N'' B B' B'' r th
        hN_pos.ne' hB_pos.ne' hr_pos.ne' hs0 hR00 hR11 hR22
  have hareal_sq : N ^ 2 = 1 - 2 * G * M / arealRadiusIso G M r :=
    lapseIso_sq_eq_areal hG hM hr_pos
  have hB_areal : (B / (1 - (G * M / (2 * r)) ^ 2)) ^ 2 =
      (1 - 2 * G * M / arealRadiusIso G M r)⁻¹ := by
    rw [← hareal_sq]
    have hinv : B / (1 - (G * M / (2 * r)) ^ 2) = N⁻¹ := by
      have h1 : 1 - (G * M / (2 * r)) ^ 2 = (2 * r - G * M) * (2 * r + G * M) / (4 * r ^ 2) := by
        field_simp [hr_pos.ne']; try ring
      have hden : (2 * r - G * M) * (2 * r + G * M) / (4 * r ^ 2) ≠ 0 :=
        div_ne_zero (mul_ne_zero hsub h2r_gm) (by positivity)
      have hN_rat_ne : (2 * r - G * M) / (2 * r + G * M) ≠ 0 :=
        div_ne_zero hsub h2r_gm
      rw [hB_rat, hN_rat, h1]
      field_simp [hr_pos.ne', h2r_gm, hsub, hden, hN_rat_ne]
      try ring
    rw [hinv, inv_pow]
  exact ⟨hd_psi, hd_psi', hd_chi, hd_chi', hd_N, hd_N', hd_B, hd_B',
    arealRadiusIso_hasDerivAt hr_pos.ne', hlap_psi, hlap_chi,
    hR00, hR11, hR22, hRscal, hG00, hG11, hG22, hGmat_zero,
    hareal_sq, hB_areal, arealRadiusIso_at_horizon G M hG hM,
    lapseIso_deriv_over_ruler_at_horizon hG hM⟩

private lemma cand1_einstein_contrast (G M r : ℝ) (hG : 0 < G) (hM : 0 < M) (hr : G * M < r) :
    let N := N_cand1 G M r
    let N' := N_cand1' G M r
    let N'' := N_cand1'' G M r
    HasDerivAt (N_cand1 G M) N' r ∧ HasDerivAt (N_cand1' G M) N'' r ∧
    einsteinTT_iso N N' N'' 1 0 0 r = 0 ∧
    einsteinRR_iso N N' N'' 1 0 0 r = 2 * G * M / (r ^ 2 * (r - G * M)) ∧
    0 < einsteinRR_iso N N' N'' 1 0 0 r ∧
    einsteinThTh_iso N N' N'' 1 0 0 r = -(G * M) / (r - G * M) ∧
    einsteinThTh_iso N N' N'' 1 0 0 r < 0 := by
  obtain ⟨hr_pos, hN_pos, _, hN, hN', _, _⟩ := cand12_derivs hG hM hr
  intro N N' N''
  have hgm : 0 < G * M := mul_pos hG hM
  have hrm : 0 < r - G * M := sub_pos.mpr hr
  have hsimp := einstein_simplified_forms hN_pos.ne' one_ne_zero hr_pos.ne'
    (N' := N') (N'' := N'') (B' := 0) (B'' := 0)
  have hG00 : einsteinTT_iso N N' N'' 1 0 0 r = 0 := by rw [hsimp.1]; ring
  have hG11 : einsteinRR_iso N N' N'' 1 0 0 r = 2 * G * M / (r ^ 2 * (r - G * M)) := by
    rw [hsimp.2.1]
    dsimp only [N, N', N_cand1, N_cand1']
    field_simp [hr_pos.ne', hrm.ne']
    ring
  have hG11_pos : 0 < einsteinRR_iso N N' N'' 1 0 0 r := by
    rw [hG11]; positivity
  have hG22 : einsteinThTh_iso N N' N'' 1 0 0 r = -(G * M) / (r - G * M) := by
    rw [hsimp.2.2]
    dsimp only [N, N', N'', N_cand1, N_cand1', N_cand1'']
    field_simp [hr_pos.ne', hrm.ne']
    ring
  have hG22_neg : einsteinThTh_iso N N' N'' 1 0 0 r < 0 := by
    rw [hG22]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hgm) hrm
  exact ⟨hN, hN', hG00, hG11, hG11_pos, hG22, hG22_neg⟩

private lemma cand2_einstein_contrast (G M r : ℝ) (hG : 0 < G) (hM : 0 < M) (hr : G * M < r) :
    let N := N_cand1 G M r
    let N' := N_cand1' G M r
    let N'' := N_cand1'' G M r
    let B := B_cand2 G M r
    let B' := B_cand2' G M r
    let B'' := B_cand2'' G M r
    HasDerivAt (B_cand2 G M) B' r ∧ HasDerivAt (B_cand2' G M) B'' r ∧
    einsteinTT_iso N N' N'' B B' B'' r = N ^ 2 * (G * M) ^ 2 / (r ^ 4 * B ^ 4) ∧
    0 < einsteinTT_iso N N' N'' B B' B'' r ∧
    einsteinRR_iso N N' N'' B B' B'' r =
      (G * M) ^ 2 * (3 * r + G * M) / (r ^ 2 * (r - G * M) * (r + G * M) ^ 2) ∧
    0 < einsteinRR_iso N N' N'' B B' B'' r ∧
    einsteinThTh_iso N N' N'' B B' B'' r =
      -(G * M) ^ 2 * (3 * r + G * M) / ((r - G * M) * (r + G * M) ^ 2) ∧
    einsteinThTh_iso N N' N'' B B' B'' r < 0 := by
  obtain ⟨hr_pos, hN_pos, hB_pos, _, _, hB, hB'⟩ := cand12_derivs hG hM hr
  intro N N' N'' B B' B''
  have hgm : 0 < G * M := mul_pos hG hM
  have hrm : 0 < r - G * M := sub_pos.mpr hr
  have hrp : 0 < r + G * M := by linarith
  have h3r : 0 < 3 * r + G * M := by linarith
  have hsimp := einstein_simplified_forms hN_pos.ne' hB_pos.ne' hr_pos.ne'
    (N' := N') (N'' := N'') (B' := B') (B'' := B'')
  have hG00 : einsteinTT_iso N N' N'' B B' B'' r = N ^ 2 * (G * M) ^ 2 / (r ^ 4 * B ^ 4) := by
    rw [hsimp.1]
    dsimp only [B, B', B'', B_cand2, B_cand2', B_cand2'']
    field_simp [hr_pos.ne', hrp.ne']
    ring
  have hG00_pos : 0 < einsteinTT_iso N N' N'' B B' B'' r := by
    rw [hG00]
    exact div_pos (mul_pos (sq_pos_of_pos hN_pos) (sq_pos_of_pos hgm))
      (mul_pos (pow_pos hr_pos 4) (pow_pos hB_pos 4))
  have hG11 : einsteinRR_iso N N' N'' B B' B'' r =
      (G * M) ^ 2 * (3 * r + G * M) / (r ^ 2 * (r - G * M) * (r + G * M) ^ 2) := by
    rw [hsimp.2.1]
    dsimp only [N, N', B, B', N_cand1, N_cand1', B_cand2, B_cand2']
    field_simp [hr_pos.ne', hrm.ne', hrp.ne']
    ring
  have hG11_pos : 0 < einsteinRR_iso N N' N'' B B' B'' r := by
    rw [hG11]; positivity
  have hG22 : einsteinThTh_iso N N' N'' B B' B'' r =
      -(G * M) ^ 2 * (3 * r + G * M) / ((r - G * M) * (r + G * M) ^ 2) := by
    rw [hsimp.2.2]
    dsimp only [N, N', N'', B, B', B'', N_cand1, N_cand1', N_cand1'', B_cand2, B_cand2', B_cand2'']
    field_simp [hr_pos.ne', hrm.ne', hrp.ne']
    ring
  have hG22_neg : einsteinThTh_iso N N' N'' B B' B'' r < 0 := by
    rw [hG22]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hgm)) h3r)
      (mul_pos hrm (sq_pos_of_pos hrp))
  exact ⟨hB, hB', hG00, hG00_pos, hG11, hG11_pos, hG22, hG22_neg⟩

private lemma weak_field_poisson_hamiltonian (G rho N N' N'' U U' U'' r : ℝ) :
    let psi := 1 + U / 2
    let psi' := U' / 2
    let psi'' := U'' / 2
    psi ≠ 0 → N ≠ 0 → r ≠ 0 →
    lap3Radial r U' U'' = -4 * Real.pi * G * rho →
    psi ^ 5 * einsteinTT_iso N N' N'' (psi ^ 2) (2 * psi * psi') (2 * psi' ^ 2 + 2 * psi * psi'') r =
      8 * Real.pi * G * N ^ 2 * rho ∧
    einsteinTT_lin N U' U'' r = 8 * Real.pi * G * N ^ 2 * rho := by
  intro psi psi' psi'' hpsi hN hr hpoiss
  have hB0 : psi ^ 2 ≠ 0 := pow_ne_zero 2 hpsi
  have hsimp := (einstein_simplified_forms (N := N) (N' := N') (N'' := N'')
    (B := psi ^ 2) (B' := 2 * psi * psi') (B'' := 2 * psi' ^ 2 + 2 * psi * psi'')
    (r := r) hN hB0 hr).1
  refine ⟨?_, ?_⟩
  · rw [hsimp]
    have hl : lap3Radial r psi' psi'' = -2 * Real.pi * G * rho := by
      dsimp only [psi', psi'']
      unfold lap3Radial at hpoiss ⊢
      linarith
    have hfac : psi ^ 5 * (-((N ^ 2 / (psi ^ 2) ^ 4) *
        (2 * psi ^ 2 * (2 * psi' ^ 2 + 2 * psi * psi'') - (2 * psi * psi') ^ 2 +
          4 / r * psi ^ 2 * (2 * psi * psi')))) =
        -4 * N ^ 2 * lap3Radial r psi' psi'' := by
      unfold lap3Radial
      field_simp [hpsi, hr]
      ring
    rw [← neg_mul] at hfac
    rw [hfac, hl]
    ring
  · unfold einsteinTT_lin
    rw [hpoiss]
    ring

/-- **Theorem 2 (`CRY-069` / `EIN-048` & `CRY-188`, `shape, not a result`):**
Full 4D static spherically symmetric isotropic Einstein tensor `G_{mu nu} = R_{mu nu} - (1/2) g_{mu nu} R`
derived from `gIso4` and Koszul Christoffel symbols via `HasDerivAt`, vanishing identically across
all `16` components for isotropic Schwarzschild (`lapseIso`, `rulerIso`) via 3D radial harmonicity
of `psi` and `chi`, sharp non-vacuity contrast against Candidates 1 & 2, areal-coordinate match
with surface gravity `1 / (4 G M)`, asymptotic harmonic-pair uniqueness (`birkhoff_harmonic_uniqueness`
assuming `psi = a + b/r`, `chi = c + d/r`, and `psi + chi = 2`, rather than deriving those ansatze from
`G_{mu nu} = 0`), and the weak-field Poisson source identities
`psi^5 * einsteinTT_iso = 8 * pi * G * N^2 * rho` (`G_{00} = 8 * pi * G * N^2 * rho / psi^5`) and
`einsteinTT_lin = 8 * pi * G * N^2 * rho`. -/
theorem StaticSphericalEinsteinTensor_VacuumZero_SharpContrast_And_WeakFieldPoisson :
    ((∀ (N N' N'' B B' B'' : ℝ → ℝ) (r th : ℝ),
        HasDerivAt N (N' r) r → HasDerivAt N' (N'' r) r →
        HasDerivAt B (B' r) r → HasDerivAt B' (B'' r) r →
        N r ≠ 0 → B r ≠ 0 → r ≠ 0 → Real.sin th ≠ 0 →
        gIso4 (N r) (B r) r th * gIso4Inv (N r) (B r) r th = 1 ∧
        (∀ mu nu : Fin 4,
          HasDerivAt (fun r' => gIso4 (N r') (B r') r' th mu nu)
            (dgIso4 (N r) (N' r) (B r) (B' r) r th 1 mu nu) r ∧
          HasDerivAt (fun th' => gIso4 (N r) (B r) r th' mu nu)
            (dgIso4 (N r) (N' r) (B r) (B' r) r th 2 mu nu) th) ∧
        (∀ lam mu nu : Fin 4,
          koszulIso4 (gIso4Inv (N r) (B r) r th) (dgIso4 (N r) (N' r) (B r) (B' r) r th) lam mu nu =
            gammaIso4 (N r) (N' r) (B r) (B' r) r th lam mu nu ∧
          HasDerivAt (fun r' => gammaIso4 (N r') (N' r') (B r') (B' r') r' th lam mu nu)
            (dgammaIso4 (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r th 1 lam mu nu) r ∧
          HasDerivAt (fun th' => gammaIso4 (N r) (N' r) (B r) (B' r) r th' lam mu nu)
            (dgammaIso4 (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r th 2 lam mu nu) th) ∧
        (let gam := gammaIso4 (N r) (N' r) (B r) (B' r) r th
         let dgam := dgammaIso4 (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r th
         let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensor4 gam dgam)
         let Rscal := ricciScalar4 (gIso4Inv (N r) (B r) r th) Rmat
         let Gmat : Matrix (Fin 4) (Fin 4) ℝ :=
           Matrix.of (einsteinTensor4 (gIso4 (N r) (B r) r th) Rmat Rscal)
         Rscal = ricciScalar_iso (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r ∧
         (∀ mu nu : Fin 4, mu ≠ nu → Rmat mu nu = 0 ∧ Gmat mu nu = 0) ∧
         Gmat 0 0 = einsteinTT_iso (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r ∧
         Gmat 1 1 = einsteinRR_iso (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r ∧
         Gmat 2 2 = einsteinThTh_iso (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r ∧
         Gmat 3 3 = Real.sin th ^ 2 * einsteinThTh_iso (N r) (N' r) (N'' r) (B r) (B' r) (B'' r) r)) ∧
      (∀ N N' N'' B B' B'' r : ℝ, N ≠ 0 → B ≠ 0 → r ≠ 0 →
        einsteinTT_iso N N' N'' B B' B'' r =
          -(N ^ 2 / B ^ 4) * (2 * B * B'' - B' ^ 2 + (4 / r) * B * B') ∧
        einsteinRR_iso N N' N'' B B' B'' r =
          B' ^ 2 / B ^ 2 + 2 * B' / (r * B) + 2 * N' * B' / (N * B) + 2 * N' / (r * N) ∧
        einsteinThTh_iso N N' N'' B B' B'' r =
          r ^ 2 * (N'' / N + B'' / B - B' ^ 2 / B ^ 2 + B' / (r * B) + N' / (r * N))) ∧
      (∀ psi psi' psi'' chi chi' chi'' r : ℝ, psi ≠ 0 → chi ≠ 0 → r ≠ 0 →
        let B := psi ^ 2
        let B' := 2 * psi * psi'
        let B'' := 2 * psi' ^ 2 + 2 * psi * psi''
        let N := chi / psi
        let N' := (chi' * psi - chi * psi') / psi ^ 2
        let N'' := (chi'' * psi ^ 2 - 2 * chi' * psi * psi' + 2 * chi * psi' ^ 2 - chi * psi * psi'') / psi ^ 3
        einsteinTT_iso N N' N'' B B' B'' r = -4 * N ^ 2 / psi ^ 5 * lap3Radial r psi' psi'' ∧
        ricciTT_iso N N' N'' B B' r =
          (N / psi ^ 5) * (lap3Radial r chi' chi'' - N * lap3Radial r psi' psi''))) ∧
    (∀ G M r : ℝ, 0 < G → 0 < M → horizonIso G M < r →
      let N := lapseIso G M r
      let N' := lapseIso' G M r
      let N'' := lapseIso'' G M r
      let B := rulerIso G M r
      let B' := rulerIso' G M r
      let B'' := rulerIso'' G M r
      HasDerivAt (confFactorIso G M) (confFactorIso' G M r) r ∧
      HasDerivAt (confFactorIso' G M) (confFactorIso'' G M r) r ∧
      HasDerivAt (chiIso G M) (chiIso' G M r) r ∧
      HasDerivAt (chiIso' G M) (chiIso'' G M r) r ∧
      HasDerivAt (lapseIso G M) N' r ∧ HasDerivAt (lapseIso' G M) N'' r ∧
      HasDerivAt (rulerIso G M) B' r ∧ HasDerivAt (rulerIso' G M) B'' r ∧
      HasDerivAt (arealRadiusIso G M) (1 - (G * M / (2 * r)) ^ 2) r ∧
      lap3Radial r (confFactorIso' G M r) (confFactorIso'' G M r) = 0 ∧
      lap3Radial r (chiIso' G M r) (chiIso'' G M r) = 0 ∧
      ricciTT_iso N N' N'' B B' r = 0 ∧
      ricciRR_iso N N' N'' B B' B'' r = 0 ∧
      ricciThTh_iso N N' B B' B'' r = 0 ∧
      ricciScalar_iso N N' N'' B B' B'' r = 0 ∧
      einsteinTT_iso N N' N'' B B' B'' r = 0 ∧
      einsteinRR_iso N N' N'' B B' B'' r = 0 ∧
      einsteinThTh_iso N N' N'' B B' B'' r = 0 ∧
      (∀ th : ℝ, Real.sin th ≠ 0 →
        let gam := gammaIso4 N N' B B' r th
        let dgam := dgammaIso4 N N' N'' B B' B'' r th
        let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensor4 gam dgam)
        let Rscal := ricciScalar4 (gIso4Inv N B r th) Rmat
        ∀ mu nu : Fin 4, einsteinTensor4 (gIso4 N B r th) Rmat Rscal mu nu = 0) ∧
      N ^ 2 = 1 - 2 * G * M / arealRadiusIso G M r ∧
      (B / (1 - (G * M / (2 * r)) ^ 2)) ^ 2 = (1 - 2 * G * M / arealRadiusIso G M r)⁻¹ ∧
      arealRadiusIso G M (horizonIso G M) = horizonAreal G M ∧
      (4 * G * M / (2 * horizonIso G M + G * M) ^ 2) / rulerIso G M (horizonIso G M) =
        surfaceGravitySchw G M) ∧
    ((∀ G M r : ℝ, 0 < G → 0 < M → G * M < r →
        let N := N_cand1 G M r
        let N' := N_cand1' G M r
        let N'' := N_cand1'' G M r
        HasDerivAt (N_cand1 G M) N' r ∧ HasDerivAt (N_cand1' G M) N'' r ∧
        einsteinTT_iso N N' N'' 1 0 0 r = 0 ∧
        einsteinRR_iso N N' N'' 1 0 0 r = 2 * G * M / (r ^ 2 * (r - G * M)) ∧
        0 < einsteinRR_iso N N' N'' 1 0 0 r ∧
        einsteinThTh_iso N N' N'' 1 0 0 r = -(G * M) / (r - G * M) ∧
        einsteinThTh_iso N N' N'' 1 0 0 r < 0) ∧
      (∀ G M r : ℝ, 0 < G → 0 < M → G * M < r →
        let N := N_cand1 G M r
        let N' := N_cand1' G M r
        let N'' := N_cand1'' G M r
        let B := B_cand2 G M r
        let B' := B_cand2' G M r
        let B'' := B_cand2'' G M r
        HasDerivAt (B_cand2 G M) B' r ∧ HasDerivAt (B_cand2' G M) B'' r ∧
        einsteinTT_iso N N' N'' B B' B'' r = N ^ 2 * (G * M) ^ 2 / (r ^ 4 * B ^ 4) ∧
        0 < einsteinTT_iso N N' N'' B B' B'' r ∧
        einsteinRR_iso N N' N'' B B' B'' r =
          (G * M) ^ 2 * (3 * r + G * M) / (r ^ 2 * (r - G * M) * (r + G * M) ^ 2) ∧
        0 < einsteinRR_iso N N' N'' B B' B'' r ∧
        einsteinThTh_iso N N' N'' B B' B'' r =
          -(G * M) ^ 2 * (3 * r + G * M) / ((r - G * M) * (r + G * M) ^ 2) ∧
        einsteinThTh_iso N N' N'' B B' B'' r < 0)) ∧
    ((∀ G M a b c d : ℝ, 0 < G → 0 < M → ∀ psi chi : ℝ → ℝ,
        (∀ r : ℝ, 0 < r → psi r = a + b / r) →
        (∀ r : ℝ, 0 < r → chi r = c + d / r) →
        Tendsto psi atTop (𝓝 1) → Tendsto chi atTop (𝓝 1) →
        (∀ r : ℝ, 0 < r → psi r + chi r = 2) →
        Tendsto (fun r : ℝ => r * (chi r / psi r - 1)) atTop (𝓝 (-(G * M))) →
        a = 1 ∧ c = 1 ∧ b = G * M / 2 ∧ d = -(G * M / 2) ∧
          ∀ r : ℝ, 0 < r →
            psi r = confFactorIso G M r ∧
            psi r ^ 2 = rulerIso G M r ∧
            chi r / psi r = lapseIso G M r) ∧
      (∀ G rho N N' N'' U U' U'' r : ℝ,
        let psi := 1 + U / 2
        let psi' := U' / 2
        let psi'' := U'' / 2
        psi ≠ 0 → N ≠ 0 → r ≠ 0 →
        lap3Radial r U' U'' = -4 * Real.pi * G * rho →
        psi ^ 5 * einsteinTT_iso N N' N'' (psi ^ 2) (2 * psi * psi') (2 * psi' ^ 2 + 2 * psi * psi'') r =
          8 * Real.pi * G * N ^ 2 * rho ∧
        einsteinTT_lin N U' U'' r = 8 * Real.pi * G * N ^ 2 * rho)) :=
  ⟨⟨iso_metric_koszul_einstein_general,
    fun _ _ _ _ _ _ _ hN hB hr => einstein_simplified_forms hN hB hr,
    psi_chi_einstein_factorization⟩,
   schw_iso_vacuum_gmunu_zero,
   ⟨cand1_einstein_contrast, cand2_einstein_contrast⟩,
   ⟨birkhoff_harmonic_uniqueness, weak_field_poisson_hamiltonian⟩⟩

/-! ## §3. Exact Post-Newtonian Parameters (`CRY-087`, `STA-059`) -/

/-- Dimensionless isotropic lapse `N_iso(u) = (1 - u/2)/(1 + u/2)`. -/
noncomputable def lapseIsoU (u : ℝ) : ℝ := chiE1 u / psiE1 u

/-- Dimensionless isotropic spatial ruler `B_iso(u) = (1 + u/2)^2`. -/
noncomputable def rulerIsoU (u : ℝ) : ℝ := psiE1 u ^ 2

/-- Dimensionless isotropic `g_{00}(u) = -N_iso(u)^2 = -((1 - u/2)/(1 + u/2))^2`. -/
noncomputable def g00IsoU (u : ℝ) : ℝ := -(lapseIsoU u ^ 2)

/-- First derivative of `g00IsoU`: `2 * (1 - u/2) / (1 + u/2)^3`. -/
noncomputable def g00IsoU' (u : ℝ) : ℝ := 2 * (1 - u / 2) / (1 + u / 2) ^ 3

/-- Second derivative of `g00IsoU`: `(u - 4) / (1 + u/2)^4`. -/
noncomputable def g00IsoU'' (u : ℝ) : ℝ := (u - 4) / (1 + u / 2) ^ 4

/-- Dimensionless isotropic spatial metric `g_{ii}(u) = (1 + u/2)^4`. -/
noncomputable def gijIsoU (u : ℝ) : ℝ := rulerIsoU u ^ 2

/-- First derivative of `gijIsoU`: `2 * (1 + u/2)^3`. -/
noncomputable def gijIsoU' (u : ℝ) : ℝ := 2 * (1 + u / 2) ^ 3

/-- Dimensionless isotropic coordinate light speed `c_loc(u) = N_iso(u) / B_iso(u) = (1 - u/2)/(1 + u/2)^3`. -/
noncomputable def cLocIsoU (u : ℝ) : ℝ := lapseIsoU u / rulerIsoU u

/-- First derivative of `cLocIsoU`: `(u - 4) / (2 * (1 + u/2)^4)`. -/
noncomputable def cLocIsoU' (u : ℝ) : ℝ := (u - 4) / (2 * (1 + u / 2) ^ 4)

/-- Second-order PPN time metric template `g_{00}^{PPN}(u) = -1 + 2 u - 2 beta u^2`. -/
noncomputable def g00PPN (beta u : ℝ) : ℝ := -1 + 2 * u - 2 * beta * u ^ 2

/-- First-order PPN spatial metric template `g_{ij}^{PPN}(u) = 1 + 2 gamma u`. -/
noncomputable def gijPPN (gamma u : ℝ) : ℝ := 1 + 2 * gamma * u

/-- Eddington-Robertson relativistic perihelion precession factor `(2 + 2 gamma - beta) / 3`. -/
noncomputable def perihelionFactor (gamma beta : ℝ) : ℝ := (2 + 2 * gamma - beta) / 3

/-- Full 10-parameter Will-Nordtvedt PPN parameter record. -/
structure PPNParams where
  gamma : ℝ
  beta : ℝ
  xi : ℝ
  alpha1 : ℝ
  alpha2 : ℝ
  alpha3 : ℝ
  zeta1 : ℝ
  zeta2 : ℝ
  zeta3 : ℝ
  zeta4 : ℝ

/-- Will-Nordtvedt strong-equivalence-principle Nordtvedt parameter `eta_N`. -/
noncomputable def etaNordtvedt (p : PPNParams) : ℝ :=
  4 * p.beta - p.gamma - 3 - (10 / 3 : ℝ) * p.xi - p.alpha1 +
    (2 / 3 : ℝ) * p.alpha2 - (2 / 3 : ℝ) * p.zeta1 - (1 / 3 : ℝ) * p.zeta2

/-- Will-Nordtvedt gravitomagnetic cross-term coefficient `-(1/2) (4 gamma + 4 + alpha_1)`
multiplying `U * w_i` in `g_{0i}`. -/
noncomputable def ppnGravitomagCoeff (p : PPNParams) : ℝ :=
  -(1 / 2 : ℝ) * (4 * p.gamma + 4 + p.alpha1)

/-- PPN exact total energy-momentum conservation conditions (`alpha_3 = zeta_1 = zeta_2 = zeta_3 = zeta_4 = 0`). -/
def ppnMomentumConserved (p : PPNParams) : Prop :=
  p.alpha3 = 0 ∧ p.zeta1 = 0 ∧ p.zeta2 = 0 ∧ p.zeta3 = 0 ∧ p.zeta4 = 0

/-- PPN absence of preferred-frame effects (`alpha_1 = alpha_2 = alpha_3 = 0`). -/
def ppnZeroPreferredFrame (p : PPNParams) : Prop :=
  p.alpha1 = 0 ∧ p.alpha2 = 0 ∧ p.alpha3 = 0

/-- PPN absence of preferred-location / Whitehead effects (`xi = 0`). -/
def ppnZeroPreferredLocation (p : PPNParams) : Prop :=
  p.xi = 0

/-- Canonical Lorentz-covariant General Relativity PPN parameters (`gamma = beta = 1`, all 8 others `0`). -/
def ppnGR : PPNParams := ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- `STA-059` static-without-flow PPN parameters (`g_{0i} = 0` in moving frames forces `alpha_1 = -8`). -/
def ppnStaticNoFlow : PPNParams := ⟨1, 1, 0, -8, 0, 0, 0, 0, 0, 0⟩

/-- Weak-field static isotropic PPN metric `diag(-(1 - 2 U), 1 + 2 gamma U, 1 + 2 gamma U, 1 + 2 gamma U)`. -/
noncomputable def gStaticPPN4 (gamma U : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(1 - 2 * U), 1 + 2 * gamma * U, 1 + 2 * gamma * U, 1 + 2 * gamma * U]

/-- First-order Lorentz boost Jacobian `dx^mu / dx'^nu` for a frame in which the static source
moves at velocity `w : Fin 3 -> R` (`t = t' - w . x'`, `x = x' - w t'` at `O(w)`). -/
def L1Boost4 (w : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,    -w 0, -w 1, -w 2;
     -w 0, 1,    0,    0;
     -w 1, 0,    1,    0;
     -w 2, 0,    0,    1]

/-- First-order observer boost `t' = t - v . x`, `x' = x - v t` (`t = t' + v . x'`, `x = x' + v t'`,
corresponding to source velocity `w = -v` in the primed frame). -/
def L1ObserverBoost4 (v : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  L1Boost4 (-v)

private lemma ppn_iso_derivs {u : ℝ} (hu : 1 + u / 2 ≠ 0) :
    HasDerivAt lapseIsoU (-1 / (1 + u / 2) ^ 2) u ∧
    HasDerivAt g00IsoU (g00IsoU' u) u ∧
    HasDerivAt g00IsoU' (g00IsoU'' u) u ∧
    HasDerivAt gijIsoU (gijIsoU' u) u ∧
    HasDerivAt cLocIsoU (cLocIsoU' u) u := by
  have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
  have hhalf : HasDerivAt (fun v : ℝ => v / 2) (1 / 2 : ℝ) u := by
    simpa using hid.div_const 2
  have hnum : HasDerivAt (fun v : ℝ => 1 - v / 2) (-(1 / 2 : ℝ)) u := by
    refine ((hasDerivAt_const u (1 : ℝ)).fun_sub hhalf).congr_deriv ?_; ring
  have hden : HasDerivAt (fun v : ℝ => 1 + v / 2) (1 / 2 : ℝ) u := by
    refine ((hasDerivAt_const u (1 : ℝ)).fun_add hhalf).congr_deriv ?_; ring
  have hlap : HasDerivAt lapseIsoU (-1 / (1 + u / 2) ^ 2) u := by
    have hq := hnum.fun_div hden hu
    have hfun : (fun v : ℝ => (1 - v / 2) / (1 + v / 2)) = lapseIsoU := by
      funext v; unfold lapseIsoU chiE1 psiE1 alphaE1 omegaE1; ring
    rw [hfun] at hq
    refine hq.congr_deriv ?_
    field_simp [hu]; ring
  have hg00 : HasDerivAt g00IsoU (g00IsoU' u) u := by
    have hp := (hlap.fun_pow 2).fun_neg
    have hfun : (fun v : ℝ => -(lapseIsoU v ^ 2)) = g00IsoU := rfl
    rw [hfun] at hp
    refine hp.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    unfold lapseIsoU chiE1 psiE1 alphaE1 omegaE1 g00IsoU'
    field_simp [hu]
  have hg00' : HasDerivAt g00IsoU' (g00IsoU'' u) u := by
    have h2 : HasDerivAt (fun v : ℝ => 2 * (1 - v / 2)) (-1) u := by
      simpa using hnum.const_mul 2
    have h3 : HasDerivAt (fun v : ℝ => (1 + v / 2) ^ 3) (3 * (1 + u / 2) ^ 2 * (1 / 2)) u := by
      simpa using hden.fun_pow 3
    have hq := h2.fun_div h3 (pow_ne_zero 3 hu)
    have hfun : (fun v : ℝ => 2 * (1 - v / 2) / (1 + v / 2) ^ 3) = g00IsoU' := rfl
    rw [hfun] at hq
    refine hq.congr_deriv ?_
    unfold g00IsoU''
    field_simp [hu]; ring
  have hgij : HasDerivAt gijIsoU (gijIsoU' u) u := by
    have h4 := hden.fun_pow 4
    have hfun : (fun v : ℝ => (1 + v / 2) ^ 4) = gijIsoU := by
      funext v; unfold gijIsoU rulerIsoU psiE1 omegaE1; ring
    rw [hfun] at h4
    refine h4.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
    unfold gijIsoU'; ring
  have hcloc : HasDerivAt cLocIsoU (cLocIsoU' u) u := by
    have h3 := hden.fun_pow 3
    have hq := hnum.fun_div h3 (pow_ne_zero 3 hu)
    have hfun : (fun v : ℝ => (1 - v / 2) / (1 + v / 2) ^ 3) = cLocIsoU := by
      funext v
      unfold cLocIsoU lapseIsoU rulerIsoU chiE1 psiE1 alphaE1 omegaE1
      rw [div_div, show 2 * ((1 - v / 2) / 2) = 1 - v / 2 by ring,
        show (2 * ((1 + v / 2) / 2)) * (2 * ((1 + v / 2) / 2)) ^ 2 = (1 + v / 2) ^ 3 by ring]
    rw [hfun] at hq
    refine hq.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
    unfold cLocIsoU'
    field_simp [hu]; ring
  exact ⟨hlap, hg00, hg00', hgij, hcloc⟩

/-- **Theorem 3 (`CRY-087` / `STA-059`, `shape, not a result`):**
Exact PPN derivatives of `g00IsoU`, `gijIsoU`, and `cLocIsoU` forcing `beta = 1` and `gamma = 1`,
linking `c_loc` and `deflectionAngle` from `LightBendingAndShapiro` (`D = 4`, `rSplit 4 = 2`, `2x`
light deflection `4 * G * M / b`; `shapiroDelay` is not invoked here) and exact perihelion factor
`1` (contrasting with Candidates 1 & 2), full 10-parameter Will-Nordtvedt `ppnGR` (`gamma = beta = 1`,
`alpha_1 = 0`, and the remaining `7` parameters `xi, alpha_2, alpha_3, zeta_1..zeta_4` assigned `0`
by definition of the Lorentz-covariant static tuple) with `etaNordtvedt = 0`, 1st-order `4 x 4`
Lorentz boost generating gravitomagnetic `g'_{0i} = -4 U w_i`, and `STA-059` static-without-flow
`alpha_1 = -8`. -/
theorem PostNewtonianParameters_EddingtonRobertson_WillNordtvedt_And_BoostedFlow :
    ((g00IsoU 0 = -1 ∧ g00IsoU' 0 = 2 ∧ g00IsoU'' 0 = -4 ∧
        gijIsoU 0 = 1 ∧ gijIsoU' 0 = 2 ∧ cLocIsoU 0 = 1 ∧ cLocIsoU' 0 = -2) ∧
      (∀ u : ℝ, 1 + u / 2 ≠ 0 →
        HasDerivAt g00IsoU (g00IsoU' u) u ∧ HasDerivAt g00IsoU' (g00IsoU'' u) u ∧
        HasDerivAt gijIsoU (gijIsoU' u) u ∧ HasDerivAt cLocIsoU (cLocIsoU' u) u) ∧
      (deriv g00IsoU 0 = 2 ∧ deriv^[2] g00IsoU 0 = -4 ∧
        deriv gijIsoU 0 = 2 ∧ deriv cLocIsoU 0 = -2) ∧
      (∀ gamma beta : ℝ,
        (deriv (g00PPN beta) 0 = deriv g00IsoU 0 ∧
         deriv^[2] (g00PPN beta) 0 = deriv^[2] g00IsoU 0 ∧
         deriv (gijPPN gamma) 0 = deriv gijIsoU 0) ↔
        (gamma = 1 ∧ beta = 1))) ∧
    ((∀ G M r : ℝ, r ≠ 0 →
        lapseIso G M r = lapseIsoU (G * M / r) ∧
        rulerIso G M r = rulerIsoU (G * M / r) ∧
        c_loc 1 G M r = 1 + cLocIsoU' 0 * (G * M / r) ∧
        c_loc 0 G M r = 1 + (-1) * (G * M / r)) ∧
      (∀ G M b : ℝ, 0 < G → 0 < M → 0 < b →
        deflectionAngle 1 G M b = (rSplit 4 : ℝ) * deflectionAngle 0 G M b ∧
        deflectionAngle 1 G M b = 4 * G * M / b) ∧
      (perihelionFactor 1 1 = 1 ∧
        perihelionFactor 0 (1 / 2) = 1 / 2 ∧
        perihelionFactor 1 (1 / 2) = 7 / 6 ∧
        HasDerivAt (fun u => -(N_cand1 1 1 (1 / u) ^ 2)) 2 0 ∧
        HasDerivAt (fun u => (B_cand2 1 1 (1 / u)) ^ 2) 2 0)) ∧
    ((etaNordtvedt ppnGR = 0 ∧
        ppnGravitomagCoeff ppnGR = -4 ∧
        ppnMomentumConserved ppnGR ∧
        ppnZeroPreferredFrame ppnGR ∧
        ppnZeroPreferredLocation ppnGR ∧
        perihelionFactor ppnGR.gamma ppnGR.beta = 1) ∧
      (∀ (gamma U : ℝ) (w : Fin 3 → ℝ) (i : Fin 3),
        ((L1Boost4 w)ᵀ * gStaticPPN4 gamma U * L1Boost4 w) 0 (Fin.succ i) =
          -2 * (1 + gamma) * U * w i ∧
        ((L1Boost4 w)ᵀ * gStaticPPN4 gamma U * L1Boost4 w) (Fin.succ i) 0 =
          -2 * (1 + gamma) * U * w i ∧
        ((L1Boost4 w)ᵀ * gStaticPPN4 1 U * L1Boost4 w) 0 (Fin.succ i) =
          ppnGravitomagCoeff ppnGR * U * w i ∧
        ((L1Boost4 w)ᵀ * SpecialRelativity.eta4 * L1Boost4 w) 0 (Fin.succ i) = 0 ∧
        ((L1ObserverBoost4 w)ᵀ * gStaticPPN4 1 U * L1ObserverBoost4 w) 0 (Fin.succ i) =
          4 * U * w i) ∧
      (∀ p : PPNParams, p.gamma = 1 →
        (ppnGravitomagCoeff p = 0 ↔ p.alpha1 = -8)) ∧
      (ppnGravitomagCoeff ppnStaticNoFlow = 0 ∧
        ppnStaticNoFlow.alpha1 = -8 ∧
        etaNordtvedt ppnStaticNoFlow = 8 ∧
        etaNordtvedt ppnStaticNoFlow ≠ 0)) := by
  have hLB := LightBendingAndShapiro_D4FactorTwo_LogarithmicDelay_FCC12Ray_And_NullBinet4GMOverB
  have hr4 : (rSplit 4 : ℝ) = 2 := by exact_mod_cast hLB.1.1
  have hval0 : g00IsoU 0 = -1 ∧ g00IsoU' 0 = 2 ∧ g00IsoU'' 0 = -4 ∧
      gijIsoU 0 = 1 ∧ gijIsoU' 0 = 2 ∧ cLocIsoU 0 = 1 ∧ cLocIsoU' 0 = -2 := by
    simp only [g00IsoU, lapseIsoU, chiE1, psiE1, alphaE1, omegaE1, g00IsoU', g00IsoU'',
      gijIsoU, rulerIsoU, gijIsoU', cLocIsoU, cLocIsoU']
    norm_num
  have hderiv_all : ∀ u : ℝ, 1 + u / 2 ≠ 0 →
      HasDerivAt g00IsoU (g00IsoU' u) u ∧ HasDerivAt g00IsoU' (g00IsoU'' u) u ∧
      HasDerivAt gijIsoU (gijIsoU' u) u ∧ HasDerivAt cLocIsoU (cLocIsoU' u) u := by
    intro u hu
    obtain ⟨_, hg00, hg00', hgij, hcloc⟩ := ppn_iso_derivs hu
    exact ⟨hg00, hg00', hgij, hcloc⟩
  have h0_one : (1 + (0 : ℝ) / 2) ≠ 0 := by norm_num
  have hd_g00_0 : deriv g00IsoU 0 = 2 := by
    rw [(hderiv_all 0 h0_one).1.deriv, hval0.2.1]
  have hd2_g00_0 : deriv^[2] g00IsoU 0 = -4 := by
    let U : Set ℝ := {u : ℝ | -2 < u}
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_id
    have h0U : (0 : ℝ) ∈ U := by dsimp [U]; norm_num
    have hev : deriv g00IsoU =ᶠ[nhds 0] g00IsoU' := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds h0U) fun u hu => ?_
      have hu' : 1 + u / 2 ≠ 0 := by dsimp [U] at hu; linarith
      exact (hderiv_all u hu').1.deriv
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply,
      Filter.EventuallyEq.deriv_eq hev, (hderiv_all 0 h0_one).2.1.deriv, hval0.2.2.1]
  have hd_gij_0 : deriv gijIsoU 0 = 2 := by
    rw [(hderiv_all 0 h0_one).2.2.1.deriv, hval0.2.2.2.2.1]
  have hd_cloc_0 : deriv cLocIsoU 0 = -2 := by
    rw [(hderiv_all 0 h0_one).2.2.2.deriv, hval0.2.2.2.2.2.2]
  refine ⟨⟨hval0, hderiv_all, ⟨hd_g00_0, hd2_g00_0, hd_gij_0, hd_cloc_0⟩, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro gamma beta
    have hg00_d : ∀ u : ℝ, HasDerivAt (g00PPN beta) (2 - 4 * beta * u) u := fun u => by
      have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
      have h1 : HasDerivAt (fun v : ℝ => -1 + 2 * v) 2 u := by
        refine ((hasDerivAt_const u (-1 : ℝ)).fun_add (hid.const_mul 2)).congr_deriv ?_; ring
      have h2 := (hid.fun_pow 2).const_mul (2 * beta)
      have hfun : (fun v : ℝ => (-1 + 2 * v) - 2 * beta * v ^ 2) = g00PPN beta := rfl
      rw [← hfun]
      refine (h1.fun_sub h2).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hg00_d1 : deriv (g00PPN beta) = fun u => 2 - 4 * beta * u := by
      funext u; exact (hg00_d u).deriv
    have hg00_d2 : HasDerivAt (deriv (g00PPN beta)) (-4 * beta) 0 := by
      rw [hg00_d1]
      have hid0 : HasDerivAt (fun v : ℝ => v) 1 0 := hasDerivAt_id 0
      have h := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_sub (hid0.const_mul (4 * beta))
      refine h.congr_deriv ?_; ring
    have hgij_d : HasDerivAt (gijPPN gamma) (2 * gamma) 0 := by
      have hid0 : HasDerivAt (fun v : ℝ => v) 1 0 := hasDerivAt_id 0
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hid0.const_mul (2 * gamma))
      have hfun : (fun v : ℝ => 1 + 2 * gamma * v) = gijPPN gamma := rfl
      rw [hfun] at h
      refine h.congr_deriv ?_; ring
    have hd1 : deriv (g00PPN beta) 0 = 2 := by rw [hg00_d1]; ring
    have hd2 : deriv^[2] (g00PPN beta) 0 = -4 * beta := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply]
      exact hg00_d2.deriv
    have hdg : deriv (gijPPN gamma) 0 = 2 * gamma := hgij_d.deriv
    rw [hd1, hd2, hdg, hd_g00_0, hd2_g00_0, hd_gij_0]
    constructor
    · rintro ⟨_, hb, hg⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩; norm_num
  · intro G M r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold lapseIso lapseIsoU chiE1 psiE1 alphaE1 omegaE1; ring
    · unfold rulerIso rulerIsoU psiE1 omegaE1; ring
    · unfold c_loc; rw [hval0.2.2.2.2.2.2]; ring
    · unfold c_loc; ring
  · intro G M b hG hM hb
    have h := hLB.2.2.1 G M b hG hM hb
    exact ⟨h.2.2, h.2.1⟩
  · refine ⟨by unfold perihelionFactor; norm_num, by unfold perihelionFactor; norm_num,
      by unfold perihelionFactor; norm_num, ?_, ?_⟩
    · have hid0 : HasDerivAt (fun v : ℝ => v) 1 0 := hasDerivAt_id 0
      have h1 : HasDerivAt (fun u : ℝ => -(1 - 1 * 1 / (1 / u)) ^ 2) 2 0 := by
        have hfn : (fun u : ℝ => -(1 - 1 * 1 / (1 / u)) ^ 2) = fun u => -(1 - u) ^ 2 := by
          funext u; simp [one_div]
        rw [hfn]
        have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hid0).fun_pow 2).fun_neg
        refine h.congr_deriv ?_; norm_num
      simpa [N_cand1] using h1
    · have hid0 : HasDerivAt (fun v : ℝ => v) 1 0 := hasDerivAt_id 0
      have h2 : HasDerivAt (fun u : ℝ => (1 + 1 * 1 / (1 / u)) ^ 2) 2 0 := by
        have hfn : (fun u : ℝ => (1 + 1 * 1 / (1 / u)) ^ 2) = fun u => (1 + u) ^ 2 := by
          funext u; simp [one_div]
        rw [hfn]
        have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hid0).fun_pow 2
        refine h.congr_deriv ?_; norm_num
      simpa [B_cand2] using h2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold etaNordtvedt ppnGR; norm_num
    · unfold ppnGravitomagCoeff ppnGR; norm_num
    · unfold ppnMomentumConserved ppnGR; simp
    · unfold ppnZeroPreferredFrame ppnGR; simp
    · unfold ppnZeroPreferredLocation ppnGR; simp
    · unfold perihelionFactor ppnGR; norm_num
  · intro gamma U w i
    have hcoeff : ppnGravitomagCoeff ppnGR = -4 := by unfold ppnGravitomagCoeff ppnGR; norm_num
    have hq_ppn : ∀ v : Fin 3 → ℝ,
        ((L1Boost4 v)ᵀ * gStaticPPN4 gamma U * L1Boost4 v) 0 (Fin.succ i) =
          -2 * (1 + gamma) * U * v i ∧
        ((L1Boost4 v)ᵀ * gStaticPPN4 gamma U * L1Boost4 v) (Fin.succ i) 0 =
          -2 * (1 + gamma) * U * v i := fun v => by
      unfold gStaticPPN4
      rw [quadForm_diag4, quadForm_diag4]
      fin_cases i <;>
        simp [L1Boost4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring
    have hq_eta : ((L1Boost4 w)ᵀ * SpecialRelativity.eta4 * L1Boost4 w) 0 (Fin.succ i) = 0 := by
      unfold SpecialRelativity.eta4
      rw [quadForm_diag4]
      fin_cases i <;>
        simp [L1Boost4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have h1 := hq_ppn w
    have hobs : ((L1ObserverBoost4 w)ᵀ * gStaticPPN4 1 U * L1ObserverBoost4 w) 0 (Fin.succ i) =
        4 * U * w i := by
      unfold L1ObserverBoost4 gStaticPPN4
      rw [quadForm_diag4]
      fin_cases i <;>
        simp [L1Boost4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring
    refine ⟨h1.1, h1.2, ?_, hq_eta, hobs⟩
    have h1g' : ((L1Boost4 w)ᵀ * gStaticPPN4 1 U * L1Boost4 w) 0 (Fin.succ i) =
        -2 * (1 + (1 : ℝ)) * U * w i := by
      unfold gStaticPPN4
      rw [quadForm_diag4]
      fin_cases i <;>
        simp [L1Boost4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring
    rw [h1g', hcoeff]
    ring
  · intro p hg
    unfold ppnGravitomagCoeff
    rw [hg]
    constructor <;> intro h <;> linarith
  · refine ⟨?_, rfl, ?_, ?_⟩
    · unfold ppnGravitomagCoeff ppnStaticNoFlow; norm_num
    · unfold etaNordtvedt ppnStaticNoFlow; norm_num
    · unfold etaNordtvedt ppnStaticNoFlow; norm_num

/-! ## §4. Combined Clean-Crystal Headline Theorem (`CRY-188`, `CRY-069`, `CRY-087`) -/

/-- **Combined Headline Theorem (`CRY-188` + `CRY-069` + `CRY-087`, `shape, not a result`):**
Unifies the headline identities directly in its statement:
1. `E_1` harmonic budget (`alphaE1 + omegaE1 = 1`, `psiE1`, `chiE1`) linked to `Ground.Storey 1`,
   `NewtonAndRedshift` (`e1AlphaShare`, `e1OmegaShare`, `lapseSchw`), and exact `864`-site `FCC12`
   harmonicity on `green0FCC` with pure uniform `O(1/864)` background (affine uniqueness is
   proved in Theorem 1 above);
2. Static spherically symmetric isotropic Einstein tensor `G_{mu nu} = 0` for `lapseIso` /
   `rulerIso` across all `16` components, horizon areal radius `2 * G * M` and surface gravity
   ratio matching `surfaceGravitySchw G M`, and sharp non-vacuity contrast against Candidates 1 and 2
   (asymptotic harmonic-pair uniqueness `birkhoff_harmonic_uniqueness` and weak-field Poisson
   identities `psi^5 * einsteinTT_iso = 8 * pi * G * N^2 * rho` and
   `einsteinTT_lin = 8 * pi * G * N^2 * rho` are proved in Theorem 2 above);
3. Exact PPN 1st and 2nd derivatives of `g00IsoU`, `gijIsoU`, and `cLocIsoU` at `0`, perihelion
   precession factors (`1`, `1/2`, `7/6`), `ppnGR` with `etaNordtvedt = 0` and
   `ppnGravitomagCoeff = -4`, 1st-order Lorentz boost generating
   `g'_{0i} = ppnGravitomagCoeff ppnGR * U * w_i`, and `STA-059` static-without-flow
   `alpha_1 = -8`, `etaNordtvedt = 8` contrast (`gamma = beta = 1` uniqueness and
   `LightBendingAndShapiro`'s `2x` `D = 4` light deflection are proved in Theorem 3 above). -/
theorem SchwarzschildAndEinstein_E1HarmonicFCC12_VacuumGmunuZero_And_PPNParameters :
    ((∀ u : ℝ, alphaE1 u + omegaE1 u = 1 ∧ psiE1 u = 1 + u / 2 ∧ chiE1 u = 1 - u / 2) ∧
      (Ground.Storey 1).ncard = 2 ∧
      (∀ G M r : ℝ, 0 < G → 0 < M → horizonIso G M < r →
        e1AlphaShare (Real.sqrt (lapseIso G M r)) = alphaE1 (G * M / r) ∧
        e1OmegaShare (Real.sqrt (lapseIso G M r)) = omegaE1 (G * M / r) ∧
        lapseIso G M r = lapseSchw (horizonAreal G M) (arealRadiusIso G M r)) ∧
      (∀ c : ℝ,
        (∀ x : FCC12, x ≠ 0 →
          -lapFCC (psiFCC c) x = -(6 * c) / 864 ∧
          -lapFCC (chiFCC c) x = 6 * c / 864) ∧
        -lapFCC (psiFCC c) 0 = 6 * c * (863 / 864) ∧
        -lapFCC (chiFCC c) 0 = -(6 * c * (863 / 864)))) ∧
    ((∀ G M r : ℝ, 0 < G → 0 < M → horizonIso G M < r →
        let N := lapseIso G M r
        let N' := lapseIso' G M r
        let N'' := lapseIso'' G M r
        let B := rulerIso G M r
        let B' := rulerIso' G M r
        let B'' := rulerIso'' G M r
        einsteinTT_iso N N' N'' B B' B'' r = 0 ∧
        einsteinRR_iso N N' N'' B B' B'' r = 0 ∧
        einsteinThTh_iso N N' N'' B B' B'' r = 0 ∧
        (∀ th : ℝ, Real.sin th ≠ 0 →
          let gam := gammaIso4 N N' B B' r th
          let dgam := dgammaIso4 N N' N'' B B' B'' r th
          let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensor4 gam dgam)
          let Rscal := ricciScalar4 (gIso4Inv N B r th) Rmat
          ∀ mu nu : Fin 4, einsteinTensor4 (gIso4 N B r th) Rmat Rscal mu nu = 0) ∧
        arealRadiusIso G M (horizonIso G M) = horizonAreal G M ∧
        (4 * G * M / (2 * horizonIso G M + G * M) ^ 2) / rulerIso G M (horizonIso G M) =
          surfaceGravitySchw G M) ∧
      (∀ G M r : ℝ, 0 < G → 0 < M → G * M < r →
        einsteinTT_iso (N_cand1 G M r) (N_cand1' G M r) (N_cand1'' G M r) 1 0 0 r = 0 ∧
        0 < einsteinRR_iso (N_cand1 G M r) (N_cand1' G M r) (N_cand1'' G M r) 1 0 0 r ∧
        0 < einsteinTT_iso (N_cand1 G M r) (N_cand1' G M r) (N_cand1'' G M r)
          (B_cand2 G M r) (B_cand2' G M r) (B_cand2'' G M r) r ∧
        0 < einsteinRR_iso (N_cand1 G M r) (N_cand1' G M r) (N_cand1'' G M r)
          (B_cand2 G M r) (B_cand2' G M r) (B_cand2'' G M r) r)) ∧
    ((deriv g00IsoU 0 = 2 ∧ deriv^[2] g00IsoU 0 = -4 ∧
        deriv gijIsoU 0 = 2 ∧ deriv cLocIsoU 0 = -2) ∧
      (perihelionFactor 1 1 = 1 ∧
        perihelionFactor 0 (1 / 2) = 1 / 2 ∧
        perihelionFactor 1 (1 / 2) = 7 / 6) ∧
      (etaNordtvedt ppnGR = 0 ∧ ppnGravitomagCoeff ppnGR = -4) ∧
      (∀ (U : ℝ) (w : Fin 3 → ℝ) (i : Fin 3),
        ((L1Boost4 w)ᵀ * gStaticPPN4 1 U * L1Boost4 w) 0 (Fin.succ i) =
          ppnGravitomagCoeff ppnGR * U * w i) ∧
      (ppnGravitomagCoeff ppnStaticNoFlow = 0 ∧
        ppnStaticNoFlow.alpha1 = -8 ∧
        etaNordtvedt ppnStaticNoFlow = 8)) := by
  have h1 := E1HarmonicBudget_FCC12_And_IsotropicSchwarzschildUniqueness
  have h2 := StaticSphericalEinsteinTensor_VacuumZero_SharpContrast_And_WeakFieldPoisson
  have h3 := PostNewtonianParameters_EddingtonRobertson_WillNordtvedt_And_BoostedFlow
  obtain ⟨⟨h1_alg, h1_ground, h1_link⟩, ⟨_, h1_fcc⟩, _⟩ := h1
  obtain ⟨_, h2_schw, ⟨h2_c1, h2_c2⟩, _⟩ := h2
  obtain ⟨⟨_, _, h3_derivs, _⟩, ⟨_, _, h3_peri⟩, ⟨h3_gr, h3_boost, _, h3_noflow⟩⟩ := h3
  obtain ⟨hp1, hp2, hp3, _⟩ := h3_peri
  obtain ⟨heta_gr, hgm_gr, _⟩ := h3_gr
  obtain ⟨hnf1, hnf2, hnf3, _⟩ := h3_noflow
  refine ⟨⟨fun u => ?_, h1_ground.1, fun G M r hG hM hr => ?_, fun c => ?_⟩,
    ⟨fun G M r hG hM hr => ?_, fun G M r hG hM hr => ?_⟩,
    ⟨h3_derivs, ⟨hp1, hp2, hp3⟩, ⟨heta_gr, hgm_gr⟩,
      fun U w i => (h3_boost 1 U w i).2.2.1, ⟨hnf1, hnf2, hnf3⟩⟩⟩
  · have hu := h1_alg u
    exact ⟨hu.1, hu.2.1, hu.2.2.1⟩
  · obtain ⟨_, _, _, hlapse_schw, he1A, he1O, _⟩ := h1_link G M r hG hM hr
    exact ⟨he1A, he1O, hlapse_schw⟩
  · obtain ⟨_, hlap_x, ⟨hlap_psi0, hlap_chi0⟩, _⟩ := h1_fcc c
    exact ⟨hlap_x, hlap_psi0, hlap_chi0⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hG00, hG11, hG22, hGmat, _, _, hR_hor, hkappa⟩ :=
      h2_schw G M r hG hM hr
    exact ⟨hG00, hG11, hG22, hGmat, hR_hor, hkappa⟩
  · obtain ⟨_, _, hc1_00, _, hc1_11, _⟩ := h2_c1 G M r hG hM hr
    obtain ⟨_, _, _, hc2_00, _, hc2_11, _⟩ := h2_c2 G M r hG hM hr
    exact ⟨hc1_00, hc1_11, hc2_00, hc2_11⟩

#print axioms E1HarmonicBudget_FCC12_And_IsotropicSchwarzschildUniqueness
#print axioms StaticSphericalEinsteinTensor_VacuumZero_SharpContrast_And_WeakFieldPoisson
#print axioms PostNewtonianParameters_EddingtonRobertson_WillNordtvedt_And_BoostedFlow

end Reached.SchwarzschildAndEinstein

#print axioms Reached.SchwarzschildAndEinstein.SchwarzschildAndEinstein_E1HarmonicFCC12_VacuumGmunuZero_And_PPNParameters
