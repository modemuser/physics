import Mathlib
import Reached.SchwarzschildAndEinstein
import Reached.NewtonAndRedshift
import Physics.SpaceTime.WebBoostAndDwell

/-!
# Horizon Inversion, `E_1` 3-State Lattice Turnaround, and Lichnerowicz `psi^5` Fold

**Records:** CRY-180, CRY-451
**Shows:**
- **`EinsteinRosen_IsotropicInversion_Throat_Isometry_And_BoundedCurvature` (`CRY-180` continuum sheet):**
- Isotropic inversion duality `invIso G M r = (horizonIso G M)^2 / r` (`r -> (G M / 2)^2 / r`): exact involution mapping `(0, r_H)` (the second asymptotically flat exterior sheet, where `R > 2 G M` and `g_{tt} = -lapseIso^2 < 0`) bijectively onto `(r_H, +infty)` (sub-throat / exterior sheet bijection) with unique fixed.
- Exact areal invariance `arealRadiusIso G M (invIso G M r) = arealRadiusIso G M r`, strict minimal-throat bound `horizonAreal G M <= arealRadiusIso G M r` with equality iff `r = horizonIso G M` (hence `R = 0` never occurs on the `r > 0` isotropic sheet).
- Exact 4D metric isometry across the throat: `lapseIso` flips sign while `lapseIso^2` is invariant, and `rulerIso` transforms with the exact Jacobian `(r_H / r)^2` (`g_{rr}(r*) (dr*)^2 = g_{rr}(r) dr^2`).
- Globally bounded Kretschmann curvature `0 < kretschmannSchw G M (arealRadiusIso G M r) <= 3 / (4 * (G * M)^4)` with exact peak at the throat `r = horizonIso G M`, contrasting directly with the classical `R -> 0+` blow-up `Tendsto (kretschmannSchw G M) (nhdsWithin 0 (Set.Ioi 0)) atTop`.
**Does not show:**
- The `r > 0` isotropic Einstein-Rosen chart covers only the two static vacuum exterior sheets (`R >= 2 G M`, `g_{tt} < 0` away from `r_H`) joined at the throat, omitting both the classical Schwarzschild interior region `0 < R < 2 G M` (and `R -> 0+` singularity) and dynamical gravitational collapse inside a star;.
- Lean proves ONLY the uniform-`N` Bloch eigenvalues, non-existence of real `k` in `(r_H, rTurnIso)`, flat-space (`N = 1, mu = 0`) `Hsin_8d` squared dispersion, standalone trigonometric derivative identities for `N^2 sin^2(k/2)` and `N^2 sin^2 k`, and the decoupled `xFreeze` exponential formula.
- The Lichnerowicz `psi^5` fold threshold `cCritFCC12` substitutes the periodic zero-mean origin value `green0FCC 0` (without the Madelung continuum shift `c_M / 12`) into the 1-variable single-site algebraic equation `psi = 1 + c * g0 * psi^5`; solving the full `864`-site `lapFCC` PDE, extended `R_src > 0` sources, and.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/Horizon Inversion And Lattice Turnaround, Reached/QuaternionicE1GravityAndHorizonWalk, Reached/SingularitiesFCC12LichnerowiczAndDynamical4DEinstein,.
**Rests on:** none (mathematics only)
-/

namespace Reached.HorizonInversionAndLatticeTurnaround

open Physics.SpaceTime Physics.Particles

open Matrix BigOperators Filter Topology Set
open Reached.SchwarzschildAndEinstein
  (lapseIso rulerIso arealRadiusIso horizonIso horizonAreal
   lapseIso_pos arealRadiusIso_at_horizon lapseIso_sq_eq_areal)
open Reached.NewtonAndRedshift (green0FCC greenDenom green0Nat)
open Physics.SpaceTime.WebBoostAndDwell

/-! ## §1. Exact Einstein-Rosen Isotropic Inversion Duality (`CRY-180`) -/

/-- Einstein-Rosen isotropic radial inversion map `r ↦ (G * M / 2)^2 / r` across the
horizon throat `r_H = horizonIso G M`. -/
noncomputable def invIso (G M r : ℝ) : ℝ :=
  (horizonIso G M) ^ 2 / r

/-- Schwarzschild Kretschmann curvature scalar `K = 48 (G M)^2 / R^6` in terms of the areal
radius `R`. -/
noncomputable def kretschmannSchw (G M R : ℝ) : ℝ :=
  48 * (G * M) ^ 2 / R ^ 6

private lemma horizonIso_pos {G M : ℝ} (hG : 0 < G) (hM : 0 < M) :
    0 < horizonIso G M := by
  simp only [horizonIso]
  positivity

private lemma arealRadiusIso_sub_horizonAreal (G M r : ℝ) (hr : r ≠ 0) :
    arealRadiusIso G M r - horizonAreal G M = (r - horizonIso G M) ^ 2 / r := by
  simp only [arealRadiusIso, horizonAreal, horizonIso]
  field_simp [hr]
  ring

/-- **Theorem 1 (`CRY-180` Einstein-Rosen duality):** Exact involution and sub-throat/exterior
sheet bijection (`(0, r_H) <-> (r_H, +infty)`, where `(0, r_H)` is the second asymptotically flat
exterior sheet with `R > 2 G M` and `g_{tt} < 0`) of `invIso`, minimal areal throat `R >= 2 G M`
(zero `R = 0` singularity on `r > 0`), exact 4D isotropic metric isometry (`lapseIso` sign flip,
`lapseIso^2` invariance, `rulerIso` radial pullback, `arealRadiusIso` invariance), and globally
bounded Kretschmann scalar `<= 3 / (4 (G M)^4)` contrasting with the classical `R -> 0+`
divergence. -/
theorem EinsteinRosen_IsotropicInversion_Throat_Isometry_And_BoundedCurvature :
    ∀ G M : ℝ, 0 < G → 0 < M →
      (∀ r : ℝ, 0 < r →
        0 < invIso G M r ∧
        invIso G M (invIso G M r) = r ∧
        (invIso G M r = r ↔ r = horizonIso G M) ∧
        (r < horizonIso G M ↔ horizonIso G M < invIso G M r) ∧
        (horizonIso G M < r ↔ invIso G M r < horizonIso G M) ∧
        arealRadiusIso G M (invIso G M r) = arealRadiusIso G M r ∧
        horizonAreal G M ≤ arealRadiusIso G M r ∧
        0 < arealRadiusIso G M r ∧
        (arealRadiusIso G M r = horizonAreal G M ↔ r = horizonIso G M) ∧
        lapseIso G M (invIso G M r) = -lapseIso G M r ∧
        lapseIso G M (invIso G M r) ^ 2 = lapseIso G M r ^ 2 ∧
        lapseIso G M r ^ 2 = 1 - 2 * G * M / arealRadiusIso G M r ∧
        HasDerivAt (invIso G M) (-(horizonIso G M) ^ 2 / r ^ 2) r ∧
        rulerIso G M (invIso G M r) * ((horizonIso G M) ^ 2 / r ^ 2) = rulerIso G M r ∧
        rulerIso G M (invIso G M r) ^ 2 * (-(horizonIso G M) ^ 2 / r ^ 2) ^ 2 =
          rulerIso G M r ^ 2 ∧
        0 < kretschmannSchw G M (arealRadiusIso G M r) ∧
        kretschmannSchw G M (arealRadiusIso G M r) =
          kretschmannSchw G M (arealRadiusIso G M (invIso G M r)) ∧
        kretschmannSchw G M (arealRadiusIso G M r) ≤ 3 / (4 * (G * M) ^ 4) ∧
        (kretschmannSchw G M (arealRadiusIso G M r) = 3 / (4 * (G * M) ^ 4) ↔
          r = horizonIso G M)) ∧
      (arealRadiusIso G M (horizonIso G M) = horizonAreal G M ∧
        lapseIso G M (horizonIso G M) = 0 ∧
        kretschmannSchw G M (arealRadiusIso G M (horizonIso G M)) = 3 / (4 * (G * M) ^ 4)) ∧
      Tendsto (kretschmannSchw G M) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  intro G M hG hM
  have hrH_pos : 0 < horizonIso G M := horizonIso_pos hG hM
  have hHA_pos : 0 < horizonAreal G M := by simp only [horizonAreal]; positivity
  have hK_max_eq : 3 / (4 * (G * M) ^ 4) = 48 * (G * M) ^ 2 / (horizonAreal G M) ^ 6 := by
    simp only [horizonAreal]
    field_simp [hG.ne', hM.ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hinv_pos : 0 < invIso G M r := by
      unfold invIso
      exact div_pos (sq_pos_of_pos hrH_pos) hr
    have hinv_inv : invIso G M (invIso G M r) = r := by
      unfold invIso
      field_simp [hr.ne', hrH_pos.ne']
    have hfix : invIso G M r = r ↔ r = horizonIso G M := by
      unfold invIso
      rw [div_eq_iff hr.ne']
      constructor <;> intro h
      · nlinarith [hr, hrH_pos]
      · rw [h]; ring
    have hbij1 : r < horizonIso G M ↔ horizonIso G M < invIso G M r := by
      unfold invIso
      rw [lt_div_iff₀ hr]
      constructor <;> intro h <;> nlinarith [hr, hrH_pos]
    have hbij2 : horizonIso G M < r ↔ invIso G M r < horizonIso G M := by
      unfold invIso
      rw [div_lt_iff₀ hr]
      constructor <;> intro h <;> nlinarith [hr, hrH_pos]
    have hR_inv : arealRadiusIso G M (invIso G M r) = arealRadiusIso G M r := by
      simp only [invIso, arealRadiusIso, horizonIso]
      field_simp [hr.ne', hG.ne', hM.ne']
      ring
    have hR_ge : horizonAreal G M ≤ arealRadiusIso G M r := by
      have hsub := arealRadiusIso_sub_horizonAreal G M r hr.ne'
      have hsq : 0 ≤ (r - horizonIso G M) ^ 2 / r := div_nonneg (sq_nonneg _) hr.le
      linarith
    have hR_pos : 0 < arealRadiusIso G M r := lt_of_lt_of_le hHA_pos hR_ge
    have hR_eq_iff : arealRadiusIso G M r = horizonAreal G M ↔ r = horizonIso G M := by
      constructor
      · intro h
        have hsub := arealRadiusIso_sub_horizonAreal G M r hr.ne'
        rw [h, sub_self] at hsub
        have hnum : (r - horizonIso G M) ^ 2 = 0 := by
          by_contra hne
          have hpos : 0 < (r - horizonIso G M) ^ 2 / r := by positivity
          linarith
        have hdiff : r - horizonIso G M = 0 := sq_eq_zero_iff.mp hnum
        linarith
      · intro h
        rw [h, arealRadiusIso_at_horizon G M hG hM]
    have hlapse_flip : lapseIso G M (invIso G M r) = -lapseIso G M r := by
      simp only [invIso, lapseIso, horizonIso]
      have hd1 : 1 + G * M / (2 * r) ≠ 0 := by positivity
      have hd2 : 1 + G * M / (2 * ((G * M / 2) ^ 2 / r)) ≠ 0 := by positivity
      field_simp [hr.ne', hG.ne', hM.ne', hd1, hd2]
      ring
    have hlapse_sq_inv : lapseIso G M (invIso G M r) ^ 2 = lapseIso G M r ^ 2 := by
      rw [hlapse_flip, neg_sq]
    have hlapse_sq_areal : lapseIso G M r ^ 2 = 1 - 2 * G * M / arealRadiusIso G M r :=
      lapseIso_sq_eq_areal hG hM hr
    have hderiv_inv : HasDerivAt (invIso G M) (-(horizonIso G M) ^ 2 / r ^ 2) r := by
      have hid : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
      have h := (hasDerivAt_const r ((horizonIso G M) ^ 2)).fun_div hid hr.ne'
      have hfun : (fun x : ℝ => (horizonIso G M) ^ 2 / x) = invIso G M := rfl
      rw [hfun] at h
      refine h.congr_deriv ?_
      ring
    have hruler1 : rulerIso G M (invIso G M r) * ((horizonIso G M) ^ 2 / r ^ 2) = rulerIso G M r := by
      simp only [invIso, rulerIso, horizonIso]
      field_simp [hr.ne', hG.ne', hM.ne']
      ring
    have hruler2 :
        rulerIso G M (invIso G M r) ^ 2 * (-(horizonIso G M) ^ 2 / r ^ 2) ^ 2 =
          rulerIso G M r ^ 2 := by
      calc rulerIso G M (invIso G M r) ^ 2 * (-(horizonIso G M) ^ 2 / r ^ 2) ^ 2
          = (rulerIso G M (invIso G M r) * ((horizonIso G M) ^ 2 / r ^ 2)) ^ 2 := by ring
        _ = rulerIso G M r ^ 2 := by rw [hruler1]
    have hK_pos : 0 < kretschmannSchw G M (arealRadiusIso G M r) := by
      unfold kretschmannSchw
      exact div_pos (by positivity) (pow_pos hR_pos 6)
    have hK_inv :
        kretschmannSchw G M (arealRadiusIso G M r) =
          kretschmannSchw G M (arealRadiusIso G M (invIso G M r)) := by
      rw [hR_inv]
    have hK_le : kretschmannSchw G M (arealRadiusIso G M r) ≤ 3 / (4 * (G * M) ^ 4) := by
      rw [hK_max_eq]
      unfold kretschmannSchw
      have hpow : horizonAreal G M ^ 6 ≤ arealRadiusIso G M r ^ 6 :=
        pow_le_pow_left₀ hHA_pos.le hR_ge 6
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hHA_pos 6) hpow
    have hK_eq_iff :
        kretschmannSchw G M (arealRadiusIso G M r) = 3 / (4 * (G * M) ^ 4) ↔
          r = horizonIso G M := by
      rw [← hR_eq_iff, hK_max_eq]
      unfold kretschmannSchw
      constructor
      · intro h
        have hgm2 : 48 * (G * M) ^ 2 ≠ 0 := by positivity
        have hpow_eq : arealRadiusIso G M r ^ 6 = horizonAreal G M ^ 6 := by
          have hcross :
              48 * (G * M) ^ 2 * horizonAreal G M ^ 6 =
                48 * (G * M) ^ 2 * arealRadiusIso G M r ^ 6 := by
            field_simp [(pow_pos hR_pos 6).ne', (pow_pos hHA_pos 6).ne'] at h
            exact congrArg (fun t => 48 * (G * M) ^ 2 * t) h
          have hcancel := mul_left_cancel₀ hgm2 hcross
          exact hcancel.symm
        set R := arealRadiusIso G M r
        set A := horizonAreal G M
        have hfac :
            R ^ 6 - A ^ 6 =
              (R - A) * (R ^ 5 + R ^ 4 * A + R ^ 3 * A ^ 2 + R ^ 2 * A ^ 3 + R * A ^ 4 + A ^ 5) := by
          ring
        have hsum_pos :
            0 < R ^ 5 + R ^ 4 * A + R ^ 3 * A ^ 2 + R ^ 2 * A ^ 3 + R * A ^ 4 + A ^ 5 := by
          positivity
        have hzero : R ^ 6 - A ^ 6 = 0 := sub_eq_zero.mpr hpow_eq
        rw [hfac] at hzero
        rcases mul_eq_zero.mp hzero with hRA | hbad
        · exact sub_eq_zero.mp hRA
        · exact absurd hbad hsum_pos.ne'
      · intro hR
        rw [hR]
    exact ⟨hinv_pos, hinv_inv, hfix, hbij1, hbij2, hR_inv, hR_ge, hR_pos, hR_eq_iff,
      hlapse_flip, hlapse_sq_inv, hlapse_sq_areal, hderiv_inv, hruler1, hruler2,
      hK_pos, hK_inv, hK_le, hK_eq_iff⟩
  · refine ⟨arealRadiusIso_at_horizon G M hG hM, ?_, ?_⟩
    · simp only [lapseIso, horizonIso]
      have hd : 1 + G * M / (2 * (G * M / 2)) ≠ 0 := by positivity
      field_simp [hG.ne', hM.ne', hd]
      ring
    · rw [arealRadiusIso_at_horizon G M hG hM, hK_max_eq]
      unfold kretschmannSchw
      rfl
  · rw [Filter.tendsto_atTop]
    intro B
    set K : ℝ := max B 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hBK : B ≤ K := le_max_left B 1
    set c : ℝ := 48 * (G * M) ^ 2
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    set δ : ℝ := min 1 (c / K)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc_pos hK_pos)
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with R ⟨hR0, hRδ⟩
    have hR1 : R < 1 := lt_of_lt_of_le hRδ (min_le_left _ _)
    have hRc : R < c / K := lt_of_lt_of_le hRδ (min_le_right _ _)
    have hR6_le_R : R ^ 6 ≤ R := by
      have hR5 : R ^ 5 ≤ 1 := pow_le_one₀ hR0.le hR1.le
      calc R ^ 6 = R * R ^ 5 := by ring
        _ ≤ R * 1 := mul_le_mul_of_nonneg_left hR5 hR0.le
        _ = R := mul_one R
    have hR6_lt : R ^ 6 < c / K := lt_of_le_of_lt hR6_le_R hRc
    have hR6_pos : 0 < R ^ 6 := pow_pos hR0 6
    have hK_lt : K < c / R ^ 6 := by
      rw [lt_div_iff₀ hR6_pos]
      have h1 : R ^ 6 * K < (c / K) * K := mul_lt_mul_of_pos_right hR6_lt hK_pos
      rw [div_mul_cancel₀ c hK_pos.ne'] at h1
      linarith
    have hK_le : B ≤ kretschmannSchw G M R := by
      unfold kretschmannSchw
      change B ≤ c / R ^ 6
      linarith
    exact hK_le

/-! ## §2. Clean-Crystal 1D `E_1` 3-State Unitary Walk & Horizon Turnaround (`CRY-180`) -/

/-- Exact symmetric real orthogonal `3 x 3` `E_1` coin matrix `C(N)` with `cos(theta/2) = N`
and `sin(theta/2) = sqrt(1 - N^2)` (`|N| <= 1`). At `N = 1` it is `diag(1, -1, 1)` (free
right/left movers plus flipped dwell mode); at `N = 0` it is pure mirror reflection
`[[0,0,1],[0,1,0],[1,0,0]]`. -/
noncomputable def coinE1 (N : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := Real.sqrt (1 - N ^ 2)
  !![N ^ 2, Real.sqrt 2 * N * s, 1 - N ^ 2;
     Real.sqrt 2 * N * s, 1 - 2 * N ^ 2, -Real.sqrt 2 * N * s;
     1 - N ^ 2, -Real.sqrt 2 * N * s, N ^ 2]

/-- Complexified `3 x 3` `E_1` coin matrix. -/
noncomputable def coinE1C (N : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (coinE1 N).map Complex.ofReal

/-- Diagonal 1-hop Bloch shift matrix `diag(e^{i k}, 1, e^{-i k})` on the 3-state walk space. -/
noncomputable def shiftDiag3 (k : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![Complex.exp (Complex.I * (k : ℂ)), 1, Complex.exp (-Complex.I * (k : ℂ))]

/-- One-step Bloch evolution operator `U(N, k) = S(k) C(N)` of the 1D `E_1` 3-state walk. -/
noncomputable def U_walk3 (N k : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  shiftDiag3 k * coinE1C N

/-- Exact isotropic turnaround radius `r_turn = r_H (1 + eta) / (1 - eta)` where the local
lapse equals `eta = |sin(E/2)|`. -/
noncomputable def rTurnIso (G M eta : ℝ) : ℝ :=
  horizonIso G M * (1 + eta) / (1 - eta)

/-- Near-horizon exponential freezing trajectory `x(t) = x_H + (x_0 - x_H) e^{-kappa t}`. -/
noncomputable def xFreeze (x0 xH kappa t : ℝ) : ℝ :=
  xH + (x0 - xH) * Real.exp (-kappa * t)

/-- Finite coordinate time `(1 / kappa) log((x_0 - x_H) / (r_turn - x_H))` required for the
exponentially slowing trajectory to reach the discrete turnaround radius `r_turn > x_H`. -/
noncomputable def tTurnFreeze (x0 xH kappa rTurn : ℝ) : ℝ :=
  (1 / kappa) * Real.log ((x0 - xH) / (rTurn - xH))

private lemma exp_I_mul_add_neg (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ)) =
      2 * (Real.cos x : ℂ) := by
  have hx1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  have hx2 : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  apply Complex.ext
  · simp only [Complex.add_re, hx1, hx2, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [Complex.add_im, hx1, hx2, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    ring

private lemma exp_I_mul_inv (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ)) = 1 := by
  rw [← Complex.exp_add, show Complex.I * (x : ℂ) + -Complex.I * (x : ℂ) = 0 by ring,
    Complex.exp_zero]

private lemma exp_neg_I_mul_mul (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (x : ℂ)) = 1 := by
  rw [mul_comm]
  exact exp_I_mul_inv x

private lemma star_exp_I_mul (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma star_exp_neg_I_mul (x : ℝ) :
    star (Complex.exp (-Complex.I * (x : ℂ))) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma one_sub_cos_eq_two_sin_sq_half (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have hx : x = 2 * (x / 2) := by ring
  conv_lhs => rw [hx, Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq (x / 2)]

private lemma walk3_det_poly (a b z z_inv cosk lam : ℂ)
    (hb : b ^ 2 = 2 * a * (1 - a)) (hz : z * z_inv = 1) (hzc : z + z_inv = 2 * cosk) :
    (z * a - lam) * ((1 - 2 * a - lam) * (z_inv * a - lam) - (-b) * (-z_inv * b)) -
      (z * b) * (b * (z_inv * a - lam) - (-b) * (z_inv * (1 - a))) +
      (z * (1 - a)) * (b * (-z_inv * b) - (1 - 2 * a - lam) * (z_inv * (1 - a))) =
      -(lam + 1) * (lam ^ 2 - 2 * (1 - a * (1 - cosk)) * lam + 1) := by
  linear_combination
    (-2 * z * z_inv + lam * (z + z_inv)) * hb +
    (-1 + (1 - 2 * a) * lam) * hz +
    (a * lam * (1 + lam)) * hzc

private lemma star_conjTranspose_mulVec_dot_3 (A : Matrix (Fin 3) (Fin 3) ℂ) (φ w : Fin 3 → ℂ) :
    star φ ⬝ᵥ (A *ᵥ w) = star (Aᴴ *ᵥ φ) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma coinE1_symm (N : ℝ) : (coinE1 N)ᵀ = coinE1 N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coinE1]

private lemma coinE1_sq {N : ℝ} (hN : |N| ≤ 1) :
    coinE1 N * coinE1 N = 1 := by
  have hN2 : N ^ 2 ≤ 1 := by nlinarith [abs_le.mp hN]
  have hs2 : Real.sqrt (1 - N ^ 2) ^ 2 = 1 - N ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hN2)
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coinE1, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    (ring_nf <;> simp only [hr2, hs2] <;> ring)

private lemma walk3_charpoly {N k : ℝ} (hN : |N| ≤ 1) (lam : ℂ) :
    Matrix.det (U_walk3 N k - lam • 1) =
      -(lam + 1) * (lam ^ 2 - 2 * ((1 - N ^ 2 * (1 - Real.cos k) : ℝ) : ℂ) * lam + 1) := by
  have hN2 : N ^ 2 ≤ 1 := by nlinarith [abs_le.mp hN]
  have hs2 : Real.sqrt (1 - N ^ 2) ^ 2 = 1 - N ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hN2)
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set s : ℝ := Real.sqrt (1 - N ^ 2)
  set a : ℂ := ((N ^ 2 : ℝ) : ℂ)
  set b : ℂ := ((Real.sqrt 2 * N * s : ℝ) : ℂ)
  set z : ℂ := Complex.exp (Complex.I * (k : ℂ))
  set z_inv : ℂ := Complex.exp (-Complex.I * (k : ℂ))
  have hb_real : (Real.sqrt 2 * N * s) ^ 2 = 2 * N ^ 2 * (1 - N ^ 2) := by
    dsimp only [s]
    rw [mul_pow, mul_pow, hr2, hs2]
  have hb : b ^ 2 = 2 * a * (1 - a) := by
    dsimp only [a, b]
    exact_mod_cast hb_real
  have hz : z * z_inv = 1 := exp_I_mul_inv k
  have hzc : z + z_inv = 2 * (Real.cos k : ℂ) := exp_I_mul_add_neg k
  have hpoly := walk3_det_poly a b z z_inv (Real.cos k : ℂ) lam hb hz hzc
  have hdet_eq :
      Matrix.det (U_walk3 N k - lam • 1) =
        (z * a - lam) * ((1 - 2 * a - lam) * (z_inv * a - lam) - (-b) * (-z_inv * b)) -
          (z * b) * (b * (z_inv * a - lam) - (-b) * (z_inv * (1 - a))) +
          (z * (1 - a)) * (b * (-z_inv * b) - (1 - 2 * a - lam) * (z_inv * (1 - a))) := by
    rw [Matrix.det_fin_three]
    have h00 : (U_walk3 N k - lam • 1) 0 0 = z * a - lam := by
      dsimp only [a, z]; simp [U_walk3, shiftDiag3, coinE1C, coinE1, Matrix.mul_apply, Fin.sum_univ_three]
    have h01 : (U_walk3 N k - lam • 1) 0 1 = z * b := by
      dsimp only [b, s, z]; simp [U_walk3, shiftDiag3, coinE1C, coinE1, Matrix.mul_apply, Fin.sum_univ_three]
    have h02 : (U_walk3 N k - lam • 1) 0 2 = z * (1 - a) := by
      dsimp only [a, z]; simp [U_walk3, shiftDiag3, coinE1C, coinE1, Matrix.mul_apply, Fin.sum_univ_three]
    have h10 : (U_walk3 N k - lam • 1) 1 0 = b := by
      dsimp only [b, s]; simp [U_walk3, shiftDiag3, coinE1C, coinE1, Matrix.mul_apply, Fin.sum_univ_three]
    have h11 : (U_walk3 N k - lam • 1) 1 1 = 1 - 2 * a - lam := by
      dsimp only [a]; simp [U_walk3, shiftDiag3, coinE1C, coinE1, Matrix.mul_apply, Fin.sum_univ_three]
    have h12 : (U_walk3 N k - lam • 1) 1 2 = -b := by
      dsimp only [b, s]; simp [U_walk3, shiftDiag3, coinE1C, coinE1, Matrix.mul_apply, Fin.sum_univ_three]
    have h20 : (U_walk3 N k - lam • 1) 2 0 = z_inv * (1 - a) := by
      dsimp only [a, z_inv]; simp [U_walk3, shiftDiag3, coinE1C, coinE1, Matrix.mul_apply, Fin.sum_univ_three]
    have h21 : (U_walk3 N k - lam • 1) 2 1 = -z_inv * b := by
      dsimp only [b, s, z_inv]; simp [U_walk3, shiftDiag3, coinE1C, coinE1, Matrix.mul_apply, Fin.sum_univ_three]
    have h22 : (U_walk3 N k - lam • 1) 2 2 = z_inv * a - lam := by
      dsimp only [a, z_inv]; simp [U_walk3, shiftDiag3, coinE1C, coinE1, Matrix.mul_apply, Fin.sum_univ_three]
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    ring
  rw [hdet_eq, hpoly]
  have ha_cast : ((1 - N ^ 2 * (1 - Real.cos k) : ℝ) : ℂ) = 1 - a * (1 - (Real.cos k : ℂ)) := by
    dsimp only [a]
    push_cast
    ring
  rw [← ha_cast]

/-- **Theorem 2 (`CRY-180` discrete 1D `E_1` 3-state walk & uniform-`N` bandwidth obstruction):**
1. Exact orthogonality of `coinE1 N` (`|N| <= 1`) and exact unitarity & `l^2` norm preservation
   of `U_walk3 N k = shiftDiag3 k * coinE1C N`.
2. Exact uniform-`N` characteristic polynomial factorization giving flat band `exp(I * E) = -1` and
   doubler-free Bloch dispersion `sin^2(E/2) = N^2 * sin^2(k/2)` (`|sin(E/2)| = |N| * |sin(k/2)| <= |N|`),
   with no `E = 0` doubler at `k = pi` when `N != 0`.
3. Exact static-coordinate horizon UV bandwidth bound: for `0 < |sin(E/2)| < 1`, the turning
   radius `rTurnIso G M |sin(E/2)|` lies strictly outside `horizonIso G M`, `lapseIso` reaches
   `|sin(E/2)|` at `rTurnIso`, and no real Bloch wavevector `k` solves the uniform-`N` dispersion
   at `N = lapseIso G M r` in `(r_H, rTurnIso)`.
4. Standalone dispersion-derivative symmetries and flat-space contrast: `d(N^2 sin^2(k/2))/dk`
   vanishes at `k = +-pi` with `k -> -k` reflection symmetry (in the subluminal turning regime
   `0 < |N| < 1` the true `dE/dk` vanishes smoothly at `k = +-pi`, whereas at `|N| = 1` the band
   touches `E = pi` linearly with `|dE/dk| = 1`); flat-space (`N = 1, mu = 0`)
   `WebBoostAndDwell.Hsin_8d` exhibits `sin^2 k • 1` dispersion, standalone uncoupled `N^2 sin^2 k`
   has derivative `0` at `k = pi / 2` and `k -> pi - k` symmetry, and `rTurnIso G M (sin E)` is
   strictly larger than `rTurnIso G M (sin(E/2))` for `0 < E < pi / 2`.
5. Uncoupled near-horizon exponential freezing formula `xFreeze` (`e^{-kappa t}`), reaching any
   `r_turn > x_H` in finite coordinate time `tTurnFreeze`. (Inhomogeneous `x`-dependent wavepacket
   propagation and dynamical Bloch/doubler reflection are not formalized here.) -/
theorem E1Walk3_Unitarity_BlochDispersion_And_HorizonTurnaround :
    (∀ N k : ℝ, |N| ≤ 1 →
      (coinE1 N)ᵀ = coinE1 N ∧
      (coinE1 N)ᵀ * coinE1 N = 1 ∧
      coinE1 N * (coinE1 N)ᵀ = 1 ∧
      (coinE1 N).det = -1 ∧
      (U_walk3 N k)ᴴ * U_walk3 N k = 1 ∧
      U_walk3 N k * (U_walk3 N k)ᴴ = 1 ∧
      (∀ v : Fin 3 → ℂ, ∑ i : Fin 3, ‖(U_walk3 N k *ᵥ v) i‖ ^ 2 = ∑ i : Fin 3, ‖v i‖ ^ 2)) ∧
    (∀ N k E : ℝ, |N| ≤ 1 →
      (∀ lam : ℂ,
        Matrix.det (U_walk3 N k - lam • 1) =
          -(lam + 1) * (lam ^ 2 - 2 * ((1 - N ^ 2 * (1 - Real.cos k) : ℝ) : ℂ) * lam + 1)) ∧
      (Matrix.det (U_walk3 N k - Complex.exp (Complex.I * (E : ℂ)) • 1) = 0 ↔
        Complex.exp (Complex.I * (E : ℂ)) = -1 ∨ Real.cos E = 1 - N ^ 2 * (1 - Real.cos k)) ∧
      (Real.cos E = 1 - N ^ 2 * (1 - Real.cos k) ↔
        Real.sin (E / 2) ^ 2 = N ^ 2 * Real.sin (k / 2) ^ 2) ∧
      (|Real.sin (E / 2)| < 1 →
        (Matrix.det (U_walk3 N k - Complex.exp (Complex.I * (E : ℂ)) • 1) = 0 ↔
          Real.sin (E / 2) ^ 2 = N ^ 2 * Real.sin (k / 2) ^ 2)) ∧
      (Real.sin (E / 2) ^ 2 = N ^ 2 * Real.sin (k / 2) ^ 2 →
        |Real.sin (E / 2)| = |N| * |Real.sin (k / 2)| ∧ |Real.sin (E / 2)| ≤ |N|) ∧
      (N ≠ 0 → Matrix.det (U_walk3 N Real.pi - (1 : ℂ) • 1) ≠ 0)) ∧
    (∀ G M E : ℝ, 0 < G → 0 < M → 0 < |Real.sin (E / 2)| → |Real.sin (E / 2)| < 1 →
      let eta := |Real.sin (E / 2)|
      let rT := rTurnIso G M eta
      horizonIso G M < rT ∧
      lapseIso G M rT = eta ∧
      Real.sin (E / 2) ^ 2 = lapseIso G M rT ^ 2 * Real.sin (Real.pi / 2) ^ 2 ∧
      (∀ r : ℝ, horizonIso G M < r → r < rT →
        0 < lapseIso G M r ∧
        lapseIso G M r < eta ∧
        (∀ k : ℝ, Real.sin (E / 2) ^ 2 ≠ lapseIso G M r ^ 2 * Real.sin (k / 2) ^ 2) ∧
        (∀ k : ℝ, Matrix.det (U_walk3 (lapseIso G M r) k - Complex.exp (Complex.I * (E : ℂ)) • 1) ≠ 0))) ∧
    ((∀ N k : ℝ,
        HasDerivAt (fun x : ℝ => N ^ 2 * Real.sin (x / 2) ^ 2) ((1 / 2 : ℝ) * N ^ 2 * Real.sin k) k ∧
        (1 / 2 : ℝ) * N ^ 2 * Real.sin Real.pi = 0 ∧
        (1 / 2 : ℝ) * N ^ 2 * Real.sin (-Real.pi) = 0 ∧
        N ^ 2 * Real.sin ((-k) / 2) ^ 2 = N ^ 2 * Real.sin (k / 2) ^ 2 ∧
        (1 / 2 : ℝ) * N ^ 2 * Real.sin (-k) = -((1 / 2 : ℝ) * N ^ 2 * Real.sin k)) ∧
      (∀ k : ℝ,
        Hsin_8d k 0 0 0 ^ 2 = ((Real.sin k ^ 2 : ℝ) : ℂ) • 1 ∧
        Hsin_8d Real.pi 0 0 0 ^ 2 = 0 ∧
        Hsin_8d (Real.pi - k) 0 0 0 ^ 2 = Hsin_8d k 0 0 0 ^ 2) ∧
      (∀ N k : ℝ,
        HasDerivAt (fun x : ℝ => N ^ 2 * Real.sin x ^ 2) (N ^ 2 * Real.sin (2 * k)) k ∧
        N ^ 2 * Real.sin (2 * (Real.pi / 2)) = 0 ∧
        Real.sin (Real.pi - k) ^ 2 = Real.sin k ^ 2 ∧
        N ^ 2 * Real.sin (2 * (Real.pi - k)) = -(N ^ 2 * Real.sin (2 * k))) ∧
      (∀ G M E : ℝ, 0 < G → 0 < M → 0 < E → E < Real.pi / 2 →
        horizonIso G M < rTurnIso G M (Real.sin (E / 2)) ∧
        rTurnIso G M (Real.sin (E / 2)) < rTurnIso G M (Real.sin E))) ∧
    (∀ x0 xH kappa t rTurn : ℝ, 0 < kappa → xH < x0 →
      HasDerivAt (xFreeze x0 xH kappa) (-kappa * (xFreeze x0 xH kappa t - xH)) t ∧
      xH < xFreeze x0 xH kappa t ∧
      Tendsto (xFreeze x0 xH kappa) atTop (nhds xH) ∧
      (xH < rTurn → rTurn < x0 →
        0 < tTurnFreeze x0 xH kappa rTurn ∧
        xFreeze x0 xH kappa (tTurnFreeze x0 xH kappa rTurn) = rTurn)) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro N k hN
    have hsymm := coinE1_symm N
    have hcsq := coinE1_sq hN
    have hN2 : N ^ 2 ≤ 1 := by nlinarith [abs_le.mp hN]
    have hs2 : Real.sqrt (1 - N ^ 2) ^ 2 = 1 - N ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hN2)
    have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdet : (coinE1 N).det = -1 := by
      rw [Matrix.det_fin_three]
      simp only [coinE1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring_nf
      simp only [hr2, hs2]
      ring
    have hS_l : (shiftDiag3 k)ᴴ * shiftDiag3 k = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [shiftDiag3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
          Matrix.one_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
          map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I] <;>
        (ring_nf <;> simp)
    have hS_r : shiftDiag3 k * (shiftDiag3 k)ᴴ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [shiftDiag3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
          Matrix.one_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
          map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I] <;>
        (ring_nf <;> simp)
    have hC_herm : (coinE1C N)ᴴ = coinE1C N := by
      ext i j
      have hsymm_ij : coinE1 N j i = coinE1 N i j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm i) j
      simp [coinE1C, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal, hsymm_ij]
    have hC_sq : coinE1C N * coinE1C N = 1 := by
      ext i j
      have hmul_ij :
          (coinE1C N * coinE1C N) i j = (((coinE1 N * coinE1 N) i j : ℝ) : ℂ) := by
        simp [coinE1C, Matrix.mul_apply, Fin.sum_univ_three, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [hmul_ij, hcsq]
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
    have hU_l : (U_walk3 N k)ᴴ * U_walk3 N k = 1 := by
      unfold U_walk3
      rw [Matrix.conjTranspose_mul, hC_herm, mul_assoc (coinE1C N), ← mul_assoc (shiftDiag3 k)ᴴ,
        hS_l, one_mul, hC_sq]
    have hU_r : U_walk3 N k * (U_walk3 N k)ᴴ = 1 := by
      unfold U_walk3
      rw [Matrix.conjTranspose_mul, hC_herm, mul_assoc (shiftDiag3 k), ← mul_assoc (coinE1C N),
        hC_sq, one_mul, hS_r]
    have hnorm : ∀ v : Fin 3 → ℂ, ∑ i : Fin 3, ‖(U_walk3 N k *ᵥ v) i‖ ^ 2 = ∑ i : Fin 3, ‖v i‖ ^ 2 := by
      intro v
      apply Complex.ofReal_injective
      have lhs_eq : ((∑ i : Fin 3, ‖(U_walk3 N k *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) =
          star (U_walk3 N k *ᵥ v) ⬝ᵥ (U_walk3 N k *ᵥ v) := by
        simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          dotProduct, Pi.star_apply, Complex.star_def]
      have rhs_eq : ((∑ i : Fin 3, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
        simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          dotProduct, Pi.star_apply, Complex.star_def]
      rw [lhs_eq, rhs_eq, star_conjTranspose_mulVec_dot_3, Matrix.mulVec_mulVec, hU_l, Matrix.one_mulVec]
    refine ⟨hsymm, ?_, ?_, hdet, hU_l, hU_r, hnorm⟩
    · rw [hsymm]; exact hcsq
    · rw [hsymm]; exact hcsq
  · intro N k E hN
    have hchar := walk3_charpoly (k := k) hN
    have hhalf_iff :
        Real.cos E = 1 - N ^ 2 * (1 - Real.cos k) ↔
          Real.sin (E / 2) ^ 2 = N ^ 2 * Real.sin (k / 2) ^ 2 := by
      have hE := one_sub_cos_eq_two_sin_sq_half E
      have hk := one_sub_cos_eq_two_sin_sq_half k
      constructor <;> intro h
      · calc Real.sin (E / 2) ^ 2 = (1 - Real.cos E) / 2 := by linarith
          _ = (1 - (1 - N ^ 2 * (1 - Real.cos k))) / 2 := by rw [h]
          _ = N ^ 2 * ((1 - Real.cos k) / 2) := by ring
          _ = N ^ 2 * Real.sin (k / 2) ^ 2 := by rw [hk]; ring
      · calc Real.cos E = 1 - 2 * Real.sin (E / 2) ^ 2 := by linarith
          _ = 1 - 2 * (N ^ 2 * Real.sin (k / 2) ^ 2) := by rw [h]
          _ = 1 - N ^ 2 * (2 * Real.sin (k / 2) ^ 2) := by ring
          _ = 1 - N ^ 2 * (1 - Real.cos k) := by rw [← hk]
    have hquad_iff : ∀ c : ℝ,
        Complex.exp (Complex.I * (E : ℂ)) ^ 2 - 2 * (c : ℂ) * Complex.exp (Complex.I * (E : ℂ)) + 1 = 0 ↔
          Real.cos E = c := by
      intro c
      set w : ℂ := Complex.exp (Complex.I * (E : ℂ))
      set w_inv : ℂ := Complex.exp (-Complex.I * (E : ℂ))
      have hw1 : w * w_inv = 1 := exp_I_mul_inv E
      have hwc : w + w_inv = 2 * (Real.cos E : ℂ) := exp_I_mul_add_neg E
      have hfac : w ^ 2 - 2 * (c : ℂ) * w + 1 = 2 * w * ((Real.cos E : ℂ) - (c : ℂ)) := by
        linear_combination -1 * hw1 + w * hwc
      rw [hfac]
      have hw0 : (2 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
      rw [mul_eq_zero, or_iff_right hw0, sub_eq_zero]
      exact Complex.ofReal_inj
    have hdet_iff :
        Matrix.det (U_walk3 N k - Complex.exp (Complex.I * (E : ℂ)) • 1) = 0 ↔
          Complex.exp (Complex.I * (E : ℂ)) = -1 ∨ Real.cos E = 1 - N ^ 2 * (1 - Real.cos k) := by
      rw [hchar (Complex.exp (Complex.I * (E : ℂ))), mul_eq_zero, neg_eq_zero, add_eq_zero_iff_eq_neg,
        hquad_iff (1 - N ^ 2 * (1 - Real.cos k))]
    have hopen_iff :
        |Real.sin (E / 2)| < 1 →
          (Matrix.det (U_walk3 N k - Complex.exp (Complex.I * (E : ℂ)) • 1) = 0 ↔
            Real.sin (E / 2) ^ 2 = N ^ 2 * Real.sin (k / 2) ^ 2) := by
      intro hlt
      have hnot : Complex.exp (Complex.I * (E : ℂ)) ≠ -1 := by
        intro hneg
        have hre : (Complex.exp ((E : ℂ) * Complex.I)).re = (-1 : ℂ).re := by
          rw [← mul_comm Complex.I (E : ℂ), hneg]
        rw [Complex.exp_ofReal_mul_I_re] at hre
        have hcos : Real.cos E = -1 := by simpa using hre
        have hsq : Real.sin (E / 2) ^ 2 = 1 := by
          linarith [one_sub_cos_eq_two_sin_sq_half E]
        have habs : |Real.sin (E / 2)| = 1 := by
          rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_one]
        linarith
      rw [hdet_iff, or_iff_right hnot, hhalf_iff]
    have hband :
        Real.sin (E / 2) ^ 2 = N ^ 2 * Real.sin (k / 2) ^ 2 →
          |Real.sin (E / 2)| = |N| * |Real.sin (k / 2)| ∧ |Real.sin (E / 2)| ≤ |N| := by
      intro hsq
      have habs : |Real.sin (E / 2)| = |N| * |Real.sin (k / 2)| := by
        calc |Real.sin (E / 2)| = Real.sqrt (Real.sin (E / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ = Real.sqrt ((N * Real.sin (k / 2)) ^ 2) := by rw [hsq]; ring_nf
          _ = |N * Real.sin (k / 2)| := Real.sqrt_sq_eq_abs _
          _ = |N| * |Real.sin (k / 2)| := abs_mul N _
      have hle : |Real.sin (E / 2)| ≤ |N| := by
        rw [habs]
        calc |N| * |Real.sin (k / 2)| ≤ |N| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ = |N| := mul_one _
      exact ⟨habs, hle⟩
    have hnodoubler : N ≠ 0 → Matrix.det (U_walk3 N Real.pi - (1 : ℂ) • 1) ≠ 0 := by
      intro hN0
      have hpi_det := walk3_charpoly hN (k := Real.pi) (1 : ℂ)
      rw [hpi_det, Real.cos_pi]
      have hval :
          -((1 : ℂ) + 1) * ((1 : ℂ) ^ 2 - 2 * ((1 - N ^ 2 * (1 - -1) : ℝ) : ℂ) * 1 + 1) =
            -8 * ((N ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hval]
      intro hzero
      rcases mul_eq_zero.mp hzero with h8 | hN2_zero
      · norm_num at h8
      · have hN2R : N ^ 2 = 0 := Complex.ofReal_eq_zero.mp hN2_zero
        exact hN0 (sq_eq_zero_iff.mp hN2R)
    exact ⟨hchar, hdet_iff, hhalf_iff, hopen_iff, hband, hnodoubler⟩
  · intro G M E hG hM hE_pos hE_lt1
    set eta : ℝ := |Real.sin (E / 2)|
    set rT : ℝ := rTurnIso G M eta
    have hrH_pos : 0 < horizonIso G M := horizonIso_pos hG hM
    have h1m_pos : 0 < 1 - eta := sub_pos.mpr hE_lt1
    have h1p_pos : 0 < 1 + eta := by linarith
    have hrH_lt_rT : horizonIso G M < rT := by
      dsimp only [rT]
      unfold rTurnIso
      rw [mul_div_assoc, lt_mul_iff_one_lt_right hrH_pos, one_lt_div h1m_pos]
      linarith
    have hlapse_rT : lapseIso G M rT = eta := by
      dsimp only [rT]
      unfold rTurnIso lapseIso horizonIso
      have hden1 : 1 + G * M / (2 * (G * M / 2 * (1 + eta) / (1 - eta))) ≠ 0 := by
        have hpos_den : 0 < G * M / 2 * (1 + eta) / (1 - eta) := by positivity
        positivity
      field_simp [hG.ne', hM.ne', h1m_pos.ne', h1p_pos.ne', hden1]
      ring
    have hmatch_rT : Real.sin (E / 2) ^ 2 = lapseIso G M rT ^ 2 * Real.sin (Real.pi / 2) ^ 2 := by
      rw [hlapse_rT, Real.sin_pi_div_two, one_pow, mul_one]
      exact (sq_abs (Real.sin (E / 2))).symm
    refine ⟨hrH_lt_rT, hlapse_rT, hmatch_rT, ?_⟩
    intro r hr_gt hr_lt
    have hrH_lt' : G * M / 2 < r := hr_gt
    have hl_pos : 0 < lapseIso G M r := lapseIso_pos hG hM hrH_lt'
    have hr_pos : 0 < r := lt_trans hrH_pos hr_gt
    have hl_lt_eta : lapseIso G M r < eta := by
      rw [← hlapse_rT]
      simp only [lapseIso]
      have hden_r : 0 < r + G * M / 2 := by positivity
      have hl_rw : ∀ x : ℝ, 0 < x → (1 - G * M / (2 * x)) / (1 + G * M / (2 * x)) =
          1 - G * M / (x + G * M / 2) := fun x hx => by
        have hx1 : 1 + G * M / (2 * x) ≠ 0 := by positivity
        have hx2 : x + G * M / 2 ≠ 0 := by positivity
        field_simp [hx.ne', hx1, hx2]
        ring
      rw [hl_rw r hr_pos, hl_rw rT (lt_trans hr_pos hr_lt)]
      have hdiv_lt : G * M / (rT + G * M / 2) < G * M / (r + G * M / 2) :=
        div_lt_div_of_pos_left (mul_pos hG hM) hden_r (by linarith)
      linarith
    have hl_abs : |lapseIso G M r| ≤ 1 := by
      rw [abs_of_pos hl_pos]
      linarith
    have hno_k : ∀ k : ℝ, Real.sin (E / 2) ^ 2 ≠ lapseIso G M r ^ 2 * Real.sin (k / 2) ^ 2 := by
      intro k hk
      have hle : |Real.sin (E / 2)| ≤ |lapseIso G M r| := by
        calc |Real.sin (E / 2)| = Real.sqrt (Real.sin (E / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ = Real.sqrt ((lapseIso G M r * Real.sin (k / 2)) ^ 2) := by rw [hk]; ring_nf
          _ = |lapseIso G M r| * |Real.sin (k / 2)| := by rw [Real.sqrt_sq_eq_abs, abs_mul]
          _ ≤ |lapseIso G M r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ = |lapseIso G M r| := mul_one _
      rw [abs_of_pos hl_pos] at hle
      change eta ≤ lapseIso G M r at hle
      linarith
    have hno_det : ∀ k : ℝ,
        Matrix.det (U_walk3 (lapseIso G M r) k - Complex.exp (Complex.I * (E : ℂ)) • 1) ≠ 0 := by
      intro k hdet0
      have hchar := walk3_charpoly hl_abs (k := k) (Complex.exp (Complex.I * (E : ℂ)))
      rw [hchar, mul_eq_zero, neg_eq_zero, add_eq_zero_iff_eq_neg] at hdet0
      rcases hdet0 with hneg | hquad
      · have hre : (Complex.exp ((E : ℂ) * Complex.I)).re = (-1 : ℂ).re := by
          rw [← mul_comm Complex.I (E : ℂ), hneg]
        rw [Complex.exp_ofReal_mul_I_re] at hre
        have hcos : Real.cos E = -1 := by simpa using hre
        have hsq : Real.sin (E / 2) ^ 2 = 1 := by linarith [one_sub_cos_eq_two_sin_sq_half E]
        have habs : |Real.sin (E / 2)| = 1 := by rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_one]
        linarith
      · set w : ℂ := Complex.exp (Complex.I * (E : ℂ))
        set w_inv : ℂ := Complex.exp (-Complex.I * (E : ℂ))
        have hw1 : w * w_inv = 1 := exp_I_mul_inv E
        have hwc : w + w_inv = 2 * (Real.cos E : ℂ) := exp_I_mul_add_neg E
        have hfac :
            w ^ 2 - 2 * ((1 - lapseIso G M r ^ 2 * (1 - Real.cos k) : ℝ) : ℂ) * w + 1 =
              2 * w * ((Real.cos E : ℂ) - ((1 - lapseIso G M r ^ 2 * (1 - Real.cos k) : ℝ) : ℂ)) := by
          linear_combination -1 * hw1 + w * hwc
        rw [hfac, mul_eq_zero] at hquad
        have hw0 : (2 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
        rcases hquad with h2w | hdiff
        · exact hw0 h2w
        · have hcos_eq : Real.cos E = 1 - lapseIso G M r ^ 2 * (1 - Real.cos k) :=
            Complex.ofReal_inj.mp (sub_eq_zero.mp hdiff)
          have hsin_eq : Real.sin (E / 2) ^ 2 = lapseIso G M r ^ 2 * Real.sin (k / 2) ^ 2 := by
            have hE := one_sub_cos_eq_two_sin_sq_half E
            have hk := one_sub_cos_eq_two_sin_sq_half k
            calc Real.sin (E / 2) ^ 2 = (1 - Real.cos E) / 2 := by linarith
              _ = (1 - (1 - lapseIso G M r ^ 2 * (1 - Real.cos k))) / 2 := by rw [hcos_eq]
              _ = lapseIso G M r ^ 2 * ((1 - Real.cos k) / 2) := by ring
              _ = lapseIso G M r ^ 2 * Real.sin (k / 2) ^ 2 := by rw [hk]; ring
          exact hno_k k hsin_eq
    exact ⟨hl_pos, hl_lt_eta, hno_k, hno_det⟩
  · intro N k
    have hid : HasDerivAt (fun x : ℝ => x) 1 k := hasDerivAt_id k
    have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) k := by
      simpa using hid.div_const 2
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (k / 2) * (1 / 2)) k :=
      hhalf.sin
    have hpow :
        HasDerivAt (fun x : ℝ => Real.sin (x / 2) ^ 2)
          (2 * Real.sin (k / 2) ^ (2 - 1) * (Real.cos (k / 2) * (1 / 2))) k :=
      hsin.fun_pow 2
    have hmul := hpow.const_mul (N ^ 2)
    have hderiv :
        HasDerivAt (fun x : ℝ => N ^ 2 * Real.sin (x / 2) ^ 2)
          ((1 / 2 : ℝ) * N ^ 2 * Real.sin k) k := by
      refine hmul.congr_deriv ?_
      have h2m : 2 * Real.sin (k / 2) * Real.cos (k / 2) = Real.sin k := by
        simpa [show 2 * (k / 2) = k by ring] using (Real.sin_two_mul (k / 2)).symm
      calc N ^ 2 * (2 * Real.sin (k / 2) ^ (2 - 1) * (Real.cos (k / 2) * (1 / 2)))
          = (1 / 2 : ℝ) * N ^ 2 * (2 * Real.sin (k / 2) * Real.cos (k / 2)) := by ring
        _ = (1 / 2 : ℝ) * N ^ 2 * Real.sin k := by rw [h2m]
    refine ⟨hderiv, ?_, ?_, ?_, ?_⟩
    · simp [Real.sin_pi]
    · simp [Real.sin_neg, Real.sin_pi]
    · rw [show (-k) / 2 = -(k / 2) by ring, Real.sin_neg, neg_sq]
    · rw [Real.sin_neg]; ring
  · intro k
    have hD := (DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2 k 0 0 0).2.2.2.1
    have hsq : Hsin_8d k 0 0 0 ^ 2 = ((Real.sin k ^ 2 : ℝ) : ℂ) • 1 := by
      simpa [Real.cos_zero, Real.sin_zero] using hD
    refine ⟨hsq, ?_, ?_⟩
    · have hDpi := (DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2 Real.pi 0 0 0).2.2.2.1
      simpa [Real.cos_zero, Real.sin_zero, Real.sin_pi] using hDpi
    · have hD2 := (DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2 (Real.pi - k) 0 0 0).2.2.2.1
      have hsq2 : Hsin_8d (Real.pi - k) 0 0 0 ^ 2 = ((Real.sin (Real.pi - k) ^ 2 : ℝ) : ℂ) • 1 := by
        simpa [Real.cos_zero, Real.sin_zero] using hD2
      rw [hsq2, hsq, Real.sin_pi_sub]
  · intro N k
    have hid : HasDerivAt (fun x : ℝ => x) 1 k := hasDerivAt_id k
    have hsin := hid.sin
    have hpow := hsin.fun_pow 2
    have hmul := hpow.const_mul (N ^ 2)
    have hderiv :
        HasDerivAt (fun x : ℝ => N ^ 2 * Real.sin x ^ 2) (N ^ 2 * Real.sin (2 * k)) k := by
      refine hmul.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      first | rw [Real.sin_two_mul] | (rw [Real.sin_two_mul]; ring)
    refine ⟨hderiv, ?_, ?_, ?_⟩
    · rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, mul_zero]
    · rw [Real.sin_pi_sub]
    · rw [show 2 * (Real.pi - k) = 2 * Real.pi - 2 * k by ring,
        Real.sin_sub, Real.sin_two_mul Real.pi, Real.cos_two_mul Real.pi]
      simp only [Real.sin_pi, Real.cos_pi]
      ring
  · intro G M E hG hM hE0 hEpi2
    have hrH_pos : 0 < horizonIso G M := horizonIso_pos hG hM
    have hE_half_pos : 0 < Real.sin (E / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hcosE_pos : 0 < Real.cos E :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hEpi2⟩
    have hcos_half_pos : 0 < Real.cos (E / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_half_gt : (1 / 2 : ℝ) < Real.cos (E / 2) := by
      have h2 : Real.cos E = 2 * Real.cos (E / 2) ^ 2 - 1 := by
        simpa [show 2 * (E / 2) = E by ring] using Real.cos_two_mul (E / 2)
      have hsq_gt : (1 / 4 : ℝ) < Real.cos (E / 2) ^ 2 := by linarith
      nlinarith
    have hsin_lt : Real.sin (E / 2) < Real.sin E := by
      have h2s : Real.sin E = 2 * Real.sin (E / 2) * Real.cos (E / 2) := by
        simpa [show 2 * (E / 2) = E by ring] using Real.sin_two_mul (E / 2)
      rw [h2s]
      nlinarith
    have hsin_lt1 : Real.sin E < 1 := by
      have hsc := Real.sin_sq_add_cos_sq E
      have hsinE_pos : 0 < Real.sin E := Real.sin_pos_of_pos_of_lt_pi hE0 (by linarith [Real.pi_pos])
      nlinarith [sq_pos_of_pos hcosE_pos]
    have h1ma_pos : 0 < 1 - Real.sin (E / 2) := by linarith
    have h1mb_pos : 0 < 1 - Real.sin E := by linarith
    refine ⟨?_, ?_⟩
    · unfold rTurnIso
      rw [mul_div_assoc, lt_mul_iff_one_lt_right hrH_pos, one_lt_div h1ma_pos]
      linarith
    · unfold rTurnIso
      rw [mul_div_assoc, mul_div_assoc]
      apply mul_lt_mul_of_pos_left _ hrH_pos
      rw [div_lt_div_iff₀ h1ma_pos h1mb_pos]
      linarith
  · intro x0 xH kappa t rTurn hkappa hx0
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h1 : HasDerivAt (fun s : ℝ => -kappa * s) (-kappa) t := by
      simpa using hid.const_mul (-kappa)
    have h2 : HasDerivAt (fun s : ℝ => (x0 - xH) * Real.exp (-kappa * s))
        (-kappa * ((x0 - xH) * Real.exp (-kappa * t))) t := by
      refine (h1.exp.const_mul (x0 - xH)).congr_deriv ?_
      ring
    have h3 : HasDerivAt (xFreeze x0 xH kappa) (-kappa * (xFreeze x0 xH kappa t - xH)) t := by
      refine (h2.const_add xH).congr_deriv ?_
      unfold xFreeze
      ring
    have hgt : xH < xFreeze x0 xH kappa t := by
      unfold xFreeze
      have hmul : 0 < (x0 - xH) * Real.exp (-kappa * t) :=
        mul_pos (sub_pos.mpr hx0) (Real.exp_pos _)
      linarith
    have hlim : Tendsto (xFreeze x0 xH kappa) atTop (nhds xH) := by
      have hm : Tendsto (fun s : ℝ => kappa * s) atTop atTop := tendsto_id.const_mul_atTop hkappa
      have hexp0 : Tendsto (fun s : ℝ => Real.exp (-kappa * s)) atTop (nhds 0) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hm).congr fun s => by
          dsimp only [Function.comp_apply]
          congr 1
          ring
      have hsum := tendsto_const_nhds (x := xH) |>.add (tendsto_const_nhds (x := x0 - xH) |>.mul hexp0)
      rw [mul_zero, add_zero] at hsum
      exact hsum
    refine ⟨h3, hgt, hlim, ?_⟩
    intro hr1 hr2
    have hr_pos : 0 < rTurn - xH := sub_pos.mpr hr1
    have hx_pos : 0 < x0 - xH := sub_pos.mpr hx0
    have hq_gt1 : 1 < (x0 - xH) / (rTurn - xH) := (one_lt_div hr_pos).mpr (by linarith)
    have hlog_pos : 0 < Real.log ((x0 - xH) / (rTurn - xH)) := Real.log_pos hq_gt1
    have ht_pos : 0 < tTurnFreeze x0 xH kappa rTurn := by
      unfold tTurnFreeze
      exact mul_pos (one_div_pos.mpr hkappa) hlog_pos
    have hval : xFreeze x0 xH kappa (tTurnFreeze x0 xH kappa rTurn) = rTurn := by
      unfold xFreeze tTurnFreeze
      have harg_eq :
          -kappa * ((1 / kappa) * Real.log ((x0 - xH) / (rTurn - xH))) =
            -Real.log ((x0 - xH) / (rTurn - xH)) := by
        field_simp [hkappa.ne']
      rw [harg_eq, Real.exp_neg, Real.exp_log (div_pos hx_pos hr_pos), inv_div]
      field_simp [hx_pos.ne']
      ring
    exact ⟨ht_pos, hval⟩

/-! ## §3. Exact Discrete Lichnerowicz `psi^5` Fold Bifurcation (`CRY-180`) -/

/-- Single-site Lichnerowicz `p = 5` fold function `(psi - 1) / psi^5 = c * g_0`. -/
noncomputable def lich5 (psi : ℝ) : ℝ :=
  (psi - 1) / psi ^ 5

/-- Single-site Lichnerowicz `p = -7` function `(psi - 1) * psi^7 = c * g_0`. -/
def lichNeg7 (psi : ℝ) : ℝ :=
  (psi - 1) * psi ^ 7

/-- Critical single-site `FCC12` coupling `(256 / 3125) / green0FCC 0` where the `psi^5`
fold bifurcation occurs at `psi = 5 / 4 < 2`. -/
noncomputable def cCritFCC12 : ℝ :=
  (256 / 3125 : ℝ) / green0FCC 0

private lemma green0Nat_zero_val :
    green0Nat 0 0 0 = (106067118693367229 : ℤ) := by
  rfl

private lemma green0FCC_zero_val :
    green0FCC 0 = (106067118693367229 : ℝ) / (86145268976807040 : ℝ) := by
  unfold green0FCC greenDenom
  have h0 : ((0 : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12).1 0).val = 0 ∧
      ((0 : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12).1 1).val = 0 ∧
      ((0 : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12).1 2).val = 0 :=
    ⟨rfl, rfl, rfl⟩
  rw [h0.1, h0.2.1, h0.2.2, green0Nat_zero_val]
  norm_num

private lemma green0FCC_zero_pos : 0 < green0FCC 0 := by
  rw [green0FCC_zero_val]
  norm_num

/-- **Theorem 3 (`CRY-180` discrete Lichnerowicz fold vs `p = -7` monotonicity):**
1. `lich5` has derivative `(5 - 4 * psi) / psi^6` and attains its exact maximum
   `256 / 3125` on `(0, +infty)` uniquely at `psi = 5 / 4 < 2` (before horizon formation `psi = 2`;
   for `psi < 0`, `lich5` is unbounded above, e.g. `lich5(-1) = 2`).
2. For any `g0 > 0` and `c > (256 / 3125) / g0`, the single-site `FCC` Lichnerowicz equation
   `psi = 1 + c * g0 * psi^5` has NO positive solution `psi > 0`, whereas for `0 < c < (256 / 3125) / g0`
   both a physical branch `psi in [1, 5/4)` and an unstable fold branch `psi > 5/4` exist.
3. By contrast, `lichNeg7` (`p = -7`) is strictly increasing on `[1, +infty)` with `Tendsto atTop atTop`,
   yielding a unique `psi >= 1` solving `psi = 1 + c * g0 / psi^7` (`psi^(-7 : Z)`) for EVERY `c >= 0`.
4. Instantiates the 1-variable scalar equation directly on `864`-site `FCC12` using the periodic
   zero-mean origin value `g0 = green0FCC 0` (`cCritFCC12`, without Madelung shift `c_M / 12`). -/
theorem LichnerowiczPsi5_FoldBifurcation_FCC12_And_Neg7Monotonicity :
    (∀ psi : ℝ, psi ≠ 0 → HasDerivAt lich5 ((5 - 4 * psi) / psi ^ 6) psi) ∧
    (lich5 (5 / 4) = 256 / 3125 ∧
      (5 - 4 * (5 / 4 : ℝ)) / (5 / 4 : ℝ) ^ 6 = 0 ∧
      (5 / 4 : ℝ) < 2) ∧
    (∀ psi : ℝ, 0 < psi →
      lich5 psi ≤ 256 / 3125 ∧ (lich5 psi = 256 / 3125 ↔ psi = 5 / 4)) ∧
    (∀ g0 c : ℝ, 0 < g0 →
      (c > (256 / 3125 : ℝ) / g0 → ¬ ∃ psi : ℝ, 0 < psi ∧ psi = 1 + c * g0 * psi ^ 5) ∧
      (0 ≤ c → c < (256 / 3125 : ℝ) / g0 →
        ∃ psi : ℝ, 1 ≤ psi ∧ psi < 5 / 4 ∧ psi = 1 + c * g0 * psi ^ 5) ∧
      (0 < c → c < (256 / 3125 : ℝ) / g0 →
        ∃ psi : ℝ, 5 / 4 < psi ∧ psi = 1 + c * g0 * psi ^ 5)) ∧
    ((∀ psi : ℝ, HasDerivAt lichNeg7 (8 * psi ^ 7 - 7 * psi ^ 6) psi) ∧
      StrictMonoOn lichNeg7 (Set.Ici 1) ∧
      lichNeg7 1 = 0 ∧
      Tendsto lichNeg7 atTop atTop ∧
      (∀ psi : ℝ, psi ≠ 0 → (psi : ℝ) ^ (-7 : ℤ) = 1 / psi ^ 7) ∧
      (∀ g0 c : ℝ, 0 < g0 → 0 ≤ c →
        ∃! psi : ℝ, 1 ≤ psi ∧ psi = 1 + c * g0 / psi ^ 7)) ∧
    (green0FCC 0 = (106067118693367229 : ℝ) / (86145268976807040 : ℝ) ∧
      0 < green0FCC 0 ∧
      0 < cCritFCC12 ∧
      (∀ c : ℝ, c > cCritFCC12 →
        ¬ ∃ psi : ℝ, 0 < psi ∧ psi = 1 + c * green0FCC 0 * psi ^ 5) ∧
      (∀ c : ℝ, 0 ≤ c → c < cCritFCC12 →
        ∃ psi : ℝ, 1 ≤ psi ∧ psi < 5 / 4 ∧ psi = 1 + c * green0FCC 0 * psi ^ 5) ∧
      (∀ c : ℝ, 0 ≤ c →
        ∃! psi : ℝ, 1 ≤ psi ∧ psi = 1 + c * green0FCC 0 / psi ^ 7)) := by
  have hderiv5 : ∀ psi : ℝ, psi ≠ 0 → HasDerivAt lich5 ((5 - 4 * psi) / psi ^ 6) psi := by
    intro psi hpsi
    have hid : HasDerivAt (fun x : ℝ => x) 1 psi := hasDerivAt_id psi
    have hq := (hid.sub_const 1).fun_div (hid.fun_pow 5) (pow_ne_zero 5 hpsi)
    have hfun : (fun x : ℝ => (x - 1) / x ^ 5) = lich5 := rfl
    rw [hfun] at hq
    refine hq.congr_deriv ?_
    field_simp [hpsi]
    ring
  have hcrit5 : lich5 (5 / 4) = 256 / 3125 ∧
      (5 - 4 * (5 / 4 : ℝ)) / (5 / 4 : ℝ) ^ 6 = 0 ∧ (5 / 4 : ℝ) < 2 := by
    refine ⟨?_, by norm_num, by norm_num⟩
    unfold lich5
    norm_num
  have hmax5 : ∀ psi : ℝ, 0 < psi →
      lich5 psi ≤ 256 / 3125 ∧ (lich5 psi = 256 / 3125 ↔ psi = 5 / 4) := by
    intro psi hpsi
    have hpoly :
        (256 / 3125 : ℝ) * psi ^ 5 - (psi - 1) =
          (4 * psi - 5) ^ 2 * (16 * psi ^ 3 + 40 * psi ^ 2 + 75 * psi + 125) / 3125 := by
      ring
    have hcub : 0 < 16 * psi ^ 3 + 40 * psi ^ 2 + 75 * psi + 125 := by positivity
    have hnum_nonneg : 0 ≤ (256 / 3125 : ℝ) * psi ^ 5 - (psi - 1) := by
      rw [hpoly]
      exact div_nonneg (mul_nonneg (sq_nonneg _) hcub.le) (by norm_num)
    have hp5 : 0 < psi ^ 5 := pow_pos hpsi 5
    have hle : lich5 psi ≤ 256 / 3125 := by
      unfold lich5
      rw [div_le_iff₀ hp5]
      linarith
    have heq : lich5 psi = 256 / 3125 ↔ psi = 5 / 4 := by
      constructor
      · intro h
        unfold lich5 at h
        rw [div_eq_iff hp5.ne'] at h
        have hzero : (256 / 3125 : ℝ) * psi ^ 5 - (psi - 1) = 0 := by linarith
        rw [hpoly, div_eq_zero_iff] at hzero
        rcases hzero with hmul | hbad
        · rcases mul_eq_zero.mp hmul with hsq0 | hcub0
          · have h4 : 4 * psi - 5 = 0 := sq_eq_zero_iff.mp hsq0
            linarith
          · exact absurd hcub0 hcub.ne'
        · norm_num at hbad
      · intro h
        rw [h]
        exact hcrit5.1
    exact ⟨hle, heq⟩
  have hfold5 : ∀ g0 c : ℝ, 0 < g0 →
      (c > (256 / 3125 : ℝ) / g0 → ¬ ∃ psi : ℝ, 0 < psi ∧ psi = 1 + c * g0 * psi ^ 5) ∧
      (0 ≤ c → c < (256 / 3125 : ℝ) / g0 →
        ∃ psi : ℝ, 1 ≤ psi ∧ psi < 5 / 4 ∧ psi = 1 + c * g0 * psi ^ 5) ∧
      (0 < c → c < (256 / 3125 : ℝ) / g0 →
        ∃ psi : ℝ, 5 / 4 < psi ∧ psi = 1 + c * g0 * psi ^ 5) := by
    intro g0 c hg0
    refine ⟨?_, ?_, ?_⟩
    · intro hc ⟨psi, hpsi, hsol⟩
      have hp5 : 0 < psi ^ 5 := pow_pos hpsi 5
      have hlich : lich5 psi = c * g0 := by
        unfold lich5
        rw [div_eq_iff hp5.ne']
        linarith
      have hle := (hmax5 psi hpsi).1
      have hgt : (256 / 3125 : ℝ) < c * g0 := (div_lt_iff₀ hg0).mp hc
      linarith
    · intro hc0 hclt
      have hcg_nonneg : 0 ≤ c * g0 := mul_nonneg hc0 hg0.le
      have hcg_lt : c * g0 < 256 / 3125 := (lt_div_iff₀ hg0).mp hclt
      have hcont : ContinuousOn lich5 (Set.Icc (1 : ℝ) (5 / 4)) := by
        refine ContinuousOn.div (continuous_id.sub continuous_const).continuousOn
          (continuous_pow 5).continuousOn ?_
        intro x hx
        exact pow_ne_zero 5 (by linarith [hx.1])
      have hl1 : lich5 1 = 0 := by unfold lich5; norm_num
      have hmem : c * g0 ∈ Set.Icc (lich5 1) (lich5 (5 / 4)) := by
        rw [hl1, hcrit5.1]
        exact ⟨hcg_nonneg, hcg_lt.le⟩
      obtain ⟨psi, hpsi, hval⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 5 / 4) hcont hmem
      have hne : psi ≠ 5 / 4 := by
        intro h54
        rw [h54, hcrit5.1] at hval
        linarith
      have hlt : psi < 5 / 4 := lt_of_le_of_ne hpsi.2 hne
      have hsol : psi = 1 + c * g0 * psi ^ 5 := by
        have hp5 : psi ^ 5 ≠ 0 := pow_ne_zero 5 (by linarith [hpsi.1])
        unfold lich5 at hval
        rw [div_eq_iff hp5] at hval
        linarith
      exact ⟨psi, hpsi.1, hlt, hsol⟩
    · intro hc_pos hclt
      set y : ℝ := c * g0
      have hy_pos : 0 < y := mul_pos hc_pos hg0
      have hy_lt : y < 256 / 3125 := (lt_div_iff₀ hg0).mp hclt
      set b : ℝ := max 2 (2 / y)
      have hb2 : 2 ≤ b := le_max_left _ _
      have hby : 2 / y ≤ b := le_max_right _ _
      have hb_pos : 0 < b := by linarith
      have hb54 : (5 / 4 : ℝ) ≤ b := by linarith
      have hb3 : 8 ≤ b ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) hb2 3
      have hb4 : 16 / y ≤ b ^ 4 := by
        have hmul := mul_le_mul hby hb3 (by norm_num) (by positivity)
        calc 16 / y = (2 / y) * 8 := by ring
          _ ≤ b * b ^ 3 := hmul
          _ = b ^ 4 := by ring
      have hb_lich_lt : lich5 b < y := by
        unfold lich5
        have h1 : (b - 1) / b ^ 5 < b / b ^ 5 :=
          div_lt_div_of_pos_right (by linarith) (pow_pos hb_pos 5)
        have h2 : b / b ^ 5 = 1 / b ^ 4 := by field_simp [hb_pos.ne']
        have h3 : 1 / b ^ 4 < y := by
          rw [div_lt_iff₀ (pow_pos hb_pos 4)]
          have h16 : 1 < (16 / y) * y := by
            rw [div_mul_cancel₀ 16 hy_pos.ne']
            norm_num
          have hmul : (16 / y) * y ≤ b ^ 4 * y := mul_le_mul_of_nonneg_right hb4 hy_pos.le
          linarith
        linarith
      have hcont : ContinuousOn (fun x : ℝ => -lich5 x) (Set.Icc (5 / 4) b) := by
        refine ContinuousOn.neg (ContinuousOn.div (continuous_id.sub continuous_const).continuousOn
          (continuous_pow 5).continuousOn ?_)
        intro x hx
        exact pow_ne_zero 5 (by linarith [hx.1])
      have hmem : -y ∈ Set.Icc (-lich5 (5 / 4)) (-lich5 b) := by
        rw [hcrit5.1]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨psi, hpsi, hval⟩ := intermediate_value_Icc hb54 hcont hmem
      have hlich : lich5 psi = y := by linarith
      have hne : psi ≠ 5 / 4 := by
        intro h54
        rw [h54, hcrit5.1] at hlich
        linarith
      have hgt : 5 / 4 < psi := lt_of_le_of_ne hpsi.1 hne.symm
      have hsol : psi = 1 + c * g0 * psi ^ 5 := by
        have hp5 : psi ^ 5 ≠ 0 := pow_ne_zero 5 (by linarith [hpsi.1])
        unfold lich5 at hlich
        rw [div_eq_iff hp5] at hlich
        linarith
      exact ⟨psi, hgt, hsol⟩
  have hderiv7 : ∀ psi : ℝ, HasDerivAt lichNeg7 (8 * psi ^ 7 - 7 * psi ^ 6) psi := by
    intro psi
    have hid : HasDerivAt (fun x : ℝ => x) 1 psi := hasDerivAt_id psi
    have hm := (hid.sub_const 1).fun_mul (hid.fun_pow 7)
    have hfun : (fun x : ℝ => (x - 1) * x ^ 7) = lichNeg7 := rfl
    rw [hfun] at hm
    refine hm.congr_deriv ?_
    ring
  have hmono7 : StrictMonoOn lichNeg7 (Set.Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    · unfold lichNeg7
      exact ((continuous_id.sub continuous_const).mul (continuous_pow 7)).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      have hx1 : 1 < x := hx
      rw [(hderiv7 x).deriv]
      have hpos : 0 < x ^ 6 * (8 * x - 7) := mul_pos (pow_pos (by linarith) 6) (by linarith)
      linarith
  have hl7_1 : lichNeg7 1 = 0 := by unfold lichNeg7; norm_num
  have hlim7 : Tendsto lichNeg7 atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨max 2 (B + 1), fun x hx => ?_⟩
    have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
    have hxB : B + 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx7 : 1 ≤ x ^ 7 := one_le_pow₀ (by linarith)
    unfold lichNeg7
    nlinarith
  have hzpow7 : ∀ psi : ℝ, psi ≠ 0 → (psi : ℝ) ^ (-7 : ℤ) = 1 / psi ^ 7 := by
    intro psi _
    first | simp [_root_.zpow_neg, one_div] | (rw [_root_.zpow_neg, one_div]; norm_cast)
  have huniq7 : ∀ g0 c : ℝ, 0 < g0 → 0 ≤ c →
      ∃! psi : ℝ, 1 ≤ psi ∧ psi = 1 + c * g0 / psi ^ 7 := by
    intro g0 c hg0 hc
    set y : ℝ := c * g0
    have hy : 0 ≤ y := mul_nonneg hc hg0.le
    set b : ℝ := 1 + y
    have h1b : 1 ≤ b := by linarith
    have hb7 : 1 ≤ b ^ 7 := one_le_pow₀ h1b
    have hlb : y ≤ lichNeg7 b := by
      unfold lichNeg7
      have hsub : b - 1 = y := by dsimp only [b]; ring
      rw [hsub]
      nlinarith
    have hcont : ContinuousOn lichNeg7 (Set.Icc 1 b) := by
      unfold lichNeg7
      exact ((continuous_id.sub continuous_const).mul (continuous_pow 7)).continuousOn
    have hmem : y ∈ Set.Icc (lichNeg7 1) (lichNeg7 b) := by
      rw [hl7_1]
      exact ⟨hy, hlb⟩
    obtain ⟨psi, hpsi, hval⟩ := intermediate_value_Icc h1b hcont hmem
    have hpsi_pos : 0 < psi := by linarith [hpsi.1]
    have hsol : psi = 1 + c * g0 / psi ^ 7 := by
      have hp7 : psi ^ 7 ≠ 0 := pow_ne_zero 7 hpsi_pos.ne'
      unfold lichNeg7 at hval
      field_simp [hp7]
      linarith
    refine ⟨psi, ⟨hpsi.1, hsol⟩, ?_⟩
    rintro psi' ⟨hpsi'1, hsol'⟩
    have hp7' : psi' ^ 7 ≠ 0 := pow_ne_zero 7 (by linarith)
    have hval' : lichNeg7 psi' = y := by
      unfold lichNeg7
      have hsub : psi' - 1 = c * g0 / psi' ^ 7 := by linarith
      rw [hsub]
      field_simp [hp7']
      rfl
    rcases lt_trichotomy psi' psi with hlt | heq | hgt
    · have := hmono7 hpsi'1 hpsi.1 hlt
      linarith
    · exact heq
    · have := hmono7 hpsi.1 hpsi'1 hgt
      linarith
  have hcCrit_pos : 0 < cCritFCC12 := by
    unfold cCritFCC12
    exact div_pos (by norm_num) green0FCC_zero_pos
  have hcCrit_eq : cCritFCC12 = (256 / 3125 : ℝ) / green0FCC 0 := rfl
  refine ⟨hderiv5, hcrit5, hmax5, hfold5, ⟨hderiv7, hmono7, hl7_1, hlim7, hzpow7, huniq7⟩,
    green0FCC_zero_val, green0FCC_zero_pos, hcCrit_pos, ?_, ?_, ?_⟩
  · intro c hc
    rw [hcCrit_eq] at hc
    exact (hfold5 (green0FCC 0) c green0FCC_zero_pos).1 hc
  · intro c hc0 hclt
    rw [hcCrit_eq] at hclt
    exact (hfold5 (green0FCC 0) c green0FCC_zero_pos).2.1 hc0 hclt
  · intro c hc0
    exact huniq7 (green0FCC 0) c green0FCC_zero_pos hc0

/-! ## §4. Combined Clean-Crystal Headline Theorem (`CRY-180`) -/

/-- **Combined Headline Theorem (`CRY-180` / `WAL-196`):**
Packages the core summary clauses from Theorems 1-3 (additional clauses including
`arealRadiusIso` invariance, `k = pi` non-doubler check `N != 0`, `|sin(E/2)| < 1` dispersion
equivalence, `k = +-pi` / `k -> -k` derivative symmetries, and the flat-space `Hsin_8d` `sin^2 k`
contrast are proved directly in Theorems 1 and 2 above):
1. Einstein-Rosen isotropic inversion involution `invIso`, minimal throat `2 G M <= arealRadiusIso`,
   `lapseIso` sign flip, `rulerIso` radial pullback, bounded Kretschmann scalar `<= 3 / (4 (G M)^4)`
   on `r > 0`, and classical `R -> 0+` Kretschmann divergence.
2. Uniform-`N` `1D` `3`-state walk `U_walk3` unitarity and characteristic-root dispersion
   `det = 0 <-> exp(I * E) = -1 or sin^2(E/2) = N^2 sin^2(k/2)`, strictly exterior horizon
   turning radius `rTurnIso > horizonIso` with `lapseIso rTurnIso = |sin(E/2)|` and no real `k`
   solution in `(r_H, rTurnIso)`, plus the uncoupled exponential freezing trajectory `xFreeze`
   reaching `rTurn` in finite `tTurnFreeze`.
3. Discrete Lichnerowicz `lich5` maximum `256 / 3125` on `(0, +infty)` uniquely at `psi = 5 / 4`,
   `FCC12` (`green0FCC 0`) fold obstruction above `cCritFCC12`, and `p = -7` unique solvability
   for every `c >= 0`. -/
theorem HorizonInversionAndLatticeTurnaround_EinsteinRosen_E1BlochReflection_And_LichnerowiczFold :
    (∀ G M r : ℝ, 0 < G → 0 < M → 0 < r →
      invIso G M (invIso G M r) = r ∧
      horizonAreal G M ≤ arealRadiusIso G M r ∧
      lapseIso G M (invIso G M r) = -lapseIso G M r ∧
      rulerIso G M (invIso G M r) * ((horizonIso G M) ^ 2 / r ^ 2) = rulerIso G M r ∧
      kretschmannSchw G M (arealRadiusIso G M r) ≤ 3 / (4 * (G * M) ^ 4)) ∧
    (∀ G M : ℝ, 0 < G → 0 < M →
      Tendsto (kretschmannSchw G M) (nhdsWithin 0 (Set.Ioi 0)) atTop) ∧
    (∀ N k E : ℝ, |N| ≤ 1 →
      (U_walk3 N k)ᴴ * U_walk3 N k = 1 ∧
      (Matrix.det (U_walk3 N k - Complex.exp (Complex.I * (E : ℂ)) • 1) = 0 ↔
        Complex.exp (Complex.I * (E : ℂ)) = -1 ∨
          Real.sin (E / 2) ^ 2 = N ^ 2 * Real.sin (k / 2) ^ 2)) ∧
    (∀ G M E : ℝ, 0 < G → 0 < M → 0 < |Real.sin (E / 2)| → |Real.sin (E / 2)| < 1 →
      let rT := rTurnIso G M |Real.sin (E / 2)|
      horizonIso G M < rT ∧
      lapseIso G M rT = |Real.sin (E / 2)| ∧
      ∀ r : ℝ, horizonIso G M < r → r < rT →
        ∀ k : ℝ, Real.sin (E / 2) ^ 2 ≠ lapseIso G M r ^ 2 * Real.sin (k / 2) ^ 2) ∧
    (∀ x0 xH kappa rTurn : ℝ, 0 < kappa → xH < x0 → xH < rTurn → rTurn < x0 →
      Tendsto (xFreeze x0 xH kappa) atTop (nhds xH) ∧
      xFreeze x0 xH kappa (tTurnFreeze x0 xH kappa rTurn) = rTurn) ∧
    ((∀ psi : ℝ, 0 < psi → lich5 psi ≤ 256 / 3125 ∧ (lich5 psi = 256 / 3125 ↔ psi = 5 / 4)) ∧
      (∀ c : ℝ, c > cCritFCC12 → ¬ ∃ psi : ℝ, 0 < psi ∧ psi = 1 + c * green0FCC 0 * psi ^ 5) ∧
      (∀ c : ℝ, 0 ≤ c → ∃! psi : ℝ, 1 ≤ psi ∧ psi = 1 + c * green0FCC 0 / psi ^ 7)) := by
  have hER := EinsteinRosen_IsotropicInversion_Throat_Isometry_And_BoundedCurvature
  have hW := E1Walk3_Unitarity_BlochDispersion_And_HorizonTurnaround
  have hL := LichnerowiczPsi5_FoldBifurcation_FCC12_And_Neg7Monotonicity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G M r hG hM hr
    have hr_all := (hER G M hG hM).1 r hr
    exact ⟨hr_all.2.1, hr_all.2.2.2.2.2.2.1, hr_all.2.2.2.2.2.2.2.2.2.1,
      hr_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro G M hG hM
    exact (hER G M hG hM).2.2
  · intro N k E hN
    have hu := (hW.1 N k hN).2.2.2.2.1
    have hd := hW.2.1 N k E hN
    refine ⟨hu, ?_⟩
    rw [hd.2.1, hd.2.2.1]
  · intro G M E hG hM hE0 hE1
    have ht := hW.2.2.1 G M E hG hM hE0 hE1
    refine ⟨ht.1, ht.2.1, ?_⟩
    intro r hr1 hr2 k
    exact (ht.2.2.2 r hr1 hr2).2.2.1 k
  · intro x0 xH kappa rTurn hk hx0 hr1 hr2
    have hf := hW.2.2.2.2 x0 xH kappa 0 rTurn hk hx0
    exact ⟨hf.2.2.1, (hf.2.2.2 hr1 hr2).2⟩
  · exact ⟨hL.2.2.1, hL.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2⟩

#print axioms EinsteinRosen_IsotropicInversion_Throat_Isometry_And_BoundedCurvature
#print axioms E1Walk3_Unitarity_BlochDispersion_And_HorizonTurnaround
#print axioms LichnerowiczPsi5_FoldBifurcation_FCC12_And_Neg7Monotonicity

end Reached.HorizonInversionAndLatticeTurnaround

#print axioms Reached.HorizonInversionAndLatticeTurnaround.HorizonInversionAndLatticeTurnaround_EinsteinRosen_E1BlochReflection_And_LichnerowiczFold
