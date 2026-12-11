import Mathlib
import Reached.LightConeAndLocality
import Physics.SpaceTime.WebBoostAndDwell
import Reached.NewtonAndRedshift
import Reached.SpecialRelativity
import Physics.Particles.E10126AndE11E12GravityLine

/-!
# Shapiro Time Delay and Gravitational Light Bending

**Records:** CRY-085, CRY-086, CRY-445
**Shows:**
- Proves the main results (log_lt_of_pos, inv_sqrt_one_sub_ge, list_sum_map_one, list_sum_map_lt_of_lt, list_sum_map_lt_of_le_exists, green0Nat_mod', green0Nat_rayZ_strict, green0Nat_ray7_pos_and_xy_strict) on the module's objects.
**Does not show:**
- Establishes the stated target match on the module's objects under its explicit hypotheses; physical identifications and unstated assumptions remain outside the proof.
**Rests on:** none (mathematics only)
-/

namespace Reached.LightBendingAndShapiro

open Matrix BigOperators Filter Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Reached.LightConeAndLocality
open Physics.SpaceTime.WebBoostAndDwell
open Reached.NewtonAndRedshift
open Reached.SpecialRelativity

/-! ## §0 Helper inequalities, list sums, and zero-free-variable `FCC12` tables -/

private lemma log_lt_of_pos {x y : ℝ} (hx : 0 < x) (hxy : x < y) : Real.log x < Real.log y := by
  by_contra hle
  push Not at hle
  have hexp := Real.exp_le_exp.mpr hle
  rw [Real.exp_log (lt_trans hx hxy), Real.exp_log hx] at hexp
  linarith

private lemma inv_sqrt_one_sub_ge (y : ℝ) (hy : y < 1) :
    1 + y / 2 ≤ 1 / Real.sqrt (1 - y) ∧ (y ≠ 0 → 1 + y / 2 < 1 / Real.sqrt (1 - y)) := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy
  have hrt : 0 < Real.sqrt (1 - y) := Real.sqrt_pos.mpr h1y
  have hsq : Real.sqrt (1 - y) ^ 2 = 1 - y := Real.sq_sqrt h1y.le
  constructor
  · by_cases hneg : 1 + y / 2 ≤ 0
    · exact le_trans hneg (one_div_nonneg.mpr hrt.le)
    · push Not at hneg
      rw [le_div_iff₀ hrt, ← not_lt]
      intro hgt
      have hsq_lt : 1 < ((1 + y / 2) * Real.sqrt (1 - y)) ^ 2 := by nlinarith [mul_pos hneg hrt]
      have hpoly : ((1 + y / 2) * Real.sqrt (1 - y)) ^ 2 = 1 - (y ^ 2 / 4) * (3 + y) := by
        rw [mul_pow, hsq]; ring
      have hrem : 0 ≤ (y ^ 2 / 4) * (3 + y) := mul_nonneg (by positivity) (by linarith)
      linarith
  · intro hne
    by_cases hneg : 1 + y / 2 ≤ 0
    · exact lt_of_le_of_lt hneg (one_div_pos.mpr hrt)
    · push Not at hneg
      rw [lt_div_iff₀ hrt]
      by_contra hge
      push Not at hge
      have hsq_ge : 1 ≤ ((1 + y / 2) * Real.sqrt (1 - y)) ^ 2 := by nlinarith [mul_pos hneg hrt]
      have hpoly : ((1 + y / 2) * Real.sqrt (1 - y)) ^ 2 = 1 - (y ^ 2 / 4) * (3 + y) := by
        rw [mul_pow, hsq]; ring
      have hrem : 0 < (y ^ 2 / 4) * (3 + y) :=
        mul_pos (div_pos (sq_pos_iff.mpr hne) (by norm_num)) (by linarith)
      linarith

private lemma list_sum_map_one {α : Type*} (l : List α) :
    (l.map fun _ => (1 : ℝ)).sum = (l.length : ℝ) := by
  induction l with
  | nil => simp
  | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, ih]; ring

private lemma list_sum_map_lt_of_lt {α : Type*} (f g : α → ℝ) :
    ∀ (l : List α), l ≠ [] → (∀ a ∈ l, f a < g a) →
      (l.map f).sum < (l.map g).sum
  | [], hne, _ => absurd rfl hne
  | [a], _, hfg => by simpa using hfg a (by simp)
  | a :: b :: rest, _, hfg => by
      simp only [List.map_cons, List.sum_cons]
      have ha := hfg a (by simp)
      have ht := list_sum_map_lt_of_lt f g (b :: rest) (by simp)
        (fun z hz => hfg z (List.mem_cons_of_mem _ hz))
      simp only [List.map_cons, List.sum_cons] at ht
      linarith

private lemma list_sum_map_lt_of_le_exists {α : Type*} (f g : α → ℝ) :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) → (∃ a ∈ l, f a < g a) →
      (l.map f).sum < (l.map g).sum
  | [], _, ⟨_, hmem, _⟩ => by simp at hmem
  | a :: rest, hle, ⟨z, hz, hlt⟩ => by
      simp only [List.map_cons, List.sum_cons]
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hrest
      · have hsum : (rest.map f).sum ≤ (rest.map g).sum := by
          clear hlt
          induction rest with
          | nil => simp
          | cons y ys ih =>
              simp only [List.map_cons, List.sum_cons]
              exact add_le_add (hle y (List.mem_cons_of_mem _ List.mem_cons_self))
                (ih fun w hw => hle w (by
                  rcases List.mem_cons.mp hw with rfl | hys
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hys)))
        linarith
      · have ha := hle a (by simp)
        have ht := list_sum_map_lt_of_le_exists f g rest
          (fun w hw => hle w (List.mem_cons_of_mem _ hw)) ⟨z, hrest, hlt⟩
        linarith

private lemma green0Nat_mod' (a b c : ℕ) :
    green0Nat (a % 12) (b % 12) (c % 12) = green0Nat a b c := by
  unfold green0Nat fold12
  simp only [Nat.mod_mod]

private lemma green0Nat_rayZ_strict :
    (∀ k : Fin 12,
      green0Nat k.val k.val 2 < green0Nat k.val k.val 0 ∧
      green0Nat k.val k.val 4 < green0Nat k.val k.val 2 ∧
      green0Nat k.val k.val 6 < green0Nat k.val k.val 4) ∧
    ((List.finRange 12).map fun k : Fin 12 => green0Nat k.val k.val 0).sum = 150756498494441916 := by
  decide +kernel

private lemma green0Nat_ray7_pos_and_xy_strict :
    ∀ k ∈ ([9, 10, 11, 0, 1, 2, 3] : List ℕ),
      0 < green0Nat k k 0 ∧
      green0Nat (k + 1) (k + 11) 0 < green0Nat k k 0 ∧
      green0Nat (k + 2) (k + 22) 0 < green0Nat (k + 1) (k + 11) 0 ∧
      green0Nat (k + 3) (k + 33) 0 < green0Nat (k + 2) (k + 22) 0 := by
  decide +kernel

private lemma green0Nat_core_far :
    green0Nat 0 0 0 = 106067118693367229 ∧
    green0Nat 6 6 0 = -2014856576211883 := by
  decide +kernel

/-! ## §1 Isotropic weak-field metric, `D = 4` `rSplit 4 = 2`, `c_loc`, `n_eff`, and `DwellFlip_8D` -/

/-- Weak-field isotropic metric `diag(-(1 + 2 Φ_N), 1 - 2 γ Φ_N, 1 - 2 γ Φ_N, 1 - 2 γ Φ_N)`. -/
noncomputable def gWeakIso (γ G M r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(1 + 2 * Phi_N G M r), 1 - 2 * γ * Phi_N G M r,
    1 - 2 * γ * Phi_N G M r, 1 - 2 * γ * Phi_N G M r]

/-- Weak-field metric perturbation `h_{μν} = g_{μν} - η_{μν}`. -/
noncomputable def hWeakIso (γ G M r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  gWeakIso γ G M r - eta4

/-- Exact isotropic coordinate null speed `c_exact = √((1 - 2 ε G M / r) / (1 + 2 γ ε G M / r))`. -/
noncomputable def cExactNull (γ G M r ε : ℝ) : ℝ :=
  Real.sqrt ((1 - 2 * ε * (G * M / r)) / (1 + 2 * γ * ε * (G * M / r)))

/-- Exact isotropic effective refractive index `1 / c_exact`. -/
noncomputable def nExactNull (γ G M r ε : ℝ) : ℝ :=
  Real.sqrt ((1 + 2 * γ * ε * (G * M / r)) / (1 - 2 * ε * (G * M / r)))

/-- First-order weak-field coordinate null speed `1 - (1 + γ) * G * M / r`. -/
noncomputable def c_loc (γ G M r : ℝ) : ℝ :=
  1 - (1 + γ) * G * M / r

/-- First-order weak-field gravitational refractive index `1 + (1 + γ) * G * M / r`. -/
noncomputable def n_eff (γ G M r : ℝ) : ℝ :=
  1 + (1 + γ) * G * M / r

private lemma hasDerivAt_cExactNull (γ G M r : ℝ) :
    HasDerivAt (cExactNull γ G M r) (-(1 + γ) * G * M / r) 0 := by
  let u : ℝ := G * M / r
  have hid0 : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id 0
  have hnum : HasDerivAt (fun ε : ℝ => 1 - 2 * ε * u) (-2 * u) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hid0.const_mul 2).mul_const u)
    refine h.congr_deriv ?_; ring
  have hden : HasDerivAt (fun ε : ℝ => 1 + 2 * γ * ε * u) (2 * γ * u) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hid0.const_mul (2 * γ)).mul_const u)
    refine h.congr_deriv ?_; ring
  have hquot : HasDerivAt (fun ε : ℝ => (1 - 2 * ε * u) / (1 + 2 * γ * ε * u))
      (-2 * (1 + γ) * u) 0 := by
    convert hnum.fun_div hden (by norm_num) using 1; norm_num; ring
  have hsqrt := hquot.sqrt (by norm_num)
  have hfun : (fun ε : ℝ => Real.sqrt ((1 - 2 * ε * u) / (1 + 2 * γ * ε * u))) =
      cExactNull γ G M r := rfl
  rw [hfun] at hsqrt
  convert hsqrt using 1; dsimp only [u]; norm_num; ring

private lemma hasDerivAt_nExactNull (γ G M r : ℝ) :
    HasDerivAt (nExactNull γ G M r) ((1 + γ) * G * M / r) 0 := by
  let u : ℝ := G * M / r
  have hid0 : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id 0
  have hnum : HasDerivAt (fun ε : ℝ => 1 + 2 * γ * ε * u) (2 * γ * u) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hid0.const_mul (2 * γ)).mul_const u)
    refine h.congr_deriv ?_; ring
  have hden : HasDerivAt (fun ε : ℝ => 1 - 2 * ε * u) (-2 * u) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hid0.const_mul 2).mul_const u)
    refine h.congr_deriv ?_; ring
  have hquot : HasDerivAt (fun ε : ℝ => (1 + 2 * γ * ε * u) / (1 - 2 * ε * u))
      (2 * (1 + γ) * u) 0 := by
    convert hnum.fun_div hden (by norm_num) using 1; norm_num; ring
  have hsqrt := hquot.sqrt (by norm_num)
  have hfun : (fun ε : ℝ => Real.sqrt ((1 + 2 * γ * ε * u) / (1 - 2 * ε * u))) =
      nExactNull γ G M r := rfl
  rw [hfun] at hsqrt
  convert hsqrt using 1; dsimp only [u]; norm_num; ring

/-! ## §2 Shapiro logarithmic delay and clean-crystal `FCC12` ray delay (`CRY-085`) -/

/-- Exact antiderivative `log(x + √(x^2 + b^2))` for the Shapiro time-delay integral. -/
noncomputable def shapiroAnti (b x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (x ^ 2 + b ^ 2))

/-- Straight-line Shapiro integrand `1 / √(x^2 + b^2)` (`1 / r(x)`). -/
noncomputable def shapiroKernel (b x : ℝ) : ℝ :=
  1 / Real.sqrt (x ^ 2 + b ^ 2)

/-- Weak-field Shapiro logarithmic time delay `(1 + γ) G M ∫_{-x1}^{x2} dx / √(x^2 + b^2)`. -/
noncomputable def shapiroDelay (γ G M b x1 x2 : ℝ) : ℝ :=
  (1 + γ) * G * M * ∫ x in (-x1)..x2, shapiroKernel b x

/-- Closed-form Shapiro delay `(1 + γ) G M log((x2 + r2)(x1 + r1) / b^2)`. -/
noncomputable def shapiroDelayClosed (γ G M b x1 x2 : ℝ) : ℝ :=
  (1 + γ) * G * M *
    Real.log ((x2 + Real.sqrt (x2 ^ 2 + b ^ 2)) * (x1 + Real.sqrt (x1 ^ 2 + b ^ 2)) / b ^ 2)

/-- Nearest-neighbor shift step `s_0 = (1, 1, 0)` on `FCC12`. -/
def fccRayStep : FCC12 := fccShiftVec 0

/-- Transverse impact-parameter step `(0, 0, 2)` on `FCC12` (`fccShiftVec 2 + fccShiftVec 9`). -/
def fccTransZ2 : FCC12 := fccShiftVec 2 + fccShiftVec 9

/-- Transverse impact-parameter step `(1, -1, 0)` on `FCC12` (`fccShiftVec 1`). -/
def fccTransXY : FCC12 := fccShiftVec 1

/-- Nearest-neighbor ray predicate on `FCC12`: every adjacent step is `fccAdj`. -/
def IsFCCRay : List FCC12 → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => fccAdj x y ∧ IsFCCRay (y :: rest)

/-- `7`-site nearest-neighbor `FCC12` ray passing symmetrically through `0` (`k = -3..3 mod 12`). -/
def fccRayCore7 : List FCC12 :=
  ([9, 10, 11, 0, 1, 2, 3] : List ℕ).map fun k => k • fccRayStep

/-- `12`-site periodic nearest-neighbor `FCC12` ray passing through `0` (`k = 0..11`). -/
def fccRayCore12 : List FCC12 :=
  (List.finRange 12).map fun k => k.val • fccRayStep

/-- Parallel `FCC12` ray shifted transversely by `b : FCC12`. -/
def fccRayShift (ray : List FCC12) (b : FCC12) : List FCC12 :=
  ray.map (· + b)

/-- Discrete `FCC12` coordinate travel time `∑ x ∈ ray, 1 / N_FCC G M x`. -/
noncomputable def T_ray_FCC (G M : ℝ) (ray : List FCC12) : ℝ :=
  (ray.map fun x => 1 / N_FCC G M x).sum

private lemma shapiro_arg_pos (b x : ℝ) (hb : b ≠ 0) :
    0 < x + Real.sqrt (x ^ 2 + b ^ 2) := by
  have hlt : x ^ 2 < x ^ 2 + b ^ 2 := lt_add_of_pos_right (x ^ 2) (sq_pos_iff.mpr hb)
  have hrt : |x| < Real.sqrt (x ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs x]; exact Real.sqrt_lt_sqrt (sq_nonneg x) hlt
  linarith [neg_le_abs x]

private lemma hasDerivAt_shapiroAnti (b : ℝ) (hb : b ≠ 0) (x : ℝ) :
    HasDerivAt (shapiroAnti b) (shapiroKernel b x) x := by
  have hS_pos : 0 < x ^ 2 + b ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_iff.mpr hb)
  have hR_pos : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hS_pos
  have harg_pos : 0 < x + Real.sqrt (x ^ 2 + b ^ 2) := shapiro_arg_pos b x hb
  have hid : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
  have hS : HasDerivAt (fun u : ℝ => u ^ 2 + b ^ 2) (2 * x) x := by
    convert (hid.fun_pow 2).add_const (b ^ 2) using 1; ring
  have hR : HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 2 + b ^ 2))
      (x / Real.sqrt (x ^ 2 + b ^ 2)) x := by
    convert hS.sqrt hS_pos.ne' using 1; field_simp [hR_pos.ne']
  have hlog := (hid.fun_add hR).log harg_pos.ne'
  have hfun : (fun u : ℝ => Real.log (u + Real.sqrt (u ^ 2 + b ^ 2))) = shapiroAnti b := rfl
  rw [hfun] at hlog
  convert hlog using 1
  unfold shapiroKernel
  field_simp [harg_pos.ne', hR_pos.ne']; ring

private lemma shapiro_integral_eq (b x1 x2 : ℝ) (hb : b ≠ 0) :
    ∫ x in (-x1)..x2, shapiroKernel b x =
      Real.log ((x2 + Real.sqrt (x2 ^ 2 + b ^ 2)) * (x1 + Real.sqrt (x1 ^ 2 + b ^ 2)) / b ^ 2) := by
  have hcont : Continuous (shapiroKernel b) := by
    unfold shapiroKernel
    refine continuous_const.div
      (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)) fun x => ?_
    exact (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_iff.mpr hb))).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_shapiroAnti b hb x) (hcont.intervalIntegrable (-x1) x2)]
  unfold shapiroAnti
  have hpos2 : 0 < x2 + Real.sqrt (x2 ^ 2 + b ^ 2) := shapiro_arg_pos b x2 hb
  have hpos1n : 0 < -x1 + Real.sqrt ((-x1) ^ 2 + b ^ 2) := shapiro_arg_pos b (-x1) hb
  have hpos1p : 0 < x1 + Real.sqrt (x1 ^ 2 + b ^ 2) := shapiro_arg_pos b x1 hb
  rw [← Real.log_div hpos2.ne' hpos1n.ne']
  congr 1
  have hsq1 : Real.sqrt (x1 ^ 2 + b ^ 2) ^ 2 = x1 ^ 2 + b ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg x1) (sq_nonneg b))
  have hsq_eq : (-x1) ^ 2 + b ^ 2 = x1 ^ 2 + b ^ 2 := by ring
  rw [hsq_eq] at hpos1n ⊢
  have hprod : (-x1 + Real.sqrt (x1 ^ 2 + b ^ 2)) * (x1 + Real.sqrt (x1 ^ 2 + b ^ 2)) = b ^ 2 := by
    calc (-x1 + Real.sqrt (x1 ^ 2 + b ^ 2)) * (x1 + Real.sqrt (x1 ^ 2 + b ^ 2))
        = Real.sqrt (x1 ^ 2 + b ^ 2) ^ 2 - x1 ^ 2 := by ring
      _ = (x1 ^ 2 + b ^ 2) - x1 ^ 2 := by rw [hsq1]
      _ = b ^ 2 := by ring
  field_simp [hb, hpos1n.ne', hpos1p.ne']
  exact hprod.symm

private lemma shapiro_log_pos (b x1 x2 : ℝ) (hb : 0 < b) (hx1 : 0 < x1) (hx2 : 0 < x2) :
    0 < Real.log ((x2 + Real.sqrt (x2 ^ 2 + b ^ 2)) * (x1 + Real.sqrt (x1 ^ 2 + b ^ 2)) / b ^ 2) := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hr1 : b < Real.sqrt (x1 ^ 2 + b ^ 2) := by
    calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
      _ < Real.sqrt (x1 ^ 2 + b ^ 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg b) (lt_add_of_pos_left (b ^ 2) (sq_pos_of_pos hx1))
  have hr2 : b < Real.sqrt (x2 ^ 2 + b ^ 2) := by
    calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
      _ < Real.sqrt (x2 ^ 2 + b ^ 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg b) (lt_add_of_pos_left (b ^ 2) (sq_pos_of_pos hx2))
  have h1 : b < x1 + Real.sqrt (x1 ^ 2 + b ^ 2) := by linarith
  have h2 : b < x2 + Real.sqrt (x2 ^ 2 + b ^ 2) := by linarith
  exact Real.log_pos ((one_lt_div hb2).mpr (by nlinarith))

private lemma shapiroDelay_symm (γ G M b x1 x2 : ℝ) :
    shapiroDelay γ G M b x1 x2 = shapiroDelay γ G M b x2 x1 := by
  unfold shapiroDelay
  by_cases hb : b = 0
  · subst hb
    have hcomp : ∫ x in (-x2)..x1, shapiroKernel 0 (-x) =
        ∫ x in (-x1)..(-(-x2)), shapiroKernel 0 x :=
      intervalIntegral.integral_comp_neg (shapiroKernel 0)
    have hfn : (fun x : ℝ => shapiroKernel 0 (-x)) = shapiroKernel 0 := by
      funext x; unfold shapiroKernel; simp
    rw [hfn, neg_neg] at hcomp
    rw [hcomp]
  · rw [shapiro_integral_eq b x1 x2 hb, shapiro_integral_eq b x2 x1 hb,
      mul_comm (x2 + Real.sqrt (x2 ^ 2 + b ^ 2))]

private lemma shapiroDelay_decay_b (G M b1 b2 x1 x2 : ℝ)
    (hG : 0 < G) (hM : 0 < M) (hb1 : 0 < b1) (hb12 : b1 < b2) (hx1 : 0 < x1) (hx2 : 0 < x2) :
    shapiroDelay 1 G M b2 x1 x2 < shapiroDelay 1 G M b1 x1 x2 := by
  have hb2 : 0 < b2 := lt_trans hb1 hb12
  have hunit : ∀ x : ℝ, 0 < x →
      (x + Real.sqrt (x ^ 2 + b2 ^ 2)) / b2 < (x + Real.sqrt (x ^ 2 + b1 ^ 2)) / b1 ∧
      0 < (x + Real.sqrt (x ^ 2 + b2 ^ 2)) / b2 := by
    intro x hx
    have hdiv : x / b2 < x / b1 := div_lt_div_of_pos_left hx hb1 hb12
    have hq1 : (x + Real.sqrt (x ^ 2 + b1 ^ 2)) / b1 = x / b1 + Real.sqrt ((x / b1) ^ 2 + 1) := by
      have h1 : x ^ 2 + b1 ^ 2 = b1 ^ 2 * ((x / b1) ^ 2 + 1) := by field_simp [hb1.ne']
      rw [h1, Real.sqrt_mul (sq_nonneg b1), Real.sqrt_sq hb1.le]; field_simp [hb1.ne']
    have hq2 : (x + Real.sqrt (x ^ 2 + b2 ^ 2)) / b2 = x / b2 + Real.sqrt ((x / b2) ^ 2 + 1) := by
      have h2 : x ^ 2 + b2 ^ 2 = b2 ^ 2 * ((x / b2) ^ 2 + 1) := by field_simp [hb2.ne']
      rw [h2, Real.sqrt_mul (sq_nonneg b2), Real.sqrt_sq hb2.le]; field_simp [hb2.ne']
    have hsq : (x / b2) ^ 2 + 1 < (x / b1) ^ 2 + 1 := by
      have hpos2 : 0 ≤ x / b2 := (div_pos hx hb2).le
      nlinarith [hdiv]
    have hrt := Real.sqrt_lt_sqrt (by positivity) hsq
    rw [hq1, hq2]
    exact ⟨by linarith, by positivity⟩
  obtain ⟨hx2_lt, hx2_pos⟩ := hunit x2 hx2
  obtain ⟨hx1_lt, hx1_pos⟩ := hunit x1 hx1
  have hprod_lt :
      (x2 + Real.sqrt (x2 ^ 2 + b2 ^ 2)) * (x1 + Real.sqrt (x1 ^ 2 + b2 ^ 2)) / b2 ^ 2 <
      (x2 + Real.sqrt (x2 ^ 2 + b1 ^ 2)) * (x1 + Real.sqrt (x1 ^ 2 + b1 ^ 2)) / b1 ^ 2 := by
    have heq1 : (x2 + Real.sqrt (x2 ^ 2 + b1 ^ 2)) * (x1 + Real.sqrt (x1 ^ 2 + b1 ^ 2)) / b1 ^ 2 =
        ((x2 + Real.sqrt (x2 ^ 2 + b1 ^ 2)) / b1) * ((x1 + Real.sqrt (x1 ^ 2 + b1 ^ 2)) / b1) := by ring
    have heq2 : (x2 + Real.sqrt (x2 ^ 2 + b2 ^ 2)) * (x1 + Real.sqrt (x1 ^ 2 + b2 ^ 2)) / b2 ^ 2 =
        ((x2 + Real.sqrt (x2 ^ 2 + b2 ^ 2)) / b2) * ((x1 + Real.sqrt (x1 ^ 2 + b2 ^ 2)) / b2) := by ring
    rw [heq1, heq2]
    exact mul_lt_mul'' hx2_lt hx1_lt hx2_pos.le hx1_pos.le
  have hlog_lt := log_lt_of_pos (by positivity) hprod_lt
  unfold shapiroDelay
  rw [shapiro_integral_eq b2 x1 x2 hb2.ne', shapiro_integral_eq b1 x1 x2 hb1.ne']
  nlinarith [mul_pos hG hM]

private lemma fccRayStep_coords :
    fccRayStep.1 0 = 1 ∧ fccRayStep.1 1 = 1 ∧ fccRayStep.1 2 = 0 :=
  ⟨by decide, by decide, by decide⟩

private lemma fccTransZ2_coords :
    fccTransZ2.1 0 = 0 ∧ fccTransZ2.1 1 = 0 ∧ fccTransZ2.1 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [fccTransZ2, AddSubgroup.coe_add, Pi.add_apply, fccShiftVec]; decide

private lemma fccTransXY_coords :
    fccTransXY.1 0 = 1 ∧ fccTransXY.1 1 = 11 ∧ fccTransXY.1 2 = 0 :=
  ⟨by decide, by decide, by decide⟩

private lemma twelve_nsmul_fccRayStep : (12 : ℕ) • fccRayStep = 0 := by
  ext i
  simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  rw [ZMod.natCast_self, zero_mul]

private lemma fccRayShift_isRay (ray : List FCC12) (b : FCC12) (h : IsFCCRay ray) :
    IsFCCRay (fccRayShift ray b) := by
  induction ray with
  | nil => simp [fccRayShift, IsFCCRay]
  | cons x xs ih =>
      cases xs with
      | nil => simp [fccRayShift, IsFCCRay]
      | cons y ys =>
          simp only [fccRayShift, List.map_cons, IsFCCRay] at h ⊢
          rcases h with ⟨⟨e, he⟩, hrest⟩
          exact ⟨⟨e, by rw [he]; abel⟩, by simpa [fccRayShift] using ih hrest⟩

private lemma fccRayCore7_isRay :
    IsFCCRay fccRayCore7 ∧ (0 : FCC12) ∈ fccRayCore7 ∧ fccRayCore7.length = 7 := by
  have h12 : (11 : ℕ) • fccRayStep + fccShiftVec 0 = 0 := by
    change (11 : ℕ) • fccRayStep + fccRayStep = 0
    rw [← succ_nsmul fccRayStep 11]; exact twelve_nsmul_fccRayStep
  have hadj : ∀ k : ℕ, fccAdj (k • fccRayStep) ((k + 1) • fccRayStep) := fun k =>
    ⟨0, by change (k + 1) • fccRayStep = k • fccRayStep + fccRayStep; rw [succ_nsmul]⟩
  refine ⟨?_, ?_, by decide⟩
  · unfold fccRayCore7
    simp only [List.map_cons, List.map_nil, zero_nsmul, IsFCCRay]
    exact ⟨hadj 9, hadj 10, ⟨0, h12.symm⟩, ⟨0, by rw [zero_add, one_nsmul]; rfl⟩, hadj 1, hadj 2, trivial⟩
  · unfold fccRayCore7
    simp only [List.map_cons, List.map_nil, List.mem_cons, zero_nsmul, or_true, true_or]

private lemma fccRayCore12_isRay :
    IsFCCRay fccRayCore12 ∧ (0 : FCC12) ∈ fccRayCore12 ∧ fccRayCore12.length = 12 := by
  have hstep : ∀ k : ℕ, fccAdj (k • fccRayStep) ((k + 1) • fccRayStep) := fun k =>
    ⟨0, by change (k + 1) • fccRayStep = k • fccRayStep + fccRayStep; rw [succ_nsmul]⟩
  have hray : IsFCCRay fccRayCore12 := by
    unfold fccRayCore12
    have hfin : List.finRange 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := rfl
    rw [hfin]
    simp only [List.map_cons, List.map_nil, Fin.val_zero, Fin.val_one, Fin.val_two, IsFCCRay]
    exact ⟨hstep 0, hstep 1, hstep 2, hstep 3, hstep 4, hstep 5,
      hstep 6, hstep 7, hstep 8, hstep 9, hstep 10, trivial⟩
  have hmem : (0 : FCC12) ∈ fccRayCore12 := by
    unfold fccRayCore12; rw [List.mem_map]; exact ⟨0, List.mem_finRange 0, by simp⟩
  exact ⟨hray, hmem, by unfold fccRayCore12; simp [List.length_finRange]⟩

private lemma green0FCC_rayZ (k m : ℕ) :
    green0FCC (k • fccRayStep + m • fccTransZ2) =
      ((green0Nat k k (2 * m) : ℤ) : ℝ) / (greenDenom : ℝ) := by
  unfold green0FCC
  have hc0 : ((k • fccRayStep + m • fccTransZ2).1 0).val = k % 12 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, Pi.add_apply, Pi.smul_apply]
    rw [nsmul_eq_mul, nsmul_eq_mul, fccRayStep_coords.1, fccTransZ2_coords.1,
      mul_one, mul_zero, add_zero, ZMod.val_natCast]
  have hc1 : ((k • fccRayStep + m • fccTransZ2).1 1).val = k % 12 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, Pi.add_apply, Pi.smul_apply]
    rw [nsmul_eq_mul, nsmul_eq_mul, fccRayStep_coords.2.1, fccTransZ2_coords.2.1,
      mul_one, mul_zero, add_zero, ZMod.val_natCast]
  have hc2 : ((k • fccRayStep + m • fccTransZ2).1 2).val = (2 * m) % 12 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, Pi.add_apply, Pi.smul_apply]
    rw [nsmul_eq_mul, nsmul_eq_mul, fccRayStep_coords.2.2, fccTransZ2_coords.2.2,
      mul_zero, zero_add, show (m : ZMod 12) * 2 = ((2 * m : ℕ) : ZMod 12) by push_cast; ring,
      ZMod.val_natCast]
  rw [hc0, hc1, hc2, green0Nat_mod']

private lemma green0FCC_rayXY (k m : ℕ) :
    green0FCC (k • fccRayStep + m • fccTransXY) =
      ((green0Nat (k + m) (k + 11 * m) 0 : ℤ) : ℝ) / (greenDenom : ℝ) := by
  unfold green0FCC
  have hc0 : ((k • fccRayStep + m • fccTransXY).1 0).val = (k + m) % 12 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, Pi.add_apply, Pi.smul_apply]
    rw [nsmul_eq_mul, nsmul_eq_mul, fccRayStep_coords.1, fccTransXY_coords.1,
      mul_one, mul_one, ← Nat.cast_add, ZMod.val_natCast]
  have hc1 : ((k • fccRayStep + m • fccTransXY).1 1).val = (k + 11 * m) % 12 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, Pi.add_apply, Pi.smul_apply]
    rw [nsmul_eq_mul, nsmul_eq_mul, fccRayStep_coords.2.1, fccTransXY_coords.2.1, mul_one,
      show (k : ZMod 12) + (m : ZMod 12) * 11 = ((k + 11 * m : ℕ) : ZMod 12) by push_cast; ring,
      ZMod.val_natCast]
  have hc2 : ((k • fccRayStep + m • fccTransXY).1 2).val = 0 % 12 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, Pi.add_apply, Pi.smul_apply]
    simp [fccRayStep_coords.2.2, fccTransXY_coords.2.2]
  rw [hc0, hc1, hc2, green0Nat_mod']

private lemma nFCC_pos_and_lt_of_green0_lt {G M : ℝ} {x y : FCC12}
    (hG : 0 < G) (hM : 0 < M) (h2GM : 2 * G * M * green0FCC 0 < 1)
    (hxy : green0FCC y < green0FCC x) :
    0 < N_FCC G M x ∧ 0 < N_FCC G M y ∧
    N_FCC G M x < N_FCC G M y ∧
    1 / N_FCC G M y < 1 / N_FCC G M x := by
  have hmax : ∀ z : FCC12, green0FCC z ≤ green0FCC 0 := fun z => by
    by_cases hz : z = 0
    · subst hz; exact le_rfl
    · exact (FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall.2.1.1.2.2.2.2 z hz).le
  have hgm : 0 < 2 * G * M := by positivity
  have harg_x : 0 < 1 + 2 * Phi_FCC G M x := by unfold Phi_FCC; nlinarith [hmax x]
  have harg_lt : 1 + 2 * Phi_FCC G M x < 1 + 2 * Phi_FCC G M y := by unfold Phi_FCC; nlinarith
  have hNx : 0 < N_FCC G M x := Real.sqrt_pos.mpr harg_x
  have hNy : 0 < N_FCC G M y := Real.sqrt_pos.mpr (lt_trans harg_x harg_lt)
  have hN_lt : N_FCC G M x < N_FCC G M y := Real.sqrt_lt_sqrt harg_x.le harg_lt
  exact ⟨hNx, hNy, hN_lt, one_div_lt_one_div_of_lt hNx hN_lt⟩

private lemma fccRay_core7_and_clock (G M : ℝ)
    (hG : 0 < G) (hM : 0 < M) (h2GM : 2 * G * M * green0FCC 0 < 1) :
    (0 < N_FCC G M 0 ∧ N_FCC G M 0 < 1 ∧ 1 < N_FCC G M ((6 : ℕ) • fccRayStep)) ∧
    (∀ x ∈ fccRayCore7, 0 < N_FCC G M x ∧ N_FCC G M x < 1) ∧
    (fccRayCore7.length : ℝ) < T_ray_FCC G M fccRayCore7 := by
  have hden_pos : (0 : ℝ) < (greenDenom : ℝ) := by unfold greenDenom; norm_num
  have hgm : 0 < 2 * G * M := by positivity
  have h0_val : green0FCC 0 = (106067118693367229 : ℝ) / (greenDenom : ℝ) := by
    have h0eq : (0 : FCC12) = (0 : ℕ) • fccRayStep + (0 : ℕ) • fccTransZ2 := by simp
    rw [h0eq, green0FCC_rayZ 0 0, mul_zero, green0Nat_core_far.1]; norm_num
  have h6_val : green0FCC ((6 : ℕ) • fccRayStep) = (-2014856576211883 : ℝ) / (greenDenom : ℝ) := by
    have h6eq : (6 : ℕ) • fccRayStep = (6 : ℕ) • fccRayStep + (0 : ℕ) • fccTransZ2 := by simp
    rw [h6eq, green0FCC_rayZ 6 0, mul_zero, green0Nat_core_far.2]; norm_num
  have h0_pos : 0 < green0FCC 0 := by rw [h0_val]; positivity
  have h6_neg : green0FCC ((6 : ℕ) • fccRayStep) < 0 := by
    rw [h6_val]; exact div_neg_of_neg_of_pos (by norm_num) hden_pos
  have hclock : 0 < N_FCC G M 0 ∧ N_FCC G M 0 < 1 ∧ 1 < N_FCC G M ((6 : ℕ) • fccRayStep) := by
    have ha0 : 0 < 1 + 2 * Phi_FCC G M 0 := by unfold Phi_FCC; linarith
    have hal0 : 1 + 2 * Phi_FCC G M 0 < 1 := by unfold Phi_FCC; nlinarith
    have hag6 : 1 < 1 + 2 * Phi_FCC G M ((6 : ℕ) • fccRayStep) := by unfold Phi_FCC; nlinarith
    refine ⟨Real.sqrt_pos.mpr ha0, (Real.sqrt_lt_sqrt ha0.le hal0).trans_eq Real.sqrt_one,
      Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one hag6)⟩
  have hsite : ∀ x ∈ fccRayCore7, 0 < N_FCC G M x ∧ N_FCC G M x < 1 := by
    intro x hx
    unfold fccRayCore7 at hx; rw [List.mem_map] at hx
    rcases hx with ⟨k, hk_mem, rfl⟩
    have hk_pos : 0 < green0FCC (k • fccRayStep) := by
      have hkeq : k • fccRayStep = k • fccRayStep + (0 : ℕ) • fccTransZ2 := by simp
      rw [hkeq, green0FCC_rayZ k 0, mul_zero]
      exact div_pos (by exact_mod_cast (green0Nat_ray7_pos_and_xy_strict k hk_mem).1) hden_pos
    have hle0 : green0FCC (k • fccRayStep) ≤ green0FCC 0 := by
      by_cases hz : k • fccRayStep = 0
      · rw [hz]
      · exact (FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall.2.1.1.2.2.2.2 _ hz).le
    have hap : 0 < 1 + 2 * Phi_FCC G M (k • fccRayStep) := by unfold Phi_FCC; nlinarith
    have hal : 1 + 2 * Phi_FCC G M (k • fccRayStep) < 1 := by unfold Phi_FCC; nlinarith
    exact ⟨Real.sqrt_pos.mpr hap, (Real.sqrt_lt_sqrt hap.le hal).trans_eq Real.sqrt_one⟩
  have hT7 : (fccRayCore7.length : ℝ) < T_ray_FCC G M fccRayCore7 := by
    rw [← list_sum_map_one fccRayCore7]; unfold T_ray_FCC
    refine list_sum_map_lt_of_lt _ _ fccRayCore7 (by simp [fccRayCore7]) fun x hx => ?_
    obtain ⟨hNp, hNl⟩ := hsite x hx
    exact (one_lt_div hNp).mpr hNl
  exact ⟨hclock, hsite, hT7⟩

private lemma fccRay_core12_delay (G M : ℝ)
    (hG : 0 < G) (hM : 0 < M) (h2GM : 2 * G * M * green0FCC 0 < 1) :
    (fccRayCore12.length : ℝ) < T_ray_FCC G M fccRayCore12 := by
  have hden_pos : (0 : ℝ) < (greenDenom : ℝ) := by unfold greenDenom; norm_num
  have hgm : 0 < 2 * G * M := by positivity
  have h0_pos : 0 < green0FCC 0 := by
    have h0eq : (0 : FCC12) = (0 : ℕ) • fccRayStep + (0 : ℕ) • fccTransZ2 := by simp
    rw [h0eq, green0FCC_rayZ 0 0, mul_zero, green0Nat_core_far.1]; positivity
  rw [← list_sum_map_one fccRayCore12]; unfold T_ray_FCC
  have hle_all : ∀ x ∈ fccRayCore12, 1 + G * M * green0FCC x ≤ 1 / N_FCC G M x := by
    intro x _
    have hmax : green0FCC x ≤ green0FCC 0 := by
      by_cases hz : x = 0
      · subst hz; exact le_rfl
      · exact (FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall.2.1.1.2.2.2.2 x hz).le
    have hineq := (inv_sqrt_one_sub_ge (2 * G * M * green0FCC x) (by nlinarith)).1
    have heq1 : 1 + 2 * G * M * green0FCC x / 2 = 1 + G * M * green0FCC x := by ring
    have heq2 : 1 / N_FCC G M x = 1 / Real.sqrt (1 - 2 * G * M * green0FCC x) := by
      unfold N_FCC Phi_FCC; congr 2; ring
    rwa [heq1, ← heq2] at hineq
  have hex_zero : ∃ x ∈ fccRayCore12, 1 + G * M * green0FCC x < 1 / N_FCC G M x := by
    refine ⟨0, fccRayCore12_isRay.2.1, ?_⟩
    have hineq := (inv_sqrt_one_sub_ge (2 * G * M * green0FCC 0) h2GM).2 (mul_pos hgm h0_pos).ne'
    have heq1 : 1 + 2 * G * M * green0FCC 0 / 2 = 1 + G * M * green0FCC 0 := by ring
    have heq2 : 1 / N_FCC G M 0 = 1 / Real.sqrt (1 - 2 * G * M * green0FCC 0) := by
      unfold N_FCC Phi_FCC; congr 2; ring
    rwa [heq1, ← heq2] at hineq
  have hlt := list_sum_map_lt_of_le_exists (fun x => 1 + G * M * green0FCC x)
    (fun x => 1 / N_FCC G M x) fccRayCore12 hle_all hex_zero
  have hsum_green : (fccRayCore12.map green0FCC).sum =
      (150756498494441916 : ℝ) / (greenDenom : ℝ) := by
    unfold fccRayCore12; rw [List.map_map]; simp only [Function.comp_def]
    have hterm : (fun k : Fin 12 => green0FCC (k.val • fccRayStep)) =
        fun k : Fin 12 => ((green0Nat k.val k.val 0 : ℤ) : ℝ) / (greenDenom : ℝ) := by
      funext k
      have hkeq : k.val • fccRayStep = k.val • fccRayStep + (0 : ℕ) • fccTransZ2 := by simp
      rw [hkeq, green0FCC_rayZ k.val 0, mul_zero]
    rw [hterm]
    have hl : ∀ l : List (Fin 12),
        (l.map fun k : Fin 12 => ((green0Nat k.val k.val 0 : ℤ) : ℝ) / (greenDenom : ℝ)).sum =
          ((l.map fun k : Fin 12 => green0Nat k.val k.val 0).sum : ℝ) / (greenDenom : ℝ) := by
      intro l; induction l with
      | nil => simp
      | cons y ys ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih, add_div]
    rw [hl (List.finRange 12), green0Nat_rayZ_strict.2]; norm_num
  have hsum_lin : (fccRayCore12.map fun x => 1 + G * M * green0FCC x).sum =
      (fccRayCore12.map fun _ => (1 : ℝ)).sum + G * M * (fccRayCore12.map green0FCC).sum := by
    have hl : ∀ l : List FCC12, (l.map fun x => 1 + G * M * green0FCC x).sum =
        (l.map fun _ => (1 : ℝ)).sum + G * M * (l.map green0FCC).sum := by
      intro l; induction l with
      | nil => simp
      | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    exact hl fccRayCore12
  rw [hsum_lin, hsum_green] at hlt
  have hpos_corr : 0 < G * M * ((150756498494441916 : ℝ) / (greenDenom : ℝ)) := by positivity
  linarith

private lemma fccRay_par_strict (G M : ℝ)
    (hG : 0 < G) (hM : 0 < M) (h2GM : 2 * G * M * green0FCC 0 < 1) :
    (T_ray_FCC G M (fccRayShift fccRayCore7 ((3 : ℕ) • fccTransZ2)) <
       T_ray_FCC G M (fccRayShift fccRayCore7 ((2 : ℕ) • fccTransZ2)) ∧
     T_ray_FCC G M (fccRayShift fccRayCore7 ((2 : ℕ) • fccTransZ2)) <
       T_ray_FCC G M (fccRayShift fccRayCore7 ((1 : ℕ) • fccTransZ2)) ∧
     T_ray_FCC G M (fccRayShift fccRayCore7 ((1 : ℕ) • fccTransZ2)) <
       T_ray_FCC G M fccRayCore7) ∧
    (T_ray_FCC G M (fccRayShift fccRayCore12 ((3 : ℕ) • fccTransZ2)) <
       T_ray_FCC G M (fccRayShift fccRayCore12 ((2 : ℕ) • fccTransZ2)) ∧
     T_ray_FCC G M (fccRayShift fccRayCore12 ((2 : ℕ) • fccTransZ2)) <
       T_ray_FCC G M (fccRayShift fccRayCore12 ((1 : ℕ) • fccTransZ2)) ∧
     T_ray_FCC G M (fccRayShift fccRayCore12 ((1 : ℕ) • fccTransZ2)) <
       T_ray_FCC G M fccRayCore12) ∧
    (T_ray_FCC G M (fccRayShift fccRayCore7 ((3 : ℕ) • fccTransXY)) <
       T_ray_FCC G M (fccRayShift fccRayCore7 ((2 : ℕ) • fccTransXY)) ∧
     T_ray_FCC G M (fccRayShift fccRayCore7 ((2 : ℕ) • fccTransXY)) <
       T_ray_FCC G M (fccRayShift fccRayCore7 ((1 : ℕ) • fccTransXY)) ∧
     T_ray_FCC G M (fccRayShift fccRayCore7 ((1 : ℕ) • fccTransXY)) <
       T_ray_FCC G M fccRayCore7) := by
  have hden_pos : (0 : ℝ) < (greenDenom : ℝ) := by unfold greenDenom; norm_num
  have hZ7 : ∀ m1 m2 : ℕ, (∀ k : Fin 12, green0Nat k.val k.val (2 * m2) < green0Nat k.val k.val (2 * m1)) →
      T_ray_FCC G M (fccRayShift fccRayCore7 (m2 • fccTransZ2)) <
        T_ray_FCC G M (fccRayShift fccRayCore7 (m1 • fccTransZ2)) := by
    intro m1 m2 hm
    unfold T_ray_FCC fccRayShift fccRayCore7
    simp only [List.map_map]
    refine list_sum_map_lt_of_lt _ _ [9, 10, 11, 0, 1, 2, 3] (by simp) fun k hk => ?_
    have hk12 : k < 12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hlt_g : green0FCC (k • fccRayStep + m2 • fccTransZ2) <
        green0FCC (k • fccRayStep + m1 • fccTransZ2) := by
      rw [green0FCC_rayZ k m2, green0FCC_rayZ k m1]
      exact div_lt_div_of_pos_right (by exact_mod_cast hm ⟨k, hk12⟩) hden_pos
    exact (nFCC_pos_and_lt_of_green0_lt hG hM h2GM hlt_g).2.2.2
  have hZ12 : ∀ m1 m2 : ℕ, (∀ k : Fin 12, green0Nat k.val k.val (2 * m2) < green0Nat k.val k.val (2 * m1)) →
      T_ray_FCC G M (fccRayShift fccRayCore12 (m2 • fccTransZ2)) <
        T_ray_FCC G M (fccRayShift fccRayCore12 (m1 • fccTransZ2)) := by
    intro m1 m2 hm
    unfold T_ray_FCC fccRayShift fccRayCore12
    simp only [List.map_map]
    refine list_sum_map_lt_of_lt _ _ (List.finRange 12) (by simp) fun k _ => ?_
    have hlt_g : green0FCC (k.val • fccRayStep + m2 • fccTransZ2) <
        green0FCC (k.val • fccRayStep + m1 • fccTransZ2) := by
      rw [green0FCC_rayZ k.val m2, green0FCC_rayZ k.val m1]
      exact div_lt_div_of_pos_right (by exact_mod_cast hm k) hden_pos
    exact (nFCC_pos_and_lt_of_green0_lt hG hM h2GM hlt_g).2.2.2
  have hXY7 : ∀ m1 m2 : ℕ,
      (∀ k ∈ ([9, 10, 11, 0, 1, 2, 3] : List ℕ),
        green0Nat (k + m2) (k + 11 * m2) 0 < green0Nat (k + m1) (k + 11 * m1) 0) →
      T_ray_FCC G M (fccRayShift fccRayCore7 (m2 • fccTransXY)) <
        T_ray_FCC G M (fccRayShift fccRayCore7 (m1 • fccTransXY)) := by
    intro m1 m2 hm
    unfold T_ray_FCC fccRayShift fccRayCore7
    simp only [List.map_map]
    refine list_sum_map_lt_of_lt _ _ [9, 10, 11, 0, 1, 2, 3] (by simp) fun k hk => ?_
    have hlt_g : green0FCC (k • fccRayStep + m2 • fccTransXY) <
        green0FCC (k • fccRayStep + m1 • fccTransXY) := by
      rw [green0FCC_rayXY k m2, green0FCC_rayXY k m1]
      exact div_lt_div_of_pos_right (by exact_mod_cast hm k hk) hden_pos
    exact (nFCC_pos_and_lt_of_green0_lt hG hM h2GM hlt_g).2.2.2
  have hz7 : fccRayShift fccRayCore7 ((0 : ℕ) • fccTransZ2) = fccRayCore7 := by unfold fccRayShift; simp
  have hz12 : fccRayShift fccRayCore12 ((0 : ℕ) • fccTransZ2) = fccRayCore12 := by unfold fccRayShift; simp
  have hxy7 : fccRayShift fccRayCore7 ((0 : ℕ) • fccTransXY) = fccRayCore7 := by unfold fccRayShift; simp
  refine ⟨⟨hZ7 2 3 fun k => (green0Nat_rayZ_strict.1 k).2.2,
      hZ7 1 2 fun k => (green0Nat_rayZ_strict.1 k).2.1, ?_⟩,
    ⟨hZ12 2 3 fun k => (green0Nat_rayZ_strict.1 k).2.2,
      hZ12 1 2 fun k => (green0Nat_rayZ_strict.1 k).2.1, ?_⟩,
    ⟨hXY7 2 3 fun k hk => (green0Nat_ray7_pos_and_xy_strict k hk).2.2.2,
      hXY7 1 2 fun k hk => (green0Nat_ray7_pos_and_xy_strict k hk).2.2.1, ?_⟩⟩
  · simpa only [hz7] using hZ7 0 1 fun k => (green0Nat_rayZ_strict.1 k).1
  · simpa only [hz12] using hZ12 0 1 fun k => (green0Nat_rayZ_strict.1 k).1
  · simpa only [hxy7] using hXY7 0 1 fun k hk => (green0Nat_ray7_pos_and_xy_strict k hk).2.1

/-- **Theorem 1 (`CRY-085` / `STA-039`, `shape, not a result`):**
Weak-field isotropic refractive index `n_eff γ G M r = 1 + (1 + γ) * G * M / r` with `D = 4`
doubling `1 + γ = rSplit 4 = 2` from `Dim_TraceReversal_Unique_D4_RSplit2` (linked to `DwellFlip_8D`
`Hsin_8d` at `μ = 0` and `NewtonAndRedshift.lapseSchw`), exact Shapiro logarithmic integral via FTC,
strict positivity / symmetry / impact-parameter decay / `2x` Newtonian contrast, and discrete
`FCC12` (`864`-site) Shapiro ray delay over flat-crystal length and displaced parallel rays. -/
theorem ShapiroDelay_EffectiveRefractiveIndex_LogarithmicIntegral_And_FCC12RayDelay :
    ((rSplit 4 = 2 ∧ h00 4 = 1 / 2 ∧ hsp 4 = 1 / 2 ∧
        (∀ D : ℚ, D ≠ 2 → D ≠ 3 → (rSplit D = 2 ↔ D = 4))) ∧
      (∀ γ G M r : ℝ, r ≠ 0 →
        hWeakIso γ G M r 0 0 = 2 * G * M / r ∧
        hWeakIso γ G M r 1 1 = 2 * γ * G * M / r ∧
        hWeakIso γ G M r 0 0 + hWeakIso γ G M r 1 1 = (1 + γ) * (2 * G * M / r) ∧
        (γ = (hsp 4 / h00 4 : ℝ) →
          1 + γ = (rSplit 4 : ℝ) ∧ (rSplit 4 : ℝ) = 2 ∧
          hWeakIso γ G M r 0 0 + hWeakIso γ G M r 1 1 = 2 * (2 * G * M / r))) ∧
      (∀ G M r : ℝ, 0 < r → 2 * G * M < r →
        gWeakIso 0 G M r 0 0 = -(lapseSchw (2 * G * M) r) ^ 2) ∧
      (∀ γ G M r : ℝ,
        HasDerivAt (cExactNull γ G M r) (-(1 + γ) * G * M / r) 0 ∧
        HasDerivAt (nExactNull γ G M r) ((1 + γ) * G * M / r) 0 ∧
        c_loc γ G M r = 1 - (1 + γ) * G * M / r ∧
        n_eff γ G M r = 1 + (1 + γ) * G * M / r ∧
        n_eff 1 G M r - 1 = (rSplit 4 : ℝ) * (n_eff 0 G M r - 1)) ∧
      (∀ k θs θm γ G M r : ℝ,
        (Hsin_8d k 0 θs θm) ^ 2 = (((Real.cos θs * Real.sin k) ^ 2 : ℝ) : ℂ) • 1 ∧
        (Real.cos θs = c_loc γ G M r →
          (Hsin_8d k 0 θs θm) ^ 2 = (((c_loc γ G M r * Real.sin k) ^ 2 : ℝ) : ℂ) • 1 ∧
          HasDerivAt (fun q : ℝ => c_loc γ G M r * Real.sin q) (c_loc γ G M r) 0))) ∧
    ((∀ b x : ℝ, b ≠ 0 → HasDerivAt (shapiroAnti b) (shapiroKernel b x) x) ∧
      (∀ γ G M b x1 x2 : ℝ, b ≠ 0 →
        shapiroDelay γ G M b x1 x2 =
          ∫ x in (-x1)..x2, (n_eff γ G M (Real.sqrt (x ^ 2 + b ^ 2)) - 1) ∧
        shapiroDelay γ G M b x1 x2 = shapiroDelayClosed γ G M b x1 x2) ∧
      (∀ G M b x1 x2 : ℝ, 0 < G → 0 < M → 0 < b → 0 < x1 → 0 < x2 →
        0 < shapiroDelay 1 G M b x1 x2 ∧
        shapiroDelay 1 G M b x1 x2 =
          2 * G * M * Real.log ((x2 + Real.sqrt (x2 ^ 2 + b ^ 2)) *
            (x1 + Real.sqrt (x1 ^ 2 + b ^ 2)) / b ^ 2) ∧
        shapiroDelay 1 G M b x1 x2 = (rSplit 4 : ℝ) * shapiroDelay 0 G M b x1 x2 ∧
        shapiroDelay 1 G M b x1 x2 = 2 * shapiroDelay 0 G M b x1 x2) ∧
      (∀ γ G M b x1 x2 : ℝ, shapiroDelay γ G M b x1 x2 = shapiroDelay γ G M b x2 x1) ∧
      (∀ G M b1 b2 x1 x2 : ℝ, 0 < G → 0 < M → 0 < b1 → b1 < b2 → 0 < x1 → 0 < x2 →
        shapiroDelay 1 G M b2 x1 x2 < shapiroDelay 1 G M b1 x1 x2)) ∧
    ((IsFCCRay fccRayCore7 ∧ (0 : FCC12) ∈ fccRayCore7 ∧ fccRayCore7.length = 7) ∧
      (IsFCCRay fccRayCore12 ∧ (0 : FCC12) ∈ fccRayCore12 ∧ fccRayCore12.length = 12) ∧
      (∀ (ray : List FCC12) (b : FCC12), IsFCCRay ray → IsFCCRay (fccRayShift ray b)) ∧
      (∀ G M : ℝ, 0 < G → 0 < M → 2 * G * M * green0FCC 0 < 1 →
        (0 < N_FCC G M 0 ∧ N_FCC G M 0 < 1 ∧ 1 < N_FCC G M ((6 : ℕ) • fccRayStep)) ∧
        (∀ x ∈ fccRayCore7, 0 < N_FCC G M x ∧ N_FCC G M x < 1) ∧
        (fccRayCore7.length : ℝ) < T_ray_FCC G M fccRayCore7 ∧
        (fccRayCore12.length : ℝ) < T_ray_FCC G M fccRayCore12 ∧
        (T_ray_FCC G M (fccRayShift fccRayCore7 ((3 : ℕ) • fccTransZ2)) <
           T_ray_FCC G M (fccRayShift fccRayCore7 ((2 : ℕ) • fccTransZ2)) ∧
         T_ray_FCC G M (fccRayShift fccRayCore7 ((2 : ℕ) • fccTransZ2)) <
           T_ray_FCC G M (fccRayShift fccRayCore7 ((1 : ℕ) • fccTransZ2)) ∧
         T_ray_FCC G M (fccRayShift fccRayCore7 ((1 : ℕ) • fccTransZ2)) <
           T_ray_FCC G M fccRayCore7) ∧
        (T_ray_FCC G M (fccRayShift fccRayCore12 ((3 : ℕ) • fccTransZ2)) <
           T_ray_FCC G M (fccRayShift fccRayCore12 ((2 : ℕ) • fccTransZ2)) ∧
         T_ray_FCC G M (fccRayShift fccRayCore12 ((2 : ℕ) • fccTransZ2)) <
           T_ray_FCC G M (fccRayShift fccRayCore12 ((1 : ℕ) • fccTransZ2)) ∧
         T_ray_FCC G M (fccRayShift fccRayCore12 ((1 : ℕ) • fccTransZ2)) <
           T_ray_FCC G M fccRayCore12) ∧
        (T_ray_FCC G M (fccRayShift fccRayCore7 ((3 : ℕ) • fccTransXY)) <
           T_ray_FCC G M (fccRayShift fccRayCore7 ((2 : ℕ) • fccTransXY)) ∧
         T_ray_FCC G M (fccRayShift fccRayCore7 ((2 : ℕ) • fccTransXY)) <
           T_ray_FCC G M (fccRayShift fccRayCore7 ((1 : ℕ) • fccTransXY)) ∧
         T_ray_FCC G M (fccRayShift fccRayCore7 ((1 : ℕ) • fccTransXY)) <
           T_ray_FCC G M fccRayCore7))) := by
  rcases Dim_TraceReversal_Unique_D4_RSplit2 with ⟨_, hDimRat, _, _, _, hh00, hhsp, hr4, _⟩
  have hDw := DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2
  have hrSplit4 : (rSplit 4 : ℝ) = 2 := by exact_mod_cast hr4
  have h004 : (h00 4 : ℝ) = 1 / 2 := by
    have h := congrArg (Rat.cast : ℚ → ℝ) hh00; simpa using h
  have hsp4 : (hsp 4 : ℝ) = 1 / 2 := by
    have h := congrArg (Rat.cast : ℚ → ℝ) hhsp; simpa using h
  refine ⟨⟨⟨hr4, hh00, hhsp, fun D hD2 hD3 => (hDimRat D hD2 hD3).2.2.2⟩, ?_, ?_, ?_, ?_⟩,
    ⟨fun b x hb => hasDerivAt_shapiroAnti b hb x, ?_, ?_, shapiroDelay_symm, shapiroDelay_decay_b⟩,
    ⟨fccRayCore7_isRay, fccRayCore12_isRay, fccRayShift_isRay, ?_⟩⟩
  · intro γ G M r _hr
    have hh0 : hWeakIso γ G M r 0 0 = 2 * G * M / r := by
      simp [hWeakIso, gWeakIso, eta4, Phi_N]; ring
    have hh1 : hWeakIso γ G M r 1 1 = 2 * γ * G * M / r := by
      simp [hWeakIso, gWeakIso, eta4, Phi_N]; ring
    refine ⟨hh0, hh1, by rw [hh0, hh1]; ring, fun hγ => ?_⟩
    have hγ1 : γ = 1 := by rw [hγ, hsp4, h004]; norm_num
    refine ⟨by rw [hγ1, hrSplit4]; ring, hrSplit4, by rw [hh0, hh1, hγ1]; ring⟩
  · intro G M r hr h2GM
    have hrad : 0 ≤ 1 - 2 * G * M / r := by linarith [(div_lt_one hr).mpr h2GM]
    simp [gWeakIso, lapseSchw, Phi_N]
    rw [Real.sq_sqrt hrad]; field_simp [hr.ne']; ring
  · intro γ G M r
    refine ⟨hasDerivAt_cExactNull γ G M r, hasDerivAt_nExactNull γ G M r, rfl, rfl, ?_⟩
    unfold n_eff; rw [hrSplit4]; ring
  · intro k θs θm γ G M r
    have hspec := (hDw k 0 θs θm).2.2.2.1
    simp only [Real.sin_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hspec
    refine ⟨hspec, fun hcos => ?_⟩
    rw [hcos] at hspec
    refine ⟨hspec, ?_⟩
    have hid0 : HasDerivAt (fun q : ℝ => q) 1 0 := hasDerivAt_id 0
    have hsin0 : HasDerivAt Real.sin 1 0 := by simpa [Real.cos_zero] using hid0.sin
    convert hsin0.const_mul (c_loc γ G M r) using 1; ring
  · intro γ G M b x1 x2 hb
    have hint : ∫ x in (-x1)..x2, (n_eff γ G M (Real.sqrt (x ^ 2 + b ^ 2)) - 1) =
        shapiroDelay γ G M b x1 x2 := by
      have hfn : (fun x : ℝ => n_eff γ G M (Real.sqrt (x ^ 2 + b ^ 2)) - 1) =
          fun x : ℝ => ((1 + γ) * G * M) * shapiroKernel b x := by
        funext x; unfold n_eff shapiroKernel; ring
      rw [hfn, intervalIntegral.integral_const_mul]; rfl
    refine ⟨hint.symm, ?_⟩
    unfold shapiroDelay shapiroDelayClosed; rw [shapiro_integral_eq b x1 x2 hb]
  · intro G M b x1 x2 hG hM hb hx1 hx2
    have h1 : shapiroDelay 1 G M b x1 x2 =
        2 * G * M * Real.log ((x2 + Real.sqrt (x2 ^ 2 + b ^ 2)) *
          (x1 + Real.sqrt (x1 ^ 2 + b ^ 2)) / b ^ 2) := by
      unfold shapiroDelay; rw [shapiro_integral_eq b x1 x2 hb.ne']; ring
    have h0 : shapiroDelay 0 G M b x1 x2 =
        G * M * Real.log ((x2 + Real.sqrt (x2 ^ 2 + b ^ 2)) *
          (x1 + Real.sqrt (x1 ^ 2 + b ^ 2)) / b ^ 2) := by
      unfold shapiroDelay; rw [shapiro_integral_eq b x1 x2 hb.ne']; ring
    have hpos_log := shapiro_log_pos b x1 x2 hb hx1 hx2
    exact ⟨by rw [h1]; positivity, h1, by rw [h1, h0, hrSplit4]; ring, by rw [h1, h0]; ring⟩
  · intro G M hG hM h2GM
    obtain ⟨hclock, hsite, hT7⟩ := fccRay_core7_and_clock G M hG hM h2GM
    have hT12 := fccRay_core12_delay G M hG hM h2GM
    obtain ⟨hZ7, hZ12, hXY7⟩ := fccRay_par_strict G M hG hM h2GM
    exact ⟨hclock, hsite, hT7, hT12, hZ7, hZ12, hXY7⟩

/-! ## §3 Fermat light bending (`4 G M / b`) and exact Schwarzschild null Binet ODE (`CRY-086`) -/

/-- Antiderivative `x / (b^2 √(x^2 + b^2))` for the eikonal transverse deflection integral. -/
noncomputable def fermatAnti (b x : ℝ) : ℝ :=
  x / (b ^ 2 * Real.sqrt (x ^ 2 + b ^ 2))

/-- Eikonal transverse deflection kernel `1 / ((x^2 + b^2) √(x^2 + b^2))`. -/
noncomputable def fermatKernel (b x : ℝ) : ℝ :=
  1 / ((x ^ 2 + b ^ 2) * Real.sqrt (x ^ 2 + b ^ 2))

/-- Weak-field eikonal deflection angle `(1 + γ) * (2 * G * M / b)`. -/
noncomputable def deflectionAngle (γ G M b : ℝ) : ℝ :=
  (1 + γ) * (2 * G * M / b)

/-- Conserved first-order Schwarzschild null Binet invariant `(u')^2 + u^2 (1 - 2 G M u)`. -/
noncomputable def nullBinetInvariant (G M : ℝ) (u u' : ℝ → ℝ) (φ : ℝ) : ℝ :=
  (u' φ) ^ 2 + (u φ) ^ 2 * (1 - 2 * G * M * u φ)

/-- Flat-space (`M = 0`) straight-line null trajectory `u0(φ) = sin φ / b`. -/
noncomputable def u0Null (b φ : ℝ) : ℝ := Real.sin φ / b
noncomputable def u0Null' (b φ : ℝ) : ℝ := Real.cos φ / b
noncomputable def u0Null'' (b φ : ℝ) : ℝ := -Real.sin φ / b

/-- Leading `O(G M / b)` perturbative Schwarzschild null orbit `u1(φ) = sin φ / b + (G M / b^2)(1 + cos^2 φ)`. -/
noncomputable def u1Null (G M b φ : ℝ) : ℝ :=
  Real.sin φ / b + (G * M / b ^ 2) * (1 + Real.cos φ ^ 2)

noncomputable def u1Null' (G M b φ : ℝ) : ℝ :=
  Real.cos φ / b - (2 * G * M / b ^ 2) * Real.cos φ * Real.sin φ

noncomputable def u1Null'' (G M b φ : ℝ) : ℝ :=
  -Real.sin φ / b + (2 * G * M / b ^ 2) * (Real.sin φ ^ 2 - Real.cos φ ^ 2)

private lemma hasDerivAt_fermatAnti (b : ℝ) (hb : b ≠ 0) (x : ℝ) :
    HasDerivAt (fermatAnti b) (fermatKernel b x) x := by
  have hS_pos : 0 < x ^ 2 + b ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_iff.mpr hb)
  have hR_pos : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hS_pos
  have hid : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
  have hS : HasDerivAt (fun u : ℝ => u ^ 2 + b ^ 2) (2 * x) x := by
    convert (hid.fun_pow 2).add_const (b ^ 2) using 1; ring
  have hR : HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 2 + b ^ 2))
      (x / Real.sqrt (x ^ 2 + b ^ 2)) x := by
    convert hS.sqrt hS_pos.ne' using 1; field_simp [hR_pos.ne']
  have hq := hid.fun_div (hR.const_mul (b ^ 2)) (mul_ne_zero (pow_ne_zero 2 hb) hR_pos.ne')
  have hfun : (fun u : ℝ => u / (b ^ 2 * Real.sqrt (u ^ 2 + b ^ 2))) = fermatAnti b := rfl
  rw [hfun] at hq
  convert hq using 1
  unfold fermatKernel
  field_simp [hb, hS_pos.ne', hR_pos.ne']; rw [Real.sq_sqrt hS_pos.le]; ring

private lemma hasDerivAt_neff_trans (γ G M x b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun b' : ℝ => n_eff γ G M (Real.sqrt (x ^ 2 + b' ^ 2)))
      (-(1 + γ) * G * M * b * fermatKernel b x) b := by
  have hS_pos : 0 < x ^ 2 + b ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hb)
  have hR_pos : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hS_pos
  have hid : HasDerivAt (fun u : ℝ => u) 1 b := hasDerivAt_id b
  have hS : HasDerivAt (fun u : ℝ => x ^ 2 + u ^ 2) (2 * b) b := by
    convert (hasDerivAt_const b (x ^ 2)).fun_add (hid.fun_pow 2) using 1; ring
  have hR : HasDerivAt (fun u : ℝ => Real.sqrt (x ^ 2 + u ^ 2))
      (b / Real.sqrt (x ^ 2 + b ^ 2)) b := by
    convert hS.sqrt hS_pos.ne' using 1; field_simp [hR_pos.ne']
  have hinv : HasDerivAt (fun u : ℝ => 1 / Real.sqrt (x ^ 2 + u ^ 2))
      (-b / ((x ^ 2 + b ^ 2) * Real.sqrt (x ^ 2 + b ^ 2))) b := by
    convert (hasDerivAt_const b (1 : ℝ)).fun_div hR hR_pos.ne' using 1
    field_simp [hS_pos.ne', hR_pos.ne']; rw [Real.sq_sqrt hS_pos.le]; ring
  have hneff := (hasDerivAt_const b (1 : ℝ)).fun_add (hinv.const_mul ((1 + γ) * G * M))
  have hfun : (fun u : ℝ => 1 + (1 + γ) * G * M * (1 / Real.sqrt (x ^ 2 + u ^ 2))) =
      fun u : ℝ => n_eff γ G M (Real.sqrt (x ^ 2 + u ^ 2)) := by
    funext u; unfold n_eff; ring
  rw [hfun] at hneff
  convert hneff using 1; unfold fermatKernel; ring

private lemma fermat_integral_eq (b L : ℝ) (hb : b ≠ 0) :
    ∫ x in (-L)..L, b * fermatKernel b x =
      2 * L / (b * Real.sqrt (L ^ 2 + b ^ 2)) := by
  have hcont : Continuous (fermatKernel b) := by
    unfold fermatKernel
    refine continuous_const.div
      (((continuous_pow 2).add continuous_const).mul
        (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))) fun x => ?_
    have hS : 0 < x ^ 2 + b ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_iff.mpr hb)
    exact (mul_pos hS (Real.sqrt_pos.mpr hS)).ne'
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_fermatAnti b hb x) (hcont.intervalIntegrable (-L) L)]
  unfold fermatAnti
  have hR_pos : 0 < Real.sqrt (L ^ 2 + b ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg L) (sq_pos_iff.mpr hb))
  rw [show (-L) ^ 2 + b ^ 2 = L ^ 2 + b ^ 2 by ring]
  field_simp [hb, hR_pos.ne']; ring

private lemma fermat_integral_tendsto (b : ℝ) (hb : 0 < b) :
    Tendsto (fun L : ℝ => ∫ x in (-L)..L, b * fermatKernel b x) atTop (𝓝 (2 / b)) := by
  rw [show (fun L : ℝ => ∫ x in (-L)..L, b * fermatKernel b x) =
      fun L : ℝ => 2 * L / (b * Real.sqrt (L ^ 2 + b ^ 2)) from
    funext fun L => fermat_integral_eq b L hb.ne']
  have hdiv : Tendsto (fun L : ℝ => b ^ 2 / L ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun L : ℝ => b ^ 2 * (L⁻¹) ^ 2) atTop (𝓝 (b ^ 2 * (0 : ℝ) ^ 2)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow 2)
    rw [show b ^ 2 * (0 : ℝ) ^ 2 = 0 by norm_num] at h0
    exact h0.congr fun L => by rw [div_eq_mul_inv, inv_pow]
  have hrad : Tendsto (fun L : ℝ => Real.sqrt (1 + b ^ 2 / L ^ 2)) atTop (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).sqrt
    rwa [show Real.sqrt ((1 : ℝ) + 0) = 1 by norm_num] at h1
  have hquot : Tendsto (fun L : ℝ => (2 / b) / Real.sqrt (1 + b ^ 2 / L ^ 2)) atTop (𝓝 (2 / b)) := by
    have h2 := (tendsto_const_nhds (x := 2 / b)).div hrad one_ne_zero
    rwa [div_one] at h2
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have hL_pos : 0 < L := by linarith
  have hrt1 : 0 < Real.sqrt (1 + b ^ 2 / L ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrt2 : Real.sqrt (L ^ 2 + b ^ 2) = L * Real.sqrt (1 + b ^ 2 / L ^ 2) := by
    rw [show L ^ 2 + b ^ 2 = L ^ 2 * (1 + b ^ 2 / L ^ 2) by field_simp [hL_pos.ne'],
      Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL_pos.le]
  rw [hrt2]; field_simp [hb.ne', hL_pos.ne', hrt1.ne']

private lemma hasDerivAt_nullBinetInvariant {G M : ℝ} {u u' u'' : ℝ → ℝ} {φ : ℝ}
    (hu : HasDerivAt u (u' φ) φ) (hu' : HasDerivAt u' (u'' φ) φ) :
    HasDerivAt (nullBinetInvariant G M u u')
      (2 * u' φ * (u'' φ + u φ - 3 * G * M * (u φ) ^ 2)) φ := by
  have hlin : HasDerivAt (fun s => 1 - 2 * G * M * u s) (-2 * G * M * u' φ) φ := by
    convert (hasDerivAt_const φ (1 : ℝ)).fun_sub (hu.const_mul (2 * G * M)) using 1; ring
  have hsum := (hu'.fun_pow 2).fun_add ((hu.fun_pow 2).fun_mul hlin)
  have hfun : (fun s => (u' s) ^ 2 + (u s) ^ 2 * (1 - 2 * G * M * u s)) =
      nullBinetInvariant G M u u' := rfl
  rw [hfun] at hsum
  convert hsum using 1; ring

private lemma hasDerivAt_u0Null (b φ : ℝ) :
    HasDerivAt (u0Null b) (u0Null' b φ) φ ∧ HasDerivAt (u0Null' b) (u0Null'' b φ) φ := by
  have hid : HasDerivAt (fun s : ℝ => s) 1 φ := hasDerivAt_id φ
  have h1 := hid.sin.div_const b
  have h2 := hid.cos.div_const b
  rw [show (fun s => Real.sin s / b) = u0Null b from rfl] at h1
  rw [show (fun s => Real.cos s / b) = u0Null' b from rfl] at h2
  exact ⟨by convert h1 using 1; unfold u0Null'; ring,
    by convert h2 using 1; unfold u0Null''; ring⟩

private lemma hasDerivAt_u1Null (G M b φ : ℝ) :
    HasDerivAt (u1Null G M b) (u1Null' G M b φ) φ ∧ HasDerivAt (u1Null' G M b) (u1Null'' G M b φ) φ := by
  have hid : HasDerivAt (fun s : ℝ => s) 1 φ := hasDerivAt_id φ
  have hd1 := (hid.sin.div_const b).fun_add
    (((hasDerivAt_const φ (1 : ℝ)).fun_add (hid.cos.fun_pow 2)).const_mul (G * M / b ^ 2))
  rw [show (fun s => Real.sin s / b + (G * M / b ^ 2) * (1 + Real.cos s ^ 2)) =
      u1Null G M b from rfl] at hd1
  have hd2 := (hid.cos.div_const b).fun_sub ((hid.cos.fun_mul hid.sin).const_mul (2 * G * M / b ^ 2))
  rw [show (fun s => Real.cos s / b - (2 * G * M / b ^ 2) * (Real.cos s * Real.sin s)) =
      u1Null' G M b from by funext s; unfold u1Null'; ring] at hd2
  exact ⟨by convert hd1 using 1; unfold u1Null'; ring,
    by convert hd2 using 1; unfold u1Null''; ring⟩

private lemma hasDerivAt_u1_asymptotes (G b : ℝ) (_hb : b ≠ 0) :
    HasDerivAt (fun m : ℝ => u1Null G m b (-(2 * G * m / b))) 0 0 ∧
    HasDerivAt (fun m : ℝ => u1Null G m b (Real.pi + 2 * G * m / b)) 0 0 := by
  have hid0 : HasDerivAt (fun m : ℝ => m) 1 0 := hasDerivAt_id 0
  have hgm : HasDerivAt (fun m : ℝ => G * m / b ^ 2) (G / b ^ 2) 0 := by
    convert (hid0.const_mul G).div_const (b ^ 2) using 1; ring
  have hα : HasDerivAt (fun m : ℝ => -(2 * G * m / b)) (-(2 * G / b)) 0 := by
    convert ((hid0.const_mul (2 * G)).div_const b).neg using 1; ring
  have hin : HasDerivAt (fun m : ℝ => u1Null G m b (-(2 * G * m / b))) 0 0 := by
    have hsin : HasDerivAt (fun m : ℝ => Real.sin (-(2 * G * m / b)) / b) (-(2 * G / b ^ 2)) 0 := by
      convert hα.sin.div_const b using 1
      simp only [mul_zero, zero_div, neg_zero, Real.cos_zero]; ring
    have hcos : HasDerivAt (fun m : ℝ => 1 + Real.cos (-(2 * G * m / b)) ^ 2) 0 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hα.cos).fun_pow 2) using 1
      simp only [mul_zero, zero_div, neg_zero, Real.sin_zero]; ring
    have hsum := hsin.fun_add (hgm.fun_mul hcos)
    rw [show (fun m : ℝ => Real.sin (-(2 * G * m / b)) / b +
        (G * m / b ^ 2) * (1 + Real.cos (-(2 * G * m / b)) ^ 2)) =
        fun m : ℝ => u1Null G m b (-(2 * G * m / b)) from rfl] at hsum
    convert hsum using 1
    simp only [mul_zero, zero_div, neg_zero, Real.cos_zero]; ring
  have hβ : HasDerivAt (fun m : ℝ => Real.pi + 2 * G * m / b) (2 * G / b) 0 := by
    convert (hasDerivAt_const (0 : ℝ) Real.pi).fun_add ((hid0.const_mul (2 * G)).div_const b) using 1; ring
  have hout : HasDerivAt (fun m : ℝ => u1Null G m b (Real.pi + 2 * G * m / b)) 0 0 := by
    have hsin : HasDerivAt (fun m : ℝ => Real.sin (Real.pi + 2 * G * m / b) / b) (-(2 * G / b ^ 2)) 0 := by
      convert hβ.sin.div_const b using 1
      simp only [mul_zero, zero_div, add_zero, Real.cos_pi]; ring
    have hcos : HasDerivAt (fun m : ℝ => 1 + Real.cos (Real.pi + 2 * G * m / b) ^ 2) 0 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hβ.cos).fun_pow 2) using 1
      simp only [mul_zero, zero_div, add_zero, Real.sin_pi]; ring
    have hsum := hsin.fun_add (hgm.fun_mul hcos)
    rw [show (fun m : ℝ => Real.sin (Real.pi + 2 * G * m / b) / b +
        (G * m / b ^ 2) * (1 + Real.cos (Real.pi + 2 * G * m / b) ^ 2)) =
        fun m : ℝ => u1Null G m b (Real.pi + 2 * G * m / b) from rfl] at hsum
    convert hsum using 1
    simp only [mul_zero, zero_div, add_zero, Real.cos_pi]; ring
  exact ⟨hin, hout⟩

/-- **Theorem 2 (`CRY-086` / `STA-041`, `shape, not a result`):**
Fermat / eikonal gravitational light bending from `n_eff` (`2 / b` infinite-path limit,
`4 * G * M / b` at `D = 4` `rSplit 4 = 2` vs `2 * G * M / b` Newtonian, achromatic `ω`-independence
linked to `Hsin_8d` `μ = 0`, discrete `FCC12` transverse `Phi_FCC` / `1 / N_FCC` gradient), and exact
Schwarzschild null Binet orbit ODE `u'' + u = 3 * G * M * u^2` with `M = 0` straight line `sin φ / b`
and leading perturbative solution `u1Null` yielding `4 * G * M / b` asymptotic deflection. -/
theorem LightBending_FermatDeflection_FactorTwoFromD4_And_NullBinetEquation :
    ((∀ γ G M x b : ℝ, 0 < b →
        HasDerivAt (fun b' : ℝ => n_eff γ G M (Real.sqrt (x ^ 2 + b' ^ 2)))
          (-(1 + γ) * G * M * b * fermatKernel b x) b) ∧
      (∀ b x : ℝ, b ≠ 0 → HasDerivAt (fermatAnti b) (fermatKernel b x) x) ∧
      (∀ b L : ℝ, b ≠ 0 →
        ∫ x in (-L)..L, b * fermatKernel b x = 2 * L / (b * Real.sqrt (L ^ 2 + b ^ 2))) ∧
      (∀ b : ℝ, 0 < b →
        Tendsto (fun L : ℝ => ∫ x in (-L)..L, b * fermatKernel b x) atTop (𝓝 (2 / b))) ∧
      (∀ γ G M b : ℝ, 0 < b →
        Tendsto (fun L : ℝ => (1 + γ) * G * M * ∫ x in (-L)..L, b * fermatKernel b x)
          atTop (𝓝 (deflectionAngle γ G M b)) ∧
        Tendsto (fun L : ℝ => ∫ x in (-L)..L, (-(1 + γ) * G * M * b * fermatKernel b x))
          atTop (𝓝 (-deflectionAngle γ G M b)))) ∧
    ((∀ G M b : ℝ, 0 < G → 0 < M → 0 < b →
        deflectionAngle 0 G M b = 2 * G * M / b ∧
        deflectionAngle 1 G M b = 4 * G * M / b ∧
        0 < deflectionAngle 1 G M b ∧
        deflectionAngle 1 G M b = (rSplit 4 : ℝ) * deflectionAngle 0 G M b ∧
        deflectionAngle 1 G M b = 2 * deflectionAngle 0 G M b ∧
        deflectionAngle 1 G M b = 2 * G * M / b + 2 * G * M / b) ∧
      (∀ G M b1 b2 lam : ℝ, 0 < G → 0 < M → 0 < b1 → b1 < b2 → 0 < lam →
        deflectionAngle 1 G M b2 < deflectionAngle 1 G M b1 ∧
        deflectionAngle 1 G M (lam * b1) = deflectionAngle 1 G M b1 / lam) ∧
      (∀ θs ω : ℝ, 0 < ω →
        Tendsto (fun ε : ℝ => (Real.cos θs * Real.sin (ω * ε)) / (ω * ε)) (𝓝[≠] 0) (𝓝 (Real.cos θs))) ∧
      (∀ G M : ℝ, 0 < G → 0 < M → 2 * G * M * green0FCC 0 < 1 → ∀ k : Fin 12,
        Phi_FCC G M (k.val • fccRayStep) < Phi_FCC G M (k.val • fccRayStep + (1 : ℕ) • fccTransZ2) ∧
        1 / N_FCC G M (k.val • fccRayStep + (1 : ℕ) • fccTransZ2) <
          1 / N_FCC G M (k.val • fccRayStep))) ∧
    ((∀ (G M b : ℝ) (u u' u'' : ℝ → ℝ) (φ : ℝ),
        (∀ ψ, HasDerivAt u (u' ψ) ψ) →
        (∀ ψ, HasDerivAt u' (u'' ψ) ψ) →
        (∀ ψ, nullBinetInvariant G M u u' ψ = 1 / b ^ 2) →
        2 * u' φ * (u'' φ + u φ - 3 * G * M * (u φ) ^ 2) = 0 ∧
        (u' φ ≠ 0 → u'' φ + u φ = 3 * G * M * (u φ) ^ 2)) ∧
      (∀ G b φ : ℝ, b ≠ 0 →
        HasDerivAt (u0Null b) (u0Null' b φ) φ ∧
        HasDerivAt (u0Null' b) (u0Null'' b φ) φ ∧
        u0Null'' b φ + u0Null b φ = 0 ∧
        nullBinetInvariant G 0 (u0Null b) (u0Null' b) φ = 1 / b ^ 2 ∧
        u0Null b 0 = 0 ∧ u0Null b Real.pi = 0) ∧
      (∀ G M b φ : ℝ, b ≠ 0 →
        HasDerivAt (u1Null G M b) (u1Null' G M b φ) φ ∧
        HasDerivAt (u1Null' G M b) (u1Null'' G M b φ) φ ∧
        u1Null'' G M b φ + u1Null G M b φ = 3 * G * M * (u0Null b φ) ^ 2) ∧
      (∀ G M b : ℝ, b ≠ 0 →
        u1Null G M b (Real.pi / 2) = 1 / b + G * M / b ^ 2 ∧
        (∀ φ : ℝ, (u1Null G M b 0 + u1Null' G M b 0 * φ = 0 ↔ φ = -(2 * G * M / b))) ∧
        (∀ φ : ℝ, (u1Null G M b Real.pi + u1Null' G M b Real.pi * (φ - Real.pi) = 0 ↔
          φ = Real.pi + 2 * G * M / b)) ∧
        (Real.pi + 2 * G * M / b) - (-(2 * G * M / b)) - Real.pi = 4 * G * M / b ∧
        u1Null G M b (-(2 * G * M / b)) = u1Null G M b (Real.pi + 2 * G * M / b) ∧
        HasDerivAt (fun m : ℝ => u1Null G m b (-(2 * G * m / b))) 0 0 ∧
        HasDerivAt (fun m : ℝ => u1Null G m b (Real.pi + 2 * G * m / b)) 0 0 ∧
        Tendsto (fun m : ℝ => u1Null G m b (-(2 * G * m / b)) / m) (𝓝[≠] 0) (𝓝 0) ∧
        Tendsto (fun m : ℝ => u1Null G m b (Real.pi + 2 * G * m / b) / m) (𝓝[≠] 0) (𝓝 0))) := by
  rcases Dim_TraceReversal_Unique_D4_RSplit2 with ⟨_, _, _, _, _, _, _, hr4, _⟩
  have hrSplit4 : (rSplit 4 : ℝ) = 2 := by exact_mod_cast hr4
  have hden_pos : (0 : ℝ) < (greenDenom : ℝ) := by unfold greenDenom; norm_num
  refine ⟨⟨hasDerivAt_neff_trans, fun b x hb => hasDerivAt_fermatAnti b hb x, fermat_integral_eq,
      fermat_integral_tendsto, fun γ G M b hb => ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · have hpos : Tendsto (fun L : ℝ => (1 + γ) * G * M * ∫ x in (-L)..L, b * fermatKernel b x)
        atTop (𝓝 (deflectionAngle γ G M b)) := by
      convert (fermat_integral_tendsto b hb).const_mul ((1 + γ) * G * M) using 1
      unfold deflectionAngle; ring
    have hneg : Tendsto (fun L : ℝ => ∫ x in (-L)..L, (-(1 + γ) * G * M * b * fermatKernel b x))
        atTop (𝓝 (-deflectionAngle γ G M b)) := by
      have heq : (fun L : ℝ => ∫ x in (-L)..L, (-(1 + γ) * G * M * b * fermatKernel b x)) =
          fun L : ℝ => -((1 + γ) * G * M * ∫ x in (-L)..L, b * fermatKernel b x) := by
        funext L
        rw [show (fun x : ℝ => -(1 + γ) * G * M * b * fermatKernel b x) =
            fun x : ℝ => (-((1 + γ) * G * M)) * (b * fermatKernel b x) from by funext x; ring,
          intervalIntegral.integral_const_mul]; ring
      rw [heq]; exact hpos.neg
    exact ⟨hpos, hneg⟩
  · intro G M b hG hM hb
    have h0 : deflectionAngle 0 G M b = 2 * G * M / b := by unfold deflectionAngle; ring
    have h1 : deflectionAngle 1 G M b = 4 * G * M / b := by unfold deflectionAngle; ring
    exact ⟨h0, h1, by rw [h1]; positivity, by rw [h1, h0, hrSplit4]; ring,
      by rw [h1, h0]; ring, by rw [h1]; ring⟩
  · intro G M b1 b2 lam hG hM hb1 hb12 hlam
    unfold deflectionAngle
    exact ⟨by have hlt := div_lt_div_of_pos_left (by positivity : 0 < 2 * G * M) hb1 hb12; linarith,
      by field_simp [hb1.ne', hlam.ne']⟩
  · intro θs ω hω
    have hid0 : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id 0
    have hlin : HasDerivAt (fun ε : ℝ => ω * ε) ω 0 := by simpa using hid0.const_mul ω
    have hdiv : Tendsto (fun ε : ℝ => Real.sin (ω * ε) / (ω * ε)) (𝓝[≠] 0) (𝓝 1) := by
      have hsc := hlin.sin.tendsto_slope_zero.div_const ω
      rw [show (Real.cos (ω * 0) * ω) / ω = 1 by simp [hω.ne']] at hsc
      refine hsc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [zero_add, mul_zero, Real.sin_zero, sub_zero, smul_eq_mul]; field_simp [hε, hω.ne']
    have hmul := hdiv.const_mul (Real.cos θs)
    rw [mul_one] at hmul
    exact hmul.congr fun ε => by ring
  · intro G M hG hM h2GM k
    have hlt_g : green0FCC (k.val • fccRayStep + (1 : ℕ) • fccTransZ2) <
        green0FCC (k.val • fccRayStep) := by
      have hg0 : green0FCC (k.val • fccRayStep) =
          ((green0Nat k.val k.val 0 : ℤ) : ℝ) / (greenDenom : ℝ) := by
        simpa using green0FCC_rayZ k.val 0
      rw [green0FCC_rayZ k.val 1, hg0, mul_one]
      exact div_lt_div_of_pos_right (by exact_mod_cast (green0Nat_rayZ_strict.1 k).1) hden_pos
    have hPhi_lt : Phi_FCC G M (k.val • fccRayStep) <
        Phi_FCC G M (k.val • fccRayStep + (1 : ℕ) • fccTransZ2) := by
      unfold Phi_FCC; nlinarith [mul_pos hG hM]
    exact ⟨hPhi_lt, (nFCC_pos_and_lt_of_green0_lt hG hM h2GM hlt_g).2.2.2⟩
  · intro G M b u u' u'' φ hu hu' hinv
    have hd := hasDerivAt_nullBinetInvariant (G := G) (M := M) (hu φ) (hu' φ)
    have hc : HasDerivAt (nullBinetInvariant G M u u') 0 φ := by
      rw [show nullBinetInvariant G M u u' = fun _ => 1 / b ^ 2 from funext hinv]
      exact hasDerivAt_const φ (1 / b ^ 2)
    have h0 : 2 * u' φ * (u'' φ + u φ - 3 * G * M * (u φ) ^ 2) = 0 := hd.unique hc
    refine ⟨h0, fun hup => ?_⟩
    rcases mul_eq_zero.mp h0 with h2 | hsub
    · exact absurd h2 (mul_ne_zero two_ne_zero hup)
    · linarith
  · intro G b φ hb
    obtain ⟨hd0, hd1⟩ := hasDerivAt_u0Null b φ
    refine ⟨hd0, hd1, by unfold u0Null'' u0Null; ring, ?_, by unfold u0Null; simp, by unfold u0Null; simp⟩
    unfold nullBinetInvariant u0Null u0Null'
    rw [mul_zero, zero_mul, sub_zero, mul_one, div_pow, div_pow, ← add_div, Real.cos_sq_add_sin_sq φ]
  · intro G M b φ hb
    obtain ⟨hd0, hd1⟩ := hasDerivAt_u1Null G M b φ
    refine ⟨hd0, hd1, ?_⟩
    unfold u1Null'' u1Null u0Null
    have hsc : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
    field_simp [hb]
    rw [hsc]
    ring
  · intro G M b hb
    have hu1_pi2 : u1Null G M b (Real.pi / 2) = 1 / b + G * M / b ^ 2 := by
      unfold u1Null; rw [Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    have hu1_0 : u1Null G M b 0 = 2 * G * M / b ^ 2 := by unfold u1Null; simp; ring
    have hu1p_0 : u1Null' G M b 0 = 1 / b := by unfold u1Null'; simp
    have hu1_pi : u1Null G M b Real.pi = 2 * G * M / b ^ 2 := by unfold u1Null; simp; ring
    have hu1p_pi : u1Null' G M b Real.pi = -(1 / b) := by unfold u1Null'; simp; ring
    have hin_iff : ∀ φ : ℝ, u1Null G M b 0 + u1Null' G M b 0 * φ = 0 ↔ φ = -(2 * G * M / b) := by
      intro φ; rw [hu1_0, hu1p_0]; constructor <;> intro h
      · have h1 : 1 / b * φ = -(2 * G * M / b ^ 2) := by linarith
        calc φ = b * (1 / b * φ) := by field_simp [hb]
          _ = b * (-(2 * G * M / b ^ 2)) := by rw [h1]
          _ = -(2 * G * M / b) := by field_simp [hb]
      · rw [h]; field_simp [hb]; ring
    have hout_iff : ∀ φ : ℝ, u1Null G M b Real.pi + u1Null' G M b Real.pi * (φ - Real.pi) = 0 ↔
        φ = Real.pi + 2 * G * M / b := by
      intro φ; rw [hu1_pi, hu1p_pi]; constructor <;> intro h
      · have h1 : (1 / b) * (φ - Real.pi) = 2 * G * M / b ^ 2 := by linarith
        have h2 : φ - Real.pi = 2 * G * M / b := by
          calc φ - Real.pi = b * ((1 / b) * (φ - Real.pi)) := by field_simp [hb]
            _ = b * (2 * G * M / b ^ 2) := by rw [h1]
            _ = 2 * G * M / b := by field_simp [hb]
        linarith
      · rw [h]; field_simp [hb]; ring
    have hsym_res : u1Null G M b (-(2 * G * M / b)) = u1Null G M b (Real.pi + 2 * G * M / b) := by
      unfold u1Null
      rw [Real.sin_neg, Real.cos_neg, Real.sin_add, Real.cos_add, Real.sin_pi, Real.cos_pi]; ring
    obtain ⟨hd_in, hd_out⟩ := hasDerivAt_u1_asymptotes G b hb
    have ht_in : Tendsto (fun m : ℝ => u1Null G m b (-(2 * G * m / b)) / m) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : u1Null G 0 b (-(2 * G * 0 / b)) = 0 := by unfold u1Null; simp
      refine hd_in.tendsto_slope_zero.congr fun m => ?_
      simp only [zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div]
    have ht_out : Tendsto (fun m : ℝ => u1Null G m b (Real.pi + 2 * G * m / b) / m) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : u1Null G 0 b (Real.pi + 2 * G * 0 / b) = 0 := by unfold u1Null; simp
      refine hd_out.tendsto_slope_zero.congr fun m => ?_
      simp only [zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div]
    exact ⟨hu1_pi2, hin_iff, hout_iff, by ring, hsym_res, hd_in, hd_out, ht_in, ht_out⟩

/-! ## §4 Combined clean-crystal headline theorem (`CRY-085`, `CRY-086`) -/

/-- **Combined Headline Theorem (`CRY-085` + `CRY-086`, `shape, not a result`):**
Unifies `D = 4` trace-reversal doubling (`rSplit 4 = 2` from `Dim_TraceReversal_Unique_D4_RSplit2`),
weak-field effective refractive index `n_eff` and `DwellFlip_8D` `μ = 0` null speed `c_loc`,
exact Shapiro logarithmic time delay (`2 * G * M * log(...)`), clean-crystal `FCC12` (`864`-site)
Shapiro ray delay and transverse `Phi_FCC` / `1 / N_FCC` gradient, exact Fermat eikonal bending
(`4 * G * M / b = 2 * (2 * G * M / b)`, achromatic), and exact Schwarzschild null Binet orbit ODE
`u'' + u = 3 * G * M * u^2` with `4 * G * M / b` perturbative asymptote deflection. -/
theorem LightBendingAndShapiro_D4FactorTwo_LogarithmicDelay_FCC12Ray_And_NullBinet4GMOverB :
    (rSplit 4 = 2 ∧
      (∀ γ G M r : ℝ,
        HasDerivAt (cExactNull γ G M r) (-(1 + γ) * G * M / r) 0 ∧
        HasDerivAt (nExactNull γ G M r) ((1 + γ) * G * M / r) 0 ∧
        n_eff 1 G M r - 1 = (rSplit 4 : ℝ) * (n_eff 0 G M r - 1)) ∧
      (∀ k θs θm γ G M r : ℝ, Real.cos θs = c_loc γ G M r →
        (Hsin_8d k 0 θs θm) ^ 2 = (((c_loc γ G M r * Real.sin k) ^ 2 : ℝ) : ℂ) • 1)) ∧
    ((∀ G M b x1 x2 : ℝ, 0 < G → 0 < M → 0 < b → 0 < x1 → 0 < x2 →
        0 < shapiroDelay 1 G M b x1 x2 ∧
        shapiroDelay 1 G M b x1 x2 =
          2 * G * M * Real.log ((x2 + Real.sqrt (x2 ^ 2 + b ^ 2)) *
            (x1 + Real.sqrt (x1 ^ 2 + b ^ 2)) / b ^ 2) ∧
        shapiroDelay 1 G M b x1 x2 = 2 * shapiroDelay 0 G M b x1 x2) ∧
      (∀ G M : ℝ, 0 < G → 0 < M → 2 * G * M * green0FCC 0 < 1 →
        (fccRayCore7.length : ℝ) < T_ray_FCC G M fccRayCore7 ∧
        (fccRayCore12.length : ℝ) < T_ray_FCC G M fccRayCore12 ∧
        T_ray_FCC G M (fccRayShift fccRayCore12 ((1 : ℕ) • fccTransZ2)) <
          T_ray_FCC G M fccRayCore12)) ∧
    ((∀ G M b : ℝ, 0 < G → 0 < M → 0 < b →
        Tendsto (fun L : ℝ => (1 + (1 : ℝ)) * G * M * ∫ x in (-L)..L, b * fermatKernel b x)
          atTop (𝓝 (deflectionAngle 1 G M b)) ∧
        deflectionAngle 1 G M b = 4 * G * M / b ∧
        deflectionAngle 1 G M b = (rSplit 4 : ℝ) * deflectionAngle 0 G M b) ∧
      (∀ (G M b : ℝ) (u u' u'' : ℝ → ℝ) (φ : ℝ),
        (∀ ψ, HasDerivAt u (u' ψ) ψ) →
        (∀ ψ, HasDerivAt u' (u'' ψ) ψ) →
        (∀ ψ, nullBinetInvariant G M u u' ψ = 1 / b ^ 2) →
        u' φ ≠ 0 → u'' φ + u φ = 3 * G * M * (u φ) ^ 2) ∧
      (∀ G M b : ℝ, b ≠ 0 →
        (∀ φ : ℝ, u1Null'' G M b φ + u1Null G M b φ = 3 * G * M * (u0Null b φ) ^ 2) ∧
        (Real.pi + 2 * G * M / b) - (-(2 * G * M / b)) - Real.pi = 4 * G * M / b ∧
        HasDerivAt (fun m : ℝ => u1Null G m b (-(2 * G * m / b))) 0 0 ∧
        HasDerivAt (fun m : ℝ => u1Null G m b (Real.pi + 2 * G * m / b)) 0 0)) := by
  obtain ⟨⟨hR, _, _, hc_n, hDw⟩, ⟨_, _, hSh1, _, _⟩, ⟨_, _, _, hFCC⟩⟩ :=
    ShapiroDelay_EffectiveRefractiveIndex_LogarithmicIntegral_And_FCC12RayDelay
  obtain ⟨⟨_, _, _, _, hFerLim⟩, ⟨hDef, _, _, _⟩, ⟨hBin, _, hU1, hAsym⟩⟩ :=
    LightBending_FermatDeflection_FactorTwoFromD4_And_NullBinetEquation
  refine ⟨⟨hR.1, fun γ G M r => ?_, fun k θs θm γ G M r hcos => ?_⟩,
    ⟨fun G M b x1 x2 hG hM hb hx1 hx2 => ?_, fun G M hG hM h2GM => ?_⟩,
    ⟨fun G M b hG hM hb => ?_, fun G M b u u' u'' φ hu hu' hinv hup => ?_, fun G M b hb => ?_⟩⟩
  · obtain ⟨hc, hn, _, _, hne⟩ := hc_n γ G M r
    exact ⟨hc, hn, hne⟩
  · exact ((hDw k θs θm γ G M r).2 hcos).1
  · obtain ⟨hp, heq, _, h2⟩ := hSh1 G M b x1 x2 hG hM hb hx1 hx2
    exact ⟨hp, heq, h2⟩
  · obtain ⟨_, _, hT7, hT12, _, hZ12, _⟩ := hFCC G M hG hM h2GM
    exact ⟨hT7, hT12, hZ12.2.2⟩
  · obtain ⟨_, h4, _, hr2, _, _⟩ := hDef G M b hG hM hb
    exact ⟨(hFerLim 1 G M b hb).1, h4, hr2⟩
  · exact (hBin G M b u u' u'' φ hu hu' hinv).2 hup
  · obtain ⟨_, _, _, hdiff, _, hdin, hdout, _, _⟩ := hAsym G M b hb
    exact ⟨fun φ => (hU1 G M b φ hb).2.2, hdiff, hdin, hdout⟩

#print axioms ShapiroDelay_EffectiveRefractiveIndex_LogarithmicIntegral_And_FCC12RayDelay
#print axioms LightBending_FermatDeflection_FactorTwoFromD4_And_NullBinetEquation

end Reached.LightBendingAndShapiro

#print axioms Reached.LightBendingAndShapiro.LightBendingAndShapiro_D4FactorTwo_LogarithmicDelay_FCC12Ray_And_NullBinet4GMOverB
