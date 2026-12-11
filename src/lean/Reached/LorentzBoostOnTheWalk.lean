import Mathlib
import Physics.PutIns
import Physics.SpaceTime.WalkOnLinksLaw
import Physics.SpaceTime.WalkLawRates
import Reached.TargetsAttachSecond
import Physics.SpaceTime.WaveEquationOnLinks
import Physics.SpaceTime.KinematicsOnTheWalk

/-!
# Lorentz boosts on the model's walk: 3D invariance, phase covariance, and action on states

**Records:** CRY-747
**Shows:**
- `(a)` General 3D boost `(boostω, boostp)` along any unit direction `n : Fin 3 → ℝ` (`n ⬝ᵥ n = 1`): `boost_invariant_dir` proves `(boostω η n ω p)² - ‖boostp η n ω p‖₂² = ω² - ‖p‖₂²` (using `p ⬝ᵥ p = ∑ k, p k ^ 2`), and `boost_compose_dir` proves boosts along `n` compose by adding rapidities `η₁ + η₂`.
- `(b)` Contragredient coordinate boost `(boostT_walk, boostX_walk)` with light speed `1/2` cube side per tick: `walk_light_cone_invariant` preserves `|x|² - (1/4) t²`, and `phase_invariant_dir` proves `ω' t' - 2 (p' ⬝ᵥ x') = ω t - 2 (p ⬝ᵥ x)` (matching `WaveEquationOnLinks.phase_identity` with `k = 2 p`).
- `(c)` Action on walk states (`boost_produces_state`, `lorentz_boost_on_the_walk`): given a walk state `(ω, a, b, c, ν)` under `H(ε)`, if the boosted `(ω', p')` satisfies `0 ≤ ω' ≤ 1`, stays at or above the massless frequency (`cos ω' ≤ F a' b' c' 0 = cos a' cos b' cos c'`), and keeps `(p', m)` in `H(ε)` for candidate.
**Does not show:**
- General Lorentz group `SO⁺(1,3)` factorization into boosts and rotations (`O(3)` rotations are not symmetries of the four-link dispersion off coordinate permutations).
- Exact Lorentz invariance of the walk: `cos ω = F a b c ν` has a quartic defect (`boost_defect`, CRY-168); if `cos ω' > F a' b' c' 0` near `ν = 0`, no real `ν'` exists at all.
- Anything about `KinematicsOnTheWalk.boostT`/`boostX` (`KW.c = √3/2`).
- `hn : n ⬝ᵥ n = 1`: unit boost direction.
**Rests on:** WalkDispersion3D
-/

namespace Reached.LorentzBoostOnTheWalk

open Real Matrix Physics.PutIns
open Physics.SpaceTime.WalkOnLinksLaw
open Physics.SpaceTime.WalkLawRates

/-! ### Boost definitions (`c = 1` in `(ω; a, b, c)` units, `1/2` cube side per tick in `(t, x)`) -/

/-- Boost of frequency `ω` along unit direction `n` with rapidity `η` (`c = 1` in `(ω; p)`). -/
noncomputable def boostω (η : ℝ) (n : Fin 3 → ℝ) (ω : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  cosh η * ω + sinh η * (n ⬝ᵥ p)

/-- Boost of half-angle spatial momentum `p = (a, b, c)` along unit direction `n`. -/
noncomputable def boostp (η : ℝ) (n : Fin 3 → ℝ) (ω : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => p k + (cosh η - 1) * (n ⬝ᵥ p) * n k + sinh η * ω * n k

/-- Contragredient boost of tick time `t` with walk light speed `1/2` cube side per tick. -/
noncomputable def boostT_walk (η : ℝ) (n : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  cosh η * t + 2 * sinh η * (n ⬝ᵥ x)

/-- Contragredient boost of space position `x` with walk light speed `1/2` cube side per tick. -/
noncomputable def boostX_walk (η : ℝ) (n : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => x k + (cosh η - 1) * (n ⬝ᵥ x) * n k + (1 / 2) * sinh η * t * n k

/-! ### Part (a): 3D invariance, composition, and `x`-axis compatibility -/

lemma dot_shift (u v n : Fin 3 → ℝ) (α β : ℝ) :
    (fun k => u k + α * n k) ⬝ᵥ (fun k => v k + β * n k) =
      u ⬝ᵥ v + α * (n ⬝ᵥ v) + β * (n ⬝ᵥ u) + α * β * (n ⬝ᵥ n) := by
  simp only [dotProduct, Fin.sum_univ_three]
  ring

lemma dot_boostp_unit (η : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (ω : ℝ) (p : Fin 3 → ℝ) :
    n ⬝ᵥ boostp η n ω p = cosh η * (n ⬝ᵥ p) + sinh η * ω := by
  have h : n ⬝ᵥ boostp η n ω p =
      n ⬝ᵥ p + ((cosh η - 1) * (n ⬝ᵥ p) + sinh η * ω) * (n ⬝ᵥ n) := by
    simp only [dotProduct, boostp, Fin.sum_univ_three]
    ring
  rw [h, hn]
  ring

/-- Exact 3D boost invariance in `(ω; a, b, c)` units (`c = 1`) along any unit direction `n`. -/
theorem boost_invariant_dir (η : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (ω : ℝ) (p : Fin 3 → ℝ) :
    boostω η n ω p ^ 2 - boostp η n ω p ⬝ᵥ boostp η n ω p = ω ^ 2 - p ⬝ᵥ p := by
  have hpp : boostp η n ω p ⬝ᵥ boostp η n ω p =
      p ⬝ᵥ p + 2 * ((cosh η - 1) * (n ⬝ᵥ p) + sinh η * ω) * (n ⬝ᵥ p) +
        ((cosh η - 1) * (n ⬝ᵥ p) + sinh η * ω) ^ 2 * (n ⬝ᵥ n) := by
    have := dot_shift p p n ((cosh η - 1) * (n ⬝ᵥ p) + sinh η * ω)
      ((cosh η - 1) * (n ⬝ᵥ p) + sinh η * ω)
    have hfun : boostp η n ω p = fun k => p k + ((cosh η - 1) * (n ⬝ᵥ p) + sinh η * ω) * n k := by
      funext k; simp only [boostp]; ring
    rw [hfun, this]
    ring
  rw [hpp, hn]
  unfold boostω
  have hcs := Real.cosh_sq η
  linear_combination (ω ^ 2 - (n ⬝ᵥ p) ^ 2) * hcs

/-- Boosts along any fixed unit direction `n` compose by adding rapidities. -/
theorem boost_compose_dir (η₁ η₂ : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (ω : ℝ) (p : Fin 3 → ℝ) :
    boostω η₂ n (boostω η₁ n ω p) (boostp η₁ n ω p) = boostω (η₁ + η₂) n ω p ∧
    boostp η₂ n (boostω η₁ n ω p) (boostp η₁ n ω p) = boostp (η₁ + η₂) n ω p := by
  have hd := dot_boostp_unit η₁ n hn ω p
  constructor
  · unfold boostω
    rw [hd, Real.cosh_add, Real.sinh_add]
    ring
  · funext k
    simp only [boostp, boostω]
    rw [hd, Real.cosh_add, Real.sinh_add]
    ring

/-- Along `n = ![1, 0, 0]`, `boostω` and `boostp` reduce to `TargetsAttachSecond.boost_defect`. -/
theorem boost_x_eq (η ω a b c : ℝ) :
    let n : Fin 3 → ℝ := ![1, 0, 0]
    let p : Fin 3 → ℝ := ![a, b, c]
    n ⬝ᵥ n = 1 ∧
    boostω η n ω p = cosh η * ω + sinh η * a ∧
    boostp η n ω p = ![sinh η * ω + cosh η * a, b, c] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [boostω, dotProduct, Fin.sum_univ_three]
  · funext k
    fin_cases k
    · simp [boostp, dotProduct, Fin.sum_univ_three]; ring
    · simp [boostp, dotProduct, Fin.sum_univ_three]
    · simp [boostp, dotProduct, Fin.sum_univ_three]

/-! ### Part (b): Contragredient boost with light speed `1/2` cube side per tick & phase invariance -/

/-- The contragredient boost keeps the walk's light-cone form `|x|² - (1/4) t²`. -/
theorem walk_light_cone_invariant (η : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (t : ℝ) (x : Fin 3 → ℝ) :
    boostX_walk η n t x ⬝ᵥ boostX_walk η n t x - (1 / 4) * boostT_walk η n t x ^ 2 =
      x ⬝ᵥ x - (1 / 4) * t ^ 2 := by
  have hxx : boostX_walk η n t x ⬝ᵥ boostX_walk η n t x =
      x ⬝ᵥ x + 2 * ((cosh η - 1) * (n ⬝ᵥ x) + (1 / 2) * sinh η * t) * (n ⬝ᵥ x) +
        ((cosh η - 1) * (n ⬝ᵥ x) + (1 / 2) * sinh η * t) ^ 2 * (n ⬝ᵥ n) := by
    have := dot_shift x x n ((cosh η - 1) * (n ⬝ᵥ x) + (1 / 2) * sinh η * t)
      ((cosh η - 1) * (n ⬝ᵥ x) + (1 / 2) * sinh η * t)
    have hfun : boostX_walk η n t x =
        fun k => x k + ((cosh η - 1) * (n ⬝ᵥ x) + (1 / 2) * sinh η * t) * n k := by
      funext k; simp only [boostX_walk]; ring
    rw [hfun, this]
    ring
  rw [hxx, hn]
  unfold boostT_walk
  have hcs := Real.cosh_sq η
  linear_combination ((n ⬝ᵥ x) ^ 2 - (1 / 4) * t ^ 2) * hcs

/-- Plane-wave phase invariance `ω' t' - 2 (p' · x') = ω t - 2 (p · x)` (`k = 2p`). -/
theorem phase_invariant_dir (η : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (ω : ℝ) (p : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    boostω η n ω p * boostT_walk η n t x - 2 * (boostp η n ω p ⬝ᵥ boostX_walk η n t x) =
      ω * t - 2 * (p ⬝ᵥ x) := by
  have hpx : boostp η n ω p ⬝ᵥ boostX_walk η n t x =
      p ⬝ᵥ x + ((cosh η - 1) * (n ⬝ᵥ p) + sinh η * ω) * (n ⬝ᵥ x) +
        ((cosh η - 1) * (n ⬝ᵥ x) + (1 / 2) * sinh η * t) * (n ⬝ᵥ p) +
        ((cosh η - 1) * (n ⬝ᵥ p) + sinh η * ω) *
          ((cosh η - 1) * (n ⬝ᵥ x) + (1 / 2) * sinh η * t) * (n ⬝ᵥ n) := by
    have := dot_shift p x n ((cosh η - 1) * (n ⬝ᵥ p) + sinh η * ω)
      ((cosh η - 1) * (n ⬝ᵥ x) + (1 / 2) * sinh η * t)
    have hfun1 : boostp η n ω p =
        fun k => p k + ((cosh η - 1) * (n ⬝ᵥ p) + sinh η * ω) * n k := by
      funext k; simp only [boostp]; ring
    have hfun2 : boostX_walk η n t x =
        fun k => x k + ((cosh η - 1) * (n ⬝ᵥ x) + (1 / 2) * sinh η * t) * n k := by
      funext k; simp only [boostX_walk]; ring
    rw [hfun1, hfun2, this]
  rw [hpx, hn]
  unfold boostω boostT_walk
  have hcs := Real.cosh_sq η
  linear_combination (ω * t - 2 * (n ⬝ᵥ p) * (n ⬝ᵥ x)) * hcs

/-! ### Part (c): Existence of boosted mass `ν'` and `4/5 ε⁴` defect bound -/

lemma am_gm_three {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    27 * A * B * C ≤ (A + B + C) ^ 3 := by
  have h1 : 0 ≤ (A + B + C) * ((A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2) := by positivity
  have h2 : 0 ≤ A * (B - C) ^ 2 + B * (C - A) ^ 2 + C * (A - B) ^ 2 := by positivity
  linarith

lemma poly_xyz_cube {x y z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    27 * (x * y * z * (1 - x) * (1 - y) * (1 - z)) ≤ (1 - x * y * z) ^ 3 := by
  have hu : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hv : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  have ht : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have h1 : 1 - x * y * z = (1 - x) + x * (1 - y) + x * y * (1 - z) := by ring
  have h2 : 1 - x * y * z = (1 - y) + y * (1 - z) + y * z * (1 - x) := by ring
  have h3 : 1 - x * y * z = (1 - z) + z * (1 - x) + z * x * (1 - y) := by ring
  have g1 : 27 * (x ^ 2 * y * (1 - x) * (1 - y) * (1 - z)) ≤ (1 - x * y * z) ^ 3 := by
    have := am_gm_three hu (mul_nonneg hx0 hv) (mul_nonneg (mul_nonneg hx0 hy0) ht)
    rw [← h1] at this; linarith
  have g2 : 27 * (y ^ 2 * z * (1 - x) * (1 - y) * (1 - z)) ≤ (1 - x * y * z) ^ 3 := by
    have := am_gm_three hv (mul_nonneg hy0 ht) (mul_nonneg (mul_nonneg hy0 hz0) hu)
    rw [← h2] at this; linarith
  have g3 : 27 * (z ^ 2 * x * (1 - x) * (1 - y) * (1 - z)) ≤ (1 - x * y * z) ^ 3 := by
    have := am_gm_three ht (mul_nonneg hz0 hu) (mul_nonneg (mul_nonneg hz0 hx0) hv)
    rw [← h3] at this; linarith
  have hxyz_le : x * y * z ≤ 1 := by
    have : x * y ≤ 1 := by nlinarith
    nlinarith
  have h1m_nn : 0 ≤ 1 - x * y * z := sub_nonneg.mpr hxyz_le
  have h3nn : 0 ≤ (1 - x * y * z) ^ 3 := pow_nonneg h1m_nn 3
  have h9 : (27 * (x * y * z * (1 - x) * (1 - y) * (1 - z))) ^ 3 ≤ ((1 - x * y * z) ^ 3) ^ 3 := by
    have hp2 : 0 ≤ 27 * (y ^ 2 * z * (1 - x) * (1 - y) * (1 - z)) := by positivity
    have hp3 : 0 ≤ 27 * (z ^ 2 * x * (1 - x) * (1 - y) * (1 - z)) := by positivity
    have hmul := mul_le_mul (mul_le_mul g1 g2 hp2 h3nn) g3 hp3 (mul_nonneg h3nn h3nn)
    have hid : 27 * (x ^ 2 * y * (1 - x) * (1 - y) * (1 - z)) *
        (27 * (y ^ 2 * z * (1 - x) * (1 - y) * (1 - z))) *
        (27 * (z ^ 2 * x * (1 - x) * (1 - y) * (1 - z))) =
        (27 * (x * y * z * (1 - x) * (1 - y) * (1 - z))) ^ 3 := by ring
    have hid2 : (1 - x * y * z) ^ 3 * (1 - x * y * z) ^ 3 * (1 - x * y * z) ^ 3 =
        ((1 - x * y * z) ^ 3) ^ 3 := by ring
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) h3nn h9

lemma poly_xyz_bound {x y z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hprod : 1 / 2 ≤ x * y * z) :
    3 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - z ^ 2) ≤ (1 - x * y * z) ^ 2 := by
  have h3d := poly_xyz_cube hx0 hx1 hy0 hy1 hz0 hz1
  have hu : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hv : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  have ht : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have huvt_nn : 0 ≤ (1 - x) * (1 - y) * (1 - z) := mul_nonneg (mul_nonneg hu hv) ht
  have hxyz_le : x * y * z ≤ 1 := by
    have : x * y ≤ 1 := by nlinarith
    nlinarith
  have h1m_nn : 0 ≤ 1 - x * y * z := sub_nonneg.mpr hxyz_le
  have huvt : 27 * ((1 - x) * (1 - y) * (1 - z)) ≤ (1 - x * y * z) ^ 2 := by
    by_cases hzero : 1 - x * y * z = 0
    · rw [hzero] at h3d ⊢
      have hmul : 27 * ((1 / 2 : ℝ) * ((1 - x) * (1 - y) * (1 - z))) ≤
          27 * (x * y * z * (1 - x) * (1 - y) * (1 - z)) := by
        have h1 : 1 / 2 * ((1 - x) * (1 - y) * (1 - z)) ≤
            x * y * z * ((1 - x) * (1 - y) * (1 - z)) :=
          mul_le_mul_of_nonneg_right hprod huvt_nn
        linarith
      linarith
    · have hpos : 0 < 1 - x * y * z := lt_of_le_of_ne h1m_nn (Ne.symm hzero)
      have hcmp : 1 - x * y * z ≤ x * y * z := by linarith
      have hmul : 27 * (1 - x * y * z) * ((1 - x) * (1 - y) * (1 - z)) ≤
          27 * (x * y * z) * ((1 - x) * (1 - y) * (1 - z)) := by
        gcongr
      have hmul' : (1 - x * y * z) * (27 * ((1 - x) * (1 - y) * (1 - z))) ≤
          (1 - x * y * z) * (1 - x * y * z) ^ 2 := by linarith
      exact le_of_mul_le_mul_left hmul' hpos
  have hx2 : 1 - x ^ 2 ≤ 2 * (1 - x) := by nlinarith [sq_nonneg (1 - x)]
  have hy2 : 1 - y ^ 2 ≤ 2 * (1 - y) := by nlinarith [sq_nonneg (1 - y)]
  have hz2 : 1 - z ^ 2 ≤ 2 * (1 - z) := by nlinarith [sq_nonneg (1 - z)]
  have hx2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hy2_nn : 0 ≤ 1 - y ^ 2 := by nlinarith
  have hz2_nn : 0 ≤ 1 - z ^ 2 := by nlinarith
  have h12 : (1 - x ^ 2) * (1 - y ^ 2) ≤ (2 * (1 - x)) * (2 * (1 - y)) :=
    mul_le_mul hx2 hy2 hy2_nn (by positivity)
  have h123 : (1 - x ^ 2) * (1 - y ^ 2) * (1 - z ^ 2) ≤
      (2 * (1 - x)) * (2 * (1 - y)) * (2 * (1 - z)) :=
    mul_le_mul h12 hz2 hz2_nn (by positivity)
  linarith

lemma cos_ge_half_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : 1 / 2 ≤ cos t := by
  have h := Real.one_sub_sq_div_two_le_cos (x := t)
  have ht2 : t ^ 2 ≤ 1 := by
    rw [← sq_abs t]
    exact pow_le_one₀ (abs_nonneg t) ht
  linarith

lemma F_at_omega_le {a b c ω : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hmassless : cos ω ≤ F a b c 0) :
    F a b c ω ≤ cos ω := by
  have hω_abs : |ω| ≤ 1 := by rw [abs_of_nonneg hω0]; exact hω1
  have hx0 : 1 / 2 ≤ cos a := cos_ge_half_of_abs_le_one ha
  have hy0 : 1 / 2 ≤ cos b := cos_ge_half_of_abs_le_one hb
  have hz0 : 1 / 2 ≤ cos c := cos_ge_half_of_abs_le_one hc
  have hw0 : 1 / 2 ≤ cos ω := cos_ge_half_of_abs_le_one hω_abs
  have hx1 : cos a ≤ 1 := cos_le_one a
  have hy1 : cos b ≤ 1 := cos_le_one b
  have hz1 : cos c ≤ 1 := cos_le_one c
  have hw1 : cos ω ≤ 1 := cos_le_one ω
  rw [light] at hmassless
  have hprod : 1 / 2 ≤ cos a * cos b * cos c := le_trans hw0 hmassless
  have hpoly := poly_xyz_bound (by linarith) hx1 (by linarith) hy1 (by linarith) hz1 hprod
  have hw2 : 1 / 4 ≤ cos ω ^ 2 := by nlinarith
  have h1w2 : 1 - cos ω ^ 2 ≤ 3 / 4 := by linarith
  have hsin2 : 0 ≤ (1 - cos a ^ 2) * (1 - cos b ^ 2) * (1 - cos c ^ 2) := by
    have : 0 ≤ 1 - cos a ^ 2 := by nlinarith
    have : 0 ≤ 1 - cos b ^ 2 := by nlinarith
    have : 0 ≤ 1 - cos c ^ 2 := by nlinarith
    positivity
  have hsq : (sin a * sin b * sin c * sin ω) ^ 2 ≤ ((1 - cos a * cos b * cos c) * cos ω) ^ 2 := by
    have hs : (sin a * sin b * sin c * sin ω) ^ 2 =
        (1 - cos a ^ 2) * (1 - cos b ^ 2) * (1 - cos c ^ 2) * (1 - cos ω ^ 2) := by
      calc
        (sin a * sin b * sin c * sin ω) ^ 2
            = sin a ^ 2 * sin b ^ 2 * sin c ^ 2 * sin ω ^ 2 := by ring
        _ = (1 - cos a ^ 2) * (1 - cos b ^ 2) * (1 - cos c ^ 2) * (1 - cos ω ^ 2) := by
            rw [Real.sin_sq, Real.sin_sq, Real.sin_sq, Real.sin_sq]
    rw [hs]
    have h1 : (1 - cos a ^ 2) * (1 - cos b ^ 2) * (1 - cos c ^ 2) * (1 - cos ω ^ 2) ≤
        (1 - cos a ^ 2) * (1 - cos b ^ 2) * (1 - cos c ^ 2) * (3 / 4) := by gcongr
    have h2 : (1 - cos a * cos b * cos c) ^ 2 * (1 / 4) ≤
        (1 - cos a * cos b * cos c) ^ 2 * cos ω ^ 2 := by gcongr
    have h3 : (1 - cos a * cos b * cos c) ^ 2 * cos ω ^ 2 =
        ((1 - cos a * cos b * cos c) * cos ω) ^ 2 := by ring
    linarith
  have hrhs_nn : 0 ≤ (1 - cos a * cos b * cos c) * cos ω := by
    have hxy1 : cos a * cos b ≤ 1 := by nlinarith
    have hxyz1 : cos a * cos b * cos c ≤ 1 := by nlinarith
    exact mul_nonneg (sub_nonneg.mpr hxyz1) (by linarith)
  have habs := abs_le_of_sq_le_sq' hsq hrhs_nn
  have hsin_ge := habs.1
  rw [product_form]
  linarith

lemma coords_le_of_p_le {a b c ε : ℝ}
    (h1 : |p1 a b c 0| ≤ ε) (h2 : |p2 a b c 0| ≤ ε)
    (_h3 : |p3 a b c 0| ≤ ε) (h4 : |p4 a b c 0| ≤ ε) :
    |a| ≤ ε ∧ |b| ≤ ε ∧ |c| ≤ ε := by
  unfold p1 at h1; unfold p2 at h2; unfold p4 at h4
  simp only [abs_le] at h1 h2 h4 ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Existence of the boosted mass `ν' ∈ [0, ω']` and `(4/5) ε⁴` mass-shell defect bound. -/
theorem boost_produces_state (η ε ν : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (ω a b c : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε)
    (h3 : |p3 a b c ν| ≤ ε) (h4 : |p4 a b c ν| ≤ ε)
    (hω0' : 0 ≤ boostω η n ω ![a, b, c]) (hω1' : boostω η n ω ![a, b, c] ≤ 1)
    (hmassless' : cos (boostω η n ω ![a, b, c]) ≤
      F (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) 0)
    (hH' : ∀ m ∈ Set.Icc 0 (boostω η n ω ![a, b, c]),
      |p1 (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) m| ≤ ε ∧
      |p2 (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) m| ≤ ε ∧
      |p3 (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) m| ≤ ε ∧
      |p4 (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) m| ≤ ε) :
    ∃ ν' ∈ Set.Icc 0 (boostω η n ω ![a, b, c]),
      cos (boostω η n ω ![a, b, c]) =
        F (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) ν' ∧
      |ν' ^ 2 - ν ^ 2| ≤ 4 / 5 * ε ^ 4 := by
  set p := ![a, b, c]
  set ω' := boostω η n ω p
  set p' := boostp η n ω p
  set a' := p' 0
  set b' := p' 1
  set c' := p' 2
  obtain ⟨h0_1, h0_2, h0_3, h0_4⟩ := hH' 0 ⟨le_rfl, hω0'⟩
  obtain ⟨ha', hb', hc'⟩ := coords_le_of_p_le h0_1 h0_2 h0_3 h0_4
  have hF_ω' : F a' b' c' ω' ≤ cos ω' :=
    F_at_omega_le (le_trans ha' hε1) (le_trans hb' hε1) (le_trans hc' hε1) hω0' hω1' hmassless'
  have hcont : Continuous (fun m => F a' b' c' m) := by
    unfold F p1 p2 p3 p4
    fun_prop
  obtain ⟨ν', hν'_mem, hν'_eq⟩ :=
    intermediate_value_Icc' hω0' hcont.continuousOn ⟨hF_ω', hmassless'⟩
  obtain ⟨h1', h2', h3', h4'⟩ := hH' ν' hν'_mem
  have r := rate a b c ν ε ω hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
  have r' := rate a' b' c' ν' ε ω' hε0 hε1 hω0' hω1' hν'_eq.symm h1' h2' h3' h4'
  have hinv := boost_invariant_dir η n hn ω p
  have hp_sq : p ⬝ᵥ p = a ^ 2 + b ^ 2 + c ^ 2 := by
    simp [p, dotProduct, Fin.sum_univ_three]; ring
  have hp'_sq : p' ⬝ᵥ p' = a' ^ 2 + b' ^ 2 + c' ^ 2 := by
    simp [a', b', c', dotProduct, Fin.sum_univ_three]; ring
  rw [hp_sq, hp'_sq] at hinv
  have hdef : |ν' ^ 2 - ν ^ 2| ≤ 4 / 5 * ε ^ 4 := by
    rw [abs_le] at r r' ⊢
    constructor <;> linarith
  exact ⟨ν', hν'_mem, hν'_eq.symm, hdef⟩

/-! ### Collecting theorem -/

/-- **Lorentz boost on the tower's walk (CRY-075, CRY-094).**
For any unit direction `n : Fin 3 → ℝ` (`n ⬝ᵥ n = 1`), the boost `(boostω, boostp)` with walk
light speed `c = 1` in `(ω; a, b, c)` units (`1/2` cube side per tick in `(t, x)` units, distinct
from `KinematicsOnTheWalk.c = √3/2` on `TwoTimes`):
(a) preserves `ω² - p ⬝ᵥ p` exactly and composes by adding rapidities along `n`;
(b) pairs with the contragredient coordinate boost `(boostT_walk, boostX_walk)` at speed `1/2`,
    preserving both the plane-wave phase `ω t - 2 (p ⬝ᵥ x)` and the light-cone form
    `x ⬝ᵥ x - (1/4) t²`;
(c) carries any walk state `(ω, a, b, c, ν)` under `H(ε)` whose boosted `(ω', p')` has
    `ω' ∈ [0, 1]`, stays at or above the massless frequency (`cos ω' ≤ F a' b' c' 0`), and keeps
    `(p', m)` in `H(ε)` for `m ∈ [0, ω']`, to a walk state `(ω', a', b', c', ν')` with an explicit
    mass `ν' ∈ [0, ω']` satisfying `cos ω' = F a' b' c' ν'` and `|ν'² - ν²| ≤ (4/5) ε⁴`. -/
theorem lorentz_boost_on_the_walk (η ε ν : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (ω a b c : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε)
    (h3 : |p3 a b c ν| ≤ ε) (h4 : |p4 a b c ν| ≤ ε)
    (hω0' : 0 ≤ boostω η n ω ![a, b, c]) (hω1' : boostω η n ω ![a, b, c] ≤ 1)
    (hmassless' : cos (boostω η n ω ![a, b, c]) ≤
      F (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) 0)
    (hH' : ∀ m ∈ Set.Icc 0 (boostω η n ω ![a, b, c]),
      |p1 (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) m| ≤ ε ∧
      |p2 (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) m| ≤ ε ∧
      |p3 (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) m| ≤ ε ∧
      |p4 (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) m| ≤ ε) :
    (boostω η n ω ![a, b, c] ^ 2 -
        boostp η n ω ![a, b, c] ⬝ᵥ boostp η n ω ![a, b, c] =
      ω ^ 2 - ![a, b, c] ⬝ᵥ ![a, b, c]) ∧
    (∀ η₁ η₂ : ℝ,
      boostω η₂ n (boostω η₁ n ω ![a, b, c]) (boostp η₁ n ω ![a, b, c]) =
        boostω (η₁ + η₂) n ω ![a, b, c] ∧
      boostp η₂ n (boostω η₁ n ω ![a, b, c]) (boostp η₁ n ω ![a, b, c]) =
        boostp (η₁ + η₂) n ω ![a, b, c]) ∧
    (∀ (t : ℝ) (x : Fin 3 → ℝ),
      boostω η n ω ![a, b, c] * boostT_walk η n t x -
          2 * (boostp η n ω ![a, b, c] ⬝ᵥ boostX_walk η n t x) =
        ω * t - 2 * (![a, b, c] ⬝ᵥ x) ∧
      boostX_walk η n t x ⬝ᵥ boostX_walk η n t x - (1 / 4) * boostT_walk η n t x ^ 2 =
        x ⬝ᵥ x - (1 / 4) * t ^ 2) ∧
    (∃ ν' ∈ Set.Icc 0 (boostω η n ω ![a, b, c]),
      cos (boostω η n ω ![a, b, c]) =
        F (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) ν' ∧
      |ν' ^ 2 - ν ^ 2| ≤ 4 / 5 * ε ^ 4) :=
  ⟨boost_invariant_dir η n hn ω ![a, b, c],
   fun η₁ η₂ => boost_compose_dir η₁ η₂ n hn ω ![a, b, c],
   fun t x => ⟨phase_invariant_dir η n hn ω ![a, b, c] t x,
               walk_light_cone_invariant η n hn t x⟩,
   boost_produces_state η ε ν n hn ω a b c hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4 hω0' hω1' hmassless' hH'⟩

#print axioms lorentz_boost_on_the_walk

end Reached.LorentzBoostOnTheWalk
