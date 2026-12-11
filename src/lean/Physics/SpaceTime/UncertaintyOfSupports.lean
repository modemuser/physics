import Mathlib
import Physics.SpaceTime.KinematicsOnTheWalk
import Physics.SpaceTime.RuleInTimeOnLinks
import Physics.SpaceTime.ChainOnTheBox
import Physics.SpaceTime.HeisenbergOnTheWalk

/-!
# Uncertainty of Supports on the Ring and the Box

**Records:** CRY-800
**Shows:**
- **1D Shift Eigenbasis and Discrete Fourier Transform (`planeWave1D`, `walkDFT`):** On the ring `ZMod n` (`n ≥ 1`, `[NeZero n]`) with `KinematicsOnTheWalk.shiftS`, `KinematicsOnTheWalk.clockZ`, and `KinematicsOnTheWalk.weyl_relation`:
- Each plane wave `planeWave1D n k x = ZMod.stdAddChar (k * x)` is an eigenvector of `shiftS n` with eigenvalue `ZMod.stdAddChar k = exp (2πi k / n)` (`planeWave1D_shift_eigen`).
- The transform `walkDFT n f k = ip (planeWave1D n k) f` (the coordinates of `f` in the shift eigenbasis) diagonalises `shiftS n` into `clockZ n` (`walkDFT_shiftS : walkDFT n (shiftS n f) = clockZ n (walkDFT n f)`), intertwines `clockZ n` with `shiftAdjOp n` (`walkDFT_clockZ`), and maps `weyl_relation` (`S Z = w Z S`).
- Inverse transform / spectral expansion (`walkDFT_inversion`) and Plancherel's identity (`walkDFT_plancherel : ∑ k, ‖walkDFT n f k‖² = n * ∑ x, ‖f x‖²`).
- **1D Donoho–Stark Support Uncertainty (`support_uncertainty_1d`):** For every `n ≥ 1` and every nonzero `f : ZMod n → ℂ`, `n ≤ |{x : ZMod n | f x ≠ 0}| * |{k : ZMod n | walkDFT n f k ≠ 0}|`.
**Does not show:**
- The additive uncertainty bound `|supp f| + |supp (walkDFT n f)| ≥ n + 1` for prime `n` (Tao's inequality; the multiplicative bound `|supp f| * |supp (walkDFT n f)| ≥ n` proved here holds for every `n ≥ 1`, prime or composite).
- Any physical identification of `‖f x‖²` with a measurement probability (CRY-777) or of `n = 12` (CRY-540).
- `[NeZero n]`: positive ring size `n ≥ 1`.
- `f ≠ 0` (in the 1D and 4D support-uncertainty clauses): the state is not identically zero.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.UncertaintyOfSupports

open Complex Real Finset
open Physics.SpaceTime.KinematicsOnTheWalk
open Physics.SpaceTime.RuleInTimeOnLinks
open Physics.SpaceTime.ChainOnTheBox
open Physics.SpaceTime.HeisenbergOnTheWalk

set_option linter.unusedSectionVars false

/-! ### 1. Character orthogonality and 1D shift eigenbasis -/

section Ring1D

variable (n : ℕ) [NeZero n]

lemma stdAddChar_neg_eq_star (a : ZMod n) : ZMod.stdAddChar (-a) = star (ZMod.stdAddChar a) := by
  have h1 : ZMod.stdAddChar (-a) * ZMod.stdAddChar a = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have h2 : star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := stdAddChar_conj_mul n a
  calc
    ZMod.stdAddChar (-a) = ZMod.stdAddChar (-a) * (ZMod.stdAddChar a * star (ZMod.stdAddChar a)) := by
      rw [stdAddChar_mul_conj, mul_one]
    _ = (ZMod.stdAddChar (-a) * ZMod.stdAddChar a) * star (ZMod.stdAddChar a) := by ring
    _ = star (ZMod.stdAddChar a) := by rw [h1, one_mul]

lemma sum_stdAddChar_eq_ite (d : ZMod n) :
    ∑ k : ZMod n, ZMod.stdAddChar (d * k) = if d = 0 then (n : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [ZMod.card]
  · simp [hd, sum_stdAddChar_mul]

/-- 1D plane wave on the ring `ZMod n` at momentum `k : ZMod n`. -/
noncomputable def planeWave1D (k : ZMod n) : ZMod n → ℂ :=
  fun x => ZMod.stdAddChar (k * x)

lemma planeWave1D_norm (k x : ZMod n) : ‖planeWave1D n k x‖ = 1 :=
  stdAddChar_norm n (k * x)

lemma planeWave1D_eq_exp_Pm (m : ℤ) (x : ZMod n) :
    planeWave1D n (m : ZMod n) x =
      Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) / n) * (x.val : ℂ)) := by
  unfold planeWave1D
  have hcoe : ((m : ZMod n) * x) = (((m * (x.val : ℤ)) : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcoe, ZMod.stdAddChar_coe]
  congr 1
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast
  field_simp

/-- Every `planeWave1D n k` is an exact eigenvector of `KinematicsOnTheWalk.shiftS n`. -/
theorem planeWave1D_shift_eigen (k : ZMod n) :
    shiftS n (planeWave1D n k) = ZMod.stdAddChar k • planeWave1D n k := by
  ext x
  simp only [shiftS, planeWave1D, Pi.smul_apply, smul_eq_mul, mul_add, mul_one,
    AddChar.map_add_eq_mul]
  ring

lemma planeWave1D_ip (k₁ k₂ : ZMod n) :
    ip (planeWave1D n k₁) (planeWave1D n k₂) = if k₁ = k₂ then (n : ℂ) else 0 := by
  unfold ip planeWave1D
  have hterm : ∀ x : ZMod n,
      star (ZMod.stdAddChar (k₁ * x)) * ZMod.stdAddChar (k₂ * x) =
        ZMod.stdAddChar ((k₂ - k₁) * x) := by
    intro x
    rw [← stdAddChar_neg_eq_star, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hterm, sum_stdAddChar_eq_ite]
  by_cases h : k₁ = k₂
  · subst h; simp
  · have hsub : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hsub]

/-! ### 2. The discrete Fourier transform `walkDFT` and diagonalisation of `shiftS` -/

/-- Discrete Fourier transform on `ZMod n → ℂ`: coordinates in the `shiftS` eigenbasis
`planeWave1D n k`. -/
noncomputable def walkDFT : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) where
  toFun f k := ip (planeWave1D n k) f
  map_add' f g := by
    ext k
    exact ip_add_right (planeWave1D n k) f g
  map_smul' c f := by
    ext k
    exact ip_smul_right c (planeWave1D n k) f

lemma walkDFT_apply (f : ZMod n → ℂ) (k : ZMod n) :
    walkDFT n f k = ∑ x : ZMod n, star (ZMod.stdAddChar (k * x)) * f x :=
  rfl

/-- `walkDFT n` diagonalises `KinematicsOnTheWalk.shiftS n` into `KinematicsOnTheWalk.clockZ n`. -/
theorem walkDFT_shiftS (f : ZMod n → ℂ) :
    walkDFT n (shiftS n f) = clockZ n (walkDFT n f) := by
  ext k
  simp only [walkDFT_apply, shiftS, clockZ]
  rw [Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _
    (fun y => star (ZMod.stdAddChar (k * (y - 1))) * f y) (fun x => by
      simp [add_sub_cancel_right])]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : star (ZMod.stdAddChar (k * (y - 1))) =
      ZMod.stdAddChar k * star (ZMod.stdAddChar (k * y)) := by
    rw [← stdAddChar_neg_eq_star, ← stdAddChar_neg_eq_star, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [h1]
  ring

/-- `walkDFT n` intertwines `KinematicsOnTheWalk.clockZ n` with `HeisenbergOnTheWalk.shiftAdjOp n`. -/
theorem walkDFT_clockZ (f : ZMod n → ℂ) :
    walkDFT n (clockZ n f) = shiftAdjOp n (walkDFT n f) := by
  ext k
  simp only [walkDFT_apply, clockZ, shiftAdjOp, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : star (ZMod.stdAddChar (k * x)) * ZMod.stdAddChar x =
      star (ZMod.stdAddChar ((k - 1) * x)) := by
    rw [← stdAddChar_neg_eq_star, ← stdAddChar_neg_eq_star, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [← mul_assoc, h1]

/-- Operator form of `walkDFT_shiftS`: `walkDFT ∘ shiftOp = clockOp ∘ walkDFT`. -/
theorem walkDFT_comp_shiftOp :
    walkDFT n ∘ₗ shiftOp n = clockOp n ∘ₗ walkDFT n := by
  apply LinearMap.ext
  intro f
  exact walkDFT_shiftS n f

/-- Operator form of `walkDFT_clockZ`: `walkDFT ∘ clockOp = shiftAdjOp ∘ walkDFT`. -/
theorem walkDFT_comp_clockOp :
    walkDFT n ∘ₗ clockOp n = shiftAdjOp n ∘ₗ walkDFT n := by
  apply LinearMap.ext
  intro f
  exact walkDFT_clockZ n f

/-- The dual Weyl relation `Z S† = w S† Z` on momentum space, obtained from `weyl_relation`
(`S Z = w Z S`) and unitarity of `S`. -/
theorem dual_weyl_ZSd :
    clockOp n ∘ₗ shiftAdjOp n = wN n • (shiftAdjOp n ∘ₗ clockOp n) := by
  apply LinearMap.ext
  intro g
  have h := congrArg (fun M => M (shiftAdjOp n g)) (weyl_SZ n)
  have h' := congrArg (shiftAdjOp n) h
  simp only [LinearMap.comp_apply, shiftAdjOp_shiftOp, shiftOp_shiftAdjOp,
    LinearMap.smul_apply, map_smul] at h'
  simpa [LinearMap.comp_apply, LinearMap.smul_apply] using h'

/-- Spectral expansion of any `f : ZMod n → ℂ` in the `shiftS` eigenbasis `planeWave1D n k`. -/
theorem walkDFT_inversion (f : ZMod n → ℂ) :
    (n : ℂ)⁻¹ • ∑ k : ZMod n, walkDFT n f k • planeWave1D n k = f := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  ext x
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, walkDFT_apply, planeWave1D]
  have hswap : ∑ k : ZMod n, (∑ y : ZMod n, star (ZMod.stdAddChar (k * y)) * f y) *
      ZMod.stdAddChar (k * x) =
      ∑ y : ZMod n, f y * ∑ k : ZMod n, ZMod.stdAddChar ((x - y) * k) := by
    calc
      ∑ k : ZMod n, (∑ y : ZMod n, star (ZMod.stdAddChar (k * y)) * f y) *
          ZMod.stdAddChar (k * x)
          = ∑ k : ZMod n, ∑ y : ZMod n,
              f y * (star (ZMod.stdAddChar (k * y)) * ZMod.stdAddChar (k * x)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ y : ZMod n, ∑ k : ZMod n,
            f y * (star (ZMod.stdAddChar (k * y)) * ZMod.stdAddChar (k * x)) := Finset.sum_comm
      _ = ∑ y : ZMod n, f y * ∑ k : ZMod n, ZMod.stdAddChar ((x - y) * k) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← stdAddChar_neg_eq_star, ← AddChar.map_add_eq_mul]
            congr 1
            ring
  rw [hswap]
  have hsum : ∑ y : ZMod n, f y * ∑ k : ZMod n, ZMod.stdAddChar ((x - y) * k) =
      f x * (n : ℂ) := by
    have hterm : ∀ y : ZMod n,
        f y * ∑ k : ZMod n, ZMod.stdAddChar ((x - y) * k) =
          if y = x then f x * (n : ℂ) else 0 := by
      intro y
      rw [sum_stdAddChar_eq_ite]
      by_cases hy : y = x
      · subst hy; simp
      · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
        simp [hy, hne]
    simp_rw [hterm]
    simp
  rw [hsum]
  field_simp

/-- Plancherel identity on `ZMod n`: `∑ k, ‖walkDFT n f k‖² = n * ∑ x, ‖f x‖²`. -/
theorem walkDFT_plancherel (f : ZMod n → ℂ) :
    ∑ k : ZMod n, ‖walkDFT n f k‖ ^ 2 = (n : ℝ) * ∑ x : ZMod n, ‖f x‖ ^ 2 := by
  have hc : ∑ k : ZMod n, star (walkDFT n f k) * walkDFT n f k =
      (n : ℂ) * ∑ x : ZMod n, star (f x) * f x := by
    have hexp : ∀ k : ZMod n,
        star (walkDFT n f k) * walkDFT n f k =
          ∑ x : ZMod n, ∑ y : ZMod n,
            (star (f x) * f y) * ZMod.stdAddChar ((x - y) * k) := by
      intro k
      simp only [walkDFT_apply, star_sum, star_mul, star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hchar : ZMod.stdAddChar (k * x) * star (ZMod.stdAddChar (k * y)) =
          ZMod.stdAddChar ((x - y) * k) := by
        rw [← stdAddChar_neg_eq_star, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      calc
        star (f x) * ZMod.stdAddChar (k * x) * (star (ZMod.stdAddChar (k * y)) * f y)
            = (star (f x) * f y) * (ZMod.stdAddChar (k * x) * star (ZMod.stdAddChar (k * y))) := by
              ring
        _ = (star (f x) * f y) * ZMod.stdAddChar ((x - y) * k) := by rw [hchar]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have h1 : ∀ x : ZMod n,
        (∑ k : ZMod n, ∑ y : ZMod n, (star (f x) * f y) * ZMod.stdAddChar ((x - y) * k)) =
          ∑ y : ZMod n, (star (f x) * f y) * ∑ k : ZMod n, ZMod.stdAddChar ((x - y) * k) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum]
    simp_rw [h1]
    have h2 : ∀ x : ZMod n,
        (∑ y : ZMod n, (star (f x) * f y) * ∑ k : ZMod n, ZMod.stdAddChar ((x - y) * k)) =
          (n : ℂ) * (star (f x) * f x) := by
      intro x
      have hterm : ∀ y : ZMod n,
          (star (f x) * f y) * ∑ k : ZMod n, ZMod.stdAddChar ((x - y) * k) =
            if y = x then (n : ℂ) * (star (f x) * f x) else 0 := by
        intro y
        rw [sum_stdAddChar_eq_ite]
        by_cases hy : y = x
        · subst hy; simp [mul_comm]
        · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
          simp [hy, hne]
      simp_rw [hterm]
      simp
    simp_rw [h2, ← Finset.mul_sum]
  have hre := congrArg Complex.re hc
  have hL : (∑ k : ZMod n, star (walkDFT n f k) * walkDFT n f k).re =
      ∑ k : ZMod n, ‖walkDFT n f k‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_def, Complex.conj_mul']
    norm_cast
  have hR : ((n : ℂ) * ∑ x : ZMod n, star (f x) * f x).re =
      (n : ℝ) * ∑ x : ZMod n, ‖f x‖ ^ 2 := by
    have hnat : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; rfl
    rw [hnat, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_def, Complex.conj_mul']
    norm_cast
  rw [hL, hR] at hre
  exact hre

/-! ### 3. Donoho–Stark support uncertainty on the 1D ring `ZMod n` -/

/-- Support of a function `f : ZMod n → ℂ` in place space. -/
noncomputable def suppPos (f : ZMod n → ℂ) : Finset (ZMod n) :=
  Finset.univ.filter fun x => f x ≠ 0

/-- Support of `walkDFT n f` in momentum space. -/
noncomputable def suppMom (f : ZMod n → ℂ) : Finset (ZMod n) :=
  Finset.univ.filter fun k => walkDFT n f k ≠ 0

lemma walkDFT_norm_sq_le (f : ZMod n → ℂ) (k : ZMod n) :
    ‖walkDFT n f k‖ ^ 2 ≤ ((suppPos n f).card : ℝ) * ∑ x : ZMod n, ‖f x‖ ^ 2 := by
  have hsum : walkDFT n f k =
      ∑ x ∈ suppPos n f, star (ZMod.stdAddChar (k * x)) * f x := by
    rw [walkDFT_apply]
    unfold suppPos
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : f x = 0 <;> simp [hx]
  have htri : ‖walkDFT n f k‖ ≤ ∑ x ∈ suppPos n f, ‖f x‖ := by
    rw [hsum]
    calc
      ‖∑ x ∈ suppPos n f, star (ZMod.stdAddChar (k * x)) * f x‖
          ≤ ∑ x ∈ suppPos n f, ‖star (ZMod.stdAddChar (k * x)) * f x‖ := norm_sum_le _ _
      _ = ∑ x ∈ suppPos n f, ‖f x‖ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [norm_mul, star_def, Complex.norm_conj, stdAddChar_norm, one_mul]
  have hsq : ‖walkDFT n f k‖ ^ 2 ≤ (∑ x ∈ suppPos n f, ‖f x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ x ∈ suppPos n f, (1 : ℝ) * ‖f x‖) ^ 2 ≤
      (∑ x ∈ suppPos n f, (1 : ℝ) ^ 2) * (∑ x ∈ suppPos n f, ‖f x‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (suppPos n f) (fun _ => (1 : ℝ)) (fun x => ‖f x‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsub : ∑ x ∈ suppPos n f, ‖f x‖ ^ 2 ≤ ∑ x : ZMod n, ‖f x‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have hcard0 : (0 : ℝ) ≤ ((suppPos n f).card : ℝ) := Nat.cast_nonneg _
  exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_left hsub hcard0))

/-- **1D Support uncertainty on the ring `ZMod n`:** for every `n ≥ 1` and every nonzero
`f : ZMod n → ℂ`, `|(supp f)| * |(supp (walkDFT n f))| ≥ n`. -/
theorem support_uncertainty_1d (f : ZMod n → ℂ) (hf : f ≠ 0) :
    n ≤ (suppPos n f).card * (suppMom n f).card := by
  have hex : ∃ x₀ : ZMod n, f x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  obtain ⟨x₀, hx₀⟩ := hex
  have hnorm_pos : 0 < ∑ x : ZMod n, ‖f x‖ ^ 2 := by
    have hx₀_pos : 0 < ‖f x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
    have hle : ‖f x₀‖ ^ 2 ≤ ∑ x : ZMod n, ‖f x‖ ^ 2 :=
      Finset.single_le_sum (fun x _ => sq_nonneg (‖f x‖)) (Finset.mem_univ x₀)
    linarith
  have hplan := walkDFT_plancherel n f
  have hsupp_sum : ∑ k : ZMod n, ‖walkDFT n f k‖ ^ 2 =
      ∑ k ∈ suppMom n f, ‖walkDFT n f k‖ ^ 2 := by
    unfold suppMom
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : walkDFT n f k = 0 <;> simp [hk]
  have hupper : ∑ k ∈ suppMom n f, ‖walkDFT n f k‖ ^ 2 ≤
      ((suppMom n f).card : ℝ) * (((suppPos n f).card : ℝ) * ∑ x : ZMod n, ‖f x‖ ^ 2) := by
    calc
      ∑ k ∈ suppMom n f, ‖walkDFT n f k‖ ^ 2
          ≤ ∑ _k ∈ suppMom n f, ((suppPos n f).card : ℝ) * ∑ x : ZMod n, ‖f x‖ ^ 2 :=
            Finset.sum_le_sum fun k _ => walkDFT_norm_sq_le n f k
      _ = ((suppMom n f).card : ℝ) * (((suppPos n f).card : ℝ) * ∑ x : ZMod n, ‖f x‖ ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hineq : (n : ℝ) * (∑ x : ZMod n, ‖f x‖ ^ 2) ≤
      (((suppPos n f).card : ℝ) * ((suppMom n f).card : ℝ)) * (∑ x : ZMod n, ‖f x‖ ^ 2) := by
    calc
      (n : ℝ) * (∑ x : ZMod n, ‖f x‖ ^ 2)
          = ∑ k : ZMod n, ‖walkDFT n f k‖ ^ 2 := hplan.symm
      _ = ∑ k ∈ suppMom n f, ‖walkDFT n f k‖ ^ 2 := hsupp_sum
      _ ≤ ((suppMom n f).card : ℝ) * (((suppPos n f).card : ℝ) * ∑ x : ZMod n, ‖f x‖ ^ 2) :=
            hupper
      _ = (((suppPos n f).card : ℝ) * ((suppMom n f).card : ℝ)) * ∑ x : ZMod n, ‖f x‖ ^ 2 := by
            ring
  have hreal : (n : ℝ) ≤ ((suppPos n f).card : ℝ) * ((suppMom n f).card : ℝ) :=
    le_of_mul_le_mul_right hineq hnorm_pos
  exact_mod_cast hreal

/-- Sharpness at the position-localised extreme: `f = Pi.single x₀ 1` has `|suppPos| = 1` and
`|suppMom| = n`, attaining `1 * n = n`. -/
theorem support_uncertainty_1d_sharp_pos (x₀ : ZMod n) :
    (suppPos n (Pi.single x₀ (1 : ℂ))).card = 1 ∧
      (suppMom n (Pi.single x₀ (1 : ℂ))).card = n := by
  constructor
  · have hs : suppPos n (Pi.single x₀ (1 : ℂ)) = {x₀} := by
      ext x
      simp only [suppPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hx : x = x₀
      · subst hx; simp
      · simp [hx]
    rw [hs, Finset.card_singleton]
  · have hm : suppMom n (Pi.single x₀ (1 : ℂ)) = Finset.univ := by
      ext k
      simp only [suppMom, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hval : walkDFT n (Pi.single x₀ (1 : ℂ)) k = star (ZMod.stdAddChar (k * x₀)) := by
        rw [walkDFT_apply]
        have hterm : ∀ x : ZMod n,
            star (ZMod.stdAddChar (k * x)) * (Pi.single x₀ (1 : ℂ) : ZMod n → ℂ) x =
              if x = x₀ then star (ZMod.stdAddChar (k * x₀)) else 0 := by
          intro x
          by_cases hx : x = x₀
          · subst hx; simp
          · simp [hx]
        simp_rw [hterm]
        simp
      rw [hval]
      intro h0
      have hnorm : ‖star (ZMod.stdAddChar (k * x₀))‖ = 1 := by
        rw [star_def, Complex.norm_conj, stdAddChar_norm]
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    rw [hm, Finset.card_univ, ZMod.card]

/-- Sharpness at the momentum-localised extreme: `f = planeWave1D n k₀` has `|suppPos| = n` and
`|suppMom| = 1`, attaining `n * 1 = n`. -/
theorem support_uncertainty_1d_sharp_mom (k₀ : ZMod n) :
    (suppPos n (planeWave1D n k₀)).card = n ∧
      (suppMom n (planeWave1D n k₀)).card = 1 := by
  constructor
  · have hs : suppPos n (planeWave1D n k₀) = Finset.univ := by
      ext x
      simp only [suppPos, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro h0
      have hnorm := planeWave1D_norm n k₀ x
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    rw [hs, Finset.card_univ, ZMod.card]
  · have hm : suppMom n (planeWave1D n k₀) = {k₀} := by
      ext k
      simp only [suppMom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hip : walkDFT n (planeWave1D n k₀) k = if k = k₀ then (n : ℂ) else 0 := by
        show ip (planeWave1D n k) (planeWave1D n k₀) = _
        rw [planeWave1D_ip]
      rw [hip]
      by_cases hk : k = k₀
      · subst hk
        have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
        simp [hn]
      · simp [hk]
    rw [hm, Finset.card_singleton]

end Ring1D

/-! ### 4. 4D tower-box transform in `boxPlaneWave` and support uncertainty `≥ n⁴` -/

section Box4D

variable (n : ℕ) [NeZero n]

/-- Lift a momentum index `k : Place n` to `Fin 4 → ℤ` via coordinatewise `ZMod.val`. -/
def liftCoord (k : Place n) : Fin 4 → ℤ := fun j => ((k j).val : ℤ)

lemma liftCoord_cast (k : Place n) (j : Fin 4) :
    ((liftCoord n k j : ℤ) : ZMod n) = k j := by
  unfold liftCoord
  push_cast
  exact ZMod.natCast_zmod_val (k j)

/-- `HeisenbergOnTheWalk.boxPlaneWave` factors as `(1/n²) ∏ planeWave1D`. -/
theorem boxPlaneWave_eq_prod_planeWave1D (m : Fin 4 → ℤ) (v : Place n) :
    boxPlaneWave n m v =
      ((n : ℂ) ^ 2)⁻¹ * ∏ j : Fin 4, planeWave1D n (m j : ZMod n) (v j) :=
  rfl

/-- Discrete Fourier transform on `Place n → ℂ` with respect to the normalised `shiftAxisOp`
eigenbasis `boxPlaneWave`. -/
noncomputable def boxDFT : (Place n → ℂ) →ₗ[ℂ] (Place n → ℂ) where
  toFun f k := ip (boxPlaneWave n (liftCoord n k)) f
  map_add' f g := by
    ext k
    exact ip_add_right (boxPlaneWave n (liftCoord n k)) f g
  map_smul' c f := by
    ext k
    exact ip_smul_right c (boxPlaneWave n (liftCoord n k)) f

lemma boxDFT_apply (f : Place n → ℂ) (k : Place n) :
    boxDFT n f k = ∑ v : Place n, star (boxPlaneWave n (liftCoord n k) v) * f v :=
  rfl

/-- `boxDFT n` diagonalises every `shiftAxisOp n i` with eigenvalue
`exp (i * Pm n (liftCoord n k) i) = ZMod.stdAddChar (k i)`. -/
theorem boxDFT_shiftAxisOp (f : Place n → ℂ) (k : Place n) (i : Fin 4) :
    boxDFT n (shiftAxisOp n i f) k =
      Complex.exp (Complex.I * (Pm n (liftCoord n k) i : ℂ)) * boxDFT n f k := by
  have hadj : ip (boxPlaneWave n (liftCoord n k)) (shiftAxisOp n i f) =
      ip (shiftAxisAdjOp n i (boxPlaneWave n (liftCoord n k))) f :=
    (shiftAxisOp_adjoint' n i (boxPlaneWave n (liftCoord n k)) f).symm
  show ip (boxPlaneWave n (liftCoord n k)) (shiftAxisOp n i f) = _
  rw [hadj, boxPlaneWave_shiftAdj_eigen, ip_smul_left]
  congr 1
  have hconj : star (Complex.exp (-(Complex.I * (Pm n (liftCoord n k) i : ℂ)))) =
      Complex.exp (Complex.I * (Pm n (liftCoord n k) i : ℂ)) := by
    have hre : - (Complex.I * (Pm n (liftCoord n k) i : ℂ)) =
        ((- (Pm n (liftCoord n k) i) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hre' : Complex.I * (Pm n (liftCoord n k) i : ℂ) =
        ((Pm n (liftCoord n k) i : ℝ) : ℂ) * Complex.I := by ring
    rw [hre, hre', Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, star_def,
      map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  exact hconj

lemma boxPlaneWave_lift_ip (k₁ k₂ : Place n) :
    ip (boxPlaneWave n (liftCoord n k₁)) (boxPlaneWave n (liftCoord n k₂)) =
      if k₁ = k₂ then 1 else 0 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold ip
  have hterm : ∀ v : Place n,
      star (boxPlaneWave n (liftCoord n k₁) v) * boxPlaneWave n (liftCoord n k₂) v =
        ((n : ℂ) ^ 4)⁻¹ * ∏ j : Fin 4, ZMod.stdAddChar ((k₂ j - k₁ j) * v j) := by
    intro v
    simp only [boxPlaneWave, liftCoord_cast, star_mul, Complex.star_def, map_inv₀, map_pow,
      Complex.conj_natCast, map_prod]
    have hprod : (∏ j : Fin 4, (starRingEnd ℂ) (ZMod.stdAddChar (k₁ j * v j))) *
        (∏ j : Fin 4, ZMod.stdAddChar (k₂ j * v j)) =
        ∏ j : Fin 4, ZMod.stdAddChar ((k₂ j - k₁ j) * v j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      change star (ZMod.stdAddChar (k₁ j * v j)) * ZMod.stdAddChar (k₂ j * v j) = _
      rw [← stdAddChar_neg_eq_star, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    calc
      (∏ j : Fin 4, (starRingEnd ℂ) (ZMod.stdAddChar (k₁ j * v j))) * ((n : ℂ) ^ 2)⁻¹ *
          (((n : ℂ) ^ 2)⁻¹ * ∏ j : Fin 4, ZMod.stdAddChar (k₂ j * v j))
          = (((n : ℂ) ^ 2)⁻¹ * ((n : ℂ) ^ 2)⁻¹) *
              ((∏ j : Fin 4, (starRingEnd ℂ) (ZMod.stdAddChar (k₁ j * v j))) *
                (∏ j : Fin 4, ZMod.stdAddChar (k₂ j * v j))) := by ring
      _ = ((n : ℂ) ^ 4)⁻¹ * ∏ j : Fin 4, ZMod.stdAddChar ((k₂ j - k₁ j) * v j) := by
          rw [hprod]; congr 1; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hprod_sum : ∑ v : Place n, ∏ j : Fin 4, ZMod.stdAddChar ((k₂ j - k₁ j) * v j) =
      ∏ j : Fin 4, ∑ x : ZMod n, ZMod.stdAddChar ((k₂ j - k₁ j) * x) :=
    (Fintype.prod_sum (fun j x => ZMod.stdAddChar ((k₂ j - k₁ j) * x))).symm
  rw [hprod_sum]
  by_cases h : k₁ = k₂
  · subst h
    simp [sub_self, ZMod.card]
  · have hj : ∃ j : Fin 4, k₁ j ≠ k₂ j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j₀, hj₀⟩ := hj
    have h0 : ∑ x : ZMod n, ZMod.stdAddChar ((k₂ j₀ - k₁ j₀) * x) = 0 :=
      sum_stdAddChar_mul n (k₂ j₀ - k₁ j₀) (sub_ne_zero.mpr (Ne.symm hj₀))
    have hprod0 : ∏ j : Fin 4, ∑ x : ZMod n, ZMod.stdAddChar ((k₂ j - k₁ j) * x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) h0
    simp [h, hprod0]

/-- Spectral expansion of `f : Place n → ℂ` in the orthonormal basis `boxPlaneWave`. -/
theorem boxDFT_inversion (f : Place n → ℂ) :
    ∑ k : Place n, boxDFT n f k • boxPlaneWave n (liftCoord n k) = f := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  ext v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, boxDFT_apply]
  have hswap : ∑ k : Place n,
      (∑ w : Place n, star (boxPlaneWave n (liftCoord n k) w) * f w) *
        boxPlaneWave n (liftCoord n k) v =
      ∑ w : Place n, f w *
        ∑ k : Place n, star (boxPlaneWave n (liftCoord n k) w) *
          boxPlaneWave n (liftCoord n k) v := by
    calc
      ∑ k : Place n,
          (∑ w : Place n, star (boxPlaneWave n (liftCoord n k) w) * f w) *
            boxPlaneWave n (liftCoord n k) v
          = ∑ k : Place n, ∑ w : Place n,
              f w * (star (boxPlaneWave n (liftCoord n k) w) *
                boxPlaneWave n (liftCoord n k) v) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ w : Place n, ∑ k : Place n,
            f w * (star (boxPlaneWave n (liftCoord n k) w) *
              boxPlaneWave n (liftCoord n k) v) := Finset.sum_comm
      _ = ∑ w : Place n, f w *
            ∑ k : Place n, star (boxPlaneWave n (liftCoord n k) w) *
              boxPlaneWave n (liftCoord n k) v := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.mul_sum]
  rw [hswap]
  have hinner : ∀ w : Place n,
      ∑ k : Place n, star (boxPlaneWave n (liftCoord n k) w) *
        boxPlaneWave n (liftCoord n k) v = if w = v then 1 else 0 := by
    intro w
    have hterm : ∀ k : Place n,
        star (boxPlaneWave n (liftCoord n k) w) * boxPlaneWave n (liftCoord n k) v =
          ((n : ℂ) ^ 4)⁻¹ * ∏ j : Fin 4, ZMod.stdAddChar ((v j - w j) * k j) := by
      intro k
      simp only [boxPlaneWave, liftCoord_cast, star_mul, Complex.star_def, map_inv₀, map_pow,
        Complex.conj_natCast, map_prod]
      have hprod : (∏ j : Fin 4, (starRingEnd ℂ) (ZMod.stdAddChar (k j * w j))) *
          (∏ j : Fin 4, ZMod.stdAddChar (k j * v j)) =
          ∏ j : Fin 4, ZMod.stdAddChar ((v j - w j) * k j) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        change star (ZMod.stdAddChar (k j * w j)) * ZMod.stdAddChar (k j * v j) = _
        rw [← stdAddChar_neg_eq_star, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      calc
        (∏ j : Fin 4, (starRingEnd ℂ) (ZMod.stdAddChar (k j * w j))) * ((n : ℂ) ^ 2)⁻¹ *
            (((n : ℂ) ^ 2)⁻¹ * ∏ j : Fin 4, ZMod.stdAddChar (k j * v j))
            = (((n : ℂ) ^ 2)⁻¹ * ((n : ℂ) ^ 2)⁻¹) *
                ((∏ j : Fin 4, (starRingEnd ℂ) (ZMod.stdAddChar (k j * w j))) *
                  (∏ j : Fin 4, ZMod.stdAddChar (k j * v j))) := by ring
        _ = ((n : ℂ) ^ 4)⁻¹ * ∏ j : Fin 4, ZMod.stdAddChar ((v j - w j) * k j) := by
            rw [hprod]; congr 1; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [(Fintype.prod_sum (fun j x => ZMod.stdAddChar ((v j - w j) * x))).symm]
    by_cases hw : w = v
    · subst hw
      simp [sub_self, ZMod.card]
    · have hj : ∃ j : Fin 4, w j ≠ v j := by
        by_contra hall
        push Not at hall
        exact hw (funext hall)
      obtain ⟨j₀, hj₀⟩ := hj
      have h0 : ∑ x : ZMod n, ZMod.stdAddChar ((v j₀ - w j₀) * x) = 0 :=
        sum_stdAddChar_mul n (v j₀ - w j₀) (sub_ne_zero.mpr (Ne.symm hj₀))
      have hprod0 : (∏ j : Fin 4, ∑ x : ZMod n, ZMod.stdAddChar ((v j - w j) * x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) h0
      simp [hw, hprod0]
  simp_rw [hinner]
  simp

/-- Plancherel identity on `Place n`: `∑ k, ‖boxDFT n f k‖² = ∑ v, ‖f v‖²`. -/
theorem boxDFT_plancherel (f : Place n → ℂ) :
    ∑ k : Place n, ‖boxDFT n f k‖ ^ 2 = ∑ v : Place n, ‖f v‖ ^ 2 := by
  have hc : ∑ k : Place n, star (boxDFT n f k) * boxDFT n f k =
      ∑ v : Place n, star (f v) * f v := by
    have hinv := boxDFT_inversion n f
    calc
      ∑ k : Place n, star (boxDFT n f k) * boxDFT n f k
          = ip (∑ k : Place n, boxDFT n f k • boxPlaneWave n (liftCoord n k))
              (∑ k' : Place n, boxDFT n f k' • boxPlaneWave n (liftCoord n k')) := by
            have hsum_ip : ∀ (g : Place n → ℂ),
                ip (∑ k : Place n, boxDFT n f k • boxPlaneWave n (liftCoord n k)) g =
                  ∑ k : Place n, star (boxDFT n f k) * ip (boxPlaneWave n (liftCoord n k)) g := by
              intro g
              unfold ip
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul]
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
            rw [hsum_ip]
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            unfold ip
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have hswap : ∑ v : Place n, star (boxPlaneWave n (liftCoord n k) v) *
                ∑ k' : Place n, boxDFT n f k' * boxPlaneWave n (liftCoord n k') v =
                ∑ k' : Place n, boxDFT n f k' *
                  ip (boxPlaneWave n (liftCoord n k)) (boxPlaneWave n (liftCoord n k')) := by
              calc
                ∑ v : Place n, star (boxPlaneWave n (liftCoord n k) v) *
                    ∑ k' : Place n, boxDFT n f k' * boxPlaneWave n (liftCoord n k') v
                    = ∑ v : Place n, ∑ k' : Place n,
                        boxDFT n f k' * (star (boxPlaneWave n (liftCoord n k) v) *
                          boxPlaneWave n (liftCoord n k') v) := by
                      refine Finset.sum_congr rfl fun v _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun k' _ => by ring
                _ = ∑ k' : Place n, ∑ v : Place n,
                      boxDFT n f k' * (star (boxPlaneWave n (liftCoord n k) v) *
                        boxPlaneWave n (liftCoord n k') v) := Finset.sum_comm
                _ = ∑ k' : Place n, boxDFT n f k' *
                      ip (boxPlaneWave n (liftCoord n k)) (boxPlaneWave n (liftCoord n k')) := by
                      refine Finset.sum_congr rfl fun k' _ => ?_
                      rw [← Finset.mul_sum]
                      rfl
            rw [hswap]
            simp_rw [boxPlaneWave_lift_ip]
            simp
      _ = ip f f := by rw [hinv]
      _ = ∑ v : Place n, star (f v) * f v := rfl
  have hre := congrArg Complex.re hc
  have hL : (∑ k : Place n, star (boxDFT n f k) * boxDFT n f k).re =
      ∑ k : Place n, ‖boxDFT n f k‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_def, Complex.conj_mul']
    norm_cast
  have hR : (∑ v : Place n, star (f v) * f v).re = ∑ v : Place n, ‖f v‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [star_def, Complex.conj_mul']
    norm_cast
  rw [hL, hR] at hre
  exact hre

/-- Support of `f : Place n → ℂ` on the 4D periodic box. -/
noncomputable def supp4Pos (f : Place n → ℂ) : Finset (Place n) :=
  Finset.univ.filter fun v => f v ≠ 0

/-- Support of `boxDFT n f` in 4D box momentum space. -/
noncomputable def supp4Mom (f : Place n → ℂ) : Finset (Place n) :=
  Finset.univ.filter fun k => boxDFT n f k ≠ 0

lemma boxDFT_norm_sq_le (f : Place n → ℂ) (k : Place n) :
    ‖boxDFT n f k‖ ^ 2 ≤
      (((supp4Pos n f).card : ℝ) / (n : ℝ) ^ 4) * ∑ v : Place n, ‖f v‖ ^ 2 := by
  have hsum : boxDFT n f k =
      ∑ v ∈ supp4Pos n f, star (boxPlaneWave n (liftCoord n k) v) * f v := by
    rw [boxDFT_apply]
    unfold supp4Pos
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : f v = 0 <;> simp [hv]
  have htri : ‖boxDFT n f k‖ ≤
      ∑ v ∈ supp4Pos n f, ‖boxPlaneWave n (liftCoord n k) v‖ * ‖f v‖ := by
    rw [hsum]
    calc
      ‖∑ v ∈ supp4Pos n f, star (boxPlaneWave n (liftCoord n k) v) * f v‖
          ≤ ∑ v ∈ supp4Pos n f, ‖star (boxPlaneWave n (liftCoord n k) v) * f v‖ :=
            norm_sum_le _ _
      _ = ∑ v ∈ supp4Pos n f, ‖boxPlaneWave n (liftCoord n k) v‖ * ‖f v‖ := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [norm_mul, star_def, Complex.norm_conj]
  have hsq : ‖boxDFT n f k‖ ^ 2 ≤
      (∑ v ∈ supp4Pos n f, ‖boxPlaneWave n (liftCoord n k) v‖ * ‖f v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ v ∈ supp4Pos n f, ‖boxPlaneWave n (liftCoord n k) v‖ * ‖f v‖) ^ 2 ≤
      (∑ v ∈ supp4Pos n f, ‖boxPlaneWave n (liftCoord n k) v‖ ^ 2) *
        (∑ v ∈ supp4Pos n f, ‖f v‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (supp4Pos n f)
      (fun v => ‖boxPlaneWave n (liftCoord n k) v‖) (fun v => ‖f v‖)
  have hcard : ∑ v ∈ supp4Pos n f, ‖boxPlaneWave n (liftCoord n k) v‖ ^ 2 =
      ((supp4Pos n f).card : ℝ) / (n : ℝ) ^ 4 := by
    simp_rw [boxPlaneWave_normSq_at]
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hsub : ∑ v ∈ supp4Pos n f, ‖f v‖ ^ 2 ≤ ∑ v : Place n, ‖f v‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun v => sq_nonneg _
  have hnonneg : (0 : ℝ) ≤ ((supp4Pos n f).card : ℝ) / (n : ℝ) ^ 4 := by positivity
  rw [hcard] at hcs
  exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_left hsub hnonneg))

/-- **4D Support uncertainty on the tower's box `Place n`:** for every `n ≥ 1` and every nonzero
`f : Place n → ℂ`, `|supp4Pos n f| * |supp4Mom n f| ≥ n⁴`. -/
theorem support_uncertainty_4d (f : Place n → ℂ) (hf : f ≠ 0) :
    n ^ 4 ≤ (supp4Pos n f).card * (supp4Mom n f).card := by
  have hex : ∃ v₀ : Place n, f v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  obtain ⟨v₀, hv₀⟩ := hex
  have hnorm_pos : 0 < ∑ v : Place n, ‖f v‖ ^ 2 := by
    have hv₀_pos : 0 < ‖f v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
    have hle : ‖f v₀‖ ^ 2 ≤ ∑ v : Place n, ‖f v‖ ^ 2 :=
      Finset.single_le_sum (fun v _ => sq_nonneg (‖f v‖)) (Finset.mem_univ v₀)
    linarith
  have hplan := boxDFT_plancherel n f
  have hsupp_sum : ∑ k : Place n, ‖boxDFT n f k‖ ^ 2 =
      ∑ k ∈ supp4Mom n f, ‖boxDFT n f k‖ ^ 2 := by
    unfold supp4Mom
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : boxDFT n f k = 0 <;> simp [hk]
  have hupper : ∑ k ∈ supp4Mom n f, ‖boxDFT n f k‖ ^ 2 ≤
      ((supp4Mom n f).card : ℝ) *
        ((((supp4Pos n f).card : ℝ) / (n : ℝ) ^ 4) * ∑ v : Place n, ‖f v‖ ^ 2) := by
    calc
      ∑ k ∈ supp4Mom n f, ‖boxDFT n f k‖ ^ 2
          ≤ ∑ _k ∈ supp4Mom n f,
              (((supp4Pos n f).card : ℝ) / (n : ℝ) ^ 4) * ∑ v : Place n, ‖f v‖ ^ 2 :=
            Finset.sum_le_sum fun k _ => boxDFT_norm_sq_le n f k
      _ = ((supp4Mom n f).card : ℝ) *
            ((((supp4Pos n f).card : ℝ) / (n : ℝ) ^ 4) * ∑ v : Place n, ‖f v‖ ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hineq : 1 * (∑ v : Place n, ‖f v‖ ^ 2) ≤
      ((((supp4Pos n f).card : ℝ) * ((supp4Mom n f).card : ℝ)) / (n : ℝ) ^ 4) *
        (∑ v : Place n, ‖f v‖ ^ 2) := by
    calc
      1 * (∑ v : Place n, ‖f v‖ ^ 2)
          = ∑ k : Place n, ‖boxDFT n f k‖ ^ 2 := by rw [one_mul, hplan]
      _ = ∑ k ∈ supp4Mom n f, ‖boxDFT n f k‖ ^ 2 := hsupp_sum
      _ ≤ ((supp4Mom n f).card : ℝ) *
            ((((supp4Pos n f).card : ℝ) / (n : ℝ) ^ 4) * ∑ v : Place n, ‖f v‖ ^ 2) := hupper
      _ = ((((supp4Pos n f).card : ℝ) * ((supp4Mom n f).card : ℝ)) / (n : ℝ) ^ 4) *
            ∑ v : Place n, ‖f v‖ ^ 2 := by ring
  have hreal1 : (1 : ℝ) ≤ (((supp4Pos n f).card : ℝ) * ((supp4Mom n f).card : ℝ)) / (n : ℝ) ^ 4 :=
    le_of_mul_le_mul_right hineq hnorm_pos
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    positivity
  have hreal : ((n ^ 4 : ℕ) : ℝ) ≤ ((supp4Pos n f).card * (supp4Mom n f).card : ℕ) := by
    push_cast
    exact (one_le_div hn4).mp hreal1
  exact_mod_cast hreal

/-- Sharpness on `Place n` at the position-localised extreme `Pi.single v₀ 1`: `1 * n⁴ = n⁴`. -/
theorem support_uncertainty_4d_sharp_pos (v₀ : Place n) :
    (supp4Pos n (Pi.single v₀ (1 : ℂ))).card = 1 ∧
      (supp4Mom n (Pi.single v₀ (1 : ℂ))).card = n ^ 4 := by
  constructor
  · have hs : supp4Pos n (Pi.single v₀ (1 : ℂ)) = {v₀} := by
      ext v
      simp only [supp4Pos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hv : v = v₀
      · subst hv; simp
      · simp [hv]
    rw [hs, Finset.card_singleton]
  · have hm : supp4Mom n (Pi.single v₀ (1 : ℂ)) = Finset.univ := by
      ext k
      simp only [supp4Mom, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hval : boxDFT n (Pi.single v₀ (1 : ℂ)) k =
          star (boxPlaneWave n (liftCoord n k) v₀) := by
        rw [boxDFT_apply]
        have hterm : ∀ v : Place n,
            star (boxPlaneWave n (liftCoord n k) v) * (Pi.single v₀ (1 : ℂ) : Place n → ℂ) v =
              if v = v₀ then star (boxPlaneWave n (liftCoord n k) v₀) else 0 := by
          intro v
          by_cases hv : v = v₀
          · subst hv; simp
          · simp [hv]
        simp_rw [hterm]
        simp
      rw [hval]
      intro h0
      have hsq := boxPlaneWave_normSq_at n (liftCoord n k) v₀
      have hnorm : ‖star (boxPlaneWave n (liftCoord n k) v₀)‖ ^ 2 = (1 : ℝ) / (n : ℝ) ^ 4 := by
        rw [star_def, Complex.norm_conj, hsq]
      rw [h0, norm_zero, zero_pow (by norm_num)] at hnorm
      have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
      have : (1 : ℝ) / (n : ℝ) ^ 4 ≠ 0 := by positivity
      exact this hnorm.symm
    rw [hm, Finset.card_univ]
    simp [Place, ZMod.card]

/-- Sharpness on `Place n` at the momentum-localised extreme `boxPlaneWave`: `n⁴ * 1 = n⁴`. -/
theorem support_uncertainty_4d_sharp_mom (k₀ : Place n) :
    (supp4Pos n (boxPlaneWave n (liftCoord n k₀))).card = n ^ 4 ∧
      (supp4Mom n (boxPlaneWave n (liftCoord n k₀))).card = 1 := by
  constructor
  · have hs : supp4Pos n (boxPlaneWave n (liftCoord n k₀)) = Finset.univ := by
      ext v
      simp only [supp4Pos, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro h0
      have hsq := boxPlaneWave_normSq_at n (liftCoord n k₀) v
      rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
      have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
      have : (1 : ℝ) / (n : ℝ) ^ 4 ≠ 0 := by positivity
      exact this hsq.symm
    rw [hs, Finset.card_univ]
    simp [Place, ZMod.card]
  · have hm : supp4Mom n (boxPlaneWave n (liftCoord n k₀)) = {k₀} := by
      ext k
      simp only [supp4Mom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hip : boxDFT n (boxPlaneWave n (liftCoord n k₀)) k = if k = k₀ then 1 else 0 := by
        show ip (boxPlaneWave n (liftCoord n k)) (boxPlaneWave n (liftCoord n k₀)) = _
        exact boxPlaneWave_lift_ip n k k₀
      rw [hip]
      by_cases hk : k = k₀
      · subst hk; simp
      · simp [hk]
    rw [hm, Finset.card_singleton]

end Box4D

/-! ### 5. Collecting theorem -/

/-- **Uncertainty of supports on the ring and the box (CRY-091).**
1. On the 1D ring `ZMod n` (`n ≥ 1`) with `KinematicsOnTheWalk.shiftS`, `clockZ`, and
   `weyl_relation`:
   * The discrete Fourier transform `walkDFT n` expands every function in the `shiftS`
     eigenbasis `planeWave1D n k` (`shiftS n (planeWave1D n k) = ZMod.stdAddChar k • planeWave1D n k`)
     and diagonalises `shiftS n` into `clockZ n` (`walkDFT n (shiftS n f) = clockZ n (walkDFT n f)`),
     intertwining `clockZ n` with `shiftAdjOp n` and mapping `S Z = w Z S` to `Z S† = w S† Z`.
   * Plancherel holds (`∑ k, ‖walkDFT n f k‖² = n * ∑ x, ‖f x‖²`), and for every nonzero
     `f : ZMod n → ℂ`,
     `n ≤ |{x | f x ≠ 0}| * |{k | walkDFT n f k ≠ 0}|`
     (an explicit numerical bound `n`, sharp at `Pi.single x₀ 1` and `planeWave1D n k₀`).
2. On the 4D tower box `Place n = Fin 4 → ZMod n`:
   * `planeWave1D` is the 1D factor of `HeisenbergOnTheWalk.boxPlaneWave`, and `boxDFT n`
     diagonalises every `shiftAxisOp n i` with eigenvalue `exp (i * Pm n (liftCoord n k) i)`.
   * For every nonzero `f : Place n → ℂ`,
     `n ^ 4 ≤ |{v | f v ≠ 0}| * |{k | boxDFT n f k ≠ 0}|`
     (sharp at `Pi.single v₀ 1` and `boxPlaneWave`). -/
theorem support_uncertainty (n : ℕ) [NeZero n] :
    (∀ k : ZMod n, shiftS n (planeWave1D n k) = ZMod.stdAddChar k • planeWave1D n k) ∧
    (∀ f : ZMod n → ℂ, walkDFT n (shiftS n f) = clockZ n (walkDFT n f)) ∧
    (∀ f : ZMod n → ℂ, walkDFT n (clockZ n f) = shiftAdjOp n (walkDFT n f)) ∧
    (clockOp n ∘ₗ shiftAdjOp n = wN n • (shiftAdjOp n ∘ₗ clockOp n)) ∧
    (∀ f : ZMod n → ℂ, (n : ℂ)⁻¹ • ∑ k : ZMod n, walkDFT n f k • planeWave1D n k = f) ∧
    (∀ f : ZMod n → ℂ,
      ∑ k : ZMod n, ‖walkDFT n f k‖ ^ 2 = (n : ℝ) * ∑ x : ZMod n, ‖f x‖ ^ 2) ∧
    (∀ f : ZMod n → ℂ, f ≠ 0 → n ≤ (suppPos n f).card * (suppMom n f).card) ∧
    (∀ x₀ : ZMod n, (suppPos n (Pi.single x₀ (1 : ℂ))).card = 1 ∧
      (suppMom n (Pi.single x₀ (1 : ℂ))).card = n) ∧
    (∀ k₀ : ZMod n, (suppPos n (planeWave1D n k₀)).card = n ∧
      (suppMom n (planeWave1D n k₀)).card = 1) ∧
    (∀ (m : Fin 4 → ℤ) (v : Place n),
      boxPlaneWave n m v = ((n : ℂ) ^ 2)⁻¹ * ∏ j : Fin 4, planeWave1D n (m j : ZMod n) (v j)) ∧
    (∀ (f : Place n → ℂ) (k : Place n) (i : Fin 4),
      boxDFT n (shiftAxisOp n i f) k =
        Complex.exp (Complex.I * (Pm n (liftCoord n k) i : ℂ)) * boxDFT n f k) ∧
    (∀ f : Place n → ℂ, ∑ k : Place n, boxDFT n f k • boxPlaneWave n (liftCoord n k) = f) ∧
    (∀ f : Place n → ℂ, ∑ k : Place n, ‖boxDFT n f k‖ ^ 2 = ∑ v : Place n, ‖f v‖ ^ 2) ∧
    (∀ f : Place n → ℂ, f ≠ 0 → n ^ 4 ≤ (supp4Pos n f).card * (supp4Mom n f).card) ∧
    (∀ v₀ : Place n, (supp4Pos n (Pi.single v₀ (1 : ℂ))).card = 1 ∧
      (supp4Mom n (Pi.single v₀ (1 : ℂ))).card = n ^ 4) ∧
    (∀ k₀ : Place n, (supp4Pos n (boxPlaneWave n (liftCoord n k₀))).card = n ^ 4 ∧
      (supp4Mom n (boxPlaneWave n (liftCoord n k₀))).card = 1) :=
  ⟨planeWave1D_shift_eigen n,
   walkDFT_shiftS n,
   walkDFT_clockZ n,
   dual_weyl_ZSd n,
   walkDFT_inversion n,
   walkDFT_plancherel n,
   support_uncertainty_1d n,
   support_uncertainty_1d_sharp_pos n,
   support_uncertainty_1d_sharp_mom n,
   boxPlaneWave_eq_prod_planeWave1D n,
   boxDFT_shiftAxisOp n,
   boxDFT_inversion n,
   boxDFT_plancherel n,
   support_uncertainty_4d n,
   support_uncertainty_4d_sharp_pos n,
   support_uncertainty_4d_sharp_mom n⟩

#print axioms support_uncertainty

end Physics.SpaceTime.UncertaintyOfSupports
