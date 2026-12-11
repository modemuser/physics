import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.SpinorAndDirac

/-!
# Clean-lattice `E_{10}` Web Boosts and `32D -> 8D` `DwellFlip` Unitarity, Dispersion & Conjugation

**Records:** CRY-064, CRY-075, CRY-078, CRY-150, CRY-417
**Shows:**
- `E10_Web_Boost_Rapidity_ProperTime_And_MassShell` (`CRY-075`, `CRY-078`, `CRY-094`): Real continuation `Q_web` of the `E_{10}` quadratic form `C10`, exact `SO^+(1,1)` hyperbolic boost invariance (`Q_web`, `B_lc`, `B_lorentz`), rapidity additivity, relativistic velocity addition, and proper-time / Lorentz-factor.
- `DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation` (`CRY-064`, `CRY-088`, `CRY-089`, `CRY-150`): Explicit `32 -> 8` isometry `V8_32` into the common `(-1, -1)` eigenspace of `X_B, Z_B`, exact unitarity and norm preservation of `W_8d`, `Cl_4` Dirac/Klein-Gordon dispersion `Hsin_8d^2 = (sin^2 k +.
**Does not show:**
- All physics labels (`boost`, `rapidity`, `proper time`, `mass shell`, `Dirac`, `Klein-Gordon`, `charge conjugation`) denote shape, not a result. Zero comparisons with measured physical constants appear anywhere in this file.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.WebBoostAndDwell

open Matrix BigOperators
open scoped Kronecker
open Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Storeys Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
  Physics.SpaceTime.Core Physics.Particles.SpinorAndDirac

/-! ## §3 `E_{10}` Web Boost, Rapidity, Proper Time & Mass-Shell (`CRY-075`, `CRY-078`, `CRY-094`) -/

def q8R (x : Fin 8 → ℝ) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, x i * (E8lit i j : ℝ) * x j

def Q_web (x_perp : Fin 8 → ℝ) (l f : ℝ) : ℝ := q8R x_perp - 2 * l * f

noncomputable def B_lc (η : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp η * p.1, Real.exp (-η) * p.2)

noncomputable def toMinkowski (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + p.2) / Real.sqrt 2, (p.1 - p.2) / Real.sqrt 2)

noncomputable def B_lorentz (η : ℝ) (tx : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cosh η * tx.1 + Real.sinh η * tx.2, Real.sinh η * tx.1 + Real.cosh η * tx.2)

/-- **Headline Theorem 3 (`E10_Web_Boost_Rapidity_ProperTime_And_MassShell`, `CRY-075`, `CRY-078`, `CRY-089`, `CRY-094`, `shape, not a result`):**
Directly connects `Ten.nrm` (`q8 (xpart v) - 2 * level v * frame v`) and `WebMotion.M2` (`2 * level v * frame v - q8 (xpart v)`)
to local `Q_web`, proving:
1. Exact `SO^+(1,1)` Lorentz boost transformation `toMinkowski (B_lc eta p) = B_lorentz eta (toMinkowski p)`
   and rapidity group law `B_lc eta1 (B_lc eta2 p) = B_lc (eta1 + eta2) p`.
2. Exact Minkowski invariant and `1+1D` mass-shell `t^2 - x^2 = 2 * l * f` (equivalently `E^2 - p^2 = 2 * E_+ * E_-`)
   and exact `B_lc`-invariance of both `t^2 - x^2` and `Q_web`.
3. Unique degree-1 boost-invariant proper-time clock on `l > 0, f > 0`:
   `tau(l, f) = c * sqrt(l * f)` is boost-invariant and degree-1 homogeneous, and EVERY boost-invariant
   degree-1 homogeneous `tau` on `l > 0, f > 0` satisfies `tau l f = tau 1 1 * sqrt(l * f)`.
4. Exact relativistic velocity addition `tanh (eta1 + eta2)` and time dilation `cosh eta = 1 / sqrt (1 - (tanh eta)^2)`. -/
theorem E10_Web_Boost_Rapidity_ProperTime_And_MassShell :
    (∀ v : Fin 10 → ℤ,
      ((Ten.nrm v : ℤ) : ℝ) =
        Q_web (fun i => (Ten.xpart v i : ℝ)) (Ten.level v : ℝ) (Ten.frame v : ℝ) ∧
      ((WebMotion.M2 v : ℤ) : ℝ) =
        2 * (Ten.level v : ℝ) * (Ten.frame v : ℝ) - q8R (fun i => (Ten.xpart v i : ℝ))) ∧
    (∀ (η : ℝ) (p : ℝ × ℝ), toMinkowski (B_lc η p) = B_lorentz η (toMinkowski p)) ∧
    (∀ (η₁ η₂ : ℝ) (p : ℝ × ℝ), B_lc η₁ (B_lc η₂ p) = B_lc (η₁ + η₂) p ∧ B_lc 0 p = p) ∧
    (∀ (η : ℝ) (x_perp : Fin 8 → ℝ) (l f : ℝ),
      let tx := toMinkowski (l, f)
      let tx' := toMinkowski (B_lc η (l, f))
      tx.1 ^ 2 - tx.2 ^ 2 = 2 * l * f ∧
      tx'.1 ^ 2 - tx'.2 ^ 2 = tx.1 ^ 2 - tx.2 ^ 2 ∧
      Q_web x_perp (B_lc η (l, f)).1 (B_lc η (l, f)).2 = Q_web x_perp l f) ∧
    ((∀ (c η s l f : ℝ), 0 < s → 0 < l → 0 < f →
        c * Real.sqrt ((B_lc η (l, f)).1 * (B_lc η (l, f)).2) = c * Real.sqrt (l * f) ∧
        c * Real.sqrt ((s * l) * (s * f)) = s * (c * Real.sqrt (l * f))) ∧
      (∀ (τ : ℝ → ℝ → ℝ),
        (∀ η l f : ℝ, 0 < l → 0 < f → τ (B_lc η (l, f)).1 (B_lc η (l, f)).2 = τ l f) →
        (∀ s l f : ℝ, 0 < s → 0 < l → 0 < f → τ (s * l) (s * f) = s * τ l f) →
        ∀ l f : ℝ, 0 < l → 0 < f → τ l f = τ 1 1 * Real.sqrt (l * f))) ∧
    (∀ η η₁ η₂ : ℝ,
      (Real.tanh η) ^ 2 < 1 ∧ 1 + Real.tanh η₁ * Real.tanh η₂ ≠ 0 ∧
      Real.tanh (η₁ + η₂) = (Real.tanh η₁ + Real.tanh η₂) / (1 + Real.tanh η₁ * Real.tanh η₂) ∧
      Real.cosh η = 1 / Real.sqrt (1 - (Real.tanh η) ^ 2)) := by
  have hprod_all : ∀ (η l f : ℝ), (B_lc η (l, f)).1 * (B_lc η (l, f)).2 = l * f := by
    intro η l f
    calc Real.exp η * l * (Real.exp (-η) * f)
        = (Real.exp η * Real.exp (-η)) * (l * f) := by ring
      _ = 1 * (l * f) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ = l * f := one_mul _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have hq : ((Ten.q8 (Ten.xpart v) : ℤ) : ℝ) = q8R (fun i => (Ten.xpart v i : ℝ)) := by
      simp only [q8R, Ten.q8, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    refine ⟨?_, ?_⟩
    · rw [Ten.form_eq v]
      simp only [Q_web, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hq]
    · have hM2 : WebMotion.M2 v = 2 * Ten.level v * Ten.frame v - Ten.q8 (Ten.xpart v) := by
        have h := WebMotion.newton_form v; linarith
      rw [hM2]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hq]
  · intro η ⟨l, f⟩
    unfold toMinkowski B_lc B_lorentz
    rw [Real.cosh_eq, Real.sinh_eq]
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    ext <;> dsimp <;> field_simp [hs2] <;> ring
  · intro η₁ η₂ ⟨l, f⟩
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · simp only [B_lc, ← mul_assoc, ← Real.exp_add]
    · simp only [B_lc, ← mul_assoc, ← Real.exp_add, show -η₁ + -η₂ = -(η₁ + η₂) by ring]
    · simp [B_lc, Real.exp_zero]
    · simp [B_lc, Real.exp_zero]
  · intro η x_perp l f
    have hMink : ∀ a b : ℝ, (toMinkowski (a, b)).1 ^ 2 - (toMinkowski (a, b)).2 ^ 2 = 2 * a * b := by
      intro a b
      unfold toMinkowski
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [div_pow, div_pow, ← sub_div, hs2]
      ring
    have hprod := hprod_all η l f
    refine ⟨hMink l f, ?_, ?_⟩
    · rw [hMink, hMink, mul_assoc (2 : ℝ) (B_lc η (l, f)).1 (B_lc η (l, f)).2, hprod]
      ring
    · dsimp only [Q_web]
      rw [mul_assoc (2 : ℝ) (B_lc η (l, f)).1 (B_lc η (l, f)).2, hprod]
      ring
  · refine ⟨?_, ?_⟩
    · intro c η s l f hs hl hf
      refine ⟨by rw [hprod_all η l f], ?_⟩
      have hsf : (s * l) * (s * f) = s ^ 2 * (l * f) := by ring
      rw [hsf, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
      ring
    · intro τ hB hHom l f hl hf
      let s : ℝ := Real.sqrt (l * f)
      have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hl hf)
      have hssq : s ^ 2 = l * f := Real.sq_sqrt (mul_pos hl hf).le
      let η : ℝ := Real.log (l / s)
      have hexp : Real.exp η = l / s := Real.exp_log (div_pos hl hs)
      have hexp_neg : Real.exp (-η) = f / s := by
        rw [Real.exp_neg, hexp, inv_div]
        have hl0 : l ≠ 0 := hl.ne'
        have hs0 : s ≠ 0 := hs.ne'
        field_simp [hl0, hs0]
        linarith
      have h1 : s * (Real.exp η * 1) = l := by rw [mul_one, hexp, mul_div_cancel₀ l hs.ne']
      have h2 : s * (Real.exp (-η) * 1) = f := by rw [mul_one, hexp_neg, mul_div_cancel₀ f hs.ne']
      calc τ l f
          = τ (s * (Real.exp η * 1)) (s * (Real.exp (-η) * 1)) := by rw [h1, h2]
        _ = s * τ (Real.exp η * 1) (Real.exp (-η) * 1) :=
            hHom s _ _ hs (by positivity) (by positivity)
        _ = s * τ (B_lc η (1, 1)).1 (B_lc η (1, 1)).2 := rfl
        _ = s * τ 1 1 := by rw [hB η 1 1 zero_lt_one zero_lt_one]
        _ = τ 1 1 * Real.sqrt (l * f) := by ring
  · intro η η₁ η₂
    have hc : ∀ x : ℝ, 0 < Real.cosh x := Real.cosh_pos
    have h1mt : ∀ x : ℝ, 1 - (Real.tanh x) ^ 2 = 1 / Real.cosh x ^ 2 := by
      intro x
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      have hne : Real.cosh x ≠ 0 := (hc x).ne'
      field_simp [hne]
      exact Real.cosh_sq_sub_sinh_sq x
    have hlt1 : (Real.tanh η) ^ 2 < 1 := by
      have hpos : 0 < 1 - (Real.tanh η) ^ 2 := by
        rw [h1mt]; exact one_div_pos.mpr (sq_pos_of_pos (hc η))
      linarith
    have hden_pos : 0 < 1 + Real.tanh η₁ * Real.tanh η₂ := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
      have hc1 : Real.cosh η₁ ≠ 0 := (hc η₁).ne'
      have hc2 : Real.cosh η₂ ≠ 0 := (hc η₂).ne'
      have hnum : Real.cosh η₁ * Real.cosh η₂ + Real.sinh η₁ * Real.sinh η₂ = Real.cosh (η₁ + η₂) :=
        (Real.cosh_add η₁ η₂).symm
      calc 1 + (Real.sinh η₁ / Real.cosh η₁) * (Real.sinh η₂ / Real.cosh η₂)
          = Real.cosh (η₁ + η₂) / (Real.cosh η₁ * Real.cosh η₂) := by
            rw [← hnum]; field_simp [hc1, hc2]
        _ > 0 := div_pos (hc (η₁ + η₂)) (mul_pos (hc η₁) (hc η₂))
    refine ⟨hlt1, hden_pos.ne', ?_, ?_⟩
    · rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        Real.sinh_add, Real.cosh_add]
      field_simp [(hc η₁).ne', (hc η₂).ne']
    · rw [h1mt, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (hc η).le, one_div_one_div]

/-! ## §4 `32D -> 8D` `DwellFlip` Unitarity, Dirac/Klein-Gordon Dispersion & Conjugation (`CRY-064`, `CRY-088`, `CRY-089`, `CRY-150`) -/

private def Z32_sp : SP32 :=
  ⟨id, fun a => if a.val % 2 = 0 then 1 else -1⟩

private lemma spToMat32_Z32 : spToMat32 Z32_sp = Spinor32AndEuler.Z32 :=
  mat_eq_of_bool (by decide +kernel)

def word32_C (w : List (Fin 10)) : Matrix (Fin 32) (Fin 32) ℂ :=
  (w.foldl (fun acc k => acc * Spinor32AndEuler.T32 k) 1).map (Int.cast : ℤ → ℂ)

def Z32_C : Matrix (Fin 32) (Fin 32) ℂ :=
  Spinor32AndEuler.Z32.map (Int.cast : ℤ → ℂ)

private def V8_32_reZ : Matrix (Fin 32) (Fin 8) ℤ :=
  Matrix.of fun r c =>
    let b4 := (r.val >>> 4) &&& 1
    let b3 := (r.val >>> 3) &&& 1
    let b2 := (r.val >>> 2) &&& 1
    let b1 := (r.val >>> 1) &&& 1
    let b0 := r.val &&& 1
    let c2 := (c.val >>> 2) &&& 1
    let c1 := (c.val >>> 1) &&& 1
    let c0 := c.val &&& 1
    if b4 = c2 ∧ b1 = c1 ∧ b0 = c0 then
      let q := 2 * b3 + b2
      if c1 = 0 then (if q = 0 ∨ q = 3 then 1 else 0)
      else (if q = 0 then 1 else if q = 3 then -1 else 0)
    else 0

private def V8_32_imZ : Matrix (Fin 32) (Fin 8) ℤ :=
  Matrix.of fun r c =>
    let b4 := (r.val >>> 4) &&& 1
    let b3 := (r.val >>> 3) &&& 1
    let b2 := (r.val >>> 2) &&& 1
    let b1 := (r.val >>> 1) &&& 1
    let b0 := r.val &&& 1
    let c2 := (c.val >>> 2) &&& 1
    let c1 := (c.val >>> 1) &&& 1
    let c0 := c.val &&& 1
    if b4 = c2 ∧ b1 = c1 ∧ b0 = c0 then
      let q := 2 * b3 + b2
      if c1 = 0 then (if q = 1 then -1 else if q = 2 then 1 else 0)
      else (if q = 1 ∨ q = 2 then 1 else 0)
    else 0

noncomputable def V8_32 : Matrix (Fin 32) (Fin 8) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • giC V8_32_reZ V8_32_imZ

private def proj32_reZ (sp : SP32) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => ∑ r : Fin 32, sp.sgn r * (V8_32_reZ r i * V8_32_reZ (sp.perm r) j + V8_32_imZ r i * V8_32_imZ (sp.perm r) j)

private def proj32_imZ (sp : SP32) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => ∑ r : Fin 32, sp.sgn r * (V8_32_reZ r i * V8_32_imZ (sp.perm r) j - V8_32_imZ r i * V8_32_reZ (sp.perm r) j)

private lemma V8_32_proj_eq (sp : SP32) :
    V8_32ᴴ * (spToMat32 sp).map (Int.cast : ℤ → ℂ) * V8_32 =
      (1 / 4 : ℂ) • giC (proj32_reZ sp) (proj32_imZ sp) := by
  have hs : (star ((1 / 2 : ℝ) : ℂ)) * ((1 / 2 : ℝ) : ℂ) = (1 / 4 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]; norm_num
  have hmid : (spToMat32 sp).map (Int.cast : ℤ → ℂ) * giC V8_32_reZ V8_32_imZ =
      Matrix.of fun r j => (sp.sgn r : ℂ) * (giC V8_32_reZ V8_32_imZ (sp.perm r) j) := by
    ext r j
    rw [Matrix.mul_apply, Finset.sum_eq_single (sp.perm r)]
    · simp [spToMat32]
    · intro c _ hc; simp [spToMat32, hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [V8_32, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, mul_comm ((1 / 2 : ℝ) : ℂ), hs, Matrix.mul_assoc, hmid, giC_dag]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, giC, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.transpose_apply, Matrix.neg_apply, smul_eq_mul,
    proj32_reZ, proj32_imZ, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_sub,
    Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simpa [Int.cast_neg] using complex_re_im_conj_mul
    (V8_32_reZ r i) (V8_32_imZ r i) (V8_32_reZ (sp.perm r) j) (V8_32_imZ (sp.perm r) j) (sp.sgn r)

private def e8b : (Fin 2 × Fin 2 × Fin 2) ≃ Fin 8 where
  toFun x := ⟨4 * x.1.val + 2 * x.2.1.val + x.2.2.val, by omega⟩
  invFun i := (⟨i.val / 4, by omega⟩, (⟨(i.val / 2) % 2, by omega⟩, ⟨i.val % 2, by omega⟩))
  left_inv x := Prod.ext (Fin.ext (by dsimp; omega))
    (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  right_inv i := Fin.ext (by dsimp; omega)

private def kron3to8 (A B C : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.reindex e8b e8b (A ⊗ₖ (B ⊗ₖ C))

def G0_8d : Matrix (Fin 8) (Fin 8) ℂ := giC 0 (kron3to8 matSXZ (-matJ2Z) matI2Z)
def M_8d  : Matrix (Fin 8) (Fin 8) ℂ := giC 0 (kron3to8 matSZZ (-matJ2Z) matSZZ)
def Gs_8d : Matrix (Fin 8) (Fin 8) ℂ := giC (kron3to8 matI2Z matSZZ matJ2Z) 0
def Gm_8d : Matrix (Fin 8) (Fin 8) ℂ := giC (kron3to8 matI2Z matI2Z matJ2Z) 0
def P_8d  : Matrix (Fin 8) (Fin 8) ℂ := giC (kron3to8 matI2Z matI2Z matSZZ) 0

def E1_8d : Matrix (Fin 8) (Fin 8) ℂ := P_8d * M_8d
def E2_8d : Matrix (Fin 8) (Fin 8) ℂ := Gs_8d * P_8d * M_8d
def E3_8d : Matrix (Fin 8) (Fin 8) ℂ := P_8d * G0_8d
def E4_8d : Matrix (Fin 8) (Fin 8) ℂ := Gm_8d * P_8d * G0_8d

def C8_u : Matrix (Fin 8) (Fin 8) ℂ := giC (kron3to8 matI2Z matSZZ matI2Z) 0
def C8_a : Matrix (Fin 8) (Fin 8) ℂ := giC (kron3to8 matSZZ matI2Z matI2Z) 0

noncomputable def Sx_8d (k : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  (Real.cos k : ℂ) • 1 - (Complex.I * (Real.sin k : ℂ)) • G0_8d

noncomputable def Fm_8d (μ : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  (Real.cos (μ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (μ / 2) : ℂ)) • M_8d

noncomputable def Ds_8d (θs : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  (Real.cos θs : ℂ) • 1 + (Real.sin θs : ℂ) • Gs_8d

noncomputable def Dm_8d (θm : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  (Real.cos θm : ℂ) • 1 + (Real.sin θm : ℂ) • Gm_8d

noncomputable def W_8d (k μ θs θm : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  P_8d * Dm_8d θm * Fm_8d μ * Ds_8d θs * Sx_8d k * Fm_8d μ

noncomputable def Hsin_8d (k μ θs θm : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  (1 / (2 * Complex.I)) • (W_8d k μ θs θm - (W_8d k μ θs θm)ᴴ)

private lemma star_conjTranspose_mulVec_dot_8 (A : Matrix (Fin 8) (Fin 8) ℂ) (φ w : Fin 8 → ℂ) :
    star φ ⬝ᵥ (A *ᵥ w) = star (Aᴴ *ᵥ φ) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma matConj_map_add {m n : Type*} (A B : Matrix m n ℂ) :
    (A + B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) := by
  ext i j; simp

private lemma matConj_map_sub {m n : Type*} (A B : Matrix m n ℂ) :
    (A - B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) - B.map (starRingEnd ℂ) := by
  ext i j; simp

private lemma matConj_map_mul {l m n : Type*} [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma matConj_map_one {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℂ).map (starRingEnd ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

private lemma matConj_map_smul {m n : Type*} (c : ℂ) (A : Matrix m n ℂ) :
    (c • A).map (starRingEnd ℂ) = starRingEnd ℂ c • A.map (starRingEnd ℂ) := by
  ext i j; simp

private lemma dwell8d_proj_laws :
    V8_32ᴴ * V8_32 = 1 ∧
    V8_32ᴴ * word32_C [0,3,4,5] * V8_32 = G0_8d ∧
    V8_32ᴴ * word32_C [0,1,1,4,6,8] * V8_32 = M_8d ∧
    V8_32ᴴ * word32_C [0,0,0,3,9] * V8_32 = Gs_8d ∧
    V8_32ᴴ * word32_C [9] * V8_32 = Gm_8d ∧
    V8_32ᴴ * Z32_C * V8_32 = P_8d := by
  have hV_id : V8_32ᴴ * V8_32 = 1 := by
    have h := V8_32_proj_eq spId32
    rw [spToMat32_id, intCast_matrix_one_gen, Matrix.mul_one] at h
    rw [h, (mat_eq_of_bool (by decide +kernel) : proj32_reZ spId32 = (4 : ℤ) • 1),
      (mat_eq_of_bool (by decide +kernel) : proj32_imZ spId32 = 0),
      show (0 : Matrix (Fin 8) (Fin 8) ℤ) = (4 : ℤ) • 0 from (smul_zero 4).symm,
      ← giC_smul_int 4, smul_smul, show (1 / 4 : ℂ) * ((4 : ℤ) : ℂ) = 1 by norm_num, one_smul, giC_one]
  have hstep : ∀ (w : List (Fin 10)) (Ar Ai : Matrix (Fin 8) (Fin 8) ℤ),
      proj32_reZ (word32_sp w) = (4 : ℤ) • Ar →
      proj32_imZ (word32_sp w) = (4 : ℤ) • Ai →
      V8_32ᴴ * word32_C w * V8_32 = giC Ar Ai := by
    intro w Ar Ai hr hi
    unfold word32_C
    rw [← word32_sp_eq w, V8_32_proj_eq (word32_sp w), hr, hi, ← giC_smul_int 4, smul_smul,
      show (1 / 4 : ℂ) * ((4 : ℤ) : ℂ) = 1 by norm_num, one_smul]
  refine ⟨hV_id,
    hstep [0,3,4,5] 0 (kron3to8 matSXZ (-matJ2Z) matI2Z)
      (mat_eq_of_bool (by decide +kernel)) (mat_eq_of_bool (by decide +kernel)),
    hstep [0,1,1,4,6,8] 0 (kron3to8 matSZZ (-matJ2Z) matSZZ)
      (mat_eq_of_bool (by decide +kernel)) (mat_eq_of_bool (by decide +kernel)),
    hstep [0,0,0,3,9] (kron3to8 matI2Z matSZZ matJ2Z) 0
      (mat_eq_of_bool (by decide +kernel)) (mat_eq_of_bool (by decide +kernel)),
    hstep [9] (kron3to8 matI2Z matI2Z matJ2Z) 0
      (mat_eq_of_bool (by decide +kernel)) (mat_eq_of_bool (by decide +kernel)),
    ?_⟩
  unfold Z32_C P_8d
  rw [← spToMat32_Z32, V8_32_proj_eq Z32_sp,
    (mat_eq_of_bool (by decide +kernel) : proj32_reZ Z32_sp = (4 : ℤ) • kron3to8 matI2Z matI2Z matSZZ),
    (mat_eq_of_bool (by decide +kernel) : proj32_imZ Z32_sp = 0),
    show (0 : Matrix (Fin 8) (Fin 8) ℤ) = (4 : ℤ) • 0 from (smul_zero 4).symm,
    ← giC_smul_int 4, smul_smul, show (1 / 4 : ℂ) * ((4 : ℤ) : ℂ) = 1 by norm_num, one_smul, smul_zero]

private lemma dwell8d_cl4_and_conj_laws :
    (E1_8d * E1_8d = 1 ∧ E2_8d * E2_8d = 1 ∧ E3_8d * E3_8d = 1 ∧ E4_8d * E4_8d = 1) ∧
    (E1_8d * E2_8d + E2_8d * E1_8d = 0 ∧ E1_8d * E3_8d + E3_8d * E1_8d = 0 ∧
      E1_8d * E4_8d + E4_8d * E1_8d = 0 ∧ E2_8d * E3_8d + E3_8d * E2_8d = 0 ∧
      E2_8d * E4_8d + E4_8d * E2_8d = 0 ∧ E3_8d * E4_8d + E4_8d * E3_8d = 0) ∧
    (C8_uᴴ = C8_u ∧ C8_u * C8_u = 1 ∧ C8_a * C8_a = 1) ∧
    (C8_u * E1_8d * C8_u = -E1_8d ∧ C8_u * E2_8d * C8_u = -E2_8d ∧
      C8_u * E3_8d * C8_u = -E3_8d ∧ C8_u * E4_8d * C8_u = -E4_8d) ∧
    (C8_a * G0_8d.map (starRingEnd ℂ) * C8_a = G0_8d ∧
      C8_a * M_8d.map (starRingEnd ℂ) * C8_a = -M_8d ∧
      C8_a * Gs_8d.map (starRingEnd ℂ) * C8_a = Gs_8d ∧
      C8_a * Gm_8d.map (starRingEnd ℂ) * C8_a = Gm_8d ∧
      C8_a * P_8d.map (starRingEnd ℂ) * C8_a = P_8d) := by
  have hE1_gi : E1_8d = giC 0 (kron3to8 matSZZ (-matJ2Z) matI2Z) := by
    unfold E1_8d P_8d M_8d; rw [giC_mul]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hE2_gi : E2_8d = giC 0 (kron3to8 matSZZ matSXZ matJ2Z) := by
    rw [show E2_8d = Gs_8d * E1_8d from by unfold E2_8d E1_8d; rw [Matrix.mul_assoc], hE1_gi]
    unfold Gs_8d; rw [giC_mul]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hE3_gi : E3_8d = giC 0 (kron3to8 matSXZ (-matJ2Z) matSZZ) := by
    unfold E3_8d P_8d G0_8d; rw [giC_mul]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hE4_gi : E4_8d = giC 0 (kron3to8 matSXZ (-matJ2Z) matSXZ) := by
    rw [show E4_8d = Gm_8d * E3_8d from by unfold E4_8d E3_8d; rw [Matrix.mul_assoc], hE3_gi]
    unfold Gm_8d; rw [giC_mul]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hEsq : E1_8d * E1_8d = 1 ∧ E2_8d * E2_8d = 1 ∧ E3_8d * E3_8d = 1 ∧ E4_8d * E4_8d = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [hE1_gi, hE2_gi, hE3_gi, hE4_gi, giC_mul, ← giC_one]
      congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hEac : E1_8d * E2_8d + E2_8d * E1_8d = 0 ∧ E1_8d * E3_8d + E3_8d * E1_8d = 0 ∧
      E1_8d * E4_8d + E4_8d * E1_8d = 0 ∧ E2_8d * E3_8d + E3_8d * E2_8d = 0 ∧
      E2_8d * E4_8d + E4_8d * E2_8d = 0 ∧ E3_8d * E4_8d + E4_8d * E3_8d = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [hE1_gi, hE2_gi, hE3_gi, hE4_gi, giC_mul, giC_add, ← giC_zero]
      congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hCu_dag : C8_uᴴ = C8_u := by
    unfold C8_u; rw [giC_dag]; congr 1; exact mat_eq_of_bool (by decide +kernel)
  have hCu_2 : C8_u * C8_u = 1 := by
    unfold C8_u; rw [giC_mul, ← giC_one]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hCa_2 : C8_a * C8_a = 1 := by
    unfold C8_a; rw [giC_mul, ← giC_one]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hCu_E : C8_u * E1_8d * C8_u = -E1_8d ∧ C8_u * E2_8d * C8_u = -E2_8d ∧
      C8_u * E3_8d * C8_u = -E3_8d ∧ C8_u * E4_8d * C8_u = -E4_8d := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [C8_u, hE1_gi, hE2_gi, hE3_gi, hE4_gi, giC_mul, giC_neg]
      congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hCa_ops : C8_a * G0_8d.map (starRingEnd ℂ) * C8_a = G0_8d ∧
      C8_a * M_8d.map (starRingEnd ℂ) * C8_a = -M_8d ∧
      C8_a * Gs_8d.map (starRingEnd ℂ) * C8_a = Gs_8d ∧
      C8_a * Gm_8d.map (starRingEnd ℂ) * C8_a = Gm_8d ∧
      C8_a * P_8d.map (starRingEnd ℂ) * C8_a = P_8d := by
    have hconj_gi : ∀ (Ar Ai : Matrix (Fin 8) (Fin 8) ℤ),
        (giC Ar Ai).map (starRingEnd ℂ) = giC Ar (-Ai) := by
      intro Ar Ai
      ext i j; simp [giC, Complex.conj_I]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [C8_a, G0_8d, M_8d, Gs_8d, Gm_8d, P_8d, hconj_gi, giC_mul, giC_neg]
      congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  exact ⟨hEsq, hEac, ⟨hCu_dag, hCu_2, hCa_2⟩, hCu_E, hCa_ops⟩

private def mulSP_V_re (sp : SP32) : Matrix (Fin 32) (Fin 8) ℤ :=
  Matrix.of fun r j => sp.sgn r * V8_32_reZ (sp.perm r) j

private def mulSP_V_im (sp : SP32) : Matrix (Fin 32) (Fin 8) ℤ :=
  Matrix.of fun r j => sp.sgn r * V8_32_imZ (sp.perm r) j

private lemma spToMat32_mul_V8_32 (sp : SP32) :
    (spToMat32 sp).map (Int.cast : ℤ → ℂ) * V8_32 =
      ((1 / 2 : ℝ) : ℂ) • giC (mulSP_V_re sp) (mulSP_V_im sp) := by
  rw [V8_32, Matrix.mul_smul]
  congr 1
  ext r j
  rw [Matrix.mul_apply, Finset.sum_eq_single (sp.perm r)]
  · simp [spToMat32, giC, mulSP_V_re, mulSP_V_im]; ring
  · intro c _ hc; simp [spToMat32, hc]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma spToMat32_symm_of (sp : SP32) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hperm : ∀ r : Fin 32, sp.perm (sp.perm r) = r ∧ sp.sgn (sp.perm r) = ε * sp.sgn r) :
    ((spToMat32 sp).map (Int.cast : ℤ → ℂ))ᴴ = (ε : ℂ) • (spToMat32 sp).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def, map_intCast, spToMat32, Matrix.of_apply]
  by_cases h : i = sp.perm j
  · subst h
    obtain ⟨hp, hs⟩ := hperm j
    simp only [hp, ↓reduceIte, hs, Int.cast_mul]
    rcases hε with rfl | rfl <;> norm_num
  · have h2 : j ≠ sp.perm i := fun hji => h (by rw [hji, (hperm i).1])
    simp [h, h2]

private lemma inv_subspace_comm (sp : SP32) (Ar Ai : Matrix (Fin 8) (Fin 8) ℤ) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1)
    (hre : mulSP_V_re sp = V8_32_reZ * Ar - V8_32_imZ * Ai)
    (him : mulSP_V_im sp = V8_32_reZ * Ai + V8_32_imZ * Ar)
    (hperm : ∀ r : Fin 32, sp.perm (sp.perm r) = r ∧ sp.sgn (sp.perm r) = ε * sp.sgn r)
    (hAdag : (giC Ar Ai)ᴴ = (ε : ℂ) • giC Ar Ai) :
    let W := (spToMat32 sp).map (Int.cast : ℤ → ℂ)
    let P := V8_32 * V8_32ᴴ
    W * V8_32 = V8_32 * giC Ar Ai ∧ W * P = P * W := by
  intro W P
  have hWV : W * V8_32 = V8_32 * giC Ar Ai := by
    change (spToMat32 sp).map (Int.cast : ℤ → ℂ) * V8_32 = V8_32 * giC Ar Ai
    rw [spToMat32_mul_V8_32 sp, V8_32, Matrix.smul_mul, giC_mul, hre, him]
  have hWdag : Wᴴ = (ε : ℂ) • W := spToMat32_symm_of sp ε hε hperm
  have hVW : V8_32ᴴ * W = giC Ar Ai * V8_32ᴴ := by
    have hεsq : (ε : ℂ) * (ε : ℂ) = 1 := by rcases hε with rfl | rfl <;> norm_num
    have h1 := congrArg Matrix.conjTranspose hWV
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hWdag, hAdag,
      Matrix.mul_smul, Matrix.smul_mul] at h1
    have h2 := congrArg (fun M => (ε : ℂ) • M) h1
    simp only [smul_smul, hεsq, one_smul] at h2
    exact h2
  refine ⟨hWV, ?_⟩
  change W * (V8_32 * V8_32ᴴ) = (V8_32 * V8_32ᴴ) * W
  calc W * (V8_32 * V8_32ᴴ) = (W * V8_32) * V8_32ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = (V8_32 * giC Ar Ai) * V8_32ᴴ := by rw [hWV]
    _ = V8_32 * (giC Ar Ai * V8_32ᴴ) := Matrix.mul_assoc _ _ _
    _ = V8_32 * (V8_32ᴴ * W) := by rw [hVW]
    _ = (V8_32 * V8_32ᴴ) * W := (Matrix.mul_assoc _ _ _).symm

private lemma dwell8d_inv_subspace_laws :
    let P := V8_32 * V8_32ᴴ
    word32_C [0,3,4,5] * P = P * word32_C [0,3,4,5] ∧
    word32_C [0,1,1,4,6,8] * P = P * word32_C [0,1,1,4,6,8] ∧
    word32_C [0,0,0,3,9] * P = P * word32_C [0,0,0,3,9] ∧
    word32_C [9] * P = P * word32_C [9] ∧
    Z32_C * P = P * Z32_C := by
  intro P
  have h1 := (inv_subspace_comm (word32_sp [0,3,4,5]) 0 (kron3to8 matSXZ (-matJ2Z) matI2Z) 1 (Or.inl rfl)
    (mat_eq_of_bool (by decide +kernel)) (mat_eq_of_bool (by decide +kernel)) (by decide +kernel)
    (by rw [giC_dag, Int.cast_one, one_smul]; congr 1; exact mat_eq_of_bool (by decide +kernel))).2
  have h2 := (inv_subspace_comm (word32_sp [0,1,1,4,6,8]) 0 (kron3to8 matSZZ (-matJ2Z) matSZZ) 1 (Or.inl rfl)
    (mat_eq_of_bool (by decide +kernel)) (mat_eq_of_bool (by decide +kernel)) (by decide +kernel)
    (by rw [giC_dag, Int.cast_one, one_smul]; congr 1; exact mat_eq_of_bool (by decide +kernel))).2
  have h3 := (inv_subspace_comm (word32_sp [0,0,0,3,9]) (kron3to8 matI2Z matSZZ matJ2Z) 0 (-1) (Or.inr rfl)
    (mat_eq_of_bool (by decide +kernel)) (mat_eq_of_bool (by decide +kernel)) (by decide +kernel)
    (by rw [giC_dag, Int.cast_neg, Int.cast_one, neg_one_smul, giC_neg]; congr 1; exact mat_eq_of_bool (by decide +kernel))).2
  have h4 := (inv_subspace_comm (word32_sp [9]) (kron3to8 matI2Z matI2Z matJ2Z) 0 (-1) (Or.inr rfl)
    (mat_eq_of_bool (by decide +kernel)) (mat_eq_of_bool (by decide +kernel)) (by decide +kernel)
    (by rw [giC_dag, Int.cast_neg, Int.cast_one, neg_one_smul, giC_neg]; congr 1; exact mat_eq_of_bool (by decide +kernel))).2
  have h5 := (inv_subspace_comm Z32_sp (kron3to8 matI2Z matI2Z matSZZ) 0 1 (Or.inl rfl)
    (mat_eq_of_bool (by decide +kernel)) (mat_eq_of_bool (by decide +kernel)) (by decide +kernel)
    (by rw [giC_dag, Int.cast_one, one_smul]; congr 1; exact mat_eq_of_bool (by decide +kernel))).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [word32_C, ← word32_sp_eq [0,3,4,5]] using h1
  · simpa only [word32_C, ← word32_sp_eq [0,1,1,4,6,8]] using h2
  · simpa only [word32_C, ← word32_sp_eq [0,0,0,3,9]] using h3
  · simpa only [word32_C, ← word32_sp_eq [9]] using h4
  · simpa only [Z32_C, ← spToMat32_Z32] using h5

/-- **Headline Theorem 4 (`DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation`, Hostile Read AU, `CRY-064`, `CRY-088`, `CRY-089`, `CRY-150`, `shape, not a result`):**
Directly projects the `32D` `E_{10}` `Spinor32AndEuler.T32` words onto the exact `8D` Clifford walk
`W_8d k mu th_s th_m` via isometric `V8_32` (certifying `[W_32, V8_32 * V8_32^H] = 0` for all `5` operators,
so `V8_32` is an exact `8D` invariant subspace of `C^{32}`), proving:
1. Exact unitarity `Wᴴ W = 1 = W Wᴴ` and exact norm conservation (`CRY-064`).
2. Exact `Cl_4` anticommutation of `E1_8d..E4_8d` and 4-term lattice Dirac / Klein-Gordon dispersion
   `H_sin^2 = ((cos th_s sin k)^2 + (cos th_m cos k sin mu)^2) I_8` (`CRY-088`, `CRY-089`), plus rest-frame `k = 0` dispersion `(cos th_m sin mu)^2 I_8`.
3. Both unitary `C8_u` (`H ↦ -H`, pairing every `+E` eigenstate with an exact `-E` eigenstate) and antiunitary `C8_a` (`W(-k)* ↦ W(k)`) conjugations (`CRY-150`). -/
theorem DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation :
    ((V8_32ᴴ * V8_32 = 1 ∧
      V8_32ᴴ * word32_C [0,3,4,5] * V8_32 = G0_8d ∧
      V8_32ᴴ * word32_C [0,1,1,4,6,8] * V8_32 = M_8d ∧
      V8_32ᴴ * word32_C [0,0,0,3,9] * V8_32 = Gs_8d ∧
      V8_32ᴴ * word32_C [9] * V8_32 = Gm_8d ∧
      V8_32ᴴ * Z32_C * V8_32 = P_8d) ∧
      (let P := V8_32 * V8_32ᴴ
       word32_C [0,3,4,5] * P = P * word32_C [0,3,4,5] ∧
       word32_C [0,1,1,4,6,8] * P = P * word32_C [0,1,1,4,6,8] ∧
       word32_C [0,0,0,3,9] * P = P * word32_C [0,0,0,3,9] ∧
       word32_C [9] * P = P * word32_C [9] ∧
       Z32_C * P = P * Z32_C) ∧
      ((E1_8d * E1_8d = 1 ∧ E2_8d * E2_8d = 1 ∧ E3_8d * E3_8d = 1 ∧ E4_8d * E4_8d = 1) ∧
       (E1_8d * E2_8d + E2_8d * E1_8d = 0 ∧ E1_8d * E3_8d + E3_8d * E1_8d = 0 ∧
        E1_8d * E4_8d + E4_8d * E1_8d = 0 ∧ E2_8d * E3_8d + E3_8d * E2_8d = 0 ∧
        E2_8d * E4_8d + E4_8d * E2_8d = 0 ∧ E3_8d * E4_8d + E4_8d * E3_8d = 0))) ∧
    (∀ k μ θs θm : ℝ,
      let W := W_8d k μ θs θm
      let H := Hsin_8d k μ θs θm
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ v : Fin 8 → ℂ, ∑ i : Fin 8, ‖(W *ᵥ v) i‖ ^ 2 = ∑ i : Fin 8, ‖v i‖ ^ 2) ∧
      H ^ 2 = (((Real.cos θs * Real.sin k) ^ 2 + (Real.cos θm * Real.cos k * Real.sin μ) ^ 2 : ℝ) : ℂ) • 1 ∧
      (Hsin_8d 0 μ θs θm) ^ 2 = (((Real.cos θm * Real.sin μ) ^ 2 : ℝ) : ℂ) • 1 ∧
      C8_uᴴ = C8_u ∧ C8_u ^ 2 = 1 ∧ C8_u * H * C8_u = -H ∧ C8_u * (H ^ 2) * C8_u = H ^ 2 ∧
      (∀ (E : ℝ) (v : Fin 8 → ℂ), H *ᵥ v = (E : ℂ) • v → H *ᵥ (C8_u *ᵥ v) = ((-E : ℝ) : ℂ) • (C8_u *ᵥ v)) ∧
      (C8_a ^ 2 = 1 ∧ C8_a * (W_8d (-k) μ θs θm).map (starRingEnd ℂ) * C8_a = W_8d k μ θs θm)) := by
  have hProj := dwell8d_proj_laws
  obtain ⟨hEsq, hEac, ⟨hCu_dag, hCu_2, hCa_2⟩, hCu_E, hCa_ops⟩ := dwell8d_cl4_and_conj_laws
  have hG0_h : G0_8dᴴ = G0_8d := by unfold G0_8d; rw [giC_dag]; congr 1; exact mat_eq_of_bool (by decide +kernel)
  have hM_h  : M_8dᴴ = M_8d   := by unfold M_8d; rw [giC_dag]; congr 1; exact mat_eq_of_bool (by decide +kernel)
  have hP_h  : P_8dᴴ = P_8d   := by unfold P_8d; rw [giC_dag]; congr 1; exact mat_eq_of_bool (by decide +kernel)
  have hGs_h : Gs_8dᴴ = -Gs_8d := by unfold Gs_8d; rw [giC_dag, giC_neg]; congr 1; exact mat_eq_of_bool (by decide +kernel)
  have hGm_h : Gm_8dᴴ = -Gm_8d := by unfold Gm_8d; rw [giC_dag, giC_neg]; congr 1; exact mat_eq_of_bool (by decide +kernel)
  have hG0_2 : G0_8d * G0_8d = 1 := by unfold G0_8d; rw [giC_mul, ← giC_one]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hM_2  : M_8d * M_8d = 1   := by unfold M_8d; rw [giC_mul, ← giC_one]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hP_2  : P_8d * P_8d = 1   := by unfold P_8d; rw [giC_mul, ← giC_one]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hGs_2 : Gs_8d * Gs_8d = -1 := by unfold Gs_8d; rw [giC_mul, ← giC_one, giC_neg]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hGm_2 : Gm_8d * Gm_8d = -1 := by unfold Gm_8d; rw [giC_mul, ← giC_one, giC_neg]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hMG0 : M_8d * G0_8d = -(G0_8d * M_8d) := by
    unfold M_8d G0_8d; rw [giC_mul, giC_mul, giC_neg]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hGsM : Gs_8d * M_8d = M_8d * Gs_8d := by
    unfold Gs_8d M_8d; rw [giC_mul, giC_mul]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hGmM : Gm_8d * M_8d = -(M_8d * Gm_8d) := by
    unfold Gm_8d M_8d; rw [giC_mul, giC_mul, giC_neg]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hGsG0 : Gs_8d * G0_8d = -(G0_8d * Gs_8d) := by
    unfold Gs_8d G0_8d; rw [giC_mul, giC_mul, giC_neg]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hGmG0 : Gm_8d * G0_8d = G0_8d * Gm_8d := by
    unfold Gm_8d G0_8d; rw [giC_mul, giC_mul]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hPGs : P_8d * Gs_8d = -(Gs_8d * P_8d) := by
    unfold P_8d Gs_8d; rw [giC_mul, giC_mul, giC_neg]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hPGm : P_8d * Gm_8d = -(Gm_8d * P_8d) := by
    unfold P_8d Gm_8d; rw [giC_mul, giC_mul, giC_neg]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hPM : P_8d * M_8d = M_8d * P_8d := by
    unfold P_8d M_8d; rw [giC_mul, giC_mul]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hPG0 : P_8d * G0_8d = G0_8d * P_8d := by
    unfold P_8d G0_8d; rw [giC_mul, giC_mul]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hGsGm : Gs_8d * Gm_8d = Gm_8d * Gs_8d := by
    unfold Gs_8d Gm_8d; rw [giC_mul, giC_mul]; congr 1 <;> exact mat_eq_of_bool (by decide +kernel)
  have hAll : ∀ k μ θs θm : ℝ,
      (W_8d k μ θs θm)ᴴ * W_8d k μ θs θm = 1 ∧ W_8d k μ θs θm * (W_8d k μ θs θm)ᴴ = 1 ∧
      Hsin_8d k μ θs θm =
        (-(Real.cos θm * Real.cos θs * Real.cos k * Real.sin μ) : ℂ) • E1_8d +
        (Real.cos θm * Real.sin θs * Real.cos k * Real.sin μ : ℂ) • E2_8d +
        (-(Real.cos θm * Real.cos θs * Real.sin k) : ℂ) • E3_8d +
        (Real.sin θm * Real.cos θs * Real.sin k : ℂ) • E4_8d ∧
      Hsin_8d k μ θs θm ^ 2 =
        (((Real.cos θs * Real.sin k) ^ 2 + (Real.cos θm * Real.cos k * Real.sin μ) ^ 2 : ℝ) : ℂ) • 1 ∧
      C8_a * (W_8d (-k) μ θs θm).map (starRingEnd ℂ) * C8_a = W_8d k μ θs θm := by
    intro k μ θs θm
    have hSx_u : (Sx_8d k)ᴴ * Sx_8d k = 1 ∧ Sx_8d k * (Sx_8d k)ᴴ = 1 := by
      have hdag : (Sx_8d k)ᴴ = (Real.cos k : ℂ) • 1 + (Complex.I * (Real.sin k : ℂ)) • G0_8d := by
        simp only [Sx_8d, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          hG0_h, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul, sub_neg_eq_add]
      have hcs : ((Real.cos k : ℂ) * (Real.cos k : ℂ) + (Real.sin k : ℂ) * (Real.sin k : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
          Real.cos_sq_add_sin_sq]; norm_num
      rw [hdag, Sx_8d]
      exact unitary_cos_sin_herm G0_8d hG0_2 (Real.cos k) (Real.sin k) hcs
    have hFm_u : (Fm_8d μ)ᴴ * Fm_8d μ = 1 ∧ Fm_8d μ * (Fm_8d μ)ᴴ = 1 := by
      have hdag : (Fm_8d μ)ᴴ = (Real.cos (μ / 2) : ℂ) • 1 + (Complex.I * (Real.sin (μ / 2) : ℂ)) • M_8d := by
        simp only [Fm_8d, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          hM_h, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul, sub_neg_eq_add]
      have hcs : ((Real.cos (μ / 2) : ℂ) * (Real.cos (μ / 2) : ℂ) +
          (Real.sin (μ / 2) : ℂ) * (Real.sin (μ / 2) : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
          Real.cos_sq_add_sin_sq]; norm_num
      rw [hdag, Fm_8d]
      exact unitary_cos_sin_herm M_8d hM_2 (Real.cos (μ / 2)) (Real.sin (μ / 2)) hcs
    have hDs_u : (Ds_8d θs)ᴴ * Ds_8d θs = 1 ∧ Ds_8d θs * (Ds_8d θs)ᴴ = 1 := by
      have hdag : (Ds_8d θs)ᴴ = (Real.cos θs : ℂ) • 1 - (Real.sin θs : ℂ) • Gs_8d := by
        simp only [Ds_8d, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          hGs_h, Complex.star_def, Complex.conj_ofReal, smul_neg, sub_eq_add_neg]
      have hcs : ((Real.cos θs : ℂ) * (Real.cos θs : ℂ) + (Real.sin θs : ℂ) * (Real.sin θs : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
          Real.cos_sq_add_sin_sq]; norm_num
      rw [hdag, Ds_8d]
      exact unitary_cos_sin_skew Gs_8d hGs_2 (Real.cos θs) (Real.sin θs) hcs
    have hDm_u : (Dm_8d θm)ᴴ * Dm_8d θm = 1 ∧ Dm_8d θm * (Dm_8d θm)ᴴ = 1 := by
      have hdag : (Dm_8d θm)ᴴ = (Real.cos θm : ℂ) • 1 - (Real.sin θm : ℂ) • Gm_8d := by
        simp only [Dm_8d, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          hGm_h, Complex.star_def, Complex.conj_ofReal, smul_neg, sub_eq_add_neg]
      have hcs : ((Real.cos θm : ℂ) * (Real.cos θm : ℂ) + (Real.sin θm : ℂ) * (Real.sin θm : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
          Real.cos_sq_add_sin_sq]; norm_num
      rw [hdag, Dm_8d]
      exact unitary_cos_sin_skew Gm_8d hGm_2 (Real.cos θm) (Real.sin θm) hcs
    have hP_u : P_8dᴴ * P_8d = 1 := by rw [hP_h, hP_2]
    have hP_ur : P_8d * P_8dᴴ = 1 := by rw [hP_h, hP_2]
    have hW_u1 : (W_8d k μ θs θm)ᴴ * W_8d k μ θs θm = 1 :=
      mul_unitary_left (mul_unitary_left (mul_unitary_left (mul_unitary_left (mul_unitary_left
        hP_u hDm_u.1) hFm_u.1) hDs_u.1) hSx_u.1) hFm_u.1
    have hW_u2 : W_8d k μ θs θm * (W_8d k μ θs θm)ᴴ = 1 :=
      mul_unitary_right (mul_unitary_right (mul_unitary_right (mul_unitary_right (mul_unitary_right
        hP_ur hDm_u.2) hFm_u.2) hDs_u.2) hSx_u.2) hFm_u.2
    have hFm_Ds : Fm_8d μ * Ds_8d θs = Ds_8d θs * Fm_8d μ := by
      unfold Fm_8d Ds_8d
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, one_mul, mul_one, hGsM]
      rw [mul_comm (Real.cos (μ / 2) : ℂ) (Real.cos θs : ℂ),
        mul_comm (Real.cos (μ / 2) : ℂ) (Real.sin θs : ℂ),
        mul_comm (Complex.I * (Real.sin (μ / 2) : ℂ)) (Real.cos θs : ℂ),
        mul_comm (Complex.I * (Real.sin (μ / 2) : ℂ)) (Real.sin θs : ℂ)]
      abel
    have hFm_G0_Fm : Fm_8d μ * G0_8d * Fm_8d μ = G0_8d := by
      have hcomm_conj : Fm_8d μ * G0_8d = G0_8d * (Fm_8d μ)ᴴ := by
        have hdag : (Fm_8d μ)ᴴ = (Real.cos (μ / 2) : ℂ) • 1 + (Complex.I * (Real.sin (μ / 2) : ℂ)) • M_8d := by
          simp only [Fm_8d, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
            hM_h, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul, sub_neg_eq_add]
        rw [hdag, Fm_8d]
        simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hMG0, smul_neg, sub_neg_eq_add]
      rw [hcomm_conj, mul_assoc, hFm_u.1, mul_one]
    have hFm_sq : Fm_8d μ * Fm_8d μ = (Real.cos μ : ℂ) • 1 - (Complex.I * (Real.sin μ : ℂ)) • M_8d := by
      have hc2 : (Real.cos (μ / 2) : ℂ) * (Real.cos (μ / 2) : ℂ) -
          (Real.sin (μ / 2) : ℂ) * (Real.sin (μ / 2) : ℂ) = (Real.cos μ : ℂ) := by
        have hr := Real.cos_two_mul' (μ / 2)
        rw [show 2 * (μ / 2) = μ by ring] at hr
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← sq, ← sq, ← hr]
      have hs2 : 2 * (Real.sin (μ / 2) : ℂ) * (Real.cos (μ / 2) : ℂ) = (Real.sin μ : ℂ) := by
        have hr := Real.sin_two_mul (μ / 2)
        rw [show 2 * (μ / 2) = μ by ring] at hr
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← hr]
      have hi : (Complex.I * (Real.sin (μ / 2) : ℂ)) * (Complex.I * (Real.sin (μ / 2) : ℂ)) =
          -((Real.sin (μ / 2) : ℂ) * (Real.sin (μ / 2) : ℂ)) := by
        calc (Complex.I * (Real.sin (μ / 2) : ℂ)) * (Complex.I * (Real.sin (μ / 2) : ℂ))
            = (Complex.I * Complex.I) * ((Real.sin (μ / 2) : ℂ) * (Real.sin (μ / 2) : ℂ)) := by ring
          _ = -((Real.sin (μ / 2) : ℂ) * (Real.sin (μ / 2) : ℂ)) := by rw [Complex.I_mul_I]; ring
      have hcs1 : (Real.cos (μ / 2) : ℂ) * (Complex.I * (Real.sin (μ / 2) : ℂ)) =
          Complex.I * (Real.sin (μ / 2) : ℂ) * (Real.cos (μ / 2) : ℂ) := by ring
      have h2s : Complex.I * (2 * (Real.sin (μ / 2) : ℂ) * (Real.cos (μ / 2) : ℂ)) =
          Complex.I * (Real.sin (μ / 2) : ℂ) * (Real.cos (μ / 2) : ℂ) +
            Complex.I * (Real.sin (μ / 2) : ℂ) * (Real.cos (μ / 2) : ℂ) := by ring
      unfold Fm_8d
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one, hM_2,
        hi, hcs1, neg_smul, sub_neg_eq_add]
      rw [← hc2, ← hs2, sub_smul, h2s, add_smul]
      abel
    let A_op := P_8d * Dm_8d θm * Ds_8d θs
    have hA_herm : A_opᴴ = A_op := by
      have hDs_conj : (Ds_8d θs)ᴴ * P_8d = P_8d * Ds_8d θs := by
        have hd : (Ds_8d θs)ᴴ = (Real.cos θs : ℂ) • 1 - (Real.sin θs : ℂ) • Gs_8d := by
          simp only [Ds_8d, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
            hGs_h, Complex.star_def, Complex.conj_ofReal, smul_neg, sub_eq_add_neg]
        have hGsP : Gs_8d * P_8d = -(P_8d * Gs_8d) := by rw [hPGs, neg_neg]
        rw [hd, Ds_8d]
        simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hGsP, smul_neg, sub_neg_eq_add]
      have hDm_conj : (Dm_8d θm)ᴴ * P_8d = P_8d * Dm_8d θm := by
        have hd : (Dm_8d θm)ᴴ = (Real.cos θm : ℂ) • 1 - (Real.sin θm : ℂ) • Gm_8d := by
          simp only [Dm_8d, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
            hGm_h, Complex.star_def, Complex.conj_ofReal, smul_neg, sub_eq_add_neg]
        have hGmP : Gm_8d * P_8d = -(P_8d * Gm_8d) := by rw [hPGm, neg_neg]
        rw [hd, Dm_8d]
        simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hGmP, smul_neg, sub_neg_eq_add]
      have hDms : Dm_8d θm * Ds_8d θs = Ds_8d θs * Dm_8d θm := by
        unfold Dm_8d Ds_8d
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one, hGsGm]
        rw [mul_comm (Real.cos θm : ℂ) (Real.cos θs : ℂ),
          mul_comm (Real.cos θm : ℂ) (Real.sin θs : ℂ),
          mul_comm (Real.sin θm : ℂ) (Real.cos θs : ℂ),
          mul_comm (Real.sin θm : ℂ) (Real.sin θs : ℂ)]
        abel
      have hDms_h : (Ds_8d θs)ᴴ * (Dm_8d θm)ᴴ = (Dm_8d θm)ᴴ * (Ds_8d θs)ᴴ := by
        rw [← Matrix.conjTranspose_mul, hDms, Matrix.conjTranspose_mul]
      dsimp only [A_op]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_h]
      calc (Ds_8d θs)ᴴ * ((Dm_8d θm)ᴴ * P_8d)
          = ((Ds_8d θs)ᴴ * (Dm_8d θm)ᴴ) * P_8d := by rw [mul_assoc]
        _ = ((Dm_8d θm)ᴴ * (Ds_8d θs)ᴴ) * P_8d := by rw [hDms_h]
        _ = (Dm_8d θm)ᴴ * ((Ds_8d θs)ᴴ * P_8d) := by rw [mul_assoc]
        _ = (Dm_8d θm)ᴴ * (P_8d * Ds_8d θs) := by rw [hDs_conj]
        _ = ((Dm_8d θm)ᴴ * P_8d) * Ds_8d θs := by rw [mul_assoc]
        _ = (P_8d * Dm_8d θm) * Ds_8d θs := by rw [hDm_conj]
    have hU_eq : Fm_8d μ * Sx_8d k * Fm_8d μ =
        (Real.cos k * Real.cos μ : ℂ) • 1 -
          (Complex.I * (Real.cos k * Real.sin μ : ℂ)) • M_8d -
          (Complex.I * (Real.sin k : ℂ)) • G0_8d := by
      unfold Sx_8d
      rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_one, hFm_sq, hFm_G0_Fm, smul_sub, smul_smul, smul_smul,
        show (Real.cos k : ℂ) * (Complex.I * (Real.sin μ : ℂ)) =
          Complex.I * ((Real.cos k : ℂ) * (Real.sin μ : ℂ)) by ring]
    have hU_dag : (Fm_8d μ * Sx_8d k * Fm_8d μ)ᴴ =
        (Real.cos k * Real.cos μ : ℂ) • 1 +
          (Complex.I * (Real.cos k * Real.sin μ : ℂ)) • M_8d +
          (Complex.I * (Real.sin k : ℂ)) • G0_8d := by
      rw [hU_eq]
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        hM_h, hG0_h, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul]
      abel
    have hW_eq_AU : W_8d k μ θs θm = A_op * (Fm_8d μ * Sx_8d k * Fm_8d μ) := by
      unfold W_8d; dsimp only [A_op]
      calc P_8d * Dm_8d θm * Fm_8d μ * Ds_8d θs * Sx_8d k * Fm_8d μ
          = P_8d * Dm_8d θm * (Fm_8d μ * Ds_8d θs) * Sx_8d k * Fm_8d μ := by simp only [mul_assoc]
        _ = P_8d * Dm_8d θm * (Ds_8d θs * Fm_8d μ) * Sx_8d k * Fm_8d μ := by rw [hFm_Ds]
        _ = (P_8d * Dm_8d θm * Ds_8d θs) * (Fm_8d μ * Sx_8d k * Fm_8d μ) := by simp only [mul_assoc]
    have hAM_anti : A_op * M_8d + M_8d * A_op =
        (2 * Real.cos θm : ℂ) • ((Real.cos θs : ℂ) • E1_8d - (Real.sin θs : ℂ) • E2_8d) := by
      have h1 : P_8d * Dm_8d θm * M_8d =
          (Real.cos θm : ℂ) • (P_8d * M_8d) + (Real.sin θm : ℂ) • (P_8d * Gm_8d * M_8d) := by
        unfold Dm_8d; simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, mul_assoc]
      have h2 : M_8d * (P_8d * Dm_8d θm) =
          (Real.cos θm : ℂ) • (P_8d * M_8d) - (Real.sin θm : ℂ) • (P_8d * Gm_8d * M_8d) := by
        unfold Dm_8d
        calc M_8d * (P_8d * ((Real.cos θm : ℂ) • 1 + (Real.sin θm : ℂ) • Gm_8d))
            = (M_8d * P_8d) * ((Real.cos θm : ℂ) • 1 + (Real.sin θm : ℂ) • Gm_8d) := by rw [mul_assoc]
          _ = (P_8d * M_8d) * ((Real.cos θm : ℂ) • 1 + (Real.sin θm : ℂ) • Gm_8d) := by rw [← hPM]
          _ = (Real.cos θm : ℂ) • (P_8d * M_8d) + (Real.sin θm : ℂ) • (P_8d * (M_8d * Gm_8d)) := by
              rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, mul_assoc P_8d M_8d Gm_8d]
          _ = (Real.cos θm : ℂ) • (P_8d * M_8d) - (Real.sin θm : ℂ) • (P_8d * Gm_8d * M_8d) := by
              rw [show M_8d * Gm_8d = -(Gm_8d * M_8d) from by rw [hGmM, neg_neg], Matrix.mul_neg,
                smul_neg, ← mul_assoc P_8d Gm_8d M_8d, sub_eq_add_neg]
      have h3 : (P_8d * Dm_8d θm * M_8d + M_8d * (P_8d * Dm_8d θm)) =
          (2 * Real.cos θm : ℂ) • (P_8d * M_8d) := by
        rw [h1, h2]
        calc (Real.cos θm : ℂ) • (P_8d * M_8d) + (Real.sin θm : ℂ) • (P_8d * Gm_8d * M_8d) +
              ((Real.cos θm : ℂ) • (P_8d * M_8d) - (Real.sin θm : ℂ) • (P_8d * Gm_8d * M_8d))
            = ((Real.cos θm : ℂ) + (Real.cos θm : ℂ)) • (P_8d * M_8d) := by rw [add_smul]; abel
          _ = (2 * Real.cos θm : ℂ) • (P_8d * M_8d) := by congr 1; push_cast; ring
      have hA_comm_M : A_op * M_8d + M_8d * A_op =
          (P_8d * Dm_8d θm * M_8d + M_8d * (P_8d * Dm_8d θm)) * Ds_8d θs := by
        have hDsM : Ds_8d θs * M_8d = M_8d * Ds_8d θs := by
          unfold Ds_8d; simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hGsM]
        dsimp only [A_op]; rw [mul_assoc _ _ M_8d, hDsM, ← mul_assoc _ M_8d _, add_mul]; simp only [mul_assoc]
      rw [hA_comm_M, h3, Matrix.smul_mul]
      congr 1
      unfold Ds_8d E1_8d E2_8d
      rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, mul_assoc P_8d M_8d Gs_8d, ← hGsM,
        ← mul_assoc P_8d Gs_8d M_8d, hPGs, Matrix.neg_mul, smul_neg, sub_eq_add_neg]
    have hAG0_anti : A_op * G0_8d + G0_8d * A_op =
        (2 * Real.cos θs : ℂ) • ((Real.cos θm : ℂ) • E3_8d - (Real.sin θm : ℂ) • E4_8d) := by
      have hDsG : P_8d * Ds_8d θs * G0_8d + G0_8d * (P_8d * Ds_8d θs) = (2 * Real.cos θs : ℂ) • (P_8d * G0_8d) := by
        have h1 : P_8d * Ds_8d θs * G0_8d =
            (Real.cos θs : ℂ) • (P_8d * G0_8d) + (Real.sin θs : ℂ) • (P_8d * Gs_8d * G0_8d) := by
          unfold Ds_8d; simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, mul_assoc]
        have h2 : G0_8d * (P_8d * Ds_8d θs) =
            (Real.cos θs : ℂ) • (P_8d * G0_8d) - (Real.sin θs : ℂ) • (P_8d * Gs_8d * G0_8d) := by
          unfold Ds_8d
          calc G0_8d * (P_8d * ((Real.cos θs : ℂ) • 1 + (Real.sin θs : ℂ) • Gs_8d))
              = (G0_8d * P_8d) * ((Real.cos θs : ℂ) • 1 + (Real.sin θs : ℂ) • Gs_8d) := by rw [mul_assoc]
            _ = (P_8d * G0_8d) * ((Real.cos θs : ℂ) • 1 + (Real.sin θs : ℂ) • Gs_8d) := by rw [← hPG0]
            _ = (Real.cos θs : ℂ) • (P_8d * G0_8d) + (Real.sin θs : ℂ) • (P_8d * (G0_8d * Gs_8d)) := by
                rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, mul_assoc P_8d G0_8d Gs_8d]
            _ = (Real.cos θs : ℂ) • (P_8d * G0_8d) - (Real.sin θs : ℂ) • (P_8d * Gs_8d * G0_8d) := by
                rw [show G0_8d * Gs_8d = -(Gs_8d * G0_8d) from by rw [hGsG0, neg_neg], Matrix.mul_neg,
                  smul_neg, ← mul_assoc P_8d Gs_8d G0_8d, sub_eq_add_neg]
        rw [h1, h2]
        calc (Real.cos θs : ℂ) • (P_8d * G0_8d) + (Real.sin θs : ℂ) • (P_8d * Gs_8d * G0_8d) +
              ((Real.cos θs : ℂ) • (P_8d * G0_8d) - (Real.sin θs : ℂ) • (P_8d * Gs_8d * G0_8d))
            = ((Real.cos θs : ℂ) + (Real.cos θs : ℂ)) • (P_8d * G0_8d) := by rw [add_smul]; abel
          _ = (2 * Real.cos θs : ℂ) • (P_8d * G0_8d) := by congr 1; push_cast; ring
      have hDmG : Dm_8d θm * G0_8d = G0_8d * Dm_8d θm := by
        unfold Dm_8d; simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hGmG0]
      have hDms : Dm_8d θm * Ds_8d θs = Ds_8d θs * Dm_8d θm := by
        unfold Dm_8d Ds_8d
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one, hGsGm]
        rw [mul_comm (Real.cos θm : ℂ) (Real.cos θs : ℂ),
          mul_comm (Real.cos θm : ℂ) (Real.sin θs : ℂ),
          mul_comm (Real.sin θm : ℂ) (Real.cos θs : ℂ),
          mul_comm (Real.sin θm : ℂ) (Real.sin θs : ℂ)]
        abel
      have hA_eq : A_op = P_8d * Ds_8d θs * Dm_8d θm := by dsimp only [A_op]; rw [mul_assoc P_8d, hDms, ← mul_assoc]
      rw [hA_eq, mul_assoc (P_8d * Ds_8d θs) _ G0_8d, hDmG, ← mul_assoc (P_8d * Ds_8d θs) G0_8d _,
        ← mul_assoc G0_8d (P_8d * Ds_8d θs) _, ← add_mul, hDsG, Matrix.smul_mul]
      congr 1
      unfold Dm_8d E3_8d E4_8d
      rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, mul_assoc P_8d G0_8d Gm_8d, ← hGmG0,
        ← mul_assoc P_8d Gm_8d G0_8d, hPGm, Matrix.neg_mul, smul_neg, sub_eq_add_neg]
    have hHsin_eq : Hsin_8d k μ θs θm =
        (-(Real.cos θm * Real.cos θs * Real.cos k * Real.sin μ) : ℂ) • E1_8d +
        (Real.cos θm * Real.sin θs * Real.cos k * Real.sin μ : ℂ) • E2_8d +
        (-(Real.cos θm * Real.cos θs * Real.sin k) : ℂ) • E3_8d +
        (Real.sin θm * Real.cos θs * Real.sin k : ℂ) • E4_8d := by
      have hlin4 : ∀ (α β₁ c₁ x₁ y₁ β₂ c₂ x₂ y₂ : ℂ)
          (X₁ Y₁ X₂ Y₂ : Matrix (Fin 8) (Fin 8) ℂ),
          α • ((-β₁) • (c₁ • (x₁ • X₁ - y₁ • Y₁)) - β₂ • (c₂ • (x₂ • X₂ - y₂ • Y₂))) =
            (-(α * (β₁ * (c₁ * x₁)))) • X₁ + (α * (β₁ * (c₁ * y₁))) • Y₁ +
            (-(α * (β₂ * (c₂ * x₂)))) • X₂ + (α * (β₂ * (c₂ * y₂))) • Y₂ := by
        intro α β₁ c₁ x₁ y₁ β₂ c₂ x₂ y₂ X₁ Y₁ X₂ Y₂
        simp only [neg_smul, smul_neg, smul_add, smul_smul, sub_eq_add_neg, neg_add_rev, neg_neg, neg_mul]
        abel
      have hi : Complex.I ≠ 0 := Complex.I_ne_zero
      unfold Hsin_8d
      rw [hW_eq_AU, Matrix.conjTranspose_mul, hA_herm, hU_dag, hU_eq]
      calc (1 / (2 * Complex.I)) • (A_op * _ - _ * A_op)
          = (1 / (2 * Complex.I)) • (-(Complex.I * (Real.cos k * Real.sin μ : ℂ)) • (A_op * M_8d + M_8d * A_op) -
              (Complex.I * (Real.sin k : ℂ)) • (A_op * G0_8d + G0_8d * A_op)) := by
            congr 1; simp only [mul_sub, add_mul, Matrix.mul_smul, Matrix.smul_mul,
              mul_one, one_mul, smul_add, neg_smul]; abel
        _ = _ := by
            rw [hAM_anti, hAG0_anti, hlin4]
            congr 1
            · congr 1
              · congr 1
                · congr 1; push_cast; field_simp [hi]
                · congr 1; push_cast; field_simp [hi]
              · congr 1; push_cast; field_simp [hi]
            · congr 1; push_cast; field_simp [hi]
    have hH_sq : Hsin_8d k μ θs θm ^ 2 =
        (((Real.cos θs * Real.sin k) ^ 2 + (Real.cos θm * Real.cos k * Real.sin μ) ^ 2 : ℝ) : ℂ) • 1 := by
      rw [sq, hHsin_eq]
      have h4 : ∀ (a1 a2 a3 a4 : ℂ),
          (a1 • E1_8d + a2 • E2_8d + a3 • E3_8d + a4 • E4_8d) *
          (a1 • E1_8d + a2 • E2_8d + a3 • E3_8d + a4 • E4_8d) =
          (a1^2 + a2^2 + a3^2 + a4^2) • 1 := by
        intro a1 a2 a3 a4
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hEsq.1, hEsq.2.1, hEsq.2.2.1, hEsq.2.2.2]
        have h12 : E2_8d * E1_8d = -(E1_8d * E2_8d) := eq_neg_of_add_eq_zero_right hEac.1
        have h13 : E3_8d * E1_8d = -(E1_8d * E3_8d) := eq_neg_of_add_eq_zero_right hEac.2.1
        have h14 : E4_8d * E1_8d = -(E1_8d * E4_8d) := eq_neg_of_add_eq_zero_right hEac.2.2.1
        have h23 : E3_8d * E2_8d = -(E2_8d * E3_8d) := eq_neg_of_add_eq_zero_right hEac.2.2.2.1
        have h24 : E4_8d * E2_8d = -(E2_8d * E4_8d) := eq_neg_of_add_eq_zero_right hEac.2.2.2.2.1
        have h34 : E4_8d * E3_8d = -(E3_8d * E4_8d) := eq_neg_of_add_eq_zero_right hEac.2.2.2.2.2
        rw [h12, h13, h14, h23, h24, h34, mul_comm a2 a1, mul_comm a3 a1, mul_comm a4 a1,
          mul_comm a3 a2, mul_comm a4 a2, mul_comm a4 a3]
        simp only [smul_neg, ← sq, add_smul]
        abel
      rw [h4]
      congr 1
      have hR : (-(Real.cos θm * Real.cos θs * Real.cos k * Real.sin μ)) ^ 2 +
            (Real.cos θm * Real.sin θs * Real.cos k * Real.sin μ) ^ 2 +
            (-(Real.cos θm * Real.cos θs * Real.sin k)) ^ 2 +
            (Real.sin θm * Real.cos θs * Real.sin k) ^ 2 =
          (Real.cos θs * Real.sin k) ^ 2 + (Real.cos θm * Real.cos k * Real.sin μ) ^ 2 := by
        linear_combination
          (Real.cos θm * Real.cos k * Real.sin μ) ^ 2 * Real.cos_sq_add_sin_sq θs +
          (Real.cos θs * Real.sin k) ^ 2 * Real.cos_sq_add_sin_sq θm
      exact_mod_cast hR
    have hCa_conj : C8_a * (W_8d (-k) μ θs θm).map (starRingEnd ℂ) * C8_a = W_8d k μ θs θm := by
      have hconj_Sx : C8_a * (Sx_8d (-k)).map (starRingEnd ℂ) * C8_a = Sx_8d k := by
        simp only [Sx_8d, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul, sub_neg_eq_add]
        rw [matConj_map_add, matConj_map_smul, matConj_map_smul, matConj_map_one, Complex.conj_ofReal,
          map_mul, Complex.conj_I, Complex.conj_ofReal, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, mul_one, hCa_2, hCa_ops.1]
        simp only [neg_mul, neg_smul, sub_eq_add_neg]
      have hconj_Fm : C8_a * (Fm_8d μ).map (starRingEnd ℂ) * C8_a = Fm_8d μ := by
        simp only [Fm_8d]
        rw [matConj_map_sub, matConj_map_smul, matConj_map_smul, matConj_map_one, Complex.conj_ofReal,
          map_mul, Complex.conj_I, Complex.conj_ofReal, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, mul_one, hCa_2, hCa_ops.2.1]
        simp only [neg_mul, neg_smul, smul_neg, sub_eq_add_neg, neg_neg]
      have hconj_Ds : C8_a * (Ds_8d θs).map (starRingEnd ℂ) * C8_a = Ds_8d θs := by
        simp only [Ds_8d]
        rw [matConj_map_add, matConj_map_smul, matConj_map_smul, matConj_map_one, Complex.conj_ofReal,
          Complex.conj_ofReal, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, mul_one, hCa_2, hCa_ops.2.2.1]
      have hconj_Dm : C8_a * (Dm_8d θm).map (starRingEnd ℂ) * C8_a = Dm_8d θm := by
        simp only [Dm_8d]
        rw [matConj_map_add, matConj_map_smul, matConj_map_smul, matConj_map_one, Complex.conj_ofReal,
          Complex.conj_ofReal, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, mul_one, hCa_2, hCa_ops.2.2.2.1]
      unfold W_8d
      simp only [matConj_map_mul]
      calc C8_a * (P_8d.map (starRingEnd ℂ) * (Dm_8d θm).map (starRingEnd ℂ) *
              (Fm_8d μ).map (starRingEnd ℂ) * (Ds_8d θs).map (starRingEnd ℂ) *
              (Sx_8d (-k)).map (starRingEnd ℂ) * (Fm_8d μ).map (starRingEnd ℂ)) * C8_a
          = (C8_a * P_8d.map (starRingEnd ℂ) * C8_a) *
            (C8_a * (Dm_8d θm).map (starRingEnd ℂ) * C8_a) *
            (C8_a * (Fm_8d μ).map (starRingEnd ℂ) * C8_a) *
            (C8_a * (Ds_8d θs).map (starRingEnd ℂ) * C8_a) *
            (C8_a * (Sx_8d (-k)).map (starRingEnd ℂ) * C8_a) *
            (C8_a * (Fm_8d μ).map (starRingEnd ℂ) * C8_a) := by
              simp only [mul_assoc]
              have hC : ∀ X : Matrix (Fin 8) (Fin 8) ℂ, C8_a * (C8_a * X) = X := fun X => by
                rw [← mul_assoc, hCa_2, one_mul]
              rw [hC, hC, hC, hC, hC]
        _ = P_8d * Dm_8d θm * Fm_8d μ * Ds_8d θs * Sx_8d k * Fm_8d μ := by
              rw [hCa_ops.2.2.2.2, hconj_Dm, hconj_Fm, hconj_Ds, hconj_Sx]
    exact ⟨hW_u1, hW_u2, hHsin_eq, hH_sq, hCa_conj⟩
  refine ⟨⟨hProj, dwell8d_inv_subspace_laws, ⟨hEsq, hEac⟩⟩, ?_⟩
  intro k μ θs θm
  obtain ⟨hu1, hu2, hHsin, hHsq, hCa⟩ := hAll k μ θs θm
  obtain ⟨_, _, _, hH0, _⟩ := hAll 0 μ θs θm
  have hNorm : ∀ v : Fin 8 → ℂ, ∑ i : Fin 8, ‖(W_8d k μ θs θm *ᵥ v) i‖ ^ 2 = ∑ i : Fin 8, ‖v i‖ ^ 2 := by
    intro v
    apply Complex.ofReal_injective
    have lhs_eq : ((∑ i : Fin 8, ‖(W_8d k μ θs θm *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) =
        star (W_8d k μ θs θm *ᵥ v) ⬝ᵥ (W_8d k μ θs θm *ᵥ v) := by
      simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        dotProduct, Pi.star_apply, Complex.star_def]
    have rhs_eq : ((∑ i : Fin 8, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
      simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        dotProduct, Pi.star_apply, Complex.star_def]
    rw [lhs_eq, rhs_eq, star_conjTranspose_mulVec_dot_8, Matrix.mulVec_mulVec, hu1, Matrix.one_mulVec]
  have hH_0 : (Hsin_8d 0 μ θs θm) ^ 2 = (((Real.cos θm * Real.sin μ) ^ 2 : ℝ) : ℂ) • 1 := by
    simpa [Real.sin_zero, Real.cos_zero] using hH0
  have hCu_flip : C8_u * Hsin_8d k μ θs θm * C8_u = -Hsin_8d k μ θs θm := by
    rw [hHsin]
    simp only [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul]
    rw [hCu_E.1, hCu_E.2.1, hCu_E.2.2.1, hCu_E.2.2.2]
    simp only [smul_neg, neg_smul, neg_add_rev, neg_neg]
    abel
  have hCu_sq_comm : C8_u * (Hsin_8d k μ θs θm ^ 2) * C8_u = Hsin_8d k μ θs θm ^ 2 := by
    rw [hHsq, Matrix.mul_smul, Matrix.smul_mul, mul_one, hCu_2]
  have hCu_eig : ∀ (E : ℝ) (v : Fin 8 → ℂ),
      Hsin_8d k μ θs θm *ᵥ v = (E : ℂ) • v →
      Hsin_8d k μ θs θm *ᵥ (C8_u *ᵥ v) = ((-E : ℝ) : ℂ) • (C8_u *ᵥ v) := by
    intro E v hv
    have hinv : Hsin_8d k μ θs θm * C8_u = -(C8_u * Hsin_8d k μ θs θm) := by
      calc Hsin_8d k μ θs θm * C8_u
          = (C8_u * C8_u) * (Hsin_8d k μ θs θm * C8_u) := by rw [hCu_2, one_mul]
        _ = C8_u * (C8_u * Hsin_8d k μ θs θm * C8_u) := by simp only [mul_assoc]
        _ = C8_u * (-Hsin_8d k μ θs θm) := by rw [hCu_flip]
        _ = -(C8_u * Hsin_8d k μ θs θm) := by rw [Matrix.mul_neg]
    calc Hsin_8d k μ θs θm *ᵥ (C8_u *ᵥ v)
        = (Hsin_8d k μ θs θm * C8_u) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = (-(C8_u * Hsin_8d k μ θs θm)) *ᵥ v := by rw [hinv]
      _ = -((C8_u * Hsin_8d k μ θs θm) *ᵥ v) := by rw [Matrix.neg_mulVec]
      _ = -(C8_u *ᵥ (Hsin_8d k μ θs θm *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]
      _ = -(C8_u *ᵥ ((E : ℂ) • v)) := by rw [hv]
      _ = ((-E : ℝ) : ℂ) • (C8_u *ᵥ v) := by
            rw [Matrix.mulVec_smul, Complex.ofReal_neg, neg_smul]
  exact ⟨hu1, hu2, hNorm, hHsq, hH_0, hCu_dag, by rw [sq, hCu_2], hCu_flip, hCu_sq_comm, hCu_eig,
    ⟨by rw [sq, hCa_2], hCa⟩⟩

/-! ## Axiom check on headline theorems -/

#print axioms E10_Web_Boost_Rapidity_ProperTime_And_MassShell
#print axioms DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation

end Physics.SpaceTime.WebBoostAndDwell
