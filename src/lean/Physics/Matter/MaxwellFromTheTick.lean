import Mathlib
import Physics.SpaceTime.CombinedTick
import Physics.SpaceTime.ComplexTick
import Physics.SpaceTime.MirrorLinks
import Physics.SpaceTime.DiracOnThePair
import Physics.Matter.LightFromSpinOne

/-!
# Maxwell's equations from the tick's spin-one sector

**Records:** CRY-805
**Shows:**
- Proves the main results (vecDir_eq_mirrorLinks_s, psiScalarPlus_eq_v8, walsh Vec orthonormal, Vs_zero_phiVec, walshMatrix_mul_transpose, walshMatrix_transpose_mul, walshVec_eq_raw, S8_mul_walshRaw) on the module's objects.
**Does not show:**
- Exact finite-difference local Maxwell equations without `O(k Norm ^ 3)` remainder (not true for the un-dressed Walsh triplet of `Vs`, which couples to the `1_-` / `Rev`-odd components at `O(k Norm ^ 2)`).
- Wavepacket propagation, sources/currents, or Maxwell on the `+1` sector's Weyl doublets (where the scalar `1_-` and longitudinal three-vector `F_-` mix at `O(1)`).
- `k : Fin 3 → ℝ` with `hk : ∀ a : Fin 3, |k a| ≤ 1`.
- `ω : ℝ` with `hω_lt : |ω| < Real.pi / 2` and `hω_ne : ω ≠ 0`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.MaxwellFromTheTick

open Matrix Real Complex Finset
open Physics.SpaceTime.CombinedTick
open Physics.SpaceTime.ComplexTick
open Physics.SpaceTime.DiracOnThePair
open Physics.Matter.LightFromSpinOne

set_option linter.unusedSectionVars false

noncomputable section

/-! ### 1. The Walsh basis of `W8` from `Lx, Ly, Lz` and `MirrorLinks.s` -/

/-- The constant four-vector `(1, 1, 1, 1)` on the four forward (or backward) links. -/
def w1 : Fin 4 → ℝ := fun _ => 1

/-- The three spatial direction four-vectors generated from `w1` by `-Lx, -Ly, -Lz`. -/
def vecDir : Fin 3 → (Fin 4 → ℝ) := ![-(Lx *ᵥ w1), -(Ly *ᵥ w1), -(Lz *ᵥ w1)]

/-- `vecDir` equals twice the tetrahedral link vectors `MirrorLinks.s` (cyclic order `1, 2, 0`). -/
theorem vecDir_eq_mirrorLinks_s (j : Fin 4) :
    vecDir 0 j = 2 * (Physics.SpaceTime.MirrorLinks.s j 1 : ℝ) ∧
    vecDir 1 j = 2 * (Physics.SpaceTime.MirrorLinks.s j 2 : ℝ) ∧
    vecDir 2 j = 2 * (Physics.SpaceTime.MirrorLinks.s j 0 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · fin_cases j <;>
      simp [vecDir, Lx, Ly, Lz, w1, Physics.SpaceTime.MirrorLinks.s, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] <;> norm_num

/-- Orthonormal scalar (`1_+`, `Rev = +1`, `S8 = +1`) Walsh vector on `W8`. -/
def psiScalarPlus : W8 → ℝ := (1 / Real.sqrt 8) • Sum.elim w1 w1

/-- Orthonormal pseudoscalar (`1_-`, `Rev = -1`, `S8 = -1`) Walsh vector on `W8`. -/
def psiScalarMinus : W8 → ℝ := (1 / Real.sqrt 8) • Sum.elim w1 (-w1)

/-- Orthonormal spin-one three-vector basis (`Rev = +1`, `S8 = -1`, `-1` eigenspace of `Vs(0)`). -/
def phiVec (a : Fin 3) : W8 → ℝ := (1 / Real.sqrt 8) • Sum.elim (vecDir a) (vecDir a)

/-- Orthonormal antisymmetric three-vector basis (`Rev = -1`, `S8 = -1`). -/
def phiAntiVec (a : Fin 3) : W8 → ℝ := (1 / Real.sqrt 8) • Sum.elim (vecDir a) (-vecDir a)

/-- Complete 8-vector Walsh basis `(1_+, 1_-, φ_0, φ_1, φ_2, φ_0^-, φ_1^-, φ_2^-)` on `W8`. -/
def walshVec : Fin 8 → (W8 → ℝ)
  | 0 => psiScalarPlus
  | 1 => psiScalarMinus
  | 2 => phiVec 0
  | 3 => phiVec 1
  | 4 => phiVec 2
  | 5 => phiAntiVec 0
  | 6 => phiAntiVec 1
  | 7 => phiAntiVec 2

theorem psiScalarPlus_eq_v8 : psiScalarPlus = (1 / Real.sqrt 2) • v8 := by
  ext w
  rcases w with j | j <;> simp [psiScalarPlus, v8, w1]
  · rw [show (8 : ℝ) = 2 * 4 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by norm_num]
    field_simp
  · rw [show (8 : ℝ) = 2 * 4 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by norm_num]
    field_simp

theorem walshVec_orthonormal (i j : Fin 8) :
    walshVec i ⬝ᵥ walshVec j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [walshVec, psiScalarPlus, psiScalarMinus, phiVec, phiAntiVec, vecDir, Lx, Ly, Lz, w1,
      dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four] <;>
    (try ring_nf) <;>
    (try (rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num))

/-- On `phiVec a`, `Rev` acts as `+1`, `S8` acts as `-1`, and `Vs(0) = Rev * S8` acts as `-1`. -/
theorem Vs_zero_phiVec (a : Fin 3) :
    Rev *ᵥ phiVec a = phiVec a ∧
    S8 *ᵥ phiVec a = -phiVec a ∧
    Vs 1 0 1 0 1 0 *ᵥ phiVec a = -phiVec a := by
  have hRev : Rev *ᵥ phiVec a = phiVec a := by
    ext w
    rcases w with j | j <;> fin_cases a <;> fin_cases j <;>
      simp [Rev, phiVec, vecDir, Lx, Ly, Lz, w1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_four, Matrix.fromBlocks, Matrix.one_apply]
  have hS8 : S8 *ᵥ phiVec a = -phiVec a := by
    ext w
    rcases w with j | j <;> fin_cases a <;> fin_cases j <;>
      simp [S8, J8, phiVec, vecDir, Lx, Ly, Lz, w1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_four, Matrix.one_apply] <;> ring
  have hVs0 : Vs 1 0 1 0 1 0 = Rev * S8 := by
    have hA : A 1 0 1 0 1 0 = 1 := by
      simp [A, Fx, Fy, Fz]
    have hB : B 1 0 1 0 1 0 = 1 := by
      simp [B, Fx, Fy, Fz]
    have hD : D2 (1 : M4) (1 : M4) = 1 := Physics.SpaceTime.ComplexTick.D2_one
    rw [Vs, hA, hB, hD, Matrix.mul_one]
  refine ⟨hRev, hS8, ?_⟩
  rw [hVs0, ← Matrix.mulVec_mulVec, hS8, Matrix.mulVec_neg, hRev]

/-- The orthogonal `8 × W8` Walsh transform matrix whose rows are `walshVec i`. -/
def walshMatrix : Matrix (Fin 8) W8 ℝ := Matrix.of walshVec

theorem walshMatrix_mul_transpose : walshMatrix * walshMatrixᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [walshMatrix, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
  exact walshVec_orthonormal i j

theorem walshMatrix_transpose_mul : walshMatrixᵀ * walshMatrix = 1 := by
  let Wsq : Matrix (Fin 8) (Fin 8) ℝ := walshMatrix.reindex (Equiv.refl (Fin 8)) e8
  have hsq1 : Wsq * Wsqᵀ = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M i j) walshMatrix_mul_transpose
    simpa [Wsq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      ← e8.symm.sum_comp] using h
  have hsq2 : Wsqᵀ * Wsq = 1 := mul_eq_one_comm.mp hsq1
  ext i j
  have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M (e8 i) (e8 j)) hsq2
  simpa [Wsq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

/-- The tick `Vs` conjugated into the Walsh basis `(1_+, 1_-, φ, φ^-)`. -/
def Vw (cx sx cy sy cz sz : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  walshMatrix * Vs cx sx cy sy cz sz * walshMatrixᵀ

/-- Explicit `8 × 8` polynomial matrix of `Vs` in the Walsh basis. -/
def VwExp (cx sx cy sy cz sz : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![cx*cy*cz, sx*sy*sz, cy*cz*sx, cx*cz*sy, cx*cy*sz, cx*sy*sz, -cy*sx*sz, cz*sx*sy;
     sx*sy*sz, cx*cy*cz, -cx*sy*sz, cy*sx*sz, -cz*sx*sy, -cy*cz*sx, -cx*cz*sy, -cx*cy*sz;
     cy*cz*sx, -cx*sy*sz, -cx*cy*cz, -cx*cy*sz, cx*cz*sy, sx*sy*sz, -cz*sx*sy, -cy*sx*sz;
     cx*cz*sy, cy*sx*sz, cx*cy*sz, -cx*cy*cz, -cy*cz*sx, cz*sx*sy, sx*sy*sz, -cx*sy*sz;
     cx*cy*sz, -cz*sx*sy, -cx*cz*sy, cy*cz*sx, -cx*cy*cz, cy*sx*sz, cx*sy*sz, sx*sy*sz;
     -cx*sy*sz, cy*cz*sx, -sx*sy*sz, cz*sx*sy, cy*sx*sz, cx*cy*cz, cx*cy*sz, -cx*cz*sy;
     cy*sx*sz, cx*cz*sy, -cz*sx*sy, -sx*sy*sz, cx*sy*sz, -cx*cy*sz, cx*cy*cz, cy*cz*sx;
     -cz*sx*sy, cx*cy*sz, -cy*sx*sz, -cx*sy*sz, -sx*sy*sz, cx*cz*sy, -cy*cz*sx, cx*cy*cz]

private def walshRaw : Fin 8 → (W8 → ℝ)
  | 0 => Sum.elim ![1, 1, 1, 1] ![1, 1, 1, 1]
  | 1 => Sum.elim ![1, 1, 1, 1] ![-1, -1, -1, -1]
  | 2 => Sum.elim ![1, -1, 1, -1] ![1, -1, 1, -1]
  | 3 => Sum.elim ![1, -1, -1, 1] ![1, -1, -1, 1]
  | 4 => Sum.elim ![1, 1, -1, -1] ![1, 1, -1, -1]
  | 5 => Sum.elim ![1, -1, 1, -1] ![-1, 1, -1, 1]
  | 6 => Sum.elim ![1, -1, -1, 1] ![-1, 1, 1, -1]
  | 7 => Sum.elim ![1, 1, -1, -1] ![-1, -1, 1, 1]

private lemma walshVec_eq_raw (i : Fin 8) : walshVec i = (1 / Real.sqrt 8) • walshRaw i := by
  ext w
  fin_cases i <;> rcases w with a | a <;> fin_cases a <;>
    simp [walshVec, walshRaw, psiScalarPlus, psiScalarMinus, phiVec, phiAntiVec, vecDir,
      Lx, Ly, Lz, w1, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.vecHead, Matrix.vecTail] <;> ring

private lemma S8_mul_walshRaw (j : Fin 8) :
    S8 *ᵥ walshRaw j = if j.val = 0 then walshRaw 0 else -walshRaw j := by
  fin_cases j <;>
  · ext w
    rcases w with a | a <;> fin_cases a <;>
      simp [S8, J8, walshRaw, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four,
        Matrix.one_apply, Matrix.vecHead, Matrix.vecTail] <;> norm_num

private lemma Rev_mul_D2 (X Y : M4) : Rev * D2 X Y = Matrix.fromBlocks 0 Y X 0 := by
  simp [Rev, D2, Matrix.fromBlocks_multiply]

private lemma Rev_D2_mulVec_elim (X Y : M4) (u v : Fin 4 → ℝ) :
    (Rev * D2 X Y) *ᵥ Sum.elim u v = Sum.elim (Y *ᵥ v) (X *ᵥ u) := by
  rw [Rev_mul_D2]
  ext w
  rcases w with a | a <;>
  · simp [Matrix.mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type]

private lemma neg_elim (u v : Fin 4 → ℝ) : -(Sum.elim u v) = Sum.elim (-u) (-v) := by
  ext x; rcases x <;> rfl

private lemma Vs_mul_walshRaw (cx sx cy sy cz sz : ℝ) (j : Fin 8) :
    Vs cx sx cy sy cz sz *ᵥ walshRaw j =
      fun w => ∑ i : Fin 8, walshRaw i w * VwExp cx sx cy sy cz sz i j := by
  rw [Vs, A_exp, B_exp, ← Matrix.mulVec_mulVec, S8_mul_walshRaw j]
  fin_cases j
  · simp only [Fin.val_zero, ↓reduceIte, walshRaw]
    rw [Rev_D2_mulVec_elim]
    ext w
    rcases w with a | a <;> fin_cases a <;>
      simp [Aexp, Bexp, VwExp, walshRaw, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_eight, Matrix.vecHead, Matrix.vecTail] <;> ring
  all_goals
    simp only [Nat.succ_ne_zero, ↓reduceIte, walshRaw]
    rw [neg_elim, Rev_D2_mulVec_elim]
    ext w
    rcases w with a | a <;> fin_cases a <;>
      simp [Aexp, Bexp, VwExp, walshRaw, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_eight, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem Vw_eq (cx sx cy sy cz sz : ℝ) : Vw cx sx cy sy cz sz = VwExp cx sx cy sy cz sz := by
  have hcol : Vs cx sx cy sy cz sz * walshMatrixᵀ = walshMatrixᵀ * VwExp cx sx cy sy cz sz := by
    ext w j
    have hL : (Vs cx sx cy sy cz sz * walshMatrixᵀ) w j =
        (1 / Real.sqrt 8) * (Vs cx sx cy sy cz sz *ᵥ walshRaw j) w := by
      have h1 : (Vs cx sx cy sy cz sz * walshMatrixᵀ) w j =
          (Vs cx sx cy sy cz sz *ᵥ walshVec j) w := by
        simp [walshMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [h1, walshVec_eq_raw j, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hR : (walshMatrixᵀ * VwExp cx sx cy sy cz sz) w j =
        (1 / Real.sqrt 8) * ∑ i : Fin 8, walshRaw i w * VwExp cx sx cy sy cz sz i j := by
      simp only [walshMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        walshVec_eq_raw, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hL, hR, Vs_mul_walshRaw cx sx cy sy cz sz j]
  calc Vw cx sx cy sy cz sz
      = walshMatrix * (Vs cx sx cy sy cz sz * walshMatrixᵀ) := by
          unfold Vw; simp only [Matrix.mul_assoc]
    _ = walshMatrix * (walshMatrixᵀ * VwExp cx sx cy sy cz sz) := by rw [hcol]
    _ = (walshMatrix * walshMatrixᵀ) * VwExp cx sx cy sy cz sz := by
          simp only [Matrix.mul_assoc]
    _ = VwExp cx sx cy sy cz sz := by rw [walshMatrix_mul_transpose, Matrix.one_mul]

/-! ### 2. Walsh coordinates of `v : W8 → ℂ` and exact annihilator / block identities -/

/-- `8 × 8` complex lift of a real matrix indexed by `Fin 8`. -/
def cR8 (M : Matrix (Fin 8) (Fin 8) ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  M.map Complex.ofRealHom

/-- Complex lift of the `Fin 8 × W8` Walsh matrix. -/
def walshMatrixC : Matrix (Fin 8) W8 ℂ := walshMatrix.map Complex.ofRealHom

/-- Explicit three-vector projection of a complex link state `ψ : W8 → ℂ` onto `phiVec`. -/
def threeVec (ψ : W8 → ℂ) : Fin 3 → ℂ :=
  fun a => ∑ w : W8, ((phiVec a w : ℝ) : ℂ) * ψ w

/-- Scalar (`1_+`) Walsh component of `ψ : W8 → ℂ`. -/
def sPlus (ψ : W8 → ℂ) : ℂ := ∑ w : W8, ((psiScalarPlus w : ℝ) : ℂ) * ψ w

/-- Pseudoscalar (`1_-`) Walsh component of `ψ : W8 → ℂ`. -/
def sMinus (ψ : W8 → ℂ) : ℂ := ∑ w : W8, ((psiScalarMinus w : ℝ) : ℂ) * ψ w

/-- Antisymmetric three-vector (`Rev = -1`) Walsh components of `ψ : W8 → ℂ`. -/
def antiVec (ψ : W8 → ℂ) : Fin 3 → ℂ :=
  fun a => ∑ w : W8, ((phiAntiVec a w : ℝ) : ℂ) * ψ w

/-- All 8 Walsh coordinates of `ψ : W8 → ℂ`. -/
def walshCoords (ψ : W8 → ℂ) : Fin 8 → ℂ := walshMatrixC *ᵥ ψ

lemma walshCoords_apply (ψ : W8 → ℂ) :
    walshCoords ψ 0 = sPlus ψ ∧
    walshCoords ψ 1 = sMinus ψ ∧
    walshCoords ψ 2 = threeVec ψ 0 ∧
    walshCoords ψ 3 = threeVec ψ 1 ∧
    walshCoords ψ 4 = threeVec ψ 2 ∧
    walshCoords ψ 5 = antiVec ψ 0 ∧
    walshCoords ψ 6 = antiVec ψ 1 ∧
    walshCoords ψ 7 = antiVec ψ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [walshCoords, walshMatrixC, walshMatrix, sPlus, sMinus, threeVec, antiVec, walshVec,
      Matrix.mulVec, dotProduct]

lemma walshMatrixC_orth :
    walshMatrixC * walshMatrixCᵀ = 1 ∧ walshMatrixCᵀ * walshMatrixC = 1 := by
  have h1 : walshMatrixC * walshMatrixCᵀ = (walshMatrix * walshMatrixᵀ).map Complex.ofRealHom := by
    ext i j
    simp [walshMatrixC, Matrix.mul_apply, Matrix.transpose_apply]
  have h2 : walshMatrixCᵀ * walshMatrixC = (walshMatrixᵀ * walshMatrix).map Complex.ofRealHom := by
    ext i j
    simp [walshMatrixC, Matrix.mul_apply, Matrix.transpose_apply]
  rw [walshMatrix_mul_transpose] at h1
  rw [walshMatrix_transpose_mul] at h2
  constructor
  · rw [h1]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · rw [h2]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma walshCoords_injective {u v : W8 → ℂ} (h : walshCoords u = walshCoords v) : u = v := by
  have := congrArg (fun x => walshMatrixCᵀ *ᵥ x) h
  simpa [walshCoords, Matrix.mulVec_mulVec, walshMatrixC_orth.2, Matrix.one_mulVec] using this

lemma cR8_Vw_mulVec (cx sx cy sy cz sz : ℝ) (v : W8 → ℂ) :
    cR8 (Vw cx sx cy sy cz sz) *ᵥ walshCoords v =
      walshCoords (cRh (Vs cx sx cy sy cz sz) *ᵥ v) := by
  have hM : cR8 (Vw cx sx cy sy cz sz) =
      walshMatrixC * cRh (Vs cx sx cy sy cz sz) * walshMatrixCᵀ := by
    ext i j
    simp [cR8, Vw, walshMatrixC, cRh, Matrix.mul_apply, Matrix.transpose_apply]
  unfold walshCoords
  rw [hM]
  calc (walshMatrixC * cRh (Vs cx sx cy sy cz sz) * walshMatrixCᵀ) *ᵥ (walshMatrixC *ᵥ v)
      = ((walshMatrixC * cRh (Vs cx sx cy sy cz sz) * walshMatrixCᵀ) * walshMatrixC) *ᵥ v := by
        rw [Matrix.mulVec_mulVec]
    _ = (walshMatrixC * cRh (Vs cx sx cy sy cz sz) * (walshMatrixCᵀ * walshMatrixC)) *ᵥ v := by
        simp only [Matrix.mul_assoc]
    _ = (walshMatrixC * cRh (Vs cx sx cy sy cz sz)) *ᵥ v := by
        rw [walshMatrixC_orth.2, Matrix.mul_one]
    _ = walshMatrixC *ᵥ (cRh (Vs cx sx cy sy cz sz) *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec]

/-- Exact polynomial identity in `VwExp`: `(V² - n)(W - 2C) e_0 = 0`. -/
theorem VwExp_annihilates_e0 (cx sx cy sy cz sz : ℝ) :
    ((VwExp cx sx cy sy cz sz * VwExp cx sx cy sy cz sz - nn cx sx cy sy cz sz • 1) *
      (VwExp cx sx cy sy cz sz + (VwExp cx sx cy sy cz sz)ᵀ - (2 * cc cx cy cz) • 1)) *ᵥ
        (Pi.single 0 (1 : ℝ)) = 0 := by
  set V := VwExp cx sx cy sy cz sz
  set w : Fin 8 → ℝ :=
    (V + Vᵀ - (2 * cc cx cy cz) • 1) *ᵥ (Pi.single 0 (1 : ℝ))
  have hw : w = ![0, 2 * sx * sy * sz, 2 * cy * cz * sx, 2 * cx * cz * sy,
      2 * cx * cy * sz, 0, 0, 0] := by
    ext i
    fin_cases i <;>
    · simp [w, V, VwExp, cc, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply] <;> ring
  have hw2 : V *ᵥ (V *ᵥ w) - nn cx sx cy sy cz sz • w = 0 := by
    rw [hw]
    have hV2 : ∀ i : Fin 8, (V *ᵥ (V *ᵥ ![0, 2 * sx * sy * sz, 2 * cy * cz * sx,
        2 * cx * cz * sy, 2 * cx * cy * sz, 0, 0, 0])) i =
        nn cx sx cy sy cz sz * (![0, 2 * sx * sy * sz, 2 * cy * cz * sx,
        2 * cx * cz * sy, 2 * cx * cy * sz, 0, 0, 0] : Fin 8 → ℝ) i := by
      intro i
      fin_cases i <;>
      · simp [V, VwExp, nn, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_eq_zero]
    exact hV2 i
  rw [← Matrix.mulVec_mulVec]
  change (V * V - nn cx sx cy sy cz sz • 1) *ᵥ w = 0
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  exact hw2

/-- The constant vector `ComplexTick.v8` (and `psiScalarPlus`) is annihilated by
`(Vs² - n)(Vs + Vsᵀ - 2C)` for all real `c_a, s_a`. -/
theorem v8_annihilated (cx sx cy sy cz sz : ℝ) :
    ((Vs cx sx cy sy cz sz * Vs cx sx cy sy cz sz - nn cx sx cy sy cz sz • 1) *
      (Vs cx sx cy sy cz sz + (Vs cx sx cy sy cz sz)ᵀ - (2 * cc cx cy cz) • 1)) *ᵥ
        v8 = 0 := by
  have he0 : walshMatrixᵀ *ᵥ (Pi.single 0 (1 : ℝ)) = psiScalarPlus := by
    ext w
    simp [walshMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, walshVec, Fin.sum_univ_eight]
  have hVw : ((Vw cx sx cy sy cz sz * Vw cx sx cy sy cz sz - nn cx sx cy sy cz sz • 1) *
      (Vw cx sx cy sy cz sz + (Vw cx sx cy sy cz sz)ᵀ - (2 * cc cx cy cz) • 1)) *ᵥ
        (Pi.single 0 (1 : ℝ)) = 0 := by
    rw [Vw_eq]
    exact VwExp_annihilates_e0 cx sx cy sy cz sz
  have hconj : (Vw cx sx cy sy cz sz * Vw cx sx cy sy cz sz - nn cx sx cy sy cz sz • 1) *
      (Vw cx sx cy sy cz sz + (Vw cx sx cy sy cz sz)ᵀ - (2 * cc cx cy cz) • 1) =
      walshMatrix * ((Vs cx sx cy sy cz sz * Vs cx sx cy sy cz sz - nn cx sx cy sy cz sz • 1) *
        (Vs cx sx cy sy cz sz + (Vs cx sx cy sy cz sz)ᵀ - (2 * cc cx cy cz) • 1)) *
        walshMatrixᵀ := by
    set W := walshMatrix
    set V := Vs cx sx cy sy cz sz
    have o1 : W * Wᵀ = 1 := walshMatrix_mul_transpose
    have hV : Vw cx sx cy sy cz sz = W * V * Wᵀ := rfl
    have hVT : (Vw cx sx cy sy cz sz)ᵀ = W * Vᵀ * Wᵀ := by
      rw [hV, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    have hV2 : Vw cx sx cy sy cz sz * Vw cx sx cy sy cz sz = W * (V * V) * Wᵀ := by
      rw [hV]
      calc W * V * Wᵀ * (W * V * Wᵀ) = W * V * (Wᵀ * W) * V * Wᵀ := by
            simp only [Matrix.mul_assoc]
        _ = W * (V * V) * Wᵀ := by
            rw [walshMatrix_transpose_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hW1 : Vw cx sx cy sy cz sz * Vw cx sx cy sy cz sz - nn cx sx cy sy cz sz • 1 =
        W * (V * V - nn cx sx cy sy cz sz • 1) * Wᵀ := by
      rw [hV2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, o1]
    have hW2 : Vw cx sx cy sy cz sz + (Vw cx sx cy sy cz sz)ᵀ - (2 * cc cx cy cz) • 1 =
        W * (V + Vᵀ - (2 * cc cx cy cz) • 1) * Wᵀ := by
      rw [hVT, hV, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, o1]
    rw [hW1, hW2]
    calc W * (V * V - nn cx sx cy sy cz sz • 1) * Wᵀ * (W * (V + Vᵀ - (2 * cc cx cy cz) • 1) * Wᵀ)
        = W * (V * V - nn cx sx cy sy cz sz • 1) * (Wᵀ * W) *
            (V + Vᵀ - (2 * cc cx cy cz) • 1) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = W * ((V * V - nn cx sx cy sy cz sz • 1) * (V + Vᵀ - (2 * cc cx cy cz) • 1)) * Wᵀ := by
          rw [walshMatrix_transpose_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hconj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he0] at hVw
  have hpsi : ((Vs cx sx cy sy cz sz * Vs cx sx cy sy cz sz - nn cx sx cy sy cz sz • 1) *
      (Vs cx sx cy sy cz sz + (Vs cx sx cy sy cz sz)ᵀ - (2 * cc cx cy cz) • 1)) *ᵥ
        psiScalarPlus = 0 := by
    have := congrArg (fun x => walshMatrixᵀ *ᵥ x) hVw
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, walshMatrix_transpose_mul,
      Matrix.one_mulVec] using this
  rw [psiScalarPlus_eq_v8, Matrix.mulVec_smul, smul_eq_zero] at hpsi
  rcases hpsi with h0 | h0
  · exfalso
    have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    linarith
  · exact h0

/-- On any moving spin-one band eigenvector (`cRh Vs *ᵥ v = (-exp(-I * ω)) • v`, `|ω| < π/2`,
`ω ≠ 0`, `C = cx cy cz > 0`), `band_law` forces `cos (2ω) = pp` and `sPlus v = 0`. -/
theorem moving_minus_band_facts {cx sx cy sy cz sz ω : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1)
    (hC : 0 < cc cx cy cz) (hω_lt : |ω| < Real.pi / 2) (hω_ne : ω ≠ 0)
    (v : W8 → ℂ) (hv0 : v ≠ 0)
    (hV : cRh (Vs cx sx cy sy cz sz) *ᵥ v = (-Complex.exp (-Complex.I * ω)) • v) :
    Real.cos (2 * ω) = pp cx sx cy sy cz sz ∧ sPlus v = 0 := by
  have hcos_pos : 0 < Real.cos ω :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp hω_lt)
  have hsin_ne : Real.sin ω ≠ 0 := by
    rcases lt_or_gt_of_ne hω_ne with hneg | hpos
    · have h1 : -Real.pi < ω := by linarith [(abs_lt.mp hω_lt).1, Real.pi_pos]
      exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg h1).ne
    · have h1 : ω < Real.pi := by linarith [(abs_lt.mp hω_lt).2, Real.pi_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi hpos h1).ne'
  set φ : ℝ := Real.pi - ω
  have hexp : -Complex.exp (-Complex.I * ω) = Complex.exp (φ * Complex.I) := by
    rw [show φ * Complex.I = Real.pi * Complex.I + (-Complex.I * ω) by simp [φ]; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hV' : Physics.Matter.RightHandIsBackward.cR (Vs cx sx cy sy cz sz) *ᵥ v =
      Complex.exp (φ * Complex.I) • v := by
    change cRh (Vs cx sx cy sy cz sz) *ᵥ v = Complex.exp (φ * Complex.I) • v
    rw [← hexp]; exact hV
  have hband := band_law hx hy hz φ v hv0 hV'
  have h2ω : Real.cos (2 * ω) = pp cx sx cy sy cz sz := by
    rcases hband with h1 | h1 | h1
    · exfalso
      have h2φ : Complex.exp (2 * φ * Complex.I) = Complex.exp (-(2 * ω * Complex.I)) := by
        rw [show 2 * φ * Complex.I = 2 * Real.pi * Complex.I + -(2 * ω * Complex.I) by
          simp [φ]; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
      rw [h2φ] at h1
      have him := congrArg Complex.im h1
      simp only [Complex.exp_ofReal_mul_I_im, Complex.neg_im, neg_eq_zero,
        Real.sin_two_mul, Complex.one_im] at him
      have : 2 * Real.sin ω * Real.cos ω = 0 := by
        have hsin_neg : Real.sin (-(2 * ω)) = -Real.sin (2 * ω) := Real.sin_neg (2 * ω)
        have : Complex.im (Complex.exp (-(2 * ω * Complex.I))) = -Real.sin (2 * ω) := by
          have e : -(2 * (ω : ℂ) * Complex.I) = ((-2 * ω : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [e, Complex.exp_ofReal_mul_I_im]
          have : -2 * ω = -(2 * ω) := by ring
          rw [this, Real.sin_neg]
        rw [this] at him
        linarith [Real.sin_two_mul ω]
      rcases mul_eq_zero.mp this with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · norm_num at h3
        · exact hsin_ne h3
      · exact hcos_pos.ne' h2
    · exfalso
      have hcosφ : Real.cos φ = -Real.cos ω := by simp [φ, Real.cos_pi_sub]
      rw [hcosφ] at h1
      linarith
    · have hcos2φ : Real.cos (2 * φ) = Real.cos (2 * ω) := by
        rw [show 2 * φ = 2 * Real.pi - 2 * ω by simp [φ]; ring, Real.cos_two_pi_sub]
      rwa [hcos2φ] at h1
  refine ⟨h2ω, ?_⟩
  -- Prove `sPlus v = 0` from `v8_annihilated`
  set V := Vs cx sx cy sy cz sz
  set W := V + Vᵀ - (2 * cc cx cy cz) • (1 : Matrix W8 W8 ℝ)
  set P1 := V * V - nn cx sx cy sy cz sz • (1 : Matrix W8 W8 ℝ)
  have hVt : Eig Vᵀ (Complex.exp (-(φ * Complex.I))) v := by
    obtain ⟨_, o2⟩ := Vs_orthogonal hx hy hz
    have h1 : cRh Vᵀ *ᵥ (cRh V *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← map_mul, o2, map_one, Matrix.one_mulVec]
    have h1' : cRh Vᵀ *ᵥ (Complex.exp (φ * Complex.I) • v) = v := by
      rw [← hV']; exact h1
    rw [Matrix.mulVec_smul] at h1'
    have he : Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    unfold Eig
    calc cRh Vᵀ *ᵥ v
        = (Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I)) • (cRh Vᵀ *ᵥ v) := by
          rw [he, one_smul]
      _ = Complex.exp (-(φ * Complex.I)) • (Complex.exp (φ * Complex.I) • (cRh Vᵀ *ᵥ v)) := by
          rw [smul_smul]
      _ = Complex.exp (-(φ * Complex.I)) • v := by rw [h1']
  have hV'eig : Eig V (Complex.exp (φ * Complex.I)) v := hV'
  have hW_eig : Eig W (-2 * (Real.cos ω : ℂ) - (2 * (cc cx cy cz : ℝ) : ℂ)) v := by
    have hsum : Eig (V + Vᵀ) (Complex.exp (φ * Complex.I) + Complex.exp (-(φ * Complex.I))) v :=
      Eig_add hV'eig hVt
    have hcos_sum : Complex.exp (φ * Complex.I) + Complex.exp (-(φ * Complex.I)) =
        -2 * (Real.cos ω : ℂ) := by
      rw [show Complex.exp (φ * Complex.I) + Complex.exp (-(φ * Complex.I)) =
        2 * (Real.cos φ : ℂ) by rw [Complex.ofReal_cos, Complex.cos]; ring_nf]
      have : Real.cos φ = -Real.cos ω := by simp [φ, Real.cos_pi_sub]
      rw [this]; push_cast; ring
    rw [hcos_sum] at hsum
    have hsub := Eig_sub hsum (Eig_one (2 * cc cx cy cz) v)
    simpa [W] using hsub
  have hn1 : nn cx sx cy sy cz sz = 1 := nn_one hx hy hz
  have hP1_eig : Eig (Vᵀ * Vᵀ - 1) (Complex.exp (-(2 * φ * Complex.I)) - 1) v := by
    have hm := Eig_mul hVt hVt
    rw [← Complex.exp_add, show -(φ * Complex.I) + -(φ * Complex.I) = -(2 * φ * Complex.I) by ring] at hm
    have hs := Eig_sub hm (Eig_one' v)
    exact hs
  have hT_eig : Eig (W * (Vᵀ * Vᵀ - 1))
      ((-2 * (Real.cos ω : ℂ) - (2 * (cc cx cy cz : ℝ) : ℂ)) *
        (Complex.exp (-(2 * φ * Complex.I)) - 1)) v :=
    Eig_mul hW_eig hP1_eig
  have hW_symm : Wᵀ = W := by
    simp [W, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one, add_comm]
  have hP1_eq : P1 = V * V - 1 := by simp [P1, hn1]
  have hAnnT : (P1 * W)ᵀ = W * (Vᵀ * Vᵀ - 1) := by
    rw [Matrix.transpose_mul, hW_symm, hP1_eq, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_one]
  let v8C : W8 → ℂ := fun w => (v8 w : ℂ)
  have hv8_zero : cRh (P1 * W) *ᵥ v8C = 0 := by
    have h0 := v8_annihilated cx sx cy sy cz sz
    change (P1 * W) *ᵥ v8 = 0 at h0
    ext w
    have := congrArg (fun x : W8 → ℝ => (x w : ℂ)) h0
    simpa [v8C, cRh, Matrix.mulVec, dotProduct] using this
  have hdot : v8C ⬝ᵥ (cRh (W * (Vᵀ * Vᵀ - 1)) *ᵥ v) = 0 := by
    have h1 : v8C ⬝ᵥ (cRh (P1 * W)ᵀ *ᵥ v) =
        (cRh (P1 * W) *ᵥ v8C) ⬝ᵥ v := by
      simp only [dotProduct, Matrix.mulVec, cRh, RingHom.mapMatrix_apply, Matrix.map_apply,
        Complex.ofRealHom_eq_coe, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← hAnnT, h1, hv8_zero, zero_dotProduct]
  have hT_eig' : cRh (W * (Vᵀ * Vᵀ - 1)) *ᵥ v =
      ((-2 * (Real.cos ω : ℂ) - (2 * (cc cx cy cz : ℝ) : ℂ)) *
        (Complex.exp (-(2 * φ * Complex.I)) - 1)) • v := hT_eig
  rw [hT_eig', dotProduct_smul, smul_eq_mul] at hdot
  have hfac1 : (-2 * (Real.cos ω : ℂ) - (2 * (cc cx cy cz : ℝ) : ℂ)) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.zero_re] at hr
    norm_num at hr
    linarith
  have hfac2 : Complex.exp (-(2 * φ * Complex.I)) - 1 ≠ 0 := by
    intro h
    have h1 : Complex.exp (-(2 * φ * Complex.I)) = 1 := sub_eq_zero.mp h
    have h2φ : Complex.exp (-(2 * φ * Complex.I)) = Complex.exp (2 * ω * Complex.I) := by
      rw [show -(2 * φ * Complex.I) = -(2 * Real.pi * Complex.I) + 2 * ω * Complex.I by
        simp [φ]; ring, Complex.exp_add]
      have : Complex.exp (-(2 * Real.pi * Complex.I)) = 1 := by
        rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
      rw [this, one_mul]
    rw [h2φ] at h1
    have him := congrArg Complex.im h1
    have e : (2 * (ω : ℂ) * Complex.I) = ((2 * ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.exp_ofReal_mul_I_im, Complex.one_im, Real.sin_two_mul] at him
    have : 2 * Real.sin ω * Real.cos ω = 0 := by linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact hsin_ne h3
    · exact hcos_pos.ne' h2
  have hv8_dot : v8C ⬝ᵥ v = 0 :=
    (mul_eq_zero.mp hdot).resolve_left (mul_ne_zero hfac1 hfac2)
  unfold sPlus
  have hconv : ∀ w : W8, ((psiScalarPlus w : ℝ) : ℂ) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * v8C w := by
    intro w
    rw [psiScalarPlus_eq_v8]
    simp [v8C]
  simp only [hconv, mul_assoc, ← Finset.mul_sum]
  have hsum : (∑ w : W8, v8C w * v w) = v8C ⬝ᵥ v := rfl
  rw [hsum, hv8_dot, mul_zero]

/-! ### 3. Exact subblock identities for `VwExp` -/

/-- The lattice vector `g = (cy cz sx, cx cz sy, cx cy sz)`. -/
def gVec (cx sx cy sy cz sz : ℝ) : Fin 3 → ℝ :=
  ![cy * cz * sx, cx * cz * sy, cx * cy * sz]

/-- The 4-vector `h = (sx sy sz, cx sy sz, -cy sx sz, cz sx sy)` coupling `(1_+, F_+)` to `(1_-, F_-)`. -/
def hVec (cx sx cy sy cz sz : ℝ) : Fin 4 → ℝ :=
  ![sx * sy * sz, cx * sy * sz, -cy * sx * sz, cz * sx * sy]

/-- Common squared coupling norm `r² = cx² sy² sz² + cy² sx² sz² + cz² sx² sy² + sx² sy² sz²`. -/
def rSq (cx sx cy sy cz sz : ℝ) : ℝ :=
  cx ^ 2 * sy ^ 2 * sz ^ 2 + cy ^ 2 * sx ^ 2 * sz ^ 2 +
    cz ^ 2 * sx ^ 2 * sy ^ 2 + sx ^ 2 * sy ^ 2 * sz ^ 2

lemma rSq_nonneg (cx sx cy sy cz sz : ℝ) : 0 ≤ rSq cx sx cy sy cz sz := by
  unfold rSq; positivity

/-- Skew-symmetric `4 × 4` block `S_bot = B_bot - C • 1` on `(1_-, F_-)`. -/
def Sbot (cx sx cy sy cz sz : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -cy*cz*sx, -cx*cz*sy, -cx*cy*sz;
     cy*cz*sx, 0, cx*cy*sz, -cx*cz*sy;
     cx*cz*sy, -cx*cy*sz, 0, cy*cz*sx;
     cx*cy*sz, cx*cz*sy, -cy*cz*sx, 0]

/-- Off-diagonal coupling `K_cross` (`4 × 3`) from `F_+` into `(1_-, F_-)`. -/
def Kcross (cx sx cy sy cz sz : ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  !![-cx*sy*sz, cy*sx*sz, -cz*sx*sy;
     -sx*sy*sz, cz*sx*sy, cy*sx*sz;
     -cz*sx*sy, -sx*sy*sz, cx*sy*sz;
     -cy*sx*sz, -cx*sy*sz, -sx*sy*sz]

/-- Off-diagonal coupling `K_top` (`3 × 4`) from `(1_-, F_-)` into `F_+`. -/
def Ktop (cx sx cy sy cz sz : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  !![-cx*sy*sz, sx*sy*sz, -cz*sx*sy, -cy*sx*sz;
     cy*sx*sz, cz*sx*sy, sx*sy*sz, -cx*sy*sz;
     -cz*sx*sy, cy*sx*sz, cx*sy*sz, sx*sy*sz]

theorem Sbot_skew (cx sx cy sy cz sz : ℝ) :
    (Sbot cx sx cy sy cz sz)ᵀ = -Sbot cx sx cy sy cz sz := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Sbot]

theorem hVec_dot (cx sx cy sy cz sz : ℝ) :
    hVec cx sx cy sy cz sz ⬝ᵥ hVec cx sx cy sy cz sz = rSq cx sx cy sy cz sz := by
  simp [hVec, rSq, dotProduct, Fin.sum_univ_four]; ring

theorem Kcross_transpose_mul (cx sx cy sy cz sz : ℝ) :
    (Kcross cx sx cy sy cz sz)ᵀ * Kcross cx sx cy sy cz sz = rSq cx sx cy sy cz sz • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Kcross, rSq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_four] <;> ring

theorem Ktop_mul_transpose (cx sx cy sy cz sz : ℝ) :
    Ktop cx sx cy sy cz sz * (Ktop cx sx cy sy cz sz)ᵀ = rSq cx sx cy sy cz sz • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ktop, rSq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_four] <;> ring

/-- The `4`-component vector `u = (s_-, F_-) : Fin 4 → ℂ` of a link state `ψ : W8 → ℂ`. -/
def uVec (ψ : W8 → ℂ) : Fin 4 → ℂ :=
  ![sMinus ψ, antiVec ψ 0, antiVec ψ 1, antiVec ψ 2]

/-- Complex lift of a real vector. -/
def ofR {n : Type*} (x : n → ℝ) : n → ℂ := fun i => (x i : ℂ)

/-- Complex lift of a real matrix. -/
def cMat {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℂ := M.map Complex.ofRealHom

theorem walsh_eig_equations {cx sx cy sy cz sz : ℝ} {lam : ℂ} {v : W8 → ℂ}
    (hs0 : sPlus v = 0)
    (hV : cRh (Vs cx sx cy sy cz sz) *ᵥ v = lam • v) :
    (ofR (gVec cx sx cy sy cz sz) ⬝ᵥ threeVec v +
        ofR (hVec cx sx cy sy cz sz) ⬝ᵥ uVec v = 0) ∧
    ((cMat (Sbot cx sx cy sy cz sz) + ((cc cx cy cz : ℝ) : ℂ) • 1 - lam • 1) *ᵥ uVec v =
        -(cMat (Kcross cx sx cy sy cz sz) *ᵥ threeVec v)) ∧
    ((lam + (cc cx cy cz : ℝ)) • threeVec v =
        cross (ofR (gVec cx sx cy sy cz sz)) (threeVec v) +
          cMat (Ktop cx sx cy sy cz sz) *ᵥ uVec v) := by
  have hVw : cR8 (Vw cx sx cy sy cz sz) *ᵥ walshCoords v = lam • walshCoords v := by
    rw [cR8_Vw_mulVec, hV]
    unfold walshCoords
    rw [Matrix.mulVec_smul]
  rw [Vw_eq] at hVw
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := walshCoords_apply v
  have h0 := congrFun hVw 0
  have h1 := congrFun hVw 1
  have h2 := congrFun hVw 2
  have h3 := congrFun hVw 3
  have h4 := congrFun hVw 4
  have h5 := congrFun hVw 5
  have h6 := congrFun hVw 6
  have h7 := congrFun hVw 7
  simp only [cR8, VwExp, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Pi.smul_apply,
    smul_eq_mul, Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.of_apply,
    w0, w1, w2, w3, w4, w5, w6, w7, hs0] at h0 h1 h2 h3 h4 h5 h6 h7
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨?_, ?_, ?_⟩
  · simp only [dotProduct, ofR, gVec, hVec, uVec, Fin.sum_univ_three, Fin.sum_univ_four]
    push_cast
    linear_combination h0
  · ext i
    fin_cases i <;>
      simp only [cMat, Sbot, Kcross, uVec, cc, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_four, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Matrix.of_apply, mul_one, mul_zero, add_zero, zero_add] <;>
      push_cast
    · linear_combination h1
    · linear_combination h5
    · linear_combination h6
    · linear_combination h7
  · ext a
    fin_cases a <;>
      simp only [cross, ofR, gVec, cMat, Ktop, uVec, cc, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.map_apply,
        Complex.ofRealHom_eq_coe, Matrix.of_apply] <;>
      push_cast
    · linear_combination -h2
    · linear_combination -h3
    · linear_combination -h4

/-! ### 4. Elementary trigonometric and norm bounds -/

lemma abs_sin_sub_self_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rcases le_total 0 x with hx | hx
  · have hx3 : 0 ≤ x ^ 3 / 6 := by positivity
    rw [abs_of_nonneg hx, abs_le]
    constructor
    · linarith [Real.sin_ge_sub_cube hx]
    · linarith [Real.sin_le hx]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have hnx3 : 0 ≤ (-x) ^ 3 / 6 := by positivity
    rw [abs_of_nonpos hx, abs_le]
    have h1 := Real.sin_ge_sub_cube hnx
    have h2 := Real.sin_le hnx
    rw [Real.sin_neg] at h1 h2
    constructor <;> linarith

lemma one_sub_cos_le (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

lemma one_sub_prod3_cos_le (a b c : ℝ) :
    1 - Real.cos a * Real.cos b * Real.cos c ≤ (a ^ 2 + b ^ 2 + c ^ 2) / 2 := by
  have ha1 : |Real.cos a| ≤ 1 := Real.abs_cos_le_one a
  have hb1 : |Real.cos b| ≤ 1 := Real.abs_cos_le_one b
  have h1 : 1 - Real.cos a ≤ a ^ 2 / 2 := one_sub_cos_le a
  have h2 : 1 - Real.cos b ≤ b ^ 2 / 2 := one_sub_cos_le b
  have h3 : 1 - Real.cos c ≤ c ^ 2 / 2 := one_sub_cos_le c
  have h2pos : 0 ≤ 1 - Real.cos b := sub_nonneg.mpr (Real.cos_le_one b)
  have h3pos : 0 ≤ 1 - Real.cos c := sub_nonneg.mpr (Real.cos_le_one c)
  have hA : Real.cos a * (1 - Real.cos b) ≤ 1 - Real.cos b :=
    mul_le_of_le_one_left h2pos (Real.cos_le_one a)
  have hB : Real.cos a * Real.cos b * (1 - Real.cos c) ≤ 1 - Real.cos c := by
    have hab : Real.cos a * Real.cos b ≤ 1 := by
      calc Real.cos a * Real.cos b ≤ |Real.cos a * Real.cos b| := le_abs_self _
        _ = |Real.cos a| * |Real.cos b| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul ha1 hb1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact mul_le_of_le_one_left h3pos hab
  have id : 1 - Real.cos a * Real.cos b * Real.cos c =
      (1 - Real.cos a) + Real.cos a * (1 - Real.cos b) +
        Real.cos a * Real.cos b * (1 - Real.cos c) := by ring
  linarith

lemma sum_sq_k_bounds {k : Fin 3 → ℝ} (hk : ∀ a : Fin 3, |k a| ≤ 1) :
    let k2 := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2
    k2 ≤ 3 ∧
    Real.sqrt k2 ≤ 2 ∧
    Real.sin (k 0 / 2) ^ 2 + Real.sin (k 1 / 2) ^ 2 + Real.sin (k 2 / 2) ^ 2 ≤ k2 / 4 := by
  have hk2 : ∀ a : Fin 3, k a ^ 2 ≤ 1 := fun a => by
    rw [← sq_abs (k a)]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hk a) 2
  have hs : ∀ a : Fin 3, Real.sin (k a / 2) ^ 2 ≤ k a ^ 2 / 4 := fun a => by
    have hsin : |Real.sin (k a / 2)| ≤ |k a / 2| := Real.abs_sin_le_abs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs, sq_abs] at hsq
    linarith
  have hk2_le3 : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 ≤ 3 := by
    linarith [hk2 0, hk2 1, hk2 2]
  have hsqrt : Real.sqrt (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) ≤ 2 := by
    calc Real.sqrt (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) ≤ Real.sqrt 4 :=
          Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by norm_num
  exact ⟨hk2_le3, hsqrt, by linarith [hs 0, hs 1, hs 2]⟩

lemma rSq_le {k : Fin 3 → ℝ} :
    let sx := Real.sin (k 0 / 2)
    let sy := Real.sin (k 1 / 2)
    let sz := Real.sin (k 2 / 2)
    let cx := Real.cos (k 0 / 2)
    let cy := Real.cos (k 1 / 2)
    let cz := Real.cos (k 2 / 2)
    let k2 := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2
    rSq cx sx cy sy cz sz ≤ k2 ^ 2 / 48 := by
  intro sx sy sz cx cy cz k2
  have hx : cx ^ 2 = 1 - sx ^ 2 := by linarith [Real.sin_sq_add_cos_sq (k 0 / 2)]
  have hy : cy ^ 2 = 1 - sy ^ 2 := by linarith [Real.sin_sq_add_cos_sq (k 1 / 2)]
  have hz : cz ^ 2 = 1 - sz ^ 2 := by linarith [Real.sin_sq_add_cos_sq (k 2 / 2)]
  have hr : rSq cx sx cy sy cz sz =
      sx ^ 2 * sy ^ 2 + sy ^ 2 * sz ^ 2 + sz ^ 2 * sx ^ 2 - 2 * sx ^ 2 * sy ^ 2 * sz ^ 2 := by
    unfold rSq; rw [hx, hy, hz]; ring
  have hprod : 3 * (sx ^ 2 * sy ^ 2 + sy ^ 2 * sz ^ 2 + sz ^ 2 * sx ^ 2) ≤
      (sx ^ 2 + sy ^ 2 + sz ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (sx ^ 2 - sy ^ 2), sq_nonneg (sy ^ 2 - sz ^ 2),
      sq_nonneg (sz ^ 2 - sx ^ 2)]
  have hneg : 0 ≤ 2 * sx ^ 2 * sy ^ 2 * sz ^ 2 := by positivity
  have hs : ∀ a : Fin 3, Real.sin (k a / 2) ^ 2 ≤ k a ^ 2 / 4 := fun a => by
    have hsin : |Real.sin (k a / 2)| ≤ |k a / 2| := Real.abs_sin_le_abs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs, sq_abs] at hsq
    linarith
  have hsum : sx ^ 2 + sy ^ 2 + sz ^ 2 ≤ k2 / 4 := by
    simp only [sx, sy, sz, k2]; linarith [hs 0, hs 1, hs 2]
  have hsum_nonneg : 0 ≤ sx ^ 2 + sy ^ 2 + sz ^ 2 := by positivity
  have hsum_sq : (sx ^ 2 + sy ^ 2 + sz ^ 2) ^ 2 ≤ (k2 / 4) ^ 2 :=
    pow_le_pow_left₀ hsum_nonneg hsum 2
  rw [hr]
  nlinarith

lemma gVec_sub_half_k_sq_le (k : Fin 3 → ℝ) :
    let sx := Real.sin (k 0 / 2)
    let sy := Real.sin (k 1 / 2)
    let sz := Real.sin (k 2 / 2)
    let cx := Real.cos (k 0 / 2)
    let cy := Real.cos (k 1 / 2)
    let cz := Real.cos (k 2 / 2)
    let k2 := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2
    let g := gVec cx sx cy sy cz sz
    (g 0 - k 0 / 2) ^ 2 + (g 1 - k 1 / 2) ^ 2 + (g 2 - k 2 / 2) ^ 2 ≤ k2 ^ 3 / 256 := by
  intro sx sy sz cx cy cz k2 g
  have hcomp : ∀ a b c : ℝ,
      |Real.cos (b / 2) * Real.cos (c / 2) * Real.sin (a / 2) - a / 2| ≤
        |a| * (a ^ 2 + b ^ 2 + c ^ 2) / 16 := fun a b c => by
    have hsin : |Real.sin (a / 2) - a / 2| ≤ |a / 2| ^ 3 / 6 := abs_sin_sub_self_le (a / 2)
    have hsin2 : |Real.sin (a / 2)| ≤ |a / 2| := Real.abs_sin_le_abs
    have hcos_prod : |1 - Real.cos (b / 2) * Real.cos (c / 2)| ≤ (b ^ 2 + c ^ 2) / 8 := by
      have hb1 : 1 - Real.cos (b / 2) ≤ (b / 2) ^ 2 / 2 := one_sub_cos_le (b / 2)
      have hc1 : 1 - Real.cos (c / 2) ≤ (c / 2) ^ 2 / 2 := one_sub_cos_le (c / 2)
      have hbpos : 0 ≤ 1 - Real.cos (b / 2) := sub_nonneg.mpr (Real.cos_le_one _)
      have hcpos : 0 ≤ 1 - Real.cos (c / 2) := sub_nonneg.mpr (Real.cos_le_one _)
      have hbc : 1 - Real.cos (b / 2) * Real.cos (c / 2) =
          (1 - Real.cos (b / 2)) * Real.cos (c / 2) + (1 - Real.cos (c / 2)) := by ring
      have hup : 1 - Real.cos (b / 2) * Real.cos (c / 2) ≤ (b ^ 2 + c ^ 2) / 8 := by
        have h1 : (1 - Real.cos (b / 2)) * Real.cos (c / 2) ≤ 1 - Real.cos (b / 2) :=
          mul_le_of_le_one_right hbpos (Real.cos_le_one _)
        rw [hbc]; linarith
      have hlo : 0 ≤ 1 - Real.cos (b / 2) * Real.cos (c / 2) := by
        have hle1 : |Real.cos (b / 2) * Real.cos (c / 2)| ≤ 1 := by
          rw [abs_mul]
          simpa using mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            (abs_nonneg _) zero_le_one
        linarith [(abs_le.mp hle1).2]
      rw [abs_of_nonneg hlo]; exact hup
    have hid : Real.cos (b / 2) * Real.cos (c / 2) * Real.sin (a / 2) - a / 2 =
        (Real.sin (a / 2) - a / 2) - Real.sin (a / 2) * (1 - Real.cos (b / 2) * Real.cos (c / 2)) := by
      ring
    rw [hid]
    have htri := abs_sub (Real.sin (a / 2) - a / 2)
      (Real.sin (a / 2) * (1 - Real.cos (b / 2) * Real.cos (c / 2)))
    rw [abs_mul] at htri
    have hmul : |Real.sin (a / 2)| * |1 - Real.cos (b / 2) * Real.cos (c / 2)| ≤
        |a / 2| * ((b ^ 2 + c ^ 2) / 8) :=
      mul_le_mul hsin2 hcos_prod (abs_nonneg _) (abs_nonneg _)
    have hcube : |a / 2| ^ 3 / 6 = |a| ^ 3 / 48 := by
      rw [abs_div, abs_two]; ring
    have hhalf : |a / 2| * ((b ^ 2 + c ^ 2) / 8) = |a| * (b ^ 2 + c ^ 2) / 16 := by
      rw [abs_div, abs_two]; ring
    have ha3 : |a| ^ 3 / 48 = |a| * a ^ 2 / 48 := by
      rw [show |a| ^ 3 = |a| * |a| ^ 2 by ring, sq_abs]
    have h16 : |a| * a ^ 2 / 48 + |a| * (b ^ 2 + c ^ 2) / 16 ≤ |a| * (a ^ 2 + b ^ 2 + c ^ 2) / 16 := by
      have ha_nonneg : 0 ≤ |a| := abs_nonneg a
      have ha2_nonneg : 0 ≤ a ^ 2 := sq_nonneg a
      nlinarith
    linarith
  have h0 : (g 0 - k 0 / 2) ^ 2 ≤ k 0 ^ 2 * k2 ^ 2 / 256 := by
    have hb := hcomp (k 0) (k 1) (k 2)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hsq
    have e : g 0 - k 0 / 2 = Real.cos (k 1 / 2) * Real.cos (k 2 / 2) * Real.sin (k 0 / 2) - k 0 / 2 := by
      simp [g, gVec, cx, cy, cz, sx, sy, sz]
    rw [e]
    calc (Real.cos (k 1 / 2) * Real.cos (k 2 / 2) * Real.sin (k 0 / 2) - k 0 / 2) ^ 2
        ≤ (|k 0| * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) / 16) ^ 2 := hsq
      _ = k 0 ^ 2 * k2 ^ 2 / 256 := by
          rw [div_pow, mul_pow, sq_abs]; simp [k2]; ring
  have h1 : (g 1 - k 1 / 2) ^ 2 ≤ k 1 ^ 2 * k2 ^ 2 / 256 := by
    have hb := hcomp (k 1) (k 0) (k 2)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hsq
    have e : g 1 - k 1 / 2 = Real.cos (k 0 / 2) * Real.cos (k 2 / 2) * Real.sin (k 1 / 2) - k 1 / 2 := by
      simp [g, gVec, cx, cy, cz, sx, sy, sz]
    rw [e]
    calc (Real.cos (k 0 / 2) * Real.cos (k 2 / 2) * Real.sin (k 1 / 2) - k 1 / 2) ^ 2
        ≤ (|k 1| * (k 1 ^ 2 + k 0 ^ 2 + k 2 ^ 2) / 16) ^ 2 := hsq
      _ = k 1 ^ 2 * k2 ^ 2 / 256 := by
          rw [div_pow, mul_pow, sq_abs]; simp [k2]; ring
  have h2 : (g 2 - k 2 / 2) ^ 2 ≤ k 2 ^ 2 * k2 ^ 2 / 256 := by
    have hb := hcomp (k 2) (k 0) (k 1)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hsq
    have e : g 2 - k 2 / 2 = Real.cos (k 0 / 2) * Real.cos (k 1 / 2) * Real.sin (k 2 / 2) - k 2 / 2 := by
      simp [g, gVec, cx, cy, cz, sx, sy, sz]
    rw [e]
    calc (Real.cos (k 0 / 2) * Real.cos (k 1 / 2) * Real.sin (k 2 / 2) - k 2 / 2) ^ 2
        ≤ (|k 2| * (k 2 ^ 2 + k 0 ^ 2 + k 1 ^ 2) / 16) ^ 2 := hsq
      _ = k 2 ^ 2 * k2 ^ 2 / 256 := by
          rw [div_pow, mul_pow, sq_abs]; simp [k2]; ring
  have hsum : k 0 ^ 2 * k2 ^ 2 / 256 + k 1 ^ 2 * k2 ^ 2 / 256 + k 2 ^ 2 * k2 ^ 2 / 256 =
      k2 ^ 3 / 256 := by simp [k2]; ring
  linarith

lemma half_angle_C_pos {k : Fin 3 → ℝ} (hk : ∀ a : Fin 3, |k a| ≤ 1) :
    let cx := Real.cos (k 0 / 2)
    let cy := Real.cos (k 1 / 2)
    let cz := Real.cos (k 2 / 2)
    7 / 8 ≤ cx ∧ 7 / 8 ≤ cy ∧ 7 / 8 ≤ cz ∧ 1 / 2 ≤ cc cx cy cz := by
  intro cx cy cz
  have hbound : ∀ a : Fin 3, 7 / 8 ≤ Real.cos (k a / 2) := fun a => by
    have ha : (k a / 2) ^ 2 ≤ 1 / 4 := by
      have : |k a| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hk a) 2
      rw [sq_abs] at this
      linarith
    linarith [one_sub_cos_le (k a / 2)]
  have hx := hbound 0
  have hy := hbound 1
  have hz := hbound 2
  have hC : 1 / 2 ≤ cc cx cy cz := by
    unfold cc
    have hxy : 49 / 64 ≤ cx * cy := by nlinarith
    have hxyz : 343 / 512 ≤ cx * cy * cz := by nlinarith
    linarith
  exact ⟨hx, hy, hz, hC⟩

lemma dispersion_bounds {k : Fin 3 → ℝ} (hk : ∀ a : Fin 3, |k a| ≤ 1)
    {ω : ℝ} (hω_lt : |ω| < Real.pi / 2)
    (hcos2 : Real.cos (2 * ω) =
      pp (Real.cos (k 0 / 2)) (Real.sin (k 0 / 2)) (Real.cos (k 1 / 2)) (Real.sin (k 1 / 2))
        (Real.cos (k 2 / 2)) (Real.sin (k 2 / 2))) :
    let k2 := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2
    let kNorm := Real.sqrt k2
    let cx := Real.cos (k 0 / 2)
    let cy := Real.cos (k 1 / 2)
    let cz := Real.cos (k 2 / 2)
    let C := cc cx cy cz
    1 ≤ C + Real.cos ω ∧
    |Real.cos ω - C| ≤ k2 ^ 2 / 48 ∧
    |ω| ≤ kNorm := by
  intro k2 kNorm cx cy cz C
  set sx := Real.sin (k 0 / 2)
  set sy := Real.sin (k 1 / 2)
  set sz := Real.sin (k 2 / 2)
  have hcos_pos : 0 < Real.cos ω := Real.cos_pos_of_mem_Ioo (abs_lt.mp hω_lt)
  obtain ⟨_, _, _, hC⟩ := half_angle_C_pos hk
  -- `pp = cos(k 0) * cos(k 1) * cos(k 2)`
  have hpp : pp cx sx cy sy cz sz = Real.cos (k 0) * Real.cos (k 1) * Real.cos (k 2) := by
    have e : ∀ x : ℝ, Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 = Real.cos x := fun x => by
      have h1 := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h1
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    simp only [pp, ← sq, cx, cy, cz, sx, sy, sz, e]
  rw [hpp] at hcos2
  -- Lower bound on `cos ω`: `cos(k a) ≥ 1/2`, so `cos(2ω) ≥ 1/8`, `cos²ω ≥ 9/16`, `cos ω ≥ 3/4`.
  have hcos_k : ∀ a : Fin 3, 1 / 2 ≤ Real.cos (k a) := fun a => by
    have : k a ^ 2 ≤ 1 := by
      rw [← sq_abs (k a)]
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hk a) 2
    linarith [one_sub_cos_le (k a)]
  have hcos2_ge : 1 / 8 ≤ Real.cos (2 * ω) := by
    rw [hcos2]
    have h0 := hcos_k 0
    have h1 := hcos_k 1
    have h2 := hcos_k 2
    have h01 : 1 / 4 ≤ Real.cos (k 0) * Real.cos (k 1) := by nlinarith
    nlinarith
  have hcos_sq_ge : 9 / 16 ≤ Real.cos ω ^ 2 := by
    have : Real.cos (2 * ω) = 2 * Real.cos ω ^ 2 - 1 := Real.cos_two_mul ω
    linarith
  have hcos_ge : 3 / 4 ≤ Real.cos ω := by
    nlinarith [sq_nonneg (Real.cos ω - 3 / 4)]
  have hsum_ge : 1 ≤ C + Real.cos ω := by linarith
  -- `cos² ω - C² = sx² sy² + sy² sz² + sz² sx² - 3 sx² sy² sz²`
  have hdiff_sq : Real.cos ω ^ 2 - C ^ 2 =
      sx ^ 2 * sy ^ 2 + sy ^ 2 * sz ^ 2 + sz ^ 2 * sx ^ 2 - 3 * sx ^ 2 * sy ^ 2 * sz ^ 2 := by
    have hcos_w : Real.cos ω ^ 2 = (1 + Real.cos (2 * ω)) / 2 := by
      linarith [Real.cos_two_mul ω]
    have e0 : Real.cos (k 0) = 1 - 2 * sx ^ 2 := by
      have := Real.cos_two_mul (k 0 / 2)
      rw [show 2 * (k 0 / 2) = k 0 by ring] at this
      simp only [sx]; linarith [Real.sin_sq_add_cos_sq (k 0 / 2)]
    have e1 : Real.cos (k 1) = 1 - 2 * sy ^ 2 := by
      have := Real.cos_two_mul (k 1 / 2)
      rw [show 2 * (k 1 / 2) = k 1 by ring] at this
      simp only [sy]; linarith [Real.sin_sq_add_cos_sq (k 1 / 2)]
    have e2 : Real.cos (k 2) = 1 - 2 * sz ^ 2 := by
      have := Real.cos_two_mul (k 2 / 2)
      rw [show 2 * (k 2 / 2) = k 2 by ring] at this
      simp only [sz]; linarith [Real.sin_sq_add_cos_sq (k 2 / 2)]
    have hc0 : cx ^ 2 = 1 - sx ^ 2 := by linarith [Real.sin_sq_add_cos_sq (k 0 / 2)]
    have hc1 : cy ^ 2 = 1 - sy ^ 2 := by linarith [Real.sin_sq_add_cos_sq (k 1 / 2)]
    have hc2 : cz ^ 2 = 1 - sz ^ 2 := by linarith [Real.sin_sq_add_cos_sq (k 2 / 2)]
    rw [hcos_w, hcos2, e0, e1, e2]
    simp only [C, cc]
    rw [show (cx * cy * cz) ^ 2 = cx ^ 2 * cy ^ 2 * cz ^ 2 by ring, hc0, hc1, hc2]
    ring
  have hdiff_nonneg : 0 ≤ Real.cos ω ^ 2 - C ^ 2 := by
    rw [hdiff_sq]
    have hx1 : 0 ≤ 1 - sx ^ 2 := sub_nonneg.mpr (Real.sin_sq_le_one _)
    have hy1 : 0 ≤ 1 - sy ^ 2 := sub_nonneg.mpr (Real.sin_sq_le_one _)
    have hz1 : 0 ≤ 1 - sz ^ 2 := sub_nonneg.mpr (Real.sin_sq_le_one _)
    have hsx : 0 ≤ sx ^ 2 := sq_nonneg _
    have hsy : 0 ≤ sy ^ 2 := sq_nonneg _
    have hsz : 0 ≤ sz ^ 2 := sq_nonneg _
    have hid : sx ^ 2 * sy ^ 2 + sy ^ 2 * sz ^ 2 + sz ^ 2 * sx ^ 2 - 3 * sx ^ 2 * sy ^ 2 * sz ^ 2 =
        sx ^ 2 * sy ^ 2 * (1 - sz ^ 2) + sy ^ 2 * sz ^ 2 * (1 - sx ^ 2) +
          sz ^ 2 * sx ^ 2 * (1 - sy ^ 2) := by ring
    rw [hid]
    positivity
  have hdiff_le : Real.cos ω ^ 2 - C ^ 2 ≤ k2 ^ 2 / 48 := by
    rw [hdiff_sq]
    have hr := rSq_le (k := k)
    have hx : cx ^ 2 = 1 - sx ^ 2 := by linarith [Real.sin_sq_add_cos_sq (k 0 / 2)]
    have hy : cy ^ 2 = 1 - sy ^ 2 := by linarith [Real.sin_sq_add_cos_sq (k 1 / 2)]
    have hz : cz ^ 2 = 1 - sz ^ 2 := by linarith [Real.sin_sq_add_cos_sq (k 2 / 2)]
    have hr_eq : rSq cx sx cy sy cz sz =
        sx ^ 2 * sy ^ 2 + sy ^ 2 * sz ^ 2 + sz ^ 2 * sx ^ 2 - 2 * sx ^ 2 * sy ^ 2 * sz ^ 2 := by
      unfold rSq; rw [hx, hy, hz]; ring
    have hpos : 0 ≤ sx ^ 2 * sy ^ 2 * sz ^ 2 := by positivity
    linarith
  have hcos_sub_C : |Real.cos ω - C| ≤ k2 ^ 2 / 48 := by
    have hdiv : Real.cos ω ^ 2 - C ^ 2 = (Real.cos ω - C) * (Real.cos ω + C) := by ring
    have hnonneg : 0 ≤ Real.cos ω - C := by nlinarith
    have hpos_sum : 0 < Real.cos ω + C := by linarith
    have hle : |Real.cos ω - C| * (Real.cos ω + C) = |Real.cos ω ^ 2 - C ^ 2| := by
      rw [hdiv, abs_mul, abs_of_nonneg hnonneg, abs_of_pos hpos_sum]
    have hle1 : |Real.cos ω - C| ≤ |Real.cos ω ^ 2 - C ^ 2| := by
      nlinarith [abs_nonneg (Real.cos ω - C)]
    rw [abs_of_nonneg hdiff_nonneg] at hle1
    linarith
  -- `|ω| ≤ kNorm`: `2 sin² ω = 1 - cos(2ω) ≤ k2 / 2`, so `|sin ω| ≤ kNorm / 2`;
  -- and `(2 / π) |ω| ≤ |sin ω|` gives `|ω| ≤ (π / 4) kNorm ≤ kNorm`.
  have hsin_sq : Real.sin ω ^ 2 ≤ k2 / 4 := by
    have h1 : 2 * Real.sin ω ^ 2 = 1 - Real.cos (2 * ω) := by
      linarith [Real.cos_two_mul ω, Real.sin_sq_add_cos_sq ω]
    have h2 := one_sub_prod3_cos_le (k 0) (k 1) (k 2)
    rw [← hcos2] at h2
    linarith
  have hsin_abs : |Real.sin ω| ≤ kNorm / 2 := by
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt (Real.sin ω ^ 2) ≤ Real.sqrt (k2 / 4) := Real.sqrt_le_sqrt hsin_sq
      _ = kNorm / 2 := by
          rw [Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by norm_num]
  have hjordan : 2 / Real.pi * |ω| ≤ |Real.sin ω| := by
    rcases le_total 0 ω with h0 | h0
    · rw [abs_of_nonneg h0]
      exact (Real.mul_le_sin h0 (abs_lt.mp hω_lt).2.le).trans (le_abs_self _)
    · rw [abs_of_nonpos h0]
      have hn : 0 ≤ -ω := neg_nonneg.mpr h0
      have hn' : -ω ≤ Real.pi / 2 := by linarith [(abs_lt.mp hω_lt).1]
      have hj := Real.mul_le_sin hn hn'
      rw [Real.sin_neg] at hj
      exact hj.trans (neg_le_abs _)
  have hω_le : |ω| ≤ kNorm := by
    have hpi : Real.pi / 4 ≤ 1 := by linarith [Real.pi_le_four]
    have h1 : |ω| ≤ Real.pi / 2 * |Real.sin ω| := by
      have hpos : 0 < 2 / Real.pi := by positivity
      calc |ω| = (Real.pi / 2) * (2 / Real.pi * |ω|) := by field_simp
        _ ≤ (Real.pi / 2) * |Real.sin ω| := by gcongr
    have h2 : Real.pi / 2 * |Real.sin ω| ≤ Real.pi / 4 * kNorm := by
      nlinarith [Real.pi_pos]
    have h3 : Real.pi / 4 * kNorm ≤ 1 * kNorm := by
      gcongr
    linarith
  exact ⟨hsum_ge, hcos_sub_C, hω_le⟩

/-! ### 5. Cauchy–Schwarz, skew-orthogonality, and momentum-space Maxwell bounds -/

lemma normSq_threeVec_def (F : Fin 3 → ℂ) :
    ‖F 0‖ ^ 2 + ‖F 1‖ ^ 2 + ‖F 2‖ ^ 2 =
      ((F 0).re ^ 2 + (F 1).re ^ 2 + (F 2).re ^ 2) +
      ((F 0).im ^ 2 + (F 1).im ^ 2 + (F 2).im ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply]; ring

lemma cauchy_schwarz_4 (a : Fin 4 → ℝ) (u : Fin 4 → ℂ) :
    ‖∑ i : Fin 4, (a i : ℂ) * u i‖ ^ 2 ≤
      (∑ i : Fin 4, a i ^ 2) * (∑ i : Fin 4, ‖u i‖ ^ 2) := by
  have htri : ‖∑ i : Fin 4, (a i : ℂ) * u i‖ ≤ ∑ i : Fin 4, |a i| * ‖u i‖ := by
    calc ‖∑ i : Fin 4, (a i : ℂ) * u i‖
        ≤ ∑ i : Fin 4, ‖(a i : ℂ) * u i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 4, |a i| * ‖u i‖ := by simp [Complex.norm_real]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
    (fun i => |a i|) (fun i => ‖u i‖)
  have hsq : ‖∑ i : Fin 4, (a i : ℂ) * u i‖ ^ 2 ≤ (∑ i : Fin 4, |a i| * ‖u i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  simpa [sq_abs] using hsq.trans hcs

lemma cauchy_schwarz_3 (a : Fin 3 → ℝ) (u : Fin 3 → ℂ) :
    ‖∑ i : Fin 3, (a i : ℂ) * u i‖ ^ 2 ≤
      (∑ i : Fin 3, a i ^ 2) * (∑ i : Fin 3, ‖u i‖ ^ 2) := by
  have htri : ‖∑ i : Fin 3, (a i : ℂ) * u i‖ ≤ ∑ i : Fin 3, |a i| * ‖u i‖ := by
    calc ‖∑ i : Fin 3, (a i : ℂ) * u i‖
        ≤ ∑ i : Fin 3, ‖(a i : ℂ) * u i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 3, |a i| * ‖u i‖ := by simp [Complex.norm_real]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (fun i => |a i|) (fun i => ‖u i‖)
  have hsq : ‖∑ i : Fin 3, (a i : ℂ) * u i‖ ^ 2 ≤ (∑ i : Fin 3, |a i| * ‖u i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  simpa [sq_abs] using hsq.trans hcs

lemma cauchy_schwarz_complex_4 (a u : Fin 4 → ℂ) :
    ‖∑ i : Fin 4, star (u i) * a i‖ ^ 2 ≤
      (∑ i : Fin 4, ‖u i‖ ^ 2) * (∑ i : Fin 4, ‖a i‖ ^ 2) := by
  have htri : ‖∑ i : Fin 4, star (u i) * a i‖ ≤ ∑ i : Fin 4, ‖u i‖ * ‖a i‖ := by
    calc ‖∑ i : Fin 4, star (u i) * a i‖
        ≤ ∑ i : Fin 4, ‖star (u i) * a i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 4, ‖u i‖ * ‖a i‖ := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
    (fun i => ‖u i‖) (fun i => ‖a i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

lemma skew_re_dot_zero (S : Matrix (Fin 4) (Fin 4) ℝ) (hS : Sᵀ = -S) (u : Fin 4 → ℂ) :
    (∑ i : Fin 4, star (u i) * (cMat S *ᵥ u) i).re = 0 := by
  have hconj : star (∑ i : Fin 4, star (u i) * (cMat S *ᵥ u) i) =
      -(∑ i : Fin 4, star (u i) * (cMat S *ᵥ u) i) := by
    simp only [star_sum, star_mul, star_neg, Matrix.mulVec, dotProduct, cMat,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : S j i = -S i j := by
      have := congrArg (fun M => M i j) hS
      simpa [Matrix.transpose_apply] using this
    rw [hij]
    push_cast; ring
  have hr : (star (∑ i : Fin 4, star (u i) * (cMat S *ᵥ u) i)).re =
      (∑ i : Fin 4, star (u i) * (cMat S *ᵥ u) i).re := by simp [Complex.star_def]
  rw [hconj, Complex.neg_re] at hr
  linarith

lemma cross_norm_sq_le (a : Fin 3 → ℝ) (F : Fin 3 → ℂ) :
    (∑ i : Fin 3, ‖cross (ofR a) F i‖ ^ 2) ≤
      (∑ i : Fin 3, a i ^ 2) * (∑ i : Fin 3, ‖F i‖ ^ 2) := by
  have h0 : ‖cross (ofR a) F 0‖ ^ 2 =
      ((a 1 * (F 2).re - a 2 * (F 1).re) ^ 2 + (a 1 * (F 2).im - a 2 * (F 1).im) ^ 2) := by
    simp [cross, ofR, Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 : ‖cross (ofR a) F 1‖ ^ 2 =
      ((a 2 * (F 0).re - a 0 * (F 2).re) ^ 2 + (a 2 * (F 0).im - a 0 * (F 2).im) ^ 2) := by
    simp [cross, ofR, Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : ‖cross (ofR a) F 2‖ ^ 2 =
      ((a 0 * (F 1).re - a 1 * (F 0).re) ^ 2 + (a 0 * (F 1).im - a 1 * (F 0).im) ^ 2) := by
    simp [cross, ofR, Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [Fin.sum_univ_three]
  rw [h0, h1, h2]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (a 0 * (F 0).re + a 1 * (F 1).re + a 2 * (F 2).re),
    sq_nonneg (a 0 * (F 0).im + a 1 * (F 1).im + a 2 * (F 2).im)]

lemma real_matrix_mulVec_norm_sq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (r : ℝ) (hM : Mᵀ * M = r • 1) (x : n → ℂ) :
    ∑ i : m, ‖(cMat M *ᵥ x) i‖ ^ 2 = r * ∑ j : n, ‖x j‖ ^ 2 := by
  have h1 : ∀ j : m, ‖(cMat M *ᵥ x) j‖ ^ 2 = (star ((cMat M *ᵥ x) j) * (cMat M *ᵥ x) j).re := by
    intro j
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h2 : ∀ j : n, ‖x j‖ ^ 2 = (star (x j) * x j).re := by
    intro j
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [h1, h2, ← Complex.re_sum]
  have hsum : ∑ i : m, star ((cMat M *ᵥ x) i) * (cMat M *ᵥ x) i =
      (r : ℂ) * ∑ j : n, star (x j) * x j := by
    have hMM : (cMat M)ᵀ * cMat M = (r : ℂ) • 1 := by
      ext i j
      have := congrArg (fun A => (A i j : ℂ)) hM
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul] at this
      simpa [cMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, apply_ite] using this
    have hstar : ∀ i : m, star ((cMat M *ᵥ x) i) = ((star x) ᵥ* (cMat M)ᵀ) i := by
      intro i
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, cMat, Matrix.map_apply,
        Complex.ofRealHom_eq_coe, Matrix.transpose_apply, star_sum, star_mul, Pi.star_apply,
        Complex.star_def, Complex.conj_ofReal]
    calc ∑ i : m, star ((cMat M *ᵥ x) i) * (cMat M *ᵥ x) i
        = (star x ᵥ* (cMat M)ᵀ) ⬝ᵥ (cMat M *ᵥ x) := by
          simp only [dotProduct, hstar]
      _ = star x ⬝ᵥ (((cMat M)ᵀ * cMat M) *ᵥ x) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
      _ = (r : ℂ) * ∑ j : n, star (x j) * x j := by
          rw [hMM, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]; rfl
  rw [hsum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma real_matrix_mulVec_norm_sq_T {m n : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (r : ℝ) (hM : M * Mᵀ = r • 1) (x : n → ℂ) :
    ∑ i : m, ‖(cMat M *ᵥ x) i‖ ^ 2 ≤ r * ∑ j : n, ‖x j‖ ^ 2 := by
  classical
  rcases eq_or_lt_of_le (show 0 ≤ r by
    obtain ⟨i⟩ := ‹Nonempty m›
    have hi := congrArg (fun A : Matrix m m ℝ => A i i) hM
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one] at hi
    rw [← hi]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg (M i j)) with rfl | hr
  · have hzero : M = 0 := by
      ext i j
      have hi := congrArg (fun A : Matrix m m ℝ => A i i) hM
      simp only [Matrix.mul_apply, Matrix.transpose_apply, zero_smul, Matrix.zero_apply] at hi
      have hsum : ∑ k : n, M i k ^ 2 = 0 := by
        simpa [sq] using hi
      have hk := Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (M i k)) |>.mp hsum j (mem_univ j)
      exact sq_eq_zero_iff.mp hk
    simp [hzero, cMat]
  · have hid : (cMat M)ᵀ * (cMat M) * ((cMat M)ᵀ * (cMat M)) =
        (r : ℂ) • ((cMat M)ᵀ * (cMat M)) := by
      have hMM : cMat M * (cMat M)ᵀ = (r : ℂ) • 1 := by
        ext i j
        have := congrArg (fun A => (A i j : ℂ)) hM
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul] at this
        simpa [cMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, apply_ite] using this
      calc (cMat M)ᵀ * cMat M * ((cMat M)ᵀ * cMat M)
          = (cMat M)ᵀ * (cMat M * (cMat M)ᵀ) * cMat M := by simp only [Matrix.mul_assoc]
        _ = (r : ℂ) • ((cMat M)ᵀ * cMat M) := by
          rw [hMM, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    set P : Matrix n n ℂ := (1 / (r : ℂ)) • ((cMat M)ᵀ * cMat M)
    have hP_id : P * P = P := by
      simp only [P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hid]
      congr 1
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      field_simp
    have hP_herm : Pᴴ = P := by
      have hr_star : star (1 / (r : ℂ)) = 1 / (r : ℂ) := by simp
      ext i j
      simp only [P, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul,
        hr_star]
      rw [mul_comm _ (1 / (r : ℂ))]
      congr 1
      simp only [cMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Complex.ofRealHom_eq_coe, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
    set y : n → ℂ := x - P *ᵥ x
    have hy0 : 0 ≤ (∑ j : n, star (y j) * y j).re := by
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have hy_eq : ∑ j : n, star (y j) * y j =
        (∑ j : n, star (x j) * x j) - (1 / (r : ℂ)) * ∑ i : m, star ((cMat M *ᵥ x) i) * (cMat M *ᵥ x) i := by
      have hstarP : star (P *ᵥ x) = star x ᵥ* P := by
        ext j
        have hPT : ∀ k, star (P j k) = P k j := fun k => by
          have := congrArg (fun A => A k j) hP_herm
          simpa [Matrix.conjTranspose_apply] using this
        simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.vecMul, star_sum, star_mul,
          hPT]
      have hPx_dot : star x ⬝ᵥ (P *ᵥ x) =
          (1 / (r : ℂ)) * ∑ i : m, star ((cMat M *ᵥ x) i) * (cMat M *ᵥ x) i := by
        simp only [P, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        congr 1
        have hstarM : ∀ i : m, star ((cMat M *ᵥ x) i) = ((star x) ᵥ* (cMat M)ᵀ) i := by
          intro i
          simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, cMat, Matrix.map_apply,
            Complex.ofRealHom_eq_coe, Matrix.transpose_apply, star_sum, star_mul, Pi.star_apply,
            Complex.star_def, Complex.conj_ofReal]
        calc star x ⬝ᵥ (((cMat M)ᵀ * cMat M) *ᵥ x)
            = (star x ᵥ* (cMat M)ᵀ) ⬝ᵥ (cMat M *ᵥ x) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          _ = ∑ i : m, star ((cMat M *ᵥ x) i) * (cMat M *ᵥ x) i := by
              simp only [dotProduct, hstarM]
      have hPP : star (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = star x ⬝ᵥ (P *ᵥ x) := by
        rw [hstarP, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hP_id, ← Matrix.dotProduct_mulVec]
      calc ∑ j : n, star (y j) * y j
          = star (x - P *ᵥ x) ⬝ᵥ (x - P *ᵥ x) := rfl
        _ = star x ⬝ᵥ x - star x ⬝ᵥ (P *ᵥ x) - star (P *ᵥ x) ⬝ᵥ x + star (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
            simp only [star_sub, dotProduct_sub, sub_dotProduct]; ring
        _ = star x ⬝ᵥ x - star x ⬝ᵥ (P *ᵥ x) := by
            have hsym : star (P *ᵥ x) ⬝ᵥ x = star x ⬝ᵥ (P *ᵥ x) := by
              rw [hstarP, Matrix.dotProduct_mulVec]
            rw [hsym, hPP]; ring
        _ = (∑ j : n, star (x j) * x j) - (1 / (r : ℂ)) * ∑ i : m, star ((cMat M *ᵥ x) i) * (cMat M *ᵥ x) i := by
            rw [hPx_dot]; rfl
    have hre := congrArg Complex.re hy_eq
    rw [Complex.sub_re, Complex.mul_re] at hre
    have h1 : ∀ j : m, ‖(cMat M *ᵥ x) j‖ ^ 2 = (star ((cMat M *ᵥ x) j) * (cMat M *ᵥ x) j).re := by
      intro j
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h2 : ∀ j : n, ‖x j‖ ^ 2 = (star (x j) * x j).re := by
      intro j
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hm_im : (∑ i : m, star ((cMat M *ᵥ x) i) * (cMat M *ᵥ x) i).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
    have hr_im : (1 / (r : ℂ)).im = 0 := by
      rw [show (1 / (r : ℂ)) = ((1 / r : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
    have hr_re : (1 / (r : ℂ)).re = 1 / r := by
      rw [show (1 / (r : ℂ)) = ((1 / r : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [hm_im, hr_im, hr_re, mul_zero, sub_zero] at hre
    simp only [Complex.re_sum] at hre
    simp_rw [← h1, ← h2] at hre
    rw [Complex.re_sum, hre] at hy0
    have hdiv : (1 / r) * ∑ i : m, ‖(cMat M *ᵥ x) i‖ ^ 2 ≤ ∑ j : n, ‖x j‖ ^ 2 := by linarith
    calc ∑ i : m, ‖(cMat M *ᵥ x) i‖ ^ 2 = r * ((1 / r) * ∑ i : m, ‖(cMat M *ᵥ x) i‖ ^ 2) := by
          field_simp
      _ ≤ r * ∑ j : n, ‖x j‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hr.le

/-- Core momentum-space bounds on the moving spin-one bands:
`uNorm ≤ √rSq * Fnorm`, `Fnorm > 0`, `|k · F_+| ≤ (1/4) kNorm³ Fnorm`,
and `‖ω F_0 - (1/2) (Sk k *ᵥ F_0)‖ ≤ (5/16) kNorm³ Fnorm`. -/
theorem momentum_maxwell_bounds {k : Fin 3 → ℝ} (hk : ∀ a : Fin 3, |k a| ≤ 1)
    {ω : ℝ} (hω_lt : |ω| < Real.pi / 2) (hω_ne : ω ≠ 0)
    (v : W8 → ℂ) (hv0 : v ≠ 0)
    (hV : cRh (Vs (Real.cos (k 0 / 2)) (Real.sin (k 0 / 2))
        (Real.cos (k 1 / 2)) (Real.sin (k 1 / 2))
        (Real.cos (k 2 / 2)) (Real.sin (k 2 / 2))) *ᵥ v = (-Complex.exp (-Complex.I * ω)) • v) :
    let k2 := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2
    let kNorm := Real.sqrt k2
    let F := threeVec v
    let F0 : Fin 3 → ℂ := fun a => star (F a)
    let Fnorm := Real.sqrt (‖F0 0‖ ^ 2 + ‖F0 1‖ ^ 2 + ‖F0 2‖ ^ 2)
    Real.cos (2 * ω) = pp (Real.cos (k 0 / 2)) (Real.sin (k 0 / 2))
      (Real.cos (k 1 / 2)) (Real.sin (k 1 / 2))
      (Real.cos (k 2 / 2)) (Real.sin (k 2 / 2)) ∧
    sPlus v = 0 ∧
    0 < Fnorm ∧
    ‖∑ a : Fin 3, (k a : ℂ) * F a‖ ≤ (1 / 4) * kNorm ^ 3 * Fnorm ∧
    Real.sqrt (∑ a : Fin 3, ‖((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) a‖ ^ 2) ≤
      (5 / 16) * kNorm ^ 3 * Fnorm := by
  intro k2 kNorm F F0 Fnorm
  set cx := Real.cos (k 0 / 2)
  set sx := Real.sin (k 0 / 2)
  set cy := Real.cos (k 1 / 2)
  set sy := Real.sin (k 1 / 2)
  set cz := Real.cos (k 2 / 2)
  set sz := Real.sin (k 2 / 2)
  have hx : cx ^ 2 + sx ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hy : cy ^ 2 + sy ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hz : cz ^ 2 + sz ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  obtain ⟨_, _, _, hC⟩ := half_angle_C_pos hk
  have hC_pos : 0 < cc cx cy cz := by linarith
  obtain ⟨hcos2, hs0⟩ := moving_minus_band_facts hx hy hz hC_pos hω_lt hω_ne v hv0 hV
  obtain ⟨hsum_ge, hcos_sub_C, hω_le⟩ := dispersion_bounds hk hω_lt hcos2
  obtain ⟨hk2_le3, hkNorm_le2, _⟩ := sum_sq_k_bounds hk
  obtain ⟨hrow0, hbot, htop⟩ := walsh_eig_equations hs0 hV
  set u := uVec v
  set r := rSq cx sx cy sy cz sz
  have hr_nonneg : 0 ≤ r := rSq_nonneg cx sx cy sy cz sz
  have hr_le : r ≤ k2 ^ 2 / 48 := rSq_le (k := k)
  have hFnorm_eq : Fnorm ^ 2 = ∑ a : Fin 3, ‖F a‖ ^ 2 := by
    have hF0 : ∀ a, ‖F0 a‖ ^ 2 = ‖F a‖ ^ 2 := fun a => by simp [F0]
    rw [Real.sq_sqrt (by positivity), Fin.sum_univ_three, ← hF0 0, ← hF0 1, ← hF0 2]
  set uNormSq := ∑ i : Fin 4, ‖u i‖ ^ 2
  set FNormSq := ∑ a : Fin 3, ‖F a‖ ^ 2
  -- Step A: `uNormSq ≤ r * FNormSq`
  have hu_bound : uNormSq ≤ r * FNormSq := by
    set rhs := -(cMat (Kcross cx sx cy sy cz sz) *ᵥ F)
    have hrhs_sq : ∑ i : Fin 4, ‖rhs i‖ ^ 2 = r * FNormSq := by
      have e : ∑ i : Fin 4, ‖rhs i‖ ^ 2 = ∑ i : Fin 4, ‖(cMat (Kcross cx sx cy sy cz sz) *ᵥ F) i‖ ^ 2 := by
        simp [rhs]
      rw [e]
      exact real_matrix_mulVec_norm_sq (Kcross cx sx cy sy cz sz) r (Kcross_transpose_mul cx sx cy sy cz sz) F
    have hre : (∑ i : Fin 4, star (u i) * rhs i).re =
        (cc cx cy cz + Real.cos ω) * uNormSq := by
      rw [← hbot]
      have hlam_re : (-Complex.exp (-Complex.I * ω)).re = -Real.cos ω := by
        have e : -Complex.I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [Complex.neg_re, e, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      have hsplit : ∀ i : Fin 4,
          star (u i) * ((cMat (Sbot cx sx cy sy cz sz) + ((cc cx cy cz : ℝ) : ℂ) • 1 -
            (-Complex.exp (-Complex.I * ω)) • 1) *ᵥ u) i =
          star (u i) * (cMat (Sbot cx sx cy sy cz sz) *ᵥ u) i +
          (((cc cx cy cz : ℝ) : ℂ) - (-Complex.exp (-Complex.I * ω))) * (star (u i) * u i) := fun i => by
        simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Complex.add_re, skew_re_dot_zero _ (Sbot_skew cx sx cy sy cz sz) u, zero_add]
      have hcoeff_re : (((cc cx cy cz : ℝ) : ℂ) - (-Complex.exp (-Complex.I * ω))).re =
          cc cx cy cz + Real.cos ω := by
        rw [Complex.sub_re, Complex.ofReal_re, hlam_re]; ring
      have hcoeff_im : (((cc cx cy cz : ℝ) : ℂ) - (-Complex.exp (-Complex.I * ω))).im = -Real.sin ω := by
        have e : -Complex.I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [Complex.sub_im, Complex.ofReal_im, Complex.neg_im, e, Complex.exp_ofReal_mul_I_im,
          Real.sin_neg]; ring
      have hsum_im : (∑ i : Fin 4, star (u i) * u i).im = 0 := by
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
      have hsum_re : (∑ i : Fin 4, star (u i) * u i).re = uNormSq := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [Complex.mul_re, hcoeff_re, hcoeff_im, hsum_im, hsum_re, mul_zero, sub_zero]
    have hcs := cauchy_schwarz_complex_4 rhs u
    have hre_le : (∑ i : Fin 4, star (u i) * rhs i).re ^ 2 ≤
        ‖∑ i : Fin 4, star (u i) * rhs i‖ ^ 2 := by
      have := Complex.abs_re_le_norm (∑ i : Fin 4, star (u i) * rhs i)
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
    have hquad : (cc cx cy cz + Real.cos ω) ^ 2 * uNormSq ^ 2 ≤ uNormSq * (r * FNormSq) := by
      calc (cc cx cy cz + Real.cos ω) ^ 2 * uNormSq ^ 2
          = ((cc cx cy cz + Real.cos ω) * uNormSq) ^ 2 := by ring
        _ = (∑ i : Fin 4, star (u i) * rhs i).re ^ 2 := by rw [hre]
        _ ≤ ‖∑ i : Fin 4, star (u i) * rhs i‖ ^ 2 := hre_le
        _ ≤ uNormSq * (∑ i : Fin 4, ‖rhs i‖ ^ 2) := hcs
        _ = uNormSq * (r * FNormSq) := by rw [hrhs_sq]
    rcases eq_or_lt_of_le (show 0 ≤ uNormSq from Finset.sum_nonneg fun _ _ => sq_nonneg _) with hu0 | hu_pos
    · rw [← hu0]; exact mul_nonneg hr_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hc1 : 1 ≤ (cc cx cy cz + Real.cos ω) ^ 2 := by nlinarith
      have hquad2 : uNormSq * uNormSq ≤ uNormSq * (r * FNormSq) := by
        calc uNormSq * uNormSq = 1 * uNormSq ^ 2 := by ring
          _ ≤ (cc cx cy cz + Real.cos ω) ^ 2 * uNormSq ^ 2 :=
              mul_le_mul_of_nonneg_right hc1 (sq_nonneg uNormSq)
          _ ≤ uNormSq * (r * FNormSq) := hquad
      exact le_of_mul_le_mul_left hquad2 hu_pos
  -- Step B: `0 < Fnorm` (if `FNormSq = 0`, then `uNormSq = 0`, `sPlus v = 0`, so `walshCoords v = 0`, `v = 0`!)
  have hFnorm_pos : 0 < Fnorm := by
    by_contra hcon
    push Not at hcon
    have hF0 : Fnorm = 0 := le_antisymm hcon (Real.sqrt_nonneg _)
    have hFSq0 : FNormSq = 0 := by
      have := congrArg (· ^ 2) hF0
      rw [hFnorm_eq, zero_pow (by norm_num)] at this
      exact this
    have hu0 : uNormSq = 0 := by
      have h1 : uNormSq ≤ 0 := by rw [hFSq0, mul_zero] at hu_bound; exact hu_bound
      exact le_antisymm h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hFzero : ∀ a : Fin 3, F a = 0 := fun a => by
      have h := Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg ‖F a‖) |>.mp hFSq0 a (mem_univ a)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have huzero : ∀ i : Fin 4, u i = 0 := fun i => by
      have h := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖u i‖) |>.mp hu0 i (mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have hw_zero : walshCoords v = 0 := by
      obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := walshCoords_apply v
      ext i
      fin_cases i
      · simp [w0, hs0]
      · simpa [w1, u, uVec] using huzero 0
      · simpa [w2] using hFzero 0
      · simpa [w3] using hFzero 1
      · simpa [w4] using hFzero 2
      · simpa [w5, u, uVec] using huzero 1
      · simpa [w6, u, uVec] using huzero 2
      · simpa [w7, u, uVec] using huzero 3
    have hv_zero : v = 0 :=
      walshCoords_injective (hw_zero.trans (by simp [walshCoords, Matrix.mulVec_zero]))
    exact hv0 hv_zero
  -- Step C: `‖∑ a, (k a : ℂ) * F a‖ ≤ (1 / 4) * kNorm ^ 3 * Fnorm`
  have hdiv_bound : ‖∑ a : Fin 3, (k a : ℂ) * F a‖ ≤ (1 / 4) * kNorm ^ 3 * Fnorm := by
    have hkNorm_nonneg : 0 ≤ kNorm := Real.sqrt_nonneg _
    have hFnorm_nonneg : 0 ≤ Fnorm := Real.sqrt_nonneg _
    have hgF_sq : ‖∑ a : Fin 3, (gVec cx sx cy sy cz sz a : ℂ) * F a‖ ^ 2 ≤ r ^ 2 * FNormSq := by
      have heq : ∑ a : Fin 3, (gVec cx sx cy sy cz sz a : ℂ) * F a =
          -(∑ i : Fin 4, (hVec cx sx cy sy cz sz i : ℂ) * u i) := by
        have := hrow0
        simp only [dotProduct, ofR] at this
        exact eq_neg_of_add_eq_zero_left this
      rw [heq, norm_neg]
      have hcs := cauchy_schwarz_4 (hVec cx sx cy sy cz sz) u
      have hhd : ∑ i : Fin 4, hVec cx sx cy sy cz sz i ^ 2 = r := by
        have := hVec_dot cx sx cy sy cz sz
        simpa [dotProduct, sq] using this
      rw [hhd] at hcs
      calc ‖∑ i : Fin 4, (hVec cx sx cy sy cz sz i : ℂ) * u i‖ ^ 2
          ≤ r * uNormSq := hcs
        _ ≤ r * (r * FNormSq) := mul_le_mul_of_nonneg_left hu_bound hr_nonneg
        _ = r ^ 2 * FNormSq := by ring
    have hgF_le : ‖∑ a : Fin 3, (gVec cx sx cy sy cz sz a : ℂ) * F a‖ ≤ r * Fnorm := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      calc Real.sqrt (‖∑ a : Fin 3, (gVec cx sx cy sy cz sz a : ℂ) * F a‖ ^ 2)
          ≤ Real.sqrt (r ^ 2 * FNormSq) := Real.sqrt_le_sqrt hgF_sq
        _ = r * Fnorm := by
            rw [← hFnorm_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr_nonneg,
              Real.sqrt_sq hFnorm_nonneg]
    have hdiff_g_sq : ‖∑ a : Fin 3, ((k a / 2 - gVec cx sx cy sy cz sz a : ℝ) : ℂ) * F a‖ ^ 2 ≤
        (k2 ^ 3 / 256) * FNormSq := by
      have hcs := cauchy_schwarz_3 (fun a => k a / 2 - gVec cx sx cy sy cz sz a) F
      have hg_sub := gVec_sub_half_k_sq_le k
      have hsum_diff : ∑ a : Fin 3, (k a / 2 - gVec cx sx cy sy cz sz a) ^ 2 ≤ k2 ^ 3 / 256 := by
        simp only [Fin.sum_univ_three]
        have hsub : ∀ a : Fin 3,
            (k a / 2 - gVec cx sx cy sy cz sz a) ^ 2 =
              (gVec cx sx cy sy cz sz a - k a / 2) ^ 2 := fun a => by ring
        rw [hsub 0, hsub 1, hsub 2]
        exact hg_sub
      exact hcs.trans (mul_le_mul_of_nonneg_right hsum_diff (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hdiff_g_le : ‖∑ a : Fin 3, ((k a / 2 - gVec cx sx cy sy cz sz a : ℝ) : ℂ) * F a‖ ≤
        (kNorm ^ 3 / 16) * Fnorm := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      have hk2_eq : k2 = kNorm ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have he : (k2 ^ 3 / 256) * FNormSq = ((kNorm ^ 3 / 16) * Fnorm) ^ 2 := by
        rw [hk2_eq, ← hFnorm_eq]; ring
      rw [he] at hdiff_g_sq
      calc Real.sqrt (‖∑ a : Fin 3, ((k a / 2 - gVec cx sx cy sy cz sz a : ℝ) : ℂ) * F a‖ ^ 2)
          ≤ Real.sqrt (((kNorm ^ 3 / 16) * Fnorm) ^ 2) := Real.sqrt_le_sqrt hdiff_g_sq
        _ = (kNorm ^ 3 / 16) * Fnorm := Real.sqrt_sq (by positivity)
    have hsplit : ∑ a : Fin 3, (k a : ℂ) * F a =
        2 * (∑ a : Fin 3, ((k a / 2 - gVec cx sx cy sy cz sz a : ℝ) : ℂ) * F a +
          ∑ a : Fin 3, (gVec cx sx cy sy cz sz a : ℂ) * F a) := by
      simp only [Fin.sum_univ_three]
      push_cast; ring
    rw [hsplit, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
    have htri := (norm_add_le _ _).trans (add_le_add hdiff_g_le hgF_le)
    have hr_k : r ≤ kNorm ^ 3 / 24 := by
      have hk2_eq : k2 = kNorm ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have hr' : r ≤ kNorm ^ 4 / 48 := by
        have := hr_le; rw [hk2_eq] at this
        calc r ≤ (kNorm ^ 2) ^ 2 / 48 := this
          _ = kNorm ^ 4 / 48 := by ring
      have hk3_nn : 0 ≤ kNorm ^ 3 := pow_nonneg hkNorm_nonneg 3
      calc r ≤ kNorm ^ 4 / 48 := hr'
        _ = (kNorm * kNorm ^ 3) / 48 := by ring
        _ ≤ (2 * kNorm ^ 3) / 48 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkNorm_le2 hk3_nn) (by norm_num)
        _ = kNorm ^ 3 / 24 := by ring
    have hr_F : r * Fnorm ≤ (kNorm ^ 3 / 24) * Fnorm :=
      mul_le_mul_of_nonneg_right hr_k hFnorm_nonneg
    have hk3F_nn : 0 ≤ kNorm ^ 3 * Fnorm := mul_nonneg (pow_nonneg hkNorm_nonneg 3) hFnorm_nonneg
    linarith [hk3F_nn]
  -- Step D: `√(∑ a, ‖(ω • F0 - (1/2) • (Sk (ofR k) *ᵥ F0)) a‖²) ≤ (5 / 16) * kNorm ^ 3 * Fnorm`
  have hcurl_bound :
      Real.sqrt (∑ a : Fin 3, ‖((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) a‖ ^ 2) ≤
        (5 / 16) * kNorm ^ 3 * Fnorm := by
    have hkNorm_nonneg : 0 ≤ kNorm := Real.sqrt_nonneg _
    have hFnorm_nonneg : 0 ≤ Fnorm := Real.sqrt_nonneg _
    -- First bound `I * ω • F - (1/2) • cross (ofR k) F` using `htop`:
    -- `(λ + C) • F = cross (ofR g) F + cMat Ktop *ᵥ u` with `λ = -exp(-I * ω) = -cos ω + I sin ω`.
    set g := gVec cx sx cy sy cz sz
    set err1 : Fin 3 → ℂ := ((Real.cos ω - cc cx cy cz : ℝ) + Complex.I * (ω - Real.sin ω : ℝ)) • F
    set err2 : Fin 3 → ℂ := cross (ofR (fun a => g a - k a / 2)) F
    set err3 : Fin 3 → ℂ := cMat (Ktop cx sx cy sy cz sz) *ᵥ u
    have hid_F : (Complex.I * (ω : ℂ)) • F - (1 / 2 : ℂ) • cross (ofR k) F =
        err1 + err2 + err3 := by
      have hlam_eq : -Complex.exp (-Complex.I * ω) + (cc cx cy cz : ℂ) =
          (Complex.I * (ω : ℂ)) - ((Real.cos ω - cc cx cy cz : ℝ) + Complex.I * (ω - Real.sin ω : ℝ)) := by
        have e : -Complex.I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [e, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have hcross_eq : cross (ofR g) F - (1 / 2 : ℂ) • cross (ofR k) F =
          cross (ofR (fun a => g a - k a / 2)) F := by
        ext a; fin_cases a <;> simp [cross, ofR] <;> push_cast <;> ring
      calc (Complex.I * (ω : ℂ)) • F - (1 / 2 : ℂ) • cross (ofR k) F
          = ((-Complex.exp (-Complex.I * ω) + (cc cx cy cz : ℂ)) • F -
              (1 / 2 : ℂ) • cross (ofR k) F) + err1 := by
            rw [hlam_eq, sub_smul]; simp [err1]; abel
        _ = (cross (ofR g) F + err3 - (1 / 2 : ℂ) • cross (ofR k) F) + err1 := by
            rw [htop]
        _ = err1 + (cross (ofR g) F - (1 / 2 : ℂ) • cross (ofR k) F) + err3 := by abel
        _ = err1 + err2 + err3 := by rw [hcross_eq]
    -- Helper: triangle inequality for `√(∑ ‖x a‖²)`
    have l2_norm_add : ∀ x y : Fin 3 → ℂ,
        Real.sqrt (∑ a : Fin 3, ‖(x + y) a‖ ^ 2) ≤
          Real.sqrt (∑ a : Fin 3, ‖x a‖ ^ 2) + Real.sqrt (∑ a : Fin 3, ‖y a‖ ^ 2) := by
      intro x y
      set nx := Real.sqrt (∑ a : Fin 3, ‖x a‖ ^ 2)
      set ny := Real.sqrt (∑ a : Fin 3, ‖y a‖ ^ 2)
      have hnx : 0 ≤ nx := Real.sqrt_nonneg _
      have hny : 0 ≤ ny := Real.sqrt_nonneg _
      have hxy : ∑ a : Fin 3, ‖(x + y) a‖ ^ 2 ≤ (nx + ny) ^ 2 := by
        have h1 : ∀ a : Fin 3, ‖(x + y) a‖ ^ 2 ≤ (‖x a‖ + ‖y a‖) ^ 2 := fun a =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        have h2 : ∑ a : Fin 3, (‖x a‖ + ‖y a‖) ^ 2 =
            (∑ a : Fin 3, ‖x a‖ ^ 2) + 2 * (∑ a : Fin 3, ‖x a‖ * ‖y a‖) +
              (∑ a : Fin 3, ‖y a‖ ^ 2) := by
          simp only [Fin.sum_univ_three]; ring
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
          (fun a => ‖x a‖) (fun a => ‖y a‖)
        have hcs_sqrt : ∑ a : Fin 3, ‖x a‖ * ‖y a‖ ≤ nx * ny := by
          rw [← Real.sqrt_sq (Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          calc Real.sqrt ((∑ a : Fin 3, ‖x a‖ * ‖y a‖) ^ 2)
              ≤ Real.sqrt ((∑ a : Fin 3, ‖x a‖ ^ 2) * (∑ a : Fin 3, ‖y a‖ ^ 2)) :=
                Real.sqrt_le_sqrt hcs
            _ = nx * ny := Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
        have hnx2 : nx ^ 2 = ∑ a : Fin 3, ‖x a‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hny2 : ny ^ 2 = ∑ a : Fin 3, ‖y a‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        calc ∑ a : Fin 3, ‖(x + y) a‖ ^ 2
            ≤ ∑ a : Fin 3, (‖x a‖ + ‖y a‖) ^ 2 := Finset.sum_le_sum fun a _ => h1 a
          _ = nx ^ 2 + 2 * (∑ a : Fin 3, ‖x a‖ * ‖y a‖) + ny ^ 2 := by rw [h2, hnx2, hny2]
          _ ≤ nx ^ 2 + 2 * (nx * ny) + ny ^ 2 := by linarith
          _ = (nx + ny) ^ 2 := by ring
      calc Real.sqrt (∑ a : Fin 3, ‖(x + y) a‖ ^ 2)
          ≤ Real.sqrt ((nx + ny) ^ 2) := Real.sqrt_le_sqrt hxy
        _ = nx + ny := Real.sqrt_sq (add_nonneg hnx hny)
    -- Bound term 1:
    have herr1 : Real.sqrt (∑ a : Fin 3, ‖err1 a‖ ^ 2) ≤ (5 / 24) * kNorm ^ 3 * Fnorm := by
      have hk2_eq : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = kNorm ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have hc1 : |Real.cos ω - cc cx cy cz| ≤ kNorm ^ 3 / 24 := by
        have := hcos_sub_C
        rw [hk2_eq] at this
        have hk3_nn : 0 ≤ kNorm ^ 3 := pow_nonneg hkNorm_nonneg 3
        calc |Real.cos ω - cc cx cy cz| ≤ (kNorm ^ 2) ^ 2 / 48 := this
          _ = kNorm * kNorm ^ 3 / 48 := by ring
          _ ≤ 2 * kNorm ^ 3 / 48 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkNorm_le2 hk3_nn) (by norm_num)
          _ = kNorm ^ 3 / 24 := by ring
      have hc2 : |ω - Real.sin ω| ≤ kNorm ^ 3 / 6 := by
        have hs := abs_sin_sub_self_le ω
        rw [abs_sub_comm] at hs
        have hp : |ω| ^ 3 ≤ kNorm ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hω_le 3
        linarith
      have hc_norm : ‖((Real.cos ω - cc cx cy cz : ℝ) + Complex.I * (ω - Real.sin ω : ℝ))‖ ≤
          (5 / 24) * kNorm ^ 3 := by
        calc ‖((Real.cos ω - cc cx cy cz : ℝ) + Complex.I * (ω - Real.sin ω : ℝ))‖
            ≤ ‖((Real.cos ω - cc cx cy cz : ℝ) : ℂ)‖ + ‖Complex.I * ((ω - Real.sin ω : ℝ) : ℂ)‖ :=
              norm_add_le _ _
          _ = |Real.cos ω - cc cx cy cz| + |ω - Real.sin ω| := by
              rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ kNorm ^ 3 / 24 + kNorm ^ 3 / 6 := add_le_add hc1 hc2
          _ = (5 / 24) * kNorm ^ 3 := by ring
      set c := ((Real.cos ω - cc cx cy cz : ℝ) + Complex.I * (ω - Real.sin ω : ℝ))
      have hsq : ∑ a : Fin 3, ‖err1 a‖ ^ 2 = ‖c‖ ^ 2 * FNormSq := by
        simp only [err1, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
        rfl
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), ← hFnorm_eq,
        Real.sqrt_sq hFnorm_nonneg]
      exact mul_le_mul_of_nonneg_right hc_norm hFnorm_nonneg
    -- Bound term 2:
    have herr2 : Real.sqrt (∑ a : Fin 3, ‖err2 a‖ ^ 2) ≤ (1 / 16) * kNorm ^ 3 * Fnorm := by
      have hcs := cross_norm_sq_le (fun a => g a - k a / 2) F
      have hg_sub := gVec_sub_half_k_sq_le k
      have hsum_diff : ∑ a : Fin 3, (g a - k a / 2) ^ 2 ≤ k2 ^ 3 / 256 := by
        simp only [Fin.sum_univ_three]
        exact hg_sub
      have hk2_eq : k2 = kNorm ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have hsq : ∑ a : Fin 3, ‖err2 a‖ ^ 2 ≤ ((1 / 16) * kNorm ^ 3 * Fnorm) ^ 2 := by
        calc ∑ a : Fin 3, ‖err2 a‖ ^ 2
            ≤ (∑ a : Fin 3, (g a - k a / 2) ^ 2) * FNormSq := hcs
          _ ≤ (k2 ^ 3 / 256) * FNormSq :=
              mul_le_mul_of_nonneg_right hsum_diff (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = ((1 / 16) * kNorm ^ 3 * Fnorm) ^ 2 := by
              rw [hk2_eq, ← hFnorm_eq]; ring
      calc Real.sqrt (∑ a : Fin 3, ‖err2 a‖ ^ 2)
          ≤ Real.sqrt (((1 / 16) * kNorm ^ 3 * Fnorm) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (1 / 16) * kNorm ^ 3 * Fnorm := Real.sqrt_sq (by positivity)
    -- Bound term 3:
    have herr3 : Real.sqrt (∑ a : Fin 3, ‖err3 a‖ ^ 2) ≤ (1 / 24) * kNorm ^ 3 * Fnorm := by
      have hM := real_matrix_mulVec_norm_sq_T (Ktop cx sx cy sy cz sz) r
        (Ktop_mul_transpose cx sx cy sy cz sz) u
      have hsq : ∑ a : Fin 3, ‖err3 a‖ ^ 2 ≤ r ^ 2 * FNormSq :=
        calc ∑ a : Fin 3, ‖err3 a‖ ^ 2
            ≤ r * uNormSq := hM
          _ ≤ r * (r * FNormSq) := mul_le_mul_of_nonneg_left hu_bound hr_nonneg
          _ = r ^ 2 * FNormSq := by ring
      have hk2_eq : k2 = kNorm ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have hr_k : r ≤ kNorm ^ 3 / 24 := by
        have hr' : r ≤ kNorm ^ 4 / 48 := by
          have := hr_le; rw [hk2_eq] at this
          calc r ≤ (kNorm ^ 2) ^ 2 / 48 := this
            _ = kNorm ^ 4 / 48 := by ring
        have hk3_nn : 0 ≤ kNorm ^ 3 := pow_nonneg hkNorm_nonneg 3
        calc r ≤ kNorm ^ 4 / 48 := hr'
          _ = kNorm * kNorm ^ 3 / 48 := by ring
          _ ≤ 2 * kNorm ^ 3 / 48 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkNorm_le2 hk3_nn) (by norm_num)
          _ = kNorm ^ 3 / 24 := by ring
      have hr_sq : r ^ 2 * FNormSq ≤ ((1 / 24) * kNorm ^ 3 * Fnorm) ^ 2 := by
        have hr2 : r ^ 2 ≤ (kNorm ^ 3 / 24) ^ 2 := pow_le_pow_left₀ hr_nonneg hr_k 2
        calc r ^ 2 * FNormSq ≤ (kNorm ^ 3 / 24) ^ 2 * FNormSq :=
              mul_le_mul_of_nonneg_right hr2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = ((1 / 24) * kNorm ^ 3 * Fnorm) ^ 2 := by rw [← hFnorm_eq]; ring
      calc Real.sqrt (∑ a : Fin 3, ‖err3 a‖ ^ 2)
          ≤ Real.sqrt (((1 / 24) * kNorm ^ 3 * Fnorm) ^ 2) := Real.sqrt_le_sqrt (hsq.trans hr_sq)
        _ = (1 / 24) * kNorm ^ 3 * Fnorm := Real.sqrt_sq (by positivity)
    have herr_sum : Real.sqrt (∑ a : Fin 3, ‖((Complex.I * (ω : ℂ)) • F -
        (1 / 2 : ℂ) • cross (ofR k) F) a‖ ^ 2) ≤ (5 / 16) * kNorm ^ 3 * Fnorm := by
      rw [hid_F]
      have h12 := l2_norm_add (err1 + err2) err3
      have h1 := l2_norm_add err1 err2
      linarith
    -- Conjugate and multiply by `I` to convert `I ω F - (1/2) (k × F)` to `ω F0 - (1/2) (Sk k *ᵥ F0)`.
    have hconj_eq : ∀ a : Fin 3,
        ‖((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) a‖ =
          ‖((Complex.I * (ω : ℂ)) • F - (1 / 2 : ℂ) • cross (ofR k) F) a‖ := by
      intro a
      rw [Sk_mulVec_eq_cross (ofR k) F0]
      have hcross_conj : cross (ofR k) F0 a = star (cross (ofR k) F a) := by
        fin_cases a <;>
          simp [cross, ofR, F0, star_sub, star_mul, Complex.conj_ofReal, mul_comm]
      have hI : ‖Complex.I * ((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Complex.I • cross (ofR k) F0)) a‖ =
          ‖((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Complex.I • cross (ofR k) F0)) a‖ := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
      rw [← hI]
      have hstar : Complex.I * ((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Complex.I • cross (ofR k) F0)) a =
          -star (((Complex.I * (ω : ℂ)) • F - (1 / 2 : ℂ) • cross (ofR k) F) a) := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcross_conj]
        simp only [F0, star_sub, star_mul, Complex.star_def, Complex.conj_I,
          Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hstar, norm_neg, norm_star]
    simp_rw [hconj_eq]
    exact herr_sum
  exact ⟨hcos2, hs0, hFnorm_pos, hdiv_bound, hcurl_bound⟩

/-! ### 6. Space-time fields `E, B` from the tick, calculus derivatives, and non-vacuity -/

/-- Real dot product on `Fin 3 → ℝ`. -/
def dotR (k x : Fin 3 → ℝ) : ℝ := k 0 * x 0 + k 1 * x 1 + k 2 * x 2

/-- Space-time moving-band plane wave on the 8 links:
`Ψ(t, x) = (-1)^t exp(I (k · x - ω t)) • v`. -/
def waveState (k : Fin 3 → ℝ) (ω : ℝ) (v : W8 → ℂ) (t : ℤ) (x : Fin 3 → ℝ) : W8 → ℂ :=
  ((-1 : ℂ) ^ t * Complex.exp (Complex.I * (dotR k x - ω * t))) • v

/-- `waveState` solves the tick equation `Ψ(t + 1, x) = cRh (Vs(k)) *ᵥ Ψ(t, x)` at every tick `t : ℤ`. -/
theorem waveState_solves_tick (k : Fin 3 → ℝ) (ω : ℝ) (v : W8 → ℂ)
    (hV : cRh (Vs (Real.cos (k 0 / 2)) (Real.sin (k 0 / 2))
        (Real.cos (k 1 / 2)) (Real.sin (k 1 / 2))
        (Real.cos (k 2 / 2)) (Real.sin (k 2 / 2))) *ᵥ v = (-Complex.exp (-Complex.I * ω)) • v)
    (t : ℤ) (x : Fin 3 → ℝ) :
    waveState k ω v (t + 1) x =
      cRh (Vs (Real.cos (k 0 / 2)) (Real.sin (k 0 / 2))
        (Real.cos (k 1 / 2)) (Real.sin (k 1 / 2))
        (Real.cos (k 2 / 2)) (Real.sin (k 2 / 2))) *ᵥ waveState k ω v t x := by
  unfold waveState
  rw [Matrix.mulVec_smul, hV, smul_smul, zpow_add₀ (by norm_num), zpow_one]
  congr 1
  rw [show ((t + 1 : ℤ) : ℂ) = (t : ℂ) + 1 by push_cast; ring,
    show Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * ((t : ℂ) + 1)) =
      Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * t) + (-Complex.I * ω) by ring,
    Complex.exp_add]
  ring

/-- Complex three-vector amplitude of the staggered spin-one envelope `(-1)^t waveState`. -/
def F_field (k : Fin 3 → ℝ) (ω : ℝ) (v : W8 → ℂ) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℂ :=
  Complex.exp (Complex.I * (dotR k x - ω * t)) • threeVec v

theorem F_field_eq_staggered_threeVec (k : Fin 3 → ℝ) (ω : ℝ) (v : W8 → ℂ)
    (t : ℤ) (x : Fin 3 → ℝ) :
    F_field k ω v (t : ℝ) x = (-1 : ℂ) ^ t • threeVec (waveState k ω v t x) := by
  ext a
  simp only [F_field, threeVec, waveState, Pi.smul_apply, smul_eq_mul]
  have h1 : (-1 : ℂ) ^ t * (-1 : ℂ) ^ t = 1 := by
    rw [← _root_.mul_zpow, neg_one_mul, neg_neg, _root_.one_zpow]
  calc Complex.exp (Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * (t : ℂ))) *
        ∑ w : W8, ((phiVec a w : ℝ) : ℂ) * v w
      = ((-1 : ℂ) ^ t * (-1 : ℂ) ^ t) *
          (Complex.exp (Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * (t : ℂ))) *
          ∑ w : W8, ((phiVec a w : ℝ) : ℂ) * v w) := by rw [h1, one_mul]
    _ = (-1 : ℂ) ^ t * ∑ w : W8, ((phiVec a w : ℝ) : ℂ) *
          (((-1 : ℂ) ^ t * Complex.exp (Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * (t : ℂ)))) * v w) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring

/-- Electric field `E(t, x)` built from the real part of the tick's three-vector part. -/
def E_field (k : Fin 3 → ℝ) (ω : ℝ) (v : W8 → ℂ) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a => (F_field k ω v t x a).re

/-- Magnetic field `B(t, x)` built from the negative imaginary part of the tick's three-vector part
(so `E + i B = conj F_field`). -/
def B_field (k : Fin 3 → ℝ) (ω : ℝ) (v : W8 → ℂ) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a => -(F_field k ω v t x a).im

/-- Time derivative `∂_t` of a space-time vector field. -/
def dt (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => deriv (fun τ => f τ x i) t

/-- Spatial partial derivative `∂_{x_j}` of a space-time vector field. -/
def dx (j : Fin 3) (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => deriv (fun s => f t (Function.update x j s) i) (x j)

/-- Divergence `∇ · f` of a space-time vector field. -/
def divField (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  dx 0 f t x 0 + dx 1 f t x 1 + dx 2 f t x 2

/-- Curl `∇ × f` of a space-time vector field. -/
def curlField (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![dx 1 f t x 2 - dx 2 f t x 1,
    dx 2 f t x 0 - dx 0 f t x 2,
    dx 0 f t x 1 - dx 1 f t x 0]

lemma hasDerivAt_F_field_t (k : Fin 3 → ℝ) (ω : ℝ) (v : W8 → ℂ)
    (t : ℝ) (x : Fin 3 → ℝ) (a : Fin 3) :
    HasDerivAt (fun τ : ℝ => F_field k ω v τ x a)
      (-Complex.I * ω * F_field k ω v t x a) t := by
  have harg : HasDerivAt (fun τ : ℝ => Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * (τ : ℂ)))
      (-Complex.I * ω) t := by
    have ht : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h1 := ((hasDerivAt_const t (dotR k x : ℂ)).sub ((hasDerivAt_const t (ω : ℂ)).mul ht)).const_mul Complex.I
    convert h1 using 1
    ring
  have hexp : HasDerivAt (fun τ : ℝ => Complex.exp (Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * (τ : ℂ))) * threeVec v a)
      (Complex.exp (Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * (t : ℂ))) * (-Complex.I * ω) * threeVec v a) t :=
    harg.cexp.mul_const (threeVec v a)
  have hfun : (fun τ : ℝ => F_field k ω v τ x a) =
      (fun τ : ℝ => Complex.exp (Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * (τ : ℂ))) * threeVec v a) := rfl
  rw [hfun]
  convert hexp using 1
  unfold F_field
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma hasDerivAt_F_field_x (k : Fin 3 → ℝ) (ω : ℝ) (v : W8 → ℂ)
    (t : ℝ) (x : Fin 3 → ℝ) (j a : Fin 3) :
    HasDerivAt (fun s : ℝ => F_field k ω v t (Function.update x j s) a)
      (Complex.I * k j * F_field k ω v t x a) (x j) := by
  have hdot : ∀ s : ℝ, dotR k (Function.update x j s) =
      dotR k x + k j * (s - x j) := fun s => by
    fin_cases j <;> simp [dotR, Function.update] <;> ring
  have harg : HasDerivAt (fun s : ℝ =>
      Complex.I * (((dotR k x : ℂ) + (k j : ℂ) * ((s : ℂ) - (x j : ℂ))) - (ω : ℂ) * t))
      (Complex.I * k j) (x j) := by
    have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 (x j) := Complex.ofRealCLM.hasDerivAt
    have h2 := ((hasDerivAt_const (x j) (dotR k x : ℂ)).add
      ((hasDerivAt_const (x j) (k j : ℂ)).mul (hs.sub_const (x j : ℂ)))).sub_const ((ω : ℂ) * t)
    convert h2.const_mul Complex.I using 1
    ring
  have hexp := harg.cexp.mul_const (threeVec v a)
  have hfun : (fun s : ℝ => F_field k ω v t (Function.update x j s) a) =
      (fun s : ℝ => Complex.exp (Complex.I *
        (((dotR k x : ℂ) + (k j : ℂ) * ((s : ℂ) - (x j : ℂ))) - (ω : ℂ) * t)) * threeVec v a) := by
    ext s
    simp only [F_field, Pi.smul_apply, smul_eq_mul, hdot s]
    push_cast
    rfl
  rw [hfun]
  convert hexp using 1
  unfold F_field
  simp only [Pi.smul_apply, smul_eq_mul, sub_self, mul_zero, add_zero]
  ring

lemma E_B_deriv_formulas (k : Fin 3 → ℝ) (ω : ℝ) (v : W8 → ℂ)
    (t : ℝ) (x : Fin 3 → ℝ) :
    (∀ i, dt (E_field k ω v) t x i = (-Complex.I * ω * F_field k ω v t x i).re) ∧
    (∀ i, dt (B_field k ω v) t x i = -(-Complex.I * ω * F_field k ω v t x i).im) ∧
    (∀ j i, dx j (E_field k ω v) t x i = (Complex.I * k j * F_field k ω v t x i).re) ∧
    (∀ j i, dx j (B_field k ω v) t x i = -(Complex.I * k j * F_field k ω v t x i).im) := by
  refine ⟨fun i => ?_, fun i => ?_, fun j i => ?_, fun j i => ?_⟩
  · have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_F_field_t k ω v t x i)
    change HasDerivAt (fun τ => E_field k ω v τ x i) _ t at h
    simpa [dt] using h.deriv
  · have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_F_field_t k ω v t x i)
    change HasDerivAt (fun τ => (F_field k ω v τ x i).im) _ t at h
    simpa [dt, B_field] using h.neg.deriv
  · have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x j) (hasDerivAt_F_field_x k ω v t x j i)
    change HasDerivAt (fun s => E_field k ω v t (Function.update x j s) i) _ (x j) at h
    simpa [dx] using h.deriv
  · have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (x j) (hasDerivAt_F_field_x k ω v t x j i)
    change HasDerivAt (fun s => (F_field k ω v t (Function.update x j s) i).im) _ (x j) at h
    simpa [dx, B_field] using h.neg.deriv

/-- **Non-vacuity on the coordinate axis `k = (p, 0, 0)`**: for any `0 < |p| ≤ 1`,
both circular polarisations `ofC (phiVec 1) ± I • ofC (phiVec 2)` with `ω = ∓ p / 2`
are nonzero eigenvectors of `cRh (Vs(k))` satisfying all hypotheses of `maxwell_from_the_tick`
with `Fnorm = √2 > 0`. -/
theorem axis_moving_band_witness (p : ℝ) (hp0 : p ≠ 0) (hp1 : |p| ≤ 1) (sg : Bool) :
    let k : Fin 3 → ℝ := ![p, 0, 0]
    let ω : ℝ := if sg then -p / 2 else p / 2
    let v : W8 → ℂ := fun w => ((phiVec 1 w : ℝ) : ℂ) +
      (if sg then Complex.I else -Complex.I) * ((phiVec 2 w : ℝ) : ℂ)
    v ≠ 0 ∧
    (∀ a : Fin 3, |k a| ≤ 1) ∧
    |ω| < Real.pi / 2 ∧
    ω ≠ 0 ∧
    cRh (Vs (Real.cos (k 0 / 2)) (Real.sin (k 0 / 2))
      (Real.cos (k 1 / 2)) (Real.sin (k 1 / 2))
      (Real.cos (k 2 / 2)) (Real.sin (k 2 / 2))) *ᵥ v = (-Complex.exp (-Complex.I * ω)) • v ∧
    threeVec v = ![0, 1, if sg then Complex.I else -Complex.I] := by
  intro k ω v
  have hk : ∀ a : Fin 3, |k a| ≤ 1 := fun a => by
    fin_cases a <;> simp [k, hp1]
  have hω_lt : |ω| < Real.pi / 2 := by
    have hhalf : |ω| ≤ 1 / 2 := by
      cases sg <;> simp only [ω, Bool.false_eq_true, ↓reduceIte, abs_div, abs_neg, abs_two] <;> linarith
    linarith [Real.two_le_pi]
  have hω_ne : ω ≠ 0 := by
    cases sg <;> simp [ω, hp0]
  have hthree : threeVec v = ![0, 1, if sg then Complex.I else -Complex.I] := by
    have horth : ∀ a b : Fin 3,
        ∑ w : W8, ((phiVec a w : ℝ) : ℂ) * ((phiVec b w : ℝ) : ℂ) = if a = b then 1 else 0 := by
      intro a b
      have h0 := walshVec_orthonormal (⟨a.val + 2, by omega⟩ : Fin 8) (⟨b.val + 2, by omega⟩ : Fin 8)
      have ha : walshVec ⟨a.val + 2, by omega⟩ = phiVec a := by
        fin_cases a <;> rfl
      have hb : walshVec ⟨b.val + 2, by omega⟩ = phiVec b := by
        fin_cases b <;> rfl
      rw [ha, hb] at h0
      have hsum : ∑ w : W8, ((phiVec a w : ℝ) : ℂ) * ((phiVec b w : ℝ) : ℂ) =
          ((phiVec a ⬝ᵥ phiVec b : ℝ) : ℂ) := by
        simp [dotProduct]
      rw [hsum, h0]
      fin_cases a <;> fin_cases b <;> simp
    have hsum_v : ∀ a : Fin 3, threeVec v a =
        (∑ w : W8, ((phiVec a w : ℝ) : ℂ) * ((phiVec 1 w : ℝ) : ℂ)) +
        (if sg then Complex.I else -Complex.I) *
          (∑ w : W8, ((phiVec a w : ℝ) : ℂ) * ((phiVec 2 w : ℝ) : ℂ)) := by
      intro a
      simp only [threeVec, v, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ => by ring
    ext a
    rw [hsum_v a, horth a 1, horth a 2]
    fin_cases a <;> cases sg <;> simp
  have hv0 : v ≠ 0 := by
    intro h
    have ht := hthree
    rw [h] at ht
    have h1 := congrFun ht 1
    simp [threeVec] at h1
  have hEig : cRh (Vs (Real.cos (k 0 / 2)) (Real.sin (k 0 / 2))
      (Real.cos (k 1 / 2)) (Real.sin (k 1 / 2))
      (Real.cos (k 2 / 2)) (Real.sin (k 2 / 2))) *ᵥ v = (-Complex.exp (-Complex.I * ω)) • v := by
    apply walshCoords_injective
    rw [← cR8_Vw_mulVec, Vw_eq]
    have hwalsh : walshCoords v =
        ![0, 0, 0, 1, if sg then Complex.I else -Complex.I, 0, 0, 0] := by
      have horthW : ∀ (i : Fin 8) (a : Fin 3),
          ∑ w : W8, ((walshVec i w : ℝ) : ℂ) * ((phiVec a w : ℝ) : ℂ) =
            if i.val = a.val + 2 then 1 else 0 := by
        intro i a
        have h0 := walshVec_orthonormal i (⟨a.val + 2, by omega⟩ : Fin 8)
        have ha : walshVec ⟨a.val + 2, by omega⟩ = phiVec a := by fin_cases a <;> rfl
        rw [ha] at h0
        have hsum : ∑ w : W8, ((walshVec i w : ℝ) : ℂ) * ((phiVec a w : ℝ) : ℂ) =
            ((walshVec i ⬝ᵥ phiVec a : ℝ) : ℂ) := by simp [dotProduct]
        rw [hsum, h0]
        by_cases h : i = ⟨a.val + 2, by omega⟩
        · subst h; simp
        · have hne : i.val ≠ a.val + 2 := fun hv => h (Fin.ext hv)
          simp [h, hne]
      have hcoord : ∀ i : Fin 8, walshCoords v i =
          (∑ w : W8, ((walshVec i w : ℝ) : ℂ) * ((phiVec 1 w : ℝ) : ℂ)) +
          (if sg then Complex.I else -Complex.I) *
            (∑ w : W8, ((walshVec i w : ℝ) : ℂ) * ((phiVec 2 w : ℝ) : ℂ)) := by
        intro i
        simp only [walshCoords, walshMatrixC, walshMatrix, v, Matrix.mulVec, dotProduct,
          Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.of_apply, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun w _ => by ring
      ext i
      rw [hcoord i, horthW i 1, horthW i 2]
      fin_cases i <;> simp
    have hwalsh' : walshMatrixC *ᵥ v =
        ![0, 0, 0, 1, if sg then Complex.I else -Complex.I, 0, 0, 0] := hwalsh
    unfold walshCoords
    rw [Matrix.mulVec_smul, hwalsh']
    have h0c : Real.cos (0 / 2) = 1 := by norm_num
    have h0s : Real.sin (0 / 2) = 0 := by norm_num
    cases sg
    · have hexp : Complex.exp (-Complex.I * (ω : ℂ)) =
          (Real.cos (p / 2) : ℂ) - Complex.I * (Real.sin (p / 2) : ℂ) := by
        have e : -Complex.I * (ω : ℂ) = ((-p / 2 : ℝ) : ℂ) * Complex.I := by
          simp only [ω, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
        rw [e, Complex.exp_ofReal_mul_I]
        rw [show (-p / 2 : ℝ) = -(p / 2) by ring, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      ext i
      rw [Pi.smul_apply, smul_eq_mul, hexp]
      fin_cases i <;>
      · simp only [cR8, VwExp, k, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
          Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          h0c, h0s, Bool.false_eq_true, ↓reduceIte]
        push_cast
        ring_nf
        try (simp only [Complex.I_sq]; ring)
    · have hexp : Complex.exp (-Complex.I * (ω : ℂ)) =
          (Real.cos (p / 2) : ℂ) + Complex.I * (Real.sin (p / 2) : ℂ) := by
        have e : -Complex.I * (ω : ℂ) = ((p / 2 : ℝ) : ℂ) * Complex.I := by
          simp only [ω, ↓reduceIte]; push_cast; ring
        rw [e, Complex.exp_ofReal_mul_I]
        ring
      ext i
      rw [Pi.smul_apply, smul_eq_mul, hexp]
      fin_cases i <;>
      · simp only [cR8, VwExp, k, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
          Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          h0c, h0s, ↓reduceIte]
        push_cast
        ring_nf
        try (simp only [Complex.I_sq]; ring)
  exact ⟨hv0, hk, hω_lt, hω_ne, hEig, hthree⟩

/-! ### 7. Collecting theorem `maxwell_from_the_tick` -/

/-- **Maxwell's equations from the tick's spin-one sector (`CRY-106`)**:
From the explicit three-vector components `phiVec` of `CombinedTick.Vs` (equal to `2 * MirrorLinks.s`
and spanning the `-1` eigenspace of `Vs 1 0 1 0 1 0`), on ANY moving-band eigenstate `v ≠ 0`
in the small-momentum regime `∀ a, |k a| ≤ 1`:
1. `threeVec v ≠ 0` (`Fnorm > 0`), `sPlus v = 0`, and `cos (2ω) = cos k₀ cos k₁ cos k₂`.
2. In momentum space, `F0 = star (threeVec v) = E0 + I B0` satisfies the spin-one Maxwell
   operator equation of `LightFromSpinOne.maxwell_iff` (`ω F0 = (1/2) (Sk k *ᵥ F0)`) up to
   `(5 / 16) * kNorm ^ 3 * Fnorm`, and both `k · E0` and `k · B0` vanish up to
   `(1 / 4) * kNorm ^ 3 * Fnorm`.
3. In space-time `(t, x)`, the fields `E := E_field k ω v` and `B := B_field k ω v` built from
   the tick's solution `waveState k ω v` satisfy ALL FOUR Maxwell equations:
   - `|∂_t E - (1/2) ∇ × B| ≤ (5 / 16) * kNorm ^ 3 * Fnorm`,
   - `|∂_t B + (1/2) ∇ × E| ≤ (5 / 16) * kNorm ^ 3 * Fnorm`,
   - `|∇ · E| ≤ (1 / 4) * kNorm ^ 3 * Fnorm`,
   - `|∇ · B| ≤ (1 / 4) * kNorm ^ 3 * Fnorm`.
4. Over one discrete tick `t ↦ t + 1`, the staggered fields satisfy the discrete curl equations
   up to `(5 / 4) * kNorm ^ 2 * Fnorm`.
5. Non-vacuous eigenstates exist on every coordinate axis (`axis_moving_band_witness`). -/
theorem maxwell_from_the_tick
    (k : Fin 3 → ℝ) (hk : ∀ a : Fin 3, |k a| ≤ 1)
    (ω : ℝ) (hω_lt : |ω| < Real.pi / 2) (hω_ne : ω ≠ 0)
    (v : W8 → ℂ) (hv0 : v ≠ 0)
    (hEig : cRh (Vs (Real.cos (k 0 / 2)) (Real.sin (k 0 / 2))
        (Real.cos (k 1 / 2)) (Real.sin (k 1 / 2))
        (Real.cos (k 2 / 2)) (Real.sin (k 2 / 2))) *ᵥ v = (-Complex.exp (-Complex.I * ω)) • v) :
    let kNorm := Real.sqrt (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)
    let F0 : Fin 3 → ℂ := fun a => star (threeVec v a)
    let E0 : Fin 3 → ℝ := fun a => (F0 a).re
    let B0 : Fin 3 → ℝ := fun a => (F0 a).im
    let Fnorm := Real.sqrt (‖F0 0‖ ^ 2 + ‖F0 1‖ ^ 2 + ‖F0 2‖ ^ 2)
    -- (1) Spin-one sector identification & band law
    (∀ a : Fin 3, Vs 1 0 1 0 1 0 *ᵥ phiVec a = -phiVec a) ∧
    sPlus v = 0 ∧
    0 < Fnorm ∧
    Real.cos (2 * ω) = Real.cos (k 0) * Real.cos (k 1) * Real.cos (k 2) ∧
    -- (2) Spin-one Maxwell form (`LightFromSpinOne.Sk`, `maxwell_iff`) in momentum space
    (∀ i : Fin 3, ‖((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) i‖ ≤
      (5 / 16) * kNorm ^ 3 * Fnorm) ∧
    (∀ i : Fin 3, |ω * E0 i + (1 / 2) * crossR k B0 i| ≤ (5 / 16) * kNorm ^ 3 * Fnorm) ∧
    (∀ i : Fin 3, |ω * B0 i - (1 / 2) * crossR k E0 i| ≤ (5 / 16) * kNorm ^ 3 * Fnorm) ∧
    |dotR k E0| ≤ (1 / 4) * kNorm ^ 3 * Fnorm ∧
    |dotR k B0| ≤ (1 / 4) * kNorm ^ 3 * Fnorm ∧
    -- (3) Exact tick evolution & all four space-time Maxwell equations with proven remainders
    (∀ (t : ℤ) (x : Fin 3 → ℝ),
      waveState k ω v (t + 1) x =
        cRh (Vs (Real.cos (k 0 / 2)) (Real.sin (k 0 / 2))
          (Real.cos (k 1 / 2)) (Real.sin (k 1 / 2))
          (Real.cos (k 2 / 2)) (Real.sin (k 2 / 2))) *ᵥ waveState k ω v t x) ∧
    (∀ (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3),
      |dt (E_field k ω v) t x i - (1 / 2) * curlField (B_field k ω v) t x i| ≤
        (5 / 16) * kNorm ^ 3 * Fnorm) ∧
    (∀ (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3),
      |dt (B_field k ω v) t x i + (1 / 2) * curlField (E_field k ω v) t x i| ≤
        (5 / 16) * kNorm ^ 3 * Fnorm) ∧
    (∀ (t : ℝ) (x : Fin 3 → ℝ),
      |divField (E_field k ω v) t x| ≤ (1 / 4) * kNorm ^ 3 * Fnorm) ∧
    (∀ (t : ℝ) (x : Fin 3 → ℝ),
      |divField (B_field k ω v) t x| ≤ (1 / 4) * kNorm ^ 3 * Fnorm) ∧
    -- (4) Discrete one-tick Maxwell curl equations
    (∀ (t : ℤ) (x : Fin 3 → ℝ) (i : Fin 3),
      |E_field k ω v ((t + 1 : ℤ) : ℝ) x i - E_field k ω v (t : ℝ) x i -
        (1 / 2) * curlField (B_field k ω v) (t : ℝ) x i| ≤ (5 / 4) * kNorm ^ 2 * Fnorm) ∧
    (∀ (t : ℤ) (x : Fin 3 → ℝ) (i : Fin 3),
      |B_field k ω v ((t + 1 : ℤ) : ℝ) x i - B_field k ω v (t : ℝ) x i +
        (1 / 2) * curlField (E_field k ω v) (t : ℝ) x i| ≤ (5 / 4) * kNorm ^ 2 * Fnorm) := by
  intro kNorm F0 E0 B0 Fnorm
  obtain ⟨hcos2, hs0, hFnorm_pos, hdiv_bound, hcurl_bound⟩ :=
    momentum_maxwell_bounds hk hω_lt hω_ne v hv0 hEig
  have hpp : pp (Real.cos (k 0 / 2)) (Real.sin (k 0 / 2)) (Real.cos (k 1 / 2))
      (Real.sin (k 1 / 2)) (Real.cos (k 2 / 2)) (Real.sin (k 2 / 2)) =
      Real.cos (k 0) * Real.cos (k 1) * Real.cos (k 2) := by
    have e : ∀ x : ℝ, Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 = Real.cos x := fun x => by
      have := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at this
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    simp only [pp, ← sq, e]
  rw [hpp] at hcos2
  set remCurl := (5 / 16) * kNorm ^ 3 * Fnorm
  set remDiv := (1 / 4) * kNorm ^ 3 * Fnorm
  have hcomp_curl : ∀ i : Fin 3,
      ‖((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) i‖ ≤ remCurl := fun i => by
    have h1 : ‖((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) i‖ ^ 2 ≤
        ∑ a : Fin 3, ‖((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) a‖ ^ 2 :=
      Finset.single_le_sum
        (fun a _ => sq_nonneg ‖((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) a‖)
        (Finset.mem_univ i)
    calc ‖((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) i‖
        = Real.sqrt (‖((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) i‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (∑ a : Fin 3, ‖((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) a‖ ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ ≤ remCurl := hcurl_bound
  have hSk_eq : ∀ i : Fin 3,
      ((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) i =
        ((ω * E0 i + (1 / 2) * crossR k B0 i : ℝ) : ℂ) +
          Complex.I * ((ω * B0 i - (1 / 2) * crossR k E0 i : ℝ) : ℂ) := by
    intro i
    have hF0_eq : F0 = fun a => (E0 a : ℂ) + Complex.I * (B0 a : ℂ) := by
      ext a
      apply Complex.ext <;> simp [E0, B0]
    rw [hF0_eq]
    fin_cases i <;>
      simp [Sk, Sx, Sy, Sz, ofR, crossR, dotProduct, Fin.sum_univ_three] <;>
      apply Complex.ext <;> simp <;> ring
  have hdiv0 : ‖∑ a : Fin 3, (k a : ℂ) * F0 a‖ ≤ remDiv := by
    have hstar : ∑ a : Fin 3, (k a : ℂ) * F0 a = star (∑ a : Fin 3, (k a : ℂ) * threeVec v a) := by
      simp only [F0, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [hstar, norm_star]
    exact hdiv_bound
  have hdiv_eq : ∑ a : Fin 3, (k a : ℂ) * F0 a = (dotR k E0 : ℂ) + Complex.I * (dotR k B0 : ℂ) := by
    simp only [Fin.sum_univ_three, dotR, E0, B0]
    apply Complex.ext <;> simp <;> ring
  have hphase_curl : ∀ (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3),
      ‖-Complex.I * ω * F_field k ω v t x i +
        (1 / 2 : ℂ) * cross (ofR k) (F_field k ω v t x) i‖ ≤ remCurl := by
    intro t x i
    set ph : ℂ := Complex.exp (Complex.I * (dotR k x - ω * t))
    have hph_norm : ‖ph‖ = 1 := by
      change ‖Complex.exp (Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * (t : ℂ)))‖ = 1
      rw [show Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * (t : ℂ)) =
          ((dotR k x - ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hF_eq : ∀ a : Fin 3, F_field k ω v t x a = ph * threeVec v a := fun a => rfl
    have hcross_ph : cross (ofR k) (F_field k ω v t x) i = ph * cross (ofR k) (threeVec v) i := by
      fin_cases i <;> simp [cross, hF_eq] <;> ring
    have hI : (-Complex.I * (ω : ℂ) * F_field k ω v t x i +
        (1 / 2 : ℂ) * cross (ofR k) (F_field k ω v t x) i) =
        -ph * ((Complex.I * (ω : ℂ)) • threeVec v - (1 / 2 : ℂ) • cross (ofR k) (threeVec v)) i := by
      rw [hF_eq i, hcross_ph]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hI, norm_mul, norm_neg, hph_norm, one_mul]
    have hconj_eq : ‖((Complex.I * (ω : ℂ)) • threeVec v - (1 / 2 : ℂ) • cross (ofR k) (threeVec v)) i‖ =
        ‖((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) i‖ := by
      rw [Sk_mulVec_eq_cross (ofR k) F0]
      have hcross_conj : cross (ofR k) F0 i = star (cross (ofR k) (threeVec v) i) := by
        fin_cases i <;>
          simp [cross, ofR, F0, star_sub, star_mul, Complex.conj_ofReal, mul_comm]
      have hI' : ‖Complex.I * ((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Complex.I • cross (ofR k) F0)) i‖ =
          ‖((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Complex.I • cross (ofR k) F0)) i‖ := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
      rw [← hI']
      have hstar : Complex.I * ((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Complex.I • cross (ofR k) F0)) i =
          -star (((Complex.I * (ω : ℂ)) • threeVec v - (1 / 2 : ℂ) • cross (ofR k) (threeVec v)) i) := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcross_conj]
        simp only [F0, star_sub, star_mul, Complex.star_def, Complex.conj_I,
          Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hstar, norm_neg, norm_star]
    rw [hconj_eq]
    exact hcomp_curl i
  have hphase_div : ∀ (t : ℝ) (x : Fin 3 → ℝ),
      ‖Complex.I * ∑ a : Fin 3, (k a : ℂ) * F_field k ω v t x a‖ ≤ remDiv := by
    intro t x
    set ph : ℂ := Complex.exp (Complex.I * (dotR k x - ω * t))
    have hph_norm : ‖ph‖ = 1 := by
      change ‖Complex.exp (Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * (t : ℂ)))‖ = 1
      rw [show Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * (t : ℂ)) =
          ((dotR k x - ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hsum : ∑ a : Fin 3, (k a : ℂ) * F_field k ω v t x a =
        ph * ∑ a : Fin 3, (k a : ℂ) * threeVec v a := by
      simp only [F_field, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsum, norm_mul, Complex.norm_I, one_mul, norm_mul, hph_norm, one_mul]
    exact hdiv_bound
  -- Prepare discrete one-tick error bound: `|e^{-I ω} - 1 + I ω| ≤ (5 / 8) * kNorm ^ 2`
  have hdisc_scalar : ‖Complex.exp (-Complex.I * ω) - 1 + Complex.I * ω‖ ≤ (5 / 8) * kNorm ^ 2 := by
    have hk2_nonneg : 0 ≤ k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by positivity
    have hkNorm_eq : kNorm ^ 2 = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := Real.sq_sqrt hk2_nonneg
    obtain ⟨hk2_le3, hkNorm_le2, _⟩ := sum_sq_k_bounds hk
    have hcos_pos : 0 < Real.cos ω := Real.cos_pos_of_mem_Ioo (abs_lt.mp hω_lt)
    obtain ⟨_, _, hω_le⟩ := dispersion_bounds hk hω_lt (by rw [hpp]; exact hcos2)
    have hsin_sq : Real.sin ω ^ 2 ≤ kNorm ^ 2 / 4 := by
      have h1 : 2 * Real.sin ω ^ 2 = 1 - Real.cos (2 * ω) := by
        linarith [Real.cos_two_mul ω, Real.sin_sq_add_cos_sq ω]
      have h2 := one_sub_prod3_cos_le (k 0) (k 1) (k 2)
      rw [← hcos2, ← hkNorm_eq] at h2
      linarith
    have h1_cos : |Real.cos ω - 1| ≤ kNorm ^ 2 / 4 := by
      have hle : 1 - Real.cos ω ≤ 1 - Real.cos ω ^ 2 := by
        nlinarith [Real.cos_le_one ω]
      have hsq_eq : 1 - Real.cos ω ^ 2 = Real.sin ω ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq ω]
      have hnonneg : 0 ≤ 1 - Real.cos ω := sub_nonneg.mpr (Real.cos_le_one ω)
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
      linarith
    have hω_sin : |ω - Real.sin ω| ≤ (1 / 3) * kNorm ^ 2 := by
      have hs := abs_sin_sub_self_le ω
      rw [abs_sub_comm] at hs
      have hp : |ω| ^ 3 ≤ kNorm ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hω_le 3
      have hk3 : kNorm ^ 3 / 6 ≤ (1 / 3) * kNorm ^ 2 := by
        have hk2_nn : 0 ≤ kNorm ^ 2 := sq_nonneg _
        calc kNorm ^ 3 / 6 = (kNorm * kNorm ^ 2) / 6 := by ring
          _ ≤ (2 * kNorm ^ 2) / 6 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkNorm_le2 hk2_nn) (by norm_num)
          _ = (1 / 3) * kNorm ^ 2 := by ring
      linarith
    have he : Complex.exp (-Complex.I * ω) - 1 + Complex.I * ω =
        ((Real.cos ω - 1 : ℝ) : ℂ) + Complex.I * ((ω - Real.sin ω : ℝ) : ℂ) := by
      have e' : -Complex.I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [e', Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [he]
    calc ‖((Real.cos ω - 1 : ℝ) : ℂ) + Complex.I * ((ω - Real.sin ω : ℝ) : ℂ)‖
        ≤ ‖((Real.cos ω - 1 : ℝ) : ℂ)‖ + ‖Complex.I * ((ω - Real.sin ω : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = |Real.cos ω - 1| + |ω - Real.sin ω| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ kNorm ^ 2 / 4 + (1 / 3) * kNorm ^ 2 := add_le_add h1_cos hω_sin
      _ ≤ (5 / 8) * kNorm ^ 2 := by linarith [sq_nonneg kNorm]
  have hnorm_disc : ∀ (t : ℤ) (x : Fin 3 → ℝ) (i : Fin 3),
      ‖(Complex.exp (-Complex.I * ω) - 1) * F_field k ω v (t : ℝ) x i +
        (1 / 2 : ℂ) * cross (ofR k) (F_field k ω v (t : ℝ) x) i‖ ≤
        (5 / 4) * kNorm ^ 2 * Fnorm := by
    intro t x i
    have hsplit : (Complex.exp (-Complex.I * ω) - 1) * F_field k ω v (t : ℝ) x i +
        (1 / 2 : ℂ) * cross (ofR k) (F_field k ω v (t : ℝ) x) i =
        (Complex.exp (-Complex.I * ω) - 1 + Complex.I * ω) * F_field k ω v (t : ℝ) x i +
        (-Complex.I * ω * F_field k ω v (t : ℝ) x i +
          (1 / 2 : ℂ) * cross (ofR k) (F_field k ω v (t : ℝ) x) i) := by ring
    have hF_le : ‖F_field k ω v (t : ℝ) x i‖ ≤ Fnorm := by
      have hph : ‖Complex.exp (Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * ((t : ℝ) : ℂ)))‖ = 1 := by
        rw [show Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * ((t : ℝ) : ℂ)) =
            ((dotR k x - ω * (t : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have he : ‖F_field k ω v (t : ℝ) x i‖ = ‖threeVec v i‖ := by
        unfold F_field
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, hph, one_mul]
      rw [he]
      have hsq : ‖threeVec v i‖ ^ 2 ≤ ‖F0 0‖ ^ 2 + ‖F0 1‖ ^ 2 + ‖F0 2‖ ^ 2 := by
        have hF0 : ∀ a, ‖F0 a‖ ^ 2 = ‖threeVec v a‖ ^ 2 := fun a => by simp [F0]
        rw [hF0 0, hF0 1, hF0 2, ← Fin.sum_univ_three (fun a => ‖threeVec v a‖ ^ 2)]
        exact Finset.single_le_sum (fun a _ => sq_nonneg ‖threeVec v a‖) (Finset.mem_univ i)
      calc ‖threeVec v i‖ = Real.sqrt (‖threeVec v i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Fnorm := Real.sqrt_le_sqrt hsq
    rw [hsplit]
    have h1 : ‖(Complex.exp (-Complex.I * ω) - 1 + Complex.I * ω) * F_field k ω v (t : ℝ) x i‖ ≤
        (5 / 8) * kNorm ^ 2 * Fnorm := by
      rw [norm_mul]
      exact mul_le_mul hdisc_scalar hF_le (norm_nonneg _) (by positivity)
    have h2 := hphase_curl (t : ℝ) x i
    have hk_le2 : kNorm ≤ 2 := (sum_sq_k_bounds hk).2.1
    have hrem_le : remCurl ≤ (5 / 8) * kNorm ^ 2 * Fnorm := by
      have hk2_nn : 0 ≤ kNorm ^ 2 := sq_nonneg _
      have hF_nn : 0 ≤ Fnorm := Real.sqrt_nonneg _
      calc remCurl = (5 / 16) * (kNorm * kNorm ^ 2) * Fnorm := by ring
        _ ≤ (5 / 16) * (2 * kNorm ^ 2) * Fnorm :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_le2 hk2_nn) (by norm_num))
              hF_nn
        _ = (5 / 8) * kNorm ^ 2 * Fnorm := by ring
    linarith [norm_add_le
      ((Complex.exp (-Complex.I * ω) - 1 + Complex.I * ω) * F_field k ω v (t : ℝ) x i)
      (-Complex.I * ω * F_field k ω v (t : ℝ) x i +
        (1 / 2 : ℂ) * cross (ofR k) (F_field k ω v (t : ℝ) x) i)]
  refine ⟨fun a => (Vs_zero_phiVec a).2.2, hs0, hFnorm_pos, hcos2, hcomp_curl, ?_, ?_, ?_, ?_,
    fun t x => waveState_solves_tick k ω v hEig t x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hre := (Complex.abs_re_le_norm (((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) i)).trans
      (hcomp_curl i)
    rw [hSk_eq i] at hre
    simpa using hre
  · intro i
    have him := (Complex.abs_im_le_norm (((ω : ℂ) • F0 - (1 / 2 : ℂ) • (Sk (ofR k) *ᵥ F0)) i)).trans
      (hcomp_curl i)
    rw [hSk_eq i] at him
    simpa using him
  · have hre := (Complex.abs_re_le_norm (∑ a : Fin 3, (k a : ℂ) * F0 a)).trans hdiv0
    rw [hdiv_eq] at hre
    simpa using hre
  · have him := (Complex.abs_im_le_norm (∑ a : Fin 3, (k a : ℂ) * F0 a)).trans hdiv0
    rw [hdiv_eq] at him
    simpa using him
  · intro t x i
    obtain ⟨hdtE, _, _, hdxB⟩ := E_B_deriv_formulas k ω v t x
    have hdiff_eq : dt (E_field k ω v) t x i - (1 / 2) * curlField (B_field k ω v) t x i =
        (-Complex.I * ω * F_field k ω v t x i +
          (1 / 2 : ℂ) * cross (ofR k) (F_field k ω v t x) i).re := by
      rw [hdtE i]
      fin_cases i <;>
        simp [curlField, hdxB, cross, ofR] <;> ring
    rw [hdiff_eq]
    exact (Complex.abs_re_le_norm _).trans (hphase_curl t x i)
  · intro t x i
    obtain ⟨_, hdtB, hdxE, _⟩ := E_B_deriv_formulas k ω v t x
    have hdiff_eq : dt (B_field k ω v) t x i + (1 / 2) * curlField (E_field k ω v) t x i =
        -(-Complex.I * ω * F_field k ω v t x i +
          (1 / 2 : ℂ) * cross (ofR k) (F_field k ω v t x) i).im := by
      rw [hdtB i]
      fin_cases i <;>
        simp [curlField, hdxE, cross, ofR] <;> ring
    rw [hdiff_eq, abs_neg]
    exact (Complex.abs_im_le_norm _).trans (hphase_curl t x i)
  · intro t x
    obtain ⟨_, _, hdxE, _⟩ := E_B_deriv_formulas k ω v t x
    have hdiv_st : divField (E_field k ω v) t x =
        (Complex.I * ∑ a : Fin 3, (k a : ℂ) * F_field k ω v t x a).re := by
      simp [divField, hdxE, Fin.sum_univ_three]; ring
    rw [hdiv_st]
    exact (Complex.abs_re_le_norm _).trans (hphase_div t x)
  · intro t x
    obtain ⟨_, _, _, hdxB⟩ := E_B_deriv_formulas k ω v t x
    have hdiv_st : divField (B_field k ω v) t x =
        -(Complex.I * ∑ a : Fin 3, (k a : ℂ) * F_field k ω v t x a).im := by
      simp [divField, hdxB, Fin.sum_univ_three]; ring
    rw [hdiv_st, abs_neg]
    exact (Complex.abs_im_le_norm _).trans (hphase_div t x)
  · intro t x i
    obtain ⟨_, _, _, hdxB⟩ := E_B_deriv_formulas k ω v (t : ℝ) x
    have hstep : F_field k ω v ((t + 1 : ℤ) : ℝ) x i - F_field k ω v (t : ℝ) x i =
        (Complex.exp (-Complex.I * ω) - 1) * F_field k ω v (t : ℝ) x i := by
      simp only [F_field, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [show Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * ((t : ℂ) + 1)) =
          Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * (t : ℂ)) + (-Complex.I * ω) by ring,
        Complex.exp_add]
      ring
    have hre : E_field k ω v ((t + 1 : ℤ) : ℝ) x i - E_field k ω v (t : ℝ) x i -
        (1 / 2) * curlField (B_field k ω v) (t : ℝ) x i =
        ((Complex.exp (-Complex.I * ω) - 1) * F_field k ω v (t : ℝ) x i +
          (1 / 2 : ℂ) * cross (ofR k) (F_field k ω v (t : ℝ) x) i).re := by
      have e1 : E_field k ω v ((t + 1 : ℤ) : ℝ) x i - E_field k ω v (t : ℝ) x i =
          (F_field k ω v ((t + 1 : ℤ) : ℝ) x i - F_field k ω v (t : ℝ) x i).re := by
        simp [E_field]
      rw [e1, hstep]
      fin_cases i <;> simp [curlField, hdxB, cross, ofR] <;> ring
    rw [hre]
    exact (Complex.abs_re_le_norm _).trans (hnorm_disc t x i)
  · intro t x i
    obtain ⟨_, _, hdxE, _⟩ := E_B_deriv_formulas k ω v (t : ℝ) x
    have hstep : F_field k ω v ((t + 1 : ℤ) : ℝ) x i - F_field k ω v (t : ℝ) x i =
        (Complex.exp (-Complex.I * ω) - 1) * F_field k ω v (t : ℝ) x i := by
      simp only [F_field, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [show Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * ((t : ℂ) + 1)) =
          Complex.I * ((dotR k x : ℂ) - (ω : ℂ) * (t : ℂ)) + (-Complex.I * ω) by ring,
        Complex.exp_add]
      ring
    have him : B_field k ω v ((t + 1 : ℤ) : ℝ) x i - B_field k ω v (t : ℝ) x i +
        (1 / 2) * curlField (E_field k ω v) (t : ℝ) x i =
        -((Complex.exp (-Complex.I * ω) - 1) * F_field k ω v (t : ℝ) x i +
          (1 / 2 : ℂ) * cross (ofR k) (F_field k ω v (t : ℝ) x) i).im := by
      have e1 : B_field k ω v ((t + 1 : ℤ) : ℝ) x i - B_field k ω v (t : ℝ) x i =
          -(F_field k ω v ((t + 1 : ℤ) : ℝ) x i - F_field k ω v (t : ℝ) x i).im := by
        simp [B_field]; ring
      rw [e1, hstep]
      fin_cases i <;> simp [curlField, hdxE, cross, ofR] <;> ring
    rw [him, abs_neg]
    exact (Complex.abs_im_le_norm _).trans (hnorm_disc t x i)

end

end Physics.Matter.MaxwellFromTheTick

#print axioms Physics.Matter.MaxwellFromTheTick.maxwell_from_the_tick
