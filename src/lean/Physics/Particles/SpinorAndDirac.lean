import Mathlib
import Physics.SpaceTime.Core

/-!
# Clean-lattice `E_{12}` `SU(64)` Factorization, `T_9` Bridge, `Spin(1,3)` Dirac Algebra, and `l = 3` Fermion-Doubling Gap

**Records:** CRY-075, CRY-108, CRY-417
**Shows:**
- `E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac` (`CRY-075`, `CRY-088`, `CRY-171`): Lifts `Weil16.hatT 0..8` and `Spinor32 And Euler.T32` to `T64 0..12`, proves exact `E_{13}` commutation/anticommutation (`adjE13`), `permB` Kronecker factorization into `ℂ^{16} ⊗ ℂ^4` with `T_9 = hatT 8 ⊗ z32_4`, full.
- `E12_L3_S9Minus_SpacetimeParity_And_FermionDoubling_L240_Gap` (`CRY-108`): Certifies all three `A_3` Freudenthal weight systems (`[3,0,0]`, `[1,1,0]`, `[0,0,1]`), arithmetic `s_9 = -1` parity, `{0, pi}^3` Brillouin-zone chirality cancellation, and strict positivity of `L240_corner` on all `7` nonzero doubler corners.
**Does not show:**
- No continuum quantum field theory, renormalization, or comparisons with measured physical constants. Textbook mathematics: `M_2 ⊗ M_{16} ⊗ M_2` Kronecker factorization, `sp(4)`, `sl(2, ℂ)`, Dirac Clifford algebra, `A_3` Freudenthal weight tables, and Nielsen-Ninomiya `{0, pi}^3` chirality sum.
- 1 Dec 2026: audit (.md): a textbook statement proven on hand-written objects (a hypercube corner count and a hand-projected Laplacian, with no walk shown to have the doublers); kept as a top-down target, not earned on the E8 construction.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.SpinorAndDirac

open Matrix BigOperators
open scoped Kronecker
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.Core

/-! ## §1 `E_{12}` `SU(64) = ℂ^{16} ⊗ ℂ^4` Factorization, `T_9` Bridge, `Spin(1,3)` & Dirac (`CRY-075`, `CRY-088`, `CRY-171`) -/

def e16x2 : Fin 16 × Fin 2 ≃ Fin 32 where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  left_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv i := Fin.ext (by dsimp; omega)

def permB : (Fin 2 × Fin 16 × Fin 2) ≃ (Fin 16 × (Fin 2 × Fin 2)) where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun y := (y.2.1, (y.1, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private lemma reindex_e16x2_kron (A : Matrix (Fin 16) (Fin 16) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix.reindex e16x2.symm e16x2.symm (Spinor32AndEuler.kron16x2 A B) = A ⊗ₖ B := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [Matrix.reindex_apply, Equiv.symm_symm, e16x2, Spinor32AndEuler.kron16x2,
    Matrix.kronecker_apply]
  have hd1 : (2 * a1.val + a2.val) / 2 = a1.val := by omega
  have hm1 : (2 * a1.val + a2.val) % 2 = a2.val := by omega
  have hd2 : (2 * b1.val + b2.val) / 2 = b1.val := by omega
  have hm2 : (2 * b1.val + b2.val) % 2 = b2.val := by omega
  simp [hd1, hm1, hd2, hm2]

private lemma reindex_permB_kron {R : Type*} [CommRing R]
    (X : Matrix (Fin 2) (Fin 2) R) (Y : Matrix (Fin 16) (Fin 16) R) (Z : Matrix (Fin 2) (Fin 2) R) :
    Matrix.reindex permB permB (X ⊗ₖ (Y ⊗ₖ Z)) = Y ⊗ₖ (X ⊗ₖ Z) := by
  ext ⟨b1, a1, c1⟩ ⟨b2, a2, c2⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, permB, Equiv.coe_fn_symm_mk,
    Matrix.kronecker_apply]
  ring

private lemma reindex_conjTranspose {R : Type*} [Star R] {m n : Type*} (e : m ≃ n)
    (A : Matrix m m R) :
    (Matrix.reindex e e A)ᴴ = Matrix.reindex e e Aᴴ := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.conjTranspose_apply]

def matI2Z : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, 1]]
def matSXZ : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![1, 0]]
def matSZZ : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, -1]]
def matJ2Z : Matrix (Fin 2) (Fin 2) ℤ := ![![0, -1], ![1, 0]]

private lemma matI2_eq : Spinor32AndEuler.matI2 = matI2Z := by decide
private lemma matSZ_eq : Spinor32AndEuler.matSZ = matSZZ := by decide
private lemma matJ2_eq : Spinor32AndEuler.matJ2 = matJ2Z := by decide

private def matI2C : Matrix (Fin 2) (Fin 2) ℂ := giC matI2Z 0
private def matSXC : Matrix (Fin 2) (Fin 2) ℂ := giC matSXZ 0
private def matSZC : Matrix (Fin 2) (Fin 2) ℂ := giC matSZZ 0

private lemma matI2Z_eq_one : matI2Z = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma matI2C_eq_one : matI2C = 1 := by
  unfold matI2C; rw [matI2Z_eq_one, giC_one]

def T32_kron (k : Fin 10) : Matrix (Fin 16 × Fin 2) (Fin 16 × Fin 2) ℤ :=
  Matrix.reindex e16x2.symm e16x2.symm (Spinor32AndEuler.T32 k)

def Z32_kron : Matrix (Fin 16 × Fin 2) (Fin 16 × Fin 2) ℤ :=
  Matrix.reindex e16x2.symm e16x2.symm Spinor32AndEuler.Z32

private lemma T32_kron_factor :
    (∀ k : Fin 8, T32_kron ⟨k.val, by omega⟩ = hatT ⟨k.val, by omega⟩ ⊗ₖ matI2Z) ∧
    T32_kron 8 = hatT 8 ⊗ₖ matSZZ ∧
    T32_kron 9 = (1 : Matrix (Fin 16) (Fin 16) ℤ) ⊗ₖ matJ2Z ∧
    Z32_kron = (1 : Matrix (Fin 16) (Fin 16) ℤ) ⊗ₖ matSZZ := by
  have hK := Spinor32AndEuler.T32_eq_kron
  refine ⟨fun k => ?_, ?_, ?_, ?_⟩
  · dsimp only [T32_kron]; rw [hK.1 k, matI2_eq, reindex_e16x2_kron]
  · dsimp only [T32_kron]; rw [hK.2.1, matSZ_eq, reindex_e16x2_kron]
  · dsimp only [T32_kron]; rw [hK.2.2.1, matJ2_eq, reindex_e16x2_kron]
  · dsimp only [Z32_kron]; rw [hK.2.2.2, matSZ_eq, reindex_e16x2_kron]

private def T64_base : Fin 12 → Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ
  | ⟨0, _⟩ => matI2C ⊗ₖ (T32_kron 0).map (Int.cast : ℤ → ℂ)
  | ⟨1, _⟩ => matI2C ⊗ₖ (T32_kron 1).map (Int.cast : ℤ → ℂ)
  | ⟨2, _⟩ => matI2C ⊗ₖ (T32_kron 2).map (Int.cast : ℤ → ℂ)
  | ⟨3, _⟩ => matI2C ⊗ₖ (T32_kron 3).map (Int.cast : ℤ → ℂ)
  | ⟨4, _⟩ => matI2C ⊗ₖ (T32_kron 4).map (Int.cast : ℤ → ℂ)
  | ⟨5, _⟩ => matI2C ⊗ₖ (T32_kron 5).map (Int.cast : ℤ → ℂ)
  | ⟨6, _⟩ => matI2C ⊗ₖ (T32_kron 6).map (Int.cast : ℤ → ℂ)
  | ⟨7, _⟩ => matI2C ⊗ₖ (T32_kron 7).map (Int.cast : ℤ → ℂ)
  | ⟨8, _⟩ => matI2C ⊗ₖ (T32_kron 8).map (Int.cast : ℤ → ℂ)
  | ⟨9, _⟩ => matI2C ⊗ₖ (T32_kron 9).map (Int.cast : ℤ → ℂ)
  | ⟨10, _⟩ => Complex.I • (matSZC ⊗ₖ Z32_kron.map (Int.cast : ℤ → ℂ))
  | ⟨11, _⟩ => Complex.I • (matSXC ⊗ₖ (1 : Matrix (Fin 16 × Fin 2) (Fin 16 × Fin 2) ℂ))

def T64 (i : Fin 13) : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ :=
  if h : i.val < 12 then T64_base ⟨i.val, h⟩
  else T64_base 1 * T64_base 4 * T64_base 6 * T64_base 8 * T64_base 10

noncomputable def U64 (k : Fin 13) : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 + T64 k)

def Z32_64 : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ :=
  matI2C ⊗ₖ Z32_kron.map (Int.cast : ℤ → ℂ)

def PF16_64 : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ :=
  matI2C ⊗ₖ ((PF16 ⊗ₖ matI2Z).map (Int.cast : ℤ → ℂ))

def t10_4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := giC (matI2Z ⊗ₖ matJ2Z) 0
def t11_4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := giC 0 (matSZZ ⊗ₖ matSZZ)
def t12_4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := giC 0 (matSXZ ⊗ₖ matI2Z)
def t13_4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := giC 0 (matSZZ ⊗ₖ matI2Z)
def z32_4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := giC (matI2Z ⊗ₖ matSZZ) 0
def Omega4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := giC 0 (matJ2Z ⊗ₖ matI2Z)

private lemma hatT1468_eq_one : hatT 1 * hatT 4 * hatT 6 * hatT 8 = 1 := by
  have h : matMulL (matMulL (matMulL (hatTL 1) (hatTL 4)) (hatTL 6)) (hatTL 8) = oneL := by
    decide +kernel
  rw [← toMat16_hatTL 1, ← toMat16_hatTL 4, ← toMat16_hatTL 6, ← toMat16_hatTL 8,
    ← toMat16_mul, ← toMat16_mul, ← toMat16_mul, h, toMat16_oneL]

private lemma T64_lt8_kron (k : Fin 8) :
    T64 ⟨k.val, by omega⟩ = matI2C ⊗ₖ (T32_kron ⟨k.val, by omega⟩).map (Int.cast : ℤ → ℂ) := by
  fin_cases k <;> rfl

private lemma T64_factorization :
    (∀ k : Fin 8, Matrix.reindex permB permB (T64 ⟨k.val, by omega⟩) =
      (hatT ⟨k.val, by omega⟩).map (Int.cast : ℤ → ℂ) ⊗ₖ 1) ∧
    Matrix.reindex permB permB (T64 8) = (hatT 8).map (Int.cast : ℤ → ℂ) ⊗ₖ z32_4 ∧
    Matrix.reindex permB permB (T64 9) = 1 ⊗ₖ t10_4 ∧
    Matrix.reindex permB permB (T64 10) = 1 ⊗ₖ t11_4 ∧
    Matrix.reindex permB permB (T64 11) = 1 ⊗ₖ t12_4 ∧
    Matrix.reindex permB permB (T64 12) = 1 ⊗ₖ t13_4 ∧
    Matrix.reindex permB permB Z32_64 = 1 ⊗ₖ z32_4 ∧
    Matrix.reindex permB permB PF16_64 = PF16.map (Int.cast : ℤ → ℂ) ⊗ₖ 1 := by
  have h1 : matI2Z.map (Int.cast : ℤ → ℂ) = 1 := by
    rw [matI2Z_eq_one, intCast_matrix_one_gen]
  have hz : matI2C ⊗ₖ matSZZ.map (Int.cast : ℤ → ℂ) = z32_4 := by
    simp [matI2C, z32_4, giC, intCast_kronecker]
  have ht10 : matI2C ⊗ₖ matJ2Z.map (Int.cast : ℤ → ℂ) = t10_4 := by
    simp [matI2C, t10_4, giC, intCast_kronecker]
  have ht11 : Complex.I • (matSZC ⊗ₖ matSZZ.map (Int.cast : ℤ → ℂ)) = t11_4 := by
    simp [matSZC, t11_4, giC, intCast_kronecker]
  have ht12 : Complex.I • (matSXC  ⊗ₖ matI2Z.map (Int.cast : ℤ → ℂ)) = t12_4 := by
    simp [matSXC, t12_4, giC, intCast_kronecker]
  have hPF : Matrix.reindex permB permB PF16_64 = PF16.map (Int.cast : ℤ → ℂ) ⊗ₖ 1 := by
    dsimp only [PF16_64]
    rw [intCast_kronecker, reindex_permB_kron, matI2C_eq_one, h1, Matrix.one_kronecker_one]
  have hZ : Matrix.reindex permB permB Z32_64 = 1 ⊗ₖ z32_4 := by
    dsimp only [Z32_64]
    rw [T32_kron_factor.2.2.2, intCast_kronecker, intCast_matrix_one_gen, reindex_permB_kron, hz]
  have h07 : ∀ k : Fin 8, Matrix.reindex permB permB (T64 ⟨k.val, by omega⟩) =
      (hatT ⟨k.val, by omega⟩).map (Int.cast : ℤ → ℂ) ⊗ₖ 1 := by
    intro k
    rw [T64_lt8_kron k, T32_kron_factor.1 k, intCast_kronecker, reindex_permB_kron, matI2C_eq_one, h1,
      Matrix.one_kronecker_one]
  have h8 : Matrix.reindex permB permB (T64 8) = (hatT 8).map (Int.cast : ℤ → ℂ) ⊗ₖ z32_4 := by
    change Matrix.reindex permB permB (matI2C ⊗ₖ (T32_kron 8).map (Int.cast : ℤ → ℂ)) = _
    rw [T32_kron_factor.2.1, intCast_kronecker, reindex_permB_kron, hz]
  have h9 : Matrix.reindex permB permB (T64 9) = 1 ⊗ₖ t10_4 := by
    change Matrix.reindex permB permB (matI2C ⊗ₖ (T32_kron 9).map (Int.cast : ℤ → ℂ)) = _
    rw [T32_kron_factor.2.2.1, intCast_kronecker, intCast_matrix_one_gen, reindex_permB_kron, ht10]
  have h10 : Matrix.reindex permB permB (T64 10) = 1 ⊗ₖ t11_4 := by
    change Matrix.reindex permB permB (Complex.I • (matSZC ⊗ₖ Z32_kron.map (Int.cast : ℤ → ℂ))) = _
    rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ permB, map_smul, Matrix.coe_reindexAlgEquiv]
    rw [T32_kron_factor.2.2.2, intCast_kronecker, intCast_matrix_one_gen, reindex_permB_kron,
      ← Matrix.kronecker_smul, ht11]
  have h11 : Matrix.reindex permB permB (T64 11) = 1 ⊗ₖ t12_4 := by
    change Matrix.reindex permB permB (Complex.I • (matSXC ⊗ₖ (1 : Matrix (Fin 16 × Fin 2) (Fin 16 × Fin 2) ℂ))) = _
    rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ permB, map_smul, Matrix.coe_reindexAlgEquiv]
    rw [← Matrix.one_kronecker_one (α := ℂ) (m := Fin 16) (n := Fin 2), ← h1,
      reindex_permB_kron, ← Matrix.kronecker_smul, ht12]
  have h12 : Matrix.reindex permB permB (T64 12) = 1 ⊗ₖ t13_4 := by
    have h12def : T64 12 = T64 1 * T64 4 * T64 6 * T64 8 * T64 10 := rfl
    have hr := congrArg (Matrix.reindexAlgEquiv ℂ ℂ permB) h12def
    simp only [Matrix.coe_reindexAlgEquiv, map_mul] at hr
    have h01 : Matrix.reindex permB permB (T64 1) = (hatT 1).map (Int.cast : ℤ → ℂ) ⊗ₖ 1 := h07 1
    have h04 : Matrix.reindex permB permB (T64 4) = (hatT 4).map (Int.cast : ℤ → ℂ) ⊗ₖ 1 := h07 4
    have h06 : Matrix.reindex permB permB (T64 6) = (hatT 6).map (Int.cast : ℤ → ℂ) ⊗ₖ 1 := h07 6
    rw [h01, h04, h06, h8, h10] at hr
    simp only [← Matrix.mul_kronecker_mul, mul_one, one_mul, ← intCast_matrix_mul_gen,
      hatT1468_eq_one, intCast_matrix_one_gen] at hr
    have hzt : z32_4 * t11_4 = t13_4 := by
      unfold z32_4 t11_4 t13_4
      rw [giC_mul]
      congr 1 <;> exact mat_eq_of_bool2x2 (by decide +kernel)
    rwa [hzt] at hr
  exact ⟨h07, h8, h9, h10, h11, h12, hZ, hPF⟩

def adjE13 (i j : Fin 13) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  (a == 0 && b == 2) || (a == 1 && b == 3) || (a == 2 && b == 3) ||
  (a == 3 && b == 4) || (a == 4 && b == 5) || (a == 5 && b == 6) ||
  (a == 6 && b == 7) || (a == 7 && b == 8) || (a == 8 && b == 9) ||
  (a == 9 && b == 10) || (a == 10 && b == 11) || (a == 11 && b == 12)

private def T64_left16 (i : Fin 13) : Matrix (Fin 16) (Fin 16) ℤ :=
  if h : i.val < 9 then hatT ⟨i.val, h⟩ else 1

private def T64_right4 (i : Fin 13) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  match i.val with
  | 8 => z32_4 | 9 => t10_4 | 10 => t11_4 | 11 => t12_4 | 12 => t13_4 | _ => 1

private lemma permB_T64_split (i : Fin 13) :
    Matrix.reindex permB permB (T64 i) = (T64_left16 i).map (Int.cast : ℤ → ℂ) ⊗ₖ T64_right4 i := by
  have hF := T64_factorization
  fin_cases i
  · exact hF.1 0
  · exact hF.1 1
  · exact hF.1 2
  · exact hF.1 3
  · exact hF.1 4
  · exact hF.1 5
  · exact hF.1 6
  · exact hF.1 7
  · exact hF.2.1
  · simp only [T64_left16, T64_right4, show ¬(9 < 9) by omega, ↓reduceDIte]
    rw [intCast_matrix_one_gen]; exact hF.2.2.1
  · simp only [T64_left16, T64_right4, show ¬(10 < 9) by omega, ↓reduceDIte]
    rw [intCast_matrix_one_gen]; exact hF.2.2.2.1
  · simp only [T64_left16, T64_right4, show ¬(11 < 9) by omega, ↓reduceDIte]
    rw [intCast_matrix_one_gen]; exact hF.2.2.2.2.1
  · simp only [T64_left16, T64_right4, show ¬(12 < 9) by omega, ↓reduceDIte]
    rw [intCast_matrix_one_gen]; exact hF.2.2.2.2.2.1

private abbrev Mat4Z := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ
private abbrev Gi4Z := Mat4Z × Mat4Z

private def gi4AddZ (a b : Gi4Z) : Gi4Z := (a.1 + b.1, a.2 + b.2)
private def gi4SubZ (a b : Gi4Z) : Gi4Z := (a.1 - b.1, a.2 - b.2)
private def gi4NegZ (a : Gi4Z) : Gi4Z := (-a.1, -a.2)
private def gi4SmulZ (s : ℤ) (a : Gi4Z) : Gi4Z := (s • a.1, s • a.2)
private def gi4MulZ (a b : Gi4Z) : Gi4Z := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def gi4DagZ (a : Gi4Z) : Gi4Z := (a.1ᵀ, -a.2ᵀ)
private def gi4IZ (a : Gi4Z) : Gi4Z := (-a.2, a.1)

private def gi4EqBool (a b : Gi4Z) : Bool :=
  matEqBool2x2 a.1 b.1 && matEqBool2x2 a.2 b.2

private lemma giC_eq_of_gi4EqBool {ar ai br bi : Mat4Z} (h : gi4EqBool (ar, ai) (br, bi) = true) :
    giC ar ai = giC br bi := by
  have hp : matEqBool2x2 ar br = true ∧ matEqBool2x2 ai bi = true := Bool.and_eq_true_iff.mp h
  rw [mat_eq_of_bool2x2 hp.1, mat_eq_of_bool2x2 hp.2]

private def T64_right4Z (i : Fin 13) : Gi4Z :=
  match i.val with
  | 8  => (matI2Z ⊗ₖ matSZZ, 0)
  | 9  => (matI2Z ⊗ₖ matJ2Z, 0)
  | 10 => (0, matSZZ ⊗ₖ matSZZ)
  | 11 => (0, matSXZ ⊗ₖ matI2Z)
  | 12 => (0, matSZZ ⊗ₖ matI2Z)
  | _  => (1, 0)

private lemma T64_right4_eq_giC (i : Fin 13) :
    T64_right4 i = giC (T64_right4Z i).1 (T64_right4Z i).2 := by
  fin_cases i
  all_goals simp [T64_right4, T64_right4Z, z32_4, t10_4, t11_4, t12_4, t13_4, giC_one]

private def adjLeftBool (i j : Fin 13) : Bool :=
  if h : i.val < 9 ∧ j.val < 9 then adj9 ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else false

private def adjRightBool (i j : Fin 13) : Bool :=
  (i.val == 8 && j.val == 9) || (i.val == 9 && j.val == 8) ||
    (9 ≤ i.val && 9 ≤ j.val && (i.val + 1 == j.val || j.val + 1 == i.val))

private lemma T64_right4_dag_sq (i : Fin 13) :
    (T64_right4 i)ᴴ = (if i.val ≤ 8 then T64_right4 i else -T64_right4 i) ∧
    T64_right4 i * T64_right4 i = (if i.val ≤ 8 then 1 else -1) := by
  have hdagB : ∀ k : Fin 13,
      gi4EqBool (gi4DagZ (T64_right4Z k))
        (if k.val ≤ 8 then T64_right4Z k else gi4NegZ (T64_right4Z k)) = true := by
    decide +kernel
  have hsqB : ∀ k : Fin 13,
      gi4EqBool (gi4MulZ (T64_right4Z k) (T64_right4Z k))
        (if k.val ≤ 8 then (1, 0) else (-1, 0)) = true := by
    decide +kernel
  rw [T64_right4_eq_giC i]
  constructor
  · rw [giC_dag]
    have h := hdagB i
    by_cases hk : i.val ≤ 8
    · simp only [hk, ↓reduceIte] at h ⊢
      exact giC_eq_of_gi4EqBool h
    · simp only [hk, ↓reduceIte, gi4NegZ] at h ⊢
      rw [giC_neg]
      exact giC_eq_of_gi4EqBool h
  · rw [giC_mul]
    have h := hsqB i
    by_cases hk : i.val ≤ 8
    · simp only [hk, ↓reduceIte] at h ⊢
      rw [← giC_one]
      exact giC_eq_of_gi4EqBool h
    · simp only [hk, ↓reduceIte] at h ⊢
      rw [← giC_one, giC_neg, neg_zero]
      exact giC_eq_of_gi4EqBool h

private lemma T64_left16_comm (i j : Fin 13) :
    T64_left16 i * T64_left16 j =
      (if adjLeftBool i j then (-1 : ℤ) else 1) • (T64_left16 j * T64_left16 i) := by
  by_cases hi : i.val < 9
  · by_cases hj : j.val < 9
    · have ha : adjLeftBool i j = adj9 ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
        simp [adjLeftBool, hi, hj]
      simp only [T64_left16, hi, hj, ↓reduceDIte, ha]
      exact hatT_comm_anticomm ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have ha : adjLeftBool i j = false := by simp [adjLeftBool, hi, hj]
      simp [T64_left16, hi, hj, ha]
  · have ha : adjLeftBool i j = false := by simp [adjLeftBool, hi]
    simp [T64_left16, hi, ha]

private lemma T64_right4_comm (i j : Fin 13) :
    T64_right4 i * T64_right4 j =
      (if adjRightBool i j then (-1 : ℂ) else 1) • (T64_right4 j * T64_right4 i) := by
  have hcommB : ∀ a b : Fin 13,
      gi4EqBool (gi4MulZ (T64_right4Z a) (T64_right4Z b))
        (gi4SmulZ (if adjRightBool a b then -1 else 1) (gi4MulZ (T64_right4Z b) (T64_right4Z a))) = true := by
    decide +kernel
  rw [T64_right4_eq_giC i, T64_right4_eq_giC j, giC_mul, giC_mul]
  have h := hcommB i j
  by_cases hR : adjRightBool i j = true
  · simp only [hR, ↓reduceIte, gi4SmulZ, neg_one_smul] at h ⊢
    rw [giC_neg]
    exact giC_eq_of_gi4EqBool h
  · simp only [hR, Bool.false_eq_true, ↓reduceIte, gi4SmulZ, one_smul] at h ⊢
    exact giC_eq_of_gi4EqBool h

def sp4Subspace : Submodule ℂ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) where
  carrier := {X | Omega4 * X + Xᵀ * Omega4 = 0}
  add_mem' {X Y} hX hY := by
    show Omega4 * (X + Y) + (X + Y)ᵀ * Omega4 = 0
    rw [mul_add, Matrix.transpose_add, add_mul]
    calc (Omega4 * X + Omega4 * Y) + (Xᵀ * Omega4 + Yᵀ * Omega4)
        = (Omega4 * X + Xᵀ * Omega4) + (Omega4 * Y + Yᵀ * Omega4) := by abel
      _ = 0 + 0 := by rw [hX, hY]
      _ = 0 := add_zero 0
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    show Omega4 * (c • X) + (c • X)ᵀ * Omega4 = 0
    rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, ← smul_add, hX, smul_zero]

private def sp4BasisZ : Fin 10 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ × Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ
  | 0 => (0, matI2Z ⊗ₖ matJ2Z)
  | 1 => (matSXZ ⊗ₖ matI2Z, 0)
  | 2 => (matSXZ ⊗ₖ matSXZ, 0)
  | 3 => (matSXZ ⊗ₖ matSZZ, 0)
  | 4 => (0, matJ2Z ⊗ₖ matI2Z)
  | 5 => (0, matJ2Z ⊗ₖ matSXZ)
  | 6 => (0, matJ2Z ⊗ₖ matSZZ)
  | 7 => (matSZZ ⊗ₖ matI2Z, 0)
  | 8 => (matSZZ ⊗ₖ matSXZ, 0)
  | 9 => (matSZZ ⊗ₖ matSZZ, 0)

def sp4Basis (a : Fin 10) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  giC (sp4BasisZ a).1 (sp4BasisZ a).2

def brack4 (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  A * B - B * A

private lemma sp4Basis_generated :
    sp4Basis 0 = Complex.I • t10_4 ∧
    sp4Basis 1 = (-Complex.I) • t12_4 ∧
    sp4Basis 2 = (-Complex.I / 8) • brack4 t10_4 (brack4 t11_4 (brack4 t12_4 t13_4)) ∧
    sp4Basis 3 = (-Complex.I / 4) • brack4 t11_4 (brack4 t12_4 t13_4) ∧
    sp4Basis 4 = (-Complex.I / 2) • brack4 t12_4 t13_4 ∧
    sp4Basis 5 = (Complex.I / 4) • brack4 t10_4 (brack4 t11_4 t12_4) ∧
    sp4Basis 6 = (Complex.I / 2) • brack4 t11_4 t12_4 ∧
    sp4Basis 7 = (-Complex.I) • t13_4 ∧
    sp4Basis 8 = (-Complex.I / 2) • brack4 t10_4 t11_4 ∧
    sp4Basis 9 = (-Complex.I) • t11_4 := by
  have hi8 : ((-Complex.I / 8) * ((8 : ℂ) * Complex.I)) = 1 := by
    calc (-Complex.I / 8) * ((8 : ℂ) * Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I, neg_neg]
  have hi4 : ((-Complex.I / 4) * ((4 : ℂ) * Complex.I)) = 1 := by
    calc (-Complex.I / 4) * ((4 : ℂ) * Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I, neg_neg]
  have hip4 : ((Complex.I / 4) * ((4 : ℂ) * (-Complex.I))) = 1 := by
    calc (Complex.I / 4) * ((4 : ℂ) * (-Complex.I)) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I, neg_neg]
  have hi2 : ((-Complex.I / 2) * ((2 : ℂ) * Complex.I)) = 1 := by
    calc (-Complex.I / 2) * ((2 : ℂ) * Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I, neg_neg]
  have hip2 : ((Complex.I / 2) * ((2 : ℂ) * (-Complex.I))) = 1 := by
    calc (Complex.I / 2) * ((2 : ℂ) * (-Complex.I)) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sp4Basis sp4BasisZ t10_4; rw [giC_smul_I]; simp
  · unfold sp4Basis sp4BasisZ t12_4; rw [giC_smul_neg_I]; simp
  · have hb : brack4 t10_4 (brack4 t11_4 (brack4 t12_4 t13_4)) = ((8 : ℤ) : ℂ) • (Complex.I • sp4Basis 2) := by
      unfold brack4 t10_4 t11_4 t12_4 t13_4 sp4Basis sp4BasisZ
      rw [giC_mul, giC_mul, giC_sub, giC_mul, giC_mul, giC_sub, giC_mul, giC_mul, giC_sub,
        giC_smul_I, giC_smul_int 8]
      congr 1 <;> exact mat_eq_of_bool2x2 (by decide +kernel)
    rw [hb, smul_smul, smul_smul, mul_assoc]; norm_num at hi8 ⊢; rw [hi8, one_smul]
  · have hb : brack4 t11_4 (brack4 t12_4 t13_4) = ((4 : ℤ) : ℂ) • (Complex.I • sp4Basis 3) := by
      unfold brack4 t11_4 t12_4 t13_4 sp4Basis sp4BasisZ
      rw [giC_mul, giC_mul, giC_sub, giC_mul, giC_mul, giC_sub, giC_smul_I, giC_smul_int 4]
      congr 1 <;> exact mat_eq_of_bool2x2 (by decide +kernel)
    rw [hb, smul_smul, smul_smul, mul_assoc]; norm_num at hi4 ⊢; rw [hi4, one_smul]
  · have hb : brack4 t12_4 t13_4 = ((2 : ℤ) : ℂ) • (Complex.I • sp4Basis 4) := by
      unfold brack4 t12_4 t13_4 sp4Basis sp4BasisZ
      rw [giC_mul, giC_mul, giC_sub, giC_smul_I, giC_smul_int 2]
      congr 1 <;> exact mat_eq_of_bool2x2 (by decide +kernel)
    rw [hb, smul_smul, smul_smul, mul_assoc]; norm_num at hi2 ⊢; rw [hi2, one_smul]
  · have hb : brack4 t10_4 (brack4 t11_4 t12_4) = ((4 : ℤ) : ℂ) • ((-Complex.I) • sp4Basis 5) := by
      unfold brack4 t10_4 t11_4 t12_4 sp4Basis sp4BasisZ
      rw [giC_mul, giC_mul, giC_sub, giC_mul, giC_mul, giC_sub,
        giC_smul_neg_I, giC_smul_int 4]
      congr 1 <;> exact mat_eq_of_bool2x2 (by decide +kernel)
    rw [hb, smul_smul, smul_smul, mul_assoc,
      show (Complex.I / 4) * (((4 : ℤ) : ℂ) * (-Complex.I)) = 1 by push_cast; exact hip4, one_smul]
  · have hb : brack4 t11_4 t12_4 = ((2 : ℤ) : ℂ) • ((-Complex.I) • sp4Basis 6) := by
      unfold brack4 t11_4 t12_4 sp4Basis sp4BasisZ
      rw [giC_mul, giC_mul, giC_sub, giC_smul_neg_I, giC_smul_int 2]
      congr 1 <;> exact mat_eq_of_bool2x2 (by decide +kernel)
    rw [hb, smul_smul, smul_smul, mul_assoc,
      show (Complex.I / 2) * (((2 : ℤ) : ℂ) * (-Complex.I)) = 1 by push_cast; exact hip2, one_smul]
  · unfold sp4Basis sp4BasisZ t13_4; rw [giC_smul_neg_I]; simp
  · have hb : brack4 t10_4 t11_4 = ((2 : ℤ) : ℂ) • (Complex.I • sp4Basis 8) := by
      unfold brack4 t10_4 t11_4 sp4Basis sp4BasisZ
      rw [giC_mul, giC_mul, giC_sub, giC_smul_I, giC_smul_int 2]
      congr 1 <;> exact mat_eq_of_bool2x2 (by decide +kernel)
    rw [hb, smul_smul, smul_smul, mul_assoc,
      show (-Complex.I / 2) * (((2 : ℤ) : ℂ) * Complex.I) = 1 by push_cast; exact hi2, one_smul]
  · unfold sp4Basis sp4BasisZ t11_4; rw [giC_smul_neg_I]; simp

private lemma sp4Basis_trace (a b : Fin 10) :
    Matrix.trace (sp4Basis a * sp4Basis b) = if a = b then (4 : ℂ) else 0 := by
  have htr : ∀ x y : Fin 10,
      Matrix.trace ((sp4BasisZ x).1 * (sp4BasisZ y).1 - (sp4BasisZ x).2 * (sp4BasisZ y).2) =
        (if x = y then 4 else 0) ∧
      Matrix.trace ((sp4BasisZ x).1 * (sp4BasisZ y).2 + (sp4BasisZ x).2 * (sp4BasisZ y).1) = 0 := by
    intro x y
    fin_cases x <;> fin_cases y <;> constructor <;> decide +kernel
  obtain ⟨hre, him⟩ := htr a b
  unfold sp4Basis
  rw [giC_mul]
  have hgi_tr : ∀ (Ar Ai : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ),
      Matrix.trace (giC Ar Ai) = ((Matrix.trace Ar : ℤ) : ℂ) + Complex.I * ((Matrix.trace Ai : ℤ) : ℂ) := by
    intro Ar Ai
    simp only [giC, Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Int.cast_sum]
  rw [hgi_tr, hre, him]
  by_cases hab : a = b <;> simp [hab]

private lemma sp4Basis_linearIndependent : LinearIndependent ℂ sp4Basis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have h0 := congrArg (fun M => Matrix.trace (sp4Basis a * M)) hc
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    sp4Basis_trace, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Matrix.trace_zero] at h0
  linear_combination (1 / 4 : ℂ) * h0

private noncomputable def sp4CoeffFast (a : Fin 10) (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℂ :=
  match a with
  | 0 => (1 / 4 : ℂ) * ((-Complex.I) * X (0, 1) (0, 0) + Complex.I * X (0, 0) (0, 1) + (-Complex.I) * X (1, 1) (1, 0) + Complex.I * X (1, 0) (1, 1))
  | 1 => (1 / 4 : ℂ) * (X (1, 0) (0, 0) + X (1, 1) (0, 1) + X (0, 0) (1, 0) + X (0, 1) (1, 1))
  | 2 => (1 / 4 : ℂ) * (X (1, 1) (0, 0) + X (1, 0) (0, 1) + X (0, 1) (1, 0) + X (0, 0) (1, 1))
  | 3 => (1 / 4 : ℂ) * (X (1, 0) (0, 0) - X (1, 1) (0, 1) + X (0, 0) (1, 0) - X (0, 1) (1, 1))
  | 4 => (1 / 4 : ℂ) * ((-Complex.I) * X (1, 0) (0, 0) + (-Complex.I) * X (1, 1) (0, 1) + Complex.I * X (0, 0) (1, 0) + Complex.I * X (0, 1) (1, 1))
  | 5 => (1 / 4 : ℂ) * ((-Complex.I) * X (1, 1) (0, 0) + (-Complex.I) * X (1, 0) (0, 1) + Complex.I * X (0, 1) (1, 0) + Complex.I * X (0, 0) (1, 1))
  | 6 => (1 / 4 : ℂ) * ((-Complex.I) * X (1, 0) (0, 0) + Complex.I * X (1, 1) (0, 1) + Complex.I * X (0, 0) (1, 0) + (-Complex.I) * X (0, 1) (1, 1))
  | 7 => (1 / 4 : ℂ) * (X (0, 0) (0, 0) + X (0, 1) (0, 1) - X (1, 0) (1, 0) - X (1, 1) (1, 1))
  | 8 => (1 / 4 : ℂ) * (X (0, 1) (0, 0) + X (0, 0) (0, 1) - X (1, 1) (1, 0) - X (1, 0) (1, 1))
  | 9 => (1 / 4 : ℂ) * (X (0, 0) (0, 0) - X (0, 1) (0, 1) - X (1, 0) (1, 0) + X (1, 1) (1, 1))

private lemma sp4_re_entry (a : Fin 10) (i1 i2 j1 j2 : Fin 2) :
    (sp4BasisZ a).1 (i1, i2) (j1, j2) =
      match a.val with
      | 1 => matSXZ i1 j1 * matI2Z i2 j2
      | 2 => matSXZ i1 j1 * matSXZ i2 j2
      | 3 => matSXZ i1 j1 * matSZZ i2 j2
      | 7 => matSZZ i1 j1 * matI2Z i2 j2
      | 8 => matSZZ i1 j1 * matSXZ i2 j2
      | 9 => matSZZ i1 j1 * matSZZ i2 j2
      | _ => 0 := by
  fin_cases a <;> rfl

private lemma sp4_im_entry (a : Fin 10) (i1 i2 j1 j2 : Fin 2) :
    (sp4BasisZ a).2 (i1, i2) (j1, j2) =
      match a.val with
      | 0 => matI2Z i1 j1 * matJ2Z i2 j2
      | 4 => matJ2Z i1 j1 * matI2Z i2 j2
      | 5 => matJ2Z i1 j1 * matSXZ i2 j2
      | 6 => matJ2Z i1 j1 * matSZZ i2 j2
      | _ => 0 := by
  fin_cases a <;> rfl

private lemma sp4_reconstruct_0 (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (eq01 : X (1, 0) (0, 1) = X (1, 1) (0, 0))
    (eq02 : X (1, 0) (1, 0) = -X (0, 0) (0, 0))
    (eq03 : X (1, 0) (1, 1) = -X (0, 1) (0, 0))
    (eq12 : X (1, 1) (1, 0) = -X (0, 0) (0, 1))
    (eq13 : X (1, 1) (1, 1) = -X (0, 1) (0, 1))
    (eq23 : X (0, 0) (1, 1) = X (0, 1) (1, 0)) :
    ∀ i2 j1 j2 : Fin 2, X (0, i2) (j1, j2) = (∑ a : Fin 10, sp4CoeffFast a X • sp4Basis a) (0, i2) (j1, j2) := by
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
  have hBv : ∀ (a : Fin 10) (i1 i2 j1 j2 : Fin 2),
      sp4Basis a (i1, i2) (j1, j2) =
        ((sp4BasisZ a).1 (i1, i2) (j1, j2) : ℂ) + Complex.I * ((sp4BasisZ a).2 (i1, i2) (j1, j2) : ℂ) := by
    intro a i1 i2 j1 j2; simp [sp4Basis, giC]
  intro i2 j1 j2
  rw [Matrix.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Matrix.smul_apply, smul_eq_mul, hBv, sp4_re_entry, sp4_im_entry]
  fin_cases i2 <;> fin_cases j1 <;> fin_cases j2
  all_goals
    simp [sp4CoeffFast, matI2Z, matSXZ, matJ2Z, matSZZ]
    try rw [eq01]
    try rw [eq02]
    try rw [eq03]
    try rw [eq12]
    try rw [eq13]
    try rw [eq23]
    ring_nf
    try rw [hI2]
    try ring

private lemma sp4_reconstruct_1 (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (eq01 : X (1, 0) (0, 1) = X (1, 1) (0, 0))
    (eq02 : X (1, 0) (1, 0) = -X (0, 0) (0, 0))
    (eq03 : X (1, 0) (1, 1) = -X (0, 1) (0, 0))
    (eq12 : X (1, 1) (1, 0) = -X (0, 0) (0, 1))
    (eq13 : X (1, 1) (1, 1) = -X (0, 1) (0, 1))
    (eq23 : X (0, 0) (1, 1) = X (0, 1) (1, 0)) :
    ∀ i2 j1 j2 : Fin 2, X (1, i2) (j1, j2) = (∑ a : Fin 10, sp4CoeffFast a X • sp4Basis a) (1, i2) (j1, j2) := by
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
  have hBv : ∀ (a : Fin 10) (i1 i2 j1 j2 : Fin 2),
      sp4Basis a (i1, i2) (j1, j2) =
        ((sp4BasisZ a).1 (i1, i2) (j1, j2) : ℂ) + Complex.I * ((sp4BasisZ a).2 (i1, i2) (j1, j2) : ℂ) := by
    intro a i1 i2 j1 j2; simp [sp4Basis, giC]
  intro i2 j1 j2
  rw [Matrix.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Matrix.smul_apply, smul_eq_mul, hBv, sp4_re_entry, sp4_im_entry]
  fin_cases i2 <;> fin_cases j1 <;> fin_cases j2
  all_goals
    simp [sp4CoeffFast, matI2Z, matSXZ, matJ2Z, matSZZ]
    try rw [eq01]
    try rw [eq02]
    try rw [eq03]
    try rw [eq12]
    try rw [eq13]
    try rw [eq23]
    ring_nf
    try rw [hI2]
    try ring

private lemma sp4Subspace_eq_span : sp4Subspace = Submodule.span ℂ (Set.range sp4Basis) := by
  have hmem : ∀ a : Fin 10, sp4Basis a ∈ sp4Subspace := by
    intro a
    change Omega4 * sp4Basis a + (sp4Basis a)ᵀ * Omega4 = 0
    unfold Omega4 sp4Basis
    rw [giC_trans, giC_mul, giC_mul, giC_add, ← giC_zero]
    congr 1 <;> fin_cases a <;> exact mat_eq_of_bool2x2 (by decide +kernel)
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem))
  intro X hX
  change Omega4 * X + Xᵀ * Omega4 = 0 at hX
  have hI_cancel : ∀ z : ℂ, Complex.I * z = 0 → z = 0 := fun z hz =>
    (mul_eq_zero.mp hz).resolve_left Complex.I_ne_zero
  have hEq : X = ∑ a : Fin 10, sp4CoeffFast a X • sp4Basis a := by
    have hOmZ : ∀ p q : Fin 2 × Fin 2,
        (matJ2Z ⊗ₖ matI2Z) p q =
          if p.1 = 0 ∧ q.1 = 1 ∧ p.2 = q.2 then -1
          else if p.1 = 1 ∧ q.1 = 0 ∧ p.2 = q.2 then 1 else 0 := by
      intro ⟨p1, p2⟩ ⟨q1, q2⟩
      fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;> decide
    have hOm : ∀ p q : Fin 2 × Fin 2,
        Omega4 p q = if p.1 = 0 ∧ q.1 = 1 ∧ p.2 = q.2 then -Complex.I
                     else if p.1 = 1 ∧ q.1 = 0 ∧ p.2 = q.2 then Complex.I else 0 := by
      intro p q
      simp only [Omega4, giC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, hOmZ p q]
      split_ifs <;> simp
    have hXel : ∀ p q : Fin 2 × Fin 2,
        ∑ r : Fin 2 × Fin 2, Omega4 p r * X r q + ∑ r : Fin 2 × Fin 2, X r p * Omega4 r q = 0 := by
      intro p q
      have h := congrFun (congrFun hX p) q
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] using h
    have eq01 : X (1, 0) (0, 1) = X (1, 1) (0, 0) := by
      have h := hXel (0, 0) (0, 1)
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hOm] at h
      norm_num at h
      exact sub_eq_zero.mp (hI_cancel _ (by linear_combination -h))
    have eq02 : X (1, 0) (1, 0) = -X (0, 0) (0, 0) := by
      have h := hXel (0, 0) (1, 0)
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hOm] at h
      norm_num at h
      exact eq_neg_of_add_eq_zero_left (hI_cancel _ (by linear_combination -h))
    have eq03 : X (1, 0) (1, 1) = -X (0, 1) (0, 0) := by
      have h := hXel (0, 0) (1, 1)
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hOm] at h
      norm_num at h
      exact eq_neg_of_add_eq_zero_left (hI_cancel _ (by linear_combination -h))
    have eq12 : X (1, 1) (1, 0) = -X (0, 0) (0, 1) := by
      have h := hXel (0, 1) (1, 0)
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hOm] at h
      norm_num at h
      exact eq_neg_of_add_eq_zero_left (hI_cancel _ (by linear_combination -h))
    have eq13 : X (1, 1) (1, 1) = -X (0, 1) (0, 1) := by
      have h := hXel (0, 1) (1, 1)
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hOm] at h
      norm_num at h
      exact eq_neg_of_add_eq_zero_left (hI_cancel _ (by linear_combination -h))
    have eq23 : X (0, 0) (1, 1) = X (0, 1) (1, 0) := by
      have h := hXel (1, 0) (1, 1)
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hOm] at h
      norm_num at h
      exact sub_eq_zero.mp (hI_cancel _ (by linear_combination h))
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1
    · exact sp4_reconstruct_0 X eq01 eq02 eq03 eq12 eq13 eq23 i2 j1 j2
    · exact sp4_reconstruct_1 X eq01 eq02 eq03 eq12 eq13 eq23 i2 j1 j2
  rw [hEq]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private def SD8_redL : Mat16L :=
[
    [0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0],
    [0, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0, 0],
    [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1],
    [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0],
    [0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 1, 0, 0],
    [-1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1],
    [0, 0, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, -1, 0, 0],
    [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
    [0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0],
    [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, -1, 0, 0],
    [-1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1],
    [0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0],
    [0, 0, 0, -1, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0]
  ]

private def ud8_2L : Mat16L :=
[
    [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1],
    [0, -1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, -1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 1],
    [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    [1, 0, -1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 1, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, -1, 0, 1, 0],
    [-1, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

private def ud8_3L : Mat16L :=
[
    [1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1],
    [1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1],
    [-1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1],
    [-1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1],
    [1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1],
    [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1],
    [1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1],
    [1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1],
    [-1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1],
    [1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1],
    [1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1],
    [-1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1],
    [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
    [-1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1],
    [1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1]
  ]

private def ud8_5L : Mat16L :=
[
    [1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1],
    [1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1],
    [-1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1],
    [-1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1],
    [-1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1],
    [-1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1],
    [1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1],
    [1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1],
    [-1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1],
    [1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1],
    [-1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1],
    [1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1],
    [1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1],
    [-1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1],
    [1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1],
    [-1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1]
  ]

private def ud8_10L : Mat16L :=
[
    [1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1],
    [1, -1, -1, 1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1],
    [-1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1],
    [1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1],
    [-1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1],
    [1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, 1, 1, -1],
    [-1, 1, 1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1],
    [-1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1],
    [1, 1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, -1, 1],
    [-1, -1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1],
    [1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1],
    [-1, -1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1],
    [-1, 1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
    [-1, 1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1]
  ]

private def plusOneL (k : Fin 9) : Mat16L := matAdd16L oneL (hatTL k)

noncomputable def U_D8 : Matrix (Fin 16) (Fin 16) ℝ :=
  ([1, 2, 4, 6, 0, 3, 5, 7] : List (Fin 9)).foldl
    (fun acc k => ((Real.sqrt 2)⁻¹ : ℝ) • (1 + (hatT k).map (Int.cast : ℤ → ℝ)) * acc) 1

private lemma toR_plusOneL (k : Fin 9) :
    toR ⟨plusOneL k, 1⟩ = ((Real.sqrt 2)⁻¹ : ℝ) • (1 + (hatT k).map (Int.cast : ℤ → ℝ)) := by
  simp only [toR, plusOneL, pow_one, toMat16_matAdd16L, toMat16_oneL, toMat16_hatTL]
  rw [intCast_matrix_add_gen, intCast_matrix_one_gen]

private lemma toR_foldl_plusOne :
    ∀ (l : List (Fin 9)) (acc : Dyadic16),
      toR (l.foldl (fun a k => dMul ⟨plusOneL k, 1⟩ a) acc) =
        l.foldl (fun M k => ((Real.sqrt 2)⁻¹ : ℝ) • (1 + (hatT k).map (Int.cast : ℤ → ℝ)) * M) (toR acc)
  | [], _ => rfl
  | k :: ks, acc => by
      simp only [List.foldl_cons]
      rw [toR_foldl_plusOne ks (dMul ⟨plusOneL k, 1⟩ acc), toR_dMul, toR_plusOneL]

noncomputable def J_su2 (a : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • match a with
    | 0 => t11_4 | 1 => t12_4 | 2 => t11_4 * t12_4

noncomputable def K_boost (a : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • match a with
    | 0 => Complex.I • (t10_4 * t11_4 * t12_4)
    | 1 => Complex.I • t10_4
    | 2 => (-Complex.I) • (t10_4 * t11_4)

def gamma0_p : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := giC (matI2Z ⊗ₖ matSZZ) 0
def gamma0_m : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := giC (matSXZ ⊗ₖ matSXZ) 0
def gamma5_4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := -(giC 0 (matSXZ ⊗ₖ matJ2Z))

noncomputable def gamma_p : Fin 4 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | 0 => gamma0_p
  | 1 => 2 • (gamma0_p * K_boost 0)
  | 2 => 2 • (gamma0_p * K_boost 1)
  | 3 => 2 • (gamma0_p * K_boost 2)

noncomputable def gamma_m : Fin 4 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | 0 => gamma0_m
  | 1 => 2 • (gamma0_m * K_boost 0)
  | 2 => 2 • (gamma0_m * K_boost 1)
  | 3 => 2 • (gamma0_m * K_boost 2)

def etaMink (μ : Fin 4) : ℂ := if μ = 0 then 1 else -1

def diracLaws (gam : Fin 4 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (g5 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  (∀ μ ν : Fin 4, gam μ * gam ν + gam ν * gam μ = (if μ = ν then 2 * etaMink μ else 0) • 1) ∧
  (∀ μ : Fin 4, gam 0 * (gam μ)ᴴ * gam 0 = gam μ) ∧
  Complex.I • (gam 0 * gam 1 * gam 2 * gam 3) = g5 ∧
  (∀ μ : Fin 4, g5 * gam μ + gam μ * g5 = 0) ∧
  (∀ a : Fin 3, g5 * J_su2 a = J_su2 a * g5 ∧ g5 * K_boost a = K_boost a * g5)

private def gamma5_4Z : Gi4Z := (0, -(matSXZ ⊗ₖ matJ2Z))

private lemma gamma5_4_eq_giC : gamma5_4 = giC gamma5_4Z.1 gamma5_4Z.2 := by
  unfold gamma5_4 gamma5_4Z; rw [giC_neg, neg_zero]

private def J_su2_2Z : Fin 3 → Gi4Z
  | 0 => (0, matSZZ ⊗ₖ matSZZ)
  | 1 => (0, matSXZ ⊗ₖ matI2Z)
  | 2 => gi4MulZ (0, matSZZ ⊗ₖ matSZZ) (0, matSXZ ⊗ₖ matI2Z)

private def K_boost_2Z : Fin 3 → Gi4Z
  | 0 => gi4IZ (gi4MulZ (gi4MulZ (matI2Z ⊗ₖ matJ2Z, 0) (0, matSZZ ⊗ₖ matSZZ)) (0, matSXZ ⊗ₖ matI2Z))
  | 1 => gi4IZ (matI2Z ⊗ₖ matJ2Z, 0)
  | 2 => gi4NegZ (gi4IZ (gi4MulZ (matI2Z ⊗ₖ matJ2Z, 0) (0, matSZZ ⊗ₖ matSZZ)))

private lemma J_su2_eq_giC (a : Fin 3) : J_su2 a = (1 / 2 : ℂ) • giC (J_su2_2Z a).1 (J_su2_2Z a).2 := by
  fin_cases a
  · rfl
  · rfl
  · simp only [J_su2, J_su2_2Z, t11_4, t12_4, giC_mul]; rfl

private lemma K_boost_eq_giC (a : Fin 3) : K_boost a = (1 / 2 : ℂ) • giC (K_boost_2Z a).1 (K_boost_2Z a).2 := by
  fin_cases a
  · simp only [K_boost, K_boost_2Z, t10_4, t11_4, t12_4, giC_mul, giC_smul_I]; rfl
  · simp only [K_boost, K_boost_2Z, t10_4, giC_smul_I]; rfl
  · simp only [K_boost, K_boost_2Z, t10_4, t11_4, giC_mul, giC_smul_neg_I]
    congr 1; exact giC_eq_of_gi4EqBool (by decide +kernel)

private def gamma_pZ : Fin 4 → Gi4Z
  | 0 => (matI2Z ⊗ₖ matSZZ, 0)
  | 1 => gi4IZ (gi4MulZ (gi4MulZ (gi4MulZ (matI2Z ⊗ₖ matSZZ, 0) (matI2Z ⊗ₖ matJ2Z, 0)) (0, matSZZ ⊗ₖ matSZZ)) (0, matSXZ ⊗ₖ matI2Z))
  | 2 => gi4IZ (gi4MulZ (matI2Z ⊗ₖ matSZZ, 0) (matI2Z ⊗ₖ matJ2Z, 0))
  | 3 => gi4NegZ (gi4IZ (gi4MulZ (gi4MulZ (matI2Z ⊗ₖ matSZZ, 0) (matI2Z ⊗ₖ matJ2Z, 0)) (0, matSZZ ⊗ₖ matSZZ)))

private def gamma_mZ : Fin 4 → Gi4Z
  | 0 => (matSXZ ⊗ₖ matSXZ, 0)
  | 1 => gi4IZ (gi4MulZ (gi4MulZ (gi4MulZ (matSXZ ⊗ₖ matSXZ, 0) (matI2Z ⊗ₖ matJ2Z, 0)) (0, matSZZ ⊗ₖ matSZZ)) (0, matSXZ ⊗ₖ matI2Z))
  | 2 => gi4IZ (gi4MulZ (matSXZ ⊗ₖ matSXZ, 0) (matI2Z ⊗ₖ matJ2Z, 0))
  | 3 => gi4NegZ (gi4IZ (gi4MulZ (gi4MulZ (matSXZ ⊗ₖ matSXZ, 0) (matI2Z ⊗ₖ matJ2Z, 0)) (0, matSZZ ⊗ₖ matSZZ)))

private lemma two_smul_half_cancel {α : Type*} [AddCommGroup α] [Module ℂ α] (x : α) :
    (2 : ℕ) • ((1 / 2 : ℂ) • x) = x := by
  rw [two_smul, ← add_smul, add_halves, one_smul]

private lemma gamma_p_eq_giC (μ : Fin 4) : gamma_p μ = giC (gamma_pZ μ).1 (gamma_pZ μ).2 := by
  fin_cases μ
  · rfl
  · simp only [gamma_p, gamma_pZ, K_boost, Matrix.mul_smul, two_smul_half_cancel,
      gamma0_p, t10_4, t11_4, t12_4, giC_mul, giC_smul_I]
    exact giC_eq_of_gi4EqBool (by decide +kernel)
  · simp only [gamma_p, gamma_pZ, K_boost, Matrix.mul_smul, two_smul_half_cancel,
      gamma0_p, t10_4, giC_mul, giC_smul_I]
    exact giC_eq_of_gi4EqBool (by decide +kernel)
  · simp only [gamma_p, gamma_pZ, K_boost, Matrix.mul_smul, two_smul_half_cancel,
      gamma0_p, t10_4, t11_4, giC_mul, giC_smul_neg_I]
    exact giC_eq_of_gi4EqBool (by decide +kernel)

private lemma gamma_m_eq_giC (μ : Fin 4) : gamma_m μ = giC (gamma_mZ μ).1 (gamma_mZ μ).2 := by
  fin_cases μ
  · rfl
  · simp only [gamma_m, gamma_mZ, K_boost, Matrix.mul_smul, two_smul_half_cancel,
      gamma0_m, t10_4, t11_4, t12_4, giC_mul, giC_smul_I]
    exact giC_eq_of_gi4EqBool (by decide +kernel)
  · simp only [gamma_m, gamma_mZ, K_boost, Matrix.mul_smul, two_smul_half_cancel,
      gamma0_m, t10_4, giC_mul, giC_smul_I]
    exact giC_eq_of_gi4EqBool (by decide +kernel)
  · simp only [gamma_m, gamma_mZ, K_boost, Matrix.mul_smul, two_smul_half_cancel,
      gamma0_m, t10_4, t11_4, giC_mul, giC_smul_neg_I]
    exact giC_eq_of_gi4EqBool (by decide +kernel)

private lemma diracLaws_of_Z (gam : Fin 4 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (gZ : Fin 4 → Gi4Z) (hg : ∀ μ, gam μ = giC (gZ μ).1 (gZ μ).2)
    (h1 : ∀ μ ν : Fin 4, gi4EqBool (gi4AddZ (gi4MulZ (gZ μ) (gZ ν)) (gi4MulZ (gZ ν) (gZ μ)))
      (gi4SmulZ (if μ = ν then (if μ = 0 then 2 else -2) else 0) (1, 0)) = true)
    (h2 : ∀ μ : Fin 4, gi4EqBool (gi4MulZ (gi4MulZ (gZ 0) (gi4DagZ (gZ μ))) (gZ 0)) (gZ μ) = true)
    (h3 : gi4EqBool (gi4IZ (gi4MulZ (gi4MulZ (gi4MulZ (gZ 0) (gZ 1)) (gZ 2)) (gZ 3))) gamma5_4Z = true)
    (h4 : ∀ μ : Fin 4, gi4EqBool (gi4AddZ (gi4MulZ gamma5_4Z (gZ μ)) (gi4MulZ (gZ μ) gamma5_4Z)) (0, 0) = true)
    (h5J : ∀ a : Fin 3, gi4EqBool (gi4SubZ (gi4MulZ gamma5_4Z (J_su2_2Z a)) (gi4MulZ (J_su2_2Z a) gamma5_4Z)) (0, 0) = true)
    (h5K : ∀ a : Fin 3, gi4EqBool (gi4SubZ (gi4MulZ gamma5_4Z (K_boost_2Z a)) (gi4MulZ (K_boost_2Z a) gamma5_4Z)) (0, 0) = true) :
    diracLaws gam gamma5_4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    rw [hg μ, hg ν, giC_mul, giC_mul, giC_add]
    have hs : (if μ = ν then 2 * etaMink μ else 0) =
        ((if μ = ν then (if μ = 0 then (2 : ℤ) else -2) else 0 : ℤ) : ℂ) := by
      by_cases hmn : μ = ν <;> by_cases hm0 : μ = 0 <;> simp [etaMink, hmn, hm0]
    rw [hs, ← giC_one, giC_smul_int]
    exact giC_eq_of_gi4EqBool (h1 μ ν)
  · intro μ
    rw [hg 0, hg μ, giC_dag, giC_mul, giC_mul]
    exact giC_eq_of_gi4EqBool (h2 μ)
  · rw [hg 0, hg 1, hg 2, hg 3, gamma5_4_eq_giC, giC_mul, giC_mul, giC_mul, giC_smul_I]
    exact giC_eq_of_gi4EqBool h3
  · intro μ
    rw [hg μ, gamma5_4_eq_giC, giC_mul, giC_mul, giC_add, ← giC_zero]
    exact giC_eq_of_gi4EqBool (h4 μ)
  · intro a
    constructor
    · apply sub_eq_zero.mp
      rw [gamma5_4_eq_giC, J_su2_eq_giC a, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_eq_zero]
      right
      rw [giC_mul, giC_mul, giC_sub, ← giC_zero]
      exact giC_eq_of_gi4EqBool (h5J a)
    · apply sub_eq_zero.mp
      rw [gamma5_4_eq_giC, K_boost_eq_giC a, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_eq_zero]
      right
      rw [giC_mul, giC_mul, giC_sub, ← giC_zero]
      exact giC_eq_of_gi4EqBool (h5K a)

/-- **Headline Theorem 2 (`E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac`, Hostile Read AU, `CRY-075`, `CRY-088`, `CRY-171`, `shape, not a result`):**
Directly from `Weil16.hatT 0..8` and `Spinor32AndEuler.T32`:
1. `T64 0..12` satisfy `(T64 k)ᴴ = -T64 k`, `T64 k ^ 2 = -1`, and exact `E_{13}` commutation/anticommutation `adjE13`.
2. Reindexing by `permB : (Fin 2 × Fin 16 × Fin 2) ≃ (Fin 16 × (Fin 2 × Fin 2))` separates `T_1..T_8` and `PF16` into `ℂ^{16}`, `T_{10}..T_{13}` and `Z_{32}` into `ℂ^4`, and `T_9 = hatT 8 ⊗ z32_4` as the sole cross-factor bridge.
3. `{t10_4..t13_4}` lie in `sp(4)` and generate its full `10`-dimensional Lie algebra via explicit brackets.
4. `(U64 10 * U64 11) ^ 3 = -1` (spin-`1/2` `2*pi` sign) while `16D` `U_D8` has exact order `15`.
5. `J_su2` and `K_boost` satisfy `sl(2, ℂ)`, and BOTH `s_9 = +1` (`gamma_p`) and `s_9 = -1` (`gamma_m`) satisfy all Dirac Clifford, Hermiticity, and `gamma_5` laws with `gamma0_m * gamma0_p = Complex.I • gamma5_4`. -/
theorem E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac :
    (∀ k : Fin 13, (T64 k)ᴴ = -T64 k ∧ T64 k * T64 k = -1) ∧
    (∀ i j : Fin 13, i ≠ j →
      T64 i * T64 j = (if adjE13 i j then (-1 : ℂ) else 1) • (T64 j * T64 i)) ∧
    ((∀ k : Fin 8, Matrix.reindex permB permB (T64 ⟨k.val, by omega⟩) =
        (hatT ⟨k.val, by omega⟩).map (Int.cast : ℤ → ℂ) ⊗ₖ 1) ∧
      Matrix.reindex permB permB (T64 8) = (hatT 8).map (Int.cast : ℤ → ℂ) ⊗ₖ z32_4 ∧
      Matrix.reindex permB permB (T64 9) = 1 ⊗ₖ t10_4 ∧
      Matrix.reindex permB permB (T64 10) = 1 ⊗ₖ t11_4 ∧
      Matrix.reindex permB permB (T64 11) = 1 ⊗ₖ t12_4 ∧
      Matrix.reindex permB permB (T64 12) = 1 ⊗ₖ t13_4 ∧
      Matrix.reindex permB permB Z32_64 = 1 ⊗ₖ z32_4 ∧
      Matrix.reindex permB permB PF16_64 = PF16.map (Int.cast : ℤ → ℂ) ⊗ₖ 1) ∧
    ((Omega4ᵀ = -Omega4 ∧ Omega4 * Omega4 = 1) ∧
      (∀ g ∈ ([t10_4, t11_4, t12_4, t13_4] : List _), g ∈ sp4Subspace) ∧
      (∀ a : Fin 10, sp4Basis a ∈ sp4Subspace) ∧
      (∀ a b : Fin 10, sp4Basis a * sp4Basis b - sp4Basis b * sp4Basis a ∈ sp4Subspace) ∧
      (sp4Basis 0 = Complex.I • t10_4 ∧
       sp4Basis 1 = (-Complex.I) • t12_4 ∧
       sp4Basis 2 = (-Complex.I / 8) • brack4 t10_4 (brack4 t11_4 (brack4 t12_4 t13_4)) ∧
       sp4Basis 3 = (-Complex.I / 4) • brack4 t11_4 (brack4 t12_4 t13_4) ∧
       sp4Basis 4 = (-Complex.I / 2) • brack4 t12_4 t13_4 ∧
       sp4Basis 5 = (Complex.I / 4) • brack4 t10_4 (brack4 t11_4 t12_4) ∧
       sp4Basis 6 = (Complex.I / 2) • brack4 t11_4 t12_4 ∧
       sp4Basis 7 = (-Complex.I) • t13_4 ∧
       sp4Basis 8 = (-Complex.I / 2) • brack4 t10_4 t11_4 ∧
       sp4Basis 9 = (-Complex.I) • t11_4) ∧
      Module.finrank ℂ sp4Subspace = 10) ∧
    ((U64 10 * U64 11) ^ 3 = -1 ∧ U_D8 ^ 15 = 1 ∧ U_D8 ^ 3 ≠ 1 ∧ U_D8 ^ 5 ≠ 1) ∧
    (((∀ a : Fin 3, (J_su2 a)ᴴ = -J_su2 a ∧ (K_boost a)ᴴ = K_boost a) ∧
      (∀ a b c : Fin 3, (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) →
        (J_su2 a * J_su2 b - J_su2 b * J_su2 a = J_su2 c ∧
         K_boost a * K_boost b - K_boost b * K_boost a = -J_su2 c ∧
         J_su2 a * K_boost b - K_boost b * J_su2 a = K_boost c)) ∧
      (∀ a : Fin 3, J_su2 a * K_boost a - K_boost a * J_su2 a = 0)) ∧
      diracLaws gamma_p gamma5_4 ∧ diracLaws gamma_m gamma5_4 ∧
      gamma0_p * gamma0_p = 1 ∧ gamma0_m * gamma0_m = 1 ∧
      gamma0_m * gamma0_p = Complex.I • gamma5_4 ∧
      gamma0_p = Complex.I • (gamma0_m * gamma5_4)) := by
  have hNegK1 : ∀ (A : Matrix (Fin 16) (Fin 16) ℂ) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      (-A) ⊗ₖ B = -(A ⊗ₖ B) := fun A B => by
    rw [← neg_one_smul ℂ A, Matrix.smul_kronecker, neg_one_smul]
  have hNegK2 : ∀ (A : Matrix (Fin 16) (Fin 16) ℂ) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      A ⊗ₖ (-B) = -(A ⊗ₖ B) := fun A B => by
    rw [← neg_one_smul ℂ B, Matrix.kronecker_smul, neg_one_smul]
  have hSkewSq : ∀ k : Fin 13, (T64 k)ᴴ = -T64 k ∧ T64 k * T64 k = -1 := by
    intro k
    have hinj := (Matrix.reindexAlgEquiv ℂ ℂ permB).injective
    have hDag : (Matrix.reindex permB permB (T64 k))ᴴ = -(Matrix.reindex permB permB (T64 k)) := by
      rw [permB_T64_split k, Matrix.conjTranspose_kronecker, intCast_matrix_conjTranspose_gen]
      obtain ⟨hRd, _⟩ := T64_right4_dag_sq k
      by_cases hk : k.val < 9
      · have hle : k.val ≤ 8 := Nat.le_of_lt_succ hk
        obtain ⟨hL_tr, _⟩ := hatT_skew_and_sq ⟨k.val, hk⟩
        simp only [T64_left16, hk, ↓reduceDIte, hL_tr, intCast_matrix_neg_gen]
        simp only [hle, ↓reduceIte] at hRd
        rw [hRd, hNegK1]
      · have hgt : ¬ k.val ≤ 8 := by omega
        simp only [T64_left16, hk, ↓reduceDIte, Matrix.transpose_one, intCast_matrix_one_gen]
        simp only [hgt, ↓reduceIte] at hRd
        rw [hRd, hNegK2]
    have hSq : Matrix.reindex permB permB (T64 k) * Matrix.reindex permB permB (T64 k) = -1 := by
      rw [permB_T64_split k, ← Matrix.mul_kronecker_mul, ← intCast_matrix_mul_gen]
      obtain ⟨_, hRs⟩ := T64_right4_dag_sq k
      by_cases hk : k.val < 9
      · have hle : k.val ≤ 8 := Nat.le_of_lt_succ hk
        obtain ⟨_, hL_sq⟩ := hatT_skew_and_sq ⟨k.val, hk⟩
        simp only [T64_left16, hk, ↓reduceDIte, hL_sq, intCast_matrix_neg_gen, intCast_matrix_one_gen]
        simp only [hle, ↓reduceIte] at hRs
        rw [hRs, hNegK1, Matrix.one_kronecker_one]
      · have hgt : ¬ k.val ≤ 8 := by omega
        simp only [T64_left16, hk, ↓reduceDIte, mul_one, intCast_matrix_one_gen]
        simp only [hgt, ↓reduceIte] at hRs
        rw [hRs, hNegK2, Matrix.one_kronecker_one]
    constructor
    · apply hinj
      change Matrix.reindex permB permB (T64 k)ᴴ = Matrix.reindex permB permB (-T64 k)
      rw [← reindex_conjTranspose, hDag, ← Matrix.coe_reindexAlgEquiv ℂ ℂ permB, map_neg]
    · apply hinj
      change Matrix.reindex permB permB (T64 k * T64 k) = Matrix.reindex permB permB (-1)
      rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ permB, map_mul, map_neg, map_one,
        Matrix.coe_reindexAlgEquiv]
      exact hSq
  have hAdj : ∀ i j : Fin 13, i ≠ j →
      T64 i * T64 j = (if adjE13 i j then (-1 : ℂ) else 1) • (T64 j * T64 i) := by
    have hxorZ : ∀ a b : Fin 13, a ≠ b →
        (if adjLeftBool a b then (-1 : ℤ) else 1) * (if adjRightBool a b then (-1 : ℤ) else 1) =
          (if adjE13 a b then (-1 : ℤ) else 1) := by
      decide +kernel
    intro i j hij
    apply (Matrix.reindexAlgEquiv ℂ ℂ permB).injective
    simp only [Matrix.coe_reindexAlgEquiv, map_mul, map_smul, permB_T64_split, ← Matrix.mul_kronecker_mul,
      ← intCast_matrix_mul_gen, T64_left16_comm i j, T64_right4_comm i j, intCast_matrix_smul_gen,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    congr 1
    have hc := congrArg (Int.cast : ℤ → ℂ) (hxorZ i j hij)
    simp only [Int.cast_mul, apply_ite (Int.cast : ℤ → ℂ), Int.cast_neg, Int.cast_one] at hc ⊢
    rw [mul_comm]; exact hc
  have hSp4 : (Omega4ᵀ = -Omega4 ∧ Omega4 * Omega4 = 1) ∧
      (∀ g ∈ ([t10_4, t11_4, t12_4, t13_4] : List _), g ∈ sp4Subspace) ∧
      (∀ a : Fin 10, sp4Basis a ∈ sp4Subspace) ∧
      (∀ a b : Fin 10, sp4Basis a * sp4Basis b - sp4Basis b * sp4Basis a ∈ sp4Subspace) ∧
      (sp4Basis 0 = Complex.I • t10_4 ∧
       sp4Basis 1 = (-Complex.I) • t12_4 ∧
       sp4Basis 2 = (-Complex.I / 8) • brack4 t10_4 (brack4 t11_4 (brack4 t12_4 t13_4)) ∧
       sp4Basis 3 = (-Complex.I / 4) • brack4 t11_4 (brack4 t12_4 t13_4) ∧
       sp4Basis 4 = (-Complex.I / 2) • brack4 t12_4 t13_4 ∧
       sp4Basis 5 = (Complex.I / 4) • brack4 t10_4 (brack4 t11_4 t12_4) ∧
       sp4Basis 6 = (Complex.I / 2) • brack4 t11_4 t12_4 ∧
       sp4Basis 7 = (-Complex.I) • t13_4 ∧
       sp4Basis 8 = (-Complex.I / 2) • brack4 t10_4 t11_4 ∧
       sp4Basis 9 = (-Complex.I) • t11_4) ∧
      Module.finrank ℂ sp4Subspace = 10 := by
    have hb : ∀ a : Fin 10, sp4Basis a ∈ sp4Subspace := by
      rw [sp4Subspace_eq_span]; intro a; exact Submodule.subset_span ⟨a, rfl⟩
    have hg : ∀ g ∈ ([t10_4, t11_4, t12_4, t13_4] : List _), g ∈ sp4Subspace := by
      intro g hg
      have hG := sp4Basis_generated
      have hi1 : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      have hi2 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      rcases List.mem_cons.mp hg with rfl | hg
      · have h0 : t10_4 = (-Complex.I) • sp4Basis 0 := by rw [hG.1, smul_smul, hi1, one_smul]
        rw [h0]; exact sp4Subspace.smul_mem _ (hb 0)
      · rcases List.mem_cons.mp hg with rfl | hg
        · have h9 : t11_4 = Complex.I • sp4Basis 9 := by rw [hG.2.2.2.2.2.2.2.2.2, smul_smul, hi2, one_smul]
          rw [h9]; exact sp4Subspace.smul_mem _ (hb 9)
        · rcases List.mem_cons.mp hg with rfl | hg
          · have h1 : t12_4 = Complex.I • sp4Basis 1 := by rw [hG.2.1, smul_smul, hi2, one_smul]
            rw [h1]; exact sp4Subspace.smul_mem _ (hb 1)
          · rcases List.mem_cons.mp hg with rfl | hnil
            · have h7 : t13_4 = Complex.I • sp4Basis 7 := by rw [hG.2.2.2.2.2.2.2.1, smul_smul, hi2, one_smul]
              rw [h7]; exact sp4Subspace.smul_mem _ (hb 7)
            · simp at hnil
    have hc : ∀ a b : Fin 10, sp4Basis a * sp4Basis b - sp4Basis b * sp4Basis a ∈ sp4Subspace := by
      intro a b
      have ha : Omega4 * sp4Basis a + (sp4Basis a)ᵀ * Omega4 = 0 := hb a
      have hb' : Omega4 * sp4Basis b + (sp4Basis b)ᵀ * Omega4 = 0 := hb b
      have hA : Omega4 * sp4Basis a = -((sp4Basis a)ᵀ * Omega4) := eq_neg_of_add_eq_zero_left ha
      have hB : Omega4 * sp4Basis b = -((sp4Basis b)ᵀ * Omega4) := eq_neg_of_add_eq_zero_left hb'
      show Omega4 * (sp4Basis a * sp4Basis b - sp4Basis b * sp4Basis a) +
        (sp4Basis a * sp4Basis b - sp4Basis b * sp4Basis a)ᵀ * Omega4 = 0
      have hAB : Omega4 * (sp4Basis a * sp4Basis b) = (sp4Basis a)ᵀ * (sp4Basis b)ᵀ * Omega4 := by
        calc Omega4 * (sp4Basis a * sp4Basis b)
            = (Omega4 * sp4Basis a) * sp4Basis b := (Matrix.mul_assoc _ _ _).symm
          _ = -((sp4Basis a)ᵀ * (Omega4 * sp4Basis b)) := by rw [hA, neg_mul, Matrix.mul_assoc]
          _ = (sp4Basis a)ᵀ * (sp4Basis b)ᵀ * Omega4 := by rw [hB, mul_neg, neg_neg, Matrix.mul_assoc]
      have hBA : Omega4 * (sp4Basis b * sp4Basis a) = (sp4Basis b)ᵀ * (sp4Basis a)ᵀ * Omega4 := by
        calc Omega4 * (sp4Basis b * sp4Basis a)
            = (Omega4 * sp4Basis b) * sp4Basis a := (Matrix.mul_assoc _ _ _).symm
          _ = -((sp4Basis b)ᵀ * (Omega4 * sp4Basis a)) := by rw [hB, neg_mul, Matrix.mul_assoc]
          _ = (sp4Basis b)ᵀ * (sp4Basis a)ᵀ * Omega4 := by rw [hA, mul_neg, neg_neg, Matrix.mul_assoc]
      rw [mul_sub, hAB, hBA, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sub_mul]
      abel
    have hfr : Module.finrank ℂ sp4Subspace = 10 := by
      rw [sp4Subspace_eq_span, finrank_span_eq_card sp4Basis_linearIndependent, Fintype.card_fin]
    have hOmProps : Omega4ᵀ = -Omega4 ∧ Omega4 * Omega4 = 1 := by
      refine ⟨?_, ?_⟩
      · unfold Omega4; rw [giC_trans, giC_neg]; exact giC_eq_of_gi4EqBool (by decide +kernel)
      · unfold Omega4; rw [giC_mul, ← giC_one]; exact giC_eq_of_gi4EqBool (by decide +kernel)
    exact ⟨hOmProps, hg, hb, hc, sp4Basis_generated, hfr⟩
  have hOrders : (U64 10 * U64 11) ^ 3 = -1 ∧ U_D8 ^ 15 = 1 ∧ U_D8 ^ 3 ≠ 1 ∧ U_D8 ^ 5 ≠ 1 := by
    have hU64 : (U64 10 * U64 11) ^ 3 = -1 := by
      apply (Matrix.reindexAlgEquiv ℂ ℂ permB).injective
      simp only [Matrix.coe_reindexAlgEquiv, map_pow, map_mul, map_neg, map_one, U64, map_smul, map_add]
      rw [T64_factorization.2.2.2.1, T64_factorization.2.2.2.2.1]
      have h1k : (1 : Matrix (Fin 16 × (Fin 2 × Fin 2)) (Fin 16 × (Fin 2 × Fin 2)) ℂ) = 1 ⊗ₖ 1 :=
        Matrix.one_kronecker_one.symm
      have hs2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
        rw [sq, ← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hs6 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 3 = (1 / 8 : ℂ) := by
        rw [← sq, hs2]; norm_num
      have h4cube : ((1 + t11_4) * (1 + t12_4)) ^ 3 = ((-8 : ℤ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
        have hp : (1 + t11_4) * (1 + t12_4) =
            giC (1 - (matSZZ ⊗ₖ matSZZ) * (matSXZ ⊗ₖ matI2Z)) (matSXZ ⊗ₖ matI2Z + matSZZ ⊗ₖ matSZZ) := by
          unfold t11_4 t12_4; rw [← giC_one, giC_add, giC_add, giC_mul]; simp [add_comm]
        rw [hp, show ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, X ^ 3 = X * X * X from fun X => by rw [pow_succ, pow_two],
          giC_mul, giC_mul, ← giC_one, giC_smul_int (-8)]
        congr 1 <;> exact mat_eq_of_bool2x2 (by decide +kernel)
      have hpow_smul : ∀ (c : ℂ) (A : Matrix (Fin 16) (Fin 16) ℂ)
          (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
          (c • (A ⊗ₖ B)) ^ 3 = (c ^ 3) • ((A ^ 3) ⊗ₖ (B ^ 3)) := by
        intro c A B
        rw [show ∀ X : Matrix (Fin 16 × (Fin 2 × Fin 2)) (Fin 16 × (Fin 2 × Fin 2)) ℂ, X ^ 3 = X * X * X from fun X => by rw [pow_succ, pow_two],
          show A ^ 3 = A * A * A from by rw [pow_succ, pow_two], show B ^ 3 = B * B * B from by rw [pow_succ, pow_two]]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul]
        congr 1; ring
      rw [h1k, ← Matrix.kronecker_add, ← Matrix.kronecker_add,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul, one_mul,
        hpow_smul, hs6, one_pow, h4cube, Matrix.kronecker_smul, smul_smul,
        show (1 / 8 : ℂ) * ((-8 : ℤ) : ℂ) = -1 by norm_num, neg_one_smul]
    have hUD8_fold : ([1, 2, 4, 6, 0, 3, 5, 7] : List (Fin 9)).foldl
        (fun a k => dMul ⟨plusOneL k, 1⟩ a) ⟨oneL, 0⟩ = ⟨SD8_redL, 2⟩ := by decide +kernel
    have hUD8_eq : U_D8 = toR ⟨SD8_redL, 2⟩ := by
      rw [← hUD8_fold, toR_foldl_plusOne, toR_oneD]; rfl
    have hm2 : dMul ⟨SD8_redL, 2⟩ ⟨SD8_redL, 2⟩ = ⟨ud8_2L, 2⟩ := by decide +kernel
    have hm3 : dMul ⟨ud8_2L, 2⟩ ⟨SD8_redL, 2⟩ = ⟨ud8_3L, 4⟩ := by decide +kernel
    have hm5 : dMul ⟨ud8_3L, 4⟩ ⟨ud8_2L, 2⟩ = ⟨ud8_5L, 4⟩ := by decide +kernel
    have hm10 : dMul ⟨ud8_5L, 4⟩ ⟨ud8_5L, 4⟩ = ⟨ud8_10L, 4⟩ := by decide +kernel
    have hm15 : dMul ⟨ud8_10L, 4⟩ ⟨ud8_5L, 4⟩ = ⟨oneL, 0⟩ := by decide +kernel
    have hp2 : U_D8 ^ 2 = toR ⟨ud8_2L, 2⟩ := by rw [hUD8_eq, sq, toR_mul_eq _ _ _ hm2]
    have hp3 : U_D8 ^ 3 = toR ⟨ud8_3L, 4⟩ := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hp2, hUD8_eq, toR_mul_eq _ _ _ hm3]
    have hp5 : U_D8 ^ 5 = toR ⟨ud8_5L, 4⟩ := by
      rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, hp3, hp2, toR_mul_eq _ _ _ hm5]
    have hp10 : U_D8 ^ 10 = toR ⟨ud8_10L, 4⟩ := by
      rw [show (10 : ℕ) = 5 + 5 by rfl, pow_add, hp5, toR_mul_eq _ _ _ hm10]
    have hp15 : U_D8 ^ 15 = 1 := by
      rw [show (15 : ℕ) = 10 + 5 by rfl, pow_add, hp10, hp5, toR_mul_eq _ _ _ hm15, toR_oneD]
    have h3nz : toMat16 ud8_3L 0 1 ≠ 0 := by decide +kernel
    have h5nz : toMat16 ud8_5L 0 1 ≠ 0 := by decide +kernel
    exact ⟨hU64, hp15,
      by rw [hp3]; exact (toR_ne_pm_one_of_offdiag ⟨ud8_3L, 4⟩ 0 1 (by decide) h3nz).1,
      by rw [hp5]; exact (toR_ne_pm_one_of_offdiag ⟨ud8_5L, 4⟩ 0 1 (by decide) h5nz).1⟩
  have hSpinDirac :
      ((∀ a : Fin 3, (J_su2 a)ᴴ = -J_su2 a ∧ (K_boost a)ᴴ = K_boost a) ∧
      (∀ a b c : Fin 3, (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) →
        (J_su2 a * J_su2 b - J_su2 b * J_su2 a = J_su2 c ∧
         K_boost a * K_boost b - K_boost b * K_boost a = -J_su2 c ∧
         J_su2 a * K_boost b - K_boost b * J_su2 a = K_boost c)) ∧
      (∀ a : Fin 3, J_su2 a * K_boost a - K_boost a * J_su2 a = 0)) ∧
      diracLaws gamma_p gamma5_4 ∧ diracLaws gamma_m gamma5_4 ∧
      gamma0_p * gamma0_p = 1 ∧ gamma0_m * gamma0_m = 1 ∧
      gamma0_m * gamma0_p = Complex.I • gamma5_4 ∧
      gamma0_p = Complex.I • (gamma0_m * gamma5_4) := by
    have hSL : (∀ a : Fin 3, (J_su2 a)ᴴ = -J_su2 a ∧ (K_boost a)ᴴ = K_boost a) ∧
        (∀ a b c : Fin 3, (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) →
        (J_su2 a * J_su2 b - J_su2 b * J_su2 a = J_su2 c ∧
         K_boost a * K_boost b - K_boost b * K_boost a = -J_su2 c ∧
         J_su2 a * K_boost b - K_boost b * J_su2 a = K_boost c)) ∧
        (∀ a : Fin 3, J_su2 a * K_boost a - K_boost a * J_su2 a = 0) := by
      have hJK_herm : ∀ a : Fin 3, (J_su2 a)ᴴ = -J_su2 a ∧ (K_boost a)ᴴ = K_boost a := by
        intro a
        have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
        refine ⟨?_, ?_⟩
        · rw [J_su2_eq_giC, Matrix.conjTranspose_smul, hhalf, giC_dag, ← smul_neg, giC_neg]
          congr 1; fin_cases a <;> exact giC_eq_of_gi4EqBool (by decide +kernel)
        · rw [K_boost_eq_giC, Matrix.conjTranspose_smul, hhalf, giC_dag]
          congr 1; fin_cases a <;> exact giC_eq_of_gi4EqBool (by decide +kernel)
      have hhalf2p : ∀ (X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
          X = ((2 : ℤ) : ℂ) • Y → ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • X = (1 / 2 : ℂ) • Y := by
        intro X Y hXY; rw [hXY, smul_smul]; congr 1; push_cast; ring
      have hhalf2n : ∀ (X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
          X = ((-2 : ℤ) : ℂ) • Y → ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • X = -((1 / 2 : ℂ) • Y) := by
        intro X Y hXY; rw [hXY, smul_smul, ← neg_smul]; congr 1; push_cast; ring
      refine ⟨hJK_herm, ?_, ?_⟩
      · intro a b c hcyc
        rcases hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        all_goals
          simp only [J_su2_eq_giC, K_boost_eq_giC, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub]
          refine ⟨?_, ?_, ?_⟩
          · apply hhalf2p
            rw [giC_mul, giC_mul, giC_sub, giC_smul_int]
            exact giC_eq_of_gi4EqBool (by decide +kernel)
          · apply hhalf2n
            rw [giC_mul, giC_mul, giC_sub, giC_smul_int]
            exact giC_eq_of_gi4EqBool (by decide +kernel)
          · apply hhalf2p
            rw [giC_mul, giC_mul, giC_sub, giC_smul_int]
            exact giC_eq_of_gi4EqBool (by decide +kernel)
      · intro a
        simp only [J_su2_eq_giC, K_boost_eq_giC, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub]
        have hne : ((1 / 2 : ℂ) * (1 / 2 : ℂ)) ≠ 0 := by norm_num
        rw [smul_eq_zero_iff_right hne, giC_mul, giC_mul, giC_sub, ← giC_zero]
        fin_cases a <;> exact giC_eq_of_gi4EqBool (by decide +kernel)
    have hDirP : diracLaws gamma_p gamma5_4 :=
      diracLaws_of_Z gamma_p gamma_pZ gamma_p_eq_giC
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hDirM : diracLaws gamma_m gamma5_4 :=
      diracLaws_of_Z gamma_m gamma_mZ gamma_m_eq_giC
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hCross : gamma0_p * gamma0_p = 1 ∧ gamma0_m * gamma0_m = 1 ∧
        gamma0_m * gamma0_p = Complex.I • gamma5_4 ∧
        gamma0_p = Complex.I • (gamma0_m * gamma5_4) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold gamma0_p; rw [giC_mul, ← giC_one]; exact giC_eq_of_gi4EqBool (by decide +kernel)
      · unfold gamma0_m; rw [giC_mul, ← giC_one]; exact giC_eq_of_gi4EqBool (by decide +kernel)
      · unfold gamma0_m gamma0_p; rw [gamma5_4_eq_giC, giC_mul, giC_smul_I]
        exact giC_eq_of_gi4EqBool (by decide +kernel)
      · unfold gamma0_p gamma0_m; rw [gamma5_4_eq_giC, giC_mul, giC_smul_I]
        exact giC_eq_of_gi4EqBool (by decide +kernel)
    exact ⟨hSL, hDirP, hDirM, hCross⟩
  exact ⟨hSkewSq, hAdj, T64_factorization, hSp4, hOrders, hSpinDirac⟩

/-! ## §2 `E_{12}` `l = 3` `s_9 = -1` Spacetime Parity & `{0, π}^3` Fermion-Doubling `L_{240}` Gap (`CRY-108`) -/

def C_A3 : Matrix (Fin 3) (Fin 3) ℤ := ![![2, -1, 0], ![-1, 2, -1], ![0, -1, 2]]
def C_A3_inv4 : Matrix (Fin 3) (Fin 3) ℤ := ![![3, 2, 1], ![2, 4, 2], ![1, 2, 3]]

private lemma C_A3_inv4_mul : C_A3 * C_A3_inv4 = (4 : ℤ) • 1 := by decide

def a3Wts300 : List (ℤ × ℤ × ℤ × ℕ) :=
[
    (3, 0, 0, 1), (1, 1, 0, 1), (2, -1, 1, 1), (-1, 2, 0, 1),
    (2, 0, -1, 1), (0, 0, 1, 1), (-3, 3, 0, 1), (1, -2, 2, 1),
    (0, 1, -1, 1), (-2, 1, 1, 1), (1, -1, 0, 1), (-1, -1, 2, 1),
    (-2, 2, -1, 1), (1, 0, -2, 1), (0, -3, 3, 1), (-1, 0, 0, 1),
    (0, -2, 1, 1), (-1, 1, -2, 1), (0, -1, -1, 1), (0, 0, -3, 1)
  ]

def a3Wts110 : List (ℤ × ℤ × ℤ × ℕ) :=
[
    (1, 1, 0, 1), (2, -1, 1, 1), (-1, 2, 0, 1), (2, 0, -1, 1),
    (0, 0, 1, 2), (1, -2, 2, 1), (0, 1, -1, 2), (-2, 1, 1, 1),
    (1, -1, 0, 2), (-1, -1, 2, 1), (-2, 2, -1, 1), (1, 0, -2, 1),
    (-1, 0, 0, 2), (0, -2, 1, 1), (-1, 1, -2, 1), (0, -1, -1, 1)
  ]

def a3Wts001 : List (ℤ × ℤ × ℤ × ℕ) :=
[
    (0, 0, 1, 1), (0, 1, -1, 1), (1, -1, 0, 1), (-1, 0, 0, 1)
  ]

def wtVec (w : ℤ × ℤ × ℤ × ℕ) : Fin 3 → ℤ := ![w.1, w.2.1, w.2.2.1]

def n10OfWeight (base : ℤ) (pa w : Fin 3 → ℤ) : ℤ :=
  base + (C_A3_inv4 *ᵥ (pa - w)) 0 / 4

def s9MinusParity (n9 n10 : ℤ) : ℤ :=
  if (n9 + n10) % 2 = 0 then 1 else -1

def s9PlusParity (n10 : ℤ) : ℤ :=
  if n10 % 2 = 0 then 1 else -1

def weylReflA3 (j : Fin 3) (w : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => w i - w j * C_A3 i j

def ip4A3 (u v : Fin 3 → ℤ) : ℤ := u ⬝ᵥ (C_A3_inv4 *ᵥ v)

def posRootsA3 : List (Fin 3 → ℤ) :=
  [![2, -1, 0], ![-1, 2, -1], ![0, -1, 2], ![1, 1, -1], ![-1, 1, 1], ![1, 0, 1]]

def simpleRootsA3 : List (Fin 3 → ℤ) :=
  [![2, -1, 0], ![-1, 2, -1], ![0, -1, 2]]

def wtMultOf (wts : List (ℤ × ℤ × ℤ × ℕ)) (u : Fin 3 → ℤ) : ℤ :=
  match wts.find? (fun x => x.1 == u 0 && x.2.1 == u 1 && x.2.2.1 == u 2) with
  | some x => (x.2.2.2 : ℤ)
  | none => 0

def freudDenomA3 (pa u : Fin 3 → ℤ) : ℤ :=
  let rho : Fin 3 → ℤ := ![1, 1, 1]
  ip4A3 (pa + rho) (pa + rho) - ip4A3 (u + rho) (u + rho)

def freudRhsA3 (wts : List (ℤ × ℤ × ℤ × ℕ)) (u : Fin 3 → ℤ) : ℤ :=
  2 * posRootsA3.foldl (fun acc al =>
    acc + ([1, 2, 3, 4] : List ℤ).foldl (fun acc2 k =>
      let w : Fin 3 → ℤ := fun i => u i + k * al i
      let m := wtMultOf wts w
      if m = 0 then acc2 else acc2 + m * ip4A3 w al) 0) 0

def l3WeightsVerified (wts : List (ℤ × ℤ × ℤ × ℕ)) (base : ℤ) (pa : Fin 3 → ℤ) : Prop :=
  (wts.map (fun x => (x.1, x.2.1, x.2.2.1))).Nodup ∧
  (∃ x ∈ wts, (∀ k : Fin 3, wtVec x k = pa k) ∧ x.2.2.2 = 1) ∧
  (∀ x ∈ wts,
    0 < x.2.2.2 ∧
    (∀ i : Fin 3, (C_A3_inv4 *ᵥ (pa - wtVec x)) i % 4 = 0 ∧ 0 ≤ (C_A3_inv4 *ᵥ (pa - wtVec x)) i) ∧
    (∀ j : Fin 3, ∃ y ∈ wts, (∀ k : Fin 3, wtVec y k = weylReflA3 j (wtVec x) k) ∧ y.2.2.2 = x.2.2.2) ∧
    ((∀ k : Fin 3, wtVec x k = pa k) ∨
      (0 < freudDenomA3 pa (wtVec x) ∧
       freudDenomA3 pa (wtVec x) * (x.2.2.2 : ℤ) = freudRhsA3 wts (wtVec x))) ∧
    (∀ al ∈ simpleRootsA3,
      let u : Fin 3 → ℤ := fun i => wtVec x i - al i
      wtMultOf wts u ≠ 0 ∨ freudRhsA3 wts u = 0) ∧
    s9MinusParity 3 (n10OfWeight base pa (wtVec x)) = -s9PlusParity (n10OfWeight base pa (wtVec x)))

def n10Counts (wts : List (ℤ × ℤ × ℤ × ℕ)) (base : ℤ) (pa : Fin 3 → ℤ) : ℕ × ℕ × ℕ × ℕ :=
  ( (wts.filter fun x => decide (n10OfWeight base pa (wtVec x) = 0)).foldl (fun acc x => acc + x.2.2.2) 0,
    (wts.filter fun x => decide (n10OfWeight base pa (wtVec x) = 1)).foldl (fun acc x => acc + x.2.2.2) 0,
    (wts.filter fun x => decide (n10OfWeight base pa (wtVec x) = 2)).foldl (fun acc x => acc + x.2.2.2) 0,
    (wts.filter fun x => decide (n10OfWeight base pa (wtVec x) = 3)).foldl (fun acc x => acc + x.2.2.2) 0 )

def s9MinusCounts (wts : List (ℤ × ℤ × ℤ × ℕ)) (base : ℤ) (pa : Fin 3 → ℤ) : ℕ × ℕ :=
  ( (wts.filter fun x => decide (s9MinusParity 3 (n10OfWeight base pa (wtVec x)) = -1)).foldl (fun acc x => acc + x.2.2.2) 0,
    (wts.filter fun x => decide (s9MinusParity 3 (n10OfWeight base pa (wtVec x)) = 1)).foldl (fun acc x => acc + x.2.2.2) 0 )

noncomputable def cornerK (b : Bool × Bool × Bool) : Fin 3 → ℝ :=
  ![if b.1 then Real.pi else 0, if b.2.1 then Real.pi else 0, if b.2.2 then Real.pi else 0]

def cornerChi (b : Bool × Bool × Bool) : ℤ :=
  (if b.1 then -1 else 1) * (if b.2.1 then -1 else 1) * (if b.2.2 then -1 else 1)

/-- **Headline Theorem 6 (`E12_L3_S9Minus_SpacetimeParity_And_FermionDoubling_L240_Gap`, Hostile Read AT/AW, `CRY-108`, `shape, not a result`):**
1. Exhaustively certifies all three `A_3 = {10, 11, 12}` Freudenthal weight systems (with `l = 3` highest weights
   `[3,0,0]` (`20` distinct weights, dim `20`), `[1,1,0]` (`16` distinct weights, dim `20`), `[0,0,1] = 4bar`
   (`4` distinct weights, dim `4`), `n_{10}` base offsets `0, 1, 2` put in from `E_{12}` level-3): `Nodup`,
   highest-weight multiplicity `1`, strict positivity, Weyl reflection closure, exact integer Freudenthal
   multiplicity recursion with positive denominator on every lower weight, boundary completeness (`freudRhsA3 = 0`
   on every absent downward simple-root step), arithmetic `s_9 = -1` parity `(-1)^{3 + n_{10}} = -(-1)^{n_{10}}`,
   and exact `n_{10}` partitions `(1,3,6,10)`, `(0,3,9,8)`, `(0,0,3,1)`.
2. On all `8` Brillouin-zone corners `k in {0, pi}^3`, `(sin k_1, sin k_2, sin k_3)` vanishes
   identically while `chi = cos k_1 cos k_2 cos k_3` cancels `4 (+1) + 4 (-1) = 0` (Nielsen-Ninomiya
   doubling); meanwhile `E10126AndE11E12GravityLine.L240_corner` vanishes IF AND ONLY IF `k = (0,0,0)`,
   and takes strictly positive exact Wilson gap values `23/30, 14/15, 31/30 > 0` on all `7` doublers (`CRY-108`). -/
theorem E12_L3_S9Minus_SpacetimeParity_And_FermionDoubling_L240_Gap :
    C_A3 * C_A3_inv4 = (4 : ℤ) • 1 ∧
    (l3WeightsVerified a3Wts300 0 ![3, 0, 0] ∧
      l3WeightsVerified a3Wts110 1 ![1, 1, 0] ∧
      l3WeightsVerified a3Wts001 2 ![0, 0, 1]) ∧
    ((a3Wts300.length = 20 ∧ a3Wts110.length = 16 ∧ a3Wts001.length = 4) ∧
      (a3Wts300.foldl (fun acc x => acc + x.2.2.2) 0 = 20 ∧
      a3Wts110.foldl (fun acc x => acc + x.2.2.2) 0 = 20 ∧
      a3Wts001.foldl (fun acc x => acc + x.2.2.2) 0 = 4) ∧
      n10Counts a3Wts300 0 ![3, 0, 0] = (1, 3, 6, 10) ∧
      n10Counts a3Wts110 1 ![1, 1, 0] = (0, 3, 9, 8) ∧
      n10Counts a3Wts001 2 ![0, 0, 1] = (0, 0, 3, 1)) ∧
    (s9MinusCounts a3Wts300 0 ![3, 0, 0] = (7, 13) ∧
      s9MinusCounts a3Wts110 1 ![1, 1, 0] = (9, 11) ∧
      s9MinusCounts a3Wts001 2 ![0, 0, 1] = (3, 1)) ∧
    (∀ b : Bool × Bool × Bool, ∀ i : Fin 3, Real.sin (cornerK b i) = 0) ∧
    (∀ b : Bool × Bool × Bool,
      (cornerChi b : ℝ) = Real.cos (cornerK b 0) * Real.cos (cornerK b 1) * Real.cos (cornerK b 2)) ∧
    ((Finset.univ.filter fun b : Bool × Bool × Bool => cornerChi b = 1).card = 4 ∧
      (Finset.univ.filter fun b : Bool × Bool × Bool => cornerChi b = -1).card = 4 ∧
      ∑ b : Bool × Bool × Bool, cornerChi b = 0) ∧
    (∀ b : Bool × Bool × Bool,
      L240_corner b.1 b.2.1 b.2.2 = 0 ↔ b = (false, false, false)) ∧
    (∀ b : Bool × Bool × Bool,
      b ≠ (false, false, false) → 0 < L240_corner b.1 b.2.1 b.2.2) ∧
    (L240_corner true false false = (23 : ℚ) / 30 ∧
      L240_corner true true false = (14 : ℚ) / 15 ∧
      L240_corner true true true = (31 : ℚ) / 30) := by
  have hv300 : l3WeightsVerified a3Wts300 0 ![3, 0, 0] := by unfold l3WeightsVerified; decide +kernel
  have hv110 : l3WeightsVerified a3Wts110 1 ![1, 1, 0] := by unfold l3WeightsVerified; decide +kernel
  have hv001 : l3WeightsVerified a3Wts001 2 ![0, 0, 1] := by unfold l3WeightsVerified; decide +kernel
  have hlen : a3Wts300.length = 20 ∧ a3Wts110.length = 16 ∧ a3Wts001.length = 4 :=
    ⟨by decide, by decide, by decide⟩
  have hdim : a3Wts300.foldl (fun acc x => acc + x.2.2.2) 0 = 20 ∧
      a3Wts110.foldl (fun acc x => acc + x.2.2.2) 0 = 20 ∧
      a3Wts001.foldl (fun acc x => acc + x.2.2.2) 0 = 4 :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hn10 : n10Counts a3Wts300 0 ![3, 0, 0] = (1, 3, 6, 10) ∧
      n10Counts a3Wts110 1 ![1, 1, 0] = (0, 3, 9, 8) ∧
      n10Counts a3Wts001 2 ![0, 0, 1] = (0, 0, 3, 1) :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hs9 : s9MinusCounts a3Wts300 0 ![3, 0, 0] = (7, 13) ∧
      s9MinusCounts a3Wts110 1 ![1, 1, 0] = (9, 11) ∧
      s9MinusCounts a3Wts001 2 ![0, 0, 1] = (3, 1) :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hsin : ∀ b : Bool × Bool × Bool, ∀ i : Fin 3, Real.sin (cornerK b i) = 0 := by
    intro ⟨b0, b1, b2⟩ i
    fin_cases i <;> [cases b0; cases b1; cases b2] <;>
      simp [cornerK, Real.sin_zero, Real.sin_pi]
  have hchi : ∀ b : Bool × Bool × Bool,
      (cornerChi b : ℝ) = Real.cos (cornerK b 0) * Real.cos (cornerK b 1) * Real.cos (cornerK b 2) := by
    intro ⟨b0, b1, b2⟩
    cases b0 <;> cases b1 <;> cases b2 <;>
      simp [cornerChi, cornerK, Real.cos_zero, Real.cos_pi]
  have hcards : (Finset.univ.filter fun b : Bool × Bool × Bool => cornerChi b = 1).card = 4 ∧
      (Finset.univ.filter fun b : Bool × Bool × Bool => cornerChi b = -1).card = 4 ∧
      ∑ b : Bool × Bool × Bool, cornerChi b = 0 :=
    ⟨by decide, by decide, by decide⟩
  obtain ⟨_, _, _, _, h000, h100, h010, h001, h110, h101, h011, h111, hposL⟩ :=
    E8_V5_Partition_And_L240_DoublerCorners
  have hiff : ∀ b : Bool × Bool × Bool, L240_corner b.1 b.2.1 b.2.2 = 0 ↔ b = (false, false, false) := by
    rintro ⟨b0, b1, b2⟩
    cases b0 <;> cases b1 <;> cases b2 <;>
      simp only [h000, h100, h010, h001, h110, h101, h011, h111] <;> norm_num
  have hpos : ∀ b : Bool × Bool × Bool, b ≠ (false, false, false) → 0 < L240_corner b.1 b.2.1 b.2.2 := by
    rintro ⟨b0, b1, b2⟩ hne
    have hor : (b0 || b1 || b2) = true := by
      cases b0 <;> cases b1 <;> cases b2 <;> simp_all
    exact hposL b0 b1 b2 hor
  exact ⟨C_A3_inv4_mul, ⟨hv300, hv110, hv001⟩, ⟨hlen, hdim, hn10⟩, hs9, hsin, hchi, hcards, hiff, hpos,
    ⟨h100, h110, h111⟩⟩


#print axioms E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac
#print axioms E12_L3_S9Minus_SpacetimeParity_And_FermionDoubling_L240_Gap

end Physics.Particles.SpinorAndDirac
