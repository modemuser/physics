import Mathlib
import Physics.E8.Basic

/-!
# Two Hands as Two Halves of One Tick

**Records:** CRY-1384
**Shows:**
- `Wfix_mul_Wrev`: `Wfix (half p) * Wrev (half p) = Wstrang p`.
- `Wfix_conjTranspose`: `(Wfix p)ᴴ = Wrev (-p)` and `(Wstrang p)ᴴ = Wstrang (-p)`.
- `twoHands_eq_strang`: on `L ⊕ R` (`Fin 2 ⊕ Fin 2`) with `H1 p = fromBlocks (Wfix (half p)) 0 0 (Wfix (-half p))` and hand-swap `S4 = fromBlocks 0 1 1 0`, `H1 p * S4 * (H1 p)ᴴ * S4 = fromBlocks (Wstrang p) 0 0 (Wstrang p)ᴴ`.
**Does not show:**
- Pauli `2×2` matrices `σX, σY, σZ` and 1-axis step `qa`. Whether a single physical machine tick executes one stage or two swapped half-stages (`R7`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TwoHandsAsTwoHalves

open Complex Matrix

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Mat4 := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

def σX : Mat2 := !![0, 1; 1, 0]
def σY : Mat2 := !![0, -I; I, 0]
def σZ : Mat2 := !![1, 0; 0, -1]

lemma σX_sq : σX * σX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σX, Matrix.mul_apply, Fin.sum_univ_two]

lemma σY_sq : σY * σY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σY, Matrix.mul_apply, Fin.sum_univ_two]

lemma σZ_sq : σZ * σZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma σX_conjTranspose : σXᴴ = σX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σX]

lemma σY_conjTranspose : σYᴴ = σY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σY]

lemma σZ_conjTranspose : σZᴴ = σZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σZ]

noncomputable def qa (M : Mat2) (θ : ℝ) : Mat2 :=
  (Real.cos θ : ℂ) • (1 : Mat2) - (I * (Real.sin θ : ℂ)) • M

lemma qa_mul (M : Mat2) (hM : M * M = 1) (a b : ℝ) :
    qa M a * qa M b = qa M (a + b) := by
  unfold qa
  rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, one_mul, mul_one, hM, smul_smul, smul_smul, smul_smul, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Real.cos_add, Real.sin_add]
  push_cast
  split_ifs
  · ring_nf; simp [I_sq]; ring
  · ring_nf

lemma qa_conjTranspose (M : Mat2) (hH : Mᴴ = M) (θ : ℝ) :
    (qa M θ)ᴴ = qa M (-θ) := by
  unfold qa
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hH]
  have h1 : star (Real.cos θ : ℂ) = (Real.cos (-θ) : ℂ) := by
    rw [Real.cos_neg]; change starRingEnd ℂ (Real.cos θ : ℂ) = _; exact Complex.conj_ofReal _
  have h2 : star (I * (Real.sin θ : ℂ)) = I * (Real.sin (-θ) : ℂ) := by
    rw [Real.sin_neg, Complex.ofReal_neg, star_mul', show star (I : ℂ) = -I from Complex.conj_I]
    change (-I) * starRingEnd ℂ (Real.sin θ : ℂ) = _
    rw [Complex.conj_ofReal]; ring
  rw [h1, h2]

noncomputable def Wfix (p : Fin 3 → ℝ) : Mat2 :=
  qa σX (p 0) * qa σY (p 1) * qa σZ (p 2)

noncomputable def Wrev (p : Fin 3 → ℝ) : Mat2 :=
  qa σZ (p 2) * qa σY (p 1) * qa σX (p 0)

noncomputable def Wstrang (p : Fin 3 → ℝ) : Mat2 :=
  qa σX (p 0 / 2) * qa σY (p 1 / 2) * qa σZ (p 2) * qa σY (p 1 / 2) * qa σX (p 0 / 2)

theorem Wfix_mul_Wrev (p : Fin 3 → ℝ) :
    Wfix (fun i => p i / 2) * Wrev (fun i => p i / 2) = Wstrang p := by
  unfold Wfix Wrev Wstrang
  have hz : qa σZ (p 2 / 2) * qa σZ (p 2 / 2) = qa σZ (p 2) := by
    rw [qa_mul σZ σZ_sq]; ring_nf
  simp only [mul_assoc]
  rw [← mul_assoc (qa σZ (p 2 / 2)) (qa σZ (p 2 / 2)), hz]

theorem Wfix_conjTranspose (p : Fin 3 → ℝ) :
    (Wfix p)ᴴ = Wrev (fun i => -p i) := by
  unfold Wfix Wrev
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    qa_conjTranspose σZ σZ_conjTranspose,
    qa_conjTranspose σY σY_conjTranspose,
    qa_conjTranspose σX σX_conjTranspose,
    mul_assoc]

theorem Wrev_conjTranspose (p : Fin 3 → ℝ) :
    (Wrev p)ᴴ = Wfix (fun i => -p i) := by
  unfold Wfix Wrev
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    qa_conjTranspose σX σX_conjTranspose,
    qa_conjTranspose σY σY_conjTranspose,
    qa_conjTranspose σZ σZ_conjTranspose,
    mul_assoc]

theorem Wstrang_conjTranspose (p : Fin 3 → ℝ) :
    (Wstrang p)ᴴ = Wstrang (fun i => -p i) := by
  unfold Wstrang
  simp only [Matrix.conjTranspose_mul,
    qa_conjTranspose σX σX_conjTranspose,
    qa_conjTranspose σY σY_conjTranspose,
    qa_conjTranspose σZ σZ_conjTranspose,
    neg_div, mul_assoc]

def S4 : Mat4 := Matrix.fromBlocks 0 1 1 0

noncomputable def H1 (p : Fin 3 → ℝ) : Mat4 :=
  Matrix.fromBlocks (Wfix (fun i => p i / 2)) 0 0 (Wfix (fun i => -(p i / 2)))

theorem twoHands_eq_strang (p : Fin 3 → ℝ) :
    H1 p * S4 * (H1 p)ᴴ * S4 = Matrix.fromBlocks (Wstrang p) 0 0 (Wstrang p)ᴴ := by
  unfold H1 S4
  rw [Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply]
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  have hL : Wfix (fun i => p i / 2) * (Wfix (fun i => -(p i / 2)))ᴴ = Wstrang p := by
    rw [Wfix_conjTranspose]
    simp only [neg_neg]
    exact Wfix_mul_Wrev p
  have hR : Wfix (fun i => -(p i / 2)) * (Wfix (fun i => p i / 2))ᴴ = (Wstrang p)ᴴ := by
    rw [Wfix_conjTranspose, Wstrang_conjTranspose]
    have heq : (fun i => -(p i / 2)) = (fun i => (-p i) / 2) := by funext i; ring
    have heq2 : (fun i => -(p i / 2)) = (fun i => (-p i) / 2) := heq
    rw [heq]
    exact Wfix_mul_Wrev (fun i => -p i)
  rw [hL, hR]

end Physics.SpaceTime.TwoHandsAsTwoHalves

#print axioms Physics.SpaceTime.TwoHandsAsTwoHalves.Wfix_mul_Wrev
#print axioms Physics.SpaceTime.TwoHandsAsTwoHalves.Wfix_conjTranspose
#print axioms Physics.SpaceTime.TwoHandsAsTwoHalves.twoHands_eq_strang
