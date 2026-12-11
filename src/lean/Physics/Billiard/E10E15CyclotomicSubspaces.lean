import Physics.Billiard.MirrorLadder
import Mathlib

/-!
# Cyclotomic subspaces of E12 to E15: positive-definiteness and uniqueness of E13's Phi_8 web pocket

**Records:** CRY-891
**Shows:**
- §1 **Diagrams, orthogonal splits `E_N = E10 + A_{N-10}`, and bipartite turns (`N = 12..15`)**: `C12`, `C14`, `C15`, `C12_split_eq`, `C14_split_eq`, `C15_split_eq` (extending `C13_split_eq`), `E12_halfSteps_sq`, `E14_halfSteps_sq`, `E15_halfSteps_sq` (extending `E13_halfSteps_sq`), `M_F_eq_refl_prod` /.
- §2 **Exact characteristic polynomials via companion conjugation**: `charpoly_of_companion_conj`, `ker_coprime_charpoly_eq_bot`, `ker_factor_finrank_le`, `T12_charpoly_eq`, `T13_charpoly_eq`, `T14_charpoly_eq`, `T15_charpoly_eq`, and explicit factorizations over `ℚ` into cyclotomic polynomials and Salem polynomials.
- `N = 12`: `Φ_3 * S12` (deg `2 + 10`),
- `N = 13`: `Φ_2 * Φ_8 * S13` (deg `1 + 4 + 8`),
- `N = 14`: `Φ_5 * S14` (deg `4 + 10`),
**Does not show:**
- The diagrams `C12, C13, C14, C15` extending `Ten.C10` along the long arm by `m = N - 10` nodes (`C13`, `M_F13`, `M_G13`, `M_T13`, and `E13_Phi8` basis `b0..b3` reused directly from `Physics.MirrorLadder`).
- The bipartite half-step partitions `F_N` (containing `{2, 3, 5, 7, 9, 11, ...}`) and `G_N` (containing `{1, 4, 6, 8, 10, 12, ...}`), with full bipartite turn `T_N = G_N * F_N`.
- Web level `L = Ten.level (yPartN v) = v 9` and frame `f = Ten.frame (yPartN v) = v 8 + v 10 - v 9`. **Textbook vs model's own.**
- Textbook: bipartite Coxeter characteristic polynomials `charpoly (T_N)` over `ℤ` and `ℚ`, irreducibility of the reduced Salem factors via `ZMod 2` / `ZMod 3` Rabin tests and Gauss's lemma, positive-definiteness of finite-order Coxeter eigenspaces via Gram matrices, Sylvester minors, and triangular sum-of-squares (`L D.
**Rests on:** none (mathematics only)
-/

namespace Physics.Billiard.E10E15CyclotomicSubspaces

open Physics.E8.Storeys Matrix Polynomial Physics.Billiard.Ten Physics.Billiard.WebMotion
  Physics.Billiard.MirrorLadder

/-! ## §1 Diagrams `C12, C13, C14, C15`, orthogonal splits, and bipartite turns -/

/-- The 12-node Cartan matrix `C12` (`E12`). -/
def C12 : Cm 12 :=
  !![2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

/-- The 14-node Cartan matrix `C14` (`E14`). -/
def C14 : Cm 14 :=
  !![2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

/-- The 15-node Cartan matrix `C15` (`E15`). -/
def C15 : Cm 15 :=
  !![2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

theorem C12_extends_C10 (i j : Fin 10) :
    C12 (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) = C10 i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem C13_extends_C10 (i j : Fin 10) :
    C13 (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) = C10 i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem C14_extends_C10 (i j : Fin 10) :
    C14 (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) = C10 i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem C15_extends_C10 (i j : Fin 10) :
    C15 (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) = C10 i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem C12_symm : C12ᵀ = C12 := by decide +kernel
theorem C13_symm : C13ᵀ = C13 := by decide +kernel
theorem C14_symm : C14ᵀ = C14 := by decide +kernel
theorem C15_symm : C15ᵀ = C15 := by decide +kernel

def form12 (v w : Fin 12 → ℤ) : ℤ := v ⬝ᵥ (C12 *ᵥ w)
def form14 (v w : Fin 14 → ℤ) : ℤ := v ⬝ᵥ (C14 *ᵥ w)
def form15 (v w : Fin 15 → ℤ) : ℤ := v ⬝ᵥ (C15 *ᵥ w)

theorem qA_four (k : Fin 4 → ℤ) :
    qA 4 k = 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 - k 0 * k 1 - k 1 * k 2 - k 2 * k 3) := by
  simp [qA, qChain, Fin.tail]; ring

theorem qA_five (k : Fin 5 → ℤ) :
    qA 5 k = 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 + k 4 ^ 2 -
      k 0 * k 1 - k 1 * k 2 - k 2 * k 3 - k 3 * k 4) := by
  simp [qA, qChain, Fin.tail]; ring

def yPart12 (v : Fin 12 → ℤ) : Fin 10 → ℤ :=
  ![v 0 + 2 * v 10, v 1 + 3 * v 10, v 2 + 4 * v 10, v 3 + 6 * v 10, v 4 + 5 * v 10,
    v 5 + 4 * v 10, v 6 + 3 * v 10, v 7 + 2 * v 10, v 8 + v 10, v 9]

def kPart12 (v : Fin 12 → ℤ) : Fin 2 → ℤ := ![v 10, v 11]

def yPart14 (v : Fin 14 → ℤ) : Fin 10 → ℤ :=
  ![v 0 + 2 * v 10, v 1 + 3 * v 10, v 2 + 4 * v 10, v 3 + 6 * v 10, v 4 + 5 * v 10,
    v 5 + 4 * v 10, v 6 + 3 * v 10, v 7 + 2 * v 10, v 8 + v 10, v 9]

def kPart14 (v : Fin 14 → ℤ) : Fin 4 → ℤ := ![v 10, v 11, v 12, v 13]

def yPart15 (v : Fin 15 → ℤ) : Fin 10 → ℤ :=
  ![v 0 + 2 * v 10, v 1 + 3 * v 10, v 2 + 4 * v 10, v 3 + 6 * v 10, v 4 + 5 * v 10,
    v 5 + 4 * v 10, v 6 + 3 * v 10, v 7 + 2 * v 10, v 8 + v 10, v 9]

def kPart15 (v : Fin 15 → ℤ) : Fin 5 → ℤ := ![v 10, v 11, v 12, v 13, v 14]

/-- Direct verification that `C12` splits orthogonally as `E10 + A_2`. -/
theorem C12_split_eq (v : Fin 12 → ℤ) :
    form12 v v = nrmExt 2 (yPart12 v) (kPart12 v) := by
  unfold form12 nrmExt
  rw [qA_two]
  simp [nrm, form, C12, C10, yPart12, kPart12, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- Direct verification that `C14` splits orthogonally as `E10 + A_4`. -/
theorem C14_split_eq (v : Fin 14 → ℤ) :
    form14 v v = nrmExt 4 (yPart14 v) (kPart14 v) := by
  unfold form14 nrmExt
  rw [qA_four]
  simp [nrm, form, C14, C10, yPart14, kPart14, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- Direct verification that `C15` splits orthogonally as `E10 + A_5`. -/
theorem C15_split_eq (v : Fin 15 → ℤ) :
    form15 v v = nrmExt 5 (yPart15 v) (kPart15 v) := by
  unfold form15 nrmExt
  rw [qA_five]
  simp [nrm, form, C15, C10, yPart15, kPart15, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- Matrix of simple reflection `s_i` for Cartan matrix `C`. -/
def reflMat {N : ℕ} (C : Cm N) (i : Fin N) : Cm N :=
  Matrix.of fun r c => (if r = c then 1 else 0) - (if r = i then C i c else 0)

theorem reflMat_mulVec {N : ℕ} (C : Cm N) (i : Fin N) (v : Fin N → ℤ) :
    reflMat C i *ᵥ v = Physics.E8.Storeys.refl C i v := by
  ext r
  by_cases hr : r = i
  · subst hr
    simp [reflMat, Physics.E8.Storeys.refl, Matrix.mulVec, dotProduct]
    simp_rw [sub_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_sub_distrib]
    simp
  · simp [reflMat, Physics.E8.Storeys.refl, Matrix.mulVec, dotProduct, hr]

/-- Bipartite half-steps for `E12`: `F12 = {2, 3, 5, 7, 9, 11}`, `G12 = {1, 4, 6, 8, 10, 12}`. -/
def M_F12 : Cm 12 :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def M_G12 : Cm 12 :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]

def M_T12 : Cm 12 :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     1, -1, -1, 2, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]

/-- Bipartite half-steps for `E14`: `F14 = {2, 3, 5, 7, 9, 11, 13}`, `G14 = {1, 4, 6, 8, 10, 12, 14}`. -/
def M_F14 : Cm 14 :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def M_G14 : Cm 14 :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]

def M_T14 : Cm 14 :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, -1, -1, 2, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]

/-- Bipartite half-steps for `E15`: `F15 = {2, 3, 5, 7, 9, 11, 13, 15}`, `G15 = {1, 4, 6, 8, 10, 12, 14}`. -/
def M_F15 : Cm 15 :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]

def M_G15 : Cm 15 :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def M_T15 : Cm 15 :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, -1, -1, 2, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]

theorem E12_halfSteps_sq :
    M_F12 * M_F12 = 1 ∧ M_G12 * M_G12 = 1 ∧ M_G12 * M_F12 = M_T12 ∧
      M_T12ᵀ * C12 * M_T12 = C12 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem E14_halfSteps_sq :
    M_F14 * M_F14 = 1 ∧ M_G14 * M_G14 = 1 ∧ M_G14 * M_F14 = M_T14 ∧
      M_T14ᵀ * C14 * M_T14 = C14 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem E15_halfSteps_sq :
    M_F15 * M_F15 = 1 ∧ M_G15 * M_G15 = 1 ∧ M_G15 * M_F15 = M_T15 ∧
      M_T15ᵀ * C15 * M_T15 = C15 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem E12_halfSteps_eq_refl :
    M_F12 = reflMat C12 10 * reflMat C12 8 * reflMat C12 6 *
        reflMat C12 4 * reflMat C12 2 * reflMat C12 1 ∧
      M_G12 = reflMat C12 11 * reflMat C12 9 * reflMat C12 7 *
        reflMat C12 5 * reflMat C12 3 * reflMat C12 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem E13_halfSteps_eq_refl :
    M_F13 = reflMat C13 12 * reflMat C13 10 * reflMat C13 8 * reflMat C13 6 *
        reflMat C13 4 * reflMat C13 2 * reflMat C13 1 ∧
      M_G13 = reflMat C13 11 * reflMat C13 9 * reflMat C13 7 *
        reflMat C13 5 * reflMat C13 3 * reflMat C13 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem E14_halfSteps_eq_refl :
    M_F14 = reflMat C14 12 * reflMat C14 10 * reflMat C14 8 * reflMat C14 6 *
        reflMat C14 4 * reflMat C14 2 * reflMat C14 1 ∧
      M_G14 = reflMat C14 13 * reflMat C14 11 * reflMat C14 9 * reflMat C14 7 *
        reflMat C14 5 * reflMat C14 3 * reflMat C14 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem E15_halfSteps_eq_refl :
    M_F15 = reflMat C15 14 * reflMat C15 12 * reflMat C15 10 * reflMat C15 8 *
        reflMat C15 6 * reflMat C15 4 * reflMat C15 2 * reflMat C15 1 ∧
      M_G15 = reflMat C15 13 * reflMat C15 11 * reflMat C15 9 * reflMat C15 7 *
        reflMat C15 5 * reflMat C15 3 * reflMat C15 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Cast an integer vector `Fin N → ℤ` to `Fin N → ℚ`. -/
def castQVec {N : ℕ} (v : Fin N → ℤ) : Fin N → ℚ := fun i => (v i : ℚ)

/-- Web level `L` on `E_N` (`N ≥ 11`), agreeing with `Ten.level (yPartN v) = v 9`. -/
def levelNQ {N : ℕ} (hN : 11 ≤ N) (v : Fin N → ℚ) : ℚ :=
  v ⟨9, by omega⟩

/-- Web frame `f` on `E_N` (`N ≥ 11`), agreeing with `Ten.frame (yPartN v) = v 8 + v 10 - v 9`. -/
def frameNQ {N : ℕ} (hN : 11 ≤ N) (v : Fin N → ℚ) : ℚ :=
  v ⟨8, by omega⟩ + v ⟨10, by omega⟩ - v ⟨9, by omega⟩

theorem levelNQ_castQVec_12 (v : Fin 12 → ℤ) :
    levelNQ (by omega) (castQVec v) = (Physics.Billiard.Ten.level (yPart12 v) : ℚ) := rfl

theorem frameNQ_castQVec_12 (v : Fin 12 → ℤ) :
    frameNQ (by omega) (castQVec v) = (Physics.Billiard.Ten.frame (yPart12 v) : ℚ) := by
  simp [frameNQ, castQVec, Physics.Billiard.Ten.frame, yPart12]

theorem levelNQ_castQVec_13 (v : Fin 13 → ℤ) :
    levelNQ (by omega) (castQVec v) = (Physics.Billiard.Ten.level (yPart13 v) : ℚ) := rfl

theorem frameNQ_castQVec_13 (v : Fin 13 → ℤ) :
    frameNQ (by omega) (castQVec v) = (Physics.Billiard.Ten.frame (yPart13 v) : ℚ) := by
  simp [frameNQ, castQVec, Physics.Billiard.Ten.frame, yPart13]

theorem levelNQ_castQVec_14 (v : Fin 14 → ℤ) :
    levelNQ (by omega) (castQVec v) = (Physics.Billiard.Ten.level (yPart14 v) : ℚ) := rfl

theorem frameNQ_castQVec_14 (v : Fin 14 → ℤ) :
    frameNQ (by omega) (castQVec v) = (Physics.Billiard.Ten.frame (yPart14 v) : ℚ) := by
  simp [frameNQ, castQVec, Physics.Billiard.Ten.frame, yPart14]

theorem levelNQ_castQVec_15 (v : Fin 15 → ℤ) :
    levelNQ (by omega) (castQVec v) = (Physics.Billiard.Ten.level (yPart15 v) : ℚ) := rfl

theorem frameNQ_castQVec_15 (v : Fin 15 → ℤ) :
    frameNQ (by omega) (castQVec v) = (Physics.Billiard.Ten.frame (yPart15 v) : ℚ) := by
  simp [frameNQ, castQVec, Physics.Billiard.Ten.frame, yPart15]

/-! ## §2 Exact characteristic polynomials via cyclic companion conjugation -/

/-- Companion matrix of `X^n + ∑ i, c i * X^i`. -/
def compMat {n : ℕ} (c : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i.val = j.val + 1 then 1
    else if j.val + 1 = n then -c i
    else 0

/-- Monic integer polynomial `X^n + ∑ i, c i * X^i`. -/
noncomputable def compPoly {n : ℕ} (c : Fin n → ℤ) : Polynomial ℤ :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ i.val

private lemma sum_C_mul_X_pow_degree_lt {R : Type*} [Semiring R] {n : ℕ} (u : Fin n → R) :
    (∑ j : Fin n, C (u j) * X ^ j.val).degree < ((n : ℕ) : WithBot ℕ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Finset.univ_eq_empty]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hle : (∑ j : Fin n, C (u j) * X ^ j.val).degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
      refine le_trans (Polynomial.degree_sum_le Finset.univ _) (Finset.sup_le fun j _ => ?_)
      exact le_trans (Polynomial.degree_C_mul_X_pow_le j.val (u j))
        (WithBot.coe_le_coe.mpr (Nat.le_sub_one_of_lt j.isLt))
    exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (Nat.sub_lt hn Nat.one_pos))

private lemma compPoly_monic_natDegree {n : ℕ} (c : Fin n → ℤ) :
    (compPoly c).Monic ∧ (compPoly c).natDegree = n := by
  have hq_deg := sum_C_mul_X_pow_degree_lt c
  have hq_lt : (∑ i : Fin n, C (c i) * X ^ i.val).degree < (X ^ n : Polynomial ℤ).degree := by
    simpa [Polynomial.degree_X_pow] using hq_deg
  refine ⟨Polynomial.monic_X_pow_add hq_deg, ?_⟩
  simpa [compPoly, Polynomial.natDegree_X_pow] using
    Polynomial.natDegree_add_eq_left_of_degree_lt hq_lt

/-- Core cyclic-companion certification: given `P * Q = 1`, `Q * P = 1`, and `A * P = P * compMat c`,
proves `A.charpoly = compPoly c`, `minpoly ℚ (A.map f) = (compPoly c).map f`, and the cyclic
column representation of `AQ^j *ᵥ v0`. -/
private lemma charpoly_of_companion_conj {n : ℕ} (hn : 0 < n)
    (A P Q : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hAP : A * P = P * compMat c) :
    let f : ℤ →+* ℚ := Int.castRingHom ℚ
    let AQ : Matrix (Fin n) (Fin n) ℚ := A.map f
    let pQ : Polynomial ℚ := (compPoly c).map f
    let v0Q : Fin n → ℚ := fun i => f (P i ⟨0, hn⟩)
    A.charpoly = compPoly c ∧
      AQ.charpoly = pQ ∧
      pQ = minpoly ℚ AQ ∧
      (∀ j : Fin n, (AQ ^ j.val) *ᵥ v0Q = fun i => f (P i j)) := by
  intro f AQ pQ v0Q
  have hcol_step : ∀ (j : Fin n) (hj : j.val + 1 < n),
      A *ᵥ (fun i => P i j) = fun i => P i ⟨j.val + 1, hj⟩ := by
    intro j hj
    ext i
    have hmul := congrFun (congrFun hAP i) j
    have hL : (A * P) i j = (A *ᵥ (fun r => P r j)) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hne : j.val + 1 ≠ n := Nat.ne_of_lt hj
    have hR : (P * compMat c) i j = P i ⟨j.val + 1, hj⟩ := by
      simp only [Matrix.mul_apply, compMat, Matrix.of_apply, hne, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
      · simp
      · intro k _ hk
        have hkne : k.val ≠ j.val + 1 := fun h => hk (Fin.ext h)
        simp [hkne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [← hL, hmul, hR]
  have hpow_col : ∀ (k : ℕ) (hk : k < n),
      (A ^ k) *ᵥ (fun i => P i ⟨0, hn⟩) = fun i => P i ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [pow_zero, Matrix.one_mulVec]
    | succ k ih =>
      intro hk
      rw [_root_.pow_succ', ← Matrix.mulVec_mulVec, ih (Nat.lt_of_succ_lt hk)]
      exact hcol_step ⟨k, Nat.lt_of_succ_lt hk⟩ hk
  have hlast_step :
      (A ^ n) *ᵥ (fun i => P i ⟨0, hn⟩) =
        - ∑ k : Fin n, c k • (fun i => P i k) := by
    have hnm1 : n - 1 < n := Nat.sub_lt hn Nat.one_pos
    have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    conv_lhs => arg 1; arg 2; rw [← hn_eq]
    rw [_root_.pow_succ', ← Matrix.mulVec_mulVec, hpow_col (n - 1) hnm1]
    ext i
    have hmul := congrFun (congrFun hAP i) ⟨n - 1, hnm1⟩
    have hL : (A * P) i ⟨n - 1, hnm1⟩ = (A *ᵥ (fun r => P r ⟨n - 1, hnm1⟩)) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hR : (P * compMat c) i ⟨n - 1, hnm1⟩ =
        (- ∑ k : Fin n, c k • (fun r => P r k)) i := by
      simp only [Matrix.mul_apply, compMat, Matrix.of_apply, hn_eq,
        Finset.sum_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk_ne : k.val ≠ n := Nat.ne_of_lt k.isLt
      simp [hk_ne]
      ring
    rw [← hL, hmul, hR]
  have hmap_mul : ∀ X Y : Matrix (Fin n) (Fin n) ℤ, (X * Y).map f = X.map f * Y.map f := by
    intro X Y; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hmap_one : (1 : Matrix (Fin n) (Fin n) ℤ).map f = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hmap_mv : ∀ (X : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ),
      (fun i => f ((X *ᵥ v) i)) = X.map f *ᵥ (fun j => f (v j)) := by
    intro X v; ext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hpow : ∀ k : ℕ, AQ ^ k = (A ^ k).map f := fun k => by
    induction k with
    | zero => simp [AQ, hmap_one]
    | succ k ih => rw [pow_succ, pow_succ, ih, ← hmap_mul]
  have hpowQ_col : ∀ j : Fin n, (AQ ^ j.val) *ᵥ v0Q = fun i => f (P i j) := fun j => by
    rw [hpow j.val]
    change (A ^ j.val).map f *ᵥ (fun i => f (P i ⟨0, hn⟩)) = _
    rw [← hmap_mv, hpow_col j.val j.isLt]
  have hpQ_v0 : (Polynomial.aeval AQ pQ) *ᵥ v0Q = 0 := by
    have hpQ_eq : pQ = X ^ n + ∑ k : Fin n, C (f (c k)) * X ^ k.val := by
      simp [pQ, compPoly, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X]
    rw [hpQ_eq, map_add, map_sum, Matrix.add_mulVec, Matrix.sum_mulVec]
    simp only [Polynomial.aeval_X_pow, map_mul, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec]
    have hAn : (AQ ^ n) *ᵥ v0Q = - ∑ k : Fin n, f (c k) • ((AQ ^ k.val) *ᵥ v0Q) := by
      rw [hpow n]
      change (A ^ n).map f *ᵥ (fun i => f (P i ⟨0, hn⟩)) = _
      rw [← hmap_mv, hlast_step]
      ext i
      simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hpowQ_col,
        map_neg, map_sum, map_mul]
    rw [hAn, neg_add_cancel]
  have hCH : Polynomial.aeval AQ pQ = 0 := by
    have hmulP : Polynomial.aeval AQ pQ * P.map f = 0 := by
      ext i j
      have hcol_j : (Polynomial.aeval AQ pQ * P.map f) i j =
          (Polynomial.aeval AQ pQ *ᵥ (fun r => f (P r j))) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hcol_j, ← hpowQ_col j, Matrix.mulVec_mulVec]
      have hcomm : Polynomial.aeval AQ pQ * AQ ^ j.val = AQ ^ j.val * Polynomial.aeval AQ pQ := by
        have h1 : AQ ^ j.val = Polynomial.aeval AQ (Polynomial.X ^ j.val : Polynomial ℚ) := by simp
        rw [h1, ← map_mul, mul_comm, map_mul]
      rw [hcomm, ← Matrix.mulVec_mulVec, hpQ_v0, Matrix.mulVec_zero]
      rfl
    calc Polynomial.aeval AQ pQ
        = Polynomial.aeval AQ pQ * (1 : Matrix (Fin n) (Fin n) ℚ) := (Matrix.mul_one _).symm
      _ = Polynomial.aeval AQ pQ * (P.map f * Q.map f) := by rw [← hmap_mul, hPQ, hmap_one]
      _ = (Polynomial.aeval AQ pQ * P.map f) * Q.map f := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hmulP, Matrix.zero_mul]
  have ⟨hp_monic, hp_deg⟩ := compPoly_monic_natDegree c
  have hpQ_monic : pQ.Monic := hp_monic.map f
  have hpQ_deg : pQ.degree = (n : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hpQ_monic.ne_zero, hp_monic.natDegree_map f, hp_deg]
  have hmin_gt : ∀ q : Polynomial ℚ, q.degree < pQ.degree → q = 0 ∨ Polynomial.aeval AQ q ≠ 0 := by
    intro q hdeg
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · right
      intro haev
      have hndeg : q.natDegree < n := by
        rw [hpQ_deg] at hdeg
        exact (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hdeg
      have hsum_fin : q = ∑ j : Fin n, C (q.coeff j.val) * X ^ j.val := by
        rw [Fin.sum_univ_eq_sum_range (fun j => C (q.coeff j) * X ^ j) n]
        exact Polynomial.as_sum_range_C_mul_X_pow' q hndeg
      have hmv : (Polynomial.aeval AQ q) *ᵥ v0Q = 0 := by rw [haev, Matrix.zero_mulVec]
      rw [hsum_fin, map_sum] at hmv
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.sum_mulVec, Matrix.smul_mulVec, hpowQ_col] at hmv
      have hP_mv : (P.map f) *ᵥ (fun j : Fin n => q.coeff j.val) = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          using congrFun hmv i
      have hc0 : (fun j : Fin n => q.coeff j.val) = 0 := by
        calc (fun j : Fin n => q.coeff j.val)
            = (1 : Matrix (Fin n) (Fin n) ℚ) *ᵥ (fun j : Fin n => q.coeff j.val) :=
              (Matrix.one_mulVec _).symm
          _ = ((Q.map f) * (P.map f)) *ᵥ (fun j : Fin n => q.coeff j.val) := by
              rw [← hmap_mul, hQP, hmap_one]
          _ = (Q.map f) *ᵥ ((P.map f) *ᵥ (fun j : Fin n => q.coeff j.val)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hP_mv, Matrix.mulVec_zero]
      have hq_zero : q = 0 := by
        rw [hsum_fin]
        exact Finset.sum_eq_zero fun j _ => by simp [congrFun hc0 j]
      exact hq0 hq_zero
  have hpQ_eq_min : pQ = minpoly ℚ AQ := minpoly.unique' ℚ AQ hpQ_monic hCH hmin_gt
  have hchar_eq_min : AQ.charpoly = minpoly ℚ AQ := by
    refine minpoly.unique' ℚ AQ AQ.charpoly_monic (Matrix.aeval_self_charpoly AQ) ?_
    intro q hdeg
    have hcd : AQ.charpoly.degree = (n : ℕ) := by simp [Matrix.charpoly_degree_eq_dim]
    rw [hcd, ← hpQ_deg] at hdeg
    exact hmin_gt q hdeg
  have hcharQ : AQ.charpoly = pQ := hchar_eq_min.trans hpQ_eq_min.symm
  have hcharZ : A.charpoly = compPoly c := by
    rw [show AQ = A.map f from rfl, Matrix.charpoly_map] at hcharQ
    exact Polynomial.map_injective f Int.cast_injective hcharQ
  exact ⟨hcharZ, hcharQ, hpQ_eq_min, hpowQ_col⟩

/-- Every vector in `ℚ^n` is `aeval AQ g *ᵥ v0Q` for a polynomial `g` of degree `< n`, and
`aeval AQ h *ᵥ v0Q = 0 ↔ AQ.charpoly ∣ h`. -/
private lemma cyclic_charpoly_factor_le {n : ℕ} (hn : 0 < n)
    (A P Q : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hAP : A * P = P * compMat c) :
    let f : ℤ →+* ℚ := Int.castRingHom ℚ
    let AQ : Matrix (Fin n) (Fin n) ℚ := A.map f
    let pQ : Polynomial ℚ := (compPoly c).map f
    (∀ q : Polynomial ℚ, IsCoprime pQ q →
      LinearMap.ker (Polynomial.aeval AQ q).mulVecLin = ⊥) ∧
    (∀ q r : Polynomial ℚ, pQ = q * r → q ≠ 0 → r.Monic → q.natDegree ≤ n →
      Module.finrank ℚ (LinearMap.ker (Polynomial.aeval AQ q).mulVecLin) ≤ q.natDegree) := by
  intro f AQ pQ
  obtain ⟨_, hcharQ, hpQ_min, hpow_col⟩ := charpoly_of_companion_conj hn A P Q c hPQ hQP hAP
  let v0Q : Fin n → ℚ := fun i => f (P i ⟨0, hn⟩)
  have hmap_mul : ∀ X Y : Matrix (Fin n) (Fin n) ℤ, (X * Y).map f = X.map f * Y.map f := by
    intro X Y; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hmap_one : (1 : Matrix (Fin n) (Fin n) ℤ).map f = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hrepr : ∀ x : Fin n → ℚ, ∃ g : Polynomial ℚ, g.degree < n ∧
      x = (Polynomial.aeval AQ g) *ᵥ v0Q := by
    intro x
    let u : Fin n → ℚ := (Q.map f) *ᵥ x
    let g : Polynomial ℚ := ∑ j : Fin n, C (u j) * X ^ j.val
    refine ⟨g, ?_, ?_⟩
    · exact sum_C_mul_X_pow_degree_lt u
    · have hxu : x = (P.map f) *ᵥ u := by
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, ← hmap_mul, hPQ, hmap_one, Matrix.one_mulVec]
      have hpowQ : ∀ j : Fin n, (AQ ^ j.val) *ᵥ v0Q = fun i => f (P i j) := hpow_col
      dsimp only [g]
      rw [map_sum, Matrix.sum_mulVec]
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpowQ]
      ext i
      rw [hxu]
      simp [Matrix.mulVec, dotProduct, mul_comm]
  have hker_v0 : ∀ h : Polynomial ℚ, (Polynomial.aeval AQ h) *ᵥ v0Q = 0 → pQ ∣ h := by
    intro h hh
    have hmulP : Polynomial.aeval AQ h * P.map f = 0 := by
      ext i j
      have hcol_j : (Polynomial.aeval AQ h * P.map f) i j =
          (Polynomial.aeval AQ h *ᵥ (fun r => f (P r j))) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hcol_j, ← hpow_col j, Matrix.mulVec_mulVec]
      have hcomm : Polynomial.aeval AQ h * AQ ^ j.val = AQ ^ j.val * Polynomial.aeval AQ h := by
        have h1 : AQ ^ j.val = Polynomial.aeval AQ (Polynomial.X ^ j.val : Polynomial ℚ) := by simp
        rw [h1, ← map_mul, mul_comm, map_mul]
      rw [hcomm, ← Matrix.mulVec_mulVec, hh, Matrix.mulVec_zero]
      rfl
    have haev0 : Polynomial.aeval AQ h = 0 := by
      calc Polynomial.aeval AQ h
          = Polynomial.aeval AQ h * (1 : Matrix (Fin n) (Fin n) ℚ) := (Matrix.mul_one _).symm
        _ = Polynomial.aeval AQ h * (P.map f * Q.map f) := by rw [← hmap_mul, hPQ, hmap_one]
        _ = (Polynomial.aeval AQ h * P.map f) * Q.map f := (Matrix.mul_assoc _ _ _).symm
        _ = 0 := by rw [hmulP, Matrix.zero_mul]
    change pQ = minpoly ℚ AQ at hpQ_min
    rw [hpQ_min]
    exact minpoly.dvd ℚ AQ haev0
  have ⟨hp_monic, hp_deg⟩ := compPoly_monic_natDegree c
  have hpQ_natDeg : pQ.natDegree = n := by
    rw [hp_monic.natDegree_map f, hp_deg]
  refine ⟨?_, ?_⟩
  · intro q hcop
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    obtain ⟨g, hg_deg, rfl⟩ := hrepr x
    have hqg : (Polynomial.aeval AQ (q * g)) *ᵥ v0Q = 0 := by
      rw [map_mul, ← Matrix.mulVec_mulVec, hx]
    have hdvd : pQ ∣ g := hcop.dvd_of_dvd_mul_left (hker_v0 (q * g) hqg)
    by_cases hg0 : g = 0
    · simp [hg0]
    · have hle : n ≤ g.natDegree := by
        rw [← hpQ_natDeg]
        exact Polynomial.natDegree_le_of_dvd hdvd hg0
      have hlt : g.natDegree < n := (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr hg_deg
      omega
  · intro q r hfac hq0 hr_monic hqd_le
    let w : Fin q.natDegree → (Fin n → ℚ) :=
      fun k => (AQ ^ k.val) *ᵥ (Polynomial.aeval AQ r *ᵥ v0Q)
    have hle_span : LinearMap.ker (Polynomial.aeval AQ q).mulVecLin ≤
        Submodule.span ℚ (Set.range w) := by
      intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      obtain ⟨g, hg_deg, rfl⟩ := hrepr x
      have hqg : (Polynomial.aeval AQ (q * g)) *ᵥ v0Q = 0 := by
        rw [map_mul, ← Matrix.mulVec_mulVec, hx]
      have hdvd : q * r ∣ q * g := by
        rw [← hfac]
        exact hker_v0 (q * g) hqg
      obtain ⟨h, hh⟩ := (mul_dvd_mul_iff_left hq0).1 hdvd
      by_cases hh0 : h = 0
      · simp [hh, hh0]
      · have hg0 : g ≠ 0 := by
          rw [hh]
          exact mul_ne_zero hr_monic.ne_zero hh0
        have hr_deg : q.natDegree + r.natDegree = n := by
          rw [← hpQ_natDeg, hfac, Polynomial.natDegree_mul hq0 hr_monic.ne_zero]
        have hg_ndeg : g.natDegree < n := (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr hg_deg
        have hh_ndeg : h.natDegree < q.natDegree := by
          have := Polynomial.natDegree_mul hr_monic.ne_zero hh0
          rw [← hh] at this
          omega
        have hsum : h = ∑ k : Fin q.natDegree, C (h.coeff k.val) * X ^ k.val := by
          rw [Fin.sum_univ_eq_sum_range (fun k => C (h.coeff k) * X ^ k) q.natDegree]
          exact Polynomial.as_sum_range_C_mul_X_pow' h hh_ndeg
        rw [hh, mul_comm r h, map_mul, ← Matrix.mulVec_mulVec, hsum, map_sum, Matrix.sum_mulVec]
        refine Submodule.sum_mem _ fun k _ => ?_
        simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    calc Module.finrank ℚ (LinearMap.ker (Polynomial.aeval AQ q).mulVecLin)
        ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range w)) := Submodule.finrank_mono hle_span
      _ ≤ Fintype.card (Fin q.natDegree) := by
          refine (finrank_span_le_card _).trans ?_
          rw [Set.toFinset_range]
          exact Finset.card_image_le
      _ = q.natDegree := Fintype.card_fin _

private def P12_cyc : Cm 12 :=
  !![1, 0, 0, 1, 0, 1, 1, 1, 2, 2, 3, 3;
     0, 0, 1, 0, 1, 1, 1, 2, 2, 3, 4, 4;
     0, 1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 6;
     0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 8, 10;
     0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 6, 8;
     0, 0, 1, 1, 1, 2, 2, 3, 4, 4, 6, 8;
     0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 4, 6;
     0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5;
     0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 3, 3;
     0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 3;
     0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 2;
     0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1]

private def Q12_cyc : Cm 12 :=
  !![1, 0, 0, 0, -1, 1, 0, -1, 0, 1, 0, -1;
     0, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0;
     0, 0, -1, 1, -1, 1, -1, 1, -1, 0, 0, 0;
     0, -1, -1, 1, 0, 0, -1, 2, -1, 0, -1, 1;
     0, 0, -1, 1, -1, 0, 0, 1, -1, 1, -1, 1;
     0, -1, -1, 1, 0, 0, -1, 1, 0, 0, 0, 1;
     0, 0, -1, 1, -1, 0, 0, 1, 0, -1, 1, 0;
     0, -1, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0;
     0, 0, -1, 1, 0, -1, 1, 0, 0, -1, 0, 1;
     0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0;
     0, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, -1]

private def P13_cyc : Cm 13 :=
  !![0, 0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -8, -11;
     0, 0, -1, -1, -2, -2, -3, -4, -5, -7, -9, -11, -15;
     0, 0, -1, -2, -2, -3, -4, -5, -7, -9, -12, -15, -19;
     0, -1, -2, -3, -4, -5, -7, -9, -12, -16, -20, -26, -33;
     1, -1, -1, -2, -3, -4, -5, -7, -9, -12, -15, -20, -25;
     0, -1, -1, -2, -3, -4, -5, -7, -9, -11, -15, -19, -24;
     0, 0, -1, -1, -2, -3, -4, -5, -7, -8, -11, -14, -18;
     0, 0, -1, -1, -2, -3, -4, -5, -6, -8, -10, -13, -17;
     0, 0, 0, -1, -1, -2, -3, -4, -4, -6, -7, -9, -12;
     0, 0, 0, -1, -1, -2, -3, -3, -4, -5, -6, -8, -11;
     0, 0, 0, 0, -1, -1, -2, -2, -3, -3, -4, -5, -7;
     0, 0, 0, 0, -1, -1, -1, -2, -2, -2, -3, -4, -5;
     0, 0, 0, 0, 0, -1, 0, -1, -1, -1, -1, -2, -2]

private def Q13_cyc : Cm 13 :=
  !![1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, -1;
     0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0;
     -1, 1, 1, -1, 0, 1, -1, 0, 0, 0, 1, -1, 1;
     -1, 1, 0, -1, 0, 1, 0, 1, 0, -1, 1, -2, 1;
     0, 0, -1, 0, 0, 0, 2, -1, 1, 0, -1, -1, 0;
     0, 0, -1, 1, 0, -1, 2, -2, 1, 0, -1, 1, -1;
     0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1;
     -1, 1, 1, -1, 0, 1, -1, 1, -1, 0, 1, -2, 1;
     -1, 1, 0, -1, 0, 1, 0, 1, 0, 0, -1, -1, 0;
     0, 0, -1, 0, 0, 0, 2, -1, 0, 1, -2, 1, -1;
     0, 0, -1, 1, 0, -1, 1, -1, 0, 1, -1, 1, 0;
     1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0;
     0, -1, 1, 0, 0, 0, -1, 1, 0, -1, 1, 0, 0]

private def P14_cyc : Cm 14 :=
  !![1, 0, 0, 1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 6;
     0, 0, 1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 8;
     0, 1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 11;
     0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, 15, 19;
     0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 11, 15;
     0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 8, 11, 15;
     0, 0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 11;
     0, 0, 0, 1, 1, 1, 2, 2, 3, 4, 4, 6, 8, 10;
     0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 4, 6, 7;
     0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 7;
     0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 3, 3, 5;
     0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 3, 4;
     0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 2, 2;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1]

private def Q14_cyc : Cm 14 :=
  !![1, 0, 0, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 1;
     0, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 1, -1, 1, -1, 1, -1, 0, 0, 0, 0, 0;
     0, -1, -1, 1, 0, 0, -1, 2, -1, 0, -1, 1, 0, -1;
     0, 0, -1, 1, -1, 0, 0, 1, -1, 1, -1, 1, -1, 0;
     0, -1, -1, 1, 0, 0, -1, 1, 0, 0, -1, 2, -1, 0;
     0, 0, -1, 1, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0;
     0, -1, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1;
     0, 0, -1, 1, -1, 0, 0, 1, 0, -1, 1, 0, 0, -1;
     0, -1, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0;
     0, 0, -1, 1, 0, -1, 1, 0, 0, -1, 0, 1, 0, -1;
     0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1]

private def P15_cyc : Cm 15 :=
  !![0, 0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9, -12, -15, -20;
     0, 0, -1, -1, -2, -2, -3, -4, -5, -7, -9, -12, -16, -20, -27;
     0, 0, -1, -2, -2, -3, -4, -5, -7, -9, -12, -16, -21, -27, -35;
     0, -1, -2, -3, -4, -5, -7, -9, -12, -16, -21, -28, -36, -47, -61;
     1, -1, -1, -2, -3, -4, -5, -7, -9, -12, -16, -21, -27, -36, -46;
     0, -1, -1, -2, -3, -4, -5, -7, -9, -12, -16, -20, -27, -35, -45;
     0, 0, -1, -1, -2, -3, -4, -5, -7, -9, -12, -15, -20, -26, -34;
     0, 0, -1, -1, -2, -3, -4, -5, -7, -9, -11, -15, -19, -25, -33;
     0, 0, 0, -1, -1, -2, -3, -4, -5, -7, -8, -11, -14, -18, -24;
     0, 0, 0, -1, -1, -2, -3, -4, -5, -6, -8, -10, -13, -17, -23;
     0, 0, 0, 0, -1, -1, -2, -3, -4, -4, -6, -7, -9, -12, -16;
     0, 0, 0, 0, -1, -1, -2, -3, -3, -4, -5, -6, -8, -11, -14;
     0, 0, 0, 0, 0, -1, -1, -2, -2, -3, -3, -4, -5, -7, -9;
     0, 0, 0, 0, 0, -1, -1, -1, -2, -2, -2, -3, -4, -5, -7;
     0, 0, 0, 0, 0, 0, -1, 0, -1, -1, -1, -1, -2, -2, -3]

private def Q15_cyc : Cm 15 :=
  !![1, 0, 0, -1, 1, 0, -1, 1, 0, 0, 0, 0, 0, -1, 1;
     0, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0;
     -1, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, -1, 1, -1;
     0, 0, -1, 1, 0, -1, 2, -2, 1, -1, 0, 1, -1, 2, -1;
     0, 0, 0, 1, 0, -1, 1, -2, 0, 0, 0, 0, 1, 1, 0;
     -1, 1, 1, 0, 0, 0, -1, 0, -1, 0, 1, -1, 2, -1, 1;
     -1, 1, 1, -1, 0, 1, -1, 1, -1, 0, 1, -2, 2, -1, 0;
     -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0;
     0, 0, -1, 1, 0, -1, 2, -2, 1, 0, -1, 1, -1, 1, -1;
     0, 0, 0, 1, 0, -1, 1, -2, 0, 0, 0, 1, -1, 2, -1;
     -1, 1, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 1, 0;
     -1, 1, 1, -1, 0, 1, -1, 1, -2, 1, 0, -1, 2, -1, 1;
     -1, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, -1, 1, -1, 0;
     1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0;
     1, -1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, -1, 0, 0]

private def c12 : Fin 12 → ℤ := ![1, 1, 0, -1, -1, -1, -1, -1, -1, -1, 0, 1]
private def c13 : Fin 13 → ℤ := ![1, 1, 0, -1, -1, -1, -1, -1, -1, -1, -1, 0, 1]
private def c14 : Fin 14 → ℤ := ![1, 1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 1]
private def c15 : Fin 15 → ℤ := ![1, 1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 1]

private lemma cyc12_checks :
    P12_cyc * Q12_cyc = 1 ∧ Q12_cyc * P12_cyc = 1 ∧ M_T12 * P12_cyc = P12_cyc * compMat c12 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma cyc13_checks :
    P13_cyc * Q13_cyc = 1 ∧ Q13_cyc * P13_cyc = 1 ∧ M_T13 * P13_cyc = P13_cyc * compMat c13 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma cyc14_checks :
    P14_cyc * Q14_cyc = 1 ∧ Q14_cyc * P14_cyc = 1 ∧ M_T14 * P14_cyc = P14_cyc * compMat c14 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma cyc15_checks :
    P15_cyc * Q15_cyc = 1 ∧ Q15_cyc * P15_cyc = 1 ∧ M_T15 * P15_cyc = P15_cyc * compMat c15 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The reduced Salem polynomials for `E12..E15` over `ℤ` and `ℚ`. -/
noncomputable def S12Z : Polynomial ℤ := X ^ 10 - X ^ 8 - X ^ 5 - X ^ 2 + 1
noncomputable def S13Z : Polynomial ℤ := X ^ 8 - X ^ 5 - X ^ 4 - X ^ 3 + 1
noncomputable def S14Z : Polynomial ℤ := X ^ 10 - X ^ 8 - X ^ 7 + X ^ 5 - X ^ 3 - X ^ 2 + 1
noncomputable def S15Z : Polynomial ℤ := X ^ 12 - X ^ 11 - X ^ 7 + X ^ 6 - X ^ 5 - X + 1

noncomputable def S12Q : Polynomial ℚ := S12Z.map (Int.castRingHom ℚ)
noncomputable def S13Q : Polynomial ℚ := S13Z.map (Int.castRingHom ℚ)
noncomputable def S14Q : Polynomial ℚ := S14Z.map (Int.castRingHom ℚ)
noncomputable def S15Q : Polynomial ℚ := S15Z.map (Int.castRingHom ℚ)

lemma S12Q_eq : S12Q = X ^ 10 - X ^ 8 - X ^ 5 - X ^ 2 + 1 := by
  simp [S12Q, S12Z]

lemma S13Q_eq : S13Q = X ^ 8 - X ^ 5 - X ^ 4 - X ^ 3 + 1 := by
  simp [S13Q, S13Z]

lemma S14Q_eq : S14Q = X ^ 10 - X ^ 8 - X ^ 7 + X ^ 5 - X ^ 3 - X ^ 2 + 1 := by
  simp [S14Q, S14Z]

lemma S15Q_eq : S15Q = X ^ 12 - X ^ 11 - X ^ 7 + X ^ 6 - X ^ 5 - X + 1 := by
  simp [S15Q, S15Z]

private lemma compPoly_c12 : compPoly c12 = (X ^ 2 + X + 1) * S12Z := by
  simp [compPoly, c12, S12Z, Fin.sum_univ_succ]; ring

private lemma compPoly_c13 : compPoly c13 = (X + 1) * (X ^ 4 + 1) * S13Z := by
  simp [compPoly, c13, S13Z, Fin.sum_univ_succ]; ring

private lemma compPoly_c14 : compPoly c14 = (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * S14Z := by
  simp [compPoly, c14, S14Z, Fin.sum_univ_succ]; ring

private lemma compPoly_c15 : compPoly c15 = (X + 1) * (X ^ 2 + X + 1) * S15Z := by
  simp [compPoly, c15, S15Z, Fin.sum_univ_succ]; ring

lemma cyclotomic_5_rat : Polynomial.cyclotomic 5 ℚ = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Polynomial.cyclotomic_prime ℚ 5, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

lemma cyclotomic_8_rat : Polynomial.cyclotomic 8 ℚ = X ^ 4 + 1 := by
  have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (p := 2) (n := 2) Nat.prime_two
  norm_num at h
  exact h

/-- Exact characteristic polynomial of `M_T12` over `ℤ` and `ℚ`: `Φ_3 * S12`. -/
theorem T12_charpoly_eq :
    M_T12.charpoly = (X ^ 2 + X + 1) * S12Z ∧
      (M_T12.map (Int.castRingHom ℚ)).charpoly = Polynomial.cyclotomic 3 ℚ * S12Q := by
  have h := (charpoly_of_companion_conj (by omega) M_T12 P12_cyc Q12_cyc c12
    cyc12_checks.1 cyc12_checks.2.1 cyc12_checks.2.2).1
  rw [compPoly_c12] at h
  refine ⟨h, ?_⟩
  rw [Matrix.charpoly_map, h, Polynomial.map_mul, Polynomial.cyclotomic_three]
  simp [S12Q]

/-- Exact characteristic polynomial of `M_T13` over `ℤ` and `ℚ`: `Φ_2 * Φ_8 * S13`. -/
theorem T13_charpoly_eq :
    M_T13.charpoly = (X + 1) * (X ^ 4 + 1) * S13Z ∧
      (M_T13.map (Int.castRingHom ℚ)).charpoly =
        Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 8 ℚ * S13Q := by
  have h := (charpoly_of_companion_conj (by omega) M_T13 P13_cyc Q13_cyc c13
    cyc13_checks.1 cyc13_checks.2.1 cyc13_checks.2.2).1
  rw [compPoly_c13] at h
  refine ⟨h, ?_⟩
  rw [Matrix.charpoly_map, h, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.cyclotomic_two, cyclotomic_8_rat]
  simp [S13Q]

/-- Exact characteristic polynomial of `M_T14` over `ℤ` and `ℚ`: `Φ_5 * S14`. -/
theorem T14_charpoly_eq :
    M_T14.charpoly = (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * S14Z ∧
      (M_T14.map (Int.castRingHom ℚ)).charpoly = Polynomial.cyclotomic 5 ℚ * S14Q := by
  have h := (charpoly_of_companion_conj (by omega) M_T14 P14_cyc Q14_cyc c14
    cyc14_checks.1 cyc14_checks.2.1 cyc14_checks.2.2).1
  rw [compPoly_c14] at h
  refine ⟨h, ?_⟩
  rw [Matrix.charpoly_map, h, Polynomial.map_mul, cyclotomic_5_rat]
  simp [S14Q]

/-- Exact characteristic polynomial of `M_T15` over `ℤ` and `ℚ`: `Φ_2 * Φ_3 * S15`. -/
theorem T15_charpoly_eq :
    M_T15.charpoly = (X + 1) * (X ^ 2 + X + 1) * S15Z ∧
      (M_T15.map (Int.castRingHom ℚ)).charpoly =
        Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 3 ℚ * S15Q := by
  have h := (charpoly_of_companion_conj (by omega) M_T15 P15_cyc Q15_cyc c15
    cyc15_checks.1 cyc15_checks.2.1 cyc15_checks.2.2).1
  rw [compPoly_c15] at h
  refine ⟨h, ?_⟩
  rw [Matrix.charpoly_map, h, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.cyclotomic_two, Polynomial.cyclotomic_three]
  simp [S15Q]

/-! ## §3 Irreducibility of `S12..S15` over `ℚ` and complete cyclotomic classification -/

section RabinPoly

private noncomputable def toPoly {R : Type*} [CommRing R] (l : List R) : Polynomial R :=
  l.foldr (fun a acc => C a + X * acc) 0

private def addL {R : Type*} [Add R] : List R → List R → List R
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: addL xs ys

private def scaleL {R : Type*} [Mul R] (c : R) (l : List R) : List R :=
  l.map (c * ·)

private def mulL {R : Type*} [CommRing R] : List R → List R → List R
  | [], _ => []
  | x :: xs, ys => addL (scaleL x ys) (0 :: mulL xs ys)

private def negL {R : Type*} [Neg R] (l : List R) : List R :=
  l.map (- ·)

private def subL {R : Type*} [CommRing R] (a b : List R) : List R :=
  addL a (negL b)

private def powL {R : Type*} [CommRing R] (a : List R) : ℕ → List R
  | 0 => [1]
  | k + 1 => mulL a (powL a k)

private def isZeroL {R : Type*} [Zero R] [DecidableEq R] : List R → Bool
  | [] => true
  | x :: xs => decide (x = 0) && isZeroL xs

private def lastIsOneL {R : Type*} [One R] [DecidableEq R] : List R → Bool
  | [] => false
  | [x] => decide (x = 1)
  | _ :: b :: t => lastIsOneL (b :: t)

private lemma toPoly_nil {R : Type*} [CommRing R] : toPoly ([] : List R) = 0 := rfl

private lemma toPoly_cons {R : Type*} [CommRing R] (a : R) (l : List R) :
    toPoly (a :: l) = C a + X * toPoly l := rfl

private lemma toPoly_addL {R : Type*} [CommRing R] :
    ∀ l1 l2 : List R, toPoly (addL l1 l2) = toPoly l1 + toPoly l2
  | [], l2 => by simp [addL, toPoly_nil]
  | a :: xs, [] => by simp [addL, toPoly_nil]
  | x :: xs, y :: ys => by
    simp only [addL, toPoly_cons, toPoly_addL xs ys, map_add]
    ring

private lemma toPoly_scaleL {R : Type*} [CommRing R] (c : R) :
    ∀ l : List R, toPoly (scaleL c l) = C c * toPoly l
  | [] => by simp [scaleL, toPoly_nil]
  | a :: xs => by
    rw [scaleL, List.map_cons, toPoly_cons]
    change C (c * a) + X * toPoly (scaleL c xs) = C c * toPoly (a :: xs)
    rw [toPoly_scaleL c xs, toPoly_cons, map_mul]
    ring

private lemma toPoly_mulL {R : Type*} [CommRing R] :
    ∀ l1 l2 : List R, toPoly (mulL l1 l2) = toPoly l1 * toPoly l2
  | [], _ => by simp [mulL, toPoly_nil]
  | x :: xs, ys => by
    simp only [mulL, toPoly_cons, toPoly_addL, toPoly_scaleL, toPoly_mulL xs ys, map_zero, zero_add]
    ring

private lemma toPoly_negL {R : Type*} [CommRing R] :
    ∀ l : List R, toPoly (negL l) = -toPoly l
  | [] => by simp [negL, toPoly_nil]
  | a :: xs => by
    rw [negL, List.map_cons, toPoly_cons]
    change C (-a) + X * toPoly (negL xs) = -toPoly (a :: xs)
    rw [toPoly_negL xs, toPoly_cons, map_neg]
    ring

private lemma toPoly_subL {R : Type*} [CommRing R] (a b : List R) :
    toPoly (subL a b) = toPoly a - toPoly b := by
  simp only [subL, toPoly_addL, toPoly_negL, sub_eq_add_neg]

private lemma toPoly_powL {R : Type*} [CommRing R] (a : List R) :
    ∀ k : ℕ, toPoly (powL a k) = (toPoly a) ^ k
  | 0 => by simp [powL, toPoly]
  | k + 1 => by simp [powL, toPoly_mulL, toPoly_powL a k, pow_succ']

private lemma toPoly_eq_zero_of_isZeroL {R : Type*} [CommRing R] [DecidableEq R] :
    ∀ l : List R, isZeroL l = true → toPoly l = 0
  | [], _ => rfl
  | a :: xs, h => by
    simp only [isZeroL, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toPoly_cons, h.1, map_zero, zero_add, toPoly_eq_zero_of_isZeroL xs h.2, mul_zero]

private lemma toPoly_eq_of_sub_zero {R : Type*} [CommRing R] [DecidableEq R]
    {a b : List R} (h : isZeroL (subL a b) = true) : toPoly a = toPoly b :=
  sub_eq_zero.1 (by rw [← toPoly_subL]; exact toPoly_eq_zero_of_isZeroL _ h)

private lemma toPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    ∀ l : List R, toPoly (l.map φ) = (toPoly l).map φ
  | [] => by simp [toPoly_nil]
  | a :: xs => by
    simp only [List.map_cons, toPoly_cons, toPoly_map φ xs, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]

private lemma toPoly_monic_natDegree {R : Type*} [CommRing R] [Nontrivial R] [DecidableEq R]
    [NoZeroDivisors R] :
    ∀ l : List R, lastIsOneL l = true →
      (toPoly l).Monic ∧ (toPoly l).natDegree = l.length - 1
  | [], h => by simp [lastIsOneL] at h
  | [a], h => by
    simp only [lastIsOneL, decide_eq_true_eq] at h
    subst h
    simp [toPoly]
  | a :: b :: t, h => by
    have hlast : lastIsOneL (b :: t) = true := h
    have ⟨hm, hd⟩ := toPoly_monic_natDegree (b :: t) hlast
    have hXp_monic : (X * toPoly (b :: t)).Monic := Polynomial.monic_X.mul hm
    have hXp_ndeg : (X * toPoly (b :: t)).natDegree = (b :: t).length := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hm.ne_zero, Polynomial.natDegree_X, hd,
        List.length_cons]
      omega
    have hXp_deg : (X * toPoly (b :: t)).degree = ((b :: t).length : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hXp_monic.ne_zero, hXp_ndeg]
    have hCa_deg : (C a : Polynomial R).degree < (X * toPoly (b :: t)).degree := by
      rw [hXp_deg]
      refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      exact WithBot.coe_lt_coe.mpr (by simp [List.length_cons])
    rw [toPoly_cons]
    refine ⟨hXp_monic.add_of_right hCa_deg, ?_⟩
    rw [Polynomial.natDegree_add_eq_right_of_degree_lt hCa_deg, hXp_ndeg]
    simp

private def rabinCheck (p : ℕ) (f : List (ZMod p)) :
    List (ZMod p) → List (List (ZMod p) × List (ZMod p) × List (ZMod p) × List (ZMod p)) → Bool
  | _, [] => true
  | curP, (Q, Pnext, u, v) :: rest =>
    isZeroL (subL (powL curP p) (addL (mulL Q f) Pnext)) &&
      isZeroL (subL (addL (mulL u f) (mulL v (subL Pnext [0, 1]))) [1]) &&
      rabinCheck p f Pnext rest

private lemma dvd_X_pow_sub_X_of_irreducible {p : ℕ} [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hg : Irreducible g) :
    g ∣ Polynomial.X ^ (p ^ g.natDegree) - Polynomial.X := by
  have : Fact (Irreducible g) := ⟨hg⟩
  let L := AdjoinRoot g
  have : Module.Finite (ZMod p) L :=
    .of_basis (AdjoinRoot.powerBasis hg.ne_zero).basis
  have : Finite L := Module.finite_of_finite (ZMod p)
  have : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card L = p ^ g.natDegree := by
    rw [@Module.card_eq_pow_finrank (K := ZMod p) (V := L), ZMod.card,
      PowerBasis.finrank (AdjoinRoot.powerBasis hg.ne_zero), AdjoinRoot.powerBasis_dim]
  have hpow : (AdjoinRoot.root g) ^ (p ^ g.natDegree) = AdjoinRoot.root g := by
    rw [← hcard]
    exact FiniteField.pow_card (AdjoinRoot.root g)
  have hmk : AdjoinRoot.mk g (Polynomial.X ^ (p ^ g.natDegree) - Polynomial.X) = 0 := by
    simp only [map_sub, map_pow, AdjoinRoot.mk_X, hpow, sub_self]
  exact AdjoinRoot.mk_eq_zero.1 hmk

private lemma rabinCheck_sound {p : ℕ} [Fact p.Prime] (f : List (ZMod p)) :
    ∀ (steps : List (List (ZMod p) × List (ZMod p) × List (ZMod p) × List (ZMod p)))
      (k : ℕ) (curP : List (ZMod p)),
      rabinCheck p f curP steps = true →
      toPoly f ∣ toPoly curP - Polynomial.X ^ (p ^ k) →
      ∀ g : Polynomial (ZMod p), Irreducible g → g ∣ toPoly f →
        k < g.natDegree → g.natDegree ≤ k + steps.length → False
  | [], k, _, _, _, g, _, _, hgt, hle => by simp at hle; omega
  | (Q, Pnext, u, v) :: rest, k, curP, hchk, hinv, g, hg_irr, hg_dvd, hgt, hle => by
    simp only [rabinCheck, Bool.and_eq_true] at hchk
    have hpow_eq : toPoly (powL curP p) = toPoly (addL (mulL Q f) Pnext) :=
      toPoly_eq_of_sub_zero hchk.1.1
    rw [toPoly_powL, toPoly_addL, toPoly_mulL] at hpow_eq
    have hbez_eq : toPoly (addL (mulL u f) (mulL v (subL Pnext [0, 1]))) = toPoly [1] :=
      toPoly_eq_of_sub_zero hchk.1.2
    rw [toPoly_addL, toPoly_mulL, toPoly_mulL, toPoly_subL] at hbez_eq
    have hX : toPoly ([0, 1] : List (ZMod p)) = Polynomial.X := by simp [toPoly]
    have h1 : toPoly ([1] : List (ZMod p)) = 1 := by simp [toPoly]
    rw [hX, h1] at hbez_eq
    have hdvd_pow : toPoly f ∣ (toPoly curP) ^ p - (Polynomial.X ^ (p ^ k)) ^ p :=
      dvd_trans hinv (sub_dvd_pow_sub_pow (toPoly curP) (Polynomial.X ^ (p ^ k)) p)
    rw [← pow_mul, ← pow_succ] at hdvd_pow
    have hdvd_step : toPoly f ∣ (toPoly curP) ^ p - toPoly Pnext :=
      ⟨toPoly Q, by rw [hpow_eq]; ring⟩
    have hinv_next : toPoly f ∣ toPoly Pnext - Polynomial.X ^ (p ^ (k + 1)) := by
      have hsub := dvd_sub hdvd_pow hdvd_step
      have heq : (toPoly curP ^ p - Polynomial.X ^ p ^ (k + 1)) - (toPoly curP ^ p - toPoly Pnext) =
          toPoly Pnext - Polynomial.X ^ p ^ (k + 1) := by ring
      rwa [heq] at hsub
    by_cases hdeg : g.natDegree = k + 1
    · have hg_pow : g ∣ Polynomial.X ^ (p ^ (k + 1)) - Polynomial.X := by
        rw [← hdeg]
        exact dvd_X_pow_sub_X_of_irreducible hg_irr
      have hg_P : g ∣ toPoly Pnext - Polynomial.X := by
        have hadd := dvd_add (dvd_trans hg_dvd hinv_next) hg_pow
        have heq : (toPoly Pnext - Polynomial.X ^ p ^ (k + 1)) +
            (Polynomial.X ^ p ^ (k + 1) - Polynomial.X) = toPoly Pnext - Polynomial.X := by ring
        rwa [heq] at hadd
      have hg_one : g ∣ 1 := by
        rw [← hbez_eq]
        exact dvd_add (dvd_mul_of_dvd_right hg_dvd _) (dvd_mul_of_dvd_right hg_P _)
      exact hg_irr.not_isUnit (isUnit_of_dvd_one hg_one)
    · have hgt' : k + 1 < g.natDegree := by omega
      have hle' : g.natDegree ≤ (k + 1) + rest.length := by
        simp only [List.length_cons] at hle
        omega
      exact rabinCheck_sound f rest (k + 1) Pnext hchk.2 hinv_next g hg_irr hg_dvd hgt' hle'

private lemma rabin_irreducible {p : ℕ} [Fact p.Prime] (f : List (ZMod p))
    (steps : List (List (ZMod p) × List (ZMod p) × List (ZMod p) × List (ZMod p)))
    (hlast : lastIsOneL f = true)
    (hlen : 1 ≤ f.length - 1 ∧ (f.length - 1) / 2 ≤ steps.length)
    (hchk : rabinCheck p f [0, 1] steps = true) :
    Irreducible (toPoly f) := by
  have ⟨hf_monic, hf_ndeg⟩ := toPoly_monic_natDegree f hlast
  have hf_deg_pos : 0 < (toPoly f).natDegree := by omega
  have hnot_unit : ¬IsUnit (toPoly f) := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnot_unit, fun a b hab => ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨ha_nu, hb_nu⟩ := hnot
  have ha0 : a ≠ 0 := fun h => hf_monic.ne_zero (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hf_monic.ne_zero (by rw [hab, h, mul_zero])
  have ha_pos : 0 < a.natDegree := by
    by_contra h0
    have ha0_deg : a.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha0_deg] at ha_nu
    exact ha_nu (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 fun hc =>
      ha0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha0_deg, hc, map_zero])))
  have hb_pos : 0 < b.natDegree := by
    by_contra h0
    have hb0_deg : b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb0_deg] at hb_nu
    exact hb_nu (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 fun hc =>
      hb0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb0_deg, hc, map_zero])))
  have hsum_deg : a.natDegree + b.natDegree = (toPoly f).natDegree := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab]
  have hpick : ∃ q : Polynomial (ZMod p), 0 < q.natDegree ∧ q.natDegree ≤ steps.length ∧
      q ∣ toPoly f := by
    by_cases hle_ab : a.natDegree ≤ b.natDegree
    · exact ⟨a, ha_pos, by omega, ⟨b, hab⟩⟩
    · exact ⟨b, hb_pos, by omega, ⟨a, by rw [hab, mul_comm]⟩⟩
  obtain ⟨q, hq_pos, hq_le, hq_dvd⟩ := hpick
  obtain ⟨g, hg_irr, hg_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hq_pos
  have hg0 : g ≠ 0 := hg_irr.ne_zero
  have hq0 : q ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hq_pos; omega
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have hg0_deg : g.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg0_deg] at hg_irr
    exact hg_irr.not_isUnit (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 fun hc =>
      hg0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg0_deg, hc, map_zero])))
  have hg_le : g.natDegree ≤ steps.length :=
    le_trans (Polynomial.natDegree_le_of_dvd hg_dvd hq0) hq_le
  have hinit : toPoly f ∣ toPoly ([0, 1] : List (ZMod p)) - Polynomial.X ^ (p ^ 0) := by
    have hX : toPoly ([0, 1] : List (ZMod p)) = Polynomial.X := by simp [toPoly]
    simp [hX]
  exact rabinCheck_sound f steps 0 [0, 1] hchk hinit g hg_irr (dvd_trans hg_dvd hq_dvd)
    hg_pos (by simpa using hg_le)

private lemma natDegree_dvd_mul_irreducible {F : Type*} [Field F] {A f g : Polynomial F}
    (hA : A ∣ f * g) (hf : Irreducible f) (hg : Irreducible g) :
    A.natDegree = 0 ∨ A.natDegree = f.natDegree ∨ A.natDegree = g.natDegree ∨
      A.natDegree = f.natDegree + g.natDegree := by
  obtain ⟨B, hAB⟩ := hA
  have hA0 : A ≠ 0 := fun h => mul_ne_zero hf.ne_zero hg.ne_zero (by rw [hAB, h, zero_mul])
  have hB0 : B ≠ 0 := fun h => mul_ne_zero hf.ne_zero hg.ne_zero (by rw [hAB, h, mul_zero])
  have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  rcases hf_prime.dvd_or_dvd ⟨g, hAB.symm⟩ with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq0 : q ≠ 0 := fun h => hA0 (by rw [hq, h, mul_zero])
    have hg_eq : g = q * B := by
      apply mul_left_cancel₀ hf.ne_zero
      calc f * g = A * B := hAB
        _ = f * (q * B) := by rw [hq, mul_assoc]
    rcases hg.isUnit_or_isUnit hg_eq with huq | huB
    · right; left
      rw [hq, Polynomial.natDegree_mul hf.ne_zero hq0, Polynomial.natDegree_eq_zero_of_isUnit huq,
        add_zero]
    · right; right; right
      have := Polynomial.natDegree_mul hA0 hB0
      rw [← hAB, Polynomial.natDegree_mul hf.ne_zero hg.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit huB, add_zero] at this
      exact this.symm
  · have hq0 : q ≠ 0 := fun h => hB0 (by rw [hq, h, mul_zero])
    have hg_eq : g = A * q := by
      apply mul_left_cancel₀ hf.ne_zero
      calc f * g = A * B := hAB
        _ = f * (A * q) := by rw [hq]; ring
    rcases hg.isUnit_or_isUnit hg_eq with huA | huq
    · left; exact Polynomial.natDegree_eq_zero_of_isUnit huA
    · right; right; left
      rw [hg_eq, Polynomial.natDegree_mul hA0 hq0, Polynomial.natDegree_eq_zero_of_isUnit huq,
        add_zero]

private lemma irreducible_of_two_primes {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {S : Polynomial ℤ}
    (hS_monic : S.Monic) (hS_deg : S.natDegree = 10)
    {f2 f8 : Polynomial (ZMod p)} (hf2 : Irreducible f2) (hf8 : Irreducible f8)
    (hf2_deg : f2.natDegree = 2) (hf8_deg : f8.natDegree = 8)
    (hmod2 : S.map (Int.castRingHom (ZMod p)) = f2 * f8)
    {g5 h5 : Polynomial (ZMod q)} (hg5 : Irreducible g5) (hh5 : Irreducible h5)
    (hg5_deg : g5.natDegree = 5) (hh5_deg : h5.natDegree = 5)
    (hmod3 : S.map (Int.castRingHom (ZMod q)) = g5 * h5) :
    Irreducible S := by
  have hS_nu : ¬IsUnit S := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hS_nu, fun a b hab => ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨ha_nu, hb_nu⟩ := hnot
  have ha0 : a ≠ 0 := fun h => hS_monic.ne_zero (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hS_monic.ne_zero (by rw [hab, h, mul_zero])
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab, hS_monic.leadingCoeff]
  have ha_pm : a.leadingCoeff = 1 ∨ a.leadingCoeff = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hlc with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  let a' : Polynomial ℤ := if a.leadingCoeff = 1 then a else -a
  let b' : Polynomial ℤ := if a.leadingCoeff = 1 then b else -b
  have hab' : S = a' * b' := by
    rcases ha_pm with h1 | h1
    · simpa [a', b', h1] using hab
    · simp only [a', b', h1, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, neg_mul_neg]
      exact hab
  have ha'_monic : a'.Monic := by
    rcases ha_pm with h1 | h1
    · simp [Polynomial.Monic, a', h1]
    · simp [Polynomial.Monic, a', h1, Polynomial.leadingCoeff_neg]
  have hb'_monic : b'.Monic := by
    have hb_lc : b'.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hab'
      rw [hS_monic.leadingCoeff, Polynomial.leadingCoeff_mul, ha'_monic.leadingCoeff, one_mul] at this
      exact this.symm
    exact hb_lc
  have ha'_nu : ¬IsUnit a' := by
    rcases ha_pm with h1 | h1
    · simpa [a', h1] using ha_nu
    · simpa [a', h1, IsUnit.neg_iff] using ha_nu
  have hb'_nu : ¬IsUnit b' := by
    rcases ha_pm with h1 | h1
    · simpa [b', h1] using hb_nu
    · simpa [b', h1, IsUnit.neg_iff] using hb_nu
  have ha'_pos : 0 < a'.natDegree := by
    by_contra h0
    have hdeg0 : a'.natDegree = 0 := by omega
    have h1 : a' = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have hlc0 : a'.coeff 0 = 1 := by
        simpa [Polynomial.Monic, Polynomial.leadingCoeff, hdeg0] using ha'_monic
      rw [hlc0, map_one]
    exact ha'_nu (h1 ▸ isUnit_one)
  have hb'_pos : 0 < b'.natDegree := by
    by_contra h0
    have hdeg0 : b'.natDegree = 0 := by omega
    have h1 : b' = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have hlc0 : b'.coeff 0 = 1 := by
        simpa [Polynomial.Monic, Polynomial.leadingCoeff, hdeg0] using hb'_monic
      rw [hlc0, map_one]
    exact hb'_nu (h1 ▸ isUnit_one)
  have ha'_lt : a'.natDegree < 10 := by
    have hsum := Polynomial.natDegree_mul ha'_monic.ne_zero hb'_monic.ne_zero
    rw [← hab', hS_deg] at hsum
    omega
  have hdvd2 : a'.map (Int.castRingHom (ZMod p)) ∣ f2 * f8 := by
    rw [← hmod2]
    exact ⟨b'.map (Int.castRingHom (ZMod p)), by rw [hab', Polynomial.map_mul]⟩
  have hdvd3 : a'.map (Int.castRingHom (ZMod q)) ∣ g5 * h5 := by
    rw [← hmod3]
    exact ⟨b'.map (Int.castRingHom (ZMod q)), by rw [hab', Polynomial.map_mul]⟩
  have hdeg2 := natDegree_dvd_mul_irreducible hdvd2 hf2 hf8
  have hdeg3 := natDegree_dvd_mul_irreducible hdvd3 hg5 hh5
  rw [ha'_monic.natDegree_map, hf2_deg, hf8_deg] at hdeg2
  rw [ha'_monic.natDegree_map, hg5_deg, hh5_deg] at hdeg3
  omega

-- Explicit polynomial witnesses for Rabin checks over ZMod 2 and ZMod 3
private def S13_L2 : List (ZMod 2) := [1, 0, 0, 1, 1, 1, 0, 0, 1]
private def S13_steps2 :
    List (List (ZMod 2) × List (ZMod 2) × List (ZMod 2) × List (ZMod 2)) :=
  [([], [0, 0, 1], [1], [0, 0, 1, 0, 1, 1, 1]),
   ([], [0, 0, 0, 0, 1], [1, 0, 1, 1], [0, 1, 0, 1, 1, 0, 1, 1]),
   ([1], [1, 0, 0, 1, 1, 1], [1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 1]),
   ([1, 0, 1], [0, 0, 1, 1, 1, 0, 0, 1], [1, 0, 0, 1, 1, 0, 1], [0, 0, 0, 0, 1, 1, 0, 1])]

private def S15_L3 : List (ZMod 3) := [1, 2, 0, 0, 0, 2, 1, 2, 0, 0, 0, 2, 1]
private def S15_steps3 :
    List (List (ZMod 3) × List (ZMod 3) × List (ZMod 3) × List (ZMod 3)) :=
  [([], [0, 0, 0, 1], [1, 2, 2], [1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1]),
   ([], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 2, 1, 2, 1, 2, 0, 2], [1, 2, 1, 2, 0, 0, 2, 1, 1, 2, 1]),
   ([1, 1, 0, 0, 0, 1, 2, 1, 0, 2, 2, 1, 1, 1, 1, 1], [2, 0, 1, 0, 0, 0, 2, 1, 2, 1, 1],
    [2, 2, 1, 0, 0, 0, 0, 2, 1], [1, 2, 1, 0, 1, 0, 0, 0, 1, 0, 2]),
   ([0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 2, 0, 2, 0, 2, 2, 1, 1, 1], [2, 2, 0, 1, 2, 0, 0, 0, 2, 2, 2, 2],
    [1, 2, 2, 2, 1, 1, 2, 0, 2, 0, 2], [0, 1, 1, 1, 1, 0, 0, 0, 2, 1, 2, 2]),
   ([1, 2, 1, 1, 0, 2, 1, 2, 1, 1, 2, 0, 0, 2, 1, 2, 0, 1, 1, 2, 2, 2],
    [1, 2, 1, 2, 1, 2, 2, 2, 0, 1, 2, 2], [2, 2, 2, 0, 1, 2, 1, 0, 1, 1, 2],
    [2, 1, 0, 0, 1, 1, 2, 1, 0, 2, 0, 2]),
   ([0, 0, 0, 2, 1, 2, 2, 2, 1, 2, 1, 0, 0, 1, 0, 1, 0, 1, 1, 2, 2, 2],
    [1, 0, 0, 0, 1, 2, 1, 0, 0, 0, 1, 2], [0, 1, 0, 1, 2, 2, 1, 2, 1, 2],
    [1, 0, 1, 0, 1, 2, 2, 1, 2, 1, 2])]

private def S12_f2 : List (ZMod 2) := [1, 1, 1]
private def S12_f2_steps :
    List (List (ZMod 2) × List (ZMod 2) × List (ZMod 2) × List (ZMod 2)) :=
  [([1], [1, 1], [], [1])]

private def S12_f8 : List (ZMod 2) := [1, 1, 1, 0, 1, 0, 1, 1, 1]
private def S12_f8_steps :
    List (List (ZMod 2) × List (ZMod 2) × List (ZMod 2) × List (ZMod 2)) :=
  [([], [0, 0, 1], [1], [1, 0, 0, 1, 1, 0, 1]),
   ([], [0, 0, 0, 0, 1], [1, 0, 1, 1], [1, 0, 0, 0, 1, 0, 0, 1]),
   ([1], [1, 1, 1, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 1, 1], [0, 1, 1, 0, 0, 0, 1, 1]),
   ([0, 1, 0, 0, 1, 1, 1], [1, 1, 0, 1, 0, 1, 1, 1], [1, 1, 1, 1, 0, 1, 1], [0, 0, 1, 1, 1, 0, 1, 1])]

private def S12_g5 : List (ZMod 3) := [2, 1, 0, 0, 1, 1]
private def S12_g5_steps :
    List (List (ZMod 3) × List (ZMod 3) × List (ZMod 3) × List (ZMod 3)) :=
  [([], [0, 0, 0, 1], [2, 2, 1], [0, 1, 1, 0, 2]),
   ([0, 2, 1, 2, 1], [0, 2, 2, 1, 2], [2, 1, 2], [2, 0, 2, 2])]

private def S12_h5 : List (ZMod 3) := [2, 2, 0, 0, 2, 1]
private def S12_h5_steps :
    List (List (ZMod 3) × List (ZMod 3) × List (ZMod 3) × List (ZMod 3)) :=
  [([], [0, 0, 0, 1], [2, 0, 2], [1, 1, 2, 2, 1]),
   ([2, 1, 1, 1, 1], [2, 0, 2, 2, 1], [1, 1, 2], [1, 0, 2, 1])]

private def S14_g5 : List (ZMod 2) := [1, 0, 1, 0, 0, 1]
private def S14_g5_steps :
    List (List (ZMod 2) × List (ZMod 2) × List (ZMod 2) × List (ZMod 2)) :=
  [([], [0, 0, 1], [1], [0, 1, 1, 1]),
   ([], [0, 0, 0, 0, 1], [1], [0, 1])]

private def S14_h5 : List (ZMod 2) := [1, 0, 0, 1, 0, 1]
private def S14_h5_steps :
    List (List (ZMod 2) × List (ZMod 2) × List (ZMod 2) × List (ZMod 2)) :=
  [([], [0, 0, 1], [1], [0, 0, 1, 1]),
   ([], [0, 0, 0, 0, 1], [1, 1, 0, 1], [1, 0, 0, 0, 1])]

private def S14_f2 : List (ZMod 3) := [1, 0, 1]
private def S14_f2_steps :
    List (List (ZMod 3) × List (ZMod 3) × List (ZMod 3) × List (ZMod 3)) :=
  [([0, 1], [0, 2], [1], [0, 2])]

private def S14_f8 : List (ZMod 3) := [1, 0, 1, 2, 2, 2, 1, 0, 1]
private def S14_f8_steps :
    List (List (ZMod 3) × List (ZMod 3) × List (ZMod 3) × List (ZMod 3)) :=
  [([], [0, 0, 0, 1], [1, 1, 2], [1, 0, 1, 0, 0, 1, 2, 1]),
   ([0, 1], [0, 2, 0, 2, 1, 1, 1, 2], [1, 1, 0, 1, 2, 2, 2], [2, 2, 1, 0, 2, 1, 1, 2]),
   ([1, 2, 1, 0, 2, 2, 2, 2, 0, 1, 0, 1, 0, 2], [2, 1, 1, 1, 0, 2, 1],
    [0, 0, 1, 1, 1, 2], [2, 0, 0, 0, 2, 0, 0, 1]),
   ([2, 1, 0, 1, 2, 0, 2, 0, 2, 0, 1], [0, 2, 1, 1, 1, 2, 0, 2],
    [1, 1, 2, 2, 0, 1], [2, 1, 1, 2, 2, 0, 1])]

private lemma S12Z_L : S12Z = toPoly [1, 0, -1, 0, 0, -1, 0, 0, -1, 0, 1] := by
  simp [S12Z, toPoly]; ring

private lemma S13Z_L : S13Z = toPoly [1, 0, 0, -1, -1, -1, 0, 0, 1] := by
  simp [S13Z, toPoly]; ring

private lemma S14Z_L : S14Z = toPoly [1, 0, -1, -1, 0, 1, 0, -1, -1, 0, 1] := by
  simp [S14Z, toPoly]; ring

private lemma S15Z_L : S15Z = toPoly [1, -1, 0, 0, 0, -1, 1, -1, 0, 0, 0, -1, 1] := by
  simp [S15Z, toPoly]; ring

private lemma S13_rabin_chk :
    rabinCheck 2 S13_L2 [0, 1] S13_steps2 = true := by decide +kernel

private lemma S15_rabin_chk :
    rabinCheck 3 S15_L3 [0, 1] S15_steps3 = true := by decide +kernel

private def S12_L2 : List (ZMod 2) := [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1]
private def S12_L3 : List (ZMod 3) := [1, 0, 2, 0, 0, 2, 0, 0, 2, 0, 1]
private def S14_L2 : List (ZMod 2) := [1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1]
private def S14_L3 : List (ZMod 3) := [1, 0, 2, 2, 0, 1, 0, 2, 2, 0, 1]

private lemma S12_mod2_chk :
    isZeroL (subL S12_L2 (mulL S12_f2 S12_f8)) = true ∧
    rabinCheck 2 S12_f2 [0, 1] S12_f2_steps = true ∧
    rabinCheck 2 S12_f8 [0, 1] S12_f8_steps = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma S12_mod3_chk :
    isZeroL (subL S12_L3 (mulL S12_g5 S12_h5)) = true ∧
    rabinCheck 3 S12_g5 [0, 1] S12_g5_steps = true ∧
    rabinCheck 3 S12_h5 [0, 1] S12_h5_steps = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma S14_mod2_chk :
    isZeroL (subL S14_L2 (mulL S14_g5 S14_h5)) = true ∧
    rabinCheck 2 S14_g5 [0, 1] S14_g5_steps = true ∧
    rabinCheck 2 S14_h5 [0, 1] S14_h5_steps = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma S14_mod3_chk :
    isZeroL (subL S14_L3 (mulL S14_f2 S14_f8)) = true ∧
    rabinCheck 3 S14_f2 [0, 1] S14_f2_steps = true ∧
    rabinCheck 3 S14_f8 [0, 1] S14_f8_steps = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma S12_monic_deg : S12Z.Monic ∧ S12Z.natDegree = 10 := by
  rw [S12Z_L]
  exact toPoly_monic_natDegree _ (by decide +kernel)

private lemma S13_monic_deg : S13Z.Monic ∧ S13Z.natDegree = 8 := by
  rw [S13Z_L]
  exact toPoly_monic_natDegree _ (by decide +kernel)

private lemma S14_monic_deg : S14Z.Monic ∧ S14Z.natDegree = 10 := by
  rw [S14Z_L]
  exact toPoly_monic_natDegree _ (by decide +kernel)

private lemma S15_monic_deg : S15Z.Monic ∧ S15Z.natDegree = 12 := by
  rw [S15Z_L]
  exact toPoly_monic_natDegree _ (by decide +kernel)

private lemma neg_one_cast_zmod2 : (Int.castRingHom (ZMod 2)) (-1) = 1 := by decide
private lemma neg_one_cast_zmod3 : (Int.castRingHom (ZMod 3)) (-1) = 2 := by decide

private lemma lastOne_S13_L2 : lastIsOneL S13_L2 = true := by decide
private lemma lastOne_S15_L3 : lastIsOneL S15_L3 = true := by decide
private lemma lastOne_S12_f2 : lastIsOneL S12_f2 = true := by decide
private lemma lastOne_S12_f8 : lastIsOneL S12_f8 = true := by decide
private lemma lastOne_S12_g5 : lastIsOneL S12_g5 = true := by decide
private lemma lastOne_S12_h5 : lastIsOneL S12_h5 = true := by decide
private lemma lastOne_S14_g5 : lastIsOneL S14_g5 = true := by decide
private lemma lastOne_S14_h5 : lastIsOneL S14_h5 = true := by decide
private lemma lastOne_S14_f2 : lastIsOneL S14_f2 = true := by decide
private lemma lastOne_S14_f8 : lastIsOneL S14_f8 = true := by decide

private lemma zmod3_neg_one : (-1 : ZMod 3) = 2 := by decide
private lemma intCast_rat_eq_algebraMap : Int.castRingHom ℚ = algebraMap ℤ ℚ :=
  RingHom.ext fun k => by simp

/-- `S13Q` is irreducible over `ℚ` (irreducible modulo `2`). -/
theorem S13Q_irreducible : Irreducible S13Q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm := S13_monic_deg.1
  have hmap : S13Z.map (Int.castRingHom (ZMod 2)) = toPoly S13_L2 := by
    rw [S13Z_L, ← toPoly_map]
    congr 1
  have hirr2 : Irreducible (S13Z.map (Int.castRingHom (ZMod 2))) := by
    rw [hmap]
    exact rabin_irreducible S13_L2 S13_steps2 lastOne_S13_L2 (by decide) S13_rabin_chk
  have hirrZ : Irreducible S13Z :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) S13Z hm hirr2
  rw [S13Q, intCast_rat_eq_algebraMap]
  exact hm.irreducible_iff_irreducible_map_fraction_map.1 hirrZ

/-- `S15Q` is irreducible over `ℚ` (irreducible modulo `3`). -/
theorem S15Q_irreducible : Irreducible S15Q := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hm := S15_monic_deg.1
  have hmap : S15Z.map (Int.castRingHom (ZMod 3)) = toPoly S15_L3 := by
    rw [S15Z_L, ← toPoly_map]
    congr 1
  have hirr3 : Irreducible (S15Z.map (Int.castRingHom (ZMod 3))) := by
    rw [hmap]
    exact rabin_irreducible S15_L3 S15_steps3 lastOne_S15_L3 (by decide) S15_rabin_chk
  have hirrZ : Irreducible S15Z :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) S15Z hm hirr3
  rw [S15Q, intCast_rat_eq_algebraMap]
  exact hm.irreducible_iff_irreducible_map_fraction_map.1 hirrZ

/-- `S12Q` is irreducible over `ℚ` (factor degrees `{0, 2, 8, 10}` mod `2` and `{0, 5, 10}` mod `3`). -/
theorem S12Q_irreducible : Irreducible S12Q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ⟨hm, hd⟩ := S12_monic_deg
  have hf2_irr : Irreducible (toPoly S12_f2) :=
    rabin_irreducible S12_f2 S12_f2_steps lastOne_S12_f2 (by decide) S12_mod2_chk.2.1
  have hf8_irr : Irreducible (toPoly S12_f8) :=
    rabin_irreducible S12_f8 S12_f8_steps lastOne_S12_f8 (by decide) S12_mod2_chk.2.2
  have hg5_irr : Irreducible (toPoly S12_g5) :=
    rabin_irreducible S12_g5 S12_g5_steps lastOne_S12_g5 (by decide) S12_mod3_chk.2.1
  have hh5_irr : Irreducible (toPoly S12_h5) :=
    rabin_irreducible S12_h5 S12_h5_steps lastOne_S12_h5 (by decide) S12_mod3_chk.2.2
  have hf2_deg : (toPoly S12_f2).natDegree = 2 :=
    (toPoly_monic_natDegree S12_f2 lastOne_S12_f2).2
  have hf8_deg : (toPoly S12_f8).natDegree = 8 :=
    (toPoly_monic_natDegree S12_f8 lastOne_S12_f8).2
  have hg5_deg : (toPoly S12_g5).natDegree = 5 :=
    (toPoly_monic_natDegree S12_g5 lastOne_S12_g5).2
  have hh5_deg : (toPoly S12_h5).natDegree = 5 :=
    (toPoly_monic_natDegree S12_h5 lastOne_S12_h5).2
  have hmod2 : S12Z.map (Int.castRingHom (ZMod 2)) = toPoly S12_f2 * toPoly S12_f8 := by
    rw [S12Z_L, ← toPoly_map]
    have hL : ([1, 0, -1, 0, 0, -1, 0, 0, -1, 0, 1] : List ℤ).map (Int.castRingHom (ZMod 2)) =
        S12_L2 := by
      simp [S12_L2]
    rw [hL, ← toPoly_mulL]
    exact toPoly_eq_of_sub_zero S12_mod2_chk.1
  have hmod3 : S12Z.map (Int.castRingHom (ZMod 3)) = toPoly S12_g5 * toPoly S12_h5 := by
    rw [S12Z_L, ← toPoly_map]
    have hL : ([1, 0, -1, 0, 0, -1, 0, 0, -1, 0, 1] : List ℤ).map (Int.castRingHom (ZMod 3)) =
        S12_L3 := by
      simp [S12_L3, zmod3_neg_one]
    rw [hL, ← toPoly_mulL]
    exact toPoly_eq_of_sub_zero S12_mod3_chk.1
  have hirrZ : Irreducible S12Z :=
    irreducible_of_two_primes hm hd hf2_irr hf8_irr hf2_deg hf8_deg hmod2
      hg5_irr hh5_irr hg5_deg hh5_deg hmod3
  rw [S12Q, intCast_rat_eq_algebraMap]
  exact hm.irreducible_iff_irreducible_map_fraction_map.1 hirrZ

/-- `S14Q` is irreducible over `ℚ` (factor degrees `{0, 5, 10}` mod `2` and `{0, 2, 8, 10}` mod `3`). -/
theorem S14Q_irreducible : Irreducible S14Q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ⟨hm, hd⟩ := S14_monic_deg
  have hg5_irr : Irreducible (toPoly S14_g5) :=
    rabin_irreducible S14_g5 S14_g5_steps lastOne_S14_g5 (by decide) S14_mod2_chk.2.1
  have hh5_irr : Irreducible (toPoly S14_h5) :=
    rabin_irreducible S14_h5 S14_h5_steps lastOne_S14_h5 (by decide) S14_mod2_chk.2.2
  have hf2_irr : Irreducible (toPoly S14_f2) :=
    rabin_irreducible S14_f2 S14_f2_steps lastOne_S14_f2 (by decide) S14_mod3_chk.2.1
  have hf8_irr : Irreducible (toPoly S14_f8) :=
    rabin_irreducible S14_f8 S14_f8_steps lastOne_S14_f8 (by decide) S14_mod3_chk.2.2
  have hg5_deg : (toPoly S14_g5).natDegree = 5 :=
    (toPoly_monic_natDegree S14_g5 lastOne_S14_g5).2
  have hh5_deg : (toPoly S14_h5).natDegree = 5 :=
    (toPoly_monic_natDegree S14_h5 lastOne_S14_h5).2
  have hf2_deg : (toPoly S14_f2).natDegree = 2 :=
    (toPoly_monic_natDegree S14_f2 lastOne_S14_f2).2
  have hf8_deg : (toPoly S14_f8).natDegree = 8 :=
    (toPoly_monic_natDegree S14_f8 lastOne_S14_f8).2
  have hmod2 : S14Z.map (Int.castRingHom (ZMod 2)) = toPoly S14_g5 * toPoly S14_h5 := by
    rw [S14Z_L, ← toPoly_map]
    have hL : ([1, 0, -1, -1, 0, 1, 0, -1, -1, 0, 1] : List ℤ).map (Int.castRingHom (ZMod 2)) =
        S14_L2 := by
      simp [S14_L2]
    rw [hL, ← toPoly_mulL]
    exact toPoly_eq_of_sub_zero S14_mod2_chk.1
  have hmod3 : S14Z.map (Int.castRingHom (ZMod 3)) = toPoly S14_f2 * toPoly S14_f8 := by
    rw [S14Z_L, ← toPoly_map]
    have hL : ([1, 0, -1, -1, 0, 1, 0, -1, -1, 0, 1] : List ℤ).map (Int.castRingHom (ZMod 3)) =
        S14_L3 := by
      simp [S14_L3, zmod3_neg_one]
    rw [hL, ← toPoly_mulL]
    exact toPoly_eq_of_sub_zero S14_mod3_chk.1
  have hirrZ : Irreducible S14Z :=
    irreducible_of_two_primes hm hd hf2_irr hf8_irr hf2_deg hf8_deg hmod3
      hg5_irr hh5_irr hg5_deg hh5_deg hmod2
  rw [S14Q, intCast_rat_eq_algebraMap]
  exact hm.irreducible_iff_irreducible_map_fraction_map.1 hirrZ

end RabinPoly

private lemma salem_coprime_cyclotomic {S : Polynomial ℚ}
    (hS_monic : S.Monic) (hS_irr : Irreducible S) (hS_eval1 : S.eval 1 = -1) (m : ℕ) :
    IsCoprime S (Polynomial.cyclotomic m ℚ) := by
  refine hS_irr.coprime_iff_not_dvd.2 fun hdvd => ?_
  have hm_nonneg : 0 ≤ (Polynomial.cyclotomic m ℚ).eval 1 :=
    Polynomial.cyclotomic_nonneg m (le_refl (1 : ℚ))
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Polynomial.cyclotomic_zero] at hdvd
    exact hS_irr.not_isUnit (isUnit_of_dvd_one hdvd)
  · have hm_irr : Irreducible (Polynomial.cyclotomic m ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hm0)
    obtain ⟨u, hu⟩ := hdvd
    rcases hm_irr.isUnit_or_isUnit hu with hSu | huu
    · exact hS_irr.not_isUnit hSu
    · have hu_deg0 : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huu
      have hu_lc : u.leadingCoeff = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hu
        rw [(Polynomial.cyclotomic.monic m ℚ).leadingCoeff, Polynomial.leadingCoeff_mul,
          hS_monic.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hu_eq : u = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg0]
        have h0 : u.coeff 0 = 1 := by
          simpa [Polynomial.leadingCoeff, hu_deg0] using hu_lc
        rw [h0, map_one]
      rw [hu_eq, mul_one] at hu
      rw [hu, hS_eval1] at hm_nonneg
      linarith

private lemma S12Q_props : S12Q.Monic ∧ S12Q.eval 1 = -1 := by
  refine ⟨?_, ?_⟩
  · simpa [S12Q] using S12_monic_deg.1.map (Int.castRingHom ℚ)
  · rw [S12Q_eq]; norm_num

private lemma S13Q_props : S13Q.Monic ∧ S13Q.eval 1 = -1 := by
  refine ⟨?_, ?_⟩
  · simpa [S13Q] using S13_monic_deg.1.map (Int.castRingHom ℚ)
  · rw [S13Q_eq]; norm_num

private lemma S14Q_props : S14Q.Monic ∧ S14Q.eval 1 = -1 := by
  refine ⟨?_, ?_⟩
  · simpa [S14Q] using S14_monic_deg.1.map (Int.castRingHom ℚ)
  · rw [S14Q_eq]; norm_num

private lemma S15Q_props : S15Q.Monic ∧ S15Q.eval 1 = -1 := by
  refine ⟨?_, ?_⟩
  · simpa [S15Q] using S15_monic_deg.1.map (Int.castRingHom ℚ)
  · rw [S15Q_eq]; norm_num

/-- No cyclotomic polynomial other than `Φ_3` has a nontrivial kernel on `M_T12`. -/
theorem E12_ker_cyclotomic_eq_bot_of_ne {m : ℕ} (hm : m ≠ 3) :
    LinearMap.ker (Polynomial.aeval (M_T12.map (Int.castRingHom ℚ))
      (Polynomial.cyclotomic m ℚ)).mulVecLin = ⊥ := by
  have hbot := (cyclic_charpoly_factor_le (by omega) M_T12 P12_cyc Q12_cyc c12
    cyc12_checks.1 cyc12_checks.2.1 cyc12_checks.2.2).1
  have hpQ : (compPoly c12).map (Int.castRingHom ℚ) = Polynomial.cyclotomic 3 ℚ * S12Q := by
    rw [compPoly_c12, Polynomial.map_mul, Polynomial.cyclotomic_three]
    simp [S12Q]
  refine hbot (Polynomial.cyclotomic m ℚ) ?_
  rw [hpQ]
  exact (Polynomial.cyclotomic.isCoprime_rat hm.symm).mul_left
    (salem_coprime_cyclotomic S12Q_props.1 S12Q_irreducible S12Q_props.2 m)

/-- No cyclotomic polynomial other than `Φ_2, Φ_8` has a nontrivial kernel on `M_T13`. -/
theorem E13_ker_cyclotomic_eq_bot_of_ne {m : ℕ} (hm2 : m ≠ 2) (hm8 : m ≠ 8) :
    LinearMap.ker (Polynomial.aeval (M_T13.map (Int.castRingHom ℚ))
      (Polynomial.cyclotomic m ℚ)).mulVecLin = ⊥ := by
  have hbot := (cyclic_charpoly_factor_le (by omega) M_T13 P13_cyc Q13_cyc c13
    cyc13_checks.1 cyc13_checks.2.1 cyc13_checks.2.2).1
  have hpQ : (compPoly c13).map (Int.castRingHom ℚ) =
      Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 8 ℚ * S13Q := by
    rw [compPoly_c13, Polynomial.map_mul, Polynomial.map_mul, Polynomial.cyclotomic_two,
      cyclotomic_8_rat]
    simp [S13Q]
  refine hbot (Polynomial.cyclotomic m ℚ) ?_
  rw [hpQ]
  exact ((Polynomial.cyclotomic.isCoprime_rat hm2.symm).mul_left
    (Polynomial.cyclotomic.isCoprime_rat hm8.symm)).mul_left
    (salem_coprime_cyclotomic S13Q_props.1 S13Q_irreducible S13Q_props.2 m)

/-- No cyclotomic polynomial other than `Φ_5` has a nontrivial kernel on `M_T14`. -/
theorem E14_ker_cyclotomic_eq_bot_of_ne {m : ℕ} (hm : m ≠ 5) :
    LinearMap.ker (Polynomial.aeval (M_T14.map (Int.castRingHom ℚ))
      (Polynomial.cyclotomic m ℚ)).mulVecLin = ⊥ := by
  have hbot := (cyclic_charpoly_factor_le (by omega) M_T14 P14_cyc Q14_cyc c14
    cyc14_checks.1 cyc14_checks.2.1 cyc14_checks.2.2).1
  have hpQ : (compPoly c14).map (Int.castRingHom ℚ) = Polynomial.cyclotomic 5 ℚ * S14Q := by
    rw [compPoly_c14, Polynomial.map_mul, cyclotomic_5_rat]
    simp [S14Q]
  refine hbot (Polynomial.cyclotomic m ℚ) ?_
  rw [hpQ]
  exact (Polynomial.cyclotomic.isCoprime_rat hm.symm).mul_left
    (salem_coprime_cyclotomic S14Q_props.1 S14Q_irreducible S14Q_props.2 m)

/-- No cyclotomic polynomial other than `Φ_2, Φ_3` has a nontrivial kernel on `M_T15`. -/
theorem E15_ker_cyclotomic_eq_bot_of_ne {m : ℕ} (hm2 : m ≠ 2) (hm3 : m ≠ 3) :
    LinearMap.ker (Polynomial.aeval (M_T15.map (Int.castRingHom ℚ))
      (Polynomial.cyclotomic m ℚ)).mulVecLin = ⊥ := by
  have hbot := (cyclic_charpoly_factor_le (by omega) M_T15 P15_cyc Q15_cyc c15
    cyc15_checks.1 cyc15_checks.2.1 cyc15_checks.2.2).1
  have hpQ : (compPoly c15).map (Int.castRingHom ℚ) =
      Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 3 ℚ * S15Q := by
    rw [compPoly_c15, Polynomial.map_mul, Polynomial.map_mul, Polynomial.cyclotomic_two,
      Polynomial.cyclotomic_three]
    simp [S15Q]
  refine hbot (Polynomial.cyclotomic m ℚ) ?_
  rw [hpQ]
  exact ((Polynomial.cyclotomic.isCoprime_rat hm2.symm).mul_left
    (Polynomial.cyclotomic.isCoprime_rat hm3.symm)).mul_left
    (salem_coprime_cyclotomic S15Q_props.1 S15Q_irreducible S15Q_props.2 m)

/-! ## §4 Explicit Z-bases, invariant actions, and exact kernel spans for all six subspaces -/

-- 1. E12_Phi3 (2D)
def E12_Phi3_b0 : Fin 12 → ℤ := ![0, 0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0]
def E12_Phi3_b1 : Fin 12 → ℤ := ![1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, -1]
def E12_Phi3_B : Matrix (Fin 2) (Fin 12) ℤ := ![E12_Phi3_b0, E12_Phi3_b1]
def E12_Phi3_Gram : Matrix (Fin 2) (Fin 2) ℤ := !![8, -4; -4, 8]
def E12_Phi3_F_sub : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 0, 1]
def E12_Phi3_G_sub : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, -1]
def E12_Phi3_T_sub : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; -1, 0]

-- 2. E13_Phi2 (1D)
def E13_Phi2_b0 : Fin 13 → ℤ := ![0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1]
def E13_Phi2_B : Matrix (Fin 1) (Fin 13) ℤ := ![E13_Phi2_b0]
def E13_Phi2_Gram : Matrix (Fin 1) (Fin 1) ℤ := !![12]
def E13_Phi2_F_sub : Matrix (Fin 1) (Fin 1) ℤ := !![-1]
def E13_Phi2_G_sub : Matrix (Fin 1) (Fin 1) ℤ := !![1]
def E13_Phi2_T_sub : Matrix (Fin 1) (Fin 1) ℤ := !![-1]

-- 3. E13_Phi8 (4D, reusing MirrorLadder.b0..b3, MirrorLadder.B_Phi8, MirrorLadder.Gram_Phi8)
def E13_Phi8_F_sub : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
def E13_Phi8_G_sub : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
def E13_Phi8_T_sub : Matrix (Fin 4) (Fin 4) ℤ := !![0, -1, 0, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 0, 1, 0]

-- 4. E14_Phi5 (4D)
def E14_Phi5_b0 : Fin 14 → ℤ := ![0, 1, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0]
def E14_Phi5_b1 : Fin 14 → ℤ := ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0]
def E14_Phi5_b2 : Fin 14 → ℤ := ![1, 0, 1, 0, 0, 0, -1, -1, -1, 0, 1, 1, 1, 0]
def E14_Phi5_b3 : Fin 14 → ℤ := ![0, 0, 1, 1, 0, -1, -1, -1, -1, 0, 1, 1, 1, 1]
def E14_Phi5_B : Matrix (Fin 4) (Fin 14) ℤ := ![E14_Phi5_b0, E14_Phi5_b1, E14_Phi5_b2, E14_Phi5_b3]
def E14_Phi5_Gram : Matrix (Fin 4) (Fin 4) ℤ :=
  !![8, 3, -3, -4; 3, 6, 1, -1; -3, 1, 6, 2; -4, -1, 2, 6]
def E14_Phi5_F_sub : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
def E14_Phi5_G_sub : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; -1, -1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
def E14_Phi5_T_sub : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 0, 0, 1; 1, 0, -1, -1; 0, 0, 0, 1; 0, 1, 0, 0]

-- 5. E15_Phi2 (1D)
def E15_Phi2_b0 : Fin 15 → ℤ := ![0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1]
def E15_Phi2_B : Matrix (Fin 1) (Fin 15) ℤ := ![E15_Phi2_b0]
def E15_Phi2_Gram : Matrix (Fin 1) (Fin 1) ℤ := !![14]
def E15_Phi2_F_sub : Matrix (Fin 1) (Fin 1) ℤ := !![-1]
def E15_Phi2_G_sub : Matrix (Fin 1) (Fin 1) ℤ := !![1]
def E15_Phi2_T_sub : Matrix (Fin 1) (Fin 1) ℤ := !![-1]

-- 6. E15_Phi3 (2D)
def E15_Phi3_b0 : Fin 15 → ℤ := ![1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 1, 0]
def E15_Phi3_b1 : Fin 15 → ℤ := ![0, 0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 1]
def E15_Phi3_B : Matrix (Fin 2) (Fin 15) ℤ := ![E15_Phi3_b0, E15_Phi3_b1]
def E15_Phi3_Gram : Matrix (Fin 2) (Fin 2) ℤ := !![10, -5; -5, 10]
def E15_Phi3_F_sub : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, -1]
def E15_Phi3_G_sub : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 0, 1]
def E15_Phi3_T_sub : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, -1]

theorem subspace_invariant_actions :
    (M_F12 * E12_Phi3_Bᵀ = E12_Phi3_Bᵀ * E12_Phi3_F_sub ∧
     M_G12 * E12_Phi3_Bᵀ = E12_Phi3_Bᵀ * E12_Phi3_G_sub ∧
     M_T12 * E12_Phi3_Bᵀ = E12_Phi3_Bᵀ * E12_Phi3_T_sub ∧
     E12_Phi3_T_sub ^ 3 = 1) ∧
    (M_F13 * E13_Phi2_Bᵀ = E13_Phi2_Bᵀ * E13_Phi2_F_sub ∧
     M_G13 * E13_Phi2_Bᵀ = E13_Phi2_Bᵀ * E13_Phi2_G_sub ∧
     M_T13 * E13_Phi2_Bᵀ = E13_Phi2_Bᵀ * E13_Phi2_T_sub ∧
     E13_Phi2_T_sub = -1) ∧
    (M_F13 * B_Phi8ᵀ = B_Phi8ᵀ * E13_Phi8_F_sub ∧
     M_G13 * B_Phi8ᵀ = B_Phi8ᵀ * E13_Phi8_G_sub ∧
     M_T13 * B_Phi8ᵀ = B_Phi8ᵀ * E13_Phi8_T_sub ∧
     E13_Phi8_T_sub ^ 4 = -1 ∧ E13_Phi8_T_sub ^ 8 = 1) ∧
    (M_F14 * E14_Phi5_Bᵀ = E14_Phi5_Bᵀ * E14_Phi5_F_sub ∧
     M_G14 * E14_Phi5_Bᵀ = E14_Phi5_Bᵀ * E14_Phi5_G_sub ∧
     M_T14 * E14_Phi5_Bᵀ = E14_Phi5_Bᵀ * E14_Phi5_T_sub ∧
     E14_Phi5_T_sub ^ 5 = 1) ∧
    (M_F15 * E15_Phi2_Bᵀ = E15_Phi2_Bᵀ * E15_Phi2_F_sub ∧
     M_G15 * E15_Phi2_Bᵀ = E15_Phi2_Bᵀ * E15_Phi2_G_sub ∧
     M_T15 * E15_Phi2_Bᵀ = E15_Phi2_Bᵀ * E15_Phi2_T_sub ∧
     E15_Phi2_T_sub = -1) ∧
    (M_F15 * E15_Phi3_Bᵀ = E15_Phi3_Bᵀ * E15_Phi3_F_sub ∧
     M_G15 * E15_Phi3_Bᵀ = E15_Phi3_Bᵀ * E15_Phi3_G_sub ∧
     M_T15 * E15_Phi3_Bᵀ = E15_Phi3_Bᵀ * E15_Phi3_T_sub ∧
     E15_Phi3_T_sub ^ 3 = 1) := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

private lemma transpose_mulVec_eq_sum {d N : ℕ} (B : Matrix (Fin d) (Fin N) ℚ) (c : Fin d → ℚ) :
    Bᵀ *ᵥ c = ∑ i : Fin d, c i • B i := by
  ext j
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma quad_pullback {d N : ℕ} (B : Matrix (Fin d) (Fin N) ℚ)
    (C : Matrix (Fin N) (Fin N) ℚ) (c : Fin d → ℚ) :
    (Bᵀ *ᵥ c) ⬝ᵥ (C *ᵥ (Bᵀ *ᵥ c)) = c ⬝ᵥ ((B * C * Bᵀ) *ᵥ c) := by
  calc (Bᵀ *ᵥ c) ⬝ᵥ (C *ᵥ (Bᵀ *ᵥ c))
      = (C *ᵥ (Bᵀ *ᵥ c)) ⬝ᵥ (Bᵀ *ᵥ c) := dotProduct_comm _ _
    _ = ((C *ᵥ (Bᵀ *ᵥ c)) ᵥ* Bᵀ) ⬝ᵥ c := Matrix.dotProduct_mulVec _ _ _
    _ = (B *ᵥ (C *ᵥ (Bᵀ *ᵥ c))) ⬝ᵥ c := by
        rw [Matrix.vecMul_transpose]
    _ = c ⬝ᵥ (B *ᵥ (C *ᵥ (Bᵀ *ᵥ c))) := dotProduct_comm _ _
    _ = c ⬝ᵥ ((B * C * Bᵀ) *ᵥ c) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma subspace_span_posDef_of_gram {n d : ℕ} (hn : 0 < n) (hd_le : d ≤ n)
    (A P Q C : Cm n) (c : Fin n → ℤ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hAP : A * P = P * compMat c)
    (Φ R : Polynomial ℚ)
    (hfac : (compPoly c).map (Int.castRingHom ℚ) = Φ * R)
    (hΦ0 : Φ ≠ 0) (hR : R.Monic) (hdeg : Φ.natDegree = d)
    (B : Matrix (Fin d) (Fin n) ℤ) (Gram : Matrix (Fin d) (Fin d) ℤ)
    (hGram_eq : B * C * Bᵀ = Gram)
    (hGram_posDef : (Gram.map (Int.castRingHom ℚ)).PosDef)
    (hKer : ∀ i : Fin d,
      (Polynomial.aeval (A.map (Int.castRingHom ℚ)) Φ) *ᵥ castQVec (B i) = 0) :
    let f : ℤ →+* ℚ := Int.castRingHom ℚ
    let AQ : Matrix (Fin n) (Fin n) ℚ := A.map f
    let CQ : Matrix (Fin n) (Fin n) ℚ := C.map f
    LinearIndependent ℚ (fun i : Fin d => castQVec (B i)) ∧
      Submodule.span ℚ (Set.range (fun i : Fin d => castQVec (B i))) =
        LinearMap.ker (Polynomial.aeval AQ Φ).mulVecLin ∧
      Module.finrank ℚ (LinearMap.ker (Polynomial.aeval AQ Φ).mulVecLin) = d ∧
      (∀ v ∈ LinearMap.ker (Polynomial.aeval AQ Φ).mulVecLin, v ≠ 0 → 0 < v ⬝ᵥ (CQ *ᵥ v)) := by
  intro f AQ CQ
  let BQ : Matrix (Fin d) (Fin n) ℚ := B.map f
  let GramQ : Matrix (Fin d) (Fin d) ℚ := Gram.map f
  have hmap_mul : ∀ {a b e : ℕ} (X : Matrix (Fin a) (Fin b) ℤ) (Y : Matrix (Fin b) (Fin e) ℤ),
      (X * Y).map f = X.map f * Y.map f := by
    intro a b e X Y; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hGramQ_eq : BQ * CQ * BQᵀ = GramQ := by
    dsimp only [BQ, CQ, GramQ]
    rw [← Matrix.transpose_map, ← hmap_mul, ← hmap_mul, hGram_eq]
  have hBQ_row : ∀ i : Fin d, BQ i = castQVec (B i) := fun i => rfl
  have hlin : LinearIndependent ℚ (fun i : Fin d => castQVec (B i)) := by
    refine Fintype.linearIndependent_iff.2 fun coeff hc i => ?_
    have hmul0 : BQᵀ *ᵥ coeff = 0 := by
      rw [transpose_mulVec_eq_sum]
      simpa [hBQ_row] using hc
    have hq0 : coeff ⬝ᵥ (GramQ *ᵥ coeff) = 0 := by
      rw [← hGramQ_eq, ← quad_pullback BQ CQ coeff, hmul0, Matrix.mulVec_zero, dotProduct_zero]
    have hcoeff0 : coeff = 0 := by
      by_contra hne
      have hpos := hGram_posDef.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos
      linarith
    exact congrFun hcoeff0 i
  have hspan_le : Submodule.span ℚ (Set.range (fun i : Fin d => castQVec (B i))) ≤
      LinearMap.ker (Polynomial.aeval AQ Φ).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hKer i
  have hfin_span :
      Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i : Fin d => castQVec (B i)))) = d := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hfin_le : Module.finrank ℚ (LinearMap.ker (Polynomial.aeval AQ Φ).mulVecLin) ≤ d := by
    rw [← hdeg]
    exact (cyclic_charpoly_factor_le hn A P Q c hPQ hQP hAP).2 Φ R hfac hΦ0 hR (by omega)
  have hfin_eq : Module.finrank ℚ (LinearMap.ker (Polynomial.aeval AQ Φ).mulVecLin) = d :=
    le_antisymm hfin_le (hfin_span ▸ Submodule.finrank_mono hspan_le)
  have hspan_eq :
      Submodule.span ℚ (Set.range (fun i : Fin d => castQVec (B i))) =
        LinearMap.ker (Polynomial.aeval AQ Φ).mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (hfin_span.trans hfin_eq.symm)
  refine ⟨hlin, hspan_eq, hfin_eq, fun v hv hv0 => ?_⟩
  rw [← hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨coeff, rfl⟩ := hv
  have hcoeff0 : coeff ≠ 0 := by
    intro h0
    apply hv0
    simp [h0]
  have hv_eq : (∑ i : Fin d, coeff i • castQVec (B i)) = BQᵀ *ᵥ coeff :=
    (transpose_mulVec_eq_sum BQ coeff).symm
  rw [hv_eq, quad_pullback, hGramQ_eq]
  have hpos := hGram_posDef.dotProduct_mulVec_pos hcoeff0
  simpa only [star_trivial] using hpos

/-! ## §5 Positive-definiteness of all six subspaces (Gram matrices, Sylvester minors, and `PosDef`) -/

private lemma gram12_3_sos {R : Type*} [CommRing R] (x : Fin 2 → R) :
    x ⬝ᵥ ((E12_Phi3_Gram.map (Int.castRingHom R)) *ᵥ x) =
      4 * (x 0 ^ 2 + (x 0 - x 1) ^ 2 + x 1 ^ 2) := by
  simp [E12_Phi3_Gram, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

private lemma gram13_2_sos {R : Type*} [CommRing R] (x : Fin 1 → R) :
    x ⬝ᵥ ((E13_Phi2_Gram.map (Int.castRingHom R)) *ᵥ x) = 12 * x 0 ^ 2 := by
  simp [E13_Phi2_Gram, Matrix.mulVec, dotProduct]; ring

private lemma gram13_8_sos {R : Type*} [CommRing R] (x : Fin 4 → R) :
    60 * (x ⬝ᵥ ((Gram_Phi8.map (Int.castRingHom R)) *ᵥ x)) =
      15 * (4 * x 0 + x 1 - x 2) ^ 2 + (15 * x 1 + x 2 - 4 * x 3) ^ 2 +
        14 * (4 * x 2 - x 3) ^ 2 + 210 * x 3 ^ 2 := by
  simp [Gram_Phi8, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

private lemma gram14_5_sos {R : Type*} [CommRing R] (x : Fin 4 → R) :
    2184 * (x ⬝ᵥ ((E14_Phi5_Gram.map (Int.castRingHom R)) *ᵥ x)) =
      273 * (8 * x 0 + 3 * x 1 - 3 * x 2 - 4 * x 3) ^ 2 +
        7 * (39 * x 1 + 17 * x 2 + 4 * x 3) ^ 2 +
        44 * (14 * x 2 + x 3) ^ 2 + 8580 * x 3 ^ 2 := by
  simp [E14_Phi5_Gram, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

private lemma gram15_2_sos {R : Type*} [CommRing R] (x : Fin 1 → R) :
    x ⬝ᵥ ((E15_Phi2_Gram.map (Int.castRingHom R)) *ᵥ x) = 14 * x 0 ^ 2 := by
  simp [E15_Phi2_Gram, Matrix.mulVec, dotProduct]; ring

private lemma gram15_3_sos {R : Type*} [CommRing R] (x : Fin 2 → R) :
    x ⬝ᵥ ((E15_Phi3_Gram.map (Int.castRingHom R)) *ᵥ x) =
      5 * (x 0 ^ 2 + (x 0 - x 1) ^ 2 + x 1 ^ 2) := by
  simp [E15_Phi3_Gram, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

private lemma posDef_1x1 {M : Matrix (Fin 1) (Fin 1) ℤ} (hM : Mᵀ = M)
    (c : ℤ) (hc : 0 < c)
    (hsos : ∀ (x : Fin 1 → ℚ), x ⬝ᵥ ((M.map (Int.castRingHom ℚ)) *ᵥ x) = (c : ℚ) * x 0 ^ 2) :
    (M.map (Int.castRingHom ℚ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_map, hM]
  · simp only [star_trivial]
    rw [hsos x]
    have hcQ : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
    have hx0 : x 0 ≠ 0 := fun h0 => hx (by ext i; fin_cases i; exact h0)
    exact mul_pos hcQ (sq_pos_of_ne_zero hx0)

private lemma posDef_2x2 {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Mᵀ = M)
    (c : ℤ) (hc : 0 < c)
    (hsos : ∀ (x : Fin 2 → ℚ), x ⬝ᵥ ((M.map (Int.castRingHom ℚ)) *ᵥ x) =
      (c : ℚ) * (x 0 ^ 2 + (x 0 - x 1) ^ 2 + x 1 ^ 2)) :
    (M.map (Int.castRingHom ℚ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_map, hM]
  · simp only [star_trivial]
    rw [hsos x]
    have hcQ : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
    have hsum_pos : 0 < x 0 ^ 2 + (x 0 - x 1) ^ 2 + x 1 ^ 2 := by
      have hnn : 0 ≤ x 0 ^ 2 + (x 0 - x 1) ^ 2 + x 1 ^ 2 :=
        add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
      rcases lt_or_eq_of_le hnn with hlt | heq
      · exact hlt
      · exfalso
        have h0 : x 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
        have h1 : x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]
        apply hx
        ext i
        fin_cases i
        · exact sq_eq_zero_iff.1 h0
        · exact sq_eq_zero_iff.1 h1
    exact mul_pos hcQ hsum_pos

theorem E13_Phi8_Gram_posDef : (Gram_Phi8.map (Int.castRingHom ℚ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_map,
      show Gram_Phi8ᵀ = Gram_Phi8 by decide +kernel]
  · simp only [star_trivial]
    have hs := gram13_8_sos x
    have hnn : 0 ≤ x ⬝ᵥ ((Gram_Phi8.map (Int.castRingHom ℚ)) *ᵥ x) := by
      nlinarith [sq_nonneg (4 * x 0 + x 1 - x 2), sq_nonneg (15 * x 1 + x 2 - 4 * x 3),
        sq_nonneg (4 * x 2 - x 3), sq_nonneg (x 3)]
    rcases lt_or_eq_of_le hnn with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq, mul_zero] at hs
      have hs' := hs.symm
      have b3 : x 3 ^ 2 = 0 := by
        nlinarith [sq_nonneg (4 * x 0 + x 1 - x 2), sq_nonneg (15 * x 1 + x 2 - 4 * x 3),
          sq_nonneg (4 * x 2 - x 3)]
      have b2 : (4 * x 2 - x 3) ^ 2 = 0 := by
        nlinarith [sq_nonneg (4 * x 0 + x 1 - x 2), sq_nonneg (15 * x 1 + x 2 - 4 * x 3),
          sq_nonneg (x 3)]
      have b1 : (15 * x 1 + x 2 - 4 * x 3) ^ 2 = 0 := by
        nlinarith [sq_nonneg (4 * x 0 + x 1 - x 2), sq_nonneg (4 * x 2 - x 3), sq_nonneg (x 3)]
      have b0 : (4 * x 0 + x 1 - x 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (15 * x 1 + x 2 - 4 * x 3), sq_nonneg (4 * x 2 - x 3), sq_nonneg (x 3)]
      have c3 : x 3 = 0 := sq_eq_zero_iff.1 b3
      have c2 : 4 * x 2 - x 3 = 0 := sq_eq_zero_iff.1 b2
      have c1 : 15 * x 1 + x 2 - 4 * x 3 = 0 := sq_eq_zero_iff.1 b1
      have c0 : 4 * x 0 + x 1 - x 2 = 0 := sq_eq_zero_iff.1 b0
      apply hx
      ext i
      fin_cases i <;> simp <;> linarith

theorem E14_Phi5_Gram_posDef : (E14_Phi5_Gram.map (Int.castRingHom ℚ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_map,
      show E14_Phi5_Gramᵀ = E14_Phi5_Gram by decide +kernel]
  · simp only [star_trivial]
    have hs := gram14_5_sos x
    have hnn : 0 ≤ x ⬝ᵥ ((E14_Phi5_Gram.map (Int.castRingHom ℚ)) *ᵥ x) := by
      nlinarith [sq_nonneg (8 * x 0 + 3 * x 1 - 3 * x 2 - 4 * x 3),
        sq_nonneg (39 * x 1 + 17 * x 2 + 4 * x 3), sq_nonneg (14 * x 2 + x 3), sq_nonneg (x 3)]
    rcases lt_or_eq_of_le hnn with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq, mul_zero] at hs
      have hs' := hs.symm
      have b3 : x 3 ^ 2 = 0 := by
        nlinarith [sq_nonneg (8 * x 0 + 3 * x 1 - 3 * x 2 - 4 * x 3),
          sq_nonneg (39 * x 1 + 17 * x 2 + 4 * x 3), sq_nonneg (14 * x 2 + x 3)]
      have b2 : (14 * x 2 + x 3) ^ 2 = 0 := by
        nlinarith [sq_nonneg (8 * x 0 + 3 * x 1 - 3 * x 2 - 4 * x 3),
          sq_nonneg (39 * x 1 + 17 * x 2 + 4 * x 3), sq_nonneg (x 3)]
      have b1 : (39 * x 1 + 17 * x 2 + 4 * x 3) ^ 2 = 0 := by
        nlinarith [sq_nonneg (8 * x 0 + 3 * x 1 - 3 * x 2 - 4 * x 3),
          sq_nonneg (14 * x 2 + x 3), sq_nonneg (x 3)]
      have b0 : (8 * x 0 + 3 * x 1 - 3 * x 2 - 4 * x 3) ^ 2 = 0 := by
        nlinarith [sq_nonneg (39 * x 1 + 17 * x 2 + 4 * x 3),
          sq_nonneg (14 * x 2 + x 3), sq_nonneg (x 3)]
      have c3 : x 3 = 0 := sq_eq_zero_iff.1 b3
      have c2 : 14 * x 2 + x 3 = 0 := sq_eq_zero_iff.1 b2
      have c1 : 39 * x 1 + 17 * x 2 + 4 * x 3 = 0 := sq_eq_zero_iff.1 b1
      have c0 : 8 * x 0 + 3 * x 1 - 3 * x 2 - 4 * x 3 = 0 := sq_eq_zero_iff.1 b0
      apply hx
      ext i
      fin_cases i <;> simp <;> linarith

theorem E12_Phi3_Gram_posDef : (E12_Phi3_Gram.map (Int.castRingHom ℚ)).PosDef :=
  posDef_2x2 (by decide +kernel) 4 (by omega) fun x => by simpa using gram12_3_sos (R := ℚ) x

theorem E13_Phi2_Gram_posDef : (E13_Phi2_Gram.map (Int.castRingHom ℚ)).PosDef :=
  posDef_1x1 (by decide +kernel) 12 (by omega) fun x => by simpa using gram13_2_sos (R := ℚ) x

theorem E15_Phi2_Gram_posDef : (E15_Phi2_Gram.map (Int.castRingHom ℚ)).PosDef :=
  posDef_1x1 (by decide +kernel) 14 (by omega) fun x => by simpa using gram15_2_sos (R := ℚ) x

theorem E15_Phi3_Gram_posDef : (E15_Phi3_Gram.map (Int.castRingHom ℚ)).PosDef :=
  posDef_2x2 (by decide +kernel) 5 (by omega) fun x => by simpa using gram15_3_sos (R := ℚ) x

/-- Exact Gram matrices and strictly positive Sylvester leading principal minors for all six
cyclotomic subspaces. -/
theorem all_six_gram_and_sylvester :
    (E12_Phi3_B * C12 * E12_Phi3_Bᵀ = E12_Phi3_Gram ∧
      E12_Phi3_Gram 0 0 = 8 ∧ E12_Phi3_Gram.det = 48) ∧
    (E13_Phi2_B * C13 * E13_Phi2_Bᵀ = E13_Phi2_Gram ∧
      E13_Phi2_Gram 0 0 = 12 ∧ E13_Phi2_Gram.det = 12) ∧
    (B_Phi8 * C13 * B_Phi8ᵀ = Gram_Phi8 ∧
      (Gram_Phi8.submatrix (Fin.castLE (by omega) : Fin 1 → Fin 4)
        (Fin.castLE (by omega))).det = 4 ∧
      (Gram_Phi8.submatrix (Fin.castLE (by omega) : Fin 2 → Fin 4)
        (Fin.castLE (by omega))).det = 15 ∧
      (Gram_Phi8.submatrix (Fin.castLE (by omega) : Fin 3 → Fin 4)
        (Fin.castLE (by omega))).det = 56 ∧
      Gram_Phi8.det = 196) ∧
    (E14_Phi5_B * C14 * E14_Phi5_Bᵀ = E14_Phi5_Gram ∧
      (E14_Phi5_Gram.submatrix (Fin.castLE (by omega) : Fin 1 → Fin 4)
        (Fin.castLE (by omega))).det = 8 ∧
      (E14_Phi5_Gram.submatrix (Fin.castLE (by omega) : Fin 2 → Fin 4)
        (Fin.castLE (by omega))).det = 39 ∧
      (E14_Phi5_Gram.submatrix (Fin.castLE (by omega) : Fin 3 → Fin 4)
        (Fin.castLE (by omega))).det = 154 ∧
      E14_Phi5_Gram.det = 605) ∧
    (E15_Phi2_B * C15 * E15_Phi2_Bᵀ = E15_Phi2_Gram ∧
      E15_Phi2_Gram 0 0 = 14 ∧ E15_Phi2_Gram.det = 14) ∧
    (E15_Phi3_B * C15 * E15_Phi3_Bᵀ = E15_Phi3_Gram ∧
      E15_Phi3_Gram 0 0 = 10 ∧ E15_Phi3_Gram.det = 75) := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨E13_Phi8_gram.1, by decide +kernel, by decide +kernel, by decide +kernel, E13_Phi8_gram.2⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

private lemma map_mulVec_castQVec {n : ℕ} (M : Cm n) (v : Fin n → ℤ) :
    (M.map (Int.castRingHom ℚ)) *ᵥ castQVec v = castQVec (M *ᵥ v) := by
  ext i
  simp [castQVec, Matrix.mulVec, dotProduct]

private lemma castQVec_add {n : ℕ} (v w : Fin n → ℤ) :
    castQVec (v + w) = castQVec v + castQVec w := by
  ext i; simp [castQVec]

theorem E12_Phi3_span_posDef :
    let T12Q := M_T12.map (Int.castRingHom ℚ)
    let C12Q := C12.map (Int.castRingHom ℚ)
    Submodule.span ℚ (Set.range (fun i : Fin 2 => castQVec (E12_Phi3_B i))) =
      LinearMap.ker (Polynomial.aeval T12Q (Polynomial.cyclotomic 3 ℚ)).mulVecLin ∧
    Module.finrank ℚ
      (LinearMap.ker (Polynomial.aeval T12Q (Polynomial.cyclotomic 3 ℚ)).mulVecLin) = 2 ∧
    (∀ v ∈ LinearMap.ker (Polynomial.aeval T12Q (Polynomial.cyclotomic 3 ℚ)).mulVecLin,
      v ≠ 0 → 0 < v ⬝ᵥ (C12Q *ᵥ v)) := by
  have hPhi3 : Polynomial.cyclotomic 3 ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero 3 ℚ
  have hdeg3 : (Polynomial.cyclotomic 3 ℚ).natDegree = 2 := by
    rw [Polynomial.natDegree_cyclotomic]; decide
  have hfac : (compPoly c12).map (Int.castRingHom ℚ) = Polynomial.cyclotomic 3 ℚ * S12Q := by
    rw [compPoly_c12, Polynomial.map_mul, Polynomial.cyclotomic_three]; simp [S12Q]
  have hker : ∀ i : Fin 2,
      (Polynomial.aeval (M_T12.map (Int.castRingHom ℚ)) (Polynomial.cyclotomic 3 ℚ)) *ᵥ
        castQVec (E12_Phi3_B i) = 0 := by
    intro i
    rw [Polynomial.cyclotomic_three, map_add, map_add, map_pow, Polynomial.aeval_X, map_one,
      Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    simp only [map_mulVec_castQVec, ← castQVec_add]
    have hz : M_T12 *ᵥ (M_T12 *ᵥ E12_Phi3_B i) + M_T12 *ᵥ E12_Phi3_B i + E12_Phi3_B i = 0 := by
      fin_cases i <;> decide +kernel
    rw [hz]; ext j; simp [castQVec]
  have h := subspace_span_posDef_of_gram (by omega) (by omega) M_T12 P12_cyc Q12_cyc C12 c12
    cyc12_checks.1 cyc12_checks.2.1 cyc12_checks.2.2 (Polynomial.cyclotomic 3 ℚ) S12Q hfac
    hPhi3 S12Q_props.1 hdeg3 E12_Phi3_B E12_Phi3_Gram all_six_gram_and_sylvester.1.1
    E12_Phi3_Gram_posDef hker
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem E13_Phi2_span_posDef :
    let T13Q := M_T13.map (Int.castRingHom ℚ)
    let C13Q := C13.map (Int.castRingHom ℚ)
    Submodule.span ℚ (Set.range (fun i : Fin 1 => castQVec (E13_Phi2_B i))) =
      LinearMap.ker (Polynomial.aeval T13Q (Polynomial.cyclotomic 2 ℚ)).mulVecLin ∧
    Module.finrank ℚ
      (LinearMap.ker (Polynomial.aeval T13Q (Polynomial.cyclotomic 2 ℚ)).mulVecLin) = 1 ∧
    (∀ v ∈ LinearMap.ker (Polynomial.aeval T13Q (Polynomial.cyclotomic 2 ℚ)).mulVecLin,
      v ≠ 0 → 0 < v ⬝ᵥ (C13Q *ᵥ v)) := by
  have hPhi2 : Polynomial.cyclotomic 2 ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero 2 ℚ
  have hdeg2 : (Polynomial.cyclotomic 2 ℚ).natDegree = 1 := by
    rw [Polynomial.natDegree_cyclotomic]; decide
  have hfac : (compPoly c13).map (Int.castRingHom ℚ) =
      Polynomial.cyclotomic 2 ℚ * (Polynomial.cyclotomic 8 ℚ * S13Q) := by
    rw [compPoly_c13, Polynomial.map_mul, Polynomial.map_mul, Polynomial.cyclotomic_two,
      cyclotomic_8_rat]
    simp [S13Q]; ring
  have hRm : (Polynomial.cyclotomic 8 ℚ * S13Q).Monic :=
    (Polynomial.cyclotomic.monic 8 ℚ).mul S13Q_props.1
  have hker : ∀ i : Fin 1,
      (Polynomial.aeval (M_T13.map (Int.castRingHom ℚ)) (Polynomial.cyclotomic 2 ℚ)) *ᵥ
        castQVec (E13_Phi2_B i) = 0 := by
    intro i
    rw [Polynomial.cyclotomic_two, map_add, Polynomial.aeval_X, map_one,
      Matrix.add_mulVec, Matrix.one_mulVec, map_mulVec_castQVec, ← castQVec_add]
    have hz : M_T13 *ᵥ E13_Phi2_B i + E13_Phi2_B i = 0 := by
      fin_cases i; decide +kernel
    rw [hz]; ext j; simp [castQVec]
  have h := subspace_span_posDef_of_gram (by omega) (by omega) M_T13 P13_cyc Q13_cyc C13 c13
    cyc13_checks.1 cyc13_checks.2.1 cyc13_checks.2.2 (Polynomial.cyclotomic 2 ℚ)
    (Polynomial.cyclotomic 8 ℚ * S13Q) hfac hPhi2 hRm hdeg2 E13_Phi2_B E13_Phi2_Gram
    all_six_gram_and_sylvester.2.1.1 E13_Phi2_Gram_posDef hker
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem E13_Phi8_span_posDef :
    let T13Q := M_T13.map (Int.castRingHom ℚ)
    let C13Q := C13.map (Int.castRingHom ℚ)
    Submodule.span ℚ (Set.range (fun i : Fin 4 => castQVec (B_Phi8 i))) =
      LinearMap.ker (Polynomial.aeval T13Q (Polynomial.cyclotomic 8 ℚ)).mulVecLin ∧
    Module.finrank ℚ
      (LinearMap.ker (Polynomial.aeval T13Q (Polynomial.cyclotomic 8 ℚ)).mulVecLin) = 4 ∧
    (∀ v ∈ LinearMap.ker (Polynomial.aeval T13Q (Polynomial.cyclotomic 8 ℚ)).mulVecLin,
      v ≠ 0 → 0 < v ⬝ᵥ (C13Q *ᵥ v)) := by
  have hPhi8 : Polynomial.cyclotomic 8 ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero 8 ℚ
  have hdeg8 : (Polynomial.cyclotomic 8 ℚ).natDegree = 4 := by
    rw [Polynomial.natDegree_cyclotomic]; decide
  have hfac : (compPoly c13).map (Int.castRingHom ℚ) =
      Polynomial.cyclotomic 8 ℚ * (Polynomial.cyclotomic 2 ℚ * S13Q) := by
    rw [compPoly_c13, Polynomial.map_mul, Polynomial.map_mul, Polynomial.cyclotomic_two,
      cyclotomic_8_rat]
    simp [S13Q]; ring
  have hRm : (Polynomial.cyclotomic 2 ℚ * S13Q).Monic :=
    (Polynomial.cyclotomic.monic 2 ℚ).mul S13Q_props.1
  have hker : ∀ i : Fin 4,
      (Polynomial.aeval (M_T13.map (Int.castRingHom ℚ)) (Polynomial.cyclotomic 8 ℚ)) *ᵥ
        castQVec (B_Phi8 i) = 0 := by
    intro i
    rw [cyclotomic_8_rat, map_add, map_pow, Polynomial.aeval_X, map_one,
      Matrix.add_mulVec, Matrix.one_mulVec,
      show (M_T13.map (Int.castRingHom ℚ)) ^ 4 =
        (M_T13.map (Int.castRingHom ℚ)) * ((M_T13.map (Int.castRingHom ℚ)) *
          ((M_T13.map (Int.castRingHom ℚ)) * (M_T13.map (Int.castRingHom ℚ)))) by
        simp [pow_succ, mul_assoc],
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      map_mulVec_castQVec, map_mulVec_castQVec, map_mulVec_castQVec, map_mulVec_castQVec,
      ← castQVec_add]
    have hz : M_T13 *ᵥ (M_T13 *ᵥ (M_T13 *ᵥ (M_T13 *ᵥ B_Phi8 i))) + B_Phi8 i = 0 := by
      fin_cases i <;> decide +kernel
    rw [hz]; ext j; simp [castQVec]
  have h := subspace_span_posDef_of_gram (by omega) (by omega) M_T13 P13_cyc Q13_cyc C13 c13
    cyc13_checks.1 cyc13_checks.2.1 cyc13_checks.2.2 (Polynomial.cyclotomic 8 ℚ)
    (Polynomial.cyclotomic 2 ℚ * S13Q) hfac hPhi8 hRm hdeg8 B_Phi8 Gram_Phi8
    all_six_gram_and_sylvester.2.2.1.1 E13_Phi8_Gram_posDef hker
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem E14_Phi5_span_posDef :
    let T14Q := M_T14.map (Int.castRingHom ℚ)
    let C14Q := C14.map (Int.castRingHom ℚ)
    Submodule.span ℚ (Set.range (fun i : Fin 4 => castQVec (E14_Phi5_B i))) =
      LinearMap.ker (Polynomial.aeval T14Q (Polynomial.cyclotomic 5 ℚ)).mulVecLin ∧
    Module.finrank ℚ
      (LinearMap.ker (Polynomial.aeval T14Q (Polynomial.cyclotomic 5 ℚ)).mulVecLin) = 4 ∧
    (∀ v ∈ LinearMap.ker (Polynomial.aeval T14Q (Polynomial.cyclotomic 5 ℚ)).mulVecLin,
      v ≠ 0 → 0 < v ⬝ᵥ (C14Q *ᵥ v)) := by
  have hPhi5 : Polynomial.cyclotomic 5 ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero 5 ℚ
  have hdeg5 : (Polynomial.cyclotomic 5 ℚ).natDegree = 4 := by
    rw [Polynomial.natDegree_cyclotomic]; decide
  have hfac : (compPoly c14).map (Int.castRingHom ℚ) = Polynomial.cyclotomic 5 ℚ * S14Q := by
    rw [compPoly_c14, Polynomial.map_mul, cyclotomic_5_rat]; simp [S14Q]
  have hker : ∀ i : Fin 4,
      (Polynomial.aeval (M_T14.map (Int.castRingHom ℚ)) (Polynomial.cyclotomic 5 ℚ)) *ᵥ
        castQVec (E14_Phi5_B i) = 0 := by
    intro i
    have hpow2 : ∀ (M : Matrix (Fin 14) (Fin 14) ℚ) (w : Fin 14 → ℚ),
        (M ^ 2) *ᵥ w = M *ᵥ (M *ᵥ w) := by
      intro M w; rw [pow_two, ← Matrix.mulVec_mulVec]
    have hpow3 : ∀ (M : Matrix (Fin 14) (Fin 14) ℚ) (w : Fin 14 → ℚ),
        (M ^ 3) *ᵥ w = M *ᵥ (M *ᵥ (M *ᵥ w)) := by
      intro M w; rw [_root_.pow_succ', ← Matrix.mulVec_mulVec, hpow2]
    have hpow4 : ∀ (M : Matrix (Fin 14) (Fin 14) ℚ) (w : Fin 14 → ℚ),
        (M ^ 4) *ᵥ w = M *ᵥ (M *ᵥ (M *ᵥ (M *ᵥ w))) := by
      intro M w; rw [_root_.pow_succ', ← Matrix.mulVec_mulVec, hpow3]
    rw [cyclotomic_5_rat, map_add, map_add, map_add, map_add, map_pow, map_pow, map_pow,
      Polynomial.aeval_X, map_one, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.add_mulVec, Matrix.one_mulVec, hpow4, hpow3, hpow2]
    simp only [map_mulVec_castQVec, ← castQVec_add]
    have hz : M_T14 *ᵥ (M_T14 *ᵥ (M_T14 *ᵥ (M_T14 *ᵥ E14_Phi5_B i))) +
        M_T14 *ᵥ (M_T14 *ᵥ (M_T14 *ᵥ E14_Phi5_B i)) +
        M_T14 *ᵥ (M_T14 *ᵥ E14_Phi5_B i) + M_T14 *ᵥ E14_Phi5_B i + E14_Phi5_B i = 0 := by
      fin_cases i <;> decide +kernel
    rw [hz]; ext j; simp [castQVec]
  have h := subspace_span_posDef_of_gram (by omega) (by omega) M_T14 P14_cyc Q14_cyc C14 c14
    cyc14_checks.1 cyc14_checks.2.1 cyc14_checks.2.2 (Polynomial.cyclotomic 5 ℚ) S14Q hfac
    hPhi5 S14Q_props.1 hdeg5 E14_Phi5_B E14_Phi5_Gram all_six_gram_and_sylvester.2.2.2.1.1
    E14_Phi5_Gram_posDef hker
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem E15_Phi2_span_posDef :
    let T15Q := M_T15.map (Int.castRingHom ℚ)
    let C15Q := C15.map (Int.castRingHom ℚ)
    Submodule.span ℚ (Set.range (fun i : Fin 1 => castQVec (E15_Phi2_B i))) =
      LinearMap.ker (Polynomial.aeval T15Q (Polynomial.cyclotomic 2 ℚ)).mulVecLin ∧
    Module.finrank ℚ
      (LinearMap.ker (Polynomial.aeval T15Q (Polynomial.cyclotomic 2 ℚ)).mulVecLin) = 1 ∧
    (∀ v ∈ LinearMap.ker (Polynomial.aeval T15Q (Polynomial.cyclotomic 2 ℚ)).mulVecLin,
      v ≠ 0 → 0 < v ⬝ᵥ (C15Q *ᵥ v)) := by
  have hPhi2 : Polynomial.cyclotomic 2 ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero 2 ℚ
  have hdeg2 : (Polynomial.cyclotomic 2 ℚ).natDegree = 1 := by
    rw [Polynomial.natDegree_cyclotomic]; decide
  have hfac : (compPoly c15).map (Int.castRingHom ℚ) =
      Polynomial.cyclotomic 2 ℚ * (Polynomial.cyclotomic 3 ℚ * S15Q) := by
    rw [compPoly_c15, Polynomial.map_mul, Polynomial.map_mul, Polynomial.cyclotomic_two,
      Polynomial.cyclotomic_three]
    simp [S15Q]; ring
  have hRm : (Polynomial.cyclotomic 3 ℚ * S15Q).Monic :=
    (Polynomial.cyclotomic.monic 3 ℚ).mul S15Q_props.1
  have hker : ∀ i : Fin 1,
      (Polynomial.aeval (M_T15.map (Int.castRingHom ℚ)) (Polynomial.cyclotomic 2 ℚ)) *ᵥ
        castQVec (E15_Phi2_B i) = 0 := by
    intro i
    rw [Polynomial.cyclotomic_two, map_add, Polynomial.aeval_X, map_one,
      Matrix.add_mulVec, Matrix.one_mulVec, map_mulVec_castQVec, ← castQVec_add]
    have hz : M_T15 *ᵥ E15_Phi2_B i + E15_Phi2_B i = 0 := by
      fin_cases i; decide +kernel
    rw [hz]; ext j; simp [castQVec]
  have h := subspace_span_posDef_of_gram (by omega) (by omega) M_T15 P15_cyc Q15_cyc C15 c15
    cyc15_checks.1 cyc15_checks.2.1 cyc15_checks.2.2 (Polynomial.cyclotomic 2 ℚ)
    (Polynomial.cyclotomic 3 ℚ * S15Q) hfac hPhi2 hRm hdeg2 E15_Phi2_B E15_Phi2_Gram
    all_six_gram_and_sylvester.2.2.2.2.1.1 E15_Phi2_Gram_posDef hker
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem E15_Phi3_span_posDef :
    let T15Q := M_T15.map (Int.castRingHom ℚ)
    let C15Q := C15.map (Int.castRingHom ℚ)
    Submodule.span ℚ (Set.range (fun i : Fin 2 => castQVec (E15_Phi3_B i))) =
      LinearMap.ker (Polynomial.aeval T15Q (Polynomial.cyclotomic 3 ℚ)).mulVecLin ∧
    Module.finrank ℚ
      (LinearMap.ker (Polynomial.aeval T15Q (Polynomial.cyclotomic 3 ℚ)).mulVecLin) = 2 ∧
    (∀ v ∈ LinearMap.ker (Polynomial.aeval T15Q (Polynomial.cyclotomic 3 ℚ)).mulVecLin,
      v ≠ 0 → 0 < v ⬝ᵥ (C15Q *ᵥ v)) := by
  have hPhi3 : Polynomial.cyclotomic 3 ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero 3 ℚ
  have hdeg3 : (Polynomial.cyclotomic 3 ℚ).natDegree = 2 := by
    rw [Polynomial.natDegree_cyclotomic]; decide
  have hfac : (compPoly c15).map (Int.castRingHom ℚ) =
      Polynomial.cyclotomic 3 ℚ * (Polynomial.cyclotomic 2 ℚ * S15Q) := by
    rw [compPoly_c15, Polynomial.map_mul, Polynomial.map_mul, Polynomial.cyclotomic_two,
      Polynomial.cyclotomic_three]
    simp [S15Q]; ring
  have hRm : (Polynomial.cyclotomic 2 ℚ * S15Q).Monic :=
    (Polynomial.cyclotomic.monic 2 ℚ).mul S15Q_props.1
  have hker : ∀ i : Fin 2,
      (Polynomial.aeval (M_T15.map (Int.castRingHom ℚ)) (Polynomial.cyclotomic 3 ℚ)) *ᵥ
        castQVec (E15_Phi3_B i) = 0 := by
    intro i
    rw [Polynomial.cyclotomic_three, map_add, map_add, map_pow, Polynomial.aeval_X, map_one,
      Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    simp only [map_mulVec_castQVec, ← castQVec_add]
    have hz : M_T15 *ᵥ (M_T15 *ᵥ E15_Phi3_B i) + M_T15 *ᵥ E15_Phi3_B i + E15_Phi3_B i = 0 := by
      fin_cases i <;> decide +kernel
    rw [hz]; ext j; simp [castQVec]
  have h := subspace_span_posDef_of_gram (by omega) (by omega) M_T15 P15_cyc Q15_cyc C15 c15
    cyc15_checks.1 cyc15_checks.2.1 cyc15_checks.2.2 (Polynomial.cyclotomic 3 ℚ)
    (Polynomial.cyclotomic 2 ℚ * S15Q) hfac hPhi3 hRm hdeg3 E15_Phi3_B E15_Phi3_Gram
    all_six_gram_and_sylvester.2.2.2.2.2.1 E15_Phi3_Gram_posDef hker
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Complete classification of finite-order (cyclotomic) subspaces across `E12` to `E15`:
there are exactly six nontrivial cyclotomic kernels `(N, m)`, namely
`(12, 3), (13, 2), (13, 8), (14, 5), (15, 2), (15, 3)`. -/
theorem E12_E15_cyclotomic_classification (N : ℕ) (hN : N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15)
    (m : ℕ) :
    (match N with
     | 12 => LinearMap.ker (Polynomial.aeval (M_T12.map (Int.castRingHom ℚ))
         (Polynomial.cyclotomic m ℚ)).mulVecLin ≠ ⊥ ↔ m = 3
     | 13 => LinearMap.ker (Polynomial.aeval (M_T13.map (Int.castRingHom ℚ))
         (Polynomial.cyclotomic m ℚ)).mulVecLin ≠ ⊥ ↔ m = 2 ∨ m = 8
     | 14 => LinearMap.ker (Polynomial.aeval (M_T14.map (Int.castRingHom ℚ))
         (Polynomial.cyclotomic m ℚ)).mulVecLin ≠ ⊥ ↔ m = 5
     | 15 => LinearMap.ker (Polynomial.aeval (M_T15.map (Int.castRingHom ℚ))
         (Polynomial.cyclotomic m ℚ)).mulVecLin ≠ ⊥ ↔ m = 2 ∨ m = 3
     | _ => True) := by
  rcases hN with rfl | rfl | rfl | rfl
  · constructor
    · intro hne
      by_contra hm
      exact hne (E12_ker_cyclotomic_eq_bot_of_ne hm)
    · rintro rfl hbot
      have hdim := E12_Phi3_span_posDef.2.1
      rw [hbot, finrank_bot] at hdim
      omega
  · constructor
    · intro hne
      by_contra hm
      push Not at hm
      exact hne (E13_ker_cyclotomic_eq_bot_of_ne hm.1 hm.2)
    · rintro (rfl | rfl) hbot
      · have hdim := E13_Phi2_span_posDef.2.1
        rw [hbot, finrank_bot] at hdim
        omega
      · have hdim := E13_Phi8_span_posDef.2.1
        rw [hbot, finrank_bot] at hdim
        omega
  · constructor
    · intro hne
      by_contra hm
      exact hne (E14_ker_cyclotomic_eq_bot_of_ne hm)
    · rintro rfl hbot
      have hdim := E14_Phi5_span_posDef.2.1
      rw [hbot, finrank_bot] at hdim
      omega
  · constructor
    · intro hne
      by_contra hm
      push Not at hm
      exact hne (E15_ker_cyclotomic_eq_bot_of_ne hm.1 hm.2)
    · rintro (rfl | rfl) hbot
      · have hdim := E15_Phi2_span_posDef.2.1
        rw [hbot, finrank_bot] at hdim
        omega
      · have hdim := E15_Phi3_span_posDef.2.1
        rw [hbot, finrank_bot] at hdim
        omega

/-! ## §6 Level and frame `(L, f)` uniqueness and bundled `HL-16.1` (`CRY-284`) theorem -/

private lemma level_frame_zero_of_basis {N d : ℕ} (hN : 11 ≤ N)
    (B : Matrix (Fin d) (Fin N) ℤ)
    (hL : ∀ i : Fin d, B i ⟨9, by omega⟩ = 0)
    (hf : ∀ i : Fin d, B i ⟨8, by omega⟩ + B i ⟨10, by omega⟩ - B i ⟨9, by omega⟩ = 0)
    {W : Submodule ℚ (Fin N → ℚ)}
    (hW : Submodule.span ℚ (Set.range (fun i : Fin d => castQVec (B i))) = W) :
    ∀ v ∈ W, levelNQ hN v = 0 ∧ frameNQ hN v = 0 := by
  intro v hv
  rw [← hW, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨coeff, rfl⟩ := hv
  constructor
  · simp only [levelNQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun i _ => by
      have hi : (B i ⟨9, by omega⟩ : ℚ) = 0 := by exact_mod_cast hL i
      simp only [castQVec, hi, mul_zero]
  · simp only [frameNQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castQVec]
    have hsum : ∑ i : Fin d, coeff i * (B i ⟨8, by omega⟩ : ℚ) +
        ∑ i : Fin d, coeff i * (B i ⟨10, by omega⟩ : ℚ) -
        ∑ i : Fin d, coeff i * (B i ⟨9, by omega⟩ : ℚ) =
        ∑ i : Fin d, coeff i *
          ((B i ⟨8, by omega⟩ : ℚ) + (B i ⟨10, by omega⟩ : ℚ) - (B i ⟨9, by omega⟩ : ℚ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    exact Finset.sum_eq_zero fun i _ => by
      have hi : (B i ⟨8, by omega⟩ : ℚ) + (B i ⟨10, by omega⟩ : ℚ) -
          (B i ⟨9, by omega⟩ : ℚ) = 0 := by exact_mod_cast hf i
      rw [hi, mul_zero]

/-- Five of the six cyclotomic subspaces sit identically at `L = f = 0`. -/
theorem five_subspaces_zero_level_frame :
    (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T12.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 3 ℚ)).mulVecLin,
      levelNQ (by omega) v = 0 ∧ frameNQ (by omega) v = 0) ∧
    (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T13.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 2 ℚ)).mulVecLin,
      levelNQ (by omega) v = 0 ∧ frameNQ (by omega) v = 0) ∧
    (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T14.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 5 ℚ)).mulVecLin,
      levelNQ (by omega) v = 0 ∧ frameNQ (by omega) v = 0) ∧
    (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T15.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 2 ℚ)).mulVecLin,
      levelNQ (by omega) v = 0 ∧ frameNQ (by omega) v = 0) ∧
    (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T15.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 3 ℚ)).mulVecLin,
      levelNQ (by omega) v = 0 ∧ frameNQ (by omega) v = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact level_frame_zero_of_basis (by omega) E12_Phi3_B
      (fun i => by fin_cases i <;> decide +kernel)
      (fun i => by fin_cases i <;> decide +kernel) E12_Phi3_span_posDef.1
  · exact level_frame_zero_of_basis (by omega) E13_Phi2_B
      (fun i => by fin_cases i; decide +kernel)
      (fun i => by fin_cases i; decide +kernel) E13_Phi2_span_posDef.1
  · exact level_frame_zero_of_basis (by omega) E14_Phi5_B
      (fun i => by fin_cases i <;> decide +kernel)
      (fun i => by fin_cases i <;> decide +kernel) E14_Phi5_span_posDef.1
  · exact level_frame_zero_of_basis (by omega) E15_Phi2_B
      (fun i => by fin_cases i; decide +kernel)
      (fun i => by fin_cases i; decide +kernel) E15_Phi2_span_posDef.1
  · exact level_frame_zero_of_basis (by omega) E15_Phi3_B
      (fun i => by fin_cases i <;> decide +kernel)
      (fun i => by fin_cases i <;> decide +kernel) E15_Phi3_span_posDef.1

/-- `E13_Phi8` carries nonzero `(L, f)`: extending `MirrorLadder.E13_Phi8_node6_and_web`,
all four basis vectors `b0..b3` have `L = -1` and `f = ±1`. -/
theorem E13_Phi8_nonzero_level_frame :
    ∃ v ∈ LinearMap.ker (Polynomial.aeval (M_T13.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 8 ℚ)).mulVecLin,
      (levelNQ (by omega) v, frameNQ (by omega) v) ≠ (0, 0) := by
  refine ⟨castQVec b0, ?_, ?_⟩
  · rw [← E13_Phi8_span_posDef.1]
    exact Submodule.subset_span ⟨0, rfl⟩
  · have hL : levelNQ (by omega) (castQVec b0) = -1 := by
      rw [levelNQ_castQVec_13, E13_Phi8_node6_and_web.2.2.2.2.1]; norm_num
    intro heq
    have h0 := congrArg Prod.fst heq
    rw [hL] at h0
    norm_num at h0

/-- **Bundled `HL-16.1` (`CRY-284`) theorem for `E12..E15`:**
1. Exact characteristic polynomial factorizations of `T_12..T_15` over `ℚ` into cyclotomic factors
   and irreducible Salem factors `S12Q..S15Q`.
2. Complete classification: `ker Φ_m(T_N) ≠ ⊥` iff `(N, m)` is one of the six subspaces
   `(12, 3), (13, 2), (13, 8), (14, 5), (15, 2), (15, 3)`.
3. Dimensions `2, 1, 4, 4, 1, 2` (two 4-dimensional: `E13`'s `Φ_8` and `E14`'s `Φ_5`).
4. All six subspaces are strictly positive-definite under `C_N`.
5. `E13`'s `Φ_8` is the unique finite-order subspace across `E12..E15` with nonzero `(L, f)`, while
   the other five sit identically at `L = f = 0`. -/
theorem e12_e15_cyclotomic_subspaces_hl16_1 :
    ((M_T12.map (Int.castRingHom ℚ)).charpoly = Polynomial.cyclotomic 3 ℚ * S12Q ∧
     (M_T13.map (Int.castRingHom ℚ)).charpoly =
       Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 8 ℚ * S13Q ∧
     (M_T14.map (Int.castRingHom ℚ)).charpoly = Polynomial.cyclotomic 5 ℚ * S14Q ∧
     (M_T15.map (Int.castRingHom ℚ)).charpoly =
       Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 3 ℚ * S15Q) ∧
    (Irreducible S12Q ∧ Irreducible S13Q ∧ Irreducible S14Q ∧ Irreducible S15Q) ∧
    (Module.finrank ℚ (LinearMap.ker (Polynomial.aeval (M_T12.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 3 ℚ)).mulVecLin) = 2 ∧
     Module.finrank ℚ (LinearMap.ker (Polynomial.aeval (M_T13.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 2 ℚ)).mulVecLin) = 1 ∧
     Module.finrank ℚ (LinearMap.ker (Polynomial.aeval (M_T13.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 8 ℚ)).mulVecLin) = 4 ∧
     Module.finrank ℚ (LinearMap.ker (Polynomial.aeval (M_T14.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 5 ℚ)).mulVecLin) = 4 ∧
     Module.finrank ℚ (LinearMap.ker (Polynomial.aeval (M_T15.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 2 ℚ)).mulVecLin) = 1 ∧
     Module.finrank ℚ (LinearMap.ker (Polynomial.aeval (M_T15.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 3 ℚ)).mulVecLin) = 2) ∧
    ((∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T12.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 3 ℚ)).mulVecLin,
        v ≠ 0 → 0 < v ⬝ᵥ (C12.map (Int.castRingHom ℚ) *ᵥ v)) ∧
     (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T13.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 2 ℚ)).mulVecLin,
        v ≠ 0 → 0 < v ⬝ᵥ (C13.map (Int.castRingHom ℚ) *ᵥ v)) ∧
     (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T13.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 8 ℚ)).mulVecLin,
        v ≠ 0 → 0 < v ⬝ᵥ (C13.map (Int.castRingHom ℚ) *ᵥ v)) ∧
     (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T14.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 5 ℚ)).mulVecLin,
        v ≠ 0 → 0 < v ⬝ᵥ (C14.map (Int.castRingHom ℚ) *ᵥ v)) ∧
     (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T15.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 2 ℚ)).mulVecLin,
        v ≠ 0 → 0 < v ⬝ᵥ (C15.map (Int.castRingHom ℚ) *ᵥ v)) ∧
     (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T15.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 3 ℚ)).mulVecLin,
        v ≠ 0 → 0 < v ⬝ᵥ (C15.map (Int.castRingHom ℚ) *ᵥ v))) ∧
    ((∃ v ∈ LinearMap.ker (Polynomial.aeval (M_T13.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 8 ℚ)).mulVecLin,
        (levelNQ (by omega) v, frameNQ (by omega) v) ≠ (0, 0)) ∧
     (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T12.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 3 ℚ)).mulVecLin,
        levelNQ (by omega) v = 0 ∧ frameNQ (by omega) v = 0) ∧
     (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T13.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 2 ℚ)).mulVecLin,
        levelNQ (by omega) v = 0 ∧ frameNQ (by omega) v = 0) ∧
     (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T14.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 5 ℚ)).mulVecLin,
        levelNQ (by omega) v = 0 ∧ frameNQ (by omega) v = 0) ∧
     (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T15.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 2 ℚ)).mulVecLin,
        levelNQ (by omega) v = 0 ∧ frameNQ (by omega) v = 0) ∧
     (∀ v ∈ LinearMap.ker (Polynomial.aeval (M_T15.map (Int.castRingHom ℚ))
        (Polynomial.cyclotomic 3 ℚ)).mulVecLin,
        levelNQ (by omega) v = 0 ∧ frameNQ (by omega) v = 0)) :=
  ⟨⟨T12_charpoly_eq.2, T13_charpoly_eq.2, T14_charpoly_eq.2, T15_charpoly_eq.2⟩,
    ⟨S12Q_irreducible, S13Q_irreducible, S14Q_irreducible, S15Q_irreducible⟩,
    ⟨E12_Phi3_span_posDef.2.1, E13_Phi2_span_posDef.2.1, E13_Phi8_span_posDef.2.1,
      E14_Phi5_span_posDef.2.1, E15_Phi2_span_posDef.2.1, E15_Phi3_span_posDef.2.1⟩,
    ⟨E12_Phi3_span_posDef.2.2, E13_Phi2_span_posDef.2.2, E13_Phi8_span_posDef.2.2,
      E14_Phi5_span_posDef.2.2, E15_Phi2_span_posDef.2.2, E15_Phi3_span_posDef.2.2⟩,
    ⟨E13_Phi8_nonzero_level_frame, five_subspaces_zero_level_frame⟩⟩

end Physics.Billiard.E10E15CyclotomicSubspaces
