import Mathlib
import Physics.Stack.Nine
import Physics.Stack.OneCubicAboveTheStack
import Physics.Stack.CoilReturnsOneFrameOn

/-!
# The series turns at nine

**Records:** CRY-1346
**Shows:**
- Proves the main results (cartanMat_8_eq_E8, cartanMat_9_eq_C9, cartanMat_10_eq_C10, U6_upper, sixty_C6, C6_det, U7_upper, sixty_C7) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheSeriesTurnsAtNine

open Matrix Polynomial Real
open Physics.E8.Storeys
open Physics.Stack.Nine
open Physics.Stack.OneCubicAboveTheStack
open Physics.Stack.CoilReturnsOneFrameOn

set_option maxHeartbeats 4000000

/-! ## §1 Agreement with `E8`, `C9`, `C10` -/

theorem cartanMat_8_eq_E8 : cartanMat 8 = E8 := by decide
theorem cartanMat_9_eq_C9 : cartanMat 9 = C9 := by decide
theorem cartanMat_10_eq_C10 : cartanMat 10 = C10 := by decide

/-! ## §2 Congruence certificates for `n = 6, 7, 8, 10, 11, 12` and determinants `9 - n` -/

def U6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, 0, -1, 0, 0, 0;
     0, 2, 0, -1, 0, 0;
     0, 0, 3, -2, 0, 0;
     0, 0, 0, 5, -6, 0;
     0, 0, 0, 0, 4, -5;
     0, 0, 0, 0, 0, 1]

def D6 : Fin 6 → ℤ := ![30, 30, 10, 2, 3, 45]

theorem U6_upper : U6.IsUpperTriangular := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | decide

theorem sixty_C6 : (60 : ℤ) • cartanMat 6 = U6ᵀ * diagonal D6 * U6 := by decide +kernel

theorem C6_det : (cartanMat 6).det = 9 - 6 := by
  have h := congrArg Matrix.det sixty_C6
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_of_isUpperTriangular U6_upper] at h
  have hp : ∏ i, U6 i i = 240 := by decide +kernel
  have hn : ∏ i, D6 i = 2430000 := by decide +kernel
  rw [hp, hn, Fintype.card_fin] at h
  have h60 : (60 : ℤ) ^ 6 ≠ 0 := by norm_num
  apply mul_left_cancel₀ h60
  rw [h]; norm_num

def U7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0;
     0, 2, 0, -1, 0, 0, 0;
     0, 0, 3, -2, 0, 0, 0;
     0, 0, 0, 5, -6, 0, 0;
     0, 0, 0, 0, 4, -5, 0;
     0, 0, 0, 0, 0, 3, -4;
     0, 0, 0, 0, 0, 0, 1]

def D7 : Fin 7 → ℤ := ![30, 30, 10, 2, 3, 5, 40]

theorem U7_upper : U7.IsUpperTriangular := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | decide

theorem sixty_C7 : (60 : ℤ) • cartanMat 7 = U7ᵀ * diagonal D7 * U7 := by decide +kernel

theorem C7_det : (cartanMat 7).det = 9 - 7 := by
  have h := congrArg Matrix.det sixty_C7
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_of_isUpperTriangular U7_upper] at h
  have hp : ∏ i, U7 i i = 720 := by decide +kernel
  have hn : ∏ i, D7 i = 10800000 := by decide +kernel
  rw [hp, hn, Fintype.card_fin] at h
  have h60 : (60 : ℤ) ^ 7 ≠ 0 := by norm_num
  apply mul_left_cancel₀ h60
  rw [h]; norm_num

theorem C8_det : (cartanMat 8).det = 9 - 8 := by
  rw [cartanMat_8_eq_E8, E8_det]; norm_num

theorem C9_det_eq : (cartanMat 9).det = 9 - 9 := by
  rw [cartanMat_9_eq_C9, Physics.Stack.Nine.C9_det]; norm_num

theorem C10_det_eq : (cartanMat 10).det = 9 - 10 := by
  rw [cartanMat_10_eq_C10, Physics.Stack.Nine.C10_det]; norm_num

def U11 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 3, -2, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 4, -3, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 5, -4, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 6, -5, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 7, -6, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 8, -7, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 9, -8, -8, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 10, -8, -9;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def D11 : Fin 11 → ℤ := ![1260, 420, 210, 126, 84, 60, 45, 35, 28, 1008, -1260]

def C11rev : Matrix (Fin 11) (Fin 11) ℤ :=
  (cartanMat 11).submatrix Fin.revPerm Fin.revPerm

theorem U11_upper : U11.IsUpperTriangular := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | decide

theorem C11_fac : (2520 : ℤ) • C11rev = U11ᵀ * diagonal D11 * U11 := by decide +kernel

theorem C11_det : (cartanMat 11).det = 9 - 11 := by
  have h := congrArg Matrix.det C11_fac
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_of_isUpperTriangular U11_upper] at h
  have hp : ∏ i, U11 i i = 3628800 := by decide +kernel
  have hn : ∏ i, D11 i =
      -(1260 * 420 * 210 * 126 * 84 * 60 * 45 * 35 * 28 * 1008 * 1260) := by decide +kernel
  have hr : C11rev.det = (cartanMat 11).det :=
    Matrix.det_submatrix_equiv_self Fin.revPerm (cartanMat 11)
  rw [hp, hn, Fintype.card_fin, hr] at h
  have hk : (2520 : ℤ) ^ 11 ≠ 0 := by norm_num
  apply mul_left_cancel₀ hk
  rw [h]; norm_num

def U12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 3, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 4, -3, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 5, -4, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 6, -5, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 7, -6, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 8, -7, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 9, -8, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 10, -9, -9, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 11, -9, -10;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -9;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def D12 : Fin 12 → ℤ :=
  ![13860, 4620, 2310, 1386, 924, 660, 495, 385, 308, 252, 630, -20790]

def C12rev : Matrix (Fin 12) (Fin 12) ℤ :=
  (cartanMat 12).submatrix Fin.revPerm Fin.revPerm

theorem U12_upper : U12.IsUpperTriangular := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | decide

theorem C12_fac : (27720 : ℤ) • C12rev = U12ᵀ * diagonal D12 * U12 := by decide +kernel

theorem C12_det : (cartanMat 12).det = 9 - 12 := by
  have h := congrArg Matrix.det C12_fac
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_of_isUpperTriangular U12_upper] at h
  have hp : ∏ i, U12 i i = 159667200 := by decide +kernel
  have hn : ∏ i, D12 i =
      -(13860 * 4620 * 2310 * 1386 * 924 * 660 * 495 * 385 * 308 * 252 * 630 * 20790) := by
    decide +kernel
  have hr : C12rev.det = (cartanMat 12).det :=
    Matrix.det_submatrix_equiv_self Fin.revPerm (cartanMat 12)
  rw [hp, hn, Fintype.card_fin, hr] at h
  have hk : (27720 : ℤ) ^ 12 ≠ 0 := by norm_num
  apply mul_left_cancel₀ hk
  rw [h]; norm_num

theorem det_nine_minus_n :
    (cartanMat 6).det = 3 ∧
    (cartanMat 7).det = 2 ∧
    (cartanMat 8).det = 1 ∧
    (cartanMat 9).det = 0 ∧
    (cartanMat 10).det = -1 ∧
    (cartanMat 11).det = -2 ∧
    (cartanMat 12).det = -3 :=
  ⟨C6_det, C7_det, C8_det, C9_det_eq, C10_det_eq, C11_det, C12_det⟩

/-! ## §3 Quadratic forms: positive definite (`n ≤ 8`), 1D kernel (`n = 9`), signature `(n-1, 1)` (`n ≥ 10`) -/

private lemma quad_from_fac {n : ℕ} (c : ℤ) (C U : Matrix (Fin n) (Fin n) ℤ) (D : Fin n → ℤ)
    (hfac : c • C = Uᵀ * diagonal D * U) (v : Fin n → ℤ) :
    c * (v ⬝ᵥ (C *ᵥ v)) = ∑ i : Fin n, D i * ((U *ᵥ v) i) ^ 2 := by
  have h1 : c * (v ⬝ᵥ (C *ᵥ v)) = v ⬝ᵥ ((c • C) *ᵥ v) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [h1, hfac, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma upper_tri_ker_zero {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hUtri : U.IsUpperTriangular) (hdiag : ∀ i, U i i ≠ 0) (v : Fin n → ℤ)
    (hv : U *ᵥ v = 0) : v = 0 := by
  have hq : U.map (Int.castRingHom ℚ) *ᵥ (fun i => (v i : ℚ)) = 0 := by
    ext i
    have hi := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map_apply,
      eq_intCast] at hi ⊢
    exact_mod_cast hi
  have hUtriQ : (U.map (Int.castRingHom ℚ)).IsUpperTriangular := by
    intro i j hij
    simp only [Matrix.map_apply, eq_intCast]
    exact_mod_cast hUtri hij
  have hdetq : (U.map (Int.castRingHom ℚ)).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hUtriQ, Finset.prod_ne_zero_iff]
    intro i _
    simp only [Matrix.map_apply, eq_intCast]
    exact Int.cast_ne_zero.mpr (hdiag i)
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdetq hq
  ext i
  exact Int.cast_injective (congrFun hzero i)

theorem C6_pos_def (v : Fin 6 → ℤ) (hv : v ≠ 0) : 0 < v ⬝ᵥ (cartanMat 6 *ᵥ v) := by
  have hq := quad_from_fac 60 (cartanMat 6) U6 D6 sixty_C6 v
  have hd : ∀ i : Fin 6, 0 < D6 i := by decide
  have huv : U6 *ᵥ v ≠ 0 := fun h => hv (upper_tri_ker_zero U6 U6_upper (by decide) v h)
  have hne : ∃ i : Fin 6, (U6 *ᵥ v) i ≠ 0 := by
    by_contra h
    push Not at h
    exact huv (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  have hterm : 0 < D6 i₀ * ((U6 *ᵥ v) i₀) ^ 2 := mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)
  have hrest : ∀ i ∈ Finset.univ, 0 ≤ D6 i * ((U6 *ᵥ v) i) ^ 2 := fun i _ =>
    mul_nonneg (hd i).le (sq_nonneg _)
  have hsum : 0 < ∑ i : Fin 6, D6 i * ((U6 *ᵥ v) i) ^ 2 :=
    Finset.sum_pos' hrest ⟨i₀, Finset.mem_univ i₀, hterm⟩
  omega

theorem C7_pos_def (v : Fin 7 → ℤ) (hv : v ≠ 0) : 0 < v ⬝ᵥ (cartanMat 7 *ᵥ v) := by
  have hq := quad_from_fac 60 (cartanMat 7) U7 D7 sixty_C7 v
  have hd : ∀ i : Fin 7, 0 < D7 i := by decide
  have huv : U7 *ᵥ v ≠ 0 := fun h => hv (upper_tri_ker_zero U7 U7_upper (by decide) v h)
  have hne : ∃ i : Fin 7, (U7 *ᵥ v) i ≠ 0 := by
    by_contra h
    push Not at h
    exact huv (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  have hterm : 0 < D7 i₀ * ((U7 *ᵥ v) i₀) ^ 2 := mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)
  have hrest : ∀ i ∈ Finset.univ, 0 ≤ D7 i * ((U7 *ᵥ v) i) ^ 2 := fun i _ =>
    mul_nonneg (hd i).le (sq_nonneg _)
  have hsum : 0 < ∑ i : Fin 7, D7 i * ((U7 *ᵥ v) i) ^ 2 :=
    Finset.sum_pos' hrest ⟨i₀, Finset.mem_univ i₀, hterm⟩
  omega

theorem C8_pos_def (v : Fin 8 → ℤ) (hv : v ≠ 0) : 0 < v ⬝ᵥ (cartanMat 8 *ᵥ v) := by
  rw [cartanMat_8_eq_E8]
  have hnn : 0 ≤ Physics.E8.Roof.pair v v := Physics.Stack.Nine.pair_nonneg v
  have hnz : Physics.E8.Roof.pair v v ≠ 0 := by
    intro h0
    exact hv ((Physics.Stack.Nine.pair_eq_zero_iff v).mp h0)
  exact lt_of_le_of_ne hnn (Ne.symm hnz)

theorem C9_kernel_and_semidef (v : Fin 9 → ℤ) :
    (cartanMat 9 *ᵥ v = 0 ↔ ∃ n : ℤ, v = n • delta) ∧
    0 ≤ v ⬝ᵥ (cartanMat 9 *ᵥ v) ∧
    (v ⬝ᵥ (cartanMat 9 *ᵥ v) = 0 ↔ ∃ n : ℤ, v = n • delta) := by
  rw [cartanMat_9_eq_C9]
  exact ⟨Physics.Stack.Nine.kernel_one_dim v, Physics.Stack.Nine.form9_nonneg v,
    Physics.Stack.Nine.form9_eq_zero_iff v⟩

theorem C10_signature :
    (∀ i : Fin 10, i.1 < 9 → 0 < Physics.Stack.Nine.N10 i) ∧
    Physics.Stack.Nine.N10 9 < 0 ∧
    (Physics.Stack.Nine.T10).det ≠ 0 ∧
    (2520 : ℤ) • Physics.Stack.Nine.C10rev =
      Physics.Stack.Nine.T10ᵀ * diagonal Physics.Stack.Nine.N10 * Physics.Stack.Nine.T10 ∧
    (∃ v : Fin 10 → ℤ, v ⬝ᵥ (cartanMat 10 *ᵥ v) < 0) := by
  refine ⟨by decide, by decide, ?_, Physics.Stack.Nine.C10_fac, ?_⟩
  · rw [Matrix.det_of_isUpperTriangular Physics.Stack.Nine.T10_upper]; decide
  · refine ⟨![4, 6, 8, 12, 10, 8, 6, 4, 2, 1], ?_⟩
    decide

theorem C11_signature :
    (∀ i : Fin 11, i.1 < 10 → 0 < D11 i) ∧
    D11 10 < 0 ∧
    U11.det ≠ 0 ∧
    (2520 : ℤ) • C11rev = U11ᵀ * diagonal D11 * U11 ∧
    (∃ v : Fin 11 → ℤ, v ⬝ᵥ (cartanMat 11 *ᵥ v) < 0) := by
  refine ⟨by decide, by decide, ?_, C11_fac, ?_⟩
  · rw [Matrix.det_of_isUpperTriangular U11_upper]; decide
  · refine ⟨![4, 6, 8, 12, 10, 8, 6, 4, 2, 1, 0], ?_⟩
    decide

theorem C12_signature :
    (∀ i : Fin 12, i.1 < 11 → 0 < D12 i) ∧
    D12 11 < 0 ∧
    U12.det ≠ 0 ∧
    (27720 : ℤ) • C12rev = U12ᵀ * diagonal D12 * U12 ∧
    (∃ v : Fin 12 → ℤ, v ⬝ᵥ (cartanMat 12 *ᵥ v) < 0) := by
  refine ⟨by decide, by decide, ?_, C12_fac, ?_⟩
  · rw [Matrix.det_of_isUpperTriangular U12_upper]; decide
  · refine ⟨![4, 6, 8, 12, 10, 8, 6, 4, 2, 1, 0, 0], ?_⟩
    decide

/-! ## §4 The three regimes of the Coxeter turn `T_n` -/

def T6 : Matrix (Fin 6) (Fin 6) ℤ := wordMat (cartanMat 6) [0, 1, 2, 3, 4, 5]
def T7 : Matrix (Fin 7) (Fin 7) ℤ := wordMat (cartanMat 7) [0, 1, 2, 3, 4, 5, 6]
def T8 : Matrix (Fin 8) (Fin 8) ℤ := wordMat (cartanMat 8) [0, 1, 2, 3, 4, 5, 6, 7]

theorem T6_order_12 : T6 ^ 12 = 1 ∧ T6 ^ 6 ≠ 1 ∧ T6ᵀ * cartanMat 6 * T6 = cartanMat 6 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem T7_order_18 : T7 ^ 18 = 1 ∧ T7 ^ 9 ≠ 1 ∧ T7ᵀ * cartanMat 7 * T7 = cartanMat 7 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem T8_order_30 : T8 ^ 30 = 1 ∧ T8 ^ 15 ≠ 1 ∧ T8ᵀ * cartanMat 8 * T8 = cartanMat 8 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Finite-order matrices have all complex eigenvalues on the unit circle. -/
theorem eigenvalue_unit_circle_of_pow_one {n m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : M ^ m = 1)
    (μ : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (heig : (M.map (Int.castRingHom ℂ)) *ᵥ v = μ • v) :
    ‖μ‖ = 1 := by
  have hpow : ∀ k : ℕ, ((M ^ k).map (Int.castRingHom ℂ)) *ᵥ v = μ ^ k • v := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      have h1 : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℂ) = 1 :=
        (Int.castRingHom ℂ).mapMatrix.map_one
      rw [h1, Matrix.one_mulVec, one_smul]
    | succ k ih =>
      rw [pow_succ]
      have hm_eq : (M ^ k * M).map (Int.castRingHom ℂ) =
          (M ^ k).map (Int.castRingHom ℂ) * M.map (Int.castRingHom ℂ) :=
        (Int.castRingHom ℂ).mapMatrix.map_mul (M ^ k) M
      rw [hm_eq, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, ih, smul_smul, pow_succ]
      ring_nf
  have hm1 := hpow m
  have h1 : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℂ) = 1 :=
    (Int.castRingHom ℂ).mapMatrix.map_one
  rw [hM, h1, Matrix.one_mulVec] at hm1
  have hμm : μ ^ m = 1 := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    have hci := congrFun hm1 i
    simp only [Pi.smul_apply, smul_eq_mul] at hci
    exact (mul_right_cancel₀ hi (by rw [← hci, one_mul])).symm
  have hnorm : ‖μ‖ ^ m = 1 := by
    rw [← norm_pow, hμm, norm_one]
  have hnonneg : 0 ≤ ‖μ‖ := norm_nonneg μ
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖μ‖ ^ m < 1 := pow_lt_one₀ hnonneg hlt hm.ne'
    linarith
  · have : 1 < ‖μ‖ ^ m := one_lt_pow₀ hgt hm.ne'
    linarith

/-- At `n = 9`, `T9` fixes `delta`, is NOT of finite order (`T9^30 ≠ 1`), and `(T9^30 - 1)` is a
nontrivial Jordan translation into `span(delta)` (`(T9^30 - 1)^2 = 0`). -/
theorem T9_jordan_translation :
    wordMat (cartanMat 9) [0, 1, 2, 3, 4, 5, 6, 7, 8] = T9 ∧
    T9 *ᵥ delta = delta ∧
    T9 ^ 30 ≠ 1 ∧
    (T9 ^ 30 - 1) ^ 2 = 0 ∧
    (∀ j : Fin 9, ∃ c : ℤ, (fun i => (T9 ^ 30 - (1 : Matrix (Fin 9) (Fin 9) ℤ)) i j) = c • delta) := by
  refine ⟨T9_eq_word, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro j
  fin_cases j
  · exact ⟨-2, by decide +kernel⟩
  · exact ⟨-3, by decide +kernel⟩
  · exact ⟨-2, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩

theorem T9_not_finite_order : ∀ k : ℕ, 1 ≤ k → T9 ^ k ≠ 1 := by
  set Nmat : Matrix (Fin 9) (Fin 9) ℤ := T9 ^ 30 - 1
  have hT30 : T9 ^ 30 = 1 + Nmat := by dsimp [Nmat]; abel
  have hNsq : Nmat ^ 2 = 0 := (T9_jordan_translation).2.2.2.1
  have hNne : Nmat ≠ 0 := by
    intro h
    have : T9 ^ 30 = 1 := by rw [hT30, h, add_zero]
    exact (T9_jordan_translation).2.2.1 this
  have hpow30 : ∀ m : ℕ, T9 ^ (30 * m) = 1 + (m : ℤ) • Nmat := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [mul_add, mul_one, pow_add, ih, hT30]
      have hcomm : (1 + (m : ℤ) • Nmat) * (1 + Nmat) =
          1 + ((m : ℤ) + 1) • Nmat + (m : ℤ) • (Nmat ^ 2) := by
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, sq]
        rw [add_smul, one_smul]
        abel
      rw [hcomm, hNsq, smul_zero, add_zero]
      push_cast; rfl
  intro k hk hTk
  have hk30 : T9 ^ (30 * k) = 1 := by
    rw [mul_comm, pow_mul, hTk, one_pow]
  rw [hpow30] at hk30
  have h0 : (k : ℤ) • Nmat = 0 := by
    calc (k : ℤ) • Nmat = (1 + (k : ℤ) • Nmat) - 1 := by abel
      _ = 1 - 1 := by rw [hk30]
      _ = 0 := sub_self 1
  have hentry : ∃ i j, Nmat i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hNne (Matrix.ext h)
  obtain ⟨i, j, hij⟩ := hentry
  have hij0 := congrFun (congrFun h0 i) j
  simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij0
  have hk0 : (k : ℤ) = 0 := (mul_eq_zero.mp hij0).resolve_right hij
  omega

private lemma P_cubic_real_eval {n : ℕ} (hn : n ∈ [9, 10, 11, 12, 13, 14, 15, 16]) (x : ℝ) :
    (x - 1) * ((P n).map (Int.castRingHom ℝ)).eval x =
      x ^ (n - 2) * (x ^ 3 - x - 1) + (x ^ 3 + x ^ 2 - 1) := by
  have hid := congrArg (Polynomial.eval x ∘ Polynomial.map (Int.castRingHom ℝ))
    (Pn_cubic_identity n hn)
  simpa [Function.comp_def, Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] using hid

/-- For `n ∈ {10, 11, 12}`, any real root `ρ` of `P n` has `ρ ≠ 0` and `ρ ≠ 1`, and its
reciprocal `ρ⁻¹` is also a root (`T_n` has a real pair `(ρ_n, 1/ρ_n)`). -/
theorem Pn_palindromic_root {n : ℕ} (hn : n ∈ [10, 11, 12]) {ρ : ℝ}
    (hroot : ((P n).map (Int.castRingHom ℝ)).eval ρ = 0) :
    ρ ≠ 0 ∧ ρ ≠ 1 ∧ ((P n).map (Int.castRingHom ℝ)).eval ρ⁻¹ = 0 := by
  have hn' : n ∈ [9, 10, 11, 12, 13, 14, 15, 16] := by
    rcases List.mem_cons.mp hn with rfl | hn
    · simp
    rcases List.mem_cons.mp hn with rfl | hn
    · simp
    rcases List.mem_cons.mp hn with rfl | hn
    · simp
    exact absurd hn List.not_mem_nil
  have hc0 : coeffP n 0 = 1 := by simp [coeffP]
  have hρ0 : ρ ≠ 0 := by
    intro h0
    subst h0
    have hev0 : ((P n).map (Int.castRingHom ℝ)).eval 0 = 1 := by
      rcases List.mem_cons.mp hn with rfl | hn
      · simp [P, Finset.sum_range_succ, coeffP]
      rcases List.mem_cons.mp hn with rfl | hn
      · simp [P, Finset.sum_range_succ, coeffP]
      rcases List.mem_cons.mp hn with rfl | hn
      · simp [P, Finset.sum_range_succ, coeffP]
      exact absurd hn List.not_mem_nil
    linarith
  have hρ1 : ρ ≠ 1 := by
    intro h1
    subst h1
    have hev1 : ((P n).map (Int.castRingHom ℝ)).eval 1 ≠ 0 := by
      rcases List.mem_cons.mp hn with rfl | hn
      · simp [P, Finset.sum_range_succ, coeffP] <;> norm_num
      rcases List.mem_cons.mp hn with rfl | hn
      · simp [P, Finset.sum_range_succ, coeffP] <;> norm_num
      rcases List.mem_cons.mp hn with rfl | hn
      · simp [P, Finset.sum_range_succ, coeffP] <;> norm_num
      exact absurd hn List.not_mem_nil
    exact hev1 hroot
  have hcub := P_cubic_real_eval hn' ρ
  rw [hroot, mul_zero] at hcub
  have hcub_inv : (ρ⁻¹) ^ (n - 2) * ((ρ⁻¹) ^ 3 - ρ⁻¹ - 1) + ((ρ⁻¹) ^ 3 + (ρ⁻¹) ^ 2 - 1) = 0 := by
    have hn2 : 2 ≤ n := by
      rcases List.mem_cons.mp hn with rfl | hn
      · omega
      rcases List.mem_cons.mp hn with rfl | hn
      · omega
      rcases List.mem_cons.mp hn with rfl | hn
      · omega
      exact absurd hn List.not_mem_nil
    have hpow : ρ ^ (n + 1) = ρ ^ (n - 2) * ρ ^ 3 := by
      rw [← pow_add]; congr 1; omega
    have hmul : ρ ^ (n + 1) *
        ((ρ⁻¹) ^ (n - 2) * ((ρ⁻¹) ^ 3 - ρ⁻¹ - 1) + ((ρ⁻¹) ^ 3 + (ρ⁻¹) ^ 2 - 1)) =
        -(ρ ^ (n - 2) * (ρ ^ 3 - ρ - 1) + (ρ ^ 3 + ρ ^ 2 - 1)) := by
      simp only [inv_pow]
      rw [hpow]
      have hne1 : ρ ^ (n - 2) ≠ 0 := pow_ne_zero (n - 2) hρ0
      field_simp [hρ0, hne1]
      ring
    have hρpow : ρ ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hρ0
    have hrhs : -(ρ ^ (n - 2) * (ρ ^ 3 - ρ - 1) + (ρ ^ 3 + ρ ^ 2 - 1)) = 0 := by
      rw [← hcub, neg_zero]
    rw [hrhs] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hρpow
  have hcub2 := P_cubic_real_eval hn' ρ⁻¹
  rw [hcub_inv] at hcub2
  have hinv1 : ρ⁻¹ - 1 ≠ 0 := by
    intro h
    have : ρ⁻¹ = 1 := sub_eq_zero.mp h
    have : ρ = 1 := inv_eq_one.mp this
    exact hρ1 this
  exact ⟨hρ0, hρ1, (mul_eq_zero.mp hcub2).resolve_left hinv1⟩

theorem P11_root_gt_one :
    ∃ ρ ∈ Set.Icc (6 / 5 : ℝ) (13 / 10),
      ((P 11).map (Int.castRingHom ℝ)).eval ρ = 0 := by
  let f : ℝ → ℝ := fun x => ((P 11).map (Int.castRingHom ℝ)).eval x
  have hcont : ContinuousOn f (Set.Icc (6 / 5) (13 / 10)) :=
    ((P 11).map (Int.castRingHom ℝ)).continuous.continuousOn
  have hlo : f (6 / 5) ≤ 0 := by
    have h := P_cubic_real_eval (n := 11) (by simp) (6 / 5)
    dsimp [f]
    nlinarith
  have hhi : 0 ≤ f (13 / 10) := by
    have h := P_cubic_real_eval (n := 11) (by simp) (13 / 10)
    dsimp [f]
    nlinarith
  exact intermediate_value_Icc (by norm_num) hcont ⟨hlo, hhi⟩

theorem P12_root_gt_one :
    ∃ ρ ∈ Set.Icc (6 / 5 : ℝ) (13 / 10),
      ((P 12).map (Int.castRingHom ℝ)).eval ρ = 0 := by
  let f : ℝ → ℝ := fun x => ((P 12).map (Int.castRingHom ℝ)).eval x
  have hcont : ContinuousOn f (Set.Icc (6 / 5) (13 / 10)) :=
    ((P 12).map (Int.castRingHom ℝ)).continuous.continuousOn
  have hlo : f (6 / 5) ≤ 0 := by
    have h := P_cubic_real_eval (n := 12) (by simp) (6 / 5)
    dsimp [f]
    nlinarith
  have hhi : 0 ≤ f (13 / 10) := by
    have h := P_cubic_real_eval (n := 12) (by simp) (13 / 10)
    dsimp [f]
    nlinarith
  exact intermediate_value_Icc (by norm_num) hcont ⟨hlo, hhi⟩

/-- **Unified theorem (`rotation, translation, boost`):**
1. Below nine (`n = 6, 7, 8`): `det (cartanMat n) = 9 - n > 0`, the form is positive definite,
   and `T_n` is a finite-order rotation (`T6^12 = 1`, `T7^18 = 1`, `T8^30 = 1`).
2. At nine (`n = 9`): `det (cartanMat 9) = 0`, the kernel is `span(delta)`, and `T9` fixes `delta`
   with `(T9^30 - 1)^2 = 0` and `T9^k ≠ 1` for all `k ≥ 1` (a pure Jordan translation).
3. Above nine (`n = 10, 11, 12`): `det (cartanMat n) = 9 - n < 0`, signature is `(n - 1, 1)`, and
   `T_n.charpoly = P n` has a reciprocal real boost pair `(ρ_n, ρ_n⁻¹)` with `ρ_n > 1`. -/
theorem rotation_translation_boost :
    -- Determinants
    ((cartanMat 6).det = 3 ∧ (cartanMat 7).det = 2 ∧ (cartanMat 8).det = 1 ∧
     (cartanMat 9).det = 0 ∧ (cartanMat 10).det = -1 ∧ (cartanMat 11).det = -2 ∧
     (cartanMat 12).det = -3) ∧
    -- Rotation regime (n = 6, 7, 8)
    ((∀ v : Fin 6 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (cartanMat 6 *ᵥ v)) ∧ T6 ^ 12 = 1 ∧
     (∀ v : Fin 7 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (cartanMat 7 *ᵥ v)) ∧ T7 ^ 18 = 1 ∧
     (∀ v : Fin 8 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (cartanMat 8 *ᵥ v)) ∧ T8 ^ 30 = 1) ∧
    -- Translation regime (n = 9)
    ((∀ v : Fin 9 → ℤ, cartanMat 9 *ᵥ v = 0 ↔ ∃ k : ℤ, v = k • delta) ∧
     T9 *ᵥ delta = delta ∧ (T9 ^ 30 - 1) ^ 2 = 0 ∧ ∀ k : ℕ, 1 ≤ k → T9 ^ k ≠ 1) ∧
    -- Boost regime (n = 10, 11, 12)
    (Physics.Stack.OneCubicAboveTheStack.T10.charpoly = P 10 ∧ T11.charpoly = P 11 ∧ T12.charpoly = P 12 ∧
     (∃ ρ > (1 : ℝ), ((P 10).map (Int.castRingHom ℝ)).eval ρ = 0 ∧
       ((P 10).map (Int.castRingHom ℝ)).eval ρ⁻¹ = 0) ∧
     (∃ ρ > (1 : ℝ), ((P 11).map (Int.castRingHom ℝ)).eval ρ = 0 ∧
       ((P 11).map (Int.castRingHom ℝ)).eval ρ⁻¹ = 0) ∧
     (∃ ρ > (1 : ℝ), ((P 12).map (Int.castRingHom ℝ)).eval ρ = 0 ∧
       ((P 12).map (Int.castRingHom ℝ)).eval ρ⁻¹ = 0)) := by
  refine ⟨det_nine_minus_n,
    ⟨C6_pos_def, T6_order_12.1, C7_pos_def, T7_order_18.1, C8_pos_def, T8_order_30.1⟩,
    ⟨fun v => (C9_kernel_and_semidef v).1, (T9_jordan_translation).2.1,
      (T9_jordan_translation).2.2.2.1, T9_not_finite_order⟩,
    ⟨T10_charpoly, T11_charpoly, T12_charpoly, ?_, ?_, ?_⟩⟩
  · obtain ⟨ρ, hmem, hroot⟩ := lehmer_root_exists
    have hgt : 1 < ρ := by linarith [hmem.1]
    exact ⟨ρ, hgt, hroot, (Pn_palindromic_root (n := 10) (by simp) hroot).2.2⟩
  · obtain ⟨ρ, hmem, hroot⟩ := P11_root_gt_one
    have hgt : 1 < ρ := by linarith [hmem.1]
    exact ⟨ρ, hgt, hroot, (Pn_palindromic_root (n := 11) (by simp) hroot).2.2⟩
  · obtain ⟨ρ, hmem, hroot⟩ := P12_root_gt_one
    have hgt : 1 < ρ := by linarith [hmem.1]
    exact ⟨ρ, hgt, hroot, (Pn_palindromic_root (n := 12) (by simp) hroot).2.2⟩

end Physics.Stack.TheSeriesTurnsAtNine

#print axioms Physics.Stack.TheSeriesTurnsAtNine.cartanMat_8_eq_E8
#print axioms Physics.Stack.TheSeriesTurnsAtNine.cartanMat_9_eq_C9
#print axioms Physics.Stack.TheSeriesTurnsAtNine.cartanMat_10_eq_C10
#print axioms Physics.Stack.TheSeriesTurnsAtNine.C6_det
#print axioms Physics.Stack.TheSeriesTurnsAtNine.C7_det
#print axioms Physics.Stack.TheSeriesTurnsAtNine.C8_det
#print axioms Physics.Stack.TheSeriesTurnsAtNine.C9_det_eq
#print axioms Physics.Stack.TheSeriesTurnsAtNine.C10_det_eq
#print axioms Physics.Stack.TheSeriesTurnsAtNine.C11_det
#print axioms Physics.Stack.TheSeriesTurnsAtNine.C12_det
#print axioms Physics.Stack.TheSeriesTurnsAtNine.det_nine_minus_n
#print axioms Physics.Stack.TheSeriesTurnsAtNine.C6_pos_def
#print axioms Physics.Stack.TheSeriesTurnsAtNine.C7_pos_def
#print axioms Physics.Stack.TheSeriesTurnsAtNine.C8_pos_def
#print axioms Physics.Stack.TheSeriesTurnsAtNine.C9_kernel_and_semidef
#print axioms Physics.Stack.TheSeriesTurnsAtNine.C10_signature
#print axioms Physics.Stack.TheSeriesTurnsAtNine.C11_signature
#print axioms Physics.Stack.TheSeriesTurnsAtNine.C12_signature
#print axioms Physics.Stack.TheSeriesTurnsAtNine.T6_order_12
#print axioms Physics.Stack.TheSeriesTurnsAtNine.T7_order_18
#print axioms Physics.Stack.TheSeriesTurnsAtNine.T8_order_30
#print axioms Physics.Stack.TheSeriesTurnsAtNine.eigenvalue_unit_circle_of_pow_one
#print axioms Physics.Stack.TheSeriesTurnsAtNine.T9_jordan_translation
#print axioms Physics.Stack.TheSeriesTurnsAtNine.T9_not_finite_order
#print axioms Physics.Stack.TheSeriesTurnsAtNine.Pn_palindromic_root
#print axioms Physics.Stack.TheSeriesTurnsAtNine.P11_root_gt_one
#print axioms Physics.Stack.TheSeriesTurnsAtNine.P12_root_gt_one
#print axioms Physics.Stack.TheSeriesTurnsAtNine.rotation_translation_boost
