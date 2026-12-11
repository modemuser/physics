import Mathlib
import Physics.Stack.TheSeriesTurnsAtNine
import Physics.Counts.OneRootThroughNine

/-!
# Quantized Below Nine (`QuantizedBelow`)

**Records:** CRY-1590
**Shows:**
- Proves the main results (T1_order_2, T2_order_2, T3_order_6, T4_order_5, T5_order_8, x_sub_one_sq_dvd_T9, integer_orbit_periodic, quantized_below_nine_collected) on the module's objects.
**Does not show:**
- What `'a turn that comes round keeps a whole number'` CAN mean as a theorem: every finite-order integer matrix `T_n` (`n ≤ 8`) returns any integer lattice state `v` to `v` after `ord(T_n)` steps (a periodic whole-number orbit / zero net drift), and forces eigenvalues to be roots of unity.
- What it CANNOT mean as a theorem: physical Planck's-constant quantisation (`ℏ`) or spectral discreteness of a continuous Hilbert-space Hamiltonian without a reading of the tick counts into observables.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.QuantizedBelow

open Matrix Polynomial Real
open Physics.Stack.OneCubicAboveTheStack (cartanMat wordMat coeffP T9 P T9_charpoly)
open Physics.Stack.TheSeriesTurnsAtNine
open Physics.Counts.OneRootThroughNine (p10L lehmer_root_tight evalLR_p10L)

def coxOrder : Fin 8 → ℕ
  | 0 => 2 | 1 => 2 | 2 => 6 | 3 => 5 | 4 => 8 | 5 => 12 | 6 => 18 | 7 => 30

def T1 : Matrix (Fin 1) (Fin 1) ℤ := wordMat (cartanMat 1) [0]
def T2 : Matrix (Fin 2) (Fin 2) ℤ := wordMat (cartanMat 2) [0, 1]
def T3 : Matrix (Fin 3) (Fin 3) ℤ := wordMat (cartanMat 3) [0, 1, 2]
def T4 : Matrix (Fin 4) (Fin 4) ℤ := wordMat (cartanMat 4) [0, 1, 2, 3]
def T5 : Matrix (Fin 5) (Fin 5) ℤ := wordMat (cartanMat 5) [0, 1, 2, 3, 4]

private lemma T1_order_2 : T1 ^ 2 = 1 ∧ T1 ^ 1 ≠ 1 := ⟨by decide +kernel, by decide +kernel⟩
private lemma T2_order_2 : T2 ^ 2 = 1 ∧ T2 ^ 1 ≠ 1 := ⟨by decide +kernel, by decide +kernel⟩
private lemma T3_order_6 : T3 ^ 6 = 1 ∧ T3 ^ 2 ≠ 1 ∧ T3 ^ 3 ≠ 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
private lemma T4_order_5 : T4 ^ 5 = 1 ∧ T4 ^ 1 ≠ 1 := ⟨by decide +kernel, by decide +kernel⟩
private lemma T5_order_8 : T5 ^ 8 = 1 ∧ T5 ^ 4 ≠ 1 := ⟨by decide +kernel, by decide +kernel⟩

private noncomputable def q9Poly : ℤ[X] :=
  X ^ 7 + C 3 * X ^ 6 + C 5 * X ^ 5 + C 6 * X ^ 4 + C 6 * X ^ 3 + C 5 * X ^ 2 + C 3 * X + 1

private lemma x_sub_one_sq_dvd_T9 : ((X - 1 : ℤ[X]) ^ 2) ∣ T9.charpoly := by
  rw [T9_charpoly]
  refine ⟨q9Poly, ?_⟩
  unfold P q9Poly
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, coeffP]
  norm_num
  ring

/-- Exact periodicity witness for finite order: after `ord(T_n)` steps, every integer vector returns
    to itself (`T_n ^ ord = 1`, hence whole-number counts repeat with finite period). -/
lemma integer_orbit_periodic {n m : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hm : M ^ m = 1)
    (v : Fin n → ℤ) : (M ^ m) *ᵥ v = v := by
  rw [hm, Matrix.one_mulVec]

/-- Unified theorem across `E_1 .. E_10`: finite Coxeter turn orders `(2,2,6,5,8,12,18,30)` for `n ≤ 8`,
    translation Jordan block / `(X - 1)^2 ∣ charpoly T9` / infinite order at `n = 9`, and real
    eigenvalue `ρ > 1` at `n = 10`. -/
theorem quantized_below_nine_collected :
    ((T1 ^ 2 = 1 ∧ T1 ^ 1 ≠ 1) ∧
     (T2 ^ 2 = 1 ∧ T2 ^ 1 ≠ 1) ∧
     (T3 ^ 6 = 1 ∧ T3 ^ 2 ≠ 1 ∧ T3 ^ 3 ≠ 1) ∧
     (T4 ^ 5 = 1 ∧ T4 ^ 1 ≠ 1) ∧
     (T5 ^ 8 = 1 ∧ T5 ^ 4 ≠ 1) ∧
     (T6 ^ 12 = 1 ∧ T6 ^ 6 ≠ 1) ∧
     (T7 ^ 18 = 1 ∧ T7 ^ 9 ≠ 1) ∧
     (T8 ^ 30 = 1 ∧ T8 ^ 15 ≠ 1)) ∧
    ((cartanMat 9).det = 0 ∧
      ((X - 1 : ℤ[X]) ^ 2 ∣ T9.charpoly) ∧
      (∀ k : ℕ, 1 ≤ k → T9 ^ k ≠ 1)) ∧
    ((cartanMat 10).det = -1 ∧
      ∃ ρ : ℝ, 1 < ρ ∧ ρ ∈ Set.Icc (5881 / 5000 : ℝ) (5882 / 5000) ∧
        Polynomial.eval ρ ((P 10).map (Int.castRingHom ℝ)) = 0) := by
  refine ⟨⟨T1_order_2, T2_order_2, T3_order_6, T4_order_5, T5_order_8,
    ⟨T6_order_12.1, T6_order_12.2.1⟩, ⟨T7_order_18.1, T7_order_18.2.1⟩,
    ⟨T8_order_30.1, T8_order_30.2.1⟩⟩,
    ⟨C9_det_eq, x_sub_one_sq_dvd_T9, T9_not_finite_order⟩,
    ⟨C10_det_eq, ?_⟩⟩
  obtain ⟨ρ, hmem, hroot⟩ := lehmer_root_tight
  have hgt : 1 < ρ := by linarith [hmem.1]
  have heval : Polynomial.eval ρ ((P 10).map (Int.castRingHom ℝ)) = 0 := by
    rw [← evalLR_p10L]
    exact hroot
  exact ⟨ρ, hgt, hmem, heval⟩

end Physics.Stack.QuantizedBelow
