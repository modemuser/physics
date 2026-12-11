import Mathlib
import Physics.Stack.TheSeriesTurnsAtNine

/-!
# The series turns at nine — one statement (`J2 SeriesTurnsAtNineOneStatement`)

**Records:** CRY-1437
**Shows:**
- Proves the main results (boost_10, boost_11, boost_12, series_turns_at_nine_one_statement) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.SeriesTurnsAtNineOneStatement

open Matrix Polynomial
open Physics.Stack.Nine (delta)
open Physics.Stack.OneCubicAboveTheStack (cartanMat P T9 T10 T11 T12 lehmer_root_exists)
open Physics.Stack.TheSeriesTurnsAtNine

/-- The three regimes of the `E_n` Cartan diagram (`n = 6..12`) classified by `9 - n : ℤ`,
tying signature directly to Coxeter dynamics for each `n`. -/
def seriesRegimeStatement (n : ℕ) : Prop :=
  (cartanMat n).det = 9 - (n : ℤ) ∧
  (0 < (9 : ℤ) - n →
    (0 < (cartanMat n).det) ∧
    (∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (cartanMat n *ᵥ v)) ∧
    ((n = 6 ∧ T6 ^ 12 = 1 ∧ T6 ^ 6 ≠ 1 ∧ T6ᵀ * cartanMat 6 * T6 = cartanMat 6) ∨
     (n = 7 ∧ T7 ^ 18 = 1 ∧ T7 ^ 9 ≠ 1 ∧ T7ᵀ * cartanMat 7 * T7 = cartanMat 7) ∨
     (n = 8 ∧ T8 ^ 30 = 1 ∧ T8 ^ 15 ≠ 1 ∧ T8ᵀ * cartanMat 8 * T8 = cartanMat 8))) ∧
  ((9 : ℤ) - n = 0 →
    (cartanMat n).det = 0 ∧
    (∀ v : Fin 9 → ℤ, cartanMat 9 *ᵥ v = 0 ↔ ∃ k : ℤ, v = k • delta) ∧
    (∀ v : Fin 9 → ℤ, 0 ≤ v ⬝ᵥ (cartanMat 9 *ᵥ v)) ∧
    T9 *ᵥ delta = delta ∧ (T9 ^ 30 - 1) ^ 2 = 0 ∧ ∀ k : ℕ, 1 ≤ k → T9 ^ k ≠ 1) ∧
  ((9 : ℤ) - n < 0 →
    ((cartanMat n).det < 0) ∧
    (∃ v : Fin n → ℤ, v ⬝ᵥ (cartanMat n *ᵥ v) < 0) ∧
    (n = 10 ∨ n = 11 ∨ n = 12) ∧
    ((n = 10 → T10.charpoly = P 10 ∧ ∃ ρ > (1 : ℝ),
        ((P 10).map (Int.castRingHom ℝ)).eval ρ = 0 ∧
        ((P 10).map (Int.castRingHom ℝ)).eval ρ⁻¹ = 0) ∧
     (n = 11 → T11.charpoly = P 11 ∧ ∃ ρ > (1 : ℝ),
        ((P 11).map (Int.castRingHom ℝ)).eval ρ = 0 ∧
        ((P 11).map (Int.castRingHom ℝ)).eval ρ⁻¹ = 0) ∧
     (n = 12 → T12.charpoly = P 12 ∧ ∃ ρ > (1 : ℝ),
        ((P 12).map (Int.castRingHom ℝ)).eval ρ = 0 ∧
        ((P 12).map (Int.castRingHom ℝ)).eval ρ⁻¹ = 0)))

private theorem boost_10 :
    T10.charpoly = P 10 ∧ ∃ ρ > (1 : ℝ),
      ((P 10).map (Int.castRingHom ℝ)).eval ρ = 0 ∧
      ((P 10).map (Int.castRingHom ℝ)).eval ρ⁻¹ = 0 := by
  obtain ⟨ρ, hmem, hroot⟩ := lehmer_root_exists
  exact ⟨rotation_translation_boost.2.2.2.1, ρ, by linarith [hmem.1], hroot,
    (Pn_palindromic_root (n := 10) (by simp) hroot).2.2⟩

private theorem boost_11 :
    T11.charpoly = P 11 ∧ ∃ ρ > (1 : ℝ),
      ((P 11).map (Int.castRingHom ℝ)).eval ρ = 0 ∧
      ((P 11).map (Int.castRingHom ℝ)).eval ρ⁻¹ = 0 := by
  obtain ⟨ρ, hmem, hroot⟩ := P11_root_gt_one
  exact ⟨rotation_translation_boost.2.2.2.2.1, ρ, by linarith [hmem.1], hroot,
    (Pn_palindromic_root (n := 11) (by simp) hroot).2.2⟩

private theorem boost_12 :
    T12.charpoly = P 12 ∧ ∃ ρ > (1 : ℝ),
      ((P 12).map (Int.castRingHom ℝ)).eval ρ = 0 ∧
      ((P 12).map (Int.castRingHom ℝ)).eval ρ⁻¹ = 0 := by
  obtain ⟨ρ, hmem, hroot⟩ := P12_root_gt_one
  exact ⟨rotation_translation_boost.2.2.2.2.2.1, ρ, by linarith [hmem.1], hroot,
    (Pn_palindromic_root (n := 12) (by simp) hroot).2.2⟩

/-- **J2 Single Unified Theorem:** for every `n ∈ [6, 7, 8, 9, 10, 11, 12]`, `det (cartanMat n) = 9 - n`,
and the Cartan form signature matches the Coxeter orbit dynamics uniquely according to `sign (9 - n)`.
Also attaches explicit `(9,1)`, `(10,1)`, `(11,1)` congruence signatures from `C10_signature..C12_signature`. -/
theorem series_turns_at_nine_one_statement :
    (∀ n ∈ [6, 7, 8, 9, 10, 11, 12], seriesRegimeStatement n) ∧
    (Physics.Stack.Nine.T10.det ≠ 0 ∧ Physics.Stack.Nine.N10 9 < 0 ∧
     U11.det ≠ 0 ∧ D11 10 < 0 ∧
     U12.det ≠ 0 ∧ D12 11 < 0) := by
  refine ⟨?_, ⟨C10_signature.2.2.1, C10_signature.2.1, C11_signature.2.2.1, C11_signature.2.1,
    C12_signature.2.2.1, C12_signature.2.1⟩⟩
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨C6_det, fun _ => ⟨by rw [C6_det]; norm_num, C6_pos_def, Or.inl ⟨rfl, T6_order_12⟩⟩,
      fun h => by omega, fun h => by omega⟩
  · refine ⟨C7_det, fun _ => ⟨by rw [C7_det]; norm_num, C7_pos_def, Or.inr (Or.inl ⟨rfl, T7_order_18⟩)⟩,
      fun h => by omega, fun h => by omega⟩
  · refine ⟨C8_det, fun _ => ⟨by rw [C8_det]; norm_num, C8_pos_def, Or.inr (Or.inr ⟨rfl, T8_order_30⟩)⟩,
      fun h => by omega, fun h => by omega⟩
  · refine ⟨C9_det_eq, fun h => by omega,
      fun _ => ⟨C9_det_eq, fun v => (C9_kernel_and_semidef v).1, fun v => (C9_kernel_and_semidef v).2.1,
        (T9_jordan_translation).2.1, (T9_jordan_translation).2.2.2.1, T9_not_finite_order⟩,
      fun h => by omega⟩
  · refine ⟨C10_det_eq, fun h => by omega, fun h => by omega,
      fun _ => ⟨by rw [C10_det_eq]; norm_num, C10_signature.2.2.2.2, Or.inl rfl, fun _ => boost_10,
        fun h => by omega, fun h => by omega⟩⟩
  · refine ⟨C11_det, fun h => by omega, fun h => by omega,
      fun _ => ⟨by rw [C11_det]; norm_num, C11_signature.2.2.2.2, Or.inr (Or.inl rfl), fun h => by omega,
        fun _ => boost_11, fun h => by omega⟩⟩
  · refine ⟨C12_det, fun h => by omega, fun h => by omega,
      fun _ => ⟨by rw [C12_det]; norm_num, C12_signature.2.2.2.2, Or.inr (Or.inr rfl), fun h => by omega,
        fun h => by omega, fun _ => boost_12⟩⟩

end Physics.Stack.SeriesTurnsAtNineOneStatement

#print axioms Physics.Stack.SeriesTurnsAtNineOneStatement.series_turns_at_nine_one_statement
