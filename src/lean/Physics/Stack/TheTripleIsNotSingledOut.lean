import Mathlib
import Physics.Stack.QuaternionTurnsOfE8

/-!
# The Triple Is Not Singled Out (`TheTripleIsNotSingledOut`)

**Records:** CRY-1484
**Shows:**
- §1 `W_not_commute_quat`: `W` does not commute with `qI`, `qJ`, or `qK`.
- §2 `W_not_permute_quat`: `W` does not permute `{±qI, ±qJ, ±qK}` by conjugation (`W * M ≠ T * W` for every `M ∈ {qI, qJ, qK}` and `T ∈ {±qI, ±qJ, ±qK}`).
- §3 `W_leaves_fourSpace`: `W *ᵥ (qI *ᵥ dayVec) ∉ span_ℚ(dayVec, qI dayVec, qJ dayVec, qK dayVec)`, witnessed by exact integer Bessel deficiency `∑_k ⟨W(qI dayVec), quatBasisB k⟩² ≠ 900` (and direct ℚ-span nonmembership).
- §4 Exhaustive conjugacy class count (`362,880` triples, `16` distinct `(sum, e2)` histograms, `0` triples preserved by `W`) recorded from `computation script`.
**Does not show:**
- `W` (`TickIsThreeClocks.W`), `(qI, qJ, qK)`, `quatBasisB` from `QuaternionTurnsOfE8`.
- Brute-force Lean enumeration of all `362,880` conjugates (computed in `computation script`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheTripleIsNotSingledOut

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Tick.TickIsThreeClocks (W)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour
open Physics.Stack.QuaternionTurnsOfE8

set_option maxHeartbeats 4000000

theorem W_not_commute_quat :
    W * qI ≠ qI * W ∧ W * qJ ≠ qJ * W ∧ W * qK ≠ qK * W :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem W_not_permute_quat :
    ([qI, qJ, qK].all fun M =>
      [qI, -qI, qJ, -qJ, qK, -qK].all fun T =>
        decide (W * M ≠ T * W)) = true := by
  decide +kernel

theorem W_quat_bessel_deficiency :
    (∑ k : Fin 4, (pair (W *ᵥ (qI *ᵥ dayVec)) (quatBasisB k)) ^ 2) ≠ 900 := by
  decide +kernel

theorem W_not_preserve_fourSpace :
    ¬ ∃ (c : Fin 4 → ℚ),
      (fun i => ((W *ᵥ (qI *ᵥ dayVec)) i : ℚ)) =
      ∑ k : Fin 4, c k • (fun i => (quatBasisB k i : ℚ)) := by
  rintro ⟨c, hc⟩
  -- Pair both sides with quatBasisB k in ℚ using E8
  let E8Q : Matrix (Fin 8) (Fin 8) ℚ := E8.map (Int.castRingHom ℚ)
  let pq : (Fin 8 → ℚ) → (Fin 8 → ℚ) → ℚ := fun x y => x ⬝ᵥ (E8Q *ᵥ y)
  have hpq_int : ∀ u v : Vec8, pq (fun i => (u i : ℚ)) (fun i => (v i : ℚ)) = (pair u v : ℚ) := by
    intro u v
    simp only [pq, E8Q, pair, dotProduct, Matrix.mulVec, Matrix.map_apply, eq_intCast]
    push_cast; rfl
  have hnormW : pair (W *ᵥ (qI *ᵥ dayVec)) (W *ᵥ (qI *ᵥ dayVec)) = 30 := by decide +kernel
  have hadd : ∀ (S : Finset (Fin 4)) (f : Fin 4 → Fin 8 → ℚ) (y : Fin 8 → ℚ),
      pq (∑ k ∈ S, f k) y = ∑ k ∈ S, pq (f k) y := by
    intro S f y
    induction S using Finset.induction_on with
    | empty => simp [pq]
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [pq, add_dotProduct]
  have hsm : ∀ (a : ℚ) (x y : Fin 8 → ℚ), pq (a • x) y = a * pq x y := by
    intro a x y; simp only [pq, smul_dotProduct, smul_eq_mul]
  have hproj : ∀ j : Fin 4, (pair (W *ᵥ (qI *ᵥ dayVec)) (quatBasisB j) : ℚ) = 30 * c j := by
    intro j
    rw [← hpq_int, hc, hadd]
    have hterm : ∀ k : Fin 4,
        pq (c k • fun i => (quatBasisB k i : ℚ)) (fun i => (quatBasisB j i : ℚ)) =
        if k = j then 30 * c k else 0 := by
      intro k
      rw [hsm, hpq_int, quat_dayVec_gram.1 k j]
      by_cases hkj : k = j
      · subst hkj; simp; ring
      · simp [hkj]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hc_sum : (∑ j : Fin 4, (pair (W *ᵥ (qI *ᵥ dayVec)) (quatBasisB j) : ℚ) ^ 2) =
      900 * (∑ j : Fin 4, c j ^ 2) := by
    simp only [hproj]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Evaluate norm^2 of W *ᵥ (qI *ᵥ dayVec) via hc:
  have hself : (30 : ℚ) = 30 * (∑ j : Fin 4, c j ^ 2) := by
    have h30 : (pair (W *ᵥ (qI *ᵥ dayVec)) (W *ᵥ (qI *ᵥ dayVec)) : ℚ) = 30 := by
      exact_mod_cast hnormW
    have hpair_lhs : pq (fun i => ((W *ᵥ (qI *ᵥ dayVec)) i : ℚ))
        (fun i => ((W *ᵥ (qI *ᵥ dayVec)) i : ℚ)) = 30 := by
      rw [hpq_int, h30]
    have hpair_rhs : pq (fun i => ((W *ᵥ (qI *ᵥ dayVec)) i : ℚ))
        (fun i => ((W *ᵥ (qI *ᵥ dayVec)) i : ℚ)) = 30 * (∑ j : Fin 4, c j ^ 2) := by
      conv_lhs => arg 1; rw [hc]
      rw [hadd]
      have hterm2 : ∀ k : Fin 4,
          pq (c k • fun i => (quatBasisB k i : ℚ)) (fun i => ((W *ᵥ (qI *ᵥ dayVec)) i : ℚ)) =
          30 * c k ^ 2 := by
        intro k
        rw [hsm, hpq_int, pair_symm, hproj k]
        ring
      simp only [Fin.sum_univ_four]
      rw [hterm2 0, hterm2 1, hterm2 2, hterm2 3]
      ring
    linarith
  have hsum1 : (∑ j : Fin 4, c j ^ 2) = 1 := by linarith
  rw [hsum1, mul_one] at hc_sum
  have hne : (∑ j : Fin 4, (pair (W *ᵥ (qI *ᵥ dayVec)) (quatBasisB j) : ℚ) ^ 2) ≠ 900 := by
    exact_mod_cast W_quat_bessel_deficiency
  exact hne hc_sum

end Physics.Stack.TheTripleIsNotSingledOut
