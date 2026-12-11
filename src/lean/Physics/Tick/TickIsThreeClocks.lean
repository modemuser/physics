import Mathlib
import Physics.Tick.DayOutFromHub

/-!
# The tick out from the hub as three commuting clocks

**Records:** CRY-1014
**Shows:**
- `sTheta`, `c8`, `W`, `W_eq_sTheta_mul_c8`: `W = s_θ * c_8` where `c_8 = DayOutFromHub.Mc` and `s_θ` is reflection in the highest root `θ = (2, 3, 4, 6, 5, 4, 3, 2)`.
- `W_pow_30`, `W_pow_ne_one`: `W ^ 30 = 1`, and `W ^ k ≠ 1` for `1 ≤ k < 30`.
- `clocks_commute`, `clocks_mul_eq_W`: `W15 := W^15`, `W10 := W^10`, `W6 := W^6` pairwise commute and satisfy `W15 * W10 * W6 = W`.
- `P1_30`, `P2_30`, `P3_30`, `P5_30`: exact integer projections (scaled by `30`) onto the fixed line `ℚ • b` and the moving spaces of `W15`, `W10`, `W6`; they sum to `30 • 1`, are pairwise orthogonal (`Pa * Pb = 0` and `(E8 * Pa)ᵀ = E8 * Pa`), satisfy `Pa * Pa = 30 • Pa`, and have traces `30, 30, 60, 120` (hence.
- `clock_roots_counts`: among the `240` certified E8 roots `ThreeAndFamilies.rl`, `0, 2, 6, 20` roots lie in `im P1_30, im P2_30, im P3_30, im P5_30` respectively.
**Does not show:**
- E8 Cartan matrix and Bourbaki node order (`E8Storeys.E8`, `ThreeAndFamilies.rl`).
- The outward reflection order `DayOutFromHub.outOrder` (`[3, 1, 2, 4, 0, 5, 6, 7, 8]`).
- Derivation of `W = sTheta * c8` as the `8 × 8` linear quotient of `DayOutFromHub.Mc9` modulo `δ`.
- Formal `Module.finrank` identification of dimensions `1, 1, 2, 4` from `P_traces` and `P_idempotent`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TickIsThreeClocks

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.DayOutFromHub (Mc betaC)

/-- Highest root `θ = (2, 3, 4, 6, 5, 4, 3, 2)` in Bourbaki simple-root coordinates. -/
def theta : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]

/-- Reflection matrix `s_θ` in `θ` (`v ↦ v - ⟨v, θ⟩ θ`). -/
def sTheta : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - theta i * (E8 *ᵥ theta) j

/-- The E8 turn out from the hub (`4, 2, 3, 5, 1, 6, 7, 8`). -/
abbrev c8 : Matrix (Fin 8) (Fin 8) ℤ := Mc

/-- The E8 linear part `W = s_θ * c_8` of the outward tick. -/
def W : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, -1, -2, 1, 1, 0, 0, 0;
     0, -3, -2, 2, 1, 0, 0, 0;
     1, -3, -4, 3, 1, 0, 0, 0;
     0, -5, -5, 5, 1, 0, 0, 0;
     0, -4, -4, 4, 0, 1, 0, 0;
     0, -3, -3, 3, 0, 0, 1, 0;
     0, -2, -2, 2, 0, 0, 0, 1;
     0, -1, -1, 1, 0, 0, 0, 0]

theorem W_eq_sTheta_mul_c8 : W = sTheta * c8 := by
  decide +kernel

/-- The day vector `b = DayOutFromHub.betaC = (-3, -6, -8, -15, -10, -6, -3, -1)`. -/
abbrev b : Fin 8 → ℤ := betaC

theorem pair_b_b : pair b b = 30 := by
  decide

theorem W_fixes_b : W *ᵥ b = b := by
  decide +kernel

/-- Precomputed powers of `W` for fast kernel verification. -/
def W2 : Matrix (Fin 8) (Fin 8) ℤ := W * W
def W3 : Matrix (Fin 8) (Fin 8) ℤ := W2 * W
def W5 : Matrix (Fin 8) (Fin 8) ℤ := W3 * W2
def W6 : Matrix (Fin 8) (Fin 8) ℤ := W5 * W
def W10 : Matrix (Fin 8) (Fin 8) ℤ := W5 * W5
def W12 : Matrix (Fin 8) (Fin 8) ℤ := W6 * W6
def W15 : Matrix (Fin 8) (Fin 8) ℤ := W10 * W5
def W18 : Matrix (Fin 8) (Fin 8) ℤ := W12 * W6
def W20 : Matrix (Fin 8) (Fin 8) ℤ := W10 * W10
def W24 : Matrix (Fin 8) (Fin 8) ℤ := W12 * W12

theorem W_pow_6 : W ^ 6 = W6 := by decide +kernel
theorem W_pow_10 : W ^ 10 = W10 := by decide +kernel
theorem W_pow_12 : W ^ 12 = W12 := by decide +kernel
theorem W_pow_15 : W ^ 15 = W15 := by decide +kernel
theorem W_pow_18 : W ^ 18 = W18 := by decide +kernel
theorem W_pow_20 : W ^ 20 = W20 := by decide +kernel
theorem W_pow_24 : W ^ 24 = W24 := by decide +kernel

theorem W_pow_30 : W ^ 30 = 1 := by
  have h : W ^ 30 = W15 * W15 := by
    rw [show (30 : ℕ) = 15 + 15 from rfl, pow_add, W_pow_15]
  rw [h]
  decide +kernel

theorem W_pow_ne_one : ∀ k : ℕ, 1 ≤ k → k < 30 → W ^ k ≠ 1 := by
  intro k hk1 hk30
  interval_cases k <;> decide +kernel

theorem W15_sq : W15 * W15 = 1 := by decide +kernel
theorem W10_cube : W10 * W10 * W10 = 1 := by decide +kernel
theorem W6_fifth : W6 * W6 * W6 * W6 * W6 = 1 := by decide +kernel

theorem clocks_commute :
    W15 * W10 = W10 * W15 ∧ W15 * W6 = W6 * W15 ∧ W10 * W6 = W6 * W10 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem clocks_mul_eq_W : W15 * W10 * W6 = W := by
  decide +kernel

/-! ## §2 Scaled orthogonal projections `P1_30`, `P2_30`, `P3_30`, `P5_30` -/

/-- `30` times the orthogonal projection onto the fixed line `ℚ • b`. -/
def P1_30 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => b i * (E8 *ᵥ b) j

/-- `30` times the orthogonal projection onto the `2`-clock moving space `V_2 = ker(W^15 + 1)`. -/
def P2_30 : Matrix (Fin 8) (Fin 8) ℤ := 15 • (1 - W15)

/-- `30` times the orthogonal projection onto the `3`-clock moving space `V_3 = ker(1 + W^10 + W^20)`. -/
def P3_30 : Matrix (Fin 8) (Fin 8) ℤ := 10 • (2 • (1 : Matrix (Fin 8) (Fin 8) ℤ) - W10 - W20)

/-- `30` times the orthogonal projection onto the `5`-clock moving space `V_5 = ker(1 + W^6 + W^12 + W^18 + W^24)`. -/
def P5_30 : Matrix (Fin 8) (Fin 8) ℤ := 6 • (4 • (1 : Matrix (Fin 8) (Fin 8) ℤ) - W6 - W12 - W18 - W24)

theorem P_sum_eq_30 : P1_30 + P2_30 + P3_30 + P5_30 = 30 • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide +kernel

theorem P_idempotent :
    P1_30 * P1_30 = 30 • P1_30 ∧
    P2_30 * P2_30 = 30 • P2_30 ∧
    P3_30 * P3_30 = 30 • P3_30 ∧
    P5_30 * P5_30 = 30 • P5_30 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem P_orthogonal :
    P1_30 * P2_30 = 0 ∧ P1_30 * P3_30 = 0 ∧ P1_30 * P5_30 = 0 ∧
    P2_30 * P3_30 = 0 ∧ P2_30 * P5_30 = 0 ∧ P3_30 * P5_30 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem P_symmetric_E8 :
    (E8 * P1_30)ᵀ = E8 * P1_30 ∧
    (E8 * P2_30)ᵀ = E8 * P2_30 ∧
    (E8 * P3_30)ᵀ = E8 * P3_30 ∧
    (E8 * P5_30)ᵀ = E8 * P5_30 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem P_traces :
    P1_30.trace = 30 * 1 ∧
    P2_30.trace = 30 * 1 ∧
    P3_30.trace = 30 * 2 ∧
    P5_30.trace = 30 * 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Root counts inside each clock space (`0, 2, 6, 20` of the `240` E8 roots). -/
theorem clock_roots_counts :
    (rl.filter fun r => decide (P1_30 *ᵥ r = 30 • r)).length = 0 ∧
    (rl.filter fun r => decide (P2_30 *ᵥ r = 30 • r)).length = 2 ∧
    (rl.filter fun r => decide (P3_30 *ᵥ r = 30 • r)).length = 6 ∧
    (rl.filter fun r => decide (P5_30 *ᵥ r = 30 • r)).length = 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma clock_eq_iff_aux (P Q : Matrix (Fin 8) (Fin 8) ℤ) (c : ℤ) (hc : c ≠ 0)
    (hPQ : P - (30 : ℕ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) = c • Q) (v : Fin 8 → ℤ) :
    P *ᵥ v = (30 : ℕ) • v ↔ Q *ᵥ v = 0 := by
  have h30 : (30 : ℕ) • v = ((30 : ℕ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) *ᵥ v := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← sub_eq_zero, h30, ← Matrix.sub_mulVec, hPQ, Matrix.smul_mulVec, smul_eq_zero]
  exact or_iff_right hc

/-- Moving-space characterisation: `v ∈ im P_p` iff `v` is in the `0`-eigenspace of the clock's
cyclotomic polynomial (`1 + W^15`, `1 + W^10 + W^20`, `1 + W^6 + W^12 + W^18 + W^24`). -/
theorem clock_moving_iff (v : Fin 8 → ℤ) :
    (P2_30 *ᵥ v = 30 • v ↔ (1 + W15) *ᵥ v = 0) ∧
    (P3_30 *ᵥ v = 30 • v ↔ (1 + W10 + W20) *ᵥ v = 0) ∧
    (P5_30 *ᵥ v = 30 • v ↔ (1 + W6 + W12 + W18 + W24) *ᵥ v = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact clock_eq_iff_aux P2_30 (1 + W15) (-15) (by decide) (by decide +kernel) v
  · exact clock_eq_iff_aux P3_30 (1 + W10 + W20) (-10) (by decide) (by decide +kernel) v
  · exact clock_eq_iff_aux P5_30 (1 + W6 + W12 + W18 + W24) (-6) (by decide) (by decide +kernel) v

/-! ## §3 `W` fixes `b` and nothing else over `ℚ` -/

private lemma cast_mul_mat (A B : Matrix (Fin 8) (Fin 8) ℤ) :
    (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast := by
  ext i j
  simp [Matrix.mul_apply, Matrix.map_apply]

private lemma cast_mulVec (A : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) :
    (A.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i => (v i : ℚ)) = fun i => ((A *ᵥ v) i : ℚ) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.map_apply]

private lemma W_pow_fix_Q (k : ℕ) (v : Fin 8 → ℚ)
    (hv : (W.map (Int.cast : ℤ → ℚ)) *ᵥ v = v) :
    ((W ^ k).map (Int.cast : ℤ → ℚ)) *ᵥ v = v := by
  induction k with
  | zero =>
    ext i
    simp
  | succ n ih =>
    rw [pow_succ, cast_mul_mat, ← Matrix.mulVec_mulVec, hv, ih]

theorem W_fixed_iff (v : Fin 8 → ℚ) :
    (W.map (Int.cast : ℤ → ℚ)) *ᵥ v = v ↔
      ∃ c : ℚ, v = c • fun i => (b i : ℚ) := by
  constructor
  · intro hv
    have h6 := W_pow_fix_Q 6 v hv
    have h10 := W_pow_fix_Q 10 v hv
    have h12 := W_pow_fix_Q 12 v hv
    have h15 := W_pow_fix_Q 15 v hv
    have h18 := W_pow_fix_Q 18 v hv
    have h20 := W_pow_fix_Q 20 v hv
    have h24 := W_pow_fix_Q 24 v hv
    rw [W_pow_6] at h6
    rw [W_pow_10] at h10
    rw [W_pow_12] at h12
    rw [W_pow_15] at h15
    rw [W_pow_18] at h18
    rw [W_pow_20] at h20
    rw [W_pow_24] at h24
    have hp2 : (P2_30.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0 := by
      have hm : P2_30.map (Int.cast : ℤ → ℚ) = (15 : ℚ) • (1 - W15.map (Int.cast : ℤ → ℚ)) := by
        ext i j
        rw [Matrix.map_apply, P2_30, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply]
        simp [smul_eq_mul]
      rw [hm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, h15, sub_self, smul_zero]
    have hp3 : (P3_30.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0 := by
      have hm : P3_30.map (Int.cast : ℤ → ℚ) =
          (10 : ℚ) • ((2 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) -
            W10.map (Int.cast : ℤ → ℚ) - W20.map (Int.cast : ℤ → ℚ)) := by
        ext i j
        rw [Matrix.map_apply, P3_30, Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.map_apply]
        simp [smul_eq_mul]
      rw [hm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, h10, h20]
      ext i; simp; ring
    have hp5 : (P5_30.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0 := by
      have hm : P5_30.map (Int.cast : ℤ → ℚ) =
          (6 : ℚ) • ((4 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) -
            W6.map (Int.cast : ℤ → ℚ) - W12.map (Int.cast : ℤ → ℚ) -
            W18.map (Int.cast : ℤ → ℚ) - W24.map (Int.cast : ℤ → ℚ)) := by
        ext i j
        rw [Matrix.map_apply, P5_30, Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply,
          Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
          Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
        simp [smul_eq_mul]
      rw [hm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h6, h12, h18, h24]
      ext i; simp; ring
    have hsum : (P1_30.map (Int.cast : ℤ → ℚ)) *ᵥ v = (30 : ℚ) • v := by
      have hm : (P1_30 + P2_30 + P3_30 + P5_30).map (Int.cast : ℤ → ℚ) =
          (30 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
        rw [P_sum_eq_30]
        ext i j
        rw [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.one_apply]
        simp [smul_eq_mul]
      have h0 : (P1_30.map (Int.cast : ℤ → ℚ) + P2_30.map (Int.cast : ℤ → ℚ) +
          P3_30.map (Int.cast : ℤ → ℚ) + P5_30.map (Int.cast : ℤ → ℚ)) *ᵥ v = (30 : ℚ) • v := by
        have hadd : P1_30.map (Int.cast : ℤ → ℚ) + P2_30.map (Int.cast : ℤ → ℚ) +
            P3_30.map (Int.cast : ℤ → ℚ) + P5_30.map (Int.cast : ℤ → ℚ) =
            (P1_30 + P2_30 + P3_30 + P5_30).map (Int.cast : ℤ → ℚ) := by
          ext i j; simp
        rw [hadd, hm, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, hp2, hp3, hp5,
        add_zero, add_zero, add_zero] at h0
      exact h0
    refine ⟨((fun j => ((E8 *ᵥ b) j : ℚ)) ⬝ᵥ v) / 30, ?_⟩
    ext i
    have hi := congrFun hsum i
    have hpi : (P1_30.map (Int.cast : ℤ → ℚ) *ᵥ v) i =
        (b i : ℚ) * ∑ x : Fin 8, ((E8 *ᵥ b) x : ℚ) * v x := by
      simp only [P1_30, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Int.cast_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpi] at hi
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    change v i = ((∑ x : Fin 8, ((E8 *ᵥ b) x : ℚ) * v x) / 30) * (b i : ℚ)
    linarith
  · rintro ⟨c, rfl⟩
    have hfix : (W.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i => (b i : ℚ)) = fun i => (b i : ℚ) := by
      rw [cast_mulVec, W_fixes_b]
    rw [Matrix.mulVec_smul, hfix]

#print axioms pair_b_b
#print axioms W_fixes_b
#print axioms W_eq_sTheta_mul_c8
#print axioms W_pow_6
#print axioms W_pow_10
#print axioms W_pow_12
#print axioms W_pow_15
#print axioms W_pow_18
#print axioms W_pow_20
#print axioms W_pow_24
#print axioms W_pow_30
#print axioms W_pow_ne_one
#print axioms W15_sq
#print axioms W10_cube
#print axioms W6_fifth
#print axioms clocks_commute
#print axioms clocks_mul_eq_W
#print axioms P_sum_eq_30
#print axioms P_idempotent
#print axioms P_orthogonal
#print axioms P_symmetric_E8
#print axioms P_traces
#print axioms clock_roots_counts
#print axioms clock_moving_iff
#print axioms W_fixed_iff

end Physics.Tick.TickIsThreeClocks
