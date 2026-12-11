import Mathlib
import Physics.Tick.TickIsThreeClocks

/-!
# The turn with the hub left out

**Records:** CRY-1019
**Shows:**
- `H_eq_arm_coxeter`, `H_pow_30`, `H_pow_ne_one`: `H = s_2 * (s_3 s_1) * (s_8 s_7 s_6 s_5)` has order `30`.
- `H_fixed_iff`: over `ℚ`, `H *ᵥ v = v ↔ ∃ c : ℚ, v = c • ω_4`.
- `H_clocks_on_arms`: `α_2` lies in the `30`-eigenspace of `Q2_30`, `{α_1, α_3}` in `Q3_30`, and `{α_5, α_6, α_7, α_8}` in `Q5_30`.
- `s7_s8_props`: `s_7, s_8` fix `ω_4` and commute with `H^15` and `H^10`.
- `hubLevel_minus_sixY`: `pair gamma0 gamma0 = 2`, `ω_4 - 6Y = 6 • γ_0` (so `h - 6Y = 6 ⟨α, γ_0⟩` for every `α`), and `s_{γ_0}(ω_4) = 6Y`.
**Does not show:**
- `E8Storeys.E8` Cartan matrix and Bourbaki node order; Reading B hypercharge vector `6 Y = (-2, -3, -4, -6, 0, 0, 0, 0)` (`ChargeAbove` / `CRY-213`).
- Disjointness/complement fixing of the other arms by `H15, H10, H6` beyond the `30`-eigenspaces in `H_clocks_on_arms`, and explicit arm factorisations of `H15, H10, H6`.
- Conjugacy `g W g⁻¹ = H` for the `40`-reflection word `g` (`CRY-981`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.HubLessTurn

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Tick.TickIsThreeClocks

/-- Hub-less turn `H = c({2}) * c({1,3}) * c({5,6,7,8})` in simple-root coordinates (`run 1829`). -/
def H : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 0,  0, -1,  1,  0,  0,  0,  0;
      0, -1,  0,  1,  0,  0,  0,  0;
      1,  0, -1,  1,  0,  0,  0,  0;
      0,  0,  0,  1,  0,  0,  0,  0;
      0,  0,  0,  1, -1,  1,  0,  0;
      0,  0,  0,  1, -1,  0,  1,  0;
      0,  0,  0,  1, -1,  0,  0,  1;
      0,  0,  0,  1, -1,  0,  0,  0]

/-- Simple reflection `s_k` (`k : Fin 8`, `0`-indexed for nodes `1..8`). -/
def reflSimple (k : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then E8 k j else 0)

/-- Hub coweight `ω_4 = (10, 15, 20, 30, 24, 18, 12, 6)`. -/
def omega4 : Fin 8 → ℤ := ![10, 15, 20, 30, 24, 18, 12, 6]

/-- Root `γ_0 = ω_4 - ω_5 = (2, 3, 4, 6, 4, 3, 2, 1)` relating hub level `h` and `6 Y`. -/
def gamma0 : Fin 8 → ℤ := ![2, 3, 4, 6, 4, 3, 2, 1]

/-- Reading B hypercharge vector `6 Y = (-2, -3, -4, -6, 0, 0, 0, 0)` (`CRY-213`). -/
def sixYv : Fin 8 → ℤ := ![-2, -3, -4, -6, 0, 0, 0, 0]

def H2 : Matrix (Fin 8) (Fin 8) ℤ := H * H
def H3 : Matrix (Fin 8) (Fin 8) ℤ := H2 * H
def H5 : Matrix (Fin 8) (Fin 8) ℤ := H3 * H2
def H6 : Matrix (Fin 8) (Fin 8) ℤ := H5 * H
def H10 : Matrix (Fin 8) (Fin 8) ℤ := H5 * H5
def H12 : Matrix (Fin 8) (Fin 8) ℤ := H6 * H6
def H15 : Matrix (Fin 8) (Fin 8) ℤ := H10 * H5
def H18 : Matrix (Fin 8) (Fin 8) ℤ := H12 * H6
def H20 : Matrix (Fin 8) (Fin 8) ℤ := H10 * H10
def H24 : Matrix (Fin 8) (Fin 8) ℤ := H12 * H12

def Q1_30 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => omega4 i * (E8 *ᵥ omega4) j
def Q2_30 : Matrix (Fin 8) (Fin 8) ℤ := 15 • (1 - H15)
def Q3_30 : Matrix (Fin 8) (Fin 8) ℤ := 10 • ((2 : ℤ) • 1 - H10 - H20)
def Q5_30 : Matrix (Fin 8) (Fin 8) ℤ := 6 • ((4 : ℤ) • 1 - H6 - H12 - H18 - H24)

theorem H_eq_arm_coxeter :
    H = reflSimple 1 * (reflSimple 0 * reflSimple 2) *
        (reflSimple 7 * reflSimple 6 * reflSimple 5 * reflSimple 4) := by
  decide +kernel

theorem H_pow_6 : H ^ 6 = H6 := by decide +kernel
theorem H_pow_10 : H ^ 10 = H10 := by decide +kernel
theorem H_pow_12 : H ^ 12 = H12 := by decide +kernel
theorem H_pow_15 : H ^ 15 = H15 := by decide +kernel
theorem H_pow_18 : H ^ 18 = H18 := by decide +kernel
theorem H_pow_20 : H ^ 20 = H20 := by decide +kernel
theorem H_pow_24 : H ^ 24 = H24 := by decide +kernel

theorem H_pow_30 : H ^ 30 = 1 := by
  rw [show (30 : ℕ) = 15 + 15 from rfl, pow_add, H_pow_15]
  decide +kernel

theorem H_pow_ne_one : ∀ k : ℕ, 1 ≤ k → k < 30 → H ^ k ≠ 1 := by
  intro k hk1 hk30
  interval_cases k <;> decide +kernel

theorem H_fixes_omega4 : H *ᵥ omega4 = omega4 := by
  decide +kernel

theorem Q_sum_eq_30 : Q1_30 + Q2_30 + Q3_30 + Q5_30 = (30 : ℕ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide +kernel

private lemma cast_mul_mat (A B : Matrix (Fin 8) (Fin 8) ℤ) :
    (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast := by
  ext i j
  simp [Matrix.mul_apply, Matrix.map_apply]

private lemma cast_mulVec (A : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) :
    (A.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i => (v i : ℚ)) = fun i => ((A *ᵥ v) i : ℚ) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.map_apply]

private lemma H_pow_fix_Q (k : ℕ) (v : Fin 8 → ℚ)
    (hv : (H.map (Int.cast : ℤ → ℚ)) *ᵥ v = v) :
    ((H ^ k).map (Int.cast : ℤ → ℚ)) *ᵥ v = v := by
  induction k with
  | zero => ext i; simp
  | succ n ih => rw [pow_succ, cast_mul_mat, ← Matrix.mulVec_mulVec, hv, ih]

/-- Over `ℚ`, `H` fixes precisely the `1`-dimensional line `ℚ • ω_4`. -/
theorem H_fixed_iff (v : Fin 8 → ℚ) :
    (H.map (Int.cast : ℤ → ℚ)) *ᵥ v = v ↔
      ∃ c : ℚ, v = c • fun i => (omega4 i : ℚ) := by
  constructor
  · intro hv
    have h6 := H_pow_fix_Q 6 v hv
    have h10 := H_pow_fix_Q 10 v hv
    have h12 := H_pow_fix_Q 12 v hv
    have h15 := H_pow_fix_Q 15 v hv
    have h18 := H_pow_fix_Q 18 v hv
    have h20 := H_pow_fix_Q 20 v hv
    have h24 := H_pow_fix_Q 24 v hv
    rw [H_pow_6] at h6; rw [H_pow_10] at h10; rw [H_pow_12] at h12
    rw [H_pow_15] at h15; rw [H_pow_18] at h18; rw [H_pow_20] at h20; rw [H_pow_24] at h24
    have hq2 : (Q2_30.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0 := by
      have hm : Q2_30.map (Int.cast : ℤ → ℚ) = (15 : ℚ) • (1 - H15.map (Int.cast : ℤ → ℚ)) := by
        ext i j
        rw [Matrix.map_apply, Q2_30, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply]
        simp [smul_eq_mul]
      rw [hm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, h15, sub_self, smul_zero]
    have hq3 : (Q3_30.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0 := by
      have hm : Q3_30.map (Int.cast : ℤ → ℚ) =
          (10 : ℚ) • ((2 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) -
            H10.map (Int.cast : ℤ → ℚ) - H20.map (Int.cast : ℤ → ℚ)) := by
        ext i j
        rw [Matrix.map_apply, Q3_30, Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.map_apply]
        simp [smul_eq_mul]
      rw [hm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, h10, h20]
      ext i; simp; ring
    have hq5 : (Q5_30.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0 := by
      have hm : Q5_30.map (Int.cast : ℤ → ℚ) =
          (6 : ℚ) • ((4 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) -
            H6.map (Int.cast : ℤ → ℚ) - H12.map (Int.cast : ℤ → ℚ) -
            H18.map (Int.cast : ℤ → ℚ) - H24.map (Int.cast : ℤ → ℚ)) := by
        ext i j
        rw [Matrix.map_apply, Q5_30, Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply,
          Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
          Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
        simp [smul_eq_mul]
      rw [hm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h6, h12, h18, h24]
      ext i; simp; ring
    have hsum : (Q1_30.map (Int.cast : ℤ → ℚ)) *ᵥ v = (30 : ℚ) • v := by
      have hm : (Q1_30 + Q2_30 + Q3_30 + Q5_30).map (Int.cast : ℤ → ℚ) =
          (30 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
        rw [Q_sum_eq_30]
        ext i j
        rw [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.one_apply]
        simp [smul_eq_mul]
      have h0 : (Q1_30.map (Int.cast : ℤ → ℚ) + Q2_30.map (Int.cast : ℤ → ℚ) +
          Q3_30.map (Int.cast : ℤ → ℚ) + Q5_30.map (Int.cast : ℤ → ℚ)) *ᵥ v = (30 : ℚ) • v := by
        have hadd : Q1_30.map (Int.cast : ℤ → ℚ) + Q2_30.map (Int.cast : ℤ → ℚ) +
            Q3_30.map (Int.cast : ℤ → ℚ) + Q5_30.map (Int.cast : ℤ → ℚ) =
            (Q1_30 + Q2_30 + Q3_30 + Q5_30).map (Int.cast : ℤ → ℚ) := by
          ext i j; simp
        rw [hadd, hm, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, hq2, hq3, hq5,
        add_zero, add_zero, add_zero] at h0
      exact h0
    refine ⟨((fun j => ((E8 *ᵥ omega4) j : ℚ)) ⬝ᵥ v) / 30, ?_⟩
    ext i
    have hi := congrFun hsum i
    have hpi : (Q1_30.map (Int.cast : ℤ → ℚ) *ᵥ v) i =
        (omega4 i : ℚ) * ∑ x : Fin 8, ((E8 *ᵥ omega4) x : ℚ) * v x := by
      simp only [Q1_30, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Int.cast_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpi] at hi
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    change v i = ((∑ x : Fin 8, ((E8 *ᵥ omega4) x : ℚ) * v x) / 30) * (omega4 i : ℚ)
    linarith
  · rintro ⟨c, rfl⟩
    have hfix : (H.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i => (omega4 i : ℚ)) = fun i => (omega4 i : ℚ) := by
      rw [cast_mulVec, H_fixes_omega4]
    rw [Matrix.mulVec_smul, hfix]

/-- Standard simple-root basis vector `α_k` (`0`-indexed). -/
def alpha (k : Fin 8) : Fin 8 → ℤ := fun i => if i = k then 1 else 0

/-- `H`'s three scaled clock projectors act on the three hub arms `{2}`, `{1, 3}`, `{5, 6, 7, 8}`
(`Q2_30` on `α_2`, `Q3_30` on `{α_1, α_3}`, `Q5_30` on `{α_5..α_8}`). -/
theorem H_clocks_on_arms :
    Q2_30 *ᵥ alpha 1 = 30 • alpha 1 ∧
    Q3_30 *ᵥ alpha 0 = 30 • alpha 0 ∧ Q3_30 *ᵥ alpha 2 = 30 • alpha 2 ∧
    Q5_30 *ᵥ alpha 4 = 30 • alpha 4 ∧ Q5_30 *ᵥ alpha 5 = 30 • alpha 5 ∧
    Q5_30 *ᵥ alpha 6 = 30 • alpha 6 ∧ Q5_30 *ᵥ alpha 7 = 30 • alpha 7 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Family reflections `s_7 = reflSimple 6` and `s_8 = reflSimple 7` fix `ω_4` and commute
with the `2`- and `3`-clocks `H15`, `H10`. -/
theorem s7_s8_props :
    reflSimple 6 *ᵥ omega4 = omega4 ∧
    reflSimple 7 *ᵥ omega4 = omega4 ∧
    reflSimple 6 * H15 = H15 * reflSimple 6 ∧
    reflSimple 7 * H15 = H15 * reflSimple 7 ∧
    reflSimple 6 * H10 = H10 * reflSimple 6 ∧
    reflSimple 7 * H10 = H10 * reflSimple 7 := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Reflection of `ω_4` in the root `γ_0` (`pair γ_0 γ_0 = 2`) equals `6 Y`, and
`h(α) - 6 Y(α) = 6 ⟨α, γ_0⟩` (`ω_4 - 6 Y = 6 • γ_0`) for every vector `α`. -/
theorem hubLevel_minus_sixY :
    pair gamma0 gamma0 = 2 ∧
    omega4 - sixYv = (6 : ℤ) • gamma0 ∧
    (∀ v : Fin 8 → ℤ, pair v omega4 - pair v sixYv = 6 * pair v gamma0) ∧
    omega4 - pair omega4 gamma0 • gamma0 = sixYv := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro v
  have hdiff : E8 *ᵥ omega4 - E8 *ᵥ sixYv = (6 : ℤ) • (E8 *ᵥ gamma0) := by
    rw [← Matrix.mulVec_sub, show omega4 - sixYv = (6 : ℤ) • gamma0 from by decide, Matrix.mulVec_smul]
  simpa only [pair, dotProduct_sub, dotProduct_smul, smul_eq_mul] using congrArg (dotProduct v) hdiff

#print axioms H_eq_arm_coxeter
#print axioms H_pow_6
#print axioms H_pow_10
#print axioms H_pow_12
#print axioms H_pow_15
#print axioms H_pow_18
#print axioms H_pow_20
#print axioms H_pow_24
#print axioms H_pow_30
#print axioms H_pow_ne_one
#print axioms H_fixes_omega4
#print axioms Q_sum_eq_30
#print axioms H_fixed_iff
#print axioms H_clocks_on_arms
#print axioms s7_s8_props
#print axioms hubLevel_minus_sixY

end Physics.Tick.HubLessTurn
