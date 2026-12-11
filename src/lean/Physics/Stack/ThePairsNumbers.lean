import Mathlib
import Physics.PutIns
import Physics.SpaceTime.BellOnThePair
import Physics.Tick.ClockOfEachClass

/-!
# The Pair's Numbers (`ThePairsNumbers`)

**Records:** CRY-1655
**Shows:**
- Proves the main results (quad_prod, pull_quad_const, bil_eq_double_sum, corr_weightedEbit, corr_weighted_obs, chsh_upper_bound, the_pairs_numbers) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** ShareBudget
-/

namespace Physics.Stack.ThePairsNumbers

open Matrix
open Physics.PutIns
open Physics.SpaceTime.BellOnThePair (bil corr quad_bil Rebit bil_obs)
open Physics.Tick.ClockOfEachClass (alphaQ omegaQ spreadSqQ)

noncomputable section

/-- Weighted two-rebit state `c • (e_0 ⊗ f_0) + s • (e_1 ⊗ f_1)`. -/
def weightedEbit {n : Type*} (c s : ℝ) (e f : Fin 2 → n → ℝ) : n → n → ℝ :=
  fun p q => c * e 0 p * f 0 q + s * e 1 p * f 1 q

private lemma quad_prod {n : Type*} [Fintype n] (u v : n → n → ℝ) :
    (∑ p : n, ∑ q : n, ∑ p' : n, ∑ q' : n, u p p' * v q q') =
    (∑ p : n, ∑ p' : n, u p p') * (∑ q : n, ∑ q' : n, v q q') := by
  have h1 : ∀ p : n, (∑ q : n, ∑ p' : n, ∑ q' : n, u p p' * v q q') =
      ∑ p' : n, ∑ q : n, ∑ q' : n, u p p' * v q q' := fun _ => Finset.sum_comm
  simp_rw [h1]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

private lemma pull_quad_const {n : Type*} [Fintype n] (k : ℝ) (g : n → n → n → n → ℝ) :
    (∑ p : n, ∑ q : n, ∑ p' : n, ∑ q' : n, k * g p q p' q') =
    k * (∑ p : n, ∑ q : n, ∑ p' : n, ∑ q' : n, g p q p' q') := by
  simp only [← Finset.mul_sum]

private lemma bil_eq_double_sum {n : Type*} [Fintype n] (u : n → ℝ) (A : Matrix n n ℝ) (v : n → ℝ) :
    (∑ p : n, ∑ p' : n, u p * A p p' * v p') = bil u A v := by
  unfold bil Matrix.mulVec dotProduct
  simp only [Finset.mul_sum, mul_assoc]

lemma corr_weightedEbit {n : Type*} [Fintype n] [DecidableEq n]
    (c s : ℝ) (e f : Fin 2 → n → ℝ) (A B : Matrix n n ℝ) :
    corr (weightedEbit c s e f) A B =
      (c * c) * (bil (e 0) A (e 0) * bil (f 0) B (f 0)) +
      (c * s) * (bil (e 0) A (e 1) * bil (f 0) B (f 1)) +
      (s * c) * (bil (e 1) A (e 0) * bil (f 1) B (f 0)) +
      (s * s) * (bil (e 1) A (e 1) * bil (f 1) B (f 1)) := by
  have pt : ∀ p q p' q',
      weightedEbit c s e f p q * A p p' * B q q' * weightedEbit c s e f p' q' =
        (c * c) * ((e 0 p * A p p' * e 0 p') * (f 0 q * B q q' * f 0 q')) +
        (c * s) * ((e 0 p * A p p' * e 1 p') * (f 0 q * B q q' * f 1 q')) +
        (s * c) * ((e 1 p * A p p' * e 0 p') * (f 1 q * B q q' * f 0 q')) +
        (s * s) * ((e 1 p * A p p' * e 1 p') * (f 1 q * B q q' * f 1 q')) := by
    intro p q p' q'; simp only [weightedEbit]; ring
  unfold corr
  simp only [pt, Finset.sum_add_distrib, pull_quad_const]
  simp_rw [quad_prod, bil_eq_double_sum]

/-- Correlator of two `Rebit`s in state `c |00⟩ + s |11⟩` with `c^2 + s^2 = 1`:
    `E(a, b) = cos(2a) cos(2b) + (2 c s) sin(2a) sin(2b)`. -/
lemma corr_weighted_obs {n : Type*} [Fintype n] [DecidableEq n]
    (r1 r2 : Rebit n) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (a b : ℝ) :
    corr (weightedEbit c s r1.vec r2.vec) (r1.obs a) (r2.obs b) =
      Real.cos (2 * a) * Real.cos (2 * b) + (2 * c * s) * Real.sin (2 * a) * Real.sin (2 * b) := by
  rw [corr_weightedEbit]
  obtain ⟨a00, a01, a10, a11⟩ := bil_obs r1 a
  obtain ⟨b00, b01, b10, b11⟩ := bil_obs r2 b
  simp only [Rebit.vec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [a00, a01, a10, a11, b00, b01, b10, b11]
  have hnorm : c * c + s * s = 1 := by nlinarith
  calc (c * c) * (Real.cos (2 * a) * Real.cos (2 * b)) +
        (c * s) * (Real.sin (2 * a) * Real.sin (2 * b)) +
        (s * c) * (Real.sin (2 * a) * Real.sin (2 * b)) +
        (s * s) * ((-Real.cos (2 * a)) * (-Real.cos (2 * b)))
      = (c * c + s * s) * (Real.cos (2 * a) * Real.cos (2 * b)) +
        (2 * c * s) * Real.sin (2 * a) * Real.sin (2 * b) := by ring
    _ = Real.cos (2 * a) * Real.cos (2 * b) + (2 * c * s) * Real.sin (2 * a) * Real.sin (2 * b) := by
        rw [hnorm, one_mul]

/-- Universal CHSH upper bound `|S| ≤ 2 √(1 + C^2)` for any `E(a, b) = cos(2a) cos(2b) + C sin(2a) sin(2b)`. -/
lemma chsh_upper_bound (C a a' b b' : ℝ) :
    let E : ℝ → ℝ → ℝ := fun x y => Real.cos (2 * x) * Real.cos (2 * y) + C * Real.sin (2 * x) * Real.sin (2 * y)
    |E a b + E a b' + E a' b - E a' b'| ≤ 2 * Real.sqrt (1 + C ^ 2) := by
  intro E
  set p := b + b'
  set m := b - b'
  have hcos_sum : Real.cos (2 * b) + Real.cos (2 * b') = 2 * Real.cos p * Real.cos m := by
    have h1 : 2 * b = p + m := by simp [p, m]; ring
    have h2 : 2 * b' = p - m := by simp [p, m]; ring
    have ha := Real.cos_add p m
    have hs := Real.cos_sub p m
    rw [h1, h2, ha, hs]; ring
  have hsin_sum : Real.sin (2 * b) + Real.sin (2 * b') = 2 * Real.sin p * Real.cos m := by
    have h1 : 2 * b = p + m := by simp [p, m]; ring
    have h2 : 2 * b' = p - m := by simp [p, m]; ring
    have ha := Real.sin_add p m
    have hs := Real.sin_sub p m
    rw [h1, h2, ha, hs]; ring
  have hcos_diff : Real.cos (2 * b) - Real.cos (2 * b') = -2 * Real.sin p * Real.sin m := by
    have h1 : 2 * b = p + m := by simp [p, m]; ring
    have h2 : 2 * b' = p - m := by simp [p, m]; ring
    have ha := Real.cos_add p m
    have hs := Real.cos_sub p m
    rw [h1, h2, ha, hs]; ring
  have hsin_diff : Real.sin (2 * b) - Real.sin (2 * b') = 2 * Real.cos p * Real.sin m := by
    have h1 : 2 * b = p + m := by simp [p, m]; ring
    have h2 : 2 * b' = p - m := by simp [p, m]; ring
    have ha := Real.sin_add p m
    have hs := Real.sin_sub p m
    rw [h1, h2, ha, hs]; ring
  have hS : E a b + E a b' + E a' b - E a' b' =
      2 * (Real.cos m * (Real.cos (2 * a) * Real.cos p + Real.sin (2 * a) * (C * Real.sin p)) +
           Real.sin m * (Real.sin (2 * a') * (C * Real.cos p) - Real.cos (2 * a') * Real.sin p)) := by
    dsimp [E]
    calc Real.cos (2 * a) * Real.cos (2 * b) + C * Real.sin (2 * a) * Real.sin (2 * b) +
          (Real.cos (2 * a) * Real.cos (2 * b') + C * Real.sin (2 * a) * Real.sin (2 * b')) +
          (Real.cos (2 * a') * Real.cos (2 * b) + C * Real.sin (2 * a') * Real.sin (2 * b)) -
          (Real.cos (2 * a') * Real.cos (2 * b') + C * Real.sin (2 * a') * Real.sin (2 * b'))
        = Real.cos (2 * a) * (Real.cos (2 * b) + Real.cos (2 * b')) +
          C * Real.sin (2 * a) * (Real.sin (2 * b) + Real.sin (2 * b')) +
          Real.cos (2 * a') * (Real.cos (2 * b) - Real.cos (2 * b')) +
          C * Real.sin (2 * a') * (Real.sin (2 * b) - Real.sin (2 * b')) := by ring
      _ = _ := by rw [hcos_sum, hsin_sum, hcos_diff, hsin_diff]; ring
  set A := Real.cos (2 * a) * Real.cos p + Real.sin (2 * a) * (C * Real.sin p)
  set B := Real.sin (2 * a') * (C * Real.cos p) - Real.cos (2 * a') * Real.sin p
  have hA2 : A ^ 2 ≤ Real.cos p ^ 2 + C ^ 2 * Real.sin p ^ 2 := by
    have ha := Real.cos_sq_add_sin_sq (2 * a)
    nlinarith [sq_nonneg (Real.cos (2 * a) * (C * Real.sin p) - Real.sin (2 * a) * Real.cos p)]
  have hB2 : B ^ 2 ≤ Real.sin p ^ 2 + C ^ 2 * Real.cos p ^ 2 := by
    have ha' := Real.cos_sq_add_sin_sq (2 * a')
    nlinarith [sq_nonneg (Real.cos (2 * a') * (C * Real.cos p) + Real.sin (2 * a') * Real.sin p)]
  have hAB : (Real.cos m * A + Real.sin m * B) ^ 2 ≤ 1 + C ^ 2 := by
    have hm := Real.cos_sq_add_sin_sq m
    have hp := Real.cos_sq_add_sin_sq p
    have hcs1 : (Real.cos m * A + Real.sin m * B) ^ 2 ≤ A ^ 2 + B ^ 2 := by
      nlinarith [sq_nonneg (Real.cos m * B - Real.sin m * A)]
    have hcs2 : A ^ 2 + B ^ 2 ≤ 1 + C ^ 2 := by
      have hsum_ab : A ^ 2 + B ^ 2 ≤
          (Real.cos p ^ 2 + Real.sin p ^ 2) + C ^ 2 * (Real.sin p ^ 2 + Real.cos p ^ 2) := by
        linarith
      rw [hp] at hsum_ab
      nlinarith
    linarith
  have hsq_c : (2 * Real.sqrt (1 + C ^ 2)) ^ 2 = 4 * (1 + C ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hS2 : (E a b + E a b' + E a' b - E a' b') ^ 2 ≤ (2 * Real.sqrt (1 + C ^ 2)) ^ 2 := by
    rw [hS, hsq_c, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hS2 (by positivity))

/-- **Main theorem (`D6`, `CRY-1562`, `CRY-1573`, `CRY-1565`, fills `B22` partly):**
    1. For any `Rebit`s `r1, r2`, weights `α, ω ≥ 0` (`α + ω = 1`), setting `c = √α, s = √ω`,
       concurrence `C = 2 √(α ω)` satisfies `(α - ω)^2 + C^2 = 1` (`C = cos θ` when `sin θ = α - ω`),
       and `corr (weightedEbit c s r1.vec r2.vec) (r1.obs a) (r2.obs b) = cos(2a) cos(2b) + C sin(2a) sin(2b)`.
    2. CHSH satisfies the universal Horodecki bound `|S| ≤ 2 √(1 + 4 α ω)` and attains equality
       at `a = 0, a' = π/4, b = arctan C / 2, b' = -arctan C / 2`.
    3. Exact `(α, ω, C^2, S_max^2 = 4 (1 + 4 α ω))` table across the `7` root classes of `ClockOfEachClass`. -/
theorem the_pairs_numbers :
    (∀ {n : Type} [Fintype n] [DecidableEq n] (r1 r2 : Rebit n)
      {α ω : ℝ} (hα : 0 ≤ α) (hω : 0 ≤ ω) (hsum : ShareBudget α ω),
      let c := Real.sqrt α
      let s := Real.sqrt ω
      let C := 2 * Real.sqrt (α * ω)
      (α - ω) ^ 2 + C ^ 2 = 1 ∧
      (∀ a b : ℝ,
        corr (weightedEbit c s r1.vec r2.vec) (r1.obs a) (r2.obs b) =
          Real.cos (2 * a) * Real.cos (2 * b) + C * Real.sin (2 * a) * Real.sin (2 * b)) ∧
      (∀ a a' b b' : ℝ,
        |corr (weightedEbit c s r1.vec r2.vec) (r1.obs a) (r2.obs b) +
         corr (weightedEbit c s r1.vec r2.vec) (r1.obs a) (r2.obs b') +
         corr (weightedEbit c s r1.vec r2.vec) (r1.obs a') (r2.obs b) -
         corr (weightedEbit c s r1.vec r2.vec) (r1.obs a') (r2.obs b')| ≤
          2 * Real.sqrt (1 + 4 * α * ω)) ∧
      corr (weightedEbit c s r1.vec r2.vec) (r1.obs 0) (r2.obs (Real.arctan C / 2)) +
      corr (weightedEbit c s r1.vec r2.vec) (r1.obs 0) (r2.obs (-(Real.arctan C / 2))) +
      corr (weightedEbit c s r1.vec r2.vec) (r1.obs (Real.pi / 4)) (r2.obs (Real.arctan C / 2)) -
      corr (weightedEbit c s r1.vec r2.vec) (r1.obs (Real.pi / 4)) (r2.obs (-(Real.arctan C / 2))) =
        2 * Real.sqrt (1 + 4 * α * ω)) ∧
    ((alphaQ 0 30 = 0 ∧ omegaQ 0 30 = 1 ∧ spreadSqQ 0 30 = 0 ∧ 4 * (1 + spreadSqQ 0 30) = 4) ∧
     (alphaQ 10 20 = 1 / 3 ∧ omegaQ 10 20 = 2 / 3 ∧ spreadSqQ 10 20 = 8 / 9 ∧ 4 * (1 + spreadSqQ 10 20) = 68 / 9) ∧
     (alphaQ 14 16 = 7 / 15 ∧ omegaQ 14 16 = 8 / 15 ∧ spreadSqQ 14 16 = 224 / 225 ∧ 4 * (1 + spreadSqQ 14 16) = 1796 / 225) ∧
     (alphaQ 15 15 = 1 / 2 ∧ omegaQ 15 15 = 1 / 2 ∧ spreadSqQ 15 15 = 1 ∧ 4 * (1 + spreadSqQ 15 15) = 8) ∧
     (alphaQ 16 14 = 8 / 15 ∧ omegaQ 16 14 = 7 / 15 ∧ spreadSqQ 16 14 = 224 / 225 ∧ 4 * (1 + spreadSqQ 16 14) = 1796 / 225) ∧
     (alphaQ 18 12 = 3 / 5 ∧ omegaQ 18 12 = 2 / 5 ∧ spreadSqQ 18 12 = 24 / 25 ∧ 4 * (1 + spreadSqQ 18 12) = 196 / 25) ∧
     (alphaQ 24 6 = 4 / 5 ∧ omegaQ 24 6 = 1 / 5 ∧ spreadSqQ 24 6 = 16 / 25 ∧ 4 * (1 + spreadSqQ 24 6) = 164 / 25)) := by
  refine ⟨?_, ?_⟩
  · intro n _ _ r1 r2 α ω hα hω hsum
    dsimp only
    set c := Real.sqrt α
    set s := Real.sqrt ω
    set C := 2 * Real.sqrt (α * ω)
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]
      rw [Real.sq_sqrt hα, Real.sq_sqrt hω, hsum]
    have hCeq : 2 * c * s = C := by
      dsimp [c, s, C]
      rw [mul_assoc, ← Real.sqrt_mul hα]
    have hCsq : C ^ 2 = 4 * α * ω := by
      dsimp [C]
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt (mul_nonneg hα hω)]
      ring
    have hcorr : ∀ a b : ℝ,
        corr (weightedEbit c s r1.vec r2.vec) (r1.obs a) (r2.obs b) =
          Real.cos (2 * a) * Real.cos (2 * b) + C * Real.sin (2 * a) * Real.sin (2 * b) := by
      intro a b
      rw [corr_weighted_obs r1 r2 hcs a b, hCeq]
    refine ⟨?_, hcorr, ?_, ?_⟩
    · rw [hCsq]; nlinarith [hsum]
    · intro a a' b b'
      simp only [hcorr]
      rw [← hCsq]
      exact chsh_upper_bound C a a' b b'
    · simp only [hcorr]
      have hc0 : Real.cos (2 * 0) = 1 := by simp
      have hs0 : Real.sin (2 * 0) = 0 := by simp
      have hcp4 : Real.cos (2 * (Real.pi / 4)) = 0 := by
        rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      have hsp4 : Real.sin (2 * (Real.pi / 4)) = 1 := by
        rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      have h2b : 2 * (Real.arctan C / 2) = Real.arctan C := by ring
      have h2b' : 2 * -(Real.arctan C / 2) = -Real.arctan C := by ring
      rw [hc0, hs0, hcp4, hsp4, h2b, h2b', Real.cos_neg, Real.sin_neg,
        Real.cos_arctan, Real.sin_arctan]
      have hsq : Real.sqrt (1 + C ^ 2) ≠ 0 := by positivity
      calc 1 * (1 / Real.sqrt (1 + C ^ 2)) + C * 0 * (C / Real.sqrt (1 + C ^ 2)) +
            (1 * (1 / Real.sqrt (1 + C ^ 2)) + C * 0 * -(C / Real.sqrt (1 + C ^ 2))) +
            (0 * (1 / Real.sqrt (1 + C ^ 2)) + C * 1 * (C / Real.sqrt (1 + C ^ 2))) -
            (0 * (1 / Real.sqrt (1 + C ^ 2)) + C * 1 * -(C / Real.sqrt (1 + C ^ 2)))
          = 2 * (1 + C ^ 2) / Real.sqrt (1 + C ^ 2) := by ring
        _ = 2 * Real.sqrt (1 + C ^ 2) := by
            rw [div_eq_iff hsq, mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
        _ = 2 * Real.sqrt (1 + 4 * α * ω) := by rw [hCsq]
  · simp only [alphaQ, omegaQ, spreadSqQ]
    norm_num

end

end Physics.Stack.ThePairsNumbers
