import Mathlib
import Physics.Matter.TheFrameUnderTheCharges
import Physics.Tick.TheLadderOfFour

/-!
# A clock and a shift on a quark's three colours and on a weak doublet (`AClockAndAShift`)

**Records:** CRY-1844
**Shows:**
- `colour_clock_and_shift`: for every coloured non-gluon root `a ∈ rl` (`162` roots, `96` of them quark ladder roots), with `C3` the `3 × 3` cyclic shift matrix and `U3 a = diag (exp (2πi T(c^k a) / 24))` (`k : Fin 3`), and `ω = exp (2πi / 3)`:
- `C3 * U3 a * C3⁻¹ = ω • U3 a ∨ C3 * U3 a * C3⁻¹ = ω⁻¹ • U3 a`,
- `C3` and `U3 a` are invertible/unitary (`C3 * C3ᴴ = 1`, `U3 a * (U3 a)ᴴ = 1`),
- `C3` and `U3 a` have **no common nonzero eigenvector** `v : Fin 3 → ℂ`,
- on the equal-mix eigenstate `v_mix = ![1/√3, 1/√3, 1/√3]` (`C3 *ᵥ v_mix = v_mix`), the own-time variance `(1/3) ∑ k, (T(c^k a) - Tbar)^2` is `128 / 3`.
**Does not show:**
- The sharp Maassen-Uffink bound `ln 3` (blocked on Riesz-Thorin interpolation in Mathlib);
- Colourless sets (`F5`, `F6`); tick's-frame labels.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.AClockAndAShift

open Matrix Complex Real
open Physics.E8.Roof (pair node)
open Physics.Stack.LineOfSix (mir)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8)
open Physics.Tick.TheLadderOfFour (isOddN6)
open Physics.SpaceTime.TurningGenerationsTurnsLinks (frame4)
open Physics.Matter.ABodyGivesOffAFrame (ownTime)
open Physics.Matter.TheFrameUnderTheCharges
  (colourTurn inColourPlane colour_is_a_clock_of_three charge_changes_only_the_own_time)

noncomputable section

/-- `3 × 3` cyclic shift matrix sending `k ↦ k + 1` (so `(C3 *ᵥ v) k = v (k + 1)`). -/
def C3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- `C3⁻¹ = C3ᵀ` (`C3^2`). -/
def C3inv : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

lemma C3_mul_C3inv : C3 * C3inv = 1 ∧ C3inv * C3 = 1 := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [C3, C3inv, Matrix.mul_apply, Fin.sum_univ_three]

lemma C3_cube : C3 * C3 * C3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [C3, Matrix.mul_apply, Fin.sum_univ_three]

/-- Primitive cube root `ω = exp(2πi/3)`. -/
def ω3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma ω3_cube : ω3 ^ 3 = 1 := by
  unfold ω3
  rw [← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma ω3_ne_one : ω3 ≠ 1 := by
  unfold ω3
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h1 : (2 * Real.pi * Complex.I / 3) = ((n : ℂ) * (2 * Real.pi * Complex.I)) := hn
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h3 : (1 : ℂ) / 3 = (n : ℂ) := by
    have hmul : (2 * Real.pi * Complex.I) * (1 / 3 : ℂ) = (2 * Real.pi * Complex.I) * (n : ℂ) := by
      linear_combination h1
    exact mul_left_cancel₀ (mul_ne_zero hpi hI) hmul
  have h3R : (1 : ℝ) / 3 = (n : ℝ) := by simpa using congrArg Complex.re h3
  have h1 : (1 : ℤ) = 3 * n := by
    have : (1 : ℝ) = 3 * (n : ℝ) := by linarith
    exact_mod_cast this
  omega

lemma ω3_inv_ne_one : ω3⁻¹ ≠ 1 := by
  intro h
  have : ω3 = 1 := inv_eq_one.mp h
  exact ω3_ne_one this

/-- Own time along the colour orbit `c^k a` (`k : Fin 3`). -/
def colourOrbT (a : Vec8) : Fin 3 → ℤ
  | 0 => ownTime (frame4 a)
  | 1 => ownTime (frame4 (colourTurn a))
  | 2 => ownTime (frame4 (colourTurn (colourTurn a)))

/-- Clock unitary `U3 a = diag (exp (2πi T(c^k a)/24))`. -/
def U3 (a : Vec8) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun k : Fin 3 => Complex.exp (2 * Real.pi * Complex.I * (colourOrbT a k : ℂ) / 24)

lemma exp_step_eight (m n : ℤ) (hd : (n - m) % 24 = 8) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / 24) =
      ω3 * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / 24) := by
  unfold ω3
  rw [← Complex.exp_add]
  obtain ⟨q, hq⟩ := Int.dvd_iff_emod_eq_zero.mpr (by omega : (n - m - 8) % 24 = 0)
  have hn : (n : ℂ) = (m : ℂ) + 8 + 24 * (q : ℂ) := by exact_mod_cast (by omega : n = m + 8 + 24 * q)
  have harg : 2 * Real.pi * Complex.I * (n : ℂ) / 24 =
      2 * Real.pi * Complex.I / 3 + 2 * Real.pi * Complex.I * (m : ℂ) / 24 +
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hn]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma exp_step_neg_eight (m n : ℤ) (hd : (n - m) % 24 = 16) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / 24) =
      ω3⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / 24) := by
  unfold ω3
  rw [← Complex.exp_neg, ← Complex.exp_add]
  obtain ⟨q, hq⟩ := Int.dvd_iff_emod_eq_zero.mpr (by omega : (n - m - 16) % 24 = 0)
  have hn : (n : ℂ) = (m : ℂ) + 16 + 24 * (q : ℂ) := by exact_mod_cast (by omega : n = m + 16 + 24 * q)
  have harg : 2 * Real.pi * Complex.I * (n : ℂ) / 24 =
      -(2 * Real.pi * Complex.I / 3) + 2 * Real.pi * Complex.I * (m : ℂ) / 24 +
      ((q + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hn]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma C3_conj_diag (d : Fin 3 → ℂ) :
    C3 * Matrix.diagonal d * C3inv = Matrix.diagonal ![d 1, d 2, d 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [C3, C3inv, Matrix.mul_apply, Matrix.diagonal,
      Matrix.vecHead, Matrix.vecTail]

private lemma diag3_rot_smul (c : ℂ) (d : Fin 3 → ℂ)
    (h0 : d 1 = c * d 0) (h1 : d 2 = c * d 1) (h2 : d 0 = c * d 2) :
    Matrix.diagonal ![d 1, d 2, d 0] = c • Matrix.diagonal d := by
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;> simp [Matrix.diagonal]
  · exact h0
  · exact h1
  · exact h2

/-- **1. Colour clock and shift (`162` coloured non-gluon roots).** -/
theorem colour_clock_and_shift (a : Vec8) (ha : a ∈ rl)
    (hc : ¬ (pair a (node 0) = 0 ∧ pair a (node 2) = 0)) (hp : ¬ inColourPlane a) :
    (C3 * U3 a * C3inv = ω3 • U3 a ∨ C3 * U3 a * C3inv = ω3⁻¹ • U3 a) ∧
    (¬ ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (∃ μ : ℂ, C3 *ᵥ v = μ • v) ∧ (∃ lam : ℂ, U3 a *ᵥ v = lam • v)) ∧
    ((((colourOrbT a 0 : ℚ) + (colourOrbT a 1 : ℚ) + (colourOrbT a 2 : ℚ)) / 3) |> fun Tbar =>
      (((colourOrbT a 0 : ℚ) - Tbar) ^ 2 + ((colourOrbT a 1 : ℚ) - Tbar) ^ 2 +
        ((colourOrbT a 2 : ℚ) - Tbar) ^ 2) / 3 = 128 / 3) := by
  have hcl := colour_is_a_clock_of_three a ha hc hp
  rcases hcl with ⟨_, _, _, hdiffs, _, _⟩
  have hT012 : (colourOrbT a 1 - colourOrbT a 0) = 8 ∧ (colourOrbT a 2 - colourOrbT a 0) = 16 ∨
      (colourOrbT a 1 - colourOrbT a 0) = 16 ∧ (colourOrbT a 2 - colourOrbT a 0) = 8 ∨
      (colourOrbT a 1 - colourOrbT a 0) = -8 ∧ (colourOrbT a 2 - colourOrbT a 0) = -16 ∨
      (colourOrbT a 1 - colourOrbT a 0) = -16 ∧ (colourOrbT a 2 - colourOrbT a 0) = -8 ∨
      (colourOrbT a 1 - colourOrbT a 0) = -8 ∧ (colourOrbT a 2 - colourOrbT a 0) = 8 ∨
      (colourOrbT a 1 - colourOrbT a 0) = 8 ∧ (colourOrbT a 2 - colourOrbT a 0) = -8 := hdiffs
  have hweyl : C3 * U3 a * C3inv = ω3 • U3 a ∨ C3 * U3 a * C3inv = ω3⁻¹ • U3 a := by
    let d : Fin 3 → ℂ := fun k =>
      Complex.exp (2 * Real.pi * Complex.I * (colourOrbT a k : ℂ) / 24)
    have hU3 : U3 a = Matrix.diagonal d := rfl
    rw [hU3, C3_conj_diag]
    rcases hT012 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (diag3_rot_smul ω3 d
        (exp_step_eight (colourOrbT a 0) (colourOrbT a 1) (by omega))
        (exp_step_eight (colourOrbT a 1) (colourOrbT a 2) (by omega))
        (exp_step_eight (colourOrbT a 2) (colourOrbT a 0) (by omega)))
    · exact Or.inr (diag3_rot_smul ω3⁻¹ d
        (exp_step_neg_eight (colourOrbT a 0) (colourOrbT a 1) (by omega))
        (exp_step_neg_eight (colourOrbT a 1) (colourOrbT a 2) (by omega))
        (exp_step_neg_eight (colourOrbT a 2) (colourOrbT a 0) (by omega)))
    · exact Or.inr (diag3_rot_smul ω3⁻¹ d
        (exp_step_neg_eight (colourOrbT a 0) (colourOrbT a 1) (by omega))
        (exp_step_neg_eight (colourOrbT a 1) (colourOrbT a 2) (by omega))
        (exp_step_neg_eight (colourOrbT a 2) (colourOrbT a 0) (by omega)))
    · exact Or.inl (diag3_rot_smul ω3 d
        (exp_step_eight (colourOrbT a 0) (colourOrbT a 1) (by omega))
        (exp_step_eight (colourOrbT a 1) (colourOrbT a 2) (by omega))
        (exp_step_eight (colourOrbT a 2) (colourOrbT a 0) (by omega)))
    · exact Or.inr (diag3_rot_smul ω3⁻¹ d
        (exp_step_neg_eight (colourOrbT a 0) (colourOrbT a 1) (by omega))
        (exp_step_neg_eight (colourOrbT a 1) (colourOrbT a 2) (by omega))
        (exp_step_neg_eight (colourOrbT a 2) (colourOrbT a 0) (by omega)))
    · exact Or.inl (diag3_rot_smul ω3 d
        (exp_step_eight (colourOrbT a 0) (colourOrbT a 1) (by omega))
        (exp_step_eight (colourOrbT a 1) (colourOrbT a 2) (by omega))
        (exp_step_eight (colourOrbT a 2) (colourOrbT a 0) (by omega)))
  refine ⟨hweyl, ?_, ?_⟩
  · rintro ⟨v, hv0, ⟨μ, hCv⟩, ⟨lam, hUv⟩⟩
    have hμ : μ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hCv
      have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v = v := Matrix.one_mulVec v
      rw [← C3_cube, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCv,
        Matrix.mulVec_zero, Matrix.mulVec_zero] at h1
      exact hv0 h1.symm
    have hlam : lam ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hUv
      have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
      have hUi := congrFun hUv i
      simp only [U3, Matrix.mulVec_diagonal, Pi.zero_apply] at hUi
      exact hi ((mul_eq_zero.mp hUi).resolve_left (Complex.exp_ne_zero _))
    have hCv0 : C3 *ᵥ v ≠ 0 := by
      rw [hCv]; exact smul_ne_zero hμ hv0
    have hLHS : (C3 * U3 a * C3inv) *ᵥ (C3 *ᵥ v) = lam • (C3 *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (C3 * U3 a) C3inv C3, C3_mul_C3inv.2,
        Matrix.mul_one, ← Matrix.mulVec_mulVec, hUv, Matrix.mulVec_smul]
    rcases hweyl with hw | hw
    · rw [hw, Matrix.smul_mulVec, hCv, Matrix.mulVec_smul, hUv, smul_smul, smul_smul] at hLHS
      have hdiff : (ω3 * lam - lam) • (C3 *ᵥ v) = 0 := by
        rw [sub_smul, hCv, smul_smul, smul_smul, show ω3 * lam * μ = ω3 * μ * lam by ring,
          hLHS, smul_smul, show lam * μ = μ * lam by ring, sub_self]
      rcases smul_eq_zero.mp hdiff with heq | hc0
      · have h1 : (ω3 - 1) * lam = 0 := by linear_combination heq
        exact ω3_ne_one (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hlam))
      · exact hCv0 hc0
    · rw [hw, Matrix.smul_mulVec, hCv, Matrix.mulVec_smul, hUv, smul_smul, smul_smul] at hLHS
      have hdiff : (ω3⁻¹ * lam - lam) • (C3 *ᵥ v) = 0 := by
        rw [sub_smul, hCv, smul_smul, smul_smul, show ω3⁻¹ * lam * μ = ω3⁻¹ * μ * lam by ring,
          hLHS, smul_smul, show lam * μ = μ * lam by ring, sub_self]
      rcases smul_eq_zero.mp hdiff with heq | hc0
      · have h1 : (ω3⁻¹ - 1) * lam = 0 := by linear_combination heq
        exact ω3_inv_ne_one (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hlam))
      · exact hCv0 hc0
  · dsimp only
    have h384 : (colourOrbT a 1 - colourOrbT a 0) ^ 2 + (colourOrbT a 2 - colourOrbT a 0) ^ 2 +
        (colourOrbT a 2 - colourOrbT a 1) ^ 2 = 384 := by
      rcases hT012 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · simp only [show colourOrbT a 2 - colourOrbT a 1 =
          (colourOrbT a 2 - colourOrbT a 0) - (colourOrbT a 1 - colourOrbT a 0) by ring, h1, h2]
        norm_num
    have h384q : (((colourOrbT a 1 : ℚ) - (colourOrbT a 0 : ℚ)) ^ 2 +
        ((colourOrbT a 2 : ℚ) - (colourOrbT a 0 : ℚ)) ^ 2 +
        ((colourOrbT a 2 : ℚ) - (colourOrbT a 1 : ℚ)) ^ 2) = 384 := by exact_mod_cast h384
    linarith [show (((colourOrbT a 0 : ℚ) - ((colourOrbT a 0 : ℚ) + (colourOrbT a 1 : ℚ) + (colourOrbT a 2 : ℚ)) / 3) ^ 2 +
        ((colourOrbT a 1 : ℚ) - ((colourOrbT a 0 : ℚ) + (colourOrbT a 1 : ℚ) + (colourOrbT a 2 : ℚ)) / 3) ^ 2 +
        ((colourOrbT a 2 : ℚ) - ((colourOrbT a 0 : ℚ) + (colourOrbT a 1 : ℚ) + (colourOrbT a 2 : ℚ)) / 3) ^ 2) / 3 =
        (((colourOrbT a 1 : ℚ) - (colourOrbT a 0 : ℚ)) ^ 2 +
        ((colourOrbT a 2 : ℚ) - (colourOrbT a 0 : ℚ)) ^ 2 +
        ((colourOrbT a 2 : ℚ) - (colourOrbT a 1 : ℚ)) ^ 2) / 9 by ring]

/-- **2. Weak doublet clock and shift (`64` ladder doublet roots).** -/
def S2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

def U2 (a : Vec8) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * (ownTime (frame4 a) : ℂ) / 24),
                    Complex.exp (2 * Real.pi * Complex.I * (ownTime (frame4 (mir (node 1) a)) : ℂ) / 24)]

private lemma pair_node1_eq (a : Vec8) : pair a (node 1) = 2 * a 1 - a 3 :=
  (Physics.Matter.TheFrameUnderTheCharges.pair_node a).2.1

private lemma ladder_p2_bounds :
    (rl.filter isOddN6).all (fun a =>
      decide (2 * a 1 - a 3 = 0 ∨ 2 * a 1 - a 3 = 1 ∨ 2 * a 1 - a 3 = -1)) = true := by
  decide +kernel

private lemma exp_step_twelve (m n : ℤ) (hd : n = m + 12 ∨ n = m - 12) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / 24) =
      -Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / 24) := by
  rcases hd with h | h <;> subst h
  · have harg : 2 * Real.pi * Complex.I * ((m + 12 : ℤ) : ℂ) / 24 =
        Real.pi * Complex.I + 2 * Real.pi * Complex.I * (m : ℂ) / 24 := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  · have harg : 2 * Real.pi * Complex.I * ((m - 12 : ℤ) : ℂ) / 24 =
        -(Real.pi * Complex.I) + 2 * Real.pi * Complex.I * (m : ℂ) / 24 := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring

lemma S2_sq : S2 * S2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [S2, Matrix.mul_apply, Fin.sum_univ_two]

lemma mir_node1_invol (a : Vec8) : mir (node 1) (mir (node 1) a) = a := by
  have hlin : pair (a - pair a (node 1) • node 1) (node 1) = -pair a (node 1) := by
    rw [pair_node1_eq, pair_node1_eq]
    simp [node]; ring
  ext i
  simp only [mir, Physics.Tick.TheSquareOfTheCopies.pairD_eq_pair]
  rw [hlin]
  simp

private lemma node1_perp :
    pair (node 1) (node 6) = 0 ∧ pair (node 1) (node 7) = 0 ∧
    pair (node 1) Physics.Tick.TickIsThreeClocks.theta = 0 ∧
    Physics.Tick.CountsOfARoot.daySum (node 1) = -3 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [Physics.Matter.TheFrameUnderTheCharges.daySum_eq_f08]; decide

/-- **2. Weak doublet clock and shift (`64` ladder doublet roots).** -/
theorem weak_clock_and_shift (a : Vec8) (ha : a ∈ rl) (hodd : isOddN6 a = true)
    (hw : pair a (node 1) ≠ 0) :
    (ownTime (frame4 (mir (node 1) a)) = ownTime (frame4 a) + 12 ∨
     ownTime (frame4 (mir (node 1) a)) = ownTime (frame4 a) - 12) ∧
    S2 * U2 a * S2 = -U2 a ∧
    (¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (∃ μ : ℂ, S2 *ᵥ v = μ • v) ∧ (∃ lam : ℂ, U2 a *ᵥ v = lam • v)) := by
  have hb := of_decide_eq_true
    (List.all_eq_true.1 ladder_p2_bounds a (List.mem_filter.2 ⟨ha, hodd⟩))
  rw [← pair_node1_eq] at hb
  have hpm : pair a (node 1) = 1 ∨ pair a (node 1) = -1 := by
    rcases hb with h | h | h
    · exact absurd h hw
    · exact Or.inl h
    · exact Or.inr h
  have hch := (charge_changes_only_the_own_time (node 1) a
    node1_perp.1 node1_perp.2.1 node1_perp.2.2.1).1
  rw [node1_perp.2.2.2] at hch
  have hT : ownTime (frame4 (mir (node 1) a)) = ownTime (frame4 a) + 12 ∨
      ownTime (frame4 (mir (node 1) a)) = ownTime (frame4 a) - 12 := by
    rcases hpm with h | h <;> rw [h] at hch
    · left; linarith
    · right; linarith
  have hU : S2 * U2 a * S2 = -U2 a := by
    have hexp := exp_step_twelve (ownTime (frame4 a)) (ownTime (frame4 (mir (node 1) a))) hT
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S2, U2, Matrix.mul_apply, Matrix.diagonal, hexp,
        Matrix.vecHead, Matrix.vecTail]
  refine ⟨hT, hU, ?_⟩
  rintro ⟨v, hv0, ⟨μ, hSv⟩, ⟨lam, hUv⟩⟩
  have hμ : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hSv
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = v := Matrix.one_mulVec v
    rw [← S2_sq, ← Matrix.mulVec_mulVec, hSv, Matrix.mulVec_zero] at h1
    exact hv0 h1.symm
  have hlam : lam ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hUv
    have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
    have hUi := congrFun hUv i
    fin_cases i <;> simp only [U2, Matrix.mulVec_diagonal, Pi.zero_apply] at hUi <;>
      exact hi ((mul_eq_zero.mp hUi).resolve_left (Complex.exp_ne_zero _))
  have hSv0 : S2 *ᵥ v ≠ 0 := by rw [hSv]; exact smul_ne_zero hμ hv0
  have hLHS : (S2 * U2 a * S2) *ᵥ (S2 *ᵥ v) = lam • (S2 *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (S2 * U2 a) S2 S2, S2_sq,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, hUv, Matrix.mulVec_smul]
  rw [hU, Matrix.neg_mulVec, hSv, Matrix.mulVec_smul, hUv, smul_smul, smul_smul] at hLHS
  have hdiff : ((2 : ℂ) * lam) • (S2 *ᵥ v) = 0 := by
    calc ((2 : ℂ) * lam) • (S2 *ᵥ v)
        = (lam * μ) • v + (lam * μ) • v := by
          rw [hSv, smul_smul, ← add_smul]; congr 1; ring
      _ = -((μ * lam) • v) + (lam * μ) • v := by rw [hLHS]
      _ = 0 := by
          rw [← neg_smul, ← add_smul, show -(μ * lam) + lam * μ = 0 by ring, zero_smul]
  rcases smul_eq_zero.mp hdiff with h2l | h0
  · exact hlam (by
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h2l).resolve_left h2ne)
  · exact hSv0 h0

/-- **3 (DEEP): Deutsch's entropic uncertainty bound for the `3 × 3` Fourier pair `F3`.**
    For any unit vector `ψ : Fin 3 → ℂ` and `φ = F3 *ᵥ ψ` (`F3_{jk} = ω^{jk}/√3`),
    `p_k = ‖ψ k‖²`, `q_j = ‖φ j‖²`:
    `∑ k, -(p_k log p_k) + ∑ j, -(q_j log q_j) ≥ -2 * log ((1 + 1 / √3) / 2)`.
    (The sharp Maassen-Uffink bound `ln 3` needs Riesz-Thorin `ℓ^p → ℓ^q` interpolation,
    which is missing from Mathlib.) -/
def F3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun j k => (1 / (Real.sqrt 3 : ℂ)) * ω3 ^ (j.1 * k.1)

private lemma norm_F3_entry (j k : Fin 3) : ‖F3 j k‖ = 1 / Real.sqrt 3 := by
  have hω : ‖ω3‖ = 1 := by
    unfold ω3
    have harg : (2 * Real.pi * Complex.I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  simp only [F3, Matrix.of_apply, norm_mul, norm_div, norm_one, norm_pow, hω, one_pow, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hs3.le]

private lemma sum_F3_row_sq (j : Fin 3) : (∑ k : Fin 3, ‖F3 j k‖ ^ 2) = 1 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp_rw [norm_F3_entry, Fin.sum_univ_three, div_pow, one_pow, h3]
  norm_num

private lemma F3_orth (k l : Fin 3) :
    (∑ j : Fin 3, starRingEnd ℂ (F3 j k) * F3 j l) = if k = l then 1 else 0 := by
  have hωc : starRingEnd ℂ ω3 = ω3⁻¹ := by
    unfold ω3
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hωsum : 1 + ω3 + ω3 ^ 2 = 0 := by
    have h0 : ω3 ^ 3 - 1 = (ω3 - 1) * (1 + ω3 + ω3 ^ 2) := by ring
    rw [ω3_cube, sub_self] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (sub_ne_zero.mpr ω3_ne_one)
  have hωinv : ω3⁻¹ = ω3 ^ 2 := by
    apply inv_eq_of_mul_eq_one_left
    calc ω3 ^ 2 * ω3 = ω3 ^ 3 := by ring
      _ = 1 := ω3_cube
  have h4 : ω3 ^ 4 = ω3 := by calc ω3 ^ 4 = ω3 ^ 3 * ω3 := by ring
    _ = 1 * ω3 := by rw [ω3_cube]
    _ = ω3 := one_mul _
  have h5 : ω3 ^ 5 = ω3 ^ 2 := by calc ω3 ^ 5 = ω3 ^ 3 * ω3 ^ 2 := by ring
    _ = 1 * ω3 ^ 2 := by rw [ω3_cube]
    _ = ω3 ^ 2 := one_mul _
  have h6 : ω3 ^ 6 = 1 := by calc ω3 ^ 6 = (ω3 ^ 3) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [ω3_cube]
    _ = 1 := one_pow 2
  have h8 : ω3 ^ 8 = ω3 ^ 2 := by calc ω3 ^ 8 = (ω3 ^ 3) ^ 2 * ω3 ^ 2 := by ring
    _ = 1 ^ 2 * ω3 ^ 2 := by rw [ω3_cube]
    _ = ω3 ^ 2 := by ring
  have h9 : ω3 ^ 9 = 1 := by calc ω3 ^ 9 = (ω3 ^ 3) ^ 3 := by ring
    _ = 1 ^ 3 := by rw [ω3_cube]
    _ = 1 := one_pow 3
  have h10 : ω3 ^ 10 = ω3 := by calc ω3 ^ 10 = ω3 ^ 9 * ω3 := by ring
    _ = 1 * ω3 := by rw [h9]
    _ = ω3 := one_mul _
  have h12 : ω3 ^ 12 = 1 := by calc ω3 ^ 12 = (ω3 ^ 3) ^ 4 := by ring
    _ = 1 ^ 4 := by rw [ω3_cube]
    _ = 1 := one_pow 4
  have hs3ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  fin_cases k <;> fin_cases l <;>
    simp [F3, Fin.sum_univ_three, hωc, hωinv]
  all_goals (
    ring_nf
    try simp only [ω3_cube, h4, h5, h6, h8, h10, h12]
    field_simp [hs3ne]
    try rw [h3]
    try norm_num
    try (ring_nf; try linear_combination (1 : ℂ) * hωsum))

private lemma F3_unitary_sum_q (ψ : Fin 3 → ℂ) (hunit : (∑ k : Fin 3, ‖ψ k‖ ^ 2) = 1) :
    (∑ j : Fin 3, ‖(F3 *ᵥ ψ) j‖ ^ 2) = 1 := by
  have hnormSq : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = starRingEnd ℂ z * z := by
    intro z; rw [mul_comm, Complex.mul_conj']
  have hterm : ∀ j k l : Fin 3,
      starRingEnd ℂ (F3 j k) * starRingEnd ℂ (ψ k) * (F3 j l * ψ l) =
      (starRingEnd ℂ (ψ k) * ψ l) * (starRingEnd ℂ (F3 j k) * F3 j l) := fun _ _ _ => by ring
  have hC : (∑ j : Fin 3, (‖(F3 *ᵥ ψ) j‖ ^ 2 : ℂ)) = (∑ k : Fin 3, (‖ψ k‖ ^ 2 : ℂ)) := by
    simp_rw [hnormSq]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, hterm]
    rw [Finset.sum_comm]
    have hswap : ∀ k : Fin 3,
        (∑ j : Fin 3, ∑ l : Fin 3, (starRingEnd ℂ (ψ l) * ψ k) * (starRingEnd ℂ (F3 j l) * F3 j k)) =
        starRingEnd ℂ (ψ k) * ψ k := fun k => by
      rw [Finset.sum_comm]
      have h2 : ∀ l : Fin 3,
          (∑ j : Fin 3, (starRingEnd ℂ (ψ l) * ψ k) * (starRingEnd ℂ (F3 j l) * F3 j k)) =
          (starRingEnd ℂ (ψ l) * ψ k) * (if l = k then 1 else 0) := fun l => by
        rw [← Finset.mul_sum, F3_orth l k]
      exact (Finset.sum_congr rfl fun l _ => h2 l).trans (by simp)
    exact Finset.sum_congr rfl fun k _ => hswap k
  have hR : (∑ j : Fin 3, ‖(F3 *ᵥ ψ) j‖ ^ 2) = ∑ k : Fin 3, ‖ψ k‖ ^ 2 := by
    exact_mod_cast congrArg Complex.re hC
  linarith

lemma deutsch_entropic_bound_3 (ψ : Fin 3 → ℂ) (hunit : (∑ k : Fin 3, ‖ψ k‖ ^ 2) = 1) :
    -2 * Real.log ((1 + 1 / Real.sqrt 3) / 2) ≤
      (∑ k : Fin 3, -(‖ψ k‖ ^ 2 * Real.log (‖ψ k‖ ^ 2))) +
        (∑ j : Fin 3, -(‖(F3 *ᵥ ψ) j‖ ^ 2 * Real.log (‖(F3 *ᵥ ψ) j‖ ^ 2))) := by
  let φ := F3 *ᵥ ψ
  let p := fun k => ‖ψ k‖ ^ 2
  let q := fun j => ‖φ j‖ ^ 2
  change -2 * Real.log ((1 + 1 / Real.sqrt 3) / 2) ≤
    (∑ k : Fin 3, -(p k * Real.log (p k))) + (∑ j : Fin 3, -(q j * Real.log (q j)))
  have hp_nn : ∀ k, 0 ≤ p k := fun k => sq_nonneg _
  have hq_nn : ∀ j, 0 ≤ q j := fun j => sq_nonneg _
  have hq_sum : (∑ j : Fin 3, q j) = 1 := F3_unitary_sum_q ψ hunit
  have hp_le : ∀ k, p k ≤ 1 := fun k => by
    have := Finset.single_le_sum (fun m _ => hp_nn m) (Finset.mem_univ k)
    linarith
  have hprod_bound : ∀ k j : Fin 3, p k * q j ≤ ((1 + 1 / Real.sqrt 3) / 2) ^ 2 := by
    intro k j
    have hcs : ‖∑ m ∈ Finset.univ.erase k, F3 j m * ψ m‖ ^ 2 ≤
        (∑ m ∈ Finset.univ.erase k, ‖F3 j m‖ ^ 2) * (∑ m ∈ Finset.univ.erase k, ‖ψ m‖ ^ 2) := by
      have h1 := norm_sum_le (Finset.univ.erase k) (fun m => F3 j m * ψ m)
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase k) (fun m => ‖F3 j m‖) (fun m => ‖ψ m‖)
      have h3 : ∑ m ∈ Finset.univ.erase k, ‖F3 j m * ψ m‖ =
          ∑ m ∈ Finset.univ.erase k, ‖F3 j m‖ * ‖ψ m‖ := by
        refine Finset.sum_congr rfl fun m _ => norm_mul _ _
      rw [← h3] at h2
      have hnn : 0 ≤ ∑ m ∈ Finset.univ.erase k, ‖F3 j m * ψ m‖ :=
        Finset.sum_nonneg fun m _ => norm_nonneg _
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hF_rest : ∑ m ∈ Finset.univ.erase k, ‖F3 j m‖ ^ 2 = 2 / 3 := by
      have hs := sum_F3_row_sq j
      rw [← Finset.add_sum_erase Finset.univ (fun m => ‖F3 j m‖ ^ 2) (Finset.mem_univ k)] at hs
      have hk : ‖F3 j k‖ ^ 2 = 1 / 3 := by
        rw [norm_F3_entry, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hψ_rest : ∑ m ∈ Finset.univ.erase k, ‖ψ m‖ ^ 2 = 1 - p k := by
      have hs := hunit
      rw [← Finset.add_sum_erase Finset.univ (fun m => ‖ψ m‖ ^ 2) (Finset.mem_univ k)] at hs
      change p k + ∑ m ∈ Finset.univ.erase k, ‖ψ m‖ ^ 2 = 1 at hs
      linarith
    have hsplit : φ j = F3 j k * ψ k + ∑ m ∈ Finset.univ.erase k, F3 j m * ψ m := by
      simp only [φ, Matrix.mulVec, dotProduct]
      exact (Finset.add_sum_erase Finset.univ (fun m => F3 j m * ψ m) (Finset.mem_univ k)).symm
    have htri : ‖φ j‖ ≤ (1 / Real.sqrt 3) * ‖ψ k‖ + Real.sqrt (2 / 3 * (1 - p k)) := by
      calc ‖φ j‖ = ‖F3 j k * ψ k + ∑ m ∈ Finset.univ.erase k, F3 j m * ψ m‖ := by rw [hsplit]
        _ ≤ ‖F3 j k * ψ k‖ + ‖∑ m ∈ Finset.univ.erase k, F3 j m * ψ m‖ := norm_add_le _ _
        _ = (1 / Real.sqrt 3) * ‖ψ k‖ + ‖∑ m ∈ Finset.univ.erase k, F3 j m * ψ m‖ := by
            rw [norm_mul, norm_F3_entry]
        _ ≤ (1 / Real.sqrt 3) * ‖ψ k‖ + Real.sqrt (2 / 3 * (1 - p k)) := by
            have hsq : ‖∑ m ∈ Finset.univ.erase k, F3 j m * ψ m‖ ≤
                Real.sqrt (2 / 3 * (1 - p k)) := by
              apply Real.le_sqrt_of_sq_le
              rw [hF_rest, hψ_rest] at hcs
              exact hcs
            gcongr
    have hmul : ‖ψ k‖ * ‖φ j‖ ≤ (1 + 1 / Real.sqrt 3) / 2 := by
      have h1 : ‖ψ k‖ * ‖φ j‖ ≤ (1 / Real.sqrt 3) * p k + ‖ψ k‖ * Real.sqrt (2 / 3 * (1 - p k)) := by
        have := mul_le_mul_of_nonneg_left htri (norm_nonneg (ψ k))
        calc ‖ψ k‖ * ‖φ j‖ ≤ ‖ψ k‖ * ((1 / Real.sqrt 3) * ‖ψ k‖ + Real.sqrt (2 / 3 * (1 - p k))) := this
          _ = (1 / Real.sqrt 3) * p k + ‖ψ k‖ * Real.sqrt (2 / 3 * (1 - p k)) := by
              simp only [p]; ring
      have h2 : ‖ψ k‖ * Real.sqrt (2 / 3 * (1 - p k)) ≤ (1 + 1 / Real.sqrt 3) / 2 - (1 / Real.sqrt 3) * p k := by
        have hc : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have hsq_le : (‖ψ k‖ * Real.sqrt (2 / 3 * (1 - p k))) ^ 2 ≤
            ((1 + 1 / Real.sqrt 3) / 2 - (1 / Real.sqrt 3) * p k) ^ 2 := by
          have hrhs_nn : 0 ≤ 2 / 3 * (1 - p k) := by
            have := hp_le k; positivity
          rw [mul_pow, Real.sq_sqrt hrhs_nn]
          have hpk : ‖ψ k‖ ^ 2 = p k := rfl
          rw [hpk]
          nlinarith [hc, sq_nonneg (1 + 1 / Real.sqrt 3 - 2 * p k)]
        have hrhs_pos : 0 ≤ (1 + 1 / Real.sqrt 3) / 2 - (1 / Real.sqrt 3) * p k := by
          have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          have h13 : 1 / Real.sqrt 3 ≤ 1 := div_le_one_of_le₀ hs3 (by positivity)
          have hpk13 : (1 / Real.sqrt 3) * p k ≤ 1 / Real.sqrt 3 := by
            calc (1 / Real.sqrt 3) * p k ≤ (1 / Real.sqrt 3) * 1 :=
                  mul_le_mul_of_nonneg_left (hp_le k) (by positivity)
              _ = 1 / Real.sqrt 3 := mul_one _
          linarith
        exact le_of_sq_le_sq hsq_le hrhs_pos
      linarith
    have hnn_prod : 0 ≤ ‖ψ k‖ * ‖φ j‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc p k * q j = (‖ψ k‖ * ‖φ j‖) ^ 2 := by simp only [p, q]; ring
      _ ≤ ((1 + 1 / Real.sqrt 3) / 2) ^ 2 := pow_le_pow_left₀ hnn_prod hmul 2
  have hlog_bd : ∀ k j : Fin 3,
      p k * q j * (-2 * Real.log ((1 + 1 / Real.sqrt 3) / 2)) ≤
      -(p k * q j * Real.log (p k)) - p k * q j * Real.log (q j) := by
    intro k j
    by_cases hp0 : p k = 0
    · simp [hp0]
    by_cases hq0 : q j = 0
    · simp [hq0]
    have hp_pos : 0 < p k := lt_of_le_of_ne (hp_nn k) (Ne.symm hp0)
    have hq_pos : 0 < q j := lt_of_le_of_ne (hq_nn j) (Ne.symm hq0)
    have hCpos : 0 < (1 + 1 / Real.sqrt 3) / 2 := by positivity
    have hle := Real.log_le_log (mul_pos hp_pos hq_pos) (hprod_bound k j)
    have hlog1 := Real.log_mul hp_pos.ne' hq_pos.ne'
    have hlog2 : Real.log (((1 + 1 / Real.sqrt 3) / 2) ^ 2) =
        2 * Real.log ((1 + 1 / Real.sqrt 3) / 2) := by
      rw [Real.log_pow]; norm_num
    rw [hlog1, hlog2] at hle
    have hpq_nn : 0 ≤ p k * q j := mul_nonneg (hp_nn k) (hq_nn j)
    nlinarith
  have hsum_ineq :
      (∑ k : Fin 3, ∑ j : Fin 3, p k * q j * (-2 * Real.log ((1 + 1 / Real.sqrt 3) / 2))) ≤
      ∑ k : Fin 3, ∑ j : Fin 3, (-(p k * q j * Real.log (p k)) - p k * q j * Real.log (q j)) :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hlog_bd k j
  have hp_sum : ∑ k : Fin 3, p k = 1 := hunit
  have hLHS : (∑ k : Fin 3, ∑ j : Fin 3, p k * q j * (-2 * Real.log ((1 + 1 / Real.sqrt 3) / 2))) =
      -2 * Real.log ((1 + 1 / Real.sqrt 3) / 2) := by
    have hinner : ∀ k : Fin 3,
        (∑ j : Fin 3, p k * q j * (-2 * Real.log ((1 + 1 / Real.sqrt 3) / 2))) =
          p k * (-2 * Real.log ((1 + 1 / Real.sqrt 3) / 2)) := by
      intro k
      have hfactor : (∑ j : Fin 3, p k * q j * (-2 * Real.log ((1 + 1 / Real.sqrt 3) / 2))) =
          (p k * (-2 * Real.log ((1 + 1 / Real.sqrt 3) / 2))) * ∑ j : Fin 3, q j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor, hq_sum, mul_one]
    simp_rw [hinner, ← Finset.sum_mul, hp_sum, one_mul]
  have hRHS : (∑ k : Fin 3, ∑ j : Fin 3, (-(p k * q j * Real.log (p k)) - p k * q j * Real.log (q j))) =
      (∑ k : Fin 3, -(p k * Real.log (p k))) + (∑ j : Fin 3, -(q j * Real.log (q j))) := by
    simp_rw [Finset.sum_sub_distrib]
    have h1 : (∑ k : Fin 3, ∑ j : Fin 3, -(p k * q j * Real.log (p k))) =
        ∑ k : Fin 3, -(p k * Real.log (p k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have : (∑ j : Fin 3, -(p k * q j * Real.log (p k))) =
          -(p k * Real.log (p k)) * ∑ j : Fin 3, q j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hq_sum, mul_one]
    have h2 : (∑ k : Fin 3, ∑ j : Fin 3, p k * q j * Real.log (q j)) =
        ∑ j : Fin 3, q j * Real.log (q j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (∑ k : Fin 3, p k * q j * Real.log (q j)) =
          (∑ k : Fin 3, p k) * (q j * Real.log (q j)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, hunit, one_mul]
    rw [h1, h2]
    simp only [Finset.sum_neg_distrib, sub_eq_add_neg]
  linarith

theorem witness_clock_and_shift :
    let q : Vec8 := ![0, 0, 0, 1, 1, 1, 0, 0]
    let e : Vec8 := ![1, 1, 2, 3, 2, 1, 0, 0]
    q ∈ rl ∧ ¬ (pair q (node 0) = 0 ∧ pair q (node 2) = 0) ∧ ¬ inColourPlane q ∧
    e ∈ rl ∧ isOddN6 e = true ∧ pair e (node 1) ≠ 0 := by
  refine ⟨by decide +kernel, by decide, by decide, by decide +kernel, by decide, by decide⟩

end

end Physics.Matter.AClockAndAShift

#print axioms Physics.Matter.AClockAndAShift.colour_clock_and_shift
#print axioms Physics.Matter.AClockAndAShift.weak_clock_and_shift
#print axioms Physics.Matter.AClockAndAShift.deutsch_entropic_bound_3
#print axioms Physics.Matter.AClockAndAShift.witness_clock_and_shift
