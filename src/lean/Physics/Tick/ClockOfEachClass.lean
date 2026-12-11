import Mathlib
import Physics.Counts.ThreeCoordinates

/-!
# The Clock of Each Class (`ClockOfEachClass`)

**Records:** CRY-1589
**Shows:**
- Proves the main results (seven_classes_numbers, not_rat_sq_of_odd_two, N_is_rat_square_iff, class_24_6_triangle, class_10_20_two_ninths) on the module's objects.
**Does not show:**
- Why `α ω = 2/9` at `(10, 20)` agrees numerically with the Koide phase `2/9` of `H6`/`III.27` is a coincidence of fractions at this stage; the two structures live on different sides (counts vs `E12`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.ClockOfEachClass

open Physics.Counts.ThreeCoordinates

def uQ (E Q : ℚ) : ℚ := (Q - E) / (Q + E)
def NQ (E Q : ℚ) : ℚ := E / Q
def alphaQ (E Q : ℚ) : ℚ := E / (E + Q)
def omegaQ (E Q : ℚ) : ℚ := Q / (E + Q)
def spreadSqQ (E Q : ℚ) : ℚ := 4 * alphaQ E Q * omegaQ E Q

lemma seven_classes_numbers :
    (uQ 0 30 = 1 ∧ NQ 0 30 = 0 ∧ alphaQ 0 30 = 0 ∧ omegaQ 0 30 = 1 ∧ spreadSqQ 0 30 = 0) ∧
    (uQ 10 20 = 1 / 3 ∧ NQ 10 20 = 1 / 2 ∧ alphaQ 10 20 = 1 / 3 ∧ omegaQ 10 20 = 2 / 3 ∧ spreadSqQ 10 20 = 8 / 9) ∧
    (uQ 14 16 = 1 / 15 ∧ NQ 14 16 = 7 / 8 ∧ alphaQ 14 16 = 7 / 15 ∧ omegaQ 14 16 = 8 / 15 ∧ spreadSqQ 14 16 = 224 / 225) ∧
    (uQ 15 15 = 0 ∧ NQ 15 15 = 1 ∧ alphaQ 15 15 = 1 / 2 ∧ omegaQ 15 15 = 1 / 2 ∧ spreadSqQ 15 15 = 1) ∧
    (uQ 16 14 = -1 / 15 ∧ NQ 16 14 = 8 / 7 ∧ alphaQ 16 14 = 8 / 15 ∧ omegaQ 16 14 = 7 / 15 ∧ spreadSqQ 16 14 = 224 / 225) ∧
    (uQ 18 12 = -1 / 5 ∧ NQ 18 12 = 3 / 2 ∧ alphaQ 18 12 = 3 / 5 ∧ omegaQ 18 12 = 2 / 5 ∧ spreadSqQ 18 12 = 24 / 25) ∧
    (uQ 24 6 = -3 / 5 ∧ NQ 24 6 = 4 ∧ alphaQ 24 6 = 4 / 5 ∧ omegaQ 24 6 = 1 / 5 ∧ spreadSqQ 24 6 = 16 / 25) := by
  simp only [uQ, NQ, alphaQ, omegaQ, spreadSqQ]
  norm_num

private lemma not_rat_sq_of_odd_two {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hpar : padicValNat 2 m % 2 ≠ padicValNat 2 n % 2) :
    ¬ ∃ r : ℚ, r ^ 2 = (m : ℚ) / (n : ℚ) := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0] at hr
    have hmn : (m : ℚ) / (n : ℚ) = 0 := by linarith
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [div_eq_zero_iff] at hmn
    rcases hmn with hm0 | hn0'
    · exact hm (Nat.cast_eq_zero.mp hm0)
    · exact hn0 hn0'
  have hnum_ne : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hr0)
  have hden_ne : r.den ≠ 0 := r.den_nz
  have hq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hq] at hr
  have hden_q : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_ne
  have hn_q : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have heqZ : r.num ^ 2 * (n : ℤ) = (m : ℤ) * (r.den : ℤ) ^ 2 := by
    have hcross : (r.num : ℚ) ^ 2 * (n : ℚ) = (m : ℚ) * (r.den : ℚ) ^ 2 := by
      rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hden_q) hn_q] at hr
      exact hr
    exact_mod_cast hcross
  have heqN : r.num.natAbs ^ 2 * n = m * r.den ^ 2 := by
    have ha := congrArg Int.natAbs heqZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using ha
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlhs : padicValNat 2 (r.num.natAbs ^ 2 * n) =
      2 * padicValNat 2 r.num.natAbs + padicValNat 2 n := by
    rw [padicValNat.mul (pow_ne_zero 2 hnum_ne) hn, pow_two, padicValNat.mul hnum_ne hnum_ne]
    ring
  have hrhs : padicValNat 2 (m * r.den ^ 2) =
      padicValNat 2 m + 2 * padicValNat 2 r.den := by
    rw [padicValNat.mul hm (pow_ne_zero 2 hden_ne), pow_two, padicValNat.mul hden_ne hden_ne]
    ring
  rw [← heqN, hlhs] at hrhs
  omega

theorem N_is_rat_square_iff :
    (∃ r : ℚ, r ^ 2 = NQ 0 30) ∧
    (¬ ∃ r : ℚ, r ^ 2 = NQ 10 20) ∧
    (¬ ∃ r : ℚ, r ^ 2 = NQ 14 16) ∧
    (∃ r : ℚ, r ^ 2 = NQ 15 15) ∧
    (¬ ∃ r : ℚ, r ^ 2 = NQ 16 14) ∧
    (¬ ∃ r : ℚ, r ^ 2 = NQ 18 12) ∧
    (∃ r : ℚ, r ^ 2 = NQ 24 6) := by
  refine ⟨⟨0, by norm_num [NQ]⟩, ?_, ?_, ⟨1, by norm_num [NQ]⟩, ?_, ?_, ⟨2, by norm_num [NQ]⟩⟩
  · rw [show NQ 10 20 = (1 : ℕ) / (2 : ℕ) by norm_num [NQ]]
    exact not_rat_sq_of_odd_two (m := 1) (n := 2) (by decide) (by decide) (by norm_num [padicValNat])
  · rw [show NQ 14 16 = (7 : ℕ) / (8 : ℕ) by norm_num [NQ]]
    exact not_rat_sq_of_odd_two (m := 7) (n := 8) (by decide) (by decide) (by
      have h7 : padicValNat 2 7 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      have h8 : padicValNat 2 8 = 3 := by
        rw [show (8 : ℕ) = 2 ^ 3 from rfl, padicValNat.prime_pow 3]
      omega)
  · rw [show NQ 16 14 = (8 : ℕ) / (7 : ℕ) by norm_num [NQ]]
    exact not_rat_sq_of_odd_two (m := 8) (n := 7) (by decide) (by decide) (by
      have h7 : padicValNat 2 7 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      have h8 : padicValNat 2 8 = 3 := by
        rw [show (8 : ℕ) = 2 ^ 3 from rfl, padicValNat.prime_pow 3]
      omega)
  · rw [show NQ 18 12 = (3 : ℕ) / (2 : ℕ) by norm_num [NQ]]
    exact not_rat_sq_of_odd_two (m := 3) (n := 2) (by decide) (by decide) (by
      have h3 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      have h2 : padicValNat 2 2 = 1 := padicValNat.self (by decide)
      omega)

/-- The electron class `(24, 6)` has the exact `(3, 4, 5)` right triangle on `Hinge`:
    `sin θ = u = -3/5`, `cos θ = 4/5`, `N = 4`, `4 α ω = 16/25`. -/
theorem class_24_6_triangle (h : Hinge) (ha : h.alpha = 4 / 5) :
    h.omega = 1 / 5 ∧ h.u = -3 / 5 ∧ h.N = 4 ∧
    Real.sin h.theta = -3 / 5 ∧ Real.cos h.theta = 4 / 5 := by
  have ho : h.omega = 1 / 5 := by linarith [h.sum_one]
  have hu : h.u = -3 / 5 := by simp [Hinge.u, ha, ho]; norm_num
  have hN : h.N = 4 := by simp [Hinge.N, ha, ho]
  have hsin : Real.sin h.theta = -3 / 5 := by rw [h.sin_theta, hu]
  have hcos_pos : 0 < Real.cos h.theta := Real.cos_pos_of_mem_Ioo h.theta_mem_Ioo
  have hcos_sq : Real.cos h.theta ^ 2 = (4 / 5 : ℝ) ^ 2 := by
    have h4 := h.alpha_omega_eq_cos_sq_div_four
    rw [ha, ho] at h4
    linarith
  have hcos : Real.cos h.theta = 4 / 5 := by nlinarith
  exact ⟨ho, hu, hN, hsin, hcos⟩

/-- The gluon class `(10, 20)` has exact `α ω = 2/9`, `N = 1/2`, `u = 1/3`. -/
theorem class_10_20_two_ninths :
    alphaQ 10 20 * omegaQ 10 20 = 2 / 9 ∧
    NQ 10 20 = 1 / 2 ∧
    uQ 10 20 = 1 / 3 := by
  simp only [alphaQ, omegaQ, NQ, uQ]; norm_num

end Physics.Tick.ClockOfEachClass
