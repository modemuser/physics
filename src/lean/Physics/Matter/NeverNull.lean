import Mathlib
import Physics.Tick.TheLadderOfFour
import Physics.Tick.TheArrangementRoundTheSquare
import Physics.Matter.AveragedFrame

/-!
# Null-Interval Obstructions and Multi-Root Exception (`NeverNull`)

**Records:** CRY-1612
**Shows:**
- Proves the main results (single_root_never_null, multi_root_null_iff, sq_mod_eq, mod3_sq_zero, mod5_sq_zero, no_null_of_not_fifteen_dvd, fifteen_roots_null_counterexample, mod3_sum_sq) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.NeverNull

open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8 sMat mulVec8 pair8)
open Physics.Stack.TheLatchTurnsInFour (dayVec)
open Physics.Tick.TheSquareOfTheCopies (C4)
open Physics.Tick.TheLadderOfFour (isOddN6)
open Physics.Tick.TheArrangementRoundTheSquare (dayTuple4 min4)
open Physics.Matter.AveragedFrame (tupleInterval tupleTime)

theorem single_root_never_null (T : ℤ) :
    -(3 / 4 : ℚ) * (T : ℚ) ^ 2 + 5 ≠ 0 := by
  intro h
  have hZ : 3 * T ^ 2 = 20 := by
    have h4 : (-(3 : ℚ) * (T : ℚ) ^ 2 + 20) = 0 := by linarith
    exact_mod_cast (by linarith : (3 : ℚ) * (T : ℚ) ^ 2 = 20)
  omega

theorem multi_root_null_iff (m : ℕ) (T : ℤ) :
    (-(3 / 4 : ℚ) * (T : ℚ) ^ 2 + 5 * (m : ℚ) = 0) ↔ 3 * T ^ 2 = 20 * (m : ℤ) := by
  constructor
  · intro h
    have hQ : (3 : ℚ) * (T : ℚ) ^ 2 = 20 * (m : ℚ) := by linarith
    exact_mod_cast hQ
  · intro h
    have hQ : (3 : ℚ) * (T : ℚ) ^ 2 = 20 * (m : ℚ) := by exact_mod_cast h
    linarith

private lemma sq_mod_eq (x k : ℤ) : x ^ 2 % k = (x % k) ^ 2 % k := by
  have hx := Int.emod_add_mul_ediv x k
  conv_lhs => rw [← hx]
  have heq : (x % k + k * (x / k)) ^ 2 = (x % k) ^ 2 + k * (2 * (x / k) * (x % k) + k * (x / k) ^ 2) := by
    ring
  rw [heq, Int.add_mul_emod_self_left]

private lemma mod3_sq_zero {x : ℤ} (hx : x ^ 2 % 3 = 0) : x % 3 = 0 := by
  have hsq : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := sq_mod_eq x 3
  have hm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hm with h | h | h
  · exact h
  · exfalso; rw [h] at hsq; omega
  · exfalso; rw [h] at hsq; omega

private lemma mod5_sq_zero {x : ℤ} (hx : x ^ 2 % 5 = 0) : x % 5 = 0 := by
  have hsq : x ^ 2 % 5 = (x % 5) ^ 2 % 5 := sq_mod_eq x 5
  have hm : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases hm with h | h | h | h | h
  · exact h
  · exfalso; rw [h] at hsq; omega
  · exfalso; rw [h] at hsq; omega
  · exfalso; rw [h] at hsq; omega
  · exfalso; rw [h] at hsq; omega

theorem no_null_of_not_fifteen_dvd (m : ℕ) (T : ℤ)
    (h : -(3 / 4 : ℚ) * (T : ℚ) ^ 2 + 5 * (m : ℚ) = 0) : 15 ∣ m := by
  have hZ := (multi_root_null_iff m T).mp h
  have hm3 : ((m : ℤ) % 3) = 0 := by omega
  have ht5sq : (T ^ 2) % 5 = 0 := by omega
  have ht5 : T % 5 = 0 := mod5_sq_zero ht5sq
  obtain ⟨k, hk⟩ : ∃ k : ℤ, T = 5 * k := ⟨T / 5, by omega⟩
  rw [hk] at hZ
  have hmul : 20 * (m : ℤ) = 5 * (15 * k ^ 2) := by linarith
  have hm5 : (m : ℤ) % 5 = 0 := by omega
  omega

/-- Explicit counterexample to unqualified `CRY-1520` for `m > 1`:
    `m = 15`, `T = 10` gives `-(3/4) * 10² + 5 * 15 = 0`, realized by `10` roots with `F = -1`
    (`T = 2`) and `5` roots with `F = -2` (`T = -2`). -/
theorem fifteen_roots_null_counterexample :
    -(3 / 4 : ℚ) * (10 : ℚ) ^ 2 + 5 * (15 : ℚ) = 0 ∧
    (10 : ℤ) * (4 * (-1) + 6) + 5 * (4 * (-2) + 6) = 10 ∧
    (∃ v ∈ rl, isOddN6 v = true ∧ min4 (dayTuple4 C4 v) = -1) ∧
    (∃ v ∈ rl, isOddN6 v = true ∧ min4 (dayTuple4 C4 v) = -2) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have h : (rl.any fun v => isOddN6 v && decide (min4 (dayTuple4 C4 v) = -1)) = true := by
      decide +kernel
    obtain ⟨v, hv, hvb⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvb
    exact ⟨v, hv, hvb.1, hvb.2⟩
  · have h : (rl.any fun v => isOddN6 v && decide (min4 (dayTuple4 C4 v) = -2)) = true := by
      decide +kernel
    obtain ⟨v, hv, hvb⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvb
    exact ⟨v, hv, hvb.1, hvb.2⟩

private lemma mod3_sum_sq {a b c : ℤ} (h : a ^ 2 + b ^ 2 = 3 * c ^ 2) :
    a % 3 = 0 ∧ b % 3 = 0 := by
  have ha : a ^ 2 % 3 = (a % 3) ^ 2 % 3 := sq_mod_eq a 3
  have hb : b ^ 2 % 3 = (b % 3) ^ 2 % 3 := sq_mod_eq b 3
  have hma : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hmb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hmod : (a ^ 2 + b ^ 2) % 3 = 0 := by rw [h]; omega
  rcases hma with ha0 | ha0 | ha0 <;> rcases hmb with hb0 | hb0 | hb0
  · exact ⟨ha0, hb0⟩
  all_goals (exfalso; rw [ha0] at ha; rw [hb0] at hb; omega)

private lemma sum_two_sq_eq_three_mul :
    ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs ≤ n →
      a ^ 2 + b ^ 2 = 3 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0 := by
  intro n
  induction n with
  | zero =>
    intro a b c hn _
    have ha : a.natAbs = 0 := by omega
    have hb : b.natAbs = 0 := by omega
    have hc : c.natAbs = 0 := by omega
    exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb, Int.natAbs_eq_zero.mp hc⟩
  | succ m ih =>
    intro a b c hn h
    by_cases hzero : a = 0 ∧ b = 0 ∧ c = 0
    · exact hzero
    · obtain ⟨ha3, hb3⟩ := mod3_sum_sq h
      obtain ⟨a1, rfl⟩ : ∃ a1 : ℤ, a = 3 * a1 := ⟨a / 3, by omega⟩
      obtain ⟨b1, rfl⟩ : ∃ b1 : ℤ, b = 3 * b1 := ⟨b / 3, by omega⟩
      have hc2 : c ^ 2 = 3 * (a1 ^ 2 + b1 ^ 2) := by linarith
      have hc3sq : c ^ 2 % 3 = 0 := by rw [hc2]; omega
      have hc3 := mod3_sq_zero hc3sq
      obtain ⟨c1, rfl⟩ : ∃ c1 : ℤ, c = 3 * c1 := ⟨c / 3, by omega⟩
      have h1 : a1 ^ 2 + b1 ^ 2 = 3 * c1 ^ 2 := by linarith
      have hlt : a1.natAbs + b1.natAbs + c1.natAbs ≤ m := by
        have hpos : 0 < a1.natAbs + b1.natAbs + c1.natAbs := by
          by_contra h0
          have ha0 : a1 = 0 := Int.natAbs_eq_zero.mp (by omega)
          have hb0 : b1 = 0 := Int.natAbs_eq_zero.mp (by omega)
          have hc0 : c1 = 0 := Int.natAbs_eq_zero.mp (by omega)
          exact hzero ⟨by simp [ha0], by simp [hb0], by simp [hc0]⟩
        have h3a : (3 * a1).natAbs = 3 * a1.natAbs := by simp [Int.natAbs_mul]
        have h3b : (3 * b1).natAbs = 3 * b1.natAbs := by simp [Int.natAbs_mul]
        have h3c : (3 * c1).natAbs = 3 * c1.natAbs := by simp [Int.natAbs_mul]
        omega
      obtain ⟨ha1, hb1, hc1⟩ := ih a1 b1 c1 hlt h1
      exact ⟨by simp [ha1], by simp [hb1], by simp [hc1]⟩

/-- Latch Diophantine obstruction (`CRY-1499`): `3(2A)² = 4p² + 9q²` has only `(0, 0, 0)`. -/
theorem latch_diophantine_only_zero (A p q : ℤ)
    (h : 3 * (2 * A) ^ 2 = 4 * p ^ 2 + 9 * q ^ 2) : A = 0 ∧ p = 0 ∧ q = 0 := by
  have hp3sq : p ^ 2 % 3 = 0 := by
    have : 4 * p ^ 2 = 3 * (4 * A ^ 2 - 3 * q ^ 2) := by linarith
    omega
  have hp3 := mod3_sq_zero hp3sq
  obtain ⟨p1, rfl⟩ : ∃ p1 : ℤ, p = 3 * p1 := ⟨p / 3, by omega⟩
  have hq2 : q ^ 2 % 2 = 0 := by
    have : 9 * q ^ 2 = 2 * (6 * A ^ 2 - 18 * p1 ^ 2) := by linarith
    omega
  have hq2' : q % 2 = 0 := by
    have hsq : q ^ 2 % 2 = (q % 2) ^ 2 % 2 := sq_mod_eq q 2
    have : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases this with h0 | h1
    · exact h0
    · exfalso; rw [h1] at hsq; omega
  obtain ⟨q1, rfl⟩ : ∃ q1 : ℤ, q = 2 * q1 := ⟨q / 2, by omega⟩
  have hA2 : A ^ 2 = 3 * (p1 ^ 2 + q1 ^ 2) := by linarith
  have hA3 := mod3_sq_zero (by rw [hA2]; omega)
  obtain ⟨A1, rfl⟩ : ∃ A1 : ℤ, A = 3 * A1 := ⟨A / 3, by omega⟩
  have hstep : p1 ^ 2 + q1 ^ 2 = 3 * A1 ^ 2 := by linarith
  obtain ⟨hp1, hq1, hA1⟩ :=
    sum_two_sq_eq_three_mul (p1.natAbs + q1.natAbs + A1.natAbs) p1 q1 A1 le_rfl hstep
  exact ⟨by simp [hA1], by simp [hp1], by simp [hq1]⟩

def latchTuple4 (v : Vec8) : ℤ × ℤ × ℤ × ℤ :=
  let v1 := mulVec8 (sMat 0) v
  let v12 := mulVec8 (sMat 0) (mulVec8 (sMat 1) v)
  let v2 := mulVec8 (sMat 1) v
  (pair8 v dayVec, pair8 v1 dayVec, pair8 v12 dayVec, pair8 v2 dayVec)

/-- Over all `240` roots in `rl`, under `I`, `C4`, `s_2` (`sMat 1`), and `latchTuple4`:
    **zero** roots produce a nonzero null frame (`2` zero frames for `dayTuple4 C4`,
    `4` zero frames + `188` timelike + `48` spacelike for `latchTuple4`). -/
theorem no_nonzero_null_frames_240 :
    (rl.filter fun v => decide (tupleInterval (dayTuple4 C4 v) = 0 ∧ dayTuple4 C4 v ≠ (0, 0, 0, 0))).length = 0 ∧
    (rl.filter fun v => decide (dayTuple4 C4 v = (0, 0, 0, 0))).length = 2 ∧
    (rl.filter fun v => decide (tupleInterval (dayTuple4 C4 (mulVec8 (sMat 1) v)) = 0 ∧
      dayTuple4 C4 (mulVec8 (sMat 1) v) ≠ (0, 0, 0, 0))).length = 0 ∧
    (rl.filter fun v => decide (tupleInterval (latchTuple4 v) = 0 ∧ latchTuple4 v ≠ (0, 0, 0, 0))).length = 0 ∧
    (rl.filter fun v => decide (latchTuple4 v = (0, 0, 0, 0))).length = 4 ∧
    (rl.filter fun v => decide (tupleInterval (latchTuple4 v) < 0)).length = 188 ∧
    (rl.filter fun v => decide (0 < tupleInterval (latchTuple4 v))).length = 48 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Physics.Matter.NeverNull
