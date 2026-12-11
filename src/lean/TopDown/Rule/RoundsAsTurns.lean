import Mathlib
import TopDown.Rule.TickAsRounds

/-!
# The rounds of a place as turns by an eighth (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-393, BOT-394, BOT-395
**Shows:**
- Formalises top-down statements including S1_eq, S2_eq, S3_eq, nots_per_round, L_sq, L_anti.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.RoundsAsTurns

open Matrix TopDown.Rule.TickAsRounds

/-- Plus one, or minus one for `true`. -/
def sg (b : Bool) : ℤ := if b then -1 else 1

/-- Unit 1: flip sign 1, sign `sg s₁` of the link it came from. -/
def L1 : Matrix Link Link ℤ := fun s t => if s = (!t.1, t.2.1, t.2.2) then sg t.1 else 0
/-- Unit 2: flip sign 2, with the signs of 1 and 2. -/
def L2 : Matrix Link Link ℤ :=
  fun s t => if s = (t.1, !t.2.1, t.2.2) then sg t.1 * sg t.2.1 else 0
/-- Unit 3: flip sign 3, with the signs of 1, 2 and 3. -/
def L3 : Matrix Link Link ℤ :=
  fun s t => if s = (t.1, t.2.1, !t.2.2) then sg t.1 * sg t.2.1 * sg t.2.2 else 0

/-- NOTs on wires before round 1 (the wires whose sign 1 is minus). -/
def notBefore1 : Link → ℤ := fun t => if t.1 then -1 else 1
def notAfter1 : Link → ℤ := fun _ => 1
def notBefore2 : Link → ℤ := fun t => if t.2.1 && !t.1 then -1 else 1
def notAfter2 : Link → ℤ := fun t => if t.2.1 && t.1 then -1 else 1
def notBefore3 : Link → ℤ := fun t => if t.2.2 && (t.1 == t.2.1) then -1 else 1
def notAfter3 : Link → ℤ := fun t => if t.2.2 && (t.1 != t.2.1) then -1 else 1

/-- A round with its NOTs. -/
def S1 : Matrix Link Link ℤ := diagonal notAfter1 * round1 * diagonal notBefore1
def S2 : Matrix Link Link ℤ := diagonal notAfter2 * round2 * diagonal notBefore2
def S3 : Matrix Link Link ℤ := diagonal notAfter3 * round3 * diagonal notBefore3

/-- Three signed rounds taken in the order 1, 2, 3 (a tick, times `(sqrt 2)³`). -/
def T : Matrix Link Link ℤ := S1 * S2 * S3

theorem S1_eq : S1 = 1 + L1 := by unfold S1 L1 notBefore1 notAfter1 sg round1 sgn; decide
theorem S2_eq : S2 = 1 + L2 := by unfold S2 L2 notBefore2 notAfter2 sg round2 sgn; decide
theorem S3_eq : S3 = 1 + L3 := by unfold S3 L3 notBefore3 notAfter3 sg round3 sgn; decide

/-- Each round has four NOTs (one per pair of wires), twelve a tick. -/
theorem nots_per_round :
    (Finset.univ.filter (fun t : Link => notBefore1 t = -1)).card +
        (Finset.univ.filter (fun t : Link => notAfter1 t = -1)).card = 4 ∧
    (Finset.univ.filter (fun t : Link => notBefore2 t = -1)).card +
        (Finset.univ.filter (fun t : Link => notAfter2 t = -1)).card = 4 ∧
    (Finset.univ.filter (fun t : Link => notBefore3 t = -1)).card +
        (Finset.univ.filter (fun t : Link => notAfter3 t = -1)).card = 4 := by
  decide

theorem L_sq : L1 * L1 = -1 ∧ L2 * L2 = -1 ∧ L3 * L3 = -1 := by
  unfold L1 L2 L3 sg; decide

theorem L_anti :
    L1 * L2 = -(L2 * L1) ∧ L1 * L3 = -(L3 * L1) ∧ L2 * L3 = -(L3 * L2) := by
  unfold L1 L2 L3 sg; decide

/-- The signed rounds do not commute: the commutator is twice the product of the units. -/
theorem rounds_not_commute : S1 * S2 - S2 * S1 = 2 • (L1 * L2) ∧ S1 * S2 ≠ S2 * S1 := by
  rw [S1_eq, S2_eq]
  have h := L_anti.1
  constructor
  · simp only [mul_add, add_mul, one_mul, mul_one, h]
    abel_nf
  · unfold L1 L2 sg; decide

theorem rounds_not_anticommute : S1 * S2 + S2 * S1 ≠ 0 := by
  rw [S1_eq, S2_eq]; unfold L1 L2 sg; decide

/-- The three rounds in the other orders. -/
def T132 : Matrix Link Link ℤ := S1 * S3 * S2
def T213 : Matrix Link Link ℤ := S2 * S1 * S3
def T231 : Matrix Link Link ℤ := S2 * S3 * S1
def T312 : Matrix Link Link ℤ := S3 * S1 * S2
def T321 : Matrix Link Link ℤ := S3 * S2 * S1

/-- **The six orders give six different ticks.** -/
theorem six_orders_distinct :
    [T, T132, T213, T231, T312, T321].Nodup := by
  unfold T T132 T213 T231 T312 T321
  rw [S1_eq, S2_eq, S3_eq]
  unfold L1 L2 L3 sg; decide

/-- Every entry of the product of the three signed rounds is plus or minus one. -/
theorem tick_entries (s t : Link) : T s t = 1 ∨ T s t = -1 := by
  revert s t; unfold T; rw [S1_eq, S2_eq, S3_eq]; unfold L1 L2 L3 sg; decide

/-- **The tick is not the rule, nor a multiple of it.** -/
theorem tick_not_rule : ¬ ∃ c : ℝ, ∀ s t : Link, (T s t : ℝ) = c * (scatter8 s t : ℝ) := by
  rintro ⟨c, h⟩
  have h1 := h (false, false, false) (false, false, false)
  have h2 := h (false, false, false) (true, false, false)
  have e1 : scatter8 (false, false, false) (false, false, false) = -6 := by
    unfold scatter8; decide
  have e2 : scatter8 (false, false, false) (true, false, false) = 2 := by
    unfold scatter8; decide
  have a1 := tick_entries (false, false, false) (false, false, false)
  have a2 := tick_entries (false, false, false) (true, false, false)
  rw [e1] at h1
  rw [e2] at h2
  push_cast at h1 h2
  rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rw [a1] at h1 <;> rw [a2] at h2 <;>
    push_cast at h1 h2 <;> linarith

/-- **The tick times its transpose is eight.** -/
theorem tick_orthogonal : T * T.transpose = 8 • (1 : Matrix Link Link ℤ) := by
  unfold T; rw [S1_eq, S2_eq, S3_eq]; unfold L1 L2 L3 sg; decide

/-- **The rule is the tick, the NOR of the three signs, and the tick undone** (for this pattern of
NOTs, the one for the order 1, 2, 3). -/
theorem rule_is_tick_nor_tick_inverse :
    T * diagonal norSign * T.transpose = scatter8 := by
  unfold T; rw [S1_eq, S2_eq, S3_eq]; unfold L1 L2 L3 sg; decide

end TopDown.Rule.RoundsAsTurns
