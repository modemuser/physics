import Mathlib
import Physics.Tick.CountsOfARoot
import Physics.Tick.TwoOrthogonalA4s

/-!
# The Seven Classes in the Tick's Frame (`ClassesInTheTicksFrame`)

**Records:** CRY-1588
**Shows:**
- Proves the main results (c5Tick_eq_CS5, E8_c5Tick_eq, y5Fast_eq, daySumFast_eq, five_daySum_eq, tickKindFast_eq, all_240_kind_class_match, kind_counts_fast) on the module's objects.
**Does not show:**
- Only `TickIsThreeClocks.W`'s frame (`STANDARD_ORDER`); does not prove equivalence with any physical Standard Model Lagrangian or exclude Reading B (`old_label`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.ClassesInTheTicksFrame

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TwoOrthogonalA4s (c5)
open Physics.Tick.CountsOfARoot

/-- The `core/labels.py` `CS5` tuple = `(c5 1, c5 0, c5 2, c5 3, c5 4)`. -/
def c5Tick : Fin 5 → Vec8
  | 0 => c5 1
  | 1 => c5 0
  | 2 => c5 2
  | 3 => c5 3
  | 4 => c5 4

lemma c5Tick_eq_CS5 :
    c5Tick 0 = ![-1, -2, -1, -5, -5, -2, -1, -2] ∧
    c5Tick 1 = ![-6, -7, -11, -15, -10, -7, -6, -2] ∧
    c5Tick 2 = ![4, 3, 4, 5, 5, 3, 4, 3] ∧
    c5Tick 3 = ![4, 8, 9, 15, 10, 8, 4, 3] ∧
    c5Tick 4 = ![-1, -2, -1, 0, 0, -2, -1, -2] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `5 * y_i = ⟨r, c5Tick i⟩`. -/
def y5 (r : Vec8) (i : Fin 5) : ℤ := pair r (c5Tick i)

private def c5Dual : Fin 5 → Fin 8 → ℤ
  | 0 => ![-1, 1, 4, -2, -3, 2, 2, -3]
  | 1 => ![-1, 1, -1, -2, 2, 2, -3, 2]
  | 2 => ![4, 1, -1, -2, 2, -3, 2, 2]
  | 3 => ![-1, 1, -1, 3, -3, 2, -3, 2]
  | 4 => ![-1, -4, -1, 3, 2, -3, 2, -3]

private lemma E8_c5Tick_eq (i : Fin 5) (j : Fin 8) :
    (E8 *ᵥ c5Tick i) j = c5Dual i j := by
  fin_cases i <;> fin_cases j <;> decide

private def y5Fast (r : Vec8) : Fin 5 → ℤ
  | 0 => -r 0 + r 1 + 4 * r 2 - 2 * r 3 - 3 * r 4 + 2 * r 5 + 2 * r 6 - 3 * r 7
  | 1 => -r 0 + r 1 - r 2 - 2 * r 3 + 2 * r 4 + 2 * r 5 - 3 * r 6 + 2 * r 7
  | 2 => 4 * r 0 + r 1 - r 2 - 2 * r 3 + 2 * r 4 - 3 * r 5 + 2 * r 6 + 2 * r 7
  | 3 => -r 0 + r 1 - r 2 + 3 * r 3 - 3 * r 4 + 2 * r 5 - 3 * r 6 + 2 * r 7
  | 4 => -r 0 - 4 * r 1 - r 2 + 3 * r 3 + 2 * r 4 - 3 * r 5 + 2 * r 6 - 3 * r 7

private lemma y5Fast_eq (r : Vec8) (i : Fin 5) : y5Fast r i = y5 r i := by
  rw [y5, pair]
  simp only [dotProduct, Fin.sum_univ_eight, E8_c5Tick_eq]
  fin_cases i <;> simp [y5Fast, c5Dual] <;> ring

private def daySumFast (r : Vec8) : ℤ := -(2 * r 0 + 3 * r 1 + 2 * r 2 - 6 * r 3 + r 4 + r 5 + r 6 + r 7)

private lemma daySumFast_eq (r : Vec8) : daySumFast r = daySum r := by
  rw [← CountsOfARoot.bDualV8_eq r]
  simp [daySumFast, CountsOfARoot.dotV8, CountsOfARoot.toV8, CountsOfARoot.bDualV8]
  ring

/-- Explicit relation showing hypercharge `6 * Y = pair r b = -daySum r` is fixed by construction
    via `(2, 2, 2, -3, -3)` on the two fives (`TwoFivesR.still_five_perm_and_b`, with
    `daySum r = - pair r b` matching `core/tick.py` `DAY`). -/
lemma five_daySum_eq (r : Vec8) :
    -5 * daySum r = 2 * (y5 r 0 + y5 r 1 + y5 r 2) - 3 * (y5 r 3 + y5 r 4) := by
  rw [← daySumFast_eq, ← y5Fast_eq r 0, ← y5Fast_eq r 1, ← y5Fast_eq r 2,
    ← y5Fast_eq r 3, ← y5Fast_eq r 4]
  simp [daySumFast, y5Fast]
  ring

inductive TickKind
  | W | gluon | Q | Qbar | L | Lbar | X | dC | dBar | uC | uBar | nuCSinglet | eC | eBar | other
  deriving DecidableEq, Repr

private def tickKindCore (y0 y1 y2 y3 y4 f6 : ℤ) : TickKind :=
  let w0 := 3 * y0 - (y0 + y1 + y2)
  let w1 := 3 * y1 - (y0 + y1 + y2)
  let w2 := 3 * y2 - (y0 + y1 + y2)
  let wn := w0 * w0 + w1 * w1 + w2 * w2
  let at3 := (y3 - y4).natAbs
  if wn = 450 then .gluon
  else if at3 = 10 then .W
  else if (wn = 150) && (at3 = 5) && (f6.natAbs = 5) then .X
  else if (wn = 0) && (at3 = 0) && (f6 = 0) then .nuCSinglet
  else if wn = 150 then
    let is3b := (max w0 (max w1 w2) == 10)
    if !is3b && (at3 = 5) && (f6 = 1) then .Q
    else if is3b && (at3 = 5) && (f6 = -1) then .Qbar
    else if is3b && (at3 = 0) && (f6 = -4) then .uC
    else if !is3b && (at3 = 0) && (f6 = 4) then .uBar
    else if is3b && (at3 = 0) && (f6 = 2) then .dC
    else if !is3b && (at3 = 0) && (f6 = -2) then .dBar
    else .other
  else if wn = 0 then
    if (at3 = 5) && (f6 = -3) then .L
    else if (at3 = 5) && (f6 = 3) then .Lbar
    else if (at3 = 0) && (f6 = 6) then .eC
    else if (at3 = 0) && (f6 = -6) then .eBar
    else .other
  else .other

/-- Tick-frame multiplet classifier (`core/labels.py` `tick_frame_label`, with `6 * Y = -daySum r`). -/
def tickKind (r : Vec8) : TickKind :=
  tickKindCore (y5 r 0) (y5 r 1) (y5 r 2) (y5 r 3) (y5 r 4) (-daySum r)

private def tickKindFast (r : Vec8) : TickKind :=
  tickKindCore (y5Fast r 0) (y5Fast r 1) (y5Fast r 2) (y5Fast r 3) (y5Fast r 4) (-daySumFast r)

private lemma tickKindFast_eq (r : Vec8) : tickKindFast r = tickKind r := by
  simp only [tickKindFast, tickKind, y5Fast_eq, daySumFast_eq]

private lemma all_240_kind_class_match :
    (rl.all fun r =>
      let u := toV8 r
      let E := emptyV8 u
      let Q := carryV8 u
      match tickKindFast r with
      | .W => decide (E = 0 ∧ Q = 30)
      | .gluon => decide (E = 10 ∧ Q = 20)
      | .Q | .Qbar => decide (E = 14 ∧ Q = 16)
      | .L | .Lbar | .X => decide (E = 15 ∧ Q = 15)
      | .dC | .dBar => decide (E = 16 ∧ Q = 14)
      | .uC | .uBar | .nuCSinglet => decide (E = 18 ∧ Q = 12)
      | .eC | .eBar => decide (E = 24 ∧ Q = 6)
      | .other => false) = true := by
  decide +kernel

private lemma kind_counts_fast :
    (rl.filter fun r => decide (tickKindFast r = .W)).length = 2 ∧
    (rl.filter fun r => decide (tickKindFast r = .gluon)).length = 6 ∧
    (rl.filter fun r => decide (tickKindFast r = .Q)).length = 30 ∧
    (rl.filter fun r => decide (tickKindFast r = .Qbar)).length = 30 ∧
    (rl.filter fun r => decide (tickKindFast r = .L)).length = 20 ∧
    (rl.filter fun r => decide (tickKindFast r = .Lbar)).length = 20 ∧
    (rl.filter fun r => decide (tickKindFast r = .X)).length = 12 ∧
    (rl.filter fun r => decide (tickKindFast r = .dC)).length = 30 ∧
    (rl.filter fun r => decide (tickKindFast r = .dBar)).length = 30 ∧
    (rl.filter fun r => decide (tickKindFast r = .uC)).length = 15 ∧
    (rl.filter fun r => decide (tickKindFast r = .uBar)).length = 15 ∧
    (rl.filter fun r => decide (tickKindFast r = .nuCSinglet)).length = 20 ∧
    (rl.filter fun r => decide (tickKindFast r = .eC)).length = 5 ∧
    (rl.filter fun r => decide (tickKindFast r = .eBar)).length = 5 ∧
    (rl.filter fun r => decide (tickKindFast r = .other)).length = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Each of the seven count classes `(E, Q)` of `CRY-1509` is an exact union of whole
    tick-frame multiplets, with zero unclassified roots across all `240` E8 roots. -/
theorem classes_are_whole_multiplets :
    (∀ r ∈ rl,
      (tickKind r = .W ↔ emptyCount r = 0 ∧ carryCount r = 30) ∧
      (tickKind r = .gluon ↔ emptyCount r = 10 ∧ carryCount r = 20) ∧
      ((tickKind r = .Q ∨ tickKind r = .Qbar) ↔ emptyCount r = 14 ∧ carryCount r = 16) ∧
      ((tickKind r = .L ∨ tickKind r = .Lbar ∨ tickKind r = .X) ↔ emptyCount r = 15 ∧ carryCount r = 15) ∧
      ((tickKind r = .dC ∨ tickKind r = .dBar) ↔ emptyCount r = 16 ∧ carryCount r = 14) ∧
      ((tickKind r = .uC ∨ tickKind r = .uBar ∨ tickKind r = .nuCSinglet) ↔ emptyCount r = 18 ∧ carryCount r = 12) ∧
      ((tickKind r = .eC ∨ tickKind r = .eBar) ↔ emptyCount r = 24 ∧ carryCount r = 6) ∧
      tickKind r ≠ .other) ∧
    (rl.filter fun r => decide (tickKind r = .W)).length = 2 ∧
    (rl.filter fun r => decide (tickKind r = .gluon)).length = 6 ∧
    (rl.filter fun r => decide (tickKind r = .Q)).length = 30 ∧
    (rl.filter fun r => decide (tickKind r = .Qbar)).length = 30 ∧
    (rl.filter fun r => decide (tickKind r = .L)).length = 20 ∧
    (rl.filter fun r => decide (tickKind r = .Lbar)).length = 20 ∧
    (rl.filter fun r => decide (tickKind r = .X)).length = 12 ∧
    (rl.filter fun r => decide (tickKind r = .dC)).length = 30 ∧
    (rl.filter fun r => decide (tickKind r = .dBar)).length = 30 ∧
    (rl.filter fun r => decide (tickKind r = .uC)).length = 15 ∧
    (rl.filter fun r => decide (tickKind r = .uBar)).length = 15 ∧
    (rl.filter fun r => decide (tickKind r = .nuCSinglet)).length = 20 ∧
    (rl.filter fun r => decide (tickKind r = .eC)).length = 5 ∧
    (rl.filter fun r => decide (tickKind r = .eBar)).length = 5 := by
  have hk : ∀ k : TickKind,
      (rl.filter fun r => decide (tickKind r = k)).length =
      (rl.filter fun r => decide (tickKindFast r = k)).length := fun k =>
    congrArg List.length (List.filter_congr fun r _ => by rw [tickKindFast_eq])
  refine ⟨?_,
    by rw [hk]; exact kind_counts_fast.1,
    by rw [hk]; exact kind_counts_fast.2.1,
    by rw [hk]; exact kind_counts_fast.2.2.1,
    by rw [hk]; exact kind_counts_fast.2.2.2.1,
    by rw [hk]; exact kind_counts_fast.2.2.2.2.1,
    by rw [hk]; exact kind_counts_fast.2.2.2.2.2.1,
    by rw [hk]; exact kind_counts_fast.2.2.2.2.2.2.1,
    by rw [hk]; exact kind_counts_fast.2.2.2.2.2.2.2.1,
    by rw [hk]; exact kind_counts_fast.2.2.2.2.2.2.2.2.1,
    by rw [hk]; exact kind_counts_fast.2.2.2.2.2.2.2.2.2.1,
    by rw [hk]; exact kind_counts_fast.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hk]; exact kind_counts_fast.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hk]; exact kind_counts_fast.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hk]; exact kind_counts_fast.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  intro r hr
  have hall := List.all_eq_true.mp all_240_kind_class_match r hr
  dsimp only at hall
  rw [tickKindFast_eq, ← emptyCount_eq, ← carryCount_eq] at hall
  have h30 := (all_240_counts_and_sum.1 r hr).2.1
  cases hk_eq : tickKind r <;> simp only [hk_eq] at hall <;>
    (try contradiction) <;>
    simp only [decide_eq_true_iff] at hall ⊢
  all_goals rcases hall with ⟨hE, hQ⟩
  all_goals
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    first
    | (intro _; exact ⟨hE, hQ⟩)
    | (rintro (h | h) <;> cases h <;> exact ⟨hE, hQ⟩)
    | (rintro (h | h | h) <;> cases h <;> exact ⟨hE, hQ⟩)
    | (intro h; omega)
    | (intro _; simp)
    | decide

end Physics.Tick.ClassesInTheTicksFrame
