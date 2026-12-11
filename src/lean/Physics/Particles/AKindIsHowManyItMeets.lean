import Mathlib
import Physics.Particles.TheFiveChi
import Physics.Particles.TheTickTurnsTheFive

/-!
# A Kind Is How Many of the Five It Meets (`AKindIsHowManyItMeets`)

**Records:** CRY-1679
**Shows:**
- Proves the main results (patternOfV8_eq, all_pattern_valid_check, hasPattern_check, census_check, eBar_iff_neg_chiFive, countMeetFive_eq_list_count, a_kind_is_how_many_it_meets) on the module's objects.
**Does not show:**
- Generalizes to all `256` orders in `InAllOrders` (F8). No `sorry`, no `axiom`, no `native_decide`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.AKindIsHowManyItMeets

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot
  (Vec8 V8 toV8 dotV8 emptyCount carryCount emptyV8 carryV8 emptyCount_eq carryCount_eq)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind)
open Physics.Particles.TheFiveChi
  (chiFive chiFiveDualV8 pair_chiFive_eq_dotV8)

inductive FivePattern
  | zero | one | two | three | four | five | isChi | mover
  deriving DecidableEq, Repr

/-- Number of the five `chiFive` that `r` meets (`pair r (chiFive k) ≠ 0`). -/
def countMeetFive (r : Vec8) : ℕ :=
  (Finset.univ.filter fun k : Fin 5 => pair r (chiFive k) ≠ 0).card

/-- Exact pattern of `(pair r (chiFive k))_{k : Fin 5}` (classifier for roots in `rl`). -/
def patternOf (r : Vec8) : FivePattern :=
  let nPos := (List.finRange 5).countP fun k => decide (pair r (chiFive k) = 1)
  let nNeg := (List.finRange 5).countP fun k => decide (pair r (chiFive k) = -1)
  let nZero := (List.finRange 5).countP fun k => decide (pair r (chiFive k) = 0)
  let nTwo := (List.finRange 5).countP fun k => decide ((pair r (chiFive k)).natAbs = 2)
  if nZero = 5 then .zero
  else if nPos = 1 ∧ nNeg = 1 ∧ nZero = 3 then .mover
  else if nTwo = 1 ∧ (nPos = 4 ∨ nNeg = 4) then .isChi
  else if (nPos = 1 ∧ nZero = 4) ∨ (nNeg = 1 ∧ nZero = 4) then .one
  else if (nPos = 2 ∧ nZero = 3) ∨ (nNeg = 2 ∧ nZero = 3) then .two
  else if (nPos = 3 ∧ nZero = 2) ∨ (nNeg = 3 ∧ nZero = 2) then .three
  else if (nPos = 4 ∧ nZero = 1) ∨ (nNeg = 4 ∧ nZero = 1) then .four
  else .five

private def patternOfV8 (u : V8) : FivePattern :=
  let nPos := (List.finRange 5).countP fun k => decide (dotV8 u (chiFiveDualV8 k) = 1)
  let nNeg := (List.finRange 5).countP fun k => decide (dotV8 u (chiFiveDualV8 k) = -1)
  let nZero := (List.finRange 5).countP fun k => decide (dotV8 u (chiFiveDualV8 k) = 0)
  let nTwo := (List.finRange 5).countP fun k => decide ((dotV8 u (chiFiveDualV8 k)).natAbs = 2)
  if nZero = 5 then .zero
  else if nPos = 1 ∧ nNeg = 1 ∧ nZero = 3 then .mover
  else if nTwo = 1 ∧ (nPos = 4 ∨ nNeg = 4) then .isChi
  else if (nPos = 1 ∧ nZero = 4) ∨ (nNeg = 1 ∧ nZero = 4) then .one
  else if (nPos = 2 ∧ nZero = 3) ∨ (nNeg = 2 ∧ nZero = 3) then .two
  else if (nPos = 3 ∧ nZero = 2) ∨ (nNeg = 3 ∧ nZero = 2) then .three
  else if (nPos = 4 ∧ nZero = 1) ∨ (nNeg = 4 ∧ nZero = 1) then .four
  else .five

private lemma patternOfV8_eq (r : Vec8) : patternOfV8 (toV8 r) = patternOf r := by
  simp only [patternOfV8, patternOf, ← pair_chiFive_eq_dotV8]

/-- Explicit specification predicate for `FivePattern` on `(pair r (chiFive k))_{k : Fin 5}`. -/
def HasFivePattern (r : Vec8) : FivePattern → Prop
  | .zero => ∀ k : Fin 5, pair r (chiFive k) = 0
  | .one => countMeetFive r = 1 ∧
      ((∀ k, pair r (chiFive k) ∈ ({0, 1} : Set ℤ)) ∨
       (∀ k, pair r (chiFive k) ∈ ({0, -1} : Set ℤ)))
  | .two => countMeetFive r = 2 ∧
      ((∀ k, pair r (chiFive k) ∈ ({0, 1} : Set ℤ)) ∨
       (∀ k, pair r (chiFive k) ∈ ({0, -1} : Set ℤ)))
  | .three => countMeetFive r = 3 ∧
      ((∀ k, pair r (chiFive k) ∈ ({0, 1} : Set ℤ)) ∨
       (∀ k, pair r (chiFive k) ∈ ({0, -1} : Set ℤ)))
  | .four => countMeetFive r = 4 ∧
      ((∀ k, pair r (chiFive k) ∈ ({0, 1} : Set ℤ)) ∨
       (∀ k, pair r (chiFive k) ∈ ({0, -1} : Set ℤ)))
  | .five => (∀ k : Fin 5, pair r (chiFive k) = 1) ∨ (∀ k : Fin 5, pair r (chiFive k) = -1)
  | .isChi => ∃ k : Fin 5, r = chiFive k ∨ r = -chiFive k
  | .mover => ∃ j k : Fin 5, j ≠ k ∧ pair r (chiFive j) = 1 ∧ pair r (chiFive k) = -1 ∧
      ∀ l : Fin 5, l ≠ j → l ≠ k → pair r (chiFive l) = 0

private def tickKindMatchesPattern (k : TickKind) (p : FivePattern) : Bool :=
  match k, p with
  | .W, .zero => true
  | .gluon, .zero => true
  | .Q, .one => true
  | .Qbar, .one => true
  | .dC, .two => true
  | .dBar, .two => true
  | .L, .three => true
  | .Lbar, .three => true
  | .uC, .four => true
  | .uBar, .four => true
  | .X, .five => true
  | .eC, .isChi => true
  | .eBar, .isChi => true
  | .nuCSinglet, .mover => true
  | _, _ => false

private def classMatchesPattern (E Q : ℕ) (p : FivePattern) : Bool :=
  match p with
  | .zero => decide ((E = 0 ∧ Q = 30) ∨ (E = 10 ∧ Q = 20))
  | .one => decide (E = 14 ∧ Q = 16)
  | .two => decide (E = 16 ∧ Q = 14)
  | .three => decide (E = 15 ∧ Q = 15)
  | .four => decide (E = 18 ∧ Q = 12)
  | .five => decide (E = 15 ∧ Q = 15)
  | .isChi => decide (E = 24 ∧ Q = 6)
  | .mover => decide (E = 18 ∧ Q = 12)

private lemma all_pattern_valid_check :
    (rl.all fun r =>
      let u := toV8 r
      let p := patternOfV8 u
      tickKindMatchesPattern (tickKind r) p &&
      classMatchesPattern (emptyV8 u) (carryV8 u) p) = true := by
  decide +kernel

private lemma hasPattern_check :
    (rl.all fun r =>
      let u := toV8 r
      let vals := (List.finRange 5).map fun k => dotV8 u (chiFiveDualV8 k)
      match patternOfV8 u with
      | .zero => vals.all fun v => decide (v = 0)
      | .one => decide (vals.countP (fun v => decide (v ≠ 0)) = 1) &&
          (vals.all (fun v => decide (v = 0 ∨ v = 1)) || vals.all (fun v => decide (v = 0 ∨ v = -1)))
      | .two => decide (vals.countP (fun v => decide (v ≠ 0)) = 2) &&
          (vals.all (fun v => decide (v = 0 ∨ v = 1)) || vals.all (fun v => decide (v = 0 ∨ v = -1)))
      | .three => decide (vals.countP (fun v => decide (v ≠ 0)) = 3) &&
          (vals.all (fun v => decide (v = 0 ∨ v = 1)) || vals.all (fun v => decide (v = 0 ∨ v = -1)))
      | .four => decide (vals.countP (fun v => decide (v ≠ 0)) = 4) &&
          (vals.all (fun v => decide (v = 0 ∨ v = 1)) || vals.all (fun v => decide (v = 0 ∨ v = -1)))
      | .five => vals.all (fun v => decide (v = 1)) || vals.all (fun v => decide (v = -1))
      | .isChi => decide (tickKind r = .eC ∨ tickKind r = .eBar)
      | .mover => (List.finRange 5).any fun j => (List.finRange 5).any fun k =>
          decide (j ≠ k ∧ dotV8 u (chiFiveDualV8 j) = 1 ∧ dotV8 u (chiFiveDualV8 k) = -1) &&
          (List.finRange 5).all fun l => decide (l = j ∨ l = k ∨ dotV8 u (chiFiveDualV8 l) = 0)) = true := by
  decide +kernel

private lemma census_check :
    (rl.filter fun r => decide (patternOfV8 (toV8 r) = .zero)).length = 8 ∧
    (rl.filter fun r => decide (patternOfV8 (toV8 r) = .one)).length = 60 ∧
    (rl.filter fun r => decide (patternOfV8 (toV8 r) = .two)).length = 60 ∧
    (rl.filter fun r => decide (patternOfV8 (toV8 r) = .three)).length = 40 ∧
    (rl.filter fun r => decide (patternOfV8 (toV8 r) = .four)).length = 30 ∧
    (rl.filter fun r => decide (patternOfV8 (toV8 r) = .five)).length = 12 ∧
    (rl.filter fun r => decide (patternOfV8 (toV8 r) = .isChi)).length = 10 ∧
    (rl.filter fun r => decide (patternOfV8 (toV8 r) = .mover)).length = 20 := by
  decide +kernel

private lemma eBar_iff_neg_chiFive (r : Vec8) (hr : r ∈ rl) :
    tickKind r = .eBar ↔ ∃ k : Fin 5, r = -chiFive k := by
  have hcheck : (rl.all fun x => !decide (tickKind x = .eBar) ||
      decide (x = -chiFive 0 ∨ x = -chiFive 1 ∨ x = -chiFive 2 ∨
              x = -chiFive 3 ∨ x = -chiFive 4)) = true := by
    decide +kernel
  have hmem : ∀ k : Fin 5, tickKind (-chiFive k) = .eBar := by
    intro k; fin_cases k <;> decide +kernel
  constructor
  · intro hk
    have hx := List.all_eq_true.mp hcheck r hr
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hx
    rcases hx with hne | (h0 | h1 | h2 | h3 | h4)
    · exact absurd hk hne
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
  · rintro ⟨k, rfl⟩
    exact hmem k

private lemma countMeetFive_eq_list_count (r : Vec8) :
    countMeetFive r = ((List.finRange 5).map fun k => pair r (chiFive k)).countP (fun v => decide (v ≠ 0)) := by
  unfold countMeetFive
  rw [List.countP_map]
  have hfin : (Finset.univ.filter fun k : Fin 5 => pair r (chiFive k) ≠ 0).card =
      (List.finRange 5).countP (fun k => decide (pair r (chiFive k) ≠ 0)) := by
    rw [List.countP_eq_length_filter]
    have hnd : (List.finRange 5).Nodup := List.nodup_finRange 5
    have h1 := List.toFinset_card_of_nodup (hnd.filter (fun k => decide (pair r (chiFive k) ≠ 0)))
    rw [← h1]
    congr 1
    ext k
    simp
  exact hfin

/-- **Main theorem (`F4`, `CRY-1625` L4):**
    1. Every `r ∈ rl` realizes `HasFivePattern r (patternOf r)` with exact census
       `8` (`zero`), `60` (`one`), `60` (`two`), `40` (`three`), `30` (`four`), `12` (`five`),
       `10` (`isChi`), `20` (`mover`).
    2. On `rl`, `patternOf r` matches `tickKind r` exactly (`W`/`gluon` ↔ `zero`, `Q`/`Qbar` ↔ `one`,
       `dC`/`dBar` ↔ `two`, `L`/`Lbar` ↔ `three`, `uC`/`uBar` ↔ `four`, `X` ↔ `five`,
       `eC`/`eBar` ↔ `isChi`, `nuCSinglet` ↔ `mover`).
    3. Label-free form: on `rl`, `patternOf r` fixes the count class `(emptyCount r, carryCount r)`. -/
theorem a_kind_is_how_many_it_meets :
    (∀ r ∈ rl, HasFivePattern r (patternOf r)) ∧
    ((rl.filter fun r => decide (patternOf r = .zero)).length = 8 ∧
     (rl.filter fun r => decide (patternOf r = .one)).length = 60 ∧
     (rl.filter fun r => decide (patternOf r = .two)).length = 60 ∧
     (rl.filter fun r => decide (patternOf r = .three)).length = 40 ∧
     (rl.filter fun r => decide (patternOf r = .four)).length = 30 ∧
     (rl.filter fun r => decide (patternOf r = .five)).length = 12 ∧
     (rl.filter fun r => decide (patternOf r = .isChi)).length = 10 ∧
     (rl.filter fun r => decide (patternOf r = .mover)).length = 20) ∧
    (∀ r ∈ rl, tickKindMatchesPattern (tickKind r) (patternOf r) = true) ∧
    (∀ r ∈ rl, classMatchesPattern (emptyCount r) (carryCount r) (patternOf r) = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have hp := List.all_eq_true.mp hasPattern_check r hr
    rw [← patternOfV8_eq r]
    cases hpat : patternOfV8 (toV8 r) <;> simp only [hpat] at hp
    · intro k
      simp only [List.all_eq_true, List.mem_map, List.mem_finRange, true_and,
        forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq,
        ← pair_chiFive_eq_dotV8] at hp
      exact hp k
    · simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_map,
        List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
        decide_eq_true_eq, ← pair_chiFive_eq_dotV8] at hp
      refine ⟨?_, hp.2⟩
      rw [countMeetFive_eq_list_count]; exact hp.1
    · simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_map,
        List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
        decide_eq_true_eq, ← pair_chiFive_eq_dotV8] at hp
      refine ⟨?_, hp.2⟩
      rw [countMeetFive_eq_list_count]; exact hp.1
    · simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_map,
        List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
        decide_eq_true_eq, ← pair_chiFive_eq_dotV8] at hp
      refine ⟨?_, hp.2⟩
      rw [countMeetFive_eq_list_count]; exact hp.1
    · simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_map,
        List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
        decide_eq_true_eq, ← pair_chiFive_eq_dotV8] at hp
      refine ⟨?_, hp.2⟩
      rw [countMeetFive_eq_list_count]; exact hp.1
    · simp only [Bool.or_eq_true, List.all_eq_true, List.mem_map, List.mem_finRange, true_and,
        forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq,
        ← pair_chiFive_eq_dotV8] at hp
      exact hp
    · simp only [decide_eq_true_eq] at hp
      rcases hp with hec | hebar
      · rcases (TheFiveChi.the_five_chi.2.1 r hr).mp hec with ⟨k, hk⟩
        exact ⟨k, Or.inl hk⟩
      · rcases (eBar_iff_neg_chiFive r hr).mp hebar with ⟨k, hk⟩
        exact ⟨k, Or.inr hk⟩
    · simp only [List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq, ← pair_chiFive_eq_dotV8] at hp
      rcases hp with ⟨j, k, ⟨hjk, hj, hk⟩, hl⟩
      refine ⟨j, k, hjk, hj, hk, fun l hlj hlk => ?_⟩
      rcases hl l trivial with h1 | h2 | h3
      · exact absurd h1 hlj
      · exact absurd h2 hlk
      · exact h3
  · simp only [← patternOfV8_eq]
    exact census_check
  · intro r hr
    have h := List.all_eq_true.mp all_pattern_valid_check r hr
    simp only [Bool.and_eq_true] at h
    rw [← patternOfV8_eq r]
    exact h.1
  · intro r hr
    have h := List.all_eq_true.mp all_pattern_valid_check r hr
    simp only [Bool.and_eq_true] at h
    rw [emptyCount_eq, carryCount_eq, ← patternOfV8_eq r]
    exact h.2

end Physics.Particles.AKindIsHowManyItMeets
