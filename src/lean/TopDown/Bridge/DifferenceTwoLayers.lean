import Mathlib
import TopDown.Bridge.SignedCounts
import TopDown.Horizon.GateHeat

/-!
# A boolean map is minus the mean of its inputs, plus one where they differ: what a link of two layers holds, and where the difference of two bundles sits (BOT-318) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-326, BOT-328
**Shows:**
- `step sign`: `2 s_out + s_a + s_b = 2·[a ≠ b]`. A boolean map is minus the mean of its inputs' signs, plus one where they differ.
- `layer_law`: `2·sc answers + sc firsts + sc seconds = 2·D`, `D` the number of nodes whose two inputs differ (`differ`). `differ_flip`: `D` is the same when every input is flipped.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Bridge.DifferenceTwoLayers

open TopDown.Floor.MeetingCount (sgn)
open TopDown.Bridge.SignedCounts (sc sc_cons sc_nil sc_append norB)

/-- The first inputs of a row of gates. -/
def firsts (g : List (Bool × Bool)) : List Bool := g.map Prod.fst
/-- The second inputs. -/
def seconds (g : List (Bool × Bool)) : List Bool := g.map Prod.snd
/-- The answers: one NOR a gate. -/
def answers (g : List (Bool × Bool)) : List Bool := g.map (fun p => norB p.1 p.2)
/-- The number of gates whose two inputs differ. -/
def differ (g : List (Bool × Bool)) : ℤ := (g.countP (fun p => p.1 != p.2) : ℤ)
/-- The number of gates that see the joint possibility `(a, b)`. -/
def seen (g : List (Bool × Bool)) (a b : Bool) : ℤ := (g.count (a, b) : ℤ)

/-- **A NOR in signs**: minus the mean of its inputs, plus one where they differ. -/
theorem nor_sign (a b : Bool) :
    2 * sgn (norB a b) + sgn a + sgn b = 2 * (if a = b then 0 else 1) := by
  cases a <;> cases b <;> simp [sgn, norB]

/-- **One place over two ticks**: a tick held and a bit heard, or nothing. -/
theorem place_two_ticks (a b : Bool) :
    sgn a + sgn (norB a b) = 2 * (if a = false ∧ b = true then 1 else 0) := by
  cases a <;> cases b <;> simp [sgn, norB]

/-- **The layer law.** -/
theorem layer_law (g : List (Bool × Bool)) :
    2 * sc (answers g) + sc (firsts g) + sc (seconds g) = 2 * differ g := by
  induction g with
  | nil => simp [answers, firsts, seconds, differ]
  | cons p g ih =>
    obtain ⟨a, b⟩ := p
    simp only [answers, firsts, seconds, differ, List.map_cons, sc_cons, List.countP_cons] at ih ⊢
    cases a <;> cases b <;> simp [sgn, norB] at ih ⊢ <;> linarith

/-- Flipping every input leaves the number of meetings that differ as it was. -/
theorem differ_flip (g : List (Bool × Bool)) :
    differ (g.map (fun p => (!p.1, !p.2))) = differ g := by
  unfold differ
  rw [List.countP_map]
  have e : ((fun p : Bool × Bool => p.1 != p.2) ∘ fun p : Bool × Bool => (!p.1, !p.2)) =
      (fun p : Bool × Bool => p.1 != p.2) := by
    funext ⟨a, b⟩; cases a <;> cases b <;> rfl
  rw [e]

lemma sc_perm {l l' : List Bool} (h : l.Perm l') : sc l = sc l' := by
  unfold sc; exact (h.map sgn).sum_eq

/-- **The link of two layers, every wire read twice**: its signed count is the number of
meetings that differ. -/
theorem two_layer_link (g : List (Bool × Bool)) (l : List Bool)
    (h : (firsts g ++ seconds g).Perm (l ++ l)) : sc (l ++ answers g) = differ g := by
  have h1 := sc_perm h
  rw [sc_append, sc_append] at h1
  have h2 := layer_law g
  rw [sc_append]; linarith

theorem two_layer_nonneg (g : List (Bool × Bool)) (l : List Bool)
    (h : (firsts g ++ seconds g).Perm (l ++ l)) : 0 ≤ sc (l ++ answers g) := by
  rw [two_layer_link g l h]; unfold differ; positivity

/-- **Every wire read four times** (a doubling layer): the link holds the meetings that differ
less the old layer's count. -/
theorem two_layer_link_doubling (g : List (Bool × Bool)) (l : List Bool)
    (h : (firsts g ++ seconds g).Perm (l ++ l ++ (l ++ l))) :
    sc (l ++ answers g) = differ g - sc l := by
  have h1 := sc_perm h
  rw [sc_append, sc_append, sc_append] at h1
  have h2 := layer_law g
  rw [sc_append]; linarith

/-- **The sum is the diagonal of the table of joint possibilities.** -/
theorem sum_diagonal (g : List (Bool × Bool)) :
    sc (firsts g) + sc (seconds g) = 2 * (seen g false false - seen g true true) := by
  induction g with
  | nil => simp [firsts, seconds, seen]
  | cons p g ih =>
    obtain ⟨a, b⟩ := p
    simp only [firsts, seconds, seen, List.map_cons, sc_cons, List.count_cons] at ih ⊢
    cases a <;> cases b <;> simp [sgn] <;> linarith

/-- **The difference is its off-diagonal.** -/
theorem diff_offdiagonal (g : List (Bool × Bool)) :
    sc (firsts g) - sc (seconds g) = 2 * (seen g false true - seen g true false) := by
  induction g with
  | nil => simp [firsts, seconds, seen]
  | cons p g ih =>
    obtain ⟨a, b⟩ := p
    simp only [firsts, seconds, seen, List.map_cons, sc_cons, List.count_cons] at ih ⊢
    cases a <;> cases b <;> simp [sgn] <;> linarith

/-- The answers hold only the gates that saw two noughts. -/
theorem answers_count (g : List (Bool × Bool)) :
    sc (answers g) = g.length - 2 * seen g false false := by
  induction g with
  | nil => simp [answers, seen]
  | cons p g ih =>
    obtain ⟨a, b⟩ := p
    simp only [answers, seen, List.map_cons, sc_cons, List.count_cons, List.length_cons] at ih ⊢
    cases a <;> cases b <;> simp [sgn, norB] at ih ⊢ <;> linarith

/-- **The first inputs together with the answers** count the gates that saw (nought, one). -/
theorem first_with_answer (g : List (Bool × Bool)) :
    sc (firsts g ++ answers g) = 2 * seen g false true := by
  rw [sc_append]
  induction g with
  | nil => simp [answers, firsts, seen]
  | cons p g ih =>
    obtain ⟨a, b⟩ := p
    simp only [answers, firsts, seen, List.map_cons, sc_cons, List.count_cons] at ih ⊢
    cases a <;> cases b <;> simp [sgn, norB] at ih ⊢ <;> linarith

/-- **The second inputs together with the answers** count the gates that saw (one, nought). -/
theorem second_with_answer (g : List (Bool × Bool)) :
    sc (seconds g ++ answers g) = 2 * seen g true false := by
  rw [sc_append]
  induction g with
  | nil => simp [answers, seconds, seen]
  | cons p g ih =>
    obtain ⟨a, b⟩ := p
    simp only [answers, seconds, seen, List.map_cons, sc_cons, List.count_cons] at ih ⊢
    cases a <;> cases b <;> simp [sgn, norB] at ih ⊢ <;> linarith

/-- **The answers are blind to the difference**: two rows with the same answers and different
differences of their input bundles. -/
theorem answers_blind :
    answers [(false, true)] = answers [(true, false)] ∧
    sc (firsts [(false, true)]) - sc (seconds [(false, true)]) ≠
      sc (firsts [(true, false)]) - sc (seconds [(true, false)]) := by
  constructor
  · rfl
  · simp [firsts, seconds, sc, sgn]

/-- The keeps of a row (`Horizon/GateHeat.keep3`: nothing on two noughts, else which of the three
inputs that hand on a tick it was). -/
def keeps (g : List (Bool × Bool)) : List (Option (Fin 3)) :=
  g.map (fun p => TopDown.Horizon.GateHeat.keep3 p.1 p.2)

/-- **The keep holds the difference**: what the plain NOR throws away carries
`sc firsts − sc seconds`. -/
theorem keep_holds_difference (g : List (Bool × Bool)) :
    sc (firsts g) - sc (seconds g) =
      2 * (((keeps g).count (some 1) : ℤ) - ((keeps g).count (some 0) : ℤ)) := by
  induction g with
  | nil => simp [firsts, seconds, keeps]
  | cons p g ih =>
    obtain ⟨a, b⟩ := p
    simp only [firsts, seconds, keeps, List.map_cons, sc_cons, List.count_cons] at ih ⊢
    cases a <;> cases b <;> simp [sgn, TopDown.Horizon.GateHeat.keep3] at ih ⊢ <;> linarith

/-- **No gate adds or subtracts signs.** If the sign of a gate's answer is a constant plus
multiples of its two input signs, the gate listens to at most one of its inputs. -/
theorem affine_sign_gate (f : Bool → Bool → Bool) (a b c : ℤ)
    (h : ∀ x y, sgn (f x y) = a * sgn x + b * sgn y + c) :
    (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y) := by
  have h00 := h false false
  have h01 := h false true
  have h10 := h true false
  have h11 := h true true
  have key : sgn (f false false) + sgn (f true true) = sgn (f false true) + sgn (f true false) := by
    simp only [sgn] at h00 h01 h10 h11 ⊢
    simp at h00 h01 h10 h11
    linarith
  rcases e00 : f false false <;> rcases e01 : f false true <;> rcases e10 : f true false <;>
    rcases e11 : f true true <;> simp [sgn, e00, e01, e10, e11] at key <;>
    first
      | (left; intro x y y'; (cases x <;> cases y <;> cases y' <;> simp [e00, e01, e10, e11]); done)
      | (right; intro x x' y; cases x <;> cases x' <;> cases y <;> simp [e00, e01, e10, e11])

end TopDown.Bridge.DifferenceTwoLayers
