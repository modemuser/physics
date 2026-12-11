import Mathlib
import TopDown.Floor.Twist

/-!
# The two steps by hand of BOT-219, now in Lean (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-219
**Shows:**
- Formalises top-down statements including step_determines_data, step_relabel_conj, relabel_iff_signs_step, loopSum_kept, step loop Sum, step loop Sum.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.LoopSigns
open TopDown.Floor.Twist

open Function

section LoopSigns

variable {V : Type*}

/-! ## Step 1 -/

/-- **Equal step functions give equal gate data**, for nets on one wiring whose gates each read two
different wires. -/
theorem step_determines_data (N N' : TwoNet V) (h1 : N'.in1 = N.in1) (h2 : N'.in2 = N.in2)
    (hne : ∀ v, N.in1 v ≠ N.in2 v) (h : netStep N' = netStep N) :
    N'.p1 = N.p1 ∧ N'.p2 = N.p2 ∧ N'.r = N.r := by
  classical
  have key : ∀ v, N'.p1 v = N.p1 v ∧ N'.p2 v = N.p2 v ∧ N'.r v = N.r v := by
    intro v
    apply andForm_injective
    intro a b
    have := congrFun (congrFun h (fun w => if w = N.in1 v then a else b)) v
    simpa [netStep, h1, h2, (hne v).symm] using this
  exact ⟨funext fun v => (key v).1, funext fun v => (key v).2.1, funext fun v => (key v).2.2⟩

/-- The step of the relabelled net is the step of the net with swaps before and after. -/
theorem step_relabel_conj (s : V → Bool) (N : TwoNet V) (y : V → Bool) :
    netStep (relabelNet s N) y = fun v => netStep N (fun w => y w ^^ s w) v ^^ s v := by
  funext v
  have h := congrFun (net_relabel s N (fun w => y w ^^ s w)) v
  beta_reduce at h
  rw [show (fun w => (y w ^^ s w) ^^ s w) = y from funext fun w => by cases y w <;> cases s w <;> rfl] at h
  exact h.symm

/-- **The relabelling statement for the machines.** For two nets on one wiring whose gates each read
two different wires: the step of `N'` is the step of `N` conjugated by a swap `s` of ones and
noughts on the wires, exactly when every wire has the same sign in both. -/
theorem relabel_iff_signs_step (N N' : TwoNet V) (h1 : N'.in1 = N.in1) (h2 : N'.in2 = N.in2)
    (hne : ∀ v, N.in1 v ≠ N.in2 v) :
    (∃ s : V → Bool, netStep N' = fun y => fun v => netStep N (fun w => y w ^^ s w) v ^^ s v) ↔
      ∀ v, sign1 N v = sign1 N' v ∧ sign2 N v = sign2 N' v := by
  rw [← relabel_iff_signs N N' h1 h2]
  constructor
  · rintro ⟨s, hs⟩
    have hs' : netStep N' = netStep (relabelNet s N) := by
      funext y; rw [hs, step_relabel_conj]
    obtain ⟨hp1, hp2, hr⟩ := step_determines_data (relabelNet s N) N' h1 h2 hne hs'
    exact ⟨s, fun v => ⟨(congrFun hp1 v).symm, (congrFun hp2 v).symm, (congrFun hr v).symm⟩⟩
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    funext y
    rw [← step_relabel_conj]
    funext v
    simp only [netStep]
    rw [h1, h2, ← (hs v).1, ← (hs v).2.1, ← (hs v).2.2]
    rfl

/-! ## Step 2 -/

/-- A wire into gate `v`: the first (`true`) or the second (`false`) input of `v`. -/
abbrev Wire (V : Type*) := V × Bool

/-- The sign of a wire. -/
def wireSign (N : TwoNet V) (e : Wire V) : Bool := if e.2 then sign1 N e.1 else sign2 N e.1

/-- The sum, in `ZMod 2`, of the signs along a list of wires. -/
def loopSum (N : TwoNet V) (l : List (Wire V)) : ZMod 2 := (l.map fun e => toZ (wireSign N e)).sum

/-- **The sum of the signs along any list of wires, a loop in particular, is kept by every
relabelling.** -/
theorem loopSum_kept (s : V → Bool) (N : TwoNet V) (l : List (Wire V)) :
    loopSum (relabelNet s N) l = loopSum N l := by
  unfold loopSum
  congr 1
  apply List.map_congr_left
  intro e _
  obtain ⟨v, b⟩ := e
  have := wireSign_kept s N v
  cases b <;> simp [wireSign, this.1, this.2]

/-- **In a NOR net the sum round a loop is its length mod 2.** -/
theorem nor_loopSum (in1 in2 : V → V) (l : List (Wire V)) :
    loopSum (norData in1 in2) l = (l.length : ZMod 2) := by
  have hs : ∀ e : Wire V, toZ (wireSign (norData in1 in2) e) = 1 := by
    rintro ⟨v, b⟩
    have := nor_signs in1 in2 v
    cases b <;> simp [wireSign, this.1, this.2.1, Twist.toZ]
  unfold loopSum
  simp only [hs, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]

/-- The same in a NAND net. -/
theorem nand_loopSum (in1 in2 : V → V) (l : List (Wire V)) :
    loopSum (nandData in1 in2) l = (l.length : ZMod 2) := by
  have hs : ∀ e : Wire V, toZ (wireSign (nandData in1 in2) e) = 1 := by
    rintro ⟨v, b⟩
    have := nor_signs in1 in2 v
    cases b <;> simp [wireSign, this.2.2.1, this.2.2.2, Twist.toZ]
  unfold loopSum
  simp only [hs, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]

/-! ### The ring of one-wire gates -/

lemma toZ_xor (a b : Bool) : toZ (a ^^ b) = toZ a + toZ b := by
  cases a <;> cases b <;> decide

variable {m : ℕ}

/-- A ring of `m + 1` one-wire gates as a net: gate `i` reads gate `i − 1` on both inputs, with the
same input polarity `P i` on both, and output polarity `R i`. -/
def ringNet (P R : Fin (m + 1) → Bool) : TwoNet (Fin (m + 1)) :=
  ⟨fun i => i - 1, fun i => i - 1, P, P, R⟩

/-- The flips of the ring: gate `i` flips its bit when `P i xor R i`. -/
def ringFlips (P R : Fin (m + 1) → Bool) : Fin (m + 1) → ZMod 2 := fun i => toZ (P i ^^ R i)

/-- **The net's step is Part A's ring step**, with the flips `P xor R`. -/
theorem ring_step (P R : Fin (m + 1) → Bool) (x : Fin (m + 1) → Bool) (i : Fin (m + 1)) :
    toZ (netStep (ringNet P R) x i) = twistStep (ringFlips P R) (fun j => toZ (x j)) i := by
  simp only [netStep, ringNet, twistStep, ringFlips]
  rw [(repeated_input (P i) (R i) (x (i - 1))).1]
  simp only [toZ_xor]
  ring

/-- **On a ring of one-wire gates the sum of the signs round the ring is the parity of the flips.**
The ring is the list of the first-input wires of gates `0, 1, …, m`. -/
theorem ring_loopSum (P R : Fin (m + 1) → Bool) :
    loopSum (ringNet P R) ((List.finRange (m + 1)).map fun i => (i, true)) =
      parity (ringFlips P R) := by
  have hl : ((List.finRange (m + 1)).map fun i => (i, true)).map
      (fun e => toZ (wireSign (ringNet P R) e)) =
      (List.finRange (m + 1)).map fun i => toZ (P i ^^ R (i - 1)) := by
    rw [List.map_map]; rfl
  unfold loopSum
  rw [hl, ← Fin.sum_univ_def]
  have hp : parity (ringFlips P R) = ∑ i, (toZ (P i) + toZ (R i)) := by
    simp only [parity, ringFlips, toZ_xor]
  rw [hp]
  simp only [toZ_xor, Finset.sum_add_distrib]
  exact congrArg _ (sum_shift (fun i => toZ (R i)))

end LoopSigns

end TopDown.Floor.LoopSigns
