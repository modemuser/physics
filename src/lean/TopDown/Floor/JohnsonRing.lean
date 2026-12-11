import Mathlib
import TopDown.Floor.RingClocks
import TopDown.Floor.Twist

/-!
# A ring of NOT nodes is a rotating register or a Johnson counter, for every ring size (BOT-190) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-190
**Shows:**
- `rotate`, `johnson`: the rotating register (node `i` takes node `i - 1`) and the Johnson counter (the same with one inverted wire, at node 0), both on bits written in `ZMod 2`.
- `stagger`: the relabelling that flips every other node, `g i = i mod 2`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.JohnsonRing

open Fin.CommRing Function TopDown.Floor.Twist TopDown.Floor.RingClocks

variable {m : ℕ}

/-- The rotating register: every gate takes its neighbour's bit. -/
def rotate (x : Fin (m + 1) → ZMod 2) : Fin (m + 1) → ZMod 2 := fun i => x (i - 1)

/-- The Johnson counter: a rotating register with one inverted wire (into gate 0). -/
def johnson (x : Fin (m + 1) → ZMod 2) : Fin (m + 1) → ZMod 2 :=
  fun i => x (i - 1) + (if i = 0 then 1 else 0)

/-- The relabelling that flips every other gate. -/
def stagger : Fin (m + 1) → ZMod 2 := fun i => ((i.val : ℕ) : ZMod 2)

/-- The flips that the ring of NOT gates has after the staggering: none for an even ring, one at
gate 0 for an odd ring. -/
def residue (m : ℕ) : Fin (m + 1) → ZMod 2 := fun i => if i = 0 then ((m + 1 : ℕ) : ZMod 2) else 0

theorem moved_stagger : moved (fun _ : Fin (m + 1) => (1 : ZMod 2)) stagger = residue m := by
  funext i
  simp only [moved, stagger, residue]
  rw [Fin.coe_sub_one]
  by_cases hi : i = 0
  · subst hi
    simp only [Fin.val_zero, Nat.cast_zero, ↓reduceIte]
    push_cast
    have : ∀ a : ZMod 2, 1 + 0 - a = a + 1 := by decide
    rw [this]
  · simp only [hi, ↓reduceIte]
    have hp : ((i.val - 1 : ℕ) : ZMod 2) = (i.val : ZMod 2) - 1 := by
      have : 1 ≤ i.val := Nat.one_le_iff_ne_zero.2 (fun h => hi (Fin.ext h))
      push_cast [Nat.cast_sub this]; ring
    rw [hp]
    have : ∀ a : ZMod 2, 1 + a - (a - 1) = 0 := by decide
    exact this _

/-- The flips `residue m` are the identity-pattern machine: `rotate` for even `N`. -/
theorem twistStep_residue_even (he : Even (m + 1)) :
    twistStep (residue m) = rotate := by
  funext x i
  have : ((m + 1 : ℕ) : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff_even]; exact he
  simp [twistStep, residue, rotate, this]

theorem twistStep_residue_odd (ho : Odd (m + 1)) :
    twistStep (residue m) = johnson := by
  funext x i
  have : ((m + 1 : ℕ) : ZMod 2) = 1 := by
    rw [ZMod.natCast_eq_one_iff_odd]; exact ho
  simp [twistStep, residue, johnson, this]

/-- Bits as `ZMod 2` and back are the same thing: `Physics.Twist.toZ` is injective. -/
lemma toZ_injective : Function.Injective TopDown.Floor.Twist.toZ := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **For every ring size**, relabelling by `stagger` turns a tick of the ring of NOT gates into a
tick of the rotating register (even `N`) or the Johnson counter (odd `N`). -/
theorem ringStep_is_register (x : Fin (m + 1) → Bool) :
    relabel stagger (fun i => TopDown.Floor.Twist.toZ (ringStep x i)) =
      (if Even (m + 1) then rotate else johnson) (relabel stagger (fun i => TopDown.Floor.Twist.toZ (x i))) := by
  rw [ringStep_is_twist x, relabel_step, moved_stagger]
  by_cases he : Even (m + 1)
  · simp only [he, ↓reduceIte, twistStep_residue_even he]
  · simp only [he, ↓reduceIte, twistStep_residue_odd (Nat.not_even_iff_odd.1 he)]

/-- The same for `k` ticks, for every `k`. -/
theorem ringStep_iterate_register (k : ℕ) (x : Fin (m + 1) → Bool) :
    relabel stagger (fun i => TopDown.Floor.Twist.toZ ((ringStep^[k] x) i)) =
      ((if Even (m + 1) then rotate else johnson)^[k]) (relabel stagger (fun i => TopDown.Floor.Twist.toZ (x i))) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [← ringStep_is_register, ← ih]

/-- The state of a ring in the staggered, `ZMod 2` reading. -/
def toReg (x : Fin (m + 1) → Bool) : Fin (m + 1) → ZMod 2 := relabel stagger (fun i => TopDown.Floor.Twist.toZ (x i))

/-- The renaming of states is a bijection onto all `ZMod 2` states. -/
theorem toReg_bijective : Function.Bijective (toReg (m := m)) := by
  constructor
  · intro x y h
    funext i
    have := congrFun h i
    simp only [toReg, relabel] at this
    exact toZ_injective (add_right_cancel this)
  · intro y
    refine ⟨fun i => decide (y i + stagger i = 1), ?_⟩
    funext i
    simp only [toReg, relabel]
    have : ∀ a : ZMod 2, TopDown.Floor.Twist.toZ (decide (a = 1)) = a := by decide
    have h2 : ∀ a b : ZMod 2, a + b + b = a := by decide
    rw [show (y i + stagger i) = _ from rfl, this, h2]

/-- **The equivalence.** The map `toReg` is a bijection of states which carries the ring of NOT
gates to the rotating register (even `N`) or the Johnson counter (odd `N`), tick for tick. -/
theorem ringStep_conj_register (x : Fin (m + 1) → Bool) :
    toReg (ringStep x) = (if Even (m + 1) then rotate else johnson) (toReg x) :=
  ringStep_is_register x

/-- `k` ticks of the rotating register are a shift by `k` places. -/
theorem rotate_iterate (k : ℕ) (x : Fin (m + 1) → ZMod 2) (i : Fin (m + 1)) :
    (rotate^[k] x) i = x (i - (k : Fin (m + 1))) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [rotate]
    rw [ih]
    congr 1; push_cast; ring

end TopDown.Floor.JohnsonRing
