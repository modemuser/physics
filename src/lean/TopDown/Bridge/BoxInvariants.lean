import Mathlib
import TopDown.Floor.Twist
import TopDown.Bridge.LoopSign

/-!
# What stays the same however the boxes are drawn (28 Nov, runs 1480 to 1482) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-380, BOT-381, BOT-382, BOT-383, BOT-385, BOT-390
**Shows:**
- Part A, opening a node. `fine_two_ticks`: open every boolean map of ANY net of two-input boolean nodes into an OR followed by a NOT, one link a tick at the fine level.
- Part B, the sign belongs to the function. `both_signs_blind`: a function of ones and zeros that is both rising and falling in one input does not read that input.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Not started. Candidates that might break it: the start (BOT-118, a single boolean map), P4's counts not below nothing, the fed noughts a node-of-three drawing needs.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Bridge.BoxInvariants

open Function

/-! ## Part A. Opening a NOR into OR then NOT -/

section A

variable {V : Type*}

/-- One tick of the fine net: the OR wires read the NOT wires, the NOT wires read the OR wires. -/
def fineStep (in1 in2 : V → V) (s : (V → Bool) × (V → Bool)) : (V → Bool) × (V → Bool) :=
  (fun v => s.2 (in1 v) || s.2 (in2 v), fun v => !(s.1 v))

/-- **Two fine ticks are the NOR net and the NAND net side by side.** -/
theorem fine_two_ticks (in1 in2 : V → V) (s : (V → Bool) × (V → Bool)) :
    fineStep in1 in2 (fineStep in1 in2 s)
      = (TopDown.Floor.Twist.netStep (TopDown.Floor.Twist.nandData in1 in2) s.1,
         TopDown.Floor.Twist.netStep (TopDown.Floor.Twist.norData in1 in2) s.2) := by
  have h1 : ∀ a b : Bool, (!a || !b) = TopDown.Floor.Twist.andForm false false true a b := by decide
  have h2 : ∀ a b : Bool, (!(a || b)) = TopDown.Floor.Twist.andForm true true false a b := by decide
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · exact h1 _ _
  · exact h2 _ _

/-- The openings of one NOR: OR then NOT; NOTs then AND (De Morgan); three NORs in a row. -/
theorem nor_openings : ∀ a b : Bool,
    TopDown.Floor.GateOfThree.nor a b = !(a || b) ∧ TopDown.Floor.GateOfThree.nor a b = (!a && !b) ∧
    TopDown.Floor.GateOfThree.nor a b =
      TopDown.Floor.GateOfThree.nor
        (TopDown.Floor.GateOfThree.nor (TopDown.Floor.GateOfThree.nor a b) (TopDown.Floor.GateOfThree.nor a b))
        (TopDown.Floor.GateOfThree.nor (TopDown.Floor.GateOfThree.nor a b) (TopDown.Floor.GateOfThree.nor a b)) := by
  decide

end A

/-! ## Part B. The sign belongs to the function -/

section B

variable {ι : Type*} [DecidableEq ι]

/-- `f` does not fall when input `i` goes from nought to one. -/
def Rising (f : (ι → Bool) → Bool) (i : ι) : Prop :=
  ∀ x, f (update x i false) = true → f (update x i true) = true

/-- `f` does not rise when input `i` goes from nought to one. -/
def Falling (f : (ι → Bool) → Bool) (i : ι) : Prop :=
  ∀ x, f (update x i true) = true → f (update x i false) = true

/-- **A function that is both rising and falling in an input does not read it.** -/
theorem both_signs_blind (f : (ι → Bool) → Bool) (i : ι) (hr : Rising f i) (hf : Falling f i)
    (x : ι → Bool) (b : Bool) : f (update x i b) = f (update x i false) := by
  cases b
  · rfl
  · cases h : f (update x i false)
    · cases h' : f (update x i true)
      · rfl
      · have := hf x h'
        rw [h] at this
        exact absurd this (by decide)
    · exact hr x h

/-- A redundant drawing of the NOR: the same function, with an extra drawn route from `a`. -/
theorem redundant_drawing : ∀ a b : Bool,
    TopDown.Floor.GateOfThree.nor a b = (TopDown.Floor.GateOfThree.nor a b || (a && !a)) := by decide

end B

/-! ## Part C. Names: what of a wire's shares does not care which is tick and which is bit -/

/-- **Same product of shares: the same shares or the swapped shares.** -/
theorem share_names (a b : ℝ) (h : a * (1 - a) = b * (1 - b)) : b = a ∨ b = 1 - a := by
  have h0 : (b - a) * (b - (1 - a)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h0 with h1 | h1
  · left; linarith
  · right; linarith

/-- **A quantity of one wire that is free of the names is a function of `α ω`.** -/
theorem name_free_is_product {β : Type*} (f : ℝ → β) (hf : ∀ a, f (1 - a) = f a) (a b : ℝ)
    (h : a * (1 - a) = b * (1 - b)) : f a = f b := by
  rcases share_names a b h with rfl | rfl
  · rfl
  · exact (hf a).symm

/-! ## Part D. Ticks along walks under a lag at every place -/

section D

open TopDown.Bridge.LoopSign

variable {V E : Type} {src tgt : E → V}

/-- The ticks along a walk: a link walked against its arrow counts minus its delay. -/
def ticks (w : E → ℤ) : ∀ {a b : V}, Walk src tgt a b → ℤ
  | _, _, .nil _ => 0
  | _, _, .fwd e p => w e + ticks w p
  | _, _, .bwd e p => -w e + ticks w p

/-- A lag `r v` at every place: the delay of a link grows by the lag at its head less that at its tail. -/
def retime (src tgt : E → V) (r : V → ℤ) (w : E → ℤ) : E → ℤ := fun e => w e + r (tgt e) - r (src e)

/-- **Lags change the ticks along a walk by the lags at its two ends only.** -/
theorem ticks_retime (r : V → ℤ) (w : E → ℤ) : ∀ {a b : V} (p : Walk src tgt a b),
    ticks (retime src tgt r w) p = ticks w p + r b - r a
  | _, _, .nil _ => by simp [ticks]
  | _, _, .fwd e p => by
      have ih := ticks_retime r w p
      simp only [ticks, ih, retime]; ring
  | _, _, .bwd e p => by
      have ih := ticks_retime r w p
      simp only [ticks, ih, retime]; ring

/-- **The ticks round a closed walk are kept by every choice of lags.** -/
theorem retime_closed (r : V → ℤ) (w : E → ℤ) {a : V} (p : Walk src tgt a a) :
    ticks (retime src tgt r w) p = ticks w p := by
  rw [ticks_retime]; ring

/-- Opening every link into `d` links multiplies every count by `d`. -/
theorem ticks_scale (d : ℤ) (w : E → ℤ) : ∀ {a b : V} (p : Walk src tgt a b),
    ticks (fun e => d * w e) p = d * ticks w p
  | _, _, .nil _ => by simp [ticks]
  | _, _, .fwd e p => by
      have ih := ticks_scale d w p
      simp only [ticks, ih]; ring
  | _, _, .bwd e p => by
      have ih := ticks_scale d w p
      simp only [ticks, ih]; ring

end D

/-! ## Part E. Loss is read at the edge of a box -/

/-- **A box with kept wires is one-to-one exactly when the keep tells apart equal answers.** -/
theorem keep_makes_lossless {α β γ : Type*} (f : α → β) (k : α → γ) :
    Injective (fun x => (f x, k x)) ↔ ∀ x y, f x = f y → k x = k y → x = y := by
  constructor
  · intro h x y h1 h2
    exact h (Prod.ext h1 h2)
  · intro h x y hxy
    exact h x y (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)

/-- Every box that also hands on its inputs is one-to-one (textbook: Bennett, Toffoli). -/
theorem inputs_kept_lossless {α β : Type*} (f : α → β) : Injective (fun x => (f x, x)) :=
  fun _ _ h => congrArg Prod.snd h

/-- The gate of three is one-to-one though the NOR inside it is not. -/
theorem lossless_box_of_lossy_gate :
    Injective (fun s : Bool × Bool × Bool =>
      (s.1, s.2.1, xor s.2.2 (TopDown.Floor.GateOfThree.nor s.1 s.2.1))) ∧
    ¬ Injective (fun p : Bool × Bool => TopDown.Floor.GateOfThree.nor p.1 p.2) := by
  constructor
  · decide
  · intro h
    have := @h (true, false) (false, true) (by decide)
    exact absurd this (by decide)

end TopDown.Bridge.BoxInvariants
