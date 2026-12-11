import Mathlib
import TopDown.Floor.GateOfThree

/-!
# The seam between the node's boolean map form and its complement boolean map form (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-233, BOT-234, BOT-236
**Shows:**
- S1 `node By node By`, `mixBack_step`, `mixStep_back`, `mixEquiv`, `seam_bijective`: for ANY choice of two-input function at every place (so for every placing of a complement boolean map stretch in a boolean map net), any group of places, any turn and any shifts, the tick is one-to-one and onto, with its inverse.
- S2 `allBits_still`, `seam_allBits_still`: all bits is still for every placing (boolean map and complement boolean map both give nought on two ones). `uniform_step`: a uniform machine keeps a uniform state uniform and runs it by one place's step.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.GateSeam

open TopDown.Floor.GateOfThree

/-- The gate with any two-input function `f`: slot 2 (`r`) takes `r xor f(p, q)`; slots 0, 1 pass. -/
def gateBy (f : Bool → Bool → Bool) (w : Fin 3 → Bool) : Fin 3 → Bool :=
  fun k => if k = 2 then xor (w 2) (f (w 0) (w 1)) else w k

theorem gateBy_nor : gateBy nor = gate := rfl

/-- **Any such gate is its own inverse.** -/
theorem gateBy_gateBy (f : Bool → Bool → Bool) (w : Fin 3 → Bool) : gateBy f (gateBy f w) = w := by
  funext k
  fin_cases k <;> simp [gateBy]

variable {G : Type*} [AddCommGroup G]

/-- One tick with the function `f m` at place `m`: gate everywhere, turn by `π`, move by `s`. -/
def mixStep (f : G → Bool → Bool → Bool) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G)
    (x : G → Fin 3 → Bool) : G → Fin 3 → Bool :=
  fun i j => gateBy (f (i - s j)) (x (i - s j)) (π j)

theorem mixStep_nor (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G) :
    mixStep (fun _ => nor) π s = step π s := rfl

/-- The inverse: move back, turn back, gate again. -/
def mixBack (f : G → Bool → Bool → Bool) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G)
    (y : G → Fin 3 → Bool) : G → Fin 3 → Bool :=
  fun m => gateBy (f m) (fun k => y (m + s (π.symm k)) (π.symm k))

theorem mixBack_step (f : G → Bool → Bool → Bool) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G)
    (x : G → Fin 3 → Bool) : mixBack f π s (mixStep f π s x) = x := by
  funext m
  simp only [mixBack, mixStep, add_sub_cancel_right, Equiv.apply_symm_apply]
  exact gateBy_gateBy (f m) (x m)

theorem mixStep_back (f : G → Bool → Bool → Bool) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G)
    (y : G → Fin 3 → Bool) : mixStep f π s (mixBack f π s y) = y := by
  funext i j
  simp only [mixStep, mixBack]
  rw [gateBy_gateBy]
  simp

/-- **S1. The mixed tick is one-to-one and onto**, for any function at every place. -/
def mixEquiv (f : G → Bool → Bool → Bool) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G) :
    Equiv.Perm (G → Fin 3 → Bool) where
  toFun := mixStep f π s
  invFun := mixBack f π s
  left_inv := mixBack_step f π s
  right_inv := mixStep_back f π s

/-- NAND on the stretch `A`, NOR elsewhere. -/
def seam (A : G → Bool) : G → Bool → Bool → Bool := fun m => if A m then nand else nor

/-- **S1 for the seam:** every placing of a NAND stretch in a NOR net loses nothing. -/
theorem seam_bijective (A : G → Bool) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G) :
    Function.Bijective (mixStep (seam A) π s) :=
  (mixEquiv (seam A) π s).bijective

/-! ## S2. What stands still, and the two clocks of the empty start -/

/-- **All bits is still** whenever every place's function gives nought on two ones. -/
theorem allBits_still (f : G → Bool → Bool → Bool) (hf : ∀ m, f m true true = false)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G) :
    mixStep f π s (fun _ _ => true) = fun _ _ => true := by
  funext i j
  simp only [mixStep, gateBy]
  split_ifs <;> simp [hf]

theorem seam_allBits_still (A : G → Bool) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G) :
    mixStep (seam A) π s (fun _ _ => true) = fun _ _ => true :=
  allBits_still _ (fun m => by unfold seam; split_ifs <;> rfl) π s

/-- One place's step with the function `f` and the turn `p ← q, q ← r, r ← p`. -/
def placeStepBy (f : Bool → Bool → Bool) (w : Fin 3 → Bool) : Fin 3 → Bool :=
  fun j => gateBy f w (finRotate 3 j)

/-- **A uniform machine runs a uniform state by one place's step.** -/
theorem uniform_step (f : Bool → Bool → Bool) (s : Fin 3 → G) (w : Fin 3 → Bool) :
    mixStep (fun _ => f) (finRotate 3) s (fun _ => w) = fun _ => placeStepBy f w := rfl

theorem uniform_iterate (f : Bool → Bool → Bool) (s : Fin 3 → G) (w : Fin 3 → Bool) (t : ℕ) :
    (mixStep (fun _ => f) (finRotate 3) s)^[t] (fun _ => w) = fun _ => (placeStepBy f)^[t] w := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, uniform_step, Function.iterate_succ_apply']

/-- **The NOR form's empty state is a four-tick clock** (written values 1, 0, 0, 0). -/
theorem nor_empty_clock :
    placeStepBy nor ![false, false, false] = ![false, true, false] ∧
    placeStepBy nor ![false, true, false] = ![true, false, false] ∧
    placeStepBy nor ![true, false, false] = ![false, false, true] ∧
    placeStepBy nor ![false, false, true] = ![false, false, false] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

/-- **The NAND form's empty state is a five-tick clock** (written values 1, 1, 0, 0, 0). -/
theorem nand_empty_clock :
    placeStepBy nand ![false, false, false] = ![false, true, false] ∧
    placeStepBy nand ![false, true, false] = ![true, true, false] ∧
    placeStepBy nand ![true, true, false] = ![true, false, true] ∧
    placeStepBy nand ![true, false, true] = ![false, false, true] ∧
    placeStepBy nand ![false, false, true] = ![false, false, false] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

/-- The written values of the two clocks (slot `r` after the gate). -/
theorem empty_clocks_written :
    (gateBy nor ![false, false, false] 2, gateBy nor ![false, true, false] 2,
      gateBy nor ![true, false, false] 2, gateBy nor ![false, false, true] 2) =
      (true, false, false, false) ∧
    (gateBy nand ![false, false, false] 2, gateBy nand ![false, true, false] 2,
      gateBy nand ![true, true, false] 2, gateBy nand ![true, false, true] 2,
      gateBy nand ![false, false, true] 2) = (true, true, false, false, false) := by
  constructor <;> rfl

/-! ## S3. Nothing moves faster than one place a tick -/

/-- **The cone:** on the line with every shift in `{−1, 0, 1}`, the state at `i` after `t` ticks
depends only on the gates and the start within `t` places. -/
theorem cone (f f' : ℤ → Bool → Bool → Bool) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ)
    (hs : ∀ j, |s j| ≤ 1) (x x' : ℤ → Fin 3 → Bool) (t : ℕ) :
    ∀ i : ℤ, (∀ m, |m - i| ≤ t → f m = f' m) → (∀ m, |m - i| ≤ t → x m = x' m) →
      (mixStep f π s)^[t] x i = (mixStep f' π s)^[t] x' i := by
  induction t with
  | zero => intro i _ hx; simpa using hx i (by simp)
  | succ n ih =>
    intro i hf hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    funext j
    simp only [mixStep]
    have hsj := hs j
    have hsj' : |i - s j - i| ≤ 1 := by simpa [abs_neg] using hsj
    have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    have e1 : f (i - s j) = f' (i - s j) := hf _ (by push_cast; linarith)
    have e2 : (mixStep f π s)^[n] x (i - s j) = (mixStep f' π s)^[n] x' (i - s j) := by
      apply ih
      · intro m hm
        apply hf
        have := abs_sub_le m (i - s j) i
        push_cast; linarith
      · intro m hm
        apply hx
        have := abs_sub_le m (i - s j) i
        push_cast; linarith
    rw [e1, e2]

/-- **Far from the stretch, each side runs its own machine:** if no place within `t` of `i` is
in the stretch, the state at `i` after `t` ticks is that of the NOR form everywhere. -/
theorem far_side_is_own_clock (A : ℤ → Bool) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ)
    (hs : ∀ j, |s j| ≤ 1) (x : ℤ → Fin 3 → Bool) (t : ℕ) (i : ℤ)
    (hA : ∀ m, |m - i| ≤ t → A m = false) :
    (mixStep (seam A) π s)^[t] x i = (step π s)^[t] x i := by
  rw [← mixStep_nor]
  exact cone _ _ π s hs x x t i (fun m hm => by simp [seam, hA m hm]) (fun _ _ => rfl)

/-! ## S5. Complementing the stretch -/

/-- Complement every wire at the places where `c` holds. -/
def flipAt (c : G → Bool) (x : G → Fin 3 → Bool) : G → Fin 3 → Bool := fun i j => xor (c i) (x i j)

/-- The tick with a flip `e i j` on the link arriving in slot `j` at place `i`. -/
def mixStepL (f : G → Bool → Bool → Bool) (e : G → Fin 3 → Bool) (π : Equiv.Perm (Fin 3))
    (s : Fin 3 → G) (x : G → Fin 3 → Bool) : G → Fin 3 → Bool :=
  fun i j => xor (e i j) (mixStep f π s x i j)

/-- **The relabelled machine:** complementing at `c` gives the same wiring with inputs flipped at
the complemented gates, and a flip exactly on the links whose two ends differ in `c`. -/
theorem relabel_formula (c : G → Bool) (f : G → Bool → Bool → Bool) (π : Equiv.Perm (Fin 3))
    (s : Fin 3 → G) (y : G → Fin 3 → Bool) :
    flipAt c (mixStep f π s (flipAt c y)) =
      mixStepL (fun m p q => f m (xor p (c m)) (xor q (c m)))
        (fun i j => xor (c i) (c (i - s j))) π s y := by
  funext i j
  simp only [flipAt, mixStepL, mixStep, gateBy]
  split_ifs
  · cases c i <;> cases c (i - s j) <;> cases y (i - s j) 2 <;> simp [Bool.xor_comm]
  · cases c i <;> cases c (i - s j) <;> simp

/-- Complementing both inputs of a NAND gives OR. -/
theorem nand_both_flipped : (fun p q => nand (xor p true) (xor q true)) = (fun p q => p || q) := by
  funext p q; cases p <;> cases q <;> rfl

/-- Complementing both inputs of a NOR gives AND. -/
theorem nor_both_flipped : (fun p q => nor (xor p true) (xor q true)) = (fun p q => p && q) := by
  funext p q; cases p <;> cases q <;> rfl

/-- **No complementing of inputs moves a NAND gate into NOR's class:** for every flip of NAND's
inputs and every flip of NOR's inputs the two tables differ somewhere (three ones against one). -/
theorem input_flips_keep_class :
    ∀ a b c d : Bool, ∃ p q : Bool, nand (xor p a) (xor q b) ≠ nor (xor p c) (xor q d) := by
  decide

/-! ## S4. A NOR region at all bits lets nothing in from its left (wiring `(−1, 1, −1)`) -/

/-- The wiring of BOT-184: turn `p ← q, q ← r, r ← p`, shifts `(−1, 1, −1)`. -/
def sh : Fin 3 → ℤ := ![-1, 1, -1]

/-- **The shield:** on the line with the wiring `(−1, 1, −1)`, if every gate from place `b` on
gives nought when its first input is a one (NOR does), and the start is all bits from `b` on,
then for ever, from `b` on, `p` and `r` are ones, and `q` is a one from `b + 1` on: whatever the
gates and the start to the left of `b`. A nought sent rightward reaches `q` at `b` and is sent
back. -/
theorem shield (f : ℤ → Bool → Bool → Bool) (b : ℤ)
    (hf : ∀ m, b ≤ m → ∀ q, f m true q = false)
    (x : ℤ → Fin 3 → Bool) (hx : ∀ i, b ≤ i → ∀ k, x i k = true) (t : ℕ) :
    ∀ i, b ≤ i → (mixStep f (finRotate 3) sh)^[t] x i 0 = true ∧
      (mixStep f (finRotate 3) sh)^[t] x i 2 = true ∧
      (b < i → (mixStep f (finRotate 3) sh)^[t] x i 1 = true) := by
  induction t with
  | zero => intro i hi; exact ⟨hx i hi 0, hx i hi 2, fun _ => hx i hi 1⟩
  | succ n ih =>
    intro i hi
    have h0 : sh 0 = -1 := rfl
    have h1 : sh 1 = 1 := rfl
    have h2 : sh 2 = -1 := rfl
    have r0 : finRotate 3 0 = 1 := by decide
    have r1 : finRotate 3 1 = 2 := by decide
    have r2 : finRotate 3 2 = 0 := by decide
    rw [Function.iterate_succ_apply']
    simp only [mixStep, gateBy, h0, h1, h2, r0, r1, r2]
    have a := ih (i + 1) (by omega)
    have a' := ih (i - 1)
    refine ⟨?_, ?_, ?_⟩
    · simp only [sub_neg_eq_add]
      exact a.2.2 (by omega)
    · simp only [sub_neg_eq_add]
      exact a.1
    · intro hbi
      have c := a' (by omega)
      have hf' := hf (i - 1) (by omega) ((mixStep f (finRotate 3) sh)^[n] x (i - 1) 1)
      rw [c.1, c.2.1, hf']
      rfl

/-- **So from `b` on every written value is a one, for ever.** -/
theorem shield_written (f : ℤ → Bool → Bool → Bool) (b : ℤ)
    (hf : ∀ m, b ≤ m → ∀ q, f m true q = false)
    (x : ℤ → Fin 3 → Bool) (hx : ∀ i, b ≤ i → ∀ k, x i k = true) (t : ℕ) (i : ℤ) (hi : b ≤ i) :
    gateBy (f i) ((mixStep f (finRotate 3) sh)^[t] x i) 2 = true := by
  have h := shield f b hf x hx t i hi
  have hf' := hf i hi (((mixStep f (finRotate 3) sh)^[t] x i) 1)
  simp [gateBy, h.1, h.2.1, hf']

/-- NOR gives nought when its first input is a one; NAND does not. -/
theorem nor_true_left (q : Bool) : nor true q = false := rfl
theorem nand_true_left_false : nand true false = true := rfl

end TopDown.Floor.GateSeam
