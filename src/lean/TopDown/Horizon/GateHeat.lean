import TopDown.Floor.HorizonFairness
import TopDown.Horizon.OnesAndZeros

/-!
# The mark is the node's heat: what one boolean map must keep (WAL-142, tested) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-143, WAL-144
**Shows:**
- What must be kept (L1). `one_bit_keep_fails`: for every keep of one bit, two inputs give the same (answer, keep): one kept bit always loses something. `two_bit_keep_works`: keeping the two inputs (what the floor's three-wire `norx` keeps) loses nothing.
- Back and forth (L2). `back node`: an explicit back-run from (answer, keep) to the input. `step loses`: with the keep thrown away, (bit, tick) and (tick, bit) give the same answer.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- First reader and a hostile second reader (.json). Three irrational amounts, seven shifts, three independent pairs, five rational pairs, n to 1e6; the overlap law and the coprime case are by hand and computed, not in Lean.
**Rests on:** none (mathematics only)
-/

noncomputable section

namespace TopDown.Horizon.GateHeat


open TopDown.Floor.RegionBehindHorizon TopDown.Floor.HorizonCoin TopDown.Floor.HorizonFairness
open Finset MeasureTheory TopDown.Horizon.OnesAndZeros

/-! ## 1. What must be kept -/

/-- The keep of one NOR: nothing when a bit is handed on, one of three values when a tick is. -/
def keep3 : Bool → Bool → Option (Fin 3)
  | false, false => none
  | true, false => some 0
  | false, true => some 1
  | true, true => some 2

/-- One gate: hand on the NOR, keep the rest. -/
def gate (p : Bool × Bool) : Bool × Option (Fin 3) := (norB p.1 p.2, keep3 p.1 p.2)

/-- **No keep of one bit is enough.** -/
theorem one_bit_keep_fails :
    ∀ k : Bool → Bool → Bool,
      ¬ Function.Injective (fun p : Bool × Bool => (norB p.1 p.2, k p.1 p.2)) := by
  decide

/-- **Keeping both inputs (the floor's `norx`) is enough.** -/
theorem two_bit_keep_works :
    Function.Injective (fun p : Bool × Bool => (norB p.1 p.2, p)) := by
  intro p q h
  exact (Prod.mk.inj h).2

/-- **The keep is forced up to relabelling.** For a keep with values in any type, (answer, keep)
loses nothing exactly when the three inputs that hand on a tick get three different keeps. The keep
of the input that hands on a bit (two ticks) is free. -/
theorem keep_lossless_iff {K : Type*} (k : Bool → Bool → K) :
    Function.Injective (fun p : Bool × Bool => (norB p.1 p.2, k p.1 p.2)) ↔
      (k true false ≠ k false true ∧ k true false ≠ k true true ∧ k false true ≠ k true true) := by
  constructor
  · intro h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have := @h (true, false) (false, true) (by simp [norB, e]); simp at this
    · have := @h (true, false) (true, true) (by simp [norB, e]); simp at this
    · have := @h (false, true) (true, true) (by simp [norB, e]); simp at this
  · rintro ⟨h1, h2, h3⟩ ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hn, hk⟩ := h
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [norB, eq_comm]

/-- One input hands on a bit, three hand on a tick. -/
theorem fibre_counts :
    (univ.filter (fun p : Bool × Bool => norB p.1 p.2 = true)).card = 1 ∧
      (univ.filter (fun p : Bool × Bool => norB p.1 p.2 = false)).card = 3 := by
  decide

theorem keep3_lossless : Function.Injective gate := by
  unfold gate
  exact (keep_lossless_iff keep3).2 (by decide)

theorem keep3_none_iff (x y : Bool) : keep3 x y = none ↔ norB x y = true := by
  cases x <;> cases y <;> decide

/-! ## 2. Back and forth -/

/-- The back-run: from the answer and the keep, the input. -/
def back : Bool × Option (Fin 3) → Bool × Bool
  | (_, none) => (false, false)
  | (_, some k) => ![(true, false), (false, true), (true, true)] k

/-- **With the heat handed back the gate runs backwards.** -/
theorem back_gate : ∀ p : Bool × Bool, back (gate p) = p := by decide

/-- **With the heat thrown away it is a plain NOR**: two different inputs, one answer. -/
theorem nor_loses :
    norB true false = norB false true ∧ ((true, false) : Bool × Bool) ≠ (false, true) ∧
      ¬ Function.Injective (fun p : Bool × Bool => norB p.1 p.2) := by
  refine ⟨rfl, by decide, fun h => ?_⟩
  have := @h (true, false) (false, true) rfl
  simp at this

/-- The floor's gate on a fresh third wire hands on the NOR and keeps both inputs. -/
theorem norx_fresh : ∀ x y : Bool, (ROp.norx 2 0 1).apply [x, y, false] = [x, y, norB x y] := by
  decide

/-- Done twice it gives back what went in, for every third wire. -/
theorem norx_twice (w : List Bool) :
    (ROp.norx 2 0 1).apply ((ROp.norx 2 0 1).apply w) = w :=
  ROp.apply_apply _ (by decide) w

/-- On a third wire that is not fresh the gate hands on the flipped NOR. -/
theorem norx_not_fresh : ∀ x y : Bool, (ROp.norx 2 0 1).apply [x, y, true] = [x, y, !norB x y] := by
  decide

/-- **A back-run without the heat misses**: replace the kept inputs by fresh ticks, run back. -/
theorem norx_back_needs_heat :
    (ROp.norx 2 0 1).apply [false, false, norB true false] ≠ [true, false, false] := by
  decide

/-! ## 3. No two-wire gate that loses nothing makes a NOR -/

/-- Every gate of two wires in and two out that loses nothing is a swap, flips and an add. -/
theorem lossless_two_wire_affine :
    ∀ f : Bool × Bool → Bool × Bool, Function.Injective f →
      ∃ a b c d e g : Bool, ∀ x y : Bool,
        f (x, y) = (xor (xor (a && x) (b && y)) e, xor (xor (c && x) (d && y)) g) := by
  decide +kernel

theorem lossless_two_wire_count :
    (univ.filter (fun f : Bool × Bool → Bool × Bool => Function.Injective f)).card = 24 := by
  decide +kernel

/-- **None of them has NOR as an output.** -/
theorem no_lossless_nor :
    ∀ f : Bool × Bool → Bool × Bool, Function.Injective f →
      (∃ x y, (f (x, y)).1 ≠ norB x y) ∧ (∃ x y, (f (x, y)).2 ≠ norB x y) := by
  decide +kernel

/-- **Nor NAND.** -/
theorem no_lossless_nand :
    ∀ f : Bool × Bool → Bool × Bool, Function.Injective f →
      (∃ x y, (f (x, y)).1 ≠ !(x && y)) ∧ (∃ x y, (f (x, y)).2 ≠ !(x && y)) := by
  decide +kernel

/-- With a third wire it can: inputs pass, the third gets `⊕ NOR`; this loses nothing. -/
theorem three_wire_nor :
    Function.Injective (fun p : Bool × Bool × Bool => (p.1, p.2.1, xor p.2.2 (norB p.1 p.2.1))) := by
  decide

/-! ## 4. The 3/4 -/

/-- **Something is kept exactly when a tick is handed on**, which is the NAND of the inputs with
ticks and bits swapped. -/
theorem keep_some_iff (x y : Bool) :
    (keep3 x y).isSome = !(norB x y) ∧ (keep3 x y).isSome = !((!x) && (!y)) := by
  cases x <;> cases y <;> decide

theorem keep_count : (univ.filter (fun p : Bool × Bool => (keep3 p.1 p.2).isSome)).card = 3 := by
  decide

/-- The swap of ticks and bits on every cell. -/
def swapAll (ι : Type*) : (ι → Bool) ≃ (ι → Bool) where
  toFun x i := !x i
  invFun x i := !x i
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- **For two different cells of a fair box something is kept with chance 3/4**: the floor's
wall bit is heat with chance 3/4 (`wall_prob`), and the keep is that wall bit with ticks and bits
swapped on the cells; the swap keeps the fair law. -/
theorem keep_prob {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι} (hpq : p ≠ q) :
    (unif ι).real {x | (keep3 (x p) (x q)).isSome = true} = 3 / 4 := by
  have hs : {x : ι → Bool | (keep3 (x p) (x q)).isSome = true} =
      swapAll ι ⁻¹' {x | nandW p q x = true} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, swapAll, Equiv.coe_fn_mk, nandW]
    cases x p <;> cases x q <;> decide
  rw [hs, (unif_preserved (swapAll ι)).measureReal_preimage
    (Set.toFinite _).measurableSet.nullMeasurableSet]
  exact wall_prob hpq

/-- **The floor's wall bit is the mirror**: under the full swap (inputs and output) the floor's
NAND is the NOR, and its heat (a bit written) becomes a tick handed on. -/
theorem floor_mirror (x y : Bool) :
    (!(!((!x) && (!y)))) = norB x y ∧ ((!((!x) && (!y))) = true ↔ (keep3 x y).isSome = true) := by
  cases x <;> cases y <;> decide

/-- On the same cells without the swap the floor's heat and the keep differ on two inputs. -/
theorem keep_not_floor_heat :
    (univ.filter (fun p : Bool × Bool => (keep3 p.1 p.2).isSome ≠ !(p.1 && p.2))).card = 2 := by
  decide

/-! ## 5. One side and both sides -/

/-- The answer handed on at tick `t` by one NOR fed by two streams. -/
def handed (s u : ℕ → Bool) (t : ℕ) : Bool := norB (s t) (u t)

/-- The tape: one keep a tick, each on a fresh place. -/
def tape (s u : ℕ → Bool) : ℕ → List (Option (Fin 3))
  | 0 => []
  | n + 1 => tape s u n ++ [keep3 (s n) (u n)]

theorem tape_length (s u : ℕ → Bool) (n : ℕ) : (tape s u n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tape, ih]

/-- **From the side that hands on, the wall only adds.** -/
theorem tape_only_adds (s u : ℕ → Bool) {n m : ℕ} (h : n ≤ m) : tape s u n <+: tape s u m := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

theorem tape_get (s u : ℕ → Bool) {n t : ℕ} (ht : t < n) :
    (tape s u n)[t]? = some (keep3 (s t) (u t)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [tape]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
    · rw [List.getElem?_append_left (by rw [tape_length]; exact h)]; exact ih h
    · subst h; rw [List.getElem?_append_right (by rw [tape_length])]; simp [tape_length]

/-- **From both sides together nothing is lost**: answers and tape give back every input. -/
theorem both_sides_lossless (s u s' u' : ℕ → Bool) (n : ℕ)
    (hh : ∀ t < n, handed s u t = handed s' u' t) (ht : tape s u n = tape s' u' n) :
    ∀ t < n, s t = s' t ∧ u t = u' t := by
  intro t htn
  have hk : keep3 (s t) (u t) = keep3 (s' t) (u' t) := by
    have := tape_get s u htn; rw [ht, tape_get s' u' htn] at this
    exact (Option.some.inj this).symm
  have hn := hh t htn
  simp only [handed] at hn
  have hp := @keep3_lossless (s t, u t) (s' t, u' t) (by simp [gate, hk, hn])
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- **The answers alone lose.** -/
theorem one_side_loses :
    ∃ s u s' u' : ℕ → Bool, (∀ t, handed s u t = handed s' u' t) ∧ s ≠ s' :=
  ⟨fun _ => true, fun _ => false, fun _ => false, fun _ => true, fun _ => rfl,
    fun h => by simpa using congrFun h 0⟩

theorem keep_len (x y : Bool) :
    (List.filter (fun k => k.isSome) [keep3 x y]).length = if norB x y = false then 1 else 0 := by
  cases x <;> cases y <;> rfl

/-- **Heat is made exactly when a tick is handed on**, counted. -/
theorem heat_count (s u : ℕ → Bool) (n : ℕ) :
    ((tape s u n).filter (fun k => k.isSome)).length = zeros (handed s u) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tape, List.filter_append, List.length_append, ih, zeros_succ]
    have e : (List.filter (fun k => k.isSome) [keep3 (s n) (u n)]).length =
        if handed s u n = false then 1 else 0 := by
      simp only [handed]; exact keep_len _ _
    rw [e]

theorem heat_plus_bits (s u : ℕ → Bool) (n : ℕ) :
    ((tape s u n).filter (fun k => k.isSome)).length + ones (handed s u) n = n := by
  rw [heat_count]; exact zeros_add_ones _ n

/-- The ticks that went in are not read off the answer and whether heat was made. -/
theorem ticks_in_not_read :
    (gate (true, false)).1 = (gate (true, true)).1 ∧
      (gate (true, false)).2.isSome = (gate (true, true)).2.isSome := by
  decide

/-! ## 6. Shares -/

/-- **On the grid the bits handed on are the product of the ticks.** -/
theorem grid_product (s u : ℕ → Bool) (n m : ℕ) :
    ((range n ×ˢ range m).filter (fun ij => norB (s ij.1) (u ij.2) = true)).card =
      zeros s n * zeros u m := by
  have h2 : (range n ×ˢ range m).filter (fun ij => norB (s ij.1) (u ij.2) = true) =
      (range n ×ˢ range m).filter (fun ij => s ij.1 = false ∧ u ij.2 = false) :=
    Finset.filter_congr (fun ij _ => by cases s ij.1 <;> cases u ij.2 <;> simp [norB])
  rw [h2, show (range n ×ˢ range m).filter (fun ij => s ij.1 = false ∧ u ij.2 = false) =
      (range n).filter (fun i => s i = false) ×ˢ (range m).filter (fun j => u j = false) from by
    ext ⟨i, j⟩; simp only [mem_filter, mem_product]; tauto, card_product]
  rfl

/-- **One stream on both wires: the bits handed on are its ticks.** No square. -/
theorem same_wire (s : ℕ → Bool) (n : ℕ) :
    ones (fun t => norB (s t) (s t)) n = zeros s n := by
  unfold ones zeros
  congr 1
  ext t; cases s t <;> simp [norB]

/-- Two carry streams of one amount from one start are one stream. -/
theorem carry_same_start (a : ℕ → ℝ) (c₀ : ℝ) (n : ℕ) :
    ones (fun t => norB (carry a c₀ t) (carry a c₀ t)) n = zeros (carry a c₀) n :=
  same_wire _ n

end TopDown.Horizon.GateHeat
