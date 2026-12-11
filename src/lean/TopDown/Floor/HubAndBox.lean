import TopDown.Floor.ArmLoops

/-!
# The model's hub and the count behind its box's sixteen (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-224, BOT-227, BOT-228, BOT-229
**Shows:**
- The mutual three (`mutualThree`): `mutual_fixed`: its only still states are the three with one node on; `mutual_still_pair`: `000` and `111` swap every tick; `mutual_image`: one tick maps its eight states onto five, so three starts are merged (`011`, `101`, `110` all go to `000`).
- The hub of five in the reduced net of `ArmLoops.hubStep` (the bus is the clock node itself: no tap, bus or enable nodes, no memories; one start, triangle `100` and hub all off; the box read from tick 30, locked to the clock), for every choice the model's text leaves open of which clock node a generation taps and where.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Tried (run 1274, second read): the box's binary tableau of the Clifford part (z = 0, x of rank 4 with kernel the 16 render chords; expected, since without the latch the three rounds refocus exactly and a Z part only changes a global sign);.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.HubAndBox

open TopDown.Floor.RingClocks TopDown.Floor.ArmLoops

/-! ## 1. The mutual three -/

/-- A mutual three: each gate the NOR of the other two. -/
def mutualThree (x : Fin 3 → Bool) : Fin 3 → Bool := fun i => RingClocks.nor (x (i + 1)) (x (i + 2))

/-- **Its still states are the three with one gate on.** -/
theorem mutual_fixed : ∀ x : Fin 3 → Bool, mutualThree x = x ↔
    (x = ![true, false, false] ∨ x = ![false, true, false] ∨ x = ![false, false, true]) := by
  decide

/-- **`000` and `111` swap every tick.** -/
theorem mutual_still_pair : mutualThree ![false, false, false] = ![true, true, true] ∧
    mutualThree ![true, true, true] = ![false, false, false] := by decide

/-- **One tick maps the eight states onto five**: three starts are merged. -/
theorem mutual_image : (Finset.univ.image mutualThree).card = 5 := by decide

theorem mutual_merge : mutualThree ![false, true, true] = ![false, false, false] ∧
    mutualThree ![true, false, true] = ![false, false, false] ∧
    mutualThree ![true, true, false] = ![false, false, false] := by decide

/-! ## 2. The hub of five, for every choice of taps and entries -/

/-- **Fifteen boxes at a hub of five**: every clock gate `g` and every entry `e` on the ring of five
give a different box. -/
theorem fifteen_boxes_five :
    ((List.finRange 3).flatMap fun g => (List.finRange 5).map fun e => box 4 e g).Nodup := by
  decide +kernel

/-- Equal boxes at a hub of five have equal clock gate and equal entry. -/
theorem box_five_inj : ∀ g g' : Fin 3, ∀ e e' : Fin 5, box 4 e g = box 4 e' g' → g = g' ∧ e = e' := by
  decide +kernel

/-- **Nine for every choice.** Whichever clock gate each generation taps (any one-to-one `σ`) and
wherever each row enters (any one-to-one `ε` into the ring of five), the nine boxes are pairwise
different. -/
theorem nine_for_every_choice (σ : Fin 3 → Fin 3) (ε : Fin 3 → Fin 5) (hσ : Function.Injective σ)
    (hε : Function.Injective ε) :
    ∀ g g' r r' : Fin 3, box 4 (ε r) (σ g) = box 4 (ε r') (σ g') → g = g' ∧ r = r' := by
  intro g g' r r' h
  obtain ⟨h1, h2⟩ := box_five_inj _ _ _ _ h
  exact ⟨hσ h1, hε h2⟩

/-- The hub with the bus inverted: the entry is `NOR(own predecessor, NOT triangle gate g)`. -/
def hubStepNot {m : ℕ} (e : Fin (m + 1)) (g : Fin 3) (z : (Fin 3 → Bool) × (Fin (m + 1) → Bool)) :
    (Fin 3 → Bool) × (Fin (m + 1) → Bool) :=
  (ringStep z.1, fun i => if i = e then RingClocks.nor (z.2 (i - 1)) (!(z.1 g)) else !(z.2 (i - 1)))

def boxNot (N : ℕ) (e : Fin (N + 1)) (g : Fin 3) : List (Fin (N + 1) → Bool) :=
  (List.range 6).map fun k => ((hubStepNot e g)^[30 + k] (![true, false, false], fun _ => false)).2

/-- **Fifteen boxes with the bus inverted**, and none of them is one of the first fifteen. -/
theorem fifteen_boxes_five_not :
    (((List.finRange 3).flatMap fun g => (List.finRange 5).map fun e => boxNot 4 e g) ++
      ((List.finRange 3).flatMap fun g => (List.finRange 5).map fun e => box 4 e g)).Nodup := by
  decide +kernel

/-- **A ring of seven**: the 21 pairs (clock gate, entry) give 21 different boxes. -/
theorem twentyone_boxes_seven :
    ((List.finRange 3).flatMap fun g => (List.finRange 7).map fun e => box 6 e g).Nodup := by
  decide +kernel

/-! ## 3. The arithmetic of the box's chords -/

/-- The key bits of a chord: slot `k` XOR slot `k + 4`, as a number `0 .. 15`. -/
def keyOf (c : Fin 256) : ℕ := (c.val ^^^ (c.val >>> 4)) % 16

/-- The number of slots on. -/
def slotsOn (c : ℕ) (n : ℕ) : ℕ := ((List.range n).filter (fun i => c.testBit i)).length

/-- **Every key pattern is held by sixteen chords.** -/
theorem key_fibres : ∀ κ : Fin 16, (Finset.univ.filter (fun c : Fin 256 => keyOf c = κ.val)).card = 16 := by
  decide +kernel

/-- **The sixteen chords with no key on are even.** -/
theorem kernel_even : ∀ c : Fin 256, keyOf c = 0 → slotsOn c.val 8 % 2 = 0 := by decide +kernel

/-- **The other 240: 128 odd, 112 even.** -/
theorem others_split :
    (Finset.univ.filter (fun c : Fin 256 => keyOf c ≠ 0)).card = 240 ∧
    (Finset.univ.filter (fun c : Fin 256 => keyOf c ≠ 0 ∧ slotsOn c.val 8 % 2 = 1)).card = 128 ∧
    (Finset.univ.filter (fun c : Fin 256 => keyOf c ≠ 0 ∧ slotsOn c.val 8 % 2 = 0)).card = 112 := by
  decide +kernel

/-- **A chord's parity is its key bits' parity.** -/
theorem parity_is_key_parity : ∀ c : Fin 256, slotsOn c.val 8 % 2 = slotsOn (keyOf c) 4 % 2 := by
  decide +kernel

/-- The pair form: how many keys have both faces on, mod 2. -/
def pairForm (c : Fin 256) : ℕ := slotsOn (c.val &&& (c.val >>> 4)) 4 % 2

/-- **The pair form splits the 255 nonzero chords 120 + 135** (TEXTBOOK count of a plus-type form). -/
theorem pair_form_split :
    (Finset.univ.filter (fun c : Fin 256 => c ≠ 0 ∧ pairForm c = 1)).card = 120 ∧
    (Finset.univ.filter (fun c : Fin 256 => c ≠ 0 ∧ pairForm c = 0)).card = 135 := by
  decide +kernel

/-- **Only at eight**: `2^(n-1) - 2^(n/2) = 2 n (n - 1)` for `n = 2m`, `1 ≤ m ≤ 20`, only at `n = 8`. -/
theorem only_eight : ∀ m : Fin 21, 1 ≤ m.val →
    (2 ^ (2 * m.val - 1) - 2 ^ m.val = 2 * (2 * m.val) * (2 * m.val - 1) ↔ m.val = 4) := by
  decide +kernel

/-! ## 4. The eight-ring's links over two values: why opposite slots pair (a lead for the box) -/

/-- Turn the eight slots of a chord by `r` places round the ring. -/
def rot (c r : ℕ) : ℕ := ((c <<< r) ||| (c >>> (8 - r))) % 256

/-- The ring's links counted mod 2: each slot gets the XOR of its two neighbours. -/
def ringA (c : ℕ) : ℕ := (rot c 1 ^^^ rot c 7) % 256

/-- **The eight-ring's links, taken four times, give nothing** (mod 2). -/
theorem ring_four_zero : ∀ c : Fin 256, ringA (ringA (ringA (ringA c.val))) = 0 := by decide +kernel

/-- **Taken twice, they give nothing exactly on the sixteen chords with no key on**: the chords that
are their own turn by four places, slot `k` equal to slot `k + 4`. -/
theorem ring_two_kernel : ∀ c : Fin 256, ringA (ringA c.val) = 0 ↔ keyOf c = 0 := by decide +kernel

end TopDown.Floor.HubAndBox
