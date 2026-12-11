import Physics.E8.Ground
import TopDown.Floor.RotorSixth

/-!
# The step E2 to E3: the mutual triangle

**Records:** CRY-007, CRY-008
**Shows:**
- `slab3`: slab 3 has four roots, `-alpha3`, `alpha3`, `alpha1 + alpha3` and its negative; node 1's mirror swaps them in two pairs (`alpha3` with `alpha1 + alpha3`, and their negatives); node 2's mirror fixes each one (blind to node 2). Finite checks over the 240 certified roots.
- `type_E3`: re-export of `E8Storeys.type_E3` (A2 x A1: colour's triangle, node 2 alone).
- `colour_card`: colour's roots (roots of E8 supported on nodes 1 and 3) are six; with the two directions of the nodes they make eight. Only a count.
- `ring_*`: the ring of three NOTs: no still state (`RingClocks.oddRing_no_fixed`), the six non-constant states form one cycle of length 6, the two constant states a cycle of length 2; a sixth of a turn a tick (`RotorSixth.tick_u`, `tick_v`).
- **`ring_tick_is_minus_triangle`** (the plan's statement that could fail; it HOLDS): `rootOf` sends the six ticking states one to one onto colour's six roots (`rootOf_bijective`, `colourRoots_eq`), and one tick of the ring is MINUS the triangle's own turn, the product of the mirrors of node 1 and node 3 (`triangleTurn.
**Does not show:**
- `colourNodes`: nodes 1 and 3 of E8 (Bourbaki order) are "colour" (the model's reading: "colour, one of three: the mutual triangle"; textbook label: the slab is "the remaining gluons"). "Colour is complex time" is a pointer only (the E8 construction: "new to us", runs 670 to 673), not used.
**Rests on:** none (mathematics only)
-/

namespace Mixed.E8.Triangle

open Physics.E8.Storeys Physics.E8.Ground TopDown.Floor.RingClocks TopDown.Floor.RotorSixth

/-- **Put in.** Colour is nodes 1 and 3 (indices 0 and 2). The tower's reading. -/
def colourNodes (j : Fin 8) : Prop := j = 0 ∨ j = 2

/-- Colour's roots: the roots of E8 that use only nodes 1 and 3. -/
def colourRoots : Set (Fin 8 → ℤ) :=
  {v | IsRoot E8 v ∧ ∀ j : Fin 8, ¬ colourNodes j → v j = 0}

/-- The triangle's own turn: the mirror of node 3 and then the mirror of node 1. -/
def triangleTurn (v : Fin 8 → ℤ) : Fin 8 → ℤ := refl E8 0 (refl E8 2 v)

/-- The readout of the ring of three as a root of nodes 1 and 3: the coefficient `(u + v) / 4`
on node 1 and `v / 2` on node 3 (the Eisenstein integer `z / 2`; whole on the six ticking
states). -/
def rootOf (x : Fin 3 → Bool) : Fin 8 → ℤ :=
  fun j => if j = 0 then (u x + v x) / 4 else if j = 2 then v x / 2 else 0

instance : DecidablePred colourNodes := fun j => by unfold colourNodes; infer_instance

/-- The ring of three's states that tick (are not both all ones and all noughts). -/
def ticking (x : Fin 3 → Bool) : Prop := u x ^ 2 + 3 * v x ^ 2 = 16

instance (x : Fin 3 → Bool) : Decidable (ticking x) := by unfold ticking; infer_instance

/-- Slab 3 as the plain set of four roots. -/
theorem slab3 :
    (∀ w : Fin 8 → ℤ, w ∈ Slab 3 ↔
      w = Pi.single 2 1 ∨ w = -Pi.single 2 1 ∨
      w = Pi.single 0 1 + Pi.single 2 1 ∨ w = -(Pi.single 0 1 + Pi.single 2 1)) ∧
    refl E8 0 (Pi.single 2 1) = Pi.single 0 1 + Pi.single 2 1 ∧
    refl E8 0 (-Pi.single 2 1) = -(Pi.single 0 1 + Pi.single 2 1) ∧
    (∀ w ∈ Slab 3, refl E8 1 w = w ∧ w 1 = 0) := by
  have key : ∀ w ∈ rootList (k := 8) P8,
      ((∀ j : Fin 8, 3 ≤ (j : ℕ) → w j = 0) ∧ w 2 ≠ 0) ↔
      (w = Pi.single 2 1 ∨ w = -Pi.single 2 1 ∨
        w = Pi.single 0 1 + Pi.single 2 1 ∨ w = -(Pi.single 0 1 + Pi.single 2 1)) := by
    decide +kernel
  have key2 : ∀ w ∈ rootList (k := 8) P8,
      ((∀ j : Fin 8, 3 ≤ (j : ℕ) → w j = 0) ∧ w 2 ≠ 0) → refl E8 1 w = w ∧ w 1 = 0 := by
    decide +kernel
  have hsl : ∀ w, w ∈ Slab 3 ↔ IsRoot E8 w ∧ (∀ j : Fin 8, 3 ≤ (j : ℕ) → w j = 0) ∧ w 2 ≠ 0 := by
    intro w
    have h : w ∈ Slab 3 ↔ w ∈ Storey 3 ∧ w 2 ≠ 0 := mem_slab_iff 2 w
    rw [h]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  refine ⟨fun w => ?_, by decide, by decide, fun w hw => ?_⟩
  · rw [hsl]
    constructor
    · rintro ⟨h1, h2⟩
      exact (key w (cert8.mem_rootList.1 h1)).1 h2
    · intro h
      have hr : w ∈ rootList (k := 8) P8 := by
        rcases h with h | h | h | h <;> subst h <;> decide +kernel
      exact ⟨cert8.mem_rootList.2 hr, (key w hr).2 h⟩
  · rw [hsl] at hw
    exact key2 w (cert8.mem_rootList.1 hw.1) hw.2

/-- Re-export: storeys 1 to 3 are A2 x A1 (colour's triangle, node 2 alone). -/
theorem type_E3 :
    Iso (storey 3 (by norm_num)) (Matrix.fromBlocks (CartanMatrix.A 2) 0 0 (CartanMatrix.A 1)) :=
  Physics.E8.Storeys.type_E3

/-- Colour's roots, as a list of the 240 certified roots: exactly six. -/
theorem colour_list : ((rootList (k := 8) P8).filter
    (fun w => decide (∀ j : Fin 8, ¬ colourNodes j → w j = 0))).length = 6 := by
  decide +kernel

/-- **A count.** Colour has six roots; with the two directions of its two nodes that makes eight. -/
theorem colour_card : colourRoots.ncard = 6 ∧ colourRoots.ncard + 2 = 8 := by
  have hn : colourRoots.ncard = 6 := by
    have h := cert8.ncard_filter (fun w => ∀ j : Fin 8, ¬ colourNodes j → w j = 0)
    exact h.trans colour_list
  exact ⟨hn, by omega⟩

/-- The six ticking states of the ring of three are one to one with colour's six roots. -/
theorem colourRoots_eq : colourRoots = {v | ∃ x : Fin 3 → Bool, ticking x ∧ rootOf x = v} := by
  have fwd : ∀ w ∈ rootList (k := 8) P8, (∀ j : Fin 8, ¬ colourNodes j → w j = 0) →
      ∃ x : Fin 3 → Bool, ticking x ∧ rootOf x = w := by
    decide +kernel
  have bwd : ∀ x : Fin 3 → Bool, ticking x →
      rootOf x ∈ rootList (k := 8) P8 ∧ ∀ j : Fin 8, ¬ colourNodes j → rootOf x j = 0 := by
    decide +kernel
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    exact fwd w (cert8.mem_rootList.1 h1) h2
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, b⟩ := bwd x hx
    exact ⟨cert8.mem_rootList.2 a, b⟩

/-- `rootOf` is one to one on the ticking states. -/
theorem rootOf_injective : ∀ x y : Fin 3 → Bool, ticking x → ticking y → rootOf x = rootOf y →
    x = y := by
  decide +kernel

/-- `rootOf` is a bijection from the ticking states onto colour's roots. -/
theorem rootOf_bijective :
    Set.BijOn rootOf {x | ticking x} colourRoots := by
  refine ⟨?_, fun x hx y hy h => rootOf_injective x y hx hy h, ?_⟩
  · intro x hx
    rw [colourRoots_eq]; exact ⟨x, hx, rfl⟩
  · intro w hw
    rw [colourRoots_eq] at hw
    obtain ⟨x, hx, h⟩ := hw
    exact ⟨x, hx, h⟩

/-- The ring of three: no still state (re-export of `RingClocks.oddRing_no_fixed`). -/
theorem ring_no_still (x : Fin 3 → Bool) : ringStep x ≠ x :=
  oddRing_no_fixed (m := 2) (by decide) x

/-- The ring of three: the six ticking states are one cycle of length 6, the other two (all
noughts, all ones) are a cycle of length 2. Finite check over the 8 states. -/
theorem ring_cycles :
    (∀ x : Fin 3 → Bool, ticking x →
      ringStep^[6] x = x ∧ ∀ k : ℕ, 0 < k → k < 6 → ringStep^[k] x ≠ x) ∧
    (∀ x : Fin 3 → Bool, ¬ ticking x → ringStep^[2] x = x) ∧
    (∀ x : Fin 3 → Bool, ticking x → ticking (ringStep x)) := by
  have h6 : ∀ x : Fin 3 → Bool, ticking x →
      ringStep^[6] x = x ∧ ringStep^[1] x ≠ x ∧ ringStep^[2] x ≠ x ∧ ringStep^[3] x ≠ x ∧
        ringStep^[4] x ≠ x ∧ ringStep^[5] x ≠ x := by decide +kernel
  refine ⟨fun x hx => ⟨(h6 x hx).1, fun k h1 h2 => ?_⟩, ?_, ?_⟩
  · obtain ⟨_, a1, a2, a3, a4, a5⟩ := h6 x hx
    interval_cases k <;> assumption
  · decide +kernel
  · decide +kernel

/-- Ticking states stay ticking after any number of ticks. -/
theorem iter_ticking (x : Fin 3 → Bool) (hx : ticking x) (k : ℕ) : ticking (ringStep^[k] x) := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact ring_cycles.2.2 _ ih

/-- Re-export: a sixth of a turn a tick on the readout (`RotorSixth`). -/
theorem ring_sixth (x : Fin 3 → Bool) :
    2 * u (ringStep x) = u x + 3 * v x ∧ 2 * v (ringStep x) = v x - u x :=
  ⟨tick_u x, tick_v x⟩

/-- The triangle's turn has order 3 on colour's roots. -/
theorem triangleTurn_cubed (x : Fin 3 → Bool) (hx : ticking x) :
    triangleTurn (triangleTurn (triangleTurn (rootOf x))) = rootOf x := by
  revert x; decide +kernel

/-- **The tick of the ring of three is minus the triangle's own turn on colour's six roots.**
`rootOf` is a bijection from the six ticking states to colour's six roots, linear in the readout,
and one tick goes to the negative of the product of the mirrors of node 1 and node 3. -/
theorem ring_tick_is_minus_triangle (x : Fin 3 → Bool) (hx : ticking x) :
    rootOf (ringStep x) = -triangleTurn (rootOf x) := by
  revert x; decide +kernel

/-- `-triangleTurn` carries colour's roots to themselves and is one 6-cycle on them: no power
from 1 to 5 is the identity at a root, the sixth is. -/
theorem negTriangle_order (x : Fin 3 → Bool) (hx : ticking x) :
    (∀ k : ℕ, 0 < k → k < 6 → ((fun v => -triangleTurn v)^[k]) (rootOf x) ≠ rootOf x) ∧
      ((fun v => -triangleTurn v)^[6]) (rootOf x) = rootOf x := by
  have h : ∀ k : ℕ, ((fun v => -triangleTurn v)^[k]) (rootOf x) = rootOf (ringStep^[k] x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (ring_tick_is_minus_triangle _ (iter_ticking x hx k)).symm
  obtain ⟨h6, hk⟩ := ring_cycles.1 x hx
  refine ⟨fun k hk0 hk6 heq => ?_, by rw [h, h6]⟩
  rw [h] at heq
  exact hk k hk0 hk6 (rootOf_injective _ _ (iter_ticking x hx k) hx heq)

/-- The tick is NOT the triangle's turn itself (that has order 3, the tick order 6). -/
theorem ring_tick_not_triangle : ∀ x : Fin 3 → Bool, ticking x →
    rootOf (ringStep x) ≠ triangleTurn (rootOf x) := by
  decide +kernel

end Mixed.E8.Triangle
