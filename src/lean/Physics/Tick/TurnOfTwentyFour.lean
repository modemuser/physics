import Physics.Tick.StoreyTurns
import Physics.Particles.ThreeAndTheFourth

/-!
# The turn of 24 by kind

**Records:** CRY-217
**Shows:**
- Whole-table identities by `decide +kernel` (powers of at most 24 of one 8 by 8 table), and finite checks over the 240 certified roots (every list has at most 240 roots).
- `P24_pow8`: the eighth power of `P24` is the table `Q8` (written out); `Q8_eq_A78_sq`, `Q8_eq_mirrors`: it IS the square of `A78`, the turn of nodes 7 and 8 (and not that turn itself), and `A78_sq_is_mirrors` writes it as the mirror of node 7 after the mirror of node 8: the two mirrors of nodes 7 and 8 alone.
- `eighth_fixed_iff`: for every root, the eighth power fixes it exactly when its triple is nought (the 40 roots of storey 5), (-3,-2,-1) (the fourth copy) or (3,2,1) (its mirror); 72 roots. `eighth_fixed_card`: 72. So the eighth power fixes storey 5, the fourth copy and its mirror root by root.
- `eighth_carries`: the eighth power carries the first copy onto the second, the second onto the third and the third onto the first, as sets (`f '' Copy a = Copy b`), and the same for the mirrors (the negatives).
- `eighth_keeps_labels`: for every vector (so every root), the colour pair, the weak pairing, hypercharge and the charge are the same after the eighth power as before.
**Does not show:**
- E8 and its node order. The turn of 24 is `StoreyTurns.P24`, the product of the mirrors of nodes 1, 2, 3, 4, 5, 7, 8, node 1 first, as one whole 8 by 8 table (the name "turn of 24" and the picture that a turn is a day are ours and the model's, not shown).
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Tick.TurnOfTwentyFour

open Matrix Physics.E8.Storeys Physics.E8.Ground
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.Families (Trip trip Copy lab eight mem_rl)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.StoreyTurns (P24 A78 T5 order_A78 order_P24 P24_split)
open Physics.Stack.Turn (smat)
open Physics.Particles.ThreeAndTheFourth (nodeOne nodeTwo nodeThree)

/-! ## 1. The eighth power of the turn of 24 -/

/-- The eighth power of `P24`, written out: only the numbers on nodes 7 and 8 change. -/
def Q8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0, -1;
     0, 0, 0, 0, 0, 0, 1, -1]

theorem P24_pow8 : P24 ^ 8 = Q8 := by decide +kernel

/-- **The eighth power is the square of the turn of nodes 7 and 8.** -/
theorem Q8_eq_A78_sq : P24 ^ 8 = A78 ^ 2 := by decide +kernel

/-- The turn of nodes 7 and 8 itself is not the eighth power. -/
theorem A78_ne_Q8 : A78 ≠ P24 ^ 8 := by decide +kernel

/-- **Made of the mirrors of nodes 7 and 8 alone:** the eighth power is the mirror of node 7 (index 6)
applied after the mirror of node 8 (index 7). -/
theorem A78_sq_is_mirrors : P24 ^ 8 = smat 6 * smat 7 := by decide +kernel

theorem A78_cube : A78 ^ 3 = 1 := by decide +kernel

/-- Its inverse is the turn of nodes 7 and 8: the two compose to the identity. -/
theorem Q8_inverse : A78 * P24 ^ 8 = 1 ∧ P24 ^ 8 * A78 = 1 := by decide +kernel

/-- **Order three, exactly:** the eighth power of the turn of 24 has order 3. -/
theorem order_P24_pow8 : orderOf (P24 ^ 8) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

/-- The turn of 24 splits as the order-3 part on nodes 7, 8 and the order-8 part on nodes 1 to 5
(re-exported from `StoreyTurns`), with order 24. -/
theorem P24_recap : P24 = A78 * T5 ∧ orderOf P24 = 24 ∧ orderOf A78 = 3 :=
  ⟨P24_split, order_P24, order_A78⟩

/-- **On every vector** the eighth power changes only the numbers on nodes 7 and 8. -/
theorem Q8_vec (v : V) : Q8 *ᵥ v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 5 - v 7, v 6 - v 7] := by
  ext i
  fin_cases i <;>
    simp [Q8, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg]

/-! ## 2. Which roots the eighth power fixes -/

/-- The eighth power as a map on vectors. -/
def f8 (v : V) : V := Q8 *ᵥ v

/-- **Fixed root by root:** exactly the roots with triple nought (storey 5), (-3,-2,-1) (the
fourth copy) or (3,2,1) (its mirror). -/
theorem eighth_fixed_iff : ∀ v ∈ rl,
    (f8 v = v ↔ (trip v = (0, 0, 0) ∨ trip v = (-3, -2, -1) ∨ trip v = (3, 2, 1))) := by
  unfold f8 Q8 Physics.Particles.Families.trip ceiling
  decide +kernel

theorem eighth_fixed_card :
    (rl.filter fun v => decide (f8 v = v)).length = 72 := by
  unfold f8 Q8
  decide +kernel

/-- Storey 5, the fourth copy and its mirror are all fixed (the "if" half, stated on the sets). -/
theorem eighth_fixes_sets : ∀ v ∈ rl,
    (trip v = (0, 0, 0) ∨ trip v = (-3, -2, -1) ∨ trip v = (3, 2, 1)) → f8 v = v := fun v hv h =>
  ((eighth_fixed_iff v hv).2 h)

/-! ## 3. The three copies go round -/

/-- The inverse step, the turn of nodes 7 and 8. -/
def g8 (v : V) : V := A78 *ᵥ v

theorem copy_image {f g : V → V} {a b : Trip}
    (hf : ∀ v ∈ rl, trip v = a → f v ∈ rl ∧ trip (f v) = b)
    (hg : ∀ v ∈ rl, trip v = b → g v ∈ rl ∧ trip (g v) = a ∧ f (g v) = v) :
    f '' Copy a = Copy b := by
  ext w
  constructor
  · rintro ⟨v, ⟨hv, htv⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hf v (mem_rl.1 hv) htv
    exact ⟨mem_rl.2 h1, h2⟩
  · rintro ⟨hw, htw⟩
    obtain ⟨h1, h2, h3⟩ := hg w (mem_rl.1 hw) htw
    exact ⟨g w, ⟨mem_rl.2 h1, h2⟩, h3⟩

theorem step_check (a b : Trip) :
    (∀ v ∈ rl, trip v = a → f8 v ∈ rl ∧ trip (f8 v) = b) →
    (∀ v ∈ rl, trip v = b → g8 v ∈ rl ∧ trip (g8 v) = a ∧ f8 (g8 v) = v) →
    f8 '' Copy a = Copy b := fun hf hg => copy_image hf hg

/-- The first, second, third copy and the fourth are the tower's `Families.lab`. -/
theorem lab_eq : lab 0 = (1, 0, 0) ∧ lab 1 = (1, 1, 0) ∧ lab 2 = (1, 1, 1) ∧ lab 3 = (-3, -2, -1) := by
  decide

/-- **The eighth power carries the first copy onto the second, the second onto the third, the third
onto the first** (as sets), and so the mirrors, in the same order. -/
theorem eighth_carries :
    f8 '' Copy (1, 0, 0) = Copy (1, 1, 0) ∧ f8 '' Copy (1, 1, 0) = Copy (1, 1, 1) ∧
    f8 '' Copy (1, 1, 1) = Copy (1, 0, 0) ∧
    f8 '' Copy (-1, 0, 0) = Copy (-1, -1, 0) ∧ f8 '' Copy (-1, -1, 0) = Copy (-1, -1, -1) ∧
    f8 '' Copy (-1, -1, -1) = Copy (-1, 0, 0) := by
  refine ⟨step_check _ _ ?_ ?_, step_check _ _ ?_ ?_, step_check _ _ ?_ ?_,
    step_check _ _ ?_ ?_, step_check _ _ ?_ ?_, step_check _ _ ?_ ?_⟩ <;>
  · try unfold f8
    try unfold g8
    try unfold Q8
    try unfold Physics.Tick.StoreyTurns.A78
    unfold Physics.Particles.Families.trip ceiling
    decide +kernel

/-! ## 4. The labels are kept -/

/-- The colour pair: pairings with the roots of nodes 1 and 3 (put in: "colour"). -/
def colourOf (v : V) : ℤ × ℤ := (pairD v nodeOne, pairD v nodeThree)
/-- The weak pairing: with the root of node 2 (put in: "weak"). -/
def weakOf (v : V) : ℤ := pairD v nodeTwo
/-- Six times hypercharge (reading A, put in). -/
def hyperOf (v : V) : ℤ := Physics.Tick.ChargeAbove.hypAVec ⬝ᵥ v
/-- Three times the electric charge (reading A, put in). -/
def chargeOf (v : V) : ℤ := Physics.Tick.ChargeAbove.elecAVec ⬝ᵥ v

/-- **No label looks at the numbers on nodes 6, 7, 8:** each is a combination of the numbers on
nodes 1 to 5 only. -/
theorem labels_blind (v w : V) (h : ∀ i : Fin 8, i.val < 5 → v i = w i) :
    colourOf v = colourOf w ∧ weakOf v = weakOf w ∧ hyperOf v = hyperOf w ∧ chargeOf v = chargeOf w := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  simp only [colourOf, weakOf, hyperOf, chargeOf, nodeOne, nodeTwo, nodeThree, pairD,
    Physics.Tick.ChargeAbove.hypAVec, Physics.Tick.ChargeAbove.elecAVec, dotProduct,
    Fin.sum_univ_succ]
  simp [h0, h1, h2, h3, h4]

/-- **Every label is kept by the eighth power, on every vector, so on all 240 roots:** colour (nodes 1
and 3), weak (node 2), hypercharge and the charge. -/
theorem eighth_keeps_labels (v : V) :
    colourOf (f8 v) = colourOf v ∧ weakOf (f8 v) = weakOf v ∧ hyperOf (f8 v) = hyperOf v ∧
      chargeOf (f8 v) = chargeOf v := by
  apply labels_blind
  intro i hi
  unfold f8
  rw [Q8_vec]
  fin_cases i <;> simp_all

/-! ## 5. The third power -/

/-- `P24 ^ 3`, written out: it is `T5 ^ 3`, nothing on nodes 6, 7, 8 moves. -/
def Q3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, -1, 0, 0, 1, 0, 0, 0;
     0, -1, -1, 1, 0, 1, 0, 0;
     -1, -1, 0, 0, 1, 1, 0, 0;
     0, -1, -1, 0, 1, 2, 0, 0;
     0, -1, 0, 0, 0, 2, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

/-- Its inverse, `P24 ^ 21 = T5 ^ 5`. -/
def Q3i : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, -1, 0, 0, 1, 0, 0;
     0, 0, 0, 0, -1, 2, 0, 0;
     1, 0, 0, -1, 0, 2, 0, 0;
     1, 1, 0, -1, -1, 3, 0, 0;
     1, 0, 0, 0, -1, 2, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

theorem P24_pow3 : P24 ^ 3 = Q3 ∧ P24 ^ 3 = T5 ^ 3 := by decide +kernel
theorem P24_pow21 : P24 ^ 21 = Q3i ∧ Q3 * Q3i = 1 ∧ Q3i * Q3 = 1 := by decide +kernel

def f3 (v : V) : V := Q3 *ᵥ v
def g3 (v : V) : V := Q3i *ᵥ v

/-- **Every root keeps its triple under the third power**, and goes to a root. -/
theorem third_keeps_triple : ∀ v ∈ rl, f3 v ∈ rl ∧ trip (f3 v) = trip v := by
  unfold f3 Q3 Physics.Particles.Families.trip ceiling
  decide +kernel

theorem third_inverse : ∀ v ∈ rl, g3 v ∈ rl ∧ trip (g3 v) = trip v ∧ f3 (g3 v) = v := by
  unfold f3 g3 Q3 Q3i Physics.Particles.Families.trip ceiling
  decide +kernel

/-- **Every copy of the sixteen is kept as a set** by the third power (all eight triples). -/
theorem third_keeps_copies : ∀ t ∈ eight, f3 '' Copy t = Copy t := by
  intro t ht
  refine copy_image (g := g3) (a := t) (b := t) (fun v hv h => ?_) (fun v hv h => ?_)
  · exact ⟨(third_keeps_triple v hv).1, (third_keeps_triple v hv).2.trans h⟩
  · obtain ⟨h1, h2, h3⟩ := third_inverse v hv
    exact ⟨h1, h2.trans h, h3⟩

/-- Three times the charge, in the ceilings (equal to `elecAVec ⬝ᵥ v`). -/
def q3c (v : V) : ℤ := 3 * v 1 - 4 * v 3 + 3 * v 4

theorem chargeOf_eq (v : V) : chargeOf v = q3c v := by
  unfold chargeOf q3c
  rw [Physics.Tick.ChargeAbove.elecAVec_eq]
  simp [Physics.Particles.Sixteen.q3, ceiling]

/-- **The charge is kept for exactly 24 of the 240 roots by the third power**, and changed for the other
216. -/
theorem third_charge_card :
    (rl.filter fun v => decide (q3c (f3 v) = q3c v)).length = 24 ∧
    (rl.filter fun v => decide (q3c (f3 v) ≠ q3c v)).length = 216 := by
  unfold f3 Q3 q3c
  constructor <;> decide +kernel

theorem third_charge_card' :
    (rl.filter fun v => decide (chargeOf (f3 v) = chargeOf v)).length = 24 ∧
    (rl.filter fun v => decide (chargeOf (f3 v) ≠ chargeOf v)).length = 216 := by
  simp only [chargeOf_eq]
  exact third_charge_card

end Physics.Tick.TurnOfTwentyFour
