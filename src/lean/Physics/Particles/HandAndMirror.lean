import Physics.Particles.SpinInTheBlocks

/-!
# The hand of the sixteen against its mirror is the product of five signs

**Records:** CRY-193
**Shows:**
- Shown (finite checks over the 192 roots in neither four, or the 24 roots of a four; `decide +kernel`; no `sorry`, no new axiom, no `native_decide`; algebra where said).**
- §1 `five_signs`, `five_signs_roots`: for every root of every one of the eight copies, all five doubled values (the four wires of `F_v0` and `w5`) are plus or minus one, and the product of the five is `kind t`: constant on each copy, `-1` on the model's four `(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)`, `+1` on their.
- §2 `four_product_counts`: on every copy `P4` is `+1` on exactly 8 roots and `-1` on exactly 8 (so it never tells a copy from its mirror). `pairD_w5` (algebra): the doubled value along `w5` is minus the first slot sign `Sixteen.sg v 0` of any vector.
- §3 What changes the five-sign product (`P5`), as maps of the machine, on the 128 roots of the eight copies.
- §4 `w5_is_second_wire`: `w5` is minus the first wire of `S_v0`, the same vector for every copy (the copies differ in which roots they hold, not in `w5`).
**Does not show:**
- E8 and its node order; the first four, the second four, the frame `F_v0` and the fifth wire `w5` of `SpinInTheBlocks`, with the signs they were given (which sign is "left" is a convention, nothing here picks one); the eight copies of the sixteen (`Families.eight`); the model's four copies `Families.lab` (status:.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.HandAndMirror

open Physics.E8.Storeys Matrix Physics.E8.FirstFiveStoreys Physics.Tick.ThreeSixtyFours
open Physics.Particles.SpinInTheBlocks
open Physics.Particles.Families (Trip trip Copy eight)
open Physics.Particles.ThreeAndFamilies (copy_rest_check mem_copy)

/-- The product of the four doubled values along `F_v0` (CRY-187's hand). -/
def P4 (v : V) : ℤ := (dpat F_v0 v).prod

/-- The product of the five doubled values: the four of `F_v0` and the one along `w5`. -/
def P5 (v : V) : ℤ := P4 v * pairD v w5

/-- Named split: `-1` on the tower's four copies, `+1` on their mirrors. Put in as a name. -/
def kind (t : Trip) : ℤ :=
  if t = (1, 0, 0) ∨ t = (1, 1, 0) ∨ t = (1, 1, 1) ∨ t = (-3, -2, -1) then -1 else 1

/-! ## §1 Five signs, and their product is the copy's kind -/

theorem five_signs :
    ∀ v ∈ restL, trip v ∈ eight →
      (∀ u ∈ F_v0, pairD v u = 1 ∨ pairD v u = -1) ∧ (pairD v w5 = 1 ∨ pairD v w5 = -1) ∧
      P5 v = kind (trip v) := by
  decide +kernel

/-- **(1) Every root of every copy has five signs, with product `kind t`.** -/
theorem five_signs_roots {t : Trip} (ht : t ∈ eight) {v : V} (hv : v ∈ Copy t) :
    (∀ u ∈ F_v0, pairD v u = 1 ∨ pairD v u = -1) ∧ (pairD v w5 = 1 ∨ pairD v w5 = -1) ∧
      P5 v = kind t := by
  obtain ⟨hr, h⟩ := mem_copy.1 hv
  have hl : v ∈ restL := copy_rest_check v (Families.mem_rl.1 hr) (by rw [h]; exact ht)
  have := five_signs v hl (by rw [h]; exact ht)
  rwa [h] at this

theorem kind_split :
    (∀ t ∈ eight, kind t = -1 ↔ ∃ i : Fin 4, t = Families.lab i) ∧
    (∀ t ∈ eight, kind (-t) = - kind t) := by
  decide +kernel

theorem pairD_neg_left (v w : V) : pairD (-v) w = - pairD v w := by
  simp only [pairD, Pi.neg_apply]; ring

/-- A root and its opposite: the same four-sign product, opposite five-sign product. -/
theorem product_neg (v : V) : P4 (-v) = P4 v ∧ P5 (-v) = - P5 v := by
  have h : ∀ u : V, pairD (-v) u = - pairD v u := fun u => pairD_neg_left v u
  simp only [P5, P4, dpat, F_v0, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h]
  constructor <;> ring

/-! ## §2 The four-sign product is the sign along `w5`, up to the kind -/

theorem four_product_counts :
    ∀ t ∈ eight,
      (restL.filter fun v => decide (trip v = t ∧ P4 v = 1)).length = 8 ∧
      (restL.filter fun v => decide (trip v = t ∧ P4 v = -1)).length = 8 := by
  decide +kernel

theorem pairD_w5 (v : V) : pairD v w5 = -(Physics.Particles.Sixteen.sg v 0) := by
  simp [pairD, w5, Physics.Particles.Sixteen.sg]
  ring

theorem four_is_w5_sign :
    ∀ v ∈ restL, trip v ∈ eight → P4 v = kind (trip v) * pairD v w5 := by
  decide +kernel

/-- **(2) On the tower's sixteen the four-sign product is the first slot sign.** -/
theorem up_four_is_slot {v : V} (hv : v ∈ Physics.Particles.Sixteen.Up) :
    P4 v = Physics.Particles.Sixteen.sg v 0 := by
  rw [Families.up_eq_copy] at hv
  obtain ⟨hr, h⟩ := mem_copy.1 hv
  have hl : v ∈ restL := copy_rest_check v (Families.mem_rl.1 hr) (by rw [h]; decide)
  have h2 := up_fifth_wire.2.2 v hl h
  rw [pairD_w5] at h2
  unfold P4
  linarith

theorem slot_zero_only :
    ∀ k : Fin 5, k ≠ 0 →
      ∃ v ∈ restL, trip v = (1, 0, 0) ∧ P4 v ≠ Physics.Particles.Sixteen.sg v k := by
  decide +kernel

/-! ## §3 What changes the five-sign product -/

def n1 : V := ![1, 0, 0, 0, 0, 0, 0, 0]
def n6 : V := ![0, 0, 0, 0, 0, 1, 0, 0]
def n7 : V := ![0, 0, 0, 0, 0, 0, 1, 0]
def n8 : V := ![0, 0, 0, 0, 0, 0, 0, 1]
/-- The top root (`E8Storeys.θ`, restated as a vector). -/
def thetaV : V := ![2, 3, 4, 6, 5, 4, 3, 2]

/-- **(3) A mirror in a root of the first four never changes the copy or `P5`.** -/
theorem keep_first_four :
    ∀ r ∈ first4L, ∀ v ∈ restL, trip v ∈ eight →
      trip (mir r v) = trip v ∧ P5 (mir r v) = P5 v := by
  decide +kernel

theorem keep_nodes :
    ∀ v ∈ restL, trip v ∈ eight →
      (trip (mir n1 v) = trip v ∧ P5 (mir n1 v) = P5 v) ∧
      (trip (mir n7 v) ∈ eight ∧ P5 (mir n7 v) = P5 v) ∧
      (trip (mir n8 v) ∈ eight ∧ P5 (mir n8 v) = P5 v) ∧
      (trip (mir thetaV v) ∈ eight ∧ P5 (mir thetaV v) = P5 v) := by
  decide +kernel

theorem node_six_flip :
    ∀ v ∈ restL, trip v ∈ eight → trip (mir n6 v) ∈ eight →
      (P5 (mir n6 v) = P5 v ↔ trip (mir n6 v) = trip v) := by
  decide +kernel

theorem node_six_moves :
    ∀ v ∈ restL, trip v ∈ eight → trip (mir n6 v) ∈ eight → trip (mir n6 v) ≠ trip v →
      (trip v = (1, 0, 0) ∧ trip (mir n6 v) = (-1, 0, 0)) ∨
      (trip v = (-1, 0, 0) ∧ trip (mir n6 v) = (1, 0, 0)) := by
  decide +kernel

theorem node_six_cases :
    (∃ v ∈ restL, trip v = (1, 0, 0) ∧ trip (mir n6 v) = (-1, 0, 0)) ∧
    (∃ v ∈ restL, trip v ∈ eight ∧ trip (mir n6 v) ∉ eight) ∧
    (∃ v ∈ restL, trip v ∈ eight ∧ trip (mir n6 v) = trip v) := by
  decide +kernel

theorem second_four_keep :
    ∀ r ∈ blindD, ∀ v ∈ restL, trip v ∈ eight →
      trip (mir r v) ∈ eight ∧ P4 (mir r v) = P4 v ∧
        (P5 (mir r v) = P5 v ∨ P5 (mir r v) = - P5 v) := by
  decide +kernel

theorem second_four_flip : ∃ r ∈ blindD, ∃ v ∈ restL, trip v ∈ eight ∧ P5 (mir r v) = - P5 v := by
  decide +kernel

theorem second_four_stay :
    ∃ r ∈ blindD, ∃ v ∈ restL, trip v ∈ eight ∧ P5 (mir r v) = P5 v ∧ mir r v ≠ v := by
  decide +kernel

theorem turn_three_fold_flip :
    ∀ v ∈ restL, trip v ∈ eight → trip (Tm *ᵥ v) ∈ eight →
      P5 (Tm *ᵥ v) = (if trip v = (3, 2, 1) ∨ trip v = (-3, -2, -1) then 1 else -1) * P5 v := by
  decide +kernel

theorem turn_three_fold_out :
    ∀ v ∈ restL, trip v ∈ eight → trip (Tm *ᵥ v) ∉ eight → P5 (Tm *ᵥ v) = 0 := by
  decide +kernel

theorem turn_three_fold_counts :
    ∀ t ∈ eight,
      (restL.filter fun v => decide (trip v = t ∧ trip (Tm *ᵥ v) ∈ eight)).length = 8 := by
  decide +kernel

/-! ## §4 The other directions like `w5` -/

theorem w5_is_second_wire : w5 = -(S_v0.getD 0 0) := by decide +kernel

/-- The eight wires of the roof's frame for the pair (`F_v0`, `S_v0`). -/
def eightWires : List V := F_v0 ++ S_v0

theorem eight_wires_half :
    (∀ u ∈ eightWires, pairD u u = 4) ∧
    (∀ u ∈ eightWires, ∀ u' ∈ eightWires, u ≠ u' → pairD u u' = 0) ∧
    ∀ v ∈ restL, trip v ∈ eight → ∀ u ∈ eightWires, pairD v u = 1 ∨ pairD v u = -1 := by
  decide +kernel

/-- The 24 vectors: both signs of the 12 wires of the second four's three frames. -/
def secondWires : List V := (S_v0 ++ S_v1 ++ S_v2) ++ (S_v0 ++ S_v1 ++ S_v2).map fun u => -u

theorem other_wires :
    secondWires.length = 24 ∧ secondWires.Nodup ∧
    (∀ u ∈ secondWires, pairD u u = 4 ∧ ∀ f ∈ F_v0, pairD u f = 0) ∧
    ∀ u ∈ secondWires,
      ((∀ v ∈ restL, trip v ∈ eight → pairD v u = 1 ∨ pairD v u = -1) ↔ (u ∈ S_v0 ∨ -u ∈ S_v0)) := by
  decide +kernel

end Physics.Particles.HandAndMirror
