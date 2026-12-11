import Physics.Particles.Census

/-!
# How often a root uses node 6 (the sizes 0, 1, 2, 3, 4 over the 240)

**Records:** CRY-231
**Shows:**
- Shown (finite checks over the 240 certified roots, `decide +kernel`; every list has at most 240 roots; no `sorry`, no new axiom, no `native_decide`).**
- §1 (`size_counts`) The size on node 6 is 0 for exactly 46 roots, 1 for 96, 2 for 60, 3 for 32, 4 for 6, and no other value (46 + 96 + 60 + 32 + 6 = 240).
- §2 (`size_zero_iff`, `size_one_iff`, `size_two_iff`, `size_three_iff`, `size_four_iff`) Which roots: size one is exactly the triples of the three copies and their mirrors (6 triples of 16 roots: 96); size two is exactly the six tens (6 triples of 10: 60); size three is exactly the fourth copy and its mirror (2 x 16:.
- §3 (`first_three_eight`, `first_three_or_one`) The roots with nought on nodes 4 to 8, the roots within the first three storeys, are exactly 8: nodes 1 and 3 with their sum and the opposites (six), node 2 with its opposite (two). They have size nought.
- §4 The arithmetic behind "how many of the three copies a thing is made of". The three copies' triples add to the mirror of the fourth copy's triple, (3,2,1) (`three_sum`).
**Does not show:**
- E8 and its node order. The *size on node 6* of a root is the absolute value of its coefficient on node 6 (the first coefficient of its triple, `Families.trip`; `Ground.ceiling 5`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.NodeSixCount

open Physics.E8.Storeys Matrix Physics.E8.Ground
open Physics.Tick.ThreeSixtyFours (V)
open Physics.Particles.Families (Trip trip Copy eight cnt lab)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Particles.Census (tens ones allT)

/-! ## Names for sets of triples (put in) -/

/-- The three copies on the hub's side (the tower's first three, "our reading"). -/
def threeCopies : List Trip := [(1, 0, 0), (1, 1, 0), (1, 1, 1)]

/-- Their mirrors. -/
def threeMirrors : List Trip := [(-1, 0, 0), (-1, -1, 0), (-1, -1, -1)]

/-- The fourth copy and its mirror. -/
def fourthPair : List Trip := [(-3, -2, -1), (3, 2, 1)]

/-- The six single roots with plus or minus 4 on node 6. -/
def carriersFour : List Trip :=
  [(4, 2, 1), (4, 3, 1), (4, 3, 2), (-4, -2, -1), (-4, -3, -1), (-4, -3, -2)]

/-- The six single roots with nought on node 6. -/
def blindSix : List Trip :=
  [(0, 1, 0), (0, 0, 1), (0, 1, 1), (0, -1, 0), (0, 0, -1), (0, -1, -1)]

/-! ## §1 The counts -/

/-- **(1) The size on node 6.** 46 roots of size 0, 96 of size 1, 60 of size 2, 32 of size 3, 6 of
size 4, and no root of any other size. -/
theorem size_counts :
    (rl.filter fun v => decide ((v 5).natAbs = 0)).length = 46 ∧
    (rl.filter fun v => decide ((v 5).natAbs = 1)).length = 96 ∧
    (rl.filter fun v => decide ((v 5).natAbs = 2)).length = 60 ∧
    (rl.filter fun v => decide ((v 5).natAbs = 3)).length = 32 ∧
    (rl.filter fun v => decide ((v 5).natAbs = 4)).length = 6 ∧
    (∀ v ∈ rl, (v 5).natAbs ≤ 4) := by
  decide +kernel

/-- The counts add to 240. -/
theorem size_sum : 46 + 96 + 60 + 32 + 6 = 240 := by decide

/-! ## §2 Which roots have which size -/

/-- **(2) Size one** is exactly the three copies and their mirrors (96 roots). -/
theorem size_one_iff : ∀ v ∈ rl, (v 5).natAbs = 1 ↔ (trip v ∈ threeCopies ∨ trip v ∈ threeMirrors) := by
  decide +kernel

/-- **(2) Size two** is exactly the six tens (60 roots). -/
theorem size_two_iff : ∀ v ∈ rl, (v 5).natAbs = 2 ↔ trip v ∈ tens := by
  decide +kernel

/-- **(2) Size three** is exactly the fourth copy and its mirror (32 roots). -/
theorem size_three_iff : ∀ v ∈ rl, (v 5).natAbs = 3 ↔ trip v ∈ fourthPair := by
  decide +kernel

/-- **(2) Size four** is exactly the six single roots whose triple has plus or minus 4 on node 6. -/
theorem size_four_iff : ∀ v ∈ rl, (v 5).natAbs = 4 ↔ trip v ∈ carriersFour := by
  decide +kernel

/-- **(2) Size nought** is exactly storey 5's roots (triple nought) and the six blind single roots. -/
theorem size_zero_iff : ∀ v ∈ rl, (v 5).natAbs = 0 ↔ (trip v = (0, 0, 0) ∨ trip v ∈ blindSix) := by
  decide +kernel

/-- Storey 5's 40 roots are the copy at the triple nought (re-export). -/
theorem storey_five_is_copy_zero : Copy (0, 0, 0) = Storey 5 := Physics.Particles.Census.copy_zero

/-- Counts of the pieces: 6 x 16, 6 x 10, 2 x 16, 6 x 1, 40 + 6 x 1. -/
theorem piece_counts :
    (∀ t ∈ threeCopies ++ threeMirrors, cnt t = 16) ∧ (∀ t ∈ tens, cnt t = 10) ∧
    (∀ t ∈ fourthPair, cnt t = 16) ∧ (∀ t ∈ carriersFour, cnt t = 1) ∧
    (∀ t ∈ blindSix, cnt t = 1) ∧ cnt (0, 0, 0) = 40 := by
  decide +kernel

/-- **(2) The twelve single roots** are exactly the six carriers of size four and the six blind ones. -/
theorem ones_split : (∀ t ∈ ones, t ∈ carriersFour ∨ t ∈ blindSix) ∧
    (∀ t ∈ carriersFour, t ∈ ones) ∧ (∀ t ∈ blindSix, t ∈ ones) ∧
    carriersFour.length = 6 ∧ blindSix.length = 6 := by
  decide

/-! ## §3 The first three storeys, and the set of 104 -/

/-- Nought on nodes 4 to 8. -/
def firstThree (v : V) : Prop := v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0

instance (v : V) : Decidable (firstThree v) := by unfold firstThree; infer_instance

/-- Colour's six (nodes 1 and 3, their sum, and the opposites) and weak's two (node 2 and its
opposite). -/
def colourSix : List V :=
  [![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![-1, 0, -1, 0, 0, 0, 0, 0]]

def weakTwo : List V := [![0, 1, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0]]

/-- **(3) Exactly 8 roots lie within the first three storeys**: colour's six and weak's two. -/
theorem first_three_eight :
    (rl.filter fun v => decide (firstThree v)).length = 8 ∧
    (∀ v ∈ rl, firstThree v ↔ (v ∈ colourSix ∨ v ∈ weakTwo)) ∧
    (∀ w ∈ colourSix ++ weakTwo, w ∈ rl) := by
  decide +kernel

/-- They have size nought. -/
theorem first_three_size_zero : ∀ v ∈ rl, firstThree v → (v 5).natAbs = 0 := by
  intro v _ h; have := h.2.2.1; simp [this]

/-- **(3) "Size one on node 6, or within the first three storeys"** is exactly 104 roots: the 96 of
the three copies and their mirrors, and the 8 of colour and weak; the two kinds do not meet. -/
theorem first_three_or_one :
    (rl.filter fun v => decide ((v 5).natAbs = 1 ∨ firstThree v)).length = 104 ∧
    (∀ v ∈ rl, ((v 5).natAbs = 1 ∨ firstThree v) ↔
      ((trip v ∈ threeCopies ∨ trip v ∈ threeMirrors) ∨ (v ∈ colourSix ∨ v ∈ weakTwo))) ∧
    (∀ v ∈ rl, firstThree v → (v 5).natAbs ≠ 1) ∧ 104 = 96 + 8 := by
  refine ⟨by decide +kernel, ?_, ?_, rfl⟩
  · intro v hv
    rw [size_one_iff v hv]
    have := (first_three_eight.2.1 v hv)
    rw [← this]
  · intro v hv h; rw [first_three_size_zero v hv h]; decide

/-! ## §4 The arithmetic of copies -/

/-- The three copies' triples add to the mirror of the fourth copy's triple. -/
theorem three_sum : ((1, 0, 0) : Trip) + (1, 1, 0) + (1, 1, 1) = -(lab 3) ∧
    ((1, 0, 0) : Trip) + (1, 1, 0) + (1, 1, 1) = (3, 2, 1) := by
  decide

/-- Every ten is the sum of two of the tower's four copies exactly once, and of two of their
mirrors exactly once (re-export of `Census.tens_each_once`). -/
alias tens_each_once := Physics.Particles.Census.tens_each_once

/-- The three tens made of two of the three copies; their size on node 6 is 2, the number of
summands. -/
theorem tens_of_two_of_three :
    lab 0 + lab 1 = (2, 1, 0) ∧ lab 0 + lab 2 = (2, 1, 1) ∧ lab 1 + lab 2 = (2, 2, 1) ∧
    (2, 1, 0) ∈ tens ∧ (2, 1, 1) ∈ tens ∧ (2, 2, 1) ∈ tens := by
  decide

/-- The other three tens are the sums of two mirrors of the three. -/
theorem tens_of_two_mirrors :
    -lab 0 + -lab 1 = (-2, -1, 0) ∧ -lab 0 + -lab 2 = (-2, -1, -1) ∧
    -lab 1 + -lab 2 = (-2, -2, -1) ∧
    (-2, -1, 0) ∈ tens ∧ (-2, -1, -1) ∈ tens ∧ (-2, -2, -1) ∈ tens := by
  decide

/-- The same three tens are also the sum of one of the three with the fourth, but there the first
coefficient is 1 + (-3) = -2: size two is then not the number of summands. -/
theorem tens_with_fourth :
    lab 2 + lab 3 = (-2, -1, 0) ∧ lab 1 + lab 3 = (-2, -1, -1) ∧ lab 0 + lab 3 = (-2, -2, -1) ∧
    (lab 0).1 = 1 ∧ (lab 3).1 = -3 := by
  decide

/-- The decomposition of a triple on the three copies' triples. -/
def xyz (t : Trip) : ℤ × ℤ × ℤ := (t.1 - t.2.1, t.2.1 - t.2.2, t.2.2)

/-- Every triple is x copies of (1,0,0), y of (1,1,0), z of (1,1,1), with `(x,y,z) = xyz t`. -/
theorem xyz_rebuild (t : Trip) :
    ((xyz t).1 + (xyz t).2.1 + (xyz t).2.2, (xyz t).2.1 + (xyz t).2.2, (xyz t).2.2) = t := by
  obtain ⟨n, p, q⟩ := t
  simp only [xyz, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- Uniqueness: the decomposition is the only one (the three triples are a basis). -/
theorem xyz_unique (x y z : ℤ) : xyz (x + y + z, y + z, z) = (x, y, z) := by
  simp only [xyz, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- The coefficient on node 6 of a triple is x + y + z. -/
theorem six_is_sum (t : Trip) : t.1 = (xyz t).1 + (xyz t).2.1 + (xyz t).2.2 := by
  obtain ⟨n, p, q⟩ := t
  simp only [xyz]
  omega

/-- All of one sign. -/
def sameSign (t : Trip) : Prop :=
  (0 ≤ (xyz t).1 ∧ 0 ≤ (xyz t).2.1 ∧ 0 ≤ (xyz t).2.2) ∨
  ((xyz t).1 ≤ 0 ∧ (xyz t).2.1 ≤ 0 ∧ (xyz t).2.2 ≤ 0)

instance (t : Trip) : Decidable (sameSign t) := by unfold sameSign; infer_instance

/-- **(4) For 234 of the 240 roots, x, y, z are all at least nought or all at most nought**, so the
coefficient on node 6 is plus or minus the number of copies (mirrors) in the sum; the six others are
exactly the blind single roots. -/
theorem same_sign_iff : ∀ v ∈ rl, sameSign (trip v) ↔ trip v ∉ blindSix := by
  decide +kernel

theorem same_sign_count :
    (rl.filter fun v => decide (sameSign (trip v))).length = 234 := by
  decide +kernel

/-- For a root whose x, y, z are all at least nought, the size on node 6 is the number of copies in
the sum; all at most nought, the number of mirrors. -/
theorem size_is_number_of_copies : ∀ v ∈ rl,
    ((0 ≤ (xyz (trip v)).1 ∧ 0 ≤ (xyz (trip v)).2.1 ∧ 0 ≤ (xyz (trip v)).2.2) →
      v 5 = (xyz (trip v)).1 + (xyz (trip v)).2.1 + (xyz (trip v)).2.2) ∧
    (((xyz (trip v)).1 ≤ 0 ∧ (xyz (trip v)).2.1 ≤ 0 ∧ (xyz (trip v)).2.2 ≤ 0) →
      -(v 5) = -(xyz (trip v)).1 + -(xyz (trip v)).2.1 + -(xyz (trip v)).2.2) := by
  intro v _
  have h := six_is_sum (trip v)
  have h5 : (trip v).1 = v 5 := rfl
  constructor <;> intro _ <;> omega

/-- The six blind single roots are the differences of two of the three copies (size nought). -/
theorem blindSix_differences :
    (0, 1, 0) = lab 1 - lab 0 ∧ (0, 0, 1) = lab 2 - lab 1 ∧ (0, 1, 1) = lab 2 - lab 0 ∧
    (0, -1, 0) = lab 0 - lab 1 ∧ (0, 0, -1) = lab 1 - lab 2 ∧ (0, -1, -1) = lab 0 - lab 2 := by
  decide

/-- The six carriers of size four are sums of four of the three copies, with a repeat:
(4,2,1) = 2 x (1,0,0) + (1,1,0) + (1,1,1), and so on; x + y + z = 4 in each. -/
theorem carriers_four_sums :
    xyz (4, 2, 1) = (2, 1, 1) ∧ xyz (4, 3, 1) = (1, 2, 1) ∧ xyz (4, 3, 2) = (1, 1, 2) ∧
    xyz (-4, -2, -1) = (-2, -1, -1) ∧ xyz (-4, -3, -1) = (-1, -2, -1) ∧
    xyz (-4, -3, -2) = (-1, -1, -2) := by
  decide

end Physics.Particles.NodeSixCount
