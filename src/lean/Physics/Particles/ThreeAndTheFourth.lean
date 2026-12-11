import Physics.Particles.Families
import Physics.Tick.HubArms
import Physics.Particles.ThreeAndFamilies

/-!
# The three copies and the fourth, the hub levels, the carriers, the twenty

**Records:** CRY-216
**Shows:**
- Shown (finite checks over the 240 certified roots, `decide +kernel`; the largest is 20 x 20 x 20 mirrors; no `sorry`, no new axiom, no `native_decide`).**
- §1 Hub levels of the eight copies (`hub_levels_three`, `hub_levels_fourth`, `hub_levels_mirrors`, `copy_level_card`). Each of the three copies at triples (1,0,0), (1,1,0), (1,1,1) has its 16 roots at hub levels 0, 1, 2, 3 in the numbers 2, 6, 6, 2 (so within 0 to 3).
- §2 The carriers (`carry_roots`, `carry_triple`, `carry_moves`, `carry_unique`, `carry_onto`, `carry_levels`, `carriers_are_the_ones`). For each ordered pair of the four copies there is exactly one root of E8 whose addition carries one copy onto the other: the root whose triple is the difference of the two triples.
- §3 The triangle among the three (`triangle_is_A2`, `triangle_exactly`, `triangle_carriers`, `carry_levels`).
- §4 The carriers to and from the fourth (`carry_levels`). The six carriers from one of the three to the fourth sit at hub level -6 and the six from the fourth to one of the three at level +6: the level of the top root `θ` (which carries the third copy to the fourth).
**Does not show:**
- E8 and its node order. The *triple* of a root: its coefficients on nodes 6, 7, 8 (`Families.trip`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ThreeAndTheFourth

open Physics.E8.Storeys Matrix Physics.E8.Ground
open Physics.Tick.ThreeSixtyFours (V pairD mir)
open Physics.Particles.Families (Trip trip Copy eight cnt lab copy_card α7 α8)
open Physics.Particles.ThreeAndFamilies (rl cp mem_cp)
open Physics.Tick.HubArms (LevelSet hubLevel)

/-! ## §1 Hub levels of the eight copies -/

/-- The number of roots of the copy `t` at hub level `k`. -/
def cntL (t : Trip) (k : ℤ) : ℕ := (rl.filter fun v => decide (trip v = t ∧ v 3 = k)).length

/-- **(4) The three copies at 0 to 3.** Each of the three copies on the plus sides of slabs 6, 7, 8
has 2, 6, 6, 2 roots at hub levels 0, 1, 2, 3 and none elsewhere. -/
theorem hub_levels_three : ∀ t ∈ [((1 : ℤ), (0 : ℤ), (0 : ℤ)), (1, 1, 0), (1, 1, 1)],
    (cntL t 0 = 2 ∧ cntL t 1 = 6 ∧ cntL t 2 = 6 ∧ cntL t 3 = 2) ∧
      ∀ v ∈ rl, trip v = t → 0 ≤ v 3 ∧ v 3 ≤ 3 := by
  decide +kernel

/-- **(4) The fourth copy at -6 to -3.** -/
theorem hub_levels_fourth :
    (cntL (-3, -2, -1) (-6) = 2 ∧ cntL (-3, -2, -1) (-5) = 6 ∧ cntL (-3, -2, -1) (-4) = 6 ∧
      cntL (-3, -2, -1) (-3) = 2) ∧
      ∀ v ∈ rl, trip v = (-3, -2, -1) → -6 ≤ v 3 ∧ v 3 ≤ -3 := by
  decide +kernel

/-- **(4) The mirrors have the opposite levels, with the same numbers.** -/
theorem hub_levels_mirrors : ∀ t ∈ eight, ∀ k ∈ [(-6 : ℤ), -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6],
    cntL (-t) (-k) = cntL t k := by
  decide +kernel

/-- The same counts as sets: the roots of the copy `t` at hub level `k`. -/
theorem copy_level_card (t : Trip) (k : ℤ) : (Copy t ∩ LevelSet k).ncard = cntL t k := by
  have : Copy t ∩ LevelSet k = {v | IsRoot E8 v ∧ (trip v = t ∧ v 3 = k)} := by
    ext v
    constructor
    · rintro ⟨⟨hr, ht⟩, -, hk⟩
      exact ⟨hr, ht, hk⟩
    · rintro ⟨hr, ht, hk⟩
      exact ⟨⟨hr, ht⟩, hr, hk⟩
  rw [this]
  exact cert8.ncard_filter (fun v => trip v = t ∧ v 3 = k)

/-! ## §2 The carriers between the four copies -/

/-- The root `(4,2,1)`: node coefficients (2,3,4,6,5,4,2,1). -/
def v421 : V := ![2, 3, 4, 6, 5, 4, 2, 1]

/-- The root `(4,3,1)`. -/
def v431 : V := ![2, 3, 4, 6, 5, 4, 3, 1]

/-- For each ordered pair `(i, j)` of the four copies `lab i`, `lab j`: the root `d` whose triple is
`lab j - lab i`. The six among the first three come first, then the three to the fourth, then the
three from the fourth. -/
def carryTab : List (Fin 4 × Fin 4 × V) :=
  [(0, 1, α7), (1, 0, -α7), (1, 2, α8), (2, 1, -α8), (0, 2, α7 + α8), (2, 0, -(α7 + α8)),
    (0, 3, -v421), (1, 3, -v431), (2, 3, -θ), (3, 0, v421), (3, 1, v431), (3, 2, θ)]

theorem carry_roots : ∀ p ∈ carryTab, p.2.2 ∈ rl := by decide +kernel

theorem carry_triple : ∀ p ∈ carryTab, trip p.2.2 = lab p.2.1 - lab p.1 := by decide +kernel

/-- **(5) Adding the carrier takes every root of one copy to a root of the other.** -/
theorem carry_moves : ∀ p ∈ carryTab, ∀ v ∈ cp (lab p.1), (v + p.2.2) ∈ cp (lab p.2.1) := by
  decide +kernel

/-- **(5) No other root carries.** If adding a root `d` of E8 takes some root of the copy `lab i` to a
vector with the triple of `lab j`, then `d` is the carrier of the table. -/
theorem carry_unique : ∀ p ∈ carryTab, ∀ d ∈ rl,
    (∃ v ∈ cp (lab p.1), trip (v + d) = lab p.2.1) → d = p.2.2 := by
  decide +kernel

/-- **(5) The carrier takes the copy one to one onto the other copy.** -/
theorem carry_onto : ∀ p ∈ carryTab, (fun v : V => v + p.2.2) '' Copy (lab p.1) = Copy (lab p.2.1) := by
  intro p hp
  have hmv := carry_moves p hp
  have h16 := Physics.Particles.Families.four_copies
  have hfin : (Copy (lab p.2.1)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [h16]; norm_num)
  apply Set.eq_of_subset_of_ncard_le _ _ hfin
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_cp.1 (hmv v (mem_cp.2 hv))
  · rw [Set.ncard_image_of_injective _ (add_left_injective p.2.2), h16, h16]

/-- **(5, 6) The hub level of a carrier.** Among the first three copies, 0; into the fourth, -6;
out of the fourth, +6. -/
theorem carry_levels : ∀ p ∈ carryTab,
    (p.1 < 3 ∧ p.2.1 < 3 → hubLevel p.2.2 = 0) ∧ (p.1 < 3 ∧ p.2.1 = 3 → hubLevel p.2.2 = -6) ∧
      (p.1 = 3 → hubLevel p.2.2 = 6) := by
  decide +kernel

/-- **The twelve carriers are exactly the twelve roots whose triple holds one root.** -/
theorem carriers_are_the_ones :
    (carryTab.map fun p => p.2.2).Nodup ∧
    ∀ v ∈ rl, (cnt (trip v) = 1 ↔ v ∈ carryTab.map fun p => p.2.2) := by
  decide +kernel

/-- Every carrier is a root of the room (it pairs to nought with the roots of nodes 1, 3, 2 and
with `Roof.hyperY`). -/
theorem carry_in_room : ∀ p ∈ carryTab,
    pairD p.2.2 ![1, 0, 0, 0, 0, 0, 0, 0] = 0 ∧ pairD p.2.2 ![0, 0, 1, 0, 0, 0, 0, 0] = 0 ∧
      pairD p.2.2 ![0, 1, 0, 0, 0, 0, 0, 0] = 0 ∧ pairD p.2.2 Physics.E8.Roof.hyperY = 0 := by
  decide +kernel

/-! ## §3 The triangle among the three -/

/-- The six: plus and minus the root of node 7, of node 8, and of their sum. -/
def six : List V := [α7, α8, α7 + α8, -α7, -α8, -(α7 + α8)]

/-- **(5) A triangle.** The six are roots of E8; `α7` and `α8` have square 2 and pairing -1; so the
six are the roots of an A2. -/
theorem triangle_is_A2 : (∀ d ∈ six, d ∈ rl) ∧ pairD α7 α7 = 2 ∧ pairD α8 α8 = 2 ∧
    pairD α7 α8 = -1 ∧ (∀ r ∈ six, ∀ d ∈ six, mir r d ∈ six) := by
  decide +kernel

/-- **(5) Made from nodes 7 and 8 alone.** The roots of E8 that use no node but 7 and 8 are exactly the
six. -/
theorem triangle_exactly : ∀ v ∈ rl, ((∀ i : Fin 8, i ≠ 6 → i ≠ 7 → v i = 0) ↔ v ∈ six) := by
  decide +kernel

/-- **(5) The carriers among the three are the six.** -/
theorem triangle_carriers :
    (∀ d ∈ six, ∃ p ∈ carryTab, p.1 < 3 ∧ p.2.1 < 3 ∧ p.2.2 = d) ∧
    ∀ p ∈ carryTab, p.1 < 3 → p.2.1 < 3 → p.2.2 ∈ six := by
  decide +kernel

/-! ## §5 The twenty -/

/-- The root of node 1. -/
def nodeOne : V := ![1, 0, 0, 0, 0, 0, 0, 0]
/-- The root of node 2. -/
def nodeTwo : V := ![0, 1, 0, 0, 0, 0, 0, 0]
/-- The root of node 3. -/
def nodeThree : V := ![0, 0, 1, 0, 0, 0, 0, 0]

/-- No electric charge (first reading), no colour, weak a half. -/
abbrev InTwenty (v : V) : Prop :=
  Physics.Tick.ChargeAbove.elecAVec ⬝ᵥ v = 0 ∧ pairD v nodeOne = 0 ∧ pairD v nodeThree = 0 ∧
    (pairD v nodeTwo = 1 ∨ pairD v nodeTwo = -1)

/-- The twenty, as a list. -/
def twentyL : List V := rl.filter fun v => decide (InTwenty v)

/-- The tens (as in the census): the six triples with 10 roots. -/
def tensT : List Trip :=
  [(2, 1, 0), (2, 1, 1), (2, 2, 1), (-2, -1, 0), (-2, -1, -1), (-2, -2, -1)]

/-- **(6) There are twenty.** -/
theorem twenty_card : twentyL.length = 20 := by decide +kernel

/-- **(6) All twenty sit at hub level plus or minus 3, ten at each.** -/
theorem twenty_levels : (∀ v ∈ twentyL, v 3 = 3 ∨ v 3 = -3) ∧
    (twentyL.filter fun v => decide (v 3 = 3)).length = 10 ∧
    (twentyL.filter fun v => decide (v 3 = -3)).length = 10 := by
  decide +kernel

/-- **(6) Ten of each weak sign.** -/
theorem twenty_weak :
    (twentyL.filter fun v => decide (pairD v nodeTwo = 1)).length = 10 ∧
    (twentyL.filter fun v => decide (pairD v nodeTwo = -1)).length = 10 := by
  decide +kernel

/-- The joint table of hub level and weak sign. -/
theorem twenty_joint :
    (twentyL.filter fun v => decide (v 3 = 3 ∧ pairD v nodeTwo = 1)).length = 6 ∧
    (twentyL.filter fun v => decide (v 3 = 3 ∧ pairD v nodeTwo = -1)).length = 4 ∧
    (twentyL.filter fun v => decide (v 3 = -3 ∧ pairD v nodeTwo = 1)).length = 4 ∧
    (twentyL.filter fun v => decide (v 3 = -3 ∧ pairD v nodeTwo = -1)).length = 6 := by
  decide +kernel

/-- **(6) Where the twenty are.** One in each of the eight copies of the sixteen, two in each of the six
tens, and none in storey 5 or among the ones: 8 + 12 = 20. -/
theorem twenty_split :
    (∀ v ∈ twentyL, trip v ∈ eight ∨ trip v ∈ tensT) ∧
    (∀ t ∈ eight, (twentyL.filter fun v => decide (trip v = t)).length = 1) ∧
    (∀ t ∈ tensT, (twentyL.filter fun v => decide (trip v = t)).length = 2) := by
  decide +kernel

/-- **All 40 colourless roots with weak a half are at hub level plus or minus 3**, 20 with charge nought
and ten each with the charge at plus or minus 3 times its unit (first reading). -/
theorem colourless_half_levels :
    ((rl.filter fun v => decide (pairD v nodeOne = 0 ∧ pairD v nodeThree = 0 ∧
        (pairD v nodeTwo = 1 ∨ pairD v nodeTwo = -1))).length = 40) ∧
    (∀ v ∈ rl, (pairD v nodeOne = 0 ∧ pairD v nodeThree = 0 ∧
        (pairD v nodeTwo = 1 ∨ pairD v nodeTwo = -1)) → v 3 = 3 ∨ v 3 = -3) := by
  decide +kernel

/-- **With the other reading of the charge the set is empty.** (`elecBVec`: without the fifth node's
term.) The twenty rest on the first reading, a put-in. -/
theorem charge_b_empty :
    (rl.filter fun v => decide (Physics.Tick.ChargeAbove.elecBVec ⬝ᵥ v = 0 ∧
      pairD v nodeOne = 0 ∧ pairD v nodeThree = 0 ∧
      (pairD v nodeTwo = 1 ∨ pairD v nodeTwo = -1))).length = 0 := by
  decide +kernel

/-- The room as a list: the roots that pair to nought with colour, weak and `Roof.hyperY`. -/
def roomL : List V := rl.filter fun v => decide (pairD v nodeOne = 0 ∧ pairD v nodeThree = 0 ∧
  pairD v nodeTwo = 0 ∧ pairD v Physics.E8.Roof.hyperY = 0)

theorem room_card : roomL.length = 20 := by decide +kernel

/-- **(6) The room's mirrors keep the twenty and the weak sign.** -/
theorem room_keeps : ∀ r ∈ roomL, ∀ v ∈ twentyL, mir r v ∈ twentyL ∧
    pairD (mir r v) nodeTwo = pairD v nodeTwo := by
  decide +kernel

/-- **(6) With the weak sign fixed, the ten are one family under the room's mirrors:** any two roots of
the twenty with the same weak sign are joined by one or by two of the room's mirrors. -/
theorem room_two_steps : ∀ x ∈ twentyL, ∀ y ∈ twentyL, pairD x nodeTwo = pairD y nodeTwo →
    (∃ r ∈ roomL, mir r x = y) ∨ (∃ r ∈ roomL, ∃ s ∈ roomL, mir s (mir r x) = y) := by
  decide +kernel

/-- One mirror is not enough: some two of the twenty with the same weak sign are not joined by
a single mirror of the room. -/
theorem room_one_step_not_enough : ∃ x ∈ twentyL, ∃ y ∈ twentyL, pairD x nodeTwo = pairD y nodeTwo ∧
    ∀ r ∈ roomL, mir r x ≠ y := by
  decide +kernel

end Physics.Particles.ThreeAndTheFourth
