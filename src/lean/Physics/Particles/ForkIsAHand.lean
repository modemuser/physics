import Physics.Particles.Census
import Physics.Tick.StoreyTurns

/-!
# The two prongs of storey 5's fork see the two eights of every copy

**Records:** CRY-232
**Shows:**
- Shown (finite checks over the 240 certified roots, `decide +kernel`; every list has at most 240 roots; no `sorry`, no new axiom, no `native_decide`).**
- §1 The fork (`fork_shape`, `fork_table`). Nodes 2 and 5 are both joined to node 4, are not joined to each other, and their roots pair to nought (from the diagram's table `pairD`, and the Cartan matrix `E8`).
- §2 Each member of a copy is seen by exactly one prong (`seen_by_one`, `prong_counts`). In every one of the eight copies, on each root, the pairing with node 2's root is plus or minus one and the pairing with node 5's root is nought, or the first is nought and the second is plus or minus one.
- §3 The two mirrors (`mirror_two`, `mirror_five`, `mirrors_commute`, `mirror_two_pairs`, `mirror_five_pairs`).
- §4 Exchanging the eights (`mass_exchanges_eights`, `mass_not_prongs`, `mass_not_prongs_exists`). The mass pairing exchanges the two eights (a re-export of `Census.mass_exchanges_both`).
**Does not show:**
- E8 and its node order. Node 2 as *weak* (the model's reading, status "our reading"; `Census.weak` is the pairing with node 2's root and is used as a plain pairing).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ForkIsAHand

open Physics.E8.Storeys Matrix Physics.E8.Ground
open Physics.Tick.ThreeSixtyFours (V pairD mir)
open Physics.Particles.Families (Trip trip Copy eight cnt)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Particles.Census (weak nodeTwo)
open Physics.Tick.StoreyTurns (T5)

/-! ## Objects -/

/-- The root of node 4 (the fork's joint). -/
def nodeFour : V := ![0, 0, 0, 1, 0, 0, 0, 0]

/-- The root of node 5. -/
def nodeFive : V := ![0, 0, 0, 0, 1, 0, 0, 0]

/-- The pairing with node 5's root. -/
def prongFive (v : V) : ℤ := pairD v nodeFive

/-- The mirror of node 2. -/
def mirTwo (v : V) : V := mir nodeTwo v

/-- The mirror of node 5. -/
def mirFive (v : V) : V := mir nodeFive v

/-- Storey 5's turn four steps, as a map on coefficient vectors. -/
def t5four (v : V) : V := (T5 ^ 4) *ᵥ v

/-! ## §1 The fork -/

/-- **(5) The fork.** Nodes 2 and 5 are joined to node 4 (pairing minus one), not to each other
(pairing nought); all three are roots of E8. -/
theorem fork_shape :
    pairD nodeTwo nodeFour = -1 ∧ pairD nodeFive nodeFour = -1 ∧ pairD nodeTwo nodeFive = 0 ∧
    pairD nodeFive nodeTwo = 0 ∧ pairD nodeTwo nodeTwo = 2 ∧ pairD nodeFive nodeFive = 2 ∧
    nodeTwo ∈ rl ∧ nodeFive ∈ rl ∧ nodeFour ∈ rl := by
  decide +kernel

/-- The same from the Cartan matrix `E8` of the tower (nodes counted from 1: node 2 is index 1,
node 4 index 3, node 5 index 4). -/
theorem fork_table : E8 1 3 = -1 ∧ E8 4 3 = -1 ∧ E8 1 4 = 0 ∧ E8 4 1 = 0 := by
  decide +kernel

/-! ## §2 Each member of a copy is seen by exactly one prong -/

/-- **(6) Each member of a copy is seen by exactly one prong.** On every root of the eight copies:
the pairing with node 2's root is plus or minus one and with node 5's root nought, or the first is
nought and the second is plus or minus one. -/
theorem seen_by_one : ∀ v ∈ rl, trip v ∈ eight →
    ((weak v = 1 ∨ weak v = -1) ∧ prongFive v = 0) ∨
    (weak v = 0 ∧ (prongFive v = 1 ∨ prongFive v = -1)) := by
  decide +kernel

/-- **(6) Counts in every copy.** Node 2's root sees exactly 8 members (the `weakHalf` eight), node
5's root sees exactly 8 (the `weakNought` eight), no member is seen by both and none by neither. -/
theorem prong_counts : ∀ t ∈ eight,
    (rl.filter fun v => decide (trip v = t ∧ weak v ≠ 0)).length = 8 ∧
    (rl.filter fun v => decide (trip v = t ∧ prongFive v ≠ 0)).length = 8 ∧
    (rl.filter fun v => decide (trip v = t ∧ weak v ≠ 0 ∧ prongFive v ≠ 0)).length = 0 ∧
    (rl.filter fun v => decide (trip v = t ∧ weak v = 0 ∧ prongFive v = 0)).length = 0 := by
  decide +kernel

/-! ## §3 The two mirrors -/

/-- **(7) The mirror of node 2.** On every root of E8 it gives a root, keeps the triple (so every
copy), is an involution, fixes a root with node 2's pairing nought, and on a root with that pairing
plus or minus one it moves the root, reverses the pairing, and keeps node 5's pairing (nought on
the copies). -/
theorem mirror_two : ∀ v ∈ rl, mirTwo v ∈ rl ∧ trip (mirTwo v) = trip v ∧ mirTwo (mirTwo v) = v ∧
    (weak v = 0 → mirTwo v = v) ∧
    (weak v ≠ 0 → mirTwo v ≠ v ∧ weak (mirTwo v) = - weak v) ∧
    prongFive (mirTwo v) = prongFive v := by
  decide +kernel

/-- **(7) The mirror of node 5**, the same with the roles exchanged. -/
theorem mirror_five : ∀ v ∈ rl, mirFive v ∈ rl ∧ trip (mirFive v) = trip v ∧
    mirFive (mirFive v) = v ∧ (prongFive v = 0 → mirFive v = v) ∧
    (prongFive v ≠ 0 → mirFive v ≠ v ∧ prongFive (mirFive v) = - prongFive v) ∧
    weak (mirFive v) = weak v := by
  decide +kernel

/-- **(7) The two mirrors commute** (on the 240 roots). -/
theorem mirrors_commute : ∀ v ∈ rl, mirTwo (mirFive v) = mirFive (mirTwo v) := by
  decide +kernel

/-- **(7) Four pairs.** In every copy, 4 roots have node 2's pairing plus one and 4 have minus one;
the mirror of node 2 takes the first four onto the second four (and back), so the `weakHalf` eight
is four pairs; the fixed roots of the mirror in the copy are exactly the 8 roots of the other eight. -/
theorem mirror_two_pairs : ∀ t ∈ eight,
    (rl.filter fun v => decide (trip v = t ∧ weak v = 1)).length = 4 ∧
    (rl.filter fun v => decide (trip v = t ∧ weak v = -1)).length = 4 ∧
    (rl.filter fun v => decide (trip v = t ∧ mirTwo v = v)).length = 8 ∧
    (rl.filter fun v => decide (trip v = t ∧ mirTwo v ≠ v)).length = 8 ∧
    (∀ v ∈ rl, trip v = t → weak v = 1 → weak (mirTwo v) = -1) := by
  decide +kernel

/-- **(7) The same for node 5.** -/
theorem mirror_five_pairs : ∀ t ∈ eight,
    (rl.filter fun v => decide (trip v = t ∧ prongFive v = 1)).length = 4 ∧
    (rl.filter fun v => decide (trip v = t ∧ prongFive v = -1)).length = 4 ∧
    (rl.filter fun v => decide (trip v = t ∧ mirFive v = v)).length = 8 ∧
    (rl.filter fun v => decide (trip v = t ∧ mirFive v ≠ v)).length = 8 ∧
    (∀ v ∈ rl, trip v = t → prongFive v = 1 → prongFive (mirFive v) = -1) := by
  decide +kernel

/-! ## §4 Exchanging the eights: the mass pairing is not the prongs' product -/

/-- **(8) The mass pairing exchanges the two eights in every copy** (re-export of
`Census.mass_exchanges_both`: the image is in the same copy; weak a half goes to weak nought and
back; the half block flips). -/
alias mass_exchanges_eights := Physics.Particles.Census.mass_exchanges_both

/-- **(8) The mass pairing is NOT the product of the two prongs' mirrors.** On every root of the
eight copies the two maps differ (the prongs' mirrors keep each eight, the mass pairing exchanges
them). -/
theorem mass_not_prongs : ∀ v ∈ rl, trip v ∈ eight →
    mirTwo (mirFive v) ≠ Physics.Particles.MassExchangesBlocks.massM v := by
  decide +kernel

/-- The same in words of the map `Sixteen.massPair`: on every member of every copy, differs from the
product of the two mirrors. -/
theorem mass_not_prongs_copy {t : Trip} (ht : t ∈ eight) {v : V} (hv : v ∈ Copy t) :
    mirTwo (mirFive v) ≠ Physics.Particles.Sixteen.massPair v := by
  obtain ⟨hr, htr⟩ := Physics.Particles.ThreeAndFamilies.mem_copy.1 hv
  rw [Physics.Particles.MassExchangesBlocks.massPair_eq_massM]
  exact mass_not_prongs v (Physics.Particles.Families.mem_rl.1 hr) (by rw [htr]; exact ht)

/-- There is a root where they differ (one is enough to say they are different maps). -/
theorem mass_not_prongs_exists :
    ∃ v ∈ rl, trip v ∈ eight ∧ mirTwo (mirFive v) ≠ Physics.Particles.MassExchangesBlocks.massM v := by
  decide +kernel

/-! ## §5 Storey 5's turn four steps -/

/-- **(9) Four steps of storey 5's turn exchange the two eights in every copy.** The image is a root
of the same copy; a root seen by node 2 goes to a root seen by node 5, and a root seen by node 5 to a
root seen by node 2. -/
theorem t5four_exchanges : ∀ v ∈ rl, trip v ∈ eight →
    t5four v ∈ rl ∧ trip (t5four v) = trip v ∧
    (weak v ≠ 0 → weak (t5four v) = 0 ∧ prongFive (t5four v) ≠ 0) ∧
    (weak v = 0 → weak (t5four v) ≠ 0 ∧ prongFive (t5four v) = 0) := by
  decide +kernel

/-- **(9) Four steps of the turn differ from the mass pairing** on every root of the eight copies. -/
theorem t5four_not_mass : ∀ v ∈ rl, trip v ∈ eight →
    t5four v ≠ Physics.Particles.MassExchangesBlocks.massM v := by
  decide +kernel

/-- Over all 240 roots, the two maps agree on exactly 60 (all outside the eight copies, by
`t5four_not_mass`). -/
theorem t5four_agree_count :
    (rl.filter fun v => decide (t5four v = Physics.Particles.MassExchangesBlocks.massM v)).length = 60 := by
  decide +kernel

end Physics.Particles.ForkIsAHand
