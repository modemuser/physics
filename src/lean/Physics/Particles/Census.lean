import Physics.Particles.Families
import Physics.Particles.HandAndMirror
import Physics.Particles.MassExchangesBlocks

/-!
# The census of the 240 by the three upper ceilings, and a copy as 2 by 2 by 4

**Records:** CRY-215
**Shows:**
- Shown (finite checks over the 240 certified roots, `decide +kernel`; every list has at most 240 roots; no `sorry`, no new axiom, no `native_decide`).**
- §1 The census (`census_counts`, `census_cover`, `allT_nodup`, `census_sum`, `census_sets`).
- §2 Tens and ones against the copies. The note said: each ten is the sums of two copies of one kind, each one the difference of two copies of one kind.
- §3 A copy is 2 by 2 by 4 (`copy_is_cube`). In each of the eight copies the 16 roots are in one to one match with the 16 triples (weak half or nought, half block plus or minus one, first wire plus or minus one, third wire plus or minus one): every root has one of the 16, and each of the 16 is the label of exactly one.
- §4 The mass pairing exchanges both labels (`mass_exchanges_both`): it keeps each copy, takes a root of weak a half to weak nought and a root of weak nought to weak a half, and flips the half block.
**Does not show:**
- E8 and its node order. The *triple* of a root: its coefficients on nodes 6, 7, 8 (`Families.trip`). The words "ten" and "one" below are names for a triple that holds 10 or 1 roots.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.Census

open Physics.E8.Storeys Matrix Physics.E8.Ground
open Physics.Tick.ThreeSixtyFours (V pairD mir)
open Physics.Particles.SpinInTheBlocks (F_v0)
open Physics.Particles.Families (Trip trip Copy eight cnt lab copy_card)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Particles.HandAndMirror (P4 kind)

/-! ## §1 The census -/

/-- The six triples with 10 roots (the tens): the sums of two copies of one kind. -/
def tens : List Trip :=
  [(2, 1, 0), (2, 1, 1), (2, 2, 1), (-2, -1, 0), (-2, -1, -1), (-2, -2, -1)]

/-- The twelve triples with 1 root (the ones): six with the first coefficient nought (the roots of
nodes 7 and 8 and their sum, with opposites) and six with first coefficient plus or minus 4. -/
def ones : List Trip :=
  [(0, 1, 0), (0, 0, 1), (0, 1, 1), (0, -1, 0), (0, 0, -1), (0, -1, -1),
    (4, 2, 1), (4, 3, 1), (4, 3, 2), (-4, -2, -1), (-4, -3, -1), (-4, -3, -2)]

/-- All 27 triples that occur: nought, the eight, the six tens, the twelve ones. -/
def allT : List Trip := (0, 0, 0) :: (eight ++ tens ++ ones)

/-- The triple nought is storey 5: the roots with nought on nodes 6, 7, 8. -/
theorem copy_zero : Copy (0, 0, 0) = Storey 5 := by
  ext v
  simp only [Copy, trip, Storey, towerSet, supp, ceiling, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hr, h5, h6, h7⟩
    refine ⟨hr, fun j hj => ?_⟩
    fin_cases j <;> simp_all
  · rintro ⟨hr, h⟩
    exact ⟨hr, h 5 (by decide), h 6 (by decide), h 7 (by decide)⟩

/-- **(1) The counts, by triple.** 40 at nought, 16 at each of the eight, 10 at each of the six tens,
1 at each of the twelve ones. -/
theorem census_counts :
    cnt (0, 0, 0) = 40 ∧ (∀ t ∈ eight, cnt t = 16) ∧ (∀ t ∈ tens, cnt t = 10) ∧
      (∀ t ∈ ones, cnt t = 1) := by
  decide +kernel

/-- **(1) Nothing else.** Every root of E8 has a triple among the 27. -/
theorem census_cover : ∀ v ∈ rl, trip v ∈ allT := by decide +kernel

theorem allT_nodup : allT.Nodup := by decide

theorem allT_length : allT.length = 27 := by decide

/-- The counts add up: 40 + 128 + 60 + 12 = 240, and the 27 triples' counts sum to 240. -/
theorem census_sum : 40 + 8 * 16 + 6 * 10 + 12 * 1 = 240 ∧ (allT.map cnt).sum = 240 := by
  refine ⟨by decide, ?_⟩
  decide +kernel

/-- **(1) The census as sets.** -/
theorem census_sets :
    (Copy (0, 0, 0)).ncard = 40 ∧ (∀ t ∈ eight, (Copy t).ncard = 16) ∧
      (∀ t ∈ tens, (Copy t).ncard = 10) ∧ (∀ t ∈ ones, (Copy t).ncard = 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := census_counts
  refine ⟨by rw [copy_card]; exact h0, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [copy_card]; exact h1 t ht
  · rw [copy_card]; exact h2 t ht
  · rw [copy_card]; exact h3 t ht

theorem tens_mirror : ∀ t ∈ tens, -t ∈ tens ∧ -t ≠ t := by decide

theorem ones_mirror : ∀ t ∈ ones, -t ∈ ones ∧ -t ≠ t := by decide

/-! ## §2 Tens and ones against the copies -/

/-- **(2) Sums of two different copies.** Of the same kind: a ten. Of different kinds: a one, or nought
(when the second is the mirror of the first). -/
theorem sum_classes : ∀ s ∈ eight, ∀ u ∈ eight, s ≠ u →
    (kind s = kind u → s + u ∈ tens) ∧ (kind s ≠ kind u → (s + u ∈ ones ∨ s + u = 0)) := by
  decide +kernel

/-- **(2) Every ten is a sum of two of the tower's four copies exactly once, and of two of their
mirrors exactly once.** -/
theorem tens_each_once : ∀ t ∈ tens,
    (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ lab p.1 + lab p.2 = t).card = 1 ∧
    (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ -lab p.1 + -lab p.2 = t).card = 1 := by
  decide +kernel

/-- **(2) The six sums of the tower's four (and of their mirrors) are tens.** -/
theorem sums_are_tens : ∀ i j : Fin 4, i < j → lab i + lab j ∈ tens ∧ -lab i + -lab j ∈ tens := by
  decide +kernel

/-- **(2) Every one is the difference of exactly one ordered pair of different copies among the
tower's four.** -/
theorem ones_each_once : ∀ t ∈ ones,
    (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ p.2 ∧ lab p.1 - lab p.2 = t).card = 1 := by
  decide +kernel

/-- **(2) The 12 ordered differences are ones.** -/
theorem differences_are_ones : ∀ i j : Fin 4, i ≠ j → lab i - lab j ∈ ones := by decide +kernel

/-- The same one is the difference of the mirrors in the other order. -/
theorem mirror_difference : ∀ i j : Fin 4, (-lab j) - (-lab i) = lab i - lab j := by decide

/-! ## §3 A copy is 2 by 2 by 4 -/

/-- The root of node 2. -/
def nodeTwo : V := ![0, 1, 0, 0, 0, 0, 0, 0]

/-- The weak label: the pairing with the root of node 2 (a half when plus or minus one, nought when
nought). -/
def weak (v : V) : ℤ := pairD v nodeTwo

/-- The doubled value along wire `k` of the frame `F_v0`. -/
def wire (k : ℕ) (v : V) : ℤ := pairD v (F_v0.getD k 0)

theorem weak_is_half_sum : ∀ v ∈ rl, 2 * weak v = wire 0 v + wire 1 v := by decide +kernel

/-- The label of a root: (weak is a half?, half block, first wire, third wire). -/
def box (v : V) : Bool × ℤ × ℤ × ℤ := (decide (weak v ≠ 0), P4 v, wire 0 v, wire 2 v)

/-- The 16 labels. -/
def combos : List (Bool × ℤ × ℤ × ℤ) :=
  [(true, 1, 1, 1), (true, 1, 1, -1), (true, 1, -1, 1), (true, 1, -1, -1),
    (true, -1, 1, 1), (true, -1, 1, -1), (true, -1, -1, 1), (true, -1, -1, -1),
    (false, 1, 1, 1), (false, 1, 1, -1), (false, 1, -1, 1), (false, 1, -1, -1),
    (false, -1, 1, 1), (false, -1, 1, -1), (false, -1, -1, 1), (false, -1, -1, -1)]

theorem combos_nodup : combos.Nodup := by decide

/-- **(3) A copy is 2 by 2 by 4.** In each of the eight copies every root has one of the 16 labels
and each of the 16 labels is on exactly one root: the copy is in one to one match with (weak a
half or nought) x (half block plus or minus one) x (first wire, third wire). -/
theorem copy_is_cube : ∀ t ∈ eight,
    (∀ v ∈ rl, trip v = t → box v ∈ combos) ∧
    ∀ c ∈ combos, (rl.filter fun v => decide (trip v = t ∧ box v = c)).length = 1 := by
  decide +kernel

/-- **(3) Counts in each copy.** Weak a half on 8, weak nought on 8; weak plus one on 4, minus one
on 4. -/
theorem weak_counts : ∀ t ∈ eight,
    (rl.filter fun v => decide (trip v = t ∧ weak v ≠ 0)).length = 8 ∧
    (rl.filter fun v => decide (trip v = t ∧ weak v = 0)).length = 8 ∧
    (rl.filter fun v => decide (trip v = t ∧ weak v = 1)).length = 4 ∧
    (rl.filter fun v => decide (trip v = t ∧ weak v = -1)).length = 4 := by
  decide +kernel

/-- **(3) The two labels are independent.** Each of the four boxes (weak half or nought, half block
plus or minus one) holds exactly 4 roots of each copy. -/
theorem independent : ∀ t ∈ eight, ∀ a ∈ [true, false], ∀ p ∈ [(1 : ℤ), -1],
    (rl.filter fun v => decide (trip v = t ∧ decide (weak v ≠ 0) = a ∧ P4 v = p)).length = 4 := by
  decide +kernel

/-! ## §4 The mass pairing exchanges both labels -/

theorem mass_labels : ∀ v ∈ rl, trip v ∈ eight →
    trip (Physics.Particles.MassExchangesBlocks.massM v) = trip v ∧
    (weak v ≠ 0 ↔ weak (Physics.Particles.MassExchangesBlocks.massM v) = 0) ∧
    P4 (Physics.Particles.MassExchangesBlocks.massM v) = - P4 v := by
  decide +kernel

/-- **(4) The mass pairing exchanges both labels.** On every root of every one of the eight copies:
the image is in the same copy; weak a half goes to weak nought and weak nought to weak a half;
the half block flips. -/
theorem mass_exchanges_both {t : Trip} (ht : t ∈ eight) {v : V} (hv : v ∈ Copy t) :
    trip (Physics.Particles.Sixteen.massPair v) = t ∧
    (weak v ≠ 0 ↔ weak (Physics.Particles.Sixteen.massPair v) = 0) ∧
    P4 (Physics.Particles.Sixteen.massPair v) = - P4 v := by
  obtain ⟨hr, htr⟩ := Physics.Particles.ThreeAndFamilies.mem_copy.1 hv
  have h := mass_labels v (Physics.Particles.Families.mem_rl.1 hr) (by rw [htr]; exact ht)
  rw [Physics.Particles.MassExchangesBlocks.massPair_eq_massM]
  rw [htr] at h
  exact h

end Physics.Particles.Census
