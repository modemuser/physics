import Physics.Particles.Sixteen

/-!
# Steps E6 to E7 to E8: how slabs 7 and 8 fall apart under the sixteen's storey

**Records:** CRY-054, CRY-150, CRY-629
**Shows:**
- Shown (finite checks over the 240 certified roots unless said; sizes: one pass of 240 roots, or 240 x 240 for the exact-count and pairing statements).**
- §1 Counts by ceilings (exact). Slab 6 (32 roots) is two copies of 16 (`slab6_counts`). Slab 7 (54) is six copies: two of 16, two of 10, two of 1, at triples (+-1, +-1, 0), (+-2, +-1, 0), (0, +-1, 0) (`slab7_counts`, with `slab7_triples`: no other triple occurs in slab 7).
- §2 Exactly eight copies of the sixteen in all of E8 (`sixteen_iff`, `sixteen_triples`): two in slab 6, two in slab 7, four in slab 8, and none in slabs 1 to 5. They come in four mirror pairs.
- §3 Mirror pairs, as a proof for ANY triple (not a finite check): negation carries a copy onto the copy of the negated triple (`copy_neg_eq`), the two have equally many roots (`copy_ncard_neg`), and they are disjoint unless the triple is nought (`copy_disjoint_neg`).
- §4 The "four 16s" in clean terms. The sixteen of `Sixteen` is `Copy (1,0,0)` (`up_eq_copy`).
**Does not show:**
- `generationSlab`, `familyTriangle`, `sevenEightTriangle` below; the hand as an E8 bit (run 696, the model's "candidate") is only named here, not defined. nodes parked (Note: the ring of NOT nodes of `FamiliesCount` §6 and the plan's test "a node net for add node 7, add node 8 acts on a held 16" are left out.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.Families

open Matrix Physics.E8.Storeys Physics.E8.Ground

/-! ## §0 Triples, copies, blocks -/

/-- The three upper ceilings of a root: ceiling 5, 6, 7 (coefficients on nodes 6, 7, 8). -/
abbrev Trip := ℤ × ℤ × ℤ

def trip (v : Fin 8 → ℤ) : Trip := (ceiling 5 v, ceiling 6 v, ceiling 7 v)

theorem trip_neg (v : Fin 8 → ℤ) : trip (-v) = -trip v := rfl

/-- The roots of E8 whose three upper ceilings are `t`. -/
def Copy (t : Trip) : Set (Fin 8 → ℤ) := {v | IsRoot E8 v ∧ trip v = t}

/-- The roots with ceilings 6 and 7 equal to `b` and `c`. -/
def Block (b c : ℤ) : Set (Fin 8 → ℤ) := {v | IsRoot E8 v ∧ ceiling 6 v = b ∧ ceiling 7 v = c}

/-- The count of a copy, in the certified list of the 240 roots. -/
def cnt (t : Trip) : ℕ := ((rootList (k := 8) P8).filter fun v => decide (trip v = t)).length

theorem copy_card (t : Trip) : (Copy t).ncard = cnt t :=
  cert8.ncard_filter (fun v => trip v = t)

theorem mem_rl {v : Fin 8 → ℤ} : IsRoot E8 v ↔ v ∈ rootList (k := 8) P8 := cert8.mem_rootList

/-- The sixteen of `Sixteen` (the half of slab 6 going up) is the copy at (1,0,0). -/
theorem up_eq_copy : Physics.Particles.Sixteen.Up = Copy (1, 0, 0) := by
  ext v
  rw [Physics.Particles.Sixteen.mem_Up]
  simp only [Copy, trip, ceiling, Set.mem_ofPred_eq, Prod.mk.injEq]

theorem down_eq_copy : Physics.Particles.Sixteen.Down = Copy (-1, 0, 0) := by
  ext v
  rw [Physics.Particles.Sixteen.mem_Down]
  simp only [Copy, trip, ceiling, Set.mem_ofPred_eq, Prod.mk.injEq]

/-! ## §1 Slabs 6, 7 and 8 by ceilings -/

/-- Slab 6: two copies of 16. -/
theorem slab6_counts : (Copy (1, 0, 0)).ncard = 16 ∧ (Copy (-1, 0, 0)).ncard = 16 := by
  simp only [Copy, cert8.ncard_filter]; decide +kernel

/-- The triples that occur in slab 7. -/
def triples7 : List Trip := [(-2, -1, 0), (-1, -1, 0), (0, -1, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0)]

/-- The triples that occur in slab 8. -/
def triples8 : List Trip :=
  [(-4, -3, -2), (-4, -3, -1), (-4, -2, -1), (-3, -2, -1), (-2, -2, -1), (-2, -1, -1),
    (-1, -1, -1), (0, -1, -1), (0, 0, -1), (0, 0, 1), (0, 1, 1), (1, 1, 1), (2, 1, 1), (2, 2, 1),
    (3, 2, 1), (4, 2, 1), (4, 3, 1), (4, 3, 2)]

theorem slab6_triples {v : Fin 8 → ℤ} (hv : v ∈ slab 6) : trip v = (1, 0, 0) ∨ trip v = (-1, 0, 0) := by
  rw [mem_slab 6 (by norm_num) (by norm_num)] at hv
  obtain ⟨hr, hs, h0⟩ := hv
  have h6 : v 6 = 0 := hs 6 (by decide)
  have h7 : v 7 = 0 := hs 7 (by decide)
  have h5 : v 5 ≠ 0 := h0
  have key : ∀ w ∈ rootList (k := 8) P8, w 6 = 0 → w 7 = 0 → w 5 ≠ 0 →
      trip w = (1, 0, 0) ∨ trip w = (-1, 0, 0) := by decide +kernel
  exact key v (mem_rl.1 hr) h6 h7 h5

theorem slab7_triples {v : Fin 8 → ℤ} (hv : v ∈ slab 7) : trip v ∈ triples7 := by
  rw [mem_slab 7 (by norm_num) (by norm_num)] at hv
  obtain ⟨hr, hs, h0⟩ := hv
  have h7 : v 7 = 0 := hs 7 (by decide)
  have h6 : v 6 ≠ 0 := h0
  have key : ∀ w ∈ rootList (k := 8) P8, w 7 = 0 → w 6 ≠ 0 → trip w ∈ triples7 := by
    decide +kernel
  exact key v (mem_rl.1 hr) h7 h6

theorem slab8_triples {v : Fin 8 → ℤ} (hv : v ∈ slab 8) : trip v ∈ triples8 := by
  rw [mem_slab 8 (by norm_num) (by norm_num)] at hv
  obtain ⟨hr, _, h0⟩ := hv
  have h7 : v 7 ≠ 0 := h0
  have key : ∀ w ∈ rootList (k := 8) P8, w 7 ≠ 0 → trip w ∈ triples8 := by decide +kernel
  exact key v (mem_rl.1 hr) h7

/-- Slab 7 is six copies: 16, 16, 10, 10, 1, 1 (32 + 20 + 2 = 54). -/
theorem slab7_counts :
    (Copy (1, 1, 0)).ncard = 16 ∧ (Copy (-1, -1, 0)).ncard = 16 ∧
    (Copy (2, 1, 0)).ncard = 10 ∧ (Copy (-2, -1, 0)).ncard = 10 ∧
    (Copy (0, 1, 0)).ncard = 1 ∧ (Copy (0, -1, 0)).ncard = 1 := by
  simp only [Copy, cert8.ncard_filter]; decide +kernel

/-- Slab 8 is eighteen copies: four of 16, four of 10, ten of 1 (64 + 40 + 10 = 114). -/
theorem slab8_counts :
    (Copy (1, 1, 1)).ncard = 16 ∧ (Copy (-1, -1, -1)).ncard = 16 ∧
    (Copy (3, 2, 1)).ncard = 16 ∧ (Copy (-3, -2, -1)).ncard = 16 ∧
    (Copy (2, 1, 1)).ncard = 10 ∧ (Copy (-2, -1, -1)).ncard = 10 ∧
    (Copy (2, 2, 1)).ncard = 10 ∧ (Copy (-2, -2, -1)).ncard = 10 ∧
    (Copy (0, 1, 1)).ncard = 1 ∧ (Copy (0, -1, -1)).ncard = 1 ∧
    (Copy (4, 2, 1)).ncard = 1 ∧ (Copy (-4, -2, -1)).ncard = 1 ∧
    (Copy (0, 0, 1)).ncard = 1 ∧ (Copy (0, 0, -1)).ncard = 1 ∧
    (Copy (4, 3, 1)).ncard = 1 ∧ (Copy (-4, -3, -1)).ncard = 1 ∧
    (Copy (4, 3, 2)).ncard = 1 ∧ (Copy (-4, -3, -2)).ncard = 1 := by
  simp only [Copy, cert8.ncard_filter]; decide +kernel

/-- The counts add up as the slabs do: 32, 54, 114. (Arithmetic on the listed counts; the three
`*_triples` theorems say no other triple occurs.) -/
theorem slab_sums : 16 + 16 = 32 ∧ 16 + 16 + 10 + 10 + 1 + 1 = 54 ∧
    16 * 4 + 10 * 4 + 1 * 10 = 114 := by decide

/-- The six roots that pair to nought with nodes 1 to 6 sit at the singleton triples
(0,0,+-1), (4,3,+-1), (4,3,+-2)... (as signed): `±α8`, `±θ`, `±(θ - α8)`. -/
def blind (v : Fin 8 → ℤ) : Prop := ∀ i : Fin 8, (i : ℕ) < 6 → (E8 *ᵥ v) i = 0

instance : DecidablePred blind := fun v =>
  inferInstanceAs (Decidable (∀ i : Fin 8, (i : ℕ) < 6 → (E8 *ᵥ v) i = 0))

theorem blind_triples {v : Fin 8 → ℤ} (hv : IsRoot E8 v) (hb : blind v) :
    trip v ∈ [(0, 0, 1), (0, 0, -1), (4, 3, 2), (-4, -3, -2), (4, 3, 1), (-4, -3, -1)] := by
  have key : ∀ w ∈ rootList (k := 8) P8, blind w →
      trip w ∈ [(0, 0, 1), (0, 0, -1), (4, 3, 2), (-4, -3, -2), (4, 3, 1), (-4, -3, -1)] := by
    decide +kernel
  exact key v (mem_rl.1 hv) hb

/-- Each block of 27 is covered by three copies: ceiling 5 takes only the three values that the
1, the 16 and the 10 sit at. With the counts above, 27 = 1 + 16 + 10 in every block. -/
theorem block_cover {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    (ceiling 6 v = 1 → ceiling 7 v = 0 → ceiling 5 v ∈ [0, 1, 2]) ∧
    (ceiling 6 v = 1 → ceiling 7 v = 1 → ceiling 5 v ∈ [0, 1, 2]) ∧
    (ceiling 6 v = -2 → ceiling 7 v = -1 → ceiling 5 v ∈ [-4, -3, -2]) ∧
    (ceiling 6 v = -1 → ceiling 7 v = 0 → ceiling 5 v ∈ [0, -1, -2]) ∧
    (ceiling 6 v = -1 → ceiling 7 v = -1 → ceiling 5 v ∈ [-2, -1, 0]) ∧
    (ceiling 6 v = 2 → ceiling 7 v = 1 → ceiling 5 v ∈ [2, 3, 4]) := by
  have h := mem_rl.1 hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have key : ∀ w ∈ rootList (k := 8) P8,
        ceiling 6 w = 1 → ceiling 7 w = 0 → ceiling 5 w ∈ [0, 1, 2] := by decide +kernel
    exact key v h
  · have key : ∀ w ∈ rootList (k := 8) P8,
        ceiling 6 w = 1 → ceiling 7 w = 1 → ceiling 5 w ∈ [0, 1, 2] := by decide +kernel
    exact key v h
  · have key : ∀ w ∈ rootList (k := 8) P8,
        ceiling 6 w = -2 → ceiling 7 w = -1 → ceiling 5 w ∈ [-4, -3, -2] := by decide +kernel
    exact key v h
  · have key : ∀ w ∈ rootList (k := 8) P8,
        ceiling 6 w = -1 → ceiling 7 w = 0 → ceiling 5 w ∈ [0, -1, -2] := by decide +kernel
    exact key v h
  · have key : ∀ w ∈ rootList (k := 8) P8,
        ceiling 6 w = -1 → ceiling 7 w = -1 → ceiling 5 w ∈ [-2, -1, 0] := by decide +kernel
    exact key v h
  · have key : ∀ w ∈ rootList (k := 8) P8,
        ceiling 6 w = 2 → ceiling 7 w = 1 → ceiling 5 w ∈ [2, 3, 4] := by decide +kernel
    exact key v h

/-- Six blocks of 27 (restated from `FamiliesCount.block_card`). -/
theorem block_card :
    (Block 1 0).ncard = 27 ∧ (Block 1 1).ncard = 27 ∧ (Block (-2) (-1)).ncard = 27 ∧
      (Block (-1) 0).ncard = 27 ∧ (Block (-1) (-1)).ncard = 27 ∧ (Block 2 1).ncard = 27 := by
  simp only [Block, cert8.ncard_filter]
  decide +kernel

/-! ## §2 Exactly eight copies of the sixteen -/

/-- The eight triples that have 16 roots. -/
def eight : List Trip :=
  [(1, 0, 0), (-1, 0, 0), (1, 1, 0), (-1, -1, 0), (1, 1, 1), (-1, -1, -1), (-3, -2, -1),
    (3, 2, 1)]

/-- A root's triple has 16 roots exactly when it is one of the eight. -/
theorem sixteen_iff {v : Fin 8 → ℤ} (hv : IsRoot E8 v) : cnt (trip v) = 16 ↔ trip v ∈ eight := by
  have key : ∀ w ∈ rootList (k := 8) P8, (cnt (trip w) = 16 ↔ trip w ∈ eight) := by
    decide +kernel
  exact key v (mem_rl.1 hv)

/-- Only the eight triples carry a copy of 16 roots. -/
theorem sixteen_triples (t : Trip) (h : (Copy t).ncard = 16) : t ∈ eight := by
  have hne : (Copy t).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨v, hv, ht⟩ := hne
  rw [copy_card] at h
  have := (sixteen_iff hv).1 (by rw [ht]; exact h)
  rwa [ht] at this

/-- Each of the eight does carry 16 roots. -/
theorem eight_counts : ∀ t ∈ eight, (Copy t).ncard = 16 := by
  intro t ht
  simp only [eight, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Copy, cert8.ncard_filter] <;> decide +kernel

/-! ## §3 Mirror pairs, for every triple -/

theorem copy_neg_eq (t : Trip) : Copy (-t) = (fun v => -v) '' Copy t := by
  ext v
  constructor
  · rintro ⟨hr, ht⟩
    refine ⟨-v, ⟨hr.neg cert8.diag, ?_⟩, neg_neg v⟩
    rw [trip_neg, ht, neg_neg]
  · rintro ⟨w, ⟨hr, ht⟩, rfl⟩
    exact ⟨hr.neg cert8.diag, by rw [trip_neg, ht]⟩

/-- A copy and its mirror have the same number of roots, whatever the triple. -/
theorem copy_ncard_neg (t : Trip) : (Copy (-t)).ncard = (Copy t).ncard := by
  rw [copy_neg_eq, Set.ncard_image_of_injective _ neg_injective]

/-- A copy and its mirror do not meet unless the triple is nought. -/
theorem copy_disjoint_neg {t : Trip} (ht : t ≠ 0) : Disjoint (Copy t) (Copy (-t)) := by
  rw [Set.disjoint_left]
  rintro v ⟨_, h1⟩ ⟨_, h2⟩
  have h : t = -t := h1.symm.trans h2
  obtain ⟨a, b, c⟩ := t
  simp only [Prod.neg_mk, Prod.mk.injEq] at h
  apply ht
  simp only [Prod.mk_eq_zero]
  exact ⟨by omega, by omega, by omega⟩

/-- Every copy of the sixteen comes with its mirror among the eight, and is not its own mirror. -/
theorem eight_mirror : ∀ t ∈ eight, -t ∈ eight ∧ -t ≠ t := by decide

/-- The six blocks too: the mirror block has as many roots. -/
theorem block_neg (b c : ℤ) : (Block (-b) (-c)).ncard = (Block b c).ncard := by
  have : Block (-b) (-c) = (fun v => -v) '' Block b c := by
    ext v
    constructor
    · rintro ⟨hr, h1, h2⟩
      exact ⟨-v, ⟨hr.neg cert8.diag, by simp only [ceiling_neg, h1, neg_neg],
        by simp only [ceiling_neg, h2, neg_neg]⟩, neg_neg v⟩
    · rintro ⟨w, ⟨hr, h1, h2⟩, rfl⟩
      exact ⟨hr.neg cert8.diag, by simp only [ceiling_neg, h1], by simp only [ceiling_neg, h2]⟩
  rw [this, Set.ncard_image_of_injective _ neg_injective]

/-! ## §4 The four 16s in clean terms -/

/-- The four triples of the tower's "four 16s": slab 6, slab 7, slab 8, and the minus copy of the
second slab-8 pair. PUT IN as a choice of one of each mirror pair; see `four_signs` for why this
choice and its negative are the ones that add to nothing. -/
def lab : Fin 4 → Trip := ![(1, 0, 0), (1, 1, 0), (1, 1, 1), (-3, -2, -1)]

theorem four_sum : lab 0 + lab 1 + lab 2 + lab 3 = 0 := by decide

/-- One triple from each mirror pair. -/
def base : Fin 4 → Trip := ![(1, 0, 0), (1, 1, 0), (1, 1, 1), (3, 2, 1)]

/-- Of the sixteen ways to pick one sign for each mirror pair, exactly two add to nought: the
tower's choice and its negative. -/
theorem four_signs : ∀ s : Fin 4 → Bool,
    ((if s 0 then base 0 else -base 0) + (if s 1 then base 1 else -base 1) +
      (if s 2 then base 2 else -base 2) + (if s 3 then base 3 else -base 3) = 0) ↔
    (s = ![true, true, true, false] ∨ s = ![false, false, false, true]) := by decide +kernel

/-- The determinant of three triples. -/
def det3 (x y z : Trip) : ℤ :=
  x.1 * (y.2.1 * z.2.2 - y.2.2 * z.2.1) - x.2.1 * (y.1 * z.2.2 - y.2.2 * z.1) +
    x.2.2 * (y.1 * z.2.1 - y.2.1 * z.1)

/-- Any three of the four make a basis of the integer lattice of the three upper ceilings
(determinant plus or minus one). -/
theorem any_three_basis :
    (det3 (lab 1) (lab 2) (lab 3) = 1 ∨ det3 (lab 1) (lab 2) (lab 3) = -1) ∧
    (det3 (lab 0) (lab 2) (lab 3) = 1 ∨ det3 (lab 0) (lab 2) (lab 3) = -1) ∧
    (det3 (lab 0) (lab 1) (lab 3) = 1 ∨ det3 (lab 0) (lab 1) (lab 3) = -1) ∧
    (det3 (lab 0) (lab 1) (lab 2) = 1 ∨ det3 (lab 0) (lab 1) (lab 2) = -1) := by decide

theorem four_copies : ∀ i : Fin 4, (Copy (lab i)).ncard = 16 := by
  intro i
  fin_cases i <;> simp only [Copy, cert8.ncard_filter] <;> decide +kernel

/-- Adding `α7`. -/
def α7 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 1, 0]

/-- Adding `α8`. -/
def α8 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1]

/-- Adding `α7`, then `α8`, then taking away `θ` carries each copy onto the next (restated from
`FamiliesCount.sixteen_up`, with the third step added). -/
theorem sixteen_up {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    (trip v = (1, 0, 0) → IsRoot E8 (v + α7) ∧ trip (v + α7) = (1, 1, 0)) ∧
    (trip v = (1, 1, 0) → IsRoot E8 (v + α8) ∧ trip (v + α8) = (1, 1, 1)) ∧
    (trip v = (1, 1, 1) → IsRoot E8 (v - θ) ∧ trip (v - θ) = (-3, -2, -1)) := by
  have key : ∀ w ∈ rootList (k := 8) P8,
      (trip w = (1, 0, 0) → w + α7 ∈ rootList (k := 8) P8 ∧ trip (w + α7) = (1, 1, 0)) ∧
      (trip w = (1, 1, 0) → w + α8 ∈ rootList (k := 8) P8 ∧ trip (w + α8) = (1, 1, 1)) ∧
      (trip w = (1, 1, 1) → w - θ ∈ rootList (k := 8) P8 ∧ trip (w - θ) = (-3, -2, -1)) := by
    decide +kernel
  obtain ⟨k1, k2, k3⟩ := key v (mem_rl.1 hv)
  exact ⟨fun h => ⟨mem_rl.2 (k1 h).1, (k1 h).2⟩, fun h => ⟨mem_rl.2 (k2 h).1, (k2 h).2⟩,
    fun h => ⟨mem_rl.2 (k3 h).1, (k3 h).2⟩⟩

/-! ### The D5 weights of a root -/

/-- The five pairings of a root with nodes 1 to 5 (the weights under D5, the sixteen's storey). -/
def d5 (v : Fin 8 → ℤ) : Fin 5 → ℤ :=
  ![(E8 *ᵥ v) 0, (E8 *ᵥ v) 1, (E8 *ᵥ v) 2, (E8 *ᵥ v) 3, (E8 *ᵥ v) 4]

theorem d5_neg (v : Fin 8 → ℤ) : d5 (-v) = -d5 v := by
  ext i
  fin_cases i <;> simp [d5, Matrix.mulVec_neg]

/-- The set of D5 weights of a copy. -/
abbrev d5Set (t : Trip) : Set (Fin 5 → ℤ) := d5 '' Copy t

theorem d5Set_neg (t : Trip) : d5Set (-t) = (fun x => -x) '' d5Set t := by
  unfold d5Set
  rw [copy_neg_eq, Set.image_image, Set.image_image]
  simp only [d5_neg]

/-- The four copies at `lab` have the very same set of D5 weights. -/
theorem spinor_same : ∀ i : Fin 4, d5Set (lab i) = d5Set (lab 0) := by
  have k1 : ∀ v ∈ rootList (k := 8) P8, ∀ i : Fin 4, trip v = lab i →
      ∃ w ∈ rootList (k := 8) P8, trip w = lab 0 ∧ d5 w = d5 v := by decide +kernel
  have k2 : ∀ w ∈ rootList (k := 8) P8, trip w = lab 0 → ∀ i : Fin 4,
      ∃ v ∈ rootList (k := 8) P8, trip v = lab i ∧ d5 v = d5 w := by decide +kernel
  intro i
  ext x
  constructor
  · rintro ⟨v, ⟨hv, ht⟩, rfl⟩
    obtain ⟨w, hw, hwt, hd⟩ := k1 v (mem_rl.1 hv) i ht
    exact ⟨w, ⟨mem_rl.2 hw, hwt⟩, hd⟩
  · rintro ⟨w, ⟨hw, ht⟩, rfl⟩
    obtain ⟨v, hv, hvt, hd⟩ := k2 w (mem_rl.1 hw) ht i
    exact ⟨v, ⟨mem_rl.2 hv, hvt⟩, hd⟩

/-- The four mirrors have the negative set of D5 weights, one set for all four. -/
theorem spinor_conj : ∀ i : Fin 4, d5Set (-lab i) = d5Set (-lab 0) := by
  intro i
  rw [d5Set_neg, d5Set_neg, spinor_same i]

/-- The sixteen and its conjugate share no D5 weight. -/
theorem spinor_distinct : Disjoint (d5Set (1, 0, 0)) (d5Set (-1, 0, 0)) := by
  have k3 : ∀ v ∈ rootList (k := 8) P8, trip v = (1, 0, 0) → ∀ w ∈ rootList (k := 8) P8,
      trip w = (-1, 0, 0) → d5 v ≠ d5 w := by decide +kernel
  rw [Set.disjoint_left]
  rintro x ⟨v, ⟨hv, ht⟩, rfl⟩ ⟨w, ⟨hw, ht'⟩, hd⟩
  exact k3 v (mem_rl.1 hv) ht w (mem_rl.1 hw) ht' hd.symm

/-! ## §5 Reflections that fix the fifth storey: which three a choice keeps -/

/-- The three reflections that fix every root of storey 5: in node 7, in node 8, and in `θ`
(`v - v₈ θ`, the closing node's root). -/
def S (i : Fin 3) (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  if i = 0 then refl E8 6 v else if i = 1 then refl E8 7 v else v - v 7 • θ

/-- Their action on triples. -/
def T (i : Fin 3) (t : Trip) : Trip :=
  if i = 0 then (t.1, t.1 + t.2.2 - t.2.1, t.2.2)
  else if i = 1 then (t.1, t.2.1, t.2.1 - t.2.2)
  else (t.1 - 4 * t.2.2, t.2.1 - 3 * t.2.2, -t.2.2)

set_option maxHeartbeats 2000000 in
/-- Each is a mirror of the diagram (sends roots to roots, twice is nothing), acts on the triple by
`T`, and leaves every root of storey 5 where it is. -/
theorem S_carry {v : Fin 8 → ℤ} (hv : IsRoot E8 v) (i : Fin 3) :
    IsRoot E8 (S i v) ∧ trip (S i v) = T i (trip v) ∧ S i (S i v) = v ∧
      (ceiling 5 v = 0 → ceiling 6 v = 0 → ceiling 7 v = 0 → S i v = v) := by
  have h := mem_rl.1 hv
  have k1 : ∀ w ∈ rootList (k := 8) P8, ∀ j : Fin 3, S j w ∈ rootList (k := 8) P8 := by
    decide +kernel
  have k2 : ∀ w ∈ rootList (k := 8) P8, ∀ j : Fin 3, trip (S j w) = T j (trip w) := by
    decide +kernel
  have k3 : ∀ w ∈ rootList (k := 8) P8, ∀ j : Fin 3, S j (S j w) = w := by decide +kernel
  have k4 : ∀ w ∈ rootList (k := 8) P8, ∀ j : Fin 3,
      ceiling 5 w = 0 → ceiling 6 w = 0 → ceiling 7 w = 0 → S j w = w := by decide +kernel
  exact ⟨mem_rl.2 (k1 v h i), k2 v h i, k3 v h i, k4 v h i⟩

/-- A word of the three mirrors, applied to a root. -/
def actR : List (Fin 3) → (Fin 8 → ℤ) → (Fin 8 → ℤ)
  | [], v => v
  | i :: w, v => S i (actR w v)

/-- A word applied to a triple. -/
def actT : List (Fin 3) → Trip → Trip
  | [], t => t
  | i :: w, t => T i (actT w t)

theorem actR_carry (w : List (Fin 3)) {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    IsRoot E8 (actR w v) ∧ trip (actR w v) = actT w (trip v) ∧
      (v ∈ towerSet 5 → actR w v = v) := by
  induction w with
  | nil => exact ⟨hv, rfl, fun _ => rfl⟩
  | cons i w ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨a, b, _, d⟩ := S_carry h1 i
    refine ⟨a, ?_, ?_⟩
    · show trip (S i (actR w v)) = T i (actT w (trip v))
      rw [b, h2]
    · intro hs
      have h5 : ceiling 5 v = 0 := hs.2 5 (by decide)
      have h6 : ceiling 6 v = 0 := hs.2 6 (by decide)
      have h7 : ceiling 7 v = 0 := hs.2 7 (by decide)
      show S i (actR w v) = v
      rw [h3 hs] at d ⊢
      exact d h5 h6 h7

/-- A word carries each copy into the copy of the word's action on the triple, and fixes every
root of storey 5. -/
theorem copy_moves (w : List (Fin 3)) (t : Trip) :
    actR w '' Copy t ⊆ Copy (actT w t) := by
  rintro _ ⟨v, ⟨hv, ht⟩, rfl⟩
  obtain ⟨h1, h2, _⟩ := actR_carry w hv
  exact ⟨h1, by rw [h2, ht]⟩

/-- All words of length `n`. -/
def wordsLen : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 => (wordsLen n).flatMap fun w => [0 :: w, 1 :: w, 2 :: w]

/-- All words of length at most four. -/
def words4 : List (List (Fin 3)) :=
  wordsLen 0 ++ wordsLen 1 ++ wordsLen 2 ++ wordsLen 3 ++ wordsLen 4

/-- Any of the four is carried to any other by a word of at most four mirrors (each fixing every
root of storey 5). -/
theorem left_out_moves : ∀ i j : Fin 4, ∃ w ∈ words4, actT w (lab i) = lab j := by
  decide +kernel

/-- For each of the four there is a word that fixes it and turns the other three round in a
three-cycle: whichever copy is "left out", a triangle of the other three exists. -/
theorem triangle_leaves_one : ∀ i : Fin 4, ∃ w ∈ words4, actT w (lab i) = lab i ∧
    ∀ j : Fin 4, j ≠ i → (actT w (lab j) ≠ lab j ∧
      actT w (actT w (actT w (lab j))) = lab j ∧ ∃ k : Fin 4, actT w (lab j) = lab k) := by
  decide +kernel

/-- The turn of `FamiliesCount`: reflect in `θ`, then in node 8. -/
def turn : (Fin 8 → ℤ) → (Fin 8 → ℤ) := actR [1, 2]

/-- The triangle of nodes 7 and 8: reflect in node 8, then in node 7. -/
def turn7 : (Fin 8 → ℤ) → (Fin 8 → ℤ) := actR [0, 1]

/-- The closing-node triangle leaves the sixteen of slab 6 alone and turns the other three round. -/
theorem turn_on_labels :
    actT [1, 2] (lab 0) = lab 0 ∧ actT [1, 2] (lab 1) = lab 2 ∧ actT [1, 2] (lab 2) = lab 3 ∧
      actT [1, 2] (lab 3) = lab 1 := by decide

/-- The triangle of nodes 7 and 8 leaves the fourth alone and turns the first three round. -/
theorem turn7_on_labels :
    actT [0, 1] (lab 0) = lab 1 ∧ actT [0, 1] (lab 1) = lab 2 ∧ actT [0, 1] (lab 2) = lab 0 ∧
      actT [0, 1] (lab 3) = lab 3 := by decide

/-- Three turns bring every root back (restated from `FamiliesCount.turn_cube`). -/
theorem turn_cube {v : Fin 8 → ℤ} (hv : IsRoot E8 v) : turn (turn (turn v)) = v := by
  have key : ∀ w ∈ rootList (k := 8) P8, turn (turn (turn w)) = w := by decide +kernel
  exact key v (mem_rl.1 hv)

theorem turn7_cube {v : Fin 8 → ℤ} (hv : IsRoot E8 v) : turn7 (turn7 (turn7 v)) = v := by
  have key : ∀ w ∈ rootList (k := 8) P8, turn7 (turn7 (turn7 w)) = w := by decide +kernel
  exact key v (mem_rl.1 hv)

/-- The turn leaves every root of the sixth storey where it is (restated from
`FamiliesCount.turn_fixes_E6`). -/
theorem turn_fixes_six {v : Fin 8 → ℤ} (hv : v ∈ towerSet 6) : turn v = v := by
  have key : ∀ w ∈ rootList (k := 8) P8, w 6 = 0 → w 7 = 0 → turn w = w := by decide +kernel
  exact key v (mem_rl.1 hv.1) (hv.2 6 (by decide)) (hv.2 7 (by decide))

/-- The turn carries the three blocks round: (1,0) -> (1,1) -> (-2,-1) -> (1,0). -/
theorem turn_blocks {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    (v ∈ Block 1 0 → turn v ∈ Block 1 1) ∧ (v ∈ Block 1 1 → turn v ∈ Block (-2) (-1)) ∧
      (v ∈ Block (-2) (-1) → turn v ∈ Block 1 0) := by
  have h := mem_rl.1 hv
  have k0 : ∀ w ∈ rootList (k := 8) P8, turn w ∈ rootList (k := 8) P8 := by decide +kernel
  have k1 : ∀ w ∈ rootList (k := 8) P8, w 6 = 1 → w 7 = 0 → turn w 6 = 1 ∧ turn w 7 = 1 := by
    decide +kernel
  have k2 : ∀ w ∈ rootList (k := 8) P8, w 6 = 1 → w 7 = 1 → turn w 6 = -2 ∧ turn w 7 = -1 := by
    decide +kernel
  have k3 : ∀ w ∈ rootList (k := 8) P8, w 6 = -2 → w 7 = -1 → turn w 6 = 1 ∧ turn w 7 = 0 := by
    decide +kernel
  exact ⟨fun hb => ⟨mem_rl.2 (k0 v h), k1 v h hb.2.1 hb.2.2⟩,
    fun hb => ⟨mem_rl.2 (k0 v h), k2 v h hb.2.1 hb.2.2⟩,
    fun hb => ⟨mem_rl.2 (k0 v h), k3 v h hb.2.1 hb.2.2⟩⟩

/-- The roots that pair to nought with nodes 1 to 6: six (restated from `FamiliesCount`). -/
def familySix : Set (Fin 8 → ℤ) := {v | IsRoot E8 v ∧ blind v}

theorem familySix_card : familySix.ncard = 6 := by
  simp only [familySix, cert8.ncard_filter]; decide +kernel

theorem familySix_eq {v : Fin 8 → ℤ} (hv : IsRoot E8 v) (hb : blind v) :
    v = α8 ∨ v = -α8 ∨ v = θ ∨ v = -θ ∨ v = θ - α8 ∨ v = α8 - θ := by
  have key : ∀ w ∈ rootList (k := 8) P8, blind w →
      w = α8 ∨ w = -α8 ∨ w = θ ∨ w = -θ ∨ w = θ - α8 ∨ w = α8 - θ := by decide +kernel
  exact key v (mem_rl.1 hv) hb

/-- 240 = 72 + 6 + 81 + 81. -/
theorem split_240 : (towerSet 6).ncard + familySix.ncard + 81 + 81 = 240 := by
  rw [towerSet_card 6 (by norm_num), familySix_card]; rfl

/-! ## §6 No hand from the roots -/

def t1 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 1, 0]
def t2 : Fin 8 → ℤ := ![0, 1, 1, 2, 2, 2, 1, 1]
def t3 : Fin 8 → ℤ := ![0, -1, -1, -2, -2, -2, -2, -1]

theorem triple_mem : t1 ∈ Block 1 0 ∧ t2 ∈ Block 1 1 ∧ t3 ∈ Block (-2) (-1) := by
  refine ⟨⟨mem_rl.2 ?_, ?_, ?_⟩, ⟨mem_rl.2 ?_, ?_, ?_⟩, ⟨mem_rl.2 ?_, ?_, ?_⟩⟩ <;> decide +kernel

theorem triple_sum : t1 + t2 + t3 = 0 := by decide

/-- No additive charge is above nought on all three blocks of 27 (restated from
`FamiliesCount.no_one_sided_27`). -/
theorem no_one_sided_27 (f : (Fin 8 → ℤ) →+ ℤ) :
    ¬ ((∀ v ∈ Block 1 0, 0 < f v) ∧ (∀ v ∈ Block 1 1, 0 < f v) ∧
      (∀ v ∈ Block (-2) (-1), 0 < f v)) := by
  rintro ⟨h1, h2, h3⟩
  have h := congrArg f triple_sum
  rw [map_add, map_add, map_zero] at h
  have a := h1 _ triple_mem.1
  have b := h2 _ triple_mem.2.1
  have c := h3 _ triple_mem.2.2
  omega

def u : Fin 4 → Fin 8 → ℤ :=
  ![![1, 1, 1, 2, 1, 1, 0, 0], ![1, 1, 2, 3, 2, 1, 1, 0], ![0, 0, 0, 0, 1, 1, 1, 1],
    ![-2, -2, -3, -5, -4, -3, -2, -1]]

theorem u_mem : ∀ i : Fin 4, u i ∈ Copy (lab i) := by
  intro i
  fin_cases i <;> exact ⟨mem_rl.2 (by decide +kernel), by decide⟩

theorem u_sum : u 0 + u 1 + u 2 + u 3 = 0 := by decide

/-- A charge above nought on any three of the four copies of the sixteen has a root of the
fourth strictly below nought. -/
theorem three_kept_fourth_below (f : (Fin 8 → ℤ) →+ ℤ) (i : Fin 4)
    (h : ∀ j : Fin 4, j ≠ i → ∀ v ∈ Copy (lab j), 0 < f v) : ∃ v ∈ Copy (lab i), f v < 0 := by
  have hs := congrArg f u_sum
  rw [map_add, map_add, map_add, map_zero] at hs
  refine ⟨u i, u_mem i, ?_⟩
  fin_cases i
  · have := h 1 (by decide) _ (u_mem 1); have := h 2 (by decide) _ (u_mem 2)
    have := h 3 (by decide) _ (u_mem 3); show f (u 0) < 0; omega
  · have := h 0 (by decide) _ (u_mem 0); have := h 2 (by decide) _ (u_mem 2)
    have := h 3 (by decide) _ (u_mem 3); show f (u 1) < 0; omega
  · have := h 0 (by decide) _ (u_mem 0); have := h 1 (by decide) _ (u_mem 1)
    have := h 3 (by decide) _ (u_mem 3); show f (u 2) < 0; omega
  · have := h 0 (by decide) _ (u_mem 0); have := h 1 (by decide) _ (u_mem 1)
    have := h 2 (by decide) _ (u_mem 2); show f (u 3) < 0; omega

/-- No additive charge is above nought on all four copies of the sixteen (restated from
`FamiliesCount.no_one_sided_16`). -/
theorem no_one_sided_16 (f : (Fin 8 → ℤ) →+ ℤ) :
    ¬ (∀ j : Fin 4, ∀ v ∈ Copy (lab j), 0 < f v) := by
  intro h
  obtain ⟨v, hv, hneg⟩ := three_kept_fourth_below f 0 (fun j _ => h j)
  exact absurd (h 0 v hv) (by omega)

/-! ## §7 What the two upper ceilings take on the copies of the sixteen -/

/-- On any root in a copy of 16 roots: ceiling 5 is +-1 or +-3; ceiling 6 and ceiling 7 take only
the pairs (0,0), (1,0), (1,1), (-2,-1) and their negatives; ceiling 7 is never +-2. -/
theorem sixteen_upper_values {v : Fin 8 → ℤ} (hv : IsRoot E8 v) (h : cnt (trip v) = 16) :
    ceiling 5 v ∈ [1, -1, 3, -3] ∧
      (ceiling 6 v, ceiling 7 v) ∈
        [(0, 0), (1, 0), (1, 1), (-2, -1), (-1, 0), (-1, -1), (2, 1)] := by
  have key : ∀ t ∈ eight, t.1 ∈ [1, -1, 3, -3] ∧
      (t.2.1, t.2.2) ∈ [(0, 0), (1, 0), (1, 1), (-2, -1), (-1, 0), (-1, -1), (2, 1)] := by
    decide
  have := key (trip v) ((sixteen_iff hv).1 h)
  exact this

/-! ## Put in: the tower's own words, never theorems -/

/-- PUT IN. "The generation (0, 1, 2; E8 wheel at 2/9)": the tower reads the three slabs 6, 7, 8
as three generations (runs 708, 709; the tower's status word: our reading). Only the slab numbers
are named here. -/
def generationSlab : Fin 3 → ℕ := ![6, 7, 8]

/-- PUT IN. "The family triangle": node 8 with the closing node (MAT-149, one of four commuting
triangles alike; the tower's status word: reading, "textbook 4A2" for the count). Here the two
roots `α8` and the closing node's root `-θ`. -/
def familyTriangle : List (Fin 8 → ℤ) := [α8, -θ]

/-- PUT IN. The other triangle MAT-150 compares: nodes 7 and 8. -/
def sevenEightTriangle : List (Fin 8 → ℤ) := [α7, α8]

end Physics.Particles.Families
