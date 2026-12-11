import Physics.E8.RootsAsPieces
import TopDown.Matter.ComplementCharge

/-!
# Where three copies sit in E8: counts on the 240 roots

**Records:** BOT-324, MAT-145, MAT-146, MAT-147
**Shows:**
- Proves the main results (familySix_card, familySix_eq, block_card, roots_split, class_card, split_240, turn_root, turn_cube) on the module's objects.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Particles.FamiliesCount

open Matrix Physics.E8.Storeys

/-! ## §1 The six roots beside the sixth storey, and the three blocks of 27 -/

/-- Pairs to nought with each of nodes 1 to 6. -/
def blindToE6 (v : Fin 8 → ℤ) : Prop := ∀ i : Fin 8, (i : ℕ) < 6 → (E8 *ᵥ v) i = 0

instance : DecidablePred blindToE6 := fun v =>
  inferInstanceAs (Decidable (∀ i : Fin 8, (i : ℕ) < 6 → (E8 *ᵥ v) i = 0))

/-- The last simple root. -/
def α8 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1]

/-- The seventh simple root. -/
def α7 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 1, 0]

/-- The roots that commute with the sixth storey. -/
def familySix : Set (Fin 8 → ℤ) := {v | IsRoot E8 v ∧ blindToE6 v}

theorem familySix_card : familySix.ncard = 6 := by
  simp only [familySix, cert8.ncard_filter]; decide +kernel

/-- They are `±α8`, `±θ`, `±(θ - α8)`. -/
theorem familySix_eq {v : Fin 8 → ℤ} (hv : IsRoot E8 v) (hb : blindToE6 v) :
    v = α8 ∨ v = -α8 ∨ v = θ ∨ v = -θ ∨ v = θ - α8 ∨ v = α8 - θ := by
  have key : ∀ w ∈ rootList (k := 8) P8, blindToE6 w →
      w = α8 ∨ w = -α8 ∨ w = θ ∨ w = -θ ∨ w = θ - α8 ∨ w = α8 - θ := by decide +kernel
  exact key v (cert8.mem_rootList.1 hv) hb

/-- The roots with given coefficients on nodes 7 and 8. -/
def block (a b : ℤ) : Set (Fin 8 → ℤ) := {v | IsRoot E8 v ∧ v 6 = a ∧ v 7 = b}

/-- Six blocks of 27. -/
theorem block_card :
    (block 1 0).ncard = 27 ∧ (block 1 1).ncard = 27 ∧ (block (-2) (-1)).ncard = 27 ∧
      (block (-1) 0).ncard = 27 ∧ (block (-1) (-1)).ncard = 27 ∧ (block 2 1).ncard = 27 := by
  simp only [block, cert8.ncard_filter]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Every root is in the sixth storey, or one of the six, or in one of the six blocks. -/
theorem roots_split {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    (v 6 = 0 ∧ v 7 = 0) ∨ blindToE6 v ∨
      (v 6 = 1 ∧ v 7 = 0) ∨ (v 6 = 1 ∧ v 7 = 1) ∨ (v 6 = -2 ∧ v 7 = -1) ∨
      (v 6 = -1 ∧ v 7 = 0) ∨ (v 6 = -1 ∧ v 7 = -1) ∨ (v 6 = 2 ∧ v 7 = 1) := by
  have key : ∀ w ∈ rootList (k := 8) P8,
      (w 6 = 0 ∧ w 7 = 0) ∨ blindToE6 w ∨
      (w 6 = 1 ∧ w 7 = 0) ∨ (w 6 = 1 ∧ w 7 = 1) ∨ (w 6 = -2 ∧ w 7 = -1) ∨
      (w 6 = -1 ∧ w 7 = 0) ∨ (w 6 = -1 ∧ w 7 = -1) ∨ (w 6 = 2 ∧ w 7 = 1) := by decide +kernel
  exact key v (cert8.mem_rootList.1 hv)

/-- By the node-7 coefficient mod 3: 78 (the sixth storey and the six), 81 and 81. -/
theorem class_card :
    {v | IsRoot E8 v ∧ v 6 % 3 = 0}.ncard = 78 ∧ {v | IsRoot E8 v ∧ v 6 % 3 = 1}.ncard = 81 ∧
      {v | IsRoot E8 v ∧ v 6 % 3 = 2}.ncard = 81 := by
  simp only [cert8.ncard_filter]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- 240 = 72 + 6 + 81 + 81. -/
theorem split_240 : (towerSet 6).ncard + familySix.ncard + 81 + 81 = 240 := by
  rw [towerSet_card 6 (by norm_num), familySix_card]; rfl

/-- The turn: the reflection in `θ`, then the reflection in the last node. -/
def turn (v : Fin 8 → ℤ) : Fin 8 → ℤ := refl E8 7 (v - v 7 • θ)

/-- The turn sends roots to roots. -/
theorem turn_root {v : Fin 8 → ℤ} (hv : IsRoot E8 v) : IsRoot E8 (turn v) := by
  have key : ∀ w ∈ rootList (k := 8) P8, turn w ∈ rootList (k := 8) P8 := by decide +kernel
  exact cert8.mem_rootList.2 (key v (cert8.mem_rootList.1 hv))

/-- Three turns bring every root back. -/
theorem turn_cube {v : Fin 8 → ℤ} (hv : IsRoot E8 v) : turn (turn (turn v)) = v := by
  have key : ∀ w ∈ rootList (k := 8) P8, turn (turn (turn w)) = w := by decide +kernel
  exact key v (cert8.mem_rootList.1 hv)

/-- The turn leaves every root of the sixth storey where it is. -/
theorem turn_fixes_E6 {v : Fin 8 → ℤ} (hv : v ∈ towerSet 6) : turn v = v := by
  have key : ∀ w ∈ rootList (k := 8) P8, w 6 = 0 → w 7 = 0 → turn w = w := by decide +kernel
  exact key v (cert8.mem_rootList.1 hv.1) (hv.2 6 (by decide)) (hv.2 7 (by decide))

/-- The turn carries the three blocks round. -/
theorem turn_blocks {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    (v ∈ block 1 0 → turn v ∈ block 1 1) ∧ (v ∈ block 1 1 → turn v ∈ block (-2) (-1)) ∧
      (v ∈ block (-2) (-1) → turn v ∈ block 1 0) := by
  have key : ∀ w ∈ rootList (k := 8) P8,
      (w 6 = 1 → w 7 = 0 → turn w 6 = 1 ∧ turn w 7 = 1) ∧
      (w 6 = 1 → w 7 = 1 → turn w 6 = -2 ∧ turn w 7 = -1) ∧
      (w 6 = -2 → w 7 = -1 → turn w 6 = 1 ∧ turn w 7 = 0) := by decide +kernel
  obtain ⟨k1, k2, k3⟩ := key v (cert8.mem_rootList.1 hv)
  exact ⟨fun h => ⟨turn_root hv, k1 h.2.1 h.2.2⟩, fun h => ⟨turn_root hv, k2 h.2.1 h.2.2⟩,
    fun h => ⟨turn_root hv, k3 h.2.1 h.2.2⟩⟩

/-! ## §2 By slab -/

/-- Slab 7 is one block of 27 and its negative. -/
theorem slab_seven : slab 7 = block 1 0 ∪ block (-1) 0 := by
  ext v
  rw [mem_slab 7 (by norm_num) (by norm_num)]
  simp only [block, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hv, hs, h6⟩
    have h7 : v 7 = 0 := hs 7 (by decide)
    have key : ∀ w ∈ rootList (k := 8) P8, w 7 = 0 → w 6 ≠ 0 → w 6 = 1 ∨ w 6 = -1 := by
      decide +kernel
    rcases key v (cert8.mem_rootList.1 hv) h7 h6 with h | h
    · exact Or.inl ⟨hv, h, h7⟩
    · exact Or.inr ⟨hv, h, h7⟩
  · rintro (⟨hv, h6, h7⟩ | ⟨hv, h6, h7⟩)
    · refine ⟨hv, fun j hj => ?_, by show v 6 ≠ 0; omega⟩
      rw [show j = 7 from Fin.ext (by omega)]; exact h7
    · refine ⟨hv, fun j hj => ?_, by show v 6 ≠ 0; omega⟩
      rw [show j = 7 from Fin.ext (by omega)]; exact h7

/-- The roof slab is the four other blocks and the six. -/
theorem slab_eight_split {v : Fin 8 → ℤ} (hv : v ∈ slab 8) :
    blindToE6 v ∨ v ∈ block 1 1 ∨ v ∈ block (-2) (-1) ∨ v ∈ block (-1) (-1) ∨ v ∈ block 2 1 := by
  rw [slab_eight] at hv
  rcases roots_split hv.1 with h | h | h | h | h | h | h | h
  · exact absurd h.2 hv.2
  · exact Or.inl h
  · exact absurd h.2 hv.2
  · exact Or.inr (Or.inl ⟨hv.1, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hv.1, h⟩))
  · exact absurd h.2 hv.2
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv.1, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hv.1, h⟩)))

/-! ## §3 The sixteens of the fifth storey -/

/-- The roots with given coefficients on nodes 6, 7, 8. -/
def sixteen (a b c : ℤ) : Set (Fin 8 → ℤ) := {v | IsRoot E8 v ∧ v 5 = a ∧ v 6 = b ∧ v 7 = c}

/-- Four sixteens: on the plus side of slab 6, of slab 7, of the roof slab, and one on the minus
side of the roof slab. -/
theorem sixteen_card :
    (sixteen 1 0 0).ncard = 16 ∧ (sixteen 1 1 0).ncard = 16 ∧ (sixteen 1 1 1).ncard = 16 ∧
      (sixteen (-3) (-2) (-1)).ncard = 16 := by
  simp only [sixteen, cert8.ncard_filter]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Inside the block (1,0) (a 27): one root with nothing on node 6, sixteen with one, ten with
two. -/
theorem twentyseven_split :
    (sixteen 0 1 0).ncard = 1 ∧ (sixteen 1 1 0).ncard = 16 ∧ (sixteen 2 1 0).ncard = 10 := by
  simp only [sixteen, cert8.ncard_filter]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Adding `α7` carries the sixteen of slab 6 into the sixteen of slab 7; adding `α8` carries that
into the sixteen of the roof slab. (Each map is one to one, and the sets have 16 members each.) -/
theorem sixteen_up {v : Fin 8 → ℤ} :
    (v ∈ sixteen 1 0 0 → v + α7 ∈ sixteen 1 1 0) ∧
      (v ∈ sixteen 1 1 0 → v + α8 ∈ sixteen 1 1 1) := by
  have key7 : ∀ w ∈ rootList (k := 8) P8, w 5 = 1 ∧ w 6 = 0 ∧ w 7 = 0 →
      w + α7 ∈ rootList (k := 8) P8 := by decide +kernel
  have key8 : ∀ w ∈ rootList (k := 8) P8, w 5 = 1 ∧ w 6 = 1 ∧ w 7 = 0 →
      w + α8 ∈ rootList (k := 8) P8 := by decide +kernel
  constructor
  · rintro ⟨hv, h5, h6, h7⟩
    refine ⟨cert8.mem_rootList.2 (key7 v (cert8.mem_rootList.1 hv) ⟨h5, h6, h7⟩), ?_, ?_, ?_⟩
    · show v 5 + α7 5 = 1
      rw [h5]; decide
    · show v 6 + α7 6 = 1
      rw [h6]; decide
    · show v 7 + α7 7 = 0
      rw [h7]; decide
  · rintro ⟨hv, h5, h6, h7⟩
    refine ⟨cert8.mem_rootList.2 (key8 v (cert8.mem_rootList.1 hv) ⟨h5, h6, h7⟩), ?_, ?_, ?_⟩
    · show v 5 + α8 5 = 1
      rw [h5]; decide
    · show v 6 + α8 6 = 1
      rw [h6]; decide
    · show v 7 + α8 7 = 1
      rw [h7]; decide

/-- Five signs: twice the pairing with the five directions of D5 (nodes 1 to 5), written out.
They use the coefficients of nodes 1 to 6 only. -/
def sg (v : Fin 8 → ℤ) : Fin 5 → ℤ :=
  ![2 * v 0 - v 5, -2 * v 0 + 2 * v 2 - v 5, -2 * v 2 + 2 * v 3 - v 5,
    2 * v 1 - 2 * v 3 + 2 * v 4 - v 5, -2 * v 1 + 2 * v 4 - v 5]

/-- What makes them the five signs: their differences (and the sum of the last two) are twice the
pairings with nodes 1, 3, 4, 2 and 5 (checked on the 240 roots). -/
theorem sg_pairings {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    sg v 0 - sg v 1 = 2 * (E8 *ᵥ v) 0 ∧ sg v 1 - sg v 2 = 2 * (E8 *ᵥ v) 2 ∧
      sg v 2 - sg v 3 = 2 * (E8 *ᵥ v) 3 ∧ sg v 3 - sg v 4 = 2 * (E8 *ᵥ v) 1 ∧
      sg v 3 + sg v 4 = 2 * (E8 *ᵥ v) 4 := by
  have key : ∀ w ∈ rootList (k := 8) P8,
      sg w 0 - sg w 1 = 2 * (E8 *ᵥ w) 0 ∧ sg w 1 - sg w 2 = 2 * (E8 *ᵥ w) 2 ∧
      sg w 2 - sg w 3 = 2 * (E8 *ᵥ w) 3 ∧ sg w 3 - sg w 4 = 2 * (E8 *ᵥ w) 1 ∧
      sg w 3 + sg w 4 = 2 * (E8 *ᵥ w) 4 := by decide +kernel
  exact key v (cert8.mem_rootList.1 hv)

/-- The signs that are plus. -/
def plusSet (v : Fin 8 → ℤ) : Finset (Fin 5) := Finset.univ.filter fun i => sg v i = 1

/-- The charge in thirds as a linear form on the roots: nought on nodes 1 and 3 (colour), 3 on
node 2, -4 on node 4, 3 on node 5, nought on nodes 6, 7, 8. Put in. -/
def q3 (v : Fin 8 → ℤ) : ℤ := 3 * v 1 - 4 * v 3 + 3 * v 4

/-- On a root with coefficient 1 on node 6 that lies in one of the three sixteens: every sign is
plus or minus one, the plus signs are even in number, and the linear form is the map's charge of
that even choice among five (weights put in). -/
theorem sixteen_is_even_choice {v : Fin 8 → ℤ} (hv : IsRoot E8 v) (h5 : v 5 = 1)
    (h : (v 6 = 0 ∧ v 7 = 0) ∨ (v 6 = 1 ∧ v 7 = 0) ∨ (v 6 = 1 ∧ v 7 = 1)) :
    (∀ i, sg v i = 1 ∨ sg v i = -1) ∧ (plusSet v).card % 2 = 0 ∧
      q3 v = TopDown.Matter.ComplementCharge.charge (plusSet v) := by
  have key : ∀ w ∈ rootList (k := 8) P8, w 5 = 1 →
      (w 6 = 0 ∧ w 7 = 0) ∨ (w 6 = 1 ∧ w 7 = 0) ∨ (w 6 = 1 ∧ w 7 = 1) →
      (∀ i, sg w i = 1 ∨ sg w i = -1) ∧ (plusSet w).card % 2 = 0 ∧
        q3 w = TopDown.Matter.ComplementCharge.charge (plusSet w) := by decide +kernel
  exact key v (cert8.mem_rootList.1 hv) h5 h

/-- Different roots of one sixteen have different plus sets: with `sixteen_card` and the sixteen
even choices, each sixteen is exactly the even choices among five. -/
theorem plusSet_injective {v w : Fin 8 → ℤ} (hv : IsRoot E8 v) (hw : IsRoot E8 w)
    (h5 : v 5 = 1) (h5' : w 5 = 1) (h6 : v 6 = w 6) (h7 : v 7 = w 7)
    (h : plusSet v = plusSet w) : v = w := by
  have key : ∀ a ∈ rootList (k := 8) P8, ∀ b ∈ rootList (k := 8) P8,
      a 5 = 1 → b 5 = 1 → a 6 = b 6 → a 7 = b 7 → plusSet a = plusSet b → a = b := by
    decide +kernel
  exact key v (cert8.mem_rootList.1 hv) w (cert8.mem_rootList.1 hw) h5 h5' h6 h7 h

/-! ## §4 No one-sided charge -/

def t1 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 1, 0]
def t2 : Fin 8 → ℤ := ![0, 1, 1, 2, 2, 2, 1, 1]
def t3 : Fin 8 → ℤ := ![0, -1, -1, -2, -2, -2, -2, -1]

/-- One root from each of the three blocks of 27. -/
theorem triple_mem : t1 ∈ block 1 0 ∧ t2 ∈ block 1 1 ∧ t3 ∈ block (-2) (-1) := by
  refine ⟨⟨cert8.mem_rootList.2 ?_, ?_, ?_⟩, ⟨cert8.mem_rootList.2 ?_, ?_, ?_⟩,
    ⟨cert8.mem_rootList.2 ?_, ?_, ?_⟩⟩ <;> decide +kernel

theorem triple_sum : t1 + t2 + t3 = 0 := by decide

/-- No additive charge is above nought on all three blocks of 27. -/
theorem no_one_sided_27 (f : (Fin 8 → ℤ) →+ ℤ) :
    ¬ ((∀ v ∈ block 1 0, 0 < f v) ∧ (∀ v ∈ block 1 1, 0 < f v) ∧
      (∀ v ∈ block (-2) (-1), 0 < f v)) := by
  rintro ⟨h1, h2, h3⟩
  have h := congrArg f triple_sum
  rw [map_add, map_add, map_zero] at h
  have a := h1 _ triple_mem.1
  have b := h2 _ triple_mem.2.1
  have c := h3 _ triple_mem.2.2
  omega

def u1 : Fin 8 → ℤ := ![1, 1, 1, 2, 1, 1, 0, 0]
def u2 : Fin 8 → ℤ := ![1, 1, 2, 3, 2, 1, 1, 0]
def u3 : Fin 8 → ℤ := ![0, 0, 0, 0, 1, 1, 1, 1]
def u4 : Fin 8 → ℤ := ![-2, -2, -3, -5, -4, -3, -2, -1]

/-- One root from each of the four sixteens. -/
theorem quad_mem : u1 ∈ sixteen 1 0 0 ∧ u2 ∈ sixteen 1 1 0 ∧ u3 ∈ sixteen 1 1 1 ∧
    u4 ∈ sixteen (-3) (-2) (-1) := by
  refine ⟨⟨cert8.mem_rootList.2 ?_, ?_, ?_, ?_⟩, ⟨cert8.mem_rootList.2 ?_, ?_, ?_, ?_⟩,
    ⟨cert8.mem_rootList.2 ?_, ?_, ?_, ?_⟩, ⟨cert8.mem_rootList.2 ?_, ?_, ?_, ?_⟩⟩ <;>
    decide +kernel

theorem quad_sum : u1 + u2 + u3 + u4 = 0 := by decide

/-- No additive charge is above nought on all four sixteens. -/
theorem no_one_sided_16 (f : (Fin 8 → ℤ) →+ ℤ) :
    ¬ ((∀ v ∈ sixteen 1 0 0, 0 < f v) ∧ (∀ v ∈ sixteen 1 1 0, 0 < f v) ∧
      (∀ v ∈ sixteen 1 1 1, 0 < f v) ∧ (∀ v ∈ sixteen (-3) (-2) (-1), 0 < f v)) := by
  rintro ⟨h1, h2, h3, h4⟩
  have h := congrArg f quad_sum
  rw [map_add, map_add, map_add, map_zero] at h
  have a := h1 _ quad_mem.1
  have b := h2 _ quad_mem.2.1
  have c := h3 _ quad_mem.2.2.1
  have d := h4 _ quad_mem.2.2.2
  omega

/-- The node-6 coefficient is the charge that comes nearest: plus one on three sixteens, minus
three on the fourth. -/
theorem node6_on_sixteens {v : Fin 8 → ℤ} :
    (v ∈ sixteen 1 0 0 ∨ v ∈ sixteen 1 1 0 ∨ v ∈ sixteen 1 1 1 → v 5 = 1) ∧
      (v ∈ sixteen (-3) (-2) (-1) → v 5 = -3) :=
  ⟨fun h => by rcases h with h | h | h <;> exact h.2.1, fun h => h.2.1⟩

/-! ## §5 BOT-275's six roots are other roots -/

/-- The reflection in `θ`. -/
def reflθ (v : Fin 8 → ℤ) : Fin 8 → ℤ := v - v 7 • θ

/-- The turn of order nine: reflections in nodes 1, 3, 4, 5, 6, 7, 8, then in `θ` (the closing
node). -/
def nine (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  reflθ (refl E8 7 (refl E8 6 (refl E8 5 (refl E8 4 (refl E8 3 (refl E8 2 (refl E8 0 v)))))))

def nineCube (v : Fin 8 → ℤ) : Fin 8 → ℤ := nine (nine (nine v))

/-- The roots fixed by the cube of the turn of order nine are six, and none of them pairs to
nought with all of nodes 1 to 6: they are not the six of §1. -/
theorem nine_fixed :
    {v | IsRoot E8 v ∧ nineCube v = v}.ncard = 6 ∧
      ∀ v, IsRoot E8 v → nineCube v = v → ¬ blindToE6 v := by
  constructor
  · simp only [cert8.ncard_filter]; decide +kernel
  · intro v hv
    have key : ∀ w ∈ rootList (k := 8) P8, nineCube w = w → ¬ blindToE6 w := by decide +kernel
    exact key v (cert8.mem_rootList.1 hv)

/-- The six of §1 are moved by the cube of the turn of order nine. -/
theorem nine_moves_six {v : Fin 8 → ℤ} (hv : IsRoot E8 v) (hb : blindToE6 v) : nineCube v ≠ v :=
  fun h => nine_fixed.2 v hv h hb

/-! ## §6 A ring of NOT gates -/

/-- One tick of a ring of `m` NOT gates: each gate shows the opposite of the one before it. -/
def ringStep {m : ℕ} [NeZero m] (x : Fin m → Bool) : Fin m → Bool := fun i => !x (i - 1)

/-- A gate as a number. -/
def bit (b : Bool) : ℤ := if b then 1 else 0

/-- The weight of a state: `m` times each gate less the number of gates on. It adds to nothing
round the ring. -/
def wt {m : ℕ} (x : Fin m → Bool) : Fin m → ℤ := fun i => (m : ℤ) * bit (x i) - ∑ j, bit (x j)

theorem wt_sum {m : ℕ} (x : Fin m → Bool) : ∑ i, wt x i = 0 := by
  simp [wt, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- For any ring: one tick is minus the shift of the weight. -/
theorem wt_step {m : ℕ} [NeZero m] (x : Fin m → Bool) (i : Fin m) :
    wt (ringStep x) i = - wt x (i - 1) := by
  have hb : ∀ b : Bool, bit (!b) = 1 - bit b := by intro b; cases b <;> rfl
  have hs : ∑ j : Fin m, bit (x (j - 1)) = ∑ j : Fin m, bit (x j) :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin m)) fun j => bit (x j)
  simp only [wt, ringStep, hb, Finset.sum_sub_distrib, hs]
  simp
  ring

/-- Not all gates alike. -/
def mixed {m : ℕ} (x : Fin m → Bool) : Prop := ∃ i j, x i ≠ x j

instance {m : ℕ} (x : Fin m → Bool) : Decidable (mixed x) :=
  inferInstanceAs (Decidable (∃ i j, x i ≠ x j))

/-- Ring of three: the six mixed starts are one cycle. -/
theorem ring3_one_cycle : ∀ x y : Fin 3 → Bool, mixed x → mixed y →
    ∃ k : Fin 6, (ringStep^[k]) x = y := by decide

/-- Ring of three: the six mixed starts have six different weights. -/
theorem ring3_weights : ∀ x y : Fin 3 → Bool, mixed x → mixed y → wt x = wt y → x = y := by
  decide

/-- The weight of one gate on is `(2, -1, -1)`; of one gate off, its negative. -/
theorem ring3_weight_one : wt ![true, false, false] = ![2, -1, -1] ∧
    wt ![false, true, true] = ![-2, 1, 1] := by decide

/-- Ring of four and ring of five: the mixed starts are not one cycle. -/
theorem ring4_not_one_cycle : ∃ x y : Fin 4 → Bool, mixed x ∧ mixed y ∧
    ∀ k : Fin 8, (ringStep^[k]) x ≠ y :=
  ⟨![false, false, false, true], ![false, true, false, true], by decide⟩

theorem ring5_not_one_cycle : ∃ x y : Fin 5 → Bool, mixed x ∧ mixed y ∧
    ∀ k : Fin 10, (ringStep^[k]) x ≠ y :=
  ⟨![false, false, false, false, true], ![false, false, true, false, true], by decide⟩

end Mixed.Particles.FamiliesCount
