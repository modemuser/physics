import Physics.E8.Roof

/-!
# E3 to E4: the hub, slab 4, hypercharge and the photon

**Records:** CRY-009, CRY-010, CRY-011, CRY-012, CRY-624
**Shows:**
- `type_A4` (re-export): storey 4 is A4. `only_hub_three`, `hub_neighbours`: in E8's diagram node 4 is the only node with three neighbours (nodes 2, 3 and 5); the degrees are 1, 1, 2, 3, 2, 2, 2, 1.
- `slotRoot`, `mem_storey4_iff`, `slotRoot_inj`: the 20 roots of storey 4 are exactly the 20 differences of two distinct slots, each once.
- `slab4_up_iff`, `slab4_up_card`, `slab4_up_by_weak`: the half of slab 4 going up is the six moves from one of three colour slots to one of two weak slots (three by two; three for each weak seat).
- `hyper_unique`, `hyper_blind`, `hyper_charge_all`: a charge on the five that adds to nought and is blind to nodes 1, 2, 3 (alike on the three colour slots, alike on the two weak slots) is a multiple of `(-2, -2, -2, 3, 3)`; that charge sees node 4 by -5 and is `-5 * ceiling 3`.
- `pair_hyperY`, `readings_agree_storey4`, `readings_differ`: the two readings, exactly (above).
**Does not show:**
- E8 and the order of its nodes (as in `Ground`); colour is nodes 1 and 3, weak is node 2 (the plan's put-in (iii); the E8 construction: "our reading").
- `Ys`, `T3s`, `Qs`, `hyper` (and the whole-number forms `Y6`, `T2`, `Q3`): the charges of the five slots, the bodies of `Matter/MatterNumbers` (textbook: the SU(5) hypercharge, the weak isospin inside the two, the electric charge).
- The names: "node 4 is the hub whose ceiling U(1) is hypercharge (cut node 4 out of SU(5) and the leftover U(1) is Y)" (model, a working note of the archive Q18; row E3 to E4 of Q20 "U(1) in the ceiling: hypercharge Y"; the status word: assignments textbook, the hub as the three-neighbour node that makes thirds "our.
**Rests on:** none (mathematics only)
-/

namespace Physics.E8.Hub

open Physics.E8.Storeys Physics.E8.Ground Physics.E8.Roof Matrix

/-! ## 1. Put in: the five slots of storey 4 and their charges -/

/-- **Put in.** The five slots of storey 4. A vector `v` of storey 4 is a difference of slots:
`v = sum of c_j alpha_j` with the chain 1 - 3 - 4 - 2, so `alpha_1 = s0 - s1`, `alpha_3 = s1 - s2`,
`alpha_4 = s2 - s3`, `alpha_2 = s3 - s4`. The five numbers add to nought. Colour is slots 0, 1, 2
(nodes 1 and 3), weak is slots 3, 4 (node 2), the hub (node 4) joins them. -/
def slot (v : Fin 8 → ℤ) : Fin 5 → ℤ := ![v 0, v 2 - v 0, v 3 - v 2, v 1 - v 3, - v 1]

/-- The charge `w` (a number on each of the five slots) of a vector `v`: add up `w` times the slot
value. -/
def chargeOf (w : Fin 5 → ℚ) (v : Fin 8 → ℤ) : ℚ := ∑ a, w a * ((slot v a : ℤ) : ℚ)

/-- **Put in (textbook).** Hypercharge on the five slots, the body of `MatterNumbers.Y`. -/
def Ys : Fin 5 → ℚ := ![-1 / 3, -1 / 3, -1 / 3, 1 / 2, 1 / 2]

/-- **Put in (textbook).** Weak isospin, the charge within the two, `MatterNumbers.T3`. -/
def T3s : Fin 5 → ℚ := ![0, 0, 0, 1 / 2, -1 / 2]

/-- **Put in (textbook, with the plan's put-in (iv)).** Electric charge, `MatterNumbers.Q`: nought on
slot 4 ("light does not see the fifth slot"). -/
def Qs : Fin 5 → ℚ := ![-1 / 3, -1 / 3, -1 / 3, 1, 0]

/-- The hypercharge direction in whole numbers: six times `Ys`. -/
def hyper : Fin 5 → ℚ := ![-2, -2, -2, 3, 3]

/-- Whole-number forms (`HubCount.w5` is `Q3`): `6 Y`, `2 T3`, `3 Q`. -/
def Y6 : Fin 5 → ℤ := ![-2, -2, -2, 3, 3]
def T2 : Fin 5 → ℤ := ![0, 0, 0, 1, -1]
def Q3 : Fin 5 → ℤ := ![-1, -1, -1, 3, 0]
def w5 : Fin 5 → ℤ := Q3

theorem whole_forms : ∀ a, 6 * Ys a = Y6 a ∧ 2 * T3s a = T2 a ∧ 3 * Qs a = Q3 a ∧
    Y6 a = hyper a := by
  intro a; fin_cases a <;> simp [Ys, T3s, Qs, Y6, T2, Q3, hyper] <;> norm_num

/-! ## 2. The hub: the only node with three neighbours, and storey 4 is A4 -/

/-- Re-export: storey 4 is A4 (the path 1 - 3 - 4 - 2). -/
theorem type_A4 : Iso (storey 4 (by norm_num)) (CartanMatrix.A 4) := type_E4

/-- How many other nodes a node touches in E8's diagram. -/
def nodeDegree (i : Fin 8) : ℕ := (Finset.univ.filter fun j : Fin 8 => j ≠ i ∧ E8 i j ≠ 0).card

/-- **Node 4 is the only node with three neighbours.** (Finite check on the Cartan matrix.) -/
theorem only_hub_three : ∀ i : Fin 8, nodeDegree i = 3 ↔ i = 3 := by
  unfold nodeDegree; decide +kernel

theorem degrees : (List.finRange 8).map nodeDegree = [1, 1, 2, 3, 2, 2, 2, 1] := by
  unfold nodeDegree; decide +kernel

/-- The three neighbours of node 4 are nodes 2, 3 and 5 (indices 1, 2, 4). In storey 4 itself node 5
is not there yet: node 4 touches two. -/
theorem hub_neighbours : (Finset.univ.filter fun j : Fin 8 => j ≠ 3 ∧ E8 3 j ≠ 0) = {1, 2, 4} := by
  decide +kernel

/-! ## 3. The roots of storey 4 are the moves between two of the five slots -/

/-- Where a node sits in the chain 1 - 3 - 4 - 2 (nodes 5 to 8: out of storey 4). -/
def posOf : Fin 8 → ℕ := ![0, 3, 1, 2, 9, 9, 9, 9]

/-- The root `e_a - e_b` (difference of two slots) of storey 4, as eight coefficients: a run of the
chain from `a` up to `b`, with sign. -/
def slotRoot (a b : Fin 5) : Fin 8 → ℤ := fun j =>
  if posOf j < 4 then
    (if (a : ℕ) ≤ posOf j ∧ posOf j < b then 1 else 0) -
      (if (b : ℕ) ≤ posOf j ∧ posOf j < a then 1 else 0)
  else 0

theorem slotRoot_support : ∀ a b : Fin 5, ∀ j : Fin 8, 4 ≤ (j : ℕ) → slotRoot a b j = 0 := by
  decide +kernel

theorem slot_slotRoot : ∀ a b : Fin 5, slot (slotRoot a b) = Pi.single a 1 - Pi.single b 1 := by
  decide +kernel

/-- **The roots of storey 4 are exactly the differences of two distinct slots.** (Finite check over
the 240 certified roots: each of the 20 roots of storey 4 is one `slotRoot a b`, and each of those is
a root.) -/
theorem mem_storey4_iff (v : Fin 8 → ℤ) :
    v ∈ Storey 4 ↔ ∃ a b : Fin 5, a ≠ b ∧ v = slotRoot a b := by
  constructor
  · rintro ⟨hv, hs⟩
    have key : ∀ w ∈ rootList (k := 8) P8, (∀ j : Fin 8, 4 ≤ (j : ℕ) → w j = 0) →
        ∃ a b : Fin 5, a ≠ b ∧ w = slotRoot a b := by decide +kernel
    exact key v (cert8.mem_rootList.1 hv) hs
  · rintro ⟨a, b, hab, rfl⟩
    have key : ∀ a b : Fin 5, a ≠ b → slotRoot a b ∈ rootList (k := 8) P8 := by decide +kernel
    exact ⟨cert8.mem_rootList.2 (key a b hab), slotRoot_support a b⟩

/-- Distinct moves are distinct roots (so the 20 roots are the 20 ordered pairs, each once). -/
theorem slotRoot_inj : ∀ a b a' b' : Fin 5, a ≠ b → slotRoot a b = slotRoot a' b' →
    a = a' ∧ b = b' := by
  decide +kernel

/-- The coefficient of node 4 (the ceiling of step 3) of a move: 1 going from a colour slot to a
weak slot, -1 the other way, nought otherwise. -/
theorem ceil3_slotRoot : ∀ a b : Fin 5, a ≠ b →
    (ceiling 3 (slotRoot a b) = 1 ↔ (a < 3 ∧ 3 ≤ b)) ∧
      (ceiling 3 (slotRoot a b) = 0 ↔ ((a < 3 ∧ b < 3) ∨ (3 ≤ a ∧ 3 ≤ b))) := by
  decide +kernel

theorem storey3_iff_storey4 (v : Fin 8 → ℤ) : v ∈ Storey 3 ↔ v ∈ Storey 4 ∧ v 3 = 0 := by
  constructor
  · rintro ⟨hv, hs⟩
    exact ⟨⟨hv, fun j hj => hs j (by omega)⟩, hs 3 (by decide)⟩
  · rintro ⟨⟨hv, hs⟩, h3⟩
    refine ⟨hv, fun j hj => ?_⟩
    by_cases h : (j : ℕ) = 3
    · have : j = 3 := Fin.ext h
      subst this; exact h3
    · exact hs j (by omega)

/-- **Storey 3 is the moves inside the colour slots and inside the weak slots** (6 + 2 = 8 roots). -/
theorem storey3_moves (v : Fin 8 → ℤ) :
    v ∈ Storey 3 ↔ ∃ a b : Fin 5, a ≠ b ∧ ((a < 3 ∧ b < 3) ∨ (3 ≤ a ∧ 3 ≤ b)) ∧
      v = slotRoot a b := by
  rw [storey3_iff_storey4, mem_storey4_iff]
  constructor
  · rintro ⟨⟨a, b, hab, rfl⟩, h3⟩
    exact ⟨a, b, hab, ((ceil3_slotRoot a b hab).2).1 h3, rfl⟩
  · rintro ⟨a, b, hab, hc, rfl⟩
    exact ⟨⟨a, b, hab, rfl⟩, ((ceil3_slotRoot a b hab).2).2 hc⟩

/-- **Slab 4 is the moves between a colour slot and a weak slot** (12 roots, 6 up and 6 down). -/
theorem slab4_moves (v : Fin 8 → ℤ) :
    v ∈ Slab 4 ↔ ∃ a b : Fin 5, a ≠ b ∧ ¬ ((a < 3 ∧ b < 3) ∨ (3 ≤ a ∧ 3 ≤ b)) ∧
      v = slotRoot a b := by
  rw [show Slab 4 = Slab (((3 : Fin 8) : ℕ) + 1) from rfl, mem_slab_iff]
  show v ∈ Storey 4 ∧ ceiling 3 v ≠ 0 ↔ _
  rw [mem_storey4_iff]
  constructor
  · rintro ⟨⟨a, b, hab, rfl⟩, h3⟩
    exact ⟨a, b, hab, fun h => h3 (((ceil3_slotRoot a b hab).2).2 h), rfl⟩
  · rintro ⟨a, b, hab, hc, rfl⟩
    exact ⟨⟨a, b, hab, rfl⟩, fun h => hc (((ceil3_slotRoot a b hab).2).1 h)⟩

/-- **The count of moves.** 6 among the three colour slots, 2 among the two weak slots, 12 between;
20 roots, and with the four charges that only add, 24 = 5^2 - 1. -/
theorem move_classes :
    (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 ≠ p.2 ∧ p.1 < 3 ∧ p.2 < 3)).card = 6 ∧
    (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 ≠ p.2 ∧ 3 ≤ p.1 ∧ 3 ≤ p.2)).card = 2 ∧
    (Finset.univ.filter (fun p : Fin 5 × Fin 5 =>
      (p.1 < 3 ∧ 3 ≤ p.2) ∨ (3 ≤ p.1 ∧ p.2 < 3))).card = 12 ∧
    (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 ≠ p.2)).card = 20 ∧
    6 + 2 + 12 = 20 ∧ 20 + 4 = 5 ^ 2 - 1 := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl⟩

/-- **Slab 4 going up is three colour slots times two weak slots.** -/
theorem slab4_up_iff (v : Fin 8 → ℤ) :
    v ∈ SlabAt 3 1 ↔ ∃ a b : Fin 5, a < 3 ∧ 3 ≤ b ∧ v = slotRoot a b := by
  rw [mem_slabAt]
  show v ∈ Storey 4 ∧ ceiling 3 v = 1 ↔ _
  rw [mem_storey4_iff]
  constructor
  · rintro ⟨⟨a, b, hab, rfl⟩, h3⟩
    have := ((ceil3_slotRoot a b hab).1).1 h3
    exact ⟨a, b, this.1, this.2, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    have hab : a ≠ b := fun h => by
      subst h; exact absurd (lt_of_lt_of_le ha hb) (lt_irrefl _)
    exact ⟨⟨a, b, hab, rfl⟩, ((ceil3_slotRoot a b hab).1).2 ⟨ha, hb⟩⟩

/-- Six roots go up (re-export of `Ground.slab_up_card`). -/
theorem slab4_up_card : (SlabAt 3 1).ncard = 6 := by
  have := (slab_up_card 3).1
  simpa using this

/-- Three colour slots for each of the two weak seats: of the six going up, three have coefficient 1
on node 2 and three have nought. (Finite check over the 240.) -/
theorem slab4_up_by_weak :
    (SlabAt 3 1 ∩ {v | v 1 = 1}).ncard = 3 ∧ (SlabAt 3 1 ∩ {v | v 1 = 0}).ncard = 3 := by
  have hI : ∀ c : ℤ, SlabAt 3 1 ∩ {v | v 1 = c} = {v | IsRoot E8 v ∧
      (((∀ j : Fin 8, 4 ≤ (j : ℕ) → v j = 0) ∧ v 3 = 1) ∧ v 1 = c)} := by
    intro c
    ext v
    exact ⟨fun ⟨⟨a, b, d⟩, e⟩ => ⟨a, ⟨b, d⟩, e⟩, fun ⟨a, ⟨b, d⟩, e⟩ => ⟨⟨a, b, d⟩, e⟩⟩
  rw [hI, hI, cert8.ncard_filter, cert8.ncard_filter]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-! ## 4. Charges: restated from `Matter/`, on the clean objects -/

/-- Charge of a vector in terms of its coefficients on nodes 1 to 4. -/
theorem chargeOf_expand (w : Fin 5 → ℚ) (v : Fin 8 → ℤ) :
    chargeOf w v = (v 0 : ℚ) * (w 0 - w 1) + (v 1 : ℚ) * (w 3 - w 4) + (v 2 : ℚ) * (w 1 - w 2) +
      (v 3 : ℚ) * (w 2 - w 3) := by
  simp [chargeOf, slot, Fin.sum_univ_five]
  ring

/-- What a charge `w` gives to the simple root of each of nodes 1 to 4. -/
theorem charge_node (w : Fin 5 → ℚ) :
    chargeOf w (node 0) = w 0 - w 1 ∧ chargeOf w (node 2) = w 1 - w 2 ∧
    chargeOf w (node 3) = w 2 - w 3 ∧ chargeOf w (node 1) = w 3 - w 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [chargeOf_expand] <;> simp [node, Pi.single_apply]

/-- **Hypercharge is forced up to scale** (restating `MatterNumbers.hyper_unique` on the diagram):
a charge on the five that adds to nought and does not see nodes 1, 2, 3 (alike on the three colour
slots, alike on the two weak slots) is a multiple of `(-2, -2, -2, 3, 3)`. -/
theorem hyper_unique (w : Fin 5 → ℚ) (hsum : ∑ a, w a = 0)
    (h0 : chargeOf w (node 0) = 0) (h1 : chargeOf w (node 1) = 0)
    (h2 : chargeOf w (node 2) = 0) :
    ∀ a, w a = (w 3 / 3) * hyper a := by
  obtain ⟨c0, c2, c3, c1⟩ := charge_node w
  rw [c0] at h0
  rw [c1] at h1
  rw [c2] at h2
  simp only [Fin.sum_univ_five] at hsum
  intro a
  fin_cases a <;> simp [hyper] <;> linarith

/-- The converse: `hyper` is blind to nodes 1, 2, 3 and sees node 4 by -5. -/
theorem hyper_blind :
    chargeOf hyper (node 0) = 0 ∧ chargeOf hyper (node 1) = 0 ∧ chargeOf hyper (node 2) = 0 ∧
      chargeOf hyper (node 3) = -5 := by
  obtain ⟨c0, c2, c3, c1⟩ := charge_node hyper
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [c0]; simp [hyper]
  · rw [c1]; simp [hyper]
  · rw [c2]; simp [hyper]
  · rw [c3]; simp [hyper]; norm_num

/-- **The five-slot hypercharge is minus five times the ceiling of step 3, on every vector.** -/
theorem hyper_charge_all (v : Fin 8 → ℤ) : chargeOf hyper v = -5 * (ceiling 3 v : ℚ) := by
  rw [chargeOf_expand]
  simp [hyper, ceiling]
  ring

/-- **The electric charge is fixed** (restating `MatterNumbers.electric_unique`): adds to nought, alike
on the three, nought on slot 4 (the put-in (iv)), one unit on slot 3. -/
theorem electric_unique (w : Fin 5 → ℚ) (hsum : ∑ a, w a = 0) (h01 : w 0 = w 1) (h12 : w 1 = w 2)
    (h4 : w 4 = 0) (h3 : w 3 = 1) : w = Qs := by
  simp only [Fin.sum_univ_five] at hsum
  funext a
  fin_cases a <;> simp [Qs] <;> linarith

/-- **`Q = T3 + Y`**, on the slots and on every vector (restating `MatterNumbers.electric_is_sum`). -/
theorem electric_is_sum : (∀ a, Qs a = T3s a + Ys a) ∧
    ∀ v, chargeOf Qs v = chargeOf T3s v + chargeOf Ys v := by
  refine ⟨fun a => ?_, fun v => ?_⟩
  · fin_cases a <;> simp [Qs, T3s, Ys] <;> norm_num
  · rw [chargeOf_expand, chargeOf_expand, chargeOf_expand]
    simp [Qs, T3s, Ys]
    ring

/-! ## 5. Two readings of hypercharge, exactly -/

/-- **Reading A in coefficients**: the pairing with `hyperY` of any vector is `5` times its ceiling of
step 3 minus `6` times its ceiling of step 4. -/
theorem pair_hyperY (v : Fin 8 → ℤ) : pair v hyperY = 5 * ceiling 3 v - 6 * ceiling 4 v := by
  have h : E8 *ᵥ hyperY = ![0, 0, 0, 5, -6, 0, 0, 0] := by decide +kernel
  simp only [pair, h, ceiling, dotProduct, Fin.sum_univ_succ]
  simp
  ring

/-- **The two agree on storey 4.** For a root of storey 4 the pairing with `hyperY` is `5 * ceiling 3`
(reading B) and minus the five-slot hypercharge (reading A: the one direction of storey 4 blind to
nodes 1, 2, 3, `hyper_unique`). -/
theorem readings_agree_storey4 {v : Fin 8 → ℤ} (hv : v ∈ Storey 4) :
    pair v hyperY = 5 * ceiling 3 v ∧ (pair v hyperY : ℚ) = - chargeOf hyper v := by
  have h4 : ceiling 4 v = 0 := hv.2 4 (by decide)
  have h := pair_hyperY v
  rw [h4] at h
  refine ⟨by rw [h]; ring, ?_⟩
  rw [hyper_charge_all, h]
  push_cast
  ring

/-- **They differ above storey 4, exactly where the coefficient on node 5 is not nought.** Of the 240
roots, 208 have `pair v hyperY ≠ 5 * ceiling 3 v` and 32 have equality (the roots of A4 = storey 4
with the roots of A3 on nodes 6, 7, 8; 12 of those 32 are in slab 4). Finite check over the 240. -/
theorem readings_differ :
    {v | IsRoot E8 v ∧ pair v hyperY ≠ 5 * ceiling 3 v}.ncard = 208 ∧
    {v | IsRoot E8 v ∧ pair v hyperY = 5 * ceiling 3 v}.ncard = 32 ∧
    (∀ v, pair v hyperY ≠ 5 * ceiling 3 v ↔ ceiling 4 v ≠ 0) := by
  have hiff : ∀ v : Fin 8 → ℤ, pair v hyperY ≠ 5 * ceiling 3 v ↔ ceiling 4 v ≠ 0 := by
    intro v
    rw [pair_hyperY]
    constructor <;> intro h hc <;> apply h <;> first | omega | (rw [hc]; ring)
  refine ⟨?_, ?_, hiff⟩
  · have : {v : Fin 8 → ℤ | IsRoot E8 v ∧ pair v hyperY ≠ 5 * ceiling 3 v} =
        {v | IsRoot E8 v ∧ v 4 ≠ 0} := by
      ext v; simp only [Set.mem_setOf_eq, hiff]; rfl
    rw [this, cert8.ncard_filter]; decide +kernel
  · have : {v : Fin 8 → ℤ | IsRoot E8 v ∧ pair v hyperY = 5 * ceiling 3 v} =
        {v | IsRoot E8 v ∧ v 4 = 0} := by
      ext v
      simp only [Set.mem_setOf_eq]
      have := hiff v
      constructor
      · rintro ⟨a, b⟩; exact ⟨a, by by_contra hc; exact this.2 hc b⟩
      · rintro ⟨a, b⟩; exact ⟨a, by by_contra hc; exact (this.1 hc) b⟩
    rw [this, cert8.ncard_filter]; decide +kernel

/-! ## 6. The two ceilings and the photon -/

/-- **Weak isospin, hypercharge and electric charge as ceilings** (on every vector): `T3 = ceiling 1 -
(1/2) ceiling 3`, `Y = -(5/6) ceiling 3`, `Q = ceiling 1 - (4/3) ceiling 3`. -/
theorem charges_as_ceilings (v : Fin 8 → ℤ) :
    chargeOf T3s v = (ceiling 1 v : ℚ) - (1 / 2) * (ceiling 3 v : ℚ) ∧
    chargeOf Ys v = -(5 / 6) * (ceiling 3 v : ℚ) ∧
    chargeOf Qs v = (ceiling 1 v : ℚ) - (4 / 3) * (ceiling 3 v : ℚ) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [chargeOf_expand] <;> simp [T3s, Ys, Qs, ceiling] <;> ring

/-- **The photon as a mix of two ceilings:** `Q = T3 + Y` (on every vector) and, written in the
ceilings of the steps E1 to E2 (`ceiling 1`) and E3 to E4 (`ceiling 3`), `Q = 1 * ceiling 1 -
(4/3) * ceiling 3`. -/
theorem photon_mix (v : Fin 8 → ℤ) :
    chargeOf Qs v = chargeOf T3s v + chargeOf Ys v ∧
      chargeOf Qs v = (ceiling 1 v : ℚ) - (4 / 3) * (ceiling 3 v : ℚ) :=
  ⟨electric_is_sum.2 v, (charges_as_ceilings v).2.2⟩

/-- `T3` of the five slots is half the weak root's pairing: `2 T3 = pair v (node 2)` on every
vector. -/
theorem T3_half_root (v : Fin 8 → ℤ) : 2 * chargeOf T3s v = (pair v (node 1) : ℚ) := by
  have h : pair v (node 1) = 2 * v 1 - v 3 := by
    have hc : E8 *ᵥ node 1 = ![0, 2, 0, -1, 0, 0, 0, 0] := by decide +kernel
    simp only [pair, hc, dotProduct, Fin.sum_univ_succ]
    simp
    ring
  rw [h, (charges_as_ceilings v).1]
  push_cast [ceiling]
  ring

/-- **False as planned:** weak isospin is not the ceiling `ceiling 1` alone. On the root of node 4
(a root of storey 4) the `T3` of the five slots is -1/2 and `ceiling 1` is nought; so
`Latch.weakIsospin := ceiling 1` and the `T3` of `Q = T3 + Y` are two different charges once node 4
is in, and `Q = ceiling 1 + Y` is false. -/
theorem t3_not_ceiling_one :
    ∃ v ∈ Storey 4, chargeOf T3s v ≠ (ceiling 1 v : ℚ) ∧
      chargeOf Qs v ≠ (ceiling 1 v : ℚ) + chargeOf Ys v := by
  refine ⟨node 3, ⟨node_isRoot 3, ?_⟩, ?_, ?_⟩
  · intro j hj
    have : j ≠ 3 := fun h => by subst h; exact absurd hj (by decide)
    simp [node, Pi.single_apply, this]
  · rw [(charges_as_ceilings _).1]; simp [ceiling, node] <;> norm_num
  · rw [(charges_as_ceilings _).2.2, (charges_as_ceilings _).2.1]; simp [ceiling, node] <;> norm_num

/-- **A move changes a charge by the difference of its two slots** (restating
`Carriers.move_charge`). -/
theorem move_charge (w : Fin 5 → ℚ) (a b : Fin 5) :
    chargeOf w (slotRoot a b) = w a - w b := by
  simp only [chargeOf, slot_slotRoot]
  simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib]

/-- **The six roots of slab 4 going up** carry hypercharge -5/6 (all alike); three have `T3 = -1/2`
and `Q = -4/3` and three have `T3 = 1/2` and `Q = -1/3`. (Moves between a colour slot and a weak
slot.) -/
theorem slab4_up_charges (v : Fin 8 → ℤ) (hv : v ∈ SlabAt 3 1) :
    chargeOf Ys v = -5 / 6 ∧
      ((chargeOf T3s v = -1 / 2 ∧ chargeOf Qs v = -4 / 3) ∨
        (chargeOf T3s v = 1 / 2 ∧ chargeOf Qs v = -1 / 3)) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := (slab4_up_iff v).1 hv
  have key : ∀ a b : Fin 5, a < 3 → 3 ≤ b →
      Ys a - Ys b = -5 / 6 ∧
        ((T3s a - T3s b = -1 / 2 ∧ Qs a - Qs b = -4 / 3) ∨
          (T3s a - T3s b = 1 / 2 ∧ Qs a - Qs b = -1 / 3)) := by
    intro a b ha hb
    fin_cases a <;> fin_cases b <;> simp at ha hb ⊢ <;> norm_num [Ys, T3s, Qs]
  rw [move_charge, move_charge, move_charge]
  exact key a b ha hb

/-- Carriers as moves (restating `Carriers.within_three`, `within_two`, `three_and_two`): the
electric charge of a move is 0 among the three colour slots, 1 from slot 4 to slot 3, 4/3 and 1/3 from
a colour slot to slot 3 and to slot 4. -/
theorem carrier_charges :
    (∀ a b : Fin 5, a < 3 → b < 3 → chargeOf Qs (slotRoot a b) = 0) ∧
    chargeOf Qs (slotRoot 3 4) = 1 ∧ chargeOf Qs (slotRoot 4 3) = -1 ∧
    (∀ a : Fin 5, a < 3 → chargeOf Qs (slotRoot a 3) = -4 / 3 ∧
      chargeOf Qs (slotRoot a 4) = -1 / 3) := by
  refine ⟨fun a b ha hb => ?_, ?_, ?_, fun a ha => ?_⟩
  · rw [move_charge]
    fin_cases a <;> fin_cases b <;> simp at ha hb ⊢ <;> norm_num [Qs]
  · rw [move_charge]; norm_num [Qs]
  · rw [move_charge]; norm_num [Qs]
  · rw [move_charge, move_charge]
    fin_cases a <;> simp at ha ⊢ <;> norm_num [Qs]

/-! ## 7. Lengths in the diagram's form, 5/3 and 3/8 -/

/-- Five times the inverse of storey 4's Cartan matrix, in node order 1, 2, 3, 4 (the A4 chain
1 - 3 - 4 - 2). -/
def M5 : Fin 4 → Fin 4 → ℤ := ![![4, 1, 3, 2], ![1, 4, 2, 3], ![3, 2, 6, 4], ![2, 3, 4, 6]]

/-- `M5` is five times the inverse of the Cartan matrix of storey 4 (the first four rows and columns
of E8's). Finite check, 16 entries. -/
theorem cartan_mul_M5 : ∀ i j : Fin 4,
    ∑ k : Fin 4, E8 (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) k) * M5 k j =
      if i = j then 5 else 0 := by
  decide +kernel

/-- The squared length in the diagram's form of the charge `sum_j a_j * ceiling j` (nodes 1 to 4):
`a` times the inverse Cartan matrix times `a`. -/
def diagLen (a : Fin 4 → ℚ) : ℚ := (1 / 5) * ∑ j, ∑ k, a j * (M5 j k : ℚ) * a k

/-- The coefficients on the four ceilings of `T3`, `Y` and `Q` (`charges_as_ceilings`). -/
def aT3 : Fin 4 → ℚ := ![0, 1, 0, -1 / 2]
def aY : Fin 4 → ℚ := ![0, 0, 0, -5 / 6]
def aQ : Fin 4 → ℚ := ![0, 1, 0, -4 / 3]

/-- **The slot sum of squares is the length in the diagram's form**: for a charge on the five that
adds to nought, with `a` its values on the four nodes. -/
theorem slot_len (w : Fin 5 → ℚ) (hsum : ∑ a, w a = 0) :
    ∑ a, w a ^ 2 = diagLen ![w 0 - w 1, w 3 - w 4, w 1 - w 2, w 2 - w 3] := by
  simp only [Fin.sum_univ_five] at hsum
  have h4 : w 4 = -(w 0 + w 1 + w 2 + w 3) := by linarith
  simp [diagLen, M5, Fin.sum_univ_five, Fin.sum_univ_four]
  rw [h4]
  ring

theorem lengths_diagram : diagLen aT3 = 1 / 2 ∧ diagLen aY = 5 / 6 ∧ diagLen aQ = 4 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [diagLen, M5, aT3, aY, aQ, Fin.sum_univ_four] <;> norm_num

/-- The three vectors of `aT3, aY, aQ` are the values of `T3s, Ys, Qs` on the four nodes. -/
theorem a_eq : aT3 = ![chargeOf T3s (node 0), chargeOf T3s (node 1), chargeOf T3s (node 2),
      chargeOf T3s (node 3)] ∧
    aY = ![chargeOf Ys (node 0), chargeOf Ys (node 1), chargeOf Ys (node 2),
      chargeOf Ys (node 3)] ∧
    aQ = ![chargeOf Qs (node 0), chargeOf Qs (node 1), chargeOf Qs (node 2),
      chargeOf Qs (node 3)] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [aT3, aY, aQ, chargeOf_expand, node, Pi.single_apply, T3s, Ys, Qs] <;> norm_num

/-- **The five thirds** (restating `MatterNumbers.five_thirds`): `|Y|^2 / |T3|^2 = 5/3`, on the five
slots and in the diagram's form. -/
theorem five_thirds : (∑ a, Ys a ^ 2) / (∑ a, T3s a ^ 2) = 5 / 3 ∧
    diagLen aY / diagLen aT3 = 5 / 3 := by
  refine ⟨?_, ?_⟩
  · simp [Fin.sum_univ_five, Ys, T3s]; norm_num
  · rw [lengths_diagram.1, lengths_diagram.2.1]; norm_num

/-- **The three eighths** (restating `MatterNumbers.three_eighths`): `|T3|^2 / |Q|^2 = 3/8`. -/
theorem three_eighths : (∑ a, T3s a ^ 2) / (∑ a, Qs a ^ 2) = 3 / 8 ∧
    diagLen aT3 / diagLen aQ = 3 / 8 := by
  refine ⟨?_, ?_⟩
  · simp [Fin.sum_univ_five, Qs, T3s]; norm_num
  · rw [lengths_diagram.1, lengths_diagram.2.2]; norm_num

/-- **5/6 is `det E4 / det E3`** (MAT-092, MAT-141): the squared length of the ceiling of step 3 is
`6/5 = det E3 / det E4`, and `Y` is `-5/6` of that ceiling, so `|Y|^2 = det E4 / det E3 = 5/6`.
The scale 5/6 is the reader's (the electron at -1); this says what that scale is: `Y` is minus the
part of node 4 orthogonal to nodes 1, 2, 3 (`y_gram_schmidt`: `Y` sees node 4 by minus its own
squared length). -/
theorem y_len_det :
    diagLen ![0, 0, 0, 1] = ((CartanMatrix.E 3).det : ℚ) / (CartanMatrix.E 4).det ∧
    diagLen aY = ((CartanMatrix.E 4).det : ℚ) / (CartanMatrix.E 3).det := by
  have h := determinants_low
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨_, _, h3, h4, _⟩ := h
  rw [h3, h4]
  refine ⟨?_, ?_⟩
  · simp [diagLen, M5, Fin.sum_univ_four]; norm_num
  · rw [lengths_diagram.2.1]; norm_num

theorem y_gram_schmidt : aY 3 = - diagLen aY := by
  rw [lengths_diagram.2.1]; simp [aY] <;> norm_num

/-- **No hypercharge before the hub.** A vector in the span of nodes 1, 2, 3 that pairs to nought
with nodes 1, 2 and 3 is nought: the hypercharge direction of storey 4 needs node 4. So the numbers
5/3 and 3/8, which are lengths of `Y` and of `Q = T3 + Y`, cannot be formed below E4. -/
theorem no_hypercharge_below_E4 (y : Fin 8 → ℤ) (hs : ∀ j : Fin 8, 3 ≤ (j : ℕ) → y j = 0)
    (h0 : pair (node 0) y = 0) (h1 : pair (node 1) y = 0) (h2 : pair (node 2) y = 0) :
    y = 0 := by
  have y3 := hs 3 (by decide)
  have y4 := hs 4 (by decide)
  have y5 := hs 5 (by decide)
  have y6 := hs 6 (by decide)
  have y7 := hs 7 (by decide)
  rw [pair_node_left] at h0 h1 h2
  simp [Fin.sum_univ_succ, E8, CartanMatrix.E, y3, y4, y5, y6, y7] at h0 h1 h2
  funext i
  fin_cases i <;> simp [y3, y4, y5, y6, y7] <;> omega

end Physics.E8.Hub
