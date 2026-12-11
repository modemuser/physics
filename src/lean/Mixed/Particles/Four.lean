import Physics.E8.Ground
import TopDown.Floor.NorNets

/-!
# The step E4 to E5: the mutual four and D5

**Records:** CRY-031, CRY-032
**Shows:**
- `type_D5`: storey 5 is D5 (re-export `E8Storeys.type_E5`).
- `wires`, `wires_bijOn`: in the simple roots of E8's first five nodes, a linear map `wires` to five whole numbers (the "five wires") sends the 40 roots of storey 5 one to one onto the signed pairs of two of the five wires, `+-e_i +- e_j` (40 = 4 x 10).
- `ceiling3_eq`, `ceiling4_eq`: for every vector, `ceiling 3 v = x0 + x1 + x2` (count of the three colour wires) and `2 ceiling 4 v = x0 + ... + x4` (the sum of all five wires).
- `slab5_pairs`, `slab5_ceilings`: on the 40 roots of storey 5, ceiling 4 is +1 exactly for the ten pairs `e_i + e_j` (both wires plus), -1 for the ten `-e_i - e_j`, nought for the twenty `e_i - e_j` (storey 4's A4).
- `firstFour_type`, `firstFour_card`, `firstFour_pairs`: nodes 2, 3, 4, 5 make D4 (Cartan matrix equal to `CartanMatrix.D 4` after one relabelling), 24 roots, exactly the signed pairs among wires 1 to 4 (those with wire 0 empty).
**Does not show:**
- E8 and its node order (Ground). `colourNodes` is not redefined here; colour is nodes 1 and 3 and weak is node 2 (the model's reading; see `Physics/Triangle`). They enter below only as the wires `0, 1, 2` (colour) and `3, 4` (weak) of `wires`, and the word "colour" is attached to those wires only in docstrings.
- `ceiling 4` read as "the X charge of SO(10), tied to B - L" (the model's word: textbook). `bl3` below (three times the combination of ceilings 3 and 4 that is balanced over the first four wires) is called B - L only as a reading; the model's textbook B - L is a different, SO(6)-side charge (see the last section).
- "Lepton is the fourth colour" and "the mutual four" (the model's reading: "our reading"); the map from the mutual four's four nodes to the first four wires of `wires` (node `i` to wire `i`) is put in. The counter `counter6` is run 745's (and run 1344's redo): put in.
- "The right hand is new at E5" (the E8 construction: "the hand reading ours"): not used in a theorem.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Particles.Four

open Physics.E8.Storeys Physics.E8.Ground Matrix

/-! ## 1. D5 and the five wires -/

theorem type_D5 : Iso (storey 5 (by norm_num)) (CartanMatrix.D 5) := type_E5

/-- Five wires: the simple-root coordinates of a root of storey 5, read in the standard basis of D5.
Node 1 is `e0 - e1`, node 3 is `e1 - e2`, node 4 is `e2 - e3`, node 2 is `e3 - e4`, node 5 is
`e3 + e4`. -/
def wires (v : Fin 8 → ℤ) : Fin 5 → ℤ :=
  ![v 0, v 2 - v 0, v 3 - v 2, v 1 + v 4 - v 3, v 4 - v 1]

/-- The root with the given five wires (the inverse of `wires` on storey 5). -/
def unwires (w : Fin 5 → ℤ) : Fin 8 → ℤ :=
  ![w 0, (w 3 - w 4 + w 0 + w 1 + w 2) / 2, w 0 + w 1, w 0 + w 1 + w 2,
    (w 0 + w 1 + w 2 + w 3 + w 4) / 2, 0, 0, 0]

/-- A sign as a whole number. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

/-- The signed pair `s e_i + t e_j` of two wires. -/
def pairVec (i j : Fin 5) (s t : Bool) : Fin 5 → ℤ := Pi.single i (sg s) + Pi.single j (sg t)

/-- All signed pairs of two different wires, in the order `i < j`. -/
def SignedPairs : Set (Fin 5 → ℤ) := {w | ∃ i j s t, i < j ∧ w = pairVec i j s t}

private theorem supp5_of_ge {v : Fin 8 → ℤ} (hv : v ∈ Storey 5) :
    v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0 :=
  ⟨hv.2 5 (by decide), hv.2 6 (by decide), hv.2 7 (by decide)⟩

/-- **Storey 5 is the signed pairs of five wires of its own.** `wires` is a bijection from the 40
roots of storey 5 onto the signed pairs. (Finite check over the 240 certified roots.) -/
theorem wires_bijOn : Set.BijOn wires (Storey 5) SignedPairs := by
  have key1 : ∀ v ∈ rootList (k := 8) P8, (∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) →
      ∃ i j : Fin 5, ∃ s t : Bool, i < j ∧ wires v = pairVec i j s t := by
    decide +kernel
  have key2 : ∀ i j : Fin 5, ∀ s t : Bool, i < j →
      unwires (pairVec i j s t) ∈ rootList (k := 8) P8 ∧
        wires (unwires (pairVec i j s t)) = pairVec i j s t := by
    decide +kernel
  refine ⟨fun v hv => ?_, fun v hv w hw h => ?_, fun w hw => ?_⟩
  · obtain ⟨i, j, s, t, hij, h⟩ := key1 v (cert8.mem_rootList.1 hv.1) hv.2
    exact ⟨i, j, s, t, hij, h⟩
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    obtain ⟨v5, v6, v7⟩ := supp5_of_ge hv
    obtain ⟨w5, w6, w7⟩ := supp5_of_ge hw
    simp [wires] at h0 h1 h2 h3 h4
    funext j
    fin_cases j <;> simp <;> omega
  · obtain ⟨i, j, s, t, hij, rfl⟩ := hw
    obtain ⟨hm, hw'⟩ := key2 i j s t hij
    refine ⟨unwires (pairVec i j s t), ⟨cert8.mem_rootList.2 hm, ?_⟩, hw'⟩
    intro k hk
    fin_cases k <;> simp_all [unwires]

/-! ## 2. Ceilings 3 and 4 as sums of wires -/

/-- Ceiling 3 (the coefficient on node 4) is the sum of the three colour wires. -/
theorem ceiling3_eq (v : Fin 8 → ℤ) : ceiling 3 v = wires v 0 + wires v 1 + wires v 2 := by
  simp [ceiling, wires]

/-- Twice ceiling 4 (the coefficient on node 5) is the sum of all five wires. -/
theorem ceiling4_eq (v : Fin 8 → ℤ) :
    2 * ceiling 4 v = wires v 0 + wires v 1 + wires v 2 + wires v 3 + wires v 4 := by
  simp [ceiling, wires]; ring

/-- The sum of the two weak wires: `2 ceiling 4 - ceiling 3`. -/
theorem weak_wires (v : Fin 8 → ℤ) : 2 * ceiling 4 v - ceiling 3 v = wires v 3 + wires v 4 := by
  have h3 := ceiling3_eq v
  have h4 := ceiling4_eq v
  omega

/-- **The ceiling of step 5 on the 40 roots of storey 5**: +1 for the ten pairs `e_i + e_j`,
-1 for the ten `-e_i - e_j`, nought for the twenty `e_i - e_j` (storey 4's A4). -/
theorem slab5_pairs : ∀ v ∈ Storey 5,
    (ceiling 4 v = 1 ↔ ∃ i j : Fin 5, i < j ∧ wires v = pairVec i j true true) ∧
    (ceiling 4 v = -1 ↔ ∃ i j : Fin 5, i < j ∧ wires v = pairVec i j false false) ∧
    (ceiling 4 v = 0 ↔ ∃ i j : Fin 5, i ≠ j ∧ wires v = pairVec i j true false) := by
  have key : ∀ v ∈ rootList (k := 8) P8, (∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) →
      (ceiling 4 v = 1 ↔ ∃ i j : Fin 5, i < j ∧ wires v = pairVec i j true true) ∧
      (ceiling 4 v = -1 ↔ ∃ i j : Fin 5, i < j ∧ wires v = pairVec i j false false) ∧
      (ceiling 4 v = 0 ↔ ∃ i j : Fin 5, i ≠ j ∧ wires v = pairVec i j true false) := by
    decide +kernel
  intro v hv
  exact key v (cert8.mem_rootList.1 hv.1) hv.2

/-- Slab 5 has twenty roots; ceiling 4 on them is +1 ten times and -1 ten times, never another
value (restated from `Ground.slab_up_card`, `Ground.ceiling_range`). -/
theorem slab5_ceilings :
    (Slab 5).ncard = 20 ∧ (SlabAt 4 1).ncard = 10 ∧ (SlabAt 4 (-1)).ncard = 10 ∧
      ∀ v ∈ Slab 5, ceiling 4 v = 1 ∨ ceiling 4 v = -1 := by
  have h := slab_up_card 4
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using slab_card 5 (by norm_num) (by norm_num)
  · simpa using h.1
  · simpa using h.2
  · intro v hv
    obtain ⟨hs, hne⟩ := (mem_slab_iff 4 v).1 hv
    rcases ceiling_range 4 (by decide) hs with h | h | h
    · exact Or.inr h
    · exact absurd h hne
    · exact Or.inl h

/-- On storey 4 the five wires add to nought: a charge's weights on wires are only defined up to
a common shift there. -/
theorem no_balance_below {v : Fin 8 → ℤ} (hv : v ∈ Storey 4) :
    wires v 0 + wires v 1 + wires v 2 + wires v 3 + wires v 4 = 0 := by
  have h := ceiling4_eq v
  have h0 : ceiling 4 v = 0 := ceiling_below 4 hv
  omega

/-! ## 3. The first four: nodes 2, 3, 4, 5 make D4 -/

/-- Roots on nodes 2, 3, 4, 5 only (node 1 and nodes 6 to 8 empty). -/
def firstFour : Set (Fin 8 → ℤ) :=
  {v | IsRoot E8 v ∧ ((∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) ∧ v 0 = 0)}

/-- The Cartan matrix on nodes 2, 3, 4, 5 (in the order 2, 4, 3, 5) is `CartanMatrix.D 4`. -/
theorem firstFour_type :
    (Matrix.of fun i j : Fin 4 =>
      E8 ((![1, 3, 2, 4] : Fin 4 → Fin 8) i) ((![1, 3, 2, 4] : Fin 4 → Fin 8) j)) =
        CartanMatrix.D 4 := by
  decide

theorem firstFour_card : firstFour.ncard = 24 := by
  have h := cert8.ncard_filter
    (fun v : Fin 8 → ℤ => (∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) ∧ v 0 = 0)
  unfold firstFour
  rw [h]
  decide +kernel

/-- The first four is the signed pairs among wires 1 to 4 (those with wire 0 empty). -/
theorem firstFour_pairs : ∀ v ∈ Storey 5,
    v ∈ firstFour ↔ ∃ i j : Fin 5, 0 < i ∧ i < j ∧ ∃ s t : Bool, wires v = pairVec i j s t := by
  have key : ∀ v ∈ rootList (k := 8) P8, (∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) →
      (v 0 = 0 ↔ ∃ i j : Fin 5, 0 < i ∧ i < j ∧ ∃ s t : Bool, wires v = pairVec i j s t) := by
    decide +kernel
  intro v hv
  rw [← key v (cert8.mem_rootList.1 hv.1) hv.2]
  exact ⟨fun h => h.2.2, fun h => ⟨hv.1, hv.2, h⟩⟩

/-! ## 4. A coefficient above one first appears here (MAT-129) -/

theorem coeff_one_below : ∀ v ∈ Storey 4, ∀ j : Fin 8, -1 ≤ v j ∧ v j ≤ 1 := by
  have key : ∀ v ∈ rootList (k := 8) P8, (∀ j : Fin 8, 4 ≤ (j : ℕ) → v j = 0) →
      ∀ j : Fin 8, -1 ≤ v j ∧ v j ≤ 1 := by
    decide +kernel
  intro v hv
  exact key v (cert8.mem_rootList.1 hv.1) hv.2

/-- Storey 5 has a root with coefficient 2 on node 4 (the highest root of D5 is
`(1, 1, 2, 2, 1)` in the order of E8's nodes 1, 2, 3, 4, 5). -/
theorem coeff_two_first : ∃ v ∈ Storey 5, v 3 = 2 := by
  refine ⟨(![1, 1, 2, 2, 1, 0, 0, 0] : Fin 8 → ℤ), ⟨cert8.mem_rootList.2 ?_, ?_⟩, ?_⟩
  · decide +kernel
  · intro j hj
    fin_cases j <;> first | rfl | exact absurd hj (by decide)
  · decide

/-- Positive roots with a coefficient above one: 0 in storey 4, 3 in storey 5 (MAT-129's first
two counts). -/
theorem coeff_two_count :
    ((rootList (k := 8) P8).filter (fun v => decide ((∀ j : Fin 8, 4 ≤ (j : ℕ) → v j = 0) ∧
      (∀ j, 0 ≤ v j) ∧ ∃ j, 2 ≤ v j))).length = 0 ∧
    ((rootList (k := 8) P8).filter (fun v => decide ((∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) ∧
      (∀ j, 0 ≤ v j) ∧ ∃ j, 2 ≤ v j))).length = 3 := by
  constructor <;> decide +kernel

/-! ## 5. Roots blind to colour (MAT-100) -/

/-- The diagram's pairing of a root with a simple root `i`: `(E8 v)_i` (as in `refl`). -/
def pairSimple (i : Fin 8) (v : Fin 8 → ℤ) : ℤ := (E8 *ᵥ v) i

/-- The diagram's form on two vectors. -/
def pair (v w : Fin 8 → ℤ) : ℤ := v ⬝ᵥ (E8 *ᵥ w)

/-- Blind to colour: pairs to nought with the roots of nodes 1 and 3 (colour put in, Triangle). -/
def ColourBlind (v : Fin 8 → ℤ) : Prop := pairSimple 0 v = 0 ∧ pairSimple 2 v = 0

instance : DecidablePred ColourBlind := fun v => by unfold ColourBlind; infer_instance

/-- Roots of storey n blind to colour: 0, 2, 2, 2, 4 for n = 1 to 5. -/
theorem colour_blind_counts :
    [1, 2, 3, 4, 5].map (fun n : ℕ =>
      ((rootList (k := 8) P8).filter (fun v =>
        decide ((∀ j : Fin 8, n ≤ (j : ℕ) → v j = 0) ∧ ColourBlind v))).length) =
      [0, 2, 2, 2, 4] := by
  decide +kernel

/-- At storey 5 the colour-blind roots are exactly the four signed pairs of the two weak wires
(`+-e3 +- e4`: node 2 and node 5 with their negatives). -/
theorem colour_blind_roots : ∀ v ∈ Storey 5,
    ColourBlind v ↔ ∃ s t : Bool, wires v = pairVec 3 4 s t := by
  have key : ∀ v ∈ rootList (k := 8) P8, (∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) →
      (ColourBlind v ↔ ∃ s t : Bool, wires v = pairVec 3 4 s t) := by
    decide +kernel
  intro v hv
  exact key v (cert8.mem_rootList.1 hv.1) hv.2

/-- **Two orthogonal colour-blind roots first at storey 5** (MAT-100): one exists at storey 5 (not
equal up to sign) and none at storey 4 or below. -/
theorem orthogonal_blind_first :
    (∃ v ∈ rootList (k := 8) P8, ∃ w ∈ rootList (k := 8) P8,
      (∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) ∧ (∀ j : Fin 8, 5 ≤ (j : ℕ) → w j = 0) ∧
      ColourBlind v ∧ ColourBlind w ∧ pair v w = 0 ∧ v ≠ w ∧ v ≠ -w) ∧
    (∀ v ∈ rootList (k := 8) P8, ∀ w ∈ rootList (k := 8) P8,
      (∀ j : Fin 8, 4 ≤ (j : ℕ) → v j = 0) → (∀ j : Fin 8, 4 ≤ (j : ℕ) → w j = 0) →
      ColourBlind v → ColourBlind w → pair v w = 0 → v = w ∨ v = -w) := by
  constructor <;> decide +kernel

/-! ## 6. The charge balanced over the first four wires -/

/-- The charge `a ceiling 3 + b ceiling 4` (a combination of the two ceilings that colour and
weak do not see: blind to nodes 1, 2, 3). -/
def chg (a b : ℤ) (v : Fin 8 → ℤ) : ℤ := a * ceiling 3 v + b * ceiling 4 v

/-- Its doubled weights on the five wires. -/
def weights2 (a b : ℤ) : Fin 5 → ℤ := ![2 * a + b, 2 * a + b, 2 * a + b, b, b]

/-- **A charge is a weight on each wire**: twice `chg a b v` is the weights times the wires. -/
theorem chg_wires (a b : ℤ) (v : Fin 8 → ℤ) :
    2 * chg a b v = ∑ i, weights2 a b i * wires v i := by
  have h3 := ceiling3_eq v
  have h4 := ceiling4_eq v
  have e : 2 * chg a b v = a * (2 * ceiling 3 v) + b * (2 * ceiling 4 v) := by
    unfold chg; ring
  rw [e, h4, Fin.sum_univ_five]
  simp only [weights2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons]
  rw [h3]
  ring

/-- **Balanced over the first four wires** (weights adding to nought) happens exactly for
`(a, b) = (-2k, 3k)`: the combination is `k` times `bl3`, three times the combination of ceilings
3 and 4 that is alike on the three colour wires and adds to nought over the first four. -/
theorem balanced_iff (a b : ℤ) :
    weights2 a b 0 + weights2 a b 1 + weights2 a b 2 + weights2 a b 3 = 0 ↔
      ∃ k : ℤ, a = -2 * k ∧ b = 3 * k := by
  simp only [weights2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  constructor
  · intro h
    exact ⟨b / 3, by omega, by omega⟩
  · rintro ⟨k, rfl, rfl⟩
    ring

/-- Three times the balanced combination, `3 ceiling 4 - 2 ceiling 3`: the least whole one. Its
name B - L (times 3) is the tower's reading, put in. -/
def bl3 (v : Fin 8 → ℤ) : ℤ := chg (-2) 3 v

/-- Every whole-number balanced charge is a whole multiple of `bl3`. -/
theorem balanced_is_multiple (a b : ℤ)
    (h : weights2 a b 0 + weights2 a b 1 + weights2 a b 2 + weights2 a b 3 = 0) :
    ∃ k : ℤ, ∀ v, chg a b v = k * bl3 v := by
  obtain ⟨k, rfl, rfl⟩ := (balanced_iff a b).1 h
  exact ⟨k, fun v => by unfold bl3 chg; ring⟩

/-- Storey 5's 40 roots as a list. -/
def storey5List : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter (fun v => decide (∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0))

theorem storey5List_length : storey5List.length = 40 := by decide +kernel

/-- How many roots of storey 5 have ceiling 4 equal to `c` and `bl3` equal to `b`. -/
def cnt4 (c b : ℤ) : ℕ := (storey5List.filter (fun v => decide (ceiling 4 v = c ∧ bl3 v = b))).length

/-- How many roots of storey 5 have ceiling 4 equal to `c` and ceiling 3 equal to `b`. -/
def cnt3 (c b : ℤ) : ℕ :=
  (storey5List.filter (fun v => decide (ceiling 4 v = c ∧ ceiling 3 v = b))).length

/-- **The values of `bl3` on storey 5.** The ten pairs (ceiling 4 = 1) take -1 (3 roots), 1 (6),
3 (1); the twenty of storey 4's A4 take -2, 0, 2 (6, 8, 6); the ten negatives are the mirror
images. The nine classes add to 40: no other value occurs. -/
theorem bl3_values :
    [cnt4 1 (-1), cnt4 1 1, cnt4 1 3, cnt4 0 (-2), cnt4 0 0, cnt4 0 2,
      cnt4 (-1) 1, cnt4 (-1) (-1), cnt4 (-1) (-3)] = [3, 6, 1, 6, 8, 6, 3, 6, 1] := by
  decide +kernel

/-- The ceiling 3 on the ten pairs: 2 (3 roots: two colour wires), 1 (6: colour and weak),
0 (1: both weak), and on storey 4's twenty: -1, 0, 1 (6, 8, 6). -/
theorem ceiling3_values :
    [cnt3 1 2, cnt3 1 1, cnt3 1 0, cnt3 0 (-1), cnt3 0 0, cnt3 0 1] = [3, 6, 1, 6, 8, 6] := by
  decide +kernel

/-! ## 7. The mutual four -/

open TopDown.Floor.NorNets

/-- The state of the mutual four with only node `i` on. -/
def oneHot (i : Fin 4) : Fin 4 → Bool := fun v => decide (v = i)

/-- **Still states of the mutual four**: exactly the four with one node on (restated from
`NorNets.mutualFour_still` in the form "is `oneHot i` for a node `i`"). -/
theorem still_four_oneHot :
    ∀ x : Fin 4 → Bool, norNet (allRead 4) x = x ↔ ∃ i, x = oneHot i := by
  decide +kernel

theorem still_four_count :
    (Finset.univ.filter (fun x : Fin 4 → Bool => norNet (allRead 4) x = x)).card = 4 :=
  mutualFour_count

/-- **Every permutation of the four nodes is a symmetry of the net** (the wiring is kept). -/
theorem four_automorphism (σ : Equiv.Perm (Fin 4)) (u v : Fin 4) :
    allRead 4 (σ u) (σ v) = allRead 4 u v := by
  simp [allRead]

/-- The step of the net commutes with every permutation of the nodes. -/
theorem four_symmetry : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → Bool),
    norNet (allRead 4) (x ∘ σ) = norNet (allRead 4) x ∘ σ := by
  decide +kernel

/-- The symmetry group is all of S4: 24 permutations. -/
theorem four_symmetry_card : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

/-- The four still states are one orbit. -/
theorem four_one_orbit : ∀ i j : Fin 4, ∃ σ : Equiv.Perm (Fin 4), oneHot i ∘ σ = oneHot j := by
  decide +kernel

/-- **No count of the net tells one node from another**: anything computed from a state that the
symmetry leaves unchanged has the same value on all four still states. Which node is the lepton is
not in the net. -/
theorem four_blind {α : Type*} (f : (Fin 4 → Bool) → α)
    (hf : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → Bool), f (x ∘ σ) = f x) (i j : Fin 4) :
    f (oneHot i) = f (oneHot j) := by
  obtain ⟨σ, hσ⟩ := four_one_orbit i j
  rw [← hσ, hf]

/-- Fixing one node leaves 6 of the 24 symmetries (S3 on the other three). -/
theorem four_stabiliser :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 3 = 3)).card = 6 := by
  decide +kernel

/-- Run 745's counter, in sixths with the sign of a count: `(l, l, l, -3l)` at `l = 1`
(put in). -/
def counter6 : Fin 4 → ℤ := ![1, 1, 1, -3]

/-- Balance plus three alike leaves one free number: the counter is `(l, l, l, -3l)`. -/
theorem counter_shape (c : Fin 4 → ℤ) (h : c 0 = c 1 ∧ c 1 = c 2)
    (hs : c 0 + c 1 + c 2 + c 3 = 0) : ∃ l : ℤ, c = ![l, l, l, -3 * l] := by
  refine ⟨c 0, ?_⟩
  funext i
  fin_cases i <;> simp <;> omega

/-- **The counter is the diagram's balanced charge.** At `l = 1`, `counter6` at node `i` is minus
the doubled weight of `bl3` on wire `i` (for the first four wires), and it adds to nought. -/
theorem counter_is_diagram :
    (∀ i : Fin 4, counter6 i = - weights2 (-2) 3 i.castSucc) ∧ ∑ i, counter6 i = 0 := by
  decide

/-- The counter's charge of a state of the mutual four: the sum of the counter over the nodes
that are on. -/
def heldCharge (x : Fin 4 → Bool) : ℤ := ∑ v, if x v = true then counter6 v else 0

/-- **A still state of the mutual four carries minus `bl3`'s doubled weight at its node's wire.** -/
theorem held_charge (x : Fin 4 → Bool) (hx : norNet (allRead 4) x = x) :
    ∃ i : Fin 4, x = oneHot i ∧ heldCharge x = - weights2 (-2) 3 i.castSucc := by
  obtain ⟨i, rfl⟩ := (still_four_oneHot x).1 hx
  refine ⟨i, rfl, ?_⟩
  revert i
  decide

/-! ## 8. The diagram's side of the three-and-one -/

/-- The wire that the mirror of position `i` (0 to 3) sends wire `k` to: it swaps wires `i` and
`i + 1`. -/
def swapPerm (i : Fin 4) (k : Fin 5) : Fin 5 :=
  if k = i.castSucc then i.succ else if k = i.succ then i.castSucc else k

/-- The wires after the swap of wires `i` and `i + 1`. -/
def swapAt (i : Fin 4) (w : Fin 5 → ℤ) : Fin 5 → ℤ := fun k => w (swapPerm i k)

/-- **The mirrors act on the wires as swaps.** On every root of storey 5: node 1's mirror swaps
wires (0 1), node 3's (1 2), node 4's (2 3), node 2's (3 4); node 5's sends `(x3, x4)` to
`(-x4, -x3)`. So nodes 1, 3, 4 are S4 on wires 0 to 3, the same S4 as the mutual four's, and with
node 2 the first four nodes are S5 on the five wires. -/
theorem mirrors_swap_wires : ∀ v ∈ Storey 5,
    wires (refl E8 0 v) = swapAt 0 (wires v) ∧ wires (refl E8 2 v) = swapAt 1 (wires v) ∧
    wires (refl E8 3 v) = swapAt 2 (wires v) ∧ wires (refl E8 1 v) = swapAt 3 (wires v) ∧
    wires (refl E8 4 v) = ![wires v 0, wires v 1, wires v 2, - wires v 4, - wires v 3] := by
  have key : ∀ v ∈ rootList (k := 8) P8, (∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) →
      wires (refl E8 0 v) = swapAt 0 (wires v) ∧ wires (refl E8 2 v) = swapAt 1 (wires v) ∧
      wires (refl E8 3 v) = swapAt 2 (wires v) ∧ wires (refl E8 1 v) = swapAt 3 (wires v) ∧
      wires (refl E8 4 v) = ![wires v 0, wires v 1, wires v 2, - wires v 4, - wires v 3] := by
    decide +kernel
  intro v hv
  exact key v (cert8.mem_rootList.1 hv.1) hv.2

/-- **No property of a wire that the four mirrors of storey 4 leave unchanged tells one wire from
another.** -/
theorem no_invariant_wire :
    ∀ P : Fin 5 → Bool, (∀ i : Fin 4, P (swapPerm i 0) = P 0 ∧ P (swapPerm i 1) = P 1 ∧
      P (swapPerm i 2) = P 2 ∧ P (swapPerm i 3) = P 3 ∧ P (swapPerm i 4) = P 4) →
      ∀ i j : Fin 5, P i = P j := by
  decide +kernel

/-- **The colour split is a cut at node 4.** The split of the wires into `{0, 1, 2}` and `{3, 4}`
is kept by the mirrors of nodes 1, 3 and 2 (positions 0, 1, 3) and moved by the mirror of node 4
(position 2). -/
theorem colour_split_not_mirror_invariant :
    (∀ i : Fin 4, i ≠ 2 → ∀ k : Fin 5, decide (swapPerm i k < 3) = decide (k < 3)) ∧
      ∃ k : Fin 5, decide (swapPerm 2 k < 3) ≠ decide (k < 3) := by
  decide +kernel

/-- The Cartan matrix of storey 5. -/
def M5 : Cm 5 := storey 5 (by norm_num)

/-- The check, as a plain test, that a relabelling `σ` of the five nodes keeps the matrix. -/
def isAut5 (σ : Equiv.Perm (Fin 5)) : Bool :=
  (List.finRange 5).all fun i => (List.finRange 5).all fun j => M5 (σ i) (σ j) == M5 i j

theorem isAut5_iff (σ : Equiv.Perm (Fin 5)) :
    isAut5 σ = true ↔ ∀ i j, M5 (σ i) (σ j) = M5 i j := by
  simp [isAut5, List.all_eq_true]

/-- **D5 has exactly two relabellings of its nodes that keep it** (nodes 2 and 5 exchanged); they
fix nodes 1, 3 and 4. So the diagram's own symmetry does not single out nodes 1 and 3 among the
adjacent pairs {1,3}, {3,4}, {4,2}, {4,5}. -/
theorem D5_automorphisms :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => isAut5 σ = true)).card = 2 ∧
    (∀ σ : Equiv.Perm (Fin 5), isAut5 σ = true → σ 0 = 0 ∧ σ 2 = 2 ∧ σ 3 = 3) := by
  decide +kernel

/-- The roots on nodes 1, 3, 4 (an A3: wires 0 to 3). -/
def a3List : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter (fun v =>
    decide ((∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) ∧ v 1 = 0 ∧ v 4 = 0))

/-- **The A3's twelve roots split 6 + 3 + 3 by ceiling 3** (0, +1, -1): colour's six, three
joining colour to the fourth wire, and their negatives. -/
theorem A3_split :
    a3List.length = 12 ∧
    (a3List.filter (fun v => decide (ceiling 3 v = 0))).length = 6 ∧
    (a3List.filter (fun v => decide (ceiling 3 v = 1))).length = 3 ∧
    (a3List.filter (fun v => decide (ceiling 3 v = -1))).length = 3 := by
  decide +kernel

end Mixed.Particles.Four
