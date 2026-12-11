import Physics.E8.Ground
import Physics.Stack.Nine
import Physics.E8.TwoNodeStorey

/-!
# The 240 are built from the eight nodes by meeting, with the form alone

**Records:** CRY-040
**Shows:**
- `MeetF seed`: the smallest set holding the seed and closed under "a, b in it, a pairs to -1 with b, then a + b in it".
- Small facts that make "meeting" a good word: `pair_add_self` (the length of a sum is the two lengths plus twice the pairing), `meet_length_two` (a meeting never leaves length two), `no_self_meet`, `no_opposite_meet` (a vector never meets itself or its opposite), `meet_back` (if a meets b giving c, then c meets -a.
- (i) `meetF_subset`: every member of the closure of the first `n` nodes is a root of storey `n`.
- (ii) `storey_subset_meetF`: every root of storey `n` is reached. `SpaceTwo.step_down` (a finite certificate over the 240: every root is plus or minus a node, or a root one step lower plus or minus a node) gives the step, and `step_pairs_minus_one` shows that step is a meeting in the form's sense: if `β` and `β + α`.
- `meet_builds_storey`: for every `n`, the closure of the first `n` nodes under form-meeting is exactly storey `n`. `meet_builds_roots`: for `n = 8` it is all 240 roots of E8. `meet_builds_counts`: the counts 0, 2, 4, 8, 20, 40, 72, 126, 240 for `n = 0 .. 8`.
**Does not show:**
- The diagram of E8: which node pairs to -1 with which (Mathlib's Cartan matrix, Bourbaki's order, as in `Ground`), and with it the form `pair v w = v . (C w)` on whole coefficient vectors. A meeting is defined by that form alone: two vectors meet when they pair to -1, and the meeting gives their sum (`MeetF`).
**Rests on:** none (mathematics only)
-/

namespace Physics.E8.MeetByForm

open Physics.E8.Storeys Matrix
open Physics.E8.Roof (pair)
open Physics.E8.TwoNodeStorey (seedN unit8 ht step_down unit8_mem)

/-! ## The form: sums -/

theorem pair_add_left (a b c : Fin 8 → ℤ) : pair (a + b) c = pair a c + pair b c := by
  simp [pair, add_dotProduct]

theorem pair_add_right (a b c : Fin 8 → ℤ) : pair a (b + c) = pair a b + pair a c := by
  simp [pair, Matrix.mulVec_add, dotProduct_add]

theorem pair_neg_right (a b : Fin 8 → ℤ) : pair a (-b) = -pair a b := by
  simp [pair, Matrix.mulVec_neg, dotProduct_neg]

theorem pair_neg_left (a b : Fin 8 → ℤ) : pair (-a) b = -pair a b := by
  simp [pair, neg_dotProduct]

/-- The length of a sum: the two lengths plus twice the pairing. -/
theorem pair_add_self (a b : Fin 8 → ℤ) :
    pair (a + b) (a + b) = pair a a + 2 * pair a b + pair b b := by
  rw [pair_add_left, pair_add_right, pair_add_right, Physics.Stack.Nine.pair_comm b a]
  ring

/-! ## Meeting by the form alone -/

/-- **Meeting by the form.** The smallest set that holds `seed` and is closed under: if `a` and `b`
are in it and `a` pairs to -1 with `b`, then `a + b` is in it. Only the diagram's form is used. -/
inductive MeetF (seed : Set (Fin 8 → ℤ)) : (Fin 8 → ℤ) → Prop
  | base {v : Fin 8 → ℤ} : v ∈ seed → MeetF seed v
  | meet {a b : Fin 8 → ℤ} : MeetF seed a → MeetF seed b → pair a b = -1 → MeetF seed (a + b)

/-- `MeetF seed` is the least set holding `seed` and closed under form-meeting. -/
theorem meetF_least {seed T : Set (Fin 8 → ℤ)} (hseed : seed ⊆ T)
    (hT : ∀ a ∈ T, ∀ b ∈ T, pair a b = -1 → a + b ∈ T) {v : Fin 8 → ℤ}
    (h : MeetF seed v) : v ∈ T := by
  induction h with
  | base hv => exact hseed hv
  | meet _ _ hab iha ihb => exact hT _ iha _ ihb hab

/-! ## Small facts that make "meeting" a good word -/

/-- **A meeting never leaves length two.** -/
theorem meet_length_two {a b : Fin 8 → ℤ} (ha : pair a a = 2) (hb : pair b b = 2)
    (hab : pair a b = -1) : pair (a + b) (a + b) = 2 := by
  rw [pair_add_self, ha, hb, hab]; norm_num

/-- A vector never meets itself: the form is not below nought. -/
theorem no_self_meet (a : Fin 8 → ℤ) : pair a a ≠ -1 := by
  have := Physics.Stack.Nine.pair_nonneg a
  omega

/-- A vector of length two never meets its opposite (their pairing is -2). -/
theorem no_opposite_meet {a : Fin 8 → ℤ} (ha : pair a a = 2) : pair a (-a) ≠ -1 := by
  rw [pair_neg_right, ha]; norm_num

/-- **If a meets b giving c, then c meets -a giving b.** (Both of length two.) -/
theorem meet_back {a b : Fin 8 → ℤ} (ha : pair a a = 2) (hab : pair a b = -1) :
    pair (a + b) (-a) = -1 ∧ (a + b) + (-a) = b := by
  refine ⟨?_, by abel⟩
  rw [pair_neg_right, pair_add_left, ha, Physics.Stack.Nine.pair_comm b a, hab]; norm_num

/-- For two roots, they pair to -1 exactly when their sum is a root: the form's meeting and the
circular `SpaceTwo.Meets` agree on roots, and the form's one needs no list of roots. -/
theorem meets_iff {a b : Fin 8 → ℤ} (ha : IsRoot E8 a) (hb : IsRoot E8 b) :
    pair a b = -1 ↔ IsRoot E8 (a + b) := by
  have ha2 := Physics.Stack.Nine.root_norm_two a ha
  have hb2 := Physics.Stack.Nine.root_norm_two b hb
  constructor
  · intro h
    exact Physics.Stack.Nine.norm_two_root _ (meet_length_two ha2 hb2 h)
  · intro h
    have h2 := Physics.Stack.Nine.root_norm_two _ h
    rw [pair_add_self, ha2, hb2] at h2
    omega

/-! ## (i) Everything the meetings make is a root of storey `n` -/

theorem seed_mem (n : ℕ) {v : Fin 8 → ℤ} (hv : v ∈ seedN n) : v ∈ towerSet n :=
  Physics.E8.TwoNodeStorey.meet_subset n (Physics.E8.TwoNodeStorey.Meet.base hv)

theorem meetF_subset (n : ℕ) {v : Fin 8 → ℤ} (h : MeetF (seedN n) v) : v ∈ towerSet n := by
  induction h with
  | base hv => exact seed_mem n hv
  | meet _ _ hab iha ihb =>
    refine ⟨?_, fun j hj => by simp [iha.2 j hj, ihb.2 j hj]⟩
    exact Physics.Stack.Nine.norm_two_root _
      (meet_length_two (Physics.Stack.Nine.root_norm_two _ iha.1)
        (Physics.Stack.Nine.root_norm_two _ ihb.1) hab)

/-! ## (ii) Every root of storey `n` is reached -/

/-- **The step is a meeting.** If `β` and `β + α` both have length two, then `β` pairs to -1 with
`α` (when `α` has length two too). -/
theorem step_pairs_minus_one {β α : Fin 8 → ℤ} (hβ : pair β β = 2) (hα : pair α α = 2)
    (hsum : pair (β + α) (β + α) = 2) : pair β α = -1 := by
  rw [pair_add_self, hβ, hα] at hsum
  omega

theorem storey_subset_meetF (n : ℕ) {v : Fin 8 → ℤ} (hv : v ∈ towerSet n) :
    MeetF (seedN n) v := by
  have hi_lt : ∀ {v : Fin 8 → ℤ}, v ∈ towerSet n → ∀ i : Fin 8, ∀ s : ℤ, 0 < s * v i →
      (i : ℕ) < n := by
    intro v hv i s hpos
    by_contra hc
    have := hv.2 i (by omega)
    rw [this] at hpos
    simp at hpos
  have key : ∀ N : ℕ, ∀ v : Fin 8 → ℤ, v ∈ towerSet n → ht v ≤ N → MeetF (seedN n) v := by
    intro N
    induction N with
    | zero =>
      intro v hv hN
      obtain ⟨i, s, hs, hpos, h | ⟨_, h2⟩⟩ := step_down v (cert8.mem_rootList.1 hv.1)
      · rw [h]; exact MeetF.base (unit8_mem n i (hi_lt hv i s hpos) s hs)
      · omega
    | succ N ih =>
      intro v hv hN
      obtain ⟨i, s, hs, hpos, h | ⟨hw, h2⟩⟩ := step_down v (cert8.mem_rootList.1 hv.1)
      · rw [h]; exact MeetF.base (unit8_mem n i (hi_lt hv i s hpos) s hs)
      · have hi := hi_lt hv i s hpos
        have hwr : IsRoot E8 (v - unit8 i s) := cert8.mem_rootList.2 hw
        have hws : v - unit8 i s ∈ towerSet n := by
          refine ⟨hwr, fun j hj => ?_⟩
          have hji : j ≠ i := fun e => by subst e; omega
          simp [unit8, hji, hv.2 j hj]
        have hm := ih _ hws (by omega)
        have hu := MeetF.base (unit8_mem n i hi s hs)
        have hu2 : pair (unit8 i s) (unit8 i s) = 2 :=
          Physics.Stack.Nine.root_norm_two _ (seed_mem n (unit8_mem n i hi s hs)).1
        have hw2 := Physics.Stack.Nine.root_norm_two _ hwr
        have hv2 := Physics.Stack.Nine.root_norm_two _ hv.1
        have hsum : pair (v - unit8 i s + unit8 i s) (v - unit8 i s + unit8 i s) = 2 := by
          rw [sub_add_cancel]; exact hv2
        have hp := step_pairs_minus_one hw2 hu2 hsum
        have := MeetF.meet hm hu hp
        rwa [sub_add_cancel] at this
  exact key (ht v) v hv le_rfl

/-! ## The theorem -/

/-- **Meetings build storey `n`.** For every `n`, the smallest set holding the first `n` nodes (with
their negatives) and closed under form-meeting is exactly storey `n`. -/
theorem meet_builds_storey (n : ℕ) : {v | MeetF (seedN n) v} = towerSet n :=
  Set.ext fun _ => ⟨meetF_subset n, storey_subset_meetF n⟩

/-- **The 240 are built.** The closure of the eight nodes under form-meeting is all roots of E8. -/
theorem meet_builds_roots : {v | MeetF (seedN 8) v} = roots E8 := by
  have := meet_builds_storey 8
  rw [towerSet_eight] at this
  exact this

/-- The counts 0, 2, 4, 8, 20, 40, 72, 126, 240 for `n = 0 .. 8` (`Ground.chain`). -/
theorem meet_builds_counts (n : ℕ) (hn : n ≤ 8) :
    {v | MeetF (seedN n) v}.ncard = [0, 2, 4, 8, 20, 40, 72, 126, 240].getD n 0 := by
  rw [meet_builds_storey]
  exact towerSet_card n hn

/-- The roots lie inside every set that holds the eight nodes with negatives and is closed under
form-meeting. -/
theorem meet_least_set (T : Set (Fin 8 → ℤ)) (hs : seedN 8 ⊆ T)
    (hT : ∀ a ∈ T, ∀ b ∈ T, pair a b = -1 → a + b ∈ T) : roots E8 ⊆ T := by
  intro v hv
  have : v ∈ towerSet 8 := by rw [towerSet_eight]; exact hv
  exact meetF_least hs hT (storey_subset_meetF 8 this)

/-- **From the eight nodes and their pairings alone, meetings build exactly the 240, storey by
storey.** -/
theorem from_the_diagram_alone :
    (∀ n : ℕ, {v | MeetF (seedN n) v} = towerSet n) ∧
    {v | MeetF (seedN 8) v} = roots E8 ∧
    (∀ n : ℕ, n ≤ 8 →
      {v | MeetF (seedN n) v}.ncard = [0, 2, 4, 8, 20, 40, 72, 126, 240].getD n 0) :=
  ⟨meet_builds_storey, meet_builds_roots, meet_builds_counts⟩

/-- The form-only closure is the circular closure of `SpaceTwo.S6`: S6's statement stands, now with a
definition that does not assume the 240. -/
theorem meetF_iff_circular (n : ℕ) (v : Fin 8 → ℤ) :
    MeetF (seedN n) v ↔ Physics.E8.TwoNodeStorey.Meet (seedN n) v := by
  have h1 : v ∈ {v | MeetF (seedN n) v} ↔ v ∈ towerSet n := by rw [meet_builds_storey]
  have h2 : v ∈ {v | Physics.E8.TwoNodeStorey.Meet (seedN n) v} ↔ v ∈ towerSet n := by
    rw [Physics.E8.TwoNodeStorey.S6]
  exact h1.trans h2.symm

end Physics.E8.MeetByForm
