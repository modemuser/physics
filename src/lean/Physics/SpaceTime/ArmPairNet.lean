import Physics.Stack.MachineShiftsRank
import Physics.Tick.HopAndDay
import Physics.Stack.StepsFromNeighbours

/-!
# The twelve steps are pairs of the stack's shifts by the place's four arms (translations by roots, which the stack has for every root; the twelve are the face-centred net, textbook)

**Records:** CRY-200
**Shows:**
- **Shown (all proofs; finite checks by `decide +kernel` on vectors of 8 whole numbers: 12 rows, 24 vectors, 8 parity classes; the rest by `omega`).**
- `twelve_are_arm_pairs`: `Step12 p` (two coordinates `+-1`, one nought) iff `emb p = arm i - arm j` for some distinct arms.
- `square_four_in_G`: a vector of the three of square four (`pair v v = 4`) that is in `G` is exactly one of the twelve: the twelve are all the vectors of square four of the three in `G` (`square_four_in_G`; `norm two coords`: the square of `emb (x,y,z)` is `2 (x^2+y^2+z^2)`).
- `pm_in_three`: for distinct arms and signs `e, d`, the vector `e arm_i + d arm_j` is in the three iff `e + d = 0`: the rule "the two arms with opposite signs" is exactly "the vector is at right angles to `rOne`" (each arm pairs `-1` with `rOne`, `pair_arm_rOne`).
- `twelve_word`: each of the twelve, as a shift of the stack, is a word of four mirrors: the shift by `arm i - arm j` is two mirrors in `arm j` (the shift by `-arm j`) followed by two mirrors in `arm i` (the shift by `arm i`): `shift_arm_diff`, from `HopAndDay.shift_two_mirrors` and `shift_two_mirrors_rev`.
**Does not show:**
- of two of the machine's own arm shifts, one arm forward and another back (the hop out along one arm and back along another). (2) Which pairs: all six pairs of distinct arms, with opposite signs (the rule above); this is the requirement that the step stays in the three, put in.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.ArmPairNet

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
  Physics.Tick.HopAndDay

abbrev V := Fin 8 → ℤ

/-- The four arms of `rOne`, as a table. -/
def arm : Fin 4 → V := ![arm1, arm2, arm3, arm4]

theorem arm_root (i : Fin 4) : IsRoot E8 (arm i) := by
  obtain ⟨-, r1, r2, r3, r4, -⟩ := hub_instance
  fin_cases i
  · exact r1
  · exact r2
  · exact r3
  · exact r4

theorem arm_mem_G (i : Fin 4) : arm i ∈ Physics.Stack.MachineShiftsRank.G := by
  fin_cases i <;> exact Submodule.subset_span (by simp [Physics.Stack.MachineShiftsRank.gens, arm])

theorem pair_arm_rOne : ∀ i, pair (arm i) rOne = -1 := by
  have h : pair arm1 rOne = -1 ∧ pair arm2 rOne = -1 ∧ pair arm3 rOne = -1 ∧
      pair arm4 rOne = -1 := by
    unfold arm1 arm2 arm3 arm4 hlf rOne; decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-! ## The twelve -/

/-- **The twelve steps**: two coordinates `+-1`, one nought. -/
def Step12 (p : ℤ × ℤ × ℤ) : Prop :=
  ((p.1 = 1 ∨ p.1 = -1) ∧ (p.2.1 = 1 ∨ p.2.1 = -1) ∧ p.2.2 = 0) ∨
  ((p.1 = 1 ∨ p.1 = -1) ∧ p.2.1 = 0 ∧ (p.2.2 = 1 ∨ p.2.2 = -1)) ∨
  (p.1 = 0 ∧ (p.2.1 = 1 ∨ p.2.1 = -1) ∧ (p.2.2 = 1 ∨ p.2.2 = -1))

def twelve : List (ℤ × ℤ × ℤ) :=
  [(1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0), (1, 0, 1), (1, 0, -1), (-1, 0, 1),
   (-1, 0, -1), (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1)]

theorem twelve_length : twelve.length = 12 := rfl

theorem twelve_nodup : twelve.Nodup := by decide

theorem mem_twelve_iff (p : ℤ × ℤ × ℤ) : p ∈ twelve ↔ Step12 p := by
  obtain ⟨x, y, z⟩ := p
  constructor
  · intro h
    simp only [twelve, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [Step12]
  · intro h
    simp only [Step12] at h
    rcases h with ⟨hx, hy, rfl⟩ | ⟨hx, rfl, hz⟩ | ⟨rfl, hy, hz⟩
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [twelve]
    · rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> simp [twelve]
    · rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp [twelve]

/-- The table: each of the twelve as a difference of two distinct arms. -/
def armRows : List ((ℤ × ℤ × ℤ) × Fin 4 × Fin 4) :=
  [((0, 1, 1), 0, 1), ((1, 0, 1), 0, 2), ((1, 1, 0), 0, 3), ((1, -1, 0), 1, 2),
   ((1, 0, -1), 1, 3), ((0, 1, -1), 2, 3), ((0, -1, -1), 1, 0), ((-1, 0, -1), 2, 0),
   ((-1, -1, 0), 3, 0), ((-1, 1, 0), 2, 1), ((-1, 0, 1), 3, 1), ((0, -1, 1), 3, 2)]

theorem armRows_ok : ∀ r ∈ armRows, r.2.1 ≠ r.2.2 ∧ Physics.Tick.HopAndDay.emb r.1 = arm r.2.1 - arm r.2.2 := by
  unfold armRows arm arm1 arm2 arm3 arm4 hlf Physics.Tick.HopAndDay.emb rI rJ rK rOne; decide +kernel

theorem armRows_cover : ∀ p ∈ twelve, ∃ r ∈ armRows, r.1 = p := by decide

theorem armRows_pairs : ∀ i j : Fin 4, i ≠ j → ∃ r ∈ armRows, r.2.1 = i ∧ r.2.2 = j := by decide

/-- **(a): the twelve are exactly the differences of two distinct arms.** -/
theorem twelve_are_arm_pairs (p : ℤ × ℤ × ℤ) :
    Step12 p ↔ ∃ i j : Fin 4, i ≠ j ∧ Physics.Tick.HopAndDay.emb p = arm i - arm j := by
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := armRows_cover p ((mem_twelve_iff p).2 h)
    obtain ⟨hne, he⟩ := armRows_ok r hr
    exact ⟨r.2.1, r.2.2, hne, he⟩
  · rintro ⟨i, j, hij, he⟩
    obtain ⟨r, hr, hi, hj⟩ := armRows_pairs i j hij
    obtain ⟨-, hr'⟩ := armRows_ok r hr
    rw [hi, hj] at hr'
    have : Physics.Tick.HopAndDay.emb p = Physics.Tick.HopAndDay.emb r.1 := he.trans hr'.symm
    have hp : p = r.1 := emb_injective this
    rw [hp]
    apply (mem_twelve_iff _).1
    -- the first components of the rows are exactly the twelve
    have : ∀ r ∈ armRows, r.1 ∈ twelve := by decide
    exact this r hr

/-! ## Square four, and the pairing of a signed pair of arms with `rOne` -/

theorem gram3 :
    pair rI rI = 2 ∧ pair rJ rJ = 2 ∧ pair rK rK = 2 ∧ pair rI rJ = 0 ∧ pair rJ rI = 0 ∧
    pair rI rK = 0 ∧ pair rK rI = 0 ∧ pair rJ rK = 0 ∧ pair rK rJ = 0 := by
  decide +kernel

theorem three_rOne : pair rI rOne = 0 ∧ pair rJ rOne = 0 ∧ pair rK rOne = 0 := by
  decide +kernel

theorem norm_two_coords (x y z : ℤ) :
    pair (Physics.Tick.HopAndDay.emb (x, y, z)) (Physics.Tick.HopAndDay.emb (x, y, z)) = 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := gram3
  show pair (x • rI + y • rJ + z • rK) (x • rI + y • rJ + z • rK) = _
  simp only [Physics.Tick.HopAndDay.pair_add_left, Physics.Tick.HopAndDay.pair_add_right, pair_smul_left, pair_smul_right,
    a1, a2, a3, a4, a5, a6, a7, a8, a9]
  ring

theorem pair_emb_rOne (p : ℤ × ℤ × ℤ) : pair (Physics.Tick.HopAndDay.emb p) rOne = 0 := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨b1, b2, b3⟩ := three_rOne
  show pair (x • rI + y • rJ + z • rK) rOne = 0
  simp only [Physics.Tick.HopAndDay.pair_add_left, pair_smul_left, b1, b2, b3]
  ring

theorem step12_of_norm (x y z : ℤ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 2) : Step12 (x, y, z) := by
  have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y, sq_nonneg z]
  have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x, sq_nonneg z]
  have hz : -1 ≤ z ∧ z ≤ 1 := by constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hz1, hz2⟩ := hz
  interval_cases x <;> interval_cases y <;> interval_cases z <;>
    first
    | (exfalso; norm_num at h; done)
    | simp [Step12]

theorem step12_norm (p : ℤ × ℤ × ℤ) (h : Step12 p) : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 2 := by
  obtain ⟨x, y, z⟩ := p
  simp only [Step12] at h
  rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;>
    simp only [] at hx hy hz ⊢ <;>
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    subst_vars <;> norm_num

theorem step12_even (p : ℤ × ℤ × ℤ) (h : Step12 p) : (p.1 + p.2.1 + p.2.2) % 2 = 0 := by
  obtain ⟨x, y, z⟩ := p
  simp only [Step12] at h
  simp only
  omega

/-- **The twelve are exactly the vectors of the three of square four in `G`.** -/
theorem square_four_in_G (v : V) :
    (v ∈ Set.range Physics.Tick.HopAndDay.emb ∧ pair v v = 4 ∧ v ∈ Physics.Stack.MachineShiftsRank.G) ↔ ∃ p, Step12 p ∧ v = Physics.Tick.HopAndDay.emb p := by
  constructor
  · rintro ⟨⟨⟨x, y, z⟩, rfl⟩, h4, -⟩
    rw [norm_two_coords] at h4
    exact ⟨(x, y, z), step12_of_norm x y z (by omega), rfl⟩
  · rintro ⟨⟨x, y, z⟩, hp, rfl⟩
    refine ⟨⟨(x, y, z), rfl⟩, ?_, ?_⟩
    · rw [norm_two_coords]
      have := step12_norm _ hp
      simp only at this
      omega
    · have := step12_even _ hp
      exact ((Physics.Stack.MachineShiftsRank.inter_iff _).2 ⟨(x, y, z), this, rfl⟩).1

/-- A signed pair of arms at right angles to `rOne`. -/
theorem signed_pair_rOne (i j : Fin 4) (e d : ℤ) :
    pair (e • arm i + d • arm j) rOne = -(e + d) := by
  rw [Physics.Tick.HopAndDay.pair_add_left, pair_smul_left, pair_smul_left, pair_arm_rOne, pair_arm_rOne]
  ring

/-- **The rule, exactly:** for distinct arms and signs `e, d` in `{1, -1}`, the vector
`e arm_i + d arm_j` is in the three iff `e + d = 0` (the opposite signs). -/
theorem pm_in_three (i j : Fin 4) (hij : i ≠ j) (e d : ℤ) (he : e = 1 ∨ e = -1)
    (hd : d = 1 ∨ d = -1) :
    (e • arm i + d • arm j ∈ Set.range Physics.Tick.HopAndDay.emb) ↔ e + d = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    have h1 := pair_emb_rOne p
    rw [hp, signed_pair_rOne] at h1
    omega
  · intro h
    have hd' : d = -e := by omega
    subst hd'
    rcases he with rfl | rfl
    · obtain ⟨r, hr, hi, hj⟩ := armRows_pairs i j hij
      obtain ⟨-, hr'⟩ := armRows_ok r hr
      rw [hi, hj] at hr'
      exact ⟨r.1, by rw [hr']; simp [sub_eq_add_neg]⟩
    · obtain ⟨r, hr, hi, hj⟩ := armRows_pairs j i (Ne.symm hij)
      obtain ⟨-, hr'⟩ := armRows_ok r hr
      rw [hi, hj] at hr'
      exact ⟨r.1, by rw [hr']; simp [sub_eq_add_neg, add_comm]⟩

/-- The same-sign sums of two arms are an axis root less the hub: they carry `rOne`. -/
def sumRows : List ((ℤ × ℤ × ℤ) × Fin 4 × Fin 4) :=
  [((1, 0, 0), 0, 1), ((-1, 0, 0), 2, 3), ((0, 1, 0), 0, 2), ((0, -1, 0), 1, 3),
   ((0, 0, 1), 0, 3), ((0, 0, -1), 1, 2)]

theorem same_sign_rows : ∀ r ∈ sumRows, arm r.2.1 + arm r.2.2 = Physics.Tick.HopAndDay.emb r.1 - rOne := by
  unfold sumRows arm arm1 arm2 arm3 arm4 hlf Physics.Tick.HopAndDay.emb rI rJ rK rOne; decide +kernel

/-! ## The full list of signed pairs of two distinct arms -/

def pairsIJ : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def sgn2 : List (ℤ × ℤ) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]

/-- All signed sums and differences of two distinct arms: `e arm_i + d arm_j`, `i < j`. -/
def vec24 : List V :=
  pairsIJ.flatMap (fun ij => sgn2.map (fun s => s.1 • arm ij.1 + s.2 • arm ij.2))

theorem vec24_length : vec24.length = 24 := by
  unfold vec24 pairsIJ sgn2; simp

theorem vec24_nodup : vec24.Nodup := by
  unfold vec24 pairsIJ sgn2 arm arm1 arm2 arm3 arm4 hlf rOne; decide +kernel

theorem vec24_square : ∀ v ∈ vec24, pair v v = 4 := by
  unfold vec24 pairsIJ sgn2 arm arm1 arm2 arm3 arm4 hlf rOne; decide +kernel

theorem vec24_mem_G : ∀ v ∈ vec24, v ∈ Physics.Stack.MachineShiftsRank.G := by
  intro v hv
  simp only [vec24, List.mem_flatMap, List.mem_map] at hv
  obtain ⟨ij, -, s, -, rfl⟩ := hv
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (arm_mem_G _))
    (Submodule.smul_mem _ _ (arm_mem_G _))

/-- **Exactly 12 of the 24 are in the three** (at right angles to `rOne`): the opposite-sign ones. -/
theorem vec24_three_count : (vec24.filter (fun v => pair v rOne = 0)).length = 12 := by
  unfold vec24 pairsIJ sgn2 arm arm1 arm2 arm3 arm4 hlf rOne; decide +kernel

/-- The other 12 have `rOne` in them: pairing `-2` or `2` with it. -/
theorem vec24_other_count : (vec24.filter (fun v => pair v rOne ≠ 0)).length = 12 := by
  unfold vec24 pairsIJ sgn2 arm arm1 arm2 arm3 arm4 hlf rOne; decide +kernel

/-! ## Words in the stack's mirrors -/

/-- **The shift by `arm i - arm j` is a word of four mirrors.** -/
theorem shift_arm_diff (i j : Fin 4) (v : Fin 9 → ℤ) :
    mirrorR (ofPair (arm i) 1) (mirrorR (ofPair (arm i) 0)
      (mirrorR (ofPair (arm j) 0) (mirrorR (ofPair (arm j) 1) v))) = shiftBy (arm i - arm j) v := by
  rw [shift_two_mirrors_rev _ (arm_root j), shift_two_mirrors _ (arm_root i), sub_eq_add_neg,
    shiftBy_add']

/-- **Each of the twelve, as a shift of the stack, is a word of four mirrors** (two arm shifts). -/
theorem twelve_word (p : ℤ × ℤ × ℤ) (hp : Step12 p) :
    ∃ i j : Fin 4, i ≠ j ∧ ∀ v : Fin 9 → ℤ,
      mirrorR (ofPair (arm i) 1) (mirrorR (ofPair (arm i) 0)
        (mirrorR (ofPair (arm j) 0) (mirrorR (ofPair (arm j) 1) v))) = shiftBy (Physics.Tick.HopAndDay.emb p) v := by
  obtain ⟨i, j, hij, he⟩ := (twelve_are_arm_pairs p).1 hp
  exact ⟨i, j, hij, fun v => by rw [shift_arm_diff, he]⟩

/-! ## The lattice the twelve span, and its relation to the eight steps' -/

/-- The points of the three whose coordinates add to an even number. -/
def Even3 (p : ℤ × ℤ × ℤ) : Prop := (p.1 + p.2.1 + p.2.2) % 2 = 0

def fcc : AddSubgroup (ℤ × ℤ × ℤ) where
  carrier := {p | Even3 p}
  add_mem' := by
    rintro a b (ha : Even3 a) (hb : Even3 b)
    show Even3 (a + b)
    unfold Even3 at *
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  zero_mem' := by show Even3 0; simp [Even3]
  neg_mem' := by
    rintro a (ha : Even3 a)
    show Even3 (-a)
    unfold Even3 at *
    simp only [Prod.fst_neg, Prod.snd_neg]
    omega

theorem step12_mem_fcc (p : ℤ × ℤ × ℤ) (h : Step12 p) : p ∈ fcc := step12_even p h

/-- **The twelve span exactly the even-sum points of `Z^3`** (the face-centred net `D3`). -/
theorem span12 (p : ℤ × ℤ × ℤ) :
    p ∈ AddSubgroup.closure {q | Step12 q} ↔ Even3 p := by
  constructor
  · intro hp
    have : AddSubgroup.closure {q | Step12 q} ≤ fcc :=
      (AddSubgroup.closure_le _).2 (fun q hq => step12_mem_fcc q hq)
    exact this hp
  · intro hp
    obtain ⟨x, y, z⟩ := p
    have hp' : (x + y + z) % 2 = 0 := hp
    have g1 : ((1, 1, 0) : ℤ × ℤ × ℤ) ∈ AddSubgroup.closure {q | Step12 q} :=
      AddSubgroup.subset_closure (by simp [Step12])
    have g2 : ((1, -1, 0) : ℤ × ℤ × ℤ) ∈ AddSubgroup.closure {q | Step12 q} :=
      AddSubgroup.subset_closure (by simp [Step12])
    have g3 : ((0, 1, -1) : ℤ × ℤ × ℤ) ∈ AddSubgroup.closure {q | Step12 q} :=
      AddSubgroup.subset_closure (by simp [Step12])
    have e : ((x, y, z) : ℤ × ℤ × ℤ) =
        ((x + y + z) / 2) • ((1, 1, 0) : ℤ × ℤ × ℤ) + (x - (x + y + z) / 2) • ((1, -1, 0) : ℤ × ℤ × ℤ)
          + (-z) • ((0, 1, -1) : ℤ × ℤ × ℤ) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> omega
    rw [e]
    exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ g1 _)
      (AddSubgroup.zsmul_mem _ g2 _)) (AddSubgroup.zsmul_mem _ g3 _)

/-- **In the stack's own vectors: the lattice of the twelve is `emb` of the even-sum points, which
is exactly the points of the three in `G`.** -/
theorem span12_emb (w : V) :
    w ∈ AddSubgroup.closure (Physics.Tick.HopAndDay.emb '' {q | Step12 q}) ↔
      (w ∈ Physics.Stack.MachineShiftsRank.G ∧ w ∈ Set.range Physics.Tick.HopAndDay.emb) := by
  have hmap : (AddSubgroup.closure {q | Step12 q}).map Physics.Stack.StepsFromNeighbours.embHom =
      AddSubgroup.closure (Physics.Tick.HopAndDay.emb '' {q | Step12 q}) :=
    AddMonoidHom.map_closure Physics.Stack.StepsFromNeighbours.embHom _
  rw [← hmap, AddSubgroup.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : Even3 p := (span12 p).1 hp
    exact (Physics.Stack.MachineShiftsRank.inter_iff _).2 ⟨p, hp', rfl⟩
  · intro h
    obtain ⟨p, hp, rfl⟩ := (Physics.Stack.MachineShiftsRank.inter_iff w).1 h
    exact ⟨p, (span12 p).2 hp, rfl⟩

/-- **The twelve are all the shortest nonzero vectors of the lattice**, and negation-closed. -/
theorem min_vectors (p : ℤ × ℤ × ℤ) (hp : Even3 p) (h0 : p ≠ 0) :
    2 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
      (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 2 ↔ Step12 p) := by
  obtain ⟨x, y, z⟩ := p
  have hp' : (x + y + z) % 2 = 0 := hp
  have hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0) := by
    intro ⟨a, b, c⟩; exact h0 (by simp [a, b, c])
  have hge : 2 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y, sq_nonneg z]
    have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x, sq_nonneg z]
    have hz : -1 ≤ z ∧ z ≤ 1 := by constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨hz1, hz2⟩ := hz
    interval_cases x <;> interval_cases y <;> interval_cases z <;>
      first
      | (exact hne ⟨rfl, rfl, rfl⟩)
      | omega
  refine ⟨hge, ⟨fun h => step12_of_norm x y z h, fun h => step12_norm _ h⟩⟩

theorem step12_neg (p : ℤ × ℤ × ℤ) (h : Step12 p) : Step12 (-p) := by
  obtain ⟨x, y, z⟩ := p
  simp only [Step12, Prod.fst_neg, Prod.snd_neg] at h ⊢
  omega

/-- **Three of the twelve add to nought** (an odd closed walk: the twelve-step walk has no
two-tick parity). -/
theorem triangle : ((1, 1, 0) : ℤ × ℤ × ℤ) + (-1, 0, 1) + (0, -1, -1) = 0 ∧
    Step12 (1, 1, 0) ∧ Step12 (-1, 0, 1) ∧ Step12 (0, -1, -1) := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> simp [Step12]

/-! ### The eight steps' net, the body-centred one -/

/-- **The eight steps are `2 arm + rOne`** (and their negatives): `rOne` is in them. -/
theorem step_two_arms_hub : ∀ r ∈ ([((1, 1, 1), (0 : Fin 4)), ((1, -1, -1), 1), ((-1, 1, -1), 2),
    ((-1, -1, 1), 3)] : List ((ℤ × ℤ × ℤ) × Fin 4)), Physics.Tick.HopAndDay.emb r.1 = (2 : ℤ) • arm r.2 + rOne := by
  unfold arm arm1 arm2 arm3 arm4 hlf Physics.Tick.HopAndDay.emb rI rJ rK rOne; decide +kernel

/-- Neither net contains the other. -/
theorem bcc_not_le_fcc : ¬ ∀ p, Physics.Stack.StepsFromNeighbours.SameParity p → Even3 p := by
  intro h
  have := h (1, 1, 1) ⟨rfl, rfl⟩
  simp [Even3] at this

theorem fcc_not_le_bcc : ¬ ∀ p, Even3 p → Physics.Stack.StepsFromNeighbours.SameParity p := by
  intro h
  have := h (1, 1, 0) (by simp [Even3])
  simp [Physics.Stack.StepsFromNeighbours.SameParity] at this

/-- They meet in the points with all three coordinates even. -/
theorem bcc_inter_fcc (p : ℤ × ℤ × ℤ) :
    (Physics.Stack.StepsFromNeighbours.SameParity p ∧ Even3 p) ↔
      (p.1 % 2 = 0 ∧ p.2.1 % 2 = 0 ∧ p.2.2 % 2 = 0) := by
  obtain ⟨x, y, z⟩ := p
  simp only [Physics.Stack.StepsFromNeighbours.SameParity, Even3]
  omega

/-- Together they generate all of `Z^3`: every point is a body-centred point plus an even-sum point. -/
theorem bcc_add_fcc (p : ℤ × ℤ × ℤ) :
    ∃ q r, Physics.Stack.StepsFromNeighbours.SameParity q ∧ Even3 r ∧ p = q + r := by
  obtain ⟨x, y, z⟩ := p
  refine ⟨((x + y + z) % 2, (x + y + z) % 2, (x + y + z) % 2),
    (x - (x + y + z) % 2, y - (x + y + z) % 2, z - (x + y + z) % 2), ⟨rfl, rfl⟩, ?_, ?_⟩
  · simp only [Even3]; omega
  · simp

/-- The eight parity classes mod 2: the face-centred net takes four, the body-centred two, both
only the origin class. (The indices in `Z^3` are 2, 4, and 8 for the common part, by hand.) -/
theorem parity_counts :
    (([(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)] :
        List (ℤ × ℤ × ℤ)).filter (fun p => (p.1 + p.2.1 + p.2.2) % 2 = 0)).length = 4 ∧
    (([(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)] :
        List (ℤ × ℤ × ℤ)).filter (fun p => p.1 % 2 = p.2.1 % 2 ∧ p.1 % 2 = p.2.2 % 2)).length = 2 ∧
    (([(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)] :
        List (ℤ × ℤ × ℤ)).filter (fun p => (p.1 + p.2.1 + p.2.2) % 2 = 0 ∧
          p.1 % 2 = p.2.1 % 2 ∧ p.1 % 2 = p.2.2 % 2)).length = 1 := by
  decide

/-- **A point of the body-centred net is in `G` iff all three coordinates are even.** -/
theorem bcc_meets_G (p : ℤ × ℤ × ℤ) :
    (Physics.Tick.HopAndDay.emb p ∈ Physics.Stack.MachineShiftsRank.G ∧ Physics.Stack.StepsFromNeighbours.SameParity p) ↔
      (p.1 % 2 = 0 ∧ p.2.1 % 2 = 0 ∧ p.2.2 % 2 = 0) := by
  constructor
  · rintro ⟨hG, hs⟩
    obtain ⟨q, hq, hv⟩ := (Physics.Stack.MachineShiftsRank.inter_iff (Physics.Tick.HopAndDay.emb p)).1 ⟨hG, ⟨p, rfl⟩⟩
    have : p = q := emb_injective hv
    subst this
    exact (bcc_inter_fcc p).1 ⟨hs, hq⟩
  · intro h
    have h2 := (bcc_inter_fcc p).2 h
    exact ⟨((Physics.Stack.MachineShiftsRank.inter_iff _).2 ⟨p, h2.2, rfl⟩).1, h2.1⟩

end Physics.SpaceTime.ArmPairNet
