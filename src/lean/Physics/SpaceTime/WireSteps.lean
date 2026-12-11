import Physics.E8.FirstFiveStoreys
import Physics.E8.TwoNodeStorey
import Physics.Tick.FrameHolds

/-!
# What a shift by a root does on the eight wires

**Records:** CRY-059
**Shows:**
- A single wire is not in the lattice of shifts; twice a wire is. `lat_top`: the whole sums of roots are ALL integer vectors in node coordinates (the eight simple roots are roots).
- Which whole combinations of the eight wires are in the lattice. Written in the doubled amounts `a k = wire k v` (so the point is `sum (a k / 2) w_k`): `amounts_of_point`: every lattice point has all eight doubled amounts of the same parity and their sum a multiple of 4; `point_of_amounts`: the converse: any eight.
- What it resembles: see below.
- Neighbours. From a point `v`, the 240 shifts are `v + r` (`SpaceTwo.neighbours_card`, re-exported as `neighbours_240`): 112 by two wires, 128 by half a step on all eight.
**Does not show:**
- E8 and the order of its nodes (as `Ground`); the frame of eight doubled wires `wireV` of `FrameHolds` (one of 135 frames; put in there). A wire `w_i` is `wireV i / 2` in node coordinates; so a wire is stored doubled, as in `Space`.
- The reading "a tick is a shift by a root". It is ONE of the two candidates for a day / tick named in `Physics/Agree` (the other is one step along the straight, Nine's `aDay`); neither is chosen there and neither is chosen here.
- Nothing from the old map is imported. Its rules of the same shape are CITED only as shapes (see "What it resembles").
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.WireSteps

open Physics.E8.Storeys Matrix Physics.Tick Physics.E8 Physics.Stack
open Physics.Tick.FrameHolds (wireV wireForm wire wire_eq wires_frame four_smul_eq wire_inj
  wire_sum two_sub_pair_nonneg)

/-! ## 0. The wire amounts are additive -/

theorem wire_add (k : Fin 8) (a b : Fin 8 → ℤ) : wire k (a + b) = wire k a + wire k b :=
  Physics.Tick.FrameHolds.pair_add_left a b (wireV k)

theorem wire_smul (k : Fin 8) (m : ℤ) (a : Fin 8 → ℤ) : wire k (m • a) = m * wire k a :=
  Physics.Stack.Nine.pair_smul_left m a (wireV k)

theorem wire_neg (k : Fin 8) (a : Fin 8 → ℤ) : wire k (-a) = - wire k a := by
  have := wire_smul k (-1) a
  simpa using this

/-! ## 1. The lattice of shifts, and a wire -/

/-- **The lattice of shifts**: the whole sums of roots (the group the 240 roots generate). -/
def Lat : AddSubgroup (Fin 8 → ℤ) := AddSubgroup.closure (roots E8)

/-- **The whole sums of roots are all integer vectors in node coordinates** (the eight simple roots
are roots and are a basis). -/
theorem lat_top : Lat = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ j, v j • (Pi.single j 1 : Fin 8 → ℤ) := Physics.E8.TwoNodeStorey.root_eight_directions v
  rw [hv]
  refine AddSubgroup.sum_mem _ (fun j _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _)
  exact Physics.E8.Roof.node_isRoot j

/-- A point written in doubled coordinates: `x` stands for `x / 2` in node coordinates. It is a
lattice point (a whole sum of roots) when twice some whole sum of roots equals `x`. -/
def OnLat (x : Fin 8 → ℤ) : Prop := ∃ y ∈ Lat, x = (2 : ℤ) • y

theorem onLat_iff (x : Fin 8 → ℤ) : OnLat x ↔ ∀ j, 2 ∣ x j := by
  constructor
  · rintro ⟨y, -, rfl⟩ j
    exact ⟨y j, by simp⟩
  · intro h
    refine ⟨fun j => x j / 2, ?_, ?_⟩
    · rw [lat_top]; exact AddSubgroup.mem_top _
    · funext j
      have := h j
      simp only [Pi.smul_apply, smul_eq_mul]
      omega

/-- Every doubled wire has an odd entry (so half of it is not integral). -/
theorem wire_odd_entry : ∀ i : Fin 8, ∃ j : Fin 8, wireV i j % 2 = 1 := by decide +kernel

/-- **A single wire is not in the lattice of shifts** (`w_i = wireV i / 2`). -/
theorem wire_not_on_lat (i : Fin 8) : ¬ OnLat (wireV i) := by
  intro h
  rw [onLat_iff] at h
  obtain ⟨j, hj⟩ := wire_odd_entry i
  have := h j
  omega

/-- **The whole multiples of a wire that are in the lattice of shifts are the even ones.** -/
theorem single_wire_lat (i : Fin 8) (k : ℤ) : OnLat (k • wireV i) ↔ 2 ∣ k := by
  rw [onLat_iff]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := wire_odd_entry i
    have := h j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · omega
    · exfalso
      have h1 : (k * wireV i j) % 2 = 1 := by rw [Int.mul_emod, hk, hj]; norm_num
      omega
  · intro hk j
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Dvd.dvd.mul_right hk _

/-- A number of root shifts: `Shifts n y` says `y` is a sum of `n` roots. -/
def Shifts : ℕ → (Fin 8 → ℤ) → Prop
  | 0, y => y = 0
  | n + 1, y => ∃ r : Fin 8 → ℤ, IsRoot E8 r ∧ Shifts n (y - r)

theorem shifts_one_iff (y : Fin 8 → ℤ) : Shifts 1 y ↔ IsRoot E8 y := by
  constructor
  · rintro ⟨r, hr, h⟩
    have h' : y - r = 0 := h
    rwa [sub_eq_zero.1 h']
  · intro hy
    exact ⟨y, hy, show y - y = 0 from sub_self y⟩

theorem pair_zero_r (r : Fin 8 → ℤ) : Physics.E8.Roof.pair r 0 = 0 := by simp [Physics.E8.Roof.pair]

theorem pair_add_r (a b c : Fin 8 → ℤ) : Physics.E8.Roof.pair c (a + b) = Physics.E8.Roof.pair c a + Physics.E8.Roof.pair c b := by
  rw [Physics.Stack.Nine.pair_comm, Physics.Tick.FrameHolds.pair_add_left, Physics.Stack.Nine.pair_comm a, Physics.Stack.Nine.pair_comm b]

/-- A root pairs with a sum of `m` roots to at most `2 m`. -/
theorem shifts_cross {m : ℕ} {y : Fin 8 → ℤ} (h : Shifts m y) {r : Fin 8 → ℤ} (hr : IsRoot E8 r) :
    Physics.E8.Roof.pair r y ≤ 2 * (m : ℤ) := by
  induction m generalizing y with
  | zero =>
    have h0 : y = 0 := h
    subst h0
    rw [pair_zero_r]; simp
  | succ m ih =>
    obtain ⟨s, hs, h'⟩ := h
    have e : y = s + (y - s) := by abel
    have := ih h'
    have h2 := two_sub_pair_nonneg hr hs
    rw [e, pair_add_r]
    push_cast
    nlinarith

/-- **A sum of `m` roots has square at most `2 m^2`.** -/
theorem shifts_norm_le {m : ℕ} {y : Fin 8 → ℤ} (h : Shifts m y) :
    Physics.E8.Roof.pair y y ≤ 2 * (m : ℤ) ^ 2 := by
  induction m generalizing y with
  | zero =>
    have h0 : y = 0 := h
    subst h0
    rw [pair_zero_r]; simp
  | succ m ih =>
    obtain ⟨s, hs, h'⟩ := h
    have e : y = s + (y - s) := by abel
    have h1 := ih h'
    have h2 := shifts_cross h' hs
    have h3 := Physics.Stack.Nine.root_norm_two s hs
    rw [e, Physics.Tick.FrameHolds.pair_add_left, pair_add_r, pair_add_r, h3, Physics.Stack.Nine.pair_comm (y - s) s]
    push_cast
    nlinarith

/-- The 112 roots `+-w_i +-w_j`, written in node coordinates (`s = 1` or `-1`): half of
`wireV i + s wireV j`. -/
def rp (i j : Fin 8) (s : ℤ) : Fin 8 → ℤ := fun m => (wireV i m + s * wireV j m) / 2

theorem rp_norm : ∀ i j : Fin 8, i ≠ j →
    Physics.E8.Roof.pair (rp i j 1) (rp i j 1) = 2 ∧ Physics.E8.Roof.pair (rp i j (-1)) (rp i j (-1)) = 2 := by
  decide +kernel

/-- **`+-w_i +-w_j` is a root, for every ordered pair of different wires** (56 pairs). -/
theorem rp_root (i j : Fin 8) (h : i ≠ j) : IsRoot E8 (rp i j 1) ∧ IsRoot E8 (rp i j (-1)) :=
  ⟨(Physics.Stack.Nine.root_iff_norm_two _).2 (rp_norm i j h).1, (Physics.Stack.Nine.root_iff_norm_two _).2 (rp_norm i j h).2⟩

/-- `(w_i + w_j) + (w_i - w_j) = 2 w_i`, in doubled node coordinates `wireV i`. -/
theorem rp_sum : ∀ i j : Fin 8, i ≠ j → rp i j 1 + rp i j (-1) = wireV i := by decide +kernel

/-- Which wires a root of the form `rp` moves (doubled amounts): `+2` on `i`, `+-2` on `j`. -/
theorem rp_wires : ∀ i j : Fin 8, i ≠ j → ∀ k : Fin 8,
    wire k (rp i j 1) = (if k = i then 2 else 0) + (if k = j then 2 else 0) ∧
    wire k (rp i j (-1)) = (if k = i then 2 else 0) - (if k = j then 2 else 0) := by
  decide +kernel

/-- **Twice a wire is a sum of two roots**, `2 w_i = (w_i + w_j) + (w_i - w_j)`. -/
theorem double_wire (i j : Fin 8) (h : i ≠ j) :
    ∃ r s : Fin 8 → ℤ, IsRoot E8 r ∧ IsRoot E8 s ∧ wireV i = r + s :=
  ⟨rp i j 1, rp i j (-1), (rp_root i j h).1, (rp_root i j h).2, (rp_sum i j h).symm⟩

theorem succ_ne : ∀ i : Fin 8, i ≠ i + 1 := by decide

theorem shifts_two_wire (i : Fin 8) : Shifts 2 (wireV i) := by
  obtain ⟨r, s, hr, hs, e⟩ := double_wire i (i + 1) (succ_ne i)
  refine ⟨r, hr, ?_⟩
  rw [shifts_one_iff, e]
  simpa using hs

theorem wire_sq : ∀ i : Fin 8, Physics.E8.Roof.pair (wireV i) (wireV i) = 4 := by
  intro i
  have := wires_frame i i
  simpa using this

/-- **Twice a wire takes two root shifts and no fewer.** -/
theorem wire_needs_two (i : Fin 8) (m : ℕ) (h : Shifts m (wireV i)) : 2 ≤ m := by
  by_contra hm
  have h1 := shifts_norm_le h
  rw [wire_sq] at h1
  have : m = 0 ∨ m = 1 := by omega
  rcases this with rfl | rfl <;> norm_num at h1

/-! ## 2. Which combinations of wires are in the lattice -/

theorem wire_parity (v : Fin 8 → ℤ) (k : Fin 8) : wire k v % 2 = v 0 % 2 := by
  rw [wire_eq]
  fin_cases k <;> simp [dotProduct, Fin.sum_univ_eight, wireForm] <;> omega

/-- The shape of the doubled amounts of a lattice point: one parity, and a sum divisible by 4. -/
def AmountShape (a : Fin 8 → ℤ) : Prop := (∀ k, a k % 2 = a 0 % 2) ∧ (∑ k, a k) % 4 = 0

/-- **Every lattice point has doubled wire amounts of one parity with sum a multiple of 4.** -/
theorem amounts_of_point (v : Fin 8 → ℤ) : AmountShape (fun k => wire k v) := by
  refine ⟨fun k => ?_, ?_⟩
  · show wire k v % 2 = wire 0 v % 2
    rw [wire_parity, wire_parity]
  · show (∑ k, wire k v) % 4 = 0
    rw [wire_sum]; omega

/-- **Conversely: any eight whole numbers of one parity, summing to a multiple of 4, are the doubled
wire amounts of one lattice point** (`a` all even: `c = a / 2` whole with even sum; `a` all odd: `c`
half-odd with even sum). -/
theorem point_of_amounts (a : Fin 8 → ℤ) (h : AmountShape a) :
    ∃ v : Fin 8 → ℤ, ∀ k, wire k v = a k := by
  obtain ⟨hp, hs⟩ := h
  simp only [Fin.sum_univ_eight] at hs
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hp 6
  have h7 := hp 7
  refine ⟨fun j => (∑ k, a k * wireV k j) / 4, fun k => ?_⟩
  rw [wire_eq]
  fin_cases k <;> simp [dotProduct, Fin.sum_univ_eight, wireForm, wireV] <;> omega

/-- **The lattice, seen on the wires, is the union of two kinds**: all eight doubled amounts even or
all eight odd. -/
theorem parity_split (v : Fin 8 → ℤ) :
    (∀ k, 2 ∣ wire k v) ∨ (∀ k, ¬ 2 ∣ wire k v) := by
  rcases Int.emod_two_eq_zero_or_one (v 0) with h | h
  · left; intro k; have := wire_parity v k; omega
  · right; intro k; have := wire_parity v k; omega

/-- **A lattice point with amounts on one wire only has that doubled amount a multiple of 4**
(so a whole step on it is even: the smallest step on one wire is two). -/
theorem single_amount_four (v : Fin 8 → ℤ) (i : Fin 8) (h : ∀ k, k ≠ i → wire k v = 0) :
    4 ∣ wire i v := by
  have hs : ∑ k, wire k v = wire i v :=
    Finset.sum_eq_single i (fun k _ hk => h k hk) (fun hi => absurd (Finset.mem_univ i) hi)
  have := wire_sum v
  rw [hs] at this
  exact ⟨_, this⟩

/-- The shape of the doubled amounts a root moves: two wires by `+-2`, or all eight by `+-1`. -/
abbrev PairShape (a : Fin 8 → ℤ) : Prop :=
  (∃ i j : Fin 8, i ≠ j ∧ (a i = 2 ∨ a i = -2) ∧ (a j = 2 ∨ a j = -2) ∧
    ∀ k, k ≠ i → k ≠ j → a k = 0) ∨ (∀ k, a k = 1 ∨ a k = -1)

/-- **Every root moves exactly two wires (by 2 in the doubled amount) or all eight (by 1)**:
checked on the 240 roots of the certified list. -/
theorem root_shape_list : ∀ r ∈ rootList (k := 8) P8, PairShape (fun k => wire k r) := by
  decide +kernel

theorem root_shape {r : Fin 8 → ℤ} (hr : IsRoot E8 r) : PairShape (fun k => wire k r) :=
  root_shape_list r (cert8.mem_rootList.1 hr)

/-- The number of wires a root moves is 2 or 8, never 1 (240 roots checked). -/
theorem root_wire_count_list : ∀ r ∈ rootList (k := 8) P8,
    (Finset.univ.filter (fun k : Fin 8 => wire k r ≠ 0)).card = 2 ∨
    (Finset.univ.filter (fun k : Fin 8 => wire k r ≠ 0)).card = 8 := by
  decide +kernel

theorem root_wire_count {r : Fin 8 → ℤ} (hr : IsRoot E8 r) :
    (Finset.univ.filter (fun k : Fin 8 => wire k r ≠ 0)).card = 2 ∨
    (Finset.univ.filter (fun k : Fin 8 => wire k r ≠ 0)).card = 8 :=
  root_wire_count_list r (cert8.mem_rootList.1 hr)

/-- **112 roots move two wires, 128 move all eight** (counts on the certified list of 240). -/
theorem root_counts :
    (rootList (k := 8) P8).length = 240 ∧
    (rootList (k := 8) P8).countP (fun r => decide (∀ k : Fin 8, wire k r = 1 ∨ wire k r = -1))
      = 128 ∧
    (rootList (k := 8) P8).countP (fun r => decide (∀ k : Fin 8, wire k r = 1 ∨ wire k r = -1))
      + 112 = 240 ∧
    (rootList (k := 8) P8).countP (fun r => decide (∃ i j : Fin 8, i ≠ j ∧
      (wire i r = 2 ∨ wire i r = -2) ∧ (wire j r = 2 ∨ wire j r = -2) ∧
      ∀ k, k ≠ i → k ≠ j → wire k r = 0)) = 112 := by
  decide +kernel

/-- Re-export of `SpaceTwo.neighbours_card`: from a point `v` the shifts by roots reach 240
different points. -/
theorem neighbours_240 (v : Fin 8 → ℤ) :
    ((fun r => v + r) '' roots E8).ncard = 240 := Physics.E8.TwoNodeStorey.neighbours_card v

/-- A shift by `r` changes the wire amounts of a point by those of `r`. -/
theorem wire_shift (k : Fin 8) (v r : Fin 8 → ℤ) : wire k (v + r) = wire k v + wire k r :=
  wire_add k v r

/-! ## 3. One four of wires -/

/-- The roots that use only the four's wires (wires 0 to 3): amounts nought on wires 4 to 7. -/
def FourRoots : Set (Fin 8 → ℤ) := {r | IsRoot E8 r ∧ ∀ k : Fin 8, 4 ≤ (k : ℕ) → wire k r = 0}

theorem four_roots_list : ∀ r ∈ rootList (k := 8) P8,
    ((r 0 = 0 ∧ r 5 = 0 ∧ r 6 = 0 ∧ r 7 = 0) ↔ (∀ k : Fin 8, 4 ≤ (k : ℕ) → wire k r = 0)) := by
  decide +kernel

/-- **The roots on the four's wires are `Space.First4`**, the D4 of nodes 2 to 5. -/
theorem four_roots_are_First4 : FourRoots = Physics.E8.FirstFiveStoreys.First4 := by
  ext r
  constructor
  · rintro ⟨hr, hz⟩
    exact ⟨hr, ((four_roots_list r (cert8.mem_rootList.1 hr)).2 hz)⟩
  · rintro ⟨hr, hz⟩
    exact ⟨hr, ((four_roots_list r (cert8.mem_rootList.1 hr)).1 hz)⟩

theorem four_roots_count :
    (rootList (k := 8) P8).countP
      (fun r => decide (∀ k : Fin 8, 4 ≤ (k : ℕ) → wire k r = 0)) = 24 := by
  decide +kernel

theorem four_roots_ncard : FourRoots.ncard = 24 := by
  rw [four_roots_are_First4]; exact Physics.E8.FirstFiveStoreys.first4_card

/-- The lattice points on the four's four-dimensional part (amounts nought on wires 4 to 7). -/
def Four4 : AddSubgroup (Fin 8 → ℤ) where
  carrier := {v | ∀ k : Fin 8, 4 ≤ (k : ℕ) → wire k v = 0}
  zero_mem' := fun k _ => by
    have := wire_smul k 0 (0 : Fin 8 → ℤ)
    simpa using this
  add_mem' := fun {a b} ha hb k hk => by rw [wire_add, ha k hk, hb k hk]; rfl
  neg_mem' := fun {a} ha k hk => by rw [wire_neg, ha k hk]; rfl

def rD1 : Fin 8 → ℤ := ![0, 0, -1, 0, 0, 0, 0, 0]
def rD2 : Fin 8 → ℤ := ![0, 0, 0, -1, 0, 0, 0, 0]
def rD3 : Fin 8 → ℤ := ![0, 0, 0, 0, -1, 0, 0, 0]
def rD4 : Fin 8 → ℤ := ![0, 1, 1, 2, 1, 0, 0, 0]

theorem rD_norm : Physics.E8.Roof.pair rD1 rD1 = 2 ∧ Physics.E8.Roof.pair rD2 rD2 = 2 ∧ Physics.E8.Roof.pair rD3 rD3 = 2 ∧
    Physics.E8.Roof.pair rD4 rD4 = 2 := by decide +kernel

theorem rD1_w : ∀ k, wire k rD1 = ![2, -2, 0, 0, 0, 0, 0, 0] k := by decide +kernel
theorem rD2_w : ∀ k, wire k rD2 = ![0, 2, -2, 0, 0, 0, 0, 0] k := by decide +kernel
theorem rD3_w : ∀ k, wire k rD3 = ![0, 0, 2, -2, 0, 0, 0, 0] k := by decide +kernel
theorem rD4_w : ∀ k, wire k rD4 = ![0, 0, 2, 2, 0, 0, 0, 0] k := by decide +kernel

theorem rD_mem : rD1 ∈ FourRoots ∧ rD2 ∈ FourRoots ∧ rD3 ∈ FourRoots ∧ rD4 ∈ FourRoots := by
  obtain ⟨n1, n2, n3, n4⟩ := rD_norm
  refine ⟨⟨(Physics.Stack.Nine.root_iff_norm_two _).2 n1, fun k hk => ?_⟩, ⟨(Physics.Stack.Nine.root_iff_norm_two _).2 n2,
    fun k hk => ?_⟩, ⟨(Physics.Stack.Nine.root_iff_norm_two _).2 n3, fun k hk => ?_⟩,
    ⟨(Physics.Stack.Nine.root_iff_norm_two _).2 n4, fun k hk => ?_⟩⟩
  · rw [rD1_w]; fin_cases k <;> simp_all
  · rw [rD2_w]; fin_cases k <;> simp_all
  · rw [rD3_w]; fin_cases k <;> simp_all
  · rw [rD4_w]; fin_cases k <;> simp_all

/-- **The shifts that use only one four's roots reach exactly the lattice points on the four's four
dimensional part**: in the four's own numbers `c = a / 2`, the whole `c` in `Z^4` with even sum (the
D4 net; its 24 nearest neighbours are the 24 roots). -/
theorem four_lattice : AddSubgroup.closure FourRoots = Four4 := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    intro r hr
    exact hr.2
  · intro v hv
    have hz : ∀ k : Fin 8, 4 ≤ (k : ℕ) → wire k v = 0 := hv
    have p0 := wire_parity v 0
    have p1 := wire_parity v 1
    have p2 := wire_parity v 2
    have p3 := wire_parity v 3
    have p4 := wire_parity v 4
    have z4 := hz 4 (by decide)
    have z5 := hz 5 (by decide)
    have z6 := hz 6 (by decide)
    have z7 := hz 7 (by decide)
    have hs := wire_sum v
    simp only [Fin.sum_univ_eight] at hs
    obtain ⟨m1, m2, m3, m4⟩ := rD_mem
    set x1 : ℤ := wire 0 v / 2 with hx1
    set x2 : ℤ := (wire 0 v + wire 1 v) / 2 with hx2
    set x3 : ℤ := (wire 0 v + wire 1 v + wire 2 v - wire 3 v) / 4 with hx3
    set x4 : ℤ := (wire 0 v + wire 1 v + wire 2 v + wire 3 v) / 4 with hx4
    have key : v = x1 • rD1 + x2 • rD2 + x3 • rD3 + x4 • rD4 := by
      apply wire_inj
      intro k
      simp only [wire_add, wire_smul, rD1_w, rD2_w, rD3_w, rD4_w]
      fin_cases k <;> simp <;> omega
    rw [key]
    refine AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by assumption)) _

/-! ## 4. The four alike directions of one four, on the clean objects -/

/-- Half the four's doubled wires added, in node coordinates (`2 dA` is the sum of the four doubled
wires). Restated from `Bridge/FourAlikeNet.dA` (not imported). -/
def dA : Fin 8 → ℤ := ![0, 2, 1, 2, 1, 0, 0, 0]

theorem dA_def : (2 : ℤ) • dA = wireV 0 + wireV 1 + wireV 2 + wireV 3 := by decide +kernel

/-- The four alike vectors: twice the doubled wire less `dA` (`4 (w_i - mean of the four)`), whole
and in the lattice. Restated from `Bridge/FourAlikeNet.aA`. -/
def aA (i : Fin 4) : Fin 8 → ℤ := (2 : ℤ) • wireV (Fin.castLE (by norm_num) i) - dA

theorem aA_sum : aA 0 + aA 1 + aA 2 + aA 3 = 0 := by decide +kernel

/-- **Four alike**: each of square 12, any two pairing to -4 (cosine -1/3). -/
theorem aA_gram : ∀ i j : Fin 4,
    Physics.E8.Roof.pair (aA i) (aA j) = if i = j then 12 else -4 := by decide +kernel

/-- Each `aA i` is a whole sum of roots (an integer vector). -/
theorem aA_in_lat (i : Fin 4) : aA i ∈ Lat := by
  rw [lat_top]; exact AddSubgroup.mem_top _

/-- **Its amounts on the wires** (doubled): 6 on its own wire, -2 on the other three of the four,
nought elsewhere; that is `c = (3, -1, -1, -1)`: three times its own wire less the other three. -/
theorem aA_wires : ∀ (i : Fin 4) (k : Fin 8),
    wire k (aA i) = if (k : ℕ) < 4 then (if (k : ℕ) = (i : ℕ) then 6 else -2) else 0 := by
  decide +kernel

/-- **Each `aA i` is a sum of three roots**: `(w_i - w_j) + (w_i - w_k) + (w_i - w_l)`. -/
theorem aA_three : ∀ i : Fin 4, ∃ r s t : Fin 8 → ℤ, IsRoot E8 r ∧ IsRoot E8 s ∧ IsRoot E8 t ∧
    aA i = r + s + t := by
  have h : ∀ i : Fin 4,
      Physics.E8.Roof.pair (rp (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) (i + 1)) (-1))
        (rp (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) (i + 1)) (-1)) = 2 ∧
      Physics.E8.Roof.pair (rp (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) (i + 2)) (-1))
        (rp (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) (i + 2)) (-1)) = 2 ∧
      Physics.E8.Roof.pair (rp (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) (i + 3)) (-1))
        (rp (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) (i + 3)) (-1)) = 2 ∧
      aA i = rp (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) (i + 1)) (-1) +
        rp (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) (i + 2)) (-1) +
        rp (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) (i + 3)) (-1) := by
    decide +kernel
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := h i
  exact ⟨_, _, _, (Physics.Stack.Nine.root_iff_norm_two _).2 h1, (Physics.Stack.Nine.root_iff_norm_two _).2 h2,
    (Physics.Stack.Nine.root_iff_norm_two _).2 h3, h4⟩

theorem aA_shifts_three (i : Fin 4) : Shifts 3 (aA i) := by
  obtain ⟨r, s, t, hr, hs, ht, e⟩ := aA_three i
  refine ⟨r, hr, s, hs, ?_⟩
  rw [shifts_one_iff]
  have : aA i - r - s = t := by rw [e]; abel
  rw [this]; exact ht

/-- **No fewer than three root shifts reach an `aA i`**: its square is 12, and a sum of `m` roots has
square at most `2 m^2` (8 for `m = 2`). -/
theorem aA_needs_three (i : Fin 4) (m : ℕ) (h : Shifts m (aA i)) : 3 ≤ m := by
  by_contra hm
  have h1 := shifts_norm_le h
  have h2 := aA_gram i i
  simp only [if_true] at h2
  rw [h2] at h1
  have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num at h1

#print axioms lat_top
#print axioms wire_needs_two
#print axioms point_of_amounts
#print axioms root_counts
#print axioms four_lattice
#print axioms aA_needs_three

end Physics.SpaceTime.WireSteps
