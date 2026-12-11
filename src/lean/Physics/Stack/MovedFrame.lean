import Physics.Tick.HopAndDay

/-!
# A place is a moved frame

**Records:** CRY-185
**Shows:**
- `moved_eq_shift`, `moved_image`: for a shift vector `β`, `moved β α = ofPair α (pair α β)` is exactly `Nine.shiftBy β` of `ofPair α 0`, and the set of the 240 `moved β α` is exactly the image of frame nought under `shiftBy β`.
- `mirror_moved`, `moved_mirror_closed`: the mirror of E9 in `moved β a` sends `moved β b` to `moved β (b - pair b a • a)`, and `b - pair b a • a` is a root of E8 for roots `a`, `b` (`reflect_root`): so a moved frame is closed under its own mirrors, for EVERY `β`, `a`, `b`.
- `moved_eq_iff`, `agree_set`, `moved_frames_differ`, `root_not_perp`: `moved β α = moved β' α` exactly when `pair α (β - β') = 0`, so two moved frames agree on exactly the roots at right angles to `β - β'`; and for `β ≠ β'` some root is not at right angles to `β - β'` (the simple roots span: `E8inv * E8 = 1`), so the.
- The tables for a hop. `step_table` (computed by `decide +kernel` over the 240 roots, for each of the eight steps `emb (±1, ±1, ±1)` as a shift vector): the roots by their pairing with the step `e`: 2 at `-3`, 27 at `-2`, 54 at `-1`, 74 at `0`, 54 at `+1`, 27 at `+2`, 2 at `+3` (two at `+3` and two at `-3`, not one.
- `orbit_wOf`, `orbit_ofPair`, `orbit_frames`, `orbit_point_or_line`, `stepG_counts`: the orbit of a nine-vector under the shifts reached by sums of the eight steps (`HopAndDay.Reached`) never leaves its E8 part: only the frame number moves.
**Does not show:**
- Any count on a place, any field, any dynamics, any amount at a place; that a frame holds anything; that a place is a moved frame (that is the reading); why the eight steps (HopAndDay item 7: the nine mirrors do not single them out); that a day is a tick; fair shares; a light cone or a sign for time (the form measures.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.MovedFrame

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
  Physics.Tick.HopAndDay

/-! ## Item 1: the moved frame is the image of frame nought -/

/-- **Put in (a reading, CRY-129; tower status: our reading).** The moved frame for the shift
vector `β`: root `α` at the frame number `pair α β`. -/
def moved (β α : Fin 8 → ℤ) : Fin 9 → ℤ := ofPair α (pair α β)

theorem moved_eq_shift (β α : Fin 8 → ℤ) : moved β α = shiftBy β (ofPair α 0) := by
  rw [shiftBy_ofPair, zero_add]; rfl

theorem moved_image (β : Fin 8 → ℤ) :
    (fun α => moved β α) '' roots E8 = shiftBy β '' frame 0 := by
  rw [frame_eq_image, Set.image_image]
  exact Set.image_congr (fun α _ => moved_eq_shift β α)

theorem moved_isRoot9 (β α : Fin 8 → ℤ) (hα : IsRoot E8 α) : IsRoot9 (moved β α) :=
  (root9_iff _).2 (by unfold moved; rw [wOf_ofPair]; exact hα)

/-! ## Item 2: closed under its own mirrors; the flat frame is not -/

theorem pair_zero_right (α : Fin 8 → ℤ) : pair α 0 = 0 := by simp [pair]

theorem mirror_moved (β a b : Fin 8 → ℤ) :
    mirrorR (moved β a) (moved β b) = moved β (b - pair b a • a) := by
  unfold moved
  rw [mirror_ofPair]
  have : pair (b - pair b a • a) β = pair b β - pair b a * pair a β := by
    rw [pair_sub_left, pair_smul_left]
  rw [this]

theorem reflect_root (a b : Fin 8 → ℤ) (ha : IsRoot E8 a) (hb : IsRoot E8 b) :
    IsRoot E8 (b - pair b a • a) := by
  have ha2 := root_norm_two a ha
  have hb2 := root_norm_two b hb
  apply norm_two_root
  have : pair (b - pair b a • a) (b - pair b a • a) =
      pair b b - 2 * pair b a * pair b a + pair b a * pair b a * pair a a := by
    simp only [pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right, pair_comm a b]
    ring
  rw [this, ha2, hb2]; ring

/-- **A moved frame is closed under its own mirrors.** For every shift vector `β` and roots `a`,
`b`: the mirror of E9 in `moved β a` carries `moved β b` to `moved β c` for a root `c` of E8. -/
theorem moved_mirror_closed (β a b : Fin 8 → ℤ) (ha : IsRoot E8 a) (hb : IsRoot E8 b) :
    ∃ c, IsRoot E8 c ∧ mirrorR (moved β a) (moved β b) = moved β c :=
  ⟨_, reflect_root a b ha hb, mirror_moved β a b⟩

theorem rOne_root : IsRoot E8 rOne := norm_two_root _ (by decide +kernel)

/-- **The flat frame at number one is not closed under its own mirrors** (one instance): the mirror
in `ofPair a 1` sends `ofPair b 1` to frame 2, which is no member `ofPair c 1`. -/
theorem flat_not_closed :
    ∃ a b : Fin 8 → ℤ, IsRoot E8 a ∧ IsRoot E8 b ∧
      ∀ c : Fin 8 → ℤ, mirrorR (ofPair a 1) (ofPair b 1) ≠ ofPair c 1 := by
  obtain ⟨-, r2, p, -⟩ := step_two_roots 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  refine ⟨rOne, hlf 1 1 1 - rOne, rOne_root, r2, fun c h => ?_⟩
  have p' : pair (hlf 1 1 1 - rOne) rOne = -1 := by rw [pair_comm]; exact p
  rw [hop_day _ _ _ p'] at h
  have := (ofPair_inj h).2
  omega

/-! ## Item 3: two moved frames agree on the roots at right angles to the difference -/

theorem moved_eq_iff (β β' α : Fin 8 → ℤ) : moved β α = moved β' α ↔ pair α (β - β') = 0 := by
  unfold moved
  rw [pair_sub_right]
  constructor
  · intro h
    have := (ofPair_inj h).2
    omega
  · intro h
    have : pair α β = pair α β' := by omega
    rw [this]

theorem agree_set (β β' : Fin 8 → ℤ) :
    {α | IsRoot E8 α ∧ moved β α = moved β' α} = {α | IsRoot E8 α ∧ pair α (β - β') = 0} :=
  Set.ext fun α => and_congr_right fun _ => moved_eq_iff β β' α

theorem simple_isRoot (i : Fin 8) : IsRoot E8 (Pi.single i 1) :=
  norm_two_root _ (pair_single_single i)

/-- A vector of E8's lattice that is not nought is not at right angles to every root. -/
theorem root_not_perp (d : Fin 8 → ℤ) (hd : d ≠ 0) : ∃ α, IsRoot E8 α ∧ pair α d ≠ 0 := by
  by_contra h
  push_neg at h
  apply hd
  have h0 : E8 *ᵥ d = 0 := by
    funext i
    have := h (Pi.single i 1) (simple_isRoot i)
    rw [pair_single_left] at this
    simpa using this
  calc d = (E8inv * E8) *ᵥ d := by rw [E8inv_mul, one_mulVec]
    _ = E8inv *ᵥ (E8 *ᵥ d) := by rw [mulVec_mulVec]
    _ = 0 := by rw [h0, mulVec_zero]

/-- Different shifts give different moved frames, already on the roots: some root has different
frame numbers. -/
theorem moved_ne (β β' : Fin 8 → ℤ) (h : β ≠ β') :
    ∃ α, IsRoot E8 α ∧ moved β α ≠ moved β' α := by
  obtain ⟨α, hα, hne⟩ := root_not_perp (β - β') (sub_ne_zero.2 h)
  exact ⟨α, hα, fun he => hne ((moved_eq_iff β β' α).1 he)⟩

/-- Different shifts give different moved frames as sets of nine-vectors. -/
theorem moved_frames_differ (β β' : Fin 8 → ℤ) (h : β ≠ β') :
    (fun α => moved β α) '' roots E8 ≠ (fun α => moved β' α) '' roots E8 := by
  intro heq
  obtain ⟨α, hα, hne⟩ := moved_ne β β' h
  have hmem : moved β α ∈ (fun α => moved β' α) '' roots E8 := by
    rw [← heq]; exact ⟨α, hα, rfl⟩
  obtain ⟨γ, -, hγ⟩ := hmem
  have h1 : γ = α := by
    have := congrArg wOf hγ
    unfold moved at this
    rw [wOf_ofPair, wOf_ofPair] at this
    exact this
  subst h1
  exact hne hγ.symm

/-! ## Item 4: the tables for a hop -/

/-- The number of E8's 240 roots whose pairing with `w` is `j` (counted in the certified list). -/
def cnt (w : Fin 8 → ℤ) (j : ℤ) : ℕ :=
  ((rootList (k := 8) P8).filter fun v => decide (pair v w = j)).length

theorem ncard_pair (w : Fin 8 → ℤ) (j : ℤ) :
    {v | IsRoot E8 v ∧ pair v w = j}.ncard = cnt w j :=
  cert8.ncard_filter (fun v => pair v w = j)

/-- The eight sign choices `(±1, ±1, ±1)`, as a list. -/
def signs : List (ℤ × ℤ × ℤ) :=
  [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1), (-1, 1, 1), (-1, 1, -1), (-1, -1, 1),
    (-1, -1, -1)]

theorem mem_signs {p : ℤ × ℤ × ℤ} (hp : p ∈ stepSet) : p ∈ signs := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨x, y, z⟩ := p
  simp only at h1 h2 h3
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    simp [signs]

/-- **The table for a hop** (finite check, `decide +kernel`: eight steps times seven values over the
list of 240 roots). -/
theorem step_table : ∀ s ∈ signs,
    cnt (emb s) (-3) = 2 ∧ cnt (emb s) (-2) = 27 ∧ cnt (emb s) (-1) = 54 ∧ cnt (emb s) 0 = 74 ∧
    cnt (emb s) 1 = 54 ∧ cnt (emb s) 2 = 27 ∧ cnt (emb s) 3 = 2 := by
  decide +kernel

theorem step_bound : ∀ s ∈ signs, ∀ v ∈ rootList (k := 8) P8,
    -3 ≤ pair v (emb s) ∧ pair v (emb s) ≤ 3 := by
  decide +kernel

/-- The table, as counts of roots of E8, for each of the eight steps as a shift vector. -/
theorem step_table_ncard (p : ℤ × ℤ × ℤ) (hp : p ∈ stepSet) :
    {v | IsRoot E8 v ∧ pair v (emb p) = -3}.ncard = 2 ∧
    {v | IsRoot E8 v ∧ pair v (emb p) = -2}.ncard = 27 ∧
    {v | IsRoot E8 v ∧ pair v (emb p) = -1}.ncard = 54 ∧
    {v | IsRoot E8 v ∧ pair v (emb p) = 0}.ncard = 74 ∧
    {v | IsRoot E8 v ∧ pair v (emb p) = 1}.ncard = 54 ∧
    {v | IsRoot E8 v ∧ pair v (emb p) = 2}.ncard = 27 ∧
    {v | IsRoot E8 v ∧ pair v (emb p) = 3}.ncard = 2 := by
  simp only [ncard_pair]
  exact step_table p (mem_signs hp)

/-- No root of E8 pairs with a step beyond `±3` (so the seven values above, adding to 240, are all). -/
theorem step_bound' (p : ℤ × ℤ × ℤ) (hp : p ∈ stepSet) (v : Fin 8 → ℤ) (hv : IsRoot E8 v) :
    -3 ≤ pair v (emb p) ∧ pair v (emb p) ≤ 3 :=
  step_bound p (mem_signs hp) v (cert8.mem_rootList.1 hv)

theorem moved_add_eq_iff (β e α : Fin 8 → ℤ) :
    moved β α = moved (β + e) α ↔ pair α e = 0 := by
  rw [moved_eq_iff]
  have : β - (β + e) = 0 - e := by abel
  rw [this, pair_sub_right, pair_zero_right]
  omega

/-- **A place shares exactly 74 roots with each of its eight neighbours.** -/
theorem neighbour_74 (β : Fin 8 → ℤ) (p : ℤ × ℤ × ℤ) (hp : p ∈ stepSet) :
    {α | IsRoot E8 α ∧ moved β α = moved (β + emb p) α}.ncard = 74 := by
  have : {α | IsRoot E8 α ∧ moved β α = moved (β + emb p) α} =
      {α | IsRoot E8 α ∧ pair α (emb p) = 0} :=
    Set.ext fun α => and_congr_right fun _ => moved_add_eq_iff β (emb p) α
  rw [this, ncard_pair]
  exact (step_table p (mem_signs hp)).2.2.2.1

/-- The roots shared between places two steps and more apart, by how many coordinates of the
difference `(x, y, z)` (each in `{-2, 0, 2}`) are not nought. -/
def farCount (x y z : ℤ) : ℕ :=
  (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1) + (if z = 0 then 0 else 1)

def farValue (x y z : ℤ) : ℕ :=
  match farCount x y z with
  | 0 => 240
  | 1 => 126
  | 2 => 84
  | _ => 74

/-- **Further off** (finite check over the 27 differences with coordinates in `{-2, 0, 2}`): the
roots at right angles to `emb (x, y, z)`: 126 along an axis, 84 along a face diagonal, 74 along a
body diagonal, all 240 for the difference nought. -/
theorem far_counts : ∀ x ∈ ([-2, 0, 2] : List ℤ), ∀ y ∈ ([-2, 0, 2] : List ℤ),
    ∀ z ∈ ([-2, 0, 2] : List ℤ), cnt (emb (x, y, z)) 0 = farValue x y z := by
  decide +kernel

/-- Each such difference is a sum of exactly two steps. -/
theorem two_steps_reach (x y z : ℤ) (hx : x = -2 ∨ x = 0 ∨ x = 2) (hy : y = -2 ∨ y = 0 ∨ y = 2)
    (hz : z = -2 ∨ z = 0 ∨ z = 2) : (x, y, z) ∈ Sums 2 := by
  rw [sums_eq_cube]
  simp only [Finset.mem_coe, Cube, Finset.mem_product, mem_Ev]
  push_cast
  omega

/-- **The 26 roots at right angles to all three of `rI`, `rJ`, `rK`.** -/
theorem fixed_count :
    {v | IsRoot E8 v ∧ pair v rI = 0 ∧ pair v rJ = 0 ∧ pair v rK = 0}.ncard = 26 := by
  rw [cert8.ncard_filter (fun v => pair v rI = 0 ∧ pair v rJ = 0 ∧ pair v rK = 0)]
  decide +kernel

/-! ## Item 5: no root is carried round the net -/

/-- The shift vectors that are sums of steps: the points of `ℤ³` with one common parity. -/
def Lat : Set (ℤ × ℤ × ℤ) := {p | (p.1 - p.2.1) % 2 = 0 ∧ (p.1 - p.2.2) % 2 = 0}

theorem lat_iff_ball (p : ℤ × ℤ × ℤ) : p ∈ Lat ↔ ∃ n : ℕ, p ∈ Ball n := by
  obtain ⟨x, y, z⟩ := p
  constructor
  · intro h
    refine ⟨x.natAbs + y.natAbs + z.natAbs, ?_⟩
    rw [mem_ball_iff]
    simp only [Lat, Set.mem_setOf_eq] at h
    have hx1 := le_abs_self x
    have hx2 := neg_le_abs x
    have hy1 := le_abs_self y
    have hy2 := neg_le_abs y
    have hz1 := le_abs_self z
    have hz2 := neg_le_abs z
    have hx3 := abs_nonneg x
    have hy3 := abs_nonneg y
    have hz3 := abs_nonneg z
    push_cast
    omega
  · rintro ⟨n, hn⟩
    rw [mem_ball_iff] at hn
    simp only [Lat, Set.mem_setOf_eq]
    omega

/-- The orbit of a nine-vector under the shifts reached by sums of steps (`HopAndDay.Reached`). -/
def Orbit (v : Fin 9 → ℤ) : Set (Fin 9 → ℤ) := {u | ∃ n : ℕ, ∃ f ∈ Reached n, f v = u}

theorem pair_emb (α : Fin 8 → ℤ) (p : ℤ × ℤ × ℤ) :
    pair α (emb p) = p.1 * pair α rI + p.2.1 * pair α rJ + p.2.2 * pair α rK := by
  unfold Physics.Tick.HopAndDay.emb
  rw [pair_add_right, pair_add_right, pair_smul_right, pair_smul_right, pair_smul_right]

theorem orbit_ofPair (α : Fin 8 → ℤ) (n : ℤ) :
    Orbit (ofPair α n) = {u | ∃ p ∈ Lat, u = ofPair α (n + pair α (emb p))} := by
  ext u
  constructor
  · rintro ⟨k, f, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, (lat_iff_ball p).2 ⟨k, hp⟩, shiftBy_ofPair _ _ _⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨k, hk⟩ := (lat_iff_ball p).1 hp
    exact ⟨k, shiftBy (emb p), ⟨p, hk, rfl⟩, shiftBy_ofPair _ _ _⟩

/-- **No nine-vector leaves its E8 part under the net**: only the frame number moves. -/
theorem orbit_wOf (v u : Fin 9 → ℤ) (h : u ∈ Orbit v) : wOf u = wOf v := by
  rw [← ofPair_wOf v] at h
  rw [orbit_ofPair] at h
  obtain ⟨p, -, rfl⟩ := h
  rw [wOf_ofPair]

/-- The gcd of four whole numbers, as a natural number. -/
def gcd4 (l1 l2 l3 l4 : ℤ) : ℕ := Int.gcd (Int.gcd l1 l2 : ℤ) (Int.gcd l3 l4 : ℤ)

theorem gcd4_combo (l1 l2 l3 l4 : ℤ) :
    ∃ x1 x2 x3 x4 : ℤ, (gcd4 l1 l2 l3 l4 : ℤ) = l1 * x1 + l2 * x2 + l3 * x3 + l4 * x4 := by
  have h12 := Int.gcd_eq_gcd_ab l1 l2
  have h34 := Int.gcd_eq_gcd_ab l3 l4
  have h := Int.gcd_eq_gcd_ab (Int.gcd l1 l2 : ℤ) (Int.gcd l3 l4 : ℤ)
  refine ⟨Int.gcdA l1 l2 * Int.gcdA (Int.gcd l1 l2 : ℤ) (Int.gcd l3 l4 : ℤ),
    Int.gcdB l1 l2 * Int.gcdA (Int.gcd l1 l2 : ℤ) (Int.gcd l3 l4 : ℤ),
    Int.gcdA l3 l4 * Int.gcdB (Int.gcd l1 l2 : ℤ) (Int.gcd l3 l4 : ℤ),
    Int.gcdB l3 l4 * Int.gcdB (Int.gcd l1 l2 : ℤ) (Int.gcd l3 l4 : ℤ), ?_⟩
  unfold gcd4
  linear_combination h + Int.gcdA (Int.gcd l1 l2 : ℤ) (Int.gcd l3 l4 : ℤ) * h12 +
    Int.gcdB (Int.gcd l1 l2 : ℤ) (Int.gcd l3 l4 : ℤ) * h34

theorem gcd4_dvd (l1 l2 l3 l4 : ℤ) :
    (gcd4 l1 l2 l3 l4 : ℤ) ∣ l1 ∧ (gcd4 l1 l2 l3 l4 : ℤ) ∣ l2 ∧ (gcd4 l1 l2 l3 l4 : ℤ) ∣ l3 ∧
      (gcd4 l1 l2 l3 l4 : ℤ) ∣ l4 := by
  unfold gcd4
  have a := Int.gcd_dvd_left (a := (Int.gcd l1 l2 : ℤ)) (b := (Int.gcd l3 l4 : ℤ))
  have b := Int.gcd_dvd_right (a := (Int.gcd l1 l2 : ℤ)) (b := (Int.gcd l3 l4 : ℤ))
  refine ⟨dvd_trans a (Int.gcd_dvd_left _ _), dvd_trans a (Int.gcd_dvd_right _ _),
    dvd_trans b (Int.gcd_dvd_left _ _), dvd_trans b (Int.gcd_dvd_right _ _)⟩

theorem gcd4_eq_zero {l1 l2 l3 l4 : ℤ} (h : gcd4 l1 l2 l3 l4 = 0) :
    l1 = 0 ∧ l2 = 0 ∧ l3 = 0 ∧ l4 = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := gcd4_dvd l1 l2 l3 l4
  rw [h] at c1 c2 c3 c4
  simp only [Nat.cast_zero, zero_dvd_iff] at c1 c2 c3 c4
  exact ⟨c1, c2, c3, c4⟩

/-- The step of the frame number along the orbit of `α` under the net:
`gcd (a + b + c, 2a, 2b, 2c)`, with `a, b, c` the pairings of `α` with `rI, rJ, rK`. -/
def stepG (α : Fin 8 → ℤ) : ℕ :=
  gcd4 (pair α rI + pair α rJ + pair α rK) (2 * pair α rI) (2 * pair α rJ) (2 * pair α rK)

theorem lat_of (t u v w : ℤ) : (t + 2 * u, t + 2 * v, t + 2 * w) ∈ Lat := by
  simp only [Lat, Set.mem_setOf_eq]
  omega

/-- **The frame numbers reached.** The frame numbers on the orbit of `ofPair α n` are exactly the
`n + m` with `stepG α` dividing `m`. -/
theorem orbit_frames (α : Fin 8 → ℤ) (n m : ℤ) :
    ofPair α (n + m) ∈ Orbit (ofPair α n) ↔ (stepG α : ℤ) ∣ m := by
  rw [orbit_ofPair]
  constructor
  · rintro ⟨⟨x, y, z⟩, hp, he⟩
    have hm : m = pair α (emb (x, y, z)) := by
      have := (ofPair_inj he).2
      omega
    obtain ⟨d1, d2, d3, d4⟩ :=
      gcd4_dvd (pair α rI + pair α rJ + pair α rK) (2 * pair α rI) (2 * pair α rJ)
        (2 * pair α rK)
    unfold stepG
    rw [hm, pair_emb]
    simp only [Lat, Set.mem_setOf_eq] at hp
    obtain ⟨v', hv'⟩ : ∃ v', y = x - 2 * v' := ⟨(x - y) / 2, by omega⟩
    obtain ⟨w', hw'⟩ : ∃ w', z = x - 2 * w' := ⟨(x - z) / 2, by omega⟩
    have : x * pair α rI + y * pair α rJ + z * pair α rK =
        x * (pair α rI + pair α rJ + pair α rK) - v' * (2 * pair α rJ) - w' * (2 * pair α rK) := by
      rw [hv', hw']; ring
    simp only
    rw [this]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d3 _))
      (dvd_mul_of_dvd_right d4 _)
  · rintro ⟨k, hk⟩
    obtain ⟨x1, x2, x3, x4, hx⟩ :=
      gcd4_combo (pair α rI + pair α rJ + pair α rK) (2 * pair α rI) (2 * pair α rJ)
        (2 * pair α rK)
    unfold stepG at hk
    refine ⟨(x1 * k + 2 * (x2 * k), x1 * k + 2 * (x3 * k), x1 * k + 2 * (x4 * k)), ?_, ?_⟩
    · exact lat_of _ _ _ _
    · congr 1
      rw [pair_emb]
      simp only
      linear_combination hk + k * hx

theorem stepG_eq_zero_iff (α : Fin 8 → ℤ) :
    stepG α = 0 ↔ pair α rI = 0 ∧ pair α rJ = 0 ∧ pair α rK = 0 := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := gcd4_eq_zero h
    omega
  · rintro ⟨h1, h2, h3⟩
    unfold stepG gcd4
    rw [h1, h2, h3]
    decide

/-- **Orbit: one root or a line.** If `α` is at right angles to `rI`, `rJ`, `rK` the orbit of
`ofPair α n` is that one nine-vector; otherwise it is exactly the frame numbers `n + m` with
`stepG α ∣ m`, over the same `α`. -/
theorem orbit_point_or_line (α : Fin 8 → ℤ) (n : ℤ) :
    (stepG α = 0 → Orbit (ofPair α n) = {ofPair α n}) ∧
    (stepG α ≠ 0 → ∀ m : ℤ, ofPair α (n + m) ∈ Orbit (ofPair α n) ↔ (stepG α : ℤ) ∣ m) := by
  refine ⟨fun h => ?_, fun _ m => orbit_frames α n m⟩
  ext u
  constructor
  · intro hu
    have hw := orbit_wOf _ _ hu
    rw [wOf_ofPair] at hw
    rw [← ofPair_wOf u, hw] at hu ⊢
    have hf : frameOf u = n + (frameOf u - n) := by ring
    rw [hf] at hu
    have := (orbit_frames α n (frameOf u - n)).1 hu
    rw [h] at this
    simp only [Nat.cast_zero, zero_dvd_iff] at this
    have : frameOf u = n := by omega
    simp [this]
  · intro hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    have := (orbit_frames α n 0).2 (by rw [h]; simp)
    simpa using this

/-- Off the 26 fixed roots the orbit is infinite: a line of frame numbers over one `α`. -/
theorem orbit_infinite (α : Fin 8 → ℤ) (n : ℤ) (h : stepG α ≠ 0) :
    (Orbit (ofPair α n)).Infinite := by
  have hinj : Function.Injective (fun k : ℤ => ofPair α (n + (stepG α : ℤ) * k)) := by
    intro k l hkl
    have := (ofPair_inj hkl).2
    have hne : (stepG α : ℤ) ≠ 0 := by exact_mod_cast h
    have : (stepG α : ℤ) * k = (stepG α : ℤ) * l := by omega
    exact mul_left_cancel₀ hne this
  exact Set.infinite_of_injective_forall_mem hinj
    (fun k => (orbit_frames α n _).2 (dvd_mul_right _ _))

/-- **The step of the frame number, over the 240 roots** (finite check, `decide +kernel`): 26 roots
have step 0 (a single point), 112 have step 1, 102 have step 2, none another. -/
theorem stepG_counts :
    {v | IsRoot E8 v ∧ stepG v = 0}.ncard = 26 ∧ {v | IsRoot E8 v ∧ stepG v = 1}.ncard = 112 ∧
    {v | IsRoot E8 v ∧ stepG v = 2}.ncard = 102 ∧
    (∀ v ∈ rootList (k := 8) P8, stepG v = 0 ∨ stepG v = 1 ∨ stepG v = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cert8.ncard_filter (fun v => stepG v = 0)]; decide +kernel
  · rw [cert8.ncard_filter (fun v => stepG v = 1)]; decide +kernel
  · rw [cert8.ncard_filter (fun v => stepG v = 2)]; decide +kernel
  · decide +kernel

end Physics.Stack.MovedFrame
