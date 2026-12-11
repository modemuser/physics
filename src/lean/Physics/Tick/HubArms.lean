import Physics.E8.Hub

/-!
# The hub as the place where E8's three arms meet

**Records:** CRY-042
**Shows:**
- THE ARMS (`arms_apart`, `arm_types`, `hub_joins_arms`, `arms_cover`, `arm_roots_orthogonal`). Take node 4 out: what is left is three chains, the arm of node 2 (one node), the arm of nodes 3 and 1 (two nodes), the arm of nodes 5, 6, 7, 8 (four nodes).
- THE HUB GRADES EVERYTHING (`level_range`, `level_counts`, `level_values`, `level_six`, `level_zero_is_arms`, `arm_root_counts`, `arm_mirror_keeps_level`, `level_neg`, `hub_mirror_level`).
- THE PROJECTION (`coords_determine`, `project_assemble`, `bij_of_lists`, `level_product`, `level_neg_bij`, `product_sizes`). A root is its hub level and its three arm parts (these are its coordinates: the first statement is trivial and said so).
- THE NUMBERS 2, 3, 5 AND 30 (`turns_commute`, `arm_orders`, `with_hub_orders`, `hub_two_arms_orders`, `arms_order`, `eightTurn_fifteen`, `eightTurn_thirty`, `eightTurn_order`, `armsTurn_fifteen`, `hub_does_not_commute`, `eight_turn_conj`).
- THE MARKS (`theta_marks`, `theta_balance`, `theta_steps`). The marks of `θ` along the arms going out from the hub are 6, 3 (arm of node 2), 6, 4, 2 (arm of nodes 3, 1) and 6, 5, 4, 3, 2 (arm of nodes 5 to 8); they fall in equal steps of 3, 2, 1.
**Does not show:**
- E8 and Bourbaki's node order (as in `Ground`). The names `theHub`, `arm2`, `arm3`, `arm5`, `hubLevel`, `project`: the hub, its three arms, the hub's ceiling as "level", and "the triple of arm parts" as the projector. We will give the hub a letter; none is invented here.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.HubArms

open Physics.E8.Storeys Physics.E8.Ground Physics.E8.Roof Physics.E8.Hub Matrix

/-! ## 0. Put in: the hub, its arms, the level and the projector -/

/-- **Put in.** The hub: node 4 (index 3), the only node with three neighbours (`Hub.only_hub_three`).
We will give the hub a letter; none
is invented here. Status in the tower: the hub as the three-neighbour node is textbook, "the hub
that turns and projects" is the tower's reading. -/
def theHub : Fin 8 := 3

/-- **Put in.** The arm of node 2 (index 1): one node, outward from the hub. -/
def arm2 : Fin 1 → Fin 8 := ![1]

/-- **Put in.** The arm of nodes 3 and 1 (indices 2, 0): two nodes, listed from the hub outward. -/
def arm3 : Fin 2 → Fin 8 := ![2, 0]

/-- **Put in.** The arm of nodes 5, 6, 7, 8 (indices 4 to 7): four nodes, from the hub outward. -/
def arm5 : Fin 4 → Fin 8 := ![4, 5, 6, 7]

/-- **Put in.** The hub's level of a vector: the coefficient on the hub, `ceiling 3` (the hub's
ceiling, Reading B of `Hub`). -/
def hubLevel (v : Fin 8 → ℤ) : ℤ := ceiling theHub v

theorem hubLevel_eq (v : Fin 8 → ℤ) : hubLevel v = v 3 := rfl

/-- The part of a vector on the arm of node 2. -/
def part2 (v : Fin 8 → ℤ) : Fin 1 → ℤ := fun i => v (arm2 i)

/-- The part of a vector on the arm of nodes 3 and 1. -/
def part3 (v : Fin 8 → ℤ) : Fin 2 → ℤ := fun i => v (arm3 i)

/-- The part of a vector on the arm of nodes 5 to 8. -/
def part5 (v : Fin 8 → ℤ) : Fin 4 → ℤ := fun i => v (arm5 i)

/-- **Put in (a name).** The projector: a vector as the triple of its three arm parts. The definition is only the triple of coordinates; that it
"projects" is the content of section 3. -/
def project (v : Fin 8 → ℤ) : (Fin 1 → ℤ) × (Fin 2 → ℤ) × (Fin 4 → ℤ) :=
  (part2 v, part3 v, part5 v)

/-- The vector with hub level `k` and the three given arm parts (the inverse of `project` and
`hubLevel` together). -/
def assemble (k : ℤ) (a : Fin 1 → ℤ) (b : Fin 2 → ℤ) (c : Fin 4 → ℤ) : Fin 8 → ℤ :=
  ![b 1, a 0, b 0, k, c 0, c 1, c 2, c 3]

/-- The roots of E8 at hub level `k`. -/
def LevelSet (k : ℤ) : Set (Fin 8 → ℤ) := {v | IsRoot E8 v ∧ hubLevel v = k}

/-- A vector lives on an arm: it is nought on every node outside the arm. -/
abbrev OnArm {n : ℕ} (f : Fin n → Fin 8) (v : Fin 8 → ℤ) : Prop :=
  ∀ j : Fin 8, (∀ i, f i ≠ j) → v j = 0

/-! ## 1. The arms -/

/-- **The three arms are not joined to each other**: no node of one arm is linked to a node of
another (the Cartan entry is nought). -/
theorem arms_apart :
    (∀ i j, E8 (arm2 i) (arm3 j) = 0) ∧ (∀ i j, E8 (arm2 i) (arm5 j) = 0) ∧
      (∀ i j, E8 (arm3 i) (arm5 j) = 0) := by
  decide +kernel

/-- **Each arm is a plain chain**, read outward from the hub: A1, A2, A4. -/
theorem arm_types :
    E8.submatrix arm2 arm2 = CartanMatrix.A 1 ∧ E8.submatrix arm3 arm3 = CartanMatrix.A 2 ∧
      E8.submatrix arm5 arm5 = CartanMatrix.A 4 := by
  decide +kernel

/-- **With the hub put first, each arm is a chain one longer**: A2, A3, A5. -/
theorem arm_types_with_hub :
    E8.submatrix ![3, 1] ![3, 1] = CartanMatrix.A 2 ∧
      E8.submatrix ![3, 2, 0] ![3, 2, 0] = CartanMatrix.A 3 ∧
      E8.submatrix ![3, 4, 5, 6, 7] ![3, 4, 5, 6, 7] = CartanMatrix.A 5 := by
  decide +kernel

/-- **Each arm hangs on the hub by its first node only**; the hub is linked to nothing else. -/
theorem hub_joins_arms :
    E8 3 (arm2 0) = -1 ∧ E8 3 (arm3 0) = -1 ∧ E8 3 (arm5 0) = -1 ∧
      (∀ i : Fin 2, i ≠ 0 → E8 3 (arm3 i) = 0) ∧ (∀ i : Fin 4, i ≠ 0 → E8 3 (arm5 i) = 0) := by
  decide +kernel

/-- Every node is the hub or lies in exactly one arm; the arms have 1, 2, 4 nodes (1 + 1 + 2 + 4 = 8). -/
theorem arms_cover :
    (∀ j : Fin 8, j = theHub ∨ (∃ i, arm2 i = j) ∨ (∃ i, arm3 i = j) ∨ ∃ i, arm5 i = j) ∧
    (∀ i j, arm2 i ≠ arm3 j) ∧ (∀ i j, arm2 i ≠ arm5 j) ∧ (∀ i j, arm3 i ≠ arm5 j) ∧
    (∀ i, arm2 i ≠ theHub) ∧ (∀ i, arm3 i ≠ theHub) ∧ (∀ i, arm5 i ≠ theHub) := by
  decide +kernel

/-- Node 4 is the only node with three neighbours (re-export of `Hub.only_hub_three`). -/
theorem hub_is_the_branch : ∀ i : Fin 8, nodeDegree i = 3 ↔ i = theHub := only_hub_three

/-- The roots of two different arms pair to nought (every pair of roots, one on each arm). -/
theorem arm_roots_orthogonal :
    (∀ v ∈ rootList (k := 8) P8, OnArm arm2 v → ∀ w ∈ rootList (k := 8) P8, OnArm arm3 w →
      pair v w = 0) ∧
    (∀ v ∈ rootList (k := 8) P8, OnArm arm2 v → ∀ w ∈ rootList (k := 8) P8, OnArm arm5 w →
      pair v w = 0) ∧
    (∀ v ∈ rootList (k := 8) P8, OnArm arm3 v → ∀ w ∈ rootList (k := 8) P8, OnArm arm5 w →
      pair v w = 0) := by
  decide +kernel

/-! ## 2. The hub grades everything -/

/-- **The hub's level runs from -6 to 6 on the 240 roots**, and its top value is the hub's mark in
`θ`: no root has a larger coefficient on node 4 than `θ`. -/
theorem level_range {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    -6 ≤ hubLevel v ∧ hubLevel v ≤ 6 ∧ hubLevel v ≤ hubLevel θ := by
  have key : ∀ w ∈ rootList (k := 8) P8, -6 ≤ w 3 ∧ w 3 ≤ 6 := by decide +kernel
  have h := key v (cert8.mem_rootList.1 hv)
  exact ⟨h.1, h.2, h.2⟩

/-- **How many roots at each level, -6 to 6**: 5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5
(they add to 240). -/
theorem level_counts (j : Fin 13) :
    (LevelSet (((j : ℕ) : ℤ) - 6)).ncard =
      [5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5].getD j 0 := by
  simp only [LevelSet, hubLevel_eq, cert8.ncard_filter]
  fin_cases j <;> decide +kernel

theorem level_counts_sum : [5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5].sum = 240 := by decide

/-- **The values taken are exactly -6 to 6**: a level has a root on it iff it lies in that range. -/
theorem level_values (k : ℤ) : (∃ v, v ∈ LevelSet k) ↔ -6 ≤ k ∧ k ≤ 6 := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(level_range hv).1, (level_range hv).2.1⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin 13, k = ((j : ℕ) : ℤ) - 6 :=
      ⟨⟨(k + 6).toNat, by omega⟩, by
        show k = (((k + 6).toNat : ℕ) : ℤ) - 6
        omega⟩
    have h := level_counts j
    have hne : (LevelSet (((j : ℕ) : ℤ) - 6)).ncard ≠ 0 := by
      rw [h]; fin_cases j <;> decide
    exact Set.nonempty_of_ncard_ne_zero hne

/-- **The top level**: the roots at hub level 6 are exactly the roots with the first three coefficients
(2, 3, 4) of the highest root and 6 on the hub; `θ` is one of the five. -/
theorem level_six :
    LevelSet 6 = {v | IsRoot E8 v ∧ v 0 = 2 ∧ v 1 = 3 ∧ v 2 = 4 ∧ v 3 = 6} ∧ θ ∈ LevelSet 6 := by
  refine ⟨?_, ⟨θ_isRoot, by decide⟩⟩
  have key : ∀ w ∈ rootList (k := 8) P8, w 3 = 6 → w 0 = 2 ∧ w 1 = 3 ∧ w 2 = 4 := by
    decide +kernel
  ext v
  constructor
  · rintro ⟨hv, h3⟩
    have h3' : v 3 = 6 := h3
    obtain ⟨a, b, c⟩ := key v (cert8.mem_rootList.1 hv) h3'
    exact ⟨hv, a, b, c, h3'⟩
  · rintro ⟨hv, -, -, -, h3⟩
    exact ⟨hv, h3⟩

/-- Levels `k` and `-k` are mirror images: `v` is at level `k` iff `-v` is at level `-k`. -/
theorem level_neg (k : ℤ) (v : Fin 8 → ℤ) : v ∈ LevelSet k ↔ -v ∈ LevelSet (-k) := by
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨hv.neg cert8.diag, by simp [hubLevel_eq] at h ⊢; omega⟩
  · rintro ⟨hv, h⟩
    refine ⟨?_, ?_⟩
    · have := hv.neg cert8.diag
      rwa [neg_neg] at this
    · simp [hubLevel_eq] at h ⊢; omega

/-- **Level 0 is exactly the roots of the three arms.** A root has hub level 0 iff it lives on the arm
of node 2, or on the arm of nodes 3, 1, or on the arm of nodes 5 to 8. -/
theorem level_zero_is_arms (v : Fin 8 → ℤ) :
    v ∈ LevelSet 0 ↔ IsRoot E8 v ∧ (OnArm arm2 v ∨ OnArm arm3 v ∨ OnArm arm5 v) := by
  constructor
  · rintro ⟨hv, h0⟩
    refine ⟨hv, ?_⟩
    have key : ∀ w ∈ rootList (k := 8) P8, w 3 = 0 →
        (OnArm arm2 w ∨ OnArm arm3 w ∨ OnArm arm5 w) := by decide +kernel
    exact key v (cert8.mem_rootList.1 hv) h0
  · rintro ⟨hv, h | h | h⟩
    · exact ⟨hv, h 3 (by decide)⟩
    · exact ⟨hv, h 3 (by decide)⟩
    · exact ⟨hv, h 3 (by decide)⟩

/-- A root cannot live on two arms. -/
theorem arm_roots_disjoint :
    ∀ w ∈ rootList (k := 8) P8,
      ¬ (OnArm arm2 w ∧ OnArm arm3 w) ∧ ¬ (OnArm arm2 w ∧ OnArm arm5 w) ∧
        ¬ (OnArm arm3 w ∧ OnArm arm5 w) := by
  decide +kernel

/-- **The arms' own roots: 2, 6 and 20** (A1, A2, A4 have `n (n + 1)` roots), and `2 + 6 + 20 = 28` is
the count at level 0. -/
theorem arm_root_counts :
    {v | IsRoot E8 v ∧ OnArm arm2 v}.ncard = 2 ∧ {v | IsRoot E8 v ∧ OnArm arm3 v}.ncard = 6 ∧
      {v | IsRoot E8 v ∧ OnArm arm5 v}.ncard = 20 ∧ 2 + 6 + 20 = 28 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩ <;> simp only [cert8.ncard_filter] <;> decide +kernel

/-- **The mirror of any node but the hub keeps every level**, so the three arms' mirrors carry each
level to itself. -/
theorem arm_mirror_keeps_level (i : Fin 8) (hi : i ≠ 3) {k : ℤ} {v : Fin 8 → ℤ}
    (hv : v ∈ LevelSet k) : refl E8 i v ∈ LevelSet k :=
  ⟨IsRoot.refl i hv.1, (ceiling_mirror 3 i hi v).trans hv.2⟩

/-- The mirrors of the arm nodes are among them (no arm node is the hub). -/
theorem arm_nodes_not_hub :
    (∀ i, arm2 i ≠ 3) ∧ (∀ i, arm3 i ≠ 3) ∧ (∀ i, arm5 i ≠ 3) := by decide +kernel

/-- **The hub's own mirror moves the level**: on a root it sends level `k` to the sum of the
coefficients on the hub's three neighbours (nodes 2, 3, 5) minus `k`. -/
theorem hub_mirror_level :
    ∀ w ∈ rootList (k := 8) P8, (refl E8 3 w) 3 = w 1 + w 2 + w 4 - w 3 := by
  decide +kernel

/-! ## 3. The projection -/

/-- **A root is its level and its three arm parts** (trivial: these are its eight coordinates). -/
theorem coords_determine {v w : Fin 8 → ℤ} (hl : v 3 = w 3) (hp : project v = project w) :
    v = w := by
  have h2 : part2 v = part2 w := congrArg Prod.fst hp
  have h3 : part3 v = part3 w := congrArg (fun t => t.2.1) hp
  have h5 : part5 v = part5 w := congrArg (fun t => t.2.2) hp
  funext j
  fin_cases j
  · exact congrFun h3 1
  · exact congrFun h2 0
  · exact congrFun h3 0
  · exact hl
  · exact congrFun h5 0
  · exact congrFun h5 1
  · exact congrFun h5 2
  · exact congrFun h5 3

/-- `project` undoes `assemble`. -/
theorem project_assemble (k : ℤ) (a : Fin 1 → ℤ) (b : Fin 2 → ℤ) (c : Fin 4 → ℤ) :
    project (assemble k a b c) = (a, b, c) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; fin_cases i; rfl
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl

/-- **The general step.** If every root at level `k` has its three arm parts in the lists `L2`, `L3`,
`L5`, and every choice of one part from each list, put at level `k`, is a root, then `project` is a
bijection from the roots at level `k` onto the product of the three lists. -/
theorem bij_of_lists (k : ℤ) (L2 : List (Fin 1 → ℤ)) (L3 : List (Fin 2 → ℤ))
    (L5 : List (Fin 4 → ℤ))
    (hm : ∀ v ∈ rootList (k := 8) P8, v 3 = k → part2 v ∈ L2 ∧ part3 v ∈ L3 ∧ part5 v ∈ L5)
    (hs : ∀ a ∈ L2, ∀ b ∈ L3, ∀ c ∈ L5, assemble k a b c ∈ rootList (k := 8) P8) :
    Set.BijOn project (LevelSet k) {t | t.1 ∈ L2 ∧ t.2.1 ∈ L3 ∧ t.2.2 ∈ L5} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨hv, h3⟩
    exact hm v (cert8.mem_rootList.1 hv) h3
  · rintro v ⟨_, hv3⟩ w ⟨_, hw3⟩ hp
    exact coords_determine (hv3.trans hw3.symm) hp
  · rintro ⟨a, b, c⟩ ⟨ha, hb, hc⟩
    exact ⟨assemble k a b c, ⟨cert8.mem_rootList.2 (hs a ha b hb c hc), rfl⟩,
      project_assemble k a b c⟩

/-- The arm-2 parts that occur at level `k` (`k` = 1 to 6). -/
def S2 : ℕ → List (Fin 1 → ℤ)
  | 1 => [![0], ![1]]
  | 2 => [![1]]
  | 3 => [![1], ![2]]
  | 4 => [![2]]
  | 5 => [![2], ![3]]
  | 6 => [![3]]
  | _ => []

/-- The arm-3 parts (coefficients on nodes 3, 1) that occur at level `k`. -/
def S3 : ℕ → List (Fin 2 → ℤ)
  | 1 => [![0, 0], ![1, 0], ![1, 1]]
  | 2 => [![1, 0], ![1, 1], ![2, 1]]
  | 3 => [![2, 1]]
  | 4 => [![2, 1], ![3, 1], ![3, 2]]
  | 5 => [![3, 1], ![3, 2], ![4, 2]]
  | 6 => [![4, 2]]
  | _ => []

/-- The arm-5 parts (coefficients on nodes 5, 6, 7, 8) that occur at level `k`. -/
def S5 : ℕ → List (Fin 4 → ℤ)
  | 1 => [![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 1, 1, 0], ![1, 1, 1, 1]]
  | 2 => [![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 1, 1, 0], ![1, 1, 1, 1], ![2, 1, 0, 0], ![2, 1, 1, 0],
      ![2, 1, 1, 1], ![2, 2, 1, 0], ![2, 2, 1, 1], ![2, 2, 2, 1]]
  | 3 => [![2, 1, 0, 0], ![2, 1, 1, 0], ![2, 1, 1, 1], ![2, 2, 1, 0], ![2, 2, 1, 1], ![2, 2, 2, 1],
      ![3, 2, 1, 0], ![3, 2, 1, 1], ![3, 2, 2, 1], ![3, 3, 2, 1]]
  | 4 => [![3, 2, 1, 0], ![3, 2, 1, 1], ![3, 2, 2, 1], ![3, 3, 2, 1], ![4, 3, 2, 1]]
  | 5 => [![4, 3, 2, 1]]
  | 6 => [![4, 3, 2, 1], ![5, 3, 2, 1], ![5, 4, 2, 1], ![5, 4, 3, 1], ![5, 4, 3, 2]]
  | _ => []

/-- **The hub projects.** At each level `k` from 1 to 6 the roots at that level are in bijection, by
`project`, with the full product of a set of arm-2 parts, a set of arm-3 parts and a set of arm-5
parts (the sets `S2 k`, `S3 k`, `S5 k`). Every root above level 0 is one thing in the hub's direction
and one choice in each of the three arms. -/
theorem level_product (k : ℕ) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    Set.BijOn project (LevelSet (k : ℤ))
      {t | t.1 ∈ S2 k ∧ t.2.1 ∈ S3 k ∧ t.2.2 ∈ S5 k} := by
  interval_cases k
  · exact bij_of_lists _ _ _ _ (by decide +kernel) (by decide +kernel)
  · exact bij_of_lists _ _ _ _ (by decide +kernel) (by decide +kernel)
  · exact bij_of_lists _ _ _ _ (by decide +kernel) (by decide +kernel)
  · exact bij_of_lists _ _ _ _ (by decide +kernel) (by decide +kernel)
  · exact bij_of_lists _ _ _ _ (by decide +kernel) (by decide +kernel)
  · exact bij_of_lists _ _ _ _ (by decide +kernel) (by decide +kernel)

/-- **The sizes of the products**: the three sets have no repeats, and their sizes at levels 1 to 6 are
(2, 3, 5), (1, 3, 10), (2, 1, 10), (1, 3, 5), (2, 3, 1), (1, 1, 5), with products 30, 30, 20, 15, 6,
5 (the level counts of `level_counts`). -/
theorem product_sizes :
    (∀ k ∈ [1, 2, 3, 4, 5, 6], (S2 k).Nodup ∧ (S3 k).Nodup ∧ (S5 k).Nodup) ∧
    [1, 2, 3, 4, 5, 6].map (fun k => ((S2 k).length, (S3 k).length, (S5 k).length)) =
      [(2, 3, 5), (1, 3, 10), (2, 1, 10), (1, 3, 5), (2, 3, 1), (1, 1, 5)] ∧
    [1, 2, 3, 4, 5, 6].map (fun k => (S2 k).length * (S3 k).length * (S5 k).length) =
      [30, 30, 20, 15, 6, 5] := by
  decide +kernel

/-- **Level 0 is not a product**: it is 28 roots, the arms' own, while the parts at level 0 take 3, 7
and 21 values (counting the zero part) whose product is 441 (see `level_zero_is_arms`). -/
theorem level_zero_not_product : 28 ≠ 3 * 7 * 21 := by decide

/-- **Level `-k` is level `k` turned round**: `v ↦ -v` is a bijection from level `k` to level `-k`. -/
theorem level_neg_bij (k : ℤ) : Set.BijOn (fun v : Fin 8 → ℤ => -v) (LevelSet k) (LevelSet (-k)) := by
  refine ⟨fun v hv => (level_neg k v).1 hv, fun v _ w _ h => neg_injective h, fun w hw => ?_⟩
  refine ⟨-w, ?_, neg_neg w⟩
  have := (level_neg (-k) w).1 hw
  rwa [neg_neg] at this

/-! ## 4. The numbers 2, 3, 5 and 30 -/

/-- The hub's mirror, as a matrix on the eight coordinates. -/
def hubMirror : Cm 8 := Physics.E8.RootsAsPieces.reflMat E8 3

/-- The turn of the arm of node 2: its one mirror (order 2). -/
def turn2 : Cm 8 := Physics.E8.RootsAsPieces.reflMat E8 1

/-- The turn of the arm of nodes 3 and 1: the product of its two mirrors. -/
def turn3 : Cm 8 := Physics.E8.RootsAsPieces.reflMat E8 2 * Physics.E8.RootsAsPieces.reflMat E8 0

/-- The turn of the arm of nodes 5 to 8: the product of its four mirrors. -/
def turn5 : Cm 8 :=
  Physics.E8.RootsAsPieces.reflMat E8 4 * Physics.E8.RootsAsPieces.reflMat E8 5 * Physics.E8.RootsAsPieces.reflMat E8 6 *
    Physics.E8.RootsAsPieces.reflMat E8 7

/-- The three arms' turn together (no hub in it). -/
def armsTurn : Cm 8 := turn2 * turn3 * turn5

/-- **E8's turn, as the hub and the arms**: the hub's mirror after the three arms' turns. (This is a
Coxeter element: one mirror of every node, once.) -/
def eightTurn : Cm 8 := hubMirror * armsTurn

theorem eightTurn_eq : eightTurn = hubMirror * (turn2 * turn3 * turn5) := rfl

/-- **The three arms' turns commute with each other.** -/
theorem turns_commute :
    turn2 * turn3 = turn3 * turn2 ∧ turn2 * turn5 = turn5 * turn2 ∧
      turn3 * turn5 = turn5 * turn3 := by
  decide +kernel

/-- **The hub's mirror commutes with none of the three arm turns**: it is what ties the arms
together. -/
theorem hub_does_not_commute :
    hubMirror * turn2 ≠ turn2 * hubMirror ∧ hubMirror * turn3 ≠ turn3 * hubMirror ∧
      hubMirror * turn5 ≠ turn5 * hubMirror := by
  decide +kernel

theorem ord_of {M : Cm 8} {n : ℕ} (hn : 0 < n) (h1 : M ^ n = 1) (h2 : ∀ m < n, 0 < m → M ^ m ≠ 1) :
    orderOf M = n := (orderOf_eq_iff hn).2 ⟨h1, h2⟩

/-- **The arms alone have periods 2, 3, 5** (A1, A2, A4: their Coxeter numbers). -/
theorem arm_orders : orderOf turn2 = 2 ∧ orderOf turn3 = 3 ∧ orderOf turn5 = 5 :=
  ⟨ord_of (by norm_num) (by decide +kernel) (by decide +kernel),
   ord_of (by norm_num) (by decide +kernel) (by decide +kernel),
   ord_of (by norm_num) (by decide +kernel) (by decide +kernel)⟩

/-- **With the hub's mirror put on, the arms have periods 3, 4, 6** (the chains A2, A3, A5). -/
theorem with_hub_orders :
    orderOf (hubMirror * turn2) = 3 ∧ orderOf (hubMirror * turn3) = 4 ∧
      orderOf (hubMirror * turn5) = 6 :=
  ⟨ord_of (by norm_num) (by decide +kernel) (by decide +kernel),
   ord_of (by norm_num) (by decide +kernel) (by decide +kernel),
   ord_of (by norm_num) (by decide +kernel) (by decide +kernel)⟩

/-- **The hub with two arms has periods 5, 7, 8** (the chains A4, A6, A7). -/
theorem hub_two_arms_orders :
    orderOf (hubMirror * (turn2 * turn3)) = 5 ∧ orderOf (hubMirror * (turn2 * turn5)) = 7 ∧
      orderOf (hubMirror * (turn3 * turn5)) = 8 :=
  ⟨ord_of (by norm_num) (by decide +kernel) (by decide +kernel),
   ord_of (by norm_num) (by decide +kernel) (by decide +kernel),
   ord_of (by norm_num) (by decide +kernel) (by decide +kernel)⟩

/-- **The three arms' turn alone has order exactly 30 = 2 * 3 * 5**: three commuting turns of the
coprime orders 2, 3, 5. The hub is not in it. -/
theorem arms_order : orderOf armsTurn = 30 := by
  obtain ⟨h2, h3, h5⟩ := arm_orders
  have tc := turns_commute
  have c23 : Commute turn2 turn3 := tc.1
  have c25 : Commute turn2 turn5 := tc.2.1
  have c35 : Commute turn3 turn5 := tc.2.2
  have cp23 : (orderOf turn2).Coprime (orderOf turn3) := by
    rw [h2, h3]
    all_goals decide
  have o23 : orderOf (turn2 * turn3) = 6 := by
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime c23 cp23, h2, h3]
  have c : Commute (turn2 * turn3) turn5 := Commute.mul_left c25 c35
  have cp : (orderOf (turn2 * turn3)).Coprime (orderOf turn5) := by
    rw [o23, h5]
    all_goals decide
  rw [armsTurn, Commute.orderOf_mul_eq_mul_orderOf_of_coprime c cp, o23, h5]


/-- **Without the hub the half turn is not the reversal**: the arms' turn at the 15th power is the
arm-2 mirror only. -/
theorem armsTurn_fifteen : armsTurn ^ 15 = turn2 := by decide +kernel

/-- The mirrors `s7 s6 s3` (nodes 8, 7, 4) as a matrix, and the same three in the other order. -/
def gConj : Cm 8 := Physics.E8.RootsAsPieces.reflMat E8 7 * Physics.E8.RootsAsPieces.reflMat E8 6 * Physics.E8.RootsAsPieces.reflMat E8 3

def gBack : Cm 8 := Physics.E8.RootsAsPieces.reflMat E8 3 * Physics.E8.RootsAsPieces.reflMat E8 6 * Physics.E8.RootsAsPieces.reflMat E8 7

/-- **E8's turn written as hub and arms is conjugate to `Roof`'s Coxeter element**, by a product of
three mirrors (`gConj`, whose inverse is `gBack`): `gConj * c = eightTurn * gConj`. -/
theorem eight_turn_conj :
    gConj * Physics.E8.RootsAsPieces.coxeter E8 Physics.E8.RootsAsPieces.colA8 Physics.E8.RootsAsPieces.colB8 = eightTurn * gConj ∧
      gConj * gBack = 1 := by
  decide +kernel

/-- **The 15th power of E8's turn (hub and arms) is minus one.** From `Roof.coxeter_fifteen` by the
conjugation `eight_turn_conj`. -/
theorem eightTurn_fifteen : eightTurn ^ 15 = -1 := by
  have hs : SemiconjBy gConj (Physics.E8.RootsAsPieces.coxeter E8 Physics.E8.RootsAsPieces.colA8 Physics.E8.RootsAsPieces.colB8)
      eightTurn := eight_turn_conj.1
  have h := hs.pow_right 15
  rw [coxeter_fifteen] at h
  have h0 : gConj * (-1) = eightTurn ^ 15 * gConj := h
  have h' : eightTurn ^ 15 * gConj = gConj * (-1) := h0.symm
  calc eightTurn ^ 15 = eightTurn ^ 15 * (gConj * gBack) := by rw [eight_turn_conj.2, mul_one]
    _ = (eightTurn ^ 15 * gConj) * gBack := by rw [mul_assoc]
    _ = (gConj * (-1)) * gBack := by rw [h']
    _ = -(gConj * gBack) := by rw [mul_neg_one, neg_mul]
    _ = -1 := by rw [eight_turn_conj.2]

/-- The same, checked directly on the matrix (a cross-check of `eightTurn_fifteen`). -/
theorem eightTurn_fifteen_direct : eightTurn ^ 15 = -1 := by decide +kernel

/-- **The 30th power of E8's turn is one.** -/
theorem eightTurn_thirty : eightTurn ^ 30 = 1 := by
  rw [show (30 : ℕ) = 15 * 2 from rfl, pow_mul, eightTurn_fifteen, neg_one_sq]

theorem eightTurn_ne_fifteen : eightTurn ^ 15 ≠ 1 := by decide +kernel
theorem eightTurn_ne_ten : eightTurn ^ 10 ≠ 1 := by decide +kernel
theorem eightTurn_ne_six : eightTurn ^ 6 ≠ 1 := by decide +kernel

/-- **E8's turn has order exactly 30**, by the three primes 2, 3, 5 of 30 (`Time` left "exactly" as
textbook). -/
theorem eightTurn_order : orderOf eightTurn = 30 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) eightTurn_thirty ?_
  intro p hp hpd
  have h30 : p ∣ 2 * 3 * 5 := hpd
  rcases (Nat.Prime.dvd_mul hp).1 h30 with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
      subst this
      exact eightTurn_ne_fifteen
    · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
      subst this
      exact eightTurn_ne_ten
  · have : p = 5 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h
    subst this
    exact eightTurn_ne_six

/-- **The numbers, in one line**: the arms alone 2, 3, 5 and 30 together; with the hub 3, 4, 6; E8's
whole turn 30 and its half turn the reversal of all eight coordinates. -/
theorem thirty_summary :
    orderOf armsTurn = 2 * 3 * 5 ∧ orderOf eightTurn = 2 * 3 * 5 ∧ eightTurn ^ 15 = -1 :=
  ⟨arms_order, eightTurn_order, eightTurn_fifteen⟩

/-! ## 5. The marks of the highest root along the arms -/

/-- **The marks of `θ`, out from the hub**: 6, 3 (arm of node 2); 6, 4, 2 (arm of nodes 3, 1);
6, 5, 4, 3, 2 (arm of nodes 5 to 8). -/
theorem theta_marks :
    [θ 3, θ 1] = [6, 3] ∧ [θ 3, θ 2, θ 0] = [6, 4, 2] ∧
      [θ 3, θ 4, θ 5, θ 6, θ 7] = [6, 5, 4, 3, 2] := by
  decide

/-- **`θ` pairs to nought with every node but node 8** (to one with node 8): `E8 *ᵥ θ` has a one on
node 8 and nought elsewhere. -/
theorem theta_balance (j : Fin 8) : (E8 *ᵥ θ) j = if j = 7 then 1 else 0 := by
  rw [E8_mulVec_θ]
  simp [Pi.single_apply]

/-- **Twice each mark is the sum of the neighbours' marks**, at every node but the last; at node 8
the missing neighbour is the closing node, whose mark is 1. -/
theorem theta_neighbours :
    2 * θ 0 = θ 2 ∧ 2 * θ 1 = θ 3 ∧ 2 * θ 2 = θ 0 + θ 3 ∧ 2 * θ 3 = θ 1 + θ 2 + θ 4 ∧
      2 * θ 4 = θ 3 + θ 5 ∧ 2 * θ 5 = θ 4 + θ 6 ∧ 2 * θ 6 = θ 5 + θ 7 ∧ 2 * θ 7 = θ 6 + 1 := by
  decide

/-- **Equal steps down each arm**: the marks fall by 3, by 2 and by 1 from the hub; the three steps add
to the hub's mark, 3 + 2 + 1 = 6 (and for these numbers also multiply to it). The hub is the heaviest
node. -/
theorem theta_steps :
    θ 3 - θ 1 = 3 ∧ (θ 3 - θ 2 = 2 ∧ θ 2 - θ 0 = 2) ∧
      (θ 3 - θ 4 = 1 ∧ θ 4 - θ 5 = 1 ∧ θ 5 - θ 6 = 1 ∧ θ 6 - θ 7 = 1) ∧
      (θ 3 - θ 1) + (θ 3 - θ 2) + (θ 3 - θ 4) = θ 3 ∧ θ 3 = 3 * 2 * 1 ∧
      (∀ j : Fin 8, θ j ≤ θ 3) := by
  decide

end Physics.Tick.HubArms
