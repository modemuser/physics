import Physics.E8.FirstFiveStoreys
import Mixed.Bridge.EightWires
import Mixed.E8.TwoFoursInE8

/-!
# The roof is the place: the bottom-up construction's frame of eight wires is the map's place of eight links

**Records:** CRY-024
**Shows:**
- (1) The map's wire coordinates ARE a frame of Space's kind. `uP` (eight wires in doubled node coordinates) is a `Space.IsFrame 8` (`uP_isFrame`).
- (2) The two fours. With the wires 0 to 3 as the place's first four and 4 to 7 as its second (`TwoFoursInE8`), a root lies in the first four of wires exactly when it lies in Space's `First4` (the D4 of nodes 2 to 5): `first_four_is_nodes_2_to_5`; and in the second four of wires exactly when it lies in Space's `Blind.
- (3) What the bottom-up construction says about the place. (a) `eight_wires_need_roof`: eight wires (any eight, not only these) with every `± w_i ± w_j` a root of storey `m` exist only for `m = 8` (a frame of eight at storey 7 or below would give a rank deficiency: its matrix has a zero column, but `U G Uᵀ = 4 · 1`);.
**Does not show:**
- Nothing new from bits and ticks. The reading that the eight wires are the eight links of a place is the map's (`EightWires`), not shown here. The explicit frame `uP` below is the map's Bourbaki frame written in node coordinates (a choice: see "frames" in the NOT shown part).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.RoofIsThePlace

open Physics.E8.Storeys Mixed.Bridge.EightWires Physics.E8 Mixed.E8 Matrix

/-! ## (1) The map's wires are a frame of Space's kind -/

/-- The map's frame: eight wires in doubled node coordinates (`u i = 2 w_i`), wire `i` of `B`. -/
def uP : Fin 8 → Fin 8 → ℤ :=
  ![![0, 1, -1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0], ![0, 1, 1, 2, 0, 0, 0, 0],
    ![0, 1, 1, 2, 2, 0, 0, 0], ![0, 1, 1, 2, 2, 2, 0, 0], ![0, 1, 1, 2, 2, 2, 2, 0],
    ![0, 1, 1, 2, 2, 2, 2, 2], ![4, 5, 7, 10, 8, 6, 4, 2]]

/-- Space's explicit frame of eight (copied from the proof of `Space.frame_eight`). -/
def uS : Fin 8 → Fin 8 → ℤ :=
  ![![-4, -5, -7, -10, -8, -6, -4, -2], ![0, -1, -1, -2, -2, -2, -2, -2],
    ![0, -1, -1, -2, -2, -2, -2, 0], ![0, -1, -1, -2, -2, -2, 0, 0],
    ![0, -1, -1, -2, -2, 0, 0, 0], ![0, -1, -1, -2, 0, 0, 0, 0], ![0, -1, -1, 0, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0, 0, 0]]

/-- **The map's wires form a frame of eight in the sense of `Space`** (at the roof, storey 8). -/
theorem uP_isFrame : Physics.E8.FirstFiveStoreys.IsFrame 8 uP :=
  Physics.E8.FirstFiveStoreys.frame_of_cert 8 uP (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Space's explicit frame, checked again. -/
theorem uS_isFrame : Physics.E8.FirstFiveStoreys.IsFrame 8 uS :=
  Physics.E8.FirstFiveStoreys.frame_of_cert 8 uS (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Space's frame is the map's read backwards and negated. -/
theorem uS_rev : ∀ i, uS i = -uP (Fin.rev i) := by decide +kernel

/-- **`B` is the diagram's form against the frame's wires**: `E8 * uPᵀ = B`. -/
theorem frame_matrix : E8 * (Matrix.of uP)ᵀ = B := by decide +kernel

/-- Wire `i` of a vector (doubled wire coordinate) is its pairing with the frame's wire `i`. -/
theorem coord_gen (u : Fin 8 → Fin 8 → ℤ) (v : Fin 8 → ℤ) (i : Fin 8) :
    Matrix.vecMul v (E8 * (Matrix.of u)ᵀ) i = Physics.E8.FirstFiveStoreys.pair v (u i) := by
  simp [Physics.E8.FirstFiveStoreys.pair, Matrix.vecMul, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc]

theorem wire_coord (v : Fin 8 → ℤ) (i : Fin 8) :
    Matrix.vecMul v B i = Physics.E8.FirstFiveStoreys.pair v (uP i) := by
  rw [← frame_matrix]; exact coord_gen uP v i

/-- Space's frame read in the map's wires: minus the wire `7 - i`. -/
theorem space_coord (v : Fin 8 → ℤ) (i : Fin 8) :
    Physics.E8.FirstFiveStoreys.pair v (uS i) = - Matrix.vecMul v B (Fin.rev i) := by
  rw [wire_coord, uS_rev, show -uP (Fin.rev i) = (-1 : ℤ) • uP (Fin.rev i) by simp,
    Physics.E8.FirstFiveStoreys.pair_smul_right]; ring

/-- **The diagram's form is the wires' dot product, times four**, for all vectors. -/
theorem wire_dot (v w : Fin 8 → ℤ) :
    Matrix.vecMul v B ⬝ᵥ Matrix.vecMul w B = 4 * Physics.E8.FirstFiveStoreys.pair v w := by
  have h := Mixed.Bridge.EightWires.gram
  have e1 : Matrix.vecMul w B = Bᵀ *ᵥ w := (Matrix.mulVec_transpose B w).symm
  rw [e1, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h, Matrix.vecMul_smul, smul_dotProduct]
  simp [Physics.E8.FirstFiveStoreys.pair, Matrix.dotProduct_mulVec]

/-- Every root of E8 lands on `WR` (cited from `EightWires`). -/
theorem wire_into {v : Fin 8 → ℤ} (h : IsRoot E8 v) :
    Matrix.vecMul v B ∈ WR.map (toFun (k := 8)) := wire_of_root h

/-- **Every vector of `WR` is the wire image of a root.** -/
theorem wire_onto : ∀ w ∈ WR, ∃ v : Fin 8 → ℤ, IsRoot E8 v ∧ Matrix.vecMul v B = toFun (k := 8) w := by
  intro w hw
  simp only [WR, List.mem_append, List.mem_map, WP] at hw
  rcases hw with ⟨l, hl, rfl⟩ | ⟨w', ⟨l, hl, rfl⟩, rfl⟩
  · refine ⟨toFun l, cert8.mem_rootList.2 ?_, (toFun_wireL l).symm⟩
    simp only [rootList, List.mem_append, List.mem_map]
    exact Or.inl ⟨l, hl, rfl⟩
  · refine ⟨-toFun l, cert8.mem_rootList.2 ?_, ?_⟩
    · simp only [rootList, List.mem_append, List.mem_map]
      exact Or.inr ⟨l, hl, rfl⟩
    · rw [toFun_map_neg, toFun_wireL, Matrix.neg_vecMul]

/-! ## (2) The two fours -/

/-- A root lies in the first four of wires: wires 4 to 7 vanish. -/
def FirstWires (v : Fin 8 → ℤ) : Prop := ∀ i : Fin 8, 4 ≤ (i : ℕ) → Matrix.vecMul v B i = 0

/-- A root lies in the second four of wires: wires 0 to 3 vanish. -/
def SecondWires (v : Fin 8 → ℤ) : Prop := ∀ i : Fin 8, (i : ℕ) < 4 → Matrix.vecMul v B i = 0

/-- **The place's first four is Space's `First4`**, the D4 of nodes 2 to 5 (for this frame). -/
theorem first_four_is_nodes_2_to_5 {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    FirstWires v ↔ v ∈ Physics.E8.FirstFiveStoreys.First4 := by
  have key : ∀ v ∈ rootList (k := 8) P8, ((∀ i : Fin 8, 4 ≤ (i : ℕ) → Matrix.vecMul v B i = 0) ↔
      (v 0 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0)) := by decide +kernel
  have := key v (cert8.mem_rootList.1 hv)
  exact this.trans ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩

/-- **The place's second four is Space's blind set of the first four** (for this frame). -/
theorem second_four_is_blind {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    SecondWires v ↔ v ∈ Physics.E8.FirstFiveStoreys.Blind Physics.E8.FirstFiveStoreys.First4 := by
  have key : ∀ v ∈ rootList (k := 8) P8, ((∀ i : Fin 8, (i : ℕ) < 4 → Matrix.vecMul v B i = 0) ↔
      (∀ r ∈ Physics.E8.FirstFiveStoreys.first4L, Physics.E8.FirstFiveStoreys.pair v r = 0)) := by decide +kernel
  have e : (∀ r ∈ Physics.E8.FirstFiveStoreys.first4L, Physics.E8.FirstFiveStoreys.pair v r = 0) ↔ v ∈ Physics.E8.FirstFiveStoreys.Blind Physics.E8.FirstFiveStoreys.First4 := by
    constructor
    · intro h; exact ⟨hv, fun r hr => h r ((Physics.E8.FirstFiveStoreys.mem_first4L r).2 hr)⟩
    · intro h r hr; exact h.2 r ((Physics.E8.FirstFiveStoreys.mem_first4L r).1 hr)
  exact (key v (cert8.mem_rootList.1 hv)).trans e

/-- The lists of `TwoFoursInE8` (on `WR`) are the same fours: a root is in Space's `First4` exactly
when its wire image is a vector of `WR` lying in the first four of wires, and likewise for the
second four and the blind set. -/
theorem twofours_match {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    (v ∈ Physics.E8.FirstFiveStoreys.First4 ↔ ∃ w ∈ WR, TwoFoursInE8.inFirst w = true ∧
        toFun (k := 8) w = Matrix.vecMul v B) ∧
    (v ∈ Physics.E8.FirstFiveStoreys.Blind Physics.E8.FirstFiveStoreys.First4 ↔ ∃ w ∈ WR, TwoFoursInE8.inSecond w = true ∧
        toFun (k := 8) w = Matrix.vecMul v B) := by
  have hF : ∀ w ∈ WR, TwoFoursInE8.inFirst w =
      decide (∀ i : Fin 8, 4 ≤ (i : ℕ) → toFun (k := 8) w i = 0) := by decide +kernel
  have hS : ∀ w ∈ WR, TwoFoursInE8.inSecond w =
      decide (∀ i : Fin 8, (i : ℕ) < 4 → toFun (k := 8) w i = 0) := by decide +kernel
  obtain ⟨w, hw, hwv⟩ := List.mem_map.1 (wire_into hv)
  constructor
  · rw [← first_four_is_nodes_2_to_5 hv]
    constructor
    · intro h
      refine ⟨w, hw, ?_, hwv⟩
      rw [hF w hw]; simp only [decide_eq_true_eq]
      intro i hi; rw [hwv]; exact h i hi
    · rintro ⟨w', hw', h1, h2⟩ i hi
      rw [hF w' hw'] at h1; simp only [decide_eq_true_eq] at h1
      rw [← h2]; exact h1 i hi
  · rw [← second_four_is_blind hv]
    constructor
    · intro h
      refine ⟨w, hw, ?_, hwv⟩
      rw [hS w hw]; simp only [decide_eq_true_eq]
      intro i hi; rw [hwv]; exact h i hi
    · rintro ⟨w', hw', h1, h2⟩ i hi
      rw [hS w' hw'] at h1; simp only [decide_eq_true_eq] at h1
      rw [← h2]; exact h1 i hi

/-! ## (3) What the clean crystal says about the place -/

/-- Eight wires with every `± w_i ± w_j` a root of storey `m` (doubled wires). For `m = 8` this
is `Space.IsFrame 8`. -/
def IsEightFrameIn (m : ℕ) (u : Fin 8 → Fin 8 → ℤ) : Prop :=
  (∀ i, u i ≠ 0) ∧ (∀ i j, i ≠ j → Physics.E8.FirstFiveStoreys.pair (u i) (u j) = 0) ∧
    ∀ i j, i ≠ j → ∀ s : ℤ, (s = 1 ∨ s = -1) → ∃ r ∈ Physics.E8.FirstFiveStoreys.Storey m, (2 : ℤ) • r = u i + s • u j

theorem eightFrameIn_eight_iff (u : Fin 8 → Fin 8 → ℤ) : IsEightFrameIn 8 u ↔ Physics.E8.FirstFiveStoreys.IsFrame 8 u :=
  Iff.rfl

/-- **The place's frame of eight wires exists at the roof.** -/
theorem place_frame_at_roof : IsEightFrameIn 8 uP := uP_isFrame

/-- **Eight wires need the roof:** for no storey `m ≤ 7` is there a family of eight wires with every
`± w_i ± w_j` a root of storey `m` (any eight, not only the map's). -/
theorem eight_wires_need_roof {m : ℕ} (hm : m ≤ 7) : ¬ ∃ u, IsEightFrameIn m u := by
  rintro ⟨u, hu⟩
  have hf : Physics.E8.FirstFiveStoreys.IsFrame 8 u := by
    refine ⟨hu.1, hu.2.1, fun i j hij s hs => ?_⟩
    obtain ⟨r, hr, h⟩ := hu.2.2 i j hij s hs
    exact ⟨r, towerSet_mono (by omega) hr, h⟩
  have hlast : ∀ i, u i 7 = 0 := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨r, hr, hr2⟩ := hu.2.2 i j hj.symm 1 (Or.inl rfl)
    obtain ⟨r', hr', hr2'⟩ := hu.2.2 i j hj.symm (-1) (Or.inr rfl)
    have h1 := congrFun hr2 7
    have h2 := congrFun hr2' 7
    have h3 := hr.2 7 (by simp; omega)
    have h4 := hr'.2 7 (by simp; omega)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h1 h2
    omega
  have hm4 : Matrix.of u * E8 * (Matrix.of u)ᵀ = (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
    ext i l
    have e : (Matrix.of u * E8 * (Matrix.of u)ᵀ) i l = Physics.E8.FirstFiveStoreys.pair (u i) (u l) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      have := coord_gen u (u i) l
      simp only [Matrix.vecMul, dotProduct] at this
      rw [← this]
      simp
    rw [e]
    by_cases hil : i = l
    · subst hil; simp [Physics.E8.FirstFiveStoreys.frame_norm (by norm_num) hf i]
    · simp [Matrix.one_apply_ne hil, hu.2.1 i l hil]
  have hd := congrArg Matrix.det hm4
  have h0 : (Matrix.of u).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (7 : Fin 8) (fun i => hlast i)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, Matrix.det_smul,
    Matrix.det_one] at hd
  simp at hd

/-- **The first four is complete at storey 5**: all its roots lie in storey 5 ... -/
theorem first_four_in_storey_five {v : Fin 8 → ℤ} (hv : IsRoot E8 v) (h : FirstWires v) :
    v ∈ Physics.E8.FirstFiveStoreys.Storey 5 :=
  Physics.E8.FirstFiveStoreys.first4_in_storey_five ((first_four_is_nodes_2_to_5 hv).1 h)

/-- ... and not at storey 4: the root of node 5 is in the first four and not in storey 4. -/
theorem first_four_not_in_storey_four :
    ∃ v : Fin 8 → ℤ, IsRoot E8 v ∧ FirstWires v ∧ v ∉ Physics.E8.FirstFiveStoreys.Storey 4 := by
  refine ⟨Pi.single 4 1, IsRoot.simple 4, ?_, ?_⟩
  · have : ∀ i : Fin 8, 4 ≤ (i : ℕ) → Matrix.vecMul (Pi.single 4 1 : Fin 8 → ℤ) B i = 0 := by
      decide +kernel
    exact this
  · rintro ⟨_, h⟩
    have := h 4 (by norm_num)
    simp at this

/-- The roots of storey `m` lying in the second four of wires. -/
def SecondInStorey (m : ℕ) : Set (Fin 8 → ℤ) := {v | v ∈ Physics.E8.FirstFiveStoreys.Storey m ∧ SecondWires v}

/-- **The second four by storey: none below storey 7, 6 at storey 7, all 24 at the roof.** -/
theorem second_four_by_storey (m : ℕ) (hm : m ≤ 8) :
    (SecondInStorey m).ncard = [0, 0, 0, 0, 0, 0, 0, 6, 24].getD m 0 := by
  rw [← Physics.E8.FirstFiveStoreys.blind_in_storey m hm]
  congr 1
  ext v
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨(second_four_is_blind hs.1).1 h, hs⟩
  · rintro ⟨h, hs⟩
    exact ⟨hs, (second_four_is_blind hs.1).2 h⟩

/-! ### The place rule is minus the mirror in a root of the roof -/

/-- The root whose doubled wires are all `+1`, in node coordinates. -/
def rho : Fin 8 → ℤ := ![1, 3, 3, 5, 4, 3, 2, 1]

theorem rho_root : IsRoot E8 rho :=
  cert8.mem_rootList.2 (by decide +kernel)

theorem rho_wires : Matrix.vecMul rho B = fun _ => 1 := by decide +kernel

theorem rho_square : Physics.E8.FirstFiveStoreys.pair rho rho = 2 := Physics.E8.FirstFiveStoreys.pair_self_root rho_root

/-- `rho` is not the highest root `θ = (2,3,4,6,5,4,3,2)` and not `-θ` (`Space.b0`). -/
theorem rho_ne_theta : rho ≠ ![2, 3, 4, 6, 5, 4, 3, 2] ∧ rho ≠ Physics.E8.FirstFiveStoreys.b0 := by
  constructor <;> intro h <;> have := congrFun h 0 <;> revert this <;> decide +kernel

/-- `rho` is a root of the roof and of no smaller storey: node 8 has coefficient 1. -/
theorem rho_in_storey_eight : rho ∈ Physics.E8.FirstFiveStoreys.Storey 8 :=
  ⟨rho_root, fun j hj => by omega⟩

theorem rho_not_in_storey_seven : rho ∉ Physics.E8.FirstFiveStoreys.Storey 7 := by
  rintro ⟨_, h⟩
  have := h 7 (by norm_num)
  revert this; decide +kernel

/-- The mirror in `rho`: `v ↦ v - ⟨v, rho⟩ rho`. -/
def mirror (v : Fin 8 → ℤ) : Fin 8 → ℤ := v - Physics.E8.FirstFiveStoreys.pair v rho • rho

/-- Four times the pairing with `rho` is the sum of the wires. -/
theorem four_pair (v : Fin 8 → ℤ) : 4 * Physics.E8.FirstFiveStoreys.pair v rho = ∑ j, Matrix.vecMul v B j := by
  rw [← wire_dot, rho_wires]
  simp [dotProduct]

/-- **The place rule is minus the mirror in `rho`, for every vector** (in the doubled wires):
two times the sum less eight times the own amount is minus eight times the mirror's wire. By
`EightWires.scatter_formula` that is the map's scattering rule on eight links, on the 240. -/
theorem place_rule_is_minus_mirror (v : Fin 8 → ℤ) (i : Fin 8) :
    2 * (∑ j, Matrix.vecMul v B j) - 8 * Matrix.vecMul v B i
      = -8 * Matrix.vecMul (mirror v) B i := by
  have h4 := four_pair v
  have : Matrix.vecMul (mirror v) B i = Matrix.vecMul v B i - Physics.E8.FirstFiveStoreys.pair v rho := by
    simp only [mirror, Matrix.sub_vecMul, Matrix.smul_vecMul, rho_wires, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, ← h4]
  ring

#print axioms eight_wires_need_roof
#print axioms second_four_by_storey
#print axioms place_rule_is_minus_mirror

end Mixed.Bridge.RoofIsThePlace
