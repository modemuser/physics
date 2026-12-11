import Mixed.Bridge.RoofIsThePlace
import Physics.Tick.ChainSymmetries

/-!
# The place on the frame all sixteen keep: the first bridge redone, and what changes

**Records:** CRY-197
**Shows:**
- (1) *The wires.* `keptFrame` is a `Space.IsFrame 8` (`kept_isFrame`, cited). `Bk`, the diagram's form against its wires (`frame_matrix_k`), has `Bk Bk^T = 4 E8` (`gram_k`) and the wires are the pairings with the frame (`wire_coord_k`, `wire_dot_k`).
- (2) *The two fours survive.* The first four (24 roots of nodes 2 to 5) lies on wires 0 to 3, its blind four (the second) on wires 4 to 7 (`first_four_is_nodes_2_to_5_k`, `second_four_is_blind_k`); 24 + 24 + 192, across: 64 pairs and 128 patterns (`split_count_k`).
- (3) *The place rule.* On `keptFrame` as listed the old rule with all links `+` is NOT a symmetry of the 240 (the wire sum is not a multiple of four; `wire_sum_not_div_four_k`).
- (4) *The two bridges.* `Mk` is a whole-number isometry of E8's form carrying roots to roots (`Mk_form`, `Mk_roots`), **the product of the mirrors in the two orthogonal roots** `a = (1,1,1,2,2,1,0,0)`, `b = (1,1,2,2,1,1,0,0)` of storey 6 (`Mk_eq`, `mirTab_mulVec`; it is its own inverse, `Mk_sq`).
- (5) *The count, as theorems.* `stab_mapFrame_c`, `stab_keptFrame_c` (ChainSymmetries, cited): the frame label has no second value on `keptFrame`.
**Does not show:**
- Nothing new from bits and ticks. Frames: `keptFrame` is the aligned frame of eight wires that all sixteen chain symmetries keep (as a set of wires up to sign; `ChainSymmetries`), written there by its eight doubled wires in node coordinates; it is used here exactly as listed (signs of its rows as listed).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.PlaceOnTheKeptFrame

open Physics.E8.Storeys Mixed.Bridge.EightWires Physics.Tick Physics.E8 Physics.Particles Mixed.E8 Matrix

/-! ## (1) The kept frame's wires -/

/-- The kept frame, from `ChainSymmetries` (eight doubled wires in node coordinates). -/
abbrev uK : Fin 8 → Fin 8 → ℤ := ChainSymmetries.keptFrame

/-- The diagram's form against the kept frame's wires, row a node, column a wire. -/
def Bk : Matrix (Fin 8) (Fin 8) ℤ :=
  ChainSymmetries.tbl [[0, 0, 0, -2, 2, 0, 0, 0], [2, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, -2, 2, 0, 0, 0, 0], [0, -2, 2, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0],
    [1, -1, -1, -1, -1, 1, 1, -1], [0, 0, 0, 0, 0, 0, -2, 2], [0, 0, 0, 0, 0, -2, 2, 0]]

theorem kept_isFrame : Physics.E8.FirstFiveStoreys.IsFrame 8 uK := ChainSymmetries.isFrame_kept

theorem frame_matrix_k : E8 * (Matrix.of uK)ᵀ = Bk := by decide +kernel

theorem gram_k : Bk * Bk.transpose = 4 • E8 := by decide +kernel

theorem wire_coord_k (v : Fin 8 → ℤ) (i : Fin 8) :
    Matrix.vecMul v Bk i = Physics.E8.FirstFiveStoreys.pair v (uK i) := by
  rw [← frame_matrix_k]; exact RoofIsThePlace.coord_gen uK v i

theorem wire_dot_k (v w : Fin 8 → ℤ) :
    Matrix.vecMul v Bk ⬝ᵥ Matrix.vecMul w Bk = 4 * Physics.E8.FirstFiveStoreys.pair v w := by
  have h := gram_k
  have e1 : Matrix.vecMul w Bk = Bkᵀ *ᵥ w := (Matrix.mulVec_transpose Bk w).symm
  rw [e1, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h, Matrix.vecMul_smul, smul_dotProduct]
  simp [Physics.E8.FirstFiveStoreys.pair, Matrix.dotProduct_mulVec]

/-- The wire vector of a root on the kept frame, as a list. -/
def wl (v : Fin 8 → ℤ) : List ℤ := List.ofFn fun i : Fin 8 => Matrix.vecMul v Bk i

/-- A sign pattern of eight wires with an ODD number of minus signs. -/
def patOdd (w : List ℤ) : Bool :=
  decide (w.length = 8) && w.all (fun x => decide (x = 1 ∨ x = -1)) &&
    decide ((w.filter fun x => decide (x = -1)).length % 2 = 1)

/-- Every root is a signed pair of two wires or an odd sign pattern. -/
theorem kinds_k : ∀ v ∈ rootList (k := 8) P8, (pairB (wl v) || patOdd (wl v)) = true := by
  decide +kernel

theorem kinds_card_k :
    ((rootList (k := 8) P8).filter fun v => pairB (wl v)).length = 112 ∧
    ((rootList (k := 8) P8).filter fun v => patOdd (wl v)).length = 128 := by
  constructor <;> decide +kernel

theorem wl_nodup : ((rootList (k := 8) P8).map wl).Nodup := by decide +kernel

/-- **The 112 signed pairs are the old map's 112; none of the 128 patterns is in `WR`.** -/
theorem pairs_same :
    (∀ v ∈ rootList (k := 8) P8, pairB (wl v) = true → wl v ∈ WR) ∧
    (∀ w ∈ WR, pairB w = true → ∃ v ∈ rootList (k := 8) P8, wl v = w) := by
  decide +kernel

theorem patterns_not_in_WR : ∀ v ∈ rootList (k := 8) P8, patOdd (wl v) = true → wl v ∉ WR := by
  decide +kernel

/-- No root has all its wires `+1` on the kept frame as listed. -/
theorem no_allplus_root : ∀ v ∈ rootList (k := 8) P8, wl v ≠ List.replicate 8 1 := by
  decide +kernel

/-- On the map's frame every root's wire sum is a multiple of four ... -/
theorem wire_sum_div_four_map :
    ∀ v ∈ rootList (k := 8) P8, (∑ j, Matrix.vecMul v B j) % 4 = 0 := by decide +kernel

/-- ... on the kept frame as listed some root's is not: the old rule would divide by four. -/
theorem wire_sum_not_div_four_k :
    ∃ v ∈ rootList (k := 8) P8, (∑ j, Matrix.vecMul v Bk j) % 4 ≠ 0 := by decide +kernel

/-! ## (2) The two fours -/

def FirstWiresK (v : Fin 8 → ℤ) : Prop := ∀ i : Fin 8, 4 ≤ (i : ℕ) → Matrix.vecMul v Bk i = 0
def SecondWiresK (v : Fin 8 → ℤ) : Prop := ∀ i : Fin 8, (i : ℕ) < 4 → Matrix.vecMul v Bk i = 0

/-- **The first four of wires is Space's `First4`** (the D4 of nodes 2 to 5), on the kept frame. -/
theorem first_four_is_nodes_2_to_5_k {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    FirstWiresK v ↔ v ∈ Physics.E8.FirstFiveStoreys.First4 := by
  have key : ∀ v ∈ rootList (k := 8) P8, ((∀ i : Fin 8, 4 ≤ (i : ℕ) → Matrix.vecMul v Bk i = 0) ↔
      (v 0 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0)) := by decide +kernel
  have := key v (cert8.mem_rootList.1 hv)
  exact this.trans ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩

/-- **The second four of wires is Space's blind set of the first four**, on the kept frame. -/
theorem second_four_is_blind_k {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    SecondWiresK v ↔ v ∈ Physics.E8.FirstFiveStoreys.Blind Physics.E8.FirstFiveStoreys.First4 := by
  have key : ∀ v ∈ rootList (k := 8) P8, ((∀ i : Fin 8, (i : ℕ) < 4 → Matrix.vecMul v Bk i = 0) ↔
      (∀ r ∈ Physics.E8.FirstFiveStoreys.first4L, Physics.E8.FirstFiveStoreys.pair v r = 0)) := by decide +kernel
  have e : (∀ r ∈ Physics.E8.FirstFiveStoreys.first4L, Physics.E8.FirstFiveStoreys.pair v r = 0) ↔ v ∈ Physics.E8.FirstFiveStoreys.Blind Physics.E8.FirstFiveStoreys.First4 := by
    constructor
    · intro h; exact ⟨hv, fun r hr => h r ((Physics.E8.FirstFiveStoreys.mem_first4L r).2 hr)⟩
    · intro h r hr; exact h.2 r ((Physics.E8.FirstFiveStoreys.mem_first4L r).1 hr)
  exact (key v (cert8.mem_rootList.1 hv)).trans e

/-- **24 + 24 + 192 again** (roots whose kept wires lie in the first four, the second, across),
and across: 64 pairs and 128 patterns. -/
theorem split_count_k :
    ((rootList (k := 8) P8).filter fun v => TwoFoursInE8.inFirst (wl v)).length = 24 ∧
    ((rootList (k := 8) P8).filter fun v => TwoFoursInE8.inSecond (wl v)).length = 24 ∧
    ((rootList (k := 8) P8).filter fun v => TwoFoursInE8.across (wl v)).length = 192 ∧
    (((rootList (k := 8) P8).filter fun v => TwoFoursInE8.across (wl v)).filter
      fun v => pairB (wl v)).length = 64 ∧
    (((rootList (k := 8) P8).filter fun v => TwoFoursInE8.across (wl v)).filter
      fun v => patOdd (wl v)).length = 128 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The same twenty-four wire vectors**: the first four's wire vectors on the kept frame are the
`WR` vectors lying in the first four of wires, and the other way round; likewise the second. -/
theorem fours_lists_k :
    (∀ w ∈ WR, TwoFoursInE8.inFirst w = true → ∃ v ∈ Physics.E8.FirstFiveStoreys.first4L, wl v = w) ∧
    (∀ v ∈ Physics.E8.FirstFiveStoreys.first4L, wl v ∈ WR ∧ TwoFoursInE8.inFirst (wl v) = true) ∧
    (∀ w ∈ WR, TwoFoursInE8.inSecond w = true → ∃ v ∈ Physics.E8.FirstFiveStoreys.blindL, wl v = w) ∧
    (∀ v ∈ Physics.E8.FirstFiveStoreys.blindL, wl v ∈ WR ∧ TwoFoursInE8.inSecond (wl v) = true) := by
  decide +kernel

/-! ### The storeys -/

theorem place_frame_at_roof_k : RoofIsThePlace.IsEightFrameIn 8 uK := kept_isFrame

/-- Eight wires need the roof (cited: any eight wires). -/
theorem eight_wires_need_roof_k {m : ℕ} (hm : m ≤ 7) :
    ¬ ∃ u, RoofIsThePlace.IsEightFrameIn m u := RoofIsThePlace.eight_wires_need_roof hm

theorem first_four_in_storey_five_k {v : Fin 8 → ℤ} (hv : IsRoot E8 v) (h : FirstWiresK v) :
    v ∈ Physics.E8.FirstFiveStoreys.Storey 5 :=
  Physics.E8.FirstFiveStoreys.first4_in_storey_five ((first_four_is_nodes_2_to_5_k hv).1 h)

theorem first_four_not_in_storey_four_k :
    ∃ v : Fin 8 → ℤ, IsRoot E8 v ∧ FirstWiresK v ∧ v ∉ Physics.E8.FirstFiveStoreys.Storey 4 := by
  refine ⟨Pi.single 4 1, IsRoot.simple 4, ?_, ?_⟩
  · have : ∀ i : Fin 8, 4 ≤ (i : ℕ) → Matrix.vecMul (Pi.single 4 1 : Fin 8 → ℤ) Bk i = 0 := by
      decide +kernel
    exact this
  · rintro ⟨_, h⟩
    have := h 4 (by norm_num)
    simp at this

def SecondInStorey (m : ℕ) : Set (Fin 8 → ℤ) := {v | v ∈ Physics.E8.FirstFiveStoreys.Storey m ∧ SecondWiresK v}

theorem second_four_by_storey_k (m : ℕ) (hm : m ≤ 8) :
    (SecondInStorey m).ncard = [0, 0, 0, 0, 0, 0, 0, 6, 24].getD m 0 := by
  rw [← Physics.E8.FirstFiveStoreys.blind_in_storey m hm]
  congr 1
  ext v
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨(second_four_is_blind_k hs.1).1 h, hs⟩
  · rintro ⟨h, hs⟩
    exact ⟨hs, (second_four_is_blind_k hs.1).2 h⟩

/-! ## (3) The place rule: minus a mirror in a root; which root -/

/-- The mirror in a root `r`: `v ↦ v - ⟨v, r⟩ r`. -/
def mirrorAt (r v : Fin 8 → ℤ) : Fin 8 → ℤ := v - Physics.E8.FirstFiveStoreys.pair v r • r

/-- The orientation that makes the old rule a symmetry on the kept frame as listed: wire 4 turned. -/
def epsK : Fin 8 → ℤ := ![1, 1, 1, 1, -1, 1, 1, 1]

theorem epsK_sq : ∀ i, epsK i * epsK i = 1 := by decide

/-- Four times the pairing with `r` is the wire sum of `v`, in the orientation `e` of `r`. -/
theorem four_pair_at {r e : Fin 8 → ℤ} (he : Matrix.vecMul r Bk = e) (v : Fin 8 → ℤ) :
    4 * Physics.E8.FirstFiveStoreys.pair v r = ∑ j, Matrix.vecMul v Bk j * e j := by
  rw [← wire_dot_k, he]; rfl

/-- **The old place rule in the orientation `e` is minus the mirror in `r`**, for any root `r`
(any vector) whose wires on the kept frame are `e` with every `e_i = +-1`, for every vector. -/
theorem place_rule_at {r e : Fin 8 → ℤ} (he : Matrix.vecMul r Bk = e) (hee : ∀ i, e i * e i = 1)
    (v : Fin 8 → ℤ) (i : Fin 8) :
    2 * (∑ j, Matrix.vecMul v Bk j * e j) - 8 * (Matrix.vecMul v Bk i * e i)
      = -8 * (Matrix.vecMul (mirrorAt r v) Bk i * e i) := by
  have h4 := four_pair_at he v
  have h : Matrix.vecMul (mirrorAt r v) Bk i = Matrix.vecMul v Bk i - Physics.E8.FirstFiveStoreys.pair v r * e i := by
    simp only [mirrorAt, Matrix.sub_vecMul, Matrix.smul_vecMul, he, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [h, ← h4]
  have e1 := hee i
  linear_combination (-8 * Physics.E8.FirstFiveStoreys.pair v r) * e1

/-- The old bridge's root, on the kept frame: its wires are `epsK`. -/
theorem rho_wires_k : Matrix.vecMul RoofIsThePlace.rho Bk = epsK := by decide +kernel

/-- **The old place rule on the kept frame (wire 4 turned) is minus the mirror in the SAME root
`rho = (1,3,3,5,4,3,2,1)`.** -/
theorem place_rule_k (v : Fin 8 → ℤ) (i : Fin 8) :
    2 * (∑ j, Matrix.vecMul v Bk j * epsK j) - 8 * (Matrix.vecMul v Bk i * epsK i)
      = -8 * (Matrix.vecMul (mirrorAt RoofIsThePlace.rho v) Bk i * epsK i) :=
  place_rule_at rho_wires_k epsK_sq v i

theorem mirror_rho_keeps :
    ∀ v ∈ rootList (k := 8) P8, mirrorAt RoofIsThePlace.rho v ∈ rootList (k := 8) P8 := by
  decide +kernel

theorem mirrorAt_rho_eq : ∀ v, mirrorAt RoofIsThePlace.rho v = RoofIsThePlace.mirror v :=
  fun _ => rfl

/-- The root of node 6, its wires on the kept frame, and its mirror keeping the 240. -/
def alpha6 : Fin 8 → ℤ := Pi.single 5 1

def e6 : Fin 8 → ℤ := ![1, -1, -1, -1, -1, 1, 1, -1]

theorem e6_sq : ∀ i, e6 i * e6 i = 1 := by decide

theorem alpha6_wires : Matrix.vecMul alpha6 Bk = e6 := by decide +kernel

theorem alpha6_root : IsRoot E8 alpha6 := IsRoot.simple 5

/-- **Orientation by the root of node 6**: the old rule in the amounts `e6_j w_j` is minus the
mirror in node 6's root. -/
theorem place_rule_alpha6 (v : Fin 8 → ℤ) (i : Fin 8) :
    2 * (∑ j, Matrix.vecMul v Bk j * e6 j) - 8 * (Matrix.vecMul v Bk i * e6 i)
      = -8 * (Matrix.vecMul (mirrorAt alpha6 v) Bk i * e6 i) :=
  place_rule_at alpha6_wires e6_sq v i

theorem mirror_alpha6_keeps :
    ∀ v ∈ rootList (k := 8) P8, mirrorAt alpha6 v ∈ rootList (k := 8) P8 := by decide +kernel

/-- Every one of the sixteen keeps node 6's root up to sign. -/
theorem alpha6_kept : ∀ M ∈ ChainSymmetries.chainIsos, M *ᵥ alpha6 = alpha6 ∨ M *ᵥ alpha6 = -alpha6 := by
  decide +kernel

/-- **`rho` is not kept by the sixteen**: only `+1` and `-1` keep it up to sign. -/
theorem rho_stab : ∀ d a b c : Bool,
    (ChainSymmetries.iso d a b c *ᵥ RoofIsThePlace.rho = RoofIsThePlace.rho ∨
      ChainSymmetries.iso d a b c *ᵥ RoofIsThePlace.rho = -RoofIsThePlace.rho) ↔
    (a = false ∧ b = false ∧ c = false) := by decide +kernel

/-- A root kept up to sign by every one of the sixteen. -/
def keptAll (v : Fin 8 → ℤ) : Bool :=
  ChainSymmetries.chainIsos.all fun M => decide (M *ᵥ v = v) || decide (M *ᵥ v = -v)

/-- **16 of the 128 orientation roots (sign patterns on the kept frame) are kept up to sign by all
sixteen** (eight pairs). -/
theorem fixed_orient_count :
    ((rootList (k := 8) P8).filter fun v => patOdd (wl v) && keptAll v).length = 16 := by
  decide +kernel

/-- **All of them lie below the roof** (node 8 coefficient nought): none is `rho`'s kind. -/
theorem fixed_orient_below_roof :
    ∀ v ∈ rootList (k := 8) P8, (patOdd (wl v) && keptAll v) = true → v 7 = 0 := by
  decide +kernel

/-- Node 6's root is one of them. -/
theorem alpha6_is_fixed_orient : patOdd (wl alpha6) = true ∧ keptAll alpha6 = true := by
  decide +kernel

/-! ## (4) The relation between the two bridges -/

/-- The mirror in a vector `a`, as a table of whole numbers. -/
def mirTab (a : Fin 8 → ℤ) : Matrix (Fin 8) (Fin 8) ℤ := 1 - Matrix.vecMulVec a (E8 *ᵥ a)

theorem mirTab_mulVec (a v : Fin 8 → ℤ) : mirTab a *ᵥ v = v - Physics.E8.FirstFiveStoreys.pair v a • a := by
  unfold mirTab
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  simp [Physics.E8.FirstFiveStoreys.pair, dotProduct_comm]

def a1 : Fin 8 → ℤ := ![1, 1, 1, 2, 2, 1, 0, 0]
def b1 : Fin 8 → ℤ := ![1, 1, 2, 2, 1, 1, 0, 0]

theorem a1b1_roots : IsRoot E8 a1 ∧ IsRoot E8 b1 ∧ Physics.E8.FirstFiveStoreys.pair a1 b1 = 0 ∧
    Physics.E8.FirstFiveStoreys.pair a1 RoofIsThePlace.rho = 0 ∧ Physics.E8.FirstFiveStoreys.pair b1 RoofIsThePlace.rho = 0 := by
  refine ⟨cert8.mem_rootList.2 (by decide +kernel), cert8.mem_rootList.2 (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The isometry that carries the map's frame to the kept frame**, as a table. -/
def Mk : Matrix (Fin 8) (Fin 8) ℤ :=
  ChainSymmetries.tbl [[0, 0, 0, 0, 0, -1, 2, 0], [-1, 1, 0, 0, 0, -1, 2, 0],
    [-1, 0, 0, 0, 1, -2, 3, 0], [-2, 0, 0, 1, 0, -2, 4, 0], [-2, 0, 1, 0, 0, -1, 3, 0],
    [-1, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1]]

/-- **`Mk` is the product of the mirrors in two orthogonal roots of storey 6.** -/
theorem Mk_eq : Mk = mirTab a1 * mirTab b1 := by decide +kernel

theorem Mk_sq : Mk * Mk = 1 := by decide +kernel

theorem Mk_form : Mkᵀ * E8 * Mk = E8 := by decide +kernel

theorem Mk_roots : ∀ r ∈ rootList (k := 8) P8, Mk *ᵥ r ∈ rootList (k := 8) P8 := by decide +kernel

theorem Mk_rho : Mk *ᵥ RoofIsThePlace.rho = RoofIsThePlace.rho := by decide +kernel

theorem Mk_first_four : ∀ v ∈ Physics.E8.FirstFiveStoreys.first4L, Mk *ᵥ v ∈ Physics.E8.FirstFiveStoreys.first4L := by decide +kernel

theorem Mk_blind_four : ∀ v ∈ Physics.E8.FirstFiveStoreys.blindL, Mk *ᵥ v ∈ Physics.E8.FirstFiveStoreys.blindL := by decide +kernel

/-- **`Mk` carries the map's wire `i` to the kept frame's wire `i`, for each `i`, with wire 4 turned
over** (written as: the kept wire is the signed image). -/
theorem Mk_wires : ∀ i, uK i = epsK i • (Mk *ᵥ ChainSymmetries.mapFrame i) := by decide +kernel

theorem uP_eq : RoofIsThePlace.uP = ChainSymmetries.mapFrame := by decide +kernel

/-- An isometry of the diagram's form keeps the pairing. -/
theorem pair_iso {M : Matrix (Fin 8) (Fin 8) ℤ} (h : Mᵀ * E8 * M = E8) (v w : Fin 8 → ℤ) :
    Physics.E8.FirstFiveStoreys.pair (M *ᵥ v) (M *ᵥ w) = Physics.E8.FirstFiveStoreys.pair v w := by
  unfold Physics.E8.FirstFiveStoreys.pair
  have e : v ⬝ᵥ (Mᵀ *ᵥ (E8 *ᵥ (M *ᵥ w))) = (M *ᵥ v) ⬝ᵥ (E8 *ᵥ (M *ᵥ w)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  calc (M *ᵥ v) ⬝ᵥ (E8 *ᵥ (M *ᵥ w)) = v ⬝ᵥ (Mᵀ *ᵥ (E8 *ᵥ (M *ᵥ w))) := e.symm
    _ = v ⬝ᵥ ((Mᵀ * E8 * M) *ᵥ w) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = v ⬝ᵥ (E8 *ᵥ w) := by rw [h]

/-- **The same bridge relabelled**: wire `i` of `Mk v` on the kept frame is wire `i` of `v` on the
map's frame, with wire 4's sign changed. -/
theorem wire_transport (v : Fin 8 → ℤ) (i : Fin 8) :
    Matrix.vecMul (Mk *ᵥ v) Bk i = epsK i * Matrix.vecMul v B i := by
  rw [wire_coord_k, RoofIsThePlace.wire_coord, uP_eq, Mk_wires i, Physics.E8.FirstFiveStoreys.pair_smul_right,
    pair_iso Mk_form]

/-- `Mk` is not one of the sixteen: it is no isometry keeping every storey. -/
theorem Mk_not_in_chain : ∀ M ∈ ChainSymmetries.chainIsos, M ≠ Mk := by decide +kernel

theorem Mk_not_chainIso : ¬ ChainSymmetries.IsChainIso Mk := fun h =>
  Mk_not_in_chain Mk (ChainSymmetries.chainIso_iff.1 h) rfl

/-- It keeps storeys 6, 7 and 8 (as lists of roots) ... -/
theorem Mk_keeps_678 : ∀ n ∈ [6, 7, 8], ∀ r ∈ ChainSymmetries.R n,
    Mk *ᵥ r ∈ ChainSymmetries.R n := by decide +kernel

/-- ... and moves each of storeys 1 to 5. -/
theorem Mk_moves_1_to_5 : ∀ n ∈ [1, 2, 3, 4, 5], ∃ r ∈ ChainSymmetries.R n,
    Mk *ᵥ r ∉ ChainSymmetries.R n := by decide +kernel

/-- `M` carries the wires of `u` onto the wires of `u'`, up to sign. -/
def Carries (M : Matrix (Fin 8) (Fin 8) ℤ) (u u' : Fin 8 → Fin 8 → ℤ) : Prop :=
  ∀ i, ∃ j, M *ᵥ u i = u' j ∨ M *ᵥ u i = -(u' j)

instance (M : Matrix (Fin 8) (Fin 8) ℤ) (u u' : Fin 8 → Fin 8 → ℤ) : Decidable (Carries M u u') := by
  unfold Carries; infer_instance

theorem Mk_carries : Carries Mk ChainSymmetries.mapFrame uK := by decide +kernel

/-- None of the sixteen carries the map's frame to the kept frame. -/
theorem no_chain_iso_carries :
    ∀ M ∈ ChainSymmetries.chainIsos, ¬ Carries M ChainSymmetries.mapFrame uK := by decide +kernel

/-- No single mirror in a root of E8 carries the map's frame to the kept frame. -/
theorem no_single_mirror_carries :
    ∀ a ∈ rootList (k := 8) P8, ¬ Carries (mirTab a) ChainSymmetries.mapFrame uK := by
  decide +kernel

/-! ## (5) The count: the sixteen's stabilisers (re-exported and with the orientation root) -/

alias labels_table_c := ChainSymmetries.labels_table
alias stab_mapFrame_c := ChainSymmetries.stab_mapFrame
alias stab_keptFrame_c := ChainSymmetries.stab_keptFrame
alias one_frame_kept_c := ChainSymmetries.one_frame_kept

/-- With the map's frame and the old `rho`: the elements of the sixteen that keep the frame and `rho`
up to sign are exactly `+1` and `-1`. -/
theorem bridge_stab_map_rho : ∀ d a b c : Bool,
    (ChainSymmetries.KeepsWires (ChainSymmetries.iso d a b c) ChainSymmetries.mapFrame ∧
      (ChainSymmetries.iso d a b c *ᵥ RoofIsThePlace.rho = RoofIsThePlace.rho ∨
        ChainSymmetries.iso d a b c *ᵥ RoofIsThePlace.rho = -RoofIsThePlace.rho)) ↔
    (a = false ∧ b = false ∧ c = false) := by decide +kernel

/-- With the kept frame and the old `rho`: again exactly `+1` and `-1`. -/
theorem bridge_stab_kept_rho : ∀ d a b c : Bool,
    (ChainSymmetries.KeepsWires (ChainSymmetries.iso d a b c) uK ∧
      (ChainSymmetries.iso d a b c *ᵥ RoofIsThePlace.rho = RoofIsThePlace.rho ∨
        ChainSymmetries.iso d a b c *ᵥ RoofIsThePlace.rho = -RoofIsThePlace.rho)) ↔
    (a = false ∧ b = false ∧ c = false) := by decide +kernel

/-- With the kept frame and node 6's root: all sixteen keep both (a single setting). -/
theorem bridge_stab_kept_alpha6 : ∀ d a b c : Bool,
    ChainSymmetries.KeepsWires (ChainSymmetries.iso d a b c) uK ∧
      (ChainSymmetries.iso d a b c *ᵥ alpha6 = alpha6 ∨
        ChainSymmetries.iso d a b c *ᵥ alpha6 = -alpha6) := by decide +kernel

#print axioms wire_transport
#print axioms place_rule_k
#print axioms second_four_by_storey_k
#print axioms Mk_not_chainIso

end Mixed.Bridge.PlaceOnTheKeptFrame
