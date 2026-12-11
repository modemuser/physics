import Mixed.Bridge.RoundsOnTwoBlocks

/-!
# Matched lines: is the matching of the old place's links forced? (bridge, 28 Nov)

**Records:** CRY-203
**Shows:**
- §1 The family. `Rel C` says `C T_q = B_q C` for `q = i, j, k` (`T_q` of `RoundsOnTwoBlocks`, `B_q` the old `L1, L2, L3` on the links numbered as there; `Bl` is the same eight-by-eight table written out, `Bl_eq`). `bas_rel`, `bas_row0`: eight explicit tables `Bas k`, each in the family, with row 0 the `k`-th unit row.
- §2 Events of two. `Ev C i`: row `i` is plus or minus one line of block 1 plus plus or minus one line of block 2.
- §3 The event of two, signs. `event_twice`: `(x, y) -> (x + y, x - y)` done twice is `(2 x, 2 y)`. `H0`: the event of two on the pairs of lines `(i, i + 4)`, `H0_twice : H0 H0 = 2`.
- §4 The mass pairing. `smat_support`: `Smat` joins line `i` to line `i + 4` (the identity matching), which is NOT one of the four, so no event of two on the pairs the mass pairing swaps is a solution.
- §5 The old place rule through the table. `Sx` is the old `scatter8` (`2 sum - 8 own`) on the numbered links (`Sx_eq`). `rule_through_Cm`: `Sx Cm = Cm Rtab`, `Rtab` literal (`Cm⁻¹ Sx Cm`).
**Does not show:**
- Everything `RoundsOnTwoBlocks` puts in (the frame `F_v0`, left on block 1 and right on block 2, the three axes matched to `i, j, k`, the numbering of `Link`); that the old links are the entries `y = Cm x`; "event of two" read as a row with one nonzero entry `+-1` in each block (a table property: nothing here is a net.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.MatchedLines

open Matrix Mixed.Bridge.RoundsOnTwoBlocks Mixed.Bridge.TwoThrees Physics.Tick Physics.Particles Physics.E8
  Physics.Tick.ThreeSixtyFours Physics.Particles.SpinInTheBlocks Physics.Particles.MassExchangesBlocks
  Physics.E8.FirstFiveStoreys

/-! ## §1 The family -/

theorem mm8_apply (A B : M8) (i j : Fin 8) : mm8 A B i j = ∑ k, A i k * B k j := by
  unfold mm8; rw [Fin.sum_univ_def]

/-- `B_q`, the old `L1, L2, L3` on the links numbered `n = 4 b1 + 2 b2 + b3`, written out. -/
def BlL : List (List (List ℤ)) :=
  [ [[0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, -1], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0]],
    [[0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0]],
    [[0, -1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 1, 0]] ]

def Bl (q : Fin 3) : M8 := fun i j => ((BlL.getD q.val []).getD i.val []).getD j.val 0

theorem Bl_eq : ∀ q i j, Bl q i j = Bq q i j := by
  unfold Bl BlL Bq Lold TopDown.Rule.RoundsAsTurns.L1 TopDown.Rule.RoundsAsTurns.L2 TopDown.Rule.RoundsAsTurns.L3
    TopDown.Rule.RoundsAsTurns.sg
  decide +kernel

/-- `C T_q = B_q C` for the three units. -/
abbrev Rel (C : M8) : Prop := ∀ q : Fin 3, ∀ i j : Fin 8, mm8 C (Tq q) i j = mm8 (Bl q) C i j

theorem Cm_rel : Rel Cm := by
  intro q i j
  have e : Bl q = Bq q := funext fun a => funext fun b => Bl_eq q a b
  rw [e]
  exact change_of_basis q i j

/-- Eight tables of the family, `Bas k` has row 0 the `k`-th unit row. -/
def BasL : List (List (List ℤ)) :=
  [ [[1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 1, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 1, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1]] ]

def Bas (k : Fin 8) : M8 := fun i j => ((BasL.getD k.val []).getD i.val []).getD j.val 0

theorem bas_rel : ∀ k : Fin 8, Rel (Bas k) := by decide +kernel

theorem bas_row0 : ∀ k j : Fin 8, Bas k 0 j = if k = j then 1 else 0 := by decide +kernel

/-- The combination `sum_k r_k Bas k`. -/
def Fam (r : Fin 8 → ℤ) : M8 := fun i j => ∑ k : Fin 8, r k * Bas k i j

theorem fam_row0 (r : Fin 8 → ℤ) (j : Fin 8) : Fam r 0 j = r j := by
  simp [Fam, bas_row0]

theorem fam_rel (r : Fin 8 → ℤ) : Rel (Fam r) := by
  intro q i j
  rw [mm8_apply, mm8_apply]
  have key : ∀ m, ∑ k, Bas m i k * Tq q k j = ∑ k, Bl q i k * Bas m k j := by
    intro m
    have := bas_rel m q i j
    rwa [mm8_apply, mm8_apply] at this
  have e1 : ∑ k, Fam r i k * Tq q k j = ∑ m, r m * ∑ k, Bas m i k * Tq q k j := by
    calc ∑ k, Fam r i k * Tq q k j
        = ∑ k, ∑ m, r m * (Bas m i k * Tq q k j) := by
          simp only [Fam, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ m, ∑ k, r m * (Bas m i k * Tq q k j) := Finset.sum_comm
      _ = ∑ m, r m * ∑ k, Bas m i k * Tq q k j := by simp only [Finset.mul_sum]
  have e2 : ∑ k, Bl q i k * Fam r k j = ∑ m, r m * ∑ k, Bl q i k * Bas m k j := by
    calc ∑ k, Bl q i k * Fam r k j
        = ∑ k, ∑ m, r m * (Bl q i k * Bas m k j) := by
          simp only [Fam, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ m, ∑ k, r m * (Bl q i k * Bas m k j) := Finset.sum_comm
      _ = ∑ m, r m * ∑ k, Bl q i k * Bas m k j := by simp only [Finset.mul_sum]
  rw [e1, e2]
  exact Finset.sum_congr rfl fun m _ => by rw [key m]

/-- Where `B_q` sends a link: the one neighbour `nb q s` (sign `q` flipped). -/
def nb : Fin 3 → Fin 8 → Fin 8 :=
  ![![4, 5, 6, 7, 0, 1, 2, 3], ![2, 3, 0, 1, 6, 7, 4, 5], ![1, 0, 3, 2, 5, 4, 7, 6]]

theorem bl_row : ∀ q s t, t ≠ nb q s → Bl q s t = 0 := by decide +kernel

theorem bl_unit : ∀ q s, Bl q s (nb q s) = 1 ∨ Bl q s (nb q s) = -1 := by decide +kernel

/-- One relation carries a zero row to the zero row of the neighbour. -/
theorem step {D : M8} (hD : Rel D) (q : Fin 3) (s : Fin 8) (hs : ∀ j, D s j = 0) (j : Fin 8) :
    D (nb q s) j = 0 := by
  have h := hD q s j
  rw [mm8_apply, mm8_apply] at h
  have hl : ∑ k, D s k * Tq q k j = 0 := by simp [hs]
  have hr : ∑ t, Bl q s t * D t j = Bl q s (nb q s) * D (nb q s) j := by
    apply Finset.sum_eq_single (nb q s)
    · intro t _ ht
      rw [bl_row q s t ht]
      simp
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  have h2 := hl.symm.trans (h.trans hr)
  rcases bl_unit q s with h1 | h1 <;> rw [h1] at h2 <;> linarith

/-- A table of the family with zero row 0 is zero. -/
theorem rel_zero_rows {D : M8} (hD : Rel D) (h0 : ∀ j, D 0 j = 0) : ∀ s j, D s j = 0 := by
  have z4 := step hD 0 0 h0
  have z2 := step hD 1 0 h0
  have z1 := step hD 2 0 h0
  have z3 := step hD 2 2 z2
  have z5 := step hD 2 4 z4
  have z6 := step hD 1 4 z4
  have z7 := step hD 2 6 z6
  intro s j
  fin_cases s
  · exact h0 j
  · exact z1 j
  · exact z2 j
  · exact z3 j
  · exact z4 j
  · exact z5 j
  · exact z6 j
  · exact z7 j

/-- **Every table of the family is the combination of the eight, with the first row as coordinates.** -/
theorem rel_span {C : M8} (hC : Rel C) : ∀ i j, C i j = Fam (C 0) i j := by
  have hD : Rel (fun i j => C i j - Fam (C 0) i j) := by
    intro q i j
    have h1 := hC q i j
    have h2 := fam_rel (C 0) q i j
    rw [mm8_apply, mm8_apply] at h1 h2 ⊢
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    linarith
  have h0 : ∀ j, (fun i j => C i j - Fam (C 0) i j) 0 j = 0 := by
    intro j
    simp [fam_row0]
  intro i j
  have := rel_zero_rows hD h0 i j
  have h3 : C i j - Fam (C 0) i j = 0 := this
  linarith

/-- **The family has dimension 8**: a table is in it exactly when it is the combination of the eight
`Bas k` with its own first row as coefficients (and `fam_row0`: the coefficients are read off row 0, so the eight are
independent). -/
theorem family_dim (C : M8) : Rel C ↔ ∀ i j, C i j = Fam (C 0) i j := by
  constructor
  · exact rel_span
  · intro h q i j
    have e : C = Fam (C 0) := funext fun a => funext fun b => h a b
    rw [e]
    exact fam_rel (C 0) q i j

/-! ## §2 Events of two: all of them -/

/-- Plus one, or minus one for `true`. -/
def sgn (x : Bool) : ℤ := if x then -1 else 1

/-- The first row `sgn x e_a + sgn y e_(4+b)`: one line of block 1, one of block 2. -/
def rvec (a b : Fin 4) (x y : Bool) : Fin 8 → ℤ := fun k =>
  (if k.val = a.val then sgn x else 0) + (if k.val = 4 + b.val then sgn y else 0)

def Cf (a b : Fin 4) (x y : Bool) : M8 := Fam (rvec a b x y)

/-- Row `i` is plus or minus one line of block 1 plus plus or minus one line of block 2. -/
abbrev Ev (C : M8) (i : Fin 8) : Prop :=
  ∃ a b : Fin 4, ∃ x y : Bool, ∀ j : Fin 8, C i j = rvec a b x y j

theorem cf_rel (a b : Fin 4) (x y : Bool) : Rel (Cf a b x y) := fam_rel _

theorem cf_row0 (a b : Fin 4) (x y : Bool) (j : Fin 8) : Cf a b x y 0 j = rvec a b x y j :=
  fam_row0 _ j

/-- **Row 0 an event of two, and the three relations, force the whole table to be one of 64.** -/
theorem events_forced {C : M8} (hC : Rel C) (h0 : Ev C 0) :
    ∃ a b : Fin 4, ∃ x y : Bool, ∀ i j, C i j = Cf a b x y i j := by
  obtain ⟨a, b, x, y, h⟩ := h0
  refine ⟨a, b, x, y, fun i j => ?_⟩
  rw [rel_span hC i j]
  have e : C 0 = rvec a b x y := funext h
  rw [e]
  rfl

/-- **All eight rows of each of the 64 are events of two.** -/
theorem cf_ev : ∀ a b : Fin 4, ∀ x y : Bool, ∀ i, Ev (Cf a b x y) i := by decide +kernel

/-- **Each of the 64 has `C Cᵀ = 2` and `Cᵀ C = 2`**: an event of two done twice gives back twice what went in. -/
theorem cf_orth : ∀ a b : Fin 4, ∀ x y : Bool, ∀ i j,
    mm8 (Cf a b x y) (fun p q => Cf a b x y q p) i j = 2 * one8 i j ∧
    mm8 (fun p q => Cf a b x y q p) (Cf a b x y) i j = 2 * one8 i j := by decide +kernel

/-- The 64 are different (the first rows are). -/
theorem cf_inj : ∀ a b a' b' : Fin 4, ∀ x y x' y' : Bool,
    (∀ j, Cf a b x y 0 j = Cf a' b' x' y' 0 j) → (a = a' ∧ b = b' ∧ x = x' ∧ y = y') := by
  decide +kernel

theorem cm_is_cf : ∀ i j, Cm i j = Cf 2 0 false false i j := by decide +kernel

/-- The old table is an event-of-two solution, and any event-of-two solution is one of the 64. -/
theorem events_iff (C : M8) : (Rel C ∧ Ev C 0) ↔ ∃ a b : Fin 4, ∃ x y : Bool, ∀ i j, C i j = Cf a b x y i j := by
  constructor
  · rintro ⟨h1, h2⟩
    exact events_forced h1 h2
  · rintro ⟨a, b, x, y, h⟩
    have e : C = Cf a b x y := funext fun i => funext fun j => h i j
    rw [e]
    exact ⟨cf_rel a b x y, cf_ev a b x y 0⟩

/-! ### The matchings -/

/-- Some row uses line `a` of block 1 and line `b` of block 2. -/
abbrev Matched (C : M8) (a b : Fin 4) : Prop :=
  ∃ i : Fin 8, C i ⟨a.val, by have := a.isLt; omega⟩ ≠ 0 ∧ C i ⟨4 + b.val, by have := b.isLt; omega⟩ ≠ 0

/-- The four matchings: entry `a` is the block-2 wire matched to wire `a` of block 1. -/
def pis : List (List ℕ) := [[0, 1, 3, 2], [3, 2, 0, 1], [1, 0, 2, 3], [2, 3, 1, 0]]

/-- **Exactly four matchings occur among the 64.** -/
theorem matchings : ∀ a b : Fin 4, ∀ x y : Bool, ∃ m : Fin 4, ∀ c d : Fin 4,
    Matched (Cf a b x y) c d ↔ (pis.getD m.val []).getD c.val 0 = d.val := by decide +kernel

theorem matchings_attained : ∀ m : Fin 4, ∃ a b : Fin 4, ∃ x y : Bool, ∀ c d : Fin 4,
    Matched (Cf a b x y) c d ↔ (pis.getD m.val []).getD c.val 0 = d.val := by decide +kernel

/-- **The old matching (0,7), (1,6), (2,4), (3,5) is the second one.** -/
theorem cm_matching : ∀ c d : Fin 4, Matched Cm c d ↔ (pis.getD 1 []).getD c.val 0 = d.val := by
  decide +kernel

/-- **The four are the wire exchange `(2 3)` followed by the Klein four** (the permutations of the first four's mirrors on one block). -/
theorem pis_coset :
    pis = ([[0, 1, 2, 3], [3, 2, 1, 0], [1, 0, 3, 2], [2, 3, 0, 1]] : List (List ℕ)).map
      (fun k => ([0, 1, 2, 3] : List ℕ).map fun a => k.getD (([0, 1, 3, 2] : List ℕ).getD a 0) 0) := by
  decide +kernel

/-- Inversions of a list of four. -/
def invs (l : List ℕ) : ℕ :=
  ((List.range 4).map fun i => ((List.range 4).filter fun j => i < j ∧ l.getD i 0 > l.getD j 0).length).sum

/-- **All four are odd permutations of the wires.** -/
theorem pis_odd : ∀ l ∈ pis, invs l % 2 = 1 := by decide +kernel

theorem identity_not_matching : ([0, 1, 2, 3] : List ℕ) ∉ pis := by decide +kernel

/-- The four wires' permutations of the crystal's mirrors `L_q` on block 1 are the Klein four above
(`Pt` of `RoundsOnTwoBlocks`, block 1). -/
theorem klein_is_Pt : ∀ q : Fin 3, ∀ v : Fin 4,
    (Pt false true q ⟨v.val, by have := v.isLt; omega⟩).val =
      ((([[3, 2, 1, 0], [1, 0, 3, 2], [2, 3, 0, 1]] : List (List ℕ)).getD q.val []).getD v.val 0) := by
  decide +kernel

/-! ### One orbit of the crystal's own units -/

def idLit : List ℤ := [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]

/-- Right units on block 1: the identity and `R_i, R_j, R_k`. -/
def Xt (i : Fin 4) : List ℤ := ![idLit, RLit 0, RLit 1, RLit 2] i

/-- Left units on block 2: the identity and `L_i, L_j, L_k`. -/
def Yt (i : Fin 4) : List ℤ := ![idLit, LLit 0, LLit 1, LLit 2] i

/-- The 64 tables: `+-R` on block 1, `+-L` on block 2 (units of the other hand). -/
def Zg (i1 : Fin 4) (s : Bool) (i2 : Fin 4) (t : Bool) : M8 :=
  blk8 ((Xt i1).map fun a => sgn s * a) ((Yt i2).map fun a => sgn t * a)

/-- **They commute with the three units `T_q`.** -/
theorem Zg_comm : ∀ i1 s i2 t, ∀ q : Fin 3, ∀ i j, mm8 (Zg i1 s i2 t) (Tq q) i j = mm8 (Tq q) (Zg i1 s i2 t) i j := by
  decide +kernel

/-- **Each `Cm Z` is a solution.** -/
theorem torsor_into : ∀ i1 s i2 t, ∃ a b : Fin 4, ∃ x y : Bool,
    ∀ i j, mm8 Cm (Zg i1 s i2 t) i j = Cf a b x y i j := by decide +kernel

/-- **Each solution is `Cm Z` for some `Z`.** -/
theorem torsor_onto : ∀ a b : Fin 4, ∀ x y : Bool, ∃ i1 s i2 t,
    ∀ i j, Cf a b x y i j = mm8 Cm (Zg i1 s i2 t) i j := by decide +kernel

/-- **Different `Z` give different `Cm Z`.** So the 64 solutions are one orbit, simply transitive. -/
theorem torsor_inj : ∀ i1 s i2 t i1' s' i2' t',
    (∀ i j, mm8 Cm (Zg i1 s i2 t) i j = mm8 Cm (Zg i1' s' i2' t') i j) →
      (i1 = i1' ∧ s = s' ∧ i2 = i2' ∧ t = t') := by decide +kernel

/-! ## §3 The event of two and its signs -/

theorem event_twice (x y : ℤ) : (x + y) + (x - y) = 2 * x ∧ (x + y) - (x - y) = 2 * y := by
  constructor <;> ring

/-- The event of two on the pairs of lines `(i, i + 4)`: `x_i + x_(i+4)`, `x_i - x_(i+4)`. -/
def H0 : M8 := fun i j =>
  if i.val < 4 then (if j = i ∨ j.val = i.val + 4 then 1 else 0)
  else (if j.val + 4 = i.val then 1 else if j = i then -1 else 0)

theorem H0_twice : ∀ i j, mm8 H0 H0 i j = 2 * one8 i j := by decide +kernel

/-- A signed exchange of the eight rows. -/
def Rs0 : M8 := fun i j => ([[1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, -1, 0, 0, 0]].getD i.val []).getD j.val 0

theorem Rs0_orth : (∀ i j, mm8 Rs0 (fun p q => Rs0 q p) i j = one8 i j) ∧
    ∀ i j, Rs0 i j = 0 ∨ Rs0 i j = 1 ∨ Rs0 i j = -1 := by decide +kernel

def swapLit : List ℤ := [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0]

/-- **The exchange of wires 2 and 3 is the table of a mirror of the first four on the four numbers.** -/
theorem swap_is_mirror : ∃ r ∈ first4L, flat (Mr r) = swapLit := by decide +kernel

def swapM : M4 := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

theorem swap_is_mirror_matrix : ∃ r ∈ first4L, Mr r = swapM := by decide +kernel

/-- Its action on any vector: `pf` of the mirror is that table (the crystal's `pf_mir`). -/
theorem swap_acts : ∃ r ∈ first4L, ∀ v, pf (mir r v) = swapM *ᵥ pf v := by
  obtain ⟨r, hr, h⟩ := swap_is_mirror_matrix
  exact ⟨r, hr, fun v => by rw [pf_mir hr v, h]⟩

/-- **The old table as an event of two on lines `(i, i + 4)`**, after `R_i` on block 1 and the wire exchange on block 2. -/
theorem Cm_decomp : ∀ i j, Cm i j = mm8 Rs0 (mm8 H0 (blk8 (RLit 0) swapLit)) i j := by decide +kernel

theorem c00_decomp : ∀ i j, Cf 0 0 false false i j = mm8 Rs0 (mm8 H0 (blk8 idLit swapLit)) i j := by decide +kernel

/-- **The old matching is the exchange's matching times one commutant element** (a right unit `R_i` on block 1). -/
theorem cm_is_c00_z : ∀ i j, Cm i j = mm8 (Cf 0 0 false false) (Zg 1 false 0 false) i j := by decide +kernel

/-- The relative sign of a row: product of its block-1 entry and its block-2 entry. -/
def relsign (C : M8) (i : Fin 8) : ℤ :=
  (∑ j : Fin 8, if j.val < 4 then C i j else 0) * (∑ j : Fin 8, if 4 ≤ j.val then C i j else 0)

abbrev SameSupp (C : M8) (i j : Fin 8) : Prop := ∀ k, (C i k ≠ 0 ↔ C j k ≠ 0)

/-- **Every row shares its two lines with exactly one other row.** -/
theorem pair_exists : ∀ a b : Fin 4, ∀ x y : Bool, ∀ i,
    (Finset.univ.filter fun j : Fin 8 => j ≠ i ∧ SameSupp (Cf a b x y) i j).card = 1 := by decide +kernel

/-- **The two rows of a pair have opposite relative signs: one sum, one difference. Forced, in all 64.** -/
theorem pair_signs : ∀ a b : Fin 4, ∀ x y : Bool, ∀ i j, i ≠ j → SameSupp (Cf a b x y) i j →
    relsign (Cf a b x y) i = - relsign (Cf a b x y) j := by decide +kernel

/-- **Which row of the pair is the sum is free: it is right multiplication by `gam = T_i T_j T_k`.** -/
theorem flip_gam : ∀ a b : Fin 4, ∀ x y : Bool, ∀ i j,
    Cf a b (!x) y i j = mm8 (Cf a b x y) gam i j := by decide +kernel

/-- On the old side: `Cm gam` is the old three units multiplied, times `Cm`. -/
theorem flip_old : ∀ i j, mm8 Cm gam i j = mm8 (mm8 (Bq 0) (mm8 (Bq 1) (Bq 2))) Cm i j := by decide +kernel

/-! ## §4 The mass pairing and the matching -/

/-- **The mass pairing joins line `i` to line `i + 4`: the identity matching.** -/
theorem smat_support : ∀ i j : Fin 8, Smat i j ≠ 0 ↔ j.val = (i.val + 4) % 8 := by decide +kernel

abbrev Symm (C : M8) : Prop := ∀ c d : Fin 4, Matched C c d ↔ Matched C d c

/-- **A matching is carried to itself by the mass pairing (a block swap `c <-> d`) only when it is symmetric: exactly half of the 64.** -/
theorem symm_half :
    (Finset.univ.filter fun s : Fin 4 × Fin 4 × Bool × Bool => Symm (Cf s.1 s.2.1 s.2.2.1 s.2.2.2)).card = 32 := by
  decide +kernel

theorem cm_not_symm : ¬ Symm Cm := by decide +kernel

/-! ## §5 The old place rule through the table -/

/-- The old `scatter8` on the numbered links. -/
def Sx : M8 := fun i j => TopDown.Rule.TickAsRounds.scatter8 (ix i) (ix j)

theorem Sx_eq : ∀ i j, Sx i j = 2 - (if i = j then 8 else 0) := by
  unfold Sx TopDown.Rule.TickAsRounds.scatter8
  decide +kernel

/-- `Cm⁻¹ Sx Cm` as a table. -/
def Rtab : M8 := fun i j => ([[-4, -4, 0, 0, -4, 4, 0, 0], [-4, -4, 0, 0, 4, -4, 0, 0], [0, 0, -8, 0, 0, 0, 0, 0], [0, 0, 0, -8, 0, 0, 0, 0], [-4, 4, 0, 0, -4, -4, 0, 0], [4, -4, 0, 0, -4, -4, 0, 0], [0, 0, 0, 0, 0, 0, -8, 0], [0, 0, 0, 0, 0, 0, 0, -8]].getD i.val []).getD j.val 0

/-- **The old rule, on the eight lines, is `Rtab`: `Sx Cm = Cm Rtab`.** -/
theorem rule_through_Cm : ∀ i j, mm8 Sx Cm i j = mm8 Cm Rtab i j := by
  unfold Sx TopDown.Rule.TickAsRounds.scatter8
  decide +kernel

/-- The column sums of a table. -/
def csum (C : M8) (j : Fin 8) : ℤ := ∑ i : Fin 8, C i j

/-- Minus eight times one, plus `c cᵀ`, `c` the column sums: minus eight times the mirror in `c`. -/
def RM (C : M8) : M8 := fun i j => -8 * one8 i j + csum C i * csum C j

theorem Rtab_mirror : ∀ i j, Rtab i j = RM Cm i j := by decide +kernel

/-- `c = Cmᵀ 1 = (-2, 2, 0, 0, 2, -2, 0, 0)`. -/
theorem rR_colsum : ∀ j : Fin 8, csum Cm j = (![-2, 2, 0, 0, 2, -2, 0, 0] : Fin 8 → ℤ) j := by decide +kernel

theorem Rtab_sq : ∀ i j, mm8 Rtab Rtab i j = 64 * one8 i j := by decide +kernel

/-- **For all 64 solutions the old rule is `-8` times the mirror in the vector of column sums.** -/
theorem rule_all_seeds : ∀ a b : Fin 4, ∀ x y : Bool, ∀ i j,
    mm8 Sx (Cf a b x y) i j = mm8 (Cf a b x y) (RM (Cf a b x y)) i j := by
  unfold Sx TopDown.Rule.TickAsRounds.scatter8
  decide +kernel

/-- **Two nonzero entries in each block, always.** -/
theorem rule_support : ∀ a b : Fin 4, ∀ x y : Bool,
    (Finset.univ.filter fun j : Fin 8 => j.val < 4 ∧ csum (Cf a b x y) j ≠ 0).card = 2 ∧
    (Finset.univ.filter fun j : Fin 8 => 4 ≤ j.val ∧ csum (Cf a b x y) j ≠ 0).card = 2 := by decide +kernel

/-- **It reaches from block 1 to block 2: never a turn inside each block.** -/
theorem rule_mixes : ∀ a b : Fin 4, ∀ x y : Bool, ∃ i j : Fin 8, i.val < 4 ∧ 4 ≤ j.val ∧ RM (Cf a b x y) i j ≠ 0 := by
  decide +kernel

/-- **One line from each matched pair carries the vector** (exactly one of the two). -/
theorem rule_one_per_pair : ∀ a b : Fin 4, ∀ x y : Bool, ∀ c d : Fin 4, Matched (Cf a b x y) c d →
    ((csum (Cf a b x y) ⟨c.val, by have := c.isLt; omega⟩ ≠ 0) ↔
      ¬ (csum (Cf a b x y) ⟨4 + d.val, by have := d.isLt; omega⟩ ≠ 0)) := by decide +kernel

/-- **Trace `-48` for all 64: a reflection (eigenvalues `-8` seven times, `+8` once).** -/
theorem RM_trace : ∀ a b : Fin 4, ∀ x y : Bool, ∑ i : Fin 8, RM (Cf a b x y) i i = -48 := by decide +kernel

theorem Smat_trace : ∑ i : Fin 8, Smat i i = 0 := by decide +kernel

theorem gam_trace : ∑ i : Fin 8, gam i i = 0 := by decide +kernel

theorem Rtab_not_swap : ∀ c : ℤ, ¬ ∀ i j, Rtab i j = c * Smat i j := by
  intro c h
  have h22 := h 2 2
  have e1 : Rtab 2 2 = -8 := by decide +kernel
  have e2 : Smat 2 2 = 0 := by decide +kernel
  rw [e1, e2] at h22
  omega

theorem Rtab_not_gam : ∀ c : ℤ, ¬ ∀ i j, Rtab i j = c * gam i j := by
  intro c h
  have h01 := h 0 1
  have e1 : Rtab 0 1 = -4 := by decide +kernel
  have e2 : gam 0 1 = 0 := by decide +kernel
  rw [e1, e2] at h01
  omega

theorem Rtab_not_one : ∀ c : ℤ, ¬ ∀ i j, Rtab i j = c * one8 i j := by
  intro c h
  have h01 := h 0 1
  have e1 : Rtab 0 1 = -4 := by decide +kernel
  have e2 : one8 0 1 = 0 := by decide +kernel
  rw [e1, e2] at h01
  omega

theorem mass_not_commute : ∃ i j : Fin 8, mm8 Smat Rtab i j ≠ mm8 Rtab Smat i j := by decide +kernel

#print axioms family_dim
#print axioms events_forced
#print axioms cf_orth
#print axioms matchings
#print axioms pis_coset
#print axioms torsor_onto
#print axioms torsor_inj
#print axioms swap_is_mirror
#print axioms cm_is_c00_z
#print axioms pair_signs
#print axioms flip_gam
#print axioms symm_half
#print axioms rule_through_Cm
#print axioms rule_all_seeds
#print axioms RM_trace
#print axioms Rtab_not_swap

end Mixed.Bridge.MatchedLines
