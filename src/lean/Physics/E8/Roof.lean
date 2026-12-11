import Physics.E8.Ground
import Physics.E8.RootsAsPieces

/-!
# The roof: the step E7 to E8, the closing node, and the blind chain

**Records:** CRY-016, CRY-019, CRY-268
**Shows:**
- `closing_isRoot`, `closing_pairs`, `closing norm`: the closing root is a root of length two, pairs to nought with nodes 1 to 7 and to -1 with node 8: it hangs on node 8 alone.
- `roof_split` (re-export): the roof's grades 1, 56, 126, 56, 1 (126 + 7 = 133, 3, 2 x 56, all 248), the 56 doublets, the slab of the roof is every root of nonzero grade.
- `eight_sign_bits` (re-export): a root up to sign is a pattern of eight bits (120 patterns), at most eight independent; `two_forty_eight` (re-export): 240 and 240 + 8 = 248.
- `determinants_low`: the determinants of the Cartan matrices of storeys 1 to 5 are 2, 4, 6, 5, 4 (finite check, `decide +kernel`). Storeys 6 to 8 (3, 2, 1: the roof alone its own dual, MAT-131) are NOT shown here: the kernel check over permutations did not finish in many minutes.
- `marks_sum`, `coxeter_fifteen`: the marks of the highest root 2, 3, 4, 6, 5, 4, 3, 2 add to 29, one more for the closing node makes 30; the 15th power of the Coxeter element is minus the identity (re-export of `RootsAsPieces.cox8_int`).
**Does not show:**
- E8 and the order of its nodes (as `Ground`).
- `closing := -θ`: the closing or affine node ("the loop's own period" in the model's words; the label "affine node" is textbook, the loop is the model's reading). Only its pairings are proved.
- `colourNodes`, `weakNode`: nodes 1 and 3 are colour, node 2 is weak (the plan's put-in (iii); the model's reading, "colour beside weak").
- `hyperY`: "the hub's ceiling" read as the direction of storey 4 that nodes 1, 2, 3 do not see (textbook: the U(1) left when node 4 is cut out of SU(5); the model's "hypercharge", with the hub as "our reading"). `hyperY_unique` proves it is the only such direction up to scale.
**Rests on:** none (mathematics only)
-/

namespace Physics.E8.Roof

open Physics.E8.Storeys Matrix Physics.E8.Ground

/-! ## Objects -/

/-- The diagram's form on the eight coordinates: `v ⬝ w` with the Cartan matrix of E8. -/
def pair (v w : Fin 8 → ℤ) : ℤ := v ⬝ᵥ (E8 *ᵥ w)

/-- The simple root of node `j + 1` (Bourbaki order). -/
def node (j : Fin 8) : Fin 8 → ℤ := Pi.single j 1

/-- The same with a natural index (zero when out of range): used to write chains of nodes. -/
def nodeAt (j : ℕ) : Fin 8 → ℤ := fun i => if (i : ℕ) = j then 1 else 0

/-- **Put in.** The closing (affine) node: minus the highest root. Textbook label; "the loop's own
period" is the tower's reading. -/
def closing : Fin 8 → ℤ := -θ

/-- The pairing condition of blindness to storey `n`: pairs to nought with nodes 1 to `n`. -/
abbrev BlindCond (n : ℕ) (v : Fin 8 → ℤ) : Prop := ∀ j : Fin 8, (j : ℕ) < n → pair v (node j) = 0

/-- The roots blind to storey `n`: the roots of E8 that pair to nought with every root of storey
`n`. (The plan's `blind n`; "leftover" in the plan's working word.) -/
def Blind (n : ℕ) : Set (Fin 8 → ℤ) := {v | IsRoot E8 v ∧ ∀ w ∈ Storey n, pair v w = 0}

/-- **Put in.** Colour: nodes 1 and 3 (indices 0 and 2). The plan's put-in (iii); the tower's
reading, status "textbook" for SU(3) inside the A4 of storey 4, "our reading" for the names. -/
def colourNodes : List (Fin 8) := [0, 2]

/-- **Put in.** Weak: node 2 (index 1). The tower's reading ("the step adds the weak SU(2)"). -/
def weakNode : Fin 8 := 1

/-- **Put in.** Hypercharge as the direction of storey 4 that nodes 1, 2, 3 do not see: in simple
root coordinates `(2, 3, 4, 6, 0, 0, 0, 0)` (the first four marks of the highest root; unique up to
scale, `hyperY_unique`). Textbook for the U(1) in SU(5) beyond SU(3) x SU(2); "the hub's ceiling" is
the tower's reading. -/
def hyperY : Fin 8 → ℤ := ![2, 3, 4, 6, 0, 0, 0, 0]

/-- The roots that pair to nought with colour, weak and `hyperY` (the plan's S3 set, reading A). -/
def Leftover : Set (Fin 8 → ℤ) :=
  {v | IsRoot E8 v ∧ pair v (node 0) = 0 ∧ pair v (node 2) = 0 ∧ pair v (node 1) = 0 ∧
    pair v hyperY = 0}

/-- The same with "hypercharge" read as the ceiling of step 3 (the coefficient on node 4)
being nought (reading B). -/
def LeftoverCeil : Set (Fin 8 → ℤ) :=
  {v | IsRoot E8 v ∧ pair v (node 0) = 0 ∧ pair v (node 2) = 0 ∧ pair v (node 1) = 0 ∧
    ceiling 3 v = 0}

/-- The positive roots of the chain `b`: every run of neighbours added up. -/
def runs (b : List (Fin 8 → ℤ)) : List (Fin 8 → ℤ) :=
  (List.range b.length).flatMap fun i =>
    (List.range (b.length - i)).map fun d => ((b.drop i).take (d + 1)).sum

/-- The roots of type A of the chain `b`: the runs and their negatives. -/
def chainRoots (b : List (Fin 8 → ℤ)) : List (Fin 8 → ℤ) := runs b ++ (runs b).map Neg.neg

/-- The chain made by nodes `n + 2` to 8 and the closing node. -/
def chainOf (n : ℕ) : List (Fin 8 → ℤ) :=
  (List.range (7 - n)).map (fun i => nodeAt (n + 1 + i)) ++ [closing]

/-- The roots in the integer span of nodes `n + 2` to 8 and the closing node: minus a multiple `c`
of `θ` plus something supported on nodes `n + 2` to 8. -/
def Made (n : ℕ) : Set (Fin 8 → ℤ) :=
  {v | IsRoot E8 v ∧ ∃ c : ℤ, ∀ j : Fin 8, (j : ℕ) ≤ n → v j + c * θ j = 0}

/-! ## The closing node -/

theorem node_isRoot (j : Fin 8) : IsRoot E8 (node j) := by
  refine cert8.mem_rootList.2 ?_
  refine List.mem_append_left _ (List.mem_map.2 ⟨_, cert8.simple' j, ?_⟩)
  exact toFun_unitL j

theorem closing_isRoot : IsRoot E8 closing := θ_isRoot.neg cert8.diag

/-- The closing root pairs to nought with nodes 1 to 7 and to -1 with node 8. -/
theorem closing_pairs (j : Fin 8) : pair (node j) closing = if j = 7 then -1 else 0 := by
  fin_cases j <;> decide

/-- The closing root has squared length two, like every root. -/
theorem closing_norm : pair closing closing = 2 := by decide

/-! ## Re-exports -/

/-- The roof's grades: 1, 56, 126, 56, 1; the doublets; the dimension bookkeeping; the roof's slab
is every root of nonzero grade. -/
theorem roof_split :
    ((grade 2).ncard = 1 ∧ (grade 1).ncard = 56 ∧ (grade 0).ncard = 126 ∧
      (grade (-1)).ncard = 56 ∧ (grade (-2)).ncard = 1) ∧
    Set.BijOn (fun v => v - θ) (grade 1) (grade (-1)) ∧
    ((grade 0).ncard + 7 = 133 ∧ (grade 2).ncard + (grade (-2)).ncard + 1 = 3 ∧
      (grade 1).ncard + (grade (-1)).ncard = 2 * 56 ∧
      ((grade 0).ncard + 7) + ((grade 2).ncard + (grade (-2)).ncard + 1) +
        ((grade 1).ncard + (grade (-1)).ncard) = 248) ∧
    grade 0 = Storey 7 ∧ Slab 8 = {v | IsRoot E8 v ∧ v 7 ≠ 0} :=
  ⟨grade_card, doublets, e7_su2_dims, grade_zero, slab_eight⟩

/-- A root up to sign is a pattern of eight bits (120 distinct patterns); at most eight can be set
independently. -/
theorem eight_sign_bits :
    Set.InjOn cls (posRoots E8) ∧
    ∀ {m : ℕ} (c : Fin m → Fin 8 → ZMod 2),
      (Function.Surjective fun t : Fin 8 → ZMod 2 => fun j => t ⬝ᵥ c j) → m ≤ 8 :=
  ⟨cls_injOn, fun c hs => bit_cap c hs⟩

/-- 240 roots, 240 + 8 = 248. -/
theorem two_forty_eight : (roots E8).ncard = 240 ∧ (roots E8).ncard + 8 = 248 :=
  ⟨E8_roots_card, roots_plus_rank⟩

/-- The determinants of the Cartan matrices of storeys 1 to 5: 2, 4, 6, 5, 4 (finite check,
`decide +kernel`; storeys 6 to 8, with 3, 2, 1, are NOT shown here: the kernel was too slow on the
sums over permutations). -/
theorem determinants_low :
    [(CartanMatrix.E 1).det, (CartanMatrix.E 2).det, (CartanMatrix.E 3).det,
      (CartanMatrix.E 4).det, (CartanMatrix.E 5).det] = [2, 4, 6, 5, 4] := by
  decide +kernel

/-- The marks of the highest root add to 29; with one for the closing node, 30. -/
theorem marks_sum : ∑ j, θ j = 29 ∧ ∑ j, θ j + 1 = 30 := by decide

/-- Re-export: the 15th power of the Coxeter element of E8 is minus the identity over the integers
(so the clock has period 30). -/
theorem coxeter_fifteen : Physics.E8.RootsAsPieces.coxeter E8 Physics.E8.RootsAsPieces.colA8 Physics.E8.RootsAsPieces.colB8 ^ 15 = -1 :=
  Physics.E8.RootsAsPieces.cox8_int

/-! ## Blindness -/

theorem pair_expand (v w : Fin 8 → ℤ) : pair v w = ∑ j, w j * pair v (node j) := by
  have hw : w = ∑ j, w j • node j := by
    ext i; simp [node, Pi.single_apply, Finset.sum_apply]
  have h : pair v w = pair v (∑ j, w j • node j) := by rw [← hw]
  rw [h]
  unfold pair
  rw [Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Blind to storey `n` means pairing to nought with nodes 1 to `n`. -/
theorem mem_blind_iff (n : ℕ) (v : Fin 8 → ℤ) :
    v ∈ Blind n ↔ IsRoot E8 v ∧ BlindCond n v := by
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun j hj => h _ ⟨node_isRoot j, fun i hi => ?_⟩⟩
    have : i ≠ j := fun e => by subst e; omega
    simp [node, Pi.single_apply, this]
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun w hw => ?_⟩
    rw [pair_expand]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : (j : ℕ) < n
    · rw [h j hj, mul_zero]
    · rw [hw.2 j (by omega), zero_mul]

theorem blind_eq (n : ℕ) : Blind n = {v | IsRoot E8 v ∧ BlindCond n v} :=
  Set.ext fun v => mem_blind_iff n v

/-- **The blind chain.** The roots blind to storey `n` number 240, 126, 60, 30, 20, 12, 6, 2, 0
for `n` = 0 to 8. Finite check over the 240 (nine counts). -/
theorem blind_card (n : ℕ) (hn : n ≤ 8) :
    (Blind n).ncard = [240, 126, 60, 30, 20, 12, 6, 2, 0].getD n 0 := by
  rw [blind_eq, cert8.ncard_filter]
  interval_cases n <;> decide +kernel

/-- Cumulative counts: row `n`, column `m` is how many roots blind to storey `n` lie in storey `m`
(`n`, `m` = 0 to 8). -/
def blindTable : List (List ℕ) :=
  [[0, 2, 4, 8, 20, 40, 72, 126, 240],
   [0, 0, 2, 2, 6, 14, 30, 60, 126],
   [0, 0, 0, 0, 0, 4, 12, 26, 60],
   [0, 0, 0, 0, 0, 2, 6, 12, 30],
   [0, 0, 0, 0, 0, 0, 2, 6, 20],
   [0, 0, 0, 0, 0, 0, 0, 2, 12],
   [0, 0, 0, 0, 0, 0, 0, 0, 6],
   [0, 0, 0, 0, 0, 0, 0, 0, 2],
   [0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- **Blind roots by storey.** How many of the roots blind to storey `n` lie in storey `m`.
81 finite checks over the 240. -/
theorem blind_by_storey (n m : ℕ) (hn : n ≤ 8) (hm : m ≤ 8) :
    (Blind n ∩ Storey m).ncard = (blindTable.getD n []).getD m 0 := by
  have hs : Blind n ∩ Storey m =
      {v | IsRoot E8 v ∧ (BlindCond n v ∧ ∀ j : Fin 8, m ≤ (j : ℕ) → v j = 0)} := by
    ext v
    rw [Set.mem_inter_iff, mem_blind_iff]
    exact ⟨fun ⟨⟨a, b⟩, ⟨_, d⟩⟩ => ⟨a, b, d⟩, fun ⟨a, b, d⟩ => ⟨⟨a, b⟩, ⟨a, d⟩⟩⟩
  rw [hs, cert8.ncard_filter]
  have key : ∀ n ∈ List.range 9, ∀ m ∈ List.range 9,
      ((rootList (k := 8) P8).filter fun v =>
        decide (BlindCond n v ∧ ∀ j : Fin 8, m ≤ (j : ℕ) → v j = 0)).length =
          (blindTable.getD n []).getD m 0 := by
    decide +kernel
  exact key n (List.mem_range.2 (by omega)) m (List.mem_range.2 (by omega))

/-- **None is complete below the roof.** For n = 1 to 7, storey 7 holds fewer of the blind roots
than the blind set has; for n = 3 to 7 none of them lies in storey 4 or below. -/
theorem blind_incomplete :
    (∀ n, 1 ≤ n → n ≤ 7 → (Blind n ∩ Storey 7).ncard < (Blind n).ncard) ∧
    (∀ n, 3 ≤ n → n ≤ 7 → (Blind n ∩ Storey 4).ncard = 0) := by
  constructor
  · intro n h1 h7
    rw [blind_by_storey n 7 (by omega) (by omega), blind_card n (by omega)]
    interval_cases n <;> decide
  · intro n h3 h7
    rw [blind_by_storey n 4 (by omega) (by omega)]
    interval_cases n <;> decide

/-! ## The blind roots are a chain of type A through the closing node -/

/-- For n = 3 to 7 the blind roots are exactly the roots of type A of the chain made by nodes
`n + 2` to 8 and the closing node. -/
theorem blind_is_chain :
    (∀ w ∈ rootList (k := 8) P8, (BlindCond 3 w ↔ w ∈ chainRoots (chainOf 3))) ∧
    (∀ w ∈ rootList (k := 8) P8, (BlindCond 4 w ↔ w ∈ chainRoots (chainOf 4))) ∧
    (∀ w ∈ rootList (k := 8) P8, (BlindCond 5 w ↔ w ∈ chainRoots (chainOf 5))) ∧
    (∀ w ∈ rootList (k := 8) P8, (BlindCond 6 w ↔ w ∈ chainRoots (chainOf 6))) ∧
    (∀ w ∈ rootList (k := 8) P8, (BlindCond 7 w ↔ w ∈ chainRoots (chainOf 7))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The chain's Gram matrix is the Cartan matrix of type A of the same length: A5, A4, A3, A2, A1. -/
theorem blind_gram :
    Matrix.of (fun i j : Fin 5 => pair ((chainOf 3).getD i 0) ((chainOf 3).getD j 0)) =
      CartanMatrix.A 5 ∧
    Matrix.of (fun i j : Fin 4 => pair ((chainOf 4).getD i 0) ((chainOf 4).getD j 0)) =
      CartanMatrix.A 4 ∧
    Matrix.of (fun i j : Fin 3 => pair ((chainOf 5).getD i 0) ((chainOf 5).getD j 0)) =
      CartanMatrix.A 3 ∧
    Matrix.of (fun i j : Fin 2 => pair ((chainOf 6).getD i 0) ((chainOf 6).getD j 0)) =
      CartanMatrix.A 2 ∧
    Matrix.of (fun i j : Fin 1 => pair ((chainOf 7).getD i 0) ((chainOf 7).getD j 0)) =
      CartanMatrix.A 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The Gram determinants are 6, 5, 4, 3, 2: nonzero, so the chain's roots are independent and the
blind set has rank 5, 4, 3, 2, 1 (the step from a nonzero Gram determinant to rank is by hand). -/
theorem gram_det :
    (CartanMatrix.A 5).det = 6 ∧ (CartanMatrix.A 4).det = 5 ∧ (CartanMatrix.A 3).det = 4 ∧
      (CartanMatrix.A 2).det = 3 ∧ (CartanMatrix.A 1).det = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem made_iff (n : ℕ) (v : Fin 8 → ℤ) :
    (∃ c : ℤ, ∀ j : Fin 8, (j : ℕ) ≤ n → v j + c * θ j = 0) ↔
      ∀ j : Fin 8, (j : ℕ) ≤ n → v j + (-(v 0) / 2) * θ j = 0 := by
  constructor
  · rintro ⟨c, h⟩
    have h0 := h 0 (Nat.zero_le _)
    have hθ : θ 0 = 2 := rfl
    rw [hθ] at h0
    have hc : c = -(v 0) / 2 := by omega
    subst hc
    exact h
  · intro h; exact ⟨_, h⟩

/-- For n = 3 to 7 the blind roots are exactly the roots in the integer span of nodes `n + 2` to 8
and the closing node. -/
theorem blind_made (n : ℕ) (h3 : 3 ≤ n) (h7 : n ≤ 7) : Blind n = Made n := by
  ext v
  rw [mem_blind_iff]
  unfold Made
  simp only [Set.mem_ofPred_eq, made_iff]
  refine and_congr_right fun hv => ?_
  have key : ∀ m ∈ [3, 4, 5, 6, 7], ∀ w ∈ rootList (k := 8) P8,
      (BlindCond m w ↔ ∀ j : Fin 8, (j : ℕ) ≤ m → w j + (-(w 0) / 2) * θ j = 0) := by
    decide +kernel
  exact key n (by interval_cases n <;> simp) v (cert8.mem_rootList.1 hv)

/-- The chain has the right number of roots: `m (m + 1)` for type A_m, 30, 20, 12, 6, 2. -/
theorem chain_lengths :
    (chainRoots (chainOf 3)).length = 30 ∧ (chainRoots (chainOf 4)).length = 20 ∧
      (chainRoots (chainOf 5)).length = 12 ∧ (chainRoots (chainOf 6)).length = 6 ∧
      (chainRoots (chainOf 7)).length = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The plan's S3: colour, weak and hypercharge -/

theorem pair_node_left (j : Fin 8) (y : Fin 8 → ℤ) : pair (node j) y = ∑ k, E8 j k * y k := by
  unfold pair node
  rw [single_dotProduct, one_mul]
  simp [mulVec, dotProduct]

/-- `hyperY` is the one direction of storey 4 (up to scale) that nodes 1, 2, 3 do not see. -/
theorem hyperY_unique (y : Fin 8 → ℤ) (hs : ∀ j : Fin 8, 4 ≤ (j : ℕ) → y j = 0)
    (h0 : pair (node 0) y = 0) (h1 : pair (node 1) y = 0) (h2 : pair (node 2) y = 0) :
    ∀ i : Fin 8, 6 * y i = y 3 * hyperY i := by
  have y4 := hs 4 (by decide)
  have y5 := hs 5 (by decide)
  have y6 := hs 6 (by decide)
  have y7 := hs 7 (by decide)
  rw [pair_node_left] at h0 h1 h2
  simp [Fin.sum_univ_succ, E8, CartanMatrix.E, y4, y5, y6, y7] at h0 h1 h2
  intro i
  fin_cases i <;> simp [hyperY, y4, y5, y6, y7] <;> omega

/-- `hyperY` is blind to nodes 1, 2, 3 and sees node 4 (by 5) and node 5 (by -6). -/
theorem hyperY_pairs (j : Fin 8) : pair (node j) hyperY = ![0, 0, 0, 5, -6, 0, 0, 0] j := by
  fin_cases j <;> decide

/-- **S3.** The roots that pair to nought with colour, weak and hypercharge (reading A) are exactly
the roots blind to storey 4: the two descriptions give the same set. -/
theorem leftover_eq_blind : Leftover = Blind 4 := by
  ext v
  rw [mem_blind_iff]
  unfold Leftover
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hv => ?_
  have key : ∀ w ∈ rootList (k := 8) P8,
      (pair w (node 0) = 0 ∧ pair w (node 2) = 0 ∧ pair w (node 1) = 0 ∧ pair w hyperY = 0) ↔
        BlindCond 4 w := by
    decide +kernel
  exact key v (cert8.mem_rootList.1 hv)

/-- **S3, the count.** Exactly 20 roots pair to nought with colour, weak and hypercharge. Finite
check over the 240. -/
theorem leftover_card : Leftover.ncard = 20 := by
  rw [leftover_eq_blind]
  exact (blind_card 4 (by norm_num)).trans (by decide)

/-- **S3, by storey.** Of the 20, none lies in storey 5 or below, 2 in storey 6, 6 in storey 7, all
20 only at the roof. -/
theorem leftover_by_storey :
    (Leftover ∩ Storey 5).ncard = 0 ∧ (Leftover ∩ Storey 6).ncard = 2 ∧
      (Leftover ∩ Storey 7).ncard = 6 ∧ (Leftover ∩ Storey 8).ncard = 20 := by
  rw [leftover_eq_blind]
  exact ⟨(blind_by_storey 4 5 (by norm_num) (by norm_num)).trans (by decide),
    (blind_by_storey 4 6 (by norm_num) (by norm_num)).trans (by decide),
    (blind_by_storey 4 7 (by norm_num) (by norm_num)).trans (by decide),
    (blind_by_storey 4 8 (by norm_num) (by norm_num)).trans (by decide)⟩

/-- **S3, the kind.** The 20 are exactly the roots of type A4 of the chain made by nodes 6, 7, 8 and
the closing node (the Gram matrix of that chain is `CartanMatrix.A 4`, `blind_gram`). -/
theorem leftover_is_A4 :
    (∀ w ∈ rootList (k := 8) P8,
      ((pair w (node 0) = 0 ∧ pair w (node 2) = 0 ∧ pair w (node 1) = 0 ∧ pair w hyperY = 0) ↔
        w ∈ chainRoots [node 5, node 6, node 7, closing])) := by
  decide +kernel

/-- **The other reading.** With "hypercharge" read as the coefficient on node 4 being nought, the
roots that pair to nought with colour and weak and have ceiling 3 nought are again 20. -/
theorem leftoverCeil_card : LeftoverCeil.ncard = 20 := by
  have : LeftoverCeil = {v | IsRoot E8 v ∧ (pair v (node 0) = 0 ∧ pair v (node 2) = 0 ∧
      pair v (node 1) = 0 ∧ ceiling 3 v = 0)} := rfl
  rw [this, cert8.ncard_filter]; decide +kernel

/-- ... and they are exactly the roots of type A4 of the chain of nodes 5, 6, 7, 8: no closing node
in it. -/
theorem leftoverCeil_is_A4 :
    (∀ w ∈ rootList (k := 8) P8,
      ((pair w (node 0) = 0 ∧ pair w (node 2) = 0 ∧ pair w (node 1) = 0 ∧ ceiling 3 w = 0) ↔
        w ∈ chainRoots [node 4, node 5, node 6, node 7])) := by
  decide +kernel

/-- **The two readings give different sets.** Counts by storey for reading B: none in storey 4 or
below, 2 in storey 5, 6 in storey 6, 12 in storey 7, 20 at the roof. The two sets share 12 roots;
node 5 itself (index 4) is in B and not in A. -/
theorem leftover_readings_differ :
    (LeftoverCeil ∩ Storey 4).ncard = 0 ∧ (LeftoverCeil ∩ Storey 5).ncard = 2 ∧
      (LeftoverCeil ∩ Storey 6).ncard = 6 ∧ (LeftoverCeil ∩ Storey 7).ncard = 12 ∧
      (LeftoverCeil ∩ Storey 8).ncard = 20 ∧ (Leftover ∩ LeftoverCeil).ncard = 12 ∧
      node 4 ∈ LeftoverCeil ∧ node 4 ∉ Leftover := by
  have hI : ∀ m : ℕ, LeftoverCeil ∩ Storey m = {v | IsRoot E8 v ∧ ((pair v (node 0) = 0 ∧
      pair v (node 2) = 0 ∧ pair v (node 1) = 0 ∧ ceiling 3 v = 0) ∧
        ∀ j : Fin 8, m ≤ (j : ℕ) → v j = 0)} := by
    intro m
    ext v
    exact ⟨fun ⟨⟨a, b⟩, ⟨_, d⟩⟩ => ⟨a, b, d⟩, fun ⟨a, b, d⟩ => ⟨⟨a, b⟩, ⟨a, d⟩⟩⟩
  have hB : Leftover ∩ LeftoverCeil = {v | IsRoot E8 v ∧ ((pair v (node 0) = 0 ∧
      pair v (node 2) = 0 ∧ pair v (node 1) = 0 ∧ pair v hyperY = 0) ∧ ceiling 3 v = 0)} := by
    ext v
    exact ⟨fun ⟨⟨a, b, c, d, e⟩, ⟨_, _, _, _, g⟩⟩ => ⟨a, ⟨b, c, d, e⟩, g⟩,
      fun ⟨a, ⟨b, c, d, e⟩, g⟩ => ⟨⟨a, b, c, d, e⟩, ⟨a, b, c, d, g⟩⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hI, cert8.ncard_filter]; decide +kernel
  · rw [hI, cert8.ncard_filter]; decide +kernel
  · rw [hI, cert8.ncard_filter]; decide +kernel
  · rw [hI, cert8.ncard_filter]; decide +kernel
  · rw [hI, cert8.ncard_filter]; decide +kernel
  · rw [hB, cert8.ncard_filter]; decide +kernel
  · exact ⟨node_isRoot 4, by decide⟩
  · intro ⟨_, h⟩; revert h; decide

/-- Colour and weak alone (nodes 1, 3 and 2): the roots blind to storey 3 are 30, of type A5, made by
nodes 5 to 8 and the closing node; 2 in storey 5, 6 in storey 6, 12 in storey 7, 30 at the roof
(`blind_card`, `blind_by_storey`, `blind_is_chain`). Hypercharge takes 10 of them away (30 - 20). -/
theorem colour_weak_only :
    Blind 3 = {v | IsRoot E8 v ∧ pair v (node 0) = 0 ∧ pair v (node 1) = 0 ∧ pair v (node 2) = 0} ∧
      (Blind 3).ncard = 30 ∧ (Blind 3).ncard - (Blind 4).ncard = 10 := by
  refine ⟨?_, ?_, ?_⟩
  · ext v
    rw [mem_blind_iff]
    refine and_congr_right fun _ => ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩,
      fun ⟨a, b, c⟩ j hj => ?_⟩
    have : (j : ℕ) < 3 := hj
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  · exact (blind_card 3 (by norm_num)).trans (by decide)
  · have a : (Blind 3).ncard = 30 := (blind_card 3 (by norm_num)).trans (by decide)
    have b : (Blind 4).ncard = 20 := (blind_card 4 (by norm_num)).trans (by decide)
    omega

end Physics.E8.Roof
