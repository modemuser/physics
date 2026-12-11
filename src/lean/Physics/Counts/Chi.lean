import Physics.E8.Ground

/-!
# Storey E1: the χ as one pair of roots

**Records:** CRY-036
**Shows:**
- `storey_one`: storey 1 is exactly the two roots `chiRoot` and `-chiRoot` (finite check over the 240 certified roots, `decide +kernel`: 240 roots x 8 coordinates).
- `type_E1`: storey 1 is of type A1 (re-exported from `E8Storeys`).
- `slabAt_zero_up`, `slabAt_zero_down`: the half slab of step 0 at ceiling 1 is `{chiRoot}`, at ceiling -1 is `{-chiRoot}` (so, in `Ground`'s words, "the first ceiling has E1's two roots at +1 and -1").
- `one_orbit`: **every root of E8 is a mirror image of the first**: a root is exactly a product of simple mirrors applied to `chiRoot` (a proof, by the induction of `IsRoot`, using that the diagram is connected: eight explicit words carry `chiRoot` to each simple root, checked by `decide +kernel`).
- `chi_pairs`: there are 120 χ (re-exported: 120 positive roots).
**Does not show:**
- E8 and the order of its nodes (as in `Ground`). Then, each with the model's own status word in its docstring: `IsChi` (a χ of the bottom-up construction is one pair of opposite roots: a NEW use of the word, put in; the model's χ, `t·1 + x·σ`, is the map's square of a χ), `chiAsColour` and `chiAsSpin` (the model's two.
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.Chi

open Matrix Physics.E8.Storeys Physics.E8.Ground

/-! ## Put in -/

/-- The first χ: the first simple root of E8 (node 1), as a vector of coefficients. -/
def chiRoot : Fin 8 → ℤ := Pi.single 0 1

/-- **Put in.** A χ of the clean crystal is one pair of opposite roots `{v, -v}`. A NEW use of the
word χ, put in here: the tower's χ (`t·1 + x·σ`, four static numbers) is the map's square of a χ,
not this. Tower status word for the identification of E1 with the χ: "ours" (run 599; "chi as a
colour SU(2) and the strand reading ours"). -/
def IsChi (p : Set (Fin 8 → ℤ)) : Prop := ∃ v, IsRoot E8 v ∧ p = {v, -v}

/-- **Put in; open question MAT-165, not chosen.** The tower's reading "chi's SU(2) is a colour
SU(2); one chi is one strand" (tower status word: "ours", read off the tower's table and run 599,
no new run). Here: the roots of E1. The tower ALSO holds the same SU(2) as the spin of the χ
(the χ paper's use), and itself names the clash: "one SU(2) in both roles" is the mixing
Coleman–Mandula forbids, so it leans on a loop escape and on run 608's vantage reading. This
file keeps both readings and picks neither; see `chiAsSpin`. -/
def chiAsColour : Set (Fin 8 → ℤ) := Storey 1

/-- **Put in; open question MAT-165, not chosen.** The tower's other reading of E1's SU(2): the
spin of the χ (the χ paper's spacetime SU(2)). Tower status word: it is the tower's own earlier
use, flagged by the tower itself as in tension with `chiAsColour` (the mixing Coleman–Mandula
forbids). Defined here as the same roots of E1; whether the two roles are one SU(2) or two copies
of E1 is exactly what is left open (the plan's space test S5). -/
def chiAsSpin : Set (Fin 8 → ℤ) := Storey 1

/-- **Put in.** Level 0, "the U(1) inside E1" (tower status word: a reading), is here the first
ceiling `ceiling 0`, with E1's two roots at +1 and -1. Whether α (ticks) and ω (bits) are those
two signs is a candidate naming, not adopted, not the map's P1. -/
def levelZeroSigns : (Fin 8 → ℤ) → ℤ := ceiling 0

/-! ## The form -/

/-- The Cartan matrix of E8 (Bourbaki's order, node `i + 1` at index `i`) written out as a table:
2 on the diagonal, -1 between joined nodes (1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8), 0 elsewhere.
Written out so that finite checks over the 240 roots run fast; `cartanEnt_eq` proves it is
Mathlib's `CartanMatrix.E 8` entry by entry. -/
def cartanRows : List (List ℤ) :=
  [[2, 0, -1, 0, 0, 0, 0, 0],
   [0, 2, 0, -1, 0, 0, 0, 0],
   [-1, 0, 2, -1, 0, 0, 0, 0],
   [0, -1, -1, 2, -1, 0, 0, 0],
   [0, 0, 0, -1, 2, -1, 0, 0],
   [0, 0, 0, 0, -1, 2, -1, 0],
   [0, 0, 0, 0, 0, -1, 2, -1],
   [0, 0, 0, 0, 0, 0, -1, 2]]

/-- An entry of the table. -/
def cartanEnt (i j : Fin 8) : ℤ := (cartanRows.getD (i : ℕ) []).getD (j : ℕ) 0

theorem cartanEnt_eq : ∀ i j : Fin 8, E8 i j = cartanEnt i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The diagram's form on root coordinates: `⟨v, w⟩ = Σᵢ vᵢ Σⱼ Cᵢⱼ wⱼ` with `C` the Cartan
matrix, written out with the table (all 64 terms, no list or sum machinery) so that it computes
fast in the kernel. `pair_eq_matrix` shows it is `v · (C w)`. -/
def pair (v w : Fin 8 → ℤ) : ℤ :=
  v 0 * (cartanEnt 0 0 * w 0 + cartanEnt 0 1 * w 1 + cartanEnt 0 2 * w 2 + cartanEnt 0 3 * w 3 + cartanEnt 0 4 * w 4 + cartanEnt 0 5 * w 5 + cartanEnt 0 6 * w 6 + cartanEnt 0 7 * w 7)
    + v 1 * (cartanEnt 1 0 * w 0 + cartanEnt 1 1 * w 1 + cartanEnt 1 2 * w 2 + cartanEnt 1 3 * w 3 + cartanEnt 1 4 * w 4 + cartanEnt 1 5 * w 5 + cartanEnt 1 6 * w 6 + cartanEnt 1 7 * w 7)
    + v 2 * (cartanEnt 2 0 * w 0 + cartanEnt 2 1 * w 1 + cartanEnt 2 2 * w 2 + cartanEnt 2 3 * w 3 + cartanEnt 2 4 * w 4 + cartanEnt 2 5 * w 5 + cartanEnt 2 6 * w 6 + cartanEnt 2 7 * w 7)
    + v 3 * (cartanEnt 3 0 * w 0 + cartanEnt 3 1 * w 1 + cartanEnt 3 2 * w 2 + cartanEnt 3 3 * w 3 + cartanEnt 3 4 * w 4 + cartanEnt 3 5 * w 5 + cartanEnt 3 6 * w 6 + cartanEnt 3 7 * w 7)
    + v 4 * (cartanEnt 4 0 * w 0 + cartanEnt 4 1 * w 1 + cartanEnt 4 2 * w 2 + cartanEnt 4 3 * w 3 + cartanEnt 4 4 * w 4 + cartanEnt 4 5 * w 5 + cartanEnt 4 6 * w 6 + cartanEnt 4 7 * w 7)
    + v 5 * (cartanEnt 5 0 * w 0 + cartanEnt 5 1 * w 1 + cartanEnt 5 2 * w 2 + cartanEnt 5 3 * w 3 + cartanEnt 5 4 * w 4 + cartanEnt 5 5 * w 5 + cartanEnt 5 6 * w 6 + cartanEnt 5 7 * w 7)
    + v 6 * (cartanEnt 6 0 * w 0 + cartanEnt 6 1 * w 1 + cartanEnt 6 2 * w 2 + cartanEnt 6 3 * w 3 + cartanEnt 6 4 * w 4 + cartanEnt 6 5 * w 5 + cartanEnt 6 6 * w 6 + cartanEnt 6 7 * w 7)
    + v 7 * (cartanEnt 7 0 * w 0 + cartanEnt 7 1 * w 1 + cartanEnt 7 2 * w 2 + cartanEnt 7 3 * w 3 + cartanEnt 7 4 * w 4 + cartanEnt 7 5 * w 5 + cartanEnt 7 6 * w 6 + cartanEnt 7 7 * w 7)

theorem pair_eq_matrix (v w : Fin 8 → ℤ) : pair v w = v ⬝ᵥ (E8 *ᵥ w) := by
  simp [pair, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, cartanEnt_eq]
  <;> ring

/-! ## Storey 1 -/

theorem chiRoot_isRoot : IsRoot E8 chiRoot := IsRoot.simple 0

theorem neg_chiRoot_isRoot : IsRoot E8 (-chiRoot) := chiRoot_isRoot.neg cert8.diag

/-- **Storey 1 is the first χ's two roots.** -/
theorem storey_one : Storey 1 = {chiRoot, -chiRoot} := by
  have key : ∀ w ∈ rootList (k := 8) P8, (∀ j : Fin 8, 1 ≤ (j : ℕ) → w j = 0) →
      w = Pi.single 0 1 ∨ w = -Pi.single 0 1 := by
    decide +kernel
  ext v
  constructor
  · rintro ⟨hv, hs⟩
    exact key v (cert8.mem_rootList.1 hv) hs
  · rintro (rfl | rfl)
    · refine ⟨chiRoot_isRoot, fun j hj => ?_⟩
      have : j ≠ 0 := by
        rintro rfl
        simp at hj
      simp [chiRoot, Pi.single_apply, this]
    · refine ⟨neg_chiRoot_isRoot, fun j hj => ?_⟩
      have : j ≠ 0 := by
        rintro rfl
        simp at hj
      simp [chiRoot, Pi.single_apply, this]

/-- Storey 1 is of type A1 (re-exported). -/
theorem type_E1' : Iso (storey 1 (by norm_num)) (CartanMatrix.A 1) := type_E1

/-- The half slab of step 0 going up is the first root alone. -/
theorem slabAt_zero_up : SlabAt 0 1 = {chiRoot} := by
  ext v
  rw [mem_slabAt]
  change (v ∈ Storey 1 ∧ ceiling 0 v = 1) ↔ v ∈ ({chiRoot} : Set (Fin 8 → ℤ))
  rw [storey_one]
  constructor
  · rintro ⟨h | h, hc⟩
    · exact h
    · subst h
      simp [ceiling, chiRoot] at hc
  · rintro rfl
    exact ⟨Or.inl rfl, by simp [ceiling, chiRoot]⟩

/-- The half slab of step 0 going down is the first root's mirror image alone. -/
theorem slabAt_zero_down : SlabAt 0 (-1) = {-chiRoot} := by
  ext v
  rw [mem_slabAt]
  change (v ∈ Storey 1 ∧ ceiling 0 v = -1) ↔ v ∈ ({-chiRoot} : Set (Fin 8 → ℤ))
  rw [storey_one]
  constructor
  · rintro ⟨h | h, hc⟩
    · subst h
      simp [ceiling, chiRoot] at hc
    · exact h
  · rintro rfl
    exact ⟨Or.inr rfl, by simp [ceiling, chiRoot]⟩

/-! ## Every root is a mirror image of the first -/

/-- A product of simple mirrors, applied to `v`: the word `l = [i, j, ...]` acts as
`s_i (s_j (... v))`. -/
def act (l : List (Fin 8)) (v : Fin 8 → ℤ) : Fin 8 → ℤ := l.foldr (fun i w => Physics.E8.Storeys.refl E8 i w) v

theorem act_cons (i : Fin 8) (l : List (Fin 8)) (v : Fin 8 → ℤ) :
    act (i :: l) v = Physics.E8.Storeys.refl E8 i (act l v) := rfl

theorem act_isRoot {v : Fin 8 → ℤ} (hv : IsRoot E8 v) : ∀ l : List (Fin 8), IsRoot E8 (act l v)
  | [] => hv
  | i :: l => by
    rw [act_cons]
    exact IsRoot.refl i (act_isRoot hv l)

theorem act_neg (v : Fin 8 → ℤ) : ∀ l : List (Fin 8), act l (-v) = -act l v
  | [] => rfl
  | i :: l => by
    rw [act_cons, act_cons, act_neg v l]
    exact refl_neg E8 i _

/-- The word that carries `chiRoot` to simple root `k`: along the diagram's path from node 1
(index 0): 0 - 2 - 3, then 3 - 1 and 3 - 4 - 5 - 6 - 7. For two joined nodes `p`, `q`:
`s_p s_q e_p = e_q`. -/
def wordTo : Fin 8 → List (Fin 8)
  | 0 => []
  | 2 => [0, 2]
  | 3 => [2, 3, 0, 2]
  | 1 => [3, 1, 2, 3, 0, 2]
  | 4 => [3, 4, 2, 3, 0, 2]
  | 5 => [4, 5, 3, 4, 2, 3, 0, 2]
  | 6 => [5, 6, 4, 5, 3, 4, 2, 3, 0, 2]
  | 7 => [6, 7, 5, 6, 4, 5, 3, 4, 2, 3, 0, 2]

theorem wordTo_spec : ∀ k : Fin 8, act (wordTo k) chiRoot = Pi.single k 1 := by
  decide +kernel

/-- **One orbit.** A vector is a root of E8 exactly when it is a product of simple mirrors applied
to the first χ's root. (The tower's run 608: "all 240 in one Weyl orbit".) -/
theorem one_orbit {v : Fin 8 → ℤ} : IsRoot E8 v ↔ ∃ l : List (Fin 8), act l chiRoot = v := by
  constructor
  · intro h
    induction h with
    | simple i => exact ⟨wordTo i, wordTo_spec i⟩
    | refl i _ ih =>
      obtain ⟨l, rfl⟩ := ih
      exact ⟨i :: l, rfl⟩
  · rintro ⟨l, rfl⟩
    exact act_isRoot chiRoot_isRoot l

/-- **Every χ is the first χ's image under mirrors.** -/
theorem chi_one_orbit {p : Set (Fin 8 → ℤ)} :
    IsChi p ↔ ∃ l : List (Fin 8), p = act l '' {chiRoot, -chiRoot} := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨l, rfl⟩ := one_orbit.1 hv
    exact ⟨l, by rw [Set.image_pair, act_neg]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨act l chiRoot, act_isRoot chiRoot_isRoot l, by rw [Set.image_pair, act_neg]⟩

/-- There are 120 χ: 120 positive roots (re-exported; each χ is one positive root and its
mirror image). -/
theorem chi_pairs : (posRoots E8).ncard = 120 := E8_posRoots_card

/-! ## The form: who pairs with whom -/

/-- The list of the 240 values `⟨v, w⟩` as `w` runs over the roots. -/
def prof (v : Fin 8 → ℤ) : List ℤ := (rootList (k := 8) P8).map (pair v)

theorem pair_check : ∀ v ∈ rootList (k := 8) P8,
    (∀ x ∈ prof v, -2 ≤ x ∧ x ≤ 2) ∧ (prof v).count 2 = 1 ∧ (prof v).count 1 = 56 ∧
    (prof v).count 0 = 126 ∧ (prof v).count (-1) = 56 ∧ (prof v).count (-2) = 1 := by
  decide +kernel

theorem filter_len {α : Type} (l : List α) (f : α → ℤ) (c : ℤ) :
    (l.filter fun w => decide (f w = c)).length = (l.map f).count c := by
  induction l with
  | nil => simp
  | cons a t ih => by_cases h : f a = c <;> simp [List.filter_cons, List.count_cons, h, ih]

/-- **Each root pairs with 1, 56, 126, 56, 1 roots at 2, 1, 0, -1, -2**, and never otherwise. A
finite check over 240 x 240 pairs. (So each χ meets 56 others each way; the one at 2 is itself and
the one at -2 its mirror image.) -/
theorem pair_counts {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    (∀ w, IsRoot E8 w → -2 ≤ pair v w ∧ pair v w ≤ 2) ∧
    {w | IsRoot E8 w ∧ pair v w = 2}.ncard = 1 ∧
    {w | IsRoot E8 w ∧ pair v w = 1}.ncard = 56 ∧
    {w | IsRoot E8 w ∧ pair v w = 0}.ncard = 126 ∧
    {w | IsRoot E8 w ∧ pair v w = -1}.ncard = 56 ∧
    {w | IsRoot E8 w ∧ pair v w = -2}.ncard = 1 := by
  obtain ⟨hr, h2, h1, h0, hm1, hm2⟩ := pair_check v (cert8.mem_rootList.1 hv)
  refine ⟨fun w hw => hr _ (List.mem_map.2 ⟨w, cert8.mem_rootList.1 hw, rfl⟩), ?_, ?_, ?_, ?_, ?_⟩
  · rw [cert8.ncard_filter (fun w => pair v w = 2), filter_len]; exact h2
  · rw [cert8.ncard_filter (fun w => pair v w = 1), filter_len]; exact h1
  · rw [cert8.ncard_filter (fun w => pair v w = 0), filter_len]; exact h0
  · rw [cert8.ncard_filter (fun w => pair v w = -1), filter_len]; exact hm1
  · rw [cert8.ncard_filter (fun w => pair v w = -2), filter_len]; exact hm2


end Physics.Counts.Chi
