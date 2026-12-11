import Physics.Particles.ThreeAndFamilies
import Physics.Stack.Nine

/-!
# The fourth copy is the three copies together, in sixty ways

**Records:** CRY-250
**Shows:**
- Shown (finite checks by `decide +kernel`, over lists of 16 roots; no `sorry`, no new axiom, no `native_decide`).** To keep each kernel check small, every count is proven one root at a time (a theorem `wl_0` to `wl_15` and so on, each about 256 pairs) and then assembled to the statement for all 16 roots.
- §1 (`ways_sixty`, `fourth_sixty`, `mem_ways`, `ways_nodup`). `ways X Y t m` lists the triples `(a, b, c)` with `a` a root of the list `X`, `b` of `Y`, `c` a root of the copy at the triple `t`, and `a + b + c = m` (`mem_ways`: exactly these triples; `ways_nodup`: each once; `c = m - a - b` is determined by the other.
- §2 (`two_meetings`, `partial_counts`, `meeting_in_ten`, `chain_of_two`, `meet_iff_pairing`).
- §3 (`converse_960`, `converse_sixty`, `sum_root_in_copy`, `labels_place`). Take three of the four copies of one kind and one root from each (4096 triples).
**Does not show:**
- E8 and its node order. The *triple* of a root is its coefficients on nodes 6, 7, 8 (`Families.trip`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.FourthIsThree

open Matrix Physics.E8.Storeys
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.Families (Trip trip lab)
open Physics.Particles.ThreeAndFamilies (rl cp mem_cp)

/-- The roots of the copy at a triple, as a list of 16 (`ThreeAndFamilies.cp`). -/
abbrev A : List V := cp (1, 0, 0)
abbrev B : List V := cp (1, 1, 0)
abbrev C : List V := cp (1, 1, 1)
abbrev D : List V := cp (-3, -2, -1)
/-- The mirror of the fourth copy. -/
abbrev M : List V := cp (3, 2, 1)

/-- A vector of form 2 (the plain test for a root: `Nine.root_iff_norm_two`). -/
def isR (v : V) : Bool := decide (pairD v v = 2)

theorem isR_iff (v : V) : isR v = true ↔ v ∈ rl := by
  unfold isR
  rw [decide_eq_true_iff, ← Physics.Tick.ThreeSixtyFours.pair_eq_D]
  exact (Physics.Stack.Nine.root_iff_norm_two v).symm.trans Physics.Particles.Families.mem_rl

/-- A root at the triple `t`. -/
def inCopy (t : Trip) (v : V) : Bool := isR v && decide (trip v = t)

theorem inCopy_iff (t : Trip) (v : V) : inCopy t v = true ↔ v ∈ cp t := by
  unfold inCopy
  rw [Bool.and_eq_true, decide_eq_true_eq, isR_iff, mem_cp, Physics.Particles.ThreeAndFamilies.mem_copy,
    Physics.Particles.Families.mem_rl]

/-- **The triples `(a, b, c)` with sum `m`**: `a` a root of the list `X`, `b` of `Y`, `c` a root of the copy
at triple `t`. The third root is determined by the first two (`c = m - a - b`), so the triples are listed
by the pairs `(a, b)` of `X × Y` for which `m - a - b` is a root of that copy (`mem_ways`: exactly the
triples with sum `m`; `ways_nodup`: each once). -/
def ways (X Y : List V) (t : Trip) (m : V) : List (V × V × V) :=
  ((X ×ˢ Y).filter fun p => inCopy t (m - p.1 - p.2)).map fun p => (p.1, p.2, m - p.1 - p.2)

theorem mem_ways {X Y : List V} {t : Trip} {m : V} {p : V × V × V} :
    p ∈ ways X Y t m ↔ p.1 ∈ X ∧ p.2.1 ∈ Y ∧ p.2.2 ∈ cp t ∧ p.1 + p.2.1 + p.2.2 = m := by
  obtain ⟨a, b, c⟩ := p
  unfold ways
  simp only [List.mem_map, List.mem_filter, List.mem_product, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a', b', ⟨⟨ha, hb⟩, hc⟩, rfl, rfl, rfl⟩
    refine ⟨ha, hb, (inCopy_iff _ _).1 hc, ?_⟩
    abel
  · rintro ⟨ha, hb, hc, hs⟩
    have e : m - a - b = c := by rw [← hs]; abel
    refine ⟨a, b, ⟨⟨ha, hb⟩, ?_⟩, rfl, rfl, e⟩
    rw [e]; exact (inCopy_iff _ _).2 hc

theorem cp_nodup (t : Trip) : (cp t).Nodup :=
  Physics.E8.Storeys.cert8.nodup_rootList.filter _

theorem ways_nodup {X Y : List V} (hX : X.Nodup) (hY : Y.Nodup) (t : Trip) (m : V) :
    (ways X Y t m).Nodup := by
  unfold ways
  apply List.Nodup.map
  · intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  · exact (hX.product hY).filter _

theorem forall_mem_of_getD {L : List V} {P : V → Prop} (h : ∀ i, i < L.length → P (L.getD i 0)) :
    ∀ m ∈ L, P m := by
  intro m hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have := h i hi
  rwa [List.getD_eq_getElem _ _ hi] at this

theorem M_length : M.length = 16 := by decide +kernel

/-! ## §1 and §2 Meetings -/

/-- Whether `x + y` is a root: `x` and `y` meet. -/
def meets (x y : V) : Bool := isR (x + y)

theorem pairD_add_self (x y : V) :
    pairD (x + y) (x + y) = pairD x x + 2 * pairD x y + pairD y y := by
  unfold pairD
  simp only [Pi.add_apply]
  ring

/-- **A meeting is a pairing of -1.** For two roots, the sum is a root exactly when the pairing is -1. -/
theorem meet_iff_pairing (x y : V) (hx : pairD x x = 2) (hy : pairD y y = 2) :
    meets x y = true ↔ pairD x y = -1 := by
  unfold meets isR
  rw [decide_eq_true_iff, pairD_add_self, hx, hy]
  omega

/-- The number of the three partial sums `a + b`, `a + c`, `b + c` that are roots. -/
def nMeet (p : V × V × V) : ℕ :=
  (meets p.1 p.2.1).toNat + (meets p.1 p.2.2).toNat + (meets p.2.1 p.2.2).toNat

/-- The count of triples of roots one from each of `X`, `Y`, `Z` whose sum is a root, counted root `a` of
`X` by root `a`: for each `a`, the pairs `(b, c)` with `a + b + c` a root. -/
def cntA (Y Z : List V) (a : V) : ℕ := ((Y ×ˢ Z).filter fun p => isR (a + p.1 + p.2)).length

def nTriples (X Y Z : List V) : ℕ := (X.map (cntA Y Z)).sum

theorem sum_map_const {α : Type} (L : List α) (f : α → ℕ) (n : ℕ) (h : ∀ a ∈ L, f a = n) :
    (L.map f).sum = L.length * n := by
  induction L with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons, List.sum_cons, h x (by simp), ih (fun a ha => h a (by simp [ha])), List.length_cons]
    ring

/-- The number of roots in each copy used here: 16. -/
theorem lengths : A.length = 16 ∧ B.length = 16 ∧ C.length = 16 ∧ D.length = 16 ∧ M.length = 16 ∧
    (cp (-1, -1, -1)).length = 16 ∧ (cp (-1, -1, 0)).length = 16 ∧ (cp (-1, 0, 0)).length = 16 := by
  decide +kernel

/-! ### The checks, one root at a time (each a small finite check by `decide +kernel`) -/

theorem wl_0 : (ways A B (1, 1, 1) (M.getD 0 0)).length = 60 := by decide +kernel
theorem wl_1 : (ways A B (1, 1, 1) (M.getD 1 0)).length = 60 := by decide +kernel
theorem wl_2 : (ways A B (1, 1, 1) (M.getD 2 0)).length = 60 := by decide +kernel
theorem wl_3 : (ways A B (1, 1, 1) (M.getD 3 0)).length = 60 := by decide +kernel
theorem wl_4 : (ways A B (1, 1, 1) (M.getD 4 0)).length = 60 := by decide +kernel
theorem wl_5 : (ways A B (1, 1, 1) (M.getD 5 0)).length = 60 := by decide +kernel
theorem wl_6 : (ways A B (1, 1, 1) (M.getD 6 0)).length = 60 := by decide +kernel
theorem wl_7 : (ways A B (1, 1, 1) (M.getD 7 0)).length = 60 := by decide +kernel
theorem wl_8 : (ways A B (1, 1, 1) (M.getD 8 0)).length = 60 := by decide +kernel
theorem wl_9 : (ways A B (1, 1, 1) (M.getD 9 0)).length = 60 := by decide +kernel
theorem wl_10 : (ways A B (1, 1, 1) (M.getD 10 0)).length = 60 := by decide +kernel
theorem wl_11 : (ways A B (1, 1, 1) (M.getD 11 0)).length = 60 := by decide +kernel
theorem wl_12 : (ways A B (1, 1, 1) (M.getD 12 0)).length = 60 := by decide +kernel
theorem wl_13 : (ways A B (1, 1, 1) (M.getD 13 0)).length = 60 := by decide +kernel
theorem wl_14 : (ways A B (1, 1, 1) (M.getD 14 0)).length = 60 := by decide +kernel
theorem wl_15 : (ways A B (1, 1, 1) (M.getD 15 0)).length = 60 := by decide +kernel

theorem wn_0 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 0 0), nMeet p = 2 := by decide +kernel
theorem wn_1 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 1 0), nMeet p = 2 := by decide +kernel
theorem wn_2 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 2 0), nMeet p = 2 := by decide +kernel
theorem wn_3 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 3 0), nMeet p = 2 := by decide +kernel
theorem wn_4 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 4 0), nMeet p = 2 := by decide +kernel
theorem wn_5 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 5 0), nMeet p = 2 := by decide +kernel
theorem wn_6 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 6 0), nMeet p = 2 := by decide +kernel
theorem wn_7 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 7 0), nMeet p = 2 := by decide +kernel
theorem wn_8 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 8 0), nMeet p = 2 := by decide +kernel
theorem wn_9 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 9 0), nMeet p = 2 := by decide +kernel
theorem wn_10 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 10 0), nMeet p = 2 := by decide +kernel
theorem wn_11 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 11 0), nMeet p = 2 := by decide +kernel
theorem wn_12 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 12 0), nMeet p = 2 := by decide +kernel
theorem wn_13 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 13 0), nMeet p = 2 := by decide +kernel
theorem wn_14 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 14 0), nMeet p = 2 := by decide +kernel
theorem wn_15 : ∀ p ∈ ways A B (1, 1, 1) (M.getD 15 0), nMeet p = 2 := by decide +kernel

theorem wk1_0 : ((ways A B (1, 1, 1) (M.getD 0 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 0 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_1 : ((ways A B (1, 1, 1) (M.getD 1 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 1 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_2 : ((ways A B (1, 1, 1) (M.getD 2 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 2 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_3 : ((ways A B (1, 1, 1) (M.getD 3 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 3 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_4 : ((ways A B (1, 1, 1) (M.getD 4 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 4 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_5 : ((ways A B (1, 1, 1) (M.getD 5 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 5 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_6 : ((ways A B (1, 1, 1) (M.getD 6 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 6 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_7 : ((ways A B (1, 1, 1) (M.getD 7 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 7 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_8 : ((ways A B (1, 1, 1) (M.getD 8 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 8 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_9 : ((ways A B (1, 1, 1) (M.getD 9 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 9 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_10 : ((ways A B (1, 1, 1) (M.getD 10 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 10 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_11 : ((ways A B (1, 1, 1) (M.getD 11 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 11 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_12 : ((ways A B (1, 1, 1) (M.getD 12 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 12 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_13 : ((ways A B (1, 1, 1) (M.getD 13 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 13 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_14 : ((ways A B (1, 1, 1) (M.getD 14 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 14 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel
theorem wk1_15 : ((ways A B (1, 1, 1) (M.getD 15 0)).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 15 0)).filter fun p => !meets p.1 p.2.1).length = 20 := by decide +kernel

theorem wk2_0 : ((ways A B (1, 1, 1) (M.getD 0 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 0 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_1 : ((ways A B (1, 1, 1) (M.getD 1 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 1 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_2 : ((ways A B (1, 1, 1) (M.getD 2 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 2 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_3 : ((ways A B (1, 1, 1) (M.getD 3 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 3 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_4 : ((ways A B (1, 1, 1) (M.getD 4 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 4 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_5 : ((ways A B (1, 1, 1) (M.getD 5 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 5 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_6 : ((ways A B (1, 1, 1) (M.getD 6 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 6 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_7 : ((ways A B (1, 1, 1) (M.getD 7 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 7 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_8 : ((ways A B (1, 1, 1) (M.getD 8 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 8 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_9 : ((ways A B (1, 1, 1) (M.getD 9 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 9 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_10 : ((ways A B (1, 1, 1) (M.getD 10 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 10 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_11 : ((ways A B (1, 1, 1) (M.getD 11 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 11 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_12 : ((ways A B (1, 1, 1) (M.getD 12 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 12 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_13 : ((ways A B (1, 1, 1) (M.getD 13 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 13 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_14 : ((ways A B (1, 1, 1) (M.getD 14 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 14 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel
theorem wk2_15 : ((ways A B (1, 1, 1) (M.getD 15 0)).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 15 0)).filter fun p => !meets p.1 p.2.2).length = 20 := by decide +kernel

theorem wk3_0 : ((ways A B (1, 1, 1) (M.getD 0 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 0 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_1 : ((ways A B (1, 1, 1) (M.getD 1 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 1 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_2 : ((ways A B (1, 1, 1) (M.getD 2 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 2 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_3 : ((ways A B (1, 1, 1) (M.getD 3 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 3 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_4 : ((ways A B (1, 1, 1) (M.getD 4 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 4 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_5 : ((ways A B (1, 1, 1) (M.getD 5 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 5 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_6 : ((ways A B (1, 1, 1) (M.getD 6 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 6 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_7 : ((ways A B (1, 1, 1) (M.getD 7 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 7 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_8 : ((ways A B (1, 1, 1) (M.getD 8 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 8 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_9 : ((ways A B (1, 1, 1) (M.getD 9 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 9 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_10 : ((ways A B (1, 1, 1) (M.getD 10 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 10 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_11 : ((ways A B (1, 1, 1) (M.getD 11 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 11 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_12 : ((ways A B (1, 1, 1) (M.getD 12 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 12 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_13 : ((ways A B (1, 1, 1) (M.getD 13 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 13 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_14 : ((ways A B (1, 1, 1) (M.getD 14 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 14 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel
theorem wk3_15 : ((ways A B (1, 1, 1) (M.getD 15 0)).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) (M.getD 15 0)).filter fun p => !meets p.2.1 p.2.2).length = 20 := by decide +kernel

theorem cv_M2_0 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 0 0)).length = 60 := by decide +kernel
theorem cv_M2_1 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 1 0)).length = 60 := by decide +kernel
theorem cv_M2_2 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 2 0)).length = 60 := by decide +kernel
theorem cv_M2_3 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 3 0)).length = 60 := by decide +kernel
theorem cv_M2_4 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 4 0)).length = 60 := by decide +kernel
theorem cv_M2_5 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 5 0)).length = 60 := by decide +kernel
theorem cv_M2_6 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 6 0)).length = 60 := by decide +kernel
theorem cv_M2_7 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 7 0)).length = 60 := by decide +kernel
theorem cv_M2_8 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 8 0)).length = 60 := by decide +kernel
theorem cv_M2_9 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 9 0)).length = 60 := by decide +kernel
theorem cv_M2_10 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 10 0)).length = 60 := by decide +kernel
theorem cv_M2_11 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 11 0)).length = 60 := by decide +kernel
theorem cv_M2_12 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 12 0)).length = 60 := by decide +kernel
theorem cv_M2_13 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 13 0)).length = 60 := by decide +kernel
theorem cv_M2_14 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 14 0)).length = 60 := by decide +kernel
theorem cv_M2_15 : (ways A B (-3, -2, -1) ((cp (-1, -1, -1)).getD 15 0)).length = 60 := by decide +kernel

theorem cv_M3_0 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 0 0)).length = 60 := by decide +kernel
theorem cv_M3_1 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 1 0)).length = 60 := by decide +kernel
theorem cv_M3_2 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 2 0)).length = 60 := by decide +kernel
theorem cv_M3_3 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 3 0)).length = 60 := by decide +kernel
theorem cv_M3_4 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 4 0)).length = 60 := by decide +kernel
theorem cv_M3_5 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 5 0)).length = 60 := by decide +kernel
theorem cv_M3_6 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 6 0)).length = 60 := by decide +kernel
theorem cv_M3_7 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 7 0)).length = 60 := by decide +kernel
theorem cv_M3_8 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 8 0)).length = 60 := by decide +kernel
theorem cv_M3_9 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 9 0)).length = 60 := by decide +kernel
theorem cv_M3_10 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 10 0)).length = 60 := by decide +kernel
theorem cv_M3_11 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 11 0)).length = 60 := by decide +kernel
theorem cv_M3_12 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 12 0)).length = 60 := by decide +kernel
theorem cv_M3_13 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 13 0)).length = 60 := by decide +kernel
theorem cv_M3_14 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 14 0)).length = 60 := by decide +kernel
theorem cv_M3_15 : (ways A C (-3, -2, -1) ((cp (-1, -1, 0)).getD 15 0)).length = 60 := by decide +kernel

theorem cv_M4_0 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 0 0)).length = 60 := by decide +kernel
theorem cv_M4_1 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 1 0)).length = 60 := by decide +kernel
theorem cv_M4_2 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 2 0)).length = 60 := by decide +kernel
theorem cv_M4_3 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 3 0)).length = 60 := by decide +kernel
theorem cv_M4_4 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 4 0)).length = 60 := by decide +kernel
theorem cv_M4_5 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 5 0)).length = 60 := by decide +kernel
theorem cv_M4_6 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 6 0)).length = 60 := by decide +kernel
theorem cv_M4_7 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 7 0)).length = 60 := by decide +kernel
theorem cv_M4_8 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 8 0)).length = 60 := by decide +kernel
theorem cv_M4_9 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 9 0)).length = 60 := by decide +kernel
theorem cv_M4_10 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 10 0)).length = 60 := by decide +kernel
theorem cv_M4_11 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 11 0)).length = 60 := by decide +kernel
theorem cv_M4_12 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 12 0)).length = 60 := by decide +kernel
theorem cv_M4_13 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 13 0)).length = 60 := by decide +kernel
theorem cv_M4_14 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 14 0)).length = 60 := by decide +kernel
theorem cv_M4_15 : (ways B C (-3, -2, -1) ((cp (-1, 0, 0)).getD 15 0)).length = 60 := by decide +kernel

theorem sa_ABC_0 : cntA B C (A.getD 0 0) = 60 := by decide +kernel
theorem sa_ABC_1 : cntA B C (A.getD 1 0) = 60 := by decide +kernel
theorem sa_ABC_2 : cntA B C (A.getD 2 0) = 60 := by decide +kernel
theorem sa_ABC_3 : cntA B C (A.getD 3 0) = 60 := by decide +kernel
theorem sa_ABC_4 : cntA B C (A.getD 4 0) = 60 := by decide +kernel
theorem sa_ABC_5 : cntA B C (A.getD 5 0) = 60 := by decide +kernel
theorem sa_ABC_6 : cntA B C (A.getD 6 0) = 60 := by decide +kernel
theorem sa_ABC_7 : cntA B C (A.getD 7 0) = 60 := by decide +kernel
theorem sa_ABC_8 : cntA B C (A.getD 8 0) = 60 := by decide +kernel
theorem sa_ABC_9 : cntA B C (A.getD 9 0) = 60 := by decide +kernel
theorem sa_ABC_10 : cntA B C (A.getD 10 0) = 60 := by decide +kernel
theorem sa_ABC_11 : cntA B C (A.getD 11 0) = 60 := by decide +kernel
theorem sa_ABC_12 : cntA B C (A.getD 12 0) = 60 := by decide +kernel
theorem sa_ABC_13 : cntA B C (A.getD 13 0) = 60 := by decide +kernel
theorem sa_ABC_14 : cntA B C (A.getD 14 0) = 60 := by decide +kernel
theorem sa_ABC_15 : cntA B C (A.getD 15 0) = 60 := by decide +kernel

theorem sa_ABD_0 : cntA B D (A.getD 0 0) = 60 := by decide +kernel
theorem sa_ABD_1 : cntA B D (A.getD 1 0) = 60 := by decide +kernel
theorem sa_ABD_2 : cntA B D (A.getD 2 0) = 60 := by decide +kernel
theorem sa_ABD_3 : cntA B D (A.getD 3 0) = 60 := by decide +kernel
theorem sa_ABD_4 : cntA B D (A.getD 4 0) = 60 := by decide +kernel
theorem sa_ABD_5 : cntA B D (A.getD 5 0) = 60 := by decide +kernel
theorem sa_ABD_6 : cntA B D (A.getD 6 0) = 60 := by decide +kernel
theorem sa_ABD_7 : cntA B D (A.getD 7 0) = 60 := by decide +kernel
theorem sa_ABD_8 : cntA B D (A.getD 8 0) = 60 := by decide +kernel
theorem sa_ABD_9 : cntA B D (A.getD 9 0) = 60 := by decide +kernel
theorem sa_ABD_10 : cntA B D (A.getD 10 0) = 60 := by decide +kernel
theorem sa_ABD_11 : cntA B D (A.getD 11 0) = 60 := by decide +kernel
theorem sa_ABD_12 : cntA B D (A.getD 12 0) = 60 := by decide +kernel
theorem sa_ABD_13 : cntA B D (A.getD 13 0) = 60 := by decide +kernel
theorem sa_ABD_14 : cntA B D (A.getD 14 0) = 60 := by decide +kernel
theorem sa_ABD_15 : cntA B D (A.getD 15 0) = 60 := by decide +kernel

theorem sa_ACD_0 : cntA C D (A.getD 0 0) = 60 := by decide +kernel
theorem sa_ACD_1 : cntA C D (A.getD 1 0) = 60 := by decide +kernel
theorem sa_ACD_2 : cntA C D (A.getD 2 0) = 60 := by decide +kernel
theorem sa_ACD_3 : cntA C D (A.getD 3 0) = 60 := by decide +kernel
theorem sa_ACD_4 : cntA C D (A.getD 4 0) = 60 := by decide +kernel
theorem sa_ACD_5 : cntA C D (A.getD 5 0) = 60 := by decide +kernel
theorem sa_ACD_6 : cntA C D (A.getD 6 0) = 60 := by decide +kernel
theorem sa_ACD_7 : cntA C D (A.getD 7 0) = 60 := by decide +kernel
theorem sa_ACD_8 : cntA C D (A.getD 8 0) = 60 := by decide +kernel
theorem sa_ACD_9 : cntA C D (A.getD 9 0) = 60 := by decide +kernel
theorem sa_ACD_10 : cntA C D (A.getD 10 0) = 60 := by decide +kernel
theorem sa_ACD_11 : cntA C D (A.getD 11 0) = 60 := by decide +kernel
theorem sa_ACD_12 : cntA C D (A.getD 12 0) = 60 := by decide +kernel
theorem sa_ACD_13 : cntA C D (A.getD 13 0) = 60 := by decide +kernel
theorem sa_ACD_14 : cntA C D (A.getD 14 0) = 60 := by decide +kernel
theorem sa_ACD_15 : cntA C D (A.getD 15 0) = 60 := by decide +kernel

theorem sa_BCD_0 : cntA C D (B.getD 0 0) = 60 := by decide +kernel
theorem sa_BCD_1 : cntA C D (B.getD 1 0) = 60 := by decide +kernel
theorem sa_BCD_2 : cntA C D (B.getD 2 0) = 60 := by decide +kernel
theorem sa_BCD_3 : cntA C D (B.getD 3 0) = 60 := by decide +kernel
theorem sa_BCD_4 : cntA C D (B.getD 4 0) = 60 := by decide +kernel
theorem sa_BCD_5 : cntA C D (B.getD 5 0) = 60 := by decide +kernel
theorem sa_BCD_6 : cntA C D (B.getD 6 0) = 60 := by decide +kernel
theorem sa_BCD_7 : cntA C D (B.getD 7 0) = 60 := by decide +kernel
theorem sa_BCD_8 : cntA C D (B.getD 8 0) = 60 := by decide +kernel
theorem sa_BCD_9 : cntA C D (B.getD 9 0) = 60 := by decide +kernel
theorem sa_BCD_10 : cntA C D (B.getD 10 0) = 60 := by decide +kernel
theorem sa_BCD_11 : cntA C D (B.getD 11 0) = 60 := by decide +kernel
theorem sa_BCD_12 : cntA C D (B.getD 12 0) = 60 := by decide +kernel
theorem sa_BCD_13 : cntA C D (B.getD 13 0) = 60 := by decide +kernel
theorem sa_BCD_14 : cntA C D (B.getD 14 0) = 60 := by decide +kernel
theorem sa_BCD_15 : cntA C D (B.getD 15 0) = 60 := by decide +kernel


/-! ### Assembly -/

theorem ways_len : ∀ m ∈ M, (ways A B (1, 1, 1) m).length = 60 := by
  apply forall_mem_of_getD
  intro i hi
  rw [lengths.2.2.2.2.1] at hi
  interval_cases i
  · exact wl_0
  · exact wl_1
  · exact wl_2
  · exact wl_3
  · exact wl_4
  · exact wl_5
  · exact wl_6
  · exact wl_7
  · exact wl_8
  · exact wl_9
  · exact wl_10
  · exact wl_11
  · exact wl_12
  · exact wl_13
  · exact wl_14
  · exact wl_15

theorem ways_nm : ∀ m ∈ M, ∀ p ∈ ways A B (1, 1, 1) m, nMeet p = 2 := by
  apply forall_mem_of_getD
  intro i hi
  rw [lengths.2.2.2.2.1] at hi
  interval_cases i
  · exact wn_0
  · exact wn_1
  · exact wn_2
  · exact wn_3
  · exact wn_4
  · exact wn_5
  · exact wn_6
  · exact wn_7
  · exact wn_8
  · exact wn_9
  · exact wn_10
  · exact wn_11
  · exact wn_12
  · exact wn_13
  · exact wn_14
  · exact wn_15

theorem ways_k1 : ∀ m ∈ M, ((ways A B (1, 1, 1) m).filter fun p => meets p.1 p.2.1).length = 40 ∧ ((ways A B (1, 1, 1) m).filter fun p => !meets p.1 p.2.1).length = 20 := by
  apply forall_mem_of_getD
  intro i hi
  rw [lengths.2.2.2.2.1] at hi
  interval_cases i
  · exact wk1_0
  · exact wk1_1
  · exact wk1_2
  · exact wk1_3
  · exact wk1_4
  · exact wk1_5
  · exact wk1_6
  · exact wk1_7
  · exact wk1_8
  · exact wk1_9
  · exact wk1_10
  · exact wk1_11
  · exact wk1_12
  · exact wk1_13
  · exact wk1_14
  · exact wk1_15

theorem ways_k2 : ∀ m ∈ M, ((ways A B (1, 1, 1) m).filter fun p => meets p.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) m).filter fun p => !meets p.1 p.2.2).length = 20 := by
  apply forall_mem_of_getD
  intro i hi
  rw [lengths.2.2.2.2.1] at hi
  interval_cases i
  · exact wk2_0
  · exact wk2_1
  · exact wk2_2
  · exact wk2_3
  · exact wk2_4
  · exact wk2_5
  · exact wk2_6
  · exact wk2_7
  · exact wk2_8
  · exact wk2_9
  · exact wk2_10
  · exact wk2_11
  · exact wk2_12
  · exact wk2_13
  · exact wk2_14
  · exact wk2_15

theorem ways_k3 : ∀ m ∈ M, ((ways A B (1, 1, 1) m).filter fun p => meets p.2.1 p.2.2).length = 40 ∧ ((ways A B (1, 1, 1) m).filter fun p => !meets p.2.1 p.2.2).length = 20 := by
  apply forall_mem_of_getD
  intro i hi
  rw [lengths.2.2.2.2.1] at hi
  interval_cases i
  · exact wk3_0
  · exact wk3_1
  · exact wk3_2
  · exact wk3_3
  · exact wk3_4
  · exact wk3_5
  · exact wk3_6
  · exact wk3_7
  · exact wk3_8
  · exact wk3_9
  · exact wk3_10
  · exact wk3_11
  · exact wk3_12
  · exact wk3_13
  · exact wk3_14
  · exact wk3_15

/-- **Sixty ways.** Each of the 16 roots of the mirror of the fourth copy, (3,2,1), is a sum of one root
from each of the copies (1,0,0), (1,1,0), (1,1,1) in exactly 60 ways (`mem_ways` says which triples,
`ways_nodup` that each is listed once). -/
theorem ways_sixty : ∀ m ∈ M, (ways A B (1, 1, 1) m).length = 60 := ways_len

theorem fourth_neg : ∀ r ∈ D, -r ∈ M := by decide +kernel

/-- **The fourth copy is minus the three together.** Each of the 16 roots `r` of the fourth copy,
(-3,-2,-1), is minus a sum of one root from each of the three copies, in exactly 60 ways. -/
theorem fourth_sixty : ∀ r ∈ D, (ways A B (1, 1, 1) (-r)).length = 60 :=
  fun r hr => ways_sixty (-r) (fourth_neg r hr)

/-- **Exactly two meetings of the three pairs.** In every one of the 960 ways, exactly two of the three
partial sums are roots. -/
theorem two_meetings : ∀ m ∈ M, ∀ p ∈ ways A B (1, 1, 1) m, nMeet p = 2 :=
  ways_nm

/-- **Which pair meets, counted.** For each of the 16 roots, in 60 ways: `a + b` is a root in 40,
`a + c` in 40, `b + c` in 40; the pair that does not meet is `(a, b)` in 20, `(a, c)` in 20, `(b, c)` in 20. -/
theorem partial_counts : ∀ m ∈ M,
    ((ways A B (1, 1, 1) m).filter fun p => meets p.1 p.2.1).length = 40 ∧
    ((ways A B (1, 1, 1) m).filter fun p => meets p.1 p.2.2).length = 40 ∧
    ((ways A B (1, 1, 1) m).filter fun p => meets p.2.1 p.2.2).length = 40 ∧
    ((ways A B (1, 1, 1) m).filter fun p => !meets p.1 p.2.1).length = 20 ∧
    ((ways A B (1, 1, 1) m).filter fun p => !meets p.1 p.2.2).length = 20 ∧
    ((ways A B (1, 1, 1) m).filter fun p => !meets p.2.1 p.2.2).length = 20 := by
  intro m hm
  exact ⟨(ways_k1 m hm).1, (ways_k2 m hm).1, (ways_k3 m hm).1, (ways_k1 m hm).2, (ways_k2 m hm).2, (ways_k3 m hm).2⟩

/-- The triples of the copies are additive. -/
theorem trip_add (x y : V) : trip (x + y) = trip x + trip y := by
  simp [trip, Physics.E8.Ground.ceiling]

/-- **A partial sum that is a root is a root of a ten.** In every way of every root of the mirror:
if `a + b` is a root it is at the triple (2,1,0); if `a + c`, at (2,1,1); if `b + c`, at (2,2,1). -/
theorem meeting_in_ten : ∀ m ∈ M, ∀ p ∈ ways A B (1, 1, 1) m,
    (meets p.1 p.2.1 = true → p.1 + p.2.1 ∈ cp (2, 1, 0)) ∧
    (meets p.1 p.2.2 = true → p.1 + p.2.2 ∈ cp (2, 1, 1)) ∧
    (meets p.2.1 p.2.2 = true → p.2.1 + p.2.2 ∈ cp (2, 2, 1)) := by
  intro m _ p hp
  obtain ⟨ha, hb, hc, -⟩ := mem_ways.1 hp
  have ta : trip p.1 = (1, 0, 0) := (Physics.Particles.ThreeAndFamilies.mem_copy.1 (mem_cp.1 ha)).2
  have tb : trip p.2.1 = (1, 1, 0) := (Physics.Particles.ThreeAndFamilies.mem_copy.1 (mem_cp.1 hb)).2
  have tc : trip p.2.2 = (1, 1, 1) := (Physics.Particles.ThreeAndFamilies.mem_copy.1 (mem_cp.1 hc)).2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine mem_cp.2 ⟨Physics.Particles.Families.mem_rl.2 ((isR_iff _).1 h), ?_⟩
    rw [trip_add, ta, tb]; rfl
  · refine mem_cp.2 ⟨Physics.Particles.Families.mem_rl.2 ((isR_iff _).1 h), ?_⟩
    rw [trip_add, ta, tc]; rfl
  · refine mem_cp.2 ⟨Physics.Particles.Families.mem_rl.2 ((isR_iff _).1 h), ?_⟩
    rw [trip_add, tb, tc]; rfl

/-- **Two meetings, in order.** Every way has a first meeting (two of the three roots whose sum is a
root), and then the third root meets that sum, the second meeting giving `m`, a root. -/
theorem chain_of_two : ∀ m ∈ M, isR m = true ∧ ∀ p ∈ ways A B (1, 1, 1) m,
    meets p.1 p.2.1 = true ∨ meets p.1 p.2.2 = true ∨ meets p.2.1 p.2.2 = true := by
  intro m hm
  refine ⟨(isR_iff m).2 (Physics.Particles.Families.mem_rl.1 ((Physics.Particles.ThreeAndFamilies.mem_copy.1
    (mem_cp.1 hm)).1)), fun p hp => ?_⟩
  have h2 := two_meetings m hm p hp
  unfold nMeet at h2
  revert h2
  cases meets p.1 p.2.1 <;> cases meets p.1 p.2.2 <;> cases meets p.2.1 p.2.2 <;> simp

/-! ## §3 The converse -/

theorem sum_ABC : ∀ a ∈ A, cntA B C a = 60 := by
  apply forall_mem_of_getD
  intro i hi
  rw [lengths.1] at hi
  interval_cases i
  · exact sa_ABC_0
  · exact sa_ABC_1
  · exact sa_ABC_2
  · exact sa_ABC_3
  · exact sa_ABC_4
  · exact sa_ABC_5
  · exact sa_ABC_6
  · exact sa_ABC_7
  · exact sa_ABC_8
  · exact sa_ABC_9
  · exact sa_ABC_10
  · exact sa_ABC_11
  · exact sa_ABC_12
  · exact sa_ABC_13
  · exact sa_ABC_14
  · exact sa_ABC_15

theorem sum_ABD : ∀ a ∈ A, cntA B D a = 60 := by
  apply forall_mem_of_getD
  intro i hi
  rw [lengths.1] at hi
  interval_cases i
  · exact sa_ABD_0
  · exact sa_ABD_1
  · exact sa_ABD_2
  · exact sa_ABD_3
  · exact sa_ABD_4
  · exact sa_ABD_5
  · exact sa_ABD_6
  · exact sa_ABD_7
  · exact sa_ABD_8
  · exact sa_ABD_9
  · exact sa_ABD_10
  · exact sa_ABD_11
  · exact sa_ABD_12
  · exact sa_ABD_13
  · exact sa_ABD_14
  · exact sa_ABD_15

theorem sum_ACD : ∀ a ∈ A, cntA C D a = 60 := by
  apply forall_mem_of_getD
  intro i hi
  rw [lengths.1] at hi
  interval_cases i
  · exact sa_ACD_0
  · exact sa_ACD_1
  · exact sa_ACD_2
  · exact sa_ACD_3
  · exact sa_ACD_4
  · exact sa_ACD_5
  · exact sa_ACD_6
  · exact sa_ACD_7
  · exact sa_ACD_8
  · exact sa_ACD_9
  · exact sa_ACD_10
  · exact sa_ACD_11
  · exact sa_ACD_12
  · exact sa_ACD_13
  · exact sa_ACD_14
  · exact sa_ACD_15

theorem sum_BCD : ∀ a ∈ B, cntA C D a = 60 := by
  apply forall_mem_of_getD
  intro i hi
  rw [lengths.2.1] at hi
  interval_cases i
  · exact sa_BCD_0
  · exact sa_BCD_1
  · exact sa_BCD_2
  · exact sa_BCD_3
  · exact sa_BCD_4
  · exact sa_BCD_5
  · exact sa_BCD_6
  · exact sa_BCD_7
  · exact sa_BCD_8
  · exact sa_BCD_9
  · exact sa_BCD_10
  · exact sa_BCD_11
  · exact sa_BCD_12
  · exact sa_BCD_13
  · exact sa_BCD_14
  · exact sa_BCD_15

/-- **The 960.** Take three of the four copies of one kind and one root from each (4096 triples). Exactly
960 of the triples have a sum that is a root, for each of the four choices of three copies (in order:
copies 1,2,3; 1,2,4; 1,3,4; 2,3,4); in fact each root of the first copy of the choice is in exactly 60
of them (`sum_ABC` etc.), 16 x 60 = 960. -/
theorem converse_960 : nTriples A B C = 960 ∧ nTriples A B D = 960 ∧ nTriples A C D = 960 ∧
    nTriples B C D = 960 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold nTriples; rw [sum_map_const _ _ 60 sum_ABC, lengths.1]
  · unfold nTriples; rw [sum_map_const _ _ 60 sum_ABD, lengths.1]
  · unfold nTriples; rw [sum_map_const _ _ 60 sum_ACD, lengths.1]
  · unfold nTriples; rw [sum_map_const _ _ 60 sum_BCD, lengths.2.1]

theorem cv_M2 : ∀ m ∈ cp (-1, -1, -1), (ways A B (-3, -2, -1) m).length = 60 := by
  apply forall_mem_of_getD
  intro i hi
  rw [lengths.2.2.2.2.2.1] at hi
  interval_cases i
  · exact cv_M2_0
  · exact cv_M2_1
  · exact cv_M2_2
  · exact cv_M2_3
  · exact cv_M2_4
  · exact cv_M2_5
  · exact cv_M2_6
  · exact cv_M2_7
  · exact cv_M2_8
  · exact cv_M2_9
  · exact cv_M2_10
  · exact cv_M2_11
  · exact cv_M2_12
  · exact cv_M2_13
  · exact cv_M2_14
  · exact cv_M2_15

theorem cv_M3 : ∀ m ∈ cp (-1, -1, 0), (ways A C (-3, -2, -1) m).length = 60 := by
  apply forall_mem_of_getD
  intro i hi
  rw [lengths.2.2.2.2.2.2.1] at hi
  interval_cases i
  · exact cv_M3_0
  · exact cv_M3_1
  · exact cv_M3_2
  · exact cv_M3_3
  · exact cv_M3_4
  · exact cv_M3_5
  · exact cv_M3_6
  · exact cv_M3_7
  · exact cv_M3_8
  · exact cv_M3_9
  · exact cv_M3_10
  · exact cv_M3_11
  · exact cv_M3_12
  · exact cv_M3_13
  · exact cv_M3_14
  · exact cv_M3_15

theorem cv_M4 : ∀ m ∈ cp (-1, 0, 0), (ways B C (-3, -2, -1) m).length = 60 := by
  apply forall_mem_of_getD
  intro i hi
  rw [lengths.2.2.2.2.2.2.2] at hi
  interval_cases i
  · exact cv_M4_0
  · exact cv_M4_1
  · exact cv_M4_2
  · exact cv_M4_3
  · exact cv_M4_4
  · exact cv_M4_5
  · exact cv_M4_6
  · exact cv_M4_7
  · exact cv_M4_8
  · exact cv_M4_9
  · exact cv_M4_10
  · exact cv_M4_11
  · exact cv_M4_12
  · exact cv_M4_13
  · exact cv_M4_14
  · exact cv_M4_15

/-- **Each root of the mirror is hit sixty times.** For each choice of three of the four copies, every
root `m` of the mirror of the one left out is a sum of one root from each in exactly 60 ways: copies at
(1,0,0), (1,1,0), (1,1,1) reach (3,2,1) (`ways_sixty`); (1,0,0), (1,1,0), (-3,-2,-1) reach (-1,-1,-1);
(1,0,0), (1,1,1), (-3,-2,-1) reach (-1,-1,0); (1,1,0), (1,1,1), (-3,-2,-1) reach (-1,0,0). -/
theorem converse_sixty :
    (∀ m ∈ cp (-1, -1, -1), (ways A B (-3, -2, -1) m).length = 60) ∧
    (∀ m ∈ cp (-1, -1, 0), (ways A C (-3, -2, -1) m).length = 60) ∧
    (∀ m ∈ cp (-1, 0, 0), (ways B C (-3, -2, -1) m).length = 60) := ⟨cv_M2, cv_M3, cv_M4⟩

/-- **A sum that is a root lies only in the mirror of the missing copy.** The sum of one root from each of
three copies has the sum of their triples, so when it is a root it is a root of the copy at that triple. -/
theorem sum_root_in_copy {x y z : V} {t u w : Trip} (hx : x ∈ cp t) (hy : y ∈ cp u) (hz : z ∈ cp w)
    (h : isR (x + y + z) = true) : x + y + z ∈ cp (t + u + w) := by
  have tx := (Physics.Particles.ThreeAndFamilies.mem_copy.1 (mem_cp.1 hx)).2
  have ty := (Physics.Particles.ThreeAndFamilies.mem_copy.1 (mem_cp.1 hy)).2
  have tz := (Physics.Particles.ThreeAndFamilies.mem_copy.1 (mem_cp.1 hz)).2
  refine mem_cp.2 ⟨Physics.Particles.Families.mem_rl.2 ((isR_iff _).1 h), ?_⟩
  rw [trip_add, trip_add, tx, ty, tz]

/-- The four choices of three copies and the mirror of the one left out: the triples add to it. -/
theorem labels_place : lab 0 + lab 1 + lab 2 = -lab 3 ∧ lab 0 + lab 1 + lab 3 = -lab 2 ∧
    lab 0 + lab 2 + lab 3 = -lab 1 ∧ lab 1 + lab 2 + lab 3 = -lab 0 := by decide

end Physics.Particles.FourthIsThree
