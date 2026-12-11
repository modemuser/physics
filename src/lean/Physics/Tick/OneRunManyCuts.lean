import Physics.Stack.TurnHoldsOneHop
import Mathlib

/-!
# One run, many cuts

**Records:** CRY-258
**Shows:**
- Shown (all proofs; finite checks by `decide +kernel`; sizes: 9 by 9 whole matrices, at most 15 mirrors in a product, nine-element lists, 36 pairs of nodes, 8 joins, 256 filters of lists of nine).**
- `Abs.*` (pure algebra, any monoid, any family of self-inverse elements): `conj_last`, `conj_first` (**1**: if `s` is its own inverse and the turn is `s` first, then the rest, then the turn with `s` moved to the other end is `s`, the old turn, `s`; and the other way), `move_last_maps`, `move_first_maps` (the same for.
- `mirM_sq`, `mirM_comm_le`, `mirM_comm`, `mirror9_comm`, `nonJoined_length`, `nonJoined_iff`, `nonJoined_zero`, `pairs_count`, `nonJoined_commute`, `joined_do_not_commute` (**2**): the mirror matrices are involutions; of the 36 pairs of nodes, 8 are joined (`adj_iff_join`: the seven links of E8 and the closing link).
- `Abs.prodL_eq_of_agree`, `turn_eq_of_agree` (**3**): any two orders (lists of the nine, each node once, one a rearrangement of the other) that agree on which of two joined nodes comes first, at every join (the sub-list of the two nodes is the same in both), give the same turn, for ANY such pair, by a general proof.
- `Abs.runMoves_conj`, `chains_ok`, `chain chain end`, `chain_flatAB_end`, `chain_flatBA_end` (**3**): from out from the hub, explicit chains of first-to-last moves (`moves chain` 14 moves, `movesFlatAB` 15, `movesFlatBA` 11; each move is of a node that comes before all its neighbours in the current order, checked,.
**Does not show:**
- diagram, each once a turn (our picture, CRY-020; no theorem here uses it as more than a name of a product). (ii) The names of the nodes: indices 0 to 7 are the model's nodes 1 to 8, index 8 is the closing node (`Nine`); node 4 (index 3) is the hub.
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Tick.OneRunManyCuts

/-! ## 0. Pure algebra: any monoid, any family of self-inverse elements -/

namespace Abs

variable {ι M : Type*} [DecidableEq ι] [Monoid M] (s : ι → M)

/-- The product of a list of elements, the first listed first (acting first). -/
def prodL : List ι → M
  | [] => 1
  | i :: l => prodL l * s i

theorem prodL_append (l1 l2 : List ι) : prodL s (l1 ++ l2) = prodL s l2 * prodL s l1 := by
  induction l1 with
  | nil => simp [prodL]
  | cons i l ih => simp [prodL, ih, mul_assoc]

/-- **(1)** If `s` is its own inverse and the turn is `s` first, then the rest, the turn with `s`
moved to the end is `s`, the old turn, `s`. -/
theorem conj_last {x : ι} (hx : s x * s x = 1) {T R : M} (h : T = R * s x) :
    s x * R = s x * T * s x := by
  subst h
  calc s x * R = s x * R * (s x * s x) := by rw [hx, mul_one]
    _ = s x * (R * s x) * s x := by simp only [mul_assoc]

/-- **(1)** The other way: the turn is the rest after `s` first... that is, `s` last; moved to the
front it is again `s`, the old turn, `s`. -/
theorem conj_first {x : ι} (hx : s x * s x = 1) {T R : M} (h : T = s x * R) :
    R * s x = s x * T * s x := by
  subst h
  calc R * s x = (s x * s x) * R * s x := by rw [hx, one_mul]
    _ = s x * (s x * R) * s x := by simp only [mul_assoc]

/-- **(1) for maps of a set** (in particular of (vector, frame)): `s` self-inverse, the turn `T` is
`s` first and then `R`; then `R` first and `s` last is `s`, `T`, `s`. -/
theorem move_last_maps {X : Type*} (s R T : X → X) (hs : ∀ v, s (s v) = v)
    (hT : ∀ v, T v = R (s v)) : ∀ v, s (R v) = s (T (s v)) := by
  intro v
  rw [hT, hs]

/-- **(1) for maps**, the other way: `T` is `R` first and then `s`; moving `s` to the front gives
`s`, `T`, `s`. -/
theorem move_first_maps {X : Type*} (s R T : X → X) (hs : ∀ v, s (s v) = v)
    (hT : ∀ v, T v = s (R v)) : ∀ v, R (s v) = s (T (s v)) := by
  intro v
  rw [hT, hs]

/-- The order of mirrors, node moved to the end: remove the first occurrence of `x` and put it last. -/
def moveL (x : ι) : List ι → List ι
  | [] => []
  | y :: l => if y = x then l ++ [x] else y :: moveL x l

/-- `x` comes before all its neighbours: every element before the first `x` is not a neighbour. -/
def srcB (joinB : ι → ι → Bool) (x : ι) : List ι → Bool
  | [] => true
  | y :: l => if y = x then true else (!joinB x y && srcB joinB x l)

theorem prodL_moveL (hs : ∀ i, s i * s i = 1) (joinB : ι → ι → Bool)
    (hc : ∀ i j, joinB i j = false → s i * s j = s j * s i) (x : ι) :
    ∀ L : List ι, x ∈ L → srcB joinB x L = true →
      prodL s (moveL x L) = s x * prodL s L * s x := by
  intro L
  induction L with
  | nil => intro h; simp at h
  | cons y l ih =>
    intro hmem hsrc
    by_cases hy : y = x
    · subst hy
      simp only [moveL, ite_true, prodL_append, prodL]
      have := conj_last s (hs y) (T := prodL s l * s y) (R := prodL s l) rfl
      rw [← this]
      simp [mul_assoc]
    · have hxl : x ∈ l := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm hy
        · exact h
      simp only [srcB, hy, ite_false, Bool.and_eq_true, Bool.not_eq_true'] at hsrc
      have hcm := hc x y hsrc.1
      simp only [moveL, hy, ite_false, prodL]
      rw [ih hxl hsrc.2]
      calc (s x * prodL s l * s x) * s y = s x * prodL s l * (s x * s y) := by simp only [mul_assoc]
        _ = s x * prodL s l * (s y * s x) := by rw [hcm]
        _ = s x * (prodL s l * s y) * s x := by simp only [mul_assoc]

/-- A list of moves is allowed from an order: each moved node is in the order and comes before all
its neighbours in the order at that moment. -/
def okMoves (joinB : ι → ι → Bool) : List ι → List ι → Bool
  | [], _ => true
  | x :: xs, L => decide (x ∈ L) && srcB joinB x L && okMoves joinB xs (moveL x L)

/-- The order after the moves. -/
def runMoves : List ι → List ι → List ι
  | [], L => L
  | x :: xs, L => runMoves xs (moveL x L)

/-- The named product of mirrors `s x1 * s x2 * ... * s xk`. -/
def fwd (xs : List ι) : M := (xs.map s).prod
/-- Its inverse: `s xk * ... * s x1`. -/
def rev (xs : List ι) : M := ((xs.map s).reverse).prod

/-- **(3)** The turn after a chain of allowed first-to-last moves is the old turn conjugated by the
named product of the moved mirrors. -/
theorem runMoves_conj (hs : ∀ i, s i * s i = 1) (joinB : ι → ι → Bool)
    (hc : ∀ i j, joinB i j = false → s i * s j = s j * s i) :
    ∀ (xs L : List ι), okMoves joinB xs L = true →
      prodL s (runMoves xs L) = rev s xs * prodL s L * fwd s xs := by
  intro xs
  induction xs with
  | nil => intro L _; simp [runMoves, rev, fwd]
  | cons x xs ih =>
    intro L hok
    simp only [okMoves, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hm, hsrc⟩, hrest⟩ := hok
    simp only [runMoves]
    rw [ih _ hrest, prodL_moveL s hs joinB hc x L hm hsrc]
    simp only [rev, fwd, List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, mul_assoc]

theorem rev_mul_fwd (hs : ∀ i, s i * s i = 1) (xs : List ι) :
    rev s xs * fwd s xs = 1 ∧ fwd s xs * rev s xs = 1 := by
  induction xs with
  | nil => simp [rev, fwd]
  | cons x xs ih =>
    simp only [rev, fwd, List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one] at ih ⊢
    constructor
    · calc (((xs.map s).reverse).prod * s x) * (s x * (xs.map s).prod)
          = ((xs.map s).reverse).prod * (s x * s x) * (xs.map s).prod := by simp only [mul_assoc]
        _ = 1 := by rw [hs, mul_one]; exact ih.1
    · calc s x * (xs.map s).prod * (((xs.map s).reverse).prod * s x)
          = s x * ((xs.map s).prod * ((xs.map s).reverse).prod) * s x := by simp only [mul_assoc]
        _ = 1 := by rw [ih.2, mul_one, hs]

theorem commute_prodL (x : ι) (a : List ι) (h : ∀ z ∈ a, s x * s z = s z * s x) :
    s x * prodL s a = prodL s a * s x := by
  induction a with
  | nil => simp [prodL]
  | cons z a ih =>
    have h1 := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have h2 := h z (List.mem_cons_self)
    simp only [prodL]
    calc s x * (prodL s a * s z) = (s x * prodL s a) * s z := by simp only [mul_assoc]
      _ = prodL s a * (s x * s z) := by rw [h1]; simp only [mul_assoc]
      _ = prodL s a * (s z * s x) := by rw [h2]
      _ = prodL s a * s z * s x := by simp only [mul_assoc]

/-- A product of pairwise commuting self-inverse elements is self-inverse. -/
theorem prodL_sq (hs : ∀ i, s i * s i = 1) :
    ∀ l : List ι, l.Pairwise (fun a b => s a * s b = s b * s a) → prodL s l * prodL s l = 1 := by
  intro l
  induction l with
  | nil => intro _; simp [prodL]
  | cons z l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    obtain ⟨h1, h2⟩ := hp
    have hcomm := commute_prodL s z l h1
    simp only [prodL]
    calc prodL s l * s z * (prodL s l * s z) = prodL s l * (s z * prodL s l) * s z := by
          simp only [mul_assoc]
      _ = prodL s l * (prodL s l * s z) * s z := by rw [hcomm]
      _ = (prodL s l * prodL s l) * (s z * s z) := by simp only [mul_assoc]
      _ = 1 := by rw [ih h2, hs, mul_one]

/-- **(3), the general statement.** Two orders of the same nodes, each node once, that agree at every
join on which of the two comes first (the sub-list of the two nodes is the same), give the same
product, whenever mirrors of nodes that are not joined commute. -/
theorem prodL_eq_of_agree (joinB : ι → ι → Bool) (hsymm : ∀ i j, joinB i j = joinB j i)
    (hc : ∀ i j, joinB i j = false → s i * s j = s j * s i) :
    ∀ (l1 l2 : List ι), l1.Nodup → l1.Perm l2 →
      (∀ i j, joinB i j = true →
        l1.filter (fun z => decide (z = i ∨ z = j)) = l2.filter (fun z => decide (z = i ∨ z = j))) →
      prodL s l1 = prodL s l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ hp _
    have := hp.symm.eq_nil
    subst this
    rfl
  | cons x t ih =>
    intro l2 hnd hperm hagree
    have hxt : x ∉ t := (List.nodup_cons.mp hnd).1
    have htnd : t.Nodup := (List.nodup_cons.mp hnd).2
    have hmem : x ∈ l2 := hperm.subset List.mem_cons_self
    obtain ⟨a, b, hl2⟩ := List.append_of_mem hmem
    subst hl2
    have hnd2 : (a ++ x :: b).Nodup := hperm.nodup_iff.mp hnd
    have hnd3 : (x :: (a ++ b)).Nodup := (List.nodup_middle).mp hnd2
    have hxab : x ∉ a ++ b := (List.nodup_cons.mp hnd3).1
    have hxa : x ∉ a := fun h => hxab (List.mem_append_left _ h)
    -- the neighbours of x are not in front of it
    have hnadj : ∀ y ∈ a, joinB x y = false := by
      intro y hy
      by_contra hne
      have hadj : joinB x y = true := by simpa using hne
      have h := hagree x y hadj
      rw [List.filter_append] at h
      have h1 : (x :: t).filter (fun z => decide (z = x ∨ z = y)) =
          x :: t.filter (fun z => decide (z = x ∨ z = y)) := by
        simp [List.filter_cons]
      rw [h1] at h
      have hya : y ∈ a.filter (fun z => decide (z = x ∨ z = y)) := by
        simp [List.mem_filter, hy]
      cases hfa : a.filter (fun z => decide (z = x ∨ z = y)) with
      | nil => rw [hfa] at hya; simp at hya
      | cons z r =>
        rw [hfa] at h
        have hzx : x = z := (by simpa using h : x = z ∧ _).1
        have hza : z ∈ a := by
          have : z ∈ a.filter (fun z => decide (z = x ∨ z = y)) := by rw [hfa]; simp
          exact (List.mem_filter.mp this).1
        exact hxa (hzx ▸ hza)
    have hcomm : ∀ z ∈ a, s x * s z = s z * s x := fun z hz => hc x z (hnadj z hz)
    have hmid : (x :: t).Perm (x :: (a ++ b)) := hperm.trans (List.perm_middle)
    have htp : t.Perm (a ++ b) := (List.perm_cons x).mp hmid
    have hag : ∀ i j, joinB i j = true →
        t.filter (fun z => decide (z = i ∨ z = j)) =
          (a ++ b).filter (fun z => decide (z = i ∨ z = j)) := by
      intro i j hij
      have H := hagree i j hij
      rw [List.filter_append] at H
      rw [List.filter_append]
      by_cases px : (x = i ∨ x = j)
      · have hfa : a.filter (fun z => decide (z = i ∨ z = j)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz
          simp only [decide_eq_true_eq]
          intro hzij
          rcases hzij with hzi | hzj <;> rcases px with hxi | hxj
          · exact hxa (by rw [hxi, ← hzi]; exact hz)
          · subst hzi; subst hxj
            have := hnadj z hz
            rw [hsymm] at this; rw [this] at hij; exact Bool.false_ne_true hij
          · subst hzj; subst hxi
            have := hnadj z hz
            rw [this] at hij; exact Bool.false_ne_true hij
          · exact hxa (by rw [hxj, ← hzj]; exact hz)
        rw [hfa] at H ⊢
        have h1 : (x :: t).filter (fun z => decide (z = i ∨ z = j)) =
            x :: t.filter (fun z => decide (z = i ∨ z = j)) := by
          simp [List.filter_cons, px]
        have h2 : (x :: b).filter (fun z => decide (z = i ∨ z = j)) =
            x :: b.filter (fun z => decide (z = i ∨ z = j)) := by
          simp [List.filter_cons, px]
        rw [h1, h2] at H
        simpa using H
      · have h1 : (x :: t).filter (fun z => decide (z = i ∨ z = j)) =
            t.filter (fun z => decide (z = i ∨ z = j)) := by
          simp [List.filter_cons, px]
        have h2 : (x :: b).filter (fun z => decide (z = i ∨ z = j)) =
            b.filter (fun z => decide (z = i ∨ z = j)) := by
          simp [List.filter_cons, px]
        rw [h1, h2] at H
        exact H
    have IH := ih (a ++ b) htnd htp hag
    have hL : prodL s (a ++ x :: b) = prodL s (a ++ b) * s x := by
      rw [prodL_append, prodL_append]
      simp only [prodL]
      calc prodL s b * s x * prodL s a = prodL s b * (s x * prodL s a) := by simp only [mul_assoc]
        _ = prodL s b * (prodL s a * s x) := by rw [commute_prodL s x a hcomm]
        _ = prodL s b * prodL s a * s x := by simp only [mul_assoc]
    rw [hL, ← IH]
    rfl

end Abs

/-- A conjugate's powers are the powers' conjugate. -/
theorem conj_pow {N : Type*} [Monoid N] (g gi T : N) (h1 : gi * g = 1) (h2 : g * gi = 1) (k : ℕ) :
    (gi * T * g) ^ k = gi * T ^ k * g := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc gi * T ^ k * g * (gi * T * g) = gi * T ^ k * (g * gi) * T * g := by simp only [mul_assoc]
      _ = gi * (T ^ k * T) * g := by rw [h2, mul_one]; simp only [mul_assoc]

/-! ## 1. The nine mirrors as matrices; the 28 pairs that commute -/

open Matrix Physics.E8.Storeys Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
open Physics.Tick.DayOutFromHub (turn9c Mc9 Mc9_eq Mc9_30 Mc9_pow betaC)

/-- Nine-by-nine whole matrices: maps of (vector, frame) = nine-vectors. -/
abbrev Mx := Matrix (Fin 9) (Fin 9) ℤ

/-- The mirror of node `i` as a matrix (`Turn.smat9`). Indices 0 to 7 are the tower's nodes 1 to 8,
index 8 is the closing node. -/
def mirM (i : Fin 9) : Mx := Physics.Stack.Turn.smat9 i

/-- Two nodes are joined in the nine-node diagram (put in as the diagram `Nine.C9`). -/
def joinB (i j : Fin 9) : Bool := decide (i ≠ j ∧ C9 i j ≠ 0)

/-- The turn of an order of mirrors (a list of nodes, the first listed acting first). -/
def turnL (l : List (Fin 9)) : Mx := Abs.prodL mirM l

theorem mirM_apply (i : Fin 9) (v : Fin 9 → ℤ) : mirror9 i v = mirM i *ᵥ v :=
  Physics.Stack.Turn.mirror9_mulVec i v

theorem mirM_sq : ∀ i, mirM i * mirM i = 1 := by decide +kernel

theorem joinB_symm : ∀ i j, joinB i j = joinB j i := by decide +kernel

theorem mirM_comm_le : ∀ i j : Fin 9, (decide (i ≤ j) && !joinB i j) = true →
    mirM i * mirM j = mirM j * mirM i := by
  decide +kernel

/-- **(2)** The mirrors of two nodes that are not joined commute, as matrices. -/
theorem mirM_comm : ∀ i j, joinB i j = false → mirM i * mirM j = mirM j * mirM i := by
  intro i j h
  rcases le_total i j with hl | hg
  · exact mirM_comm_le i j (by simp [hl, h])
  · have h' : joinB j i = false := by rw [joinB_symm]; exact h
    exact (mirM_comm_le j i (by simp [hg, h'])).symm

/-- **(2)** The same as maps of nine-vectors. -/
theorem mirror9_comm (i j : Fin 9) (h : C9 i j = 0) (v : Fin 9 → ℤ) :
    mirror9 i (mirror9 j v) = mirror9 j (mirror9 i v) := by
  have hadj : joinB i j = false := by simp [joinB, h]
  rw [mirM_apply, mirM_apply, mirM_apply, mirM_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    mirM_comm i j hadj]

/-- The eight joins of the nine-node diagram (seven links of E8 and the closing link), as indices. -/
def joinsIdx : List (Fin 9 × Fin 9) :=
  [(0, 2), (2, 3), (3, 1), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]

theorem adj_iff_join : ∀ i j : Fin 9, joinB i j = true ↔ ((i, j) ∈ joinsIdx ∨ (j, i) ∈ joinsIdx) := by
  decide +kernel

/-- **(2)** The 28 pairs of nodes (`i < j`) that are not joined. -/
def nonJoined : List (Fin 9 × Fin 9) :=
  [(0, 1), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8),
   (1, 2), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8),
   (2, 4), (2, 5), (2, 6), (2, 7), (2, 8),
   (3, 5), (3, 6), (3, 7), (3, 8),
   (4, 6), (4, 7), (4, 8),
   (5, 7), (5, 8),
   (6, 8)]

theorem nonJoined_length : nonJoined.length = 28 := by decide

theorem nonJoined_iff : ∀ i j : Fin 9, i.val < j.val → (joinB i j = false ↔ (i, j) ∈ nonJoined) := by
  decide +kernel

/-- The unjoined pairs have no link (`C9 = 0`) and are ordered. -/
theorem nonJoined_zero : ∀ p ∈ nonJoined, C9 p.1 p.2 = 0 ∧ p.1 < p.2 := by decide +kernel

/-- 36 pairs, 8 joined, 28 not. -/
theorem pairs_count :
    (Finset.univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2).card = 36 ∧
    (Finset.univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ C9 p.1 p.2 ≠ 0).card = 8 ∧
    (Finset.univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ C9 p.1 p.2 = 0).card = 28 := by
  decide +kernel

theorem joinsIdx_length : joinsIdx.length = 8 := by decide

/-- **(2)** The mirrors of the 28 unjoined pairs commute. -/
theorem nonJoined_commute : ∀ p ∈ nonJoined, mirM p.1 * mirM p.2 = mirM p.2 * mirM p.1 := by
  decide +kernel

/-- For contrast: the mirrors of the 8 joined pairs do not commute. -/
theorem joined_do_not_commute : ∀ p ∈ joinsIdx, mirM p.1 * mirM p.2 ≠ mirM p.2 * mirM p.1 := by
  decide +kernel

/-! ## 2. Orders: the named lists, and the general agreement theorem -/

/-- Out from the hub (as `DayOutFromHub.outOrder`): nodes 4, 2, 3, 5, 1, 6, 7, 8, closing. -/
def outOrder : List (Fin 9) := Physics.Tick.DayOutFromHub.outOrder

/-- A second listing with the same orientation: the hub, the long arm out to the closing node, then
the two short arms. -/
def outOrder2 : List (Fin 9) := [3, 4, 5, 6, 7, 8, 1, 2, 0]

/-- A third listing with the same orientation: the hub, node 2, the colour arm, then the long arm. -/
def outOrder3 : List (Fin 9) := [3, 2, 0, 1, 4, 5, 6, 7, 8]

/-- The tower's own numbering: nodes 1 to 8, then the closing node. -/
def towerOrder : List (Fin 9) := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- A second listing of the tower's orientation (every join has the farther node from the closing
node first). -/
def towerOrder2 : List (Fin 9) := [1, 0, 2, 3, 4, 5, 6, 7, 8]

/-- Class A: the closing node with nodes 7, 5, 2, 3 (indices 8, 6, 4, 1, 2). -/
def classA : List (Fin 9) := [8, 6, 4, 1, 2]

/-- Class B: nodes 8, 6, 4 (the hub), 1 (indices 7, 5, 3, 0). -/
def classB : List (Fin 9) := [7, 5, 3, 0]

/-- The flattest order, class A first and then class B. -/
def flatAB : List (Fin 9) := classA ++ classB

/-- The flattest order the other way, class B first and then class A. -/
def flatBA : List (Fin 9) := classB ++ classA

/-- Two orders agree on which of two joined nodes comes first, for every join. -/
abbrev Agree (l1 l2 : List (Fin 9)) : Prop :=
  ∀ i j : Fin 9, joinB i j = true →
    l1.filter (fun z => decide (z = i ∨ z = j)) = l2.filter (fun z => decide (z = i ∨ z = j))

/-- **(3)** Any two orders (rearrangements of one another, each node once) that agree on which of
two joined nodes comes first, at every join, have the same turn. -/
theorem turn_eq_of_agree (l1 l2 : List (Fin 9)) (hn : l1.Nodup) (hp : l1.Perm l2)
    (ha : Agree l1 l2) : turnL l1 = turnL l2 :=
  Abs.prodL_eq_of_agree mirM joinB joinB_symm mirM_comm l1 l2 hn hp ha

theorem turnL_out : turnL outOrder = Mc9 := by
  show Abs.prodL mirM Physics.Tick.DayOutFromHub.outOrder = Mc9
  rw [← Mc9_eq]
  decide +kernel

/-- `turn9c` is the turn of the list `outOrder`, on nine-vectors. -/
theorem turn9c_eq_turnL (v : Fin 9 → ℤ) : turn9c v = turnL outOrder *ᵥ v := by
  rw [turnL_out]; exact Physics.Tick.DayOutFromHub.turn9c_eq v

/-- **(3)** A second listing of "out from the hub" has the same turn. -/
theorem out_second : turnL outOrder2 = turnL outOrder :=
  turn_eq_of_agree _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **(3)** And a third. -/
theorem out_third : turnL outOrder3 = turnL outOrder :=
  turn_eq_of_agree _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **(3)** The second listing acts as `turn9c` on every nine-vector. -/
theorem out_second_maps (v : Fin 9 → ℤ) : turnL outOrder2 *ᵥ v = turn9c v := by
  rw [out_second, ← turn9c_eq_turnL]

theorem out_third_maps (v : Fin 9 → ℤ) : turnL outOrder3 *ᵥ v = turn9c v := by
  rw [out_third, ← turn9c_eq_turnL]

theorem turnL_tower : turnL towerOrder = Physics.Stack.Turn.M9 := by
  rw [← Physics.Stack.Turn.M9_eq]
  unfold turnL towerOrder
  decide +kernel

/-- `Turn.turn9` (the tower's numbering) is the turn of the list `towerOrder`. -/
theorem turn9_eq_turnL (v : Fin 9 → ℤ) : Physics.Stack.Turn.turn9 v = turnL towerOrder *ᵥ v := by
  rw [turnL_tower]; exact Physics.Stack.Turn.turn9_eq_mulVec v

/-! ## 3. Chains of first-to-last moves, and the named conjugators -/

/-- Moves from out from the hub to the tower's numbering (14 moves; node indices). -/
def movesTower : List (Fin 9) := [3, 1, 2, 4, 3, 5, 4, 6, 5, 7, 6, 8, 7, 8]

/-- Moves from out from the hub to the flattest order, class A first (15 moves). -/
def movesFlatAB : List (Fin 9) := [3, 1, 2, 0, 4, 3, 1, 2, 0, 5, 4, 3, 6, 5, 7]

/-- Moves from out from the hub to the flattest order, class B first (11 moves). -/
def movesFlatBA : List (Fin 9) := [3, 1, 2, 0, 4, 3, 1, 2, 5, 4, 6]

/-- Every move is allowed (the moved node is in the order and before all its neighbours). -/
theorem chains_ok :
    Abs.okMoves joinB movesTower outOrder = true ∧
    Abs.okMoves joinB movesFlatAB outOrder = true ∧
    Abs.okMoves joinB movesFlatBA outOrder = true := by
  decide +kernel

/-- The tower's numbering is reached exactly, as a list. -/
theorem chain_tower_end : Abs.runMoves movesTower outOrder = towerOrder := by decide +kernel

/-- The order reached by the second chain (class A nodes first up to the swaps). -/
theorem chain_flatAB_end : Abs.runMoves movesFlatAB outOrder = [8, 1, 2, 0, 4, 3, 6, 5, 7] := by
  decide +kernel

theorem chain_flatBA_end : Abs.runMoves movesFlatBA outOrder = [7, 8, 0, 3, 1, 2, 5, 4, 6] := by
  decide +kernel

/-- The reached orders have the orientation of the named ones: the same turn. -/
theorem flatAB_agree : turnL flatAB = turnL [8, 1, 2, 0, 4, 3, 6, 5, 7] :=
  turn_eq_of_agree _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem flatBA_agree : turnL flatBA = turnL [7, 8, 0, 3, 1, 2, 5, 4, 6] :=
  turn_eq_of_agree _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The named product of mirrors that carries out from the hub to the tower's numbering. -/
def gTower : Mx := Abs.fwd mirM movesTower
def gTowerInv : Mx := Abs.rev mirM movesTower
def gFlatAB : Mx := Abs.fwd mirM movesFlatAB
def gFlatABInv : Mx := Abs.rev mirM movesFlatAB
def gFlatBA : Mx := Abs.fwd mirM movesFlatBA
def gFlatBAInv : Mx := Abs.rev mirM movesFlatBA

theorem g_inverse (xs : List (Fin 9)) :
    Abs.rev mirM xs * Abs.fwd mirM xs = 1 ∧ Abs.fwd mirM xs * Abs.rev mirM xs = 1 :=
  Abs.rev_mul_fwd mirM mirM_sq xs

theorem turn_conj_of_chain (xs : List (Fin 9)) (h : Abs.okMoves joinB xs outOrder = true) :
    turnL (Abs.runMoves xs outOrder) = Abs.rev mirM xs * Mc9 * Abs.fwd mirM xs := by
  have h1 := Abs.runMoves_conj mirM mirM_sq joinB mirM_comm xs outOrder h
  have h2 : Abs.prodL mirM outOrder = Mc9 := turnL_out
  rw [h2] at h1
  exact h1

/-- **(3, b)** The tower's own turn is out from the hub conjugated by `gTower`. -/
theorem turn_tower_conj : Physics.Stack.Turn.M9 = gTowerInv * Mc9 * gTower := by
  have h := turn_conj_of_chain movesTower chains_ok.1
  rw [chain_tower_end, turnL_tower] at h
  exact h

/-- **(3, a)** The flattest order with class A first is out from the hub conjugated by `gFlatAB`. -/
theorem turn_flatAB_conj : turnL flatAB = gFlatABInv * Mc9 * gFlatAB := by
  have h := turn_conj_of_chain movesFlatAB chains_ok.2.1
  rw [chain_flatAB_end, ← flatAB_agree] at h
  exact h

/-- **(3, a)** And with class B first, by `gFlatBA`. -/
theorem turn_flatBA_conj : turnL flatBA = gFlatBAInv * Mc9 * gFlatBA := by
  have h := turn_conj_of_chain movesFlatBA chains_ok.2.2
  rw [chain_flatBA_end, ← flatBA_agree] at h
  exact h

/-- As maps of (vector, frame): the tower's turn is `g^-1 ∘ turn9c ∘ g`. -/
theorem turn9_conj_maps (v : Fin 9 → ℤ) :
    Physics.Stack.Turn.turn9 v = gTowerInv *ᵥ (turn9c (gTower *ᵥ v)) := by
  rw [Physics.Stack.Turn.turn9_eq_mulVec, Physics.Tick.DayOutFromHub.turn9c_eq, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, turn_tower_conj, mul_assoc]

/-- Distance from the closing node along the diagram, indices 0 to 8. -/
def distClosing : Fin 9 → ℕ := ![7, 6, 6, 5, 4, 3, 2, 1, 0]

/-- **(3, c)** "In to the closing node": each join has the node farther from the closing node first.
This holds in the tower's numbering and in a second listing, so the tower's numbering IS "in to the
closing node" (one orientation, one turn, one conjugator). -/
theorem inToClosing_is_tower :
    (∀ e ∈ joinsIdx, (distClosing e.1 = distClosing e.2 + 1 ∧
        towerOrder.idxOf e.1 < towerOrder.idxOf e.2) ∨
      (distClosing e.2 = distClosing e.1 + 1 ∧ towerOrder.idxOf e.2 < towerOrder.idxOf e.1)) := by
  decide +kernel

theorem towerOrder2_same : turnL towerOrder2 = Physics.Stack.Turn.M9 := by
  rw [← turnL_tower]
  exact turn_eq_of_agree _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## 4. Thirty turns, days, rings, frames: carried by conjugation -/

open Physics.Tick.DayIsHub (Pm Pm_mulVec)
open Physics.Particles.ThreeAndFamilies (rl)

/-- **(4)** A conjugate of the turn out from the hub, thirty times: for every nine-vector `v` it is
`v` plus the day's vector, measured after `g`, times `delta`: a pure shift of frames. -/
theorem thirty_conj_vec (g gi : Mx) (h1 : gi * g = 1) (h2 : g * gi = 1) (hgi : gi *ᵥ delta = delta)
    (v : Fin 9 → ℤ) :
    (gi * Mc9 * g) ^ 30 *ᵥ v = v + (pair (wOf (g *ᵥ v)) betaC) • delta := by
  rw [conj_pow g gi Mc9 h1 h2, Mc9_pow, Physics.Tick.DayOutFromHub.Mc9_30_eq]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Pm_mulVec,
    Physics.Tick.DayOutFromHub.cc9_dot, Matrix.mulVec_add, Matrix.mulVec_smul, hgi,
    Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

/-- The tower's own day, by conjugation: the tower's `Turn.shiftM`. -/
theorem thirty_tower_conj : gTowerInv * Mc9_30 * gTower = Physics.Stack.Turn.shiftM := by decide +kernel

/-- The explicit rows (the day's row `c`: `c · v = pair (wOf v) beta`). -/
def betaFlat : Fin 8 → ℤ := ![1, 0, 0, 3, 0, 2, 0, 1]
def ccFlatAB : Fin 9 → ℤ := ![2, -3, -4, 6, -5, 4, -3, 2, -1]
def ccFlatBA : Fin 9 → ℤ := ![-2, 3, 4, -6, 5, -4, 3, -2, 1]

theorem ccFlatAB_dot (v : Fin 9 → ℤ) : ccFlatAB ⬝ᵥ v = pair (wOf v) betaFlat := by
  simp [ccFlatAB, betaFlat, pair, wOf, dotProduct, mulVec, Fin.sum_univ_succ, E8,
    CartanMatrix.E] <;> ring

theorem ccFlatBA_dot (v : Fin 9 → ℤ) : ccFlatBA ⬝ᵥ v = pair (wOf v) (-betaFlat) := by
  simp [ccFlatBA, betaFlat, pair, wOf, dotProduct, mulVec, Fin.sum_univ_succ, E8,
    CartanMatrix.E] <;> ring

/-- **The flattest day.** Square 30. -/
theorem pair_betaFlat : pair betaFlat betaFlat = 30 := by decide

/-- It is half the marks on class B (nodes 1, 4, 6, 8 = indices 0, 3, 5, 7), nought elsewhere. -/
theorem betaFlat_half_marks :
    ∀ k : Fin 8, 2 * betaFlat k = if k ∈ [0, 3, 5, 7] then delta k.castSucc else 0 := by
  decide +kernel

theorem fwd_fix_aux (l : List Mx) (h : ∀ m ∈ l, m *ᵥ delta = delta) : l.prod *ᵥ delta = delta := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [List.prod_cons, ← Matrix.mulVec_mulVec, ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')),
      h m List.mem_cons_self]

theorem mirM_fix : ∀ i, mirM i *ᵥ delta = delta := by decide +kernel

theorem fwd_fix (xs : List (Fin 9)) : Abs.fwd mirM xs *ᵥ delta = delta := by
  apply fwd_fix_aux
  intro m hm
  simp only [List.mem_map] at hm
  obtain ⟨i, _, rfl⟩ := hm
  exact mirM_fix i

theorem rev_fix (xs : List (Fin 9)) : Abs.rev mirM xs *ᵥ delta = delta := by
  apply fwd_fix_aux
  intro m hm
  simp only [List.mem_reverse, List.mem_map] at hm
  obtain ⟨i, _, rfl⟩ := hm
  exact mirM_fix i

/-- **(4)** Thirty turns of the tower's order are a pure shift by the tower's own day, and the day
is the `g`-image of `betaC`. -/
theorem thirty_tower (v : Fin 9 → ℤ) :
    (turnL towerOrder) ^ 30 *ᵥ v = shiftBy Physics.Stack.Turn.beta v ∧
    (turnL towerOrder) ^ 30 *ᵥ v = v + (pair (wOf (gTower *ᵥ v)) betaC) • delta := by
  have h1 := (g_inverse movesTower).1
  have h2 := (g_inverse movesTower).2
  constructor
  · rw [turnL_tower, Physics.Stack.Turn.M9_pow_thirty, Physics.Stack.Turn.shiftM_mulVec, Physics.Stack.Turn.cc_dot]; rfl
  · rw [turnL_tower, turn_tower_conj]
    exact thirty_conj_vec gTower gTowerInv h1 h2 (rev_fix _) v

theorem thirty_flatAB (v : Fin 9 → ℤ) :
    (turnL flatAB) ^ 30 *ᵥ v = shiftBy betaFlat v ∧
    (turnL flatAB) ^ 30 *ᵥ v = v + (pair (wOf (gFlatAB *ᵥ v)) betaC) • delta := by
  have h1 := (g_inverse movesFlatAB).1
  have h2 := (g_inverse movesFlatAB).2
  constructor
  · rw [turn_flatAB_conj, conj_pow gFlatAB gFlatABInv Mc9 h1 h2, Mc9_pow]
    have : gFlatABInv * Mc9_30 * gFlatAB = Pm ccFlatAB := by decide +kernel
    rw [this, Pm_mulVec, ccFlatAB_dot]; rfl
  · rw [turn_flatAB_conj]
    exact thirty_conj_vec gFlatAB gFlatABInv h1 h2 (rev_fix _) v

theorem thirty_flatBA (v : Fin 9 → ℤ) :
    (turnL flatBA) ^ 30 *ᵥ v = shiftBy (-betaFlat) v ∧
    (turnL flatBA) ^ 30 *ᵥ v = v + (pair (wOf (gFlatBA *ᵥ v)) betaC) • delta := by
  have h1 := (g_inverse movesFlatBA).1
  have h2 := (g_inverse movesFlatBA).2
  constructor
  · rw [turn_flatBA_conj, conj_pow gFlatBA gFlatBAInv Mc9 h1 h2, Mc9_pow]
    have : gFlatBAInv * Mc9_30 * gFlatBA = Pm ccFlatBA := by decide +kernel
    rw [this, Pm_mulVec, ccFlatBA_dot]; rfl
  · rw [turn_flatBA_conj]
    exact thirty_conj_vec gFlatBA gFlatBAInv h1 h2 (rev_fix _) v

/-- **(4)** Thirty turns on `(alpha, n)`: the E8 part stays, the frame count moves by the pairing
with the day. -/
theorem thirty_ofPair_flatAB (α : Fin 8 → ℤ) (n : ℤ) :
    (turnL flatAB) ^ 30 *ᵥ ofPair α n = ofPair α (n + pair α betaFlat) := by
  rw [(thirty_flatAB _).1, shiftBy_ofPair]

theorem thirty_ofPair_flatBA (α : Fin 8 → ℤ) (n : ℤ) :
    (turnL flatBA) ^ 30 *ᵥ ofPair α n = ofPair α (n + pair α (-betaFlat)) := by
  rw [(thirty_flatBA _).1, shiftBy_ofPair]

theorem thirty_ofPair_tower (α : Fin 8 → ℤ) (n : ℤ) :
    (turnL towerOrder) ^ 30 *ᵥ ofPair α n = ofPair α (n + pair α Physics.Stack.Turn.beta) := by
  rw [(thirty_tower _).1, shiftBy_ofPair]

/-- **(4)** The day, moved by `g`: `wOf (g^-1 (betaC, 0))` is the new day, for all three. -/
theorem g_image_days :
    wOf (gTowerInv *ᵥ ofPair betaC 0) = Physics.Stack.Turn.beta ∧
    wOf (gFlatABInv *ᵥ ofPair betaC 0) = betaFlat ∧
    wOf (gFlatBAInv *ᵥ ofPair betaC 0) = -betaFlat := by
  decide +kernel

/-- **(4)** The pairing with the new day is the pairing of the `g`-image with `betaC`. -/
theorem g_image_pair (v : Fin 9 → ℤ) :
    pair (wOf (gFlatAB *ᵥ v)) betaC = pair (wOf v) betaFlat ∧
    pair (wOf (gFlatBA *ᵥ v)) betaC = pair (wOf v) (-betaFlat) ∧
    pair (wOf (gTower *ᵥ v)) betaC = pair (wOf v) Physics.Stack.Turn.beta := by
  have key : ∀ (a b : ℤ), v + a • delta = v + b • delta → a = b := by
    intro a b h
    have := congrFun h 8
    simpa [delta] using this
  refine ⟨?_, ?_, ?_⟩
  · exact key _ _ (((thirty_flatAB v).2).symm.trans (thirty_flatAB v).1)
  · exact key _ _ (((thirty_flatBA v).2).symm.trans (thirty_flatBA v).1)
  · exact key _ _ (((thirty_tower v).2).symm.trans (thirty_tower v).1)

/-! ### Rings: the E8 part of a turn -/

/-- The E8 part of a turn (a matrix of nine-vectors) on E8 vectors. -/
def Wof (M : Mx) (α : Fin 8 → ℤ) : Fin 8 → ℤ := wOf (M *ᵥ ofPair α 0)

theorem ofPair_split (w : Fin 8 → ℤ) (n : ℤ) : ofPair w n = ofPair w 0 + n • delta := by
  ext i
  fin_cases i <;> (simp [ofPair, delta]; try ring)

theorem wOf_mulVec_eq (M : Mx) (hM : M *ᵥ delta = delta) (u : Fin 9 → ℤ) :
    wOf (M *ᵥ u) = wOf (M *ᵥ ofPair (wOf u) 0) := by
  have h : u = ofPair (wOf u) 0 + frameOf u • delta := by
    rw [← ofPair_split]; exact (ofPair_wOf u).symm
  conv_lhs => rw [h]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hM, wOf_add, wOf_smul, wOf_delta, smul_zero, add_zero]

/-- The E8 part of a product is the composite of the E8 parts (when the left factor fixes `delta`). -/
theorem Wof_mul (M N : Mx) (hM : M *ᵥ delta = delta) (α : Fin 8 → ℤ) :
    Wof (M * N) α = Wof M (Wof N α) := by
  unfold Wof
  rw [← Matrix.mulVec_mulVec]
  exact wOf_mulVec_eq M hM _

theorem Wof_one (α : Fin 8 → ℤ) : Wof 1 α = α := by
  simp [Wof, wOf_ofPair]

theorem mul_fix (M N : Mx) (hM : M *ᵥ delta = delta) (hN : N *ᵥ delta = delta) :
    (M * N) *ᵥ delta = delta := by
  rw [← Matrix.mulVec_mulVec, hN, hM]

/-- Periods under a conjugate map: `f' = ψ ∘ f ∘ φ` with `φ`, `ψ` inverse to each other. -/
theorem period_conj {X : Type*} (f f' φ ψ : X → X) (hψφ : ∀ x, ψ (φ x) = x)
    (hφψ : ∀ x, φ (ψ x) = x) (hf : ∀ x, f' x = ψ (f (φ x))) (x : X) :
    Function.minimalPeriod f' x = Function.minimalPeriod f (φ x) := by
  have hit : ∀ (k : ℕ) (y : X), f'^[k] y = ψ (f^[k] (φ y)) := by
    intro k
    induction k with
    | zero => intro y; simp [hψφ]
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply, ih, hf y, hφψ, Function.iterate_succ_apply]
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, hit]
  constructor
  · intro h
    have := congrArg φ h
    rwa [hφψ] at this
  · intro h
    rw [h, hψφ]

/-- **(4) Rings are carried.** For every chain of moves `xs` (so for every order reached by
first-to-last moves from out from the hub): the E8 part of `g^-1 * Mc9 * g` has, at `alpha`, the
same return time as the E8 part of `Mc9` at `Wof g alpha`. -/
theorem rings_carried (xs : List (Fin 9)) (α : Fin 8 → ℤ) :
    Function.minimalPeriod (Wof (Abs.rev mirM xs * Mc9 * Abs.fwd mirM xs)) α =
      Function.minimalPeriod (Wof Mc9) (Wof (Abs.fwd mirM xs) α) := by
  have hr := rev_fix xs
  have hf := fwd_fix xs
  have hMc : Mc9 *ᵥ delta = delta := by decide +kernel
  have hinv := g_inverse xs
  apply period_conj (Wof Mc9) _ (Wof (Abs.fwd mirM xs)) (Wof (Abs.rev mirM xs))
  · intro x
    rw [← Wof_mul _ _ hr, hinv.1, Wof_one]
  · intro x
    rw [← Wof_mul _ _ hf, hinv.2, Wof_one]
  · intro x
    rw [Wof_mul _ _ (mul_fix _ _ hr hMc), Wof_mul _ _ hr]

/-- A product of mirrors keeps the form of nine-vectors. -/
theorem form9_prod (l : List Mx) (h : ∀ m ∈ l, ∀ v, form9 (m *ᵥ v) = form9 v) :
    ∀ v, form9 (l.prod *ᵥ v) = form9 v := by
  induction l with
  | nil => intro v; simp
  | cons m l ih =>
    intro v
    rw [List.prod_cons, ← Matrix.mulVec_mulVec, h m List.mem_cons_self,
      ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))]

theorem form9_mirM (i : Fin 9) (v : Fin 9 → ℤ) : form9 (mirM i *ᵥ v) = form9 v := by
  rw [← mirM_apply]; exact mirror9_form i v

/-- The E8 part of a product of mirrors sends roots to roots (norm two). -/
theorem Wof_root (l : List Mx) (h : ∀ m ∈ l, ∀ v, form9 (m *ᵥ v) = form9 v) (α : Fin 8 → ℤ)
    (hα : α ∈ rl) : Wof l.prod α ∈ rl := by
  have h1 : pair α α = 2 := root_norm_two α (Physics.Particles.Families.mem_rl.2 hα)
  have h2 : form9 (ofPair α 0) = 2 := by rw [form9_eq, wOf_ofPair]; exact h1
  have h3 : form9 (l.prod *ᵥ ofPair α 0) = 2 := by rw [form9_prod l h]; exact h2
  rw [form9_eq] at h3
  exact Physics.Particles.Families.mem_rl.1 (norm_two_root _ h3)

theorem fwd_form (xs : List (Fin 9)) : ∀ m ∈ (xs.map mirM), ∀ v, form9 (m *ᵥ v) = form9 v := by
  intro m hm v
  simp only [List.mem_map] at hm
  obtain ⟨i, _, rfl⟩ := hm
  exact form9_mirM i v

theorem rev_form (xs : List (Fin 9)) : ∀ m ∈ ((xs.map mirM).reverse), ∀ v, form9 (m *ᵥ v) = form9 v := by
  intro m hm v
  rw [List.mem_reverse] at hm
  exact fwd_form xs m hm v

/-- **(4) The multiset of ring lengths is the same, for every chain of moves.** The map
`alpha -> Wof g alpha` sends the 240 roots to the 240 roots, `Wof g^-1` undoes it, and the return
time of the conjugate turn at `alpha` is that of `Mc9` at the image. -/
theorem rings_same_multiset (xs : List (Fin 9)) :
    (∀ α ∈ rl, Wof (Abs.fwd mirM xs) α ∈ rl) ∧
    (∀ α ∈ rl, Wof (Abs.rev mirM xs) (Wof (Abs.fwd mirM xs) α) = α) ∧
    (∀ α ∈ rl, Function.minimalPeriod (Wof (Abs.rev mirM xs * Mc9 * Abs.fwd mirM xs)) α =
      Function.minimalPeriod (Wof Mc9) (Wof (Abs.fwd mirM xs) α)) := by
  refine ⟨fun α hα => Wof_root _ (fwd_form xs) α hα, ?_, fun α _ => rings_carried xs α⟩
  intro α _
  rw [← Wof_mul _ _ (rev_fix xs), (g_inverse xs).1, Wof_one]

/-- The three named orders. -/
theorem rings_three :
    (∀ α ∈ rl, Function.minimalPeriod (Wof Physics.Stack.Turn.M9) α =
        Function.minimalPeriod (Wof Mc9) (Wof gTower α)) ∧
    (∀ α ∈ rl, Function.minimalPeriod (Wof (turnL flatAB)) α =
        Function.minimalPeriod (Wof Mc9) (Wof gFlatAB α)) ∧
    (∀ α ∈ rl, Function.minimalPeriod (Wof (turnL flatBA)) α =
        Function.minimalPeriod (Wof Mc9) (Wof gFlatBA α)) := by
  refine ⟨fun α _ => ?_, fun α _ => ?_, fun α _ => ?_⟩
  · rw [turn_tower_conj]; exact rings_carried movesTower α
  · rw [turn_flatAB_conj]; exact rings_carried movesFlatAB α
  · rw [turn_flatBA_conj]; exact rings_carried movesFlatBA α

/-- The E8 part of `Mc9` is `Wf` of `TurnHoldsOneHop`, that is the matrix `Wm`. -/
theorem Wof_Mc9 (α : Fin 8 → ℤ) : Wof Mc9 α = Physics.Stack.TurnHoldsOneHop.Wm *ᵥ α := by
  unfold Wof
  rw [← Physics.Tick.DayOutFromHub.turn9c_eq, Physics.Stack.TurnHoldsOneHop.turn_on_pair,
    wOf_ofPair, Physics.Stack.TurnHoldsOneHop.Wf_eq]

/-! ### Only the closing mirror moves a frame, for every order -/

theorem mirM_keeps_frame (i : Fin 9) (hi : i ≠ 8) (v : Fin 9 → ℤ) :
    frameOf (mirM i *ᵥ v) = frameOf v := by
  induction i using Fin.lastCases with
  | last => exact absurd (by decide) hi
  | cast j =>
    rw [mirM, ← Physics.Stack.Turn.mirror9_mulVec]
    exact (mirror_node j v).2

theorem frame_closing (w : Fin 9 → ℤ) : frameOf (mirM 8 *ᵥ w) = frameOf w + wOf w 7 := by
  rw [mirM, ← Physics.Stack.Turn.mirror9_mulVec, mirror_closing_eq, frameOf_add, frameOf_smul,
    frameOf_single_eight]
  ring

/-- **(4)** A list of node mirrors without the closing mirror keeps every frame number. -/
theorem frame_prod_no_closing : ∀ (l : List (Fin 9)), (8 : Fin 9) ∉ l → ∀ v,
    frameOf (turnL l *ᵥ v) = frameOf v := by
  intro l
  induction l with
  | nil => intro _ v; simp [turnL, Abs.prodL]
  | cons i l ih =>
    intro hn v
    have hi : i ≠ 8 := fun h => hn (by rw [h]; exact List.mem_cons_self)
    have hl : (8 : Fin 9) ∉ l := fun h => hn (List.mem_cons_of_mem _ h)
    show frameOf ((turnL l * mirM i) *ᵥ v) = frameOf v
    rw [← Matrix.mulVec_mulVec, ih hl, mirM_keeps_frame i hi]

/-- **(4) For every order of the nine** (the closing node once, any other nodes around it): the frame
number changes only at the closing mirror, by the count on node 8 of what the mirrors before it
have made of the vector; the mirrors after it, and all eight node mirrors, keep it. -/
theorem only_closing_moves_a_frame (a b : List (Fin 9)) (ha : (8 : Fin 9) ∉ a)
    (hb : (8 : Fin 9) ∉ b) (v : Fin 9 → ℤ) :
    frameOf (turnL (a ++ 8 :: b) *ᵥ v) = frameOf v + wOf (turnL a *ᵥ v) 7 := by
  have e : turnL (a ++ 8 :: b) = turnL b * mirM 8 * turnL a := by
    unfold turnL
    rw [Abs.prodL_append]
    rfl
  rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, frame_prod_no_closing b hb,
    frame_closing, frame_prod_no_closing a ha]

/-! ## 5. The uncut run: two classes, taken alternately -/

/-- No join inside a class. -/
theorem classes_no_join :
    (∀ x ∈ classA, ∀ y ∈ classA, joinB x y = false) ∧
    (∀ x ∈ classB, ∀ y ∈ classB, joinB x y = false) := by
  decide +kernel

/-- **The diagram's two-colouring:** every join is between the two classes, and the two classes
cover the nine nodes, each once. -/
theorem classes_two_colouring :
    (∀ i j : Fin 9, joinB i j = true → (i ∈ classA ∧ j ∈ classB) ∨ (i ∈ classB ∧ j ∈ classA)) ∧
    (classA ++ classB).Nodup ∧ (classA ++ classB).Perm towerOrder := by
  decide +kernel

theorem classA_pairwise : classA.Pairwise (fun a b => mirM a * mirM b = mirM b * mirM a) := by
  have h : classA.Pairwise (fun a b => joinB a b = false) := by decide +kernel
  exact h.imp (fun h => mirM_comm _ _ h)

theorem classB_pairwise : classB.Pairwise (fun a b => mirM a * mirM b = mirM b * mirM a) := by
  have h : classB.Pairwise (fun a b => joinB a b = false) := by decide +kernel
  exact h.imp (fun h => mirM_comm _ _ h)

/-- **(5)** The product of the mirrors of class A is its own inverse. -/
theorem classA_sq : turnL classA * turnL classA = 1 :=
  Abs.prodL_sq mirM mirM_sq classA classA_pairwise

/-- **(5)** And of class B. -/
theorem classB_sq : turnL classB * turnL classB = 1 :=
  Abs.prodL_sq mirM mirM_sq classB classB_pairwise

/-- **(5)** On (vector, frame): each class's product undoes itself. -/
theorem classA_invol (v : Fin 9 → ℤ) : turnL classA *ᵥ (turnL classA *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, classA_sq, Matrix.one_mulVec]

theorem classB_invol (v : Fin 9 → ℤ) : turnL classB *ᵥ (turnL classB *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, classB_sq, Matrix.one_mulVec]

/-- **(5)** Class A's product, then class B's product, is the turn of the flattest order (class A
first); the other way round is the turn of the other flattest order, and it is the inverse. -/
theorem one_after_other :
    turnL flatAB = turnL classB * turnL classA ∧ turnL flatBA = turnL classA * turnL classB ∧
    (turnL classB * turnL classA) * (turnL classA * turnL classB) = 1 := by
  refine ⟨Abs.prodL_append mirM classA classB, Abs.prodL_append mirM classB classA, ?_⟩
  calc turnL classB * turnL classA * (turnL classA * turnL classB)
      = turnL classB * (turnL classA * turnL classA) * turnL classB := by simp only [mul_assoc]
    _ = 1 := by rw [classA_sq, mul_one, classB_sq]

/-- **(5)** The flattest orders have the orientation "all of one class before the other class". -/
theorem flat_is_one_class_first :
    (∀ i j : Fin 9, joinB i j = true → decide (i ∈ classA) = true →
        decide (flatAB.idxOf i < flatAB.idxOf j) = true) ∧
    (∀ i j : Fin 9, joinB i j = true → decide (i ∈ classB) = true →
        decide (flatBA.idxOf i < flatBA.idxOf j) = true) := by
  decide +kernel

/-- **(5)** Thirty turns of the flattest order are a pure shift by the flattest day `betaFlat`,
half the marks on class B, of square 30; the other order's day is its negative. -/
theorem thirty_one_after_other (α : Fin 8 → ℤ) (n : ℤ) :
    (turnL classB * turnL classA) ^ 30 *ᵥ ofPair α n = ofPair α (n + pair α betaFlat) ∧
    (turnL classA * turnL classB) ^ 30 *ᵥ ofPair α n = ofPair α (n + pair α (-betaFlat)) ∧
    pair betaFlat betaFlat = 30 := by
  refine ⟨?_, ?_, pair_betaFlat⟩
  · rw [← one_after_other.1]; exact thirty_ofPair_flatAB α n
  · rw [← one_after_other.2.1]; exact thirty_ofPair_flatBA α n

end Physics.Tick.OneRunManyCuts
