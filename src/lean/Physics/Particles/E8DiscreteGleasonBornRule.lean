import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.StandardModelBase
import Physics.Stack.Turn

/-!
# Discrete `E_8` Gleason Theorem, Finite Kochen-Specker Uncolorability, Spherical `7`-Design, and `30`-Tick Coil Born Uniqueness

**Records:** CRY-096, CRY-170, CRY-461, CRY-627
**Shows:**
- Exact `120` `E_8` Root Lines in Orthonormal Wire Coordinates (`§1`):** `nodeToTwoWire` (`nodeToTwoWire^T * nodeToTwoWire = 4 * E8lit`) embeds the `120` positive `E_8` roots `P8` (`posRoot120`) into doubled wire vectors `wireRoot120` in `{-2, -1, 0, 1, 2}^8` with squared norm `8`, producing `120` unit rays `eLine L :.
- Discrete `E_8` Gleason Theorem (`rank = 85 / 120`, `nullity = 35`, `36`-dim `Sym^2` span, `§2`):** Using `85` certified orthonormal `8`-frames `gleasonFrames85` (`36` invertible `Sym^2` evaluation lines `piv36` with `B_inv_Z * B_Z = 48 * 1`, `84` triangular propagation frames, and trace-fixing frame `85`), every real.
- Finite Kochen-Specker No-Go, `D_8` Contrast & Honest Finite-Polytope Caveat (`§3`):** `11` parity-KS frames inside `gleasonFrames85` hit every line an even number of times, killing all `{0, 1}` frame colorings (`E8_kochen_specker_no_coloring`), whereas the `56`-line `D_8` subsystem admits an explicit `{0, 1}` frame.
- `W(E_8)` / `MtWire` `p = 2` Uniqueness & `E_8` Spherical `7`-Design (`§4`):** Conjugating `Turn.Mt` to orthonormal wire coordinates yields `MtWire` (`MtWire^T * MtWire = 1`, `MtWire^30 = 1`) whose action on `e_0` preserves `L^p` norm if and only if `p = 2` across all real `p > 0`, contrasting sharply with node.
- Complex-Time `30`-Tick `E_8` Coil Born Uniqueness & Resonant Sorkin `I_3` (`§5`):** For `30`-tick Coxeter coil modes, `p = 2` is additive for all `m_1 != m_2 (mod 30)`, all real `p` fail additivity on Coxeter pair `(1, 11)` unless `p = 2`, `p = 4` fails across all `56` distinct Coxeter pairs, and `p = 2` has `I_3 = 0`.
**Does not show:**
- Equating Born weights with single-outcome experimental frequencies (`open` actualization step).
- Positivity on the finite `120` root lines alone does not force `M >= 0` on all of `R^8`.
- Zero comparisons with measured physical constants appear anywhere in this file.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/SpaceTime/BellAndSpeedLimit, Physics/Particles/E8DiscreteGleasonBornRule, Reached/Why3Plus1SpinStatisticsAndEverettLoopholes] is a top-down target specification (continuum.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.E8DiscreteGleasonBornRule

open Matrix BigOperators
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Billiard.WebMotion
open Physics.SpaceTime.Core Physics.Particles.StandardModelBase

/-! ## §0 Fast List/Tree Certificates and `36 x 36` Integer Matrix Multiplication -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

inductive BTree (α : Type*) where
  | nil : BTree α
  | leaf : α → BTree α
  | node : ℕ → BTree α → BTree α → BTree α

def btreeGet {α : Type*} (d : α) : BTree α → ℕ → α
  | .nil, _ => d
  | .leaf v, _ => v
  | .node m l r, i => if i < m then btreeGet d l i else btreeGet d r i

def btreeOfListAux {α : Type*} : ℕ → ℕ → List α → BTree α
  | _, 0, _ => .nil
  | _, 1, xs => match xs with | [] => .nil | x :: _ => .leaf x
  | offset, n + 2, xs =>
      let mid := (n + 2) / 2
      .node (offset + mid)
        (btreeOfListAux offset mid (xs.take mid))
        (btreeOfListAux (offset + mid) (n + 2 - mid) (xs.drop mid))

def btreeOfList {α : Type*} (xs : List α) : BTree α :=
  btreeOfListAux 0 xs.length xs

def scaleAddRow (c : ℤ) : List ℤ → List ℤ → List ℤ
  | [], as => as
  | b :: bs, [] => (c * b) :: scaleAddRow c bs []
  | b :: bs, a :: as => (c * b + a) :: scaleAddRow c bs as

def rowMulGo : List ℤ → List (List ℤ) → List ℤ → List ℤ
  | [], _, acc => acc
  | _ :: _, [], acc => acc
  | c :: cs, brow :: brows, acc =>
      if c == 0 then rowMulGo cs brows acc
      else rowMulGo cs brows (scaleAddRow c brow acc)

def matMul36L (A B : List (List ℤ)) : List (List ℤ) :=
  (A.take 36).map fun row => rowMulGo (row.take 36) B []

def ofMat36 (A : List (List ℤ)) : Matrix (Fin 36) (Fin 36) ℤ :=
  Matrix.of fun i j => (A.getD i.1 []).getD j.1 0

def diag36L (d : ℤ) : List (List ℤ) :=
  (List.finRange 36).map fun i =>
    (List.finRange 36).map fun j => if i = j then d else 0

def matEqBool36 (A B : List (List ℤ)) : Bool :=
  (List.finRange 36).all fun i =>
    (List.finRange 36).all fun j =>
      (A.getD i.1 []).getD j.1 0 == (B.getD i.1 []).getD j.1 0

private lemma getD_scaleAddRow (c : ℤ) : ∀ (bs as : List ℤ) (j : ℕ),
    (scaleAddRow c bs as).getD j 0 = c * bs.getD j 0 + as.getD j 0
  | [], as, j => by simp [scaleAddRow]
  | b :: bs, [], 0 => by simp [scaleAddRow]
  | b :: bs, [], j + 1 => by
      simp only [scaleAddRow, List.getD_cons_succ, List.getD_nil, add_zero]
      simpa only [List.getD_nil, add_zero] using getD_scaleAddRow c bs [] j
  | b :: bs, a :: as, 0 => by simp [scaleAddRow]
  | b :: bs, a :: as, j + 1 => by
      simp only [scaleAddRow, List.getD_cons_succ]
      exact getD_scaleAddRow c bs as j

private lemma getD_rowMulGo (j : ℕ) : ∀ (cs : List ℤ) (B : List (List ℤ)) (acc : List ℤ),
    (rowMulGo cs B acc).getD j 0 =
      acc.getD j 0 + ((List.zip cs B).map fun p => p.1 * p.2.getD j 0).sum
  | [], _, acc => by simp [rowMulGo]
  | _ :: _, [], acc => by simp [rowMulGo]
  | c :: cs, brow :: brows, acc => by
      simp only [rowMulGo, List.zip_cons_cons, List.map_cons, List.sum_cons]
      by_cases hc : c == 0
      · rw [ite_eq_left hc]
        have hc0 : c = 0 := beq_iff_eq.mp hc
        rw [getD_rowMulGo j cs brows acc, hc0, zero_mul, zero_add]
      · rw [ite_eq_right hc, getD_rowMulGo j cs brows (scaleAddRow c brow acc), getD_scaleAddRow]
        ring

private lemma zipSum_eq_sum_range (j : ℕ) : ∀ (n : ℕ) (cs : List ℤ) (B : List (List ℤ)),
    cs.length = n → B.length = n →
    ((List.zip cs B).map fun p => p.1 * p.2.getD j 0).sum =
      ∑ k : Fin n, cs.getD k.1 0 * (B.getD k.1 []).getD j 0
  | 0, [], [], _, _ => by simp
  | 0, _ :: _, _, h1, _ => by simp at h1
  | 0, _, _ :: _, _, h2 => by simp at h2
  | n + 1, [], _, h1, _ => by simp at h1
  | n + 1, _, [], _, h2 => by simp at h2
  | n + 1, c :: cs, brow :: brows, h1, h2 => by
      have hc : cs.length = n := by simpa using h1
      have hb : brows.length = n := by simpa using h2
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
        Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
      rw [zipSum_eq_sum_range j n cs brows hc hb]

private lemma ofMat36_mul (A B : List (List ℤ))
    (hA : A.length = 36 ∧ ∀ r ∈ A, r.length = 36)
    (hB : B.length = 36) :
    ofMat36 (matMul36L A B) = ofMat36 A * ofMat36 B := by
  ext i j
  have hi : i.1 < A.length := by rw [hA.1]; exact i.isLt
  have hrowMem : A.getD i.1 [] ∈ A := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  have hrowLen : (A.getD i.1 []).length = 36 := hA.2 _ hrowMem
  have hAtake : A.take 36 = A := List.take_of_length_le hA.1.le
  have hrtake : (A.getD i.1 []).take 36 = A.getD i.1 [] :=
    List.take_of_length_le hrowLen.le
  unfold ofMat36 matMul36L
  have hrow0 : (List.map (fun row => rowMulGo (row.take 36) B []) (A.take 36)).getD i.1 [] =
      rowMulGo ((A.getD i.1 []).take 36) B [] := by
    simp only [hAtake, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  simp only [Matrix.of_apply, Matrix.mul_apply, hrow0, hrtake, getD_rowMulGo,
    List.getD_nil, zero_add]
  exact zipSum_eq_sum_range j.1 36 (A.getD i.1 []) B hrowLen hB

private lemma ofMat36_diag36L (d : ℤ) : ofMat36 (diag36L d) = d • (1 : Matrix (Fin 36) (Fin 36) ℤ) := by
  ext i j
  unfold ofMat36 diag36L
  have hi36 : i.1 < (List.finRange 36).length := by simp
  have hj36 : j.1 < (List.finRange 36).length := by simp
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi36,
    List.getElem?_eq_getElem hj36, Option.map_some, Option.getD_some,
    List.getElem_finRange, Fin.cast_mk, Fin.eta]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma ofMat36_eq_of_bool {A B : List (List ℤ)} (h : matEqBool36 A B = true) :
    ofMat36 A = ofMat36 B := by
  ext i j
  unfold matEqBool36 at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  exact h i j

private lemma sum_fin_getD {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ (n : ℕ) (l : List ℕ), l.length = n →
      (l.map f).sum = ∑ k : Fin n, f (l.getD k.1 0)
  | 0, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, [], h => by simp at h
  | n + 1, x :: xs, h => by
      have hx : xs.length = n := by simpa using h
      simp only [List.map_cons, List.sum_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        List.getD_cons_zero, List.getD_cons_succ]
      rw [sum_fin_getD f n xs hx]

private lemma list_sum_map_eq_count_one (f : ℕ → ℝ) (a : ℕ) :
    ∀ (L : List ℕ), L.count a = 1 →
      (L.map f).sum = f a + ((L.filter (fun x => x != a)).map f).sum
  | [], h => by simp at h
  | x :: xs, h => by
      by_cases hxa : x = a
      · subst hxa
        have hxc : xs.count x = 0 := by
          have hc : (x :: xs).count x = xs.count x + 1 := List.count_cons_self
          omega
        have hnotin : x ∉ xs := List.count_eq_zero.mp hxc
        have hfilt : (x :: xs).filter (fun y => y != x) = xs := by
          simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false]
          exact List.filter_eq_self.mpr fun y hy => bne_iff_ne.mpr fun hyx => hnotin (hyx ▸ hy)
        rw [hfilt, List.map_cons, List.sum_cons]
      · have hb : (x != a) = true := bne_iff_ne.mpr hxa
        have hxc : xs.count a = 1 := by
          have hc : (x :: xs).count a = xs.count a := List.count_cons_of_ne hxa
          omega
        have ih := list_sum_map_eq_count_one f a xs hxc
        simp only [List.filter_cons, hb, ite_true, List.map_cons, List.sum_cons]
        rw [ih]
        ring

private lemma list_mem_getD_lt {α : Type*} [Inhabited α] (L : List α) {x : α} (hx : x ∈ L) :
    ∃ s : ℕ, s < L.length ∧ L.getD s default = x := by
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
  exact ⟨s, hs, by rw [List.getD_eq_getElem _ _ hs]⟩

/-! ## §1 Positive `E_8` Root Lines (`120` lines), Orthonormal Wire Coordinates, and `IsE8OrthoFrame` (`CRY-096`) -/

/-- Exact integer linear map sending `E_8` simple-root node coordinates to doubled orthonormal
wire coordinates (`2 * to_wires`). Satisfies `nodeToTwoWire^T * nodeToTwoWire = 4 * E8lit`. -/
def nodeToTwoWire : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 2, -2, 0, 0, 0, 0, 0;
    -1, 2, 2, -2, 0, 0, 0, 0;
    -1, 0, 0, 2, -2, 0, 0, 0;
    -1, 0, 0, 0, 2, -2, 0, 0;
    -1, 0, 0, 0, 0, 2, -2, 0;
    -1, 0, 0, 0, 0, 0, 2, -2;
    -1, 0, 0, 0, 0, 0, 0, 2;
     1, 0, 0, 0, 0, 0, 0, 0]

/-- Right inverse (scaled by `4`) from doubled wire coordinates back to node coordinates. -/
def twoWireToNode : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 4;
     1, 1, 1, 1, 1, 1, 1, 5;
    -1, 1, 1, 1, 1, 1, 1, 7;
     0, 0, 2, 2, 2, 2, 2, 10;
     0, 0, 0, 2, 2, 2, 2, 8;
     0, 0, 0, 0, 2, 2, 2, 6;
     0, 0, 0, 0, 0, 2, 2, 4;
     0, 0, 0, 0, 0, 0, 2, 2]

theorem nodeToTwoWire_isometry : nodeToTwoWireᵀ * nodeToTwoWire = (4 : ℤ) • E8lit := by
  decide

theorem nodeToTwoWire_mul_twoWireToNode : nodeToTwoWire * twoWireToNode = (4 : ℤ) • 1 := by
  decide

/-- The `120` positive `E_8` roots indexed by `Fin 120` in exact `E8Storeys.P8` order. -/
def posRoot120 (L : Fin 120) : Fin 8 → ℤ :=
  toFun (k := 8) (P8.getD L.1 [])

private def w8 (a b c d e f g h : ℤ) : List ℤ := [a, b, c, d, e, f, g, h]

private def wireRootC0 : List (List ℤ) := [
  w8 0 0 0 0 0 (-2) 2 0, w8 0 0 0 0 (-2) 2 0 0, w8 0 0 0 (-2) 2 0 0 0, w8 0 0 (-2) 2 0 0 0 0,
  w8 0 (-2) 2 0 0 0 0 0, w8 (-2) 2 0 0 0 0 0 0, w8 2 2 0 0 0 0 0 0, w8 1 (-1) (-1) (-1) (-1) (-1) (-1) 1,
  w8 0 0 0 0 (-2) 0 2 0, w8 0 0 0 (-2) 0 2 0 0, w8 0 0 (-2) 0 2 0 0 0, w8 0 (-2) 0 2 0 0 0 0,
  w8 (-2) 0 2 0 0 0 0 0, w8 2 0 2 0 0 0 0 0, w8 (-1) 1 (-1) (-1) (-1) (-1) (-1) 1, w8 0 0 0 (-2) 0 0 2 0,
  w8 0 0 (-2) 0 0 2 0 0, w8 0 (-2) 0 0 2 0 0 0, w8 (-2) 0 0 2 0 0 0 0, w8 2 0 0 2 0 0 0 0
]

private def wireRootC1 : List (List ℤ) := [
  w8 0 2 2 0 0 0 0 0, w8 (-1) (-1) 1 (-1) (-1) (-1) (-1) 1, w8 0 0 (-2) 0 0 0 2 0, w8 0 (-2) 0 0 0 2 0 0,
  w8 (-2) 0 0 0 2 0 0 0, w8 2 0 0 0 2 0 0 0, w8 0 2 0 2 0 0 0 0, w8 (-1) (-1) (-1) 1 (-1) (-1) (-1) 1,
  w8 1 1 1 (-1) (-1) (-1) (-1) 1, w8 0 (-2) 0 0 0 0 2 0, w8 (-2) 0 0 0 0 2 0 0, w8 2 0 0 0 0 2 0 0,
  w8 0 2 0 0 2 0 0 0, w8 0 0 2 2 0 0 0 0, w8 (-1) (-1) (-1) (-1) 1 (-1) (-1) 1, w8 1 1 (-1) 1 (-1) (-1) (-1) 1,
  w8 (-2) 0 0 0 0 0 2 0, w8 2 0 0 0 0 0 2 0, w8 0 2 0 0 0 2 0 0, w8 0 0 2 0 2 0 0 0
]

private def wireRootC2 : List (List ℤ) := [
  w8 (-1) (-1) (-1) (-1) (-1) 1 (-1) 1, w8 1 1 (-1) (-1) 1 (-1) (-1) 1, w8 1 (-1) 1 1 (-1) (-1) (-1) 1, w8 0 2 0 0 0 0 2 0,
  w8 0 0 2 0 0 2 0 0, w8 0 0 0 2 2 0 0 0, w8 (-1) (-1) (-1) (-1) (-1) (-1) 1 1, w8 1 1 (-1) (-1) (-1) 1 (-1) 1,
  w8 1 (-1) 1 (-1) 1 (-1) (-1) 1, w8 (-1) 1 1 1 (-1) (-1) (-1) 1, w8 0 0 2 0 0 0 2 0, w8 0 0 0 2 0 2 0 0,
  w8 1 1 (-1) (-1) (-1) (-1) 1 1, w8 1 (-1) 1 (-1) (-1) 1 (-1) 1, w8 1 (-1) (-1) 1 1 (-1) (-1) 1, w8 (-1) 1 1 (-1) 1 (-1) (-1) 1,
  w8 0 0 0 2 0 0 2 0, w8 0 0 0 0 2 2 0 0, w8 1 (-1) 1 (-1) (-1) (-1) 1 1, w8 1 (-1) (-1) 1 (-1) 1 (-1) 1
]

private def wireRootC3 : List (List ℤ) := [
  w8 (-1) 1 1 (-1) (-1) 1 (-1) 1, w8 (-1) 1 (-1) 1 1 (-1) (-1) 1, w8 0 0 0 0 2 0 2 0, w8 1 (-1) (-1) 1 (-1) (-1) 1 1,
  w8 1 (-1) (-1) (-1) 1 1 (-1) 1, w8 (-1) 1 1 (-1) (-1) (-1) 1 1, w8 (-1) 1 (-1) 1 (-1) 1 (-1) 1, w8 (-1) (-1) 1 1 1 (-1) (-1) 1,
  w8 0 0 0 0 0 2 2 0, w8 1 (-1) (-1) (-1) 1 (-1) 1 1, w8 (-1) 1 (-1) 1 (-1) (-1) 1 1, w8 (-1) 1 (-1) (-1) 1 1 (-1) 1,
  w8 (-1) (-1) 1 1 (-1) 1 (-1) 1, w8 1 1 1 1 1 (-1) (-1) 1, w8 1 (-1) (-1) (-1) (-1) 1 1 1, w8 (-1) 1 (-1) (-1) 1 (-1) 1 1,
  w8 (-1) (-1) 1 1 (-1) (-1) 1 1, w8 (-1) (-1) 1 (-1) 1 1 (-1) 1, w8 1 1 1 1 (-1) 1 (-1) 1, w8 (-1) 1 (-1) (-1) (-1) 1 1 1
]

private def wireRootC4 : List (List ℤ) := [
  w8 (-1) (-1) 1 (-1) 1 (-1) 1 1, w8 (-1) (-1) (-1) 1 1 1 (-1) 1, w8 1 1 1 1 (-1) (-1) 1 1, w8 1 1 1 (-1) 1 1 (-1) 1,
  w8 (-1) (-1) 1 (-1) (-1) 1 1 1, w8 (-1) (-1) (-1) 1 1 (-1) 1 1, w8 1 1 1 (-1) 1 (-1) 1 1, w8 1 1 (-1) 1 1 1 (-1) 1,
  w8 (-1) (-1) (-1) 1 (-1) 1 1 1, w8 1 1 1 (-1) (-1) 1 1 1, w8 1 1 (-1) 1 1 (-1) 1 1, w8 1 (-1) 1 1 1 1 (-1) 1,
  w8 (-1) (-1) (-1) (-1) 1 1 1 1, w8 1 1 (-1) 1 (-1) 1 1 1, w8 1 (-1) 1 1 1 (-1) 1 1, w8 (-1) 1 1 1 1 1 (-1) 1,
  w8 1 1 (-1) (-1) 1 1 1 1, w8 1 (-1) 1 1 (-1) 1 1 1, w8 (-1) 1 1 1 1 (-1) 1 1, w8 0 0 0 0 0 0 (-2) 2
]

private def wireRootC5 : List (List ℤ) := [
  w8 1 (-1) 1 (-1) 1 1 1 1, w8 (-1) 1 1 1 (-1) 1 1 1, w8 0 0 0 0 0 (-2) 0 2, w8 1 (-1) (-1) 1 1 1 1 1,
  w8 (-1) 1 1 (-1) 1 1 1 1, w8 0 0 0 0 (-2) 0 0 2, w8 (-1) 1 (-1) 1 1 1 1 1, w8 0 0 0 (-2) 0 0 0 2,
  w8 (-1) (-1) 1 1 1 1 1 1, w8 0 0 (-2) 0 0 0 0 2, w8 1 1 1 1 1 1 1 1, w8 0 (-2) 0 0 0 0 0 2,
  w8 (-2) 0 0 0 0 0 0 2, w8 2 0 0 0 0 0 0 2, w8 0 2 0 0 0 0 0 2, w8 0 0 2 0 0 0 0 2,
  w8 0 0 0 2 0 0 0 2, w8 0 0 0 0 2 0 0 2, w8 0 0 0 0 0 2 0 2, w8 0 0 0 0 0 0 2 2
]

/-- Doubled wire coordinates of the `120` positive `E_8` root lines in `{-2, -1, 0, 1, 2}^8`. -/
def wireRootList : List (List ℤ) :=
  wireRootC0 ++ wireRootC1 ++ wireRootC2 ++ wireRootC3 ++ wireRootC4 ++ wireRootC5

/-- Doubled wire coordinates of the `120` positive `E_8` root lines. -/
def wireRoot120 (L : Fin 120) : Fin 8 → ℤ :=
  toFun (k := 8) (wireRootList.getD L.1 [])

private theorem P8_length_eq : P8.length = 120 := by decide +kernel
private theorem wireRootList_length_eq : wireRootList.length = 120 := by decide +kernel

private theorem wireRootList_match_P8_bool :
    (List.zipWith (fun w r => decide (w = List.ofFn (nodeToTwoWire *ᵥ toFun (k := 8) r)))
      wireRootList P8).all id = true := by
  decide +kernel

private theorem pair8_P8_self_two :
    (P8.all fun r => decide (pair8 (toFun (k := 8) r) (toFun (k := 8) r) = 2)) = true := by
  decide +kernel

private lemma zipWith_decide_eq_getD {α β : Type*} [Inhabited α] [Inhabited β] [DecidableEq α]
    (f : β → α) : ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      (List.zipWith (fun a b => decide (a = f b)) l₁ l₂).all id = true →
      ∀ i : ℕ, i < l₁.length → l₁.getD i default = f (l₂.getD i default)
  | [], [], _, _, i, hi => by simp at hi
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: l₁, b :: l₂, hlen, hall, 0, _ => by
      simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hall
      exact hall.1
  | a :: l₁, b :: l₂, hlen, hall, i + 1, hi => by
      simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hall
      have hlen' : l₁.length = l₂.length := by simpa using hlen
      have hi' : i < l₁.length := by simpa using hi
      exact zipWith_decide_eq_getD f l₁ l₂ hlen' hall.2 i hi'

theorem wireRoot120_eq (L : Fin 120) : wireRoot120 L = nodeToTwoWire *ᵥ posRoot120 L := by
  have hget : wireRootList.getD L.1 [] =
      List.ofFn (nodeToTwoWire *ᵥ toFun (k := 8) (P8.getD L.1 [])) := by
    have hlen : wireRootList.length = P8.length := by
      rw [wireRootList_length_eq, P8_length_eq]
    have hL : L.1 < wireRootList.length := by
      rw [wireRootList_length_eq]; exact L.isLt
    exact zipWith_decide_eq_getD (fun r => List.ofFn (nodeToTwoWire *ᵥ toFun (k := 8) r))
      wireRootList P8 hlen wireRootList_match_P8_bool L.1 hL
  unfold wireRoot120 posRoot120
  rw [hget, toFun_ofFn]

theorem posRoot120_isRoot (L : Fin 120) : IsRoot E8 (posRoot120 L) := by
  have hmem : P8.getD L.1 [] ∈ P8 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [P8_length_eq]; exact L.isLt)]
    exact List.getElem_mem (by rw [P8_length_eq]; exact L.isLt)
  exact (cert8.sound _ hmem).1

theorem pair8_posRoot120_self (L : Fin 120) : pair8 (posRoot120 L) (posRoot120 L) = 2 := by
  have hmem : P8.getD L.1 [] ∈ P8 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [P8_length_eq]; exact L.isLt)]
    exact List.getElem_mem (by rw [P8_length_eq]; exact L.isLt)
  have h := List.all_eq_true.mp pair8_P8_self_two _ hmem
  exact decide_eq_true_eq.mp h

theorem e8Roots_bijection_lines (r : Fin 8 → ℤ) (hr : r ∈ e8Roots) :
    ∃! L : Fin 120, r = posRoot120 L ∨ r = -posRoot120 L := by
  have hmem : r ∈ rootList (k := 8) P8 := hr
  simp only [rootList, List.mem_append, List.mem_map] at hmem
  have hex : ∃ L : Fin 120, r = posRoot120 L ∨ r = -posRoot120 L := by
    rcases hmem with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
    · obtain ⟨s, hs, hget⟩ := List.getElem_of_mem hl
      refine ⟨⟨s, by rw [← P8_length_eq]; exact hs⟩, Or.inl ?_⟩
      simp only [posRoot120, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs,
        Option.getD_some, hget]
    · obtain ⟨s, hs, hget⟩ := List.getElem_of_mem hl
      refine ⟨⟨s, by rw [← P8_length_eq]; exact hs⟩, Or.inr ?_⟩
      simp only [posRoot120, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs,
        Option.getD_some, hget]
  obtain ⟨L, hL⟩ := hex
  refine ⟨L, hL, fun L' hL' => ?_⟩
  have hmL : P8.getD L.1 [] ∈ P8 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [P8_length_eq]; exact L.isLt)]
    exact List.getElem_mem _
  have hmL' : P8.getD L'.1 [] ∈ P8 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [P8_length_eq]; exact L'.isLt)]
    exact List.getElem_mem _
  have hpos_ne_neg : ∀ A B : Fin 120, posRoot120 A ≠ -posRoot120 B := by
    intro A B heq
    have hmA : P8.getD A.1 [] ∈ P8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [P8_length_eq]; exact A.isLt)]
      exact List.getElem_mem _
    have hmB : P8.getD B.1 [] ∈ P8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [P8_length_eq]; exact B.isLt)]
      exact List.getElem_mem _
    obtain ⟨j, hj⟩ := posB_pos (cert8.pos' _ hmA) (cert8.sound _ hmA).2
    have hnb := posB_nonneg (cert8.pos' _ hmB) j
    have hj' := congrFun heq j
    simp only [posRoot120, Pi.neg_apply] at hj hj' hnb
    linarith
  have hinj : posRoot120 L' = posRoot120 L → L' = L := by
    intro heq
    have hpeq : P8.getD L'.1 [] = P8.getD L.1 [] :=
      toFun_inj (cert8.sound _ hmL').2 (cert8.sound _ hmL).2 heq
    have h1 : P8[L'.1]'(by rw [P8_length_eq]; exact L'.isLt) =
        P8[L.1]'(by rw [P8_length_eq]; exact L.isLt) := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, P8_length_eq,
        L.isLt, L'.isLt] using hpeq
    exact Fin.ext ((List.Nodup.getElem_inj_iff cert8.nodup').mp h1)
  rcases hL with rfl | rfl <;> rcases hL' with h1 | h1
  · exact hinj h1.symm
  · exact absurd h1 (hpos_ne_neg L L')
  · exact absurd h1.symm (hpos_ne_neg L' L)
  · exact hinj (neg_injective h1.symm)

theorem wireRoot120_dot_eq (L₁ L₂ : Fin 120) :
    wireRoot120 L₁ ⬝ᵥ wireRoot120 L₂ = 4 * pair8 (posRoot120 L₁) (posRoot120 L₂) := by
  rw [wireRoot120_eq L₁, wireRoot120_eq L₂]
  calc (nodeToTwoWire *ᵥ posRoot120 L₁) ⬝ᵥ (nodeToTwoWire *ᵥ posRoot120 L₂)
      = (posRoot120 L₁ ᵥ* nodeToTwoWireᵀ) ⬝ᵥ (nodeToTwoWire *ᵥ posRoot120 L₂) := by
          rw [Matrix.vecMul_transpose]
    _ = posRoot120 L₁ ⬝ᵥ (nodeToTwoWireᵀ *ᵥ (nodeToTwoWire *ᵥ posRoot120 L₂)) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = posRoot120 L₁ ⬝ᵥ ((nodeToTwoWireᵀ * nodeToTwoWire) *ᵥ posRoot120 L₂) := by
          rw [Matrix.mulVec_mulVec]
    _ = posRoot120 L₁ ⬝ᵥ (((4 : ℤ) • E8lit) *ᵥ posRoot120 L₂) := by
          rw [nodeToTwoWire_isometry]
    _ = 4 * pair8 (posRoot120 L₁) (posRoot120 L₂) := by
          simp only [pair8, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Unit ray in orthonormal wire coordinates `R^8` corresponding to positive root line `L : Fin 120`. -/
noncomputable def eLine (L : Fin 120) : Fin 8 → ℝ :=
  (1 / Real.sqrt 8) • intToReal (wireRoot120 L)

theorem eLine_dot_eq (L₁ L₂ : Fin 120) :
    eLine L₁ ⬝ᵥ eLine L₂ = (pair8 (posRoot120 L₁) (posRoot120 L₂) : ℝ) / 2 := by
  unfold eLine
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hdot : intToReal (wireRoot120 L₁) ⬝ᵥ intToReal (wireRoot120 L₂) =
      ((wireRoot120 L₁ ⬝ᵥ wireRoot120 L₂ : ℤ) : ℝ) := by
    simp [intToReal, dotProduct, Int.cast_sum, Int.cast_mul]
  rw [hdot, wireRoot120_dot_eq]
  have hsq : (Real.sqrt 8) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  push_cast
  have hsne : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsne]
  rw [hsq]
  ring

theorem eLine_unit (L : Fin 120) : eLine L ⬝ᵥ eLine L = 1 := by
  rw [eLine_dot_eq, pair8_posRoot120_self]
  norm_num

theorem eLine_orthog_iff (L₁ L₂ : Fin 120) :
    eLine L₁ ⬝ᵥ eLine L₂ = 0 ↔ pair8 (posRoot120 L₁) (posRoot120 L₂) = 0 := by
  rw [eLine_dot_eq]
  constructor
  · intro h
    have h0 : (pair8 (posRoot120 L₁) (posRoot120 L₂) : ℝ) = 0 := by linarith
    exact Int.cast_eq_zero.mp h0
  · intro h
    rw [h]
    norm_num

/-- Orthonormal `8`-frame of `E_8` root lines in `R^8`. -/
def IsE8OrthoFrame (F : Fin 8 → Fin 120) : Prop :=
  ∀ a b : Fin 8, eLine (F a) ⬝ᵥ eLine (F b) = if a = b then 1 else 0

theorem isE8OrthoFrame_iff_pair8 (F : Fin 8 → Fin 120) :
    IsE8OrthoFrame F ↔ ∀ a b : Fin 8, pair8 (posRoot120 (F a)) (posRoot120 (F b)) = if a = b then 2 else 0 := by
  constructor
  · intro h a b
    have hab := h a b
    rw [eLine_dot_eq] at hab
    by_cases hEq : a = b
    · subst hEq; simp only [ite_true] at hab ⊢
      have hr : (pair8 (posRoot120 (F a)) (posRoot120 (F a)) : ℝ) = 2 := by linarith
      exact_mod_cast hr
    · simp only [hEq, ite_false] at hab ⊢
      have hr : (pair8 (posRoot120 (F a)) (posRoot120 (F b)) : ℝ) = 0 := by linarith
      exact_mod_cast hr
  · intro h a b
    rw [eLine_dot_eq, h a b]
    by_cases hEq : a = b <;> simp [hEq]

/-- Born quadratic weight `eLine L . (M *v eLine L)` of an `8 x 8` matrix `M` on line `L`. -/
noncomputable def bornWeight (M : Matrix (Fin 8) (Fin 8) ℝ) (L : Fin 120) : ℝ :=
  eLine L ⬝ᵥ (M *ᵥ eLine L)

theorem bornWeight_eq_wire (M : Matrix (Fin 8) (Fin 8) ℝ) (L : Fin 120) :
    bornWeight M L = (1 / 8 : ℝ) * intToReal (wireRoot120 L) ⬝ᵥ (M *ᵥ intToReal (wireRoot120 L)) := by
  unfold bornWeight eLine
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hsq : (Real.sqrt 8) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hsne : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsne]
  rw [hsq]
  ring

/-- **Completeness on ALL `E_8` orthonormal `8`-frames (`IsE8OrthoFrame`):**
for every `M : Matrix (Fin 8) (Fin 8) ℝ` and every orthonormal `8`-frame `F`,
the Born weights sum over `F` to `Matrix.trace M`. -/
theorem bornWeight_frame_sum (M : Matrix (Fin 8) (Fin 8) ℝ) (F : Fin 8 → Fin 120)
    (hF : IsE8OrthoFrame F) :
    ∑ k : Fin 8, bornWeight M (F k) = Matrix.trace M := by
  let E : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun a i => eLine (F a) i
  have hE1 : E * Eᵀ = 1 := by
    ext a b
    simp only [Matrix.mul_apply, E, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    exact hF a b
  have hE2 : Eᵀ * E = 1 := mul_eq_one_comm.mp hE1
  have houter : ∀ i j : Fin 8, ∑ k : Fin 8, eLine (F k) i * eLine (F k) j = if i = j then 1 else 0 := by
    intro i j
    have hij := congrFun (congrFun hE2 i) j
    simpa [Matrix.mul_apply, E, Matrix.transpose_apply, Matrix.one_apply] using hij
  calc ∑ k : Fin 8, bornWeight M (F k)
      = ∑ k : Fin 8, ∑ i : Fin 8, ∑ j : Fin 8, eLine (F k) i * M i j * eLine (F k) j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [bornWeight, dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin 8, ∑ j : Fin 8, M i j * (∑ k : Fin 8, eLine (F k) i * eLine (F k) j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i : Fin 8, ∑ j : Fin 8, M i j * (if i = j then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [houter i j]
    _ = ∑ i : Fin 8, M i i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
    _ = Matrix.trace M := by
          simp [Matrix.trace]

/-! ## §2 Discrete `E_8` Gleason Theorem (`rank = 85 / 120`, `nullity = 35`, `36`-dim `Sym^2` Span) -/

/-- `36` independent `Sym^2` evaluation lines in `Fin 120` (yielding `48 * B^{-1} in Z^{36 x 36}`). -/
def piv36List : List ℕ := [
  4, 5, 6, 7, 11, 13, 14, 19, 20, 21, 26, 30, 34, 39, 42, 43, 47, 48,
  50, 51, 61, 65, 67, 71, 76, 78, 81, 84, 89, 90, 92, 97, 105, 107, 111, 114
]

/-- Triangular propagation order for the `84` non-pivot lines of `Fin 120`. -/
def propLines84List : List ℕ := [
  99, 68, 83, 66, 18, 38, 103, 0, 2, 117, 101, 10, 116, 41, 12, 45, 110, 3,
  33, 74, 25, 24, 108, 54, 55, 104, 73, 112, 113, 28, 109, 115, 79, 106, 96, 49,
  17, 32, 88, 27, 93, 35, 100, 85, 46, 1, 82, 52, 95, 36, 15, 119, 57, 91,
  64, 29, 37, 56, 63, 22, 77, 87, 70, 58, 118, 31, 60, 102, 40, 98, 16, 44,
  94, 53, 23, 8, 62, 72, 75, 69, 86, 9, 59, 80
]

/-- Integer trace-slack coefficients `c_L` (`h L = c_L * (1 - Tr M)` along `gleasonFrames85`). -/
def cLine120List : List ℤ := [
  0, 1, 0, -1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0,
  0, 0, 0, -2, -2, 2, 0, 1, -2, 0, 0, 1, 1, 1, 0, -1, 1, -1, 0, 0,
  2, 1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, -1, 1, 1, -1, -2, 0, -1, 1,
  0, 0, -2, -2, 2, 0, 0, 0, 1, -1, -1, 0, 2, 1, 2, -1, 0, -3, 0, 2,
  -5, 0, -3, 1, 0, -3, -2, 4, 1, 0, 0, 2, 0, 1, -3, 0, 3, 0, -3, 1,
  0, 0, -3, 1, -1, 0, 0, 0, -2, 2, 1, 0, -1, 1, 0, -2, 0, 0, 4, -1
]

private def f8 (a b c d e f g h : ℕ) : List ℕ := [a, b, c, d, e, f, g, h]

private def gfC0 : List (List ℕ) := [
  f8 5 39 51 76 89 90 92 99, f8 5 39 68 76 78 81 90 107, f8 5 50 51 67 83 90 92 105, f8 7 65 66 67 83 90 92 97, f8 18 39 65 68 71 78 90 111,
  f8 18 38 39 65 90 92 97 99, f8 30 39 43 61 76 78 103 107, f8 0 18 34 39 42 84 103 114, f8 0 2 7 13 67 84 103 114, f8 0 4 18 19 20 68 105 117,
  f8 0 6 39 42 61 101 103 107, f8 0 10 18 19 39 68 111 114, f8 0 5 6 10 39 68 107 116, f8 0 5 21 39 41 89 92 116, f8 0 11 12 13 26 68 105 117,
  f8 0 2 12 13 45 68 111 114, f8 0 11 12 48 61 92 105 110
]

private def gfC1 : List (List ℕ) := [
  f8 0 3 5 41 67 92 105 110, f8 0 3 5 6 33 68 105 117, f8 0 3 6 14 42 74 101 117, f8 0 3 7 25 67 92 97 114, f8 0 3 24 25 33 68 111 114,
  f8 0 3 25 34 42 74 108 114, f8 0 2 13 21 54 74 108 114, f8 0 4 7 25 55 89 92 116, f8 0 6 10 14 48 74 104 116, f8 0 4 18 34 73 103 104 105,
  f8 0 2 4 7 73 89 103 112, f8 0 2 4 20 45 68 112 113, f8 0 2 4 28 54 74 110 112, f8 0 2 5 21 73 89 108 109, f8 0 2 5 6 45 68 109 115,
  f8 0 2 6 7 61 79 103 115, f8 0 2 6 14 54 74 106 115
]

private def gfC2 : List (List ℕ) := [
  f8 0 3 5 34 73 96 105 108, f8 0 3 6 7 49 79 97 117, f8 0 3 7 17 73 96 97 112, f8 0 3 14 32 67 92 101 113, f8 0 4 7 19 49 88 89 117,
  f8 0 4 19 27 28 74 101 117, f8 0 5 10 27 73 93 107 108, f8 0 5 10 35 67 88 107 110, f8 0 6 7 10 55 79 100 116, f8 2 4 30 65 74 85 99 110,
  f8 2 5 46 47 68 81 90 115, f8 1 3 43 46 49 71 108 113, f8 1 3 5 46 82 96 99 108, f8 1 3 5 52 76 92 99 110, f8 1 3 14 43 76 92 95 113,
  f8 1 3 14 36 82 95 96 111, f8 1 4 7 15 82 83 103 112
]

private def gfC3 : List (List ℕ) := [
  f8 1 4 7 19 49 81 83 119, f8 1 3 5 6 33 57 99 119, f8 1 3 6 7 49 71 91 119, f8 1 3 6 14 42 64 95 119, f8 1 3 7 29 82 91 96 112,
  f8 1 3 7 37 76 91 92 114, f8 1 4 15 20 56 57 112 113, f8 1 4 15 28 63 64 110 112, f8 1 5 6 22 50 57 107 116, f8 1 5 15 28 76 77 109 110,
  f8 1 5 22 27 82 87 107 108, f8 1 6 7 15 70 71 103 115, f8 1 6 14 22 58 64 104 116, f8 2 4 7 37 65 73 85 118, f8 2 4 20 30 31 45 99 119,
  f8 2 4 7 31 60 73 81 119, f8 2 4 20 36 37 45 102 118
]

private def gfC4 : List (List ℕ) := [
  f8 2 4 28 31 40 54 95 119, f8 2 4 28 37 46 54 98 118, f8 2 5 16 46 89 90 99 108, f8 2 5 6 16 44 45 99 119, f8 2 6 7 22 61 65 94 118,
  f8 2 6 14 16 53 54 95 119, f8 2 7 13 23 60 67 87 119, f8 3 5 8 40 78 96 102 108, f8 3 5 6 8 33 62 102 118, f8 3 5 8 47 72 92 102 110,
  f8 3 6 7 8 49 75 94 118, f8 3 6 8 14 42 69 98 118, f8 4 7 8 19 49 85 86 118, f8 4 7 8 9 78 86 103 112, f8 4 8 9 28 59 69 110 112,
  f8 5 8 9 28 72 80 109 110, f8 19 41 43 57 66 74 85 115
]

/-- Explicit `85` orthonormal `8`-frames of `E_8` (`84` triangular propagation frames + frame `84`
fixing trace `= 1`, and containing the `11`-frame parity-KS witness `ks11IndicesList`). -/
def gleasonFrames85List : List (List ℕ) :=
  gfC0 ++ gfC1 ++ gfC2 ++ gfC3 ++ gfC4

private def bInvR0 : List ℤ := [0, 6, 3, 0, -3, 0, 0, 3, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, -3, 3, 0, 3, 0, 0, 0, 0, 0, 0, 3, -3, 0]
private def bInvR1 : List ℤ := [0, 0, 3, 0, 3, 0, 0, -3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, -3, 0, -3, 0, 0, 0, 0, 0, 0, -3, 3, 0]
private def bInvR2 : List ℤ := [6, 0, -3, 0, -3, 0, 0, 3, 6, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, -3, 3, 0, 3, 0, 0, 0, 0, 0, 0, 3, -3, 0]
private def bInvR3 : List ℤ := [0, 0, -3, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, -3, 3, 0, 3, 0, 0, 0, 0, 0, 0, 3, -3, 0]
private def bInvR4 : List ℤ := [-6, 6, 3, 0, 3, 0, 0, -9, -6, 0, 3, -6, 6, 6, 6, -6, 0, 0, 0, 0, -6, 3, 0, 3, -3, 0, 3, 6, 0, 6, 0, 0, 0, -3, -3, 0]
private def bInvR5 : List ℤ := [0, -2, -3, -6, -7, -4, 4, 1, 4, 0, -1, 6, 2, 4, 6, 4, 6, -2, -6, 4, 4, -1, -6, -3, 5, -2, 1, 0, 4, -2, -2, 0, -6, 1, 3, 0]
private def bInvR6 : List ℤ := [0, -6, 3, 6, 3, 0, 0, 3, 0, 0, -3, 0, -12, -6, -12, 6, -6, 6, 6, 0, 6, 3, 6, 9, -3, 6, -9, -6, 0, 0, 6, 0, 6, -3, 3, -6]
private def bInvR7 : List ℤ := [0, 0, -3, 0, -3, 0, 0, 3, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, -3, 3, 0, 3, 0, 0, 0, 0, 0, 0, 3, 3, 6]
private def bInvR8 : List ℤ := [0, -3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bInvR9 : List ℤ := [-3, -3, 0, 0, 3, 6, 0, -3, -3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, -3, 0, -3, 0, 0, 0, 0, 0, 0, -3, 3, 0]
private def bInvR10 : List ℤ := [0, -3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, -3, 0, -3, 0, 0, 0, 0, 0, 0, -3, 3, 0]
private def bInvR11 : List ℤ := [-3, 8, 3, -6, -8, -2, 8, -1, 5, -6, -2, -9, 1, -1, 9, -1, 0, 2, 0, 8, -7, -8, 0, 0, 4, -4, 5, 9, 2, 5, -4, -6, 0, 2, -3, 0]
private def bInvR12 : List ℤ := [0, 2, 0, -3, -5, -2, 2, 2, 2, 0, -2, -3, 1, 2, 3, 2, 3, -1, -3, 2, 2, -2, -3, -3, 4, -1, 2, 0, 2, -1, -1, 0, -3, 2, 0, 0]
private def bInvR13 : List ℤ := [0, 2, 3, -3, -2, -2, 2, -1, 2, 0, 1, 0, -2, -1, 0, -1, -3, -1, 3, 2, -1, -2, 3, 3, -2, -1, -1, -3, 2, 2, -1, 0, 3, 2, 0, -3]
private def bInvR14 : List ℤ := [0, 1, 6, 0, -7, -4, 4, 1, 4, -6, -1, -6, -4, -2, 6, -2, 0, 4, 0, 4, -2, -1, 0, 3, -1, -2, 1, 0, 4, 4, -2, 0, 0, 1, 0, -3]
private def bInvR15 : List ℤ := [-3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bInvR16 : List ℤ := [0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bInvR17 : List ℤ := [-3, 1, 3, 0, -1, 2, -2, -2, 1, 0, -1, -3, -1, 1, 3, 1, 0, -2, 0, 4, 1, -1, 0, 3, -1, -2, -2, 3, -2, 1, -2, 0, 0, 1, 0, 0]
private def bInvR18 : List ℤ := [0, 1, 0, 3, 2, 2, -2, 1, -2, 0, -1, -3, -1, -2, -3, -2, -3, 1, 3, 4, -2, -1, 3, 6, -1, 1, -5, 0, 4, 1, 1, -6, 3, -5, 3, 0]
private def bInvR19 : List ℤ := [0, 3, -3, -3, -3, 0, 0, 0, 0, 0, 0, 0, 6, 3, 6, 3, 3, -3, -3, 0, -3, -3, -3, -6, 3, -3, 6, 3, 0, 0, -3, 0, -3, 3, -3, 3]
private def bInvR20 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 3]
private def bInvR21 : List ℤ := [-3, 4, 3, 0, -4, 2, 4, -5, 1, -6, 2, -6, 2, -2, 6, -2, 0, -2, 0, 4, -8, -1, 6, 3, -1, -2, 1, 6, -2, 4, -2, 0, 0, 1, -3, 0]
private def bInvR22 : List ℤ := [0, -3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, -3, 3, -3, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, -3, -3, 0, -3, 0, 0, 0, 0, 3, 0]
private def bInvR23 : List ℤ := [3, -1, -3, 3, 1, -2, 2, 2, -1, 0, -2, 3, 1, 2, -3, 2, -3, -1, -3, -4, 2, -2, -3, -3, 4, 5, 2, 0, 2, -1, -1, 0, -3, 2, 0, 0]
private def bInvR24 : List ℤ := [-3, 3, 0, -3, 0, 0, 0, -3, -3, 0, 3, 0, 6, 3, 6, -3, 3, -3, 3, 0, -3, 0, -3, -3, 0, -3, 3, 3, 0, 0, -3, 0, -3, 0, 0, 3]
private def bInvR25 : List ℤ := [-3, -2, -3, 0, 5, 2, -2, -5, -5, 6, 5, 6, 2, 4, 0, -2, 0, -2, 0, -8, -2, 5, 0, -3, -1, 4, 1, 0, -2, -2, -2, 6, -6, 1, 0, 3]
private def bInvR26 : List ℤ := [-3, -3, 0, 6, 3, 6, 0, -3, -3, 0, 3, -3, -3, -3, -3, -3, 0, 0, 0, 0, -3, 6, 6, 6, -6, 0, -3, 3, 0, 3, 0, 0, 0, -6, 3, 0]
private def bInvR27 : List ℤ := [0, 1, 3, 3, 2, 2, -2, -2, -2, 0, -1, -3, -1, -2, -3, -2, -3, 1, 3, 4, -2, 2, 3, 3, -4, 1, -2, 0, -2, 1, 1, 0, 3, -2, 0, 0]
private def bInvR28 : List ℤ := [0, -5, -6, 3, 5, 2, -2, 1, -2, 6, 2, 6, 2, 1, -6, 1, 3, 1, -3, -8, 1, 2, -3, -3, 2, 1, 1, -3, -2, -2, 1, 6, -3, -2, 0, 3]
private def bInvR29 : List ℤ := [0, 0, -3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, -3, 3, 0, 3, 0, 0, 0, 0, 0, 0, -3, 0, 3]
private def bInvR30 : List ℤ := [3, -2, 0, 3, -4, -4, 4, 4, 1, 0, -1, 0, -4, 1, 0, 1, -3, 1, -3, -2, 1, -1, -3, 0, 5, 1, 4, -3, 4, -2, 1, 0, -3, 1, 0, 0]
private def bInvR31 : List ℤ := [-3, 4, -3, -3, 5, 2, -2, -5, -5, 6, 2, 3, 5, 4, 3, -2, 3, -5, 3, -2, -2, -1, -3, -6, -1, 1, 1, 0, -2, 1, 1, 0, -3, 1, 0, 3]
private def bInvR32 : List ℤ := [-3, 3, 0, 0, 0, 0, 0, -3, -3, 0, 0, -3, 3, 3, 3, -3, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 3, 3, 0, 3, 0, 0, -6, 0, 0, 3]
private def bInvR33 : List ℤ := [0, 2, 0, 0, -2, -2, 2, 2, 2, 0, -2, -3, 1, -1, 3, -1, 0, 2, 0, 2, -1, -5, 0, -3, 1, -4, 2, 3, 2, -1, 2, 0, 0, -1, -3, 3]
private def bInvR34 : List ℤ := [0, 5, -3, -3, -5, -2, 2, 2, 2, 0, -2, -3, 1, 2, 3, 2, 3, -1, -3, 2, -4, -8, -3, -3, 4, -1, 8, 6, 2, -1, -1, 0, -3, 2, -3, 3]
private def bInvR35 : List ℤ := [0, -1, 0, 3, 4, 4, -4, -1, -4, 0, 1, 0, -2, -1, -6, -1, -3, -1, 3, 2, -1, 4, 3, 3, -2, -1, -7, -3, 2, 2, 5, 0, 3, -4, 3, 0]

/-- Exact `36 x 36` integer matrix `48 * B^{-1}` inverting `Sym^2` evaluation on `piv36List`. -/
def B_inv_Z_rows : List (List ℤ) := [
  bInvR0, bInvR1, bInvR2, bInvR3, bInvR4, bInvR5, bInvR6, bInvR7, bInvR8, bInvR9,
  bInvR10, bInvR11, bInvR12, bInvR13, bInvR14, bInvR15, bInvR16, bInvR17, bInvR18, bInvR19,
  bInvR20, bInvR21, bInvR22, bInvR23, bInvR24, bInvR25, bInvR26, bInvR27, bInvR28, bInvR29,
  bInvR30, bInvR31, bInvR32, bInvR33, bInvR34, bInvR35
]

def piv36 (a : Fin 36) : Fin 120 :=
  ⟨piv36List.getD a.1 0 % 120, Nat.mod_lt _ (by decide)⟩

def gleasonFrames85 (r : Fin 85) (k : Fin 8) : Fin 120 :=
  ⟨(gleasonFrames85List.getD r.1 []).getD k.1 0 % 120, Nat.mod_lt _ (by decide)⟩

def sym2PairsList : List (Fin 8 × Fin 8) :=
  [(0,0), (1,1), (2,2), (3,3), (4,4), (5,5), (6,6), (7,7),
   (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7),
   (1,2), (1,3), (1,4), (1,5), (1,6), (1,7),
   (2,3), (2,4), (2,5), (2,6), (2,7),
   (3,4), (3,5), (3,6), (3,7),
   (4,5), (4,6), (4,7),
   (5,6), (5,7),
   (6,7)]

def sym2Coord (b : Fin 36) : Fin 8 × Fin 8 :=
  sym2PairsList.getD b.1 (0, 0)

def sym2BasisMat (b : Fin 36) : Matrix (Fin 8) (Fin 8) ℝ :=
  let p := (sym2Coord b).1
  let q := (sym2Coord b).2
  if p = q then
    Matrix.of fun i j => if i = p ∧ j = p then 1 else 0
  else
    Matrix.of fun i j => if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0

noncomputable def symMatOf36 (m : Fin 36 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  ∑ b : Fin 36, m b • sym2BasisMat b

def sym36OfMat (M : Matrix (Fin 8) (Fin 8) ℝ) (b : Fin 36) : ℝ :=
  M (sym2Coord b).1 (sym2Coord b).2

def sym2VecZ (w : Fin 8 → ℤ) (b : Fin 36) : ℤ :=
  let p := (sym2Coord b).1
  let q := (sym2Coord b).2
  if p = q then w p * w p else 2 * w p * w q

def sym2VecR (w : Fin 8 → ℝ) (b : Fin 36) : ℝ :=
  let p := (sym2Coord b).1
  let q := (sym2Coord b).2
  if p = q then w p * w p else 2 * w p * w q

def B_Z_rows : List (List ℤ) :=
  (List.finRange 36).map fun a =>
    List.ofFn fun b : Fin 36 => sym2VecZ (wireRoot120 (piv36 a)) b

def wireRootTree : BTree (List ℤ) := btreeOfList wireRootList

def cLineTree : BTree ℤ := btreeOfList cLine120List

def gleasonFrames85Bool : Bool :=
  gleasonFrames85List.length == 85 &&
  gleasonFrames85List.all fun fr =>
    fr.length == 8 && fr.all (· < 120) &&
    (List.finRange 8).all fun a =>
      (List.finRange 8).all fun b =>
        let wa := btreeGet [] wireRootTree (fr.getD a.1 0)
        let wb := btreeGet [] wireRootTree (fr.getD b.1 0)
        (List.zipWith (· * ·) wa wb).sum == (if a = b then (8 : ℤ) else 0)

private theorem wireRootTree_eq :
    ∀ L : Fin 120, btreeGet [] wireRootTree L.1 = wireRootList.getD L.1 [] := by
  decide +kernel

private theorem cLineTree_eq :
    ∀ L : Fin 120, btreeGet 0 cLineTree L.1 = cLine120List.getD L.1 0 := by
  decide +kernel

private theorem gleasonFrames85Bool_ok : gleasonFrames85Bool = true := by
  decide +kernel

private theorem wireRootList_row_len :
    (wireRootList.all fun w => w.length == 8) = true := by
  decide +kernel

private lemma list_sum_zipWith_eq_dot (w₁ w₂ : List ℤ) (h₁ : w₁.length = 8) (h₂ : w₂.length = 8) :
    (List.zipWith (· * ·) w₁ w₂).sum = toFun (k := 8) w₁ ⬝ᵥ toFun (k := 8) w₂ := by
  have hz : ∀ (n : ℕ) (a b : List ℤ), a.length = n → b.length = n →
      (List.zipWith (· * ·) a b).sum = ∑ k : Fin n, a.getD k.1 0 * b.getD k.1 0 := by
    intro n a b ha hb
    induction n generalizing a b with
    | zero =>
        cases a with
        | nil => cases b <;> simp at ha hb ⊢
        | cons _ _ => simp at ha
    | succ n ih =>
        cases a with
        | nil => simp at ha
        | cons x xs =>
            cases b with
            | nil => simp at hb
            | cons y ys =>
                have hx : xs.length = n := by simpa using ha
                have hy : ys.length = n := by simpa using hb
                simp only [List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
                  Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
                rw [ih xs ys hx hy]
  exact hz 8 w₁ w₂ h₁ h₂

theorem gleasonFrames85_valid (r : Fin 85) : IsE8OrthoFrame (gleasonFrames85 r) := by
  intro a b
  unfold eLine
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hdotR : intToReal (wireRoot120 (gleasonFrames85 r a)) ⬝ᵥ
      intToReal (wireRoot120 (gleasonFrames85 r b)) =
      ((wireRoot120 (gleasonFrames85 r a) ⬝ᵥ wireRoot120 (gleasonFrames85 r b) : ℤ) : ℝ) := by
    simp [intToReal, dotProduct, Int.cast_sum, Int.cast_mul]
  have hg : gleasonFrames85Bool = true := gleasonFrames85Bool_ok
  unfold gleasonFrames85Bool at hg
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hg
  have hlen85 : gleasonFrames85List.length = 85 := hg.1
  have hrMem : gleasonFrames85List.getD r.1 [] ∈ gleasonFrames85List := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen85]; exact r.isLt)]
    exact List.getElem_mem _
  have hfr := hg.2 _ hrMem
  have hlen8 : (gleasonFrames85List.getD r.1 []).length = 8 := hfr.1.1
  have hltA : (gleasonFrames85List.getD r.1 []).getD a.1 0 < 120 := by
    have ha_lt : a.1 < (gleasonFrames85List.getD r.1 []).length := by rw [hlen8]; exact a.isLt
    rw [List.getD_eq_getElem _ _ ha_lt]
    exact hfr.1.2 _ (List.getElem_mem ha_lt)
  have hltB : (gleasonFrames85List.getD r.1 []).getD b.1 0 < 120 := by
    have hb_lt : b.1 < (gleasonFrames85List.getD r.1 []).length := by rw [hlen8]; exact b.isLt
    rw [List.getD_eq_getElem _ _ hb_lt]
    exact hfr.1.2 _ (List.getElem_mem hb_lt)
  have haIdx : (gleasonFrames85 r a).1 = (gleasonFrames85List.getD r.1 []).getD a.1 0 :=
    Nat.mod_eq_of_lt hltA
  have hbIdx : (gleasonFrames85 r b).1 = (gleasonFrames85List.getD r.1 []).getD b.1 0 :=
    Nat.mod_eq_of_lt hltB
  have hcheck := hfr.2 a (List.mem_finRange a) b (List.mem_finRange b)
  rw [← haIdx, ← hbIdx, wireRootTree_eq (gleasonFrames85 r a),
    wireRootTree_eq (gleasonFrames85 r b)] at hcheck
  have hwA_len : (wireRootList.getD (gleasonFrames85 r a).1 []).length = 8 := by
    have ha_w : (gleasonFrames85 r a).1 < wireRootList.length := by
      rw [wireRootList_length_eq]; exact (gleasonFrames85 r a).isLt
    have hm : wireRootList.getD (gleasonFrames85 r a).1 [] ∈ wireRootList := by
      rw [List.getD_eq_getElem _ _ ha_w]; exact List.getElem_mem ha_w
    exact beq_iff_eq.mp (List.all_eq_true.mp wireRootList_row_len _ hm)
  have hwB_len : (wireRootList.getD (gleasonFrames85 r b).1 []).length = 8 := by
    have hb_w : (gleasonFrames85 r b).1 < wireRootList.length := by
      rw [wireRootList_length_eq]; exact (gleasonFrames85 r b).isLt
    have hm : wireRootList.getD (gleasonFrames85 r b).1 [] ∈ wireRootList := by
      rw [List.getD_eq_getElem _ _ hb_w]; exact List.getElem_mem hb_w
    exact beq_iff_eq.mp (List.all_eq_true.mp wireRootList_row_len _ hm)
  have hdotZ : wireRoot120 (gleasonFrames85 r a) ⬝ᵥ wireRoot120 (gleasonFrames85 r b) =
      if a = b then 8 else 0 := by
    unfold wireRoot120
    rw [← list_sum_zipWith_eq_dot _ _ hwA_len hwB_len]
    exact hcheck
  rw [hdotR, hdotZ]
  have hsq : (Real.sqrt 8) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hsne : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  by_cases hEq : a = b
  · subst hEq; simp only [ite_true]
    push_cast
    field_simp [hsne]
    rw [hsq]
  · simp [hEq]

private lemma sym2BasisMat_symm (b : Fin 36) : (sym2BasisMat b)ᵀ = sym2BasisMat b := by
  dsimp only [sym2BasisMat]
  split_ifs with hpq
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, and_comm]
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have heqv : ((j = (sym2Coord b).1 ∧ i = (sym2Coord b).2) ∨
        (j = (sym2Coord b).2 ∧ i = (sym2Coord b).1)) ↔
        ((i = (sym2Coord b).1 ∧ j = (sym2Coord b).2) ∨
        (i = (sym2Coord b).2 ∧ j = (sym2Coord b).1)) := by
      tauto
    simp only [heqv]

theorem symMatOf36_symm (m : Fin 36 → ℝ) : (symMatOf36 m)ᵀ = symMatOf36 m := by
  unfold symMatOf36
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.transpose_smul, sym2BasisMat_symm b]

private lemma sym2BasisMat_quad (w : Fin 8 → ℝ) (b : Fin 36) :
    w ⬝ᵥ (sym2BasisMat b *ᵥ w) = sym2VecR w b := by
  unfold sym2BasisMat sym2VecR
  set p := (sym2Coord b).1
  set q := (sym2Coord b).2
  by_cases hpq : p = q
  · rw [ite_eq_left hpq, ite_eq_left hpq]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
    rw [Finset.sum_eq_single p]
    · rw [Finset.mul_sum, Finset.sum_eq_single p]
      · simp
      · intro j _ hjp; simp [hjp]
      · intro hp; exact (hp (Finset.mem_univ p)).elim
    · intro i _ hip
      have hz : ∑ j : Fin 8, (if i = p ∧ j = p then (1 : ℝ) else 0) * w j = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hip]
      rw [hz, mul_zero]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  · rw [ite_eq_right hpq, ite_eq_right hpq]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
    have hsum : ∀ i : Fin 8,
        w i * ∑ j : Fin 8, (if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (1 : ℝ) else 0) * w j =
          if i = p then w p * w q else if i = q then w q * w p else 0 := by
      intro i
      by_cases hip : i = p
      · subst hip
        rw [ite_eq_left rfl, Finset.sum_eq_single q]
        · simp [Ne.symm hpq]
        · intro j _ hjq
          have hjne : ¬ ((p = p ∧ j = q) ∨ (p = q ∧ j = p)) := by
            rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact hjq h
            · exact hpq h
          rw [ite_eq_right hjne, zero_mul]
        · intro hq; exact (hq (Finset.mem_univ q)).elim
      · by_cases hiq : i = q
        · subst hiq
          rw [ite_eq_right hip, ite_eq_left rfl, Finset.sum_eq_single p]
          · simp [hpq]
          · intro j _ hjp
            have hjne : ¬ ((q = p ∧ j = q) ∨ (q = q ∧ j = p)) := by
              rintro (⟨h, _⟩ | ⟨_, h⟩)
              · exact hip h
              · exact hjp h
            rw [ite_eq_right hjne, zero_mul]
          · intro hp; exact (hp (Finset.mem_univ p)).elim
        · rw [ite_eq_right hip, ite_eq_right hiq]
          have hz : ∑ j : Fin 8, (if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (1 : ℝ) else 0) * w j = 0 :=
            Finset.sum_eq_zero fun j _ => by
              have hjne : ¬ ((i = p ∧ j = q) ∨ (i = q ∧ j = p)) := by
                rintro (⟨h, _⟩ | ⟨h, _⟩) <;> contradiction
              rw [ite_eq_right hjne, zero_mul]
          rw [hz, mul_zero]
    simp_rw [hsum]
    rw [Finset.sum_ite, Finset.sum_ite]
    have hf1 : (Finset.univ.filter fun i : Fin 8 => i = p) = {p} := by ext x; simp
    have hf2 : ((Finset.univ.filter fun i : Fin 8 => ¬ i = p).filter fun i : Fin 8 => i = q) = {q} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨And.right, fun hx => ⟨fun h => hpq (h.symm.trans hx), hx⟩⟩
    simp only [hf1, hf2, Finset.sum_singleton, Finset.sum_const_zero, add_zero]
    ring

theorem symMatOf36_quad (m : Fin 36 → ℝ) (w : Fin 8 → ℝ) :
    w ⬝ᵥ (symMatOf36 m *ᵥ w) = ∑ b : Fin 36, sym2VecR w b * m b := by
  unfold symMatOf36
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sym2BasisMat_quad, mul_comm]

private theorem sym2BasisMat_trace (b : Fin 36) :
    Matrix.trace (sym2BasisMat b) = if b.1 < 8 then 1 else 0 := by
  unfold Matrix.trace sym2BasisMat
  have hdiag : ∀ b' : Fin 36, ((sym2Coord b').1 = (sym2Coord b').2) ↔ b'.1 < 8 := by decide
  by_cases hb : b.1 < 8
  · have hpq : (sym2Coord b).1 = (sym2Coord b).2 := (hdiag b).mpr hb
    rw [ite_eq_left hb, ite_eq_left hpq]
    simp only [Matrix.diag, Matrix.of_apply]
    rw [Finset.sum_eq_single (sym2Coord b).1]
    · simp
    · intro i _ hi; simp [hi]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · have hpq : (sym2Coord b).1 ≠ (sym2Coord b).2 := fun h => hb ((hdiag b).mp h)
    rw [ite_eq_right hb, ite_eq_right hpq]
    simp only [Matrix.diag, Matrix.of_apply]
    exact Finset.sum_eq_zero fun i _ => by
      have hf : ¬ ((i = (sym2Coord b).1 ∧ i = (sym2Coord b).2) ∨
          (i = (sym2Coord b).2 ∧ i = (sym2Coord b).1)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hpq (h1.symm.trans h2)
        · exact hpq (h2.symm.trans h1)
      rw [ite_eq_right hf]

theorem symMatOf36_trace (m : Fin 36 → ℝ) :
    Matrix.trace (symMatOf36 m) = ∑ i : Fin 8, m (i.castAdd 28) := by
  unfold symMatOf36
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, smul_eq_mul, sym2BasisMat_trace, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  symm
  refine Finset.sum_nbij (fun i : Fin 8 => i.castAdd 28) ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
  · intro b hb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨⟨b.1, hb⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
  · intro i _; rfl

private def sym2Find (i j : Fin 8) : Fin 36 :=
  ⟨sym2PairsList.findIdx (fun pq => decide (pq = (i, j) ∨ pq = (j, i))) % 36,
    Nat.mod_lt _ (by decide)⟩

private theorem sym2_find_unique :
    ∀ (i j : Fin 8) (b : Fin 36),
      (((sym2Coord b).1 = i ∧ (sym2Coord b).2 = j) ∨
       ((sym2Coord b).1 = j ∧ (sym2Coord b).2 = i)) ↔ b = sym2Find i j := by
  decide +kernel

private theorem sym2Coord_diag_eq :
    ∀ b : Fin 36, (sym2Coord b).1 = (sym2Coord b).2 ↔ b.1 < 8 := by
  decide

theorem symMatOf36_sym36OfMat {M : Matrix (Fin 8) (Fin 8) ℝ} (hM : Mᵀ = M) :
    symMatOf36 (sym36OfMat M) = M := by
  ext i j
  unfold symMatOf36 sym36OfMat
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (sym2Find i j)]
  · have hpair : ((sym2Coord (sym2Find i j)).1 = i ∧ (sym2Coord (sym2Find i j)).2 = j) ∨
        ((sym2Coord (sym2Find i j)).1 = j ∧ (sym2Coord (sym2Find i j)).2 = i) :=
      (sym2_find_unique i j (sym2Find i j)).mpr rfl
    have hMij : M (sym2Coord (sym2Find i j)).1 (sym2Coord (sym2Find i j)).2 = M i j := by
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]
        have ht := congrFun (congrFun hM i) j
        simpa [Matrix.transpose_apply] using ht
    have hbasis1 : sym2BasisMat (sym2Find i j) i j = 1 := by
      unfold sym2BasisMat
      by_cases hpq : (sym2Coord (sym2Find i j)).1 = (sym2Coord (sym2Find i j)).2
      · rw [ite_eq_left hpq]
        have hij : i = (sym2Coord (sym2Find i j)).1 ∧ j = (sym2Coord (sym2Find i j)).1 := by
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1.symm, h2.symm.trans hpq.symm⟩
          · exact ⟨h2.symm.trans hpq.symm, h1.symm⟩
        rw [Matrix.of_apply, ite_eq_left hij]
      · rw [ite_eq_right hpq]
        have hij : (i = (sym2Coord (sym2Find i j)).1 ∧ j = (sym2Coord (sym2Find i j)).2) ∨
            (i = (sym2Coord (sym2Find i j)).2 ∧ j = (sym2Coord (sym2Find i j)).1) := by
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
        rw [Matrix.of_apply, ite_eq_left hij]
    rw [hMij, hbasis1, mul_one]
  · intro b _ hbne
    have hno : ¬ (((sym2Coord b).1 = i ∧ (sym2Coord b).2 = j) ∨
        ((sym2Coord b).1 = j ∧ (sym2Coord b).2 = i)) := fun h =>
      hbne ((sym2_find_unique i j b).mp h)
    have hbasis0 : sym2BasisMat b i j = 0 := by
      unfold sym2BasisMat
      by_cases hpq : (sym2Coord b).1 = (sym2Coord b).2
      · rw [ite_eq_left hpq]
        simp only [Matrix.of_apply]
        have hf : ¬ (i = (sym2Coord b).1 ∧ j = (sym2Coord b).1) := fun ⟨h1, h2⟩ =>
          hno (Or.inl ⟨h1.symm, by rw [← hpq, h2]⟩)
        rw [ite_eq_right hf]
      · rw [ite_eq_right hpq]
        simp only [Matrix.of_apply]
        have hf : ¬ ((i = (sym2Coord b).1 ∧ j = (sym2Coord b).2) ∨
            (i = (sym2Coord b).2 ∧ j = (sym2Coord b).1)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hno (Or.inl ⟨h1.symm, h2.symm⟩)
          · exact hno (Or.inr ⟨h2.symm, h1.symm⟩)
        rw [ite_eq_right hf]
    rw [hbasis0, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem sym36OfMat_symMatOf36 (m : Fin 36 → ℝ) :
    sym36OfMat (symMatOf36 m) = m := by
  ext b0
  unfold sym36OfMat symMatOf36
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  set p := (sym2Coord b0).1
  set q := (sym2Coord b0).2
  have hb0eq : b0 = sym2Find p q := (sym2_find_unique p q b0).mp (Or.inl ⟨rfl, rfl⟩)
  rw [Finset.sum_eq_single b0]
  · have hbasis1 : sym2BasisMat b0 p q = 1 := by
      unfold sym2BasisMat
      by_cases hpq : p = q
      · rw [ite_eq_left hpq, Matrix.of_apply, ite_eq_left ⟨rfl, hpq.symm⟩]
      · rw [ite_eq_right hpq, Matrix.of_apply, ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
    rw [hbasis1, mul_one]
  · intro b _ hbb0
    have hno : ¬ (((sym2Coord b).1 = p ∧ (sym2Coord b).2 = q) ∨
        ((sym2Coord b).1 = q ∧ (sym2Coord b).2 = p)) := fun h =>
      hbb0 (((sym2_find_unique p q b).mp h).trans hb0eq.symm)
    have hbasis0 : sym2BasisMat b p q = 0 := by
      unfold sym2BasisMat
      by_cases hpq : (sym2Coord b).1 = (sym2Coord b).2
      · rw [ite_eq_left hpq]; simp only [Matrix.of_apply]
        have hf : ¬ (p = (sym2Coord b).1 ∧ q = (sym2Coord b).1) := fun ⟨h1, h2⟩ =>
          hno (Or.inl ⟨h1.symm, by rw [← hpq, h2]⟩)
        rw [ite_eq_right hf]
      · rw [ite_eq_right hpq]; simp only [Matrix.of_apply]
        have hf : ¬ ((p = (sym2Coord b).1 ∧ q = (sym2Coord b).2) ∨
            (p = (sym2Coord b).2 ∧ q = (sym2Coord b).1)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hno (Or.inl ⟨h1.symm, h2.symm⟩)
          · exact hno (Or.inr ⟨h2.symm, h1.symm⟩)
        rw [ite_eq_right hf]
    rw [hbasis0, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem B_inv_Z_rows_len :
    B_inv_Z_rows.length = 36 ∧ ∀ r ∈ B_inv_Z_rows, r.length = 36 := by
  decide +kernel

private theorem B_Z_rows_len : B_Z_rows.length = 36 := by decide +kernel

private theorem B_inv_mul_B_bool :
    matEqBool36 (matMul36L B_inv_Z_rows B_Z_rows) (diag36L 48) = true := by
  decide +kernel

theorem B_inv_Z_mul_B_Z :
    ofMat36 B_inv_Z_rows * ofMat36 B_Z_rows = (48 : ℤ) • 1 := by
  rw [← ofMat36_mul B_inv_Z_rows B_Z_rows B_inv_Z_rows_len B_Z_rows_len]
  rw [ofMat36_eq_of_bool B_inv_mul_B_bool, ofMat36_diag36L]

theorem B_Z_mul_B_inv_Z :
    ofMat36 B_Z_rows * ofMat36 B_inv_Z_rows = (48 : ℤ) • 1 := by
  let Bq : Matrix (Fin 36) (Fin 36) ℚ := (ofMat36 B_Z_rows).map Int.cast
  let Binvq : Matrix (Fin 36) (Fin 36) ℚ := (1 / 48 : ℚ) • (ofMat36 B_inv_Z_rows).map Int.cast
  have hL : Binvq * Bq = 1 := by
    dsimp [Binvq, Bq]
    rw [Matrix.smul_mul, ← intCast_mat_mul, B_inv_Z_mul_B_Z, intCast_matrix_smul_gen,
      intCast_mat_one, smul_smul]
    norm_num
  have hR : Bq * Binvq = 1 := mul_eq_one_comm.mp hL
  ext i j
  have hij := congrArg (fun M => 48 * M i j) hR
  dsimp [Bq, Binvq] at hij
  rw [Matrix.mul_smul, ← intCast_mat_mul] at hij
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply] at hij
  have hij2 : ((ofMat36 B_Z_rows * ofMat36 B_inv_Z_rows) i j : ℚ) =
      (((48 : ℤ) • (1 : Matrix (Fin 36) (Fin 36) ℤ)) i j : ℚ) := by
    by_cases h : i = j
    · subst h
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_true, mul_one] at hij ⊢
      push_cast; ring_nf at hij ⊢; exact hij
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, h, ite_false, mul_zero] at hij ⊢
      push_cast; ring_nf at hij ⊢; exact hij
  exact Int.cast_injective hij2

private lemma ofMat36_B_Z (a b : Fin 36) :
    ofMat36 B_Z_rows a b = sym2VecZ (wireRoot120 (piv36 a)) b := by
  unfold ofMat36 B_Z_rows
  simp only [Matrix.of_apply, List.getD_eq_getElem?_getD]
  have ha36 : a.1 < (List.finRange 36).length := by simp
  rw [List.getElem?_map, List.getElem?_eq_getElem ha36]
  simp only [Option.map_some, Option.getD_some, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  simp only [Option.getD_some]

private lemma sym2VecR_wireRoot120 (L : Fin 120) (b : Fin 36) :
    sym2VecR (intToReal (wireRoot120 L)) b = (sym2VecZ (wireRoot120 L) b : ℝ) := by
  unfold sym2VecR sym2VecZ intToReal
  by_cases hpq : (sym2Coord b).1 = (sym2Coord b).2
  · simp [hpq]
  · simp [hpq]

/-- Unique `8 x 8` symmetric matrix reconstructed from the `36` pivot line values `f (piv36 a)`. -/
noncomputable def gleasonMatrixOf (f : Fin 120 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  symMatOf36 fun b => (1 / 6 : ℝ) * ∑ a : Fin 36, (ofMat36 B_inv_Z_rows b a : ℝ) * f (piv36 a)

theorem gleasonMatrixOf_symm (f : Fin 120 → ℝ) :
    (gleasonMatrixOf f)ᵀ = gleasonMatrixOf f :=
  symMatOf36_symm _

theorem bornWeight_gleasonMatrixOf_piv (f : Fin 120 → ℝ) (a₀ : Fin 36) :
    bornWeight (gleasonMatrixOf f) (piv36 a₀) = f (piv36 a₀) := by
  rw [bornWeight_eq_wire]
  unfold gleasonMatrixOf
  rw [symMatOf36_quad]
  simp_rw [sym2VecR_wireRoot120, ← ofMat36_B_Z]
  calc (1 / 8 : ℝ) * ∑ b : Fin 36, (ofMat36 B_Z_rows a₀ b : ℝ) *
        ((1 / 6 : ℝ) * ∑ a : Fin 36, (ofMat36 B_inv_Z_rows b a : ℝ) * f (piv36 a))
      = (1 / 48 : ℝ) * ∑ a : Fin 36,
          (∑ b : Fin 36, (ofMat36 B_Z_rows a₀ b : ℝ) * (ofMat36 B_inv_Z_rows b a : ℝ)) * f (piv36 a) := by
          rw [Finset.mul_sum]
          have h1 : ∀ b : Fin 36, (1 / 8 : ℝ) * ((ofMat36 B_Z_rows a₀ b : ℝ) *
              ((1 / 6 : ℝ) * ∑ a : Fin 36, (ofMat36 B_inv_Z_rows b a : ℝ) * f (piv36 a))) =
              (1 / 48 : ℝ) * ∑ a : Fin 36, ((ofMat36 B_Z_rows a₀ b : ℝ) *
              (ofMat36 B_inv_Z_rows b a : ℝ)) * f (piv36 a) := by
            intro b
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
    _ = (1 / 48 : ℝ) * ∑ a : Fin 36,
          (if a₀ = a then (48 : ℝ) else 0) * f (piv36 a) := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          have hm := congrFun (congrFun B_Z_mul_B_inv_Z a₀) a
          simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hm
          have hcast : (∑ b : Fin 36, (ofMat36 B_Z_rows a₀ b : ℝ) * (ofMat36 B_inv_Z_rows b a : ℝ)) =
              ((∑ b : Fin 36, ofMat36 B_Z_rows a₀ b * ofMat36 B_inv_Z_rows b a : ℤ) : ℝ) := by
            push_cast; rfl
          rw [hcast, hm]
          by_cases hEq : a₀ = a <;> simp [hEq]
    _ = f (piv36 a₀) := by
          rw [Finset.sum_eq_single a₀]
          · simp
          · intro a _ ha; simp [Ne.symm ha]
          · intro ha; exact (ha (Finset.mem_univ a₀)).elim

def propStepOk (s : ℕ) : Bool :=
  let fr := gleasonFrames85List.getD s []
  let lnew := propLines84List.getD s 0
  let known := piv36List ++ propLines84List.take s
  (fr.count lnew == 1) &&
  !(known.contains lnew) &&
  (fr.all fun x => (x == lnew) || known.contains x) &&
  ((fr.map fun x => btreeGet 0 cLineTree x).sum == 1)

def propCertOk : Bool :=
  (piv36List.length == 36) &&
  (propLines84List.length == 84) &&
  (gleasonFrames85List.length == 85) &&
  (cLine120List.length == 120) &&
  (piv36List.all (fun p => p < 120 && btreeGet 0 cLineTree p == 0)) &&
  (propLines84List.all (· < 120)) &&
  (gleasonFrames85List.all (fun fr => fr.length == 8 && fr.all (· < 120))) &&
  ((List.range 84).all propStepOk) &&
  ((List.range 120).all (fun L => piv36List.contains L || propLines84List.contains L)) &&
  (((gleasonFrames85List.getD 84 []).map (fun x => btreeGet 0 cLineTree x)).sum == -2)

private theorem propCertOk_true : propCertOk = true := by decide +kernel

private lemma gleason_triangular_vanishing (h : Fin 120 → ℝ) (δ : ℝ)
    (hpiv : ∀ a : Fin 36, h (piv36 a) = 0)
    (hframes : ∀ r : Fin 85, ∑ k : Fin 8, h (gleasonFrames85 r k) = δ) :
    δ = 0 ∧ ∀ L : Fin 120, h L = 0 := by
  have hc := propCertOk_true
  unfold propCertOk at hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpiv36Len, hpropLen⟩, hglLen⟩, hcLen⟩, hpivZero⟩, hpropLt⟩, hfrProps⟩, hSteps⟩, hCov⟩, hFr84⟩ := hc
  let hv : ℕ → ℝ := fun x => h ⟨x % 120, Nat.mod_lt _ (by decide)⟩
  let cv : ℕ → ℝ := fun x => (cLine120List.getD x 0 : ℝ)
  have hPivEq : ∀ p ∈ piv36List, hv p = cv p * δ := by
    intro p hp
    have hpb := hpivZero p hp
    simp only [decide_eq_true_eq] at hpb
    obtain ⟨hlt, hc0⟩ := hpb
    rw [cLineTree_eq ⟨p, hlt⟩] at hc0
    obtain ⟨s, hs, hget⟩ := List.getElem_of_mem hp
    have hsa : s < 36 := by rw [← hpiv36Len]; exact hs
    have hpiv_a : piv36 ⟨s, hsa⟩ = ⟨p, hlt⟩ := by
      apply Fin.ext
      have hg : piv36List.getD s 0 = p := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]; exact hget
      change piv36List.getD s 0 % 120 = p
      rw [hg, Nat.mod_eq_of_lt hlt]
    have h0 := hpiv ⟨s, hsa⟩
    rw [hpiv_a] at h0
    change h ⟨p % 120, Nat.mod_lt _ (by decide)⟩ = (cLine120List.getD p 0 : ℝ) * δ
    have hp_fin : (⟨p % 120, Nat.mod_lt _ (by decide)⟩ : Fin 120) = ⟨p, hlt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hlt)
    rw [hp_fin, h0, hc0, Int.cast_zero, zero_mul]
  have hStepInd : ∀ s : ℕ, s < 84 →
      hv (propLines84List.getD s 0) = cv (propLines84List.getD s 0) * δ := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hs84
      have hst := hSteps s hs84
      unfold propStepOk at hst
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true,
        Bool.or_eq_true] at hst
      obtain ⟨⟨⟨hcnt1, hnotmem⟩, hallknown⟩, hsum1⟩ := hst
      set fr := gleasonFrames85List.getD s []
      set lnew := propLines84List.getD s 0
      have hfrMem : fr ∈ gleasonFrames85List := by
        dsimp only [fr]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hglLen]; omega)]
        exact List.getElem_mem _
      obtain ⟨hfrLen, hfrLt⟩ := hfrProps fr hfrMem
      have hfrLen8 : fr.length = 8 := hfrLen
      have hr85 : s < 85 := by omega
      have hfrSum : (fr.map hv).sum = δ := by
        rw [sum_fin_getD hv 8 fr hfrLen8]
        exact hframes ⟨s, hr85⟩
      have hcvSum : (fr.map cv).sum = 1 := by
        have hsum1' : (fr.map fun x => cLine120List.getD x 0).sum = 1 := by
          rw [← hsum1]
          exact congrArg List.sum (List.map_congr_left fun x hx =>
            (cLineTree_eq ⟨x, decide_eq_true_eq.mp (hfrLt x hx)⟩).symm)
        have hcast : (fr.map cv).sum = ((fr.map fun x => cLine120List.getD x 0).sum : ℝ) := by
          dsimp only [cv]; rw [Int.cast_list_sum, List.map_map]; rfl
        rw [hcast, hsum1', Int.cast_one]
      have hKnownEq : ∀ x ∈ fr.filter (fun y => y != lnew), hv x = cv x * δ := by
        intro x hx
        simp only [List.mem_filter, bne_iff_ne] at hx
        obtain ⟨hxfr, hxne⟩ := hx
        have hxk := hallknown x hxfr
        rcases hxk with hxeq | hmemk
        · exact absurd hxeq hxne
        · rw [List.contains_iff_mem, List.mem_append] at hmemk
          rcases hmemk with hp | ht
          · exact hPivEq x hp
          · obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem ht
            have hkLen : k < min s propLines84List.length := by simpa using hk
            have hk_lt_s : k < s := lt_of_lt_of_le hkLen (min_le_left _ _)
            have hxk' : propLines84List.getD k 0 = x := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hpropLen]; omega)]
              simpa [List.getElem_take] using hgetk
            rw [← hxk']
            exact ih k hk_lt_s (by omega)
      have h1 := list_sum_map_eq_count_one hv lnew fr hcnt1
      have h2 := list_sum_map_eq_count_one cv lnew fr hcnt1
      have hfiltEq : ((fr.filter (fun y => y != lnew)).map hv).sum =
          ((fr.filter (fun y => y != lnew)).map cv).sum * δ := by
        have hmap : (fr.filter (fun y => y != lnew)).map hv =
            (fr.filter (fun y => y != lnew)).map (fun y => cv y * δ) :=
          List.map_congr_left hKnownEq
        rw [hmap]
        clear hmap hKnownEq h1 h2 hfrSum hcvSum
        induction (fr.filter (fun y => y != lnew)) with
        | nil => simp
        | cons y ys ihy => simp only [List.map_cons, List.sum_cons, ihy]; ring
      rw [hfrSum] at h1
      rw [hcvSum] at h2
      rw [hfiltEq] at h1
      have hcv_lnew : 1 - ((fr.filter (fun y => y != lnew)).map cv).sum = cv lnew := by linarith [h2]
      calc hv lnew = δ - ((fr.filter (fun y => y != lnew)).map cv).sum * δ := by linarith [h1]
        _ = (1 - ((fr.filter (fun y => y != lnew)).map cv).sum) * δ := by ring
        _ = cv lnew * δ := by rw [hcv_lnew]
  have hAllEq : ∀ L : Fin 120, h L = cv L.1 * δ := by
    intro L
    have hLcov := hCov L.1 L.isLt
    rcases Bool.or_eq_true _ _ |>.mp hLcov with hp | hpr
    · have hp' : L.1 ∈ piv36List := List.contains_iff_mem.mp hp
      simpa [hv, Nat.mod_eq_of_lt L.isLt] using hPivEq L.1 hp'
    · have hpr' : L.1 ∈ propLines84List := List.contains_iff_mem.mp hpr
      obtain ⟨s, hs, hgets⟩ := List.getElem_of_mem hpr'
      have hs84 : s < 84 := by rw [← hpropLen]; exact hs
      have hEqs : propLines84List.getD s 0 = L.1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]; exact hgets
      have hstep := hStepInd s hs84
      rw [hEqs] at hstep
      simpa [hv, Nat.mod_eq_of_lt L.isLt] using hstep
  have hFr84Mem : gleasonFrames85List.getD 84 [] ∈ gleasonFrames85List := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hglLen]; omega)]
    exact List.getElem_mem _
  obtain ⟨h84Len, h84Lt⟩ := hfrProps _ hFr84Mem
  have h84Sum : ((gleasonFrames85List.getD 84 []).map hv).sum = δ := by
    rw [sum_fin_getD hv 8 (gleasonFrames85List.getD 84 []) h84Len]
    exact hframes 84
  have h84Map : ((gleasonFrames85List.getD 84 []).map hv).sum =
      ((gleasonFrames85List.getD 84 []).map cv).sum * δ := by
    have hmap : (gleasonFrames85List.getD 84 []).map hv =
        (gleasonFrames85List.getD 84 []).map (fun x => cv x * δ) := by
      refine List.map_congr_left fun x hx => ?_
      have hxlt : x < 120 := decide_eq_true_eq.mp (h84Lt x hx)
      have hx' := hAllEq ⟨x, hxlt⟩
      simpa [hv, Nat.mod_eq_of_lt hxlt] using hx'
    rw [hmap]
    clear hmap h84Sum
    induction (gleasonFrames85List.getD 84 []) with
    | nil => simp
    | cons y ys ihy => simp only [List.map_cons, List.sum_cons, ihy]; ring
  have h84Coeff : ((gleasonFrames85List.getD 84 []).map cv).sum = -2 := by
    have h84' : ((gleasonFrames85List.getD 84 []).map fun x => cLine120List.getD x 0).sum = -2 := by
      rw [← hFr84]
      exact congrArg List.sum (List.map_congr_left fun x hx =>
        (cLineTree_eq ⟨x, decide_eq_true_eq.mp (h84Lt x hx)⟩).symm)
    have hcast : ((gleasonFrames85List.getD 84 []).map cv).sum =
        (((gleasonFrames85List.getD 84 []).map fun x => cLine120List.getD x 0).sum : ℝ) := by
      dsimp only [cv]; rw [Int.cast_list_sum]; rfl
    rw [hcast, h84']
    norm_num
  have hδ : (-2 : ℝ) * δ = δ := by
    rw [← h84Coeff, ← h84Map, h84Sum]
  have hδ0 : δ = 0 := by linarith
  refine ⟨hδ0, fun L => ?_⟩
  rw [hAllEq L, hδ0, mul_zero]

/-- **Discrete `E_8` Gleason Theorem (85-frame witness forcing Born's rule):**
every real frame function `f : Fin 120 -> R` summing to `1` on the `85` certified orthonormal
`8`-frames `gleasonFrames85` is uniquely represented as `f L = eLine L . (M *v eLine L)`
for a symmetric `8 x 8` matrix `M` with `Matrix.trace M = 1`. -/
theorem E8_discrete_gleason (f : Fin 120 → ℝ) :
    (∀ r : Fin 85, ∑ k : Fin 8, f (gleasonFrames85 r k) = 1) ↔
    ∃! M : Matrix (Fin 8) (Fin 8) ℝ, Mᵀ = M ∧ Matrix.trace M = 1 ∧ ∀ L : Fin 120, f L = bornWeight M L := by
  constructor
  · intro hf
    let M := gleasonMatrixOf f
    let h : Fin 120 → ℝ := fun L => f L - bornWeight M L
    let δ : ℝ := 1 - Matrix.trace M
    have hpiv : ∀ a : Fin 36, h (piv36 a) = 0 := fun a => by
      dsimp [h]
      rw [bornWeight_gleasonMatrixOf_piv f a, sub_self]
    have hframes : ∀ r : Fin 85, ∑ k : Fin 8, h (gleasonFrames85 r k) = δ := fun r => by
      dsimp [h, δ]
      rw [Finset.sum_sub_distrib, hf r, bornWeight_frame_sum M _ (gleasonFrames85_valid r)]
    obtain ⟨hδ0, h0⟩ := gleason_triangular_vanishing h δ hpiv hframes
    have hTr : Matrix.trace M = 1 := by linarith
    have hfM : ∀ L : Fin 120, f L = bornWeight M L := fun L => sub_eq_zero.mp (h0 L)
    refine ⟨M, ⟨gleasonMatrixOf_symm f, hTr, hfM⟩, ?_⟩
    rintro M' ⟨hM's, _, hM'f⟩
    have hM'eq : M' = symMatOf36 (sym36OfMat M') := (symMatOf36_sym36OfMat hM's).symm
    rw [hM'eq]
    dsimp [M, gleasonMatrixOf]
    congr 1
    ext b0
    let m' := sym36OfMat M'
    have hpivM' : ∀ a : Fin 36, ∑ b : Fin 36, (ofMat36 B_Z_rows a b : ℝ) * m' b = 8 * f (piv36 a) := by
      intro a
      have hfa := hM'f (piv36 a)
      rw [hM'eq, bornWeight_eq_wire, symMatOf36_quad] at hfa
      simp_rw [sym2VecR_wireRoot120, ← ofMat36_B_Z] at hfa
      linarith
    have hmul : ∑ a : Fin 36, (ofMat36 B_inv_Z_rows b0 a : ℝ) *
        (∑ b : Fin 36, (ofMat36 B_Z_rows a b : ℝ) * m' b) = 48 * m' b0 := by
      calc ∑ a : Fin 36, (ofMat36 B_inv_Z_rows b0 a : ℝ) *
            (∑ b : Fin 36, (ofMat36 B_Z_rows a b : ℝ) * m' b)
          = ∑ b : Fin 36, (∑ a : Fin 36, (ofMat36 B_inv_Z_rows b0 a : ℝ) *
              (ofMat36 B_Z_rows a b : ℝ)) * m' b := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ b : Fin 36, (if b0 = b then (48 : ℝ) else 0) * m' b := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hm := congrFun (congrFun B_inv_Z_mul_B_Z b0) b
              simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hm
              have hcast : (∑ a : Fin 36, (ofMat36 B_inv_Z_rows b0 a : ℝ) * (ofMat36 B_Z_rows a b : ℝ)) =
                  ((∑ a : Fin 36, ofMat36 B_inv_Z_rows b0 a * ofMat36 B_Z_rows a b : ℤ) : ℝ) := by
                push_cast; rfl
              rw [hcast, hm]
              by_cases hEq : b0 = b <;> simp [hEq]
        _ = 48 * m' b0 := by
              rw [Finset.sum_eq_single b0]
              · simp
              · intro b _ hb; simp [Ne.symm hb]
              · intro hb; exact (hb (Finset.mem_univ b0)).elim
    have hmul2 : ∑ a : Fin 36, (ofMat36 B_inv_Z_rows b0 a : ℝ) * (8 * f (piv36 a)) = 48 * m' b0 := by
      simpa only [hpivM'] using hmul
    have hmul3 : (8 : ℝ) * ∑ a : Fin 36, (ofMat36 B_inv_Z_rows b0 a : ℝ) * f (piv36 a) = 48 * m' b0 := by
      rw [Finset.mul_sum]
      simpa only [mul_assoc, mul_left_comm] using hmul2
    linarith
  · rintro ⟨M, ⟨_, hTr, hfM⟩, _⟩ r
    simp_rw [hfM]
    rw [bornWeight_frame_sum M _ (gleasonFrames85_valid r), hTr]

/-- Universal version over ALL orthonormal `8`-frames `IsE8OrthoFrame` of `E_8`. -/
theorem E8_discrete_gleason_allFrames (f : Fin 120 → ℝ) :
    (∀ F : Fin 8 → Fin 120, IsE8OrthoFrame F → ∑ k : Fin 8, f (F k) = 1) ↔
    ∃! M : Matrix (Fin 8) (Fin 8) ℝ, Mᵀ = M ∧ Matrix.trace M = 1 ∧ ∀ L : Fin 120, f L = bornWeight M L := by
  constructor
  · intro hf
    exact (E8_discrete_gleason f).mp fun r => hf _ (gleasonFrames85_valid r)
  · rintro ⟨M, ⟨_, hTr, hfM⟩, _⟩ F hF
    simp_rw [hfM]
    rw [bornWeight_frame_sum M F hF, hTr]

/-- Linear map evaluating `f : Fin 120 -> R` on the `85` witness frames `gleasonFrames85`. -/
def frameEval85 : (Fin 120 → ℝ) →ₗ[ℝ] (Fin 85 → ℝ) where
  toFun f r := ∑ k : Fin 8, f (gleasonFrames85 r k)
  map_add' f g := by ext r; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext r; simp [Finset.mul_sum]

/-- Linear map evaluating symmetric matrices `m : Fin 36 -> R` on the `120` `E_8` root lines. -/
noncomputable def sym2Eval120 : (Fin 36 → ℝ) →ₗ[ℝ] (Fin 120 → ℝ) where
  toFun m L := bornWeight (symMatOf36 m) L
  map_add' m₁ m₂ := by
    ext L
    simp only [bornWeight_eq_wire, symMatOf36_quad, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c m := by
    ext L
    simp only [bornWeight_eq_wire, symMatOf36_quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      RingHom.id_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

private noncomputable def frameBuildH (b : Fin 85 → ℝ) : ℕ → Fin 120 → ℝ
  | 0 => fun _ => 0
  | s + 1 =>
      let prev := frameBuildH b s
      if hs : s < 84 then
        let fr := gleasonFrames85List.getD s []
        let lnew := propLines84List.getD s 0
        let knownSum := ((fr.filter (fun y => y != lnew)).map
          (fun y => prev ⟨y % 120, Nat.mod_lt _ (by decide)⟩)).sum
        fun L => if L.1 = lnew then b ⟨s, by omega⟩ - knownSum else prev L
      else prev

/-- **Exact Rational/Real Ranks & Nullity (`85 / 120`, `nullity = 35`, `36`-dim `Sym^2` span):**
- `h` lies in `ker frameEval85` iff `∃! M, Mᵀ = M ∧ Matrix.trace M = 0 ∧ ∀ L, h L = bornWeight M L`;
- `frameEval85` is surjective (`Module.finrank ℝ (LinearMap.range frameEval85) = 85`,
  `Module.finrank ℝ (LinearMap.ker frameEval85) = 35`);
- `sym2Eval120` is injective (`Module.finrank ℝ (LinearMap.range sym2Eval120) = 36`). -/
theorem E8_discrete_gleason_nullity35_and_ranks :
    (∀ h : Fin 120 → ℝ, (∀ r : Fin 85, ∑ k : Fin 8, h (gleasonFrames85 r k) = 0) ↔
      ∃! M : Matrix (Fin 8) (Fin 8) ℝ, Mᵀ = M ∧ Matrix.trace M = 0 ∧ ∀ L : Fin 120, h L = bornWeight M L) ∧
    Function.Surjective frameEval85 ∧
    Module.finrank ℝ (LinearMap.range frameEval85) = 85 ∧
    Module.finrank ℝ (LinearMap.ker frameEval85) = 35 ∧
    Function.Injective sym2Eval120 ∧
    Module.finrank ℝ (LinearMap.range sym2Eval120) = 36 := by
  have hhom : ∀ h : Fin 120 → ℝ, (∀ r : Fin 85, ∑ k : Fin 8, h (gleasonFrames85 r k) = 0) ↔
      ∃! M : Matrix (Fin 8) (Fin 8) ℝ, Mᵀ = M ∧ Matrix.trace M = 0 ∧ ∀ L : Fin 120, h L = bornWeight M L := by
    intro h
    constructor
    · intro hh
      let f : Fin 120 → ℝ := fun L => h L + 1 / 8
      have hf : ∀ r : Fin 85, ∑ k : Fin 8, f (gleasonFrames85 r k) = 1 := fun r => by
        dsimp [f]
        rw [Finset.sum_add_distrib, hh r, zero_add]
        simp
      obtain ⟨M, ⟨hMs, hMtr, hfM⟩, huniq⟩ := (E8_discrete_gleason f).mp hf
      let M₀ : Matrix (Fin 8) (Fin 8) ℝ := M - (1 / 8 : ℝ) • 1
      have hM₀s : M₀ᵀ = M₀ := by simp [M₀, hMs]
      have hM₀tr : Matrix.trace M₀ = 0 := by
        simp [M₀, hMtr, Matrix.trace_one]
      have hhM₀ : ∀ L : Fin 120, h L = bornWeight M₀ L := fun L => by
        have hb1 : bornWeight ((1 / 8 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) L = 1 / 8 := by
          unfold bornWeight
          rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, eLine_unit, mul_one]
        have hfL := hfM L
        dsimp [f, M₀, bornWeight] at hfL ⊢
        simp only [Matrix.sub_mulVec, dotProduct_sub]
        have h1 : eLine L ⬝ᵥ (((1 / 8 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *ᵥ eLine L) = 1 / 8 := hb1
        linarith
      refine ⟨M₀, ⟨hM₀s, hM₀tr, hhM₀⟩, ?_⟩
      rintro M' ⟨hM's, hM'tr, hM'h⟩
      have heq : M' + (1 / 8 : ℝ) • 1 = M := by
        apply huniq (M' + (1 / 8 : ℝ) • 1)
        refine ⟨by simp [hM's], by simp [hM'tr, Matrix.trace_one], fun L => ?_⟩
        have hb1 : eLine L ⬝ᵥ (((1 / 8 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *ᵥ eLine L) = 1 / 8 := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, eLine_unit, mul_one]
        have hL' := hM'h L
        dsimp [bornWeight] at hL'
        dsimp [f]
        simp only [bornWeight, Matrix.add_mulVec, dotProduct_add]
        linarith
      calc M' = (M' + (1 / 8 : ℝ) • 1) - (1 / 8 : ℝ) • 1 := by abel
        _ = M - (1 / 8 : ℝ) • 1 := by rw [heq]
    · rintro ⟨M, ⟨_, hTr, hhM⟩, _⟩ r
      simp_rw [hhM]
      rw [bornWeight_frame_sum M _ (gleasonFrames85_valid r), hTr]
  have hsurj : Function.Surjective frameEval85 := by
    intro b
    have hc := propCertOk_true
    unfold propCertOk at hc
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpiv36Len, hpropLen⟩, hglLen⟩, hcLen⟩, hpivZero⟩, hpropLt⟩, hfrProps⟩, hSteps⟩, hCov⟩, hFr84⟩ := hc
    have hbuild_piv : ∀ (s : ℕ) (p : ℕ), p ∈ piv36List → ∀ (hplt : p < 120),
        frameBuildH b s ⟨p, hplt⟩ = 0 := by
      intro s
      induction s with
      | zero => intro _ _ _; rfl
      | succ s ih =>
          intro p hp hplt
          dsimp only [frameBuildH]
          split_ifs with hs
          · dsimp only
            split_ifs with hpeq
            · have hst := hSteps s hs
              unfold propStepOk at hst
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hst
              have hnotm := List.contains_iff_mem.mpr
                (List.mem_append_left (List.take s propLines84List) (hpeq ▸ hp))
              exact absurd (hst.1.1.2.symm.trans hnotm) Bool.false_ne_true
            · exact ih p hp hplt
          · exact ih p hp hplt
    have hbuild_stable : ∀ (s t : ℕ), s ≤ t → ∀ k < s, k < 84 →
        let lk := propLines84List.getD k 0
        ∃ hlk : lk < 120, frameBuildH b t ⟨lk, hlk⟩ = frameBuildH b s ⟨lk, hlk⟩ := by
      intro s t hst k hks hk84
      have hlk_mem : propLines84List.getD k 0 ∈ propLines84List := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hpropLen]; exact hk84)]
        exact List.getElem_mem _
      have hlk_lt : propLines84List.getD k 0 < 120 := decide_eq_true_eq.mp (hpropLt _ hlk_mem)
      refine ⟨hlk_lt, ?_⟩
      induction t, hst using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
          dsimp only [frameBuildH]
          split_ifs with hm84
          · dsimp only
            split_ifs with heq
            · have hm_st := hSteps m hm84
              unfold propStepOk at hm_st
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hm_st
              have hk_mem_take : propLines84List.getD k 0 ∈ propLines84List.take m := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hpropLen]; exact hk84)]
                have hkltm : k < min m propLines84List.length := by rw [hpropLen]; omega
                rw [List.mem_iff_getElem]
                exact ⟨k, by simpa using hkltm, by simp [List.getElem_take]⟩
              have hnotm := List.contains_iff_mem.mpr (List.mem_append_right piv36List (heq ▸ hk_mem_take))
              exact absurd (hm_st.1.1.2.symm.trans hnotm) Bool.false_ne_true
            · exact ih
          · exact ih
    let h₀ : Fin 120 → ℝ := frameBuildH b 84
    have h₀_frames : ∀ s : Fin 84, ∑ k : Fin 8, h₀ (gleasonFrames85 ⟨s.1, by omega⟩ k) = b ⟨s.1, by omega⟩ := by
      intro s
      have hs84 : s.1 < 84 := s.isLt
      have hst := hSteps s.1 hs84
      unfold propStepOk at hst
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true,
        Bool.or_eq_true] at hst
      obtain ⟨⟨⟨hcnt1, hnotmem⟩, hallknown⟩, _⟩ := hst
      set fr := gleasonFrames85List.getD s.1 []
      set lnew := propLines84List.getD s.1 0
      have hfrMem : fr ∈ gleasonFrames85List := by
        dsimp only [fr]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hglLen]; omega)]
        exact List.getElem_mem _
      obtain ⟨hfrLen, hfrLt⟩ := hfrProps fr hfrMem
      let fh₀ : ℕ → ℝ := fun y => h₀ ⟨y % 120, Nat.mod_lt _ (by decide)⟩
      let fbs : ℕ → ℝ := fun y => frameBuildH b (s.1 + 1) ⟨y % 120, Nat.mod_lt _ (by decide)⟩
      have hlnew_mem : lnew ∈ propLines84List := by
        dsimp only [lnew]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hpropLen]; exact hs84)]
        exact List.getElem_mem _
      have hlnew_lt : lnew < 120 := decide_eq_true_eq.mp (hpropLt _ hlnew_mem)
      have hsum_eq : ∑ k : Fin 8, h₀ (gleasonFrames85 ⟨s.1, by omega⟩ k) = (fr.map fh₀).sum := by
        rw [sum_fin_getD fh₀ 8 fr hfrLen]
        rfl
      rw [hsum_eq, list_sum_map_eq_count_one fh₀ lnew fr hcnt1]
      have hlnew_eq : fh₀ lnew = fbs lnew := by
        dsimp [fh₀, fbs, h₀]
        obtain ⟨hlk, hst_eq⟩ := hbuild_stable (s.1 + 1) 84 (by omega) s.1 (Nat.lt_succ_self _) hs84
        have hltm : lnew % 120 = lnew := Nat.mod_eq_of_lt hlnew_lt
        have hfin : (⟨lnew % 120, Nat.mod_lt _ (by decide)⟩ : Fin 120) = ⟨lnew, hlk⟩ := Fin.ext hltm
        rw [hfin]
        exact hst_eq
      have hfilt_eq : ((fr.filter (fun y => y != lnew)).map fh₀).sum =
          ((fr.filter (fun y => y != lnew)).map (fun y => frameBuildH b s.1 ⟨y % 120, Nat.mod_lt _ (by decide)⟩)).sum := by
        congr 1
        refine List.map_congr_left fun y hy => ?_
        simp only [List.mem_filter, bne_iff_ne] at hy
        rcases hallknown y hy.1 with hyeq | hmemk
        · exact absurd hyeq hy.2
        · have hylt : y < 120 := decide_eq_true_eq.mp (hfrLt y hy.1)
          rw [List.contains_iff_mem, List.mem_append] at hmemk
          rcases hmemk with hp | ht
          · dsimp [fh₀, h₀]
            have hfin : (⟨y % 120, Nat.mod_lt _ (by decide)⟩ : Fin 120) = ⟨y, hylt⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hylt)
            rw [hfin, hbuild_piv 84 y hp hylt, hbuild_piv s.1 y hp hylt]
          · obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem ht
            have hk_lt : k < s.1 := lt_of_lt_of_le (by simpa using hk) (min_le_left _ _)
            have hyk : propLines84List.getD k 0 = y := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hpropLen]; omega)]
              simpa [List.getElem_take] using hgetk
            obtain ⟨hlk1, hst1⟩ := hbuild_stable s.1 84 (by omega) k hk_lt (by omega)
            have hfin : (⟨y % 120, Nat.mod_lt _ (by decide)⟩ : Fin 120) = ⟨propLines84List.getD k 0, hlk1⟩ :=
              Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt hylt, hyk])
            dsimp [fh₀, h₀]
            rw [hfin]
            exact hst1
      have hfbs_val : fbs lnew = b ⟨s.1, by omega⟩ -
          ((fr.filter (fun y => y != lnew)).map (fun y => frameBuildH b s.1 ⟨y % 120, Nat.mod_lt _ (by decide)⟩)).sum := by
        dsimp only [fbs, frameBuildH]
        rw [dite_eq_left hs84]
        dsimp only
        have hltm : lnew % 120 = lnew := Nat.mod_eq_of_lt hlnew_lt
        exact ite_eq_left hltm
      rw [hlnew_eq, hfbs_val, hfilt_eq]
      ring
    let z : Fin 120 → ℝ := fun L => (1 / 8 : ℝ) - (cLine120List.getD L.1 0 : ℝ)
    have hz_eval : ∀ r : Fin 85, frameEval85 z r = if r.1 < 84 then 0 else 3 := by
      intro r
      dsimp [frameEval85, z]
      rw [Finset.sum_sub_distrib]
      have hconst : ∑ _k : Fin 8, (1 / 8 : ℝ) = 1 := by simp
      rw [hconst]
      set fr := gleasonFrames85List.getD r.1 []
      have hfrMem : fr ∈ gleasonFrames85List := by
        dsimp only [fr]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hglLen]; exact r.isLt)]
        exact List.getElem_mem _
      obtain ⟨hfrLen, hfrLt⟩ := hfrProps fr hfrMem
      have hcsum : (∑ k : Fin 8, (cLine120List.getD (gleasonFrames85 r k).1 0 : ℝ)) =
          ((fr.map fun x => cLine120List.getD x 0).sum : ℝ) := by
        rw [Int.cast_list_sum, List.map_map,
          sum_fin_getD (Int.cast ∘ fun x => cLine120List.getD x 0) 8 fr hfrLen]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hklt : fr.getD k.1 0 < 120 := decide_eq_true_eq.mp (hfrLt _ (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hfrLen]; exact k.isLt)]
          exact List.getElem_mem _))
        dsimp only [gleasonFrames85, fr, Function.comp_def]
        rw [Nat.mod_eq_of_lt hklt]
      rw [hcsum]
      by_cases hr84 : r.1 < 84
      · rw [ite_eq_left hr84]
        have hst := hSteps r.1 hr84
        unfold propStepOk at hst
        simp only [Bool.and_eq_true, beq_iff_eq] at hst
        have h1 : (fr.map fun x => cLine120List.getD x 0).sum = 1 := by
          rw [← hst.2]
          exact congrArg List.sum (List.map_congr_left fun x hx =>
            (cLineTree_eq ⟨x, decide_eq_true_eq.mp (hfrLt x hx)⟩).symm)
        rw [h1]; norm_num
      · have hr84eq : r.1 = 84 := by omega
        rw [ite_eq_right hr84]
        have hm2 : (fr.map fun x => cLine120List.getD x 0).sum = -2 := by
          have hfr84 : fr = gleasonFrames85List.getD 84 [] := by simp [fr, hr84eq]
          rw [hfr84, ← hFr84]
          exact congrArg List.sum (List.map_congr_left fun x hx =>
            (cLineTree_eq ⟨x, decide_eq_true_eq.mp (hfrLt x (by simpa [hfr84] using hx))⟩).symm)
        rw [hm2]; norm_num
    let α : ℝ := (b 84 - frameEval85 h₀ 84) / 3
    refine ⟨h₀ + α • z, ?_⟩
    ext r
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz_eval r]
    by_cases hr84 : r.1 < 84
    · rw [ite_eq_left hr84, mul_zero, add_zero]
      exact h₀_frames ⟨r.1, hr84⟩
    · have hr84eq : r = 84 := Fin.ext (by omega)
      subst hr84eq
      rw [ite_eq_right (by omega : ¬ ((84 : Fin 85).1 < 84))]
      dsimp [α]
      ring
  have hrange85 : Module.finrank ℝ (LinearMap.range frameEval85) = 85 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have hker35 : Module.finrank ℝ (LinearMap.ker frameEval85) = 35 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker frameEval85
    rw [hrange85, Module.finrank_fin_fun] at hrk
    omega
  have hinj36 : Function.Injective sym2Eval120 := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    have hm1 : symMatOf36 m = symMatOf36 0 := by
      have hm_eq : ∀ L : Fin 120, (0 : Fin 120 → ℝ) L = bornWeight (symMatOf36 m) L := fun L => by
        simpa [sym2Eval120] using (congrFun hm L).symm
      have h0_eq : ∀ L : Fin 120, (0 : Fin 120 → ℝ) L = bornWeight (symMatOf36 0) L := fun L => by
        simp [bornWeight, symMatOf36]
      have hz : ∀ r : Fin 85, ∑ k : Fin 8, (0 : Fin 120 → ℝ) (gleasonFrames85 r k) = 0 := by
        intro r; simp
      obtain ⟨_, _, huniq⟩ := (hhom 0).mp hz
      have h1 := huniq (symMatOf36 m) ⟨symMatOf36_symm m, by
        have hfr0 := bornWeight_frame_sum (symMatOf36 m) _ (gleasonFrames85_valid 0)
        simpa [← hm_eq] using hfr0.symm, hm_eq⟩
      have h2 := huniq (symMatOf36 0) ⟨symMatOf36_symm 0, by simp [symMatOf36], h0_eq⟩
      exact h1.trans h2.symm
    have hm2 := congrArg sym36OfMat hm1
    rwa [sym36OfMat_symMatOf36, sym36OfMat_symMatOf36] at hm2
  have hrange36 : Module.finrank ℝ (LinearMap.range sym2Eval120) = 36 := by
    rw [LinearMap.finrank_range_of_inj hinj36, Module.finrank_fin_fun]
  exact ⟨hhom, hsurj, hrange85, hker35, hinj36, hrange36⟩

/-! ## §3 Finite Kochen-Specker No-Go (`11` Frames), `D_8` Colorability, `M_sharp`, and `-1/4` Bound (`CRY-096`) -/

/-- `11`-frame parity Kochen-Specker subset inside `gleasonFrames85` (`39` distinct lines: `34` of multiplicity `2`, `5` of multiplicity `4`; all even). -/
def ks11IndicesList : List ℕ := [1, 3, 6, 17, 18, 32, 35, 43, 51, 52, 84]

def ks11 (i : Fin 11) : Fin 85 :=
  ⟨ks11IndicesList.getD i.1 0 % 85, Nat.mod_lt _ (by decide)⟩

def allKSEntries : List (Fin 120) :=
  (List.finRange 11).flatMap fun i =>
    (List.finRange 8).map fun k => gleasonFrames85 (ks11 i) k

private theorem ks11_even_counts :
    ∀ L : Fin 120, allKSEntries.count L % 2 = 0 := by
  decide +kernel

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (f : α → List β) :
    ∀ (xs : List α), (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum
  | [] => by simp
  | x :: xs => by simp [list_sum_flatMap f xs]

private lemma list_sum_map_nat_eq_count {α : Type*} [Fintype α] [DecidableEq α] (g : α → ℕ) :
    ∀ (xs : List α), (xs.map g).sum = ∑ L : α, xs.count L * g L
  | [] => by simp
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons, list_sum_map_nat_eq_count g xs]
      have hcnt : ∀ L : α, (x :: xs).count L * g L =
          (if L = x then g x else 0) + xs.count L * g L := by
        intro L
        by_cases hLx : L = x
        · subst hLx; simp [List.count_cons_self, add_mul, add_comm]
        · simp [List.count_cons_of_ne (Ne.symm hLx), hLx]
      simp_rw [hcnt, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single x]
      · simp
      · intro L _ hLx; simp [hLx]
      · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- **Finite Kochen-Specker Theorem (`E_8` `120` root lines, `11`-frame parity witness inside `gleasonFrames85`):**
no `Bool` (`0/1`) non-contextual coloring can assign exactly one `true` per frame across `gleasonFrames85`
(and hence none across all `IsE8OrthoFrame`s). -/
theorem E8_kochen_specker_no_coloring :
    (¬ ∃ c : Fin 120 → Bool,
      ∀ r : Fin 85, (Finset.univ.filter fun k : Fin 8 => c (gleasonFrames85 r k)).card = 1) ∧
    (¬ ∃ c : Fin 120 → Bool,
      ∀ F : Fin 8 → Fin 120, IsE8OrthoFrame F →
        (Finset.univ.filter fun k : Fin 8 => c (F k)).card = 1) := by
  have h1 : ¬ ∃ c : Fin 120 → Bool,
      ∀ r : Fin 85, (Finset.univ.filter fun k : Fin 8 => c (gleasonFrames85 r k)).card = 1 := by
    rintro ⟨c, hc⟩
    let g : Fin 120 → ℕ := fun L => if c L then 1 else 0
    have h11 : (allKSEntries.map g).sum = 11 := by
      have hflat : (allKSEntries.map g).sum =
          ∑ i : Fin 11, ∑ k : Fin 8, g (gleasonFrames85 (ks11 i) k) := by
        unfold allKSEntries
        rw [List.map_flatMap, list_sum_flatMap, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [List.map_map, Function.comp_def, ← Fin.sum_univ_def]
      rw [hflat]
      have hrow : ∀ i : Fin 11, ∑ k : Fin 8, g (gleasonFrames85 (ks11 i) k) = 1 := fun i => by
        dsimp only [g]
        rw [← Finset.card_filter]
        exact hc (ks11 i)
      simp_rw [hrow]
      simp
    have heven : (allKSEntries.map g).sum % 2 = 0 := by
      rw [list_sum_map_nat_eq_count g allKSEntries]
      have hmod : ∀ L : Fin 120, (allKSEntries.count L * g L) % 2 = 0 := fun L => by
        rw [Nat.mul_mod, ks11_even_counts L, zero_mul, Nat.zero_mod]
      have hsum_mod : ∀ (S : Finset (Fin 120)) (f : Fin 120 → ℕ),
          (∀ x ∈ S, f x % 2 = 0) → (∑ x ∈ S, f x) % 2 = 0 := by
        intro S f hf
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Nat.add_mod, hf a (Finset.mem_insert_self a s),
              ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]
      exact hsum_mod Finset.univ _ fun L _ => hmod L
    omega
  refine ⟨h1, fun ⟨c, hc⟩ => h1 ⟨c, fun r => hc _ (gleasonFrames85_valid r)⟩⟩

/-- Predicate isolating the `56` `D_8`-type lines (`all even` doubled wire entries) among the `120` `E_8` lines. -/
@[reducible] def IsD8Line (L : Fin 120) : Prop :=
  ∀ i : Fin 8, wireRoot120 L i % 2 = 0

/-- Explicit `{0, 1}` coloring of the `D_8` subsystem (`true` on the `7` lines `±(2 e_0 + 2 e_j)`). -/
def d8Color (L : Fin 120) : Bool :=
  decide (IsD8Line L ∧ wireRoot120 L 0 ≠ 0 ∧ (∑ i : Fin 8, wireRoot120 L i).natAbs = 4)

private theorem d8_line_wire_shape :
    ∀ L : Fin 120, IsD8Line L →
      (wireRoot120 L 0 = 0 ∨ wireRoot120 L 0 = 2 ∨ wireRoot120 L 0 = -2) ∧
      (wireRoot120 L 0 ≠ 0 →
        (∃ j : Fin 8, j ≠ 0 ∧
          (∀ i : Fin 8, i ≠ 0 → i ≠ j → wireRoot120 L i = 0) ∧
          (wireRoot120 L j = wireRoot120 L 0 ∨ wireRoot120 L j = -wireRoot120 L 0) ∧
          (d8Color L = true ↔ wireRoot120 L j = wireRoot120 L 0))) := by
  decide +kernel

/-- **Spinor Roots Are Essential (`D_8` is `{0, 1}`-colorable):**
every orthonormal `8`-frame `F` built purely from `D_8` lines receives exact count `1` under `d8Color`. -/
theorem D8_56_lines_colorable (F : Fin 8 → Fin 120) (hD8 : ∀ k : Fin 8, IsD8Line (F k))
    (hF : IsE8OrthoFrame F) :
    (Finset.univ.filter fun k : Fin 8 => d8Color (F k) = true).card = 1 := by
  have hsum0 : ∑ k : Fin 8, (wireRoot120 (F k) 0) ^ 2 = 8 := by
    let E : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun a i => eLine (F a) i
    have hE1 : E * Eᵀ = 1 := by
      ext a b
      simp only [Matrix.mul_apply, E, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
      exact hF a b
    have hE2 : Eᵀ * E = 1 := mul_eq_one_comm.mp hE1
    have hE20 := congrFun (congrFun hE2 0) 0
    simp only [Matrix.mul_apply, E, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      ite_true] at hE20
    have hterm : ∀ k : Fin 8, eLine (F k) 0 * eLine (F k) 0 =
        ((wireRoot120 (F k) 0) ^ 2 : ℝ) / 8 := fun k => by
      unfold eLine
      simp only [Pi.smul_apply, smul_eq_mul, intToReal]
      have hsq : (Real.sqrt 8) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
      have hsne : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsne]
      rw [hsq]
      ring
    simp_rw [hterm, ← Finset.sum_div] at hE20
    have h8 : (∑ k : Fin 8, ((wireRoot120 (F k) 0 : ℝ) ^ 2)) = 8 := by linarith
    have hZ : ((∑ k : Fin 8, (wireRoot120 (F k) 0) ^ 2 : ℤ) : ℝ) = (8 : ℤ) := by
      push_cast; exact h8
    exact Int.cast_injective hZ
  let S := Finset.univ.filter fun k : Fin 8 => wireRoot120 (F k) 0 ≠ 0
  have hScard : S.card = 2 := by
    have h4 : ∑ k ∈ S, (4 : ℤ) = 8 := by
      calc ∑ k ∈ S, (4 : ℤ)
          = ∑ k ∈ S, (wireRoot120 (F k) 0) ^ 2 := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hne : wireRoot120 (F k) 0 ≠ 0 := (Finset.mem_filter.mp hk).2
              rcases (d8_line_wire_shape (F k) (hD8 k)).1 with h0 | h2 | hn2
              · exact absurd h0 hne
              · rw [h2]; norm_num
              · rw [hn2]; norm_num
        _ = ∑ k : Fin 8, (wireRoot120 (F k) 0) ^ 2 := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => wireRoot120 (F k) 0 ≠ 0)]
              have hz : ∑ k ∈ Finset.univ.filter (fun k : Fin 8 => ¬ wireRoot120 (F k) 0 ≠ 0),
                  (wireRoot120 (F k) 0) ^ 2 = 0 :=
                Finset.sum_eq_zero fun k hk => by
                  have h0 : wireRoot120 (F k) 0 = 0 := not_not.mp (Finset.mem_filter.mp hk).2
                  simp [h0]
              rw [hz, add_zero]
        _ = 8 := hsum0
    simp only [Finset.sum_const, nsmul_eq_mul] at h4
    omega
  obtain ⟨k₁, k₂, hk12, hSeq⟩ := Finset.card_eq_two.mp hScard
  have hk1_mem : k₁ ∈ S := by rw [hSeq]; simp
  have hk2_mem : k₂ ∈ S := by rw [hSeq]; simp
  have hk1_ne0 : wireRoot120 (F k₁) 0 ≠ 0 := (Finset.mem_filter.mp hk1_mem).2
  have hk2_ne0 : wireRoot120 (F k₂) 0 ≠ 0 := (Finset.mem_filter.mp hk2_mem).2
  obtain ⟨j₁, hj1_0, hj1_supp, hj1_sgn, hj1_col⟩ := (d8_line_wire_shape (F k₁) (hD8 k₁)).2 hk1_ne0
  obtain ⟨j₂, hj2_0, hj2_supp, hj2_sgn, hj2_col⟩ := (d8_line_wire_shape (F k₂) (hD8 k₂)).2 hk2_ne0
  have hdot0 : wireRoot120 (F k₁) ⬝ᵥ wireRoot120 (F k₂) = 0 := by
    have he := hF k₁ k₂
    rw [ite_eq_right hk12, eLine_dot_eq] at he
    have hp : pair8 (posRoot120 (F k₁)) (posRoot120 (F k₂)) = 0 :=
      Int.cast_eq_zero.mp (by linarith : (pair8 (posRoot120 (F k₁)) (posRoot120 (F k₂)) : ℝ) = 0)
    rw [wireRoot120_dot_eq, hp, mul_zero]
  have hj12 : j₁ = j₂ := by
    by_contra hjne
    have hdot_eval : wireRoot120 (F k₁) ⬝ᵥ wireRoot120 (F k₂) =
        wireRoot120 (F k₁) 0 * wireRoot120 (F k₂) 0 := by
      unfold dotProduct
      rw [Finset.sum_eq_single 0]
      · intro i _ hi0
        by_cases hij1 : i = j₁
        · rw [hij1, hj2_supp j₁ hj1_0 hjne, mul_zero]
        · rw [hj1_supp i hi0 hij1, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ 0)).elim
    rw [hdot_eval] at hdot0
    rcases mul_eq_zero.mp hdot0 with h1 | h2
    · exact hk1_ne0 h1
    · exact hk2_ne0 h2
  subst hj12
  have hdot_eval : wireRoot120 (F k₁) ⬝ᵥ wireRoot120 (F k₂) =
      wireRoot120 (F k₁) 0 * wireRoot120 (F k₂) 0 +
      wireRoot120 (F k₁) j₁ * wireRoot120 (F k₂) j₁ := by
    unfold dotProduct
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 8))]
    rw [← Finset.add_sum_erase (Finset.univ.erase 0) _ (Finset.mem_erase.mpr ⟨hj1_0, Finset.mem_univ j₁⟩)]
    have hz : ∑ x ∈ (Finset.univ.erase 0).erase j₁, wireRoot120 (F k₁) x * wireRoot120 (F k₂) x = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hi1 : i ≠ j₁ := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [hj1_supp i hi0 hi1, zero_mul]
    rw [hz, add_zero]
  rw [hdot_eval] at hdot0
  have hcol_xor : (d8Color (F k₁) = true ∧ d8Color (F k₂) = false) ∨
      (d8Color (F k₁) = false ∧ d8Color (F k₂) = true) := by
    rcases hj1_sgn with h1p | h1m <;> rcases hj2_sgn with h2p | h2m
    · exfalso
      rw [h1p, h2p] at hdot0
      have hmul : 2 * (wireRoot120 (F k₁) 0 * wireRoot120 (F k₂) 0) = 0 := by linarith
      rcases mul_eq_zero.mp (by linarith : wireRoot120 (F k₁) 0 * wireRoot120 (F k₂) 0 = 0) with h | h
      · exact hk1_ne0 h
      · exact hk2_ne0 h
    · refine Or.inl ⟨hj1_col.mpr h1p, ?_⟩
      cases hc2 : d8Color (F k₂)
      · rfl
      · exfalso
        have h2p := hj2_col.mp hc2
        rw [h2p] at h2m
        exact hk2_ne0 (by linarith)
    · refine Or.inr ⟨?_, hj2_col.mpr h2p⟩
      cases hc1 : d8Color (F k₁)
      · rfl
      · exfalso
        have h1p := hj1_col.mp hc1
        rw [h1p] at h1m
        exact hk1_ne0 (by linarith)
    · exfalso
      rw [h1m, h2m] at hdot0
      rcases mul_eq_zero.mp (by linarith : wireRoot120 (F k₁) 0 * wireRoot120 (F k₂) 0 = 0) with h | h
      · exact hk1_ne0 h
      · exact hk2_ne0 h
  have hnotS_false : ∀ k : Fin 8, k ∉ S → d8Color (F k) = false := by
    intro k hk
    have hk0 : wireRoot120 (F k) 0 = 0 := not_not.mp fun hne => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
    simp [d8Color, hk0]
  rcases hcol_xor with ⟨ht, hf⟩ | ⟨hf, ht⟩
  · have hfilt : (Finset.univ.filter fun k : Fin 8 => d8Color (F k) = true) = {k₁} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hk
        by_cases hkS : k ∈ S
        · rw [hSeq] at hkS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hkS
          rcases hkS with rfl | rfl
          · rfl
          · rw [hk] at hf; exact absurd hf (by decide)
        · have hff := hnotS_false k hkS
          rw [hk] at hff; exact absurd hff (by decide)
      · rintro rfl; exact ht
    rw [hfilt, Finset.card_singleton]
  · have hfilt : (Finset.univ.filter fun k : Fin 8 => d8Color (F k) = true) = {k₂} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hk
        by_cases hkS : k ∈ S
        · rw [hSeq] at hkS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hkS
          rcases hkS with rfl | rfl
          · rw [hk] at hf; exact absurd hf (by decide)
          · rfl
        · have hff := hnotS_false k hkS
          rw [hk] at hff; exact absurd hff (by decide)
      · rintro rfl; exact ht
    rw [hfilt, Finset.card_singleton]

/-- Honest finite-polytope indefinite diagonal matrix `diag(-1/6, 1/6, ..., 1/6)`. -/
noncomputable def M_indef : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.diagonal ![-1/6, 1/6, 1/6, 1/6, 1/6, 1/6, 1/6, 1/6]

/-- Sharper honest finite-polytope vertex `M_sharp` (`M_{6,6} = 1`, `M_{6,7} = M_{7,6} = -1/2`),
attaining `(1 - sqrt 2)/2 < -1/6` while remaining `>= 0` on all `120` `E_8` root lines. -/
noncomputable def M_sharp : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    if i = 6 ∧ j = 6 then 1
    else if (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) then -1 / 2
    else 0

private theorem M_indef_vals_ok :
    (List.finRange 120).all (fun L =>
      let w := wireRoot120 L
      let v := -(w 0)^2 + (w 1)^2 + (w 2)^2 + (w 3)^2 + (w 4)^2 + (w 5)^2 + (w 6)^2 + (w 7)^2
      decide (v = 0 ∨ v = 6 ∨ v = 8)) = true := by
  decide +kernel

private theorem M_sharp_vals_ok :
    (List.finRange 120).all (fun L =>
      let w := wireRoot120 L
      let v := (w 6)^2 - w 6 * w 7
      decide (v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 8)) = true := by
  decide +kernel

/-- **Honest Finite-Polytope Caveat (`M_indef` and `M_sharp`):**
positivity on the finite `120` root lines of `E_8` does NOT force `M` to be positive semidefinite
on all of `R^8`: both `M_indef` (explicit Rayleigh quotient `-1/6 < 0` on `e_0`) and the sharper
vertex `M_sharp` (explicit Rayleigh quotient `(1 - sqrt 2)/2 < -1/6` on `u_sharp`, without separately
formalizing spectral minimality over all unit vectors or the `-1/5` local minimum) are nonnegative
on all `120` `E_8` root lines and sum to `1` on all `IsE8OrthoFrame`s, yet are indefinite. -/
theorem E8_finite_polytope_indefinite_witness :
    (M_indefᵀ = M_indef ∧ Matrix.trace M_indef = 1 ∧
      (∀ F : Fin 8 → Fin 120, IsE8OrthoFrame F → ∑ k : Fin 8, bornWeight M_indef (F k) = 1) ∧
      (∀ L : Fin 120, bornWeight M_indef L = 0 ∨ bornWeight M_indef L = 1 / 8 ∨ bornWeight M_indef L = 1 / 6) ∧
      (∀ L : Fin 120, 0 ≤ bornWeight M_indef L) ∧
      ((Pi.single 0 (1 : ℝ)) ⬝ᵥ (M_indef *ᵥ Pi.single 0 (1 : ℝ)) = -1 / 6 ∧ M_indef 0 0 < 0)) ∧
    (M_sharpᵀ = M_sharp ∧ Matrix.trace M_sharp = 1 ∧
      (∀ F : Fin 8 → Fin 120, IsE8OrthoFrame F → ∑ k : Fin 8, bornWeight M_sharp (F k) = 1) ∧
      (∀ L : Fin 120, bornWeight M_sharp L = 0 ∨ bornWeight M_sharp L = 1 / 4 ∨
        bornWeight M_sharp L = 1 / 2 ∨ bornWeight M_sharp L = 1) ∧
      (∀ L : Fin 120, 0 ≤ bornWeight M_sharp L) ∧
      let u : Fin 8 → ℝ := ![0, 0, 0, 0, 0, 0, 1, 1 + Real.sqrt 2]
      u ⬝ᵥ u ≠ 0 ∧ (u ⬝ᵥ (M_sharp *ᵥ u)) / (u ⬝ᵥ u) = (1 - Real.sqrt 2) / 2 ∧
      (1 - Real.sqrt 2) / 2 < -1 / 6) := by
  have hMi_sym : M_indefᵀ = M_indef := by simp [M_indef]
  have hMi_tr : Matrix.trace M_indef = 1 := by
    simp [M_indef, Matrix.trace, Matrix.diagonal, Fin.sum_univ_eight]
    norm_num
  have hMi_vals : ∀ L : Fin 120,
      bornWeight M_indef L = 0 ∨ bornWeight M_indef L = 1 / 8 ∨ bornWeight M_indef L = 1 / 6 := by
    intro L
    rw [bornWeight_eq_wire]
    have heval : intToReal (wireRoot120 L) ⬝ᵥ (M_indef *ᵥ intToReal (wireRoot120 L)) =
        ((-(wireRoot120 L 0)^2 + (wireRoot120 L 1)^2 + (wireRoot120 L 2)^2 + (wireRoot120 L 3)^2 +
          (wireRoot120 L 4)^2 + (wireRoot120 L 5)^2 + (wireRoot120 L 6)^2 + (wireRoot120 L 7)^2 : ℤ) : ℝ) / 6 := by
      simp [M_indef, dotProduct, Matrix.mulVec_diagonal, intToReal, Fin.sum_univ_eight]
      ring
    rw [heval]
    have hchk := decide_eq_true_eq.mp (List.all_eq_true.mp M_indef_vals_ok L (List.mem_finRange L))
    rcases hchk with hv | hv | hv <;> rw [hv] <;> [left; (right; left); (right; right)] <;> norm_num
  have hMi_nonneg : ∀ L : Fin 120, 0 ≤ bornWeight M_indef L := fun L => by
    rcases hMi_vals L with h | h | h <;> rw [h] <;> norm_num
  have hMi_neg : (Pi.single 0 (1 : ℝ)) ⬝ᵥ (M_indef *ᵥ Pi.single 0 (1 : ℝ)) = -1 / 6 ∧ M_indef 0 0 < 0 := by
    refine ⟨?_, ?_⟩
    · simp [M_indef, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_eight]
    · simp [M_indef]; norm_num
  have hMs_sym : M_sharpᵀ = M_sharp := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M_sharp]
  have hMs_tr : Matrix.trace M_sharp = 1 := by
    simp [M_sharp, Matrix.trace, Fin.sum_univ_eight]
  have hMs_vals : ∀ L : Fin 120,
      bornWeight M_sharp L = 0 ∨ bornWeight M_sharp L = 1 / 4 ∨
      bornWeight M_sharp L = 1 / 2 ∨ bornWeight M_sharp L = 1 := by
    intro L
    rw [bornWeight_eq_wire]
    have heval : intToReal (wireRoot120 L) ⬝ᵥ (M_sharp *ᵥ intToReal (wireRoot120 L)) =
        (((wireRoot120 L 6)^2 - wireRoot120 L 6 * wireRoot120 L 7 : ℤ) : ℝ) := by
      simp [M_sharp, dotProduct, Matrix.mulVec, intToReal, Fin.sum_univ_eight]
      ring
    rw [heval]
    have hchk := decide_eq_true_eq.mp (List.all_eq_true.mp M_sharp_vals_ok L (List.mem_finRange L))
    rcases hchk with hv | hv | hv | hv <;> rw [hv]
    · left; norm_num
    · right; left; norm_num
    · right; right; left; norm_num
    · right; right; right; norm_num
  have hMs_nonneg : ∀ L : Fin 120, 0 ≤ bornWeight M_sharp L := fun L => by
    rcases hMs_vals L with h | h | h | h <;> rw [h] <;> norm_num
  refine ⟨⟨hMi_sym, hMi_tr, fun F hF => by rw [bornWeight_frame_sum M_indef F hF, hMi_tr],
      hMi_vals, hMi_nonneg, hMi_neg⟩,
    ⟨hMs_sym, hMs_tr, fun F hF => by rw [bornWeight_frame_sum M_sharp F hF, hMs_tr],
      hMs_vals, hMs_nonneg, ?_⟩⟩
  dsimp only
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hu2 : (![0, 0, 0, 0, 0, 0, 1, 1 + Real.sqrt 2] : Fin 8 → ℝ) ⬝ᵥ
      ![0, 0, 0, 0, 0, 0, 1, 1 + Real.sqrt 2] = 4 + 2 * Real.sqrt 2 := by
    simp [dotProduct, Fin.sum_univ_eight]
    nlinarith [hsq2]
  have huM : (![0, 0, 0, 0, 0, 0, 1, 1 + Real.sqrt 2] : Fin 8 → ℝ) ⬝ᵥ
      (M_sharp *ᵥ ![0, 0, 0, 0, 0, 0, 1, 1 + Real.sqrt 2]) = -Real.sqrt 2 := by
    simp [M_sharp, dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
    ring
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hne : (4 + 2 * Real.sqrt 2 : ℝ) ≠ 0 := by linarith
  refine ⟨by rw [hu2]; exact hne, ?_, ?_⟩
  · rw [hu2, huM]
    field_simp [hne]
    nlinarith [hsq2]
  · have hgt : (4 : ℝ) / 3 < Real.sqrt 2 := by nlinarith [hsq2, hs2pos]
    linarith

/-! ## §4 `W(E_8)` / `MtWire` `p = 2` Uniqueness, `E_8` Spherical `7`-Design, and `-1/4` Polytope Bound (`CRY-096`) -/

/-- `4 * MtWire`: the `E_8` Coxeter turn `Turn.Mt` conjugated into orthonormal wire coordinates. -/
def MtWire4 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-3, -1, -1, -1, -1, -1, -1, 1;
     1, -1, 3, -1, -1, -1, -1, 1;
     1, -1, -1, 3, -1, -1, -1, 1;
     1, -1, -1, -1, 3, -1, -1, 1;
     1, -1, -1, -1, -1, 3, -1, 1;
     1, -1, -1, -1, -1, -1, 3, 1;
    -1, -3, 1, 1, 1, 1, 1, -1;
    -1, 1, 1, 1, 1, 1, 1, 3]

/-- Exact orthonormal `E_8` Coxeter turn in wire coordinates: `MtWire = (1 / 4) • MtWire4`. -/
noncomputable def MtWire : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 4 : ℝ) • MtWire4.map Int.cast

theorem MtWire4_conj_eq :
    nodeToTwoWire * Physics.Stack.Turn.Mt * twoWireToNode = MtWire4 := by
  decide

theorem MtWire4_ortho_Z :
    MtWire4ᵀ * MtWire4 = (16 : ℤ) • 1 ∧ MtWire4 * MtWire4ᵀ = (16 : ℤ) • 1 := by
  decide

theorem Turn_Mt_preserves_E8lit :
    Physics.Stack.Turn.Mtᵀ * E8lit * Physics.Stack.Turn.Mt = E8lit := by
  decide

private lemma real_rpow_lt_of_gt_one {a p q : ℝ} (ha : 1 < a) (hpq : p < q) : a ^ p < a ^ q := by
  have ha0 : 0 < a := by linarith
  rw [Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos ha0]
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hpq (Real.log_pos ha))

private lemma real_rpow_lt_of_lt_one {a p q : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hpq : p < q) :
    a ^ q < a ^ p := by
  rw [Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos ha0]
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hpq (Real.log_neg ha0 ha1))

/-- **`W(E_8)` / `MtWire` `L^2` Uniqueness & Node-Coordinate Contrast:**
- `MtWire` is orthogonal (`MtWireᵀ * MtWire = 1`, `MtWire * MtWireᵀ = 1`), satisfies
  `MtWire ^ 15 = -1` and `MtWire ^ 30 = 1` (by conjugacy to `Turn.Mt`), and maps `e_0` to
  `![-3/4, 1/4, 1/4, 1/4, 1/4, 1/4, -1/4, -1/4]`.
- For EVERY real `p > 0`, `∑ i, |(MtWire *ᵥ e_0) i| ^ p = ∑ i, |e_0 i| ^ p ↔ p = 2`
  (explicitly `5/2`, `1`, `17/32`, `11/32`, `23/128` at `p = 1, 2, 3, 4, 6`).
- In node coordinates, `Turn.Mt` preserves `E8lit` (`Mtᵀ * E8lit * Mt = E8lit`) yet breaks
  Euclidean `L^2` on `e_0` (`∑ i, (Mt_R *ᵥ e_0 i)^2 = 7 != 1`). -/
theorem MtWire_L2_unique :
    (MtWireᵀ * MtWire = 1 ∧ MtWire * MtWireᵀ = 1) ∧
    (MtWire ^ 15 = -1 ∧ MtWire ^ 30 = 1) ∧
    (MtWire *ᵥ (Pi.single 0 (1 : ℝ)) = ![-3/4, 1/4, 1/4, 1/4, 1/4, 1/4, -1/4, -1/4]) ∧
    (∀ p : ℝ, 0 < p →
      ((∑ i : Fin 8, |(MtWire *ᵥ (Pi.single 0 (1 : ℝ))) i| ^ p =
        ∑ i : Fin 8, |(Pi.single 0 (1 : ℝ)) i| ^ p) ↔ p = 2)) ∧
    ((∑ i : Fin 8, |(MtWire *ᵥ (Pi.single 0 (1 : ℝ))) i| ^ (1 : ℕ) = 5 / 2) ∧
     (∑ i : Fin 8, |(MtWire *ᵥ (Pi.single 0 (1 : ℝ))) i| ^ (2 : ℕ) = 1) ∧
     (∑ i : Fin 8, |(MtWire *ᵥ (Pi.single 0 (1 : ℝ))) i| ^ (3 : ℕ) = 17 / 32) ∧
     (∑ i : Fin 8, |(MtWire *ᵥ (Pi.single 0 (1 : ℝ))) i| ^ (4 : ℕ) = 11 / 32) ∧
     (∑ i : Fin 8, |(MtWire *ᵥ (Pi.single 0 (1 : ℝ))) i| ^ (6 : ℕ) = 23 / 128)) ∧
    (Physics.Stack.Turn.Mtᵀ * E8lit * Physics.Stack.Turn.Mt = E8lit ∧
     ∑ i : Fin 8, (((Physics.Stack.Turn.Mt.map (Int.cast : ℤ → ℝ)) *ᵥ (Pi.single 0 (1 : ℝ))) i) ^ 2 = 7) := by
  have hO : MtWireᵀ * MtWire = 1 ∧ MtWire * MtWireᵀ = 1 := by
    constructor
    · unfold MtWire
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← intCast_matrix_trans_gen, ← intCast_matrix_mul_gen, MtWire4_ortho_Z.1,
        intCast_matrix_smul_gen, intCast_matrix_one_gen, smul_smul]
      norm_num
    · unfold MtWire
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← intCast_matrix_trans_gen, ← intCast_matrix_mul_gen, MtWire4_ortho_Z.2,
        intCast_matrix_smul_gen, intCast_matrix_one_gen, smul_smul]
      norm_num
  have hpow : MtWire ^ 15 = -1 ∧ MtWire ^ 30 = 1 := by
    let P : Matrix (Fin 8) (Fin 8) ℝ := nodeToTwoWire.map Int.cast
    let Q : Matrix (Fin 8) (Fin 8) ℝ := (1 / 4 : ℝ) • twoWireToNode.map Int.cast
    have hPQ : P * Q = 1 := by
      dsimp [P, Q]
      rw [Matrix.mul_smul, ← intCast_matrix_mul_gen, nodeToTwoWire_mul_twoWireToNode,
        intCast_matrix_smul_gen, intCast_matrix_one_gen, smul_smul]
      norm_num
    have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
    have hconj : MtWire = P * (Physics.Stack.Turn.Mt.map Int.cast) * Q := by
      dsimp [MtWire, P, Q]
      rw [Matrix.mul_smul, ← intCast_matrix_mul_gen, ← intCast_matrix_mul_gen,
        MtWire4_conj_eq]
    have hpow_conj : ∀ k : ℕ, (P * (Physics.Stack.Turn.Mt.map Int.cast) * Q) ^ k =
        P * ((Physics.Stack.Turn.Mt.map Int.cast) ^ k) * Q := by
      intro k
      induction k with
      | zero => simp [hPQ]
      | succ k ih =>
          rw [pow_succ, ih, pow_succ]
          calc P * ((Physics.Stack.Turn.Mt.map Int.cast) ^ k) * Q *
                (P * (Physics.Stack.Turn.Mt.map Int.cast) * Q)
              = P * ((Physics.Stack.Turn.Mt.map Int.cast) ^ k) * (Q * P) *
                (Physics.Stack.Turn.Mt.map Int.cast) * Q := by simp only [Matrix.mul_assoc]
            _ = P * ((Physics.Stack.Turn.Mt.map Int.cast) ^ k *
                (Physics.Stack.Turn.Mt.map Int.cast)) * Q := by
                rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h15 : MtWire ^ 15 = -1 := by
      rw [hconj, hpow_conj 15]
      have hmt15 : (Physics.Stack.Turn.Mt.map (Int.cast : ℤ → ℝ)) ^ 15 = -1 := by
        have hpowZ := Physics.Stack.Turn.Mt_pow.2.2.2.2.2.1
        have hmap : ∀ (n : ℕ) (A : Matrix (Fin 8) (Fin 8) ℤ),
            (A.map (Int.cast : ℤ → ℝ)) ^ n = (A ^ n).map Int.cast := by
          intro n A
          induction n with
          | zero => simp
          | succ n ihn => rw [pow_succ, pow_succ, ihn, ← intCast_matrix_mul_gen]
        rw [hmap, hpowZ, intCast_matrix_neg_gen, intCast_matrix_one_gen]
      rw [hmt15, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hPQ]
    have h30 : MtWire ^ 30 = 1 := by
      rw [show (30 : ℕ) = 15 + 15 by norm_num, pow_add, h15, neg_mul_neg, one_mul]
    exact ⟨h15, h30⟩
  have he0 : MtWire *ᵥ (Pi.single 0 (1 : ℝ)) = ![-3/4, 1/4, 1/4, 1/4, 1/4, 1/4, -1/4, -1/4] := by
    ext i
    fin_cases i <;>
      simp [MtWire, MtWire4, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;>
      norm_num
  have huniq : ∀ p : ℝ, 0 < p →
      ((∑ i : Fin 8, |(MtWire *ᵥ (Pi.single 0 (1 : ℝ))) i| ^ p =
        ∑ i : Fin 8, |(Pi.single 0 (1 : ℝ)) i| ^ p) ↔ p = 2) := by
    intro p hp
    rw [he0]
    have hLHS : ∑ i : Fin 8, |(![-3/4, 1/4, 1/4, 1/4, 1/4, 1/4, -1/4, -1/4] : Fin 8 → ℝ) i| ^ p =
        (3 / 4 : ℝ) ^ p + 7 * (1 / 4 : ℝ) ^ p := by
      have habs : ∀ i : Fin 8,
          |(![-3/4, 1/4, 1/4, 1/4, 1/4, 1/4, -1/4, -1/4] : Fin 8 → ℝ) i| =
            if i = 0 then (3 / 4 : ℝ) else 1 / 4 := fun i => by
        fin_cases i <;> norm_num
      simp_rw [habs]
      simp [Fin.sum_univ_eight]
      ring
    have hRHS : ∑ i : Fin 8, |(Pi.single 0 (1 : ℝ) : Fin 8 → ℝ) i| ^ p = 1 := by
      simp [Fin.sum_univ_eight, Real.zero_rpow hp.ne']
    rw [hLHS, hRHS]
    constructor
    · intro heq
      rcases lt_trichotomy p 2 with hlt | rfl | hgt
      · have h1 := real_rpow_lt_of_lt_one (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) hlt
        have h2 := real_rpow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hlt
        have hv2 : (3 / 4 : ℝ) ^ (2 : ℝ) + 7 * (1 / 4 : ℝ) ^ (2 : ℝ) = 1 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
          norm_num
        linarith
      · rfl
      · have h1 := real_rpow_lt_of_lt_one (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) hgt
        have h2 := real_rpow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hgt
        have hv2 : (3 / 4 : ℝ) ^ (2 : ℝ) + 7 * (1 / 4 : ℝ) ^ (2 : ℝ) = 1 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
          norm_num
        linarith
    · rintro rfl
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      norm_num
  have hvals :
      (∑ i : Fin 8, |(MtWire *ᵥ (Pi.single 0 (1 : ℝ))) i| ^ (1 : ℕ) = 5 / 2) ∧
      (∑ i : Fin 8, |(MtWire *ᵥ (Pi.single 0 (1 : ℝ))) i| ^ (2 : ℕ) = 1) ∧
      (∑ i : Fin 8, |(MtWire *ᵥ (Pi.single 0 (1 : ℝ))) i| ^ (3 : ℕ) = 17 / 32) ∧
      (∑ i : Fin 8, |(MtWire *ᵥ (Pi.single 0 (1 : ℝ))) i| ^ (4 : ℕ) = 11 / 32) ∧
      (∑ i : Fin 8, |(MtWire *ᵥ (Pi.single 0 (1 : ℝ))) i| ^ (6 : ℕ) = 23 / 128) := by
    rw [he0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · simp [Fin.sum_univ_eight]; try norm_num
  have hnode : Physics.Stack.Turn.Mtᵀ * E8lit * Physics.Stack.Turn.Mt = E8lit ∧
      ∑ i : Fin 8, (((Physics.Stack.Turn.Mt.map (Int.cast : ℤ → ℝ)) *ᵥ (Pi.single 0 (1 : ℝ))) i) ^ 2 = 7 := by
    refine ⟨Turn_Mt_preserves_E8lit, ?_⟩
    simp [Physics.Stack.Turn.Mt, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    norm_num
  exact ⟨hO, hpow, he0, huniq, hvals, hnode⟩

/-- Canonical `D_8`-type doubled wire vector `±2 e_i ± 2 e_j`. -/
def d8PairVec (i j : Fin 8) (s : ℤ) : Fin 8 → ℤ :=
  fun k => if k = i then 2 else if k = j then 2 * s else 0

/-- Canonical `S_+`-type doubled wire vector `(1, s_1..s_6, prod s_1..s_6)`. -/
def sPlusVec (b : Fin 6 → Bool) : Fin 8 → ℤ :=
  fun i => match i.1 with
    | 0 => 1
    | k + 1 => if hk : k < 6 then (if b ⟨k, hk⟩ then 1 else -1)
               else ∏ r : Fin 6, (if b r then (1 : ℤ) else -1)

def canonD8VecList : List (Fin 8 → ℤ) :=
  (List.finRange 8).flatMap fun i =>
    (List.finRange 8).flatMap fun j =>
      if i < j then [d8PairVec i j 1, d8PairVec i j (-1)] else []

def canonSPlusVecList : List (Fin 8 → ℤ) :=
  (List.finRange 64).map fun m => sPlusVec (fun k => !Nat.testBit m.1 k.1)

def canon120VecList : List (Fin 8 → ℤ) :=
  canonD8VecList ++ canonSPlusVecList

def perm120List : List ℕ := [
  6, 5, 13, 12, 19, 18, 25, 24, 31, 30, 37, 36, 113, 112, 20, 4, 26, 11, 32, 17,
  38, 23, 43, 29, 114, 111, 33, 3, 39, 10, 44, 16, 50, 22, 115, 109, 45, 2, 51, 9,
  56, 15, 116, 107, 57, 1, 62, 8, 117, 105, 68, 0, 118, 102, 119, 99, 110, 14, 21, 103,
  27, 100, 96, 49, 34, 97, 93, 55, 89, 61, 67, 74, 40, 94, 90, 60, 86, 66, 72, 69,
  82, 71, 77, 63, 81, 58, 52, 95, 46, 91, 87, 65, 83, 70, 76, 64, 78, 75, 80, 59,
  85, 53, 47, 98, 73, 79, 84, 54, 88, 48, 41, 101, 92, 42, 35, 104, 28, 106, 108, 7
]

def inv120List : List ℕ := [
  51, 45, 37, 27, 15, 1, 0, 119, 47, 39, 29, 17, 3, 2, 57, 41, 31, 19, 5, 4,
  14, 58, 33, 21, 7, 6, 16, 60, 116, 23, 9, 8, 18, 26, 64, 114, 11, 10, 20, 28,
  72, 110, 113, 22, 30, 36, 88, 102, 109, 63, 32, 38, 86, 101, 107, 67, 40, 44, 85, 99,
  75, 69, 46, 83, 95, 91, 77, 70, 50, 79, 93, 81, 78, 104, 71, 97, 94, 82, 96, 105,
  98, 84, 80, 92, 106, 100, 76, 90, 108, 68, 74, 89, 112, 66, 73, 87, 62, 65, 103, 55,
  61, 111, 53, 59, 115, 49, 117, 43, 118, 35, 56, 25, 13, 12, 24, 34, 42, 48, 52, 54
]

def sgn120List : List ℤ := [
  1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1,
  1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1,
  1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1,
  -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1,
  1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1,
  -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1
]

private theorem canon120_len_eq :
    canonD8VecList.length = 56 ∧ canonSPlusVecList.length = 64 ∧ canon120VecList.length = 120 := by
  decide +kernel

private theorem perm120_cert_ok :
    (perm120List.length == 120 && inv120List.length == 120 && sgn120List.length == 120 &&
      (List.finRange 120).all (fun i =>
        let p := perm120List.getD i.1 0
        let invp := inv120List.getD p 0
        let pinv := perm120List.getD (inv120List.getD i.1 0) 0
        let s := sgn120List.getD i.1 0
        decide (p < 120 ∧ inv120List.getD i.1 0 < 120 ∧ invp = i.1 ∧ pinv = i.1 ∧
          (s = 1 ∨ s = -1) ∧
          List.ofFn (toFun (k := 8) (btreeGet [] wireRootTree p)) =
            List.ofFn (s • canon120VecList.getD i.1 0)))) = true := by
  decide +kernel

private lemma wireRoot120_sum_eq_canon (u : Fin 8 → ℝ) (m : ℕ) :
    ∑ L : Fin 120, (u ⬝ᵥ intToReal (wireRoot120 L)) ^ (2 * m) =
      (canon120VecList.map fun w => (u ⬝ᵥ intToReal w) ^ (2 * m)).sum := by
  have hc := perm120_cert_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hlenP, hlenI⟩, hlenS⟩, hper⟩ := hc
  let σ : Fin 120 ≃ Fin 120 :=
    { toFun := fun i => ⟨perm120List.getD i.1 0, (hper i).1⟩
      invFun := fun j => ⟨inv120List.getD j.1 0, (hper j).2.1⟩
      left_inv := fun i => Fin.ext (hper i).2.2.1
      right_inv := fun j => Fin.ext (hper j).2.2.2.1 }
  rw [← Fintype.sum_equiv σ (fun i => (u ⬝ᵥ intToReal (wireRoot120 (σ i))) ^ (2 * m))
    (fun L => (u ⬝ᵥ intToReal (wireRoot120 L)) ^ (2 * m)) (fun _ => rfl)]
  have hterm : ∀ i : Fin 120,
      (u ⬝ᵥ intToReal (wireRoot120 (σ i))) ^ (2 * m) =
      (u ⬝ᵥ intToReal (canon120VecList.getD i.1 0)) ^ (2 * m) := by
    intro i
    have hvec := (hper i).2.2.2.2.2
    have hvec' : wireRoot120 (σ i) = sgn120List.getD i.1 0 • canon120VecList.getD i.1 0 := by
      have hw : wireRoot120 (σ i) = toFun (k := 8) (btreeGet [] wireRootTree (σ i).1) := by
        unfold wireRoot120
        rw [wireRootTree_eq (σ i)]
      rw [hw]
      exact List.ofFn_injective hvec
    rw [hvec']
    have hreal : intToReal (sgn120List.getD i.1 0 • canon120VecList.getD i.1 0) =
        (sgn120List.getD i.1 0 : ℝ) • intToReal (canon120VecList.getD i.1 0) := by
      ext k; simp [intToReal]
    rw [hreal, dotProduct_smul, smul_eq_mul, mul_pow]
    have hsgn : ((sgn120List.getD i.1 0 : ℝ)) ^ (2 * m) = 1 := by
      rcases (hper i).2.2.2.2.1 with hs | hs <;> rw [hs]
      · simp
      · rw [Int.cast_neg, Int.cast_one, pow_mul, neg_one_sq, one_pow]
    rw [hsgn, one_mul]
  simp_rw [hterm]
  have h120 : canon120VecList.length = 120 := canon120_len_eq.2.2
  have hlist : ∀ (n : ℕ) (xs : List (Fin 8 → ℤ)), xs.length = n →
      ∑ i : Fin n, (u ⬝ᵥ intToReal (xs.getD i.1 0)) ^ (2 * m) =
        (xs.map fun w => (u ⬝ᵥ intToReal w) ^ (2 * m)).sum := by
    intro n xs hxs
    induction n generalizing xs with
    | zero => cases xs with | nil => simp | cons _ _ => simp at hxs
    | succ n ih =>
        cases xs with
        | nil => simp at hxs
        | cons x xs' =>
            have hxs' : xs'.length = n := by simpa using hxs
            simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, List.getD_cons_zero,
              List.getD_cons_succ, List.map_cons, List.sum_cons]
            rw [ih xs' hxs']
  exact hlist 120 canon120VecList h120

private noncomputable def signSum (n : ℕ) (s : Fin n → Bool) (u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (if s i then (1 : ℝ) else -1) * u i

private lemma signSum_succ (n : ℕ) (b : Bool) (s : Fin n → Bool) (u : Fin (n + 1) → ℝ) :
    signSum (n + 1) (Fin.cons b s) u =
      (if b then (1 : ℝ) else -1) * u 0 + signSum n s (fun j => u j.succ) := by
  unfold signSum
  rw [Fin.sum_univ_succ]
  simp

private lemma signSum_true (n : ℕ) (s : Fin n → Bool) (u : Fin (n + 1) → ℝ) :
    signSum (n + 1) (Fin.cons true s) u = u 0 + signSum n s (fun j => u j.succ) := by
  rw [signSum_succ]
  norm_num

private lemma signSum_false (n : ℕ) (s : Fin n → Bool) (u : Fin (n + 1) → ℝ) :
    signSum (n + 1) (Fin.cons false s) u = -u 0 + signSum n s (fun j => u j.succ) := by
  rw [signSum_succ]
  norm_num

private lemma sum_signs_pow2 : ∀ (n : ℕ) (u : Fin n → ℝ),
    ∑ s : Fin n → Bool, (signSum n s u) ^ 2 = (2 : ℝ) ^ n * ∑ i : Fin n, u i ^ 2
  | 0, u => by simp [signSum]
  | n + 1, u => by
      have hce : ∀ b s, Fin.consEquiv (fun _ : Fin (n + 1) => Bool) (b, s) = Fin.cons b s :=
        fun _ _ => rfl
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [Fintype.sum_bool, hce, signSum_true, signSum_false]
      have hsq : ∀ s : Fin n → Bool,
          (u 0 + signSum n s fun j => u j.succ) ^ 2 +
          (-u 0 + signSum n s fun j => u j.succ) ^ 2 =
          2 * (signSum n s fun j => u j.succ) ^ 2 + 2 * u 0 ^ 2 := fun s => by ring
      simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, sum_signs_pow2 n,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      rw [Fin.sum_univ_succ]
      push_cast
      ring

private lemma sum_signs_pow4 : ∀ (n : ℕ) (u : Fin n → ℝ),
    ∑ s : Fin n → Bool, (signSum n s u) ^ 4 =
      (2 : ℝ) ^ n * (3 * (∑ i : Fin n, u i ^ 2) ^ 2 - 2 * ∑ i : Fin n, u i ^ 4)
  | 0, u => by simp [signSum]
  | n + 1, u => by
      have hce : ∀ b s, Fin.consEquiv (fun _ : Fin (n + 1) => Bool) (b, s) = Fin.cons b s :=
        fun _ _ => rfl
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [Fintype.sum_bool, hce, signSum_true, signSum_false]
      have h4 : ∀ s : Fin n → Bool,
          (u 0 + signSum n s fun j => u j.succ) ^ 4 +
          (-u 0 + signSum n s fun j => u j.succ) ^ 4 =
          2 * (signSum n s fun j => u j.succ) ^ 4 +
          (12 * u 0 ^ 2) * (signSum n s fun j => u j.succ) ^ 2 + 2 * u 0 ^ 4 := fun s => by ring
      simp_rw [h4, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_signs_pow4 n, sum_signs_pow2 n, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      push_cast
      ring

private lemma sum_signs_pow6 : ∀ (n : ℕ) (u : Fin n → ℝ),
    ∑ s : Fin n → Bool, (signSum n s u) ^ 6 =
      (2 : ℝ) ^ n * (15 * (∑ i : Fin n, u i ^ 2) ^ 3 -
        30 * (∑ i : Fin n, u i ^ 2) * (∑ i : Fin n, u i ^ 4) +
        16 * ∑ i : Fin n, u i ^ 6)
  | 0, u => by simp [signSum]
  | n + 1, u => by
      have hce : ∀ b s, Fin.consEquiv (fun _ : Fin (n + 1) => Bool) (b, s) = Fin.cons b s :=
        fun _ _ => rfl
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [Fintype.sum_bool, hce, signSum_true, signSum_false]
      have h6 : ∀ s : Fin n → Bool,
          (u 0 + signSum n s fun j => u j.succ) ^ 6 +
          (-u 0 + signSum n s fun j => u j.succ) ^ 6 =
          2 * (signSum n s fun j => u j.succ) ^ 6 +
          (30 * u 0 ^ 2) * (signSum n s fun j => u j.succ) ^ 4 +
          (30 * u 0 ^ 4) * (signSum n s fun j => u j.succ) ^ 2 + 2 * u 0 ^ 6 := fun s => by ring
      simp_rw [h6, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_signs_pow6 n, sum_signs_pow4 n, sum_signs_pow2 n, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      push_cast
      ring

private lemma fin8_sum_pow (f : Fin 8 → ℝ) : ∀ (d : ℕ),
    (∑ i : Fin 8, f i) ^ d = ∑ idx : Fin d → Fin 8, ∏ r : Fin d, f (idx r)
  | 0 => by simp
  | d + 1 => by
      rw [pow_succ', fin8_sum_pow f d, Finset.sum_mul_sum]
      rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => Fin 8)).sum_comp]
      simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

private def xor6 (b : Fin 6 → Bool) : Bool :=
  b 0 == (b 1 == (b 2 == (b 3 == (b 4 == b 5))))

private lemma signBool_beq (a b : Bool) :
    (if (a == b) then (1 : ℝ) else -1) =
      (if a then (1 : ℝ) else -1) * (if b then (1 : ℝ) else -1) := by
  cases a <;> cases b <;> norm_num

private lemma sign_xor6 (b : Fin 6 → Bool) :
    (if xor6 b then (1 : ℝ) else -1) = ∏ k : Fin 6, (if b k then (1 : ℝ) else -1) := by
  unfold xor6
  simp only [signBool_beq, Fin.prod_univ_six, mul_assoc]

private lemma sign_xor6_int (b : Fin 6 → Bool) :
    (if xor6 b then (1 : ℤ) else -1) = ∏ k : Fin 6, (if b k then (1 : ℤ) else -1) := by
  have hR : ((if xor6 b then (1 : ℤ) else -1 : ℤ) : ℝ) =
      ((∏ k : Fin 6, (if b k then (1 : ℤ) else -1) : ℤ) : ℝ) := by
    have hite : ∀ c : Bool, ((if c then (1 : ℤ) else -1 : ℤ) : ℝ) = if c then (1 : ℝ) else -1 :=
      fun c => by cases c <;> norm_num
    rw [hite, Int.cast_prod]
    simp_rw [hite]
    exact sign_xor6 b
  exact Int.cast_injective hR

private def split8Fun : Bool × Bool × (Fin 6 → Bool) → (Fin 8 → Bool)
  | (flipAll, flipLast, b) => fun i =>
      match i.1 with
      | 0 => !flipAll
      | k + 1 =>
          if hk : k < 6 then (if flipAll then !(b ⟨k, hk⟩) else b ⟨k, hk⟩)
          else
            let t := if flipLast then !(xor6 b) else xor6 b
            if flipAll then !t else t

private def split8Inv (s : Fin 8 → Bool) : Bool × Bool × (Fin 6 → Bool) :=
  let flipAll := !(s 0)
  let b : Fin 6 → Bool := fun k =>
    if flipAll then !(s ⟨k.1 + 1, by omega⟩) else s ⟨k.1 + 1, by omega⟩
  let t := if flipAll then !(s 7) else s 7
  let flipLast := !(t == xor6 b)
  (flipAll, flipLast, b)

private lemma bool_eq_ite_not (t x : Bool) : (if t = x then !x else x) = !t := by
  cases t <;> cases x <;> rfl

private lemma bool_eq_ite_self (t x : Bool) : (if t = x then x else !x) = t := by
  cases t <;> cases x <;> rfl

private def split8Equiv : (Bool × Bool × (Fin 6 → Bool)) ≃ (Fin 8 → Bool) where
  toFun := split8Fun
  invFun := split8Inv
  left_inv p := by
    rcases p with ⟨fa, fl, b⟩
    ext1
    · cases fa <;> simp [split8Fun, split8Inv]
    · ext1
      · have hb : (fun k : Fin 6 => if !(split8Fun (fa, fl, b) 0) then
            !(split8Fun (fa, fl, b) ⟨k.1 + 1, by omega⟩) else
            split8Fun (fa, fl, b) ⟨k.1 + 1, by omega⟩) = b := by
          ext k; cases fa <;> simp [split8Fun, k.isLt]
        dsimp [split8Inv]
        rw [hb]
        cases fa <;> cases fl <;> simp [split8Fun]
      · ext k; cases fa <;> simp [split8Fun, split8Inv]
  right_inv s := by
    ext i
    fin_cases i <;> cases hs0 : s 0 <;> simp [split8Fun, split8Inv, hs0]
    · exact bool_eq_ite_not (s 7) _
    · exact bool_eq_ite_self (s 7) _

private theorem e6_left_inv :
    ∀ n : Fin 64, (∑ k : Fin 6, if (!Nat.testBit n.1 k.1) then 0 else 2 ^ k.1) = n.1 := by
  decide +kernel

private theorem e6_right_inv :
    ∀ (f : Fin 6 → Bool) (k : Fin 6),
      (!Nat.testBit (∑ r : Fin 6, if f r then 0 else 2 ^ r.1) k.1) = f k := by
  decide +kernel

private lemma signBool_not (a : Bool) :
    (if !a then (1 : ℝ) else -1) = if a then (-1 : ℝ) else 1 := by
  cases a <;> norm_num

private lemma signBool_xor_ite (a c : Bool) :
    (if (if a then !c else c) then (1 : ℝ) else -1) =
      (if a then (-1 : ℝ) else 1) * (if c then (1 : ℝ) else -1) := by
  cases a <;> cases c <;> norm_num

private lemma signBool_sq (a : Bool) :
    (if a then (-1 : ℝ) else (1 : ℝ)) ^ 2 = 1 := by
  cases a <;> norm_num

private lemma sPlus_sum_eq_all8 (u : Fin 8 → ℝ) (m : ℕ) (hm : 2 * m < 8) :
    4 * (canonSPlusVecList.map fun w => (u ⬝ᵥ intToReal w) ^ (2 * m)).sum =
      ∑ s : Fin 8 → Bool, (signSum 8 s u) ^ (2 * m) := by
  have hc64 : (canonSPlusVecList.map fun w => (u ⬝ᵥ intToReal w) ^ (2 * m)).sum =
      ∑ b : Fin 6 → Bool, (u ⬝ᵥ intToReal (sPlusVec b)) ^ (2 * m) := by
    unfold canonSPlusVecList
    rw [List.map_map, Function.comp_def, ← Fin.sum_univ_def]
    let e6 : Fin 64 ≃ (Fin 6 → Bool) :=
      { toFun := fun n k => !Nat.testBit n.1 k.1
        invFun := fun b =>
          ⟨∑ k : Fin 6, if b k then 0 else 2 ^ k.1, by
            have hle : (∑ k : Fin 6, if b k then 0 else 2 ^ k.1) ≤ ∑ k : Fin 6, 2 ^ k.1 :=
              Finset.sum_le_sum fun k _ => by split_ifs <;> [exact Nat.zero_le _; exact le_rfl]
            have h63 : ∑ k : Fin 6, 2 ^ k.1 = 63 := by decide
            omega⟩
        left_inv := fun n => Fin.ext (e6_left_inv n)
        right_inv := fun b => by ext k; exact e6_right_inv b k }
    exact Fintype.sum_equiv e6 _ _ (fun _ => rfl)
  rw [hc64]
  let prodS : (Fin 8 → Bool) → ℝ := fun s => ∏ i : Fin 8, (if s i then (1 : ℝ) else -1)
  have hodd_zero : ∑ s : Fin 8 → Bool, prodS s * (signSum 8 s u) ^ (2 * m) = 0 := by
    have hexp : ∀ s : Fin 8 → Bool, prodS s * (signSum 8 s u) ^ (2 * m) =
        ∑ idx : Fin (2 * m) → Fin 8, prodS s * ∏ r : Fin (2 * m),
          ((if s (idx r) then (1 : ℝ) else -1) * u (idx r)) := fun s => by
      unfold signSum
      rw [fin8_sum_pow, Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun idx _ => ?_
    have hcard : (Finset.univ.image idx).card < Fintype.card (Fin 8) := by
      have h1 : (Finset.univ.image idx).card ≤ Fintype.card (Fin (2 * m)) :=
        Finset.card_image_le.trans (by simp)
      simp only [Fintype.card_fin] at h1 ⊢
      omega
    have hex_k : ∃ k : Fin 8, k ∉ Finset.univ.image idx := by
      by_contra h
      push Not at h
      have huniv : Finset.univ ⊆ Finset.univ.image idx := fun k _ => h k
      have hle := Finset.card_le_card huniv
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      simp only [Fintype.card_fin] at hcard
      omega
    obtain ⟨k, hk⟩ := hex_k
    have hknot : ∀ r : Fin (2 * m), idx r ≠ k := fun r hr => hk (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
    let flipK : (Fin 8 → Bool) ≃ (Fin 8 → Bool) :=
      { toFun := fun s i => if i = k then !s i else s i
        invFun := fun s i => if i = k then !s i else s i
        left_inv := fun s => by ext i; by_cases hi : i = k <;> simp [hi]
        right_inv := fun s => by ext i; by_cases hi : i = k <;> simp [hi] }
    have hneg : ∑ s : Fin 8 → Bool, prodS (flipK s) * ∏ r : Fin (2 * m),
          ((if flipK s (idx r) then (1 : ℝ) else -1) * u (idx r)) =
        - ∑ s : Fin 8 → Bool, prodS s * ∏ r : Fin (2 * m),
          ((if s (idx r) then (1 : ℝ) else -1) * u (idx r)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hpr : prodS (flipK s) = -prodS s := by
        unfold prodS flipK
        dsimp only [Equiv.coe_fn_mk]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        have hrest : ∏ x ∈ Finset.univ.erase k, (if (if x = k then !s x else s x) then (1 : ℝ) else -1) =
            ∏ x ∈ Finset.univ.erase k, (if s x then (1 : ℝ) else -1) :=
          Finset.prod_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
        rw [hrest]
        simp only [ite_true]
        cases s k <;> simp
      have hterm : ∏ r : Fin (2 * m), ((if flipK s (idx r) then (1 : ℝ) else -1) * u (idx r)) =
          ∏ r : Fin (2 * m), ((if s (idx r) then (1 : ℝ) else -1) * u (idx r)) :=
        Finset.prod_congr rfl fun r _ => by simp [flipK, hknot r]
      rw [hpr, hterm, neg_mul]
    let f0 : (Fin 8 → Bool) → ℝ := fun s =>
      prodS s * ∏ r : Fin (2 * m), ((if s (idx r) then (1 : ℝ) else -1) * u (idx r))
    have heqv : ∑ s : Fin 8 → Bool, f0 (flipK s) = ∑ s : Fin 8 → Bool, f0 s :=
      Equiv.sum_comp flipK f0
    dsimp only [f0] at heqv
    linarith
  have hsplit : ∑ s : Fin 8 → Bool, ((1 + prodS s) / 2) * (signSum 8 s u) ^ (2 * m) =
      2 * ∑ b : Fin 6 → Bool, (u ⬝ᵥ intToReal (sPlusVec b)) ^ (2 * m) := by
    rw [← Fintype.sum_equiv split8Equiv _ (fun s => ((1 + prodS s) / 2) * (signSum 8 s u) ^ (2 * m))
      (fun _ => rfl)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have hprod_eval : ∀ (fa fl : Bool) (b : Fin 6 → Bool),
        prodS (split8Equiv (fa, fl, b)) = if fl then -1 else 1 := by
      intro fa fl b
      have hcoe : split8Equiv (fa, fl, b) = split8Fun (fa, fl, b) := rfl
      have h0 : split8Fun (fa, fl, b) 0 = !fa := rfl
      have hs_succ : ∀ k : Fin 6,
          split8Fun (fa, fl, b) ⟨k.1 + 1, by omega⟩ = if fa then !(b k) else b k :=
        fun k => by simp [split8Fun, k.isLt]
      have h1 : split8Fun (fa, fl, b) 1 = if fa then !(b 0) else b 0 := hs_succ 0
      have h2 : split8Fun (fa, fl, b) 2 = if fa then !(b 1) else b 1 := hs_succ 1
      have h3 : split8Fun (fa, fl, b) 3 = if fa then !(b 2) else b 2 := hs_succ 2
      have h4 : split8Fun (fa, fl, b) 4 = if fa then !(b 3) else b 3 := hs_succ 3
      have h5 : split8Fun (fa, fl, b) 5 = if fa then !(b 4) else b 4 := hs_succ 4
      have h6s : split8Fun (fa, fl, b) 6 = if fa then !(b 5) else b 5 := hs_succ 5
      have h7 : split8Fun (fa, fl, b) 7 =
          if fa then !(if fl then !xor6 b else xor6 b) else (if fl then !xor6 b else xor6 b) := by
        simp [split8Fun]
      rw [hcoe]
      unfold prodS
      rw [Fin.prod_univ_eight, h0, h1, h2, h3, h4, h5, h6s, h7]
      have h6 : ∏ k : Fin 6, (if b k then (1 : ℝ) else -1) = if xor6 b then 1 else -1 :=
        (sign_xor6 b).symm
      rw [Fin.prod_univ_six] at h6
      have h1_sq : (if xor6 b then (1 : ℝ) else -1) ^ 2 = 1 := by
        cases xor6 b <;> norm_num
      have hprod_eq : (if b 0 then (1 : ℝ) else -1) * (if b 1 then 1 else -1) *
          (if b 2 then 1 else -1) * (if b 3 then 1 else -1) *
          (if b 4 then 1 else -1) * (if b 5 then 1 else -1) *
          (if xor6 b then 1 else -1) = 1 := by
        calc (if b 0 then (1 : ℝ) else -1) * (if b 1 then 1 else -1) *
              (if b 2 then 1 else -1) * (if b 3 then 1 else -1) *
              (if b 4 then 1 else -1) * (if b 5 then 1 else -1) *
              (if xor6 b then 1 else -1)
            = (if xor6 b then (1 : ℝ) else -1) * (if xor6 b then 1 else -1) := by
                rw [← h6]
          _ = (if xor6 b then (1 : ℝ) else -1) ^ 2 := by ring
          _ = 1 := h1_sq
      simp_rw [signBool_not, signBool_xor_ite]
      have hfa2 : (if fa then (-1 : ℝ) else 1) ^ 2 = 1 := signBool_sq fa
      calc _ = ((if fa then (-1 : ℝ) else 1) ^ 2) ^ 4 * (if fl then (-1 : ℝ) else 1) *
            ((if b 0 then (1 : ℝ) else -1) * (if b 1 then 1 else -1) *
             (if b 2 then 1 else -1) * (if b 3 then 1 else -1) *
             (if b 4 then 1 else -1) * (if b 5 then 1 else -1) *
             (if xor6 b then 1 else -1)) := by ring
        _ = (1 : ℝ) ^ 4 * (if fl then (-1 : ℝ) else 1) * 1 := by rw [hfa2, hprod_eq]
        _ = if fl then -1 else 1 := by ring
    have hdot_eval : ∀ (fa : Bool) (b : Fin 6 → Bool),
        (signSum 8 (split8Equiv (fa, false, b)) u) ^ (2 * m) =
        (u ⬝ᵥ intToReal (sPlusVec b)) ^ (2 * m) := by
      intro fa b
      have hlin : signSum 8 (split8Equiv (fa, false, b)) u =
          (if fa then (-1 : ℝ) else 1) * (u ⬝ᵥ intToReal (sPlusVec b)) := by
        have hcoe : split8Equiv (fa, false, b) = split8Fun (fa, false, b) := rfl
        have h0 : split8Fun (fa, false, b) 0 = !fa := rfl
        have hs_succ : ∀ k : Fin 6,
            split8Fun (fa, false, b) ⟨k.1 + 1, by omega⟩ = if fa then !(b k) else b k :=
          fun k => by simp [split8Fun, k.isLt]
        have h1 : split8Fun (fa, false, b) 1 = if fa then !(b 0) else b 0 := hs_succ 0
        have h2 : split8Fun (fa, false, b) 2 = if fa then !(b 1) else b 1 := hs_succ 1
        have h3 : split8Fun (fa, false, b) 3 = if fa then !(b 2) else b 2 := hs_succ 2
        have h4 : split8Fun (fa, false, b) 4 = if fa then !(b 3) else b 3 := hs_succ 3
        have h5 : split8Fun (fa, false, b) 5 = if fa then !(b 4) else b 4 := hs_succ 4
        have h6 : split8Fun (fa, false, b) 6 = if fa then !(b 5) else b 5 := hs_succ 5
        have h7 : split8Fun (fa, false, b) 7 =
            if fa then !(xor6 b) else xor6 b := by simp [split8Fun]
        have hp0 : sPlusVec b 0 = 1 := rfl
        have hp_succ : ∀ k : Fin 6, sPlusVec b ⟨k.1 + 1, by omega⟩ = if b k then 1 else -1 :=
          fun k => by simp [sPlusVec, k.isLt]
        have hp1 : sPlusVec b 1 = if b 0 then 1 else -1 := hp_succ 0
        have hp2 : sPlusVec b 2 = if b 1 then 1 else -1 := hp_succ 1
        have hp3 : sPlusVec b 3 = if b 2 then 1 else -1 := hp_succ 2
        have hp4 : sPlusVec b 4 = if b 3 then 1 else -1 := hp_succ 3
        have hp5 : sPlusVec b 5 = if b 4 then 1 else -1 := hp_succ 4
        have hp6 : sPlusVec b 6 = if b 5 then 1 else -1 := hp_succ 5
        have hp7 : sPlusVec b 7 = ∏ r : Fin 6, (if b r then (1 : ℤ) else -1) := by
          simp [sPlusVec]
        rw [hcoe]
        unfold signSum dotProduct intToReal
        rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
        rw [h0, h1, h2, h3, h4, h5, h6, h7, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
        have h7int : ((∏ r : Fin 6, (if b r then (1 : ℤ) else -1) : ℤ) : ℝ) =
            if xor6 b then (1 : ℝ) else -1 := by
          rw [← sign_xor6_int b]
          cases xor6 b <;> norm_num
        have hcast_ite : ∀ c : Bool, ((if c then (1 : ℤ) else -1 : ℤ) : ℝ) = if c then 1 else -1 :=
          fun c => by cases c <;> norm_num
        rw [h7int]
        simp_rw [signBool_not, signBool_xor_ite, hcast_ite]
        rw [Int.cast_one]
        ring
      rw [hlin, mul_pow]
      have hs : (if fa then (-1 : ℝ) else 1) ^ (2 * m) = 1 := by
        rw [pow_mul, signBool_sq, one_pow]
      rw [hs, one_mul]
    have hfl_true : ∀ (fa : Bool) (b : Fin 6 → Bool),
        ((1 + prodS (split8Equiv (fa, true, b))) / 2) *
          (signSum 8 (split8Equiv (fa, true, b)) u) ^ (2 * m) = 0 := by
      intro fa b
      rw [hprod_eval fa true b, ite_eq_left rfl]
      ring
    have hfl_false : ∀ (fa : Bool) (b : Fin 6 → Bool),
        ((1 + prodS (split8Equiv (fa, false, b))) / 2) *
          (signSum 8 (split8Equiv (fa, false, b)) u) ^ (2 * m) =
        (u ⬝ᵥ intToReal (sPlusVec b)) ^ (2 * m) := by
      intro fa b
      rw [hprod_eval fa false b, ite_eq_right Bool.false_ne_true, hdot_eval fa b]
      ring
    simp_rw [hfl_true, hfl_false]
    simp only [Finset.sum_const_zero, zero_add]
    ring
  have hlhs : ∑ s : Fin 8 → Bool, ((1 + prodS s) / 2) * (signSum 8 s u) ^ (2 * m) =
      (1 / 2 : ℝ) * ∑ s : Fin 8 → Bool, (signSum 8 s u) ^ (2 * m) := by
    have hterm : ∀ s : Fin 8 → Bool, ((1 + prodS s) / 2) * (signSum 8 s u) ^ (2 * m) =
        (1 / 2 : ℝ) * (signSum 8 s u) ^ (2 * m) +
        (1 / 2 : ℝ) * (prodS s * (signSum 8 s u) ^ (2 * m)) := fun s => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hodd_zero, mul_zero, add_zero]
  linarith

private lemma d8_sum_expand (u : Fin 8 → ℝ) (m : ℕ) :
    (canonD8VecList.map fun w => (u ⬝ᵥ intToReal w) ^ (2 * m)).sum =
      ∑ i : Fin 8, ∑ j : Fin 8,
        if i < j then (2 * u i + 2 * u j) ^ (2 * m) + (2 * u i - 2 * u j) ^ (2 * m) else 0 := by
  unfold canonD8VecList
  rw [List.map_flatMap, list_sum_flatMap, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.map_flatMap, list_sum_flatMap, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [ite_eq_left hij, ite_eq_left hij]
    have hne : i ≠ j := ne_of_lt hij
    have hp1 : u ⬝ᵥ intToReal (d8PairVec i j 1) = 2 * u i + 2 * u j := by
      unfold dotProduct intToReal d8PairVec
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
      have hz : ∑ k ∈ (Finset.univ.erase i).erase j,
          u k * ((if k = i then (2 : ℤ) else if k = j then 2 * 1 else 0 : ℤ) : ℝ) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
      rw [hz, add_zero, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]
      push_cast; ring
    have hm1 : u ⬝ᵥ intToReal (d8PairVec i j (-1)) = 2 * u i - 2 * u j := by
      unfold dotProduct intToReal d8PairVec
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
      have hz : ∑ k ∈ (Finset.univ.erase i).erase j,
          u k * ((if k = i then (2 : ℤ) else if k = j then 2 * (-1) else 0 : ℤ) : ℝ) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
      rw [hz, add_zero, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]
      push_cast; ring
    simp [hp1, hm1]
  · rw [ite_eq_right hij, ite_eq_right hij]; simp

private theorem deg8_counterexample_bool :
    (2 * (List.finRange 120).foldl (fun acc L => acc + (wireRoot120 L 0) ^ 8) 0 = 7296) ∧
    (2 * (List.finRange 120).foldl (fun acc L => acc + (wireRoot120 L 0 + wireRoot120 L 1) ^ 8) 0 = 159744) := by
  decide +kernel

/-- **Exact `E_8` Spherical `7`-Design (`deg 2, 4, 6` Universal Isotropy, `deg 8` Failure, and Analytic `-1/4` Polytope Lower Bound):**
For ALL `u : Fin 8 -> R`:
1. Degree `2`, `4`, `6` moments over the `240` `E_8` roots in doubled wire coordinates are exactly
   `240 (u . u)`, `576 (u . u)^2`, `1920 (u . u)^3`;
2. Degree `8` fails isotropy (`7296` on `u_axis` vs `159744 != 7296 * 16` on `u_diag`);
3. Polarization of the `deg 6` moment forces the exact tensor identity
   `sum_L (u . eLine L)^4 * bornWeight M L = (3/2) (u . u) (u . M u) + (3/8) (u . u)^2 Tr(M)`,
   proving the universal analytic lower bound `-(1 / 4) * (u . u) <= u . (M *v u)` for EVERY
   matrix `M` with `Tr M = 1` and `bornWeight M L >= 0` on the `120` `E_8` root lines. -/
theorem E8_spherical_7_design :
    (∀ u : Fin 8 → ℝ, 2 * ∑ L : Fin 120, (u ⬝ᵥ intToReal (wireRoot120 L)) ^ 2 = 240 * (u ⬝ᵥ u)) ∧
    (∀ u : Fin 8 → ℝ, 2 * ∑ L : Fin 120, (u ⬝ᵥ intToReal (wireRoot120 L)) ^ 4 = 576 * (u ⬝ᵥ u) ^ 2) ∧
    (∀ u : Fin 8 → ℝ, 2 * ∑ L : Fin 120, (u ⬝ᵥ intToReal (wireRoot120 L)) ^ 6 = 1920 * (u ⬝ᵥ u) ^ 3) ∧
    (¬ ∃ c : ℝ, ∀ u : Fin 8 → ℝ,
      2 * ∑ L : Fin 120, (u ⬝ᵥ intToReal (wireRoot120 L)) ^ 8 = c * (u ⬝ᵥ u) ^ 4) ∧
    (∀ (M : Matrix (Fin 8) (Fin 8) ℝ) (u : Fin 8 → ℝ),
      ∑ L : Fin 120, (u ⬝ᵥ eLine L) ^ 4 * bornWeight M L =
        (3 / 2 : ℝ) * (u ⬝ᵥ u) * (u ⬝ᵥ (M *ᵥ u)) + (3 / 8 : ℝ) * (u ⬝ᵥ u) ^ 2 * Matrix.trace M) ∧
    (∀ M : Matrix (Fin 8) (Fin 8) ℝ,
      Matrix.trace M = 1 → (∀ L : Fin 120, 0 ≤ bornWeight M L) →
      ∀ u : Fin 8 → ℝ, -(1 / 4 : ℝ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u)) := by
  have hd2 : ∀ u : Fin 8 → ℝ,
      2 * ∑ L : Fin 120, (u ⬝ᵥ intToReal (wireRoot120 L)) ^ 2 = 240 * (u ⬝ᵥ u) := by
    intro u
    have hpow := wireRoot120_sum_eq_canon u 1
    rw [show 2 * 1 = 2 by norm_num] at hpow
    rw [hpow, show canon120VecList = canonD8VecList ++ canonSPlusVecList from rfl,
      List.map_append, List.sum_append]
    have hd8 : (canonD8VecList.map fun w => (u ⬝ᵥ intToReal w) ^ 2).sum = 56 * (u ⬝ᵥ u) := by
      rw [d8_sum_expand u 1]
      simp [dotProduct, Fin.sum_univ_eight]
      ring
    have hsp : (canonSPlusVecList.map fun w => (u ⬝ᵥ intToReal w) ^ 2).sum = 64 * (u ⬝ᵥ u) := by
      have hs := sPlus_sum_eq_all8 u 1 (by norm_num)
      rw [show 2 * 1 = 2 by norm_num, sum_signs_pow2 8 u] at hs
      have hdot : ∑ i : Fin 8, u i ^ 2 = u ⬝ᵥ u := by simp [dotProduct, sq]
      rw [hdot] at hs
      linarith
    rw [hd8, hsp]; ring
  have hd4 : ∀ u : Fin 8 → ℝ,
      2 * ∑ L : Fin 120, (u ⬝ᵥ intToReal (wireRoot120 L)) ^ 4 = 576 * (u ⬝ᵥ u) ^ 2 := by
    intro u
    have hpow := wireRoot120_sum_eq_canon u 2
    rw [show 2 * 2 = 4 by norm_num] at hpow
    rw [hpow, show canon120VecList = canonD8VecList ++ canonSPlusVecList from rfl,
      List.map_append, List.sum_append]
    have hd8 : (canonD8VecList.map fun w => (u ⬝ᵥ intToReal w) ^ 4).sum =
        96 * (u ⬝ᵥ u) ^ 2 + 128 * ∑ i : Fin 8, u i ^ 4 := by
      rw [d8_sum_expand u 2]
      simp [dotProduct, Fin.sum_univ_eight]
      ring
    have hsp : (canonSPlusVecList.map fun w => (u ⬝ᵥ intToReal w) ^ 4).sum =
        192 * (u ⬝ᵥ u) ^ 2 - 128 * ∑ i : Fin 8, u i ^ 4 := by
      have hs := sPlus_sum_eq_all8 u 2 (by norm_num)
      rw [show 2 * 2 = 4 by norm_num, sum_signs_pow4 8 u] at hs
      have hdot : ∑ i : Fin 8, u i ^ 2 = u ⬝ᵥ u := by simp [dotProduct, sq]
      rw [hdot] at hs
      linarith
    rw [hd8, hsp]; ring
  have hd6 : ∀ u : Fin 8 → ℝ,
      2 * ∑ L : Fin 120, (u ⬝ᵥ intToReal (wireRoot120 L)) ^ 6 = 1920 * (u ⬝ᵥ u) ^ 3 := by
    intro u
    have hpow := wireRoot120_sum_eq_canon u 3
    rw [show 2 * 3 = 6 by norm_num] at hpow
    rw [hpow, show canon120VecList = canonD8VecList ++ canonSPlusVecList from rfl,
      List.map_append, List.sum_append]
    have hd8 : (canonD8VecList.map fun w => (u ⬝ᵥ intToReal w) ^ 6).sum =
        1920 * (u ⬝ᵥ u) * (∑ i : Fin 8, u i ^ 4) - 1024 * ∑ i : Fin 8, u i ^ 6 := by
      rw [d8_sum_expand u 3]
      simp [dotProduct, Fin.sum_univ_eight]
      ring
    have hsp : (canonSPlusVecList.map fun w => (u ⬝ᵥ intToReal w) ^ 6).sum =
        960 * (u ⬝ᵥ u) ^ 3 - 1920 * (u ⬝ᵥ u) * (∑ i : Fin 8, u i ^ 4) +
          1024 * ∑ i : Fin 8, u i ^ 6 := by
      have hs := sPlus_sum_eq_all8 u 3 (by norm_num)
      rw [show 2 * 3 = 6 by norm_num, sum_signs_pow6 8 u] at hs
      have hdot : ∑ i : Fin 8, u i ^ 2 = u ⬝ᵥ u := by simp [dotProduct, sq]
      rw [hdot] at hs
      linarith
    rw [hd8, hsp]; ring
  have hd8_fail : ¬ ∃ c : ℝ, ∀ u : Fin 8 → ℝ,
      2 * ∑ L : Fin 120, (u ⬝ᵥ intToReal (wireRoot120 L)) ^ 8 = c * (u ⬝ᵥ u) ^ 4 := by
    rintro ⟨c, hc⟩
    have hfold_sum : ∀ (f : Fin 120 → ℤ),
        (List.finRange 120).foldl (fun acc L => acc + f L) 0 = ∑ L : Fin 120, f L := by
      intro f
      have hgen : ∀ (xs : List (Fin 120)) (a : ℤ),
          xs.foldl (fun acc L => acc + f L) a = a + (xs.map f).sum := by
        intro xs a
        induction xs generalizing a with
        | nil => simp
        | cons x xs ih => simp [List.foldl_cons, ih, add_assoc]
      rw [hgen, zero_add, ← Fin.sum_univ_def]
    have h_ax := hc (Pi.single 0 (1 : ℝ))
    have h_dg := hc ![1, 1, 0, 0, 0, 0, 0, 0]
    have hax_val : 2 * ∑ L : Fin 120, ((Pi.single 0 (1 : ℝ) : Fin 8 → ℝ) ⬝ᵥ intToReal (wireRoot120 L)) ^ 8 = 7296 := by
      have h1 : ∀ L : Fin 120, ((Pi.single 0 (1 : ℝ) : Fin 8 → ℝ) ⬝ᵥ intToReal (wireRoot120 L)) ^ 8 =
          (((wireRoot120 L 0) ^ 8 : ℤ) : ℝ) := fun L => by
        simp [dotProduct, intToReal, Fin.sum_univ_eight]
      simp_rw [h1, ← Int.cast_sum]
      have hZ := deg8_counterexample_bool.1
      rw [hfold_sum] at hZ
      exact_mod_cast hZ
    have hdg_val : 2 * ∑ L : Fin 120, ((![1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) ⬝ᵥ intToReal (wireRoot120 L)) ^ 8 = 159744 := by
      have h1 : ∀ L : Fin 120, ((![1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) ⬝ᵥ intToReal (wireRoot120 L)) ^ 8 =
          ((((wireRoot120 L 0 + wireRoot120 L 1) ^ 8 : ℤ)) : ℝ) := fun L => by
        simp [dotProduct, intToReal, Fin.sum_univ_eight]
      simp_rw [h1, ← Int.cast_sum]
      have hZ := deg8_counterexample_bool.2
      rw [hfold_sum] at hZ
      exact_mod_cast hZ
    have hax_nrm : (Pi.single 0 (1 : ℝ) : Fin 8 → ℝ) ⬝ᵥ Pi.single 0 (1 : ℝ) = 1 := by
      simp [dotProduct, Fin.sum_univ_eight]
    have hdg_nrm : (![1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) ⬝ᵥ ![1, 1, 0, 0, 0, 0, 0, 0] = 2 := by
      simp [dotProduct, Fin.sum_univ_eight]; norm_num
    rw [hax_val, hax_nrm] at h_ax
    rw [hdg_val, hdg_nrm] at h_dg
    linarith
  have hpol2 : ∀ u v : Fin 8 → ℝ,
      ∑ L : Fin 120, (u ⬝ᵥ eLine L) ^ 4 * (v ⬝ᵥ eLine L) ^ 2 =
        (3 / 2 : ℝ) * (u ⬝ᵥ u) * (u ⬝ᵥ v) ^ 2 + (3 / 8 : ℝ) * (u ⬝ᵥ u) ^ 2 * (v ⬝ᵥ v) := by
    intro u v
    have he6 : ∀ x : Fin 8 → ℝ, ∑ L : Fin 120, (x ⬝ᵥ eLine L) ^ 6 = (15 / 8 : ℝ) * (x ⬝ᵥ x) ^ 3 := by
      intro x
      have hterm : ∀ L : Fin 120, (x ⬝ᵥ eLine L) ^ 6 =
          (1 / 512 : ℝ) * (x ⬝ᵥ intToReal (wireRoot120 L)) ^ 6 := fun L => by
        unfold eLine
        rw [dotProduct_smul, smul_eq_mul, mul_pow]
        have hs : ((1 / Real.sqrt 8 : ℝ) ^ 6) = 1 / 512 := by
          have hsq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
          have h8 : (Real.sqrt 8) ^ 2 = 8 := by rw [sq, hsq]
          have h6 : (Real.sqrt 8) ^ 6 = 512 := by
            calc (Real.sqrt 8) ^ 6 = ((Real.sqrt 8) ^ 2) ^ 3 := by ring
              _ = 8 ^ 3 := by rw [h8]
              _ = 512 := by norm_num
          rw [div_pow, one_pow, h6]
        rw [hs]
      simp_rw [hterm, ← Finset.mul_sum]
      linarith [hd6 x]
    let c2 : ℝ := 15 * ∑ L : Fin 120, (u ⬝ᵥ eLine L) ^ 4 * (v ⬝ᵥ eLine L) ^ 2
    let c4 : ℝ := 15 * ∑ L : Fin 120, (u ⬝ᵥ eLine L) ^ 2 * (v ⬝ᵥ eLine L) ^ 4
    let c6 : ℝ := ∑ L : Fin 120, (v ⬝ᵥ eLine L) ^ 6
    let d2 : ℝ := 15 * ((3 / 2 : ℝ) * (u ⬝ᵥ u) * (u ⬝ᵥ v) ^ 2 + (3 / 8 : ℝ) * (u ⬝ᵥ u) ^ 2 * (v ⬝ᵥ v))
    let d4 : ℝ := 15 * ((3 / 2 : ℝ) * (v ⬝ᵥ v) * (u ⬝ᵥ v) ^ 2 + (3 / 8 : ℝ) * (v ⬝ᵥ v) ^ 2 * (u ⬝ᵥ u))
    let d6 : ℝ := (15 / 8 : ℝ) * (v ⬝ᵥ v) ^ 3
    have heval : ∀ t : ℝ,
        (∑ L : Fin 120, ((u + t • v) ⬝ᵥ eLine L) ^ 6) +
        (∑ L : Fin 120, ((u + (-t) • v) ⬝ᵥ eLine L) ^ 6) -
        2 * (∑ L : Fin 120, (u ⬝ᵥ eLine L) ^ 6) =
        2 * c2 * t ^ 2 + 2 * c4 * t ^ 4 + 2 * c6 * t ^ 6 := by
      intro t
      have hl : ∀ L : Fin 120,
          ((u + t • v) ⬝ᵥ eLine L) ^ 6 + ((u + (-t) • v) ⬝ᵥ eLine L) ^ 6 - 2 * (u ⬝ᵥ eLine L) ^ 6 =
          2 * (15 * ((u ⬝ᵥ eLine L) ^ 4 * (v ⬝ᵥ eLine L) ^ 2)) * t ^ 2 +
          2 * (15 * ((u ⬝ᵥ eLine L) ^ 2 * (v ⬝ᵥ eLine L) ^ 4)) * t ^ 4 +
          2 * ((v ⬝ᵥ eLine L) ^ 6) * t ^ 6 := fun L => by
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
      have hsum := Finset.sum_congr rfl fun L (_ : L ∈ Finset.univ) => hl L
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum] at hsum
      dsimp [c2, c4, c6]
      linarith
    have hrhs : ∀ t : ℝ,
        (15 / 8 : ℝ) * ((u + t • v) ⬝ᵥ (u + t • v)) ^ 3 +
        (15 / 8 : ℝ) * ((u + (-t) • v) ⬝ᵥ (u + (-t) • v)) ^ 3 -
        2 * ((15 / 8 : ℝ) * (u ⬝ᵥ u) ^ 3) =
        2 * d2 * t ^ 2 + 2 * d4 * t ^ 4 + 2 * d6 * t ^ 6 := by
      intro t
      have huv : ∀ s : ℝ, (u + s • v) ⬝ᵥ (u + s • v) =
          (u ⬝ᵥ u) + 2 * s * (u ⬝ᵥ v) + s ^ 2 * (v ⬝ᵥ v) := fun s => by
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [dotProduct_comm v u]
        ring
      rw [huv t, huv (-t)]
      dsimp [d2, d4, d6]
      ring
    have hmatch : ∀ t : ℝ,
        2 * c2 * t ^ 2 + 2 * c4 * t ^ 4 + 2 * c6 * t ^ 6 =
        2 * d2 * t ^ 2 + 2 * d4 * t ^ 4 + 2 * d6 * t ^ 6 := fun t => by
      rw [← heval t, ← hrhs t, he6 (u + t • v), he6 (u + (-t) • v), he6 u]
    have h1 := hmatch 1
    have h2 := hmatch 2
    have h3 := hmatch 3
    have hc2_eq : c2 = d2 := by linarith
    dsimp [c2, d2] at hc2_eq
    linarith
  have htens : ∀ (M : Matrix (Fin 8) (Fin 8) ℝ) (u : Fin 8 → ℝ),
      ∑ L : Fin 120, (u ⬝ᵥ eLine L) ^ 4 * bornWeight M L =
        (3 / 2 : ℝ) * (u ⬝ᵥ u) * (u ⬝ᵥ (M *ᵥ u)) + (3 / 8 : ℝ) * (u ⬝ᵥ u) ^ 2 * Matrix.trace M := by
    intro M u
    have hij : ∀ i j : Fin 8,
        ∑ L : Fin 120, (u ⬝ᵥ eLine L) ^ 4 * (eLine L i * eLine L j) =
          (3 / 2 : ℝ) * (u ⬝ᵥ u) * (u i * u j) +
          (3 / 8 : ℝ) * (u ⬝ᵥ u) ^ 2 * (if i = j then 1 else 0) := by
      intro i j
      have hp := hpol2 u (Pi.single i 1 + Pi.single j 1)
      have hm := hpol2 u (Pi.single i 1 - Pi.single j 1)
      have hdot_p : ∀ w : Fin 8 → ℝ, (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ w = w i + w j := fun w => by
        simp [add_dotProduct]
      have hdot_m : ∀ w : Fin 8 → ℝ, (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ w = w i - w j := fun w => by
        simp [sub_dotProduct]
      have hdot_u_p : u ⬝ᵥ (Pi.single i (1 : ℝ) + Pi.single j 1) = u i + u j := by
        rw [dotProduct_comm, hdot_p]
      have hdot_u_m : u ⬝ᵥ (Pi.single i (1 : ℝ) - Pi.single j 1) = u i - u j := by
        rw [dotProduct_comm, hdot_m]
      have hvv_p : (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ (Pi.single i 1 + Pi.single j 1) =
          2 + 2 * (if i = j then (1 : ℝ) else 0) := by
        rw [hdot_p]
        by_cases h : i = j
        · rw [ite_eq_left h]; subst h; simp only [Pi.add_apply, Pi.single_eq_same]; norm_num
        · rw [ite_eq_right h]; simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h,
            Pi.single_eq_of_ne (Ne.symm h)]; norm_num
      have hvv_m : (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ (Pi.single i 1 - Pi.single j 1) =
          2 - 2 * (if i = j then (1 : ℝ) else 0) := by
        rw [hdot_m]
        by_cases h : i = j
        · rw [ite_eq_left h]; subst h; simp only [Pi.sub_apply, Pi.single_eq_same]; norm_num
        · rw [ite_eq_right h]; simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h,
            Pi.single_eq_of_ne (Ne.symm h)]; norm_num
      rw [hdot_u_p, hvv_p] at hp
      rw [hdot_u_m, hvv_m] at hm
      simp_rw [hdot_p] at hp
      simp_rw [hdot_m] at hm
      have hsub : (∑ L : Fin 120, (u ⬝ᵥ eLine L) ^ 4 * (eLine L i + eLine L j) ^ 2) -
          (∑ L : Fin 120, (u ⬝ᵥ eLine L) ^ 4 * (eLine L i - eLine L j) ^ 2) =
          4 * ∑ L : Fin 120, (u ⬝ᵥ eLine L) ^ 4 * (eLine L i * eLine L j) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L _ => by ring
      linarith
    calc ∑ L : Fin 120, (u ⬝ᵥ eLine L) ^ 4 * bornWeight M L
        = ∑ L : Fin 120, ∑ i : Fin 8, ∑ j : Fin 8,
            M i j * ((u ⬝ᵥ eLine L) ^ 4 * (eLine L i * eLine L j)) := by
            refine Finset.sum_congr rfl fun L _ => ?_
            simp only [bornWeight, dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin 8, ∑ j : Fin 8,
            M i j * ∑ L : Fin 120, (u ⬝ᵥ eLine L) ^ 4 * (eLine L i * eLine L j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin 8, ∑ j : Fin 8,
            M i j * ((3 / 2 : ℝ) * (u ⬝ᵥ u) * (u i * u j) +
              (3 / 8 : ℝ) * (u ⬝ᵥ u) ^ 2 * (if i = j then 1 else 0)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hij i j]
      _ = (3 / 2 : ℝ) * (u ⬝ᵥ u) * (∑ i : Fin 8, ∑ j : Fin 8, u i * M i j * u j) +
            (3 / 8 : ℝ) * (u ⬝ᵥ u) ^ 2 * (∑ i : Fin 8, ∑ j : Fin 8, M i j * if i = j then 1 else 0) := by
            have hsp : ∀ i j : Fin 8,
                M i j * ((3 / 2 : ℝ) * (u ⬝ᵥ u) * (u i * u j) +
                  (3 / 8 : ℝ) * (u ⬝ᵥ u) ^ 2 * (if i = j then 1 else 0)) =
                (3 / 2 : ℝ) * (u ⬝ᵥ u) * (u i * M i j * u j) +
                (3 / 8 : ℝ) * (u ⬝ᵥ u) ^ 2 * (M i j * (if i = j then 1 else 0)) := fun i j => by ring
            simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (3 / 2 : ℝ) * (u ⬝ᵥ u) * (u ⬝ᵥ (M *ᵥ u)) + (3 / 8 : ℝ) * (u ⬝ᵥ u) ^ 2 * Matrix.trace M := by
            congr 1
            · congr 1
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            · congr 1
              simp only [Matrix.trace, Matrix.diag]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Ne.symm hji]
              · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hlb : ∀ M : Matrix (Fin 8) (Fin 8) ℝ,
      Matrix.trace M = 1 → (∀ L : Fin 120, 0 ≤ bornWeight M L) →
      ∀ u : Fin 8 → ℝ, -(1 / 4 : ℝ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u) := by
    intro M hTr hMpos u
    by_cases hu0 : u ⬝ᵥ u = 0
    · have hu_zero : u = 0 := by
        ext i
        have hle : u i ^ 2 ≤ u ⬝ᵥ u := by
          unfold dotProduct
          rw [sq]
          exact Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
        have hsq0 : u i ^ 2 = 0 := le_antisymm (hle.trans hu0.le) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      rw [hu_zero]; simp
    · have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
      have hu_pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      have hsum_pos : 0 ≤ ∑ L : Fin 120, (u ⬝ᵥ eLine L) ^ 4 * bornWeight M L :=
        Finset.sum_nonneg fun L _ => mul_nonneg (by positivity) (hMpos L)
      rw [htens M u, hTr, mul_one] at hsum_pos
      nlinarith
  exact ⟨hd2, hd4, hd6, hd8_fail, htens, hlb⟩

/-! ## §5 Complex-Time `30`-Tick `E_8` Coil Born Uniqueness & Resonant Sorkin `I_3` (`CRY-096`) -/

/-- The `8` Coxeter exponents of `E_8` (`{1, 7, 11, 13, 17, 19, 23, 29}`). -/
def coxeterExponents8 : Finset ℤ := {1, 7, 11, 13, 17, 19, 23, 29}

/-- Complex-time `30`-tick `E_8` coil mode `exp(2 * pi * I * m * t / 30)`. -/
noncomputable def coilMode (m : ℤ) (t : Fin 30) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / 30)

/-- Discrete `30`-tick coil `L^p` average `(1 / 30) * sum_{t=0}^{29} ||psi t||^p`. -/
noncomputable def coilAvg (p : ℝ) (ψ : Fin 30 → ℂ) : ℝ :=
  (1 / 30 : ℝ) * ∑ t : Fin 30, ‖ψ t‖ ^ p

/-- Sorkin three-slit functional `I_3` on the `30`-tick coil for exponent `p`. -/
noncomputable def coilSorkinI3 (p : ℝ) (ψ₁ ψ₂ ψ₃ : Fin 30 → ℂ) : ℝ :=
  coilAvg p (ψ₁ + ψ₂ + ψ₃) - coilAvg p (ψ₁ + ψ₂) -
    coilAvg p (ψ₁ + ψ₃) - coilAvg p (ψ₂ + ψ₃) +
    coilAvg p ψ₁ + coilAvg p ψ₂ + coilAvg p ψ₃

private lemma rpow_two_real (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
  simp

private lemma rpow_four_real (x : ℝ) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
  simp

private lemma coilMode_norm (m : ℤ) (t : Fin 30) : ‖coilMode m t‖ = 1 := by
  unfold coilMode
  rw [show (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / 30 : ℂ) =
      (((2 * Real.pi * (m : ℝ) * (t.1 : ℝ) / 30 : ℝ) : ℂ)) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma coilMode_star (m : ℤ) (t : Fin 30) : star (coilMode m t) = coilMode (-m) t := by
  unfold coilMode
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast]
  push_cast
  ring

private lemma coilMode_mul (m₁ m₂ : ℤ) (t : Fin 30) :
    coilMode m₁ t * coilMode m₂ t = coilMode (m₁ + m₂) t := by
  unfold coilMode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma coilMode_zero (t : Fin 30) : coilMode 0 t = 1 := by
  simp [coilMode]

private lemma coilMode_sum_zero {m : ℤ} (hm : ¬ (30 ∣ m)) :
    ∑ t : Fin 30, coilMode m t = 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / 30)
  have hmode : ∀ t : Fin 30, coilMode m t = z ^ t.1 := fun t => by
    dsimp [coilMode, z]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hmode]
  have hz30 : z ^ 30 = 1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    refine Complex.exp_eq_one_iff.mpr ⟨m, ?_⟩
    push_cast
    ring
  have hzne : z ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have hmul : (m : ℂ) * (2 * Real.pi * Complex.I) =
        ((30 * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      linear_combination 30 * hn
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      exact Complex.I_ne_zero
    have hmn : (m : ℂ) = ((30 * n : ℤ) : ℂ) := mul_right_cancel₀ hpi hmul
    have hmnZ : m = 30 * n := Int.cast_injective hmn
    exact hm ⟨n, hmnZ⟩
  have hgeom : ∀ (n : ℕ), (z - 1) * ∑ k ∈ Finset.range n, z ^ k = z ^ n - 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have h30 : (z - 1) * ∑ t : Fin 30, z ^ t.1 = 0 := by
    rw [Fin.sum_univ_eq_sum_range, hgeom 30, hz30, sub_self]
  rcases mul_eq_zero.mp h30 with h0 | hsum
  · exact absurd (sub_eq_zero.mp h0) hzne
  · exact hsum

private theorem coxeter56_orthog_ok :
    (∀ m₁ ∈ coxeterExponents8, ∀ m₂ ∈ coxeterExponents8, m₁ ≠ m₂ →
      ¬ (30 ∣ m₁ - m₂) ∧ ¬ (30 ∣ 2 * (m₁ - m₂))) := by
  decide

private lemma norm_sq_cast_C (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]

private lemma norm_sq_eq_star_mul_re (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  have hR := congrArg Complex.re (norm_sq_cast_C z)
  rw [Complex.ofReal_re] at hR
  exact hR

private lemma sorkin_four_pointwise (A B C : ℂ) :
    ‖A + B + C‖ ^ 4 - ‖A + B‖ ^ 4 - ‖A + C‖ ^ 4 - ‖B + C‖ ^ 4 +
      ‖A‖ ^ 4 + ‖B‖ ^ 4 + ‖C‖ ^ 4 =
      ((4 : ℂ) * ((star A * A) * (B * star C + star B * C) +
        (star B * B) * (A * star C + star A * C) +
        (star C * C) * (A * star B + star A * B)) +
      (2 : ℂ) * (A ^ 2 * star B * star C + (star A) ^ 2 * B * C +
        B ^ 2 * star A * star C + (star B) ^ 2 * A * C +
        C ^ 2 * star A * star B + (star C) ^ 2 * A * B)).re := by
  have h4C : ∀ z : ℂ, ((‖z‖ ^ 4 : ℝ) : ℂ) = (star z * z) ^ 2 := fun z => by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.ofReal_pow, norm_sq_cast_C]
  have hC : ((‖A + B + C‖ ^ 4 - ‖A + B‖ ^ 4 - ‖A + C‖ ^ 4 - ‖B + C‖ ^ 4 +
        ‖A‖ ^ 4 + ‖B‖ ^ 4 + ‖C‖ ^ 4 : ℝ) : ℂ) =
      (4 : ℂ) * ((star A * A) * (B * star C + star B * C) +
        (star B * B) * (A * star C + star A * C) +
        (star C * C) * (A * star B + star A * B)) +
      (2 : ℂ) * (A ^ 2 * star B * star C + (star A) ^ 2 * B * C +
        B ^ 2 * star A * star C + (star B) ^ 2 * A * C +
        C ^ 2 * star A * star B + (star C) ^ 2 * A * B) := by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, h4C, star_add]
    ring
  simpa only [Complex.ofReal_re] using congrArg Complex.re hC

/-- **Complex-Time `30`-Tick `E_8` Coil Born Uniqueness (`CRY-096`):**
1. **`p = 2` Exact Additivity:** for ALL `a, b : C` and ALL `m_1, m_2` with `!(30 | m_1 - m_2)`,
   `coilAvg 2 (a * mode m_1 + b * mode m_2) = ||a||^2 + ||b||^2`.
2. **All-`p : R` Uniqueness on Genuine Coxeter Pair `(1, 11)`:**
   `coilAvg p (mode 1 + mode 11) = (2^p + 2) / 3`, matching `||1||^p + ||1||^p = 2` iff `p = 2`.
3. **Exact `p = 4` Failure across ALL `56` Distinct Coxeter Pairs:**
   `coilAvg 4 (a * mode m_1 + b * mode m_2) = ||a||^4 + ||b||^4 + 4 ||a||^2 ||b||^2`.
4. **Sorkin Three-Slit Test:**
   `coilSorkinI3 2 psi1 psi2 psi3 = 0` identically for ALL `psi1, psi2, psi3`, whereas on the
   resonant `E_8` Coxeter triple `(1, 7, 13)` (`1 + 13 = 2 * 7`), `p = 4` violates `I_3 = 0`
   by exact `4 * (a * c * (star b)^2).re` (`4 != 0` at `a = b = c = 1`). -/
theorem E8_coil_born_rule_unique :
    (∀ m₁ m₂ : ℤ, ¬ (30 ∣ m₁ - m₂) → ∀ a b : ℂ,
      coilAvg 2 (fun t => a * coilMode m₁ t + b * coilMode m₂ t) = ‖a‖ ^ 2 + ‖b‖ ^ 2) ∧
    (∀ p : ℝ, coilAvg p (fun t => coilMode 1 t + coilMode 11 t) = (2 ^ p + 2) / 3 ∧
      (coilAvg p (fun t => coilMode 1 t + coilMode 11 t) = ‖(1 : ℂ)‖ ^ p + ‖(1 : ℂ)‖ ^ p ↔ p = 2)) ∧
    (∀ m₁ ∈ coxeterExponents8, ∀ m₂ ∈ coxeterExponents8, m₁ ≠ m₂ → ∀ a b : ℂ,
      coilAvg 4 (fun t => a * coilMode m₁ t + b * coilMode m₂ t) =
        ‖a‖ ^ 4 + ‖b‖ ^ 4 + 4 * ‖a‖ ^ 2 * ‖b‖ ^ 2) ∧
    (∀ ψ₁ ψ₂ ψ₃ : Fin 30 → ℂ, coilSorkinI3 2 ψ₁ ψ₂ ψ₃ = 0) ∧
    (∀ a b c : ℂ,
      coilSorkinI3 4 (fun t => a * coilMode 1 t) (fun t => b * coilMode 7 t)
        (fun t => c * coilMode 13 t) = 4 * (a * c * (star b) ^ 2).re) := by
  have hp2 : ∀ m₁ m₂ : ℤ, ¬ (30 ∣ m₁ - m₂) → ∀ a b : ℂ,
      coilAvg 2 (fun t => a * coilMode m₁ t + b * coilMode m₂ t) = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    intro m₁ m₂ hm a b
    unfold coilAvg
    simp_rw [rpow_two_real]
    have hsumC : ((∑ t : Fin 30, ‖a * coilMode m₁ t + b * coilMode m₂ t‖ ^ 2 : ℝ) : ℂ) =
        (30 : ℂ) * ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, norm_sq_cast_C, star_add, star_mul', coilMode_star]
      have hterm : ∀ t : Fin 30,
          (star a * coilMode (-m₁) t + star b * coilMode (-m₂) t) *
            (a * coilMode m₁ t + b * coilMode m₂ t) =
          (star a * a + star b * b) +
          (a * star b) * coilMode (m₁ - m₂) t +
          (star a * b) * coilMode (m₂ - m₁) t := fun t => by
        have h1 : coilMode (-m₁) t * coilMode m₁ t = 1 := by
          rw [coilMode_mul, neg_add_cancel, coilMode_zero]
        have h2 : coilMode (-m₂) t * coilMode m₂ t = 1 := by
          rw [coilMode_mul, neg_add_cancel, coilMode_zero]
        have h12 : coilMode (-m₂) t * coilMode m₁ t = coilMode (m₁ - m₂) t := by
          rw [coilMode_mul]; congr 1; ring
        have h21 : coilMode (-m₁) t * coilMode m₂ t = coilMode (m₂ - m₁) t := by
          rw [coilMode_mul]; congr 1; ring
        calc (star a * coilMode (-m₁) t + star b * coilMode (-m₂) t) *
              (a * coilMode m₁ t + b * coilMode m₂ t)
            = star a * a * (coilMode (-m₁) t * coilMode m₁ t) +
              star b * b * (coilMode (-m₂) t * coilMode m₂ t) +
              (a * star b) * (coilMode (-m₂) t * coilMode m₁ t) +
              (star a * b) * (coilMode (-m₁) t * coilMode m₂ t) := by ring
          _ = (star a * a + star b * b) + (a * star b) * coilMode (m₁ - m₂) t +
              (star a * b) * coilMode (m₂ - m₁) t := by rw [h1, h2, h12, h21]; ring
      have hc1 : ∀ (k : ℂ) {m : ℤ}, ¬ (30 ∣ m) →
          (∑ t : Fin 30, k * coilMode m t) = 0 := fun k m hm => by
        rw [← Finset.mul_sum, coilMode_sum_zero hm, mul_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hm21 : ¬ (30 ∣ m₂ - m₁) := fun ⟨k, hk⟩ => hm ⟨-k, by linarith⟩
      rw [hc1 _ hm, hc1 _ hm21, add_zero, add_zero]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [Complex.ofReal_add, norm_sq_cast_C]
      push_cast; ring
    have hsumR := congrArg Complex.re hsumC
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hsumR
    have h30 : ((30 : ℂ).re) = 30 := by norm_num
    rw [h30] at hsumR
    rw [hsumR]
    ring
  have hcox11 : ∀ p : ℝ, coilAvg p (fun t => coilMode 1 t + coilMode 11 t) = (2 ^ p + 2) / 3 ∧
      (coilAvg p (fun t => coilMode 1 t + coilMode 11 t) = ‖(1 : ℂ)‖ ^ p + ‖(1 : ℂ)‖ ^ p ↔ p = 2) := by
    intro p
    have hnorm : ∀ t : Fin 30, ‖coilMode 1 t + coilMode 11 t‖ =
        if t.1 % 3 = 0 then 2 else 1 := by
      intro t
      have hfac : coilMode 1 t + coilMode 11 t = coilMode 1 t * (1 + coilMode 10 t) := by
        rw [mul_add, mul_one, coilMode_mul]; norm_num
      rw [hfac, norm_mul, coilMode_norm, one_mul]
      have hmod10 : coilMode 10 t =
          Complex.exp (((2 * Real.pi * ((t.1 % 3 : ℕ) : ℝ) / 3 : ℝ)) * Complex.I) := by
        unfold coilMode
        have htdiv : (t.1 : ℤ) = 3 * ((t.1 / 3 : ℕ) : ℤ) + ((t.1 % 3 : ℕ) : ℤ) := by
          have := Nat.div_add_mod t.1 3; omega
        have hexp : 2 * Real.pi * Complex.I * ((10 : ℤ) : ℂ) * (t.1 : ℂ) / 30 =
            (((2 * Real.pi * ((t.1 % 3 : ℕ) : ℝ) / 3 : ℝ) : ℂ) * Complex.I) +
            ((t.1 / 3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have htC : (t.1 : ℂ) = 3 * ((t.1 / 3 : ℕ) : ℂ) + ((t.1 % 3 : ℕ) : ℂ) := by
            exact_mod_cast htdiv
          rw [htC]; push_cast; ring
        have hexp1 : Complex.exp (((t.1 / 3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
          Complex.exp_eq_one_iff.mpr ⟨((t.1 / 3 : ℕ) : ℤ), by push_cast; rfl⟩
        rw [hexp, Complex.exp_add, hexp1, mul_one]
      rw [hmod10]
      rcases Nat.mod_lt t.1 (by norm_num : 0 < 3) with hlt
      interval_cases hr : t.1 % 3
      · simp; norm_num
      · rw [ite_eq_right (by omega)]
        have he1 : 1 + Complex.exp (((2 * Real.pi * ((1 : ℕ) : ℝ) / 3 : ℝ)) * Complex.I) =
            ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
          rw [Complex.exp_ofReal_mul_I]
          have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 := by ring
          rw [harg, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
          push_cast; ring
        rw [he1]
        have hnsq : ‖((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
            Complex.mul_im, mul_one, zero_add]
          have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
          nlinarith [hs3]
        nlinarith [norm_nonneg (((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)]
      · rw [ite_eq_right (by omega)]
        have he2 : 1 + Complex.exp (((2 * Real.pi * ((2 : ℕ) : ℝ) / 3 : ℝ)) * Complex.I) =
            ((1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
          rw [Complex.exp_ofReal_mul_I]
          have harg : 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi := by ring
          rw [harg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
          push_cast; ring
        rw [he2]
        have hnsq : ‖((1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, Complex.sub_im,
            Complex.mul_im, mul_one, zero_sub]
          have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
          nlinarith [hs3]
        nlinarith [norm_nonneg (((1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)]
    have hcard0 : (Finset.univ.filter fun t : Fin 30 => t.1 % 3 = 0).card = 10 := by decide
    have hcard1 : (Finset.univ.filter fun t : Fin 30 => ¬ t.1 % 3 = 0).card = 20 := by decide
    have havg : coilAvg p (fun t => coilMode 1 t + coilMode 11 t) = (2 ^ p + 2) / 3 := by
      unfold coilAvg
      have hterm : ∀ t : Fin 30, ‖coilMode 1 t + coilMode 11 t‖ ^ p =
          if t.1 % 3 = 0 then (2 : ℝ) ^ p else 1 := fun t => by
        rw [hnorm t]
        by_cases h0 : t.1 % 3 = 0 <;> simp [h0]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const, hcard0, hcard1, nsmul_eq_mul]
      ring
    refine ⟨havg, ?_⟩
    rw [havg, norm_one, Real.one_rpow]
    constructor
    · intro heq
      have h2p : (2 : ℝ) ^ p = 4 := by linarith
      have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      rw [← h22, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num)] at h2p
      have hlog := Real.exp_injective h2p
      exact mul_left_cancel₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' hlog
    · rintro rfl
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
  have hp4_56 : ∀ m₁ ∈ coxeterExponents8, ∀ m₂ ∈ coxeterExponents8, m₁ ≠ m₂ → ∀ a b : ℂ,
      coilAvg 4 (fun t => a * coilMode m₁ t + b * coilMode m₂ t) =
        ‖a‖ ^ 4 + ‖b‖ ^ 4 + 4 * ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    intro m₁ hm₁ m₂ hm₂ hne a b
    obtain ⟨h1, h2⟩ := coxeter56_orthog_ok m₁ hm₁ m₂ hm₂ hne
    unfold coilAvg
    simp_rw [rpow_four_real]
    have hsumC : ((∑ t : Fin 30, ‖a * coilMode m₁ t + b * coilMode m₂ t‖ ^ 4 : ℝ) : ℂ) =
        (30 : ℂ) * ((‖a‖ ^ 4 + ‖b‖ ^ 4 + 4 * ‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) := by
      have h4C : ∀ z : ℂ, ((‖z‖ ^ 4 : ℝ) : ℂ) = (star z * z) ^ 2 := fun z => by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.ofReal_pow, norm_sq_cast_C]
      simp only [Complex.ofReal_sum, h4C, star_add, star_mul', coilMode_star]
      let d := m₁ - m₂
      have hterm : ∀ t : Fin 30,
          ((star a * coilMode (-m₁) t + star b * coilMode (-m₂) t) *
            (a * coilMode m₁ t + b * coilMode m₂ t)) ^ 2 =
          ((star a * a + star b * b) ^ 2 + 2 * (star a * a) * (star b * b)) +
          (2 * (star a * a + star b * b) * (a * star b)) * coilMode d t +
          (2 * (star a * a + star b * b) * (star a * b)) * coilMode (-d) t +
          (a * star b) ^ 2 * coilMode (2 * d) t +
          (star a * b) ^ 2 * coilMode (-(2 * d)) t := fun t => by
        have h11 : coilMode (-m₁) t * coilMode m₁ t = 1 := by
          rw [coilMode_mul, neg_add_cancel, coilMode_zero]
        have h22 : coilMode (-m₂) t * coilMode m₂ t = 1 := by
          rw [coilMode_mul, neg_add_cancel, coilMode_zero]
        have hd1 : coilMode (-m₂) t * coilMode m₁ t = coilMode d t := by
          rw [coilMode_mul]; congr 1; dsimp [d]; ring
        have hd2 : coilMode (-m₁) t * coilMode m₂ t = coilMode (-d) t := by
          rw [coilMode_mul]; congr 1; dsimp [d]; ring
        have hmul0 : coilMode d t * coilMode (-d) t = 1 := by
          rw [coilMode_mul, add_neg_cancel, coilMode_zero]
        have hmul_p : coilMode d t * coilMode d t = coilMode (2 * d) t := by
          rw [coilMode_mul]; congr 1; ring
        have hmul_m : coilMode (-d) t * coilMode (-d) t = coilMode (-(2 * d)) t := by
          rw [coilMode_mul]; congr 1; ring
        calc ((star a * coilMode (-m₁) t + star b * coilMode (-m₂) t) *
                (a * coilMode m₁ t + b * coilMode m₂ t)) ^ 2
            = ((star a * a + star b * b) +
                (a * star b) * coilMode d t + (star a * b) * coilMode (-d) t) ^ 2 := by
                have hbase : (star a * coilMode (-m₁) t + star b * coilMode (-m₂) t) *
                    (a * coilMode m₁ t + b * coilMode m₂ t) =
                    (star a * a + star b * b) +
                    (a * star b) * coilMode d t + (star a * b) * coilMode (-d) t := by
                  calc (star a * coilMode (-m₁) t + star b * coilMode (-m₂) t) *
                        (a * coilMode m₁ t + b * coilMode m₂ t)
                      = star a * a * (coilMode (-m₁) t * coilMode m₁ t) +
                        star b * b * (coilMode (-m₂) t * coilMode m₂ t) +
                        (a * star b) * (coilMode (-m₂) t * coilMode m₁ t) +
                        (star a * b) * (coilMode (-m₁) t * coilMode m₂ t) := by ring
                    _ = (star a * a + star b * b) +
                        (a * star b) * coilMode d t + (star a * b) * coilMode (-d) t := by
                        rw [h11, h22, hd1, hd2]; ring
                rw [hbase]
          _ = ((star a * a + star b * b) ^ 2 +
                2 * (a * star b) * (star a * b) * (coilMode d t * coilMode (-d) t)) +
                2 * (star a * a + star b * b) * (a * star b) * coilMode d t +
                2 * (star a * a + star b * b) * (star a * b) * coilMode (-d) t +
                (a * star b) ^ 2 * (coilMode d t * coilMode d t) +
                (star a * b) ^ 2 * (coilMode (-d) t * coilMode (-d) t) := by ring
          _ = _ := by rw [hmul0, hmul_p, hmul_m]; ring
      have hn_d : ¬ (30 ∣ -d) := fun ⟨k, hk⟩ => h1 ⟨-k, by dsimp [d] at hk ⊢; linarith⟩
      have hn_2d : ¬ (30 ∣ -(2 * d)) := fun ⟨k, hk⟩ => h2 ⟨-k, by dsimp [d] at hk ⊢; linarith⟩
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [coilMode_sum_zero h1, coilMode_sum_zero hn_d, coilMode_sum_zero h2,
        coilMode_sum_zero hn_2d]
      simp only [mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have ha4 : ((‖a‖ ^ 4 : ℝ) : ℂ) = (star a * a) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.ofReal_pow, norm_sq_cast_C]
      have hb4 : ((‖b‖ ^ 4 : ℝ) : ℂ) = (star b * b) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.ofReal_pow, norm_sq_cast_C]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, ha4, hb4,
        norm_sq_cast_C]
      push_cast; ring
    have hsumR := congrArg Complex.re hsumC
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hsumR
    have h30 : ((30 : ℂ).re) = 30 := by norm_num
    rw [h30] at hsumR
    rw [hsumR]
    ring
  have hs2 : ∀ ψ₁ ψ₂ ψ₃ : Fin 30 → ℂ, coilSorkinI3 2 ψ₁ ψ₂ ψ₃ = 0 := by
    intro ψ₁ ψ₂ ψ₃
    unfold coilSorkinI3 coilAvg
    simp_rw [rpow_two_real]
    have hcomb : (∑ t : Fin 30, ‖(ψ₁ + ψ₂ + ψ₃) t‖ ^ 2) -
        (∑ t : Fin 30, ‖(ψ₁ + ψ₂) t‖ ^ 2) -
        (∑ t : Fin 30, ‖(ψ₁ + ψ₃) t‖ ^ 2) -
        (∑ t : Fin 30, ‖(ψ₂ + ψ₃) t‖ ^ 2) +
        (∑ t : Fin 30, ‖ψ₁ t‖ ^ 2) +
        (∑ t : Fin 30, ‖ψ₂ t‖ ^ 2) +
        (∑ t : Fin 30, ‖ψ₃ t‖ ^ 2) = 0 := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Pi.add_apply]
      exact Finset.sum_eq_zero fun t _ => sorkin_pointwise (ψ₁ t) (ψ₂ t) (ψ₃ t)
    linarith
  have hs4 : ∀ a b c : ℂ,
      coilSorkinI3 4 (fun t => a * coilMode 1 t) (fun t => b * coilMode 7 t)
        (fun t => c * coilMode 13 t) = 4 * (a * c * (star b) ^ 2).re := by
    intro a b c
    unfold coilSorkinI3 coilAvg
    simp_rw [rpow_four_real]
    have hsum :
        ((∑ t : Fin 30, ‖(a * coilMode 1 t) + (b * coilMode 7 t) + (c * coilMode 13 t)‖ ^ 4) -
        (∑ t : Fin 30, ‖(a * coilMode 1 t) + (b * coilMode 7 t)‖ ^ 4) -
        (∑ t : Fin 30, ‖(a * coilMode 1 t) + (c * coilMode 13 t)‖ ^ 4) -
        (∑ t : Fin 30, ‖(b * coilMode 7 t) + (c * coilMode 13 t)‖ ^ 4) +
        (∑ t : Fin 30, ‖a * coilMode 1 t‖ ^ 4) +
        (∑ t : Fin 30, ‖b * coilMode 7 t‖ ^ 4) +
        (∑ t : Fin 30, ‖c * coilMode 13 t‖ ^ 4)) =
        120 * (a * c * (star b) ^ 2).re := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      have hpw : ∀ t : Fin 30,
          (‖a * coilMode 1 t + b * coilMode 7 t + c * coilMode 13 t‖ ^ 4 -
          ‖a * coilMode 1 t + b * coilMode 7 t‖ ^ 4 -
          ‖a * coilMode 1 t + c * coilMode 13 t‖ ^ 4 -
          ‖b * coilMode 7 t + c * coilMode 13 t‖ ^ 4 +
          ‖a * coilMode 1 t‖ ^ 4 + ‖b * coilMode 7 t‖ ^ 4 + ‖c * coilMode 13 t‖ ^ 4) =
          ((4 : ℂ) * (star a * a) * (b * star c * coilMode (-6) t + star b * c * coilMode 6 t) +
          (4 : ℂ) * (star b * b) * (a * star c * coilMode (-12) t + star a * c * coilMode 12 t) +
          (4 : ℂ) * (star c * c) * (a * star b * coilMode (-6) t + star a * b * coilMode 6 t) +
          (2 : ℂ) * (a ^ 2 * star b * star c * coilMode (-18) t +
            (star a) ^ 2 * b * c * coilMode 18 t +
            b ^ 2 * star a * star c +
            (star b) ^ 2 * a * c +
            c ^ 2 * star a * star b * coilMode 18 t +
            (star c) ^ 2 * a * b * coilMode (-18) t)).re := by
        intro t
        rw [sorkin_four_pointwise]
        congr 1
        simp only [star_mul', coilMode_star]
        have h1 : coilMode (-1) t * coilMode 1 t = 1 := by rw [coilMode_mul]; simp [coilMode_zero]
        have h7 : coilMode (-7) t * coilMode 7 t = 1 := by rw [coilMode_mul]; simp [coilMode_zero]
        have h13 : coilMode (-13) t * coilMode 13 t = 1 := by rw [coilMode_mul]; simp [coilMode_zero]
        have h_7_13 : coilMode 7 t * coilMode (-13) t = coilMode (-6) t := by rw [coilMode_mul]; congr 1
        have h_13_7 : coilMode (-7) t * coilMode 13 t = coilMode 6 t := by rw [coilMode_mul]; congr 1
        have h_1_13 : coilMode 1 t * coilMode (-13) t = coilMode (-12) t := by rw [coilMode_mul]; congr 1
        have h_13_1 : coilMode (-1) t * coilMode 13 t = coilMode 12 t := by rw [coilMode_mul]; congr 1
        have h_1_7 : coilMode 1 t * coilMode (-7) t = coilMode (-6) t := by rw [coilMode_mul]; congr 1
        have h_7_1 : coilMode (-1) t * coilMode 7 t = coilMode 6 t := by rw [coilMode_mul]; congr 1
        have ha2bc : coilMode 1 t ^ 2 * (coilMode (-7) t * coilMode (-13) t) = coilMode (-18) t := by
          rw [sq, coilMode_mul, coilMode_mul, coilMode_mul]; congr 1
        have ha2bc' : coilMode (-1) t ^ 2 * (coilMode 7 t * coilMode 13 t) = coilMode 18 t := by
          rw [sq, coilMode_mul, coilMode_mul, coilMode_mul]; congr 1
        have hb2ac : coilMode 7 t ^ 2 * (coilMode (-1) t * coilMode (-13) t) = 1 := by
          rw [sq, coilMode_mul, coilMode_mul, coilMode_mul]; simp [coilMode_zero]
        have hb2ac' : coilMode (-7) t ^ 2 * (coilMode 1 t * coilMode 13 t) = 1 := by
          rw [sq, coilMode_mul, coilMode_mul, coilMode_mul]; simp [coilMode_zero]
        have hc2ab : coilMode 13 t ^ 2 * (coilMode (-1) t * coilMode (-7) t) = coilMode 18 t := by
          rw [sq, coilMode_mul, coilMode_mul, coilMode_mul]; congr 1
        have hc2ab' : coilMode (-13) t ^ 2 * (coilMode 1 t * coilMode 7 t) = coilMode (-18) t := by
          rw [sq, coilMode_mul, coilMode_mul, coilMode_mul]; congr 1
        calc (4 : ℂ) * ((star a * coilMode (-1) t * (a * coilMode 1 t)) *
                (b * coilMode 7 t * (star c * coilMode (-13) t) +
                  star b * coilMode (-7) t * (c * coilMode 13 t)) +
              (star b * coilMode (-7) t * (b * coilMode 7 t)) *
                (a * coilMode 1 t * (star c * coilMode (-13) t) +
                  star a * coilMode (-1) t * (c * coilMode 13 t)) +
              (star c * coilMode (-13) t * (c * coilMode 13 t)) *
                (a * coilMode 1 t * (star b * coilMode (-7) t) +
                  star a * coilMode (-1) t * (b * coilMode 7 t))) +
            (2 : ℂ) * ((a * coilMode 1 t) ^ 2 * (star b * coilMode (-7) t) * (star c * coilMode (-13) t) +
              (star a * coilMode (-1) t) ^ 2 * (b * coilMode 7 t) * (c * coilMode 13 t) +
              (b * coilMode 7 t) ^ 2 * (star a * coilMode (-1) t) * (star c * coilMode (-13) t) +
              (star b * coilMode (-7) t) ^ 2 * (a * coilMode 1 t) * (c * coilMode 13 t) +
              (c * coilMode 13 t) ^ 2 * (star a * coilMode (-1) t) * (star b * coilMode (-7) t) +
              (star c * coilMode (-13) t) ^ 2 * (a * coilMode 1 t) * (b * coilMode 7 t))
            = (4 : ℂ) * ((star a * a * (coilMode (-1) t * coilMode 1 t)) *
                (b * star c * (coilMode 7 t * coilMode (-13) t) +
                  star b * c * (coilMode (-7) t * coilMode 13 t)) +
              (star b * b * (coilMode (-7) t * coilMode 7 t)) *
                (a * star c * (coilMode 1 t * coilMode (-13) t) +
                  star a * c * (coilMode (-1) t * coilMode 13 t)) +
              (star c * c * (coilMode (-13) t * coilMode 13 t)) *
                (a * star b * (coilMode 1 t * coilMode (-7) t) +
                  star a * b * (coilMode (-1) t * coilMode 7 t))) +
            (2 : ℂ) * (a ^ 2 * star b * star c * (coilMode 1 t ^ 2 * (coilMode (-7) t * coilMode (-13) t)) +
              (star a) ^ 2 * b * c * (coilMode (-1) t ^ 2 * (coilMode 7 t * coilMode 13 t)) +
              b ^ 2 * star a * star c * (coilMode 7 t ^ 2 * (coilMode (-1) t * coilMode (-13) t)) +
              (star b) ^ 2 * a * c * (coilMode (-7) t ^ 2 * (coilMode 1 t * coilMode 13 t)) +
              c ^ 2 * star a * star b * (coilMode 13 t ^ 2 * (coilMode (-1) t * coilMode (-7) t)) +
              (star c) ^ 2 * a * b * (coilMode (-13) t ^ 2 * (coilMode 1 t * coilMode 7 t))) := by ring
          _ = _ := by
              rw [h1, h7, h13, h_7_13, h_13_7, h_1_13, h_13_1, h_1_7, h_7_1,
                ha2bc, ha2bc', hb2ac, hb2ac', hc2ab, hc2ab']
              ring
      have hz_c : ∀ (c0 : ℂ) {m : ℤ}, ¬ (30 ∣ m) →
          (∑ i : Fin 30, c0 * coilMode m i) = 0 := fun c0 m hm => by
        rw [← Finset.mul_sum, coilMode_sum_zero hm, mul_zero]
      simp_rw [hpw, ← Complex.re_sum]
      simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib]
      have hm6 : ¬ (30 ∣ (-6 : ℤ)) := by decide
      have hp6 : ¬ (30 ∣ (6 : ℤ)) := by decide
      have hm12 : ¬ (30 ∣ (-12 : ℤ)) := by decide
      have hp12 : ¬ (30 ∣ (12 : ℤ)) := by decide
      have hm18 : ¬ (30 ∣ (-18 : ℤ)) := by decide
      have hp18 : ¬ (30 ∣ (18 : ℤ)) := by decide
      rw [hz_c _ hm6, hz_c _ hp6, hz_c _ hm12, hz_c _ hp12, hz_c _ hm6, hz_c _ hp6,
        hz_c _ hm18, hz_c _ hp18, hz_c _ hp18, hz_c _ hm18]
      simp only [add_zero, zero_add, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      have hconj : (b ^ 2 * star a * star c).re = (a * c * (star b) ^ 2).re := by
        have hst : star (b ^ 2 * star a * star c) = a * c * (star b) ^ 2 := by
          simp [star_pow]; ring
        rw [← hst, Complex.star_def, Complex.conj_re]
      have hre2 : (30 * (2 * b ^ 2 * star a * star c) + 30 * (2 * (star b) ^ 2 * a * c)).re =
          60 * (b ^ 2 * star a * star c).re + 60 * ((star b) ^ 2 * a * c).re := by
        have hx : (30 : ℂ) * (2 * b ^ 2 * star a * star c) = ((60 : ℝ) : ℂ) * (b ^ 2 * star a * star c) := by
          push_cast; ring
        have hy : (30 : ℂ) * (2 * (star b) ^ 2 * a * c) = ((60 : ℝ) : ℂ) * ((star b) ^ 2 * a * c) := by
          push_cast; ring
        rw [Complex.add_re, hx, hy, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rw [hre2, hconj]
      have hcomm : (star b) ^ 2 * a * c = a * c * (star b) ^ 2 := by ring
      rw [hcomm]
      ring
    calc ((1 / 30 : ℝ) * ∑ t : Fin 30, ‖(fun t => a * coilMode 1 t) t + (fun t => b * coilMode 7 t) t + (fun t => c * coilMode 13 t) t‖ ^ 4) -
        ((1 / 30 : ℝ) * ∑ t : Fin 30, ‖(fun t => a * coilMode 1 t) t + (fun t => b * coilMode 7 t) t‖ ^ 4) -
        ((1 / 30 : ℝ) * ∑ t : Fin 30, ‖(fun t => a * coilMode 1 t) t + (fun t => c * coilMode 13 t) t‖ ^ 4) -
        ((1 / 30 : ℝ) * ∑ t : Fin 30, ‖(fun t => b * coilMode 7 t) t + (fun t => c * coilMode 13 t) t‖ ^ 4) +
        ((1 / 30 : ℝ) * ∑ t : Fin 30, ‖(fun t => a * coilMode 1 t) t‖ ^ 4) +
        ((1 / 30 : ℝ) * ∑ t : Fin 30, ‖(fun t => b * coilMode 7 t) t‖ ^ 4) +
        ((1 / 30 : ℝ) * ∑ t : Fin 30, ‖(fun t => c * coilMode 13 t) t‖ ^ 4)
        = (1 / 30 : ℝ) * ((∑ t : Fin 30, ‖(a * coilMode 1 t) + (b * coilMode 7 t) + (c * coilMode 13 t)‖ ^ 4) -
            (∑ t : Fin 30, ‖(a * coilMode 1 t) + (b * coilMode 7 t)‖ ^ 4) -
            (∑ t : Fin 30, ‖(a * coilMode 1 t) + (c * coilMode 13 t)‖ ^ 4) -
            (∑ t : Fin 30, ‖(b * coilMode 7 t) + (c * coilMode 13 t)‖ ^ 4) +
            (∑ t : Fin 30, ‖a * coilMode 1 t‖ ^ 4) +
            (∑ t : Fin 30, ‖b * coilMode 7 t‖ ^ 4) +
            (∑ t : Fin 30, ‖c * coilMode 13 t‖ ^ 4)) := by ring
      _ = (1 / 30 : ℝ) * (120 * (a * c * (star b) ^ 2).re) := by rw [hsum]
      _ = 4 * (a * c * (star b) ^ 2).re := by ring
  exact ⟨hp2, hcox11, hp4_56, hs2, hs4⟩

/-! ## §6 Unified Headline Theorem (`CRY-096`) -/

/-- **Headline Theorem (`E8_DiscreteGleason_KochenSpecker_And_CoilBornRule`, `CRY-096`, `shape, not a result`):**
1. **Orthonormal `120`-Line `E_8` Wire Geometry:** `nodeToTwoWire^T * nodeToTwoWire = 4 • E8lit`,
   `wireRoot120 L = nodeToTwoWire *ᵥ posRoot120 L`, `e8Roots` stands in exact `±` bijection with
   `posRoot120 : Fin 120 → Fin 8 → ℤ`, every ray `eLine L` has unit norm (`eLine L ⬝ᵥ eLine L = 1`)
   with `eLine L₁ ⬝ᵥ eLine L₂ = 0 ↔ pair8 (posRoot120 L₁) (posRoot120 L₂) = 0`, and `bornWeight M`
   sums to `Matrix.trace M` on every `IsE8OrthoFrame F`.
2. **Discrete `E_8` Gleason Theorem (`rank = 85 / 120`, `nullity = 35`, `36`-dim `Sym^2` span):**
   Every `gleasonFrames85 r` is a genuine `IsE8OrthoFrame`, `ofMat36 B_inv_Z_rows * ofMat36 B_Z_rows = 48 • 1`,
   `f : Fin 120 → ℝ` sums to `1` on `gleasonFrames85` (respectively on all `IsE8OrthoFrame`s)
   if and only if `∃! M, Mᵀ = M ∧ Matrix.trace M = 1 ∧ ∀ L, f L = bornWeight M L`,
   `frameEval85` has `finrank (range) = 85` and `finrank (ker) = 35`, and `sym2Eval120` has
   `finrank (range) = 36`.
3. **Finite Kochen-Specker Uncolorability vs `D_8` Colorability & Honest Polytope Bounds:**
   Zero `{0, 1}` frame colorings exist on `gleasonFrames85` (proved via the `11`-frame `39`-line
   parity witness `ks11IndicesList` inside `E8_kochen_specker_no_coloring`), whereas the `56`-line
   `D_8` subsystem admits an explicit `{0, 1}` coloring `d8Color` across all `D_8` `8`-frames.
   Honestly exhibits BOTH indefinite trace-`1` matrices `M_indef` (`-1/6 < 0`) and `M_sharp`
   (`(1 - √2)/2 < -1/6`) that remain `≥ 0` on all `120` `E_8` root lines, alongside the exact
   analytic lower bound `-(1 / 4) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u)` from `E_8`'s `7`-design.
4. **`MtWire` `L^2` Uniqueness & `E_8` Spherical `7`-Design:**
   `MtWire` is orthogonal (`MtWireᵀ * MtWire = 1`), satisfies `MtWire ^ 30 = 1`, preserves
   `L^p` norm on `e_0` for `p > 0` iff `p = 2` (contrasting with node-coordinate `Turn.Mt`),
   and the `240` `E_8` roots form an exact spherical `2, 4, 6`-design (`240 (u⬝u)`,
   `576 (u⬝u)^2`, `1920 (u⬝u)^3`) that breaks isotropy at degree `8`.
5. **`30`-Tick `E_8` Coil Born Uniqueness (`p = 2`) & Resonant Sorkin `I_3`:**
   `coilAvg 2` is additive for all `¬ (30 ∣ m₁ - m₂)`, Coxeter pair `(1, 11)` forces `p = 2`
   across ALL `p : ℝ`, `coilAvg 4` fails additivity on all `56` distinct Coxeter pairs, and
   `coilSorkinI3 2 = 0` identically whereas `coilSorkinI3 4` on resonant `(1, 7, 13)` equals
   `4 * (a * c * (star b) ^ 2).re`. -/
theorem E8_DiscreteGleason_KochenSpecker_And_CoilBornRule :
    (nodeToTwoWireᵀ * nodeToTwoWire = (4 : ℤ) • E8lit ∧
      (∀ L : Fin 120, wireRoot120 L = nodeToTwoWire *ᵥ posRoot120 L) ∧
      (∀ r ∈ e8Roots, ∃! L : Fin 120, r = posRoot120 L ∨ r = -posRoot120 L) ∧
      (∀ L : Fin 120, eLine L ⬝ᵥ eLine L = 1) ∧
      (∀ L₁ L₂ : Fin 120, eLine L₁ ⬝ᵥ eLine L₂ = 0 ↔ pair8 (posRoot120 L₁) (posRoot120 L₂) = 0) ∧
      (∀ M (F : Fin 8 → Fin 120), IsE8OrthoFrame F → ∑ k : Fin 8, bornWeight M (F k) = Matrix.trace M)) ∧
    ((∀ r : Fin 85, IsE8OrthoFrame (gleasonFrames85 r)) ∧
      (ofMat36 B_inv_Z_rows * ofMat36 B_Z_rows = (48 : ℤ) • 1) ∧
      (∀ f : Fin 120 → ℝ, (∀ r : Fin 85, ∑ k : Fin 8, f (gleasonFrames85 r k) = 1) ↔
        ∃! M : Matrix (Fin 8) (Fin 8) ℝ, Mᵀ = M ∧ Matrix.trace M = 1 ∧ ∀ L : Fin 120, f L = bornWeight M L) ∧
      (∀ f : Fin 120 → ℝ, (∀ F : Fin 8 → Fin 120, IsE8OrthoFrame F → ∑ k : Fin 8, f (F k) = 1) ↔
        ∃! M : Matrix (Fin 8) (Fin 8) ℝ, Mᵀ = M ∧ Matrix.trace M = 1 ∧ ∀ L : Fin 120, f L = bornWeight M L) ∧
      Module.finrank ℝ (LinearMap.range frameEval85) = 85 ∧
      Module.finrank ℝ (LinearMap.ker frameEval85) = 35 ∧
      Module.finrank ℝ (LinearMap.range sym2Eval120) = 36) ∧
    ((¬ ∃ c : Fin 120 → Bool,
        ∀ r : Fin 85, (Finset.univ.filter fun k : Fin 8 => c (gleasonFrames85 r k)).card = 1) ∧
      (∀ F : Fin 8 → Fin 120, (∀ k : Fin 8, IsD8Line (F k)) → IsE8OrthoFrame F →
        (Finset.univ.filter fun k : Fin 8 => d8Color (F k) = true).card = 1) ∧
      (M_indefᵀ = M_indef ∧ Matrix.trace M_indef = 1 ∧ (∀ L : Fin 120, 0 ≤ bornWeight M_indef L) ∧ M_indef 0 0 < 0) ∧
      (M_sharpᵀ = M_sharp ∧ Matrix.trace M_sharp = 1 ∧ (∀ L : Fin 120, 0 ≤ bornWeight M_sharp L) ∧
        let u : Fin 8 → ℝ := ![0, 0, 0, 0, 0, 0, 1, 1 + Real.sqrt 2]
        u ⬝ᵥ u ≠ 0 ∧ (u ⬝ᵥ (M_sharp *ᵥ u)) / (u ⬝ᵥ u) = (1 - Real.sqrt 2) / 2 ∧
        (1 - Real.sqrt 2) / 2 < -1 / 6) ∧
      (∀ M : Matrix (Fin 8) (Fin 8) ℝ,
        Matrix.trace M = 1 → (∀ L : Fin 120, 0 ≤ bornWeight M L) →
        ∀ u : Fin 8 → ℝ, -(1 / 4 : ℝ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u))) ∧
    ((MtWireᵀ * MtWire = 1 ∧ MtWire ^ 30 = 1) ∧
      (∀ p : ℝ, 0 < p →
        ((∑ i : Fin 8, |(MtWire *ᵥ (Pi.single 0 (1 : ℝ))) i| ^ p =
          ∑ i : Fin 8, |(Pi.single 0 (1 : ℝ)) i| ^ p) ↔ p = 2)) ∧
      (∀ u : Fin 8 → ℝ, 2 * ∑ L : Fin 120, (u ⬝ᵥ intToReal (wireRoot120 L)) ^ 2 = 240 * (u ⬝ᵥ u)) ∧
      (∀ u : Fin 8 → ℝ, 2 * ∑ L : Fin 120, (u ⬝ᵥ intToReal (wireRoot120 L)) ^ 4 = 576 * (u ⬝ᵥ u) ^ 2) ∧
      (∀ u : Fin 8 → ℝ, 2 * ∑ L : Fin 120, (u ⬝ᵥ intToReal (wireRoot120 L)) ^ 6 = 1920 * (u ⬝ᵥ u) ^ 3) ∧
      (¬ ∃ c : ℝ, ∀ u : Fin 8 → ℝ,
        2 * ∑ L : Fin 120, (u ⬝ᵥ intToReal (wireRoot120 L)) ^ 8 = c * (u ⬝ᵥ u) ^ 4)) ∧
    ((∀ m₁ m₂ : ℤ, ¬ (30 ∣ m₁ - m₂) → ∀ a b : ℂ,
        coilAvg 2 (fun t => a * coilMode m₁ t + b * coilMode m₂ t) = ‖a‖ ^ 2 + ‖b‖ ^ 2) ∧
      (∀ p : ℝ, coilAvg p (fun t => coilMode 1 t + coilMode 11 t) = ‖(1 : ℂ)‖ ^ p + ‖(1 : ℂ)‖ ^ p ↔ p = 2) ∧
      (∀ m₁ ∈ coxeterExponents8, ∀ m₂ ∈ coxeterExponents8, m₁ ≠ m₂ → ∀ a b : ℂ,
        coilAvg 4 (fun t => a * coilMode m₁ t + b * coilMode m₂ t) =
          ‖a‖ ^ 4 + ‖b‖ ^ 4 + 4 * ‖a‖ ^ 2 * ‖b‖ ^ 2) ∧
      (∀ ψ₁ ψ₂ ψ₃ : Fin 30 → ℂ, coilSorkinI3 2 ψ₁ ψ₂ ψ₃ = 0) ∧
      (∀ a b c : ℂ,
        coilSorkinI3 4 (fun t => a * coilMode 1 t) (fun t => b * coilMode 7 t)
          (fun t => c * coilMode 13 t) = 4 * (a * c * (star b) ^ 2).re)) := by
  refine ⟨⟨nodeToTwoWire_isometry, wireRoot120_eq, e8Roots_bijection_lines, eLine_unit,
      eLine_orthog_iff, bornWeight_frame_sum⟩,
    ⟨gleasonFrames85_valid, B_inv_Z_mul_B_Z, E8_discrete_gleason, E8_discrete_gleason_allFrames,
      E8_discrete_gleason_nullity35_and_ranks.2.2.1,
      E8_discrete_gleason_nullity35_and_ranks.2.2.2.1,
      E8_discrete_gleason_nullity35_and_ranks.2.2.2.2.2⟩,
    ⟨E8_kochen_specker_no_coloring.1, D8_56_lines_colorable,
      ⟨E8_finite_polytope_indefinite_witness.1.1, E8_finite_polytope_indefinite_witness.1.2.1,
        E8_finite_polytope_indefinite_witness.1.2.2.2.2.1,
        E8_finite_polytope_indefinite_witness.1.2.2.2.2.2.2⟩,
      ⟨E8_finite_polytope_indefinite_witness.2.1, E8_finite_polytope_indefinite_witness.2.2.1,
        E8_finite_polytope_indefinite_witness.2.2.2.2.2.1,
        E8_finite_polytope_indefinite_witness.2.2.2.2.2.2⟩,
      E8_spherical_7_design.2.2.2.2.2⟩,
    ⟨⟨MtWire_L2_unique.1.1, MtWire_L2_unique.2.1.2⟩, MtWire_L2_unique.2.2.2.1,
      E8_spherical_7_design.1, E8_spherical_7_design.2.1, E8_spherical_7_design.2.2.1,
      E8_spherical_7_design.2.2.2.1⟩,
    ⟨E8_coil_born_rule_unique.1, fun p => (E8_coil_born_rule_unique.2.1 p).2,
      E8_coil_born_rule_unique.2.2.1, E8_coil_born_rule_unique.2.2.2.1,
      E8_coil_born_rule_unique.2.2.2.2⟩⟩

#print axioms E8_DiscreteGleason_KochenSpecker_And_CoilBornRule

end Physics.Particles.E8DiscreteGleasonBornRule
