import Mathlib
import Physics.Masses.TheNeutralTable
import Physics.Masses.TheUpTypeTableIsTheBrackets

/-!
# The neutral table of forty with more than one amount

**Records:** CRY-1852
**Shows:**
- Proves the main results (toV8_inj, toV8_neg_add, E8_eq_lit, pair_eq_pairV8, E_fk_eq_lit, eps_eq_epsV8, sgm_eq_sgmV8, toV8_neutral40) on the module's objects.
**Does not show:**
- Selection rule choosing which of the `10` neutral pairs carry nonzero amounts (`B 72`).
- Generic rank over algebraic closure / symbolic variables `w₀..w₉` (proved at the explicit integer witness `[2, 3, 5, 7, 11, 13, 17, 19, 23, 29]` as in `CRY-1731`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.TheNeutralTableManyAmounts

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8)
open Physics.Masses.TheNeutralTable (neutralMat)
open Physics.Masses.TheUpTypeTableIsTheBrackets (E_fk fkDot eps sgm)

set_option maxHeartbeats 8000000

private structure V8 where
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ
  x5 : ℤ
  x6 : ℤ
  x7 : ℤ
  deriving DecidableEq

private def toV8 (v : Vec8) : V8 :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩

private def ofV8 (u : V8) : Vec8
  | 0 => u.x0 | 1 => u.x1 | 2 => u.x2 | 3 => u.x3
  | 4 => u.x4 | 5 => u.x5 | 6 => u.x6 | 7 => u.x7

private lemma toV8_inj (a b : Vec8) : toV8 a = toV8 b ↔ a = b := by
  have hof : ∀ x : Vec8, ofV8 (toV8 x) = x := fun x => by
    funext i; fin_cases i <;> rfl
  constructor
  · intro h; rw [← hof a, ← hof b, h]
  · intro h; subst h; rfl

private def negV8 (u : V8) : V8 := ⟨-u.x0, -u.x1, -u.x2, -u.x3, -u.x4, -u.x5, -u.x6, -u.x7⟩
private def addV8 (u v : V8) : V8 :=
  ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3,
   u.x4 + v.x4, u.x5 + v.x5, u.x6 + v.x6, u.x7 + v.x7⟩

private lemma toV8_neg_add (a b : Vec8) : toV8 (-(a + b)) = negV8 (addV8 (toV8 a) (toV8 b)) := rfl

private def pairV8 (u v : V8) : ℤ :=
  u.x0 * (2 * v.x0 - v.x2) +
  u.x1 * (2 * v.x1 - v.x3) +
  u.x2 * (-v.x0 + 2 * v.x2 - v.x3) +
  u.x3 * (-v.x1 - v.x2 + 2 * v.x3 - v.x4) +
  u.x4 * (-v.x3 + 2 * v.x4 - v.x5) +
  u.x5 * (-v.x4 + 2 * v.x5 - v.x6) +
  u.x6 * (-v.x5 + 2 * v.x6 - v.x7) +
  u.x7 * (-v.x6 + 2 * v.x7)

private lemma E8_eq_lit : Physics.E8.Storeys.E8 =
    !![ 2,  0, -1,  0,  0,  0,  0,  0;
        0,  2,  0, -1,  0,  0,  0,  0;
       -1,  0,  2, -1,  0,  0,  0,  0;
        0, -1, -1,  2, -1,  0,  0,  0;
        0,  0,  0, -1,  2, -1,  0,  0;
        0,  0,  0,  0, -1,  2, -1,  0;
        0,  0,  0,  0,  0, -1,  2, -1;
        0,  0,  0,  0,  0,  0, -1,  2] := by decide

private lemma pair_eq_pairV8 (a b : Vec8) : pair a b = pairV8 (toV8 a) (toV8 b) := by
  rw [pair, E8_eq_lit]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_eight, pairV8, toV8]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private def fkV8 (u v : V8) : ℤ :=
  u.x0 * (v.x0 + v.x2) +
  u.x1 * (v.x1 + v.x3) +
  u.x2 * (v.x2 + v.x3) +
  u.x3 * (v.x3 + v.x4) +
  u.x4 * (v.x4 + v.x5) +
  u.x5 * (v.x5 + v.x6) +
  u.x6 * (v.x6 + v.x7) +
  u.x7 * v.x7

private lemma E_fk_eq_lit : E_fk =
    !![1, 0, 1, 0, 0, 0, 0, 0;
       0, 1, 0, 1, 0, 0, 0, 0;
       0, 0, 1, 1, 0, 0, 0, 0;
       0, 0, 0, 1, 1, 0, 0, 0;
       0, 0, 0, 0, 1, 1, 0, 0;
       0, 0, 0, 0, 0, 1, 1, 0;
       0, 0, 0, 0, 0, 0, 1, 1;
       0, 0, 0, 0, 0, 0, 0, 1] := by decide

private def epsV8 (u v : V8) : ℤ := if fkV8 u v % 2 = 0 then 1 else -1
private def sgmV8 (u : V8) : ℤ := epsV8 u (negV8 u)

private lemma eps_eq_epsV8 (a b : Vec8) : eps a b = epsV8 (toV8 a) (toV8 b) := by
  have hfk : fkDot a b = fkV8 (toV8 a) (toV8 b) := by
    rw [fkDot, E_fk_eq_lit]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_eight, fkV8, toV8]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [eps, epsV8, hfk]

private lemma sgm_eq_sgmV8 (r : Vec8) : sgm r = sgmV8 (toV8 r) := by
  rw [sgm, eps_eq_epsV8]; rfl

private def neutral40V8Arr : Array V8 := #[
  ⟨1, 2, 2, 4, 3, 3, 2, 1⟩,
  ⟨1, 3, 3, 5, 4, 3, 2, 1⟩,
  ⟨0, 1, 0, 1, 0, 0, 0, 0⟩,
  ⟨0, 1, 1, 2, 1, 1, 1, 1⟩,
  ⟨2, 3, 4, 6, 5, 4, 2, 1⟩,
  ⟨1, 1, 1, 2, 1, 1, 0, 0⟩,
  ⟨1, 1, 2, 3, 2, 2, 1, 1⟩,
  ⟨1, 2, 2, 3, 2, 1, 0, 0⟩,
  ⟨1, 2, 3, 4, 3, 2, 1, 1⟩,
  ⟨0, 0, 0, 0, -1, -1, -1, 0⟩,
  ⟨-1, -2, -2, -4, -3, -3, -2, -1⟩,
  ⟨-1, -3, -3, -5, -4, -3, -2, -1⟩,
  ⟨0, -1, 0, -1, 0, 0, 0, 0⟩,
  ⟨0, -1, -1, -2, -1, -1, -1, -1⟩,
  ⟨-2, -3, -4, -6, -5, -4, -2, -1⟩,
  ⟨-1, -1, -1, -2, -1, -1, 0, 0⟩,
  ⟨-1, -1, -2, -3, -2, -2, -1, -1⟩,
  ⟨-1, -2, -2, -3, -2, -1, 0, 0⟩,
  ⟨-1, -2, -3, -4, -3, -2, -1, -1⟩,
  ⟨0, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨-1, 0, -1, -1, -1, -1, 0, 0⟩,
  ⟨-1, -1, -2, -2, -2, -1, 0, 0⟩,
  ⟨0, 1, 1, 2, 2, 2, 2, 1⟩,
  ⟨0, 1, 0, 1, 1, 1, 1, 0⟩,
  ⟨1, 0, 1, 1, 1, 1, 0, 0⟩,
  ⟨0, -1, -1, -1, -1, 0, 0, 0⟩,
  ⟨1, 1, 2, 3, 3, 3, 2, 1⟩,
  ⟨1, 1, 1, 2, 2, 2, 1, 0⟩,
  ⟨1, 1, 2, 2, 2, 1, 0, 0⟩,
  ⟨0, 1, 1, 1, 1, 0, 0, 0⟩,
  ⟨1, 2, 3, 4, 4, 3, 2, 1⟩,
  ⟨1, 2, 2, 3, 3, 2, 1, 0⟩,
  ⟨0, -1, -1, -2, -2, -2, -2, -1⟩,
  ⟨-1, -1, -2, -3, -3, -3, -2, -1⟩,
  ⟨-1, -2, -3, -4, -4, -3, -2, -1⟩,
  ⟨0, 0, -1, -1, -1, -1, -1, -1⟩,
  ⟨0, -1, 0, -1, -1, -1, -1, 0⟩,
  ⟨-1, -1, -1, -2, -2, -2, -1, 0⟩,
  ⟨-1, -2, -2, -3, -3, -2, -1, 0⟩,
  ⟨0, 0, 1, 1, 1, 1, 1, 1⟩
]

def neutral40 (i : Fin 40) : Vec8 :=
  ofV8 (neutral40V8Arr.getD i.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)

private lemma toV8_neutral40 (i : Fin 40) : toV8 (neutral40 i) = neutral40V8Arr.getD i.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl

private def pairL0V8Arr : Array V8 := #[
  ⟨1, 2, 2, 4, 3, 3, 2, 1⟩,
  ⟨1, 3, 3, 5, 4, 3, 2, 1⟩,
  ⟨0, 1, 0, 1, 0, 0, 0, 0⟩,
  ⟨0, 1, 1, 2, 1, 1, 1, 1⟩,
  ⟨2, 3, 4, 6, 5, 4, 2, 1⟩,
  ⟨1, 1, 1, 2, 1, 1, 0, 0⟩,
  ⟨1, 1, 2, 3, 2, 2, 1, 1⟩,
  ⟨1, 2, 2, 3, 2, 1, 0, 0⟩,
  ⟨1, 2, 3, 4, 3, 2, 1, 1⟩,
  ⟨0, 0, 0, 0, -1, -1, -1, 0⟩
]

def pairL0 (k : Fin 10) : Vec8 := ofV8 (pairL0V8Arr.getD k.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)
private lemma toV8_pairL0 (k : Fin 10) : toV8 (pairL0 k) = pairL0V8Arr.getD k.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl

private def pairLbar0V8Arr : Array V8 := #[
  ⟨-1, -2, -2, -4, -3, -3, -2, -1⟩,
  ⟨-1, -3, -3, -5, -4, -3, -2, -1⟩,
  ⟨0, -1, 0, -1, 0, 0, 0, 0⟩,
  ⟨0, -1, -1, -2, -1, -1, -1, -1⟩,
  ⟨-2, -3, -4, -6, -5, -4, -2, -1⟩,
  ⟨-1, -1, -1, -2, -1, -1, 0, 0⟩,
  ⟨-1, -1, -2, -3, -2, -2, -1, -1⟩,
  ⟨-1, -2, -2, -3, -2, -1, 0, 0⟩,
  ⟨-1, -2, -3, -4, -3, -2, -1, -1⟩,
  ⟨0, 0, 0, 0, 1, 1, 1, 0⟩
]

def pairLbar0 (k : Fin 10) : Vec8 := ofV8 (pairLbar0V8Arr.getD k.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)
private lemma toV8_pairLbar0 (k : Fin 10) : toV8 (pairLbar0 k) = pairLbar0V8Arr.getD k.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl

theorem neutral40_in_rl : ∀ i : Fin 40, neutral40 i ∈ rl := by
  intro i
  fin_cases i <;> decide +kernel

/-- Exact `40 × 40` integer matrix of E8 Lie-bracket Yukawa couplings generated by amounts
`w : Fin 10 → ℤ` placed symmetrically on `(pairL0 k, pairLbar0 k)`. -/
def neutralBracket40 (w : Fin 10 → ℤ) : Matrix (Fin 40) (Fin 40) ℤ :=
  Matrix.of fun i j =>
    let a := neutral40 i
    let b := neutral40 j
    if pair a b = -1 then
      let r := -(a + b)
      let coeff := ∑ k : Fin 10, if r = pairL0 k ∨ r = pairLbar0 k then w k else 0
      eps a b * sgm r * coeff
    else 0

private def neutralFast (w : Fin 10 → ℤ) (i j : Fin 40) : ℤ :=
  let a := neutral40V8Arr.getD i.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  let b := neutral40V8Arr.getD j.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  if pairV8 a b = -1 then
    let r := negV8 (addV8 a b)
    let coeff := ((List.finRange 10).map fun k =>
      if r = pairL0V8Arr.getD k.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ ∨
         r = pairLbar0V8Arr.getD k.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ then w k else 0).sum
    epsV8 a b * sgmV8 r * coeff
  else 0

private lemma neutralBracket40_eq_fast (w : Fin 10 → ℤ) (i j : Fin 40) :
    neutralBracket40 w i j = neutralFast w i j := by
  simp only [neutralBracket40, neutralFast, Matrix.of_apply, pair_eq_pairV8,
    eps_eq_epsV8, sgm_eq_sgmV8, toV8_neutral40, toV8_neg_add]
  split_ifs
  · congr 1
    simp only [← toV8_inj, toV8_neg_add, toV8_neutral40, toV8_pairL0, toV8_pairLbar0,
      Fin.sum_univ_def]
  · rfl

/-- Exact match to `Batch29.TheNeutralTable.neutralMat` when amount `1` sits on `{4, X}` (`k = 9`). -/
theorem neutralBracket40_one4X_eq_batch29 (i j : Fin 40) :
    neutralBracket40 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] i j = neutralMat i j := by
  have hchk : (List.finRange 40).all (fun x =>
      (List.finRange 40).all fun y =>
        decide (neutralFast ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] x y = neutralMat x y)) = true := by
    decide +kernel
  rw [neutralBracket40_eq_fast]
  exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk i (List.mem_finRange i)) j (List.mem_finRange j))

private def upIdx (i : Fin 20) : Fin 40 := ⟨i.1, by omega⟩
private def loIdx (i : Fin 20) : Fin 40 := ⟨20 + i.1, by omega⟩

private def mGet (A : Array (Array ℤ)) (i j : ℕ) : ℤ := (A.getD i #[]).getD j 0

private def isSkewBlockWith (w : Fin 10 → ℤ) (Btab : Matrix (Fin 20) (Fin 20) ℤ) : Bool :=
  let M := neutralBracket40 w
  (List.finRange 20).all fun i =>
    (List.finRange 20).all fun j =>
      decide (M (upIdx i) (upIdx j) = 0) &&
      decide (M (loIdx i) (loIdx j) = 0) &&
      decide (M (upIdx i) (loIdx j) = Btab i j) &&
      decide (M (loIdx i) (upIdx j) = -Btab j i)

private def isSkewFastWith (w : Fin 10 → ℤ) (BArr : Array (Array ℤ)) : Bool :=
  (List.finRange 20).all fun i =>
    (List.finRange 20).all fun j =>
      decide (neutralFast w (upIdx i) (upIdx j) = 0) &&
      decide (neutralFast w (loIdx i) (loIdx j) = 0) &&
      decide (neutralFast w (upIdx i) (loIdx j) = mGet BArr i.1 j.1) &&
      decide (neutralFast w (loIdx i) (upIdx j) = -mGet BArr j.1 i.1)

private def isInvFast (k : ℕ) (BArr invArr : Array (Array ℤ)) (rows cols : Fin k → Fin 20) (d : ℤ) : Bool :=
  (List.finRange k).all fun a =>
    (List.finRange k).all fun b =>
      let s := ((List.finRange k).map fun x =>
        mGet invArr a.1 x.1 * mGet BArr (rows x).1 (cols b).1).sum
      decide (s = if a = b then d else 0)

private def isFactFast (k : ℕ) (BArr invArr : Array (Array ℤ)) (rows cols : Fin k → Fin 20) (d : ℤ) : Bool :=
  (List.finRange 20).all fun i =>
    (List.finRange 20).all fun j =>
      let rhs := ((List.finRange k).map fun x =>
        mGet BArr i.1 (cols x).1 * ((List.finRange k).map fun y =>
          mGet invArr x.1 y.1 * mGet BArr (rows y).1 j.1).sum).sum
      decide (d * mGet BArr i.1 j.1 = rhs)

private lemma skewFast_to_skew {w : Fin 10 → ℤ} {BArr : Array (Array ℤ)}
    (h : isSkewFastWith w BArr = true) :
    isSkewBlockWith w (Matrix.of fun i j => mGet BArr i.1 j.1) = true := by
  unfold isSkewBlockWith
  unfold isSkewFastWith at h
  simp only [Matrix.of_apply, neutralBracket40_eq_fast]
  exact h

private lemma invFast_to_inv {k : ℕ} {BArr invArr : Array (Array ℤ)}
    {rows cols : Fin k → Fin 20} {d : ℤ}
    (h : isInvFast k BArr invArr rows cols d = true) :
    (Matrix.of fun a b => mGet invArr a.1 b.1) *
      (Matrix.of fun i j => mGet BArr i.1 j.1).submatrix rows cols =
      d • (1 : Matrix (Fin k) (Fin k) ℤ) := by
  unfold isInvFast at h
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  ext a b
  simpa [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.sum_univ_def] using h a (List.mem_finRange a) b (List.mem_finRange b)

private lemma factFast_to_fact {k : ℕ} {BArr invArr : Array (Array ℤ)}
    {rows cols : Fin k → Fin 20} {d : ℤ}
    (h : isFactFast k BArr invArr rows cols d = true) :
    d • (Matrix.of fun (i j : Fin 20) => mGet BArr i.1 j.1) =
      (Matrix.of fun (i j : Fin 20) => mGet BArr i.1 j.1).submatrix id cols *
        ((Matrix.of fun (a b : Fin k) => mGet invArr a.1 b.1) *
         (Matrix.of fun (i j : Fin 20) => mGet BArr i.1 j.1).submatrix rows id) := by
  unfold isFactFast at h
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  ext (i : Fin 20) (j : Fin 20)
  simpa [Matrix.smul_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, smul_eq_mul,
    Fin.sum_univ_def] using h i (List.mem_finRange i) j (List.mem_finRange j)

private lemma finSum_inl_val (x : Fin 20) : (@finSumFinEquiv 20 20 (Sum.inl x)).1 = x.1 := by
  fin_cases x <;> rfl

private lemma finSum_inr_val (x : Fin 20) : (@finSumFinEquiv 20 20 (Sum.inr x)).1 = 20 + x.1 := by
  fin_cases x <;> rfl

private lemma skewBlock40_sum_eq {w : Fin 10 → ℤ} {Btab : Matrix (Fin 20) (Fin 20) ℤ}
    (hchk : isSkewBlockWith w Btab = true) :
    (neutralBracket40 w).map (Int.cast : ℤ → ℚ) =
      ((Matrix.fromBlocks (0 : Matrix (Fin 20) (Fin 20) ℚ)
        (Btab.map (Int.cast : ℤ → ℚ))
        (-(Btab.map (Int.cast : ℤ → ℚ))ᵀ) 0).submatrix
        (@finSumFinEquiv 20 20).symm (@finSumFinEquiv 20 20).symm) := by
  let e : Fin 20 ⊕ Fin 20 ≃ Fin (20 + 20) := @finSumFinEquiv 20 20
  unfold isSkewBlockWith at hchk
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  ext i j
  rcases Nat.lt_or_ge i.1 20 with hi | hi <;> rcases Nat.lt_or_ge j.1 20 with hj | hj
  · have hi' : e.symm i = Sum.inl ⟨i.1, hi⟩ := by
      rw [e.symm_apply_eq]; ext; exact (finSum_inl_val ⟨i.1, hi⟩).symm
    have hj' : e.symm j = Sum.inl ⟨j.1, hj⟩ := by
      rw [e.symm_apply_eq]; ext; exact (finSum_inl_val ⟨j.1, hj⟩).symm
    have h0 := (hchk ⟨i.1, hi⟩ (List.mem_finRange _) ⟨j.1, hj⟩ (List.mem_finRange _)).1.1.1
    have hi_eq : upIdx ⟨i.1, hi⟩ = i := by ext; rfl
    have hj_eq : upIdx ⟨j.1, hj⟩ = j := by ext; rfl
    rw [hi_eq, hj_eq] at h0
    simp [e, Matrix.map_apply, Matrix.submatrix_apply, hi', hj', h0]
  · have hj20 : j.1 - 20 < 20 := by omega
    have hi' : e.symm i = Sum.inl ⟨i.1, hi⟩ := by
      rw [e.symm_apply_eq]; ext; exact (finSum_inl_val ⟨i.1, hi⟩).symm
    have hj' : e.symm j = Sum.inr ⟨j.1 - 20, hj20⟩ := by
      rw [e.symm_apply_eq]; ext; dsimp only [e]; have := finSum_inr_val ⟨j.1 - 20, hj20⟩; dsimp only at this; omega
    have h0 := (hchk ⟨i.1, hi⟩ (List.mem_finRange _) ⟨j.1 - 20, hj20⟩ (List.mem_finRange _)).1.2
    have hi_eq : upIdx ⟨i.1, hi⟩ = i := by ext; rfl
    have hj_eq : loIdx ⟨j.1 - 20, hj20⟩ = j := by ext; simp [loIdx]; omega
    rw [hi_eq, hj_eq] at h0
    simp [e, Matrix.map_apply, Matrix.submatrix_apply, hi', hj', h0]
  · have hi20 : i.1 - 20 < 20 := by omega
    have hi' : e.symm i = Sum.inr ⟨i.1 - 20, hi20⟩ := by
      rw [e.symm_apply_eq]; ext; dsimp only [e]; have := finSum_inr_val ⟨i.1 - 20, hi20⟩; dsimp only at this; omega
    have hj' : e.symm j = Sum.inl ⟨j.1, hj⟩ := by
      rw [e.symm_apply_eq]; ext; exact (finSum_inl_val ⟨j.1, hj⟩).symm
    have h0 := (hchk ⟨i.1 - 20, hi20⟩ (List.mem_finRange _) ⟨j.1, hj⟩ (List.mem_finRange _)).2
    have hi_eq : loIdx ⟨i.1 - 20, hi20⟩ = i := by ext; simp [loIdx]; omega
    have hj_eq : upIdx ⟨j.1, hj⟩ = j := by ext; rfl
    rw [hi_eq, hj_eq] at h0
    simp [e, Matrix.map_apply, Matrix.submatrix_apply, hi', hj', h0]
  · have hi20 : i.1 - 20 < 20 := by omega
    have hj20 : j.1 - 20 < 20 := by omega
    have hi' : e.symm i = Sum.inr ⟨i.1 - 20, hi20⟩ := by
      rw [e.symm_apply_eq]; ext; dsimp only [e]; have := finSum_inr_val ⟨i.1 - 20, hi20⟩; dsimp only at this; omega
    have hj' : e.symm j = Sum.inr ⟨j.1 - 20, hj20⟩ := by
      rw [e.symm_apply_eq]; ext; dsimp only [e]; have := finSum_inr_val ⟨j.1 - 20, hj20⟩; dsimp only at this; omega
    have h0 := (hchk ⟨i.1 - 20, hi20⟩ (List.mem_finRange _) ⟨j.1 - 20, hj20⟩ (List.mem_finRange _)).1.1.2
    have hi_eq : loIdx ⟨i.1 - 20, hi20⟩ = i := by ext; simp [loIdx]; omega
    have hj_eq : loIdx ⟨j.1 - 20, hj20⟩ = j := by ext; simp [loIdx]; omega
    rw [hi_eq, hj_eq] at h0
    simp [e, Matrix.map_apply, Matrix.submatrix_apply, hi', hj', h0]

/-- Generic rank-certificate theorem over `ℚ`:
if `neutralBracket40 w` has skew block form `[[0, Btab], [-Btabᵀ, 0]]`, and `k × k` submatrix `S = Btab[rows, cols]`
with integer matrix `invB` (`k × k`) and nonzero `d : ℤ` satisfies `invB * S = d • 1` and
`d • Btab = Btab[:, cols] * (invB * Btab[rows, :])`, then `((neutralBracket40 w).map (Int.cast : ℤ → ℚ)).rank = 2 * k`. -/
theorem skew_block_rank_eq {k : ℕ} (w : Fin 10 → ℤ) (Btab : Matrix (Fin 20) (Fin 20) ℤ)
    (rows cols : Fin k → Fin 20) (invB : Matrix (Fin k) (Fin k) ℤ) (d : ℤ) (hd : d ≠ 0)
    (hskew : isSkewBlockWith w Btab = true)
    (hinv : invB * Btab.submatrix rows cols = d • (1 : Matrix (Fin k) (Fin k) ℤ))
    (hfact : d • Btab = Btab.submatrix id cols * (invB * Btab.submatrix rows id)) :
    ((neutralBracket40 w).map (Int.cast : ℤ → ℚ)).rank = 2 * k := by
  let Bq : Matrix (Fin 20) (Fin 20) ℚ := Btab.map (Int.cast : ℤ → ℚ)
  let invq : Matrix (Fin k) (Fin k) ℚ := ((d : ℚ)⁻¹) • (invB.map (Int.cast : ℤ → ℚ))
  let Sq : Matrix (Fin k) (Fin k) ℚ := Bq.submatrix rows cols
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hinv_q : invq * Sq = 1 := by
    ext a b
    have h0 := congr_fun (congr_fun hinv a) b
    have h0q := congr_arg (Int.cast : ℤ → ℚ) h0
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_ite,
      Int.cast_one, Int.cast_zero] at h0q
    simp only [invq, Sq, Bq, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    have hsum : (∑ x : Fin k, (invB a x : ℚ) * (Btab (rows x) (cols b) : ℚ)) =
        if a = b then (d : ℚ) else 0 := by
      simpa using h0q
    rw [hsum]
    split_ifs <;> simp [hdq]
  have hSinv_q : Sq * invq = 1 := mul_eq_one_comm.mp hinv_q
  have hfact_q : Bq = Bq.submatrix id cols * (invq * Bq.submatrix rows id) := by
    ext i j
    have h0 := congr_fun (congr_fun hfact i) j
    have h0q := congr_arg (Int.cast : ℤ → ℚ) h0
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
      smul_eq_mul, Int.cast_mul, Int.cast_sum] at h0q
    simp only [Bq, invq, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.map_apply, id_eq, smul_eq_mul]
    have hsum : (∑ x : Fin k, (Btab i (cols x) : ℚ) *
        ∑ y : Fin k, ((d : ℚ)⁻¹ * (invB x y : ℚ)) * (Btab (rows y) j : ℚ)) =
        (d : ℚ)⁻¹ * ∑ x : Fin k, (Btab i (cols x) : ℚ) *
          ∑ y : Fin k, (invB x y : ℚ) * (Btab (rows y) j : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, mul_left_comm (Btab i (cols x) : ℚ) (d : ℚ)⁻¹, ← mul_assoc]
    rw [hsum, ← h0q, inv_mul_cancel_left₀ hdq]
  -- Rank of `neutralBracket40` equals rank of `fromBlocks 0 Bq (-Bqᵀ) 0`
  have hrk_eq : ((neutralBracket40 w).map (Int.cast : ℤ → ℚ)).rank =
      (Matrix.fromBlocks (0 : Matrix (Fin 20) (Fin 20) ℚ) Bq (-Bqᵀ) 0).rank := by
    rw [skewBlock40_sum_eq hskew]
    exact Matrix.rank_submatrix _ (@finSumFinEquiv 20 20).symm (@finSumFinEquiv 20 20).symm
  rw [hrk_eq]
  set M := Matrix.fromBlocks (0 : Matrix (Fin 20) (Fin 20) ℚ) Bq (-Bqᵀ) 0
  -- Upper bound: M = U * V where U has columns Fin k ⊕ Fin k
  let U : Matrix (Fin 20 ⊕ Fin 20) (Fin k ⊕ Fin k) ℚ :=
    Matrix.fromBlocks (Bq.submatrix id cols) 0 0 (-(Bq.submatrix rows id)ᵀ)
  let V : Matrix (Fin k ⊕ Fin k) (Fin 20 ⊕ Fin 20) ℚ :=
    Matrix.fromBlocks 0 (invq * Bq.submatrix rows id) (invqᵀ * (Bq.submatrix id cols)ᵀ) 0
  have hUV : M = U * V := by
    have htr : (Bq.submatrix rows id)ᵀ * (invqᵀ * (Bq.submatrix id cols)ᵀ) = Bqᵀ := by
      calc (Bq.submatrix rows id)ᵀ * (invqᵀ * (Bq.submatrix id cols)ᵀ)
          = ((invq * Bq.submatrix rows id)ᵀ) * (Bq.submatrix id cols)ᵀ := by
              rw [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (Bq.submatrix id cols * (invq * Bq.submatrix rows id))ᵀ := by
              rw [← Matrix.transpose_mul]
        _ = Bqᵀ := by rw [← hfact_q]
    dsimp [M, U, V]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul,
      ← hfact_q, htr]
  have hle : M.rank ≤ 2 * k := by
    let e20 : Fin 20 ⊕ Fin 20 ≃ Fin (20 + 20) := @finSumFinEquiv 20 20
    let ek : Fin k ⊕ Fin k ≃ Fin (k + k) := @finSumFinEquiv k k
    let Ue : Matrix (Fin (20 + 20)) (Fin (k + k)) ℚ := U.submatrix e20.symm ek.symm
    let Ve : Matrix (Fin (k + k)) (Fin (20 + 20)) ℚ := V.submatrix ek.symm e20.symm
    have hM_sub : M.submatrix e20.symm e20.symm = Ue * Ve := by
      ext i j
      simp only [Ue, Ve, hUV, Matrix.submatrix_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp ek.symm]
    have hr_sub : M.rank = (M.submatrix e20.symm e20.symm).rank :=
      (Matrix.rank_submatrix M e20.symm e20.symm).symm
    rw [hr_sub, hM_sub]
    calc (Ue * Ve).rank ≤ Ue.rank := Matrix.rank_mul_le_left Ue Ve
      _ ≤ k + k := Matrix.rank_le_width Ue
      _ = 2 * k := by omega
  -- Lower bound: submatrix of M at Sum.map rows cols has left inverse invM
  let Msub : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ :=
    M.submatrix (Sum.map rows cols) (Sum.map rows cols)
  let invM : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ :=
    Matrix.fromBlocks 0 (-invqᵀ) invq 0
  have hMsub : Msub = Matrix.fromBlocks 0 Sq (-Sqᵀ) 0 := by
    ext i j
    rcases i with a | b <;> rcases j with a' | b' <;>
      simp [Msub, M, Sq, Matrix.submatrix_apply]
  have hleft : invM * Msub = 1 := by
    rw [hMsub]
    dsimp [invM]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have htr : invqᵀ * Sqᵀ = 1 := by rw [← Matrix.transpose_mul, hSinv_q, Matrix.transpose_one]
    rw [htr, hinv_q]
    simp [Matrix.fromBlocks_one]
  have hge : 2 * k ≤ M.rank := by
    have hr1 : Fintype.card (Fin k ⊕ Fin k) = (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ).rank :=
      (Matrix.rank_one (R := ℚ) (n := Fin k ⊕ Fin k)).symm
    have hmul : (invM * Msub).rank ≤ Msub.rank := Matrix.rank_mul_le_right invM Msub
    have hsub : Msub.rank ≤ M.rank := by
      have := Matrix.rank_submatrix_le M (Sum.map rows cols) (Sum.map rows cols)
      exact this
    have hcard : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by simp; omega
    linarith [hleft ▸ hr1]
  omega

-- Case: one_4X (rank 24, 20x20 rank 12, d = 1)
def weights_one_4X : Fin 10 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private def BArr_one_4X : Array (Array ℤ) :=
  #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def rows_one_4X : Fin 12 → Fin 20 := ![2, 3, 5, 6, 7, 8, 12, 13, 15, 16, 17, 18]
def cols_one_4X : Fin 12 → Fin 20 := ![2, 3, 6, 7, 10, 11, 12, 13, 14, 16, 17, 18]
private def invArr_one_4X : Array (Array ℤ) :=
  #[
  #[0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  #[0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  #[-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]
]

theorem rank_one_4X :
    ((neutralBracket40 weights_one_4X).map (Int.cast : ℤ → ℚ)).rank = 24 := by
  exact skew_block_rank_eq weights_one_4X
    (Matrix.of fun i j => mGet BArr_one_4X i.1 j.1)
    rows_one_4X cols_one_4X
    (Matrix.of fun a b => mGet invArr_one_4X a.1 b.1)
    1 (by decide)
    (skewFast_to_skew (by decide +kernel : isSkewFastWith weights_one_4X BArr_one_4X = true))
    (invFast_to_inv (by decide +kernel : isInvFast 12 BArr_one_4X invArr_one_4X rows_one_4X cols_one_4X 1 = true))
    (factFast_to_fact (by decide +kernel : isFactFast 12 BArr_one_4X invArr_one_4X rows_one_4X cols_one_4X 1 = true))

-- Case: tri_12_13_23 (rank 26, 20x20 rank 13, d = 6)
def weights_tri_12_13_23 : Fin 10 → ℤ := ![1, 2, 0, 0, 3, 0, 0, 0, 0, 0]
private def BArr_tri_12_13_23 : Array (Array ℤ) :=
  #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 3, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, -3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  #[2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 2, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, -2, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 3, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0],
  #[0, 0, 0, 0, 2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -3, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -3, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def rows_tri_12_13_23 : Fin 13 → Fin 20 := ![0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 15, 16]
def cols_tri_12_13_23 : Fin 13 → Fin 20 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 16, 17]
private def invArr_tri_12_13_23 : Array (Array ℤ) :=
  #[
  #[0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0],
  #[0, 0, 0, 0, -6, 0, 0, 0, -4, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0],
  #[0, -2, 0, 0, -3, 0, 0, -1, -2, 0, 0, 0, 0],
  #[0, 0, 0, 0, -9, 0, 0, -3, -6, 0, 0, 0, 0],
  #[0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0]
]

theorem rank_tri_12_13_23 :
    ((neutralBracket40 weights_tri_12_13_23).map (Int.cast : ℤ → ℚ)).rank = 26 := by
  exact skew_block_rank_eq weights_tri_12_13_23
    (Matrix.of fun i j => mGet BArr_tri_12_13_23 i.1 j.1)
    rows_tri_12_13_23 cols_tri_12_13_23
    (Matrix.of fun a b => mGet invArr_tri_12_13_23 a.1 b.1)
    6 (by decide)
    (skewFast_to_skew (by decide +kernel : isSkewFastWith weights_tri_12_13_23 BArr_tri_12_13_23 = true))
    (invFast_to_inv (by decide +kernel : isInvFast 13 BArr_tri_12_13_23 invArr_tri_12_13_23 rows_tri_12_13_23 cols_tri_12_13_23 6 = true))
    (factFast_to_fact (by decide +kernel : isFactFast 13 BArr_tri_12_13_23 invArr_tri_12_13_23 rows_tri_12_13_23 cols_tri_12_13_23 6 = true))

-- Case: tri_12_13_23_plus_4X (rank 34, 20x20 rank 17, d = 330)
def weights_tri_12_13_23_plus_4X : Fin 10 → ℤ := ![1, 2, 0, 0, 3, 0, 0, 0, 0, 5]
private def BArr_tri_12_13_23_plus_4X : Array (Array ℤ) :=
  #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 3, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, -3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -2, 0, 0, 0, 0, 0, -5, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, -5, 0, 0, 0, 0, 0, 0, 0],
  #[2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 5, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0],
  #[0, 0, 2, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 0],
  #[0, 0, 0, -2, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 3, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, 0, 0, 0, 0, 0],
  #[0, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0],
  #[0, 0, 0, 0, 2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 2, -3, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, -2, -3, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def rows_tri_12_13_23_plus_4X : Fin 17 → Fin 20 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18]
def cols_tri_12_13_23_plus_4X : Fin 17 → Fin 20 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18]
private def invArr_tri_12_13_23_plus_4X : Array (Array ℤ) :=
  #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -110, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, -330, 0, 0, 0, 0, 0, -220, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, -30, 0, -60, 0, 0, 0, 0, -96, 0, -36, 0, -18],
  #[0, 0, 0, 0, 0, 0, -30, 0, 60, 0, 0, -96, 0, 36, 0, -18, 0],
  #[0, -110, 0, 0, -165, 0, 0, 0, 0, -55, -110, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, -495, 0, 0, 0, 0, -165, -330, 0, 0, 0, 0, 0, 0],
  #[0, 0, 30, 0, 0, 0, 0, 90, 0, 0, 0, 0, 36, 0, 126, 0, -12],
  #[0, 0, 0, 30, 0, 0, 0, 0, 90, 0, 0, -36, 0, 126, 0, 12, 0],
  #[110, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 60, 0, 0, -90, 0, 0, 0, 0, 0, 0, -18, 0, 12, 0, -144],
  #[0, 0, 0, -60, 0, 0, -90, 0, 0, 0, 0, -18, 0, -12, 0, -144, 0],
  #[0, 0, 0, -96, 0, 0, -36, 0, -18, 0, 0, 0, 0, -30, 0, -60, 0],
  #[0, 0, 0, 36, 0, 0, 126, 0, -12, 0, 0, 30, 0, 0, 0, 90, 0],
  #[0, 0, 0, -18, 0, 0, 12, 0, -144, 0, 0, 60, 0, -90, 0, 0, 0],
  #[0, 0, -96, 0, 0, 36, 0, -18, 0, 0, 0, 0, 0, 0, -30, 0, 60],
  #[0, 0, -36, 0, 0, 126, 0, 12, 0, 0, 0, 0, 30, 0, 0, 0, 90],
  #[0, 0, -18, 0, 0, -12, 0, -144, 0, 0, 0, 0, -60, 0, -90, 0, 0]
]

theorem rank_tri_12_13_23_plus_4X :
    ((neutralBracket40 weights_tri_12_13_23_plus_4X).map (Int.cast : ℤ → ℚ)).rank = 34 := by
  exact skew_block_rank_eq weights_tri_12_13_23_plus_4X
    (Matrix.of fun i j => mGet BArr_tri_12_13_23_plus_4X i.1 j.1)
    rows_tri_12_13_23_plus_4X cols_tri_12_13_23_plus_4X
    (Matrix.of fun a b => mGet invArr_tri_12_13_23_plus_4X a.1 b.1)
    330 (by decide)
    (skewFast_to_skew (by decide +kernel : isSkewFastWith weights_tri_12_13_23_plus_4X BArr_tri_12_13_23_plus_4X = true))
    (invFast_to_inv (by decide +kernel : isInvFast 17 BArr_tri_12_13_23_plus_4X invArr_tri_12_13_23_plus_4X rows_tri_12_13_23_plus_4X cols_tri_12_13_23_plus_4X 330 = true))
    (factFast_to_fact (by decide +kernel : isFactFast 17 BArr_tri_12_13_23_plus_4X invArr_tri_12_13_23_plus_4X rows_tri_12_13_23_plus_4X cols_tri_12_13_23_plus_4X 330 = true))

-- Case: two_disj_12_34 (rank 32, 20x20 rank 16, d = 210)
def weights_two_disj_12_34 : Fin 10 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 5, 0, 0]
private def BArr_two_disj_12_34 : Array (Array ℤ) :=
  #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, -2, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0],
  #[0, 0, 2, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, -5, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0],
  #[0, 0, 0, 0, 0, 0, 5, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0]
]
def rows_two_disj_12_34 : Fin 16 → Fin 20 := ![1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19]
def cols_two_disj_12_34 : Fin 16 → Fin 20 := ![1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19]
private def invArr_two_disj_12_34 : Array (Array ℤ) :=
  #[
  #[0, 0, 0, 20, 0, 0, 0, 0, 0, 50, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, -20, 0, 0, 0, -50, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -50, 0, 0, 0],
  #[0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 50, 0, 0, 0, 0],
  #[0, 0, -105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0],
  #[0, 0, 0, 0, -50, 0, 0, 0, -20, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 42, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -20, 0, 0, 0],
  #[0, 0, 0, 50, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, -42, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -105, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -42, 0]
]

theorem rank_two_disj_12_34 :
    ((neutralBracket40 weights_two_disj_12_34).map (Int.cast : ℤ → ℚ)).rank = 32 := by
  exact skew_block_rank_eq weights_two_disj_12_34
    (Matrix.of fun i j => mGet BArr_two_disj_12_34 i.1 j.1)
    rows_two_disj_12_34 cols_two_disj_12_34
    (Matrix.of fun a b => mGet invArr_two_disj_12_34 a.1 b.1)
    210 (by decide)
    (skewFast_to_skew (by decide +kernel : isSkewFastWith weights_two_disj_12_34 BArr_two_disj_12_34 = true))
    (invFast_to_inv (by decide +kernel : isInvFast 16 BArr_two_disj_12_34 invArr_two_disj_12_34 rows_two_disj_12_34 cols_two_disj_12_34 210 = true))
    (factFast_to_fact (by decide +kernel : isFactFast 16 BArr_two_disj_12_34 invArr_two_disj_12_34 rows_two_disj_12_34 cols_two_disj_12_34 210 = true))

-- Case: all_ten_primes (rank 36, 20x20 rank 18, d = 566479107675557154)
def weights_all_ten_primes : Fin 10 → ℤ := ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
private def BArr_all_ten_primes : Array (Array ℤ) :=
  #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 11, -3, 0, 0, -13, 5, 0, 0, -17, 7, 0, 0],
  #[0, 0, 0, 0, -11, 2, 0, 0, 0, 0, 0, 0, -19, 0, 5, 0, 23, 0, -7, 0],
  #[0, 0, 0, 0, 13, 0, -2, 0, 19, 0, -3, 0, 0, 0, 0, 0, -29, 0, 0, 7],
  #[0, 0, 0, 0, -17, 0, 0, -2, 23, 0, 0, 3, -29, 0, 0, -5, 0, 0, 0, 0],
  #[3, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, -13, 0, 0, 23, -17, 0],
  #[-5, 0, 2, 0, 0, 0, 0, 0, 0, -19, 11, 0, 0, 0, 0, 0, 0, 29, 0, -17],
  #[7, 0, 0, 2, 0, 0, 0, 0, 0, 23, 0, 11, 0, 29, 0, 13, 0, 0, 0, 0],
  #[0, -5, 3, 0, 0, 13, -11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -29, 23],
  #[0, -7, 0, -3, 0, -17, 0, -11, 0, 0, 0, 0, 0, 0, -29, -19, 0, 0, 0, 0],
  #[0, 0, 7, 5, 0, 0, -17, -13, 0, 0, 23, 19, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 11, -13, -17, 0, -3, 5, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-11, 0, -19, 23, 0, 0, 0, 0, 0, 2, 5, -7, 0, 0, 0, 0, 0, 0, 0, 0],
  #[13, 19, 0, -29, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -3, 7, 0, 0, 0, 0],
  #[-17, 23, -29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 3, -5],
  #[0, 0, 0, 0, 3, 0, 19, 23, -2, 0, -13, -17, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, -5, -19, 0, 29, 0, 0, 0, 0, 2, 0, 11, -17, 0, 0, 0, 0],
  #[0, 0, 0, 0, 7, 23, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 11, 13],
  #[0, 0, 0, 0, 0, 0, 0, 0, -5, 13, 0, -29, 3, -11, 0, 23, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, -7, -17, -29, 0, 0, 0, 0, 0, -3, -11, 0, -19],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, -17, 23, 0, 5, -13, 19, 0]
]
def rows_all_ten_primes : Fin 18 → Fin 20 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
def cols_all_ten_primes : Fin 18 → Fin 20 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
private def invArr_all_ten_primes : Array (Array ℤ) :=
  #[
  #[720485680994684, 989154854305662, 88777186597658, -1699204726213694, 124073737646430124, -100888002626985628, -83096959014920432, -67339155482133732, -56929034788922958, 40312317453915246, 50311778161924664, 10317049332319128, -14201838638030176, -33506355273863786, -10097370181152968, -7775882696435728, -3963883330394258, -1854971860862400],
  #[2568699942606666, 1566103699255293, 206072223427287, -1390575249872613, -6863995953140769, 6508695919310991, 6072107062147173, -790977807806427, 4648537030777218, -2132114020513380, -56745771552869004, 1311982241394960, 33875577271732860, 24430587168013857, 2192209782869700, 12670167256421040, 6811804210416453, -839315739803544],
  #[2058610745908574, 364640459075211, -384242969288095, -292403654047799, -97505755614396179, 78181860384099605, 65821101636003559, 48642527918036997, 45114199035087828, -32586760111154934, -82656279440314948, 841301261593914, 43374913279758038, 19525923614568223, 8912632068028156, 15367135143117704, 7733303006180575, -1841289278127036],
  #[-5565140898179434, -4388555576387697, -680839421882503, 4919373794870665, 120118618485181537, -94145289394151983, -79098204900345917, -69956377902416889, -55042292647794894, 54456688076936730, 28060049308204316, -15176147913977622, -38390946186522046, -3220576779244097, 11005186240740952, -11628591559665418, -6707480123362967, 3396545180960412],
  #[-1825672245779516, 49402705145530704, 40369450887314632, -31637097976540756, 28037485420308518, -21816755644432418, -18358991484807646, -17141814213677388, -4079429410558566, 20903676558496770, 14479815628763716, -6748459338778212, -11080439394011648, -301727370950410, 6611507646218012, -3097362395625104, 1707714603333182, 1212180680505984],
  #[1719341543864054, -6542421046741041, -5494553449091311, 3608486171546065, 10360811252485393, -8428173753950779, -6865660008779189, 20272899158992017, -5590384760189526, 2292097575856632, -2475186286053850, 336199939420710, 2217623710754660, 2958505374819913, -1679000538798350, 1084942236616640, 10181220148542421, 173884894585176],
  #[1425797508629554, -8344370066062215, -6692025896653433, 4816907774301683, -11227885526834053, 8403258432216703, 7077199043922305, -13913540528683437, 3584082733537596, -5209312885887426, 325690702245466, 30417435479652, -947639843598146, -2283145011245977, -550014519512962, -285925616066888, 11045159081591903, 84837681294900],
  #[-14010302550352550, -9285381761761911, -265679156350673, 11695050628844063, 133881072591015815, -103286029034663657, -87395902138200331, -59688343628620317, -62151408977596770, 79787418177937782, 83445398271872338, -37233270021625626, -64287498881832434, -7051145132175079, 39507306620937896, -18942954954889862, -16158029184819457, 6162063839399364],
  #[-49056123087958410, 1093400966609172, 29803744900151658, 20478050373154284, -140410824005230623, 123187013772964497, 99479157430087755, 73463861753896383, 60210014163473376, -64193590015351596, -66273194097445986, 46580474400398694, 65357087350301694, -209207160021393, 1699670650081635, 10123086899144457, 2603143688547078, -14445898251566580],
  #[-4198396131963308, 7014246331450776, 8791846828597624, 1811338630498154, 249575945531105513, -196338383600075681, -154480495215855595, -122292902475968301, -98249278111672296, 100053721440663456, 102559723701016894, -86295060844958982, -111801594870507614, 8522424944744447, -24333651628935445, 2252928217918033, 11131579081293506, 42238164810217380],
  #[9663617142388662, 1122688597888575, -3650746998854739, -4686239822706051, -233684371916743047, 182834149112972997, 153369884371605663, 123756934709263212, 104146969353105114, -80630048513167056, -96808288622419902, 79060931954170353, 105354860677417833, -2452454906076267, -272129420636961, 26619674124109029, 16293995351191299, -14060732298586002],
  #[-19302270553330674, -14157673532051985, -1429325810925207, 16797713834964309, 368750928457209597, -288504999443118939, -242557809028797405, -202610734757205840, -167526691335088254, 175024853743416066, 197642698280492322, -117469748320271919, -178246253705857701, -10244761603971609, 20688913696590555, -48042033839195253, -21981278343128403, 21097484863356330],
  #[-35631739610229650, -26332602455462610, 325527197635180, 13465521606131834, -117168173346061831, 101639152115739901, 82450166208944561, 63600931838688381, 47428670628904002, -62224456791026526, -61024174107005390, 37093056962249004, 55242872638857352, 1622623562713733, -9895625361702439, 13603347721208851, 4675285916578100, -11253174258604134],
  #[19272668516913044, 6591089768207970, -5150755517098738, -14806517022551090, -423585936704679077, 332062210515480269, 290395008047406703, 226463074731146367, 185858201182746018, -189548714570941470, -208517955771805846, 126577925423454234, 190743771467310854, 11118120179850169, -4507248137907959, 38413320245427203, 13334195061437518, -43480079276338338],
  #[16555712261816274, 17254848007311003, 5175771204793641, -17056638315304197, -137110449407737281, 105000365093136567, 88943113190719731, 64282393460615292, 51138508593620988, -81041701541628042, -75134945778299022, 37136150322984999, 60368542363868091, 3680118577858449, -41446283187107589, 32899218331366401, 17341484610869589, -5791525421344632],
  #[-18764032141483746, -14990910221245491, -2798288046471021, 15769926035513169, 106056292591968225, -80458437776590419, -68762593347127095, -70360575672841506, -59905615709780802, 67638779993322018, 85059603494129550, -33513327370877211, -63325318225126893, -12674095448119599, 39344411660687601, -43050223223382687, -27673982332118499, 4889529811231416],
  #[-34056638769336848, 23321739986066625, 18928662060423643, -612910782261505, -54476188235568064, 51435395658805228, 40592174160914012, 28604347085372499, 26598228042839388, -23986953231722286, -26937227593612988, 19312255567930623, 27019642937535295, 138836650964102, 4143439967355932, 2509854096566380, 23714334792005, -7472455048276518],
  #[-6433934764152478, 4315089623247183, 7186747538011085, 2691477782974435, 280270732952969698, -201238950167990038, -178252590880535444, -142030078003173645, -116800914448990356, 105334012017563082, 118289564650213556, -84805991841782301, -118651475508307165, -609673989016274, -18195105943606484, -11021533206661060, -104136861477935, 32813824342431666]
]

theorem rank_all_ten_primes :
    ((neutralBracket40 weights_all_ten_primes).map (Int.cast : ℤ → ℚ)).rank = 36 := by
  exact skew_block_rank_eq weights_all_ten_primes
    (Matrix.of fun i j => mGet BArr_all_ten_primes i.1 j.1)
    rows_all_ten_primes cols_all_ten_primes
    (Matrix.of fun a b => mGet invArr_all_ten_primes a.1 b.1)
    566479107675557154 (by decide)
    (skewFast_to_skew (by decide +kernel : isSkewFastWith weights_all_ten_primes BArr_all_ten_primes = true))
    (invFast_to_inv (by decide +kernel : isInvFast 18 BArr_all_ten_primes invArr_all_ten_primes rows_all_ten_primes cols_all_ten_primes 566479107675557154 = true))
    (factFast_to_fact (by decide +kernel : isFactFast 18 BArr_all_ten_primes invArr_all_ten_primes rows_all_ten_primes cols_all_ten_primes 566479107675557154 = true))

private def nd1Arr : Array ℤ := #[-110030, 99087, 138871, 23621, -213781, 274633, 242957, 196002, 202722, 0, -110030, 99087, 138871, 23621, -213781, 274633, 242957, 196002, 202722, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def nd2Arr : Array ℤ := #[4402, -2505, -3269, 1313, 10715, -5519, -3211, -984, 0, 8814, 4402, -2505, -3269, 1313, 10715, -5519, -3211, -984, 0, 8814, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def nullDoublet1 : Fin 40 → ℤ := fun i => nd1Arr.getD i.1 0
def nullDoublet2 : Fin 40 → ℤ := fun i => nd2Arr.getD i.1 0

/-- With all ten pairs carrying generic distinct prime amounts, two linearly independent states
in `L₀ ⊕ Lbar₀` lie in `ker (neutralBracket40 weights_all_ten_primes)`, and their projections onto
the `10` neutral doublets `L₀` (`0..9`) are already linearly independent (`rank = 2`).
Note: neither massless state is supported purely on `L₀` (`pure_L0_null = 0`). -/
theorem all_ten_two_massless_doublets :
    (neutralBracket40 weights_all_ten_primes) *ᵥ nullDoublet1 = 0 ∧
    (neutralBracket40 weights_all_ten_primes) *ᵥ nullDoublet2 = 0 ∧
    (∀ i : Fin 20, nullDoublet1 (loIdx i) = 0 ∧ nullDoublet2 (loIdx i) = 0) ∧
    (∃ i j : Fin 10,
      nullDoublet1 ⟨i.1, by omega⟩ * nullDoublet2 ⟨j.1, by omega⟩ -
      nullDoublet1 ⟨j.1, by omega⟩ * nullDoublet2 ⟨i.1, by omega⟩ ≠ 0) := by
  have h1 : (List.finRange 40).all (fun i =>
      decide (((List.finRange 40).map fun j =>
        neutralFast weights_all_ten_primes i j * (nd1Arr.getD j.1 0)).sum = 0)) = true := by
    decide +kernel
  have h2 : (List.finRange 40).all (fun i =>
      decide (((List.finRange 40).map fun j =>
        neutralFast weights_all_ten_primes i j * (nd2Arr.getD j.1 0)).sum = 0)) = true := by
    decide +kernel
  refine ⟨?_, ?_, fun i => by fin_cases i <;> decide, ⟨0, 1, by decide⟩⟩
  · ext i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_def, neutralBracket40_eq_fast, nullDoublet1] using
      decide_eq_true_eq.mp (List.all_eq_true.mp h1 i (List.mem_finRange i))
  · ext i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_def, neutralBracket40_eq_fast, nullDoublet2] using
      decide_eq_true_eq.mp (List.all_eq_true.mp h2 i (List.mem_finRange i))

theorem witness_neutral_table :
    neutral40 0 ∈ rl ∧ neutral40 39 ∈ rl ∧
    neutralBracket40 weights_one_4X 2 36 = -1 ∧
    ((neutralBracket40 weights_one_4X).map (Int.cast : ℤ → ℚ)).rank = 24 ∧
    ((neutralBracket40 weights_all_ten_primes).map (Int.cast : ℤ → ℚ)).rank = 36 := by
  refine ⟨neutral40_in_rl 0, neutral40_in_rl 39, ?_, rank_one_4X, rank_all_ten_primes⟩
  rw [neutralBracket40_eq_fast]; decide +kernel

#print axioms neutral40_in_rl
#print axioms neutralBracket40_one4X_eq_batch29
#print axioms rank_one_4X
#print axioms rank_tri_12_13_23
#print axioms rank_tri_12_13_23_plus_4X
#print axioms rank_two_disj_12_34
#print axioms rank_all_ten_primes
#print axioms all_ten_two_massless_doublets
#print axioms witness_neutral_table

end Physics.Masses.TheNeutralTableManyAmounts
