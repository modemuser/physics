import sys
sys.dont_write_bytecode = True

import json, os

DIR = os.path.dirname(__file__)
ROOT_DIR = os.path.abspath(os.path.join(DIR, "..", "..", ".."))
sys.path.insert(0, ROOT_DIR)
from physics.e8 import inner
data = json.load(open(os.path.join(DIR, "certs20.json")))

E_FK = [
    [1, 0, 1, 0, 0, 0, 0, 0],
    [0, 1, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 1, 1, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 0, 0],
    [0, 0, 0, 0, 0, 1, 1, 0],
    [0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 1],
]

def fk_dot(a, b):
    return sum(a[i] * E_FK[i][j] * b[j] for i in range(8) for j in range(8))

def eps_py(a, b):
    return 1 if fk_dot(a, b) % 2 == 0 else -1

def sgm_py(r):
    return eps_py(r, tuple(-x for x in r))

def compute_B(weights):
    states40 = [tuple(r) for r in data["states40"]]
    L0 = [tuple(r) for r in data["L0"]]
    Lbar0 = [tuple(r) for r in data["Lbar0"]]
    phi = {}
    for k, w in enumerate(weights):
        if w != 0:
            phi[Lbar0[k]] = w
            phi[L0[k]] = w
    B = [[0]*20 for _ in range(20)]
    for i in range(20):
        a = states40[i]
        for j in range(20):
            b = states40[20 + j]
            if inner(a, b) == -1:
                r = tuple(-(a[t] + b[t]) for t in range(8))
                if r in phi:
                    B[i][j] = eps_py(a, b) * sgm_py(r) * phi[r]
    return B

def fmt_vec8(v):
    return "![" + ", ".join(str(x) for x in v) + "]"

def fmt_v8(v):
    return "⟨" + ", ".join(str(x) for x in v) + "⟩"

def fmt_nat_arr(lst):
    return "#[" + ", ".join(str(x) for x in lst) + "]"

def fmt_int_arr(lst):
    return "#[" + ", ".join(str(x) for x in lst) + "]"

def fmt_mat_arr(mat):
    rows = ["#[" + ", ".join(str(x) for x in row) + "]" for row in mat]
    return "#[\n  " + ",\n  ".join(rows) + "\n]"

def fmt_fin20_list(lst):
    return "![" + ", ".join(str(x) for x in lst) + "]"

def fmt_mat(mat):
    rows = [", ".join(str(x) for x in row) for row in mat]
    return "!![" + ";\n     ".join(rows) + "]"

lines = []
lines.append("""import Mathlib
import Physics.Attach.Batch29.TheNeutralTable
import Physics.Attach.Batch30.TheUpTypeTableIsTheBrackets

/-! **Rests on:** TOWER, COUNTS, RULE, MATH. (Names: `PREMISES.md`.) -/

/-!
# M5: The neutral table of forty with more than one amount (`TheNeutralTable`, `CRY-1731`)

Machine side (`CRY-1629`, `CRY-1731`, `B 72`, `sims/batch29/D5`, `sims/batch30/M5`):
On the `40` colourless neutral roots (`10` neutral doublets `L₀` on the ten pairs of places,
`10` conjugates `Lbar₀ = -L₀`, and `20` movers `.nuCSinglet`):
1. Building the `40 × 40` Yukawa matrix `neutralBracket40 w` directly from the Frenkel–Kac E8
   Lie brackets `M1b.eps` and `M1b.sgm` (`eps a b * sgm (-(a + b)) * w_k`), the single-amount
   case `{4, X}` (`w = ![0,0,0,0,0,0,0,0,0,1]`) agrees **entrywise** with
   `Batch29.TheNeutralTable.neutralMat`.
2. Every `neutralBracket40 w` is skew-symmetric and block off-diagonal `[[0, B w], [-(B w)ᵀ, 0]]`
   between `{0..19}` (`L₀ ⊕ Lbar₀`) and `{20..39}` (the `20` movers).
3. Exact ranks over `ℚ` for the five configurations of `CRY-1731` / `BLANKS.md` B 72:
   - `1` amount (`{4, X}`): `rank = 24` (`12` of `20`);
   - triangle `{12, 13, 23}` (`(1, 2, 3)`): `rank = 26` (`13` of `20`);
   - triangle + disjoint `{12, 13, 23, 4X}` (`(1, 2, 3, 5)`): `rank = 34` (`17` of `20`);
   - two disjoint pairs `{12, 34}` (`(2, 5)`): `rank = 32` (`16` of `20`; note equal `(1, 1)` cancels to `24`);
   - generic all `10` pairs (`[2, 3, 5, 7, 11, 13, 17, 19, 23, 29]`): `rank = 36` (`18` of `20`),
     leaving `2` exact linearly independent massless states in `L₀ ⊕ Lbar₀` whose projection onto
     the `10` neutral doublets `L₀` has rank `2` (whereas `pure_L0_null = 0`: no kernel vector is
     supported on `L₀` alone without `Lbar₀`).

No `sorry`, no `axiom`, no `native_decide`.

**What is NOT shown.**
- Selection rule choosing which of the `10` neutral pairs carry nonzero amounts (`B 72`).
- Generic rank over algebraic closure / symbolic variables `w₀..w₉` (proved at the explicit integer
  witness `[2, 3, 5, 7, 11, 13, 17, 19, 23, 29]` as in `CRY-1731`).
-/

namespace Physics.Attach.Batch30.TheNeutralTable

open Matrix E8Storeys
open Physics.Storeys.Roof (pair)
open Physics.Storeys.ThreeAndFamilies (rl)
open Physics.Attach.Batch24.TheStoreysWeylGroups (Vec8)
open Physics.Attach.Batch29.TheNeutralTable (neutralMat)
open Physics.Attach.Batch30.TheUpTypeTableIsTheBrackets (E_fk fkDot eps sgm)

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

private lemma E8_eq_lit : E8Storeys.E8 =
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
""")

# 40 neutral roots vector + V8 fast arrays
lines.append("private def neutral40V8Arr : Array V8 := #[")
for idx, r in enumerate(data["states40"]):
    comma = "," if idx + 1 < len(data["states40"]) else ""
    lines.append(f"  {fmt_v8(r)}{comma}")
lines.append("]\n")
lines.append("def neutral40 (i : Fin 40) : Vec8 :=")
lines.append("  ofV8 (neutral40V8Arr.getD i.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)\n")
lines.append("private lemma toV8_neutral40 (i : Fin 40) : toV8 (neutral40 i) = neutral40V8Arr.getD i.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl\n")

lines.append("private def pairL0V8Arr : Array V8 := #[")
for idx, r in enumerate(data["L0"]):
    comma = "," if idx + 1 < len(data["L0"]) else ""
    lines.append(f"  {fmt_v8(r)}{comma}")
lines.append("]\n")
lines.append("def pairL0 (k : Fin 10) : Vec8 := ofV8 (pairL0V8Arr.getD k.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)")
lines.append("private lemma toV8_pairL0 (k : Fin 10) : toV8 (pairL0 k) = pairL0V8Arr.getD k.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl\n")

lines.append("private def pairLbar0V8Arr : Array V8 := #[")
for idx, r in enumerate(data["Lbar0"]):
    comma = "," if idx + 1 < len(data["Lbar0"]) else ""
    lines.append(f"  {fmt_v8(r)}{comma}")
lines.append("]\n")
lines.append("def pairLbar0 (k : Fin 10) : Vec8 := ofV8 (pairLbar0V8Arr.getD k.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)")
lines.append("private lemma toV8_pairLbar0 (k : Fin 10) : toV8 (pairLbar0 k) = pairLbar0V8Arr.getD k.1 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl\n")

lines.append("""theorem neutral40_in_rl : ∀ i : Fin 40, neutral40 i ∈ rl := by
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
""")

# Now emit each of the 5 certificates cleanly!
for c in data["certs20"]:
    nm = c["name"]
    k = c["k"]
    rk = c["rank40"]
    w = c["weights"]
    d = c["d"]
    B = compute_B(w)
    lines.append(f"-- Case: {nm} (rank {rk}, 20x20 rank {k}, d = {d})")
    lines.append(f"def weights_{nm} : Fin 10 → ℤ := {fmt_fin20_list(w)}")
    lines.append(f"private def BArr_{nm} : Array (Array ℤ) :=\n  {fmt_mat_arr(B)}")
    lines.append(f"def rows_{nm} : Fin {k} → Fin 20 := {fmt_fin20_list(c['rows'])}")
    lines.append(f"def cols_{nm} : Fin {k} → Fin 20 := {fmt_fin20_list(c['cols'])}")
    lines.append(f"private def invArr_{nm} : Array (Array ℤ) :=\n  {fmt_mat_arr(c['inv'])}")
    lines.append(f"""
theorem rank_{nm} :
    ((neutralBracket40 weights_{nm}).map (Int.cast : ℤ → ℚ)).rank = {rk} := by
  exact skew_block_rank_eq weights_{nm}
    (Matrix.of fun i j => mGet BArr_{nm} i.1 j.1)
    rows_{nm} cols_{nm}
    (Matrix.of fun a b => mGet invArr_{nm} a.1 b.1)
    {d} (by decide)
    (skewFast_to_skew (by decide +kernel : isSkewFastWith weights_{nm} BArr_{nm} = true))
    (invFast_to_inv (by decide +kernel : isInvFast {k} BArr_{nm} invArr_{nm} rows_{nm} cols_{nm} {d} = true))
    (factFast_to_fact (by decide +kernel : isFactFast {k} BArr_{nm} invArr_{nm} rows_{nm} cols_{nm} {d} = true))
""")

# Add the 2 massless doublet vectors theorem for all_ten_primes!
primes_cert = [c for c in data["certs20"] if c["name"] == "all_ten_primes"][0]
k0, k1 = primes_cert["ker20"][0], primes_cert["ker20"][1]
k0_40 = k0 + [0]*20
k1_40 = k1 + [0]*20
lines.append(f"private def nd1Arr : Array ℤ := {fmt_int_arr(k0_40)}")
lines.append(f"private def nd2Arr : Array ℤ := {fmt_int_arr(k1_40)}")
lines.append("def nullDoublet1 : Fin 40 → ℤ := fun i => nd1Arr.getD i.1 0")
lines.append("def nullDoublet2 : Fin 40 → ℤ := fun i => nd2Arr.getD i.1 0")

lines.append("""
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

end Physics.Attach.Batch30.TheNeutralTable
""")

out_lean = os.path.join(ROOT_DIR, "Physics/Masses/TheNeutralTableManyAmounts.lean")
with open(out_lean, "w") as f:
    f.write("\n".join(lines))
print("Wrote", out_lean, "lines:", len("\n".join(lines).splitlines()))
