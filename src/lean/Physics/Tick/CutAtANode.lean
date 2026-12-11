import Mathlib
import Physics.Tick.TheTickIsTheSquareTimesTheRest

/-!
# Cut E9 at Any Node (`CutAtANode`)

**Records:** CRY-1617
**Shows:**
- Proves the main results (gen9Mat_eight, toV8_ofV8, ofV8_toV8, stepV8_toV8, mulVec8_mulMat8, mulMat8_assoc, evalOrd8From_eq_mul, mulVec8_evalOrd8) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.CutAtANode

open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulVec8_eq mulMat8 mulMat8_eq sMat E8Tab)
open Physics.Tick.TheSquareOfTheCopies (C4)
open Physics.Tick.TheTickIsTheSquareTimesTheRest
  (gen9Mat evalOrd8 evalOrd8From c6 W_eq_C4_mul_c6)

set_option maxHeartbeats 8000000

private def sThetaMat8 : Mat8 :=
  !![1, 0, 0, 0, 0, 0, 0, -2;
     0, 1, 0, 0, 0, 0, 0, -3;
     0, 0, 1, 0, 0, 0, 0, -4;
     0, 0, 0, 1, 0, 0, 0, -6;
     0, 0, 0, 0, 1, 0, 0, -5;
     0, 0, 0, 0, 0, 1, 0, -4;
     0, 0, 0, 0, 0, 0, 1, -3;
     0, 0, 0, 0, 0, 0, 0, -1]

private lemma gen9Mat_eight : gen9Mat 8 = sThetaMat8 := by decide

def pyToLean (d : ℕ) : ℕ := if d = 0 then 8 else d - 1
def stdOrd : List ℕ := [3, 1, 2, 4, 0, 5, 6, 7, 8]
def cutWord (d : ℕ) : List ℕ := stdOrd.filter (· ≠ pyToLean d)
def cutMat (d : ℕ) : Mat8 := evalOrd8 (cutWord d)
def nodeMat (d : ℕ) : Mat8 := gen9Mat (pyToLean d)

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

private def toV8 (v : Vec8) : V8 := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩
private def ofV8 (u : V8) : Vec8
  | 0 => u.x0 | 1 => u.x1 | 2 => u.x2 | 3 => u.x3
  | 4 => u.x4 | 5 => u.x5 | 6 => u.x6 | 7 => u.x7
private def e8 (j : Fin 8) : Vec8 := fun r => if r = j then 1 else 0
private def eV8 (j : Fin 8) : V8 := toV8 (e8 j)

private def stepV8 (k : ℕ) (v : V8) : V8 :=
  match k with
  | 0 => ⟨-v.x0 + v.x2, v.x1, v.x2, v.x3, v.x4, v.x5, v.x6, v.x7⟩
  | 1 => ⟨v.x0, -v.x1 + v.x3, v.x2, v.x3, v.x4, v.x5, v.x6, v.x7⟩
  | 2 => ⟨v.x0, v.x1, v.x0 - v.x2 + v.x3, v.x3, v.x4, v.x5, v.x6, v.x7⟩
  | 3 => ⟨v.x0, v.x1, v.x2, v.x1 + v.x2 - v.x3 + v.x4, v.x4, v.x5, v.x6, v.x7⟩
  | 4 => ⟨v.x0, v.x1, v.x2, v.x3, v.x3 - v.x4 + v.x5, v.x5, v.x6, v.x7⟩
  | 5 => ⟨v.x0, v.x1, v.x2, v.x3, v.x4, v.x4 - v.x5 + v.x6, v.x6, v.x7⟩
  | 6 => ⟨v.x0, v.x1, v.x2, v.x3, v.x4, v.x5, v.x5 - v.x6 + v.x7, v.x7⟩
  | 7 => ⟨v.x0, v.x1, v.x2, v.x3, v.x4, v.x5, v.x6, v.x6 - v.x7⟩
  | 8 => ⟨v.x0 - 2 * v.x7, v.x1 - 3 * v.x7, v.x2 - 4 * v.x7, v.x3 - 6 * v.x7,
          v.x4 - 5 * v.x7, v.x5 - 4 * v.x7, v.x6 - 3 * v.x7, -v.x7⟩
  | _ => v

private def applyV8 (ord : List ℕ) (v : V8) : V8 := ord.foldl (fun cur k => stepV8 k cur) v
private lemma toV8_ofV8 (u : V8) : toV8 (ofV8 u) = u := by cases u; rfl
private lemma ofV8_toV8 (v : Vec8) : ofV8 (toV8 v) = v := by ext i; fin_cases i <;> simp [ofV8, toV8]

private lemma stepV8_toV8 (k : ℕ) (v : Vec8) :
    ofV8 (stepV8 k (toV8 v)) = mulVec8 (gen9Mat k) v := by
  by_cases hk : k < 9
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hg : gen9Mat 0 = sMat 0 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · have hg : gen9Mat 1 = sMat 1 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · have hg : gen9Mat 2 = sMat 2 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · have hg : gen9Mat 3 = sMat 3 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · have hg : gen9Mat 4 = sMat 4 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · have hg : gen9Mat 5 = sMat 5 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · have hg : gen9Mat 6 = sMat 6 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · have hg : gen9Mat 7 = sMat 7 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · rw [gen9Mat_eight]
      ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sThetaMat8, Fin.sum_univ_eight] <;> ring
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · rw [← mulVec8_eq, show gen9Mat (n + 9) = 1 from rfl, Matrix.one_mulVec]
      ext i; fin_cases i <;> rfl

private lemma mulVec8_mulMat8 (A B : Mat8) (v : Vec8) :
    mulVec8 (mulMat8 A B) v = mulVec8 A (mulVec8 B v) := by
  rw [← mulVec8_eq, ← mulMat8_eq, ← Matrix.mulVec_mulVec, mulVec8_eq, mulVec8_eq]

private lemma mulMat8_assoc (A B C : Mat8) :
    mulMat8 (mulMat8 A B) C = mulMat8 A (mulMat8 B C) := by
  rw [← mulMat8_eq, ← mulMat8_eq, ← mulMat8_eq, ← mulMat8_eq, Matrix.mul_assoc]

private lemma evalOrd8From_eq_mul (l : List ℕ) (B acc : Mat8) :
    evalOrd8From l (mulMat8 B acc) = mulMat8 (evalOrd8From l B) acc := by
  induction l generalizing B acc with
  | nil => rfl
  | cons k t ih =>
    simp only [evalOrd8From, List.foldl_cons]
    rw [← mulMat8_assoc]
    exact ih (mulMat8 (gen9Mat k) B) acc

private lemma mulVec8_evalOrd8 (ord : List ℕ) (v : Vec8) :
    mulVec8 (evalOrd8 ord) v = ofV8 (applyV8 ord (toV8 v)) := by
  induction ord using List.reverseRecOn with
  | nil =>
    change mulVec8 (1 : Mat8) v = ofV8 (toV8 v)
    rw [← mulVec8_eq, Matrix.one_mulVec]
    exact (ofV8_toV8 v).symm
  | append_singleton xs k ih =>
    have hev : evalOrd8 (xs ++ [k]) = mulMat8 (gen9Mat k) (evalOrd8 xs) := by
      simp [evalOrd8, evalOrd8From, List.foldl_append]
    rw [hev, mulVec8_mulMat8, ih, ← stepV8_toV8 k _, toV8_ofV8]
    simp [applyV8, List.foldl_append]

private lemma evalOrd8_append (l1 l2 : List ℕ) :
    evalOrd8 (l1 ++ l2) = mulMat8 (evalOrd8 l2) (evalOrd8 l1) := by
  have hmul : evalOrd8From l2 (mulMat8 1 (evalOrd8From l1 1)) =
      mulMat8 (evalOrd8From l2 1) (evalOrd8From l1 1) :=
    evalOrd8From_eq_mul l2 1 (evalOrd8From l1 1)
  have h1 : mulMat8 (1 : Mat8) (evalOrd8From l1 1) = evalOrd8From l1 1 := by
    rw [← mulMat8_eq, Matrix.one_mul]
  rw [h1] at hmul
  change List.foldl (fun M k => mulMat8 (gen9Mat k) M) 1 (l1 ++ l2) =
    mulMat8 (evalOrd8From l2 1) (evalOrd8From l1 1)
  rw [List.foldl_append]
  exact hmul

private lemma evalOrd8_cons (k : ℕ) (l : List ℕ) :
    evalOrd8 (k :: l) = mulMat8 (evalOrd8 l) (gen9Mat k) := by
  rw [show k :: l = [k] ++ l from rfl, evalOrd8_append]
  have h1 : evalOrd8 [k] = gen9Mat k := by
    simp only [evalOrd8, evalOrd8From, List.foldl_cons, List.foldl_nil, ← mulMat8_eq, Matrix.mul_one]
  rw [h1]

private lemma evalOrd8_snoc (l : List ℕ) (k : ℕ) :
    evalOrd8 (l ++ [k]) = mulMat8 (gen9Mat k) (evalOrd8 l) := by
  rw [evalOrd8_append]
  have h1 : evalOrd8 [k] = gen9Mat k := by
    simp only [evalOrd8, evalOrd8From, List.foldl_cons, List.foldl_nil, ← mulMat8_eq, Matrix.mul_one]
  rw [h1]

private def iterApply (ord : List ℕ) : ℕ → V8 → V8
  | 0, u => u
  | n + 1, u => iterApply ord n (applyV8 ord u)

private lemma mulVec8_pow_evalOrd8 (ord : List ℕ) (n : ℕ) (v : Vec8) :
    mulVec8 (evalOrd8 ord ^ n) v = ofV8 (iterApply ord n (toV8 v)) := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero, ← mulVec8_eq, Matrix.one_mulVec]
    exact (ofV8_toV8 v).symm
  | succ n ih =>
    rw [pow_succ, ← mulVec8_eq, ← Matrix.mulVec_mulVec, mulVec8_eq, mulVec8_eq, ih,
      mulVec8_evalOrd8, toV8_ofV8]
    rfl

private lemma mulVec8_e8_col (M : Mat8) (i j : Fin 8) :
    mulVec8 M (e8 j) i = M i j := by
  fin_cases j <;> simp [mulVec8, e8]

private lemma pow_evalOrd8_eq_one_iff (ord : List ℕ) (n : ℕ) :
    evalOrd8 ord ^ n = 1 ↔ (List.finRange 8).all (fun j =>
      decide (iterApply ord n (eV8 j) = eV8 j)) = true := by
  constructor
  · intro h
    rw [List.all_eq_true]; intro j _; rw [decide_eq_true_eq]
    have hj := mulVec8_pow_evalOrd8 ord n (e8 j)
    rw [h, ← mulVec8_eq, Matrix.one_mulVec] at hj
    have h2 : toV8 (e8 j) = toV8 (ofV8 (iterApply ord n (eV8 j))) := congrArg toV8 hj
    rw [toV8_ofV8] at h2
    exact h2.symm
  · intro h
    rw [List.all_eq_true] at h
    ext i j
    have hj := of_decide_eq_true (h j (List.mem_finRange j))
    have hm := congrFun (mulVec8_pow_evalOrd8 ord n (e8 j)) i
    have hev : toV8 (e8 j) = eV8 j := rfl
    rw [hev, hj] at hm
    rw [mulVec8_e8_col] at hm
    have ho : ofV8 (eV8 j) i = e8 j i := congrFun (ofV8_toV8 (e8 j)) i
    rw [ho] at hm
    simpa [e8, Matrix.one_apply] using hm

def hasExactOrder (M : Mat8) (n : ℕ) : Prop :=
  M ^ n = 1 ∧ ∀ m : ℕ, 0 < m → m < n → M ^ m ≠ 1

private def ordV8 (ord : List ℕ) (n : ℕ) : Bool :=
  (List.finRange 8).all (fun j => decide (iterApply ord n (eV8 j) = eV8 j)) &&
  (List.range n).all (fun m =>
    (m == 0) || !((List.finRange 8).all (fun j =>
      decide (iterApply ord m (eV8 j) = eV8 j))))

private lemma exactOrder_of_ordV8 (ord : List ℕ) (n : ℕ) (h : ordV8 ord n = true) :
    hasExactOrder (evalOrd8 ord) n := by
  simp only [ordV8, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at h
  refine ⟨(pow_evalOrd8_eq_one_iff ord n).mpr (by simpa [List.all_eq_true] using h.1), ?_⟩
  intro m hm0 hmn heq
  have h2 := h.2 m hmn
  rcases h2 with rfl | h2
  · omega
  · rw [(pow_evalOrd8_eq_one_iff ord m).mp heq] at h2
    exact absurd h2 (by decide)

private def stepWord (ord : List ℕ) (u : V8) (k : ℕ) : V8 :=
  match k with
  | 0 => u
  | n + 1 => stepWord ord (applyV8 ord u) n

private def leV8 (a b : V8) : Bool :=
  if a.x0 ≠ b.x0 then decide (a.x0 < b.x0)
  else if a.x1 ≠ b.x1 then decide (a.x1 < b.x1)
  else if a.x2 ≠ b.x2 then decide (a.x2 < b.x2)
  else if a.x3 ≠ b.x3 then decide (a.x3 < b.x3)
  else if a.x4 ≠ b.x4 then decide (a.x4 < b.x4)
  else if a.x5 ≠ b.x5 then decide (a.x5 < b.x5)
  else if a.x6 ≠ b.x6 then decide (a.x6 < b.x6)
  else decide (a.x7 ≤ b.x7)

private def minOrbitKey (ord : List ℕ) (maxN : ℕ) (u : V8) : Bool :=
  (List.range maxN).all fun k => leV8 u (stepWord ord u k)

private def orbitPeriodAux (ord : List ℕ) (start cur : V8) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc => if cur = start then acc else orbitPeriodAux ord start (applyV8 ord cur) fuel (acc + 1)

private def orbitPeriod (ord : List ℕ) (maxN : ℕ) (u : V8) : ℕ :=
  orbitPeriodAux ord u (applyV8 ord u) maxN 1

private def rlV8 : List V8 := rl.map toV8

def orbitHistFor (d : ℕ) (maxN : ℕ) : List (ℕ × ℕ) :=
  let ord := cutWord d
  let reps := rlV8.filter (minOrbitKey ord maxN)
  let lens := reps.map (orbitPeriod ord maxN)
  ((List.range (maxN + 1)).filter fun l => (lens.filter (· == l)).length > 0).map fun l =>
    (l, (lens.filter (· == l)).length)

def expectedOrder (d : ℕ) : ℕ :=
  match d with
  | 0 => 30 | 1 => 14 | 2 => 9 | 3 => 8 | 4 => 6
  | 5 => 5  | 6 => 8  | 7 => 12 | 8 => 18 | _ => 1

def expectedHist (d : ℕ) : List (ℕ × ℕ) :=
  match d with
  | 0 => [(30, 8)]
  | 1 => [(2, 1), (14, 17)]
  | 2 => [(3, 2), (9, 26)]
  | 3 => [(2, 2), (4, 5), (8, 27)]
  | 4 => [(2, 3), (3, 8), (6, 35)]
  | 5 => [(5, 48)]
  | 6 => [(2, 2), (4, 5), (8, 27)]
  | 7 => [(3, 8), (12, 18)]
  | 8 => [(2, 3), (18, 13)]
  | _ => []

private lemma ord_cuts_ok :
    ordV8 (cutWord 0) 30 = true ∧ ordV8 (cutWord 1) 14 = true ∧ ordV8 (cutWord 2) 9 = true ∧
    ordV8 (cutWord 3) 8 = true ∧ ordV8 (cutWord 4) 6 = true ∧ ordV8 (cutWord 5) 5 = true ∧
    ordV8 (cutWord 6) 8 = true ∧ ordV8 (cutWord 7) 12 = true ∧ ordV8 (cutWord 8) 18 = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma ord_sd_rd_ok :
    (List.range 9).all (fun d =>
      ordV8 (cutWord d ++ [pyToLean d]) 30 && ordV8 (pyToLean d :: cutWord d) 30) = true := by
  decide +kernel

private lemma hist_cuts_ok :
    orbitHistFor 0 30 = expectedHist 0 ∧ orbitHistFor 1 14 = expectedHist 1 ∧
    orbitHistFor 2 9 = expectedHist 2 ∧ orbitHistFor 3 8 = expectedHist 3 ∧
    orbitHistFor 4 6 = expectedHist 4 ∧ orbitHistFor 5 5 = expectedHist 5 ∧
    orbitHistFor 6 8 = expectedHist 6 ∧ orbitHistFor 7 12 = expectedHist 7 ∧
    orbitHistFor 8 18 = expectedHist 8 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Main T2 theorem (`CRY-1507`): for every node `d ∈ {0..8}` of `E_9`, `R_d` has the exact
    order table `[30, 14, 9, 8, 6, 5, 8, 12, 18]` and root-orbit histogram `expectedHist d`,
    both `S_d * R_d` and `R_d * S_d` have exact order `30`, and cut `d = 6` splits `W = C4 * c6`
    into `C4` (`A_3`), `s_6`, and `R_D5` (`D_5`), with `R_6 = C4 * R_D5`. -/
theorem cut_at_every_node :
    (∀ d < 9, hasExactOrder (cutMat d) (expectedOrder d) ∧
      orbitHistFor d (expectedOrder d) = expectedHist d) ∧
    (∀ d < 9, hasExactOrder (mulMat8 (nodeMat d) (cutMat d)) 30 ∧
      hasExactOrder (mulMat8 (cutMat d) (nodeMat d)) 30) ∧
    (evalOrd8 stdOrd = W ∧ W = C4 * c6 ∧
     c6 = gen9Mat 5 * evalOrd8 [3, 1, 2, 4, 0] ∧
     cutMat 6 = C4 * evalOrd8 [3, 1, 2, 4, 0]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨exactOrder_of_ordV8 _ _ ord_cuts_ok.1, hist_cuts_ok.1⟩
    · exact ⟨exactOrder_of_ordV8 _ _ ord_cuts_ok.2.1, hist_cuts_ok.2.1⟩
    · exact ⟨exactOrder_of_ordV8 _ _ ord_cuts_ok.2.2.1, hist_cuts_ok.2.2.1⟩
    · exact ⟨exactOrder_of_ordV8 _ _ ord_cuts_ok.2.2.2.1, hist_cuts_ok.2.2.2.1⟩
    · exact ⟨exactOrder_of_ordV8 _ _ ord_cuts_ok.2.2.2.2.1, hist_cuts_ok.2.2.2.2.1⟩
    · exact ⟨exactOrder_of_ordV8 _ _ ord_cuts_ok.2.2.2.2.2.1, hist_cuts_ok.2.2.2.2.2.1⟩
    · exact ⟨exactOrder_of_ordV8 _ _ ord_cuts_ok.2.2.2.2.2.2.1, hist_cuts_ok.2.2.2.2.2.2.1⟩
    · exact ⟨exactOrder_of_ordV8 _ _ ord_cuts_ok.2.2.2.2.2.2.2.1, hist_cuts_ok.2.2.2.2.2.2.2.1⟩
    · exact ⟨exactOrder_of_ordV8 _ _ ord_cuts_ok.2.2.2.2.2.2.2.2, hist_cuts_ok.2.2.2.2.2.2.2.2⟩
  · intro d hd
    have h0 := List.all_eq_true.mp ord_sd_rd_ok d (List.mem_range.mpr hd)
    simp only [Bool.and_eq_true] at h0
    have hl := exactOrder_of_ordV8 _ _ h0.1
    have hr := exactOrder_of_ordV8 _ _ h0.2
    rw [evalOrd8_snoc] at hl
    rw [evalOrd8_cons] at hr
    exact ⟨hl, hr⟩
  · refine ⟨?_, W_eq_C4_mul_c6, ?_, ?_⟩
    · simp only [stdOrd, evalOrd8, evalOrd8From, List.foldl_cons, List.foldl_nil]
      decide
    · simp only [evalOrd8, evalOrd8From, List.foldl_cons, List.foldl_nil, mulMat8_eq]
      rw [show gen9Mat 5 = sMat 5 from rfl,
        Physics.Tick.TheTickIsTheSquareTimesTheRest.c6_eq_mul]
      decide
    · simp only [cutMat, cutWord, stdOrd, pyToLean, evalOrd8, evalOrd8From,
        List.filter, List.foldl_cons, List.foldl_nil, mulMat8_eq]
      decide

end Physics.Tick.CutAtANode
