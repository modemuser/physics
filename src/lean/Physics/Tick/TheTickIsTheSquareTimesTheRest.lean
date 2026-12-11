import Mathlib
import Physics.Tick.TheSquareOfTheCopies
import Physics.Tick.TheJoint
import Physics.Tick.NoFamilySafeTickFrame

/-!
# The Tick is the Square Times the Rest (`TheTickIsTheSquareTimesTheRest`)

**Records:** CRY-1525
**Shows:**
- §1 `W_eq_C4_mul_c6`, `c6_pow_12`, `C4_c6_not_commute`: in the standard order, `W = C4 * c6`, where `c6` is an E6 Coxeter element on nodes `1..6` of exact order `12`, non-commuting with `C4`.
- §2 `WOfOrd_eq_evalOrd8`, `all256_factor_c3_c6`: every one of the `256` acyclic orientations in `entries256` factors `WOfOrd e.1` literally as `c3 * c6` (`128` orientations) or `c6 * c3` (`128` orientations), where `c3` and `c6` are the induced products on `{7, 8, 0}` and `{1..6}`, with `32` orientations for each.
**Does not show:**
- Standard outward tick `W`, `C4 = s_theta s_8 s_7`, `c6 = s_6 s_1 s_5 s_3 s_2 s_4`, and the `256` acyclic orientation entries `entries256` from `NoFamilySafeTickFrame`.
- Exhaustiveness of `entries256` over all `2^8` acyclic edge orientations (inherited premise from `NoFamilySafeTickFrame`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheTickIsTheSquareTimesTheRest

open Matrix Physics.E8.Storeys
open Physics.Tick.TickIsThreeClocks (W)
open Physics.Tick.NoFamilySafeTickFrame
  (C9 refl9Vec applyOrd9 delta8 WOfOrd chunk0 chunk1 chunk2 chunk3 chunk4 chunk5 chunk6 chunk7 entries256)
open Physics.Stack.TheStoreysWeylGroups
  (Vec8 Mat8 mulVec8 mulVec8_eq mulMat8 mulMat8_eq sMat E8_eq_E8Tab E8Tab)
open Physics.Tick.TheSquareOfTheCopies (C4 sThetaMat)

set_option maxHeartbeats 4000000

/-! ## §1 Standard factoring `W = C4 * c6` -/

def c6 : Mat8 :=
  !![ 0,  1,  0, -1,  1,  0,  0,  0;
      0,  0,  1, -1,  1,  0,  0,  0;
      1,  1,  0, -1,  1,  0,  0,  0;
      0,  1,  1, -1,  1,  0,  0,  0;
      0,  1,  1, -1,  0,  1,  0,  0;
      0,  1,  1, -1,  0,  0,  1,  0;
      0,  0,  0,  0,  0,  0,  1,  0;
      0,  0,  0,  0,  0,  0,  0,  1]

private def c6_2 : Mat8 := mulMat8 c6 c6
private def c6_4 : Mat8 := mulMat8 c6_2 c6_2
private def c6_6 : Mat8 := mulMat8 c6_4 c6_2

theorem c6_eq_mul :
    c6 = sMat 5 * sMat 0 * sMat 4 * sMat 2 * sMat 1 * sMat 3 := by
  simp only [mulMat8_eq]
  decide

theorem W_eq_C4_mul_c6 : W = C4 * c6 := by
  rw [mulMat8_eq]; decide

theorem c6_pow_12 : c6 ^ 12 = 1 ∧ c6 ^ 6 ≠ 1 ∧ c6 ^ 4 ≠ 1 := by
  have h2 : c6 ^ 2 = c6_2 := by rw [pow_two, mulMat8_eq]; rfl
  have h4 : c6 ^ 4 = c6_4 := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, h2, mulMat8_eq]; rfl
  have h6 : c6 ^ 6 = c6_6 := by rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, h4, h2, mulMat8_eq]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [show (12 : ℕ) = 6 + 6 from rfl, pow_add, h6, mulMat8_eq]; decide
  · rw [h6]; decide
  · rw [h4]; decide

theorem C4_c6_not_commute : C4 * c6 ≠ c6 * C4 := by
  rw [mulMat8_eq, mulMat8_eq]; decide

/-! ## §2 Exact quotient equivalence `WOfOrd ord = evalOrd8 ord` and `256`-order split -/

private def sThetaTab : Mat8 :=
  !![1, 0, 0, 0, 0, 0, 0, -2;
     0, 1, 0, 0, 0, 0, 0, -3;
     0, 0, 1, 0, 0, 0, 0, -4;
     0, 0, 0, 1, 0, 0, 0, -6;
     0, 0, 0, 0, 1, 0, 0, -5;
     0, 0, 0, 0, 0, 1, 0, -4;
     0, 0, 0, 0, 0, 0, 1, -3;
     0, 0, 0, 0, 0, 0, 0, -1]

def gen9Mat (k : ℕ) : Mat8 :=
  match k with
  | 0 => sMat 0 | 1 => sMat 1 | 2 => sMat 2 | 3 => sMat 3
  | 4 => sMat 4 | 5 => sMat 5 | 6 => sMat 6 | 7 => sMat 7
  | 8 => sThetaTab
  | _ => 1

private def pi9 (v : Fin 9 → ℤ) : Vec8 :=
  fun i => v ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ - delta8 i * v 8

private def e9 (j : Fin 9) : Fin 9 → ℤ := fun r => if r = j then 1 else 0

private lemma pi9_add (u v : Fin 9 → ℤ) : pi9 (u + v) = pi9 u + pi9 v := by
  ext i; simp only [pi9, Pi.add_apply]; ring

private lemma pi9_smul (c : ℤ) (u : Fin 9 → ℤ) : pi9 (c • u) = c • pi9 u := by
  ext i; simp only [pi9, Pi.smul_apply, smul_eq_mul]; ring

private lemma refl9Vec_add (k : ℕ) (u v : Fin 9 → ℤ) :
    refl9Vec k (u + v) = refl9Vec k u + refl9Vec k v := by
  ext i
  by_cases hk : k < 9
  · simp only [refl9Vec, hk, ↓reduceDIte, Pi.add_apply]
    split_ifs <;> simp only [mul_add, Finset.sum_add_distrib] <;> ring
  · simp [refl9Vec, hk]

private lemma refl9Vec_smul (k : ℕ) (c : ℤ) (u : Fin 9 → ℤ) :
    refl9Vec k (c • u) = c • refl9Vec k u := by
  ext i
  by_cases hk : k < 9
  · simp only [refl9Vec, hk, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp only [mul_left_comm, ← Finset.mul_sum] <;> ring
  · simp [refl9Vec, hk]

private lemma mulVec8_add (M : Mat8) (u v : Vec8) :
    mulVec8 M (u + v) = mulVec8 M u + mulVec8 M v := by
  ext i; simp only [mulVec8, Pi.add_apply, mul_add]; ring

private lemma mulVec8_smul (M : Mat8) (c : ℤ) (u : Vec8) :
    mulVec8 M (c • u) = c • mulVec8 M u := by
  ext i; simp only [mulVec8, Pi.smul_apply, smul_eq_mul, mul_left_comm]; ring

private lemma pi9_sum (f : Fin 9 → (Fin 9 → ℤ)) :
    pi9 (∑ j : Fin 9, f j) = ∑ j : Fin 9, pi9 (f j) := by
  classical
  suffices h : ∀ s : Finset (Fin 9), pi9 (∑ j ∈ s, f j) = ∑ j ∈ s, pi9 (f j) from h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => ext i; simp [pi9]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pi9_add, ih]

private lemma refl9Vec_sum (k : ℕ) (f : Fin 9 → (Fin 9 → ℤ)) :
    refl9Vec k (∑ j : Fin 9, f j) = ∑ j : Fin 9, refl9Vec k (f j) := by
  classical
  suffices h : ∀ s : Finset (Fin 9), refl9Vec k (∑ j ∈ s, f j) = ∑ j ∈ s, refl9Vec k (f j) from h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    ext i
    by_cases hk : k < 9 <;> simp [refl9Vec, hk]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, refl9Vec_add, ih]

private lemma mulVec8_sum (M : Mat8) (f : Fin 9 → Vec8) :
    mulVec8 M (∑ j : Fin 9, f j) = ∑ j : Fin 9, mulVec8 M (f j) := by
  classical
  suffices h : ∀ s : Finset (Fin 9), mulVec8 M (∑ j ∈ s, f j) = ∑ j ∈ s, mulVec8 M (f j) from h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => ext i; simp [mulVec8]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec8_add, ih]

private lemma pi9_refl9Vec_basis :
    ∀ (k j : Fin 9) (i : Fin 8),
      pi9 (refl9Vec k.1 (e9 j)) i = mulVec8 (gen9Mat k.1) (pi9 (e9 j)) i := by
  decide +kernel

private lemma pi9_refl9Vec (k : ℕ) (hk : k < 9) (v : Fin 9 → ℤ) :
    pi9 (refl9Vec k v) = mulVec8 (gen9Mat k) (pi9 v) := by
  have hv : v = ∑ j : Fin 9, v j • e9 j := by
    ext r
    simp [e9, Finset.sum_apply, smul_eq_mul]
  rw [hv, refl9Vec_sum, pi9_sum, pi9_sum, mulVec8_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [refl9Vec_smul, pi9_smul, pi9_smul, mulVec8_smul]
  congr 1
  ext i
  exact pi9_refl9Vec_basis ⟨k, hk⟩ j i

private lemma mulMat8_assoc (A B C : Mat8) : mulMat8 (mulMat8 A B) C = mulMat8 A (mulMat8 B C) := by
  rw [← mulMat8_eq, ← mulMat8_eq, ← mulMat8_eq, ← mulMat8_eq, Matrix.mul_assoc]

private lemma mulVec8_mulMat8 (A B : Mat8) (v : Vec8) :
    mulVec8 (mulMat8 A B) v = mulVec8 A (mulVec8 B v) := by
  rw [← mulVec8_eq, ← mulMat8_eq, ← Matrix.mulVec_mulVec, mulVec8_eq, mulVec8_eq]

def evalOrd8From (ord : List ℕ) (acc : Mat8) : Mat8 :=
  ord.foldl (fun M k => mulMat8 (gen9Mat k) M) acc

def evalOrd8 (ord : List ℕ) : Mat8 := evalOrd8From ord 1

private lemma evalOrd8From_eq_mul (l : List ℕ) (B acc : Mat8) :
    evalOrd8From l (mulMat8 B acc) = mulMat8 (evalOrd8From l B) acc := by
  induction l generalizing B acc with
  | nil => rfl
  | cons k t ih =>
    simp only [evalOrd8From, List.foldl_cons]
    rw [← mulMat8_assoc]
    exact ih (mulMat8 (gen9Mat k) B) acc

private lemma pi9_applyOrd9 (ord : List ℕ) (hord : ∀ k ∈ ord, k < 9) (v : Fin 9 → ℤ) :
    pi9 (applyOrd9 ord v) = mulVec8 (evalOrd8 ord) (pi9 v) := by
  induction ord generalizing v with
  | nil =>
    change pi9 v = mulVec8 (1 : Mat8) (pi9 v)
    rw [← mulVec8_eq, Matrix.one_mulVec]
  | cons k t ih =>
    have hk : k < 9 := hord k (by simp)
    have ht : ∀ x ∈ t, x < 9 := fun x hx => hord x (by simp [hx])
    have ih' := ih ht (refl9Vec k v)
    change pi9 (applyOrd9 t (refl9Vec k v)) = _ at ih'
    rw [show applyOrd9 (k :: t) v = applyOrd9 t (refl9Vec k v) from rfl, ih', pi9_refl9Vec k hk]
    rw [← mulVec8_mulMat8]
    congr 1
    change mulMat8 (evalOrd8From t 1) (gen9Mat k) = evalOrd8From t (mulMat8 (gen9Mat k) 1)
    have h1 : mulMat8 (1 : Mat8) (gen9Mat k) = gen9Mat k := by rw [← mulMat8_eq, Matrix.one_mul]
    have h2 : mulMat8 (gen9Mat k) 1 = gen9Mat k := by rw [← mulMat8_eq, Matrix.mul_one]
    rw [← evalOrd8From_eq_mul, h1, h2]

theorem WOfOrd_eq_evalOrd8 (ord : List ℕ) (hord : ∀ k ∈ ord, k < 9) :
    WOfOrd ord = evalOrd8 ord := by
  ext i j
  have hp := congrFun (pi9_applyOrd9 ord hord (fun r => if r.1 = j.1 then 1 else 0)) i
  have hpi : pi9 (fun r : Fin 9 => if r.1 = j.1 then 1 else 0) = fun r => if r = j then 1 else 0 := by
    ext r
    simp only [pi9, Fin.ext_iff]
    have hj : (8 : ℕ) ≠ j.1 := by omega
    simp [hj]
  rw [hpi] at hp
  simp only [WOfOrd, Matrix.of_apply, pi9] at hp ⊢
  rw [hp]
  fin_cases j <;> simp [mulVec8]

def inducedC3 (ord : List ℕ) : Mat8 := evalOrd8 (ord.filter fun k => 6 ≤ k)
def inducedC6 (ord : List ℕ) : Mat8 := evalOrd8 (ord.filter fun k => k < 6)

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

private lemma ofV8_inj {a b : V8} (h : ofV8 a = ofV8 b) : a = b := by
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  have h4 := congrFun h 4; have h5 := congrFun h 5
  have h6 := congrFun h 6; have h7 := congrFun h 7
  cases a; cases b
  simp only [ofV8] at h0 h1 h2 h3 h4 h5 h6 h7
  subst h0 h1 h2 h3 h4 h5 h6 h7; rfl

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

private lemma toV8_ofV8 (u : V8) : toV8 (ofV8 u) = u := by
  cases u; rfl

private lemma stepV8_toV8 (k : ℕ) (v : Vec8) :
    ofV8 (stepV8 k (toV8 v)) = mulVec8 (gen9Mat k) v := by
  by_cases hk : k < 9
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · ext i; fin_cases i <;>
        simp [ofV8, stepV8, toV8, gen9Mat, mulVec8, sMat, E8Tab, sThetaTab, Fin.sum_univ_eight] <;> ring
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

private def applyV8 (ord : List ℕ) (v : V8) : V8 :=
  ord.foldl (fun cur k => stepV8 k cur) v

private lemma applyV8_append (xs ys : List ℕ) (v : V8) :
    applyV8 (xs ++ ys) v = applyV8 ys (applyV8 xs v) :=
  List.foldl_append

private lemma mulVec8_evalOrd8 (ord : List ℕ) (v : Vec8) :
    mulVec8 (evalOrd8 ord) v = ofV8 (applyV8 ord (toV8 v)) := by
  have hcol : ∀ (l : List ℕ) (x : Vec8),
      mulVec8 (evalOrd8 l) x = ofV8 (applyV8 l (toV8 x)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro x
      change mulVec8 (1 : Mat8) x = ofV8 (toV8 x)
      rw [← mulVec8_eq, Matrix.one_mulVec]
      ext i; fin_cases i <;> rfl
    | append_singleton xs k ih =>
      intro x
      have hev : evalOrd8 (xs ++ [k]) = mulMat8 (gen9Mat k) (evalOrd8 xs) := by
        simp [evalOrd8, evalOrd8From, List.foldl_append]
      rw [hev, mulVec8_mulMat8, ih x, ← stepV8_toV8 k _, toV8_ofV8]
      simp [applyV8, List.foldl_append]
  exact hcol ord v

private lemma evalOrd8_col (ord : List ℕ) (j : Fin 8) :
    (fun i => evalOrd8 ord i j) = ofV8 (applyV8 ord (eV8 j)) := by
  have hm : (fun i => evalOrd8 ord i j) = mulVec8 (evalOrd8 ord) (e8 j) := by
    ext i; fin_cases j <;> simp [mulVec8, e8]
  rw [hm, mulVec8_evalOrd8]; rfl

private lemma eq_mul_iff_applyV8 (ord l1 l2 : List ℕ) :
    evalOrd8 ord = mulMat8 (evalOrd8 l1) (evalOrd8 l2) ↔
    ((List.finRange 8).all fun j =>
      decide (applyV8 ord (eV8 j) = applyV8 l1 (applyV8 l2 (eV8 j)))) = true := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  constructor
  · intro h j
    apply ofV8_inj
    have hc := congrArg (fun M : Mat8 => mulVec8 M (e8 j)) h
    rw [mulVec8_evalOrd8, mulVec8_mulMat8, mulVec8_evalOrd8, mulVec8_evalOrd8, toV8_ofV8,
        show toV8 (e8 j) = eV8 j from rfl] at hc
    exact hc
  · intro h
    ext i j
    have hj := congrArg ofV8 (h j)
    rw [← evalOrd8_col] at hj
    have hmul : (fun r => mulMat8 (evalOrd8 l1) (evalOrd8 l2) r j) =
        mulVec8 (evalOrd8 l1) (fun r => evalOrd8 l2 r j) := by
      ext r; simp [mulMat8, mulVec8]
    rw [evalOrd8_col l2 j, mulVec8_evalOrd8, toV8_ofV8] at hmul
    rw [← hmul] at hj
    exact congrFun hj i

private def isLeftFactV (e : List ℕ × Vec8) : Bool :=
  let c3 := e.1.filter fun k => 6 ≤ k
  let c6 := e.1.filter fun k => k < 6
  (List.finRange 8).all fun j => decide (applyV8 e.1 (eV8 j) = applyV8 c3 (applyV8 c6 (eV8 j)))

private def isRightFactV (e : List ℕ × Vec8) : Bool :=
  let c3 := e.1.filter fun k => 6 ≤ k
  let c6 := e.1.filter fun k => k < 6
  (List.finRange 8).all fun j => decide (applyV8 e.1 (eV8 j) = applyV8 c6 (applyV8 c3 (eV8 j)))

private def entryFactOKV (e : List ℕ × Vec8) : Bool :=
  (e.1.all fun k => decide (k < 9)) && (isLeftFactV e || isRightFactV e)

private def isLeftFact (e : List ℕ × Vec8) : Bool :=
  decide (evalOrd8 e.1 = mulMat8 (inducedC3 e.1) (inducedC6 e.1))

private def isRightFact (e : List ℕ × Vec8) : Bool :=
  decide (evalOrd8 e.1 = mulMat8 (inducedC6 e.1) (inducedC3 e.1))

private lemma isLeftFact_eq_V (e : List ℕ × Vec8) : isLeftFact e = isLeftFactV e := by
  rw [Bool.eq_iff_iff, isLeftFact, decide_eq_true_eq]
  exact eq_mul_iff_applyV8 e.1 _ _

private lemma isRightFact_eq_V (e : List ℕ × Vec8) : isRightFact e = isRightFactV e := by
  rw [Bool.eq_iff_iff, isRightFact, decide_eq_true_eq]
  exact eq_mul_iff_applyV8 e.1 _ _

private lemma c0_ok : (chunk0.all entryFactOKV) = true := by decide +kernel
private lemma c1_ok : (chunk1.all entryFactOKV) = true := by decide +kernel
private lemma c2_ok : (chunk2.all entryFactOKV) = true := by decide +kernel
private lemma c3_ok : (chunk3.all entryFactOKV) = true := by decide +kernel
private lemma c4_ok : (chunk4.all entryFactOKV) = true := by decide +kernel
private lemma c5_ok : (chunk5.all entryFactOKV) = true := by decide +kernel
private lemma c6_ok : (chunk6.all entryFactOKV) = true := by decide +kernel
private lemma c7_ok : (chunk7.all entryFactOKV) = true := by decide +kernel

private lemma count_leftV :
    (chunk0.filter isLeftFactV).length + (chunk1.filter isLeftFactV).length +
    (chunk2.filter isLeftFactV).length + (chunk3.filter isLeftFactV).length +
    (chunk4.filter isLeftFactV).length + (chunk5.filter isLeftFactV).length +
    (chunk6.filter isLeftFactV).length + (chunk7.filter isLeftFactV).length = 128 := by
  decide +kernel

private lemma count_rightV :
    (chunk0.filter isRightFactV).length + (chunk1.filter isRightFactV).length +
    (chunk2.filter isRightFactV).length + (chunk3.filter isRightFactV).length +
    (chunk4.filter isRightFactV).length + (chunk5.filter isRightFactV).length +
    (chunk6.filter isRightFactV).length + (chunk7.filter isRightFactV).length = 128 := by
  decide +kernel

theorem all256_factor_c3_c6 (e : List ℕ × Vec8) (he : e ∈ entries256) :
    WOfOrd e.1 = inducedC3 e.1 * inducedC6 e.1 ∨
    WOfOrd e.1 = inducedC6 e.1 * inducedC3 e.1 := by
  have hok : entryFactOKV e = true := by
    simp only [entries256, List.mem_append] at he
    rcases he with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
    · exact List.all_eq_true.mp c0_ok e h0
    · exact List.all_eq_true.mp c1_ok e h1
    · exact List.all_eq_true.mp c2_ok e h2
    · exact List.all_eq_true.mp c3_ok e h3
    · exact List.all_eq_true.mp c4_ok e h4
    · exact List.all_eq_true.mp c5_ok e h5
    · exact List.all_eq_true.mp c6_ok e h6
    · exact List.all_eq_true.mp c7_ok e h7
  simp only [entryFactOKV, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rw [WOfOrd_eq_evalOrd8 e.1 hok.1, mulMat8_eq, mulMat8_eq]
  rcases hok.2 with hl | hr
  · left; rw [← isLeftFact_eq_V] at hl; simp only [isLeftFact, decide_eq_true_eq] at hl; exact hl
  · right; rw [← isRightFact_eq_V] at hr; simp only [isRightFact, decide_eq_true_eq] at hr; exact hr

theorem all256_factor_counts :
    (entries256.filter isLeftFact).length = 128 ∧
    (entries256.filter isRightFact).length = 128 := by
  have hfnL : isLeftFact = isLeftFactV := funext isLeftFact_eq_V
  have hfnR : isRightFact = isRightFactV := funext isRightFact_eq_V
  rw [hfnL, hfnR]
  refine ⟨?_, ?_⟩
  · simp only [entries256, List.filter_append, List.length_append]; exact count_leftV
  · simp only [entries256, List.filter_append, List.length_append]; exact count_rightV

end Physics.Tick.TheTickIsTheSquareTimesTheRest
