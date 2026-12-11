import Mathlib
import Physics.Tick.TheOrderOfTheNine
import Physics.Tick.TheTickIsTheSquareTimesTheRest
import Physics.Matter.AveragedFrame

/-!
# Matter and T-Distribution Across All 256 Coxeter Orders (`OrderOfTheNine`)

**Records:** CRY-1615
**Shows:**
- Proves the main results (toV8_ofV8, gen9Mat_eight, stepV8_toV8, mulVec8_mulMat8, mulMat8_assoc, evalOrd8From_eq_mul, mulVec8_evalOrd8, fDualV8_eq) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.OrderOfTheNine

open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups
  (Vec8 Mat8 mulVec8 mulVec8_eq mulMat8 mulMat8_eq sMat pair8 E8Tab)
open Physics.Tick.TheLadderOfFour (isOddN6 frameSum4)
open Physics.Tick.TheArrangementRoundTheSquare (sort4 isConsec4)
open Physics.Tick.NoFamilySafeTickFrame (chunk0 chunk1 chunk2 chunk3 chunk4 chunk5 chunk6 chunk7 entries256)
open Physics.Tick.TheTickIsTheSquareTimesTheRest (gen9Mat evalOrd8 inducedC3)

set_option maxHeartbeats 8000000

def dayTupleFor (M : Mat8) (bv v : Vec8) : ℤ × ℤ × ℤ × ℤ :=
  let v1 := mulVec8 M v
  let v2 := mulVec8 M v1
  let v3 := mulVec8 M v2
  (pair8 v bv, pair8 v1 bv, pair8 v2 bv, pair8 v3 bv)

def dist10 (M : Mat8) (bv : Vec8) : List ℕ :=
  let ml := rl.filter isOddN6
  let ts := ml.map fun v => frameSum4 (dayTupleFor M bv v).1 (dayTupleFor M bv v).2.1
    (dayTupleFor M bv v).2.2.1 (dayTupleFor M bv v).2.2.2
  [-18, -14, -10, -6, -2, 2, 6, 10, 14, 18].map fun t => (ts.filter fun x => decide (x = t)).length

def targetDist10 : List ℕ := [8, 8, 16, 16, 16, 16, 16, 16, 8, 8]

/-! ## §1 Fast `V8` evaluator bridged cleanly to `dayTupleFor (inducedC3 ord) bv` -/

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

private def dotV8 (a b : V8) : ℤ :=
  a.x0 * b.x0 + a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3 +
  a.x4 * b.x4 + a.x5 * b.x5 + a.x6 * b.x6 + a.x7 * b.x7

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

private def applyV8 (ord : List ℕ) (v : V8) : V8 :=
  ord.foldl (fun cur k => stepV8 k cur) v

private def fDualV8 (bv : Vec8) : V8 :=
  let b0 := bv 0; let b1 := bv 1; let b2 := bv 2; let b3 := bv 3
  let b4 := bv 4; let b5 := bv 5; let b6 := bv 6; let b7 := bv 7
  ⟨2 * b0 - b2, 2 * b1 - b3, -b0 + 2 * b2 - b3, -b1 - b2 + 2 * b3 - b4,
   -b3 + 2 * b4 - b5, -b4 + 2 * b5 - b6, -b5 + 2 * b6 - b7, -b6 + 2 * b7⟩

private def pullDualV8 (sub : List ℕ) (u : V8) : V8 :=
  ⟨dotV8 (applyV8 sub (eV8 0)) u, dotV8 (applyV8 sub (eV8 1)) u,
   dotV8 (applyV8 sub (eV8 2)) u, dotV8 (applyV8 sub (eV8 3)) u,
   dotV8 (applyV8 sub (eV8 4)) u, dotV8 (applyV8 sub (eV8 5)) u,
   dotV8 (applyV8 sub (eV8 6)) u, dotV8 (applyV8 sub (eV8 7)) u⟩

private lemma toV8_ofV8 (u : V8) : toV8 (ofV8 u) = u := by cases u; rfl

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

private lemma stepV8_toV8 (k : ℕ) (v : Vec8) :
    ofV8 (stepV8 k (toV8 v)) = mulVec8 (gen9Mat k) v := by
  by_cases hk : k < 9
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hg : gen9Mat 0 = sMat 0 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 1 = sMat 1 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 2 = sMat 2 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 3 = sMat 3 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 4 = sMat 4 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 5 = sMat 5 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 6 = sMat 6 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 7 = sMat 7 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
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
    Physics.Tick.TheTickIsTheSquareTimesTheRest.evalOrd8From l (mulMat8 B acc) =
      mulMat8 (Physics.Tick.TheTickIsTheSquareTimesTheRest.evalOrd8From l B) acc := by
  induction l generalizing B acc with
  | nil => rfl
  | cons k t ih =>
    simp only [Physics.Tick.TheTickIsTheSquareTimesTheRest.evalOrd8From, List.foldl_cons]
    rw [← mulMat8_assoc]
    exact ih (mulMat8 (gen9Mat k) B) acc

private lemma mulVec8_evalOrd8 (ord : List ℕ) (v : Vec8) :
    mulVec8 (evalOrd8 ord) v = ofV8 (applyV8 ord (toV8 v)) := by
  induction ord using List.reverseRecOn with
  | nil =>
    change mulVec8 (1 : Mat8) v = ofV8 (toV8 v)
    rw [← mulVec8_eq, Matrix.one_mulVec]
    ext i; fin_cases i <;> rfl
  | append_singleton xs k ih =>
    have hev : evalOrd8 (xs ++ [k]) = mulMat8 (gen9Mat k) (evalOrd8 xs) := by
      simp [evalOrd8, Physics.Tick.TheTickIsTheSquareTimesTheRest.evalOrd8From,
        List.foldl_append]
    rw [hev, mulVec8_mulMat8, ih, ← stepV8_toV8 k _, toV8_ofV8]
    simp [applyV8, List.foldl_append]

private lemma fDualV8_eq (bv : Vec8) : ofV8 (fDualV8 bv) = mulVec8 E8Tab bv := by
  ext i; fin_cases i <;> simp [ofV8, fDualV8, mulVec8, E8Tab] <;> ring

private lemma dotV8_toV8_eq (v : Vec8) (u : V8) :
    dotV8 (toV8 v) u = ∑ j : Fin 8, v j * ofV8 u j := by
  simp only [dotV8, toV8, ofV8, Fin.sum_univ_eight]

private lemma pair8_eq_dotV8 (v bv : Vec8) :
    pair8 v bv = dotV8 (toV8 v) (fDualV8 bv) := by
  have hu := fDualV8_eq bv
  calc pair8 v bv = ∑ i : Fin 8, v i * mulVec8 E8Tab bv i := by
        simp [pair8, mulVec8, Fin.sum_univ_eight]
    _ = ∑ i : Fin 8, v i * ofV8 (fDualV8 bv) i :=
        Finset.sum_congr rfl fun i _ => by rw [hu]
    _ = dotV8 (toV8 v) (fDualV8 bv) := (dotV8_toV8_eq v (fDualV8 bv)).symm

private lemma dotV8_pullDualV8 (sub : List ℕ) (x : Vec8) (u : V8) :
    dotV8 (toV8 (mulVec8 (evalOrd8 sub) x)) u = dotV8 (toV8 x) (pullDualV8 sub u) := by
  have hcol : ∀ j : Fin 8, (fun i => evalOrd8 sub i j) = ofV8 (applyV8 sub (eV8 j)) := by
    intro j
    have hm : (fun i => evalOrd8 sub i j) = mulVec8 (evalOrd8 sub) (e8 j) := by
      ext i; fin_cases j <;> simp [mulVec8, e8]
    rw [hm, mulVec8_evalOrd8]; rfl
  have hdot : ∀ j : Fin 8,
      dotV8 (applyV8 sub (eV8 j)) u = ∑ i : Fin 8, evalOrd8 sub i j * ofV8 u i := by
    intro j
    calc dotV8 (applyV8 sub (eV8 j)) u
        = ∑ i : Fin 8, ofV8 (applyV8 sub (eV8 j)) i * ofV8 u i := by
          simp [dotV8, ofV8, Fin.sum_univ_eight]
      _ = ∑ i : Fin 8, evalOrd8 sub i j * ofV8 u i :=
          Finset.sum_congr rfl fun i _ => by rw [← hcol j]
  rw [dotV8_toV8_eq, dotV8_toV8_eq]
  have hmul : ∀ i : Fin 8,
      mulVec8 (evalOrd8 sub) x i * ofV8 u i =
      ∑ j : Fin 8, x j * (evalOrd8 sub i j * ofV8 u i) := by
    intro i; simp only [mulVec8, Fin.sum_univ_eight]; ring
  simp_rw [hmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← hdot j]
  fin_cases j <;> rfl

private lemma dayTupleFor_eq_fast (ord : List ℕ) (bv v : Vec8) :
    dayTupleFor (inducedC3 ord) bv v =
      let sub := ord.filter fun k => 6 ≤ k
      let u0 := fDualV8 bv
      let u1 := pullDualV8 sub u0
      let u2 := pullDualV8 sub u1
      let u3 := pullDualV8 sub u2
      let w := toV8 v
      (dotV8 w u0, dotV8 w u1, dotV8 w u2, dotV8 w u3) := by
  dsimp only [dayTupleFor]
  set sub := ord.filter fun k => 6 ≤ k
  change (pair8 v bv, pair8 (mulVec8 (evalOrd8 sub) v) bv,
    pair8 (mulVec8 (evalOrd8 sub) (mulVec8 (evalOrd8 sub) v)) bv,
    pair8 (mulVec8 (evalOrd8 sub) (mulVec8 (evalOrd8 sub) (mulVec8 (evalOrd8 sub) v))) bv) = _
  rw [pair8_eq_dotV8 v bv, pair8_eq_dotV8 (mulVec8 (evalOrd8 sub) v) bv,
    pair8_eq_dotV8 (mulVec8 (evalOrd8 sub) (mulVec8 (evalOrd8 sub) v)) bv,
    pair8_eq_dotV8 (mulVec8 (evalOrd8 sub) (mulVec8 (evalOrd8 sub) (mulVec8 (evalOrd8 sub) v))) bv]
  rw [dotV8_pullDualV8 sub v (fDualV8 bv),
    dotV8_pullDualV8 sub (mulVec8 (evalOrd8 sub) v) (fDualV8 bv),
    dotV8_pullDualV8 sub v (pullDualV8 sub (fDualV8 bv)),
    dotV8_pullDualV8 sub (mulVec8 (evalOrd8 sub) (mulVec8 (evalOrd8 sub) v)) (fDualV8 bv),
    dotV8_pullDualV8 sub (mulVec8 (evalOrd8 sub) v) (pullDualV8 sub (fDualV8 bv)),
    dotV8_pullDualV8 sub v (pullDualV8 sub (pullDualV8 sub (fDualV8 bv)))]

private def matterV8 : List V8 := (rl.filter isOddN6).map toV8

private def fastCheckEntry (e : List ℕ × Vec8) : Bool :=
  let sub := e.1.filter fun k => 6 ≤ k
  let u0 := fDualV8 e.2
  let u1 := pullDualV8 sub u0
  let u2 := pullDualV8 sub u1
  let u3 := pullDualV8 sub u2
  let tups := matterV8.map fun w => (dotV8 w u0, dotV8 w u1, dotV8 w u2, dotV8 w u3)
  let okConsec := tups.all isConsec4
  let ts := tups.map fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2
  let counts := [-18, -14, -10, -6, -2, 2, 6, 10, 14, 18].map fun t =>
    (ts.filter fun x => decide (x = t)).length
  okConsec && (counts == targetDist10)

private lemma c0_ok : (chunk0.all fastCheckEntry) = true := by decide +kernel
private lemma c1_ok : (chunk1.all fastCheckEntry) = true := by decide +kernel
private lemma c2_ok : (chunk2.all fastCheckEntry) = true := by decide +kernel
private lemma c3_ok : (chunk3.all fastCheckEntry) = true := by decide +kernel
private lemma c4_ok : (chunk4.all fastCheckEntry) = true := by decide +kernel
private lemma c5_ok : (chunk5.all fastCheckEntry) = true := by decide +kernel
private lemma c6_ok : (chunk6.all fastCheckEntry) = true := by decide +kernel
private lemma c7_ok : (chunk7.all fastCheckEntry) = true := by decide +kernel

private lemma entries256_fast_ok : (entries256.all fastCheckEntry) = true := by
  have hcat : entries256 =
      chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 := rfl
  rw [hcat]
  simp only [List.all_append, c0_ok, c1_ok, c2_ok, c3_ok, c4_ok, c5_ok, c6_ok, c7_ok, Bool.and_self]

/-- Main F6 theorem: across all `256` Coxeter orders `e ∈ entries256`, every `128` odd-`n_6`
    matter root in `rl` gives a consecutive 4-step ladder `[F, F+1, F+2, F+3]`, with the
    identical `T`-distribution `targetDist10` (`32` spacelike, `96` timelike), while
    individual roots change their `T` values across orders. -/
theorem all_256_orders_ladder_distribution :
    (∀ e ∈ entries256,
      (∀ v ∈ rl, isOddN6 v = true → isConsec4 (dayTupleFor (inducedC3 e.1) e.2 v) = true) ∧
      dist10 (inducedC3 e.1) e.2 = targetDist10) ∧
    (∃ e1 ∈ entries256, ∃ e2 ∈ entries256, ∃ v ∈ rl, isOddN6 v = true ∧
      frameSum4 (dayTupleFor (inducedC3 e1.1) e1.2 v).1 (dayTupleFor (inducedC3 e1.1) e1.2 v).2.1
        (dayTupleFor (inducedC3 e1.1) e1.2 v).2.2.1 (dayTupleFor (inducedC3 e1.1) e1.2 v).2.2.2 ≠
      frameSum4 (dayTupleFor (inducedC3 e2.1) e2.2 v).1 (dayTupleFor (inducedC3 e2.1) e2.2 v).2.1
        (dayTupleFor (inducedC3 e2.1) e2.2 v).2.2.1 (dayTupleFor (inducedC3 e2.1) e2.2 v).2.2.2) := by
  constructor
  · intro e he
    have hfast := List.all_eq_true.mp entries256_fast_ok e he
    simp only [fastCheckEntry, Bool.and_eq_true, beq_iff_eq] at hfast
    have htups : (rl.filter isOddN6).map (fun v => dayTupleFor (inducedC3 e.1) e.2 v) =
        matterV8.map (fun w =>
          let sub := e.1.filter fun k => 6 ≤ k
          let u0 := fDualV8 e.2
          let u1 := pullDualV8 sub u0
          let u2 := pullDualV8 sub u1
          let u3 := pullDualV8 sub u2
          (dotV8 w u0, dotV8 w u1, dotV8 w u2, dotV8 w u3)) := by
      simp only [matterV8, List.map_map]
      apply List.map_congr_left
      intro v _
      exact dayTupleFor_eq_fast e.1 e.2 v
    refine ⟨?_, ?_⟩
    · intro v hv hodd
      have hmem : dayTupleFor (inducedC3 e.1) e.2 v ∈
          (rl.filter isOddN6).map (fun x => dayTupleFor (inducedC3 e.1) e.2 x) :=
        List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, hodd⟩, rfl⟩
      rw [htups] at hmem
      exact List.all_eq_true.mp hfast.1 _ hmem
    · unfold dist10
      dsimp only
      rw [show (List.map (fun v =>
          frameSum4 (dayTupleFor (inducedC3 e.1) e.2 v).1 (dayTupleFor (inducedC3 e.1) e.2 v).2.1
            (dayTupleFor (inducedC3 e.1) e.2 v).2.2.1 (dayTupleFor (inducedC3 e.1) e.2 v).2.2.2)
          (List.filter isOddN6 rl)) =
          ((List.filter isOddN6 rl).map (fun v => dayTupleFor (inducedC3 e.1) e.2 v)).map
            (fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2) from by
        rw [List.map_map]; rfl]
      rw [htups]
      exact hfast.2
  · have hw : ((entries256.take 2).any fun e1 =>
        (entries256.take 2).any fun e2 =>
          rl.any fun v => isOddN6 v &&
            decide (frameSum4 (dayTupleFor (inducedC3 e1.1) e1.2 v).1
              (dayTupleFor (inducedC3 e1.1) e1.2 v).2.1
              (dayTupleFor (inducedC3 e1.1) e1.2 v).2.2.1
              (dayTupleFor (inducedC3 e1.1) e1.2 v).2.2.2 ≠
              frameSum4 (dayTupleFor (inducedC3 e2.1) e2.2 v).1
              (dayTupleFor (inducedC3 e2.1) e2.2 v).2.1
              (dayTupleFor (inducedC3 e2.1) e2.2 v).2.2.1
              (dayTupleFor (inducedC3 e2.1) e2.2 v).2.2.2)) = true := by
      decide +kernel
    obtain ⟨e1, he1, h2⟩ := List.any_eq_true.mp hw
    obtain ⟨e2, he2, h3⟩ := List.any_eq_true.mp h2
    obtain ⟨v, hv, h4⟩ := List.any_eq_true.mp h3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    exact ⟨e1, List.mem_of_mem_take he1, e2, List.mem_of_mem_take he2, v, hv, h4.1, h4.2⟩

end Physics.Tick.OrderOfTheNine
