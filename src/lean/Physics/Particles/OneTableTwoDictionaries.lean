import Mathlib
import Physics.Particles.HubLessConjugateToTick
import Physics.Tick.TwoOrthogonalA4s
import Physics.Tick.TheSquareOfTheCopies
import Physics.Tick.TheOrderOfTheNine
import Physics.Tick.TheTickIsTheSquareTimesTheRest
import Physics.Particles.ReadingA
import Physics.Tick.ChargeAbove

/-!
# One Table, Two Dictionaries (`OneTableTwoDictionaries`)

**Records:** CRY-1580
**Shows:**
- §1 `weyl_conjugation_W_to_H`: `gMatᵀ * E8 * gMat = E8`, `gMat * W * gInvMat = H`, and `gMat *ᵥ dayVec = omega4`.
- §2 `C4 conjugated props`: `C4_H := gMat * C4 * gInvMat` and `C4_pull := gInvMat * C4 * gMat` preserve `E8`, have exact order `4`, fix `40` roots in `rl`, and `C4_H` gives fixed-vector Gram `[30, 24, 22, 24]` on `omega4` while `T4_A_H := gMat * T4_A * gInvMat` fixes `omega4`.
- §3 `ring_of_five_in_old_frame`: `gMat *ᵥ d5 i` is the `A4` long-arm weight ring `(0,0,0,0,-4,-3,-2,-1)`..`(0,0,0,0,1,2,3,4)` orthogonal to `omega4` and cycled in five by `H`.
- §4 `two_dictionaries_overlap_counts`: in standard order, `C4` keeps `daySum` on `46/240` roots and `W` keeps Reading B generation on `56/240` and Reading B hypercharge on `72/240`; across all `256` orders in `entries256`, `(inducedC3 e.1, e.2)` keeps `F_ord` on `46/240` roots (factored via the `8` distinct linear.
**Does not show:**
- `gMat`, `H` (`Hub Less Conjugate To Tick`), `d5` (`TwoFivesR`), `C4` (`TheSquareOfTheCopies`), `entries256`, `inducedC3` (`TheOrderOfTheNine`), `T4_A` (`ReadingA`), and the two dictionaries (`Y_A = -F/6`, Reading B `COPYLAB` and `6Y_B = -6 c_4 + 5 c_5`).
- That either dictionary is selected over the other (both are carried); `Reading A` `T3_A` and turning-5 `tl` counts `84/240` and `40/240`, `W_ord` keeping Reading B generation (`56/240`) and hypercharge (`72/240`) across all `256` orders, and the `256`-order `CRY-1509` class constancy are computed in `sims/earlier.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.OneTableTwoDictionaries

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W theta)
open Physics.Tick.HubLessTurn (H omega4)
open Physics.Tick.NoFamilySafeTickFrame (entries256)
open Physics.Particles.HubLessConjugateToTick
  (gMat gInvMat gMat_conj_W_eq_H H_eq_gMat_W_gInvMat gMat_fixed_line)
open Physics.Tick.TwoOrthogonalA4s (d5)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulVec8_eq mulMat8 mulMat8_eq sMat pair8 pair_eq_pair8 E8Tab)
open Physics.Stack.TheLatchTurnsInFour (dayVec daySum daySum_eq_pair_dayVec)
open Physics.Tick.TheSquareOfTheCopies (C4 sMatVec)
open Physics.Tick.TheTickIsTheSquareTimesTheRest (inducedC3 evalOrd8 evalOrd8From gen9Mat)
open Physics.Particles.ReadingA (eTurn0 eTurn1 eTurn2)

set_option maxHeartbeats 4000000

/-! ## §1 Literal matrix tables and Weyl conjugation between `W` and `H` -/

def gMatTab : Mat8 :=
  !![ 0, -1, -1, 2,  0, -1,  0,  0;
     -1, -1, -1, 3, -1,  0, -1,  0;
     -1, -2, -1, 4, -1, -1,  0, -1;
     -2, -3, -2, 6, -1, -1, -1, -1;
     -2, -2, -1, 4,  0, -1, -1, -1;
     -1, -2, -1, 3,  0,  0, -1, -1;
     -1, -1, -1, 2,  0,  0,  0, -1;
     -1, -1,  0, 1,  0,  0,  0,  0]

def gInvTab : Mat8 :=
  !![1, 1, 1, -2, 0, 1, 0, 0;
     1, 2, 1, -3, 1, 0, 1, 0;
     1, 2, 2, -4, 1, 1, 0, 1;
     2, 3, 2, -5, 1, 1, 1, 1;
     2, 2, 1, -4, 1, 1, 1, 1;
     1, 2, 1, -3, 0, 1, 1, 1;
     1, 1, 1, -2, 0, 0, 1, 1;
     1, 1, 0, -1, 0, 0, 0, 1]

private lemma gMat_eq_tab : gMat = gMatTab := by decide +kernel
private lemma gInvMat_eq_tab : gInvMat = gInvTab := by decide +kernel

theorem weyl_conjugation_W_to_H :
    gMatᵀ * E8 * gMat = E8 ∧
    gMat * W * gInvMat = H ∧
    gMat *ᵥ dayVec = omega4 := by
  refine ⟨?_, H_eq_gMat_W_gInvMat.symm, ?_⟩
  · rw [gMat_eq_tab]; decide +kernel
  · have hdv : dayVec = -Physics.Tick.TickIsThreeClocks.b := by decide
    rw [hdv]; exact gMat_fixed_line.1

/-! ## §2 `C4` and `T4_A` under the conjugation `gMat` -/

def C4_H : Mat8 := mulMat8 (mulMat8 gMat C4) gInvMat
def C4_pull : Mat8 := mulMat8 (mulMat8 gInvMat C4) gMat
def T4_A_mat : Mat8 := mulMat8 (mulMat8 (sMatVec eTurn2) (sMatVec eTurn1)) (sMatVec eTurn0)
def T4_A_H : Mat8 := mulMat8 (mulMat8 gMat T4_A_mat) gInvMat

def C4_HTab : Mat8 :=
  !![1, -1, 0, 1, 0, -1, 0, 0;
     0, -1, 1, 1, 0, -2, 1, 0;
     1, -1, 1, 1, 0, -2, 0, 1;
     1, -2, 1, 2, 0, -3, 1, 1;
     1, -2, 1, 1, 1, -3, 1, 1;
     1, -2, 1, 1, 0, -2, 1, 1;
     1, -1, 0, 1, 0, -2, 1, 1;
     0, -1, 0, 1, 0, -1, 0, 1]

def C4_pullTab : Mat8 :=
  !![1, 1, 0, -1, 0, 0, 1, 0;
     0, 2, 1, -2, 0, 0, 1, 1;
     1, 3, 1, -3, 0, 0, 2, 0;
     1, 4, 1, -4, 0, 0, 3, 1;
     1, 3, 1, -4, 1, 0, 2, 1;
     1, 2, 1, -3, 0, 1, 1, 1;
     1, 1, 1, -2, 0, 0, 1, 1;
     1, 1, 0, -1, 0, 0, 0, 1]

def T4_A_HTab : Mat8 :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, -1;
     0, 0, 0, 0, 1, 0, 0, -1;
     0, 0, 0, 0, 0, 1, 0, -1;
     0, 0, 0, 0, 0, 1, -1, 0]

private lemma C4_H_eq_tab : C4_H = C4_HTab := by
  simp only [C4_H, gMat_eq_tab, gInvMat_eq_tab]; decide +kernel

private lemma C4_pull_eq_tab : C4_pull = C4_pullTab := by
  simp only [C4_pull, gMat_eq_tab, gInvMat_eq_tab]; decide +kernel

private lemma T4_A_H_eq_tab : T4_A_H = T4_A_HTab := by
  simp only [T4_A_H, T4_A_mat, gMat_eq_tab, gInvMat_eq_tab]; decide +kernel

theorem C4_conjugated_props :
    C4_H ^ 4 = 1 ∧ C4_H ^ 2 ≠ 1 ∧ C4_Hᵀ * E8 * C4_H = E8 ∧
    C4_pull ^ 4 = 1 ∧ C4_pull ^ 2 ≠ 1 ∧ C4_pullᵀ * E8 * C4_pull = E8 ∧
    (rl.filter fun v => decide (mulVec8 C4_H v = v)).length = 40 ∧
    (rl.filter fun v => decide (mulVec8 C4_pull v = v)).length = 40 ∧
    (let M := C4_H
     let M2 := mulMat8 M M
     let M3 := mulMat8 M2 M
     [pair8 omega4 omega4, pair8 omega4 (mulVec8 M3 omega4),
      pair8 omega4 (mulVec8 M2 omega4), pair8 omega4 (mulVec8 M omega4)] = [30, 24, 22, 24]) ∧
    mulVec8 T4_A_H omega4 = omega4 := by
  rw [C4_H_eq_tab, C4_pull_eq_tab, T4_A_H_eq_tab]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 : C4_HTab ^ 2 = mulMat8 C4_HTab C4_HTab := by rw [pow_two, mulMat8_eq]
    have h4 : C4_HTab ^ 4 = mulMat8 (C4_HTab ^ 2) (C4_HTab ^ 2) := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, mulMat8_eq]
    rw [h4, h2]; decide
  · rw [pow_two, mulMat8_eq]; decide
  · decide +kernel
  · have h2 : C4_pullTab ^ 2 = mulMat8 C4_pullTab C4_pullTab := by rw [pow_two, mulMat8_eq]
    have h4 : C4_pullTab ^ 4 = mulMat8 (C4_pullTab ^ 2) (C4_pullTab ^ 2) := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, mulMat8_eq]
    rw [h4, h2]; decide
  · rw [pow_two, mulMat8_eq]; decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide
  · decide

/-! ## §3 The tick's ring of five in the hub-less `H`-frame -/

def d5InB : Fin 5 → Vec8
  | 0 => ![0, 0, 0, 0, -4, -3, -2, -1]
  | 1 => ![0, 0, 0, 0,  1, -3, -2, -1]
  | 2 => ![0, 0, 0, 0,  1,  2, -2, -1]
  | 3 => ![0, 0, 0, 0,  1,  2,  3, -1]
  | 4 => ![0, 0, 0, 0,  1,  2,  3,  4]

theorem ring_of_five_in_old_frame :
    (∀ i : Fin 5, mulVec8 gMat (d5 i) = d5InB i) ∧
    (∀ i : Fin 5, pair (d5InB i) omega4 = 0) ∧
    H *ᵥ d5InB 0 = d5InB 4 ∧ H *ᵥ d5InB 4 = d5InB 3 ∧
    H *ᵥ d5InB 3 = d5InB 2 ∧ H *ᵥ d5InB 2 = d5InB 1 ∧
    H *ᵥ d5InB 1 = d5InB 0 := by
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gMat_eq_tab]; fin_cases i <;> decide
  · rw [pair_eq_pair8]; fin_cases i <;> decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-! ## §4 Preservation counts across the two dictionaries and all `256` orders -/

def rbGenTag (v : Vec8) : ℤ :=
  let a := v 5; let b := v 6; let c := v 7
  if a == 1 && b == 0 && c == 0 then 1
  else if a == 1 && b == 1 && c == 0 then 2
  else if a == 1 && b == 1 && c == 1 then 3
  else if a == -3 && b == -2 && c == -1 then 4
  else if a == -1 && b == 0 && c == 0 then -1
  else if a == -1 && b == -1 && c == 0 then -2
  else if a == -1 && b == -1 && c == -1 then -3
  else if a == 3 && b == 2 && c == 1 then -4
  else 0

def rbHyp6 (v : Vec8) : ℤ := 6 * v 4 - 5 * v 3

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

private lemma toV8_ofV8 (u : V8) : toV8 (ofV8 u) = u := by cases u; rfl

private lemma stepV8_toV8 (k : ℕ) (v : Vec8) :
    ofV8 (stepV8 k (toV8 v)) = mulVec8 (gen9Mat k) v := by
  by_cases hk : k < 9
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hg : gen9Mat 0 = sMat 0 := rfl
      rw [hg]; ext i; fin_cases i <;>
        simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 1 = sMat 1 := rfl
      rw [hg]; ext i; fin_cases i <;>
        simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 2 = sMat 2 := rfl
      rw [hg]; ext i; fin_cases i <;>
        simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 3 = sMat 3 := rfl
      rw [hg]; ext i; fin_cases i <;>
        simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 4 = sMat 4 := rfl
      rw [hg]; ext i; fin_cases i <;>
        simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 5 = sMat 5 := rfl
      rw [hg]; ext i; fin_cases i <;>
        simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 6 = sMat 6 := rfl
      rw [hg]; ext i; fin_cases i <;>
        simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 7 = sMat 7 := rfl
      rw [hg]; ext i; fin_cases i <;>
        simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab, Fin.sum_univ_eight] <;> ring
    · have hg : gen9Mat 8 =
        !![1, 0, 0, 0, 0, 0, 0, -2;
           0, 1, 0, 0, 0, 0, 0, -3;
           0, 0, 1, 0, 0, 0, 0, -4;
           0, 0, 0, 1, 0, 0, 0, -6;
           0, 0, 0, 0, 1, 0, 0, -5;
           0, 0, 0, 0, 0, 1, 0, -4;
           0, 0, 0, 0, 0, 0, 1, -3;
           0, 0, 0, 0, 0, 0, 0, -1] := by decide
      rw [hg]; ext i; fin_cases i <;>
        simp [ofV8, stepV8, toV8, mulVec8, Fin.sum_univ_eight] <;> ring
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
    · have hg : gen9Mat (n + 9) = 1 := rfl
      rw [← mulVec8_eq, hg, Matrix.one_mulVec]
      ext i; fin_cases i <;> rfl

private lemma mulVec8_mulMat8 (A B : Mat8) (v : Vec8) :
    mulVec8 (mulMat8 A B) v = mulVec8 A (mulVec8 B v) := by
  rw [← mulVec8_eq, ← mulMat8_eq, ← Matrix.mulVec_mulVec, mulVec8_eq, mulVec8_eq]

private lemma mulVec8_evalOrd8From (ord : List ℕ) (acc : Mat8) (v : Vec8) :
    mulVec8 (evalOrd8From ord acc) v = ofV8 (applyV8 ord (toV8 (mulVec8 acc v))) := by
  induction ord generalizing acc with
  | nil =>
    simp only [evalOrd8From, applyV8, List.foldl_nil]
    ext i; fin_cases i <;> rfl
  | cons k t ih =>
    change mulVec8 (evalOrd8From t (mulMat8 (gen9Mat k) acc)) v =
      ofV8 (applyV8 t (stepV8 k (toV8 (mulVec8 acc v))))
    rw [ih (mulMat8 (gen9Mat k) acc), mulVec8_mulMat8, ← stepV8_toV8 k (mulVec8 acc v), toV8_ofV8]

private lemma mulVec8_evalOrd8 (ord : List ℕ) (v : Vec8) :
    mulVec8 (evalOrd8 ord) v = ofV8 (applyV8 ord (toV8 v)) := by
  have h1 : mulVec8 (1 : Mat8) v = v := by rw [← mulVec8_eq, Matrix.one_mulVec]
  rw [evalOrd8, mulVec8_evalOrd8From, h1]

private def eV8 (j : Fin 8) : V8 :=
  match j with
  | 0 => ⟨1,0,0,0,0,0,0,0⟩ | 1 => ⟨0,1,0,0,0,0,0,0⟩
  | 2 => ⟨0,0,1,0,0,0,0,0⟩ | 3 => ⟨0,0,0,1,0,0,0,0⟩
  | 4 => ⟨0,0,0,0,1,0,0,0⟩ | 5 => ⟨0,0,0,0,0,1,0,0⟩
  | 6 => ⟨0,0,0,0,0,0,1,0⟩ | 7 => ⟨0,0,0,0,0,0,0,1⟩

private def e8 (j : Fin 8) : Vec8 := fun r => if r = j then 1 else 0

private lemma col_evalOrd8 (ord : List ℕ) (j : Fin 8) :
    (fun i => evalOrd8 ord i j) = ofV8 (applyV8 ord (eV8 j)) := by
  have hm : (fun i => evalOrd8 ord i j) = mulVec8 (evalOrd8 ord) (e8 j) := by
    ext i; fin_cases j <;> simp [mulVec8, e8]
  rw [hm, mulVec8_evalOrd8]
  have hto : toV8 (e8 j) = eV8 j := by fin_cases j <;> rfl
  rw [hto]

private def fDualV8 (bv : Vec8) : V8 :=
  let b0 := bv 0; let b1 := bv 1; let b2 := bv 2; let b3 := bv 3
  let b4 := bv 4; let b5 := bv 5; let b6 := bv 6; let b7 := bv 7
  ⟨2 * b0 - b2, 2 * b1 - b3, -b0 + 2 * b2 - b3, -b1 - b2 + 2 * b3 - b4,
   -b3 + 2 * b4 - b5, -b4 + 2 * b5 - b6, -b5 + 2 * b6 - b7, -b6 + 2 * b7⟩

private lemma fDualV8_eq (bv : Vec8) : ofV8 (fDualV8 bv) = mulVec8 E8Tab bv := by
  ext i; fin_cases i <;> simp [ofV8, fDualV8, mulVec8, E8Tab] <;> ring

private def diffFV8 (ord : List ℕ) (bv : Vec8) : V8 :=
  let sub := ord.filter fun k => 6 ≤ k
  let u := fDualV8 bv
  ⟨dotV8 (applyV8 sub (eV8 0)) u - u.x0, dotV8 (applyV8 sub (eV8 1)) u - u.x1,
   dotV8 (applyV8 sub (eV8 2)) u - u.x2, dotV8 (applyV8 sub (eV8 3)) u - u.x3,
   dotV8 (applyV8 sub (eV8 4)) u - u.x4, dotV8 (applyV8 sub (eV8 5)) u - u.x5,
   dotV8 (applyV8 sub (eV8 6)) u - u.x6, dotV8 (applyV8 sub (eV8 7)) u - u.x7⟩

private lemma dotV8_toV8_eq (v : Vec8) (u : V8) :
    dotV8 (toV8 v) u = ∑ j : Fin 8, v j * ofV8 u j := by
  simp only [dotV8, toV8, ofV8, Fin.sum_univ_eight]

private lemma diffF_eq (ord : List ℕ) (bv v : Vec8) :
    (pair8 (mulVec8 (inducedC3 ord) v) bv = pair8 v bv) ↔
      dotV8 (toV8 v) (diffFV8 ord bv) = 0 := by
  rw [dotV8_toV8_eq]
  have hcol : ∀ j : Fin 8, (fun i => inducedC3 ord i j) = ofV8 (applyV8 (ord.filter fun k => 6 ≤ k) (eV8 j)) :=
    fun j => col_evalOrd8 _ j
  have hdot : ∀ j : Fin 8,
      dotV8 (applyV8 (ord.filter fun k => 6 ≤ k) (eV8 j)) (fDualV8 bv) =
        ∑ i : Fin 8, inducedC3 ord i j * mulVec8 E8Tab bv i := by
    intro j
    have hc := hcol j
    have hu := fDualV8_eq bv
    calc dotV8 (applyV8 (ord.filter fun k => 6 ≤ k) (eV8 j)) (fDualV8 bv)
        = ∑ i : Fin 8, ofV8 (applyV8 (ord.filter fun k => 6 ≤ k) (eV8 j)) i * ofV8 (fDualV8 bv) i := by
          simp [dotV8, ofV8, Fin.sum_univ_eight]
      _ = ∑ i : Fin 8, inducedC3 ord i j * mulVec8 E8Tab bv i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hc, hu]
  have hf : ∀ j : Fin 8, ofV8 (fDualV8 bv) j = mulVec8 E8Tab bv j := fun j => by rw [fDualV8_eq]
  have lhs : pair8 (mulVec8 (inducedC3 ord) v) bv - pair8 v bv =
      ∑ j : Fin 8, v j * ofV8 (diffFV8 ord bv) j := by
    have hp : ∀ x : Vec8, pair8 x bv = ∑ i : Fin 8, x i * mulVec8 E8Tab bv i := by
      intro x; simp only [pair8, mulVec8, Fin.sum_univ_eight]
    rw [hp (mulVec8 (inducedC3 ord) v), hp v]
    have hmul : ∀ i : Fin 8,
        mulVec8 (inducedC3 ord) v i * mulVec8 E8Tab bv i =
        ∑ j : Fin 8, v j * (inducedC3 ord i j * mulVec8 E8Tab bv i) := by
      intro i; simp only [mulVec8, Fin.sum_univ_eight]; ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    have rhs_rewrite : ∑ j : Fin 8, ∑ i : Fin 8, v j * (inducedC3 ord i j * mulVec8 E8Tab bv i) =
        ∑ j : Fin 8, v j * dotV8 (applyV8 (ord.filter fun k => 6 ≤ k) (eV8 j)) (fDualV8 bv) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, ← hdot j]
    rw [rhs_rewrite]
    have hfv : ∑ i : Fin 8, v i * mulVec8 E8Tab bv i =
        ∑ j : Fin 8, v j * ofV8 (fDualV8 bv) j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf j]
    rw [hfv]
    simp only [diffFV8, ofV8, Fin.sum_univ_eight]
    ring
  rw [← sub_eq_zero, lhs]

private def diffFList : List V8 := [
  ⟨0, 0, 0, 0, 0, -3,  4,  0⟩,
  ⟨0, 0, 0, 0, 0, -1,  0,  0⟩,
  ⟨0, 0, 0, 0, 0, -1,  0,  4⟩,
  ⟨0, 0, 0, 0, 0, -1,  4, -4⟩,
  ⟨0, 0, 0, 0, 0,  1, -4,  4⟩,
  ⟨0, 0, 0, 0, 0,  1,  0, -4⟩,
  ⟨0, 0, 0, 0, 0,  1,  0,  0⟩,
  ⟨0, 0, 0, 0, 0,  3, -4,  0⟩
]

private lemma all256_diffF_in_list :
    (entries256.all fun e => decide (diffFV8 e.1 e.2 ∈ diffFList)) = true := by
  decide +kernel

private lemma diffFList_all_46 :
    (diffFList.all fun d => decide ((rl.filter fun v => decide (dotV8 (toV8 v) d = 0)).length = 46)) = true := by
  decide +kernel

theorem two_dictionaries_overlap_counts :
    (rl.filter fun v => decide (daySum (C4 *ᵥ v) = daySum v)).length = 46 ∧
    (rl.filter fun v => decide (rbGenTag (W *ᵥ v) = rbGenTag v)).length = 56 ∧
    (rl.filter fun v => decide (rbHyp6 (W *ᵥ v) = rbHyp6 v)).length = 72 ∧
    (∀ e ∈ entries256,
      (rl.filter fun v => decide (pair8 (mulVec8 (inducedC3 e.1) v) e.2 = pair8 v e.2)).length = 46) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hds : ∀ v : Vec8, daySum v = pair8 v dayVec := fun v => by
      rw [daySum_eq_pair_dayVec, pair_eq_pair8]
    simp only [hds, mulVec8_eq]
    decide +kernel
  · simp only [mulVec8_eq]; decide +kernel
  · simp only [mulVec8_eq]; decide +kernel
  · intro e he
    have hmem : diffFV8 e.1 e.2 ∈ diffFList :=
      of_decide_eq_true (List.all_eq_true.mp all256_diffF_in_list e he)
    have h46 : (rl.filter fun v => decide (dotV8 (toV8 v) (diffFV8 e.1 e.2) = 0)).length = 46 :=
      of_decide_eq_true (List.all_eq_true.mp diffFList_all_46 _ hmem)
    have hcongr : (rl.filter fun v => decide (pair8 (mulVec8 (inducedC3 e.1) v) e.2 = pair8 v e.2)) =
        (rl.filter fun v => decide (dotV8 (toV8 v) (diffFV8 e.1 e.2) = 0)) := by
      apply List.filter_congr; intro v _
      simp [diffF_eq]
    rw [hcongr, h46]

end Physics.Particles.OneTableTwoDictionaries
