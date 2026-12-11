import Mathlib
import Physics.Tick.TheSquareOfTheCopies
import Physics.Tick.TheJoint

/-!
# Which Turn of Four (`WhichTurnOfFour`)

**Records:** CRY-1524
**Shows:**
- §1 `ord4A3_card_6`, `coxeterProds_card_4`: inside `W(A3)` (`24` elements) there are `6` elements of order `4`; the `6` products of `(s_7, s_8, s_theta)` yield `4` distinct Coxeter elements (`C4`, `C4inv`, `BipPlus`, `BipMinus`), leaving `2` non-Coxeter order-`4` elements (`NonCox1`, `NonCox2`).
- §2 `ord4A3_grams_and_dets`, `ord4A3_fixes_40`: all `6` order-`4` elements fix `40` roots; their fixed-vector Grams fall into `3` circulant forms: `(30, 24, 22, 24)` (`det = 25600`, rank `4`) for `{C4, C4inv}`, `(30, 25, 20, 25)` (`det = 0`, rank `3`) for `{BipPlus, BipMinus}`, and `(30, 21, 28, 21)` (`det = 6400`,.
- §3 `latch_perp_60`, `weylA3_commutes_latch`, `selection_by_coxeter_and_rank4`: `60` roots are perpendicular to `E2 = {node 0, node 1}`; all `24` elements of `W(A3)` commute with `sMat 0` and `sMat 1`; requiring both a diagram Coxeter product on `{7, 8, 0}` and non-degenerate rank `4` singles out `{C4, C4inv}` (`2`.
**Does not show:**
- Bourbaki E8, `C4`, `dayVec`, and `weylA3List` (`W(A3)` on `{node 6, node 7, -theta}`).
- The exhaustive `92,160`-element scan of `C_{W(E8)}(<s_1, s_2>) = <s_1, s_2> × W(D6)` (`18,240` order-`4` elements, `6` preserving reading B labels and giving the `128`-root ladder), which is computed exhaustively in Python (`sims/earlier stage/S4_WhichTurnOfFour/run.py`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.WhichTurnOfFour

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups
  (Vec8 Mat8 mulVec8 mulVec8_eq mulMat8 mulMat8_eq sMat pair8 pair_eq_pair8)
open Physics.Stack.TheLatchTurnsInFour (dayVec)
open Physics.Tick.TheSquareOfTheCopies (C4 C4inv)
open Physics.Tick.TheJoint (weylA3List)

set_option maxHeartbeats 4000000

private def sThetaTab : Mat8 :=
  !![1, 0, 0, 0, 0, 0, 0, -2;
     0, 1, 0, 0, 0, 0, 0, -3;
     0, 0, 1, 0, 0, 0, 0, -4;
     0, 0, 0, 1, 0, 0, 0, -6;
     0, 0, 0, 0, 1, 0, 0, -5;
     0, 0, 0, 0, 0, 1, 0, -4;
     0, 0, 0, 0, 0, 0, 1, -3;
     0, 0, 0, 0, 0, 0, 0, -1]

def BipPlus : Mat8 :=
  !![1, 0, 0, 0, 0, 0, 0, -2; 0, 1, 0, 0, 0, 0, 0, -3; 0, 0, 1, 0, 0, 0, 0, -4;
     0, 0, 0, 1, 0, 0, 0, -6; 0, 0, 0, 0, 1, 0, 0, -5; 0, 0, 0, 0, 0, 1, 0, -4;
     0, 0, 0, 0, 0, 1, -1, -2; 0, 0, 0, 0, 0, 1, -1, -1]

def BipMinus : Mat8 :=
  !![1, 0, 0, 0, 0, 0, -2, 2; 0, 1, 0, 0, 0, 0, -3, 3; 0, 0, 1, 0, 0, 0, -4, 4;
     0, 0, 0, 1, 0, 0, -6, 6; 0, 0, 0, 0, 1, 0, -5, 5; 0, 0, 0, 0, 0, 1, -4, 4;
     0, 0, 0, 0, 0, 1, -3, 2; 0, 0, 0, 0, 0, 0, -1, 1]

def NonCox1 : Mat8 :=
  !![1, 0, 0, 0, 0, -2, 2, 0; 0, 1, 0, 0, 0, -3, 3, 0; 0, 0, 1, 0, 0, -4, 4, 0;
     0, 0, 0, 1, 0, -6, 6, 0; 0, 0, 0, 0, 1, -5, 5, 0; 0, 0, 0, 0, 0, -3, 4, 0;
     0, 0, 0, 0, 0, -2, 3, -1; 0, 0, 0, 0, 0, -1, 2, -1]

def NonCox2 : Mat8 :=
  !![1, 0, 0, 0, 0, 0, -2, 2; 0, 1, 0, 0, 0, 0, -3, 3; 0, 0, 1, 0, 0, 0, -4, 4;
     0, 0, 0, 1, 0, 0, -6, 6; 0, 0, 0, 0, 1, 0, -5, 5; 0, 0, 0, 0, 0, 1, -4, 4;
     0, 0, 0, 0, 0, 1, -3, 3; 0, 0, 0, 0, 0, 1, -2, 1]

/-! ## §1 Order-4 elements and Coxeter products in `W(A3)` -/

def isOrd4 (M : Mat8) : Bool :=
  let M2 := mulMat8 M M
  let M4 := mulMat8 M2 M2
  (M2 != 1) && (M4 == 1)

def ord4A3 : List Mat8 := weylA3List.filter isOrd4

def coxeterProds6 : List Mat8 :=
  let s6 := sMat 6
  let s7 := sMat 7
  let s0 := sThetaTab
  [ mulMat8 s0 (mulMat8 s7 s6),
    mulMat8 s6 (mulMat8 s7 s0),
    mulMat8 s7 (mulMat8 s0 s6),
    mulMat8 s7 (mulMat8 s6 s0),
    mulMat8 s6 (mulMat8 s0 s7),
    mulMat8 s0 (mulMat8 s6 s7) ]

def coxeterProds4 : List Mat8 := [C4, C4inv, BipPlus, BipMinus]

theorem ord4A3_card_6 :
    ord4A3.length = 6 ∧
    (ord4A3.all fun M => decide (M ∈ [C4, BipPlus, BipMinus, C4inv, NonCox1, NonCox2])) = true ∧
    ([C4, BipPlus, BipMinus, C4inv, NonCox1, NonCox2].all fun M => decide (M ∈ ord4A3)) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem coxeterProds_card_4 :
    coxeterProds6.eraseDup.length = 4 ∧
    (coxeterProds6.all fun M => decide (M ∈ coxeterProds4)) = true ∧
    (coxeterProds4.all fun M => decide (M ∈ coxeterProds6)) = true ∧
    NonCox1 ∉ coxeterProds6 ∧ NonCox2 ∉ coxeterProds6 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## §2 Gram matrices, determinants, and fixed roots -/

def circDet (r0 r1 r2 : ℤ) : ℤ :=
  (r0 + 2 * r1 + r2) * (r0 - 2 * r1 + r2) * ((r0 - r2) ^ 2)

def fixedGramRow0 (M : Mat8) : List ℤ :=
  let M3 := mulMat8 (mulMat8 M M) M
  let b0 := dayVec
  let b1 := mulVec8 M3 dayVec
  let b2 := mulVec8 (mulMat8 M M) dayVec
  let b3 := mulVec8 M dayVec
  [pair8 b0 b0, pair8 b0 b1, pair8 b0 b2, pair8 b0 b3]

theorem ord4A3_grams_and_dets :
    fixedGramRow0 C4 = [30, 24, 22, 24] ∧ circDet 30 24 22 = 25600 ∧
    fixedGramRow0 C4inv = [30, 24, 22, 24] ∧
    fixedGramRow0 BipPlus = [30, 25, 20, 25] ∧ circDet 30 25 20 = 0 ∧
    fixedGramRow0 BipMinus = [30, 25, 20, 25] ∧
    fixedGramRow0 NonCox1 = [30, 21, 28, 21] ∧ circDet 30 21 28 = 6400 ∧
    fixedGramRow0 NonCox2 = [30, 21, 28, 21] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem ord4A3_fixes_40 :
    (ord4A3.all fun M => decide ((rl.filter fun v => decide (mulVec8 M v = v)).length = 40)) = true := by
  decide +kernel

/-! ## §3 Orthogonality to `E2`, commutation with latch, and selection -/

theorem latch_perp_60 :
    (rl.filter fun v => decide (pair8 v (node 0) = 0 ∧ pair8 v (node 1) = 0)).length = 60 := by
  have h := Physics.Stack.TheLatchTurnsInFour.perp_roots_count
  simpa only [pair_eq_pair8] using h

theorem weylA3_commutes_latch :
    (weylA3List.all fun M =>
      decide (mulMat8 M (sMat 0) = mulMat8 (sMat 0) M) &&
      decide (mulMat8 M (sMat 1) = mulMat8 (sMat 1) M)) = true := by
  decide +kernel

private def gramRank4OK (M : Mat8) : Bool :=
  let row := fixedGramRow0 M
  let r0 := row.getD 0 0
  let r1 := row.getD 1 0
  let r2 := row.getD 2 0
  circDet r0 r1 r2 != 0

theorem selection_by_coxeter_and_rank4 :
    ord4A3.filter (fun M => decide (M ∈ coxeterProds6) && gramRank4OK M) = [C4, C4inv] := by
  decide +kernel

end Physics.Tick.WhichTurnOfFour
