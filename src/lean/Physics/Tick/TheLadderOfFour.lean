import Mathlib
import Physics.Tick.TheSquareOfTheCopies

/-!
# The Ladder of Four (`TheLadderOfFour`)

**Records:** CRY-1522
**Shows:**
- §1 `odd_n6_counts`: on `rl` (`240` roots), `128` have odd `v 5` (`64` with `v 5 ∈ {1, -3}`, `64` with `v 5 ∈ {-1, 3}`), and `52` have `c4OrbitSize v = 4` with even `v 5` (`40` with `|v 5| = 2`, `12` with `v 5 ∈ {-4, 0, 4}`).
- §2 `ladder_iff_odd_n6`, `fwd_ladder_iff`, `rev_ladder_iff`: a root in `rl` gives a cyclic `F, F+1, F+2, F+3` ladder under `C4` iff `v 5` is odd (`128` roots: `64` forward with cyclic steps `(1, 1, 1, -3)`, `64` reverse with cyclic steps `(-1, -1, -1, 3)`).
- §3 `non_ladder_4orbit_classification`: the remaining `52` roots in `4`-orbits split into `40` with pattern `(a, a+2, a+4, a+2)` (`T = 4a + 8`, `|v 5| = 2`) and `12` with `T = 0` and `e2 ∈ {-6, -8}` (`v 5 ∈ {-4, 0, 4}`).
- §4 `ladder_T_and_e2`: for every cyclic shift of `(F0, F0+1, F0+2, F0+3)` or its reverse, `T = 4 * F0 + 6` and `e2 = 6 * F0^2 + 18 * F0 + 11` (always odd), proved algebraically and verified on all `128` ladder roots (`ladder_T_e2_on_rl`).
**Does not show:**
- Bourbaki E8, `C4` and `dayVec` from `TheSquareOfTheCopies`.
- Reading B copy/kind names (`1..4`, `u, d, e, nu`) and the `256`-order invariance (proved in `P2`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheLadderOfFour

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8 pair8 pair_eq_pair8)
open Physics.Stack.TheLatchTurnsInFour (dayVec daySum daySum_eq_pair_dayVec)
open Physics.Tick.TheSquareOfTheCopies
  (C4 b0Vec b1Vec b2Vec b3Vec c4OrbitSize c4OrbitSizeFast c4OrbitSize_eq_fast
   f08 f18 f28 f38 pair8_b0_eq pair8_b1_eq pair8_b2_eq pair8_b3_eq)

set_option maxHeartbeats 4000000

/-! ## §1 Label-free classification via node-6 coefficient `v 5` -/

def isOddN6 (v : Vec8) : Bool := v 5 % 2 != 0
def isFwdLadder (v : Vec8) : Bool := v 5 == 1 || v 5 == -3
def isRevLadder (v : Vec8) : Bool := v 5 == -1 || v 5 == 3

def isFwdStepTuple (f0 f1 f2 f3 : ℤ) : Bool :=
  let d0 := f1 - f0
  let d1 := f2 - f1
  let d2 := f3 - f2
  let d3 := f0 - f3
  (d0 == 1 && d1 == 1 && d2 == 1 && d3 == -3) ||
  (d0 == -3 && d1 == 1 && d2 == 1 && d3 == 1) ||
  (d0 == 1 && d1 == -3 && d2 == 1 && d3 == 1) ||
  (d0 == 1 && d1 == 1 && d2 == -3 && d3 == 1)

def isRevStepTuple (f0 f1 f2 f3 : ℤ) : Bool :=
  let d0 := f1 - f0
  let d1 := f2 - f1
  let d2 := f3 - f2
  let d3 := f0 - f3
  (d0 == -1 && d1 == -1 && d2 == -1 && d3 == 3) ||
  (d0 == 3 && d1 == -1 && d2 == -1 && d3 == -1) ||
  (d0 == -1 && d1 == 3 && d2 == -1 && d3 == -1) ||
  (d0 == -1 && d1 == -1 && d2 == 3 && d3 == -1)

def is222Pattern (f0 f1 f2 f3 : ℤ) : Bool :=
  let d0 := f1 - f0
  let d1 := f2 - f1
  let d2 := f3 - f2
  let d3 := f0 - f3
  (d0 == 2 && d1 == 2 && d2 == -2 && d3 == -2) ||
  (d0 == -2 && d1 == 2 && d2 == 2 && d3 == -2) ||
  (d0 == -2 && d1 == -2 && d2 == 2 && d3 == 2) ||
  (d0 == 2 && d1 == -2 && d2 == -2 && d3 == 2)

def frameSum4 (f0 f1 f2 f3 : ℤ) : ℤ := f0 + f1 + f2 + f3
def frameE2 (f0 f1 f2 f3 : ℤ) : ℤ := f0 * f1 + f0 * f2 + f0 * f3 + f1 * f2 + f1 * f3 + f2 * f3

theorem odd_n6_counts :
    (rl.filter isOddN6).length = 128 ∧
    (rl.filter isFwdLadder).length = 64 ∧
    (rl.filter isRevLadder).length = 64 ∧
    (rl.filter fun v => decide (c4OrbitSize v = 4) && !isOddN6 v).length = 52 ∧
    (rl.filter fun v => decide (c4OrbitSize v = 4) && !isOddN6 v && decide (v 5 = 2 ∨ v 5 = -2)).length = 40 ∧
    (rl.filter fun v => decide (c4OrbitSize v = 4) && !isOddN6 v && decide (v 5 = -4 ∨ v 5 = 0 ∨ v 5 = 4)).length = 12 := by
  have hs : ∀ v, c4OrbitSize v = c4OrbitSizeFast v := c4OrbitSize_eq_fast
  simp only [hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## §2 Exact equivalence of step-1 ladder and odd `v 5` -/

private lemma fwd_check :
    rl.all (fun v => decide (isFwdLadder v = isFwdStepTuple (pair8 v b0Vec) (pair8 v b1Vec) (pair8 v b2Vec) (pair8 v b3Vec))) = true := by
  simp only [pair8_b0_eq, pair8_b1_eq, pair8_b2_eq, pair8_b3_eq]
  decide +kernel

private lemma rev_check :
    rl.all (fun v => decide (isRevLadder v = isRevStepTuple (pair8 v b0Vec) (pair8 v b1Vec) (pair8 v b2Vec) (pair8 v b3Vec))) = true := by
  simp only [pair8_b0_eq, pair8_b1_eq, pair8_b2_eq, pair8_b3_eq]
  decide +kernel

private lemma odd_check :
    rl.all (fun v => decide (isOddN6 v = (isFwdLadder v || isRevLadder v))) = true := by
  decide +kernel

theorem fwd_ladder_iff (v : Vec8) (hv : v ∈ rl) :
    isFwdLadder v = true ↔
    isFwdStepTuple (pair8 v b0Vec) (pair8 v b1Vec) (pair8 v b2Vec) (pair8 v b3Vec) = true := by
  have h := of_decide_eq_true (List.all_eq_true.mp fwd_check v hv)
  rw [h]

theorem rev_ladder_iff (v : Vec8) (hv : v ∈ rl) :
    isRevLadder v = true ↔
    isRevStepTuple (pair8 v b0Vec) (pair8 v b1Vec) (pair8 v b2Vec) (pair8 v b3Vec) = true := by
  have h := of_decide_eq_true (List.all_eq_true.mp rev_check v hv)
  rw [h]

theorem ladder_iff_odd_n6 (v : Vec8) (hv : v ∈ rl) :
    isOddN6 v = true ↔
    (isFwdStepTuple (pair8 v b0Vec) (pair8 v b1Vec) (pair8 v b2Vec) (pair8 v b3Vec) = true ∨
     isRevStepTuple (pair8 v b0Vec) (pair8 v b1Vec) (pair8 v b2Vec) (pair8 v b3Vec) = true) := by
  have h0 := of_decide_eq_true (List.all_eq_true.mp odd_check v hv)
  rw [h0, Bool.or_eq_true, fwd_ladder_iff v hv, rev_ladder_iff v hv]

/-! ## §3 Classification of the 52 non-ladder 4-orbit roots -/

private lemma other4_check :
    rl.all (fun v =>
      if c4OrbitSize v = 4 ∧ !isOddN6 v then
        let f0 := pair8 v b0Vec
        let f1 := pair8 v b1Vec
        let f2 := pair8 v b2Vec
        let f3 := pair8 v b3Vec
        if v 5 == 2 || v 5 == -2 then is222Pattern f0 f1 f2 f3
        else decide (frameSum4 f0 f1 f2 f3 = 0 ∧ (frameE2 f0 f1 f2 f3 = -6 ∨ frameE2 f0 f1 f2 f3 = -8))
      else true) = true := by
  have hs : ∀ v, c4OrbitSize v = c4OrbitSizeFast v := c4OrbitSize_eq_fast
  simp only [hs, pair8_b0_eq, pair8_b1_eq, pair8_b2_eq, pair8_b3_eq]
  decide +kernel

theorem non_ladder_4orbit_classification (v : Vec8) (hv : v ∈ rl)
    (horb : c4OrbitSize v = 4) (heven : isOddN6 v = false) :
    let f0 := pair8 v b0Vec
    let f1 := pair8 v b1Vec
    let f2 := pair8 v b2Vec
    let f3 := pair8 v b3Vec
    ((v 5 = 2 ∨ v 5 = -2) ∧ is222Pattern f0 f1 f2 f3 = true) ∨
    (frameSum4 f0 f1 f2 f3 = 0 ∧ (frameE2 f0 f1 f2 f3 = -6 ∨ frameE2 f0 f1 f2 f3 = -8)) := by
  have h := List.all_eq_true.mp other4_check v hv
  have hcond : c4OrbitSize v = 4 ∧ (!isOddN6 v) = true := ⟨horb, by simp [heven]⟩
  rw [if_pos hcond] at h
  by_cases h2 : (v 5 == 2 || v 5 == -2) = true
  · rw [if_pos h2] at h
    left
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    exact ⟨h2, h⟩
  · rw [if_neg h2] at h
    right
    exact of_decide_eq_true h

/-! ## §4 Exact orbit invariants `T` and `e2` on all ladder roots -/

def min4 (f0 f1 f2 f3 : ℤ) : ℤ := min (min f0 f1) (min f2 f3)

private lemma mod2_odd_e2 (m : ℤ) : (6 * m ^ 2 + 18 * m + 11) % 2 ≠ 0 := by
  have h : 6 * m ^ 2 + 18 * m + 11 = 2 * (3 * m ^ 2 + 9 * m + 5) + 1 := by ring
  rw [h]
  omega

theorem ladder_T_and_e2 (f0 f1 f2 f3 : ℤ)
    (h : isFwdStepTuple f0 f1 f2 f3 = true ∨ isRevStepTuple f0 f1 f2 f3 = true) :
    let m := min4 f0 f1 f2 f3
    frameSum4 f0 f1 f2 f3 = 4 * m + 6 ∧
    frameE2 f0 f1 f2 f3 = 6 * m ^ 2 + 18 * m + 11 ∧
    frameE2 f0 f1 f2 f3 % 2 ≠ 0 := by
  simp only [isFwdStepTuple, isRevStepTuple, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with
    (((⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) |
    (((⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩)
  · have hf1 : f1 = f0 + 1 := by omega
    have hf2 : f2 = f0 + 2 := by omega
    have hf3 : f3 = f0 + 3 := by omega
    subst hf1 hf2 hf3; dsimp only [min4, frameSum4, frameE2]
    rw [show min (min f0 (f0 + 1)) (min (f0 + 2) (f0 + 3)) = f0 by omega]
    have he2 : f0 * (f0 + 1) + f0 * (f0 + 2) + f0 * (f0 + 3) + (f0 + 1) * (f0 + 2) +
        (f0 + 1) * (f0 + 3) + (f0 + 2) * (f0 + 3) = 6 * f0 ^ 2 + 18 * f0 + 11 := by ring
    exact ⟨by ring, he2, by rw [he2]; exact mod2_odd_e2 _⟩
  · have hf1 : f1 = f0 - 3 := by omega
    have hf2 : f2 = f0 - 2 := by omega
    have hf3 : f3 = f0 - 1 := by omega
    subst hf1 hf2 hf3; dsimp only [min4, frameSum4, frameE2]
    rw [show min (min f0 (f0 - 3)) (min (f0 - 2) (f0 - 1)) = f0 - 3 by omega]
    have he2 : f0 * (f0 - 3) + f0 * (f0 - 2) + f0 * (f0 - 1) + (f0 - 3) * (f0 - 2) +
        (f0 - 3) * (f0 - 1) + (f0 - 2) * (f0 - 1) = 6 * (f0 - 3) ^ 2 + 18 * (f0 - 3) + 11 := by ring
    exact ⟨by ring, he2, by rw [he2]; exact mod2_odd_e2 _⟩
  · have hf1 : f1 = f0 + 1 := by omega
    have hf2 : f2 = f0 - 2 := by omega
    have hf3 : f3 = f0 - 1 := by omega
    subst hf1 hf2 hf3; dsimp only [min4, frameSum4, frameE2]
    rw [show min (min f0 (f0 + 1)) (min (f0 - 2) (f0 - 1)) = f0 - 2 by omega]
    have he2 : f0 * (f0 + 1) + f0 * (f0 - 2) + f0 * (f0 - 1) + (f0 + 1) * (f0 - 2) +
        (f0 + 1) * (f0 - 1) + (f0 - 2) * (f0 - 1) = 6 * (f0 - 2) ^ 2 + 18 * (f0 - 2) + 11 := by ring
    exact ⟨by ring, he2, by rw [he2]; exact mod2_odd_e2 _⟩
  · have hf1 : f1 = f0 + 1 := by omega
    have hf2 : f2 = f0 + 2 := by omega
    have hf3 : f3 = f0 - 1 := by omega
    subst hf1 hf2 hf3; dsimp only [min4, frameSum4, frameE2]
    rw [show min (min f0 (f0 + 1)) (min (f0 + 2) (f0 - 1)) = f0 - 1 by omega]
    have he2 : f0 * (f0 + 1) + f0 * (f0 + 2) + f0 * (f0 - 1) + (f0 + 1) * (f0 + 2) +
        (f0 + 1) * (f0 - 1) + (f0 + 2) * (f0 - 1) = 6 * (f0 - 1) ^ 2 + 18 * (f0 - 1) + 11 := by ring
    exact ⟨by ring, he2, by rw [he2]; exact mod2_odd_e2 _⟩
  · have hf1 : f1 = f0 - 1 := by omega
    have hf2 : f2 = f0 - 2 := by omega
    have hf3 : f3 = f0 - 3 := by omega
    subst hf1 hf2 hf3; dsimp only [min4, frameSum4, frameE2]
    rw [show min (min f0 (f0 - 1)) (min (f0 - 2) (f0 - 3)) = f0 - 3 by omega]
    have he2 : f0 * (f0 - 1) + f0 * (f0 - 2) + f0 * (f0 - 3) + (f0 - 1) * (f0 - 2) +
        (f0 - 1) * (f0 - 3) + (f0 - 2) * (f0 - 3) = 6 * (f0 - 3) ^ 2 + 18 * (f0 - 3) + 11 := by ring
    exact ⟨by ring, he2, by rw [he2]; exact mod2_odd_e2 _⟩
  · have hf1 : f1 = f0 + 3 := by omega
    have hf2 : f2 = f0 + 2 := by omega
    have hf3 : f3 = f0 + 1 := by omega
    subst hf1 hf2 hf3; dsimp only [min4, frameSum4, frameE2]
    rw [show min (min f0 (f0 + 3)) (min (f0 + 2) (f0 + 1)) = f0 by omega]
    have he2 : f0 * (f0 + 3) + f0 * (f0 + 2) + f0 * (f0 + 1) + (f0 + 3) * (f0 + 2) +
        (f0 + 3) * (f0 + 1) + (f0 + 2) * (f0 + 1) = 6 * f0 ^ 2 + 18 * f0 + 11 := by ring
    exact ⟨by ring, he2, by rw [he2]; exact mod2_odd_e2 _⟩
  · have hf1 : f1 = f0 - 1 := by omega
    have hf2 : f2 = f0 + 2 := by omega
    have hf3 : f3 = f0 + 1 := by omega
    subst hf1 hf2 hf3; dsimp only [min4, frameSum4, frameE2]
    rw [show min (min f0 (f0 - 1)) (min (f0 + 2) (f0 + 1)) = f0 - 1 by omega]
    have he2 : f0 * (f0 - 1) + f0 * (f0 + 2) + f0 * (f0 + 1) + (f0 - 1) * (f0 + 2) +
        (f0 - 1) * (f0 + 1) + (f0 + 2) * (f0 + 1) = 6 * (f0 - 1) ^ 2 + 18 * (f0 - 1) + 11 := by ring
    exact ⟨by ring, he2, by rw [he2]; exact mod2_odd_e2 _⟩
  · have hf1 : f1 = f0 - 1 := by omega
    have hf2 : f2 = f0 - 2 := by omega
    have hf3 : f3 = f0 + 1 := by omega
    subst hf1 hf2 hf3; dsimp only [min4, frameSum4, frameE2]
    rw [show min (min f0 (f0 - 1)) (min (f0 - 2) (f0 + 1)) = f0 - 2 by omega]
    have he2 : f0 * (f0 - 1) + f0 * (f0 - 2) + f0 * (f0 + 1) + (f0 - 1) * (f0 - 2) +
        (f0 - 1) * (f0 + 1) + (f0 - 2) * (f0 + 1) = 6 * (f0 - 2) ^ 2 + 18 * (f0 - 2) + 11 := by ring
    exact ⟨by ring, he2, by rw [he2]; exact mod2_odd_e2 _⟩

theorem ladder_T_e2_on_rl (v : Vec8) (hv : v ∈ rl) (hodd : isOddN6 v = true) :
    let f0 := pair8 v b0Vec
    let f1 := pair8 v b1Vec
    let f2 := pair8 v b2Vec
    let f3 := pair8 v b3Vec
    let m := min4 f0 f1 f2 f3
    frameSum4 f0 f1 f2 f3 = 4 * m + 6 ∧
    frameE2 f0 f1 f2 f3 = 6 * m ^ 2 + 18 * m + 11 ∧
    frameE2 f0 f1 f2 f3 % 2 ≠ 0 :=
  ladder_T_and_e2 _ _ _ _ ((ladder_iff_odd_n6 v hv).mp hodd)

end Physics.Tick.TheLadderOfFour
