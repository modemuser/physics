import Mathlib
import Physics.Particles.FourSeats
import Physics.Tick.TheSquareOfTheCopies

/-!
# The Joint (`TheJoint`)

**Records:** CRY-1523
**Shows:**
- §1 `jointCartan_eq_A3`: Gram matrix of `![node 6, node 7, -theta]` equals `CartanMatrix.A 3`.
- §2 `a3Roots_props`, `a3Roots_eq_carryTab`: the `12` roots of the joint `A3` are distinct, lie in `rl`, are closed under `{s_7, s_8, s_0}`, and equal the carrier roots in `FourSeats.carryTab`.
- §3 `weylA3_card_24`, `weylA3_closed`, `weylA3_acts_as_all_24_perms`, `weylA3_fixes_p1_to_p5`: `W(A3)` has exact size `24`, is closed under `{s_7, s_8, s_0}`, acts on the four copies `cp (lab i)` as all `24` permutations of `Fin 4`, and preserves `pair v (node k)` for all `v : Vec8` and `k < 5`.
**Does not show:**
- Bourbaki E8, `node 6`, `node 7`, `theta`, `FourSeats.carryTab`, and `Families.lab` / `cp`.
- Classification of the `6` order-`4` elements inside `W(A3)` (proved in `S4`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheJoint

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.Families (lab)
open Physics.Particles.ThreeAndFamilies (rl cp)
open Physics.Particles.ThreeAndTheFourth (carryTab)
open Physics.Tick.TickIsThreeClocks (theta)
open Physics.Stack.TheStoreysWeylGroups
  (Vec8 Mat8 mulVec8 mulVec8_eq mulMat8 mulMat8_eq sMat sMat_pair pair8 pair_eq_pair8 E8_eq_E8Tab E8Tab)
open Physics.Tick.TheSquareOfTheCopies (sThetaMat)

set_option maxHeartbeats 4000000

/-! ## §1 Cartan matrix of `{alpha_7, alpha_8, -theta}` -/

def jointSimple : Fin 3 → Vec8
  | 0 => node 6
  | 1 => node 7
  | 2 => -theta

theorem jointCartan_eq_A3 :
    (Matrix.of fun i j : Fin 3 => pair (jointSimple i) (jointSimple j)) = CartanMatrix.A 3 := by
  ext i j
  rw [Matrix.of_apply, pair_eq_pair8]
  fin_cases i <;> fin_cases j <;> decide

/-! ## §2 The 12 roots of `A3` equal the 12 carriers of `carryTab` -/

def a3RootsList : List Vec8 :=
  [ node 6, node 7, -theta,
    node 6 + node 7, node 7 - theta, node 6 + node 7 - theta,
    -(node 6), -(node 7), theta,
    -(node 6 + node 7), -(node 7 - theta), -(node 6 + node 7 - theta) ]

private def sThetaTab : Mat8 :=
  !![1, 0, 0, 0, 0, 0, 0, -2;
     0, 1, 0, 0, 0, 0, 0, -3;
     0, 0, 1, 0, 0, 0, 0, -4;
     0, 0, 0, 1, 0, 0, 0, -6;
     0, 0, 0, 0, 1, 0, 0, -5;
     0, 0, 0, 0, 0, 1, 0, -4;
     0, 0, 0, 0, 0, 0, 1, -3;
     0, 0, 0, 0, 0, 0, 0, -1]

private lemma sThetaTab_eq : sThetaMat = sThetaTab := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem a3Roots_props :
    a3RootsList.length = 12 ∧
    a3RootsList.Nodup ∧
    (a3RootsList.all fun r => decide (r ∈ rl)) = true ∧
    (a3RootsList.all fun r =>
      decide (mulVec8 (sMat 6) r ∈ a3RootsList) &&
      decide (mulVec8 (sMat 7) r ∈ a3RootsList) &&
      decide (mulVec8 sThetaMat r ∈ a3RootsList)) = true := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  rw [sThetaTab_eq]
  decide +kernel

theorem a3Roots_eq_carryTab :
    ∀ r : Vec8, r ∈ a3RootsList ↔ ∃ p ∈ carryTab, p.2.2 = r := by
  have h1 : (a3RootsList.all fun r => decide (∃ p ∈ carryTab, p.2.2 = r)) = true := by decide +kernel
  have h2 : (carryTab.all fun p => decide (p.2.2 ∈ a3RootsList)) = true := by decide +kernel
  intro r
  constructor
  · intro hr
    exact of_decide_eq_true (List.all_eq_true.mp h1 r hr)
  · rintro ⟨p, hp, rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp h2 p hp)

/-! ## §3 Explicit 24-element Weyl group `W(A3)` -/

def weylA3Entries : List (Mat8 × List (Fin 3)) :=
  [ (!![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1], []),
    (!![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, -1, 1; 0, 0, 0, 0, 0, 0, 0, 1], [0]),
    (!![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1, -1], [1]),
    (!![1, 0, 0, 0, 0, 0, 0, -2; 0, 1, 0, 0, 0, 0, 0, -3; 0, 0, 1, 0, 0, 0, 0, -4; 0, 0, 0, 1, 0, 0, 0, -6; 0, 0, 0, 0, 1, 0, 0, -5; 0, 0, 0, 0, 0, 1, 0, -4; 0, 0, 0, 0, 0, 0, 1, -3; 0, 0, 0, 0, 0, 0, 0, -1], [2]),
    (!![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, -1, 1; 0, 0, 0, 0, 0, 1, -1, 0], [1, 0]),
    (!![1, 0, 0, 0, 0, 0, 0, -2; 0, 1, 0, 0, 0, 0, 0, -3; 0, 0, 1, 0, 0, 0, 0, -4; 0, 0, 0, 1, 0, 0, 0, -6; 0, 0, 0, 0, 1, 0, 0, -5; 0, 0, 0, 0, 0, 1, 0, -4; 0, 0, 0, 0, 0, 1, -1, -2; 0, 0, 0, 0, 0, 0, 0, -1], [2, 0]),
    (!![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, 1, -1], [0, 1]),
    (!![1, 0, 0, 0, 0, 0, -2, 2; 0, 1, 0, 0, 0, 0, -3, 3; 0, 0, 1, 0, 0, 0, -4, 4; 0, 0, 0, 1, 0, 0, -6, 6; 0, 0, 0, 0, 1, 0, -5, 5; 0, 0, 0, 0, 0, 1, -4, 4; 0, 0, 0, 0, 0, 0, -2, 3; 0, 0, 0, 0, 0, 0, -1, 1], [2, 1]),
    (!![1, 0, 0, 0, 0, 0, 0, -2; 0, 1, 0, 0, 0, 0, 0, -3; 0, 0, 1, 0, 0, 0, 0, -4; 0, 0, 0, 1, 0, 0, 0, -6; 0, 0, 0, 0, 1, 0, 0, -5; 0, 0, 0, 0, 0, 1, 0, -4; 0, 0, 0, 0, 0, 0, 1, -3; 0, 0, 0, 0, 0, 0, 1, -2], [1, 2]),
    (!![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 1, -1, 0], [0, 1, 0]),
    (!![1, 0, 0, 0, 0, -2, 2, 0; 0, 1, 0, 0, 0, -3, 3, 0; 0, 0, 1, 0, 0, -4, 4, 0; 0, 0, 0, 1, 0, -6, 6, 0; 0, 0, 0, 0, 1, -5, 5, 0; 0, 0, 0, 0, 0, -3, 4, 0; 0, 0, 0, 0, 0, -2, 2, 1; 0, 0, 0, 0, 0, -1, 1, 0], [2, 1, 0]),
    (!![1, 0, 0, 0, 0, 0, 0, -2; 0, 1, 0, 0, 0, 0, 0, -3; 0, 0, 1, 0, 0, 0, 0, -4; 0, 0, 0, 1, 0, 0, 0, -6; 0, 0, 0, 0, 1, 0, 0, -5; 0, 0, 0, 0, 0, 1, 0, -4; 0, 0, 0, 0, 0, 1, -1, -2; 0, 0, 0, 0, 0, 1, -1, -1], [1, 2, 0]),
    (!![1, 0, 0, 0, 0, 0, -2, 2; 0, 1, 0, 0, 0, 0, -3, 3; 0, 0, 1, 0, 0, 0, -4, 4; 0, 0, 0, 1, 0, 0, -6, 6; 0, 0, 0, 0, 1, 0, -5, 5; 0, 0, 0, 0, 0, 1, -4, 4; 0, 0, 0, 0, 0, 1, -3, 2; 0, 0, 0, 0, 0, 0, -1, 1], [2, 0, 1]),
    (!![1, 0, 0, 0, 0, 0, -2, 2; 0, 1, 0, 0, 0, 0, -3, 3; 0, 0, 1, 0, 0, 0, -4, 4; 0, 0, 0, 1, 0, 0, -6, 6; 0, 0, 0, 0, 1, 0, -5, 5; 0, 0, 0, 0, 0, 1, -4, 4; 0, 0, 0, 0, 0, 0, -2, 3; 0, 0, 0, 0, 0, 0, -1, 2], [1, 2, 1]),
    (!![1, 0, 0, 0, 0, 0, 0, -2; 0, 1, 0, 0, 0, 0, 0, -3; 0, 0, 1, 0, 0, 0, 0, -4; 0, 0, 0, 1, 0, 0, 0, -6; 0, 0, 0, 0, 1, 0, 0, -5; 0, 0, 0, 0, 0, 1, 0, -4; 0, 0, 0, 0, 0, 1, 0, -3; 0, 0, 0, 0, 0, 0, 1, -2], [0, 1, 2]),
    (!![1, 0, 0, 0, 0, -2, 2, 0; 0, 1, 0, 0, 0, -3, 3, 0; 0, 0, 1, 0, 0, -4, 4, 0; 0, 0, 0, 1, 0, -6, 6, 0; 0, 0, 0, 0, 1, -5, 5, 0; 0, 0, 0, 0, 0, -3, 4, 0; 0, 0, 0, 0, 0, -2, 3, -1; 0, 0, 0, 0, 0, -1, 1, 0], [2, 0, 1, 0]),
    (!![1, 0, 0, 0, 0, -2, 2, 0; 0, 1, 0, 0, 0, -3, 3, 0; 0, 0, 1, 0, 0, -4, 4, 0; 0, 0, 0, 1, 0, -6, 6, 0; 0, 0, 0, 0, 1, -5, 5, 0; 0, 0, 0, 0, 0, -3, 4, 0; 0, 0, 0, 0, 0, -2, 2, 1; 0, 0, 0, 0, 0, -1, 1, 1], [1, 2, 1, 0]),
    (!![1, 0, 0, 0, 0, 0, 0, -2; 0, 1, 0, 0, 0, 0, 0, -3; 0, 0, 1, 0, 0, 0, 0, -4; 0, 0, 0, 1, 0, 0, 0, -6; 0, 0, 0, 0, 1, 0, 0, -5; 0, 0, 0, 0, 0, 1, 0, -4; 0, 0, 0, 0, 0, 1, 0, -3; 0, 0, 0, 0, 0, 1, -1, -1], [0, 1, 2, 0]),
    (!![1, 0, 0, 0, 0, 0, -2, 2; 0, 1, 0, 0, 0, 0, -3, 3; 0, 0, 1, 0, 0, 0, -4, 4; 0, 0, 0, 1, 0, 0, -6, 6; 0, 0, 0, 0, 1, 0, -5, 5; 0, 0, 0, 0, 0, 1, -4, 4; 0, 0, 0, 0, 0, 1, -3, 2; 0, 0, 0, 0, 0, 1, -2, 1], [1, 2, 0, 1]),
    (!![1, 0, 0, 0, 0, 0, -2, 2; 0, 1, 0, 0, 0, 0, -3, 3; 0, 0, 1, 0, 0, 0, -4, 4; 0, 0, 0, 1, 0, 0, -6, 6; 0, 0, 0, 0, 1, 0, -5, 5; 0, 0, 0, 0, 0, 1, -4, 4; 0, 0, 0, 0, 0, 1, -3, 3; 0, 0, 0, 0, 0, 0, -1, 2], [0, 1, 2, 1]),
    (!![1, 0, 0, 0, 0, -2, 2, 0; 0, 1, 0, 0, 0, -3, 3, 0; 0, 0, 1, 0, 0, -4, 4, 0; 0, 0, 0, 1, 0, -6, 6, 0; 0, 0, 0, 0, 1, -5, 5, 0; 0, 0, 0, 0, 0, -3, 4, 0; 0, 0, 0, 0, 0, -2, 3, -1; 0, 0, 0, 0, 0, -1, 2, -1], [1, 2, 0, 1, 0]),
    (!![1, 0, 0, 0, 0, -2, 2, 0; 0, 1, 0, 0, 0, -3, 3, 0; 0, 0, 1, 0, 0, -4, 4, 0; 0, 0, 0, 1, 0, -6, 6, 0; 0, 0, 0, 0, 1, -5, 5, 0; 0, 0, 0, 0, 0, -3, 4, 0; 0, 0, 0, 0, 0, -2, 3, 0; 0, 0, 0, 0, 0, -1, 1, 1], [0, 1, 2, 1, 0]),
    (!![1, 0, 0, 0, 0, 0, -2, 2; 0, 1, 0, 0, 0, 0, -3, 3; 0, 0, 1, 0, 0, 0, -4, 4; 0, 0, 0, 1, 0, 0, -6, 6; 0, 0, 0, 0, 1, 0, -5, 5; 0, 0, 0, 0, 0, 1, -4, 4; 0, 0, 0, 0, 0, 1, -3, 3; 0, 0, 0, 0, 0, 1, -2, 1], [0, 1, 2, 0, 1]),
    (!![1, 0, 0, 0, 0, -2, 2, 0; 0, 1, 0, 0, 0, -3, 3, 0; 0, 0, 1, 0, 0, -4, 4, 0; 0, 0, 0, 1, 0, -6, 6, 0; 0, 0, 0, 0, 1, -5, 5, 0; 0, 0, 0, 0, 0, -3, 4, 0; 0, 0, 0, 0, 0, -2, 3, 0; 0, 0, 0, 0, 0, -1, 2, -1], [0, 1, 2, 0, 1, 0]) ]

def weylA3List : List Mat8 := weylA3Entries.map Prod.fst

private def evalWordTab : List (Fin 3) → Mat8
  | [] => 1
  | 0 :: t => mulMat8 (sMat 6) (evalWordTab t)
  | 1 :: t => mulMat8 (sMat 7) (evalWordTab t)
  | 2 :: t => mulMat8 sThetaTab (evalWordTab t)

private def evalWord : List (Fin 3) → Mat8
  | [] => 1
  | 0 :: t => sMat 6 * evalWord t
  | 1 :: t => sMat 7 * evalWord t
  | 2 :: t => sThetaMat * evalWord t

private lemma evalWordTab_eq (w : List (Fin 3)) : evalWordTab w = evalWord w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    fin_cases a
    · simp only [evalWordTab, evalWord, ← mulMat8_eq, ih]
    · simp only [evalWordTab, evalWord, ← mulMat8_eq, ih]
    · simp only [evalWordTab, evalWord, ← mulMat8_eq, ih, sThetaTab_eq]

private lemma weylA3Entries_ok :
    (weylA3Entries.all fun p => decide (p.1 = evalWordTab p.2)) = true := by
  decide +kernel

theorem weylA3_card_24 : weylA3List.length = 24 ∧ weylA3List.Nodup := by
  refine ⟨by decide, by decide +kernel⟩

theorem weylA3_closed :
    (1 : Mat8) ∈ weylA3List ∧
    (weylA3List.all fun M =>
      decide (mulMat8 (sMat 6) M ∈ weylA3List) &&
      decide (mulMat8 (sMat 7) M ∈ weylA3List) &&
      decide (mulMat8 sThetaTab M ∈ weylA3List)) = true := by
  refine ⟨by decide, by decide +kernel⟩

private def copyImg (M : Mat8) (i : Fin 4) : ℕ :=
  let v := (cp (lab i)).head!
  let w := mulVec8 M v
  if w ∈ cp (lab 0) then 0
  else if w ∈ cp (lab 1) then 1
  else if w ∈ cp (lab 2) then 2
  else 3

private def copyPermTuple (M : Mat8) : List ℕ :=
  [copyImg M 0, copyImg M 1, copyImg M 2, copyImg M 3]

theorem weylA3_acts_as_all_24_perms :
    (weylA3List.all fun M =>
      (List.finRange 4).all fun i =>
        (cp (lab i)).all fun v =>
          decide (mulVec8 M v ∈ cp (lab ⟨copyImg M i, by dsimp [copyImg]; split_ifs <;> omega⟩))) = true ∧
    (weylA3List.map copyPermTuple).eraseDup.length = 24 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private lemma gens_fix_low_nodes (a : Fin 3) (k : Fin 8) (hk : k.1 < 5) :
    (match a with | 0 => sMat 6 | 1 => sMat 7 | 2 => sThetaMat) *ᵥ node k = node k := by
  fin_cases a <;> fin_cases k
  all_goals try (exfalso; dsimp at hk; omega)
  all_goals (try rw [sThetaTab_eq]; rw [mulVec8_eq]; decide)

private lemma sTheta_pair (u v : Vec8) : pair (sThetaMat *ᵥ u) (sThetaMat *ᵥ v) = pair u v := by
  have hT : sThetaMatᵀ * E8 * sThetaMat = E8 := by
    rw [sThetaTab_eq, E8_eq_E8Tab, mulMat8_eq, mulMat8_eq]
    decide
  have hcalc : (sThetaMat *ᵥ u) ⬝ᵥ (E8 *ᵥ (sThetaMat *ᵥ v)) = u ⬝ᵥ ((sThetaMatᵀ * E8 * sThetaMat) *ᵥ v) := by
    calc (sThetaMat *ᵥ u) ⬝ᵥ (E8 *ᵥ (sThetaMat *ᵥ v))
        = (u ᵥ* sThetaMatᵀ) ⬝ᵥ (E8 *ᵥ (sThetaMat *ᵥ v)) := by
            congr 1; ext j
            simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply, mul_comm]
      _ = u ⬝ᵥ (sThetaMatᵀ *ᵥ (E8 *ᵥ (sThetaMat *ᵥ v))) := by rw [← Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ ((sThetaMatᵀ * E8 * sThetaMat) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  simp only [pair]
  rw [hcalc, hT]

private lemma evalWord_fixes_low (w : List (Fin 3)) (v : Vec8) (k : Fin 8) (hk : k.1 < 5) :
    pair (evalWord w *ᵥ v) (node k) = pair v (node k) := by
  induction w with
  | nil => simp [evalWord]
  | cons a t ih =>
    have hgn := gens_fix_low_nodes a k hk
    fin_cases a
    · dsimp [evalWord] at *; rw [← Matrix.mulVec_mulVec]
      calc pair (sMat 6 *ᵥ (evalWord t *ᵥ v)) (node k)
          = pair (sMat 6 *ᵥ (evalWord t *ᵥ v)) (sMat 6 *ᵥ node k) := by rw [hgn]
        _ = pair (evalWord t *ᵥ v) (node k) := sMat_pair 6 _ _
        _ = pair v (node k) := ih
    · dsimp [evalWord] at *; rw [← Matrix.mulVec_mulVec]
      calc pair (sMat 7 *ᵥ (evalWord t *ᵥ v)) (node k)
          = pair (sMat 7 *ᵥ (evalWord t *ᵥ v)) (sMat 7 *ᵥ node k) := by rw [hgn]
        _ = pair (evalWord t *ᵥ v) (node k) := sMat_pair 7 _ _
        _ = pair v (node k) := ih
    · dsimp [evalWord] at *; rw [← Matrix.mulVec_mulVec]
      calc pair (sThetaMat *ᵥ (evalWord t *ᵥ v)) (node k)
          = pair (sThetaMat *ᵥ (evalWord t *ᵥ v)) (sThetaMat *ᵥ node k) := by rw [hgn]
        _ = pair (evalWord t *ᵥ v) (node k) := sTheta_pair _ _
        _ = pair v (node k) := ih

theorem weylA3_fixes_p1_to_p5 (M : Mat8) (hM : M ∈ weylA3List) (v : Vec8) (k : Fin 8) (hk : k.1 < 5) :
    pair (M *ᵥ v) (node k) = pair v (node k) := by
  rw [weylA3List, List.mem_map] at hM
  obtain ⟨⟨M', w⟩, hp, rfl⟩ := hM
  have h1 := of_decide_eq_true (List.all_eq_true.mp weylA3Entries_ok ⟨M', w⟩ hp)
  dsimp at h1
  rw [h1, evalWordTab_eq]
  exact evalWord_fixes_low w v k hk

end Physics.Tick.TheJoint
