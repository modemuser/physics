import Mathlib
import Physics.Particles.ThreeAndFamilies

/-!
# SevensTurnUniqueness

**Records:** CRY-1217
**Shows:**
- Proves the main results (eleven_blocks_sizes_and_closure, eleven_blocks_partition_rl, blockAnom_pos_eq, blockAnom_neg_eq, blockAnom_append, blockNet_append, chosenList_anom_eq, blockNet_neg) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.SevensTurnUniqueness

open Matrix Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)

set_option maxHeartbeats 8000000

abbrev Vec8 := Fin 8 → ℤ
abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ

def W7 : Mat8 := ![
  ![0, -1, 0, 1, -1, 0, 0, 2],
  ![0, -2, 1, 1, -1, 0, 0, 2],
  ![1, -2, 0, 2, -2, 0, 0, 3],
  ![0, -3, 1, 3, -3, 0, 0, 4],
  ![0, -2, 1, 2, -3, 1, 0, 3],
  ![0, -1, 1, 1, -2, 0, 1, 2],
  ![0, 0, 1, 0, -1, 0, 0, 2],
  ![0, 0, 0, 0, 0, 0, 0, 1]
]

def cA1 : Vec8 := ![-1, -1, -2, -2, -1, -1, -1, 0]
def cA2 : Vec8 := ![-1, -1, -1, -2, -2, -1, -1, -1]
def gamma : Vec8 := ![-1, -2, -2, -3, -2, -2, -1, -1]
def bA : Vec8 := ![-3, -6, -8, -15, -10, -6, -3, -1]

def mulVec8 (M : Mat8) (v : Vec8) : Vec8
  | r => M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2 + M r 3 * v 3 +
         M r 4 * v 4 + M r 5 * v 5 + M r 6 * v 6 + M r 7 * v 7

def pair8 (u v : Vec8) : ℤ :=
  let mv := mulVec8 E8 v
  u 0 * mv 0 + u 1 * mv 1 + u 2 * mv 2 + u 3 * mv 3 +
  u 4 * mv 4 + u 5 * mv 5 + u 6 * mv 6 + u 7 * mv 7

def reflVec8 (a v : Vec8) : Vec8 :=
  let k := pair8 v a
  fun i => v i - k * a i

def negVec8 (v : Vec8) : Vec8 := fun i => -v i

def xCol (r : Vec8) : ℤ := pair8 r cA1 + 2 * pair8 r cA2
def tWeak (r : Vec8) : ℤ := pair8 r gamma
def sixY (r : Vec8) : ℤ := pair8 r bA

def isCol3 (r : Vec8) : Bool :=
  let p := pair8 r cA1; let q := pair8 r cA2
  (p == -1 && q == 0) || (p == 1 && q == -1) || (p == 0 && q == 1)
def isCol3b (r : Vec8) : Bool :=
  let p := pair8 r cA1; let q := pair8 r cA2
  (p == 0 && q == -1) || (p == -1 && q == 1) || (p == 1 && q == 0)
def isCol1 (r : Vec8) : Bool := pair8 r cA1 == 0 && pair8 r cA2 == 0
def isWk2 (r : Vec8) : Bool := tWeak r == 1 || tWeak r == -1
def isWk1 (r : Vec8) : Bool := tWeak r == 0

def isQ    (r : Vec8) : Bool := isCol3 r  && isWk2 r && sixY r == 1
def isQbar (r : Vec8) : Bool := isCol3b r && isWk2 r && sixY r == -1
def isUc   (r : Vec8) : Bool := isCol3b r && isWk1 r && sixY r == -4
def isUbar (r : Vec8) : Bool := isCol3 r  && isWk1 r && sixY r == 4
def isDc   (r : Vec8) : Bool := isCol3b r && isWk1 r && sixY r == 2
def isDbar (r : Vec8) : Bool := isCol3 r  && isWk1 r && sixY r == -2
def isL    (r : Vec8) : Bool := isCol1 r  && isWk2 r && sixY r == -3
def isLbar (r : Vec8) : Bool := isCol1 r  && isWk2 r && sixY r == 3
def isEc   (r : Vec8) : Bool := isCol1 r  && isWk1 r && sixY r == 6
def isEbar (r : Vec8) : Bool := isCol1 r  && isWk1 r && sixY r == -6

def blkP0 : List Vec8 := [
  ![0, 0, 0, -1, 0, 0, 0, 0],
  ![0, -1, -1, -2, -1, 0, 0, 0],
  ![-1, -1, -2, -3, -2, -1, 0, 0]
]

def blkP1 : List Vec8 := [
  ![0, -1, -1, -1, -1, 0, 0, 0],
  ![-1, 0, -1, -1, -1, -1, 0, 0],
  ![1, 1, 2, 2, 2, 1, 0, 0]
]

def blkP2 : List Vec8 := [
  ![0, 0, -1, -1, 0, 0, 0, 0],
  ![-1, -1, -1, -2, -1, 0, 0, 0],
  ![0, 0, 0, -1, -1, 0, 0, 0],
  ![0, -1, -1, -2, -1, -1, 0, 0],
  ![-1, -2, -2, -4, -3, -2, -1, 0],
  ![-1, -1, -2, -3, -2, -1, -1, 0],
  ![0, 0, 0, 0, 1, 1, 1, 0],
  ![1, 1, 1, 1, 1, 1, 1, 0],
  ![-2, -3, -4, -6, -4, -3, -2, -1],
  ![-1, -2, -3, -5, -4, -3, -2, -1],
  ![-1, -2, -2, -4, -3, -2, -1, -1],
  ![-1, -1, -2, -3, -2, -1, -1, -1],
  ![0, 0, 0, 0, 1, 1, 1, 1],
  ![1, 1, 1, 1, 1, 1, 1, 1],
  ![1, 1, 2, 2, 2, 2, 2, 1],
  ![1, 2, 2, 3, 3, 3, 2, 1]
]

def blkP3 : List Vec8 := [
  ![0, -1, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 0],
  ![1, 0, 1, 1, 0, 0, 0, 0],
  ![0, 0, 1, 1, 1, 0, 0, 0],
  ![1, 1, 2, 2, 1, 0, 0, 0],
  ![-1, -1, -1, -1, -1, -1, 0, 0],
  ![0, 0, 0, 0, -1, -1, 0, 0],
  ![0, 0, 0, 1, 1, 1, 0, 0],
  ![0, 1, 1, 2, 2, 1, 0, 0],
  ![1, 1, 1, 2, 1, 1, 0, 0],
  ![1, 2, 2, 3, 2, 1, 0, 0],
  ![-1, -1, -2, -2, -2, -2, -1, 0],
  ![0, -1, -1, -1, -1, -1, -1, 0],
  ![0, 0, 0, 0, 0, -1, -1, 0],
  ![0, 1, 1, 2, 1, 1, 1, 0],
  ![1, 1, 2, 3, 2, 2, 1, 0],
  ![1, 2, 3, 4, 3, 2, 1, 0],
  ![-2, -2, -3, -4, -4, -3, -2, -1],
  ![-1, -2, -2, -3, -3, -2, -2, -1],
  ![-1, -1, -2, -2, -2, -2, -1, -1],
  ![-1, -1, -1, -2, -2, -2, -2, -1],
  ![0, -1, -1, -1, -1, -1, -1, -1],
  ![0, 0, 0, 0, 0, -1, -1, -1],
  ![0, 1, 1, 2, 1, 1, 1, 1],
  ![1, 1, 2, 3, 2, 2, 1, 1],
  ![1, 2, 2, 4, 3, 2, 2, 1],
  ![1, 2, 3, 4, 3, 2, 1, 1],
  ![2, 2, 3, 5, 4, 3, 2, 1],
  ![2, 3, 4, 6, 5, 3, 2, 1]
]

def blkP4 : List Vec8 := [
  ![-1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 1, 1, 1, 0, 0, 0, 0],
  ![-1, -1, -1, -1, -1, 0, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, 0],
  ![0, 1, 0, 1, 1, 0, 0, 0],
  ![1, 0, 1, 1, 1, 0, 0, 0],
  ![0, -1, -1, -1, -1, -1, 0, 0],
  ![0, 0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 1, 1, 1, 1, 0, 0],
  ![1, 1, 1, 2, 2, 1, 0, 0],
  ![1, 1, 2, 2, 1, 1, 0, 0],
  ![-1, -2, -2, -3, -3, -2, -1, 0],
  ![-1, -1, -2, -2, -2, -1, -1, 0],
  ![-1, -1, -1, -2, -2, -2, -1, 0],
  ![-1, 0, -1, -1, -1, -1, -1, 0],
  ![0, -1, 0, -1, -1, -1, -1, 0],
  ![0, 0, 0, 0, 0, 0, -1, 0],
  ![0, 0, 0, 1, 1, 1, 1, 0],
  ![0, 1, 1, 2, 2, 1, 1, 0],
  ![1, 1, 1, 2, 1, 1, 1, 0],
  ![1, 1, 2, 3, 3, 2, 1, 0],
  ![1, 2, 2, 3, 2, 1, 1, 0],
  ![2, 2, 3, 4, 3, 2, 1, 0],
  ![-2, -3, -4, -5, -4, -3, -2, -1],
  ![-2, -2, -3, -4, -3, -3, -2, -1],
  ![-1, -2, -3, -4, -4, -3, -2, -1],
  ![-1, -2, -2, -3, -3, -2, -1, -1],
  ![-1, -2, -2, -3, -2, -2, -2, -1],
  ![-1, -1, -2, -3, -3, -3, -2, -1],
  ![-1, -1, -2, -2, -2, -1, -1, -1],
  ![-1, -1, -1, -2, -2, -2, -1, -1],
  ![-1, 0, -1, -1, -1, -1, -1, -1],
  ![0, -1, -1, -2, -2, -2, -2, -1],
  ![0, -1, 0, -1, -1, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, -1, -1],
  ![0, 0, 0, 1, 1, 1, 1, 1],
  ![0, 1, 1, 2, 2, 1, 1, 1],
  ![1, 1, 1, 2, 1, 1, 1, 1],
  ![1, 1, 2, 3, 2, 2, 2, 1],
  ![1, 1, 2, 3, 3, 2, 1, 1],
  ![1, 2, 2, 3, 2, 1, 1, 1],
  ![1, 2, 2, 4, 3, 3, 2, 1],
  ![1, 2, 3, 4, 3, 2, 2, 1],
  ![1, 3, 3, 5, 4, 3, 2, 1],
  ![2, 2, 3, 4, 3, 2, 1, 1],
  ![2, 2, 4, 5, 4, 3, 2, 1],
  ![2, 3, 4, 6, 5, 4, 2, 1]
]

def blkS40 : List Vec8 := [
  ![-1, -1, -1, -1, 0, 0, 0, 0],
  ![1, 1, 1, 1, 0, 0, 0, 0],
  ![0, -1, 0, -1, -1, -1, 0, 0],
  ![0, 1, 0, 1, 1, 1, 0, 0],
  ![-1, -2, -2, -3, -2, -2, -1, 0],
  ![-1, -1, -2, -2, -1, -1, -1, 0],
  ![-1, -1, -1, -2, -2, -1, -1, 0],
  ![0, -1, -1, -2, -2, -2, -1, 0],
  ![0, 0, -1, -1, -1, -1, -1, 0],
  ![0, 0, 1, 1, 1, 1, 1, 0],
  ![0, 1, 1, 2, 2, 2, 1, 0],
  ![1, 1, 1, 2, 2, 1, 1, 0],
  ![1, 1, 2, 2, 1, 1, 1, 0],
  ![1, 2, 2, 3, 2, 2, 1, 0],
  ![-2, -3, -4, -6, -5, -4, -3, -2],
  ![-2, -3, -4, -6, -5, -4, -3, -1],
  ![-2, -3, -3, -5, -4, -3, -2, -1],
  ![-2, -2, -3, -4, -3, -2, -2, -1],
  ![-1, -2, -3, -4, -3, -3, -2, -1],
  ![-1, -2, -2, -4, -4, -3, -2, -1],
  ![-1, -2, -2, -3, -2, -2, -1, -1],
  ![-1, -1, -2, -3, -3, -2, -2, -1],
  ![-1, -1, -2, -2, -1, -1, -1, -1],
  ![-1, -1, -1, -2, -2, -1, -1, -1],
  ![0, -1, -1, -2, -2, -2, -1, -1],
  ![0, 0, -1, -1, -1, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 1, 1, 1, 1, 1, 1],
  ![0, 1, 1, 2, 2, 2, 1, 1],
  ![1, 1, 1, 2, 2, 1, 1, 1],
  ![1, 1, 2, 2, 1, 1, 1, 1],
  ![1, 1, 2, 3, 3, 2, 2, 1],
  ![1, 2, 2, 3, 2, 2, 1, 1],
  ![1, 2, 2, 4, 4, 3, 2, 1],
  ![1, 2, 3, 4, 3, 3, 2, 1],
  ![2, 2, 3, 4, 3, 2, 2, 1],
  ![2, 3, 3, 5, 4, 3, 2, 1],
  ![2, 3, 4, 6, 5, 4, 3, 1],
  ![2, 3, 4, 6, 5, 4, 3, 2]
]

def blkP : Fin 5 → List Vec8
  | 0 => blkP0
  | 1 => blkP1
  | 2 => blkP2
  | 3 => blkP3
  | 4 => blkP4

def blkM (k : Fin 5) : List Vec8 := (blkP k).map negVec8

def allElevenBlocks : List (List Vec8) :=
  [blkP0, blkM 0, blkP1, blkM 1, blkP2, blkM 2, blkP3, blkM 3, blkP4, blkM 4, blkS40]

def allRoots240 : List Vec8 := allElevenBlocks.flatten

def isClosedUnderGens (B : List Vec8) : Bool :=
  B.all fun r =>
    B.contains (mulVec8 W7 r) &&
    B.contains (reflVec8 cA1 r) &&
    B.contains (reflVec8 cA2 r) &&
    B.contains (reflVec8 gamma r)

theorem eleven_blocks_sizes_and_closure :
    allElevenBlocks.map List.length = [3, 3, 3, 3, 16, 16, 30, 30, 48, 48, 40] ∧
    allElevenBlocks.all isClosedUnderGens = true ∧
    blkS40.all (fun r => blkS40.contains (negVec8 r)) = true := by
  decide +kernel

theorem eleven_blocks_partition_rl :
    allRoots240.length = 240 ∧
    allRoots240.Nodup ∧
    allRoots240.all (fun r => rl.contains r) = true ∧
    rl.all (fun r => allRoots240.contains r) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def blockAnom (B : List Vec8) : Fin 6 → ℤ
  | 0 => (B.map fun r => (xCol r) ^ 3).sum
  | 1 => (B.map fun r => sixY r * (xCol r) ^ 2).sum
  | 2 => (B.map fun r => sixY r * (tWeak r) ^ 2).sum
  | 3 => (B.map fun r => (sixY r) ^ 3).sum
  | 4 => (B.map sixY).sum
  | 5 => (B.map fun r => (tWeak r) ^ 2).sum

def blockNet (B : List Vec8) : Fin 5 → ℤ
  | 0 => ((B.filter isQ).length : ℤ) - (B.filter isQbar).length
  | 1 => ((B.filter isUc).length : ℤ) - (B.filter isUbar).length
  | 2 => ((B.filter isDc).length : ℤ) - (B.filter isDbar).length
  | 3 => ((B.filter isL).length : ℤ) - (B.filter isLbar).length
  | 4 => ((B.filter isEc).length : ℤ) - (B.filter isEbar).length

def anomTable : Fin 5 → Fin 6 → ℤ
  | 0 => ![0, 0, 0, 648, 18, 0]
  | 1 => ![0, 0, 0, 0, 0, 0]
  | 2 => ![0, 108, 36, 1620, 72, 8]
  | 3 => ![0, -108, -36, -972, -90, 12]
  | 4 => ![0, -108, -36, -324, -72, 24]

theorem blockAnom_pos_eq :
    ∀ k : Fin 5, ∀ j : Fin 6, blockAnom (blkP k) j = anomTable k j := by
  decide +kernel

theorem blockAnom_neg_eq :
    ∀ k : Fin 5,
      (∀ j : Fin 5, blockAnom (blkM k) j.castSucc = -(blockAnom (blkP k) j.castSucc)) ∧
      blockAnom (blkM k) 5 = blockAnom (blkP k) 5 := by
  decide +kernel

def chosenList (s0 s1 s2 s3 s4 : ℤ) : List Vec8 :=
  (if s0 = 1 then blkP 0 else if s0 = -1 then blkM 0 else []) ++
  (if s1 = 1 then blkP 1 else if s1 = -1 then blkM 1 else []) ++
  (if s2 = 1 then blkP 2 else if s2 = -1 then blkM 2 else []) ++
  (if s3 = 1 then blkP 3 else if s3 = -1 then blkM 3 else []) ++
  (if s4 = 1 then blkP 4 else if s4 = -1 then blkM 4 else [])

lemma blockAnom_append (A B : List Vec8) :
    ∀ j : Fin 6, blockAnom (A ++ B) j = blockAnom A j + blockAnom B j := by
  intro j; fin_cases j <;> simp [blockAnom, List.map_append, List.sum_append]

lemma blockNet_append (A B : List Vec8) :
    ∀ j : Fin 5, blockNet (A ++ B) j = blockNet A j + blockNet B j := by
  intro j
  fin_cases j <;>
    (simp only [blockNet, List.filter_append, List.length_append, Nat.cast_add]; ring)

def signAnom (s : Fin 5 → ℤ) (j : Fin 6) : ℤ :=
  if j = 5 then
    ∑ k : Fin 5, (if s k = 0 then 0 else blockAnom (blkP k) 5)
  else
    ∑ k : Fin 5, s k * blockAnom (blkP k) j

theorem chosenList_anom_eq (s : Fin 5 → ℤ) (hs : ∀ k, s k = 1 ∨ s k = -1 ∨ s k = 0) (j : Fin 6) :
    blockAnom (chosenList (s 0) (s 1) (s 2) (s 3) (s 4)) j = signAnom s j := by
  have hpart : ∀ k : Fin 5,
      blockAnom (if s k = 1 then blkP k else if s k = -1 then blkM k else []) j =
        if j = 5 then (if s k = 0 then 0 else blockAnom (blkP k) 5) else s k * blockAnom (blkP k) j := by
    intro k
    rcases hs k with h1 | h2 | h0
    · simp only [h1, ↓reduceIte, one_ne_zero, one_mul]
      split_ifs with hj
      · simp [hj]
      · rfl
    · simp only [h2]
      norm_num
      have hneg := blockAnom_neg_eq k
      fin_cases j
      · simpa using hneg.1 0
      · simpa using hneg.1 1
      · simpa using hneg.1 2
      · simpa using hneg.1 3
      · simpa using hneg.1 4
      · simpa using hneg.2
    · simp only [h0]
      norm_num
      fin_cases j <;> simp [blockAnom]
  simp only [chosenList, blockAnom_append, signAnom, Fin.sum_univ_five]
  rw [hpart 0, hpart 1, hpart 2, hpart 3, hpart 4]
  by_cases hj : j = 5 <;> simp [hj]

theorem blockNet_neg (k : Fin 5) (j : Fin 5) :
    blockNet (blkM k) j = -blockNet (blkP k) j := by
  revert k j; decide +kernel

theorem chosenList_net_eq (s : Fin 5 → ℤ) (hs : ∀ k, s k = 1 ∨ s k = -1 ∨ s k = 0) (j : Fin 5) :
    blockNet (chosenList (s 0) (s 1) (s 2) (s 3) (s 4)) j = ∑ k : Fin 5, s k * blockNet (blkP k) j := by
  have hpart : ∀ k : Fin 5,
      blockNet (if s k = 1 then blkP k else if s k = -1 then blkM k else []) j = s k * blockNet (blkP k) j := by
    intro k
    rcases hs k with h1 | h2 | h0
    · simp [h1]
    · simp only [h2]; norm_num; exact blockNet_neg k j
    · simp only [h0]; norm_num; fin_cases j <;> simp [blockNet]
  simp only [chosenList, blockNet_append, Fin.sum_univ_five]
  rw [hpart 0, hpart 1, hpart 2, hpart 3, hpart 4]

def signVanishes6 (s0 s1 s2 s3 s4 : ℤ) : Bool :=
  let s : Fin 5 → ℤ := ![s0, s1, s2, s3, s4]
  let a0 := ∑ k : Fin 5, s k * anomTable k 0
  let a1 := ∑ k : Fin 5, s k * anomTable k 1
  let a2 := ∑ k : Fin 5, s k * anomTable k 2
  let a3 := ∑ k : Fin 5, s k * anomTable k 3
  let a4 := ∑ k : Fin 5, s k * anomTable k 4
  let a5 := ∑ k : Fin 5, if s k = 0 then 0 else anomTable k 5
  a0 == 0 && a1 == 0 && a2 == 0 && a3 == 0 && a4 == 0 && a5 % 4 == 0

theorem unique_three_generation_assignments :
    ∀ s0 ∈ [-1, 0, 1], ∀ s1 ∈ [-1, 0, 1], ∀ s2 ∈ [-1, 0, 1], ∀ s3 ∈ [-1, 0, 1], ∀ s4 ∈ [-1, 0, 1],
      signVanishes6 s0 s1 s2 s3 s4 = true →
      ((s0 = 0 ∧ s2 = 0 ∧ s3 = 0 ∧ s4 = 0) ∨
       (s0 = 1 ∧ s2 = 0 ∧ s3 = 1 ∧ s4 = -1) ∨
       (s0 = -1 ∧ s2 = 0 ∧ s3 = -1 ∧ s4 = 1)) := by
  decide +kernel

theorem three_gen_net_eq_unique :
    blockNet (chosenList 1 0 0 1 (-1)) = ![18, 9, 9, 6, 3] ∧
    blockNet (chosenList (-1) 0 0 (-1) 1) = ![-18, -9, -9, -6, -3] ∧
    (∀ s1 ∈ [-1, 0, 1], blockNet (chosenList 1 s1 0 1 (-1)) = ![18, 9, 9, 6, 3]) ∧
    (∀ s1 ∈ [-1, 0, 1], blockNet (chosenList (-1) s1 0 (-1) 1) = ![-18, -9, -9, -6, -3]) := by
  decide +kernel

#print axioms eleven_blocks_sizes_and_closure
#print axioms eleven_blocks_partition_rl
#print axioms blockAnom_pos_eq
#print axioms blockAnom_neg_eq
#print axioms chosenList_anom_eq
#print axioms chosenList_net_eq
#print axioms unique_three_generation_assignments
#print axioms three_gen_net_eq_unique

end Physics.Particles.SevensTurnUniqueness
