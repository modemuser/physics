import Physics.Particles.ThreeAndTheFourth

/-!
# The two fives, the 240 as one pair of places each

**Records:** CRY-219
**Shows:**
- Shown (finite checks over the 240 certified roots and the 240 pairs; `decide +kernel`; no `sorry`, no new axiom, no `native_decide`).**
- `wires_add_to_nought`; `forces_are_differences`, `room_is_differences`: the forces' wires are five vectors adding to nought whose differences (times 5) are exactly the roots of storey 4 (the forces' 20), and the same for the room's wires and the roots orthogonal to nodes 1 to 4.
- The address.** `pairsAll` lists the 240 pairs of labels: the 20 with the forces' side a difference and the room's nought, the 20 the other way, and four sets of 50 (the forces' label a set of 2, 4, 3, 1 places with the room's a set of 1, 2, 4, 3 places). `pairs_card`: they are 240 and all different.
- The hub (`hub_identity`).** On every vector, `25 * hubLevel v = 2 (x0 + x1 + x2) - 3 (x3 + x4) + 6 (y0 + y1 + y2 + y3) - 24 y4`, where `x_i`, `y_j` are the scaled pairings with the forces' and the room's wires.
- Against the census.**
**Does not show:**
- E8 and its node order. *Colour* is the pairing with the roots of nodes 1 and 3 and *weak* the pairing with the root of node 2 (the model's reading, status "our reading"); *hypercharge* is `ChargeAbove.hypAVec` (six times it; reading A, put in).
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Particles.TwoFives

open Matrix Physics.E8.Storeys Physics.E8.Ground
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.Families (Trip trip Copy lab eight mem_rl)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Particles.ThreeAndTheFourth (nodeOne nodeTwo nodeThree)
open Physics.Tick.HubArms (hubLevel)

/-! ## 1. The ten wires (times 5) -/

/-- The forces' five wires, times 5 (node coefficients). Slots 0, 1, 2 colour; 3, 4 weak (put in). -/
def Fw : List V :=
  [![4, 1, 3, 2, 0, 0, 0, 0], ![-1, 1, 3, 2, 0, 0, 0, 0], ![-1, 1, -2, 2, 0, 0, 0, 0],
   ![-1, 1, -2, -3, 0, 0, 0, 0], ![-1, -4, -2, -3, 0, 0, 0, 0]]

/-- The room's five wires, times 5 (node coefficients), places 0 to 4 (numbering put in). -/
def Rw : List V :=
  [![2, 3, 4, 6, 5, 0, 0, 0], ![2, 3, 4, 6, 5, 5, 0, 0], ![2, 3, 4, 6, 5, 5, 5, 0],
   ![2, 3, 4, 6, 5, 5, 5, 5], ![-8, -12, -16, -24, -20, -15, -10, -5]]

/-- The five pairings of a root with the forces' wires, times 5. -/
def fvec (v : V) : List ℤ := Fw.map (pairD v)
/-- The five pairings of a root with the room's wires, times 5. -/
def rvec (v : V) : List ℤ := Rw.map (pairD v)
/-- The address of a root: the forces' label and the room's label, as scaled pairings. -/
def addr (v : V) : List ℤ × List ℤ := (fvec v, rvec v)

/-- The 20 differences of two wires of a five, as vectors. -/
def diffsOf (W : List V) : List V :=
  W.flatMap fun a => W.filterMap fun b => if a = b then none else some (a - b)

/-- Each five of wires adds to nought. -/
theorem wires_add_to_nought :
    (∀ i : Fin 8, (Fw.map fun w => w i).sum = 0) ∧ (∀ i : Fin 8, (Rw.map fun w => w i).sum = 0) := by
  decide +kernel

/-- The roots of storey 4 are the forces' 20: five times each is a difference of two forces' wires. -/
theorem forces_are_differences : ∀ v ∈ rl,
    ((v 4 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0) ↔ (5 : ℤ) • v ∈ diffsOf Fw) := by
  decide +kernel

/-- The room (the roots pairing to nought with nodes 1 to 4) is the differences of two of the room's wires,
divided by 5. -/
theorem room_is_differences : ∀ v ∈ rl,
    ((pairD v ![1, 0, 0, 0, 0, 0, 0, 0] = 0 ∧ pairD v ![0, 1, 0, 0, 0, 0, 0, 0] = 0 ∧
        pairD v ![0, 0, 1, 0, 0, 0, 0, 0] = 0 ∧ pairD v ![0, 0, 0, 1, 0, 0, 0, 0] = 0) ↔
      (5 : ℤ) • v ∈ diffsOf Rw) := by
  decide +kernel

theorem diffs_card : (diffsOf Fw).length = 20 ∧ (diffsOf Rw).length = 20 := by decide +kernel

/-! ## 2. The address is one to one onto the 240 pairs of labels -/

def idx5 : List ℕ := [0, 1, 2, 3, 4]

/-- The label of a set `S` of places: `5 * 1_S - |S|` (the scaled pairings). -/
def setVec (S : List ℕ) : List ℤ :=
  idx5.map fun i => if i ∈ S then 5 - (S.length : ℤ) else -(S.length : ℤ)

/-- The label of the difference of place `a` and place `b`: `5 (e_a - e_b)`. -/
def diffVec (a b : ℕ) : List ℤ := idx5.map fun i => if i = a then 5 else if i = b then -5 else 0

/-- The label nought. -/
def zeroVec : List ℤ := [0, 0, 0, 0, 0]

def negV (l : List ℤ) : List ℤ := l.map fun x => -x

/-- The sets of `k` places among five. -/
def subsets (k : ℕ) : List (List ℕ) := (idx5.sublists).filter fun S => S.length = k

/-- The 20 differences. -/
def diffsAll : List (List ℤ) :=
  idx5.flatMap fun a => (idx5.filter fun b => b ≠ a).map fun b => diffVec a b

/-- A cell: a set of `kf` forces' places with a set of `kr` room places. -/
def cellPairs (kf kr : ℕ) : List (List ℤ × List ℤ) :=
  (subsets kf).flatMap fun a => (subsets kr).map fun b => (setVec a, setVec b)

/-- **The 240 pairs of labels:** 20 differences with nought on the room's side, 20 the other way, and
four sets of 50: (2 forces' places, 1 room place), (4, 2), (3, 4), (1, 3). -/
def pairsAll : List (List ℤ × List ℤ) :=
  diffsAll.map (fun d => (d, zeroVec)) ++ diffsAll.map (fun d => (zeroVec, d)) ++
    cellPairs 2 1 ++ cellPairs 4 2 ++ cellPairs 3 4 ++ cellPairs 1 3

theorem pairs_card : pairsAll.length = 240 ∧ pairsAll.Nodup ∧
    (cellPairs 2 1).length = 50 ∧ (cellPairs 4 2).length = 50 ∧ (cellPairs 3 4).length = 50 ∧
    (cellPairs 1 3).length = 50 := by
  decide +kernel

/-- The addresses of the 240 roots, in the order of `rl`, written out in eight pieces of 30 (computed in
Lean by `rl.map addr`, printed and pasted; `addr_table` has the kernel check it). -/
def addrTab1 : List (List ℤ × List ℤ) :=
  [
  ([0, 0, 0, 0, 0], [0, 0, -5, 5, 0]), ([0, 0, 0, 0, 0], [0, -5, 5, 0, 0]), ([0, 0, 0, 0, 0], [-5, 5, 0, 0, 0]),
  ([-2, -2, -2, 3, 3], [4, -1, -1, -1, -1]), ([0, 0, 5, -5, 0], [0, 0, 0, 0, 0]), ([0, 5, -5, 0, 0], [0, 0, 0, 0, 0]),
  ([0, 0, 0, 5, -5], [0, 0, 0, 0, 0]), ([5, -5, 0, 0, 0], [0, 0, 0, 0, 0]), ([0, 0, 0, 0, 0], [0, -5, 0, 5, 0]),
  ([0, 0, 0, 0, 0], [-5, 0, 5, 0, 0]), ([-2, -2, -2, 3, 3], [-1, 4, -1, -1, -1]), ([-2, -2, 3, -2, 3], [4, -1, -1, -1, -1]),
  ([0, 5, 0, -5, 0], [0, 0, 0, 0, 0]), ([0, 0, 5, 0, -5], [0, 0, 0, 0, 0]), ([5, 0, -5, 0, 0], [0, 0, 0, 0, 0]),
  ([0, 0, 0, 0, 0], [-5, 0, 0, 5, 0]), ([-2, -2, -2, 3, 3], [-1, -1, 4, -1, -1]), ([-2, -2, 3, -2, 3], [-1, 4, -1, -1, -1]),
  ([-2, 3, -2, -2, 3], [4, -1, -1, -1, -1]), ([-2, -2, 3, 3, -2], [4, -1, -1, -1, -1]), ([0, 5, 0, 0, -5], [0, 0, 0, 0, 0]),
  ([5, 0, 0, -5, 0], [0, 0, 0, 0, 0]), ([-2, -2, -2, 3, 3], [-1, -1, -1, 4, -1]), ([-2, -2, 3, -2, 3], [-1, -1, 4, -1, -1]),
  ([-2, 3, -2, -2, 3], [-1, 4, -1, -1, -1]), ([-2, -2, 3, 3, -2], [-1, 4, -1, -1, -1]), ([-2, 3, -2, 3, -2], [4, -1, -1, -1, -1]),
  ([3, -2, -2, -2, 3], [4, -1, -1, -1, -1]), ([5, 0, 0, 0, -5], [0, 0, 0, 0, 0]), ([-2, -2, 3, -2, 3], [-1, -1, -1, 4, -1])]

def addrTab2 : List (List ℤ × List ℤ) :=
  [
  ([-2, 3, -2, -2, 3], [-1, -1, 4, -1, -1]), ([-2, -2, 3, 3, -2], [-1, -1, 4, -1, -1]), ([-2, 3, -2, 3, -2], [-1, 4, -1, -1, -1]),
  ([-2, 3, 3, -2, -2], [4, -1, -1, -1, -1]), ([3, -2, -2, -2, 3], [-1, 4, -1, -1, -1]), ([3, -2, -2, 3, -2], [4, -1, -1, -1, -1]),
  ([-2, 3, -2, -2, 3], [-1, -1, -1, 4, -1]), ([-2, -2, 3, 3, -2], [-1, -1, -1, 4, -1]), ([-2, 3, -2, 3, -2], [-1, -1, 4, -1, -1]),
  ([-2, 3, 3, -2, -2], [-1, 4, -1, -1, -1]), ([3, -2, -2, -2, 3], [-1, -1, 4, -1, -1]), ([3, -2, -2, 3, -2], [-1, 4, -1, -1, -1]),
  ([3, -2, 3, -2, -2], [4, -1, -1, -1, -1]), ([-2, 3, -2, 3, -2], [-1, -1, -1, 4, -1]), ([-2, 3, 3, -2, -2], [-1, -1, 4, -1, -1]),
  ([-4, 1, 1, 1, 1], [3, 3, -2, -2, -2]), ([3, -2, -2, -2, 3], [-1, -1, -1, 4, -1]), ([3, -2, -2, 3, -2], [-1, -1, 4, -1, -1]),
  ([3, -2, 3, -2, -2], [-1, 4, -1, -1, -1]), ([3, 3, -2, -2, -2], [4, -1, -1, -1, -1]), ([-2, 3, 3, -2, -2], [-1, -1, -1, 4, -1]),
  ([-4, 1, 1, 1, 1], [3, -2, 3, -2, -2]), ([3, -2, -2, 3, -2], [-1, -1, -1, 4, -1]), ([3, -2, 3, -2, -2], [-1, -1, 4, -1, -1]),
  ([1, -4, 1, 1, 1], [3, 3, -2, -2, -2]), ([3, 3, -2, -2, -2], [-1, 4, -1, -1, -1]), ([-4, 1, 1, 1, 1], [3, -2, -2, 3, -2]),
  ([-4, 1, 1, 1, 1], [-2, 3, 3, -2, -2]), ([3, -2, 3, -2, -2], [-1, -1, -1, 4, -1]), ([1, -4, 1, 1, 1], [3, -2, 3, -2, -2])]

def addrTab3 : List (List ℤ × List ℤ) :=
  [
  ([3, 3, -2, -2, -2], [-1, -1, 4, -1, -1]), ([1, 1, -4, 1, 1], [3, 3, -2, -2, -2]), ([-4, 1, 1, 1, 1], [-2, 3, -2, 3, -2]),
  ([1, -4, 1, 1, 1], [3, -2, -2, 3, -2]), ([1, -4, 1, 1, 1], [-2, 3, 3, -2, -2]), ([3, 3, -2, -2, -2], [-1, -1, -1, 4, -1]),
  ([1, 1, -4, 1, 1], [3, -2, 3, -2, -2]), ([1, 1, 1, -4, 1], [3, 3, -2, -2, -2]), ([-4, 1, 1, 1, 1], [-2, -2, 3, 3, -2]),
  ([1, -4, 1, 1, 1], [-2, 3, -2, 3, -2]), ([1, 1, -4, 1, 1], [3, -2, -2, 3, -2]), ([1, 1, -4, 1, 1], [-2, 3, 3, -2, -2]),
  ([1, 1, 1, -4, 1], [3, -2, 3, -2, -2]), ([1, 1, 1, 1, -4], [3, 3, -2, -2, -2]), ([1, -4, 1, 1, 1], [-2, -2, 3, 3, -2]),
  ([1, 1, -4, 1, 1], [-2, 3, -2, 3, -2]), ([1, 1, 1, -4, 1], [3, -2, -2, 3, -2]), ([1, 1, 1, -4, 1], [-2, 3, 3, -2, -2]),
  ([1, 1, 1, 1, -4], [3, -2, 3, -2, -2]), ([1, 1, -4, 1, 1], [-2, -2, 3, 3, -2]), ([1, 1, 1, -4, 1], [-2, 3, -2, 3, -2]),
  ([-1, -1, -1, -1, 4], [2, 2, 2, -3, -3]), ([1, 1, 1, 1, -4], [3, -2, -2, 3, -2]), ([1, 1, 1, 1, -4], [-2, 3, 3, -2, -2]),
  ([1, 1, 1, -4, 1], [-2, -2, 3, 3, -2]), ([-1, -1, -1, -1, 4], [2, 2, -3, 2, -3]), ([1, 1, 1, 1, -4], [-2, 3, -2, 3, -2]),
  ([-1, -1, -1, 4, -1], [2, 2, 2, -3, -3]), ([-1, -1, -1, -1, 4], [2, -3, 2, 2, -3]), ([1, 1, 1, 1, -4], [-2, -2, 3, 3, -2])]

def addrTab4 : List (List ℤ × List ℤ) :=
  [
  ([-1, -1, -1, 4, -1], [2, 2, -3, 2, -3]), ([-1, -1, 4, -1, -1], [2, 2, 2, -3, -3]), ([-1, -1, -1, -1, 4], [-3, 2, 2, 2, -3]),
  ([-1, -1, -1, 4, -1], [2, -3, 2, 2, -3]), ([-1, -1, 4, -1, -1], [2, 2, -3, 2, -3]), ([-1, 4, -1, -1, -1], [2, 2, 2, -3, -3]),
  ([-1, -1, -1, 4, -1], [-3, 2, 2, 2, -3]), ([-1, -1, 4, -1, -1], [2, -3, 2, 2, -3]), ([-1, 4, -1, -1, -1], [2, 2, -3, 2, -3]),
  ([4, -1, -1, -1, -1], [2, 2, 2, -3, -3]), ([-1, -1, 4, -1, -1], [-3, 2, 2, 2, -3]), ([-1, 4, -1, -1, -1], [2, -3, 2, 2, -3]),
  ([4, -1, -1, -1, -1], [2, 2, -3, 2, -3]), ([-3, -3, 2, 2, 2], [1, 1, 1, 1, -4]), ([-1, 4, -1, -1, -1], [-3, 2, 2, 2, -3]),
  ([4, -1, -1, -1, -1], [2, -3, 2, 2, -3]), ([-3, 2, -3, 2, 2], [1, 1, 1, 1, -4]), ([4, -1, -1, -1, -1], [-3, 2, 2, 2, -3]),
  ([-3, 2, 2, -3, 2], [1, 1, 1, 1, -4]), ([2, -3, -3, 2, 2], [1, 1, 1, 1, -4]), ([-3, 2, 2, 2, -3], [1, 1, 1, 1, -4]),
  ([2, -3, 2, -3, 2], [1, 1, 1, 1, -4]), ([2, 2, -3, -3, 2], [1, 1, 1, 1, -4]), ([2, -3, 2, 2, -3], [1, 1, 1, 1, -4]),
  ([2, 2, -3, 2, -3], [1, 1, 1, 1, -4]), ([2, 2, 2, -3, -3], [1, 1, 1, 1, -4]), ([0, 0, 0, 0, 0], [5, 0, 0, 0, -5]),
  ([0, 0, 0, 0, 0], [0, 5, 0, 0, -5]), ([0, 0, 0, 0, 0], [0, 0, 5, 0, -5]), ([0, 0, 0, 0, 0], [0, 0, 0, 5, -5])]

def addrTab5 : List (List ℤ × List ℤ) :=
  [
  ([0, 0, 0, 0, 0], [0, 0, 5, -5, 0]), ([0, 0, 0, 0, 0], [0, 5, -5, 0, 0]), ([0, 0, 0, 0, 0], [5, -5, 0, 0, 0]),
  ([2, 2, 2, -3, -3], [-4, 1, 1, 1, 1]), ([0, 0, -5, 5, 0], [0, 0, 0, 0, 0]), ([0, -5, 5, 0, 0], [0, 0, 0, 0, 0]),
  ([0, 0, 0, -5, 5], [0, 0, 0, 0, 0]), ([-5, 5, 0, 0, 0], [0, 0, 0, 0, 0]), ([0, 0, 0, 0, 0], [0, 5, 0, -5, 0]),
  ([0, 0, 0, 0, 0], [5, 0, -5, 0, 0]), ([2, 2, 2, -3, -3], [1, -4, 1, 1, 1]), ([2, 2, -3, 2, -3], [-4, 1, 1, 1, 1]),
  ([0, -5, 0, 5, 0], [0, 0, 0, 0, 0]), ([0, 0, -5, 0, 5], [0, 0, 0, 0, 0]), ([-5, 0, 5, 0, 0], [0, 0, 0, 0, 0]),
  ([0, 0, 0, 0, 0], [5, 0, 0, -5, 0]), ([2, 2, 2, -3, -3], [1, 1, -4, 1, 1]), ([2, 2, -3, 2, -3], [1, -4, 1, 1, 1]),
  ([2, -3, 2, 2, -3], [-4, 1, 1, 1, 1]), ([2, 2, -3, -3, 2], [-4, 1, 1, 1, 1]), ([0, -5, 0, 0, 5], [0, 0, 0, 0, 0]),
  ([-5, 0, 0, 5, 0], [0, 0, 0, 0, 0]), ([2, 2, 2, -3, -3], [1, 1, 1, -4, 1]), ([2, 2, -3, 2, -3], [1, 1, -4, 1, 1]),
  ([2, -3, 2, 2, -3], [1, -4, 1, 1, 1]), ([2, 2, -3, -3, 2], [1, -4, 1, 1, 1]), ([2, -3, 2, -3, 2], [-4, 1, 1, 1, 1]),
  ([-3, 2, 2, 2, -3], [-4, 1, 1, 1, 1]), ([-5, 0, 0, 0, 5], [0, 0, 0, 0, 0]), ([2, 2, -3, 2, -3], [1, 1, 1, -4, 1])]

def addrTab6 : List (List ℤ × List ℤ) :=
  [
  ([2, -3, 2, 2, -3], [1, 1, -4, 1, 1]), ([2, 2, -3, -3, 2], [1, 1, -4, 1, 1]), ([2, -3, 2, -3, 2], [1, -4, 1, 1, 1]),
  ([2, -3, -3, 2, 2], [-4, 1, 1, 1, 1]), ([-3, 2, 2, 2, -3], [1, -4, 1, 1, 1]), ([-3, 2, 2, -3, 2], [-4, 1, 1, 1, 1]),
  ([2, -3, 2, 2, -3], [1, 1, 1, -4, 1]), ([2, 2, -3, -3, 2], [1, 1, 1, -4, 1]), ([2, -3, 2, -3, 2], [1, 1, -4, 1, 1]),
  ([2, -3, -3, 2, 2], [1, -4, 1, 1, 1]), ([-3, 2, 2, 2, -3], [1, 1, -4, 1, 1]), ([-3, 2, 2, -3, 2], [1, -4, 1, 1, 1]),
  ([-3, 2, -3, 2, 2], [-4, 1, 1, 1, 1]), ([2, -3, 2, -3, 2], [1, 1, 1, -4, 1]), ([2, -3, -3, 2, 2], [1, 1, -4, 1, 1]),
  ([4, -1, -1, -1, -1], [-3, -3, 2, 2, 2]), ([-3, 2, 2, 2, -3], [1, 1, 1, -4, 1]), ([-3, 2, 2, -3, 2], [1, 1, -4, 1, 1]),
  ([-3, 2, -3, 2, 2], [1, -4, 1, 1, 1]), ([-3, -3, 2, 2, 2], [-4, 1, 1, 1, 1]), ([2, -3, -3, 2, 2], [1, 1, 1, -4, 1]),
  ([4, -1, -1, -1, -1], [-3, 2, -3, 2, 2]), ([-3, 2, 2, -3, 2], [1, 1, 1, -4, 1]), ([-3, 2, -3, 2, 2], [1, 1, -4, 1, 1]),
  ([-1, 4, -1, -1, -1], [-3, -3, 2, 2, 2]), ([-3, -3, 2, 2, 2], [1, -4, 1, 1, 1]), ([4, -1, -1, -1, -1], [-3, 2, 2, -3, 2]),
  ([4, -1, -1, -1, -1], [2, -3, -3, 2, 2]), ([-3, 2, -3, 2, 2], [1, 1, 1, -4, 1]), ([-1, 4, -1, -1, -1], [-3, 2, -3, 2, 2])]

def addrTab7 : List (List ℤ × List ℤ) :=
  [
  ([-3, -3, 2, 2, 2], [1, 1, -4, 1, 1]), ([-1, -1, 4, -1, -1], [-3, -3, 2, 2, 2]), ([4, -1, -1, -1, -1], [2, -3, 2, -3, 2]),
  ([-1, 4, -1, -1, -1], [-3, 2, 2, -3, 2]), ([-1, 4, -1, -1, -1], [2, -3, -3, 2, 2]), ([-3, -3, 2, 2, 2], [1, 1, 1, -4, 1]),
  ([-1, -1, 4, -1, -1], [-3, 2, -3, 2, 2]), ([-1, -1, -1, 4, -1], [-3, -3, 2, 2, 2]), ([4, -1, -1, -1, -1], [2, 2, -3, -3, 2]),
  ([-1, 4, -1, -1, -1], [2, -3, 2, -3, 2]), ([-1, -1, 4, -1, -1], [-3, 2, 2, -3, 2]), ([-1, -1, 4, -1, -1], [2, -3, -3, 2, 2]),
  ([-1, -1, -1, 4, -1], [-3, 2, -3, 2, 2]), ([-1, -1, -1, -1, 4], [-3, -3, 2, 2, 2]), ([-1, 4, -1, -1, -1], [2, 2, -3, -3, 2]),
  ([-1, -1, 4, -1, -1], [2, -3, 2, -3, 2]), ([-1, -1, -1, 4, -1], [-3, 2, 2, -3, 2]), ([-1, -1, -1, 4, -1], [2, -3, -3, 2, 2]),
  ([-1, -1, -1, -1, 4], [-3, 2, -3, 2, 2]), ([-1, -1, 4, -1, -1], [2, 2, -3, -3, 2]), ([-1, -1, -1, 4, -1], [2, -3, 2, -3, 2]),
  ([1, 1, 1, 1, -4], [-2, -2, -2, 3, 3]), ([-1, -1, -1, -1, 4], [-3, 2, 2, -3, 2]), ([-1, -1, -1, -1, 4], [2, -3, -3, 2, 2]),
  ([-1, -1, -1, 4, -1], [2, 2, -3, -3, 2]), ([1, 1, 1, 1, -4], [-2, -2, 3, -2, 3]), ([-1, -1, -1, -1, 4], [2, -3, 2, -3, 2]),
  ([1, 1, 1, -4, 1], [-2, -2, -2, 3, 3]), ([1, 1, 1, 1, -4], [-2, 3, -2, -2, 3]), ([-1, -1, -1, -1, 4], [2, 2, -3, -3, 2])]

def addrTab8 : List (List ℤ × List ℤ) :=
  [
  ([1, 1, 1, -4, 1], [-2, -2, 3, -2, 3]), ([1, 1, -4, 1, 1], [-2, -2, -2, 3, 3]), ([1, 1, 1, 1, -4], [3, -2, -2, -2, 3]),
  ([1, 1, 1, -4, 1], [-2, 3, -2, -2, 3]), ([1, 1, -4, 1, 1], [-2, -2, 3, -2, 3]), ([1, -4, 1, 1, 1], [-2, -2, -2, 3, 3]),
  ([1, 1, 1, -4, 1], [3, -2, -2, -2, 3]), ([1, 1, -4, 1, 1], [-2, 3, -2, -2, 3]), ([1, -4, 1, 1, 1], [-2, -2, 3, -2, 3]),
  ([-4, 1, 1, 1, 1], [-2, -2, -2, 3, 3]), ([1, 1, -4, 1, 1], [3, -2, -2, -2, 3]), ([1, -4, 1, 1, 1], [-2, 3, -2, -2, 3]),
  ([-4, 1, 1, 1, 1], [-2, -2, 3, -2, 3]), ([3, 3, -2, -2, -2], [-1, -1, -1, -1, 4]), ([1, -4, 1, 1, 1], [3, -2, -2, -2, 3]),
  ([-4, 1, 1, 1, 1], [-2, 3, -2, -2, 3]), ([3, -2, 3, -2, -2], [-1, -1, -1, -1, 4]), ([-4, 1, 1, 1, 1], [3, -2, -2, -2, 3]),
  ([3, -2, -2, 3, -2], [-1, -1, -1, -1, 4]), ([-2, 3, 3, -2, -2], [-1, -1, -1, -1, 4]), ([3, -2, -2, -2, 3], [-1, -1, -1, -1, 4]),
  ([-2, 3, -2, 3, -2], [-1, -1, -1, -1, 4]), ([-2, -2, 3, 3, -2], [-1, -1, -1, -1, 4]), ([-2, 3, -2, -2, 3], [-1, -1, -1, -1, 4]),
  ([-2, -2, 3, -2, 3], [-1, -1, -1, -1, 4]), ([-2, -2, -2, 3, 3], [-1, -1, -1, -1, 4]), ([0, 0, 0, 0, 0], [-5, 0, 0, 0, 5]),
  ([0, 0, 0, 0, 0], [0, -5, 0, 0, 5]), ([0, 0, 0, 0, 0], [0, 0, -5, 0, 5]), ([0, 0, 0, 0, 0], [0, 0, 0, -5, 5])]

def addrTab : List (List ℤ × List ℤ) :=
  addrTab1 ++ addrTab2 ++ addrTab3 ++ addrTab4 ++ addrTab5 ++ addrTab6 ++ addrTab7 ++ addrTab8

theorem addr_table : rl.map addr = addrTab := by decide +kernel

theorem addrTab_nodup : addrTab.Nodup := by decide +kernel

/-- **Every address is one of the 240 pairs, and every pair is an address.** -/
theorem addr_in_pairs : ∀ a ∈ addrTab, a ∈ pairsAll := by decide +kernel
theorem pairs_in_addr : ∀ p ∈ pairsAll, p ∈ addrTab := by decide +kernel

/-- **The address is one to one on the 240 roots.** -/
theorem addr_injOn : Set.InjOn addr {v | IsRoot E8 v} := by
  intro v hv w hw h
  have hvl := mem_rl.1 hv
  have hwl := mem_rl.1 hw
  have hnd : (rl.map addr).Nodup := by rw [addr_table]; exact addrTab_nodup
  have hl : rl.Nodup := List.Nodup.of_map _ hnd
  exact (List.inj_on_of_nodup_map hnd) hvl hwl h

/-- **Its image is exactly the 240 pairs of labels:** each pair (forces' label, room's label) is
carried by exactly one root. -/
theorem addr_image : addr '' {v | IsRoot E8 v} = {p | p ∈ pairsAll} := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h1 : addr v ∈ rl.map addr := List.mem_map_of_mem (mem_rl.1 hv)
    rw [addr_table] at h1
    exact addr_in_pairs _ h1
  · intro hp
    have h1 := pairs_in_addr p hp
    rw [← addr_table] at h1
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h1
    exact ⟨v, mem_rl.2 hv, rfl⟩

/-! ## 3. The hub cuts the forces' five as 3 + 2 and the room's as 4 + 1 -/

/-- The scalar product of two lists of whole numbers. -/
def dot (a b : List ℤ) : ℤ := (List.zipWith (· * ·) a b).sum

/-- The hub's direction on the forces' five (times 5: 2, 2, 2, -3, -3 fifths) and on the room's five
(6, 6, 6, 6, -24 fifths). -/
def hubF : List ℤ := [2, 2, 2, -3, -3]
def hubR : List ℤ := [6, 6, 6, 6, -24]

/-- **The hub's level is two fifths on each colour wire, minus three fifths on each weak wire, six fifths
on four of the room's wires and minus twenty-four fifths on the fifth**, on every vector (the
pairings are scaled by 5, so the whole identity is scaled by 25). -/
theorem hub_identity (v : V) :
    25 * hubLevel v = dot hubF (fvec v) + dot hubR (rvec v) := by
  simp only [hubLevel, ceiling, Physics.Tick.HubArms.theHub, dot, hubF, hubR, fvec, rvec, Fw, Rw,
    List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons,
    List.sum_nil, pairD]
  simp
  ring

/-- It cuts the forces' five as 3 + 2 (equal on the three colour slots, equal on the two weak, the
two values differ) and the room's as 4 + 1. -/
theorem hub_cuts :
    hubF = [2, 2, 2, -3, -3] ∧ hubR = [6, 6, 6, 6, -24] := ⟨rfl, rfl⟩

/-! ## 4. Against the census -/

/-- The shapes of copy `k` on the room: the single place `k`, the pair {0, k}, the difference k - 0. -/
def shapesIn (k : ℕ) : List (List ℤ) := [setVec [k], setVec [0, k], diffVec k 0]

/-- **A root is in copy `k` exactly when its room label is a shape of `shapesIn k`; in the mirror of copy
`k` exactly when it is the negative of one.** The four copies are `Families.lab` (places 1 to 4). -/
theorem copy_rule : ∀ i : Fin 4, ∀ v ∈ rl,
    (trip v = lab i ↔ rvec v ∈ shapesIn (i.val + 1)) ∧
    (trip v = -lab i ↔ rvec v ∈ (shapesIn (i.val + 1)).map negV) := by
  unfold rvec shapesIn Rw setVec diffVec negV idx5 Families.trip ceiling
  decide +kernel

/-- Per cell, over all four copies: the numbers of roots at the single place, the pair {0, k} and the
difference: 10, 5 and 1. -/
theorem copy_cells : ∀ k ∈ [1, 2, 3, 4],
    (rl.filter fun v => decide (rvec v = setVec [k])).length = 10 ∧
    (rl.filter fun v => decide (rvec v = setVec [0, k])).length = 5 ∧
    (rl.filter fun v => decide (rvec v = diffVec k 0)).length = 1 := by
  decide +kernel

/-- **Slab 5 is the room's single place 0 or its four places 1 to 4**, ten roots each: the leftover ten
that belong to no copy. -/
theorem slab5_rule : ∀ v ∈ rl,
    ((v 4 ≠ 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0) ↔ rvec v ∈ [setVec [0], setVec [1, 2, 3, 4]]) := by
  decide +kernel

theorem slab5_card :
    (rl.filter fun v => decide (rvec v = setVec [0])).length = 10 ∧
    (rl.filter fun v => decide (rvec v = setVec [1, 2, 3, 4])).length = 10 := by
  decide +kernel

/-- **The same shapes:** at each of the five places `k`, the forces' labels of the ten roots at the single
place `k` are exactly the ten sets of two forces' places, each once. So place 0 (the leftover ten) has
the same ten forces' shapes as every copy's single place. -/
theorem copy_shapes : ∀ k ∈ [0, 1, 2, 3, 4],
    ((rl.filter fun v => decide (rvec v = setVec [k])).map fvec).Perm ((subsets 2).map setVec) := by
  decide +kernel

/-! ### The Higgs-shaped 24 -/

def hyp6 (v : V) : ℤ := Physics.Tick.ChargeAbove.hypAVec ⬝ᵥ v

theorem hyp6_eq (v : V) : hyp6 v = 6 * v 4 - 5 * v 3 := by
  simp [hyp6, Physics.Tick.ChargeAbove.hypAVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- Shape one: the forces' label is the four slots other than one weak slot `s` (3 or 4), the room's
label a pair {j, k} of places 1 to 4 (not containing 0). -/
def higgsA : List (List ℤ × List ℤ) :=
  [3, 4].flatMap fun s =>
    ((([1, 2, 3, 4] : List ℕ).sublists).filter fun p => p.length = 2).map fun p =>
      (setVec (idx5.filter fun i => i ≠ s), setVec p)

/-- Shape two: the negatives: one weak slot alone, with the room's label the complement of the pair
(it contains 0). -/
def higgsB : List (List ℤ × List ℤ) := higgsA.map fun p => (negV p.1, negV p.2)

def higgsList : List (List ℤ × List ℤ) := higgsA ++ higgsB

/-- **The roots with colour nought, hypercharge plus or minus a half, outside the eight copies, are exactly
those whose address is in `higgsList`**: 24 in all. -/
theorem higgs_rule : ∀ v ∈ rl,
    ((pairD v nodeOne = 0 ∧ pairD v nodeThree = 0 ∧ (hyp6 v = 3 ∨ hyp6 v = -3) ∧
        ¬ (trip v ∈ eight)) ↔ addr v ∈ higgsList) := by
  unfold hyp6 Physics.Tick.ChargeAbove.hypAVec
  decide +kernel

theorem higgs_card : higgsList.length = 24 ∧ higgsList.Nodup ∧
    (∀ p ∈ higgsA, p.2 ∈ (subsets 2).map setVec) := by
  decide +kernel

/-- All 24 have weak pairing plus or minus one. -/
theorem higgs_weak : ∀ v ∈ rl, addr v ∈ higgsList → (pairD v nodeTwo = 1 ∨ pairD v nodeTwo = -1) := by
  decide +kernel


end Physics.Particles.TwoFives
