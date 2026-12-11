import Physics.E8.Storeys
import Physics.E8.RootsAsPieces
import TopDown.Bridge.SignedCounts
import TopDown.Rule.TickAsRounds

/-!
# Eight wires: E8's roots as signed pairs and sign patterns of eight wires, and the scattering rule on eight links as one of E8's reflections

**Records:** BOT-333, BOT-336, MAT-151
**Shows:**
- `gram`: the eight wire vectors have the Cartan matrix of E8 as their table of inner products (times four, the coordinates being doubled). So the change of coordinates keeps lengths and angles.
- `wire_of_root`: every root of E8 (Mathlib's Cartan matrix, `E8Storeys.IsRoot`) lands on the list `WR`.
- `kinds`, `kinds_card`, `WR_nodup`, `all_pairs_hit`, `all_patterns_hit`: `WR` is 240 different vectors: the 112 signed pairs of two wires (entries `±2` on two wires) and the 128 sign patterns of all eight wires with an even number of minus signs (entries `±1`); every such vector is hit.
- `pattern_iff_node_one_odd`: a root is a sign pattern exactly when its coefficient on node 1 (the model's first storey) is odd (`RootsAsPieces.pat`).
- `one_not_breaks`: a NOT on wire 1 (a minus sign on one coordinate, `SignedCounts.sc_flip`) keeps the 112 pairs and sends every one of the 128 sign patterns off the roots.
**Does not show:**
- The eight wire directions (`B`: twice Bourbaki's eight simple roots in eight coordinates; textbook). That the eight wires are the eight links of a place of the map (`TickAsRounds.Link`, in the order of `lk`): a reading, nothing forces it.
- BOT-336, run 1335 (28 Nov, computed; hostile read batch-read-j, two counts redone): no net of the map has an odd loop under a reading the map adopts, because none is adopted.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.EightWires

open Physics.E8.Storeys

/-! ## The wire coordinates -/

/-- Twice the eight simple roots in eight wire coordinates (Bourbaki), one row a node. -/
def Bl : List (List ℤ) :=
  [[1, -1, -1, -1, -1, -1, -1, 1],
   [2, 2, 0, 0, 0, 0, 0, 0],
   [-2, 2, 0, 0, 0, 0, 0, 0],
   [0, -2, 2, 0, 0, 0, 0, 0],
   [0, 0, -2, 2, 0, 0, 0, 0],
   [0, 0, 0, -2, 2, 0, 0, 0],
   [0, 0, 0, 0, -2, 2, 0, 0],
   [0, 0, 0, 0, 0, -2, 2, 0]]

/-- The same as a matrix: row `i` is twice simple root `i + 1`. -/
def B : Matrix (Fin 8) (Fin 8) ℤ := fun i k => (Bl.getD i []).getD k 0

/-- The wire vectors have E8's Cartan matrix as inner products (times four). -/
theorem gram : B * B.transpose = 4 • E8 := by decide

/-- A root given by its node coefficients, in (doubled) wire coordinates. -/
def wireL (l : List ℤ) : List ℤ :=
  List.ofFn fun k : Fin 8 => (List.ofFn fun i : Fin 8 => l.getD i 0 * B i k).sum

theorem toFun_wireL (l : List ℤ) : toFun (k := 8) (wireL l) = Matrix.vecMul (toFun l) B := by
  rw [wireL, toFun_ofFn]
  ext k
  simp [Matrix.vecMul, dotProduct, toFun, Fin.sum_univ_eight, add_assoc]

/-- The 120 positive roots in wire coordinates, and all 240. -/
def WP : List (List ℤ) := P8.map wireL
def WR : List (List ℤ) := WP ++ WP.map fun w => w.map Neg.neg

/-- Every root of E8 lands on the list. -/
theorem wire_of_root {v : Fin 8 → ℤ} (h : IsRoot E8 v) :
    Matrix.vecMul v B ∈ WR.map (toFun (k := 8)) := by
  have hv := cert8.mem_rootList.1 h
  simp only [rootList, List.mem_append, List.mem_map] at hv
  simp only [WR, WP, List.map_append, List.map_map, List.mem_append, List.mem_map,
    Function.comp]
  rcases hv with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
  · exact Or.inl ⟨l, hl, toFun_wireL l⟩
  · refine Or.inr ⟨l, hl, ?_⟩
    rw [toFun_map_neg, toFun_wireL, Matrix.neg_vecMul]

/-- A signed pair of two wires: entries `±2` on two wires, nought elsewhere. -/
def pairB (w : List ℤ) : Bool :=
  decide (w.length = 8) && w.all (fun x => decide (x = 0 ∨ x = 2 ∨ x = -2)) &&
    decide ((w.filter fun x => decide (x ≠ 0)).length = 2)

/-- A sign pattern of eight wires with an even number of minus signs. -/
def patB (w : List ℤ) : Bool :=
  decide (w.length = 8) && w.all (fun x => decide (x = 1 ∨ x = -1)) &&
    decide ((w.filter fun x => decide (x = -1)).length % 2 = 0)

theorem kinds : WR.all (fun w => pairB w || patB w) = true := by decide +kernel

theorem kinds_card : (WR.filter pairB).length = 112 ∧ (WR.filter patB).length = 128 := by
  constructor <;> decide +kernel

theorem WR_nodup : WR.Nodup := nodupB_nodup (by decide +kernel)

/-- All lists of `n` signs. -/
def signs : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (signs n).flatMap fun l => [1 :: l, -1 :: l]

/-- All signed pairs of two of eight wires, written out. -/
def allPairs : List (List ℤ) :=
  (List.finRange 8).flatMap fun i => (List.finRange 8).flatMap fun j =>
    if i < j then
      [2, -2].flatMap fun a => [2, -2].map fun b =>
        List.ofFn fun k : Fin 8 => if k = i then a else if k = j then b else (0 : ℤ)
    else []

theorem allPairs_length : allPairs.length = 112 := by decide +kernel

theorem all_pairs_hit : allPairs.all (fun w => WR.contains w) = true := by decide +kernel

theorem all_patterns_hit :
    ((signs 8).filter patB).length = 128 ∧
      ((signs 8).filter patB).all (fun w => WR.contains w) = true := by
  constructor <;> decide +kernel

/-- A root is a sign pattern exactly when its coefficient on node 1 is odd. -/
theorem pattern_iff_node_one_odd :
    P8.all (fun l => patB (wireL l) == Physics.E8.RootsAsPieces.pat (toFun (k := 8) l) 0) = true := by
  decide +kernel

/-! ## NOTs -/

/-- A NOT on the wires of a list of positions: a minus sign there
(`SignedCounts.sc_flip`: a NOT on every wire of a bundle turns its signed count round). -/
def notsL (js : List ℕ) (w : List ℤ) : List ℤ :=
  (List.range w.length).map fun k => if js.contains k then -w.getD k 0 else w.getD k 0

/-- The reading of a NOT as a minus sign is the bridge's: restated from `SignedCounts`. -/
theorem not_is_minus (A : List Bool) :
    TopDown.Bridge.SignedCounts.sc (TopDown.Bridge.SignedCounts.flip A) = -TopDown.Bridge.SignedCounts.sc A := TopDown.Bridge.SignedCounts.sc_flip A

/-- A NOT on one wire keeps every pair and sends every sign pattern off the roots. -/
theorem one_not_breaks :
    (WR.filter pairB).all (fun w => WR.contains (notsL [0] w)) = true ∧
      (WR.filter patB).all (fun w => !WR.contains (notsL [0] w)) = true := by
  constructor <;> decide +kernel

/-- NOTs on two wires keep the 240. -/
theorem two_nots_keep : WR.all (fun w => WR.contains (notsL [0, 1] w)) = true := by
  decide +kernel

/-! ## The map's scattering rule on eight links -/

open TopDown.Rule.TickAsRounds

/-- The eight links of a place in the order of the wires. -/
def lk : List Link :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- A matrix on the links applied to a list of eight amounts. -/
def applyL (M : Matrix Link Link ℤ) (w : List ℤ) : List ℤ :=
  lk.map fun s => ((lk.zip w).map fun p => M s p.1 * p.2).sum

/-- `M / c` carries the 240 onto vectors of the 240 (whole division checked). -/
def keepsB (M : Matrix Link Link ℤ) (c : ℤ) : Bool :=
  WR.all fun w =>
    (applyL M w).all (fun x => decide (x % c = 0)) && WR.contains ((applyL M w).map (· / c))

/-- On the roots the rule is: twice the sum less eight times the own amount (eight times
"a quarter of the sum, less the own amount"). -/
theorem scatter_formula :
    WR.all (fun w => applyL scatter8 w == w.map fun x => 2 * w.sum - 8 * x) = true := by
  decide +kernel

/-- **The scattering rule on eight links keeps E8's roots.** -/
theorem scatter_keeps : keepsB scatter8 8 = true := by decide +kernel

/-- The NAND's mirror rule keeps them too. -/
theorem mirror_keeps : keepsB mirror8 8 = true := by decide +kernel

/-- Two of the three rounds, over two, keep the roots. -/
theorem two_rounds_keep : keepsB (round1 * round2) 2 = true := by decide +kernel

theorem two_rounds_keep' : keepsB (round1 * round3) 2 = true := by decide +kernel

theorem two_rounds_keep'' : keepsB (round2 * round3) 2 = true := by decide +kernel

/-- Two rounds carry some pairs to sign patterns: they are outside the wirings and NOTs. -/
theorem two_rounds_mix :
    ((WR.filter pairB).filter fun w => patB ((applyL (round1 * round2) w).map (· / 2))).length
      = 64 := by
  decide +kernel

/-- The scattering rule of four links on the first four links of the eight, the rest kept
(four times the rule on those four, four times the own amount on the others). -/
def four (first : Bool) : Matrix Link Link ℤ := fun s t =>
  if s.1 = first then (if t.1 = first then 2 - (if s = t then 4 else 0) else 0)
  else (if s = t then 4 else 0)

theorem one_four_breaks : keepsB (four false) 4 = false := by decide +kernel

theorem both_fours_keep : keepsB (four false * four true) 16 = true := by decide +kernel

/-! ## Axioms check -/

#print axioms wire_of_root
#print axioms scatter_keeps

end Mixed.Bridge.EightWires
