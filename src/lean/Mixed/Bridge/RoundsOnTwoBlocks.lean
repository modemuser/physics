import Mixed.Bridge.TwoThrees
import Physics.Particles.MassExchangesBlocks
import Physics.Particles.SpinInTheBlocks
import TopDown.Rule.RoundsAsTurns

/-!
# Rounds on the two half blocks: BOT-393's three rounds against the lattice's `L` and `R` side by side

**Records:** CRY-199
**Shows:**
- **What is shown (every item a Lean theorem; finite checks are `decide +kernel`, no `sorry`, no new axiom, no `native_decide`).**
- §0 What the four lines are. The four lines of a half block are the four wires of `F_v0` (the frame of the first four, `SpinInTheBlocks`); the four numbers of a root `v` are `pf v`, its doubled values along them (all `+-1` on a root of a copy of the sixteen).
- §1 `patMat_L`, `patMat_R`: the 4 x 4 whole-number tables `patMat (Lw q)`, `patMat (Rw q)` of `TwoThrees` (the action of `L_q`, `R_q` on `pf`) are the twelve literal tables `LLit`, `RLit`, each a signed exchange of the four lines (a Klein four of exchanges, each line moved by every nonzero element).
- §2 The 8 x 8 whole-number tables `T_q = blk8 (L_q table) (R_q table)`: (a) `T_square`: `T_q T_q = -1`; (b) `T_anti`: `T_a T_b = -T_b T_a` for `a` different from `b`; (c) `T_product`: `T_i T_j T_k` is `-1` on block 1's lines and `+1` on block 2's (`gam`): the balanced module, as `L_i L_j L_k = -1` and `R_i R_j R_k =.
- §3 (d) `T_signed_perm`: each `T_q` is a signed exchange of the eight lines (each column has one entry `+-1`, at row `Pt x y q v`), which keeps each block. `P_prod`: the product of the three exchanges is the identity (`Pt 0 (Pt 1 (Pt 2 v)) = v`). `flipB_prod`: BOT-393's three flips have no such property.
**Does not show:**
- That the eight numbers are the amounts on the four lines of each half block (a reading: the lines are the wires of `F_v0`); the choice of the frame `F_v0` (`SpinInTheBlocks`: nothing in E8 picks it among the three); the six words of `TwoThrees` (found by search); left on block 1 and right on block 2 (the other three.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.RoundsOnTwoBlocks

open Matrix Mixed.Bridge.TwoThrees Physics.Tick Physics.Particles Physics.E8 Physics.Tick.ThreeSixtyFours
  Physics.Particles.SpinInTheBlocks Physics.Particles.MassExchangesBlocks
open Physics.Particles.Families (trip eight)

/-! ## §1 The four numbers of a root and the two literal 4 x 4 tables -/

/-- The first four's part of a root, twice `v - N v`, written along the four wires (§0). -/
theorem half_line : ∀ v ∈ restL, trip v ∈ eight →
    pairD v (uF 0) • uF 0 + pairD v (uF 1) • uF 1 + pairD v (uF 2) • uF 2 + pairD v (uF 3) • uF 3 =
      (2 : ℤ) • (v - mirW wN v) := by
  decide +kernel

/-- `patMat (Lw i), patMat (Lw j), patMat (Lw k)` as flat lists of sixteen (row by row). -/
def LLit : Fin 3 → List ℤ :=
  ![[0, 0, 0, -1, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0],
    [0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0],
    [0, 0, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 1, 0, 0]]

/-- The same for `Rw`. -/
def RLit : Fin 3 → List ℤ :=
  ![[0, 0, 1, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0, 0],
    [0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0],
    [0, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0, 0]]

/-- **The 4 x 4 tables of `L_q` and `R_q` on the four numbers are the literal ones.** -/
theorem patMat_L : ∀ q : Fin 3, flat (patMat (Lw q)) = LLit q := by decide +kernel

theorem patMat_R : ∀ q : Fin 3, flat (patMat (Rw q)) = RLit q := by decide +kernel

/-- **`L_q` acts on the four numbers of any vector by its table.** -/
theorem pf_L (q : Fin 3) (v : V) : pf (mirW (Lw q) v) = patMat (Lw q) *ᵥ pf v :=
  pf_mirW (words_first.1 q) v

theorem pf_R (q : Fin 3) (v : V) : pf (mirW (Rw q) v) = patMat (Rw q) *ᵥ pf v :=
  pf_mirW (words_first.2.1 q) v

/-- Row `i` of a 4 x 4 table (flat list) applied to four numbers. -/
def ap4 (l : List ℤ) (x : Fin 4 → ℤ) (i : ℕ) : ℤ :=
  l.getD (4 * i) 0 * x 0 + l.getD (4 * i + 1) 0 * x 1 + l.getD (4 * i + 2) 0 * x 2 +
    l.getD (4 * i + 3) 0 * x 3

/-- **On each of the 128 roots of the eight copies, `L_q` and `R_q` keep the copy and the four-sign
product (so each half block) and act on the four numbers by the literal tables.** -/
theorem lines_act : ∀ v ∈ restL, trip v ∈ eight → ∀ q : Fin 3,
    (trip (mirW (Lw q) v) = trip v ∧ (dpat F_v0 (mirW (Lw q) v)).prod = (dpat F_v0 v).prod ∧
      ∀ i : Fin 4, pf (mirW (Lw q) v) i = ap4 (LLit q) (pf v) i) ∧
    (trip (mirW (Rw q) v) = trip v ∧ (dpat F_v0 (mirW (Rw q) v)).prod = (dpat F_v0 v).prod ∧
      ∀ i : Fin 4, pf (mirW (Rw q) v) i = ap4 (RLit q) (pf v) i) := by
  decide +kernel

/-! ## §2 The 8 x 8 tables, (a), (b), (c) -/

abbrev M8 := Fin 8 → Fin 8 → ℤ

/-- Block diagonal 8 x 8 table from two flat 4 x 4 tables: lines 0 to 3 are block 1's, 4 to 7 block 2's. -/
def blk8 (a b : List ℤ) : M8 := fun i j =>
  if i.val < 4 ∧ j.val < 4 then a.getD (4 * i.val + j.val) 0
  else if 4 ≤ i.val ∧ 4 ≤ j.val then b.getD (4 * (i.val - 4) + (j.val - 4)) 0
  else 0

/-- The product of two 8 x 8 tables. -/
def mm8 (A B : M8) : M8 := fun i j => ((List.finRange 8).map fun k => A i k * B k j).sum

def one8 : M8 := fun i j => if i = j then 1 else 0
def neg8 (A : M8) : M8 := fun i j => - A i j
/-- Minus one on block 1's lines, plus one on block 2's. -/
def gam : M8 := fun i j => if i = j then (if i.val < 4 then -1 else 1) else 0

/-- `L` on block 1, `R` on block 2 (the box's choice). -/
def Tq (q : Fin 3) : M8 := blk8 (LLit q) (RLit q)

/-- The four choices: `x = false` is `L` on block 1, `true` is `R`; `y` the same for block 2. -/
def Xl (b : Bool) : Fin 3 → List ℤ := if b then RLit else LLit
def Tc (x y : Bool) (q : Fin 3) : M8 := blk8 (Xl x q) (Xl y q)

theorem Tq_eq (q : Fin 3) : Tq q = Tc false true q := rfl

/-- **(a) Each of the three squares to minus one on the eight numbers.** -/
theorem T_square : ∀ q : Fin 3, ∀ i j, mm8 (Tq q) (Tq q) i j = neg8 one8 i j := by decide +kernel

/-- **(b) The three anticommute in pairs.** -/
theorem T_anti : ∀ a b : Fin 3, a ≠ b → ∀ i j, mm8 (Tq a) (Tq b) i j = neg8 (mm8 (Tq b) (Tq a)) i j := by
  decide +kernel

/-- **(c) Their product is minus one on block 1's lines and plus one on block 2's.** -/
theorem T_product : ∀ i j, mm8 (Tq 0) (mm8 (Tq 1) (Tq 2)) i j = gam i j := by decide +kernel

/-! ## §3 (d): the product of the three line exchanges is the identity -/

/-- The line each `T_q` sends line `v` to, for the four choices (`Pt x y q v`). -/
def Pt (x y : Bool) : Fin 3 → Fin 8 → Fin 8 :=
  if x then
    (if y then ![![2, 3, 0, 1, 6, 7, 4, 5], ![1, 0, 3, 2, 5, 4, 7, 6], ![3, 2, 1, 0, 7, 6, 5, 4]]
     else ![![2, 3, 0, 1, 7, 6, 5, 4], ![1, 0, 3, 2, 5, 4, 7, 6], ![3, 2, 1, 0, 6, 7, 4, 5]])
  else
    (if y then ![![3, 2, 1, 0, 6, 7, 4, 5], ![1, 0, 3, 2, 5, 4, 7, 6], ![2, 3, 0, 1, 7, 6, 5, 4]]
     else ![![3, 2, 1, 0, 7, 6, 5, 4], ![1, 0, 3, 2, 5, 4, 7, 6], ![2, 3, 0, 1, 6, 7, 4, 5]])

/-- **Each `T_q` is a signed exchange of the eight lines: column `v` has one entry `+-1`, at row
`Pt x y q v`, the rest nought.** (All four choices.) -/
theorem T_signed_perm : ∀ x y : Bool, ∀ q : Fin 3, ∀ v w : Fin 8,
    (w = Pt x y q v → (Tc x y q w v = 1 ∨ Tc x y q w v = -1)) ∧
    (w ≠ Pt x y q v → Tc x y q w v = 0) := by decide +kernel

/-- **The three exchanges multiply to the identity** (a Klein four on each block). -/
theorem P_prod : ∀ x y : Bool, ∀ v, Pt x y 0 (Pt x y 1 (Pt x y 2 v)) = v := by decide +kernel

/-- BOT-393's corners: the three signs of a link, a link as `Link`. Flip sign `q`. -/
def flipB : Fin 3 → TopDown.Rule.TickAsRounds.Link → TopDown.Rule.TickAsRounds.Link :=
  ![fun t => (!t.1, t.2.1, t.2.2), fun t => (t.1, !t.2.1, t.2.2), fun t => (t.1, t.2.1, !t.2.2)]

/-- BOT-393's three units. -/
def Lold : Fin 3 → Matrix TopDown.Rule.TickAsRounds.Link TopDown.Rule.TickAsRounds.Link ℤ :=
  ![TopDown.Rule.RoundsAsTurns.L1, TopDown.Rule.RoundsAsTurns.L2, TopDown.Rule.RoundsAsTurns.L3]

/-- **BOT-393's `L1, L2, L3` have their nonzero entries exactly where the link `s` is `t` with sign
`q` flipped.** -/
theorem L_flips : ∀ q : Fin 3, ∀ s t : TopDown.Rule.TickAsRounds.Link, Lold q s t ≠ 0 ↔ s = flipB q t := by
  intro q
  fin_cases q
  · change ∀ s t : TopDown.Rule.TickAsRounds.Link, TopDown.Rule.RoundsAsTurns.L1 s t ≠ 0 ↔ s = flipB 0 t
    unfold TopDown.Rule.RoundsAsTurns.L1 TopDown.Rule.RoundsAsTurns.sg
    decide +kernel
  · change ∀ s t : TopDown.Rule.TickAsRounds.Link, TopDown.Rule.RoundsAsTurns.L2 s t ≠ 0 ↔ s = flipB 1 t
    unfold TopDown.Rule.RoundsAsTurns.L2 TopDown.Rule.RoundsAsTurns.sg
    decide +kernel
  · change ∀ s t : TopDown.Rule.TickAsRounds.Link, TopDown.Rule.RoundsAsTurns.L3 s t ≠ 0 ↔ s = flipB 2 t
    unfold TopDown.Rule.RoundsAsTurns.L3 TopDown.Rule.RoundsAsTurns.sg
    decide +kernel

/-- **BOT-393's three flips multiplied (any order) flip all three signs: no link is fixed.** -/
theorem flipB_prod : ∀ t : TopDown.Rule.TickAsRounds.Link, flipB 0 (flipB 1 (flipB 2 t)) ≠ t := by
  decide +kernel

/-- **(d) fails for every labelling.** For no function `lab` from the eight lines to the corners of
the cube is every `T_q` nonzero exactly where `lab w` is `lab v` with sign `q` flipped (so no relabelling,
signed exchange or not, makes the three tables BOT-393's form, whatever the signs). Each of the four
ways of putting `L` or `R` on the two blocks. -/
theorem d_fails (x y : Bool) (lab : Fin 8 → TopDown.Rule.TickAsRounds.Link) :
    ¬ ∀ q : Fin 3, ∀ v w : Fin 8, Tc x y q w v ≠ 0 ↔ lab w = flipB q (lab v) := by
  intro h
  have hP : ∀ q v, lab (Pt x y q v) = flipB q (lab v) := by
    intro q v
    have hne : Tc x y q (Pt x y q v) v ≠ 0 := by
      rcases (T_signed_perm x y q v (Pt x y q v)).1 rfl with h1 | h1 <;> rw [h1] <;> decide
    exact (h q v (Pt x y q v)).1 hne
  have e : lab 0 = flipB 0 (flipB 1 (flipB 2 (lab 0))) := by
    have := hP 0 (Pt x y 1 (Pt x y 2 0))
    rw [P_prod x y 0, hP 1 (Pt x y 2 0), hP 2 0] at this
    exact this
  exact flipB_prod (lab 0) e.symm

/-! ## §4 The other natural choices -/

def negl (l : List ℤ) : List ℤ := l.map fun a => -a

/-- **Four choices.** `L, L`: product `-1` on all eight; `R, R`: `+1` on all eight; `R, L`: minus `gam`. And
for each, (a) and (b). -/
theorem four_choices :
    (∀ x y : Bool, ∀ q : Fin 3, ∀ i j, mm8 (Tc x y q) (Tc x y q) i j = neg8 one8 i j) ∧
    (∀ x y : Bool, ∀ a b : Fin 3, a ≠ b → ∀ i j,
      mm8 (Tc x y a) (Tc x y b) i j = neg8 (mm8 (Tc x y b) (Tc x y a)) i j) ∧
    (∀ i j, mm8 (Tc false false 0) (mm8 (Tc false false 1) (Tc false false 2)) i j = neg8 one8 i j) ∧
    (∀ i j, mm8 (Tc true true 0) (mm8 (Tc true true 1) (Tc true true 2)) i j = one8 i j) ∧
    (∀ i j, mm8 (Tc true false 0) (mm8 (Tc true false 1) (Tc true false 2)) i j = neg8 gam i j) := by
  decide +kernel

/-- The mass pairing on the four numbers: negate wires 2, 3, 4 (`negThree`), as a flat 4 x 4 table. -/
def Dlit : List ℤ := [1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1]

/-- **The mass pairing negates three of the four numbers of every root of the eight copies**
(a finite check on the 128 roots; compare `MassExchangesBlocks.mass_on_copies`). -/
theorem mass_pattern : ∀ v ∈ restL, trip v ∈ eight →
    ∀ i : Fin 4, pf (massM v) i = ap4 Dlit (pf v) i := by
  decide +kernel

/-- The mass pairing exchanges the half blocks (`MassExchangesBlocks.mass_flips_label`: the four-sign
product is negated), so on the eight numbers it is the swap of the two blocks with the table `Dlit`. -/
def Smat : M8 := fun i j =>
  if i.val < 4 ∧ 4 ≤ j.val then Dlit.getD (4 * i.val + (j.val - 4)) 0
  else if 4 ≤ i.val ∧ j.val < 4 then Dlit.getD (4 * (i.val - 4) + j.val) 0
  else 0

theorem S_sq : ∀ i j, mm8 Smat Smat i j = one8 i j := by decide +kernel

/-- `Smat T_i Smat`: `L_k` on block 1 and `-R_k` on block 2. -/
theorem mass_swap_i : ∀ i j, mm8 Smat (mm8 (Tq 0) Smat) i j = blk8 (LLit 2) (negl (RLit 2)) i j := by
  decide +kernel

/-- `Smat T_j Smat = -T_j`. -/
theorem mass_swap_j : ∀ i j, mm8 Smat (mm8 (Tq 1) Smat) i j = neg8 (Tq 1) i j := by decide +kernel

/-- `Smat T_k Smat`: `-L_i` on block 1 and `R_i` on block 2. -/
theorem mass_swap_k : ∀ i j, mm8 Smat (mm8 (Tq 2) Smat) i j = blk8 (negl (LLit 0)) (RLit 0) i j := by
  decide +kernel

/-- The mass pairing turns the product `T_i T_j T_k` into its negative (the two kinds of the balanced
module are exchanged). -/
theorem mass_swap_P : ∀ i j, mm8 Smat (mm8 (mm8 (Tq 0) (mm8 (Tq 1) (Tq 2))) Smat) i j = neg8 gam i j := by
  decide +kernel

/-- **None of the three goes to one of the `T` or its negative, except `T_j`.** (`T_i` goes to `L_k`
on one block and `-R_k` on the other: not `+-T_k`; likewise `T_k`.) -/
theorem mass_swap_not_T : ∀ q : Fin 3,
    (¬ ∀ i j, mm8 Smat (mm8 (Tq 0) Smat) i j = Tq q i j) ∧
    (¬ ∀ i j, mm8 Smat (mm8 (Tq 0) Smat) i j = neg8 (Tq q) i j) ∧
    (¬ ∀ i j, mm8 Smat (mm8 (Tq 2) Smat) i j = Tq q i j) ∧
    (¬ ∀ i j, mm8 Smat (mm8 (Tq 2) Smat) i j = neg8 (Tq q) i j) := by
  decide +kernel

/-! ## §5 A change of the eight numbers (not a relabelling) -/

/-- The old link numbered `n = 4 b1 + 2 b2 + b3`. -/
def ix (n : Fin 8) : TopDown.Rule.TickAsRounds.Link :=
  (decide (n.val / 4 % 2 = 1), decide (n.val / 2 % 2 = 1), decide (n.val % 2 = 1))

/-- The table of the dictionary (rows: old links; columns: the eight lines). -/
def CmL : List (List ℤ) :=
  [[0, 0, 1, 0, 1, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, -1, 0, 0],
   [0, 1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, -1, 0], [0, 0, 0, -1, 0, -1, 0, 0],
   [-1, 0, 0, 0, 0, 0, 0, -1], [0, 0, -1, 0, 1, 0, 0, 0]]

def Cm : M8 := fun i j => (CmL.getD i.val []).getD j.val 0

/-- BOT-393's `L_q` on the links numbered by `ix`, as a table on `Fin 8`. -/
def Bq (q : Fin 3) : M8 := fun i j => Lold q (ix i) (ix j)

/-- **The three tables are BOT-393's `L1, L2, L3` after the change `Cm` of the eight numbers.** -/
theorem change_of_basis : ∀ q : Fin 3, ∀ i j, mm8 Cm (Tq q) i j = mm8 (Bq q) Cm i j := by
  unfold Bq Lold TopDown.Rule.RoundsAsTurns.L1 TopDown.Rule.RoundsAsTurns.L2 TopDown.Rule.RoundsAsTurns.L3
    TopDown.Rule.RoundsAsTurns.sg
  decide +kernel

/-- **`Cm Cmᵀ = 2`**, so `Cm` is invertible over the rationals (inverse `Cmᵀ / 2`). -/
theorem Cm_orth : ∀ i j, mm8 Cm (fun a b => Cm b a) i j = 2 * one8 i j := by decide +kernel

/-- **Every row has exactly two nonzero entries, each plus or minus one**: a link is a sum or a
difference of two lines. -/
theorem Cm_rows : ∀ i : Fin 8,
    ((List.finRange 8).filter fun j => decide (Cm i j ≠ 0)).length = 2 ∧
    ∀ j, Cm i j = 0 ∨ Cm i j = 1 ∨ Cm i j = -1 := by decide +kernel

#print axioms half_line
#print axioms patMat_L
#print axioms lines_act
#print axioms T_square
#print axioms T_anti
#print axioms T_product
#print axioms T_signed_perm
#print axioms d_fails
#print axioms four_choices
#print axioms mass_pattern
#print axioms mass_swap_P
#print axioms change_of_basis

end Mixed.Bridge.RoundsOnTwoBlocks
