import Mixed.Bridge.EightWires

/-!
# The two fours of a place inside E8's 240 roots, and where the storeys cross them

**Records:** BOT-398
**Shows:**
- `split_count`: 24 roots lie wholly in the first four, 24 wholly in the second, 192 across.
- `across_kinds`: of the 192, 64 are signed pairs (one wire in each four) and 128 are sign patterns (all eight wires); the 48 in a four are all signed pairs.
- `storey_counts`: for each storey En (the first n nodes, `E8Storeys.P8` positive roots with node coefficients zero beyond n; doubled for the negatives): its roots in the first four, in the second four, and across.
**Does not show:**
- The eight wires are the eight links of a place (a reading, `EightWires`); the two fours are wires 0 to 3 and wires 4 to 7 (the first sign of a link, as in `EightWires.four`). Roots are in the doubled wire coordinates of `EightWires.WR`.
**Rests on:** none (mathematics only)
-/

namespace Mixed.E8.TwoFoursInE8

open Mixed.Bridge.EightWires

/-- Wholly in the first four: wires 4 to 7 are zero. -/
def inFirst (w : List ℤ) : Bool := (w.drop 4).all fun x => decide (x = 0)
/-- Wholly in the second four: wires 0 to 3 are zero. -/
def inSecond (w : List ℤ) : Bool := (w.take 4).all fun x => decide (x = 0)
/-- Across: touches both fours. -/
def across (w : List ℤ) : Bool := !inFirst w && !inSecond w

/-- **24 + 24 + 192.** -/
theorem split_count :
    (WR.filter inFirst).length = 24 ∧ (WR.filter inSecond).length = 24 ∧
      (WR.filter across).length = 192 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Across: 64 signed pairs and all 128 sign patterns; inside a four: only signed pairs. -/
theorem across_kinds :
    ((WR.filter across).filter pairB).length = 64 ∧
      ((WR.filter across).filter patB).length = 128 ∧
      ((WR.filter inFirst).filter pairB).length = 24 ∧
      ((WR.filter inSecond).filter pairB).length = 24 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The positive roots of the storey En in wire coordinates (node coefficients zero beyond n). -/
def storeyPos (n : ℕ) : List (List ℤ) :=
  (Physics.E8.Storeys.P8.filter fun l => (l.drop n).all fun x => decide (x = 0)).map wireL

/-- For each storey n = 1 .. 8: (first four, second four, across, total), negatives included. -/
def storeyCounts (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let P := storeyPos n
  (2 * (P.filter inFirst).length, 2 * (P.filter inSecond).length, 2 * (P.filter across).length,
    2 * P.length)

theorem storey_counts :
    (List.range 8).map (fun k => storeyCounts (k + 1)) =
      [(0, 0, 2, 2), (2, 0, 2, 4), (4, 0, 4, 8), (12, 0, 8, 20), (24, 0, 16, 40), (24, 0, 48, 72),
        (24, 6, 96, 126), (24, 24, 192, 240)] := by
  decide +kernel

end Mixed.E8.TwoFoursInE8
