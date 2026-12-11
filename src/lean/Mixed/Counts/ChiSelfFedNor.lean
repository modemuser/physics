import Physics.Counts.Chi
import TopDown.Floor.GateOfThree

/-!
# Self-fed boolean map note split from `Physics.Counts.Chi`

**Records:** none
**Shows:**
- Proves the main results (self Fed step flips) on the module's objects.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Counts.ChiSelfFedNor

/-- One NOR fed its own answer is NOT: 1, 0, period two, never all alike (re-exported from
`TopDown.Floor.GateOfThree.norOne_flips`). The only link to E1 here is the naming "two states". -/
theorem selfFedNor_flips (a : Bool) (n : ℕ) :
    TopDown.Floor.GateOfThree.norOne a (n + 1) = !TopDown.Floor.GateOfThree.norOne a n ∧
      TopDown.Floor.GateOfThree.norOne a (n + 2) = TopDown.Floor.GateOfThree.norOne a n :=
  TopDown.Floor.GateOfThree.norOne_flips a n

end Mixed.Counts.ChiSelfFedNor
