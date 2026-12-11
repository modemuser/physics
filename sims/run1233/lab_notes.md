# Run 1233: where a body takes back, with the one-angle rule

(the wall debt WAL-073: the rule in time takes marks back where the field goes flat). Lean: `TopDown/Horizon/WrittenOnWires.lean`.

**Searched first.** The old box W40 (runs 1023 to 1061, the older two-angle step): what is written at single places alternates in sign tick by tick and grows as 1/√U as the field goes flat; writing once per pair of steps removes most; the rest is the body's spreading. `WalkMomentum.loop_momentum`: what a body writes is the slope of its turn times its flip overlap. Nothing on what that overlap is on the wires, and no such run with the one-angle rule.

**Tested.** Eight links, box 56, a body of turn 1. At each place: (time wire)² − (space wires)² = (2/q)·|sum of what arrives|² − sum of |what arrives|². Below nothing = taken back. Packets at rest of widths 2, 4, 8; a packet of width 4 pushed with wave numbers 0.224 to 1.5; a packet left to itself for 30 ticks; a single amount on one link.

**Predicted before.** A packet at rest takes back only in its far tails, a negligible share; a packet pushed hard takes back more.

**Results.**
| | written over the squares | taken back, share of what is written | where |
|---|---|---|---|
| at rest, width 2 | +0.67 | 1.6e-4 | at distance 9 |
| at rest, width 4 | +0.91 | 2e-15 | at distance 33 |
| at rest, width 8 | +0.98 | nothing | |
| pushed, k = 0.224 | +0.82 | 2e-14 | far tails |
| pushed, k = 0.8 | −0.06 | all of it | |
| pushed, k = 1.2 | −0.72 | all of it | |
| pushed, k = 1.5 | −0.96 | all of it | |
| a single amount on one link | −0.75 | all of it | |
Left to itself for 30 ticks the packet of width 4 never takes back more than 1e-11; what it writes in all swings between 0.89 and 1.00 of its squares.

**Prediction held**, but the pushed cases are not what I took them for. My pushed packet puts the same amount on every link leaving a place; that writes as cos 2k and changes sign at k = π/4. One look after the result, along an axis, at the body's two branches (the body and its mirror image, phases E and −E a tick):

| k | the body writes | its mirror writes | my packet |
|---|---|---|---|
| 0 | +1.000 | −1.000 | +1.000 |
| 0.224 | +0.965 | −0.965 | +0.901 |
| 0.8 | +0.633 | −0.633 | −0.029 |
| 1.2 | +0.311 | −0.311 | −0.737 |
| 1.5 | +0.060 | −0.060 | −0.990 |

**So.** A body, in its own branch, writes with one sign at every wave number, less the faster it goes (it is the slope of its phase in its turn, sin m·cos k / sin E: checked at k = 0.8: 0.633). Its mirror image writes the opposite at every wave number. A packet takes back in so far as it holds the mirror branch; my pushed packets were mostly that from k = π/4 on.

**Slip.** The pushed packets were mixtures of the two branches; "pushed hard takes back more" held for that reason, not because a fast body takes back.

**Limits.** The two branches along one axis only, as plane waves; packets of a body's own branch were not built; no field; the older step with two angles (where the 1/√U growth lives) not rerun.
