import Mathlib
import TopDown.Floor.RingClocks

/-!
# The ring of three NOTs turns a complex readout of its three wires by a sixth of a turn, exactly (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-291
**Shows:**
- Read each wire as a sign (`sg`: a one is `+1`, a nought `-1`, a reading put in) and put `z = s0 + s1 w + s2 w^2` with `w = e^(2 pi i / 3)`. Then `z = (u + i sqrt 3 v) / 2` with the integers `u = 2 s0 - s1 - s2`, `v = s1 - s2`, and one tick of `RingClocks.ringStep` satisfies, with no square root and no division,
- `tick_u`, `tick_v`: `2 u' = u + 3 v` and `2 v' = v - u`. That is `z' = e^(-i pi/3) z`, a turn by a sixth of a turn (minus 60 degrees), linear on the readout;
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.RotorSixth

open TopDown.Floor.RingClocks

/-- A bit read as a sign: a one is `+1`, a nought `-1`. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

/-- First real coordinate of the colour readout, times two. -/
def u (x : Fin 3 → Bool) : ℤ := 2 * sg (x 0) - sg (x 1) - sg (x 2)
/-- Second real coordinate of the colour readout, over `sqrt 3`, times two. -/
def v (x : Fin 3 → Bool) : ℤ := sg (x 1) - sg (x 2)

theorem tick_u (x : Fin 3 → Bool) : 2 * u (ringStep x) = u x + 3 * v x := by
  revert x; decide

theorem tick_v (x : Fin 3 → Bool) : 2 * v (ringStep x) = v x - u x := by
  revert x; decide

theorem norm_values (x : Fin 3 → Bool) : u x ^ 2 + 3 * v x ^ 2 = 0 ∨ u x ^ 2 + 3 * v x ^ 2 = 16 := by
  revert x; decide

theorem three_ticks_flip (x : Fin 3 → Bool) :
    u (ringStep^[3] x) = - u x ∧ v (ringStep^[3] x) = - v x := by
  revert x; decide

end TopDown.Floor.RotorSixth
