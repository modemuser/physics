import Mathlib

/-!
# The field of a body in steady motion, to first order in its speed (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-078
**Shows:**
- Formalises top-down statements including boost_cross, boost_null, boost_null_against, offset_carries, offset_wanted, wanted_series.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.MovingBody

variable {R : Type*} [CommRing R]

/-- The change of frame `dt ↦ dt + v·dx`, `dx ↦ dx + v·dt`, to first order in `v`: the mixed part of
the metric is `(L² − N²) v`. (The body then moves with velocity `−v`.) -/
theorem boost_cross (N L dt dx v : R) (hv : v ^ 2 = 0) :
    -N ^ 2 * (dt + v * dx) ^ 2 + L ^ 2 * (dx + v * dt) ^ 2
      = -N ^ 2 * dt ^ 2 + L ^ 2 * dx ^ 2 + 2 * (L ^ 2 - N ^ 2) * v * (dt * dx) := by
  linear_combination (-N ^ 2 * dx ^ 2 + L ^ 2 * dt ^ 2) * hv

/-- Light along the motion. With `N = c·L` and the mixed part `−(L² − N²) V` of a body moving with
velocity `V`, the speed `c + (1 − c²) V` is null to first order in `V`. -/
theorem boost_null (c L V : R) (hV : V ^ 2 = 0) :
    -(c * L) ^ 2 + 2 * (-(L ^ 2 - (c * L) ^ 2) * V) * (c + (1 - c ^ 2) * V)
      + L ^ 2 * (c + (1 - c ^ 2) * V) ^ 2 = 0 := by
  linear_combination (-L ^ 2 * (1 - c ^ 2) ^ 2) * hV

/-- Light against the motion: the speed is `c − (1 − c²) V` (measured as a positive number). -/
theorem boost_null_against (c L V : R) (hV : V ^ 2 = 0) :
    -(c * L) ^ 2 + 2 * (-(L ^ 2 - (c * L) ^ 2) * V) * (-(c - (1 - c ^ 2) * V))
      + L ^ 2 * (c - (1 - c ^ 2) * V) ^ 2 = 0 := by
  linear_combination (-L ^ 2 * (1 - c ^ 2) ^ 2) * hV

/-- On the lattice, light with an offset `F` per cell obeys `s (1 + c F) = c`; to first order in `F`
its speed is `c − c² F`. -/
theorem offset_carries (c F : R) (hF : F ^ 2 = 0) : (c - c ^ 2 * F) * (1 + c * F) = c := by
  linear_combination (-c ^ 3) * hF

/-- The offset a moving body's field needs: with `F = −(1/c² − 1) V` the lattice's speed `c − c² F`
is the boosted field's `c + (1 − c²) V`. Here `ci` is the inverse of `c`. -/
theorem offset_wanted (c ci V : R) (hc : c * ci = 1) :
    c - c ^ 2 * (-(ci ^ 2 - 1) * V) = c + (1 - c ^ 2) * V := by
  linear_combination V * (c * ci + 1) * hc

/-- With paper one's clock and ruler, `N = (1 − u)/(1 + u)`, `L = (1 + u)²`, `u = U/2`:
`(1/c² − 1)(1 − u)² = (1 + u)⁶ − (1 − u)²`, and this is `u (8 + 14u + 20u² + 15u³ + 6u⁴ + u⁵)`.
So the offset wanted begins `8u = 4U` and its next term is `30u² = (15/2) U²`. -/
theorem wanted_series (u : R) :
    (1 + u) ^ 6 - (1 - u) ^ 2 = u * (8 + 14 * u + 20 * u ^ 2 + 15 * u ^ 3 + 6 * u ^ 4 + u ^ 5) := by
  ring

/-- The same up to second order: `(1 + u)⁶ − (1 − u)² − (8u + 30u²)(1 − u)²` has a factor `u³`. -/
theorem wanted_second_order (u : R) :
    (1 + u) ^ 6 - (1 - u) ^ 2 - (8 * u + 30 * u ^ 2) * (1 - u) ^ 2
      = u ^ 3 * (72 - 15 * u + 6 * u ^ 2 + u ^ 3) := by
  ring

end TopDown.Einstein.MovingBody
