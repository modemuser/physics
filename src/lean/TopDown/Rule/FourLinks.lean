import Mathlib

/-!
# Four links a place: the tick built from one event (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-049, BOT-051, BOT-086
**Shows:**
- Formalises top-down statements including first_wire_is_sum, tick_is_rule, field_tick, body_tick, meet_twice, meet_keeps_squares.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.FourLinks

variable {A : Type*} [CommRing A]

/-- **The one event**: two in, two out: the sum and the difference. -/
def meet (p : A × A) : A × A := (p.1 + p.2, p.1 - p.2)

/-- Four wires at a place. -/
abbrev Four (A : Type*) := A × A × A × A

/-- First round: wires 1 and 3 meet, wires 2 and 4 meet. -/
def round1 (x : Four A) : Four A :=
  ((meet (x.1, x.2.2.1)).1, (meet (x.2.1, x.2.2.2)).1, (meet (x.1, x.2.2.1)).2,
    (meet (x.2.1, x.2.2.2)).2)

/-- Second round: wires 1 and 2 meet, wires 3 and 4 meet. -/
def round2 (x : Four A) : Four A :=
  ((meet (x.1, x.2.1)).1, (meet (x.1, x.2.1)).2, (meet (x.2.2.1, x.2.2.2)).1,
    (meet (x.2.2.1, x.2.2.2)).2)

/-- A turn on each single wire: `a` on the first (after two rounds it carries the sum), `b` on
the other three. -/
def turn (a b : A) (x : Four A) : Four A := (a * x.1, b * x.2.1, b * x.2.2.1, b * x.2.2.2)

/-- **The tick at a place**: two rounds, turns, two rounds. -/
def tick (a b : A) (x : Four A) : Four A := round1 (round2 (turn a b (round2 (round1 x))))

/-- The sum of the four. -/
def total (x : Four A) : A := x.1 + x.2.1 + x.2.2.1 + x.2.2.2

/-- After two rounds the first wire carries the sum of the four. -/
theorem first_wire_is_sum (x : Four A) : (round2 (round1 x)).1 = total x := by
  simp only [round1, round2, meet, total]
  ring

/-- **The tick is the rule**: `(a − b)·(sum) + 4·b·(own)` on every wire. -/
theorem tick_is_rule (a b : A) (x : Four A) :
    tick a b x = ((a - b) * total x + 4 * b * x.1, (a - b) * total x + 4 * b * x.2.1,
      (a - b) * total x + 4 * b * x.2.2.1, (a - b) * total x + 4 * b * x.2.2.2) := by
  simp only [tick, round1, round2, turn, meet, total, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **The field**: the sum keeps its sign, each difference flips: four times
`(2/4)·(sum) − (own)`. -/
theorem field_tick (x : Four A) :
    tick 1 (-1) x = (2 * total x - 4 * x.1, 2 * total x - 4 * x.2.1, 2 * total x - 4 * x.2.2.1,
      2 * total x - 4 * x.2.2.2) := by
  rw [tick_is_rule]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **A body**: the sum turned back by `θ`, each difference turned forward and flipped: four
times `(2cos θ/4)·(sum) − e^{iθ}·(own)`. -/
theorem body_tick (θ : ℂ) (x : Four ℂ) :
    tick (Complex.exp (-θ * Complex.I)) (-Complex.exp (θ * Complex.I)) x =
      (2 * Complex.cos θ * total x - 4 * Complex.exp (θ * Complex.I) * x.1,
        2 * Complex.cos θ * total x - 4 * Complex.exp (θ * Complex.I) * x.2.1,
        2 * Complex.cos θ * total x - 4 * Complex.exp (θ * Complex.I) * x.2.2.1,
        2 * Complex.cos θ * total x - 4 * Complex.exp (θ * Complex.I) * x.2.2.2) := by
  rw [tick_is_rule, Complex.two_cos]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **An event straight after itself undoes it.** -/
theorem meet_twice (p : A × A) : meet (meet p) = (2 * p.1, 2 * p.2) := by
  simp only [meet, Prod.mk.injEq]
  constructor <;> ring

/-- **The event keeps the squares** (twice their sum; with `1/√2` on each output, their sum). -/
theorem meet_keeps_squares (p : A × A) :
    (meet p).1 ^ 2 + (meet p).2 ^ 2 = 2 * (p.1 ^ 2 + p.2 ^ 2) := by
  simp only [meet]
  ring

/-- **A flip before an event is the event with its outputs exchanged.** -/
theorem flip_is_which_way (p : A × A) : meet (p.1, -p.2) = ((meet p).2, (meet p).1) := by
  simp only [meet, Prod.mk.injEq]
  constructor <;> ring

/-! ## Eight links from two fours

Two fours, the two rounds in each; then one more
event: the two sum wires meet. Turns; and back. -/

/-- **The tick at a place of eight links, from two fours.** The two rounds in each four; the two
sum wires meet (a third round, one event); `a` on the sum of all eight, `b` on the other seven
wires; the same events back. (The `2` on the six wires that do not meet a third time stands for
the two factors `1/√2` the other two wires get from their two extra events; with `1/√2` on
every output of every event there is no such factor.) -/
def tick8 (a b : A) (x y : Four A) : Four A × Four A :=
  let u := round2 (round1 x)
  let v := round2 (round1 y)
  let s := meet (u.1, v.1)
  let t := meet (a * s.1, b * s.2)
  (round1 (round2 (t.1, 2 * b * u.2.1, 2 * b * u.2.2.1, 2 * b * u.2.2.2)),
    round1 (round2 (t.2, 2 * b * v.2.1, 2 * b * v.2.2.1, 2 * b * v.2.2.2)))

/-- **It is the rule for eight links**: `(a − b)·(sum of the eight) + 8·b·(own)` on every wire.
With `a = 1`, `b = −1`: eight times `(2/8)·(sum) − (own)`. -/
theorem tick8_is_rule (a b : A) (x y : Four A) :
    tick8 a b x y =
      (((a - b) * (total x + total y) + 8 * b * x.1, (a - b) * (total x + total y) + 8 * b * x.2.1,
          (a - b) * (total x + total y) + 8 * b * x.2.2.1,
          (a - b) * (total x + total y) + 8 * b * x.2.2.2),
        ((a - b) * (total x + total y) + 8 * b * y.1, (a - b) * (total x + total y) + 8 * b * y.2.1,
          (a - b) * (total x + total y) + 8 * b * y.2.2.1,
          (a - b) * (total x + total y) + 8 * b * y.2.2.2)) := by
  simp only [tick8, round1, round2, meet, total, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Two four-link ticks side by side, but with the two sum wires exchanged between the rounds. -/
def twoFoursExchanged (x y : Four A) : Four A × Four A :=
  let u := round2 (round1 x)
  let v := round2 (round1 y)
  (round1 (round2 (v.1, -u.2.1, -u.2.2.1, -u.2.2.2)),
    round1 (round2 (u.1, -v.2.1, -v.2.2.1, -v.2.2.2)))

/-- **For the field the third round only exchanges the two sums**: the eight-link tick is twice
"two four-link ticks with their sum wires exchanged". -/
theorem eight_is_two_fours_exchanged (x y : Four A) :
    tick8 1 (-1) x y =
      (((2 : A) * (twoFoursExchanged x y).1.1, 2 * (twoFoursExchanged x y).1.2.1,
          2 * (twoFoursExchanged x y).1.2.2.1, 2 * (twoFoursExchanged x y).1.2.2.2),
        (2 * (twoFoursExchanged x y).2.1, 2 * (twoFoursExchanged x y).2.2.1,
          2 * (twoFoursExchanged x y).2.2.2.1, 2 * (twoFoursExchanged x y).2.2.2.2)) := by
  simp only [tick8, twoFoursExchanged, round1, round2, meet, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> ring

end TopDown.Rule.FourLinks
