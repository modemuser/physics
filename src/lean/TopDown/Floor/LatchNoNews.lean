import Mathlib
import TopDown.Floor.Twist

/-!
# The roof's latch on a ring of one-wire nodes: one lap, no news (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-271
**Shows:**
- `even_rests`: if the flips are even in number, the frame is unchanged by a lap, so from the second lap on every lap has no news: the latch flips every lap, period two laps in the latch, one in the frame. Every start reaches this in one lap (the theorem states the first two laps; later laps follow by applying it again).
- `odd_never_fires`: if the flips are odd in number, the frame comes back swapped (`Twist.odd_lap_complement`), a frame never equals its swap, so from the second lap on the latch never flips; the frames alternate between a frame and its swap (period two laps) and the latch stays where it was.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.LatchNoNews

open TopDown.Floor.Twist Fin.CommRing Function

variable {m : ℕ}

/-- The machine's state: frame, last frame, latch. -/
abbrev St (m : ℕ) := (Fin (m + 1) → ZMod 2) × (Fin (m + 1) → ZMod 2) × ZMod 2

/-- One lap of the latched ring. -/
def lapStep (f : Fin (m + 1) → ZMod 2) (s : St m) : St m :=
  ((twistStep f)^[m + 1] s.1, s.1, s.2.2 + if s.1 = s.2.1 then 1 else 0)

/-- **Even flips: a lap with no news from the second lap on, the latch flips every lap.** -/
theorem even_rests (f : Fin (m + 1) → ZMod 2) (h : parity f = 0) (s : St m) :
    (lapStep f s).1 = s.1 ∧ (lapStep f s).2.1 = s.1 ∧
      lapStep f (lapStep f s) = (s.1, s.1, (lapStep f s).2.2 + 1) := by
  have h1 : (twistStep f)^[m + 1] s.1 = s.1 := even_lap_back f h s.1
  refine ⟨h1, rfl, ?_⟩
  simp [lapStep, h1]

/-- **Odd flips: the frame comes back swapped, so a lap never has no news after the first.** -/
theorem odd_never_fires (f : Fin (m + 1) → ZMod 2) (h : parity f = 1) (s : St m) (k : ℕ) :
    ((lapStep f)^[k + 1] s).2.2 = (lapStep f s).2.2 := by
  have key : ∀ t : St m, t.1 = (fun i => t.2.1 i + 1) →
      (lapStep f t).1 = (fun i => (lapStep f t).2.1 i + 1) ∧ (lapStep f t).2.2 = t.2.2 := by
    intro t ht
    have hne : t.1 ≠ t.2.1 := by
      intro he
      have := congrFun ht 0
      rw [he] at this
      have h2 : t.2.1 0 + 1 = t.2.1 0 + 0 := by rw [← this, add_zero]
      exact absurd (add_left_cancel h2) (by decide)
    refine ⟨?_, ?_⟩
    · simp only [lapStep]
      rw [odd_lap_complement f h]
    · simp [lapStep, hne]
  have step1 : (lapStep f s).1 = (fun i => (lapStep f s).2.1 i + 1) := by
    simp only [lapStep]; rw [odd_lap_complement f h]
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : ∀ k : ℕ, ((lapStep f)^[k + 1] s).1 = (fun i => ((lapStep f)^[k + 1] s).2.1 i + 1) := by
      intro k
      induction k with
      | zero => simpa using step1
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        exact (key _ ihk).1
    rw [Function.iterate_succ_apply' (lapStep f) (k + 1), (key _ (hk k)).2, ih]

end TopDown.Floor.LatchNoNews
