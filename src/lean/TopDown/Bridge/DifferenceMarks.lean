import Mathlib
import TopDown.Bridge.SignedCounts
import TopDown.Floor.RingClocks

/-!
# What a mark sees of a signed count: one wire the first power, one meeting the square; a threshold a step; and a ring of NOTs read along time (BOT-317, BOT-318) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-329, BOT-330
**Shows:**
- `mark_wire`: twice the noughts of a bundle is its wires plus its signed count. One wire picked from a bundle shows the amount to the first power.
- `mark_meeting`: twice the agreements in the grid of all ordered pairs (self-pairs in) is the square of the wires plus the square of the signed count. One meeting picked from the grid shows the square, on a background of a half.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- The ring is put in (BOT-223). The lap's sum is formed by a counter at the place, put in (a counter of ones is monotone and buildable of boolean nodes; the minus comes from the ring).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Bridge.DifferenceMarks

open TopDown.Floor.MeetingCount (sgn)
open TopDown.Bridge.SignedCounts
open TopDown.Floor.RingClocks (ringStep oddRing_half_on)

/-- **One wire sees the first power.** -/
theorem mark_wire (A : List Bool) : 2 * (A.count false : ℤ) = A.length + sc A := by
  induction A with
  | nil => simp
  | cons a A ih =>
    cases a <;> simp [sgn] at ih ⊢ <;> linarith

/-- **One meeting sees the square**, on a background of a half. -/
theorem mark_meeting (A : List Bool) :
    2 * ((grid xor A A).count false : ℤ) = (A.length : ℤ) ^ 2 + sc A ^ 2 := by
  rw [mark_wire, grid_square, grid_length]; push_cast; ring

/-- The cross grid of two bundles: sizes' product plus counts' product. -/
theorem mark_cross (P Q : List Bool) :
    2 * ((grid xor P Q).count false : ℤ) = (P.length : ℤ) * Q.length + sc P * sc Q := by
  rw [mark_wire, grid_xor, grid_length]; push_cast; ring

/-- **A cross meeting marks exactly one port.** -/
theorem cross_exclusive (P Q : List Bool) : grid xor P (flip Q) = flip (grid xor P Q) := by
  induction P with
  | nil => simp [grid, SignedCounts.flip]
  | cons a P ih =>
    rw [grid_cons, grid_cons, ih]
    simp only [SignedCounts.flip, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro b _
    cases a <;> cases b <;> rfl

/-- A comparator at balance: more noughts than ones. -/
def fires (A : List Bool) : Prop := 0 < sc A

/-- **Both paths open**: the dark port never fires; the bright one fires exactly for a source
above nothing. -/
theorem comparator_both_open (S V : List Bool) (hV : sc V = 0) :
    ¬ fires (dark (S ++ V) (S ++ flip V)) ∧
    (fires (bright (S ++ V) (S ++ flip V)) ↔ 0 < sc S) := by
  unfold fires bright dark
  simp only [sc_append, sc_flip, hV]
  constructor
  · intro h; linarith
  · constructor <;> intro h <;> linarith

/-- **Second path shut**: the two ports fire together. -/
theorem comparator_second_shut (S V Z : List Bool) (hV : sc V = 0) (hZ : sc Z = 0) :
    fires (bright (S ++ V) Z) ↔ fires (dark (S ++ V) Z) := by
  unfold fires bright dark
  simp only [sc_append, sc_flip, hV, hZ]
  constructor <;> intro h <;> linarith

/-- **First path shut**: the bright port fires for a source above nothing, the dark port for a
source below nothing; never both. -/
theorem comparator_first_shut (S V Z : List Bool) (hV : sc V = 0) (hZ : sc Z = 0) :
    (fires (bright Z (S ++ flip V)) ↔ 0 < sc S) ∧
    (fires (dark Z (S ++ flip V)) ↔ sc S < 0) := by
  unfold fires bright dark
  simp only [sc_append, sc_flip, hV, hZ]
  constructor <;> constructor <;> intro h <;> linarith

/-! ## A ring of NOTs read along time -/

/-- **One gate over two ticks** holds its own wire less its neighbour's. -/
theorem ring_two_ticks {m : ℕ} (x : Fin (m + 1) → Bool) (i : Fin (m + 1)) :
    sgn (x i) + sgn ((ringStep x) i) = sgn (x i) - sgn (x (i - 1)) := by
  have : (ringStep x) i = !(x (i - 1)) := by simp [ringStep]
  rw [this, sgn_not]; ring

/-- **An odd ring over two laps is balanced** at every gate, from every start. -/
theorem oddRing_two_laps_nought {m : ℕ} (ho : Odd (m + 1)) (x : Fin (m + 1) → Bool)
    (i : Fin (m + 1)) (t0 : ℕ) :
    ∑ t ∈ Finset.range (2 * (m + 1)), sgn ((ringStep^[t0 + t] x) i) = 0 := by
  have hs : ∀ b : Bool, sgn b = 1 - 2 * (b.toNat : ℤ) := by
    intro b; cases b <;> simp [sgn]
  have h := congrArg (Nat.cast : ℕ → ℤ) (oddRing_half_on ho x i t0)
  push_cast at h
  simp only [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, h]
  simp

end TopDown.Bridge.DifferenceMarks
