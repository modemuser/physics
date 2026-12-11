import Mathlib

/-!
# The inside holds no more of a signal than the signal: for a box, a consequence of the rule (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-024, WAL-025
**Shows:**
- Formalises top-down statements including place_keeps_squares, inside_no_more, pair_steady_size, pair_eight, link_from_fields, rest_through_link.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Below one at every pitch is not proven; no reason for it is known.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Region.RegionSignal

/-- **A meeting place keeps the sum of squares.** -/
theorem place_keeps_squares {κ : Type*} [Fintype κ] (f : κ → ℝ) (q : ℝ) (hq : q ≠ 0)
    (hcard : (Fintype.card κ : ℝ) = q) :
    ∑ e, (2 / q * ∑ e, f e - f e) ^ 2 = ∑ e, f e ^ 2 := by
  set S := ∑ e, f e with hS
  have h : ∀ e, (2 / q * S - f e) ^ 2 = (2 / q * S) ^ 2 - 2 * (2 / q * S) * f e + f e ^ 2 := by
    intro e; ring
  simp only [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard, ← Finset.mul_sum, ← hS]
  field_simp; ring

/-- **The inside holds no more than it held plus the signal put in.** -/
theorem inside_no_more (inside' sent inside put : ℝ) (h : inside' + sent = inside + put)
    (hs : 0 ≤ sent) : inside' ≤ inside + put := by linarith

/-- **A pair of places**: the steady size on the inner link for a steady signal of size one. -/
theorem pair_steady_size (q : ℝ) (hq : q ≠ 0) (hq1 : q - 1 ≠ 0) :
    (2 / q) / (1 - (1 - 2 / q) ^ 2) = q / (2 * (q - 1)) := by
  have h : 1 - (1 - 2 / q) ^ 2 = 4 * (q - 1) / q ^ 2 := by field_simp; ring
  rw [h]; field_simp; ring

/-- On eight links: four sevenths. -/
theorem pair_eight : (8 : ℝ) / (2 * (8 - 1)) = 4 / 7 := by norm_num

/-! ## One inner link, at rest (from the former file WrapWall) -/

/-- **The two amounts on a link from the fields at its ends.** `w` is one tick's turn of the
steady signal; `a` leaves `x` for `y`, `b` leaves `y` for `x`. -/
theorem link_from_fields (a b Vx Vy w : ℂ) (h1 : a + w * b = Vx) (h2 : b + w * a = Vy)
    (hw : 1 - w ^ 2 ≠ 0) : a = (Vx - w * Vy) / (1 - w ^ 2) := by
  rw [eq_div_iff hw]; linear_combination h1 - w * h2

/-- **At rest, through a link that parts the box in two.** `a` passes on, `b` comes back; the
box's field is `2/Q` for a signal of one; the net passed on is the net put in on the signal's
side, `2 − Q_x·V`. -/
theorem rest_through_link (a b V Q Qx : ℝ) (hQ : Q ≠ 0) (hV : V = 2 / Q) (hs : a + b = V)
    (hf : a - b = 2 - Qx * V) : a = 1 - (Qx - 1) / Q := by
  have : a = (V + 2 - Qx * V) / 2 := by linarith
  rw [this, hV]; field_simp; ring

theorem rest_below_one (Q Qx : ℝ) (hQ : 0 < Q) (hx : 1 < Qx) : 1 - (Qx - 1) / Q < 1 := by
  have : 0 < (Qx - 1) / Q := div_pos (by linarith) hQ
  linarith

/-- A row of `L` places of eight links, the signal on an outer link of an end place. -/
theorem row_rest (L : ℝ) (hL : 0 < L) :
    1 - ((7 : ℝ) - 1) / (6 * L + 2) = (3 * L - 2) / (3 * L + 1) := by
  have h1 : 6 * L + 2 ≠ 0 := by positivity
  have h2 : 3 * L + 1 ≠ 0 := by positivity
  field_simp; ring

end TopDown.Region.RegionSignal
