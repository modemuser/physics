import Mathlib

/-!
# A box around several meeting places is one meeting place, at rest (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-021, WAL-022
**Shows:**
- Formalises top-down statements including steady_link, box_at_rest, box_keeps_ticking, two_echo, hidden_sent_back, box_keeps_direction.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Region.RegionAtRest

/-- **A steady inner link**: equal fields at its ends, and its two amounts add up to it. -/
theorem steady_link (Vx Vy A B : ℝ) (hA : A = Vy - B) (hB : B = Vx - A) :
    Vx = Vy ∧ A + B = Vx := by
  constructor <;> linarith

/-- **A box at rest is one meeting place with `Q` links.** -/
theorem box_at_rest {ι : Type*} [Fintype ι] (q a I : ι → ℝ) (V Q nI : ℝ) (hQ : Q ≠ 0)
    (hnode : ∀ x, q x / 2 * V = a x + I x) (hinner : ∑ x, I x = nI * V)
    (hcount : ∑ x, q x = Q + 2 * nI) : V = 2 / Q * ∑ x, a x := by
  have h : ∑ x, q x / 2 * V = ∑ x, a x + ∑ x, I x := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => hnode x
  have h2 : ∑ x, q x / 2 * V = (∑ x, q x) / 2 * V := by
    rw [Finset.sum_div, Finset.sum_mul]
  rw [h2, hcount, hinner] at h
  field_simp
  linarith

/-- **The box keeps the ticking**: over `Q` outer links, `V` less what came in adds up to what
came in. -/
theorem box_keeps_ticking {κ : Type*} [Fintype κ] (f : κ → ℝ) (V Q : ℝ) (hQ : Q ≠ 0)
    (hcard : (Fintype.card κ : ℝ) = Q) (hV : V = 2 / Q * ∑ e, f e) :
    ∑ e, (V - f e) = ∑ e, f e := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hV]
  field_simp; ring

/-- **The echo in a box of two.** `a`, `b` come in from outside at the two places, `A`, `B` are
the inner amounts; a change `δ` of `B` changes the next `A` by `−(1 − 2/q)·δ`. -/
theorem two_echo (q b B δ : ℝ) :
    (2 / q * (b + (B + δ)) - (B + δ)) - (2 / q * (b + B) - B) = -(1 - 2 / q) * δ := by
  ring

/-- **What adds up to nothing is sent back with a minus sign.** -/
theorem hidden_sent_back {κ : Type*} [Fintype κ] (f : κ → ℝ) (q : ℝ) (h : ∑ e, f e = 0)
    (e : κ) : 2 / q * ∑ e, f e - f e = -f e := by
  rw [h]; ring

/-! ## Direction, and the sum over ticks (from the former file WrapWall) -/

/-- **A box at rest keeps the direction.** `n e` is the direction the amount on outer link `e`
comes in along; what is sent back goes the other way. The directions of a box's outer links
add up to nothing (every place's links do, and an inner link counts once each way). -/
theorem box_keeps_direction {κ : Type*} [Fintype κ] (f : κ → ℝ) (n : κ → Fin 3 → ℝ) (V : ℝ)
    (hn : ∀ i, ∑ e, n e i = 0) (i : Fin 3) :
    ∑ e, (V - f e) * -(n e i) = ∑ e, f e * n e i := by
  have h : ∀ e, (V - f e) * -(n e i) = f e * n e i - V * n e i := fun e => by ring
  simp only [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hn i]; ring

/-- **Summed over ticks a link obeys the rule of a link at rest**, up to what is on it at the
start and the end. -/
theorem summed_link (A B Vy : ℕ → ℝ) (h : ∀ t, A (t + 1) = Vy t - B t) (N : ℕ) :
    ∑ t ∈ Finset.range N, A t + A N - A 0 =
      ∑ t ∈ Finset.range N, Vy t - ∑ t ∈ Finset.range N, B t := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [h N]

end TopDown.Region.RegionAtRest
