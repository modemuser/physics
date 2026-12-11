import Mathlib
import TopDown.Region.RegionSignal

/-!
# The region's balance of squares, from the one-place balance (WAL-024) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-024
**Shows:**
- `place_balance`: for each place, the squares sent out are the squares that arrived.
- `region_balance`: for any finite set `R` of places, squares inside after the tick plus squares sent out over the links crossing the edge equal squares inside before plus squares put in over the links crossing the edge.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Region.RegionBalance

open Finset TopDown.Region.RegionSignal

variable {ι L : Type*} [Fintype L] [DecidableEq ι]

/-- A net: links with ends and a reverse. -/
structure Net (ι L : Type*) where
  src : L → ι
  dst : L → ι
  rev : L → L
  src_rev : ∀ l, src (rev l) = dst l
  dst_rev : ∀ l, dst (rev l) = src l
  rev_rev : ∀ l, rev (rev l) = l

/-- The rule of one tick: `x` before, `x'` after; every link `m` leaves its start place with
twice the mean of what arrived there, less what arrived on its reverse. -/
def Rule (N : Net ι L) (q : ℝ) (x x' : L → ℝ) : Prop :=
  ∀ m, x' m = 2 / q * ∑ l ∈ univ.filter (fun l => N.dst l = N.src m), x l - x (N.rev m)

/-- `place_keeps_squares` for the arriving links given as a finset. -/
theorem finset_keeps_squares (S : Finset L) (x : L → ℝ) (q : ℝ) (hq : q ≠ 0)
    (hcard : (S.card : ℝ) = q) :
    ∑ l ∈ S, (2 / q * ∑ l ∈ S, x l - x l) ^ 2 = ∑ l ∈ S, x l ^ 2 := by
  have := place_keeps_squares (κ := S) (fun e => x e) q hq (by rw [Fintype.card_coe]; exact hcard)
  rw [Finset.sum_coe_sort S (fun l => x l)] at this
  rw [Finset.sum_coe_sort S (fun l => (2 / q * ∑ l ∈ S, x l - x l) ^ 2)] at this
  rw [Finset.sum_coe_sort S (fun l => x l ^ 2)] at this
  exact this

/-- **One place**: squares sent out equal squares that arrived. -/
theorem place_balance (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (x x' : L → ℝ)
    (hr : Rule N q x x') (p : ι)
    (hcard : ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) :
    ∑ m ∈ univ.filter (fun m => N.src m = p), x' m ^ 2
      = ∑ l ∈ univ.filter (fun l => N.dst l = p), x l ^ 2 := by
  have h1 : ∑ m ∈ univ.filter (fun m => N.src m = p), x' m ^ 2
      = ∑ l ∈ univ.filter (fun l => N.dst l = p), x' (N.rev l) ^ 2 := by
    symm
    refine Finset.sum_nbij' N.rev N.rev ?_ ?_ ?_ ?_ ?_
    · intro l hl; simp only [mem_filter, mem_univ, true_and] at hl ⊢; rw [N.src_rev, hl]
    · intro l hl; simp only [mem_filter, mem_univ, true_and] at hl ⊢; rw [N.dst_rev, hl]
    · intro l _; exact N.rev_rev l
    · intro l _; exact N.rev_rev l
    · intro l _; rfl
  have h2 : ∀ l ∈ univ.filter (fun l => N.dst l = p),
      x' (N.rev l) ^ 2 = (2 / q * ∑ l ∈ univ.filter (fun l => N.dst l = p), x l - x l) ^ 2 := by
    intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    rw [hr (N.rev l), N.src_rev, hl, N.rev_rev]
  rw [h1, Finset.sum_congr rfl h2]
  exact finset_keeps_squares (univ.filter (fun l => N.dst l = p)) x q hq hcard

/-- Sum over the links arriving in `R` is the sum over places of `R` of their arriving links. -/
theorem sum_dst (N : Net ι L) (R : Finset ι) (g : L → ℝ) :
    ∑ p ∈ R, ∑ l ∈ univ.filter (fun l => N.dst l = p), g l
      = ∑ l ∈ univ.filter (fun l => N.dst l ∈ R), g l := by
  have := Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun l => N.dst l ∈ R)) (t := R)
    (g := N.dst) (fun l hl => (mem_filter.mp hl).2) g
  rw [← this]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext l; simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact ⟨by rw [h]; exact hp, h⟩
  · intro h; exact h.2

theorem sum_src (N : Net ι L) (R : Finset ι) (g : L → ℝ) :
    ∑ p ∈ R, ∑ m ∈ univ.filter (fun m => N.src m = p), g m
      = ∑ m ∈ univ.filter (fun m => N.src m ∈ R), g m := by
  have := Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun l => N.src l ∈ R)) (t := R)
    (g := N.src) (fun l hl => (mem_filter.mp hl).2) g
  rw [← this]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext l; simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact ⟨by rw [h]; exact hp, h⟩
  · intro h; exact h.2

/-- **The region's balance of squares.** Inside after plus sent out over the edge equals inside
before plus put in over the edge. Links inside cancel. -/
theorem region_balance (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (x x' : L → ℝ)
    (hr : Rule N q x x') (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) :
    ∑ l ∈ univ.filter (fun l => N.dst l ∈ R), x' l ^ 2
      + ∑ l ∈ univ.filter (fun l => N.src l ∈ R ∧ N.dst l ∉ R), x' l ^ 2
    = ∑ l ∈ univ.filter (fun l => N.dst l ∈ R), x l ^ 2
      + ∑ l ∈ univ.filter (fun l => N.src l ∉ R ∧ N.dst l ∈ R), x' l ^ 2 := by
  have hsum : ∑ m ∈ univ.filter (fun m => N.src m ∈ R), x' m ^ 2
      = ∑ l ∈ univ.filter (fun l => N.dst l ∈ R), x l ^ 2 := by
    rw [← sum_src, ← sum_dst]
    exact Finset.sum_congr rfl (fun p _ => place_balance N q hq x x' hr p (hcard p))
  have hA : ∑ m ∈ univ.filter (fun m => N.src m ∈ R), x' m ^ 2
      = ∑ l ∈ univ.filter (fun l => N.src l ∈ R ∧ N.dst l ∈ R), x' l ^ 2
        + ∑ l ∈ univ.filter (fun l => N.src l ∈ R ∧ N.dst l ∉ R), x' l ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (univ.filter (fun m => N.src m ∈ R))
      (fun m => N.dst m ∈ R)]
    simp only [Finset.filter_filter]
  have hB : ∑ l ∈ univ.filter (fun l => N.dst l ∈ R), x' l ^ 2
      = ∑ l ∈ univ.filter (fun l => N.src l ∈ R ∧ N.dst l ∈ R), x' l ^ 2
        + ∑ l ∈ univ.filter (fun l => N.src l ∉ R ∧ N.dst l ∈ R), x' l ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (univ.filter (fun m => N.dst m ∈ R))
      (fun m => N.src m ∈ R)]
    simp only [Finset.filter_filter]
    congr 2 <;> ext l <;> simp [and_comm]
  rw [hB]; linarith

/-- **`inside_no_more` with its hypothesis discharged**: for any finite region of any such net,
the squares inside after a tick are at most those before plus those put in over the edge. -/
theorem region_inside_no_more (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (x x' : L → ℝ)
    (hr : Rule N q x x') (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) :
    ∑ l ∈ univ.filter (fun l => N.dst l ∈ R), x' l ^ 2
      ≤ ∑ l ∈ univ.filter (fun l => N.dst l ∈ R), x l ^ 2
        + ∑ l ∈ univ.filter (fun l => N.src l ∉ R ∧ N.dst l ∈ R), x' l ^ 2 :=
  inside_no_more _ _ _ _ (region_balance N q hq x x' hr R hcard)
    (Finset.sum_nonneg (fun l _ => sq_nonneg _))

end TopDown.Region.RegionBalance
