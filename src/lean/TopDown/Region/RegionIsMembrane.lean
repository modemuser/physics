import Mathlib
import TopDown.Region.RegionSettles

/-!
# Is a region's writing back the membrane's reading seen from the inside? (WAL-074, WAL-027) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-135
**Shows:**
- `tick_local`: the amount a place sends on a link depends only on what arrived at that place.
- `side_step`: for a link sent from `S`, the tick is the tick of `ownInner S x` plus the tick of `readInto S x`. The second term is the writing back (WAL-074).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Region.RegionIsMembrane

open Finset TopDown.Region.RegionBalance TopDown.Region.RegionSettles

variable {ι L : Type*} [Fintype L] [DecidableEq ι]

/-- A side's own state: the amounts on the links its places send on. -/
def sideState (N : Net ι L) (S : Finset ι) (x : L → ℝ) : L → ℝ :=
  fun l => if N.src l ∈ S then x l else 0

/-- The amounts on the links with both ends in `S`. -/
def ownInner (N : Net ι L) (S : Finset ι) (x : L → ℝ) : L → ℝ :=
  fun l => if N.src l ∈ S ∧ N.dst l ∈ S then x l else 0

/-- What `S` takes in: the amounts on the links from a place not in `S` into a place of `S`. -/
def readInto (N : Net ι L) (S : Finset ι) (x : L → ℝ) : L → ℝ :=
  fun l => if N.src l ∉ S ∧ N.dst l ∈ S then x l else 0

/-- **The tick is local**: what a place sends depends only on what arrived at it. -/
theorem tick_local (N : Net ι L) (q : ℝ) (x y : L → ℝ) (m : L)
    (h : ∀ l, N.dst l = N.src m → x l = y l) : tick N q x m = tick N q y m := by
  unfold tick
  have h1 : ∑ l ∈ univ.filter (fun l => N.dst l = N.src m), x l
      = ∑ l ∈ univ.filter (fun l => N.dst l = N.src m), y l := by
    refine Finset.sum_congr rfl (fun l hl => h l ?_)
    simpa using hl
  rw [h1, h (N.rev m) (N.dst_rev m)]

/-- **A side's step: its own inner amounts, and what it takes in from the other side.** -/
theorem side_step (N : Net ι L) (q : ℝ) (S : Finset ι) (x : L → ℝ) (m : L)
    (hm : N.src m ∈ S) :
    tick N q x m = tick N q (ownInner N S x) m + tick N q (readInto N S x) m := by
  rw [show tick N q (ownInner N S x) m + tick N q (readInto N S x) m
      = (tick N q (ownInner N S x) + tick N q (readInto N S x)) m from rfl, ← tick_add]
  apply tick_local
  intro l hl
  simp only [Pi.add_apply, ownInner, readInto]
  have hd : N.dst l ∈ S := hl ▸ hm
  by_cases hs : N.src l ∈ S <;> simp [hs, hd]

omit [Fintype L] in
/-- What the other side takes in is the amounts on the links out of `S`: the reading of `S`. -/
theorem readInto_compl [Fintype ι] (N : Net ι L) (S : Finset ι) (x : L → ℝ) (l : L) :
    readInto N Sᶜ x l = if N.src l ∈ S ∧ N.dst l ∉ S then x l else 0 := by
  simp [readInto, mem_compl]

/-- **The other side's step**, by the same lemma: its own inner amounts and its reading of what
`S` sends out over the edge. -/
theorem other_side_step [Fintype ι] (N : Net ι L) (q : ℝ) (S : Finset ι) (x : L → ℝ) (m : L)
    (hm : N.src m ∉ S) :
    tick N q x m = tick N q (ownInner N Sᶜ x) m + tick N q (readInto N Sᶜ x) m :=
  side_step N q Sᶜ x m (mem_compl.mpr hm)

/-- **A place sends, in sum, what arrived at it.** -/
theorem place_keeps_sum (N : Net ι L) (q : ℝ) (hq : q ≠ 0)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) (y : L → ℝ) (p : ι) :
    ∑ m ∈ univ.filter (fun m => N.src m = p), tick N q y m
      = ∑ l ∈ univ.filter (fun l => N.dst l = p), y l := by
  have hc : ((univ.filter (fun m => N.src m = p)).card : ℝ) = q := by
    have := sum_rev N (fun _ => (1 : ℝ)) p
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    rw [← this]; exact hcard p
  have hr : ∑ m ∈ univ.filter (fun m => N.src m = p), y (N.rev m)
      = ∑ l ∈ univ.filter (fun l => N.dst l = p), y l := by
    have := sum_rev N (fun l => y (N.rev l)) p
    simp only [N.rev_rev] at this
    exact this.symm
  unfold tick
  have h2 : ∑ m ∈ univ.filter (fun m => N.src m = p),
        (2 / q * ∑ l ∈ univ.filter (fun l => N.dst l = N.src m), y l - y (N.rev m))
      = ∑ m ∈ univ.filter (fun m => N.src m = p),
        (2 / q * ∑ l ∈ univ.filter (fun l => N.dst l = p), y l - y (N.rev m)) :=
    Finset.sum_congr rfl (fun m hm => by rw [(mem_filter.mp hm).2])
  rw [h2, Finset.sum_sub_distrib, hr, Finset.sum_const, nsmul_eq_mul, hc]
  field_simp
  ring

/-- **The writing back at a place of `S`**, summed over the links it sends on, is what came in
over the links from outside `S`. -/
theorem writeBack_at_place (N : Net ι L) (q : ℝ) (hq : q ≠ 0)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q)
    (S : Finset ι) (x : L → ℝ) (p : ι) (hp : p ∈ S) :
    ∑ m ∈ univ.filter (fun m => N.src m = p), tick N q (readInto N S x) m
      = ∑ l ∈ univ.filter (fun l => N.dst l = p ∧ N.src l ∉ S), x l := by
  rw [place_keeps_sum N q hq hcard, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases hd : N.dst l = p
  · subst hd; by_cases hs : N.src l ∈ S <;> simp [readInto, hs, hp]
  · simp [hd]

/-- The filling with one unit on the link `l0` and nothing elsewhere. -/
def unit [DecidableEq L] (l0 : L) : L → ℝ := fun l => if l = l0 then 1 else 0

/-- **A side with a link coming in does not step alone.** No map of its own state gives its
next state. -/
theorem not_alone [DecidableEq L] (N : Net ι L) (q : ℝ) (hq : q ≠ 0)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q)
    (S : Finset ι) (l0 : L) (hs : N.src l0 ∉ S) (hd : N.dst l0 ∈ S) :
    ∀ g : (L → ℝ) → (L → ℝ), ∃ x, sideState N S (tick N q x) ≠ g (sideState N S x) := by
  intro g
  -- the unit filling on `l0`: nothing in `S`'s own state, but something written into `S`
  have hsum := place_keeps_sum N q hq hcard (unit l0) (N.dst l0)
  have hone : ∑ l ∈ univ.filter (fun l => N.dst l = N.dst l0), unit l0 l = 1 := by
    rw [Finset.sum_eq_single l0]
    · simp [unit]
    · intro b _ hb; simp [unit, hb]
    · intro h; simp at h
  rw [hone] at hsum
  obtain ⟨m, hm, hne⟩ : ∃ m ∈ univ.filter (fun m => N.src m = N.dst l0), tick N q (unit l0) m ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at hsum
    norm_num at hsum
  have hmS : N.src m ∈ S := by
    rw [mem_filter] at hm; rw [hm.2]; exact hd
  have hst : sideState N S (unit l0) = 0 := by
    funext l; simp only [sideState, unit, Pi.zero_apply]
    by_cases hl : l = l0
    · subst hl; simp [hs]
    · simp [hl]
  have hst0 : sideState N S (0 : L → ℝ) = 0 := by funext l; simp [sideState]
  have ht0 : tick N q (0 : L → ℝ) = 0 := by funext l; simp [tick]
  by_cases hg : g 0 = 0
  · refine ⟨unit l0, ?_⟩
    rw [hst, hg]
    intro h
    have := congrFun h m
    simp only [sideState, hmS, ite_true, Pi.zero_apply] at this
    exact hne this
  · refine ⟨0, ?_⟩
    rw [hst0, ht0, hst0]
    exact fun h => hg h.symm

/-- **Neither side steps alone** if one link crosses the edge: calling the other side the inside
does not remove the writing back. -/
theorem no_side_alone [Fintype ι] [DecidableEq L] (N : Net ι L) (q : ℝ) (hq : q ≠ 0)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q)
    (S : Finset ι) (l0 : L) (hs : N.src l0 ∈ S) (hd : N.dst l0 ∉ S) :
    (∀ g : (L → ℝ) → (L → ℝ), ∃ x, sideState N S (tick N q x) ≠ g (sideState N S x)) ∧
    (∀ g : (L → ℝ) → (L → ℝ), ∃ x, sideState N Sᶜ (tick N q x) ≠ g (sideState N Sᶜ x)) := by
  refine ⟨not_alone N q hq hcard S (N.rev l0) ?_ ?_, not_alone N q hq hcard Sᶜ l0 ?_ ?_⟩
  · rw [N.src_rev]; exact hd
  · rw [N.dst_rev]; exact hs
  · simpa using hs
  · simpa using hd

/-- **After a tick a side holds what arrived at its places.** -/
theorem count_after (N : Net ι L) (q : ℝ) (hq : q ≠ 0)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) (S : Finset ι)
    (x : L → ℝ) :
    ∑ m ∈ univ.filter (fun m => N.src m ∈ S), tick N q x m
      = ∑ l ∈ univ.filter (fun l => N.dst l ∈ S), x l := by
  rw [← sum_src, ← sum_dst]
  exact Finset.sum_congr rfl (fun p _ => place_keeps_sum N q hq hcard x p)

/-- **A side's gain is what came in over the edge less what went out.** -/
theorem gain_is_crossing (N : Net ι L) (q : ℝ) (hq : q ≠ 0)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) (S : Finset ι)
    (x : L → ℝ) :
    ∑ m ∈ univ.filter (fun m => N.src m ∈ S), tick N q x m
        - ∑ l ∈ univ.filter (fun l => N.src l ∈ S), x l
      = ∑ l ∈ univ.filter (fun l => N.src l ∉ S ∧ N.dst l ∈ S), x l
        - ∑ l ∈ univ.filter (fun l => N.src l ∈ S ∧ N.dst l ∉ S), x l := by
  rw [count_after N q hq hcard]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases hs : N.src l ∈ S <;> by_cases hd : N.dst l ∈ S <;> simp [hs, hd]

/-- **A gain in one side's count is a taking back in the other's.** -/
theorem gain_is_other_loss [Fintype ι] (N : Net ι L) (q : ℝ) (hq : q ≠ 0)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) (S : Finset ι)
    (x : L → ℝ) :
    (∑ m ∈ univ.filter (fun m => N.src m ∈ S), tick N q x m
        - ∑ l ∈ univ.filter (fun l => N.src l ∈ S), x l)
      = -(∑ m ∈ univ.filter (fun m => N.src m ∈ Sᶜ), tick N q x m
        - ∑ l ∈ univ.filter (fun l => N.src l ∈ Sᶜ), x l) := by
  rw [gain_is_crossing N q hq hcard S, gain_is_crossing N q hq hcard Sᶜ]
  simp only [Finset.sum_filter, mem_compl, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases hs : N.src l ∈ S <;> by_cases hd : N.dst l ∈ S <;> simp [hs, hd]

/-- **The writing back, summed over `S`, is what the other side had on its links into `S`.**
Those links are counted in `Sᶜ`'s count before the tick and not after it (`count_after`). -/
theorem writeBack_total (N : Net ι L) (q : ℝ) (hq : q ≠ 0)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) (S : Finset ι)
    (x : L → ℝ) :
    ∑ m ∈ univ.filter (fun m => N.src m ∈ S), tick N q (readInto N S x) m
      = ∑ l ∈ univ.filter (fun l => N.src l ∉ S ∧ N.dst l ∈ S), x l := by
  rw [count_after N q hq hcard]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases hs : N.src l ∈ S <;> by_cases hd : N.dst l ∈ S <;> simp [readInto, hs, hd]

end TopDown.Region.RegionIsMembrane
