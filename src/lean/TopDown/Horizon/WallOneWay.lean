import Mathlib
import TopDown.Region.RegionSplit

/-!
# What arrives never stays: the scattering makes no wall one-way (WAL-074) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-139
**Shows:**
- Formalises top-down statements including arrival_goes_abstract, arrival_goes_to_nothing, tick_keeps_squares, tick_keeps_meeting, kept_tick_is_echo, arrival_goes.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.WallOneWay

open Finset Filter Topology TopDown.Region.RegionBalance TopDown.Region.RegionSettles TopDown.Region.RegionLoops
  TopDown.Region.RegionSplit

/-! ## Any step that keeps squares -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ E _ x y

/-- **What arrives goes**, for any step `U` that keeps squares and any `T` that never adds
squares and agrees with `U` on what `T` keeps. -/
theorem arrival_goes_abstract (U T : E →ₗ[ℝ] E) (hU : ∀ v, ‖U v‖ = ‖v‖)
    (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (hkept : ∀ y ∈ stayPart T hT, U y = T y)
    (c a : E) (hc : ∀ k ∈ stayPart T hT, ⟪c, k⟫ = 0)
    (ha : ∀ k ∈ stayPart T hT, ⟪a, k⟫ = ⟪U c, k⟫) :
    a ∈ (stayPart T hT)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro k hk
  obtain ⟨y, hy, rfl⟩ := stay_onto T hT k hk
  rw [ha _ hk, ← hkept y hy]
  have hU' : ∀ v, ‖U v‖ ≤ ‖v‖ := fun v => (hU v).le
  rw [inner_of_norm_eq U hU' (hU c) y]
  exact hc y hy

/-- So what arrives goes to nothing under `T`. -/
theorem arrival_goes_to_nothing (U T : E →ₗ[ℝ] E) (hU : ∀ v, ‖U v‖ = ‖v‖)
    (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (hkept : ∀ y ∈ stayPart T hT, U y = T y)
    (c a : E) (hc : ∀ k ∈ stayPart T hT, ⟪c, k⟫ = 0)
    (ha : ∀ k ∈ stayPart T hT, ⟪a, k⟫ = ⟪U c, k⟫) :
    Tendsto (fun n => ‖(T ^ n) a‖ ^ 2) atTop (𝓝 0) :=
  orth_goes T hT a (arrival_goes_abstract U T hU hT hkept c a hc ha)

end Abstract

/-! ## On a regular net with the scattering tick -/

section Net

variable {ι L : Type*} [Fintype ι] [Fintype L] [DecidableEq ι]
variable (N : Net ι L) (q : ℝ) (hq : q ≠ 0)
  (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q)

include hq hcard in
/-- **The whole tick keeps the sum of squares.** -/
theorem tick_keeps_squares (x : L → ℝ) : squares (tick N q x) = squares x := by
  have h := region_balance N q hq x (tick N q x) (tick_rule N q x) univ hcard
  simpa [squares] using h

include hq hcard in
/-- **The whole tick keeps the meeting of two fillings** (the sum of products). -/
theorem tick_keeps_meeting (x y : L → ℝ) :
    ∑ l, tick N q x l * tick N q y l = ∑ l, x l * y l := by
  have h1 := tick_keeps_squares N q hq hcard (x + y)
  have h2 := tick_keeps_squares N q hq hcard x
  have h3 := tick_keeps_squares N q hq hcard y
  rw [tick_add] at h1
  unfold squares at h1 h2 h3
  simp only [Pi.add_apply, add_sq, sum_add_distrib] at h1
  have e1 : ∑ i, 2 * tick N q x i * tick N q y i = 2 * ∑ i, tick N q x i * tick N q y i := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have e2 : ∑ i, 2 * x i * y i = 2 * ∑ i, x i * y i := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e1, e2] at h1
  linarith

variable (R : Finset ι)

omit [Fintype ι] in
include hq hcard in
/-- **On a kept filling the whole tick is the echo**: nothing goes over the edge, nothing comes
from outside. -/
theorem kept_tick_is_echo {y : L → ℝ} (hy : Kept N q R y) : tick N q y = echo N q R y := by
  have hin := kept_inner N q hq R hcard hy
  funext m
  show tick N q y m = inside N R (tick N q (inside N R y)) m
  rw [inside_of_inner hin]
  simp only [inside]
  split_ifs with h
  · rfl
  · by_cases hs : N.src m ∈ R
    · have hd : N.dst m ∉ R := fun hd => h ⟨hs, hd⟩
      have := kept_sends_nothing N q hq R hcard hy 0 m hs hd
      simpa [inside_of_inner hin] using this
    · have := tick_from_outside N q R y m hs
      rwa [inside_of_inner hin] at this

include hq hcard in
/-- **What arrives goes.** Whatever sits off the inner links (`c` is nothing on every inner
link), what one tick of it puts on the inner links is at right angles to every kept filling, so
it goes to nothing in the region's echo. -/
theorem arrival_goes (c : L → ℝ) (hc : ∀ l, N.src l ∈ R ∧ N.dst l ∈ R → c l = 0) :
    Goes N q R (inside N R (tick N q c)) := by
  rw [goes_iff_mem N q hq R hcard, Submodule.mem_orthogonal]
  intro u hu
  set k := u.ofLp with hkdef
  have hu' : u = WithLp.toLp 2 k := rfl
  rw [hu'] at hu ⊢
  have hk : Kept N q R k := (kept_iff_mem N q hq R hcard k).2 hu
  rw [inner_eq_sum]
  obtain ⟨y, hy, hyk⟩ := kept_onto N q hq R hcard hk
  have hkin := kept_inner N q hq R hcard hk
  have hyin := kept_inner N q hq R hcard hy
  have step1 : ∑ l, k l * inside N R (tick N q c) l = ∑ l, k l * tick N q c l := by
    refine sum_congr rfl fun l _ => ?_
    simp only [inside]
    split_ifs with h
    · rfl
    · rw [hkin l h]; ring
  rw [step1, ← hyk, ← kept_tick_is_echo N q hq hcard R hy, tick_keeps_meeting N q hq hcard]
  refine sum_eq_zero fun l _ => ?_
  by_cases h : N.src l ∈ R ∧ N.dst l ∈ R
  · rw [hc l h]; ring
  · rw [hyin l h]; ring

omit [Fintype ι] in
include hq hcard in
/-- Going fillings add: a sum of going fillings goes. -/
theorem goes_add {a b : L → ℝ} (ha : Goes N q R a) (hb : Goes N q R b) : Goes N q R (a + b) := by
  rw [goes_iff_mem N q hq R hcard] at ha hb ⊢
  simpa using Submodule.add_mem _ ha hb

include hq hcard in
/-- **A region fed from outside, started empty, holds only what goes.** `c t` is what sits off
the inner links at tick `t` (anything, at every tick); the region's filling `z` starts at
nothing and each tick is the echo of itself plus what `c t` puts on the inner links. Then at
every tick `z` goes: nothing of what arrived is in the staying part. -/
theorem run_goes (c : ℕ → L → ℝ) (hc : ∀ t l, N.src l ∈ R ∧ N.dst l ∈ R → c t l = 0)
    (z : ℕ → L → ℝ) (hz0 : z 0 = 0)
    (hz : ∀ t, z (t + 1) = echo N q R (z t) + inside N R (tick N q (c t))) :
    ∀ t, Goes N q R (z t) := by
  intro t
  induction t with
  | zero =>
    rw [hz0, goes_iff_mem N q hq R hcard]
    simp
  | succ t ih =>
    rw [hz t]
    exact goes_add N q hq hcard R (goes_echo N q hq R hcard ih) (arrival_goes N q hq hcard R _ (hc t))

include hq hcard in
/-- **The kept part is the start's, whatever arrives.** Start the region with `k + g`, `k` kept
and `g` going, and feed it as in `run_goes`. At every tick the filling less `k`'s own echo
goes, and `k`'s echo is still kept: what stays is what was there at the start, carried by the
echo alone. (The second half does not need `k` kept; that `k`'s echo is the staying part does.) -/
theorem run_rest_is_start (c : ℕ → L → ℝ) (hc : ∀ t l, N.src l ∈ R ∧ N.dst l ∈ R → c t l = 0)
    {k g : L → ℝ} (hk : Kept N q R k) (hg : Goes N q R g)
    (z : ℕ → L → ℝ) (hz0 : z 0 = k + g)
    (hz : ∀ t, z (t + 1) = echo N q R (z t) + inside N R (tick N q (c t))) :
    ∀ t, Kept N q R ((echo N q R ^ t) k) ∧ Goes N q R (z t - (echo N q R ^ t) k) := by
  intro t
  refine ⟨?_, ?_⟩
  · induction t with
    | zero => simpa using hk
    | succ t ih => rw [pow_succ_apply]; exact kept_echo N q hq R hcard ih
  induction t with
  | zero => simpa [hz0] using hg
  | succ t ih =>
    have e : z (t + 1) - (echo N q R ^ (t + 1)) k
        = echo N q R (z t - (echo N q R ^ t) k) + inside N R (tick N q (c t)) := by
      rw [hz t, pow_succ_apply, map_sub]; abel
    rw [e]
    exact goes_add N q hq hcard R (goes_echo N q hq R hcard ih)
      (arrival_goes N q hq hcard R _ (hc t))

omit [Fintype ι] in
include hq hcard in
/-- **All of it comes out.** A filling of the inner links that goes sends out over the edge,
added over all ticks, exactly its squares. -/
theorem all_comes_out {x : L → ℝ} (hx : Inner N R x) (hg : Goes N q R x) :
    HasSum (fun t => out N q R ((echo N q R ^ t) x)) (squares x) := by
  obtain ⟨k, g, hxkg, -, -, hk, hgo, -, huniq, hsum, -⟩ := region_split N q hq R hcard x hx
  have h0 : Kept N q R (0 : L → ℝ) := fun n => by simp
  obtain ⟨hk0, hgx⟩ := huniq 0 x (by simp) h0 hg
  rw [← hgx] at hsum
  exact hsum

end Net

end TopDown.Horizon.WallOneWay
