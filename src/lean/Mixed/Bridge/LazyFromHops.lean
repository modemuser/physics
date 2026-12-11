import Mixed.Bridge.RestFromDays
import TopDown.Statics.Green.LazyWalk

/-!
# The lazy walk from two fair hops a day: the old far field with every length doubled

**Records:** CRY-186
**Shows:**
- `qL_eq`: one axis. The lazy one-way share after `m` days at `k` (`qL`, defined by the lazy step alone) equals the old `q (2 m) (2 k)`: two fair `±1` steps make a step of `-2, 0, 2` with shares a quarter, a half, a quarter. Induction on `m` from `q_succ` (via `q_two`).
- `PLa_eq`: three axes. The lazy share after `m` days at `x` (`PLa`, the product of the three `qL`) equals `Pn (2 m) (2 x)`. `PLa_succ`: it obeys the lazy step on whole triples (the old `avgL`, 27 hops); `PLa_eq_PL`: it is the old `LazyWalk.PL`.
- `lvisits_eq`: the days at a place. The partial sums `lvisits N x = sum of PLa n x over n < N` equal `RestFromDays.visits (2 N) (2 x)`: the old walk's days over the first `2N` days, because odd days never reach an all-even place (`Pn_odd_dbl`, the parity fact `Pn_ne_zero_iff` of the old file in the form the old lazy.
- `lvisits_poisson` (finite identity, exact, proved as `visits_poisson` was): the lazy mean of the partial sum less the partial sum is the day-`N` remainder minus the point source. `L_balance`: the lazy mean of `L` less `L` is minus the point source.
**Does not show:**
- That two fair hops of the four induce the lazy walk (CRY-186, computed only); that the address stays in its four (1/7 under fair shares over 28 splits, computed, put in); whether a day is one hop or two; the `M/r` far field with the doubled constant (needs `reach (2 x)`); that the induced differences are the net's.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.LazyFromHops

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk Finset Filter Topology
open Mixed.Bridge.RestFromDays (visits visits_tendsto_G visits_nonneg Pn_tendsto_zero)

noncomputable section

/-! ## One axis -/

/-- **The lazy one-way share (put in).** After `m` days, the share of lazy histories on one axis that
end at `k`: each day stay with a half, move one way with a quarter. -/
def qL : ℕ → ℤ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | m + 1, k => (qL m (k + 1) + 2 * qL m k + qL m (k - 1)) / 4

/-- **Claim 1.** The lazy share after `m` days at `k` is the old one-way share after `2 m` days at
`2 k`. -/
theorem qL_eq (m : ℕ) (k : ℤ) : qL m k = q (2 * m) (2 * k) := by
  induction m generalizing k with
  | zero =>
    rw [qL, mul_zero, q_zero]
    by_cases hk : k = 0
    · simp [hk]
    · rw [ite_eq_right hk, ite_eq_right (by omega)]
  | succ m ih =>
    rw [qL, ih, ih, ih, show 2 * (m + 1) = 2 * m + 2 by ring, q_two]
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * (k - 1) = 2 * k - 2 by ring]

/-! ## Three axes -/

/-- The lazy share after `m` days at the triple `x`: three independent lazy axes. -/
def PLa (m : ℕ) (x : Z3) : ℝ := ∏ i, qL m (x i)

/-- **Claim 2.** The lazy share after `m` days at `x` is `Pn (2 m) (2 x)`. -/
theorem PLa_eq (m : ℕ) (x : Z3) : PLa m x = Pn (2 * m) (dbl x) := by
  unfold PLa Pn dbl
  exact Finset.prod_congr rfl (fun i _ => qL_eq m (x i))

/-- It is the old lazy kernel `LazyWalk.PL`. -/
theorem PLa_eq_PL (m : ℕ) (x : Z3) : PLa m x = PL m x := by
  rw [PLa_eq, PL_eq]

/-- It obeys the lazy step on whole triples (the old `avgL`: 27 hops, a half or a quarter an axis). -/
theorem PLa_succ (m : ℕ) (x : Z3) : PLa (m + 1) x = avgL (PLa m) x := by
  have h : PLa m = PL m := funext (PLa_eq_PL m)
  rw [PLa_eq_PL, PL, h]

theorem PLa_zero (x : Z3) : PLa 0 x = if x = 0 then 1 else 0 := by
  rw [PLa_eq_PL]; rfl

theorem PLa_nonneg (m : ℕ) (x : Z3) : 0 ≤ PLa m x := by
  rw [PLa_eq]; exact Pn_nonneg _ _

/-! ## The days at a place -/

/-- The expected number of days among the first `N` lazy days on which the address is `x`. -/
def lvisits (N : ℕ) (x : Z3) : ℝ := ∑ n ∈ range N, PLa n x

/-- **Claim 3, partial sums.** The lazy partial sums are the old `visits` over the first `2 N` days at
`2 x`: odd days never reach an all-even place. -/
theorem lvisits_eq (N : ℕ) (x : Z3) : lvisits N x = visits (2 * N) (dbl x) := by
  induction N with
  | zero => simp [lvisits, RestFromDays.visits]
  | succ N ih =>
    unfold lvisits at ih ⊢
    rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    unfold visits
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Pn_odd_dbl, PLa_eq]
    ring

theorem lvisits_summable (x : Z3) : Summable (fun m => PLa m x) := by
  have : (fun m => PLa m x) = fun m => PL m x := funext (fun m => PLa_eq_PL m x)
  rw [this]; exact PL_summable x

/-- **The lazy days at `x`, without end.** -/
def L (x : Z3) : ℝ := ∑' m, PLa m x

theorem lvisits_tendsto (x : Z3) : Tendsto (fun N => lvisits N x) atTop (𝓝 (L x)) :=
  (lvisits_summable x).hasSum.tendsto_sum_nat

theorem lvisits_nonneg (N : ℕ) (x : Z3) : 0 ≤ lvisits N x :=
  Finset.sum_nonneg (fun n _ => PLa_nonneg n x)

/-- **Claim 3.** `L x = G (2 x)` exactly. -/
theorem L_eq_G (x : Z3) : L x = G (dbl x) := by
  have h1 := lvisits_tendsto x
  have h2 : Tendsto (fun N => visits (2 * N) (dbl x)) atTop (𝓝 (G (dbl x))) :=
    (visits_tendsto_G (dbl x)).comp
      (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have h3 : (fun N => lvisits N x) = fun N => visits (2 * N) (dbl x) :=
    funext (fun N => lvisits_eq N x)
  rw [h3] at h1
  exact tendsto_nhds_unique h1 h2

/-- Cross-check with the old `Gz = sum of PL`: the same number. -/
theorem L_eq_Gz (x : Z3) : L x = Gz x := by
  unfold L Gz
  exact tsum_congr (fun m => PLa_eq_PL m x)

/-- The sum over even days of `Pn n (2 x)` is the whole sum (odd days vanish), stated as `HasSum`. -/
theorem even_days_hasSum (x : Z3) : HasSum (fun m => Pn (2 * m) (dbl x)) (G (dbl x)) := by
  have h := (lvisits_summable x).hasSum
  change HasSum (fun m => PLa m x) (L x) at h
  rw [L_eq_G] at h
  have e : (fun m => PLa m x) = fun m => Pn (2 * m) (dbl x) := funext (fun m => PLa_eq m x)
  rwa [e] at h

theorem L_nonneg (x : Z3) : 0 ≤ L x := by
  rw [L_eq_G]; exact G_nonneg _

/-! ## Consequences -/

/-- The lazy mean is linear over a finite sum of functions. -/
theorem avgL_sum (N : ℕ) (f : ℕ → Z3 → ℝ) (x : Z3) :
    avgL (fun y => ∑ n ∈ range N, f n y) x = ∑ n ∈ range N, avgL (f n) x := by
  unfold avgL
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- **The finite lazy identity, exact** (as `visits_poisson`): the lazy mean of the partial sum less
the partial sum is the day-`N` remainder minus the point source. -/
theorem lvisits_poisson (N : ℕ) (x : Z3) :
    avgL (lvisits N) x - lvisits N x = PLa N x - (if x = 0 then 1 else 0) := by
  have h1 : avgL (lvisits N) x = ∑ n ∈ range N, PLa (n + 1) x := by
    unfold lvisits
    rw [avgL_sum]
    exact Finset.sum_congr rfl (fun n _ => (PLa_succ n x).symm)
  have h2 : ∑ n ∈ range N, PLa (n + 1) x = lvisits N x + PLa N x - PLa 0 x := by
    have a := Finset.sum_range_succ' (fun n => PLa n x) N
    have b := Finset.sum_range_succ (fun n => PLa n x) N
    unfold lvisits
    linarith
  rw [h1, h2, PLa_zero]
  ring

theorem PLa_tendsto_zero (x : Z3) : Tendsto (fun N => PLa N x) atTop (𝓝 0) :=
  (lvisits_summable x).tendsto_atTop_zero

/-- **The lazy balance.** The lazy mean of `L` less `L` is minus the point source. -/
theorem L_balance (x : Z3) : avgL L x - L x = -(if x = 0 then 1 else 0) := by
  have hav : Tendsto (fun N => avgL (lvisits N) x) atTop (𝓝 (avgL L x)) := by
    unfold avgL
    exact tendsto_finsetSum _ (fun d _ => (lvisits_tendsto (x + d)).const_mul (wt d))
  have hl : Tendsto (fun N => avgL (lvisits N) x - lvisits N x) atTop (𝓝 (avgL L x - L x)) :=
    hav.sub (lvisits_tendsto x)
  have hr : Tendsto (fun N => avgL (lvisits N) x - lvisits N x) atTop
      (𝓝 (0 - (if x = 0 then 1 else 0))) := by
    have := (PLa_tendsto_zero x).sub_const (if x = 0 then (1 : ℝ) else 0)
    exact this.congr (fun N => by rw [lvisits_poisson])
  have := tendsto_nhds_unique hl hr
  linarith

/-- **Far away.** `L` tends to nought along `cofinite`, because `G` does and doubling is injective. -/
theorem L_tendsto_zero : Tendsto L cofinite (𝓝 0) := by
  have h : Tendsto dbl cofinite cofinite := dbl_injective.tendsto_cofinite
  have := G_tendsto_zero.comp h
  exact this.congr (fun x => (L_eq_G x).symm)

end

end Mixed.Bridge.LazyFromHops
