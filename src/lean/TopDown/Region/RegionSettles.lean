import Mathlib
import TopDown.Region.RegionAtRest
import TopDown.Region.RegionBalance

/-!
# When a region settles (WAL-021) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-021
**Shows:**
- `echo_balance`, `echo_no_more`: squares on the inner links after the echo, plus squares sent out over the edge, equal squares on the inner links before (from `region_balance`). So squares inside never grow.
- The exact condition, `Leaks`: every nonzero filling of the inner links loses some squares within finitely many ticks. It is a condition on fillings, not on single links.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Region.RegionSettles

open Finset Filter Topology

/-! ## A linear map that never adds squares -/

section Abstract

variable {K : Type*} [Fintype K]

/-- The squares of a filling. -/
def squares (v : K → ℝ) : ℝ := ∑ i, v i ^ 2

lemma squares_nonneg (v : K → ℝ) : 0 ≤ squares v := sum_nonneg fun i _ => sq_nonneg (v i)

lemma squares_zero : squares (0 : K → ℝ) = 0 := by simp [squares]

lemma squares_smul (a : ℝ) (v : K → ℝ) : squares (a • v) = a ^ 2 * squares v := by
  simp [squares, mul_pow, Finset.mul_sum]

lemma eq_zero_of_squares {v : K → ℝ} (h : squares v = 0) : v = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).1 h i (mem_univ _)
  simpa using this

lemma coord_sq_le (v : K → ℝ) (i : K) : v i ^ 2 ≤ squares v :=
  Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg (v j)) (mem_univ i)

lemma continuous_squares : Continuous (squares : (K → ℝ) → ℝ) := by
  unfold squares; fun_prop

variable (T : (K → ℝ) →ₗ[ℝ] (K → ℝ))

omit [Fintype K] in
lemma pow_succ_apply (n : ℕ) (v : K → ℝ) : (T ^ (n + 1)) v = T ((T ^ n) v) := by
  rw [pow_succ', Module.End.mul_apply]

/-- Squares never grow along the powers. -/
lemma squares_antitone (hT : ∀ v, squares (T v) ≤ squares v) (v : K → ℝ) {n m : ℕ}
    (h : n ≤ m) : squares ((T ^ m) v) ≤ squares ((T ^ n) v) := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => rw [pow_succ_apply]; exact (hT _).trans ih

/-- **A uniform loss.** If squares never grow and every nonzero filling loses some within
finitely many ticks, then over a fixed number `N ≥ 1` of ticks every filling keeps at most a
fixed share `c < 1` of its squares. -/
theorem uniform_loss (hT : ∀ v, squares (T v) ≤ squares v)
    (hleak : ∀ v, v ≠ 0 → ∃ n, squares ((T ^ n) v) < squares v) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ v, squares ((T ^ N) v) ≤ c * squares v := by
  set S : Set (K → ℝ) := {v | squares v = 1} with hSdef
  have hcont : ∀ n, Continuous fun v => squares ((T ^ n) v) := fun n =>
    continuous_squares.comp (LinearMap.continuous_of_finiteDimensional (T ^ n))
  have hS : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded (isClosed_eq continuous_squares continuous_const)
    refine (Metric.isBounded_closedBall (x := (0 : K → ℝ)) (r := 1)).subset ?_
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    have := coord_sq_le v i
    rw [show squares v = 1 from hv] at this; exact this
  -- cover the fillings of squares one by the sets that have lost some after `n` ticks
  have hcover : S ⊆ ⋃ n, {v | squares ((T ^ n) v) < 1} := by
    intro v hv
    have hv1 : squares v = 1 := hv
    have hne : v ≠ 0 := by rintro rfl; rw [squares_zero] at hv1; norm_num at hv1
    obtain ⟨n, hn⟩ := hleak v hne
    exact Set.mem_iUnion.2 ⟨n, by rw [hv1] at hn; exact hn⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun n => {v | squares ((T ^ n) v) < 1})
    (fun n => isOpen_lt (hcont n) continuous_const) hcover
  set N := t.sup id + 1 with hN
  have hlt : ∀ v ∈ S, squares ((T ^ N) v) < 1 := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := Set.mem_iUnion₂.1 (ht hv)
    have hiN : i ≤ N := by
      have : id i ≤ t.sup id := Finset.le_sup (f := id) hi
      simp only [id] at this; omega
    exact lt_of_le_of_lt (squares_antitone T hT v hiN) hvi
  -- scale any filling onto `S`
  have hscale : ∀ c : ℝ, (∀ w ∈ S, squares ((T ^ N) w) ≤ c) → 0 ≤ c →
      ∀ v, squares ((T ^ N) v) ≤ c * squares v := by
    intro c hc hc0 v
    by_cases h0 : squares v = 0
    · rw [eq_zero_of_squares h0, map_zero, squares_zero]; simp
    have hpos : 0 < squares v := lt_of_le_of_ne (squares_nonneg v) (Ne.symm h0)
    set r := Real.sqrt (squares v) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hpos
    have hr2 : r ^ 2 = squares v := Real.sq_sqrt hpos.le
    have hw : r⁻¹ • v ∈ S := by
      show squares (r⁻¹ • v) = 1
      rw [squares_smul, inv_pow, hr2]; field_simp
    have hv : v = r • (r⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    conv_lhs => rw [hv, map_smul, squares_smul, hr2]
    have := hc _ hw
    rw [mul_comm c]; exact mul_le_mul_of_nonneg_left this hpos.le
  refine ⟨N, by omega, ?_⟩
  rcases S.eq_empty_or_nonempty with hE | hne
  · refine ⟨0, le_rfl, zero_lt_one, hscale 0 (by simp [hE]) le_rfl⟩
  · obtain ⟨v0, hv0, hmax⟩ := hS.exists_isMaxOn hne (hcont N).continuousOn
    exact ⟨squares ((T ^ N) v0), squares_nonneg _, hlt v0 hv0,
      hscale _ (fun w hw => hmax hw) (squares_nonneg _)⟩

/-- **Geometric fall**: after `N·k` ticks at most `c^k` of the squares are left. -/
theorem geometric (N : ℕ) (c : ℝ) (hc0 : 0 ≤ c)
    (hb : ∀ v, squares ((T ^ N) v) ≤ c * squares v) (v : K → ℝ) (k : ℕ) :
    squares ((T ^ (N * k)) v) ≤ c ^ k * squares v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show N * (k + 1) = N + N * k by ring, pow_add, Module.End.mul_apply]
    calc squares ((T ^ N) ((T ^ (N * k)) v)) ≤ c * squares ((T ^ (N * k)) v) := hb _
      _ ≤ c * (c ^ k * squares v) := mul_le_mul_of_nonneg_left ih hc0
      _ = c ^ (k + 1) * squares v := by ring

/-- From squares going to nothing to the filling going to nothing. -/
lemma tendsto_zero_of_squares {f : ℕ → K → ℝ} (h : Tendsto (fun n => squares (f n)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  have hs : Tendsto (fun n => Real.sqrt (squares (f n))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at this; exact this
  refine squeeze_zero_norm (fun n => ?_) hs
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt (coord_sq_le (f n) i)

/-- **The powers go to nothing.** -/
theorem powers_to_nothing (hT : ∀ v, squares (T v) ≤ squares v)
    (hleak : ∀ v, v ≠ 0 → ∃ n, squares ((T ^ n) v) < squares v) (v : K → ℝ) :
    Tendsto (fun n => (T ^ n) v) atTop (𝓝 0) := by
  obtain ⟨N, hN, c, hc0, hc1, hb⟩ := uniform_loss T hT hleak
  apply tendsto_zero_of_squares
  have hup : Tendsto (fun n => c ^ (n / N) * squares v) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp
      (Nat.tendsto_div_const_atTop (n := N) (by omega))).mul_const (squares v)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => squares_nonneg _) (fun n => ?_)
  exact (squares_antitone T hT v (Nat.mul_div_le n N)).trans (geometric T N c hc0 hb v (n / N))

omit [Fintype K] in
lemma pow_fixed {v : K → ℝ} (h : T v = v) (n : ℕ) : (T ^ n) v = v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ_apply, ih, h]

/-- **The steady state is reached.** With a steady input `b` the ticks are `z ↦ T z + b`; there
is exactly one steady state, and every start reaches it. -/
theorem steady_reached (hT : ∀ v, squares (T v) ≤ squares v)
    (hleak : ∀ v, v ≠ 0 → ∃ n, squares ((T ^ n) v) < squares v) (b : K → ℝ) :
    ∃ zs : K → ℝ, T zs + b = zs ∧ (∀ z', T z' + b = z' → z' = zs) ∧
      ∀ z : ℕ → K → ℝ, (∀ t, z (t + 1) = T (z t) + b) → Tendsto z atTop (𝓝 zs) := by
  have hfix : ∀ v, T v = v → v = 0 := by
    intro v hv
    by_contra hne
    obtain ⟨n, hn⟩ := hleak v hne
    rw [pow_fixed T hv] at hn; exact lt_irrefl _ hn
  have hinj : Function.Injective ((LinearMap.id : (K → ℝ) →ₗ[ℝ] (K → ℝ)) - T) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply hfix
    simp only [LinearMap.sub_apply, LinearMap.id_apply] at hv
    exact (sub_eq_zero.1 hv).symm
  obtain ⟨zs, hzs⟩ := LinearMap.injective_iff_surjective.1 hinj b
  simp only [LinearMap.sub_apply, LinearMap.id_apply] at hzs
  have hst : T zs + b = zs := by rw [← hzs]; abel
  refine ⟨zs, hst, ?_, ?_⟩
  · intro z' hz'
    have : T (z' - zs) = z' - zs := by
      rw [map_sub]
      calc T z' - T zs = (T z' + b) - (T zs + b) := by abel
        _ = z' - zs := by rw [hz', hst]
    exact sub_eq_zero.1 (hfix _ this)
  · intro z hz
    have hd : ∀ t, z t - zs = (T ^ t) (z 0 - zs) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ_apply, ← ih, map_sub, hz t]
        calc T (z t) + b - zs = T (z t) + b - (T zs + b) := by rw [hst]
          _ = T (z t) - T zs := by abel
    have := powers_to_nothing T hT hleak (z 0 - zs)
    rw [← tendsto_sub_nhds_zero_iff]
    exact this.congr fun t => (hd t).symm

/-- **The exact condition**: every filling goes to nothing if and only if every nonzero filling
loses some squares within finitely many ticks. -/
theorem settles_iff (hT : ∀ v, squares (T v) ≤ squares v) :
    (∀ v, Tendsto (fun n => (T ^ n) v) atTop (𝓝 0)) ↔
      (∀ v, v ≠ 0 → ∃ n, squares ((T ^ n) v) < squares v) := by
  constructor
  · intro h v hv
    by_contra hno
    push Not at hno
    have hs : Tendsto (fun n => squares ((T ^ n) v)) atTop (𝓝 0) := by
      have := (continuous_squares.tendsto 0).comp (h v)
      rw [squares_zero] at this; exact this
    have hle : squares v ≤ 0 := ge_of_tendsto' hs hno
    exact hv (eq_zero_of_squares (le_antisymm hle (squares_nonneg v)))
  · intro hleak v; exact powers_to_nothing T hT hleak v

end Abstract

/-! ## The region's echo -/

section Region

open TopDown.Region.RegionBalance

variable {ι L : Type*} [Fintype L] [DecidableEq ι]

/-- The amounts on the inner links of `R` (both ends in `R`), nothing elsewhere. -/
def inside (N : Net ι L) (R : Finset ι) (x : L → ℝ) : L → ℝ :=
  fun l => if N.src l ∈ R ∧ N.dst l ∈ R then x l else 0

/-- What the rule of a tick sends on each link. -/
noncomputable def tick (N : Net ι L) (q : ℝ) (x : L → ℝ) : L → ℝ :=
  fun m => 2 / q * ∑ l ∈ univ.filter (fun l => N.dst l = N.src m), x l - x (N.rev m)

lemma tick_rule (N : Net ι L) (q : ℝ) (x : L → ℝ) : Rule N q x (tick N q x) := fun _ => rfl

omit [Fintype L] in
lemma inside_add (N : Net ι L) (R : Finset ι) (x y : L → ℝ) :
    inside N R (x + y) = inside N R x + inside N R y := by
  funext l; simp only [inside, Pi.add_apply]; split_ifs <;> simp

omit [Fintype L] in
lemma inside_smul (N : Net ι L) (R : Finset ι) (a : ℝ) (x : L → ℝ) :
    inside N R (a • x) = a • inside N R x := by
  funext l; simp only [inside, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma tick_add (N : Net ι L) (q : ℝ) (x y : L → ℝ) :
    tick N q (x + y) = tick N q x + tick N q y := by
  funext m; simp only [tick, Pi.add_apply, Finset.sum_add_distrib]; ring

lemma tick_smul (N : Net ι L) (q : ℝ) (a : ℝ) (x : L → ℝ) :
    tick N q (a • x) = a • tick N q x := by
  funext m; simp only [tick, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- **The echo**: one tick of the inner amounts, nothing put in from outside, read on the inner
links. -/
noncomputable def echo (N : Net ι L) (q : ℝ) (R : Finset ι) : (L → ℝ) →ₗ[ℝ] (L → ℝ) where
  toFun x := inside N R (tick N q (inside N R x))
  map_add' x y := by simp only [inside_add, tick_add]
  map_smul' a x := by simp only [inside_smul, tick_smul, RingHom.id_apply]

/-- **With a steady input** `a` on the other links the region's tick is the echo plus a fixed
amount. -/
theorem with_input (N : Net ι L) (q : ℝ) (R : Finset ι) (x a : L → ℝ) :
    inside N R (tick N q (inside N R x + a)) = echo N q R x + inside N R (tick N q a) := by
  rw [tick_add, inside_add]; rfl

/-- Nothing is sent from a place outside the region when only inner links carry amounts. -/
lemma tick_from_outside (N : Net ι L) (q : ℝ) (R : Finset ι) (x : L → ℝ) (m : L)
    (hm : N.src m ∉ R) : tick N q (inside N R x) m = 0 := by
  simp only [tick, inside]
  have h1 : ∀ l ∈ univ.filter (fun l => N.dst l = N.src m),
      (if N.src l ∈ R ∧ N.dst l ∈ R then x l else 0) = 0 := by
    intro l hl
    rw [mem_filter] at hl
    have hn : ¬ (N.src l ∈ R ∧ N.dst l ∈ R) := by rintro ⟨_, h⟩; exact hm (hl.2 ▸ h)
    simp only [hn, ite_false]
  have hn : ¬ (N.src (N.rev m) ∈ R ∧ N.dst (N.rev m) ∈ R) := by
    rintro ⟨_, h⟩; rw [N.dst_rev] at h; exact hm h
  rw [Finset.sum_eq_zero h1]
  simp only [hn, ite_false]; ring

/-- **The echo's balance of squares**: squares inside after, plus squares sent out over the
edge, equal squares on the inner links before. -/
theorem echo_balance (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) (x : L → ℝ) :
    squares (echo N q R x)
      + ∑ l ∈ univ.filter (fun l => N.src l ∈ R ∧ N.dst l ∉ R), tick N q (inside N R x) l ^ 2
    = squares (inside N R x) := by
  set y := inside N R x with hy
  set y' := tick N q y with hy'
  have hbal := region_balance N q hq y y' (tick_rule N q y) R hcard
  have h0 : ∀ m, N.src m ∉ R → y' m = 0 := fun m hm => tick_from_outside N q R x m hm
  have hput : ∑ l ∈ univ.filter (fun l => N.src l ∉ R ∧ N.dst l ∈ R), y' l ^ 2 = 0 :=
    Finset.sum_eq_zero fun m hm => by rw [h0 m (mem_filter.1 hm).2.1]; ring
  have hA : squares (echo N q R x) = ∑ l ∈ univ.filter (fun l => N.dst l ∈ R), y' l ^ 2 := by
    rw [Finset.sum_filter]
    unfold squares
    refine Finset.sum_congr rfl fun l _ => ?_
    show (inside N R y' l) ^ 2 = _
    simp only [inside]
    by_cases hd : N.dst l ∈ R
    · by_cases hs : N.src l ∈ R
      · simp [hs, hd]
      · simp [hs, hd, h0 l hs]
    · simp [hd]
  have hB : ∑ l ∈ univ.filter (fun l => N.dst l ∈ R), y l ^ 2 = squares y := by
    apply Finset.sum_filter_of_ne
    intro l _ hl
    by_contra hd
    apply hl
    simp [hy, inside, hd]
  rw [hput, hB, ← hA] at hbal
  linarith

lemma squares_inside_le (N : Net ι L) (R : Finset ι) (x : L → ℝ) :
    squares (inside N R x) ≤ squares x := by
  unfold squares inside
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs <;> simp [sq_nonneg]

/-- **Squares inside never grow.** -/
theorem echo_no_more (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) (x : L → ℝ) :
    squares (echo N q R x) ≤ squares x := by
  have := echo_balance N q hq R hcard x
  have hout : 0 ≤ ∑ l ∈ univ.filter (fun l => N.src l ∈ R ∧ N.dst l ∉ R),
      tick N q (inside N R x) l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [squares_inside_le N R x]

/-- **The condition**: every nonzero filling of the inner links loses some squares within
finitely many ticks. -/
def Leaks (N : Net ι L) (q : ℝ) (R : Finset ι) : Prop :=
  ∀ x : L → ℝ, (∀ l, ¬ (N.src l ∈ R ∧ N.dst l ∈ R) → x l = 0) → x ≠ 0 →
    ∃ n, squares ((echo N q R ^ n) x) < squares x

/-- Amounts off the inner links are lost at once; so `Leaks` gives the loss for every filling. -/
lemma leaks_all (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q)
    (h : Leaks N q R) (x : L → ℝ) (hx : x ≠ 0) :
    ∃ n, squares ((echo N q R ^ n) x) < squares x := by
  by_cases hin : ∀ l, ¬ (N.src l ∈ R ∧ N.dst l ∈ R) → x l = 0
  · exact h x hin hx
  push Not at hin
  obtain ⟨l, hl, hxl⟩ := hin
  refine ⟨1, ?_⟩
  rw [pow_one]
  refine lt_of_le_of_lt ?_ (show squares (inside N R x) < squares x from ?_)
  · have := echo_balance N q hq R hcard x
    have hout : 0 ≤ ∑ l ∈ univ.filter (fun l => N.src l ∈ R ∧ N.dst l ∉ R),
        tick N q (inside N R x) l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · unfold squares
    apply Finset.sum_lt_sum
    · intro j _; simp only [inside]; split_ifs <;> simp [sq_nonneg]
    · refine ⟨l, mem_univ _, ?_⟩
      have hnot : ¬ (N.src l ∈ R ∧ N.dst l ∈ R) := fun h => hl h.1 h.2
      simp only [inside, hnot, ite_false]
      rw [zero_pow two_ne_zero]
      exact lt_of_le_of_ne (sq_nonneg (x l)) (Ne.symm (pow_ne_zero 2 hxl))

variable (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (R : Finset ι)
  (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q)
include hq hcard

/-- **The region settles at a uniform rate.** -/
theorem region_settles (h : Leaks N q R) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ x, squares ((echo N q R ^ n) x) ≤ c * squares x :=
  uniform_loss _ (echo_no_more N q hq R hcard) (leaks_all N q hq R hcard h)

/-- **Geometric**: after `n·k` ticks at most `c^k` of the squares are left. -/
theorem region_geometric (h : Leaks N q R) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ x k, squares ((echo N q R ^ (n * k)) x) ≤ c ^ k * squares x := by
  obtain ⟨n, hn, c, hc0, hc1, hb⟩ := region_settles N q hq R hcard h
  exact ⟨n, hn, c, hc0, hc1, fun x k => geometric _ n c hc0 hb x k⟩

/-- **Every echo dies out.** -/
theorem region_powers_to_nothing (h : Leaks N q R) (x : L → ℝ) :
    Tendsto (fun n => (echo N q R ^ n) x) atTop (𝓝 0) :=
  powers_to_nothing _ (echo_no_more N q hq R hcard) (leaks_all N q hq R hcard h) x

/-- **The steady state is reached**: with a steady input `b` there is exactly one steady state,
and every start reaches it. By `with_input`, a steady input `a` on the other links gives
`b = inside N R (tick N q a)`. -/
theorem region_steady_reached (h : Leaks N q R) (b : L → ℝ) :
    ∃ zs : L → ℝ, echo N q R zs + b = zs ∧ (∀ z', echo N q R z' + b = z' → z' = zs) ∧
      ∀ z : ℕ → L → ℝ, (∀ t, z (t + 1) = echo N q R (z t) + b) → Tendsto z atTop (𝓝 zs) :=
  steady_reached _ (echo_no_more N q hq R hcard) (leaks_all N q hq R hcard h) b

/-- **The exact condition**: every start dies out if and only if `Leaks`. -/
theorem region_iff :
    (∀ x, Tendsto (fun n => (echo N q R ^ n) x) atTop (𝓝 0)) ↔ Leaks N q R := by
  rw [settles_iff _ (echo_no_more N q hq R hcard)]
  constructor
  · intro H x _ hx; exact H x hx
  · intro H x hx; exact leaks_all N q hq R hcard H x hx

omit hq hcard

/-- Received on the reverses is sent. -/
lemma sum_rev (x : L → ℝ) (p : ι) :
    ∑ l ∈ univ.filter (fun l => N.dst l = p), x (N.rev l)
      = ∑ m ∈ univ.filter (fun m => N.src m = p), x m := by
  refine Finset.sum_nbij' N.rev N.rev ?_ ?_ ?_ ?_ ?_
  · intro l hl; simp only [mem_filter, mem_univ, true_and] at hl ⊢; rw [N.src_rev, hl]
  · intro l hl; simp only [mem_filter, mem_univ, true_and] at hl ⊢; rw [N.dst_rev, hl]
  · intro l _; exact N.rev_rev l
  · intro l _; exact N.rev_rev l
  · intro l _; rfl

/-- A hidden filling is sent back reversed with a minus sign. -/
lemma echo_hidden (x : L → ℝ) (hsup : ∀ l, ¬ (N.src l ∈ R ∧ N.dst l ∈ R) → x l = 0)
    (hin : ∀ p ∈ R, ∑ l ∈ univ.filter (fun l => N.dst l = p), x l = 0) :
    echo N q R x = fun m => -x (N.rev m) := by
  have hx : inside N R x = x := by
    funext l; simp only [inside]; split_ifs with h
    · rfl
    · exact (hsup l h).symm
  funext m
  show inside N R (tick N q (inside N R x)) m = _
  rw [hx]
  simp only [inside, tick]
  split_ifs with h
  · rw [hin _ h.1]; ring
  · rw [hsup (N.rev m) (by rw [N.src_rev, N.dst_rev]; exact fun h' => h ⟨h'.2, h'.1⟩)]; ring

/-- **A hidden filling never settles.** A nonzero filling of the inner links that adds up to
nothing at every place of `R`, as received and as sent, comes back after two ticks and never
goes to nothing. -/
theorem hidden_never_settles (x : L → ℝ)
    (hsup : ∀ l, ¬ (N.src l ∈ R ∧ N.dst l ∈ R) → x l = 0)
    (hin : ∀ p ∈ R, ∑ l ∈ univ.filter (fun l => N.dst l = p), x l = 0)
    (hout : ∀ p ∈ R, ∑ l ∈ univ.filter (fun l => N.src l = p), x l = 0) (hx : x ≠ 0) :
    echo N q R (echo N q R x) = x ∧
      ¬ Tendsto (fun n => (echo N q R ^ n) x) atTop (𝓝 0) := by
  set y : L → ℝ := fun m => -x (N.rev m) with hydef
  have h1 : echo N q R x = y := echo_hidden N q R x hsup hin
  have hysup : ∀ l, ¬ (N.src l ∈ R ∧ N.dst l ∈ R) → y l = 0 := by
    intro l hl
    simp only [hydef, neg_eq_zero]
    apply hsup; rw [N.src_rev, N.dst_rev]; exact fun h' => hl ⟨h'.2, h'.1⟩
  have hyin : ∀ p ∈ R, ∑ l ∈ univ.filter (fun l => N.dst l = p), y l = 0 := by
    intro p hp
    simp only [hydef, Finset.sum_neg_distrib, sum_rev N x p, hout p hp, neg_zero]
  have h2 : echo N q R (echo N q R x) = x := by
    rw [h1, echo_hidden N q R y hysup hyin]
    funext m; simp [hydef, N.rev_rev]
  refine ⟨h2, fun ht => hx ?_⟩
  have hev : ∀ k, (echo N q R ^ (2 * k)) x = x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ_apply, pow_succ_apply, ih]
      exact h2
  have hsub := ht.comp (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))
  have : Tendsto (fun _ : ℕ => x) atTop (𝓝 0) := by
    refine hsub.congr fun k => ?_
    simp [Function.comp, hev k]
  exact tendsto_nhds_unique tendsto_const_nhds this

/-! ## A small region that does not settle -/

/-- **The pair net.** Three places; `0` and `1` joined by two pairs of links (`0, 1` from `0` to
`1`, `2, 3` back), each joined to place `2` by a pair (`4, 5` and `6, 7`), and place `2` has a
link to itself (`8`). Three links arrive at every place. -/
def pairNet : Net (Fin 3) (Fin 9) where
  src := ![0, 0, 1, 1, 0, 2, 1, 2, 2]
  dst := ![1, 1, 0, 0, 2, 0, 2, 1, 2]
  rev := ![2, 3, 0, 1, 5, 4, 7, 6, 8]
  src_rev := by decide
  dst_rev := by decide
  rev_rev := by decide

/-- The region: places `0` and `1`. -/
def pairR : Finset (Fin 3) := {0, 1}

lemma pair_card : ∀ p, ((univ.filter (fun l => pairNet.dst l = p)).card : ℝ) = 3 := by
  have : ∀ p, (univ.filter (fun l => pairNet.dst l = p)).card = 3 := by decide
  intro p; rw [this p]; norm_num

/-- The hidden filling: `+1, −1` on the two links from `0` to `1`, and on their reverses. -/
noncomputable def pairHidden : Fin 9 → ℝ := ![1, -1, 1, -1, 0, 0, 0, 0, 0]

/-- **The pair region holds a filling that never settles**, so it does not satisfy `Leaks`. -/
theorem pair_hidden :
    echo pairNet 3 pairR (echo pairNet 3 pairR pairHidden) = pairHidden ∧
      ¬ Tendsto (fun n => (echo pairNet 3 pairR ^ n) pairHidden) atTop (𝓝 0) ∧
      ¬ Leaks pairNet 3 pairR := by
  have hsup : ∀ l, ¬ (pairNet.src l ∈ pairR ∧ pairNet.dst l ∈ pairR) → pairHidden l = 0 := by
    intro l; fin_cases l <;> simp [pairNet, pairR, pairHidden]
  have hin : ∀ p ∈ pairR, ∑ l ∈ univ.filter (fun l => pairNet.dst l = p), pairHidden l = 0 := by
    intro p _; rw [Finset.sum_filter]; fin_cases p <;> simp [Fin.sum_univ_succ, pairNet, pairHidden]
  have hout : ∀ p ∈ pairR, ∑ l ∈ univ.filter (fun l => pairNet.src l = p), pairHidden l = 0 := by
    intro p _; rw [Finset.sum_filter]; fin_cases p <;> simp [Fin.sum_univ_succ, pairNet, pairHidden]
  have hx : pairHidden ≠ 0 := by
    intro h; have := congrFun h 0; simp [pairHidden] at this
  obtain ⟨h2, hn⟩ := hidden_never_settles pairNet 3 pairR pairHidden hsup hin hout hx
  refine ⟨h2, hn, fun hL => hn ?_⟩
  exact (region_iff pairNet 3 (by norm_num) pairR pair_card).2 hL pairHidden

/-- **Yet a single amount on any inner link loses squares in one tick**: what arrives at a place
of the region alone is partly sent over the edge. So the condition cannot be put link by link. -/
theorem pair_single_link_leaks (l : Fin 9) (hl : pairNet.src l ∈ pairR ∧ pairNet.dst l ∈ pairR) :
    squares (echo pairNet 3 pairR (Pi.single l 1)) < squares (Pi.single l (1 : ℝ)) := by
  fin_cases l <;> simp [pairNet, pairR] at hl <;>
    simp [squares, echo, inside, tick, Finset.sum_filter, Fin.sum_univ_succ, pairNet, pairR,
      Pi.single_apply] <;> norm_num

end Region

end TopDown.Region.RegionSettles
