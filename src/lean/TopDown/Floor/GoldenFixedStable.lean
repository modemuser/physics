import Mathlib
import TopDown.Floor.NumbersFromCounts

/-!
# The golden share is the attracting fixed point of the floor node's layer recursion (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-342
**Shows:**
- `g_eq`, `g_fixed_iff` : `g b = (1+b^2)/3`; in `[0,1]` it is fixed only at `goldShare` (reusing `floor node fixed iff` and `fixed_iff`).
- `g_sub` : `g b - goldShare = (b + goldShare)/3 * (b - goldShare)` exactly.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.GoldenFixedStable

open TopDown.Floor.NumbersFromCounts Real

/-- The floor gate's layer recursion on shares (BOT-123): `(2b + (1-b)^2)/3`. -/
noncomputable def g (b : ℝ) : ℝ := (2 * b + (1 - b) ^ 2) / 3

/-- The chain rule of BOT-285. -/
noncomputable def h (m : ℝ) : ℝ := (1 - m) / (2 - m)

/-- The bare square rule of the gate hearing two unlinked gates like itself. -/
noncomputable def p (m : ℝ) : ℝ := (1 - m) ^ 2

theorem g_eq (b : ℝ) : g b = (1 + b ^ 2) / 3 := by unfold g; ring

theorem g_fixed_iff (m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 1) : g m = m ↔ m = goldShare := by
  rw [← fixed_iff m h0 h1]
  unfold g
  constructor <;> intro h <;> linarith

theorem g_goldShare : g goldShare = goldShare :=
  (g_fixed_iff _ goldShare_mem.1.le goldShare_mem.2.le).mpr rfl

theorem g_sub (b : ℝ) : g b - goldShare = (b + goldShare) / 3 * (b - goldShare) := by
  have hs : goldShare ^ 2 = 3 * goldShare - 1 := by
    unfold goldShare; nlinarith [sqrt5_sq]
  rw [g_eq]; nlinarith [hs]

theorem g_hasDerivAt : HasDerivAt g (2 * goldShare / 3) goldShare := by
  have : g = fun b => (1 + b ^ 2) / 3 := funext g_eq
  rw [this]
  have h := ((hasDerivAt_pow 2 goldShare).const_add 1).div_const 3
  convert h using 1
  simp

theorem g_slope_eq : 2 * goldShare / 3 = 1 - √5 / 3 := by unfold goldShare; ring

theorem g_slope_mem : 0 < 2 * goldShare / 3 ∧ 2 * goldShare / 3 < 1 := by
  obtain ⟨a, b⟩ := goldShare_mem
  constructor <;> linarith

theorem g_maps_Icc (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) : 1 / 3 ≤ g b ∧ g b ≤ 2 / 3 := by
  rw [g_eq]; constructor <;> nlinarith

/-- The contraction constant `(1 + goldShare)/3`. -/
noncomputable def c : ℝ := (1 + goldShare) / 3

theorem c_le_half : c ≤ 1 / 2 := by
  obtain ⟨s1, s2⟩ := sqrt5_bounds
  unfold c goldShare; linarith

theorem c_eq : c = (5 - √5) / 6 := by unfold c goldShare; ring

theorem c_pos : 0 < c := by
  obtain ⟨a, b⟩ := goldShare_mem; unfold c; linarith

theorem g_contract (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    |g b - goldShare| ≤ c * |b - goldShare| := by
  obtain ⟨a, _⟩ := goldShare_mem
  rw [g_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (b + goldShare) / 3)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold c
  obtain ⟨_, a2⟩ := goldShare_mem
  linarith

theorem g_step_up (b : ℝ) (h0 : 0 ≤ b) (hb : b ≤ goldShare) : b ≤ g b ∧ g b ≤ goldShare := by
  obtain ⟨a, a2⟩ := goldShare_mem
  have := g_sub b
  constructor
  · nlinarith [g_sub b]
  · nlinarith [g_sub b]

theorem g_step_down (b : ℝ) (h1 : b ≤ 1) (hb : goldShare ≤ b) : goldShare ≤ g b ∧ g b ≤ b := by
  obtain ⟨a, a2⟩ := goldShare_mem
  constructor
  · nlinarith [g_sub b]
  · nlinarith [g_sub b]

theorem g_mem (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) : 0 ≤ g b ∧ g b ≤ 1 := by
  obtain ⟨a, b'⟩ := g_maps_Icc b h0 h1
  constructor <;> linarith

theorem g_iterate_mem (n : ℕ) (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    0 ≤ g^[n] b ∧ g^[n] b ≤ 1 := by
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact g_mem _ ih.1 ih.2

theorem g_iterate_c (n : ℕ) (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    |g^[n] b - goldShare| ≤ c ^ n * |b - goldShare| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨m0, m1⟩ := g_iterate_mem n b h0 h1
    calc |g (g^[n] b) - goldShare| ≤ c * |g^[n] b - goldShare| := g_contract _ m0 m1
      _ ≤ c * (c ^ n * |b - goldShare|) := mul_le_mul_of_nonneg_left ih c_pos.le
      _ = c ^ (n + 1) * |b - goldShare| := by ring

theorem g_iterate_bound (n : ℕ) (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    |g^[n] b - goldShare| ≤ (1 / 2) ^ n := by
  obtain ⟨a, a2⟩ := goldShare_mem
  have hb : |b - goldShare| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  calc |g^[n] b - goldShare| ≤ c ^ n * |b - goldShare| := g_iterate_c n b h0 h1
    _ ≤ (1 / 2) ^ n * 1 :=
        mul_le_mul (pow_le_pow_left₀ c_pos.le c_le_half n) hb (abs_nonneg _) (by positivity)
    _ = (1 / 2) ^ n := by ring

theorem g_tendsto (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    Filter.Tendsto (fun n => g^[n] b) Filter.atTop (nhds goldShare) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rw [Real.dist_eq]; exact g_iterate_bound n b h0 h1

/-! Exact first iterates. -/

theorem g_iter0 :
    g 0 = 1 / 3 ∧ g (g 0) = 10 / 27 ∧ g (g (g 0)) = 829 / 2187 ∧
    g (g (g (g 0))) = 5470210 / 14348907 := by
  simp only [g_eq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem g_iter1 :
    g 1 = 2 / 3 ∧ g (g 1) = 13 / 27 ∧ g (g (g 1)) = 898 / 2187 ∧
    g (g (g (g 1))) = 5589373 / 14348907 := by
  simp only [g_eq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! The other two rules. -/

theorem h_sub (m : ℝ) (h1 : m ≤ 1) :
    h m - goldShare = (goldShare - m) / ((2 - m) * (2 - goldShare)) := by
  obtain ⟨a, a2⟩ := goldShare_mem
  have h2 : (2 - m) ≠ 0 := by intro e; linarith
  have h3 : (2 - goldShare) ≠ 0 := by intro e; linarith
  have hf : goldShare = (1 - goldShare) / (2 - goldShare) := by
    have := chain_fixed_iff goldShare a.le a2.le
    exact this.mpr rfl
  unfold h
  conv_lhs => rw [hf]
  field_simp
  ring

theorem two_sub_goldShare : 2 - goldShare = (1 + √5) / 2 := by unfold goldShare; ring

theorem h_hasDerivAt : HasDerivAt h (-(1 / (2 - goldShare) ^ 2)) goldShare := by
  obtain ⟨a, a2⟩ := goldShare_mem
  have h3 : (2 - goldShare) ≠ 0 := by intro e; linarith
  have d := ((hasDerivAt_id goldShare).const_sub 1).div ((hasDerivAt_id goldShare).const_sub 2) h3
  have e : h = (fun x => 1 - id x) / fun x => 2 - id x := by funext x; simp [h]
  rw [e]
  convert d using 1
  simp only [id]
  field_simp
  ring

theorem h_slope_eq : -(1 / (2 - goldShare) ^ 2) = -goldShare := by
  have e : 2 - goldShare = goldenRatio := by rw [goldShare_eq_two_sub]; ring
  rw [e, goldShare_eq_inv_sq]

theorem h_contract (m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    |h m - goldShare| ≤ (5 / 8) * |m - goldShare| := by
  obtain ⟨s1, s2⟩ := sqrt5_bounds
  have s := sqrt5_sq
  obtain ⟨a, a2⟩ := goldShare_mem
  have hd : (8 / 5 : ℝ) ≤ (2 - m) * (2 - goldShare) := by
    rw [two_sub_goldShare]; nlinarith
  have hpos : 0 < (2 - m) * (2 - goldShare) := by linarith
  rw [h_sub m h1, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_sub_comm]
  nlinarith [abs_nonneg (m - goldShare)]

theorem p_slope_eq : -2 * (1 - goldShare) = -(√5 - 1) := by unfold goldShare; ring

theorem p_slope_abs_gt_one : 1 < |-2 * (1 - goldShare)| := by
  obtain ⟨s1, s2⟩ := sqrt5_bounds
  rw [p_slope_eq, abs_neg, abs_of_pos (by linarith)]; linarith

theorem p_hasDerivAt : HasDerivAt p (-2 * (1 - goldShare)) goldShare := by
  have d := ((hasDerivAt_id goldShare).const_sub 1).pow 2
  have e : p = (fun x => 1 - id x) ^ 2 := by funext x; simp [p]
  rw [e]
  convert d using 1
  simp

theorem p_two_cycle : p 0 = 1 ∧ p 1 = 0 := by unfold p; norm_num

end TopDown.Floor.GoldenFixedStable
