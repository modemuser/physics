import Mathlib
import TopDown.Floor.NoGrowthNoReals
import TopDown.Floor.SelfFedNor

/-!
# Numbers from counts: the golden share, the third, and bits against trits (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-319, BOT-320, BOT-321, BOT-322
**Shows:**
- `goldShare := (3 - √5)/2`. `goldShare_eq_two_sub` : it is `2 - φ`; `goldShare_eq_inv_sq` : it is `1/φ²` (φ the golden ratio, Mathlib's `Real.goldenRatio`).
- `fixed_iff` : for `m` in `[0,1]`, `m = (1 - m)^2` exactly when `m = goldShare` (the node that hears two unlinked nodes like itself, BOT-123, BOT-294).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- A reading; whether the graph's growth is a rapidity of the thirds is not shown (BOT-125 by hand, BOT-118 his guess of a doubling).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.NumbersFromCounts

open Real

/-- The golden share, `(3 - √5)/2 = 0.3819...`. -/
noncomputable def goldShare : ℝ := (3 - √5) / 2

lemma sqrt5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt5_bounds : (2 : ℝ) < √5 ∧ √5 < 3 := by
  constructor
  · rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem goldShare_eq_two_sub : goldShare = 2 - goldenRatio := by
  unfold goldShare goldenRatio; ring

theorem goldShare_eq_inv_sq : goldShare = 1 / goldenRatio ^ 2 := by
  rw [goldenRatio_sq]
  have h : goldenRatio + 1 ≠ 0 := by linarith [goldenRatio_pos]
  rw [eq_div_iff h]
  unfold goldShare goldenRatio
  nlinarith [sqrt5_sq]

theorem goldShare_mem : 0 < goldShare ∧ goldShare < 1 := by
  obtain ⟨h1, h2⟩ := sqrt5_bounds
  unfold goldShare; constructor <;> linarith

theorem fixed_iff (m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 1) : m = (1 - m) ^ 2 ↔ m = goldShare := by
  obtain ⟨s1, s2⟩ := sqrt5_bounds
  have s := sqrt5_sq
  unfold goldShare
  constructor
  · intro h
    have hf : (m - (3 - √5) / 2) * (m - (3 + √5) / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hf with h' | h'
    · linarith
    · exfalso; linarith
  · intro h; subst h; nlinarith

theorem floor_gate_fixed_iff (m : ℝ) : m = (2 * m + (1 - m) ^ 2) / 3 ↔ m = (1 - m) ^ 2 := by
  constructor <;> intro h <;> linarith

theorem chain_fixed_iff (m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    m = (1 - m) / (2 - m) ↔ m = goldShare := by
  have h2 : (2 : ℝ) - m ≠ 0 := by intro h; linarith
  rw [← fixed_iff m h0 h1, eq_div_iff h2]
  constructor <;> intro h <;> nlinarith

theorem goldShare_spread : goldShare * (1 - goldShare) = √5 - 2 := by
  unfold goldShare; nlinarith [sqrt5_sq]

theorem goldShare_irrational : Irrational goldShare := by
  have h5 : Irrational (√5) := Nat.Prime.irrational_sqrt (by norm_num)
  have : goldShare = ((3 / 2 : ℚ) : ℝ) + ((-1 / 2 : ℚ) : ℝ) * √5 := by
    unfold goldShare; push_cast; ring
  rw [this]
  exact (h5.ratCast_mul (by norm_num)).ratCast_add _

theorem golden_stream_not_repeats (b : ℕ → Bool)
    (hb : Filter.Tendsto (fun n => (TopDown.Floor.NoGrowthNoReals.ones b n : ℝ) / n) Filter.atTop
      (nhds goldShare)) : ¬ TopDown.Floor.NoGrowthNoReals.Repeats b :=
  TopDown.Floor.NoGrowthNoReals.not_repeats_of_irrational b goldShare_irrational hb

theorem golden_not_finite_box {S : Type*} [Finite S] (f : S → S) (s : S) (out : S → Bool)
    (b : ℕ → Bool)
    (hb : Filter.Tendsto (fun n => (TopDown.Floor.NoGrowthNoReals.ones b n : ℝ) / n) Filter.atTop
      (nhds goldShare)) : ¬ ∀ n, out (f^[n] s) = b n :=
  TopDown.Floor.NoGrowthNoReals.not_finite_box f s out b (golden_stream_not_repeats b hb)

theorem third_never_exact (k : ℕ) (x0 : Bool) : 3 * TopDown.Floor.SelfFedNor.J k x0 ≠ 2 ^ k := by
  intro h
  have h3 := TopDown.Floor.SelfFedNor.three_J k x0
  have hz : ((3 * TopDown.Floor.SelfFedNor.J k x0 : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) := by rw [h]
  push_cast at hz
  rw [hz] at h3
  have hs : ((-1 : ℤ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hx : (1 : ℤ) - 3 * (if x0 then 1 else 0) ≠ 0 := by cases x0 <;> norm_num
  have : (-1 : ℤ) ^ k * (1 - 3 * (if x0 then 1 else 0)) = 0 := by linarith
  exact mul_ne_zero hs hx this

theorem bits_never_trits (k n : ℕ) (hn : 0 < n) : 2 ^ k ≠ 3 ^ n := by
  intro h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : 1 < 3 ^ n := Nat.one_lt_pow hn.ne' (by norm_num)
    simp at h; omega
  · have he : Even (2 ^ k) := (Nat.even_pow' hk.ne').mpr even_two
    have ho : Odd (3 ^ n) := Odd.pow (by decide)
    rw [h] at he
    exact (Nat.not_even_iff_odd.mpr ho) he

theorem log2_three_irrational : Irrational (Real.logb 2 3) := by
  rintro ⟨r, hr⟩
  have hpos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrpos : (0 : ℝ) < r := by rw [hr]; exact hpos
  have hnum : 0 < r.num := Rat.num_pos.mpr (by exact_mod_cast hrpos)
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hr' : (r : ℝ) = (r.num.toNat : ℝ) / r.den := by
    have hc : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum.le
    rw [hc]
    exact_mod_cast (Rat.num_div_den r).symm
  rw [hr', Real.logb, div_eq_div_iff hden.ne' l2.ne'] at hr
  have key : Real.log ((2 : ℝ) ^ r.num.toNat) = Real.log ((3 : ℝ) ^ r.den) := by
    rw [Real.log_pow, Real.log_pow]; linarith
  have e := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) key
  have e' : (2 : ℕ) ^ r.num.toNat = 3 ^ r.den := by exact_mod_cast e
  exact bits_never_trits _ _ r.den_pos e'

theorem doubling_is_rapidity_of_thirds :
    Real.log ((1 + 1 / 3) / (1 - 1 / 3)) = Real.log 2 := by norm_num

end TopDown.Floor.NumbersFromCounts
