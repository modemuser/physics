import Mathlib

/-!
# The lattice Green's function of the body-centred cubic lattice (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-026, STA-031
**Shows:**
- Formalises top-down statements including card_steps, one_mem_steps, avg_add, avg_sub, avg_smul, avg_const.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Lean has only G(0) ≥ 1; the closed form and value are not proven. Run 1166's region gave 1.3536, 3% below.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenFunction

open Finset Filter Topology

noncomputable section

/-- Points of the cubic grid `ℤ³`. -/
abbrev Z3 := Fin 3 → ℤ

/-- The 8 hop vectors `(±1,±1,±1)` of the BCC lattice in cubic coordinates. -/
def steps : Finset Z3 := Fintype.piFinset (fun _ : Fin 3 => ({1, -1} : Finset ℤ))

lemma card_steps : steps.card = 8 := by
  unfold steps
  rw [Fintype.card_piFinset]
  simp

lemma one_mem_steps : (fun _ => (1 : ℤ)) ∈ steps := by
  simp [steps, Fintype.mem_piFinset]

/-- Mean over the 8 neighbours (the type-blind hop). -/
def avg (f : Z3 → ℝ) (x : Z3) : ℝ := (∑ e ∈ steps, f (x + e)) / 8

lemma avg_add (f g : Z3 → ℝ) (x : Z3) : avg (fun y => f y + g y) x = avg f x + avg g x := by
  unfold avg; rw [sum_add_distrib]; ring

lemma avg_sub (f g : Z3 → ℝ) (x : Z3) : avg (fun y => f y - g y) x = avg f x - avg g x := by
  unfold avg; rw [sum_sub_distrib]; ring

lemma avg_smul (c : ℝ) (f : Z3 → ℝ) (x : Z3) : avg (fun y => c * f y) x = c * avg f x := by
  unfold avg; rw [← mul_sum]; ring

lemma avg_const (c : ℝ) (x : Z3) : avg (fun _ => c) x = c := by
  unfold avg; rw [sum_const, card_steps]; simp

/-! ### The one-dimensional walk -/

/-- One-dimensional simple walk: `q n k` is the probability that `n` fair `±1` steps add up to `k`,
written as the law of `2j − n` with `j ~ Bin(n, 1/2)`. -/
def q (n : ℕ) (k : ℤ) : ℝ :=
  ∑ j ∈ range (n + 1), if (2 * j : ℤ) - n = k then (n.choose j : ℝ) / 2 ^ n else 0

lemma q_nonneg (n : ℕ) (k : ℤ) : 0 ≤ q n k := by
  unfold q
  refine sum_nonneg (fun j _ => ?_)
  split_ifs <;> positivity

lemma q_zero (k : ℤ) : q 0 k = if k = 0 then 1 else 0 := by
  unfold q
  simp [eq_comm]

/-- One term of `q`. -/
def qt (n : ℕ) (k : ℤ) (j : ℕ) : ℝ := if (2 * j : ℤ) - n = k then (n.choose j : ℝ) / 2 ^ n else 0

lemma q_eq_sum (n : ℕ) (k : ℤ) : q n k = ∑ j ∈ range (n + 1), qt n k j := rfl

lemma qt_succ (n : ℕ) (k : ℤ) (i : ℕ) :
    qt (n + 1) k (i + 1) = (qt n (k - 1) i + qt n (k + 1) (i + 1)) / 2 := by
  unfold qt
  rw [Nat.choose_succ_succ', pow_succ]
  push_cast
  have e1 : (2 * ((i : ℤ) + 1) - ((n : ℤ) + 1) = k) ↔ (2 * (i : ℤ) - n = k - 1) := by omega
  have e2 : (2 * ((i : ℤ) + 1) - ((n : ℤ) + 1) = k) ↔ (2 * ((i : ℤ) + 1) - n = k + 1) := by omega
  by_cases h : 2 * ((i : ℤ) + 1) - ((n : ℤ) + 1) = k
  · rw [ite_eq_left h, ite_eq_left (e1.mp h), ite_eq_left (e2.mp h)]; ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e1.mpr h')), ite_eq_right (fun h' => h (e2.mpr h'))]; ring

lemma qt_zero_succ (n : ℕ) (k : ℤ) : qt (n + 1) k 0 = qt n (k + 1) 0 / 2 := by
  unfold qt
  rw [pow_succ]
  have e : (2 * ((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = k) ↔ (2 * ((0 : ℕ) : ℤ) - n = k + 1) := by
    push_cast; omega
  by_cases h : 2 * ((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = k
  · rw [ite_eq_left h, ite_eq_left (e.mp h)]; simp; ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mpr h'))]; ring

lemma qt_top (n : ℕ) (k : ℤ) : qt n k (n + 1) = 0 := by
  unfold qt; simp [Nat.choose_succ_self]

/-- The walk's step: `q (n+1) k = (q n (k+1) + q n (k−1)) / 2`. -/
lemma q_succ (n : ℕ) (k : ℤ) : q (n + 1) k = (q n (k + 1) + q n (k - 1)) / 2 := by
  rw [q_eq_sum, sum_range_succ', q_eq_sum, q_eq_sum]
  simp only [qt_succ, qt_zero_succ]
  rw [← sum_div, sum_add_distrib]
  have h2 : ∑ j ∈ range (n + 1), qt n (k + 1) j =
      ∑ i ∈ range n, qt n (k + 1) (i + 1) + qt n (k + 1) 0 := sum_range_succ' _ _
  have h3 : ∑ i ∈ range (n + 1), qt n (k + 1) (i + 1) =
      ∑ i ∈ range n, qt n (k + 1) (i + 1) + qt n (k + 1) (n + 1) := sum_range_succ _ _
  rw [h2, h3, qt_top]
  ring

/-! ### Bounds on the one-dimensional walk -/

/-- `q n k = 0` unless `|k| ≤ n`. -/
lemma q_eq_zero {n : ℕ} {k : ℤ} (h : (n : ℤ) < |k|) : q n k = 0 := by
  unfold q
  refine sum_eq_zero (fun j hj => ?_)
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [ite_eq_right_iff]
  intro hk
  exfalso
  rcases lt_abs.mp h with h1 | h1 <;> omega

/-- If every binomial weight `C(n,j)/2ⁿ` is at most `B`, so is `q n k` (at most one `j` hits `k`). -/
lemma q_le_of {n : ℕ} {k : ℤ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ j ≤ n, (n.choose j : ℝ) / 2 ^ n ≤ B) : q n k ≤ B := by
  unfold q
  rw [← sum_filter]
  have hcard : ((range (n + 1)).filter (fun j : ℕ => (2 * j : ℤ) - n = k)).card ≤ 1 := by
    refine card_le_one.mpr (fun a ha b hb => ?_)
    simp only [mem_filter] at ha hb
    omega
  calc ∑ j ∈ (range (n + 1)).filter (fun j : ℕ => (2 * j : ℤ) - n = k), (n.choose j : ℝ) / 2 ^ n
      ≤ ((range (n + 1)).filter (fun j : ℕ => (2 * j : ℤ) - n = k)).card • B := by
        refine sum_le_card_nsmul _ _ _ (fun j hj => hB j ?_)
        simp only [mem_filter, mem_range] at hj
        omega
    _ ≤ 1 • B := by
        rw [nsmul_eq_mul, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0
    _ = B := one_nsmul B

/-- The peak of the `n`-step law: `C(2m, m)/4^m` with `m = ⌊n/2⌋`. -/
def B (n : ℕ) : ℝ := ((n / 2).centralBinom : ℝ) / 4 ^ (n / 2)

lemma B_nonneg (n : ℕ) : 0 ≤ B n := by unfold B; positivity

lemma q_even_le (m : ℕ) (k : ℤ) : q (2 * m) k ≤ B (2 * m) := by
  have hm : 2 * m / 2 = m := by omega
  refine q_le_of (B_nonneg _) (fun j _ => ?_)
  unfold B
  rw [hm, pow_mul]
  norm_num
  gcongr
  exact_mod_cast Nat.choose_le_centralBinom j m

lemma q_le (n : ℕ) (k : ℤ) : q n k ≤ B n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact q_even_le m k
  · rw [q_succ]
    have h1 := q_even_le m (k + 1)
    have h2 := q_even_le m (k - 1)
    have : B (2 * m + 1) = B (2 * m) := by
      unfold B; rw [show (2 * m + 1) / 2 = 2 * m / 2 by omega]
    rw [this]
    linarith

/-- `(C(2m,m)/4^m)² ≤ 1/(2m+1)` (textbook; by induction). -/
lemma cb_sq_le (n : ℕ) : ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 ≤ 1 / (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have hk : ((k + 1 : ℕ) : ℝ) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by
      exact_mod_cast h
    have hpos : (0 : ℝ) < k + 1 := by positivity
    have e : ((k + 1).centralBinom : ℝ) / 4 ^ (k + 1) =
        (k.centralBinom : ℝ) / 4 ^ k * ((2 * k + 1) / (2 * (k + 1))) := by
      rw [pow_succ]; field_simp; push_cast at hk; nlinarith [hk]
    rw [e, mul_pow]
    calc ((k.centralBinom : ℝ) / 4 ^ k) ^ 2 * ((2 * k + 1) / (2 * (k + 1))) ^ 2
        ≤ 1 / (2 * k + 1) * ((2 * k + 1) / (2 * (k + 1))) ^ 2 := by gcongr
      _ ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        have h1 : (0 : ℝ) < 2 * k + 1 := by positivity
        rw [show 1 / (2 * (k : ℝ) + 1) * ((2 * k + 1) / (2 * (k + 1))) ^ 2 =
            (2 * k + 1) / (4 * (k + 1) ^ 2) by field_simp; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (k : ℝ)]

lemma B_sq_le (n : ℕ) : B n ^ 2 ≤ 2 / (n + 1) := by
  unfold B
  refine (cb_sq_le (n / 2)).trans ?_
  have h : (n : ℝ) + 1 ≤ 2 * (2 * ((n / 2 : ℕ) : ℝ) + 1) := by
    have : n ≤ 2 * (n / 2) + 1 := by omega
    have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-! ### The three-dimensional walk -/

/-- `Pⁿ(0, x)`: three independent one-dimensional walks. -/
def Pn (n : ℕ) (x : Z3) : ℝ := ∏ i, q n (x i)

lemma Pn_nonneg (n : ℕ) (x : Z3) : 0 ≤ Pn n x := prod_nonneg (fun i _ => q_nonneg n (x i))

lemma Pn_zero (x : Z3) : Pn 0 x = if x = 0 then 1 else 0 := by
  unfold Pn
  simp only [q_zero]
  by_cases hx : x = 0
  · simp [hx]
  · rw [ite_eq_right hx]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- **The type-blind hop.** `Pⁿ⁺¹(0, x)` is the mean of `Pⁿ(0, ·)` over the 8 neighbours of `x`. -/
lemma Pn_succ (n : ℕ) (x : Z3) : Pn (n + 1) x = avg (Pn n) x := by
  unfold Pn avg steps
  have h1 : ∀ i, q (n + 1) (x i) = (1 / 2) * ∑ s ∈ ({1, -1} : Finset ℤ), q n (x i + s) := by
    intro i
    rw [q_succ, sum_pair (by norm_num : (1 : ℤ) ≠ -1), ← sub_eq_add_neg]
    ring
  simp only [h1, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [prod_univ_sum]
  simp only [Pi.add_apply]
  ring

lemma Pn_le (n : ℕ) (x : Z3) : Pn n x ≤ B n ^ 3 := by
  unfold Pn
  calc ∏ i, q n (x i) ≤ ∏ _i : Fin 3, B n :=
        Finset.prod_le_prod₀ (fun i _ => q_nonneg n (x i)) (fun i _ => q_le n (x i))
    _ = B n ^ 3 := by simp

/-- The summable majorant `(2/(n+1))^(3/2)`. -/
def D (n : ℕ) : ℝ := (2 / (n + 1)) ^ (3 / 2 : ℝ)

lemma D_nonneg (n : ℕ) : 0 ≤ D n := by unfold D; positivity

lemma B_cube_le (n : ℕ) : B n ^ 3 ≤ D n := by
  have hy : (0 : ℝ) ≤ 2 / (n + 1) := by positivity
  have hB : B n ≤ (2 / (n + 1)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (B_nonneg n) hy).mpr (B_sq_le n)
  calc B n ^ 3 ≤ ((2 / (n + 1)) ^ (1 / 2 : ℝ)) ^ 3 := pow_le_pow_left₀ (B_nonneg n) hB 3
    _ = D n := by
      unfold D
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
      norm_num

lemma Pn_le_D (n : ℕ) (x : Z3) : Pn n x ≤ D n := (Pn_le n x).trans (B_cube_le n)

lemma D_summable : Summable D := by
  have h0 : Summable (fun n : ℕ => (((n : ℝ)) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have h1 := ((summable_nat_add_iff 1).mpr h0).mul_left ((2 : ℝ) ^ (3 / 2 : ℝ))
  refine h1.congr (fun n => ?_)
  unfold D
  rw [Real.div_rpow (by norm_num) (by positivity)]
  push_cast
  ring

/-- **Transience.** Each `n ↦ Pⁿ(0,x)` is summable. -/
lemma Pn_summable (x : Z3) : Summable (fun n => Pn n x) :=
  Summable.of_nonneg_of_le (fun n => Pn_nonneg n x) (fun n => Pn_le_D n x) D_summable

/-- **The lattice Green's function** `G x = ∑ₙ Pⁿ(0, x)` (expected visits to `x` from `0`). -/
def G (x : Z3) : ℝ := ∑' n, Pn n x

lemma G_nonneg (x : Z3) : 0 ≤ G x := tsum_nonneg (fun n => Pn_nonneg n x)

/-- **Poisson's equation for a unit point source.** `G x = δ₀(x) + avg G x`. -/
theorem G_eq (x : Z3) : G x = (if x = 0 then 1 else 0) + avg G x := by
  unfold G
  rw [(Pn_summable x).tsum_eq_zero_add, Pn_zero]
  congr 1
  simp only [Pn_succ]
  unfold avg
  rw [tsum_div_const, Summable.tsum_finsetSum (fun e _ => Pn_summable (x + e))]

/-- `G x − avg G x = δ₀(x)`. -/
theorem G_poisson (x : Z3) : G x - avg G x = if x = 0 then 1 else 0 := by
  have := G_eq x; linarith

/-- **`G → 0` at infinity.** -/
theorem G_tendsto_zero : Tendsto G cofinite (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall (fun x => lt_of_lt_of_le ha (G_nonneg x)),
    fun a ha => ?_⟩
  obtain ⟨N, hN⟩ := ((tendsto_order.1 (tendsto_sum_nat_add D)).2 a ha).exists
  refine eventually_cofinite.2 ((Fintype.piFinset (fun _ : Fin 3 => Icc (-(N : ℤ)) N)).finite_toSet.subset
    (fun x hx => ?_))
  simp only [Set.mem_ofPred_eq, not_lt] at hx
  simp only [mem_coe, Fintype.mem_piFinset, mem_Icc]
  intro i
  by_contra hi
  have hbig : (N : ℤ) < |x i| := by
    rw [lt_abs]; rcases not_and_or.mp hi with h | h <;> [right; left] <;> omega
  have hz : ∀ n < N, Pn n x = 0 := fun n hn =>
    prod_eq_zero (mem_univ i) (q_eq_zero (by omega))
  have hsplit := (Pn_summable x).sum_add_tsum_nat_add N
  rw [sum_eq_zero (fun n hn => hz n (mem_range.mp hn)), zero_add] at hsplit
  have hle : ∑' k, Pn (k + N) x ≤ ∑' k, D (k + N) :=
    Summable.tsum_le_tsum (fun k => Pn_le_D _ x) ((summable_nat_add_iff N).mpr (Pn_summable x))
      ((summable_nat_add_iff N).mpr D_summable)
  unfold G at hx
  linarith

/-! ### Positivity on the BCC copy of the origin -/

/-- The BCC lattice through the origin: all three coordinates have the same parity. -/
def BCC (x : Z3) : Prop := x 0 % 2 = x 1 % 2 ∧ x 1 % 2 = x 2 % 2

lemma q_pos {n : ℕ} {k : ℤ} (h1 : |k| ≤ n) (h2 : (n : ℤ) % 2 = k % 2) : 0 < q n k := by
  have ha := abs_le.mp h1
  have h0 : 0 ≤ ((n : ℤ) + k) / 2 := by omega
  set j := (((n : ℤ) + k) / 2).toNat with hjdef
  have hj : (j : ℤ) = ((n : ℤ) + k) / 2 := Int.toNat_of_nonneg h0
  have hjk : (2 * j : ℤ) - n = k := by omega
  have hjn : j ≤ n := by omega
  have hterm : qt n k j = (n.choose j : ℝ) / 2 ^ n := by unfold qt; rw [ite_eq_left hjk]
  have hpos : 0 < qt n k j := by rw [hterm]; have := Nat.choose_pos hjn; positivity
  refine lt_of_lt_of_le hpos ?_
  rw [q_eq_sum]
  refine single_le_sum (f := qt n k) (fun i _ => ?_) (mem_range.mpr (by omega))
  unfold qt; split_ifs <;> positivity

/-- **`G > 0` on the BCC lattice through the origin**: every such site is reached. -/
theorem G_pos {x : Z3} (hx : BCC x) : 0 < G x := by
  obtain ⟨hx1, hx2⟩ := hx
  have a0 := abs_nonneg (x 0); have a1 := abs_nonneg (x 1); have a2 := abs_nonneg (x 2)
  have b0 := abs_le.mp (le_refl |x 0|); have b1 := abs_le.mp (le_refl |x 1|)
  have b2 := abs_le.mp (le_refl |x 2|)
  have hnn : 0 ≤ 2 * (|x 0| + |x 1| + |x 2|) + x 0 % 2 := by omega
  set n := (2 * (|x 0| + |x 1| + |x 2|) + x 0 % 2).toNat with hndef
  have hn : (n : ℤ) = 2 * (|x 0| + |x 1| + |x 2|) + x 0 % 2 := Int.toNat_of_nonneg hnn
  have hpos : 0 < Pn n x := by
    unfold Pn
    refine prod_pos (fun i _ => q_pos ?_ ?_)
    · fin_cases i <;> simp <;> omega
    · fin_cases i <;> simp <;> omega
  exact lt_of_lt_of_le hpos ((Pn_summable x).le_tsum n (fun j _ => Pn_nonneg j x))

/-! ### Maximum principle and uniqueness (textbook) -/

/-- At a point where `|f|` is maximal and `f` equals its neighbour mean, every neighbour has the
same value. -/
lemma eq_of_max {f : Z3 → ℝ} {x : Z3} (hx : f x = avg f x) (hmax : ∀ y, |f y| ≤ |f x|) :
    ∀ e ∈ steps, f (x + e) = f x := by
  unfold avg at hx
  have hsum : ∑ e ∈ steps, (f x - f (x + e)) = 0 := by
    rw [sum_sub_distrib, sum_const, card_steps, nsmul_eq_mul]; push_cast; linarith
  have hsum' : ∑ e ∈ steps, (f (x + e) - f x) = 0 := by
    rw [sum_sub_distrib, sum_const, card_steps, nsmul_eq_mul]; push_cast; linarith
  rcases le_total 0 (f x) with h | h
  · have hnn : ∀ e ∈ steps, 0 ≤ f x - f (x + e) := fun e _ => by
      have := hmax (x + e); rw [abs_of_nonneg h] at this; linarith [le_abs_self (f (x + e))]
    intro e he
    have := (sum_eq_zero_iff_of_nonneg hnn).mp hsum e he
    linarith
  · have hnp : ∀ e ∈ steps, 0 ≤ f (x + e) - f x := fun e _ => by
      have := hmax (x + e); rw [abs_of_nonpos h] at this; linarith [neg_abs_le (f (x + e))]
    intro e he
    have := (sum_eq_zero_iff_of_nonneg hnp).mp hsum' e he
    linarith

/-- **Maximum principle on the infinite lattice.** A function that equals its neighbour mean
everywhere and tends to `0` at infinity is `0`. (Slide the maximum of `|f|` along `(1,1,1)`.) -/
theorem harmonic_tendsto_zero {f : Z3 → ℝ} (hf : ∀ x, f x = avg f x)
    (hlim : Tendsto f cofinite (𝓝 0)) : ∀ x, f x = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0⟩ := hne
  have hm0 : 0 < |f x0| := abs_pos.mpr hx0
  have hev : ∀ᶠ y in cofinite, |f y| < |f x0| :=
    (tendsto_order.1 (by simpa using hlim.abs)).2 _ hm0
  have hS : {y | |f x0| ≤ |f y|}.Finite := by
    refine (eventually_cofinite.1 hev).subset (fun y hy => ?_)
    simp only [Set.mem_ofPred_eq, not_lt] at hy ⊢
    exact hy
  obtain ⟨xm, hxmS, hxm⟩ := hS.toFinset.exists_max_image (fun y => |f y|)
    ⟨x0, by simp⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hxmS hxm
  have hmax : ∀ y, |f y| ≤ |f xm| := fun y => by
    by_cases hy : |f x0| ≤ |f y|
    · exact hxm y hy
    · push Not at hy; linarith
  let one : Z3 := fun _ => 1
  have hline : ∀ n : ℕ, f (xm + n • one) = f xm := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hmax' : ∀ y, |f y| ≤ |f (xm + n • one)| := by rw [ih]; exact hmax
      have := eq_of_max (hf _) hmax' one one_mem_steps
      rw [succ_nsmul, ← add_assoc, this, ih]
  have hinj : Function.Injective (fun n : ℕ => xm + n • one) := by
    intro a b hab
    have := congrFun hab 0
    simp [one] at this
    exact_mod_cast this
  have hfin : ((fun n : ℕ => xm + n • one) ⁻¹' {y | |f x0| ≤ |f y|}).Finite :=
    hS.preimage hinj.injOn
  have huniv : ((fun n : ℕ => xm + n • one) ⁻¹' {y | |f x0| ≤ |f y|}) = Set.univ := by
    ext n
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [hline n]
    exact hxmS
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- **Uniqueness.** If `U` is harmonic off the origin, has source `Q` at the origin
(`U 0 − avg U 0 = Q`) and tends to `0` at infinity, then `U = Q·G`. -/
theorem eq_smul_G {U : Z3 → ℝ} {Q : ℝ} (hharm : ∀ x, x ≠ 0 → U x = avg U x)
    (hsrc : U 0 - avg U 0 = Q) (hlim : Tendsto U cofinite (𝓝 0)) : ∀ x, U x = Q * G x := by
  have hd := harmonic_tendsto_zero (f := fun y => U y - Q * G y) (fun x => by
      rw [avg_sub, avg_smul]
      have hg := G_poisson x
      by_cases hx : x = 0
      · subst hx; rw [ite_eq_left rfl] at hg
        have : Q * G 0 - Q * avg G 0 = Q := by rw [← mul_sub, hg, mul_one]
        linarith
      · rw [ite_eq_right hx] at hg
        have := hharm x hx
        have : Q * G x - Q * avg G x = 0 := by rw [← mul_sub, hg, mul_zero]
        linarith)
    (by simpa using hlim.sub (G_tendsto_zero.const_mul Q))
  intro x
  have := hd x
  linarith

/-- `G 0 ≥ 1` (the walker starts at the origin). -/
lemma one_le_G0 : 1 ≤ G 0 := by
  have h := G_eq 0
  rw [ite_eq_left rfl] at h
  have : 0 ≤ avg G 0 := div_nonneg (sum_nonneg (fun e _ => G_nonneg _)) (by norm_num)
  linarith

/-- **`G` is largest at the source** (maximum principle off the origin). -/
theorem G_le_G0 (x : Z3) : G x ≤ G 0 := by
  by_contra hlt
  push Not at hlt
  have hm0 : 0 < G x := lt_of_le_of_lt (G_nonneg 0) hlt
  have hev : ∀ᶠ y in cofinite, G y < G x := (tendsto_order.1 G_tendsto_zero).2 _ hm0
  have hS : {y | G x ≤ G y}.Finite := by
    refine (eventually_cofinite.1 hev).subset (fun y hy => ?_)
    simp only [Set.mem_ofPred_eq, not_lt] at hy ⊢
    exact hy
  obtain ⟨xm, hxmS, hxm⟩ := hS.toFinset.exists_max_image G ⟨x, by simp⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hxmS hxm
  have hmax : ∀ y, G y ≤ G xm := fun y => by
    by_cases hy : G x ≤ G y
    · exact hxm y hy
    · push Not at hy; linarith
  have hharm : ∀ y, G y = G xm → G y = avg G y := fun y hy => by
    have hy0 : y ≠ 0 := by rintro rfl; linarith
    have := G_eq y
    rw [ite_eq_right hy0, zero_add] at this
    exact this
  let one : Z3 := fun _ => 1
  have hline : ∀ n : ℕ, G (xm + n • one) = G xm := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hmax' : ∀ y, |G y| ≤ |G (xm + n • one)| := by
        intro y; rw [abs_of_nonneg (G_nonneg _), abs_of_nonneg (G_nonneg _), ih]; exact hmax y
      have := eq_of_max (hharm _ ih) hmax' one one_mem_steps
      rw [succ_nsmul, ← add_assoc, this, ih]
  have hinj : Function.Injective (fun n : ℕ => xm + n • one) := by
    intro a b hab
    have := congrFun hab 0
    simp [one] at this
    exact_mod_cast this
  have hfin := hS.preimage hinj.injOn
  have huniv : ((fun n : ℕ => xm + n • one) ⁻¹' {y | G x ≤ G y}) = Set.univ := by
    ext n
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [hline n]
    exact hxmS
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-! ### Far field (named hypothesis F) -/

/-- Euclidean distance from the origin, in cubic coordinates (cube side 2; nearest-neighbour
distance `√3`). This embedding of the lattice in space is the one geometric input of run 933. -/
def eucl (x : Z3) : ℝ := √(∑ i, ((x i : ℝ)) ^ 2)

lemma eucl_nonneg (x : Z3) : 0 ≤ eucl x := Real.sqrt_nonneg _

/-- **Named hypothesis F: lattice Green's function asymptotics on BCC** (textbook, not proved here).
On the BCC lattice through the origin, `G x = c/|x| + o(1/|x|)`.

For the walk with hops `(±1,±1,±1)` the step covariance is the identity, so the constant is
`c = 2/π` in cubic coordinates (`= 2/(π√3)` per nearest-neighbour distance): the continuum
`1/(2π|x|)` times 4, the volume per BCC site. Sources: G. F. Lawler and V. Limic,
*Random Walk: A Modern Introduction* (CUP 2010), Theorem 4.3.1 (with an `O(|x|⁻³)` error for
symmetric walks; the bipartite case by restriction to one parity class); F. Spitzer,
*Principles of Random Walk*, P26.1. Numerical check: `run933/green_check.py`
(`G·|x|` = 0.63642 at (40,0,0), 0.63670 at (30,30,30); `2/π` = 0.63662).

Mathlib (v4.35.0) has no local limit theorem and no lattice Fourier inversion, which is why this
is a hypothesis. -/
def BCCGreenAsymptotics (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ eucl x → |G x - c / eucl x| ≤ ε / eucl x

/-- **Named hypothesis F′ (stronger, textbook): the error is `O(|x|⁻³)`.** Lawler–Limic, Theorem 4.3.1,
give `G(x) = c/J(x) + O(|x|⁻³)` for symmetric finite-range walks in `d = 3`. Numerical check:
`run933/green_r3.py` (`(G − c/r)·r³` stays at −0.31…−0.32 along (1,0,0), +0.21…+0.22 along (1,1,1)
for `r` from 8 to 55). -/
def BCCGreenAsymptotics3 (c : ℝ) : Prop :=
  ∃ C R, ∀ x, BCC x → R ≤ eucl x → |G x - c / eucl x| ≤ C / eucl x ^ 3

/-- F′ implies F. -/
theorem asymptotics_of_three {c : ℝ} (h : BCCGreenAsymptotics3 c) : BCCGreenAsymptotics c := by
  obtain ⟨C, R, hR⟩ := h
  intro ε hε
  refine ⟨max (max R 1) (max |C| 0 / ε + 1), fun x hx hr => ?_⟩
  have hr1 : 1 ≤ eucl x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hrC : |C| / ε + 1 ≤ eucl x := by
    refine le_trans ?_ (le_trans (le_max_right _ _) hr)
    simp
  have hpos : 0 < eucl x := by linarith
  refine le_trans (hR x hx (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr)) ?_
  rw [div_le_div_iff₀ (by positivity) hpos]
  have h1 : |C| ≤ ε * eucl x := by
    have := (div_le_iff₀ hε).mp (by linarith : |C| / ε ≤ eucl x); linarith
  have h2 : eucl x ^ 2 ≤ eucl x ^ 3 := pow_le_pow_right₀ hr1 (by norm_num)
  calc C * eucl x ≤ |C| * eucl x := by gcongr; exact le_abs_self C
    _ ≤ ε * eucl x * eucl x := by gcongr
    _ = ε * eucl x ^ 2 := by ring
    _ ≤ ε * eucl x ^ 3 := mul_le_mul_of_nonneg_left h2 hε.le

/-- The textbook constant for BCC in cubic coordinates. -/
def cBCC : ℝ := 2 / Real.pi

end

end TopDown.Statics.Green.GreenFunction
