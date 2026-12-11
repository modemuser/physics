import TopDown.Statics.Green.GreenLeadingTails
import TopDown.Statics.Green.GreenAssembly

/-!
# Run 968 step 3, part 5 — the pieces of `Gz − ∫m` (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including rsq_rpow, rpow_negnat, G12, G32, G52, G72.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenLeadingPieces

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCoins TopDown.Statics.Green.GreenTail TopDown.Statics.Green.GreenRateEnd TopDown.Statics.Green.GreenRate TopDown.Statics.Green.GreenSlopeLazy
open TopDown.Statics.Green.GreenThirdOrder TopDown.Statics.Green.GreenTrapezoid TopDown.Statics.Green.GreenSums TopDown.Statics.Green.GreenLeadingStep TopDown.Statics.Green.GreenLeadingTails TopDown.Statics.Green.GreenAssembly
open Finset Filter Topology MeasureTheory Set

noncomputable section

/-! ### Powers of `c = r²` -/

lemma rsq_rpow {r : ℝ} (hr : 0 < r) (q : ℝ) : (r ^ 2) ^ q = r ^ (2 * q) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num

lemma rpow_negnat {r : ℝ} (hr : 0 < r) (k : ℕ) : r ^ (-(k : ℝ)) = 1 / r ^ k := by
  rw [Real.rpow_neg hr.le, Real.rpow_natCast, one_div]

/-! ### Gamma at half-integers -/

lemma G12 : Real.Gamma (1 / 2) = √Real.pi := Real.Gamma_one_half_eq
lemma G32 : Real.Gamma (3 / 2) = √Real.pi / 2 := Gamma_three_halves
lemma G52 : Real.Gamma (5 / 2) = 3 * √Real.pi / 4 := Gamma_five_halves
lemma G72 : Real.Gamma (7 / 2) = 15 * √Real.pi / 8 := Gamma_seven_halves
lemma G92 : Real.Gamma (9 / 2) = 105 * √Real.pi / 16 := by
  rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), G72]; ring
lemma G112 : Real.Gamma (11 / 2) = 945 * √Real.pi / 32 := by
  rw [show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), G92]; ring
lemma G132 : Real.Gamma (13 / 2) = 10395 * √Real.pi / 64 := by
  rw [show (13 / 2 : ℝ) = 11 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), G112]; ring
lemma G152 : Real.Gamma (15 / 2) = 135135 * √Real.pi / 128 := by
  rw [show (15 / 2 : ℝ) = 13 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), G132]; ring
lemma G172 : Real.Gamma (17 / 2) = 2027025 * √Real.pi / 256 := by
  rw [show (17 / 2 : ℝ) = 15 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), G152]; ring

lemma pi_sqrt : Real.pi ^ (-(3 / 2 : ℝ)) * √Real.pi = 1 / Real.pi := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos, one_div]; norm_num; exact Real.rpow_neg_one _

/-! ### The exact integral of `m` -/

lemma φ_int (q : ℝ) (hq : 1 < q) {r : ℝ} (hr : 0 < r) : IntegrableOn (φ (-q) (r ^ 2)) (Ioi 0) :=
  (integral_φ hq (by positivity)).1

lemma m_integrable (r S : ℝ) (hr : 0 < r) : IntegrableOn (m r S) (Ioi 0) := by
  have h1 := φ_int (3 / 2) (by norm_num) hr
  have h2 := φ_int (5 / 2) (by norm_num) hr
  have h3 := φ_int (7 / 2) (by norm_num) hr
  have h4 := φ_int (9 / 2) (by norm_num) hr
  have h : IntegrableOn (fun s => Real.pi ^ (-(3 / 2 : ℝ)) * (φ (-(3 / 2)) (r ^ 2) s - 3 / 8 * φ (-(5 / 2)) (r ^ 2) s +
      r ^ 2 / 2 * φ (-(7 / 2)) (r ^ 2) s - S / 6 * φ (-(9 / 2)) (r ^ 2) s)) (Ioi 0) :=
    (((h1.sub (h2.const_mul _)).add (h3.const_mul _)).sub (h4.const_mul _)).const_mul _
  exact h

/-- The integral of `m` over a set where each `φ` is integrable, by linearity. -/
lemma integral_m_on {r S : ℝ} {A : Set ℝ} (h1 : IntegrableOn (φ (-(3 / 2)) (r ^ 2)) A)
    (h2 : IntegrableOn (φ (-(5 / 2)) (r ^ 2)) A) (h3 : IntegrableOn (φ (-(7 / 2)) (r ^ 2)) A)
    (h4 : IntegrableOn (φ (-(9 / 2)) (r ^ 2)) A) :
    ∫ s in A, m r S s = Real.pi ^ (-(3 / 2 : ℝ)) * ((∫ s in A, φ (-(3 / 2)) (r ^ 2) s) -
      3 / 8 * (∫ s in A, φ (-(5 / 2)) (r ^ 2) s) + r ^ 2 / 2 * (∫ s in A, φ (-(7 / 2)) (r ^ 2) s) -
      S / 6 * (∫ s in A, φ (-(9 / 2)) (r ^ 2) s)) := by
  unfold m
  rw [MeasureTheory.integral_const_mul, integral_sub, integral_add, integral_sub, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  · exact h1
  · exact h2.const_mul _
  · exact h1.sub (h2.const_mul _)
  · exact h3.const_mul _
  · exact (h1.sub (h2.const_mul _)).add (h3.const_mul _)
  · exact h4.const_mul _

/-- **`∫₀^∞ m = 1/(πr) + (3 − 5S/r⁴)/(16πr³)`.** -/
theorem integral_m (S : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), m r S s = 1 / (Real.pi * r) + (3 - 5 * S / r ^ 4) / (16 * Real.pi * r ^ 3) := by
  have hc : 0 < r ^ 2 := by positivity
  rw [integral_m_on (φ_int _ (by norm_num) hr) (φ_int _ (by norm_num) hr) (φ_int _ (by norm_num) hr)
    (φ_int _ (by norm_num) hr)]
  rw [(integral_φ (q := 3 / 2) (by norm_num) hc).2, (integral_φ (q := 5 / 2) (by norm_num) hc).2,
    (integral_φ (q := 7 / 2) (by norm_num) hc).2, (integral_φ (q := 9 / 2) (by norm_num) hc).2]
  norm_num only
  rw [G12, G32, G52, G72, rsq_rpow hr, rsq_rpow hr, rsq_rpow hr, rsq_rpow hr]
  norm_num only
  rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
    show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num,
    rpow_negnat hr, rpow_negnat hr, rpow_negnat hr, rpow_negnat hr]
  have hp := pi_sqrt
  have hπ := Real.pi_pos
  have hs : 0 < √Real.pi := Real.sqrt_pos.mpr hπ
  have e : Real.pi ^ (-(3 / 2 : ℝ)) = 1 / (Real.pi * √Real.pi) := by
    rw [eq_div_iff (by positivity), ← mul_assoc, mul_comm _ Real.pi, mul_assoc, hp]; field_simp
  rw [e]
  field_simp
  ring

/-! ### The summed comparison -/

/-- `φ_{−3/2}·W = Σⱼ wⱼφ_{−3/2−j}`. -/
lemma phiW_eq (r : ℝ) {n : ℝ} (hn : 0 < n) :
    φ (-(3 / 2)) (r ^ 2) n * W r n = 35 / 32 * φ (-(7 / 2)) (r ^ 2) n + r ^ 2 / 6 * φ (-(9 / 2)) (r ^ 2) n +
      (3 / 2 * r ^ 4 + 3 / 8 + 20 / 9 * r ^ 5) * φ (-(11 / 2)) (r ^ 2) n +
      (r ^ 8 + r ^ 4) / 6 * φ (-(15 / 2)) (r ^ 2) n + 800 / 27 * r ^ 10 * φ (-(19 / 2)) (r ^ 2) n := by
  have h2 := φ_shift (-(3 / 2)) (r ^ 2) hn 2
  have h3 := φ_shift (-(3 / 2)) (r ^ 2) hn 3
  have h4 := φ_shift (-(3 / 2)) (r ^ 2) hn 4
  have h6 := φ_shift (-(3 / 2)) (r ^ 2) hn 6
  have h8 := φ_shift (-(3 / 2)) (r ^ 2) hn 8
  norm_num at h2 h3 h4 h6 h8
  rw [← h2, ← h3, ← h4, ← h6, ← h8]
  unfold W; field_simp

/-- The comparison bound, summed. -/
def Bcmp (r : ℝ) (n₁ : ℕ) : ℝ :=
  Real.exp (r ^ 2 / ((n₁ - 1) * n₁)) * Real.pi ^ (-(3 / 2 : ℝ)) *
    (35 / 32 * (Real.Gamma (7 / 2 - 1) * (r ^ 2) ^ (1 - 7 / 2 : ℝ)) +
      r ^ 2 / 6 * (Real.Gamma (9 / 2 - 1) * (r ^ 2) ^ (1 - 9 / 2 : ℝ)) +
      (3 / 2 * r ^ 4 + 3 / 8 + 20 / 9 * r ^ 5) * (Real.Gamma (11 / 2 - 1) * (r ^ 2) ^ (1 - 11 / 2 : ℝ)) +
      (r ^ 8 + r ^ 4) / 6 * (Real.Gamma (15 / 2 - 1) * (r ^ 2) ^ (1 - 15 / 2 : ℝ)) +
      800 / 27 * r ^ 10 * (Real.Gamma (19 / 2 - 1) * (r ^ 2) ^ (1 - 19 / 2 : ℝ)))

/-- **The comparison, summed over `n ≥ n₁`.** -/
theorem cmp_tail {x : Z3} (hr : 1 ≤ eucl x) {n₁ : ℕ} (hn : 2 ≤ n₁) (hβ : eucl x ≤ 1 / 10 * n₁)
    (hn3 : eucl x ^ 4 ≤ (n₁ : ℝ) ^ 3) :
    Summable (fun k : ℕ => ax x (n₁ + k) - m (eucl x) (S4 x) ((n₁ + k : ℕ) : ℝ)) ∧
      |∑' k : ℕ, (ax x (n₁ + k) - m (eucl x) (S4 x) ((n₁ + k : ℕ) : ℝ))| ≤ Bcmp (eucl x) n₁ := by
  set r := eucl x with hrdef
  have hr0 : 0 < r := by linarith
  have hc : 0 < r ^ 2 := by positivity
  set w4 := 3 / 2 * r ^ 4 + 3 / 8 + 20 / 9 * r ^ 5
  set w6 := (r ^ 8 + r ^ 4) / 6
  obtain ⟨s2, t2⟩ := sum_φ_le (q := 7 / 2) (by norm_num) hc hn
  obtain ⟨s3, t3⟩ := sum_φ_le (q := 9 / 2) (by norm_num) hc hn
  obtain ⟨s4, t4⟩ := sum_φ_le (q := 11 / 2) (by norm_num) hc hn
  obtain ⟨s6, t6⟩ := sum_φ_le (q := 15 / 2) (by norm_num) hc hn
  obtain ⟨s8, t8⟩ := sum_φ_le (q := 19 / 2) (by norm_num) hc hn
  set B : ℕ → ℝ := fun k => Real.pi ^ (-(3 / 2 : ℝ)) *
    (35 / 32 * φ (-(7 / 2)) (r ^ 2) (n₁ + k) + r ^ 2 / 6 * φ (-(9 / 2)) (r ^ 2) (n₁ + k) +
      w4 * φ (-(11 / 2)) (r ^ 2) (n₁ + k) + w6 * φ (-(15 / 2)) (r ^ 2) (n₁ + k) +
      800 / 27 * r ^ 10 * φ (-(19 / 2)) (r ^ 2) (n₁ + k)) with hB
  have hBs : Summable B :=
    (((((s2.mul_left _).add (s3.mul_left _)).add (s4.mul_left _)).add (s6.mul_left _)).add (s8.mul_left _)).mul_left _
  have hpt : ∀ k : ℕ, |ax x (n₁ + k) - m r (S4 x) ((n₁ + k : ℕ) : ℝ)| ≤ B k := by
    intro k
    have hnk : 0 < n₁ + k := by omega
    have hcast : ((n₁ + k : ℕ) : ℝ) = (n₁ : ℝ) + k := by push_cast; ring
    have hβk : r ≤ 1 / 10 * ((n₁ + k : ℕ) : ℝ) := by
      rw [hcast]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have hn3k : r ^ 4 ≤ ((n₁ + k : ℕ) : ℝ) ^ 3 := by
      rw [hcast]; exact hn3.trans (pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) 3)
    have h := a_close hr hnk hβk hn3k
    rw [← hrdef, mul_assoc, phiW_eq r (by positivity), hcast] at h
    simp only [hB]; rw [hcast]; exact h
  have hms : Summable (fun k : ℕ => m r (S4 x) ((n₁ + k : ℕ) : ℝ)) := by
    obtain ⟨u1, -⟩ := sum_φ_le (q := 3 / 2) (by norm_num) hc hn
    obtain ⟨u2, -⟩ := sum_φ_le (q := 5 / 2) (by norm_num) hc hn
    obtain ⟨u3, -⟩ := sum_φ_le (q := 7 / 2) (by norm_num) hc hn
    obtain ⟨u4, -⟩ := sum_φ_le (q := 9 / 2) (by norm_num) hc hn
    refine ((((u1.sub (u2.mul_left (3 / 8))).add (u3.mul_left (r ^ 2 / 2))).sub (u4.mul_left (S4 x / 6))).mul_left
      (Real.pi ^ (-(3 / 2 : ℝ)))).congr (fun k => ?_)
    unfold m; push_cast; ring_nf
  have has : Summable (fun k : ℕ => ax x (n₁ + k)) :=
    (summable_nat_add_iff n₁).mpr (summable_prod x) |>.congr (fun k => by unfold ax; rw [add_comm])
  have hds : Summable (fun k : ℕ => ax x (n₁ + k) - m r (S4 x) ((n₁ + k : ℕ) : ℝ)) := has.sub hms
  refine ⟨hds, ?_⟩
  have hnorm := norm_tsum_le_tsum_norm hds.norm
  simp only [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ((Summable.tsum_le_tsum hpt hds.abs hBs).trans ?_)
  -- the sum of `B`
  have hπ0 : 0 ≤ Real.pi ^ (-(3 / 2 : ℝ)) := by positivity
  have hw4 : 0 ≤ w4 := by positivity
  have hw6 : 0 ≤ w6 := by positivity
  have eB : ∑' k, B k = Real.pi ^ (-(3 / 2 : ℝ)) *
      (35 / 32 * ∑' k : ℕ, φ (-(7 / 2)) (r ^ 2) (n₁ + k) + r ^ 2 / 6 * ∑' k : ℕ, φ (-(9 / 2)) (r ^ 2) (n₁ + k) +
        w4 * ∑' k : ℕ, φ (-(11 / 2)) (r ^ 2) (n₁ + k) + w6 * ∑' k : ℕ, φ (-(15 / 2)) (r ^ 2) (n₁ + k) +
        800 / 27 * r ^ 10 * ∑' k : ℕ, φ (-(19 / 2)) (r ^ 2) (n₁ + k)) := by
    simp only [hB]
    rw [show (800 / 27 * r ^ 10 * ∑' k : ℕ, φ (-(19 / 2)) (r ^ 2) (n₁ + k)) =
      ∑' k : ℕ, 800 / 27 * r ^ 10 * φ (-(19 / 2)) (r ^ 2) (n₁ + k) by rw [tsum_mul_left]]
    rw [tsum_mul_left, (((((s2.mul_left _).add (s3.mul_left _)).add (s4.mul_left _)).add (s6.mul_left _))).tsum_add
      (s8.mul_left _), ((((s2.mul_left _).add (s3.mul_left _)).add (s4.mul_left _))).tsum_add (s6.mul_left _),
      (((s2.mul_left _).add (s3.mul_left _))).tsum_add (s4.mul_left _), (s2.mul_left _).tsum_add (s3.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
  rw [eB]
  unfold Bcmp
  set K := Real.exp (r ^ 2 / ((n₁ - 1) * n₁))
  set p := Real.pi ^ (-(3 / 2 : ℝ))
  have h2 := mul_le_mul_of_nonneg_left t2 (by norm_num : (0 : ℝ) ≤ 35 / 32)
  have h3 := mul_le_mul_of_nonneg_left t3 (by positivity : (0 : ℝ) ≤ r ^ 2 / 6)
  have h4 := mul_le_mul_of_nonneg_left t4 hw4
  have h6 := mul_le_mul_of_nonneg_left t6 hw6
  have h8 := mul_le_mul_of_nonneg_left t8 (by positivity : (0 : ℝ) ≤ 800 / 27 * r ^ 10)
  have key : 35 / 32 * ∑' k : ℕ, φ (-(7 / 2)) (r ^ 2) (n₁ + k) + r ^ 2 / 6 * ∑' k : ℕ, φ (-(9 / 2)) (r ^ 2) (n₁ + k) +
        w4 * ∑' k : ℕ, φ (-(11 / 2)) (r ^ 2) (n₁ + k) + w6 * ∑' k : ℕ, φ (-(15 / 2)) (r ^ 2) (n₁ + k) +
        800 / 27 * r ^ 10 * ∑' k : ℕ, φ (-(19 / 2)) (r ^ 2) (n₁ + k) ≤
      K * (35 / 32 * (Real.Gamma (7 / 2 - 1) * (r ^ 2) ^ (1 - 7 / 2 : ℝ)) +
        r ^ 2 / 6 * (Real.Gamma (9 / 2 - 1) * (r ^ 2) ^ (1 - 9 / 2 : ℝ)) +
        w4 * (Real.Gamma (11 / 2 - 1) * (r ^ 2) ^ (1 - 11 / 2 : ℝ)) +
        w6 * (Real.Gamma (15 / 2 - 1) * (r ^ 2) ^ (1 - 15 / 2 : ℝ)) +
        800 / 27 * r ^ 10 * (Real.Gamma (19 / 2 - 1) * (r ^ 2) ^ (1 - 19 / 2 : ℝ))) := by
    linarith
  calc p * (35 / 32 * ∑' k : ℕ, φ (-(7 / 2)) (r ^ 2) (n₁ + k) + r ^ 2 / 6 * ∑' k : ℕ, φ (-(9 / 2)) (r ^ 2) (n₁ + k) +
        w4 * ∑' k : ℕ, φ (-(11 / 2)) (r ^ 2) (n₁ + k) + w6 * ∑' k : ℕ, φ (-(15 / 2)) (r ^ 2) (n₁ + k) +
        800 / 27 * r ^ 10 * ∑' k : ℕ, φ (-(19 / 2)) (r ^ 2) (n₁ + k))
      ≤ p * (K * (35 / 32 * (Real.Gamma (7 / 2 - 1) * (r ^ 2) ^ (1 - 7 / 2 : ℝ)) +
        r ^ 2 / 6 * (Real.Gamma (9 / 2 - 1) * (r ^ 2) ^ (1 - 9 / 2 : ℝ)) +
        w4 * (Real.Gamma (11 / 2 - 1) * (r ^ 2) ^ (1 - 11 / 2 : ℝ)) +
        w6 * (Real.Gamma (15 / 2 - 1) * (r ^ 2) ^ (1 - 15 / 2 : ℝ)) +
        800 / 27 * r ^ 10 * (Real.Gamma (19 / 2 - 1) * (r ^ 2) ^ (1 - 19 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left key hπ0
    _ = _ := by ring

/-! ### The tail of `m`, by components -/

/-- `Zm = (Zq(3/2) + (3/8)Zq(5/2) + (c/2)Zq(7/2) + (S/6)Zq(9/2))/12`. -/
def Zm (r S : ℝ) (n₁ : ℕ) : ℝ :=
  (Zq (3 / 2) (r ^ 2) n₁ + 3 / 8 * Zq (5 / 2) (r ^ 2) n₁ + r ^ 2 / 2 * Zq (7 / 2) (r ^ 2) n₁ +
    S / 6 * Zq (9 / 2) (r ^ 2) n₁) / 12

theorem quad_m {r S : ℝ} (hr : 0 < r) (hS : 0 ≤ S) {n₁ : ℕ} (hn : 2 ≤ n₁) :
    |∑' k : ℕ, m r S ((n₁ : ℝ) + k) - m r S n₁ / 2 - ∫ s in Ioi (n₁ : ℝ), m r S s| ≤
      Real.pi ^ (-(3 / 2 : ℝ)) * Zm r S n₁ := by
  have hc : 0 < r ^ 2 := by positivity
  obtain ⟨u1, v1⟩ := quad_comp (a := 3 / 2) (by norm_num) hc hn
  obtain ⟨u2, v2⟩ := quad_comp (a := 5 / 2) (by norm_num) hc hn
  obtain ⟨u3, v3⟩ := quad_comp (a := 7 / 2) (by norm_num) hc hn
  obtain ⟨u4, v4⟩ := quad_comp (a := 9 / 2) (by norm_num) hc hn
  have hn' : (0 : ℝ) < n₁ := by have : (2 : ℝ) ≤ n₁ := by exact_mod_cast hn
                                linarith
  have hsub : ∀ q, 1 < q → IntegrableOn (φ (-q) (r ^ 2)) (Ioi (n₁ : ℝ)) := fun q hq =>
    (φ_int q hq hr).mono_set (fun s (hs : (n₁ : ℝ) < s) => lt_trans hn' hs)
  rw [integral_m_on (hsub _ (by norm_num)) (hsub _ (by norm_num)) (hsub _ (by norm_num)) (hsub _ (by norm_num))]
  have et : ∑' k : ℕ, m r S ((n₁ : ℝ) + k) = Real.pi ^ (-(3 / 2 : ℝ)) * (∑' k : ℕ, φ (-(3 / 2)) (r ^ 2) (n₁ + k) -
      3 / 8 * ∑' k : ℕ, φ (-(5 / 2)) (r ^ 2) (n₁ + k) + r ^ 2 / 2 * ∑' k : ℕ, φ (-(7 / 2)) (r ^ 2) (n₁ + k) -
      S / 6 * ∑' k : ℕ, φ (-(9 / 2)) (r ^ 2) (n₁ + k)) := by
    unfold m
    rw [tsum_mul_left, ((u1.sub (u2.mul_left _)).add (u3.mul_left _)).tsum_sub (u4.mul_left _),
      (u1.sub (u2.mul_left _)).tsum_add (u3.mul_left _), u1.tsum_sub (u2.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
  rw [et]
  unfold m Zm
  set p := Real.pi ^ (-(3 / 2 : ℝ))
  have hp : 0 ≤ p := by positivity
  have e : p * (∑' k : ℕ, φ (-(3 / 2)) (r ^ 2) (n₁ + k) - 3 / 8 * ∑' k : ℕ, φ (-(5 / 2)) (r ^ 2) (n₁ + k) +
      r ^ 2 / 2 * ∑' k : ℕ, φ (-(7 / 2)) (r ^ 2) (n₁ + k) - S / 6 * ∑' k : ℕ, φ (-(9 / 2)) (r ^ 2) (n₁ + k)) -
      p * (φ (-(3 / 2)) (r ^ 2) n₁ - 3 / 8 * φ (-(5 / 2)) (r ^ 2) n₁ + r ^ 2 / 2 * φ (-(7 / 2)) (r ^ 2) n₁ -
        S / 6 * φ (-(9 / 2)) (r ^ 2) n₁) / 2 -
      p * ((∫ s in Ioi (n₁ : ℝ), φ (-(3 / 2)) (r ^ 2) s) - 3 / 8 * (∫ s in Ioi (n₁ : ℝ), φ (-(5 / 2)) (r ^ 2) s) +
        r ^ 2 / 2 * (∫ s in Ioi (n₁ : ℝ), φ (-(7 / 2)) (r ^ 2) s) - S / 6 * (∫ s in Ioi (n₁ : ℝ), φ (-(9 / 2)) (r ^ 2) s)) =
      p * ((∑' k : ℕ, φ (-(3 / 2)) (r ^ 2) (n₁ + k) - φ (-(3 / 2)) (r ^ 2) n₁ / 2 - ∫ s in Ioi (n₁ : ℝ), φ (-(3 / 2)) (r ^ 2) s) -
        3 / 8 * (∑' k : ℕ, φ (-(5 / 2)) (r ^ 2) (n₁ + k) - φ (-(5 / 2)) (r ^ 2) n₁ / 2 - ∫ s in Ioi (n₁ : ℝ), φ (-(5 / 2)) (r ^ 2) s) +
        r ^ 2 / 2 * (∑' k : ℕ, φ (-(7 / 2)) (r ^ 2) (n₁ + k) - φ (-(7 / 2)) (r ^ 2) n₁ / 2 - ∫ s in Ioi (n₁ : ℝ), φ (-(7 / 2)) (r ^ 2) s) -
        S / 6 * (∑' k : ℕ, φ (-(9 / 2)) (r ^ 2) (n₁ + k) - φ (-(9 / 2)) (r ^ 2) n₁ / 2 - ∫ s in Ioi (n₁ : ℝ), φ (-(9 / 2)) (r ^ 2) s)) := by
    ring
  rw [e, abs_mul, abs_of_nonneg hp]
  refine mul_le_mul_of_nonneg_left ?_ hp
  have hc2 : 0 ≤ r ^ 2 / 2 := by positivity
  have hS6 : 0 ≤ S / 6 := by positivity
  set R1 := ∑' k : ℕ, φ (-(3 / 2)) (r ^ 2) (n₁ + k) - φ (-(3 / 2)) (r ^ 2) n₁ / 2 - ∫ s in Ioi (n₁ : ℝ), φ (-(3 / 2)) (r ^ 2) s
  set R2 := ∑' k : ℕ, φ (-(5 / 2)) (r ^ 2) (n₁ + k) - φ (-(5 / 2)) (r ^ 2) n₁ / 2 - ∫ s in Ioi (n₁ : ℝ), φ (-(5 / 2)) (r ^ 2) s
  set R3 := ∑' k : ℕ, φ (-(7 / 2)) (r ^ 2) (n₁ + k) - φ (-(7 / 2)) (r ^ 2) n₁ / 2 - ∫ s in Ioi (n₁ : ℝ), φ (-(7 / 2)) (r ^ 2) s
  set R4 := ∑' k : ℕ, φ (-(9 / 2)) (r ^ 2) (n₁ + k) - φ (-(9 / 2)) (r ^ 2) n₁ / 2 - ∫ s in Ioi (n₁ : ℝ), φ (-(9 / 2)) (r ^ 2) s
  have a1 := abs_le.mp v1
  have a2 := abs_le.mp v2
  have a3 := abs_le.mp v3
  have a4 := abs_le.mp v4
  have b3 := mul_le_mul_of_nonneg_left (abs_le_abs a3.2 (by linarith [a3.1])) hc2
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left a3.2 hc2, mul_le_mul_of_nonneg_left (neg_le.mp a3.1) hc2,
      mul_le_mul_of_nonneg_left a4.2 hS6, mul_le_mul_of_nonneg_left (neg_le.mp a4.1) hS6]
  · nlinarith [mul_le_mul_of_nonneg_left a3.2 hc2, mul_le_mul_of_nonneg_left (neg_le.mp a3.1) hc2,
      mul_le_mul_of_nonneg_left a4.2 hS6, mul_le_mul_of_nonneg_left (neg_le.mp a4.1) hS6]

end

end TopDown.Statics.Green.GreenLeadingPieces
