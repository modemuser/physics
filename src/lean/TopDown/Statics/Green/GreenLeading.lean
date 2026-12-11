import TopDown.Statics.Green.GreenLeadingPieces

/-!
# Run 968 step 3 — the leading term of F′, proved (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-030
**Shows:**
- Formalises top-down statements including poly_exp_gen, exp_lower, exp_le_inv, rsq_inv, K_le, num_cmp.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenLeading

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCoins TopDown.Statics.Green.GreenTail TopDown.Statics.Green.GreenRateEnd TopDown.Statics.Green.GreenRate TopDown.Statics.Green.GreenSlopeLazy
open TopDown.Statics.Green.GreenThirdOrder TopDown.Statics.Green.GreenTrapezoid TopDown.Statics.Green.GreenSums TopDown.Statics.Green.GreenLeadingStep TopDown.Statics.Green.GreenLeadingTails TopDown.Statics.Green.GreenLeadingPieces
open TopDown.Statics.Green.GreenAssembly
open Finset Filter Topology MeasureTheory Set

noncomputable section

/-! ### Small numeric tools -/

/-- `s^k e^{−as²}` decreases for `s ≥ s₀` once `2as₀² ≥ k`. -/
lemma poly_exp_gen (k : ℕ) {s s0 a : ℝ} (hs0 : 0 < s0) (hs : s0 ≤ s) (ha : 0 < a) (hc : (k : ℝ) ≤ 2 * a * s0 ^ 2) :
    s ^ k * Real.exp (-(a * s ^ 2)) ≤ s0 ^ k * Real.exp (-(a * s0 ^ 2)) := by
  set u := s / s0 with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hs0]; linarith
  have hsu : s = s0 * u := by rw [hu]; field_simp
  have huk : u ^ k ≤ Real.exp (k * (u - 1)) := by
    have h := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (u - 1)] :
      u ≤ Real.exp (u - 1)) k
    rwa [← Real.exp_nat_mul] at h
  have hgap : k * (u - 1) ≤ a * s ^ 2 - a * s0 ^ 2 := by
    rw [hsu]
    have : a * (s0 * u) ^ 2 - a * s0 ^ 2 = a * s0 ^ 2 * (u - 1) * (u + 1) := by ring
    rw [this]
    have h0 : (0 : ℝ) ≤ u - 1 := by linarith
    have h2 : (k : ℝ) * (u - 1) ≤ 2 * a * s0 ^ 2 * (u - 1) := mul_le_mul_of_nonneg_right hc h0
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ a * s0 ^ 2) h0) h0]
  rw [hsu, mul_pow]
  calc s0 ^ k * u ^ k * Real.exp (-(a * (s0 * u) ^ 2))
      ≤ s0 ^ k * Real.exp (k * (u - 1)) * Real.exp (-(a * (s0 * u) ^ 2)) := by gcongr
    _ = s0 ^ k * Real.exp (k * (u - 1) - a * (s0 * u) ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ s0 ^ k * Real.exp (-(a * s0 ^ 2)) := by
        gcongr; rw [← hsu]; linarith

lemma exp_lower (k : ℕ) : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
  have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
  rwa [← Real.exp_nat_mul, mul_one] at h

/-- `e^x ≤ 1/(1−x)` for `0 ≤ x < 1`. -/
lemma exp_le_inv {x : ℝ} (h1 : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h := Real.add_one_le_exp (-x)
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
  linarith

lemma rsq_inv {r : ℝ} (hr : 0 < r) (k : ℕ) {q : ℝ} (hq : 2 * q = -(k : ℝ)) : (r ^ 2) ^ q = 1 / r ^ k := by
  rw [rsq_rpow hr, hq, rpow_negnat hr]

/-! ### The comparison piece: `r⁴·Bcmp ≤ 24/5` -/

lemma K_le {r s : ℝ} {n₁ : ℕ} (hs : 10 ≤ s) (hs3 : s ^ 3 = r) (hn1 : s ^ 4 ≤ n₁) :
    Real.exp (r ^ 2 / ((n₁ - 1) * n₁)) ≤ 10103 / 10000 := by
  have hs4 : 10000 ≤ s ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hs 4]
  have hn : (10000 : ℝ) ≤ n₁ := le_trans hs4 hn1
  have hx : r ^ 2 / ((n₁ - 1) * n₁) ≤ 101 / 10000 := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    have e : r ^ 2 = s ^ 2 * s ^ 4 := by rw [← hs3]; ring
    have h1 : ((s ^ 4 - 1) * s ^ 4 : ℝ) ≤ ((n₁ : ℝ) - 1) * n₁ := by
      apply mul_le_mul (by linarith) hn1 (by positivity) (by linarith)
    have h2 : s ^ 2 * s ^ 4 * 10000 ≤ 101 * ((s ^ 4 - 1) * s ^ 4) := by
      have hs2 : 100 ≤ s ^ 2 := by nlinarith
      have : s ^ 4 = s ^ 2 * s ^ 2 := by ring
      nlinarith [mul_le_mul_of_nonneg_left hs2 (by positivity : (0 : ℝ) ≤ s ^ 4)]
    rw [e]; nlinarith
  refine (Real.exp_le_exp.mpr hx).trans ((exp_le_inv (by norm_num)).trans ?_)
  norm_num

theorem num_cmp {r s : ℝ} {n₁ : ℕ} (hs : 10 ≤ s) (hs3 : s ^ 3 = r) (hn1 : s ^ 4 ≤ n₁) :
    r ^ 4 * Bcmp r n₁ ≤ 24 / 5 := by
  have hr : 1000 ≤ r := by rw [← hs3]; nlinarith [pow_le_pow_left₀ (by norm_num) hs 3]
  have hr0 : 0 < r := by linarith
  have hK := K_le hs hs3 hn1
  unfold Bcmp
  norm_num only
  rw [G52, G72, G92, G132, G172, rsq_inv hr0 5 (by norm_num), rsq_inv hr0 7 (by norm_num),
    rsq_inv hr0 9 (by norm_num), rsq_inv hr0 13 (by norm_num), rsq_inv hr0 17 (by norm_num)]
  set K := Real.exp (r ^ 2 / ((n₁ - 1) * n₁))
  have hK0 : 0 < K := Real.exp_pos _
  set u := 1 / r with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 1000 := by rw [hu]; exact one_div_le_one_div_of_le (by norm_num) hr
  have hp := pi_sqrt
  -- `r⁴·(…) = (p√π)·Y(u)`
  have e : r ^ 4 * (K * Real.pi ^ (-(3 / 2 : ℝ)) *
      (35 / 32 * (3 * √Real.pi / 4 * (1 / r ^ 5)) + r ^ 2 / 6 * (15 * √Real.pi / 8 * (1 / r ^ 7)) +
        (3 / 2 * r ^ 4 + 3 / 8 + 20 / 9 * r ^ 5) * (105 * √Real.pi / 16 * (1 / r ^ 9)) +
        (r ^ 8 + r ^ 4) / 6 * (10395 * √Real.pi / 64 * (1 / r ^ 13)) +
        800 / 27 * r ^ 10 * (2027025 * √Real.pi / 256 * (1 / r ^ 17)))) =
      K * (Real.pi ^ (-(3 / 2 : ℝ)) * √Real.pi) *
        (14 + 7 / 12 + u * (105 / 128 + 15 / 48 + 315 / 32 + 10395 / 384) + u ^ 5 * (315 / 128 + 10395 / 384) +
          u ^ 3 * (800 / 27 * (2027025 / 256))) := by
    rw [hu]; field_simp; ring
  rw [e, hp]
  have hY : 14 + 7 / 12 + u * (105 / 128 + 15 / 48 + 315 / 32 + 10395 / 384) + u ^ 5 * (315 / 128 + 10395 / 384) +
      u ^ 3 * (800 / 27 * (2027025 / 256)) ≤ 1463 / 100 := by
    have h3 : u ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hu0.le hu1 3
    have h5 : u ^ 5 ≤ (1 / 1000) ^ 5 := pow_le_pow_left₀ hu0.le hu1 5
    norm_num at h3 h5 ⊢; nlinarith
  have hπ : 3.14 < Real.pi := Real.pi_gt_d2
  have hY0 : 0 ≤ 14 + 7 / 12 + u * (105 / 128 + 15 / 48 + 315 / 32 + 10395 / 384) + u ^ 5 * (315 / 128 + 10395 / 384) +
      u ^ 3 * (800 / 27 * (2027025 / 256)) := by positivity
  calc K * (1 / Real.pi) * (14 + 7 / 12 + u * (105 / 128 + 15 / 48 + 315 / 32 + 10395 / 384) +
        u ^ 5 * (315 / 128 + 10395 / 384) + u ^ 3 * (800 / 27 * (2027025 / 256)))
      ≤ (10103 / 10000) * (1 / 3.14) * (1463 / 100) := by
        gcongr
    _ ≤ 24 / 5 := by norm_num

/-! ### The quadrature piece: `r⁴·π^{−3/2}·Zm ≤ 1/1000` -/

lemma onepow_le_two {x q : ℝ} (hx : 0 ≤ x) (hq0 : 0 ≤ q) (hxq : x * q ≤ 1 / 2) : (1 + x) ^ q ≤ 2 := by
  have h1 : (1 + x) ^ q ≤ (Real.exp x) ^ q :=
    Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp x]) hq0
  rw [← Real.exp_mul] at h1
  refine h1.trans ((Real.exp_le_exp.mpr hxq).trans ((exp_le_inv (by norm_num)).trans ?_))
  norm_num

lemma Zq_le {a r : ℝ} (ha : 1 ≤ a) (ha9 : a ≤ 5) (hr : 0 < r) {n₁ : ℕ} (hn : 10000 ≤ (n₁ : ℝ)) :
    Zq a (r ^ 2) n₁ ≤ 2 * (a * (a + 1) * Real.Gamma (a + 1) + 2 * (a + 1) * Real.Gamma (a + 2) +
      Real.Gamma (a + 3)) * (r ^ 2) ^ (-a - 1) := by
  have hc : 0 < r ^ 2 := by positivity
  have hx : (0 : ℝ) ≤ 2 / n₁ := by positivity
  have hxq : ∀ q : ℝ, 0 ≤ q → q ≤ 9 → (1 + 2 / (n₁ : ℝ)) ^ q ≤ 2 := fun q h0 h9 =>
    onepow_le_two hx h0 (by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith)
  have g1 := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < a + 1)
  have g2 := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < a + 2)
  have g3 := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < a + 3)
  have e1 : (r ^ 2) ^ (1 - (a + 2)) = (r ^ 2) ^ (-a - 1) := by congr 1; ring
  have e2 : r ^ 2 * (r ^ 2) ^ (1 - (a + 3)) = (r ^ 2) ^ (-a - 1) := by
    calc r ^ 2 * (r ^ 2) ^ (1 - (a + 3)) = (r ^ 2) ^ (1 : ℝ) * (r ^ 2) ^ (1 - (a + 3)) := by rw [Real.rpow_one]
      _ = (r ^ 2) ^ ((1 : ℝ) + (1 - (a + 3))) := (Real.rpow_add hc _ _).symm
      _ = (r ^ 2) ^ (-a - 1) := by congr 1; ring
  have e3 : (r ^ 2) ^ 2 * (r ^ 2) ^ (1 - (a + 4)) = (r ^ 2) ^ (-a - 1) := by
    rw [← Real.rpow_natCast (r ^ 2) 2, ← Real.rpow_add hc]; congr 1; push_cast; ring
  have hP : 0 < (r ^ 2) ^ (-a - 1) := Real.rpow_pos_of_pos hc _
  unfold Zq
  have k1 := hxq (a + 2) (by linarith) (by linarith)
  have k2 := hxq (a + 3) (by linarith) (by linarith)
  have k3 := hxq (a + 4) (by linarith) (by linarith)
  have f1 : a * (a + 1) * ((1 + 2 / (n₁ : ℝ)) ^ (a + 2) * (Real.Gamma (a + 1) * (r ^ 2) ^ (1 - (a + 2)))) ≤
      a * (a + 1) * (2 * (Real.Gamma (a + 1) * (r ^ 2) ^ (-a - 1))) := by
    rw [e1]; gcongr
  have f2 : 2 * (a + 1) * r ^ 2 * ((1 + 2 / (n₁ : ℝ)) ^ (a + 3) * (Real.Gamma (a + 2) * (r ^ 2) ^ (1 - (a + 3)))) ≤
      2 * (a + 1) * (2 * (Real.Gamma (a + 2) * (r ^ 2) ^ (-a - 1))) := by
    rw [← e2]
    have : 0 ≤ Real.Gamma (a + 2) * (r ^ 2 * (r ^ 2) ^ (1 - (a + 3))) := by rw [e2]; positivity
    calc 2 * (a + 1) * r ^ 2 * ((1 + 2 / (n₁ : ℝ)) ^ (a + 3) * (Real.Gamma (a + 2) * (r ^ 2) ^ (1 - (a + 3))))
        = 2 * (a + 1) * ((1 + 2 / (n₁ : ℝ)) ^ (a + 3) * (Real.Gamma (a + 2) * (r ^ 2 * (r ^ 2) ^ (1 - (a + 3))))) := by
          ring
      _ ≤ 2 * (a + 1) * (2 * (Real.Gamma (a + 2) * (r ^ 2 * (r ^ 2) ^ (1 - (a + 3))))) := by gcongr
  have f3 : (r ^ 2) ^ 2 * ((1 + 2 / (n₁ : ℝ)) ^ (a + 4) * (Real.Gamma (a + 3) * (r ^ 2) ^ (1 - (a + 4)))) ≤
      2 * (Real.Gamma (a + 3) * (r ^ 2) ^ (-a - 1)) := by
    rw [← e3]
    have : 0 ≤ Real.Gamma (a + 3) * ((r ^ 2) ^ 2 * (r ^ 2) ^ (1 - (a + 4))) := by rw [e3]; positivity
    calc (r ^ 2) ^ 2 * ((1 + 2 / (n₁ : ℝ)) ^ (a + 4) * (Real.Gamma (a + 3) * (r ^ 2) ^ (1 - (a + 4))))
        = (1 + 2 / (n₁ : ℝ)) ^ (a + 4) * (Real.Gamma (a + 3) * ((r ^ 2) ^ 2 * (r ^ 2) ^ (1 - (a + 4)))) := by ring
      _ ≤ 2 * (Real.Gamma (a + 3) * ((r ^ 2) ^ 2 * (r ^ 2) ^ (1 - (a + 4)))) := by gcongr
  have : 2 * (a * (a + 1) * Real.Gamma (a + 1) + 2 * (a + 1) * Real.Gamma (a + 2) + Real.Gamma (a + 3)) *
      (r ^ 2) ^ (-a - 1) = a * (a + 1) * (2 * (Real.Gamma (a + 1) * (r ^ 2) ^ (-a - 1))) +
        2 * (a + 1) * (2 * (Real.Gamma (a + 2) * (r ^ 2) ^ (-a - 1))) + 2 * (Real.Gamma (a + 3) * (r ^ 2) ^ (-a - 1)) := by
    ring
  rw [this]; linarith

theorem num_quad {r s S : ℝ} {n₁ : ℕ} (hs : 10 ≤ s) (hs3 : s ^ 3 = r) (hn1 : s ^ 4 ≤ n₁) (hS0 : 0 ≤ S)
    (hS : S ≤ r ^ 4) : r ^ 4 * (Real.pi ^ (-(3 / 2 : ℝ)) * Zm r S n₁) ≤ 1 / 1000 := by
  have hr : 1000 ≤ r := by rw [← hs3]; nlinarith [pow_le_pow_left₀ (by norm_num) hs 3]
  have hr0 : 0 < r := by linarith
  have hn : (10000 : ℝ) ≤ n₁ := le_trans (by nlinarith [pow_le_pow_left₀ (by norm_num) hs 4]) hn1
  have z1 := Zq_le (a := 3 / 2) (by norm_num) (by norm_num) hr0 hn
  have z2 := Zq_le (a := 5 / 2) (by norm_num) (by norm_num) hr0 hn
  have z3 := Zq_le (a := 7 / 2) (by norm_num) (by norm_num) hr0 hn
  have z4 := Zq_le (a := 9 / 2) (by norm_num) (by norm_num) hr0 hn
  norm_num only at z1 z2 z3 z4
  rw [G52, G72, G92, rsq_inv hr0 5 (by norm_num)] at z1
  rw [G72, G92, G112, rsq_inv hr0 7 (by norm_num)] at z2
  rw [G92, G112, G132, rsq_inv hr0 9 (by norm_num)] at z3
  rw [G112, G132, G152, rsq_inv hr0 11 (by norm_num)] at z4
  set q := √Real.pi
  have hq : 0 < q := Real.sqrt_pos.mpr Real.pi_pos
  set p := Real.pi ^ (-(3 / 2 : ℝ))
  have hp0 : 0 < p := by positivity
  have hpq : p * q = 1 / Real.pi := pi_sqrt
  unfold Zm
  have hc2 : 0 ≤ r ^ 2 / 2 := by positivity
  have hS6 : 0 ≤ S / 6 := by positivity
  -- bound `Zm` by the four Gamma sums
  have hZ : (Zq (3 / 2) (r ^ 2) n₁ + 3 / 8 * Zq (5 / 2) (r ^ 2) n₁ + r ^ 2 / 2 * Zq (7 / 2) (r ^ 2) n₁ +
      S / 6 * Zq (9 / 2) (r ^ 2) n₁) / 12 ≤ q / 6 * (75 / 4 / r ^ 5 + (3 / 8 * (2940 / 32) / r ^ 7 +
        r ^ 2 / 2 * (34020 / 64) / r ^ 9 + r ^ 4 / 6 * (457380 / 128) / r ^ 11)) := by
    have w1 : Zq (3 / 2) (r ^ 2) n₁ ≤ 2 * q * (75 / 4) / r ^ 5 := by
      refine z1.trans (le_of_eq ?_); ring
    have w2 : Zq (5 / 2) (r ^ 2) n₁ ≤ 2 * q * (2940 / 32) / r ^ 7 := by
      refine z2.trans (le_of_eq ?_); ring
    have w3 : Zq (7 / 2) (r ^ 2) n₁ ≤ 2 * q * (34020 / 64) / r ^ 9 := by
      refine z3.trans (le_of_eq ?_); ring
    have w4 : Zq (9 / 2) (r ^ 2) n₁ ≤ 2 * q * (457380 / 128) / r ^ 11 := by
      refine z4.trans (le_of_eq ?_); ring
    have v3 := mul_le_mul_of_nonneg_left w3 hc2
    have v4 := mul_le_mul_of_nonneg_left w4 hS6
    have v4' : S / 6 * (2 * q * (457380 / 128) / r ^ 11) ≤ r ^ 4 / 6 * (2 * q * (457380 / 128) / r ^ 11) := by
      gcongr
    have e : q / 6 * (75 / 4 / r ^ 5 + (3 / 8 * (2940 / 32) / r ^ 7 + r ^ 2 / 2 * (34020 / 64) / r ^ 9 +
        r ^ 4 / 6 * (457380 / 128) / r ^ 11)) = (2 * q * (75 / 4) / r ^ 5 + 3 / 8 * (2 * q * (2940 / 32) / r ^ 7) +
          r ^ 2 / 2 * (2 * q * (34020 / 64) / r ^ 9) + r ^ 4 / 6 * (2 * q * (457380 / 128) / r ^ 11)) / 12 := by
      ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith
  set u := 1 / r with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 1000 := by rw [hu]; exact one_div_le_one_div_of_le (by norm_num) hr
  have e : r ^ 4 * (p * (q / 6 * (75 / 4 / r ^ 5 + (3 / 8 * (2940 / 32) / r ^ 7 + r ^ 2 / 2 * (34020 / 64) / r ^ 9 +
      r ^ 4 / 6 * (457380 / 128) / r ^ 11)))) =
      (p * q) / 6 * (75 / 4 * u + u ^ 3 * (3 / 8 * (2940 / 32) + 34020 / 128 + 457380 / 768)) := by
    rw [hu]; field_simp; ring
  have hπ : 3.14 < Real.pi := Real.pi_gt_d2
  have hY : 75 / 4 * u + u ^ 3 * (3 / 8 * (2940 / 32) + 34020 / 128 + 457380 / 768) ≤ 188 / 10000 := by
    have h3 : u ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hu0.le hu1 3
    norm_num at h3 ⊢; nlinarith
  calc r ^ 4 * (p * ((Zq (3 / 2) (r ^ 2) n₁ + 3 / 8 * Zq (5 / 2) (r ^ 2) n₁ + r ^ 2 / 2 * Zq (7 / 2) (r ^ 2) n₁ +
        S / 6 * Zq (9 / 2) (r ^ 2) n₁) / 12))
      ≤ r ^ 4 * (p * (q / 6 * (75 / 4 / r ^ 5 + (3 / 8 * (2940 / 32) / r ^ 7 + r ^ 2 / 2 * (34020 / 64) / r ^ 9 +
        r ^ 4 / 6 * (457380 / 128) / r ^ 11)))) := by gcongr
    _ = (p * q) / 6 * (75 / 4 * u + u ^ 3 * (3 / 8 * (2940 / 32) + 34020 / 128 + 457380 / 768)) := e
    _ ≤ (1 / 3.14) / 6 * (188 / 10000) := by
        rw [hpq]; gcongr
    _ ≤ 1 / 1000 := by norm_num

/-! ### The early window and the head of `m` -/

lemma hdom_inv_sq {s : ℝ} (hs : 0 < s) : hdom (1 / s ^ 2) = s ^ 3 * Real.exp (-(1 / 2 * s ^ 2)) := by
  rw [hdom_eq (by positivity)]
  have hsq : √(1 / s ^ 2) = 1 / s := by
    rw [show (1 : ℝ) / s ^ 2 = (1 / s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsq]
  congr 1
  · field_simp
  · congr 1; field_simp

lemma big_exp (k : ℕ) {y : ℝ} (hy : (k : ℝ) ≤ y) : (2.7182818283 : ℝ) ^ k ≤ Real.exp y :=
  (exp_lower k).trans (Real.exp_le_exp.mpr hy)

theorem num_early {r s : ℝ} {n₁ : ℕ} (hs : 10 ≤ s) (hs3 : s ^ 3 = r) (hn1 : (n₁ : ℝ) ≤ s ^ 4 + 1) :
    r ^ 4 * (n₁ * hdom (1 / s ^ 2) / r ^ 3) ≤ 1 / 1000 := by
  have hsp : 0 < s := by linarith
  have hr0 : 0 < r := by rw [← hs3]; positivity
  rw [hdom_inv_sq hsp]
  have e : r ^ 4 * (n₁ * (s ^ 3 * Real.exp (-(1 / 2 * s ^ 2))) / r ^ 3) =
      n₁ * s ^ 6 * Real.exp (-(1 / 2 * s ^ 2)) := by
    rw [← hs3]; field_simp
  rw [e]
  have h1 : (n₁ : ℝ) * s ^ 6 ≤ 2 * s ^ 10 := by
    have : s ^ 4 + 1 ≤ 2 * s ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hs 4]
    calc (n₁ : ℝ) * s ^ 6 ≤ (2 * s ^ 4) * s ^ 6 := by gcongr; linarith
      _ = 2 * s ^ 10 := by ring
  have h2 := poly_exp_gen 10 (s0 := 10) (a := 1 / 2) (by norm_num) hs (by norm_num) (by norm_num)
  have h3 : (10 : ℝ) ^ 10 * Real.exp (-(1 / 2 * 10 ^ 2)) ≤ 1 / 2000 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := big_exp 50 (y := 1 / 2 * 10 ^ 2) (by norm_num)
    have : (10 : ℝ) ^ 10 ≤ 1 / 2000 * (2.7182818283 : ℝ) ^ 50 := by norm_num
    linarith
  have he := Real.exp_pos (-(1 / 2 * s ^ 2))
  calc (n₁ : ℝ) * s ^ 6 * Real.exp (-(1 / 2 * s ^ 2)) ≤ 2 * s ^ 10 * Real.exp (-(1 / 2 * s ^ 2)) := by gcongr
    _ = 2 * (s ^ 10 * Real.exp (-(1 / 2 * s ^ 2))) := by ring
    _ ≤ 2 * (1 / 2000) := by linarith
    _ = 1 / 1000 := by norm_num

/-- The head bound `Tn`. -/
def Tn (r S : ℝ) (n₁ : ℕ) : ℝ :=
  Real.pi ^ (-(3 / 2 : ℝ)) * (φ (-(3 / 2)) (r ^ 2) n₁ + 3 / 8 * φ (-(5 / 2)) (r ^ 2) n₁ +
    r ^ 2 / 2 * φ (-(7 / 2)) (r ^ 2) n₁ + S / 6 * φ (-(9 / 2)) (r ^ 2) n₁)

lemma m_head {r s S t : ℝ} {n₁ : ℕ} (hs : 10 ≤ s) (hs3 : s ^ 3 = r) (hn1 : (n₁ : ℝ) ≤ s ^ 4 + 1)
    (hS0 : 0 ≤ S) (ht : 0 < t) (htn : t ≤ n₁) : |m r S t| ≤ Tn r S n₁ := by
  have hc : r ^ 2 = s ^ 6 := by rw [← hs3]; ring
  have hcap : ∀ q : ℝ, 0 ≤ q → q ≤ 9 / 2 → q * n₁ ≤ r ^ 2 := by
    intro q h0 h9
    rw [hc]
    have : (9 / 2 : ℝ) * (s ^ 4 + 1) ≤ s ^ 6 := by
      have h4 : 10000 ≤ s ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hs 4]
      have : s ^ 6 = s ^ 2 * s ^ 4 := by ring
      nlinarith
    calc q * n₁ ≤ 9 / 2 * (s ^ 4 + 1) := by
          apply mul_le_mul h9 hn1 (by positivity) (by norm_num)
      _ ≤ s ^ 6 := this
  have m1 := φ_mono (q := 3 / 2) (by norm_num) ht htn (hcap _ (by norm_num) (by norm_num))
  have m2 := φ_mono (q := 5 / 2) (by norm_num) ht htn (hcap _ (by norm_num) (by norm_num))
  have m3 := φ_mono (q := 7 / 2) (by norm_num) ht htn (hcap _ (by norm_num) (by norm_num))
  have m4 := φ_mono (q := 9 / 2) (by norm_num) ht htn (hcap _ (by norm_num) (by norm_num))
  have p1 := φ_pos (-(3 / 2)) (r ^ 2) ht
  have p2 := φ_pos (-(5 / 2)) (r ^ 2) ht
  have p3 := φ_pos (-(7 / 2)) (r ^ 2) ht
  have p4 := φ_pos (-(9 / 2)) (r ^ 2) ht
  have hp : 0 < Real.pi ^ (-(3 / 2 : ℝ)) := by positivity
  have hc2 : 0 ≤ r ^ 2 / 2 := by positivity
  have hS6 : 0 ≤ S / 6 := by positivity
  unfold m Tn
  rw [abs_mul, abs_of_pos hp]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  rw [abs_le]; constructor
  · nlinarith [mul_le_mul_of_nonneg_left m2 (by norm_num : (0 : ℝ) ≤ 3 / 8), mul_le_mul_of_nonneg_left m4 hS6,
      mul_nonneg hc2 p3.le]
  · nlinarith [mul_le_mul_of_nonneg_left m3 hc2, mul_nonneg hS6 p4.le, mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8) p2.le]

theorem num_tiny {r s S : ℝ} {n₁ : ℕ} (hs : 10 ≤ s) (hs3 : s ^ 3 = r) (hn0 : s ^ 4 ≤ n₁)
    (hn1 : (n₁ : ℝ) ≤ s ^ 4 + 1) (hS0 : 0 ≤ S) (hS : S ≤ r ^ 4) :
    r ^ 4 * ((n₁ + 1 / 2) * Tn r S n₁) ≤ 1 / 1000 := by
  have hsp : 0 < s := by linarith
  have hs4 : 10000 ≤ s ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hs 4]
  have hn : (1 : ℝ) ≤ n₁ := by linarith
  have hn0' : (0 : ℝ) < n₁ := by linarith
  have hc : r ^ 2 = s ^ 6 := by rw [← hs3]; ring
  -- `e^{−c/n₁} ≤ e^{1 − s²}`
  have hE : Real.exp (-(r ^ 2) / n₁) ≤ Real.exp (1 - s ^ 2) := by
    apply Real.exp_le_exp.mpr
    rw [hc, neg_div, neg_le, neg_sub, le_div_iff₀ hn0']
    have : (s ^ 2 - 1) * (s ^ 4 + 1) ≤ s ^ 6 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hn1 (by nlinarith : (0 : ℝ) ≤ s ^ 2 - 1)]
  have hpow : ∀ q : ℝ, ∀ k : ℕ, (k : ℝ) ≤ q → (n₁ : ℝ) ^ (-q) ≤ 1 / (n₁ : ℝ) ^ k := by
    intro q k hk
    rw [← rpow_negnat hn0' k]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hE0 : 0 ≤ Real.exp (1 - s ^ 2) := (Real.exp_pos _).le
  -- the four terms
  have t1 : φ (-(3 / 2)) (r ^ 2) n₁ ≤ Real.exp (1 - s ^ 2) := by
    unfold φ
    have := hpow (3 / 2) 0 (by norm_num); simp only [pow_zero, div_one] at this
    calc (n₁ : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-r ^ 2 / n₁) ≤ 1 * Real.exp (1 - s ^ 2) := by
          gcongr
      _ = _ := one_mul _
  have t2 : φ (-(5 / 2)) (r ^ 2) n₁ ≤ Real.exp (1 - s ^ 2) := by
    unfold φ
    have := hpow (5 / 2) 0 (by norm_num); simp only [pow_zero, div_one] at this
    calc (n₁ : ℝ) ^ (-(5 / 2 : ℝ)) * Real.exp (-r ^ 2 / n₁) ≤ 1 * Real.exp (1 - s ^ 2) := by
          gcongr
      _ = _ := one_mul _
  have t3 : r ^ 2 * φ (-(7 / 2)) (r ^ 2) n₁ ≤ Real.exp (1 - s ^ 2) := by
    unfold φ
    have h3 := hpow (7 / 2) 3 (by norm_num)
    have hq : r ^ 2 * (1 / (n₁ : ℝ) ^ 3) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity), hc]
      calc s ^ 6 ≤ s ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ = (s ^ 4) ^ 3 := by ring
        _ ≤ (n₁ : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hn0 3
    calc r ^ 2 * ((n₁ : ℝ) ^ (-(7 / 2 : ℝ)) * Real.exp (-r ^ 2 / n₁))
        ≤ r ^ 2 * ((1 / (n₁ : ℝ) ^ 3) * Real.exp (1 - s ^ 2)) := by gcongr
      _ = (r ^ 2 * (1 / (n₁ : ℝ) ^ 3)) * Real.exp (1 - s ^ 2) := by ring
      _ ≤ 1 * Real.exp (1 - s ^ 2) := by gcongr
      _ = _ := one_mul _
  have t4 : S * φ (-(9 / 2)) (r ^ 2) n₁ ≤ Real.exp (1 - s ^ 2) := by
    unfold φ
    have h4 := hpow (9 / 2) 4 (by norm_num)
    have hq : S * (1 / (n₁ : ℝ) ^ 4) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      calc S ≤ r ^ 4 := hS
        _ = (s ^ 3) ^ 4 := by rw [hs3]
        _ ≤ (s ^ 4) ^ 4 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num)) 4
        _ ≤ (n₁ : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hn0 4
    calc S * ((n₁ : ℝ) ^ (-(9 / 2 : ℝ)) * Real.exp (-r ^ 2 / n₁))
        ≤ S * ((1 / (n₁ : ℝ) ^ 4) * Real.exp (1 - s ^ 2)) := by gcongr
      _ = (S * (1 / (n₁ : ℝ) ^ 4)) * Real.exp (1 - s ^ 2) := by ring
      _ ≤ 1 * Real.exp (1 - s ^ 2) := by gcongr
      _ = _ := one_mul _
  have hp1 : Real.pi ^ (-(3 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  have hp0 : 0 ≤ Real.pi ^ (-(3 / 2 : ℝ)) := by positivity
  have hT : Tn r S n₁ ≤ 3 * Real.exp (1 - s ^ 2) := by
    unfold Tn
    have hin : φ (-(3 / 2)) (r ^ 2) n₁ + 3 / 8 * φ (-(5 / 2)) (r ^ 2) n₁ + r ^ 2 / 2 * φ (-(7 / 2)) (r ^ 2) n₁ +
        S / 6 * φ (-(9 / 2)) (r ^ 2) n₁ ≤ 3 * Real.exp (1 - s ^ 2) := by
      have e3 : r ^ 2 / 2 * φ (-(7 / 2)) (r ^ 2) n₁ = (r ^ 2 * φ (-(7 / 2)) (r ^ 2) n₁) / 2 := by ring
      have e4 : S / 6 * φ (-(9 / 2)) (r ^ 2) n₁ = (S * φ (-(9 / 2)) (r ^ 2) n₁) / 6 := by ring
      rw [e3, e4]; linarith
    have hin0 : 0 ≤ φ (-(3 / 2)) (r ^ 2) n₁ + 3 / 8 * φ (-(5 / 2)) (r ^ 2) n₁ + r ^ 2 / 2 * φ (-(7 / 2)) (r ^ 2) n₁ +
        S / 6 * φ (-(9 / 2)) (r ^ 2) n₁ := by
      have := φ_pos (-(3 / 2)) (r ^ 2) hn0'; have := φ_pos (-(5 / 2)) (r ^ 2) hn0'
      have := φ_pos (-(7 / 2)) (r ^ 2) hn0'; have := φ_pos (-(9 / 2)) (r ^ 2) hn0'
      positivity
    nlinarith
  -- `r⁴(n₁ + ½) ≤ 2s¹⁶`, and `s¹⁶e^{−s²} ≤ 10¹⁶e^{−100}`
  have hR : r ^ 4 * ((n₁ : ℝ) + 1 / 2) ≤ 2 * s ^ 16 := by
    rw [← hs3]
    have : (n₁ : ℝ) + 1 / 2 ≤ 2 * s ^ 4 := by linarith
    calc (s ^ 3) ^ 4 * ((n₁ : ℝ) + 1 / 2) ≤ (s ^ 3) ^ 4 * (2 * s ^ 4) := by gcongr
      _ = 2 * s ^ 16 := by ring
  have h2 := poly_exp_gen 16 (s0 := 10) (a := 1) (by norm_num) hs (by norm_num) (by norm_num)
  have h3 : (10 : ℝ) ^ 16 * Real.exp (-(1 * 10 ^ 2)) ≤ 1 / 100000 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := big_exp 100 (y := 1 * 10 ^ 2) (by norm_num)
    have : (10 : ℝ) ^ 16 ≤ 1 / 100000 * (2.7182818283 : ℝ) ^ 100 := by norm_num
    linarith
  have he : Real.exp (1 - s ^ 2) = Real.exp 1 * Real.exp (-(1 * s ^ 2)) := by
    rw [← Real.exp_add]; ring_nf
  have he1 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  have hT0 : 0 ≤ Tn r S n₁ := by
    unfold Tn
    have := φ_pos (-(3 / 2)) (r ^ 2) hn0'; have := φ_pos (-(5 / 2)) (r ^ 2) hn0'
    have := φ_pos (-(7 / 2)) (r ^ 2) hn0'; have := φ_pos (-(9 / 2)) (r ^ 2) hn0'
    positivity
  have hx0 : 0 ≤ Real.exp (-(1 * s ^ 2)) := (Real.exp_pos _).le
  calc r ^ 4 * (((n₁ : ℝ) + 1 / 2) * Tn r S n₁) = (r ^ 4 * ((n₁ : ℝ) + 1 / 2)) * Tn r S n₁ := by ring
    _ ≤ (2 * s ^ 16) * (3 * Real.exp (1 - s ^ 2)) := by gcongr
    _ = 6 * Real.exp 1 * (s ^ 16 * Real.exp (-(1 * s ^ 2))) := by rw [he]; ring
    _ ≤ 6 * 3 * (1 / 100000) :=
        mul_le_mul (by linarith) (h2.trans h3) (by positivity) (by norm_num)
    _ ≤ 1 / 1000 := by norm_num

/-! ### The assembly -/

lemma ax_zero {x : Z3} (hx : x ≠ 0) : ax x 0 = 0 := by
  by_contra h
  unfold ax at h
  have h0 : p 0 (x 0) ≠ 0 := fun e => h (by rw [e]; ring)
  have h1 : p 0 (x 1) ≠ 0 := fun e => h (by rw [e]; ring)
  have h2 : p 0 (x 2) ≠ 0 := fun e => h (by rw [e]; ring)
  have hz : ∀ i, p 0 (x i) ≠ 0 → x i = 0 := by
    intro i hi
    by_contra hne
    exact hi (p_eq_zero (by rw [Nat.cast_zero, not_le]; exact abs_pos.mpr hne))
  apply hx; funext i
  fin_cases i
  · exact hz 0 h0
  · exact hz 1 h1
  · exact hz 2 h2

/-- The early window: `Σ_{n<n₁} aₙ ≤ n₁·hdom(1/s²)/r³` when every `n < n₁` has `n ≤ s⁴`. -/
lemma early_a {x : Z3} {s : ℝ} (hs : 10 ≤ s) (hs3 : s ^ 3 = eucl x) {n₁ : ℕ}
    (hlt : ∀ n < n₁, (n : ℝ) ≤ s ^ 4) :
    ∑ n ∈ range n₁, ax x n ≤ n₁ * hdom (1 / s ^ 2) / eucl x ^ 3 := by
  set r := eucl x with hrdef
  have hsp : 0 < s := by linarith
  have hr0 : 0 < r := by rw [← hs3]; positivity
  have hx0 : x ≠ 0 := by
    intro h; have : eucl x = 0 := by rw [h]; unfold eucl; simp
    linarith
  have hT : 1 / s ^ 2 ≤ 1 / 3 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hpt : ∀ n ∈ range n₁, ax x n ≤ hdom (1 / s ^ 2) / r ^ 3 := by
    intro n hn
    have hn' := hlt n (mem_range.mp hn)
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, ax_zero hx0]
      have : 0 ≤ hdom (1 / s ^ 2) := by unfold hdom; positivity
      positivity
    · have hnr : (0 : ℝ) < n := by exact_mod_cast hpos
      set t := (n : ℝ) / r ^ 2 with ht
      have ht0 : 0 < t := by positivity
      have hfl : ⌊r ^ 2 * t⌋₊ = n := by
        rw [ht, mul_div_cancel₀ _ (by positivity), Nat.floor_natCast]
      have hF := Fx_le hr0 ht0
      have hFx : Fx x t = r ^ 3 * ax x n := by unfold Fx; rw [← hrdef, hfl]
      have htT : t ≤ 1 / s ^ 2 := by
        rw [ht, div_le_div_iff₀ (by positivity) (by positivity), ← hs3]
        nlinarith [pow_pos hsp 2]
      have hm := hdom_mono ht0 htT hT
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  calc ∑ n ∈ range n₁, ax x n ≤ ∑ _n ∈ range n₁, hdom (1 / s ^ 2) / r ^ 3 := sum_le_sum hpt
    _ = n₁ * hdom (1 / s ^ 2) / r ^ 3 := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- **Step 3, the leading term of F′.** For `|x| ≥ 1000`:
`| |x|·Gz x − 1/π − (3 − 5Σxᵢ⁴/|x|⁴)/(16π|x|²) | ≤ 5/|x|³`. -/
theorem leading_term {x : Z3} (hr : 1000 ≤ eucl x) :
    |eucl x * Gz x - 1 / Real.pi - (3 - 5 * S4 x / eucl x ^ 4) / (16 * Real.pi * eucl x ^ 2)| ≤ 5 / eucl x ^ 3 := by
  set r := eucl x with hrdef
  set S := S4 x with hSdef
  have hr0 : 0 < r := by linarith
  set s := r ^ (1 / 3 : ℝ) with hsdef
  have hs0 : 0 ≤ s := Real.rpow_nonneg hr0.le _
  have hs3 : s ^ 3 = r := cbrt_cube hr0.le
  have hs10 : 10 ≤ s := by
    by_contra h; push Not at h
    have : s ^ 3 < 10 ^ 3 := pow_lt_pow_left₀ h hs0 (by norm_num)
    linarith
  have hsp : 0 < s := by linarith
  have hs4 : 10000 ≤ s ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hs10 4]
  set n₁ := ⌈s ^ 4⌉₊ with hn₁
  have hn0 : s ^ 4 ≤ n₁ := Nat.le_ceil _
  have hn1 : (n₁ : ℝ) ≤ s ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hn2 : 2 ≤ n₁ := by
    have : (2 : ℝ) ≤ n₁ := by linarith
    exact_mod_cast this
  have hlt : ∀ n < n₁, (n : ℝ) ≤ s ^ 4 := by
    intro n hn
    have : n + 1 ≤ n₁ := hn
    have h : (n : ℝ) + 1 ≤ n₁ := by exact_mod_cast this
    linarith
  have hβ : r ≤ 1 / 10 * n₁ := by
    rw [← hs3]
    have : s ^ 3 * 10 ≤ s ^ 4 := by nlinarith [pow_pos hsp 3]
    linarith
  have hn3 : r ^ 4 ≤ (n₁ : ℝ) ^ 3 := by
    rw [← hs3]
    calc (s ^ 3) ^ 4 = (s ^ 4) ^ 3 := by ring
      _ ≤ (n₁ : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hn0 3
  have hS0 : 0 ≤ S := by rw [hSdef]; unfold S4; positivity
  have hS : S ≤ r ^ 4 := by
    have hS2 : (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2 = r ^ 2 := (eucl_sq x).symm
    have := sum_four_le (x 0 : ℝ) (x 1) (x 2); rw [hS2] at this
    rw [hSdef]; unfold S4; nlinarith
  have hn0' : (0 : ℝ) < n₁ := by linarith
  -- the pieces
  obtain ⟨hds, hcmp⟩ := cmp_tail (by linarith) hn2 hβ hn3
  have hquad := quad_m hr0 hS0 hn2
  have hearly := early_a hs10 hs3 hlt
  have hE0 : 0 ≤ ∑ n ∈ range n₁, ax x n := sum_nonneg (fun n _ => ax_nonneg x n)
  have hhead := m_head (S := S) hs10 hs3 hn1 hS0 hn0' le_rfl
  have hhint : |∫ t in Ioc (0 : ℝ) n₁, m r S t| ≤ Tn r S n₁ * n₁ := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) n₁) (f := m r S)
      (C := Tn r S n₁) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      (fun t ht => by rw [Real.norm_eq_abs]; exact m_head hs10 hs3 hn1 hS0 ht.1 ht.2)
    rw [Real.norm_eq_abs, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), sub_zero] at h
    exact h
  -- `Gz` split at `n₁`
  have hGz : Gz x = ∑ n ∈ range n₁, ax x n + ∑' k : ℕ, ax x (n₁ + k) := by
    rw [Gz_eq_tsum, ← (summable_prod x).sum_add_tsum_nat_add n₁]
    congr 1; congr 1; funext k; unfold ax; rw [add_comm]
  -- `∫m` split at `n₁`
  have hmI := m_integrable r S hr0
  have hint : ∫ t in Ioi (0 : ℝ), m r S t = (∫ t in Ioc (0 : ℝ) n₁, m r S t) + ∫ t in Ioi (n₁ : ℝ), m r S t := by
    have h := setIntegral_union (μ := volume) (f := m r S) Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hmI.mono_set Ioc_subset_Ioi_self) (hmI.mono_set (fun t (ht : (n₁ : ℝ) < t) => lt_trans hn0' ht))
    rw [Ioc_union_Ioi_eq_Ioi hn0'.le] at h
    convert h using 1
  -- the tail split
  have has : Summable (fun k : ℕ => ax x (n₁ + k)) :=
    (summable_nat_add_iff n₁).mpr (summable_prod x) |>.congr (fun k => by unfold ax; rw [add_comm])
  have hms : Summable (fun k : ℕ => m r S ((n₁ + k : ℕ) : ℝ)) := (has.sub hds).congr (fun k => by ring)
  have htail : ∑' k : ℕ, (ax x (n₁ + k) - m r S ((n₁ + k : ℕ) : ℝ)) =
      ∑' k : ℕ, ax x (n₁ + k) - ∑' k : ℕ, m r S ((n₁ : ℝ) + k) := by
    rw [has.tsum_sub hms]; congr 2; funext k; push_cast; ring
  -- the identity
  have hI := integral_m S hr0
  set E1 := ∑ n ∈ range n₁, ax x n with hE1def
  set E2 := ∑' k : ℕ, (ax x (n₁ + k) - m r S ((n₁ + k : ℕ) : ℝ)) with hE2def
  set E3 := ∑' k : ℕ, m r S ((n₁ : ℝ) + k) - m r S n₁ / 2 - ∫ t in Ioi (n₁ : ℝ), m r S t with hE3def
  have hD : r * Gz x - 1 / Real.pi - (3 - 5 * S / r ^ 4) / (16 * Real.pi * r ^ 2) =
      r * (E1 + E2 + E3 + m r S n₁ / 2 - ∫ t in Ioc (0 : ℝ) n₁, m r S t) := by
    have e1 : 1 / Real.pi + (3 - 5 * S / r ^ 4) / (16 * Real.pi * r ^ 2) = r * ∫ t in Ioi (0 : ℝ), m r S t := by
      rw [hI]; field_simp
    have e2 : Gz x - ∫ t in Ioi (0 : ℝ), m r S t = E1 + E2 + E3 + m r S n₁ / 2 - ∫ t in Ioc (0 : ℝ) n₁, m r S t := by
      rw [hGz, hint, htail]; ring
    calc r * Gz x - 1 / Real.pi - (3 - 5 * S / r ^ 4) / (16 * Real.pi * r ^ 2)
        = r * (Gz x - ∫ t in Ioi (0 : ℝ), m r S t) := by rw [mul_sub, ← e1]; ring
      _ = _ := by rw [e2]
  rw [hD, abs_mul, abs_of_pos hr0]
  -- the numbers
  have b1 := num_early hs10 hs3 hn1
  have b2 := num_cmp hs10 hs3 hn0
  have b3 := num_quad hs10 hs3 hn0 hS0 hS
  have b4 := num_tiny hs10 hs3 hn0 hn1 hS0 hS
  have hsum : |E1 + E2 + E3 + m r S n₁ / 2 - ∫ t in Ioc (0 : ℝ) n₁, m r S t| ≤
      n₁ * hdom (1 / s ^ 2) / r ^ 3 + Bcmp r n₁ + Real.pi ^ (-(3 / 2 : ℝ)) * Zm r S n₁ + (n₁ + 1 / 2) * Tn r S n₁ := by
    have a1 : |E1| ≤ n₁ * hdom (1 / s ^ 2) / r ^ 3 := by rw [abs_of_nonneg hE0]; exact hearly
    have a4 : |m r S n₁ / 2| ≤ Tn r S n₁ / 2 := by rw [abs_div, abs_two]; linarith
    calc |E1 + E2 + E3 + m r S n₁ / 2 - ∫ t in Ioc (0 : ℝ) n₁, m r S t|
        ≤ |E1| + |E2| + |E3| + |m r S n₁ / 2| + |∫ t in Ioc (0 : ℝ) n₁, m r S t| := by
          have := abs_sub (E1 + E2 + E3 + m r S n₁ / 2) (∫ t in Ioc (0 : ℝ) n₁, m r S t)
          have := abs_add_le (E1 + E2 + E3) (m r S n₁ / 2)
          have := abs_add_le (E1 + E2) E3
          have := abs_add_le E1 E2
          linarith
      _ ≤ n₁ * hdom (1 / s ^ 2) / r ^ 3 + Bcmp r n₁ + Real.pi ^ (-(3 / 2 : ℝ)) * Zm r S n₁ + Tn r S n₁ / 2 +
          Tn r S n₁ * n₁ := by gcongr
      _ = _ := by ring
  have hr4 : 0 < r ^ 4 := by positivity
  rw [le_div_iff₀ (by positivity)]
  calc r * |E1 + E2 + E3 + m r S n₁ / 2 - ∫ t in Ioc (0 : ℝ) n₁, m r S t| * r ^ 3
      = r ^ 4 * |E1 + E2 + E3 + m r S n₁ / 2 - ∫ t in Ioc (0 : ℝ) n₁, m r S t| := by ring
    _ ≤ r ^ 4 * (n₁ * hdom (1 / s ^ 2) / r ^ 3 + Bcmp r n₁ + Real.pi ^ (-(3 / 2 : ℝ)) * Zm r S n₁ +
          (n₁ + 1 / 2) * Tn r S n₁) := by gcongr
    _ = r ^ 4 * (n₁ * hdom (1 / s ^ 2) / r ^ 3) + r ^ 4 * Bcmp r n₁ +
          r ^ 4 * (Real.pi ^ (-(3 / 2 : ℝ)) * Zm r S n₁) + r ^ 4 * ((n₁ + 1 / 2) * Tn r S n₁) := by ring
    _ ≤ 1 / 1000 + 24 / 5 + 1 / 1000 + 1 / 1000 := by linarith
    _ ≤ 5 := by norm_num

/-- **The leading term, as an expansion of `Gz`.** For `|x| ≥ 1000`:
`|Gz x − 1/(π|x|) − (3 − 5Σxᵢ⁴/|x|⁴)/(16π|x|³)| ≤ 5/|x|⁴`. -/
theorem Gz_expansion {x : Z3} (hr : 1000 ≤ eucl x) :
    |Gz x - 1 / (Real.pi * eucl x) - (3 - 5 * S4 x / eucl x ^ 4) / (16 * Real.pi * eucl x ^ 3)| ≤ 5 / eucl x ^ 4 := by
  have hr0 : 0 < eucl x := by linarith
  have h := leading_term hr
  have e : Gz x - 1 / (Real.pi * eucl x) - (3 - 5 * S4 x / eucl x ^ 4) / (16 * Real.pi * eucl x ^ 3) =
      (eucl x * Gz x - 1 / Real.pi - (3 - 5 * S4 x / eucl x ^ 4) / (16 * Real.pi * eucl x ^ 2)) / eucl x := by
    field_simp
  rw [e, abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
  calc _ ≤ 5 / eucl x ^ 3 := h
    _ = 5 / eucl x ^ 4 * eucl x := by field_simp


end

end TopDown.Statics.Green.GreenLeading
