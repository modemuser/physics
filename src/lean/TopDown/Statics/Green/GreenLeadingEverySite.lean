import TopDown.Statics.Green.GreenLeadingBcc

/-!
# The leading lattice term of the Green's function at every site (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-030
**Shows:**
- Formalises top-down statements including steps_sum_prod, sum_e01, sum_e02, sum_e12, sum_dot_sq, sum_dot_cube.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenLeadingEverySite

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalkCarry TopDown.Statics.Green.GreenTail TopDown.Statics.Green.GreenSlopeLazy TopDown.Statics.Green.GreenSlopeBcc
open TopDown.Statics.Green.GreenFar TopDown.Statics.Green.GreenLeadingStep TopDown.Statics.Green.GreenLeadingBcc
open Finset

noncomputable section

/-! ### Sums over the eight steps -/

/-- A sum over the eight steps of a product over the three axes. -/
lemma steps_sum_prod (f : Fin 3 → ℤ → ℝ) :
    ∑ e ∈ steps, ∏ j, f j (e j) = ∏ j, (f j 1 + f j (-1)) := by
  unfold steps
  rw [← Finset.prod_univ_sum (fun _ => ({1, -1} : Finset ℤ)) f]
  refine prod_congr rfl (fun j _ => ?_)
  exact Finset.sum_pair (by decide)

/-- Two different axes are uncorrelated over the eight steps. -/
lemma sum_e01 : ∑ e ∈ steps, (e 0 : ℝ) * (e 1 : ℝ) = 0 := by
  have h := steps_sum_prod (fun j t => if j = 2 then (1 : ℝ) else (t : ℝ))
  simp only [Fin.prod_univ_three] at h
  simpa using h

lemma sum_e02 : ∑ e ∈ steps, (e 0 : ℝ) * (e 2 : ℝ) = 0 := by
  have h := steps_sum_prod (fun j t => if j = 1 then (1 : ℝ) else (t : ℝ))
  simp only [Fin.prod_univ_three] at h
  simpa using h

lemma sum_e12 : ∑ e ∈ steps, (e 1 : ℝ) * (e 2 : ℝ) = 0 := by
  have h := steps_sum_prod (fun j t => if j = 0 then (1 : ℝ) else (t : ℝ))
  simp only [Fin.prod_univ_three] at h
  simpa using h

/-- `Σₑ (x·e)² = 8|x|²`. -/
lemma sum_dot_sq (x : Z3) : ∑ e ∈ steps, dot x e ^ 2 = 8 * eucl x ^ 2 := by
  have h : ∀ e ∈ steps, dot x e ^ 2 = eucl x ^ 2 + 2 * (x 0 : ℝ) * (x 1 : ℝ) * ((e 0 : ℝ) * (e 1 : ℝ))
      + 2 * (x 0 : ℝ) * (x 2 : ℝ) * ((e 0 : ℝ) * (e 2 : ℝ))
      + 2 * (x 1 : ℝ) * (x 2 : ℝ) * ((e 1 : ℝ) * (e 2 : ℝ)) := by
    intro e he
    have h0 := step_sq he 0; have h1 := step_sq he 1; have h2 := step_sq he 2
    unfold dot
    rw [Fin.sum_univ_three, eucl_sq]
    linear_combination (x 0 : ℝ) ^ 2 * h0 + (x 1 : ℝ) ^ 2 * h1 + (x 2 : ℝ) ^ 2 * h2
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_e01, sum_e02, sum_e12, sum_const, card_steps]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- `Σₑ (x·e)³ = 0` (pair `e` with `−e`). -/
lemma sum_dot_cube (x : Z3) : ∑ e ∈ steps, dot x e ^ 3 = 0 := by
  have h : ∑ e ∈ steps, dot x (-e) ^ 3 = ∑ e ∈ steps, dot x e ^ 3 :=
    Finset.sum_equiv (Equiv.neg Z3)
      (fun e => ⟨fun h => neg_mem_steps h, fun h => by simpa using neg_mem_steps h⟩)
      (fun e _ => rfl)
  have hneg : ∀ e, dot x (-e) = -dot x e := by
    intro e; unfold dot; rw [← sum_neg_distrib]; refine sum_congr rfl (fun i _ => ?_)
    simp
  have hc : ∀ e, dot x (-e) ^ 3 = -(dot x e ^ 3) := by intro e; rw [hneg]; ring
  simp only [hc, sum_neg_distrib] at h
  linarith

/-! ### `1/√(1+u)` to third order, by algebra -/

/-- If `s > 0`, `s²(1+u) = 1` and `|u| ≤ 1/2`, then `s` is `1 − u/2 + 3u²/8 − 5u³/16` up to
`[0, 2u⁴]`. -/
lemma inv_sqrt_third {s u : ℝ} (hs : 0 < s) (hsu : s ^ 2 * (1 + u) = 1) (hu : |u| ≤ 1 / 2) :
    0 ≤ s - (1 - u / 2 + 3 * u ^ 2 / 8 - 5 * u ^ 3 / 16) ∧
      s - (1 - u / 2 + 3 * u ^ 2 / 8 - 5 * u ^ 3 / 16) ≤ 2 * u ^ 4 := by
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu
  set q := 1 - u / 2 + 3 * u ^ 2 / 8 - 5 * u ^ 3 / 16 with hq
  set h := 35 / 64 - 14 * u / 64 + 35 * u ^ 2 / 256 - 25 * u ^ 3 / 256 with hh
  have hc1 : u ^ 3 ≤ 1 / 8 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu2) (by positivity : (0 : ℝ) ≤ (u + 1 / 4) ^ 2 + 3 / 16)]
  have hc2 : -(1 / 8) ≤ u ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u + 1 / 2) (by positivity : (0 : ℝ) ≤ (u - 1 / 4) ^ 2 + 3 / 16)]
  have hsq : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hq7 : 7 / 10 ≤ q := by rw [hq]; nlinarith [sq_nonneg u]
  have hh0 : 0 ≤ h := by rw [hh]; nlinarith [sq_nonneg u]
  have hh1 : h ≤ 1 := by rw [hh]; nlinarith [sq_nonneg u]
  have hid : q ^ 2 * (1 + u) = 1 - u ^ 4 * h := by rw [hq, hh]; ring
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have hprod : (s - q) * ((s + q) * (1 + u)) = u ^ 4 * h := by
    have : (s - q) * ((s + q) * (1 + u)) = s ^ 2 * (1 + u) - q ^ 2 * (1 + u) := by ring
    rw [this, hsu, hid]; ring
  have h1u : 1 / 2 ≤ 1 + u := by linarith
  have hsq' : q ≤ s := by
    by_contra hlt
    push Not at hlt
    have hneg : (s - q) * ((s + q) * (1 + u)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by positivity)
    rw [hprod] at hneg
    have : 0 ≤ u ^ 4 * h := mul_nonneg hu4 hh0
    linarith
  refine ⟨by linarith, ?_⟩
  have hk : 7 / 10 ≤ (s + q) * (1 + u) := by
    calc (7 / 10 : ℝ) = 7 / 5 * (1 / 2) := by norm_num
      _ ≤ (s + q) * (1 + u) := mul_le_mul (by linarith) h1u (by norm_num) (by linarith)
  have hD : 0 ≤ s - q := by linarith
  have h2 : (s - q) * (7 / 10) ≤ u ^ 4 * h := by
    rw [← hprod]; exact mul_le_mul_of_nonneg_left hk hD
  have h3 : u ^ 4 * h ≤ u ^ 4 := mul_le_of_le_one_right hu4 hh1
  linarith

/-- `1/b` to third order when `b² = a² + t`, with `u = t/a²`:
`1/b − (1 − u/2 + 3u²/8 − 5u³/16)/a ∈ [0, 2u⁴/a]`. -/
lemma inv_third {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hbt : b ^ 2 = a ^ 2 + t) (ht : |t| ≤ a ^ 2 / 2) :
    0 ≤ 1 / b - (1 - t / a ^ 2 / 2 + 3 * (t / a ^ 2) ^ 2 / 8 - 5 * (t / a ^ 2) ^ 3 / 16) / a ∧
      1 / b - (1 - t / a ^ 2 / 2 + 3 * (t / a ^ 2) ^ 2 / 8 - 5 * (t / a ^ 2) ^ 3 / 16) / a ≤
        2 * (t / a ^ 2) ^ 4 / a := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hu : |t / a ^ 2| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos ha2, div_le_iff₀ ha2]; linarith
  have hsu : (a / b) ^ 2 * (1 + t / a ^ 2) = 1 := by
    have hb2 : b ^ 2 ≠ 0 := by positivity
    field_simp
    linarith
  obtain ⟨l, r⟩ := inv_sqrt_third (div_pos ha hb) hsu hu
  have e : 1 / b - (1 - t / a ^ 2 / 2 + 3 * (t / a ^ 2) ^ 2 / 8 - 5 * (t / a ^ 2) ^ 3 / 16) / a =
      (a / b - (1 - t / a ^ 2 / 2 + 3 * (t / a ^ 2) ^ 2 / 8 - 5 * (t / a ^ 2) ^ 3 / 16)) / a := by
    field_simp
  rw [e]
  exact ⟨div_nonneg l ha.le, div_le_div_of_nonneg_right r ha.le⟩

/-! ### The cubic term over one step -/

/-- One coordinate's fourth power changes by at most `5a³` over a step. -/
lemma quartic_step {X a E : ℝ} (hX : |X| ≤ a) (ha : 1000 ≤ a) (hE : E = 1 ∨ E = -1) :
    |(X + E) ^ 4 - X ^ 4| ≤ 5 * a ^ 3 := by
  have h3 : |X| ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (abs_nonneg X) hX 3
  have h2 : |X| ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (abs_nonneg X) hX 2
  have hE1 : |E| = 1 := by rcases hE with rfl | rfl <;> simp
  have e : (X + E) ^ 4 - X ^ 4 = 4 * X ^ 3 * E + 6 * X ^ 2 + 4 * X * E + 1 := by
    rcases hE with rfl | rfl <;> ring
  rw [e]
  have t1 : |4 * X ^ 3 * E| = 4 * |X| ^ 3 := by rw [abs_mul, abs_mul, abs_pow, hE1]; norm_num
  have t2 : |6 * X ^ 2| = 6 * |X| ^ 2 := by rw [abs_mul, abs_pow]; norm_num
  have t3 : |4 * X * E| = 4 * |X| := by rw [abs_mul, abs_mul, hE1]; norm_num
  have s1 := abs_add_le (4 * X ^ 3 * E + 6 * X ^ 2 + 4 * X * E) 1
  have s2 := abs_add_le (4 * X ^ 3 * E + 6 * X ^ 2) (4 * X * E)
  have s3 := abs_add_le (4 * X ^ 3 * E) (6 * X ^ 2)
  have s4 : |(1 : ℝ)| = 1 := abs_one
  have hbig : 1000 * a ^ 2 ≤ a ^ 3 := by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha)]
  nlinarith [abs_nonneg X]

/-- `p⁷ − q⁷` when `p` is close to `q`. -/
lemma pow7_close {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 < q) (hpP : p ≤ 10 / 9 * q) (hpq : |p - q| ≤ 10 * q ^ 2) :
    |p ^ 7 - q ^ 7| ≤ 100 * q ^ 8 := by
  have hi : ∀ i : ℕ, p ^ i ≤ (10 / 9 * q) ^ i := fun i => pow_le_pow_left₀ hp0 hpP i
  have hq : ∀ j : ℕ, 0 ≤ q ^ j := fun j => pow_nonneg hq0.le j
  have e : p ^ 7 - q ^ 7 = (p - q) * (p ^ 6 + p ^ 5 * q + p ^ 4 * q ^ 2 + p ^ 3 * q ^ 3 + p ^ 2 * q ^ 4 +
      p * q ^ 5 + q ^ 6) := by ring
  have hs0 : 0 ≤ p ^ 6 + p ^ 5 * q + p ^ 4 * q ^ 2 + p ^ 3 * q ^ 3 + p ^ 2 * q ^ 4 + p * q ^ 5 + q ^ 6 := by
    positivity
  have hs : p ^ 6 + p ^ 5 * q + p ^ 4 * q ^ 2 + p ^ 3 * q ^ 3 + p ^ 2 * q ^ 4 + p * q ^ 5 + q ^ 6 ≤ 10 * q ^ 6 := by
    have t6 := hi 6
    have t5 := mul_le_mul_of_nonneg_right (hi 5) (hq 1)
    have t4 := mul_le_mul_of_nonneg_right (hi 4) (hq 2)
    have t3 := mul_le_mul_of_nonneg_right (hi 3) (hq 3)
    have t2 := mul_le_mul_of_nonneg_right (hi 2) (hq 4)
    have t1 := mul_le_mul_of_nonneg_right (hi 1) (hq 5)
    have hq6 := hq 6
    simp only [pow_one] at t5 t1
    calc p ^ 6 + p ^ 5 * q + p ^ 4 * q ^ 2 + p ^ 3 * q ^ 3 + p ^ 2 * q ^ 4 + p * q ^ 5 + q ^ 6
        ≤ (10 / 9 * q) ^ 6 + (10 / 9 * q) ^ 5 * q + (10 / 9 * q) ^ 4 * q ^ 2 + (10 / 9 * q) ^ 3 * q ^ 3 +
          (10 / 9 * q) ^ 2 * q ^ 4 + (10 / 9 * q) * q ^ 5 + q ^ 6 := by linarith
      _ = 5217031 / 531441 * q ^ 6 := by ring
      _ ≤ 10 * q ^ 6 := by nlinarith
  rw [e, abs_mul, abs_of_nonneg hs0]
  calc |p - q| * (p ^ 6 + p ^ 5 * q + p ^ 4 * q ^ 2 + p ^ 3 * q ^ 3 + p ^ 2 * q ^ 4 + p * q ^ 5 + q ^ 6)
      ≤ 10 * q ^ 2 * (10 * q ^ 6) := mul_le_mul hpq hs hs0 (by positivity)
    _ = 100 * q ^ 8 := by ring

/-- **The cubic term over one step.** If `b` is within the stated distance of `a` and the quartic
sum changes by at most `15a³`, the cubic term changes by at most `150/a⁴`. -/
lemma T_lip {a b S S' : ℝ} (ha : 1000 ≤ a) (hb : 0 < b) (hpq : |1 / b - 1 / a| ≤ 10 / a ^ 2)
    (hp : 1 / b ≤ 10 / 9 / a) (hS0 : 0 ≤ S) (hS : S ≤ a ^ 4) (hSS : |S' - S| ≤ 15 * a ^ 3) :
    |(3 - 5 * S' / b ^ 4) / (2 * Real.pi * b ^ 3) - (3 - 5 * S / a ^ 4) / (2 * Real.pi * a ^ 3)| ≤ 150 / a ^ 4 := by
  have ha0 : 0 < a := by linarith
  have hπ := Real.pi_gt_three
  have e : (3 - 5 * S' / b ^ 4) / (2 * Real.pi * b ^ 3) - (3 - 5 * S / a ^ 4) / (2 * Real.pi * a ^ 3) =
      (3 * ((1 / b) ^ 3 - (1 / a) ^ 3) - 5 * (S' - S) * (1 / b) ^ 7 - 5 * S * ((1 / b) ^ 7 - (1 / a) ^ 7)) /
        (2 * Real.pi) := by
    field_simp
    ring
  have hq0 : 0 < 1 / a := by positivity
  have hp0 : 0 < 1 / b := by positivity
  have hpq' : |1 / b - 1 / a| ≤ 10 * (1 / a) ^ 2 := by
    have : 10 * (1 / a) ^ 2 = 10 / a ^ 2 := by field_simp
    rw [this]; exact hpq
  have hp' : 1 / b ≤ 10 / 9 * (1 / a) := by
    have : 10 / 9 * (1 / a) = 10 / 9 / a := by field_simp
    rw [this]; exact hp
  have haq : a * (1 / a) = 1 := by field_simp
  rw [e]
  generalize 1 / b = p at hp0 hpq' hp' ⊢
  generalize hqdef : 1 / a = q at hq0 hpq' hp' haq ⊢
  -- pieces
  have hsum2 : p ^ 2 + p * q + q ^ 2 ≤ 335 / 100 * q ^ 2 := by
    have h1 : p ^ 2 ≤ (10 / 9 * q) ^ 2 := pow_le_pow_left₀ hp0.le hp' 2
    have h2 : p * q ≤ 10 / 9 * q * q := mul_le_mul_of_nonneg_right hp' hq0.le
    nlinarith [sq_nonneg q]
  have h3 : |p ^ 3 - q ^ 3| ≤ 34 * q ^ 4 := by
    have e3 : p ^ 3 - q ^ 3 = (p - q) * (p ^ 2 + p * q + q ^ 2) := by ring
    have hs0 : 0 ≤ p ^ 2 + p * q + q ^ 2 := by positivity
    rw [e3, abs_mul, abs_of_nonneg hs0]
    calc |p - q| * (p ^ 2 + p * q + q ^ 2) ≤ 10 * q ^ 2 * (335 / 100 * q ^ 2) :=
          mul_le_mul hpq' hsum2 hs0 (by positivity)
      _ = 335 / 10 * q ^ 4 := by ring
      _ ≤ 34 * q ^ 4 := by nlinarith [pow_pos hq0 4]
  have h7 := pow7_close hp0.le hq0 hp' hpq'
  have hp7 : p ^ 7 ≤ 21 / 10 * q ^ 7 := by
    calc p ^ 7 ≤ (10 / 9 * q) ^ 7 := pow_le_pow_left₀ hp0.le hp' 7
      _ = 10000000 / 4782969 * q ^ 7 := by ring
      _ ≤ 21 / 10 * q ^ 7 := by nlinarith [pow_pos hq0 7]
  have hq4 : 0 < q ^ 4 := pow_pos hq0 4
  have hSq : S * q ^ 8 ≤ q ^ 4 := by
    calc S * q ^ 8 ≤ a ^ 4 * q ^ 8 := mul_le_mul_of_nonneg_right hS (by positivity)
      _ = (a * q) ^ 4 * q ^ 4 := by ring
      _ = q ^ 4 := by rw [haq]; ring
  have hSSq : |S' - S| * q ^ 7 ≤ 15 * q ^ 4 := by
    calc |S' - S| * q ^ 7 ≤ 15 * a ^ 3 * q ^ 7 := mul_le_mul_of_nonneg_right hSS (by positivity)
      _ = 15 * ((a * q) ^ 3 * q ^ 4) := by ring
      _ = 15 * q ^ 4 := by rw [haq]; ring
  have hB : |5 * (S' - S) * p ^ 7| ≤ 5 * (21 / 10 * (15 * q ^ 4)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_nonneg (by positivity : (0 : ℝ) ≤ p ^ 7)]
    have : |S' - S| * p ^ 7 ≤ |S' - S| * (21 / 10 * q ^ 7) := mul_le_mul_of_nonneg_left hp7 (abs_nonneg _)
    nlinarith
  have hC : |5 * S * (p ^ 7 - q ^ 7)| ≤ 5 * (100 * q ^ 4) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_nonneg hS0]
    have : S * |p ^ 7 - q ^ 7| ≤ S * (100 * q ^ 8) := mul_le_mul_of_nonneg_left h7 hS0
    nlinarith
  have hA : |3 * (p ^ 3 - q ^ 3)| ≤ 3 * (34 * q ^ 4) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have hnum : |3 * (p ^ 3 - q ^ 3) - 5 * (S' - S) * p ^ 7 - 5 * S * (p ^ 7 - q ^ 7)| ≤ 760 * q ^ 4 := by
    have s1 := abs_sub (3 * (p ^ 3 - q ^ 3) - 5 * (S' - S) * p ^ 7) (5 * S * (p ^ 7 - q ^ 7))
    have s2 := abs_sub (3 * (p ^ 3 - q ^ 3)) (5 * (S' - S) * p ^ 7)
    linarith
  have hfin : 150 / a ^ 4 = 150 * q ^ 4 := by rw [← hqdef]; field_simp
  rw [hfin, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Odd sites, and every site -/

/-- **The leading lattice term at the sites with odd coordinates.** For all-odd `x` with `|x| ≥ 4000`:
`|G x − (2/π)/|x| − (3 − 5Σxᵢ⁴/|x|⁴)/(2π|x|³)| ≤ 300/|x|⁴`. -/
theorem G_expansion_odd {x : Z3} (hx : AllOdd x) (hr : 4000 ≤ eucl x) :
    |G x - cBCC / eucl x - (3 - 5 * S4 x / eucl x ^ 4) / (2 * Real.pi * eucl x ^ 3)| ≤ 300 / eucl x ^ 4 := by
  set a := eucl x with hadef
  have ha : 0 < a := by linarith
  have hπ := Real.pi_gt_three
  have hx0 : x ≠ 0 := fun h => by have := hx 0; rw [h] at this; simp at this
  have hG : G x = (∑ e ∈ steps, G (x + e)) / 8 := by
    rw [G_eq x]; simp only [hx0, ite_false, zero_add]; rfl
  set T := (3 - 5 * S4 x / a ^ 4) / (2 * Real.pi * a ^ 3) with hT
  -- the three pieces, per step
  set A : Z3 → ℝ := fun e => G (x + e) - cBCC / eucl (x + e) -
    (3 - 5 * S4 (x + e) / eucl (x + e) ^ 4) / (2 * Real.pi * eucl (x + e) ^ 3) with hA
  set B : Z3 → ℝ := fun e => (3 - 5 * S4 (x + e) / eucl (x + e) ^ 4) / (2 * Real.pi * eucl (x + e) ^ 3) - T with hB
  set q : Z3 → ℝ := fun e => 1 - (2 * dot x e + 3) / a ^ 2 / 2 + 3 * ((2 * dot x e + 3) / a ^ 2) ^ 2 / 8 -
    5 * ((2 * dot x e + 3) / a ^ 2) ^ 3 / 16 with hq
  set D : Z3 → ℝ := fun e => 1 / eucl (x + e) - q e / a with hD
  have hstep : ∀ e ∈ steps, |A e| ≤ 122 / a ^ 4 ∧ |B e| ≤ 150 / a ^ 4 ∧ |D e| ≤ 4802 / a ^ 5 := by
    intro e he
    have h1 : eucl (x + e) ^ 2 = a ^ 2 + (2 * dot x e + 3) := eucl_add_sq he x
    have h2 := abs_le.mp (abs_dot_le he x)
    rw [← hadef] at h2
    have ht : |2 * dot x e + 3| ≤ 7 * a := by
      rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
    obtain ⟨ht1, ht2⟩ := abs_le.mp ht
    have hb0 : 0 ≤ eucl (x + e) := eucl_nonneg _
    have haa : 0 ≤ a * (a - 4000) := mul_nonneg ha.le (sub_nonneg.mpr hr)
    have hb9 : 9 / 10 * a ≤ eucl (x + e) := by
      by_contra hlt
      push Not at hlt
      have hbb : eucl (x + e) ^ 2 ≤ (9 / 10 * a) ^ 2 := pow_le_pow_left₀ hb0 hlt.le 2
      nlinarith
    have hbpos : 0 < eucl (x + e) := by linarith
    simp only [hA, hB, hD]
    refine ⟨?_, ?_, ?_⟩
    · -- the expansion at the even neighbour
      have hev := G_expansion_even (even_of_odd_add hx he) (by linarith : 2000 ≤ eucl (x + e))
      refine hev.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (9 / 10 * a) ^ 4 ≤ eucl (x + e) ^ 4 := pow_le_pow_left₀ (by positivity) hb9 4
      nlinarith [pow_pos ha 4]
    · -- the cubic term over one step
      have hfac : (a - eucl (x + e)) * (a + eucl (x + e)) = -(2 * dot x e + 3) := by
        have : (a - eucl (x + e)) * (a + eucl (x + e)) = a ^ 2 - eucl (x + e) ^ 2 := by ring
        rw [this]; linarith
      have hsum : 19 / 10 * a ≤ a + eucl (x + e) := by linarith
      have habs := congrArg abs hfac
      rw [abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < a + eucl (x + e))] at habs
      have hab : |a - eucl (x + e)| ≤ 4 := by
        by_contra hgt
        push Not at hgt
        have : 4 * (19 / 10 * a) < |a - eucl (x + e)| * (a + eucl (x + e)) := by
          calc 4 * (19 / 10 * a) ≤ 4 * (a + eucl (x + e)) := by linarith
            _ < |a - eucl (x + e)| * (a + eucl (x + e)) := mul_lt_mul_of_pos_right hgt (by linarith)
        linarith
      have hpq : |1 / eucl (x + e) - 1 / a| ≤ 10 / a ^ 2 := by
        have e' : 1 / eucl (x + e) - 1 / a = (a - eucl (x + e)) / (a * eucl (x + e)) := by field_simp
        rw [e', abs_div, abs_of_pos (mul_pos ha hbpos), div_le_div_iff₀ (mul_pos ha hbpos) (by positivity)]
        calc |a - eucl (x + e)| * a ^ 2 ≤ 4 * a ^ 2 := mul_le_mul_of_nonneg_right hab (by positivity)
          _ ≤ 10 * (a * eucl (x + e)) := by nlinarith
      have hp : 1 / eucl (x + e) ≤ 10 / 9 / a := by
        rw [div_le_div_iff₀ hbpos ha]; linarith
      have hS0 : 0 ≤ S4 x := by unfold S4; positivity
      have hS : S4 x ≤ a ^ 4 := by
        have h4 := sum_four_le (x 0 : ℝ) (x 1 : ℝ) (x 2 : ℝ)
        have e2 := eucl_sq x
        calc S4 x ≤ ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) ^ 2 := h4
          _ = (eucl x ^ 2) ^ 2 := by rw [e2]
          _ = a ^ 4 := by rw [← hadef]; ring
      have hSS : |S4 (x + e) - S4 x| ≤ 15 * a ^ 3 := by
        have hE : ∀ i, ((e i : ℤ) : ℝ) = 1 ∨ ((e i : ℤ) : ℝ) = -1 := by
          intro i; rcases mem_steps_iff.mp he i with h | h <;> simp [h]
        have hX : ∀ i, |((x i : ℤ) : ℝ)| ≤ a := fun i => abs_le_eucl x i
        have q0 := quartic_step (hX 0) (by linarith) (hE 0)
        have q1 := quartic_step (hX 1) (by linarith) (hE 1)
        have q2 := quartic_step (hX 2) (by linarith) (hE 2)
        have es : S4 (x + e) - S4 x = (((x 0 : ℝ) + (e 0 : ℝ)) ^ 4 - (x 0 : ℝ) ^ 4) +
            (((x 1 : ℝ) + (e 1 : ℝ)) ^ 4 - (x 1 : ℝ) ^ 4) + (((x 2 : ℝ) + (e 2 : ℝ)) ^ 4 - (x 2 : ℝ) ^ 4) := by
          unfold S4; simp only [Pi.add_apply, Int.cast_add]; ring
        rw [es]
        have s1 := abs_add_le ((((x 0 : ℝ) + (e 0 : ℝ)) ^ 4 - (x 0 : ℝ) ^ 4) +
            (((x 1 : ℝ) + (e 1 : ℝ)) ^ 4 - (x 1 : ℝ) ^ 4)) (((x 2 : ℝ) + (e 2 : ℝ)) ^ 4 - (x 2 : ℝ) ^ 4)
        have s2 := abs_add_le (((x 0 : ℝ) + (e 0 : ℝ)) ^ 4 - (x 0 : ℝ) ^ 4)
            (((x 1 : ℝ) + (e 1 : ℝ)) ^ 4 - (x 1 : ℝ) ^ 4)
        linarith
      exact T_lip (by linarith) hbpos hpq hp hS0 hS hSS
    · -- `1/|x+e|` to third order
      have ht' : |2 * dot x e + 3| ≤ a ^ 2 / 2 := by nlinarith
      obtain ⟨l, r⟩ := inv_third ha hbpos h1 ht'
      simp only [hq]
      rw [abs_of_nonneg l]
      refine r.trans ?_
      have hu : |(2 * dot x e + 3) / a ^ 2| ≤ 7 / a := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < a ^ 2), div_le_div_iff₀ (by positivity) ha]
        nlinarith [abs_nonneg (2 * dot x e + 3)]
      have hu4 : ((2 * dot x e + 3) / a ^ 2) ^ 4 ≤ (7 / a) ^ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hu 4
        rwa [← abs_pow, abs_of_nonneg (by positivity)] at this
      calc 2 * ((2 * dot x e + 3) / a ^ 2) ^ 4 / a ≤ 2 * (7 / a) ^ 4 / a := by gcongr
        _ = 4802 / a ^ 5 := by field_simp; ring
  -- the mean of the third-order polynomial: everything up to `a⁻³` cancels
  have hsumq : ∑ e ∈ steps, (q e - 1) = -(63 / a ^ 4) - 135 / (2 * a ^ 6) := by
    have hpoly : ∀ e ∈ steps, q e - 1 =
        (-(3 / (2 * a ^ 2)) + 27 / (8 * a ^ 4) - 135 / (16 * a ^ 6)) +
        (-(1 / a ^ 2) + 9 / (2 * a ^ 4) - 135 / (8 * a ^ 6)) * dot x e +
        (3 / (2 * a ^ 4) - 45 / (4 * a ^ 6)) * dot x e ^ 2 + (-(5 / (2 * a ^ 6))) * dot x e ^ 3 := by
      intro e _
      simp only [hq]
      field_simp
      ring
    rw [sum_congr rfl hpoly, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      sum_dot, sum_dot_sq, sum_dot_cube, sum_const, card_steps, ← hadef]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
    ring
  -- assemble
  have hterm : ∀ e ∈ steps, G (x + e) - T - cBCC / a = (A e + B e) + cBCC * D e + cBCC / a * (q e - 1) := by
    intro e _
    simp only [hA, hB, hD]
    ring
  have key : 8 * (G x - cBCC / a - T) =
      ∑ e ∈ steps, (A e + B e) + cBCC * ∑ e ∈ steps, D e + cBCC / a * ∑ e ∈ steps, (q e - 1) := by
    calc 8 * (G x - cBCC / a - T) = ∑ e ∈ steps, (G (x + e) - T - cBCC / a) := by
          rw [hG, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_steps]
          simp only [nsmul_eq_mul]; push_cast; ring
      _ = ∑ e ∈ steps, ((A e + B e) + cBCC * D e + cBCC / a * (q e - 1)) := sum_congr rfl hterm
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hS1 : |∑ e ∈ steps, (A e + B e)| ≤ 8 * (272 / a ^ 4) := by
    calc |∑ e ∈ steps, (A e + B e)| ≤ ∑ e ∈ steps, |A e + B e| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ steps, 272 / a ^ 4 := sum_le_sum (fun e he => by
          obtain ⟨hA', hB', -⟩ := hstep e he
          have := abs_add_le (A e) (B e)
          have e272 : (272 : ℝ) / a ^ 4 = 122 / a ^ 4 + 150 / a ^ 4 := by ring
          linarith)
      _ = 8 * (272 / a ^ 4) := by rw [sum_const, card_steps]; simp
  have hS2 : |∑ e ∈ steps, D e| ≤ 8 * (4802 / a ^ 5) := by
    calc |∑ e ∈ steps, D e| ≤ ∑ e ∈ steps, |D e| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ steps, 4802 / a ^ 5 := sum_le_sum (fun e he => (hstep e he).2.2)
      _ = 8 * (4802 / a ^ 5) := by rw [sum_const, card_steps]; simp
  have hc0 : 0 < cBCC := by unfold cBCC; positivity
  have hc1 : cBCC ≤ 1 := by
    unfold cBCC; rw [div_le_one (by positivity)]; linarith
  have ha4 : 0 < a ^ 4 := pow_pos ha 4
  -- the two small pieces, in units of `1/a⁴`
  have h5 : 8 * (4802 / a ^ 5) ≤ 10 / a ^ 4 := by
    have e5 : 8 * (4802 / a ^ 5) = 38416 / a / a ^ 4 := by field_simp; norm_num
    rw [e5]
    apply div_le_div_of_nonneg_right _ ha4.le
    rw [div_le_iff₀ ha]; linarith
  have h6 : |∑ e ∈ steps, (q e - 1)| / a ≤ 1 / a ^ 4 := by
    rw [hsumq]
    have e6 : -(63 / a ^ 4) - 135 / (2 * a ^ 6) = -((63 + 135 / (2 * a ^ 2)) / a ^ 4) := by field_simp; ring
    rw [e6, abs_neg, abs_of_nonneg (by positivity), div_div, div_le_div_iff₀ (by positivity) ha4]
    have h135 : 135 / (2 * a ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    nlinarith
  have habs : |8 * (G x - cBCC / a - T)| ≤ 8 * (272 / a ^ 4) + 10 / a ^ 4 + 1 / a ^ 4 := by
    rw [key]
    have s1 := abs_add_le (∑ e ∈ steps, (A e + B e) + cBCC * ∑ e ∈ steps, D e) (cBCC / a * ∑ e ∈ steps, (q e - 1))
    have s2 := abs_add_le (∑ e ∈ steps, (A e + B e)) (cBCC * ∑ e ∈ steps, D e)
    have t2 : |cBCC * ∑ e ∈ steps, D e| ≤ 10 / a ^ 4 := by
      rw [abs_mul, abs_of_pos hc0]
      calc cBCC * |∑ e ∈ steps, D e| ≤ 1 * (8 * (4802 / a ^ 5)) :=
            mul_le_mul hc1 hS2 (abs_nonneg _) (by norm_num)
        _ ≤ 10 / a ^ 4 := by linarith
    have t3 : |cBCC / a * ∑ e ∈ steps, (q e - 1)| ≤ 1 / a ^ 4 := by
      rw [abs_mul, abs_of_pos (div_pos hc0 ha)]
      calc cBCC / a * |∑ e ∈ steps, (q e - 1)| = cBCC * (|∑ e ∈ steps, (q e - 1)| / a) := by ring
        _ ≤ 1 * (1 / a ^ 4) := mul_le_mul hc1 h6 (by positivity) (by norm_num)
        _ = 1 / a ^ 4 := by ring
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at habs
  have e300 : 8 * (272 / a ^ 4) + 10 / a ^ 4 + 1 / a ^ 4 = 2187 / a ^ 4 := by ring
  have : 2187 / a ^ 4 ≤ 8 * (300 / a ^ 4) := by
    have : 8 * (300 / a ^ 4) = 2400 / a ^ 4 := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by norm_num) ha4.le
  linarith

/-- **The leading lattice term at every site.** For every site `x` of the lattice with `|x| ≥ 4000`:
`|G x − (2/π)/|x| − (3 − 5Σxᵢ⁴/|x|⁴)/(2π|x|³)| ≤ 300/|x|⁴`. -/
theorem G_expansion {x : Z3} (hx : BCC x) (hr : 4000 ≤ eucl x) :
    |G x - cBCC / eucl x - (3 - 5 * S4 x / eucl x ^ 4) / (2 * Real.pi * eucl x ^ 3)| ≤ 300 / eucl x ^ 4 := by
  rcases BCC_even_or_odd hx with he | ho
  · refine (G_expansion_even he (by linarith)).trans ?_
    have h0 : 0 < eucl x := by linarith
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · exact G_expansion_odd ho hr

end

end TopDown.Statics.Green.GreenLeadingEverySite
