import Mathlib
import Physics.E8.Basic

/-!
# One crowd, one temperature: exact binomial ratios, Fermi/Bose shares, and horizon integration

**Records:** CRY-870
**Shows:**
- §1 `binom_ratio_eq_prod`: for `Q ≤ B` and `k ≤ Q`, `C(B, Q - k) / C(B, Q) = ∏ j ∈ range k, ((Q - j) / (B - Q + 1 + j))`.
- §2 `weierstrass_prod`, `binom_ratio_bounds`, `binom_ratio_bounds_shares`: under the exact minimal hypotheses `0 < Q`, `Q < B`, `k ≤ Q`, `1 - k(k - 1)/(2Q) - k(k + 1)/(2(B - Q)) ≤ (C(B, Q - k) / C(B, Q)) / (Q / (B - Q))^k ≤ 1`, proved via the Weierstrass product inequality `1 - ∑ f_j ≤ ∏ (1 - f_j)` for `f_j ∈ [0, 1]`.
- §3 `binom_one_step`, `binom_one_step_shares`: for `Q < B`, `C(B, Q + 1) / C(B, Q) = (B - Q) / (Q + 1)`, and for `0 < Q < B` with `ω = Q/B`, `α = 1 - ω`, this equals `(α / ω) * (Q / (Q + 1)) = α / (ω + 1 / B)`.
- §4 `binaryEntropy`, `hasDerivAt_binaryEntropy`, `fermi_iff_log_ratio`, `fermi_mem_Ioo`: for `h(w) = -w log w - (1 - w) log(1 - w)` on `(0, 1)`, `h'(w) = log((1 - w) / w)`, and `w = 1 / (exp x + 1) ↔ x = log((1 - w) / w)`.
- §5 `geometric_partition`, `geometric_total`, `geometric_mean`, `geometric_mean_tsum`, `planck_occupation`, `planck_occupation_tsum`: a geometric distribution with ratio `r ∈ (0, 1)` has mean `r / (1 - r)`, yielding Planck's mean occupation `1 / (exp(ν / T) - 1)` when `r = exp(-ν / T)` for `ν > 0`, `T > 0`.
**Does not show:**
- **Hawking temperature is NOT derived here.** Section 6 (`bekenstein_hawking_integration` and `S_eq_area_div_four`) is ONLY the integration `dS/dM = 1/T_H = 8πM` with `S(0) = 0`, taking `T_H = 1/(8πM)` (i.e.
- Stirling's asymptotic `ln C(B, Q) ~ B h(Q/B)` for `B → ∞`, and the `B → ∞` limit of `binom_ratio_bounds` as a `Tendsto` statement (though `binom_ratio_bounds` gives the explicit finite-`B` error bound at fixed `Q/B`).
- Planck's full frequency spectrum `ν^3 / (exp(ν/T) - 1)` (requires the mode density on the walk).
- Tolman's law from maximal ways, flat-space Unruh, Landauer's principle, and the generalised second law / Bekenstein bound.
**Rests on:** none (mathematics only)
-/

namespace Physics.Thermo.CrowdTemperature

/-! ## §1 Exact binomial ratio as a finite product -/

/-- Exact ratio of binomial coefficients for drawing `k` bits from a bath of `B` ticks holding
`Q` bits (`Q ≤ B`, `k ≤ Q`):
`C(B, Q - k) / C(B, Q) = ∏ j ∈ Finset.range k, (Q - j) / (B - Q + 1 + j)`. -/
theorem binom_ratio_eq_prod (B Q k : ℕ) (hQB : Q ≤ B) (hkQ : k ≤ Q) :
    (B.choose (Q - k) : ℝ) / (B.choose Q : ℝ) =
      ∏ j ∈ Finset.range k, (((Q : ℝ) - j) / ((B : ℝ) - Q + 1 + j)) := by
  induction k with
  | zero =>
    have hc : (B.choose Q : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hQB).ne'
    simp [div_self hc]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hstep : B.choose (Q - k) * (Q - k) = B.choose (Q - (k + 1)) * (B - (Q - (k + 1))) := by
      have h := Nat.choose_succ_right_eq B (Q - (k + 1))
      rwa [show Q - (k + 1) + 1 = Q - k by omega] at h
    have hstepR : (B.choose (Q - k) : ℝ) * ((Q : ℝ) - k) =
        (B.choose (Q - (k + 1)) : ℝ) * ((B : ℝ) - Q + 1 + k) := by
      have hcast := congrArg (fun x : ℕ => (x : ℝ)) hstep
      simp only [Nat.cast_mul] at hcast
      rw [Nat.cast_sub (by omega : k ≤ Q), Nat.cast_sub (by omega : Q - (k + 1) ≤ B),
        Nat.cast_sub hkQ, Nat.cast_add, Nat.cast_one] at hcast
      rw [show (B : ℝ) - ((Q : ℝ) - ((k : ℝ) + 1)) = (B : ℝ) - Q + 1 + k by ring] at hcast
      exact hcast
    have hc : (0 : ℝ) < (B.choose Q : ℝ) := by
      exact_mod_cast Nat.choose_pos hQB
    have hQB_R : (Q : ℝ) ≤ B := by exact_mod_cast hQB
    have hden : (0 : ℝ) < (B : ℝ) - Q + 1 + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    field_simp [hc.ne', hden.ne']
    linarith [hstepR]

/-! ## §2 Weierstrass product inequality and finite-bath Boltzmann bounds -/

/-- Weierstrass product inequality on `Finset.range k`: if `0 ≤ f j ≤ 1` for all `j < k`, then
`1 - ∑ j ∈ Finset.range k, f j ≤ ∏ j ∈ Finset.range k, (1 - f j)` and the product is non-negative. -/
theorem weierstrass_prod (f : ℕ → ℝ) (k : ℕ)
    (hf0 : ∀ j ∈ Finset.range k, 0 ≤ f j) (hf1 : ∀ j ∈ Finset.range k, f j ≤ 1) :
    1 - ∑ j ∈ Finset.range k, f j ≤ ∏ j ∈ Finset.range k, (1 - f j) ∧
      0 ≤ ∏ j ∈ Finset.range k, (1 - f j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hf0' : ∀ j ∈ Finset.range k, 0 ≤ f j := fun j hj =>
      hf0 j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have hf1' : ∀ j ∈ Finset.range k, f j ≤ 1 := fun j hj =>
      hf1 j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    obtain ⟨ih_le, ih_nn⟩ := ih hf0' hf1'
    have hk0 : 0 ≤ f k := hf0 k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hk1 : f k ≤ 1 := hf1 k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, f j :=
      Finset.sum_nonneg fun j hj => hf0' j hj
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    constructor
    · have hmul : (1 - ∑ j ∈ Finset.range k, f j) * (1 - f k) ≤
          (∏ j ∈ Finset.range k, (1 - f j)) * (1 - f k) :=
        mul_le_mul_of_nonneg_right ih_le (by linarith)
      have hdrop : 0 ≤ f k * ∑ j ∈ Finset.range k, f j := mul_nonneg hk0 hsum_nn
      have hexpand : (1 - ∑ j ∈ Finset.range k, f j) * (1 - f k) =
          1 - (∑ j ∈ Finset.range k, f j + f k) + f k * ∑ j ∈ Finset.range k, f j := by ring
      linarith
    · exact mul_nonneg ih_nn (by linarith)

private lemma prod_range_le_one (f : ℕ → ℝ) (k : ℕ)
    (hf0 : ∀ j ∈ Finset.range k, 0 ≤ f j) (hf1 : ∀ j ∈ Finset.range k, f j ≤ 1) :
    ∏ j ∈ Finset.range k, f j ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hf0' : ∀ j ∈ Finset.range k, 0 ≤ f j := fun j hj =>
      hf0 j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have hf1' : ∀ j ∈ Finset.range k, f j ≤ 1 := fun j hj =>
      hf1 j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have hk0 : 0 ≤ f k := hf0 k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hk1 : f k ≤ 1 := hf1 k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range k, f j := Finset.prod_nonneg hf0'
    rw [Finset.prod_range_succ]
    nlinarith [ih hf0' hf1']

private lemma prod_range_div_const (f : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    (∏ j ∈ Finset.range k, f j) / c ^ k = ∏ j ∈ Finset.range k, (f j / c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ, ← ih, div_mul_div_comm]

private lemma sum_range_cast (k : ℕ) :
    ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_succ_cast (k : ℕ) :
    ∑ j ∈ Finset.range k, ((j : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Finite-bath Boltzmann ratio bounds under the exact minimal hypotheses `0 < Q`, `Q < B`,
and `k ≤ Q`:
`1 - k(k - 1)/(2Q) - k(k + 1)/(2(B - Q)) ≤ (C(B, Q - k) / C(B, Q)) / (Q / (B - Q))^k ≤ 1`.
Note: `0 < Q` ensures `2Q > 0`, `Q < B` ensures `B - Q > 0`, and `k ≤ Q` ensures `j < Q` for
all `j < k` so every factor `(1 - j/Q)(1 - (j + 1)/(B - Q + 1 + j))` has both pieces in
`[0, 1]`. No assumption `Q ≤ B/2` or positivity of the lower bound is required. -/
theorem binom_ratio_bounds (B Q k : ℕ) (hQ0 : 0 < Q) (hQB : Q < B) (hkQ : k ≤ Q) :
    1 - (k : ℝ) * ((k : ℝ) - 1) / (2 * (Q : ℝ)) -
        (k : ℝ) * ((k : ℝ) + 1) / (2 * ((B : ℝ) - Q)) ≤
      ((B.choose (Q - k) : ℝ) / (B.choose Q : ℝ)) / (((Q : ℝ) / ((B : ℝ) - Q)) ^ k) ∧
    ((B.choose (Q - k) : ℝ) / (B.choose Q : ℝ)) / (((Q : ℝ) / ((B : ℝ) - Q)) ^ k) ≤ 1 := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hQB_R : (Q : ℝ) < B := by exact_mod_cast hQB
  have hBmQ : (0 : ℝ) < (B : ℝ) - Q := by linarith
  let f : ℕ → ℝ := fun j => (j : ℝ) / (Q : ℝ)
  let g : ℕ → ℝ := fun j => ((j : ℝ) + 1) / ((B : ℝ) - Q + 1 + j)
  let h : ℕ → ℝ := fun j => f j + g j - f j * g j
  have hratio :
      ((B.choose (Q - k) : ℝ) / (B.choose Q : ℝ)) / (((Q : ℝ) / ((B : ℝ) - Q)) ^ k) =
        ∏ j ∈ Finset.range k, (1 - h j) := by
    rw [binom_ratio_eq_prod B Q k hQB.le hkQ, prod_range_div_const]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hden : (0 : ℝ) < (B : ℝ) - Q + 1 + j := by positivity
    dsimp only [h, f, g]
    field_simp [hQpos.ne', hBmQ.ne', hden.ne']
    ring
  have hf0 : ∀ j ∈ Finset.range k, 0 ≤ f j := fun j _ => by dsimp only [f]; positivity
  have hf1 : ∀ j ∈ Finset.range k, f j ≤ 1 := fun j hj => by
    dsimp only [f]
    have hjQ : (j : ℝ) ≤ Q := by
      exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ Q)
    exact (div_le_one hQpos).mpr hjQ
  have hg0 : ∀ j ∈ Finset.range k, 0 ≤ g j := fun j _ => by dsimp only [g]; positivity
  have hg1 : ∀ j ∈ Finset.range k, g j ≤ 1 := fun j _ => by
    dsimp only [g]
    have hden : (0 : ℝ) < (B : ℝ) - Q + 1 + j := by positivity
    rw [div_le_one hden]
    linarith
  have hh0 : ∀ j ∈ Finset.range k, 0 ≤ h j := fun j hj => by
    have h1 : 0 ≤ (1 - f j) * g j := mul_nonneg (by linarith [hf1 j hj]) (hg0 j hj)
    have h2 : h j = f j + (1 - f j) * g j := by dsimp only [h]; ring
    linarith [hf0 j hj]
  have hh1 : ∀ j ∈ Finset.range k, h j ≤ 1 := fun j hj => by
    have h1 : 0 ≤ (1 - f j) * (1 - g j) :=
      mul_nonneg (by linarith [hf1 j hj]) (by linarith [hg1 j hj])
    have h2 : 1 - h j = (1 - f j) * (1 - g j) := by dsimp only [h]; ring
    linarith
  obtain ⟨hw_lo, _⟩ := weierstrass_prod h k hh0 hh1
  have hsum_bound : ∑ j ∈ Finset.range k, h j ≤
      (k : ℝ) * ((k : ℝ) - 1) / (2 * (Q : ℝ)) +
        (k : ℝ) * ((k : ℝ) + 1) / (2 * ((B : ℝ) - Q)) := by
    have hterm : ∀ j ∈ Finset.range k,
        h j ≤ (j : ℝ) / (Q : ℝ) + ((j : ℝ) + 1) / ((B : ℝ) - Q) := by
      intro j hj
      have hfg : 0 ≤ f j * g j := mul_nonneg (hf0 j hj) (hg0 j hj)
      have hden : (0 : ℝ) < (B : ℝ) - Q + 1 + j := by positivity
      have hg_le : g j ≤ ((j : ℝ) + 1) / ((B : ℝ) - Q) := by
        dsimp only [g]
        rw [div_le_div_iff₀ hden hBmQ]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      dsimp only [h]
      linarith
    have hle1 := Finset.sum_le_sum hterm
    have hsplit : ∑ j ∈ Finset.range k, ((j : ℝ) / (Q : ℝ) + ((j : ℝ) + 1) / ((B : ℝ) - Q)) =
        (∑ j ∈ Finset.range k, (j : ℝ)) / (Q : ℝ) +
          (∑ j ∈ Finset.range k, ((j : ℝ) + 1)) / ((B : ℝ) - Q) := by
      rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    rw [hsplit, sum_range_cast, sum_range_succ_cast] at hle1
    have h1 : (k : ℝ) * ((k : ℝ) - 1) / 2 / (Q : ℝ) =
        (k : ℝ) * ((k : ℝ) - 1) / (2 * (Q : ℝ)) := by
      field_simp [hQpos.ne']
    have h2 : (k : ℝ) * ((k : ℝ) + 1) / 2 / ((B : ℝ) - Q) =
        (k : ℝ) * ((k : ℝ) + 1) / (2 * ((B : ℝ) - Q)) := by
      field_simp [hBmQ.ne']
    rw [h1, h2] at hle1
    exact hle1
  have hup : ∏ j ∈ Finset.range k, (1 - h j) ≤ 1 :=
    prod_range_le_one (fun j => 1 - h j) k
      (fun j hj => by linarith [hh1 j hj]) (fun j hj => by linarith [hh0 j hj])
  rw [hratio]
  exact ⟨by linarith, hup⟩

/-- Share form of `binom_ratio_bounds`, with `ω = Q / B` and `α = 1 - ω`. -/
theorem binom_ratio_bounds_shares (B Q k : ℕ) (hQ0 : 0 < Q) (hQB : Q < B) (hkQ : k ≤ Q)
    (ω α : ℝ) (hω : ω = (Q : ℝ) / B) (hα : α = 1 - ω) :
    1 - (k : ℝ) * ((k : ℝ) - 1) / (2 * (Q : ℝ)) -
        (k : ℝ) * ((k : ℝ) + 1) / (2 * ((B : ℝ) - Q)) ≤
      ((B.choose (Q - k) : ℝ) / (B.choose Q : ℝ)) / ((ω / α) ^ k) ∧
    ((B.choose (Q - k) : ℝ) / (B.choose Q : ℝ)) / ((ω / α) ^ k) ≤ 1 := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast lt_trans hQ0 hQB
  have hQB_R : (Q : ℝ) < B := by exact_mod_cast hQB
  have hBmQ : (B : ℝ) - Q ≠ 0 := by linarith
  have h1m : 1 - (Q : ℝ) / B ≠ 0 := by
    rw [sub_ne_zero]
    exact ne_of_gt ((div_lt_one hB_pos).mpr hQB_R)
  have hwa : ω / α = (Q : ℝ) / ((B : ℝ) - Q) := by
    rw [hα, hω]
    field_simp [hB_pos.ne', hBmQ, h1m]
  rw [hwa]
  exact binom_ratio_bounds B Q k hQ0 hQB hkQ

/-! ## §3 One-step binomial ratio -/

/-- Exact one-step ratio: adding one bit to `Q < B` multiplies the ways by `(B - Q) / (Q + 1)`. -/
theorem binom_one_step (B Q : ℕ) (hQB : Q < B) :
    (B.choose (Q + 1) : ℝ) / (B.choose Q : ℝ) = ((B : ℝ) - Q) / ((Q : ℝ) + 1) := by
  have h := Nat.choose_succ_right_eq B Q
  have hc : (B.choose Q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hQB.le).ne'
  have hq1 : ((Q : ℝ) + 1) ≠ 0 := by positivity
  have hcast := congrArg (fun x : ℕ => (x : ℝ)) h
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  rw [Nat.cast_sub hQB.le] at hcast
  rw [div_eq_div_iff hc hq1]
  linarith

/-- Share form of `binom_one_step`: with `ω = Q / B` and `α = 1 - ω` (`0 < Q < B`), the
one-step ratio equals `(α / ω) * (Q / (Q + 1))` and `α / (ω + 1 / B)`. -/
theorem binom_one_step_shares (B Q : ℕ) (hQ0 : 0 < Q) (hQB : Q < B)
    (ω α : ℝ) (hω : ω = (Q : ℝ) / B) (hα : α = 1 - ω) :
    (B.choose (Q + 1) : ℝ) / (B.choose Q : ℝ) = (α / ω) * ((Q : ℝ) / ((Q : ℝ) + 1)) ∧
      (B.choose (Q + 1) : ℝ) / (B.choose Q : ℝ) = α / (ω + 1 / (B : ℝ)) := by
  rw [binom_one_step B Q hQB, hα, hω]
  have hBpos : (0 : ℝ) < B := by exact_mod_cast lt_trans hQ0 hQB
  have hB : (B : ℝ) ≠ 0 := hBpos.ne'
  have hQ : (Q : ℝ) ≠ 0 := by positivity
  have hQ1 : ((Q : ℝ) + 1) ≠ 0 := by positivity
  have hdiv : (Q : ℝ) / B ≠ 0 := div_ne_zero hQ hB
  have hden : (Q : ℝ) / B + 1 / (B : ℝ) ≠ 0 := by positivity
  constructor <;> field_simp [hB, hQ, hQ1, hdiv, hden]

/-! ## §4 Binary entropy derivative and the Fermi-Dirac share identity -/

/-- Binary entropy `h(w) = -w log w - (1 - w) log(1 - w)`. -/
noncomputable def binaryEntropy (w : ℝ) : ℝ :=
  -w * Real.log w - (1 - w) * Real.log (1 - w)

/-- On `(0, 1)`, the derivative of `binaryEntropy` at `w` is `log ((1 - w) / w)`. -/
theorem hasDerivAt_binaryEntropy {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    HasDerivAt binaryEntropy (Real.log ((1 - w) / w)) w := by
  have h1mw : 0 < 1 - w := by linarith
  have hw_log : HasDerivAt (fun t : ℝ => Real.log t) w⁻¹ w := Real.hasDerivAt_log hw0.ne'
  have h1_neg : HasDerivAt (fun t : ℝ => -t) (-1) w := (hasDerivAt_id w).neg
  have hterm1 : HasDerivAt (fun t : ℝ => -t * Real.log t) (-1 * Real.log w + (-w) * w⁻¹) w :=
    h1_neg.fun_mul hw_log
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) w := (hasDerivAt_id w).const_sub (1 : ℝ)
  have h1mw_log : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - w)) w :=
    hsub.log h1mw.ne'
  have hterm2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      (-1 * Real.log (1 - w) + (1 - w) * (-1 / (1 - w))) w :=
    hsub.fun_mul h1mw_log
  have hdiff := hterm1.fun_sub hterm2
  refine hdiff.congr_deriv ?_
  have hw_inv : (-w) * w⁻¹ = -1 := by rw [neg_mul, mul_inv_cancel₀ hw0.ne']
  have h1_inv : (1 - w) * (-1 / (1 - w)) = -1 := by field_simp [h1mw.ne']
  rw [hw_inv, h1_inv, Real.log_div h1mw.ne' hw0.ne']
  ring

/-- For `w ∈ (0, 1)`, the Fermi-Dirac share relation `w = 1 / (exp x + 1)` holds if and only
if `x = log ((1 - w) / w)`. -/
theorem fermi_iff_log_ratio {w x : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    w = 1 / (Real.exp x + 1) ↔ x = Real.log ((1 - w) / w) := by
  have h1mw : 0 < 1 - w := by linarith
  constructor
  · intro hw
    have hexp1 : Real.exp x + 1 ≠ 0 := by positivity
    have hratio : (1 - w) / w = Real.exp x := by
      rw [hw]
      field_simp [hexp1]
      ring
    rw [hratio, Real.log_exp]
  · intro hx
    have hexp : Real.exp x = (1 - w) / w := by
      rw [hx, Real.exp_log (div_pos h1mw hw0)]
    have hden : (1 - w) / w + 1 = 1 / w := by
      field_simp [hw0.ne']
      ring
    rw [hexp, hden, one_div, one_div, inv_inv]

/-- The Fermi-Dirac value `1 / (exp x + 1)` lies strictly in `(0, 1)` for every real `x`. -/
theorem fermi_mem_Ioo (x : ℝ) : 0 < 1 / (Real.exp x + 1) ∧ 1 / (Real.exp x + 1) < 1 := by
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hden : 1 < Real.exp x + 1 := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]
  exact hden

/-! ## §5 Geometric mean and Planck occupation -/

/-- Partition sum of the geometric series: `∑_{n=0}^∞ r^n = 1 / (1 - r)` for `r ∈ [0, 1)`. -/
theorem geometric_partition {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => r ^ n) (1 / (1 - r)) := by
  simpa [one_div] using hasSum_geometric_of_lt_one hr0 hr1

/-- Normalization of the geometric distribution: `∑_{n=0}^∞ (1 - r) * r^n = 1` for `r ∈ [0, 1)`. -/
theorem geometric_total {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => (1 - r) * r ^ n) 1 := by
  have h1mr : 1 - r ≠ 0 := by linarith
  have hs := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (1 - r)
  rwa [mul_inv_cancel₀ h1mr] at hs

/-- Mean of the geometric distribution with ratio `r ∈ (0, 1)`:
`∑_{n=0}^∞ n * ((1 - r) * r^n) = r / (1 - r)`. -/
theorem geometric_mean {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * ((1 - r) * r ^ n)) (r / (1 - r)) := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have h1mr : 1 - r ≠ 0 := by linarith
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_right (1 - r)
  have heq : r / (1 - r) ^ 2 * (1 - r) = r / (1 - r) := by
    field_simp [h1mr]
  have hfun : (fun n : ℕ => (n : ℝ) * r ^ n * (1 - r)) =
      fun n : ℕ => (n : ℝ) * ((1 - r) * r ^ n) := by
    funext n; ring
  rw [heq, hfun] at hs
  exact hs

/-- Quotient form of the geometric mean: `(∑' n, n * r^n) / (∑' n, r^n) = r / (1 - r)`. -/
theorem geometric_mean_tsum {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∑' n : ℕ, (n : ℝ) * r ^ n) / (∑' n : ℕ, r ^ n) = r / (1 - r) := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have hnum := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).tsum_eq
  have hden := (geometric_partition hr0.le hr1).tsum_eq
  have h1mr : 1 - r ≠ 0 := by linarith
  rw [hnum, hden]
  field_simp [h1mr]

/-- Planck occupation for a single mode with frequency `ν > 0` at temperature `T > 0`:
taking `r = exp(-ν / T) ∈ (0, 1)`, the geometric mean equals `1 / (exp(ν / T) - 1)`. -/
theorem planck_occupation {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    HasSum (fun n : ℕ =>
      (n : ℝ) * ((1 - Real.exp (-(ν / T))) * (Real.exp (-(ν / T))) ^ n))
      (1 / (Real.exp (ν / T) - 1)) := by
  have hr0 : 0 < Real.exp (-(ν / T)) := Real.exp_pos _
  have hr1 : Real.exp (-(ν / T)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [div_pos hν hT])
  have hexp_pos : 0 < Real.exp (ν / T) := Real.exp_pos _
  have hexp_gt : 1 < Real.exp (ν / T) := Real.one_lt_exp_iff.mpr (div_pos hν hT)
  have hexp_sub : Real.exp (ν / T) - 1 ≠ 0 := by linarith
  have heq : Real.exp (-(ν / T)) / (1 - Real.exp (-(ν / T))) = 1 / (Real.exp (ν / T) - 1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    field_simp [hexp_pos.ne', hexp_sub]
  simpa [heq] using geometric_mean hr0 hr1

/-- Quotient form of Planck occupation for `r = exp(-ν / T)`. -/
theorem planck_occupation_tsum {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    (∑' n : ℕ, (n : ℝ) * (Real.exp (-(ν / T))) ^ n) /
        (∑' n : ℕ, (Real.exp (-(ν / T))) ^ n) =
      1 / (Real.exp (ν / T) - 1) := by
  have hr0 : 0 < Real.exp (-(ν / T)) := Real.exp_pos _
  have hr1 : Real.exp (-(ν / T)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [div_pos hν hT])
  have hexp_pos : 0 < Real.exp (ν / T) := Real.exp_pos _
  have hexp_gt : 1 < Real.exp (ν / T) := Real.one_lt_exp_iff.mpr (div_pos hν hT)
  have hexp_sub : Real.exp (ν / T) - 1 ≠ 0 := by linarith
  have heq : Real.exp (-(ν / T)) / (1 - Real.exp (-(ν / T))) = 1 / (Real.exp (ν / T) - 1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    field_simp [hexp_pos.ne', hexp_sub]
  rw [geometric_mean_tsum hr0 hr1, heq]

/-! ## §6 Bekenstein-Hawking integration (assuming `T_H = 1 / (8 * π * M)`) -/

/-- **Integration step ONLY** (compare `HorizonEntropy.family_unique` and
`HorizonWays.entropy_from_slope` on `[0, ∞)`): taking `dS/dM = 1/T_H = 8 * π * M` for all `M`
(i.e. taking `T_H = 1 / (8 * π * M)` as an explicit assumption) together with `S 0 = 0`, it
follows that `S M = 4 * π * M^2`. This theorem does NOT derive `T_H = 1 / (8 * π * M)`. -/
theorem bekenstein_hawking_integration (S : ℝ → ℝ)
    (hS : ∀ x, HasDerivAt S (8 * Real.pi * x) x) (h0 : S 0 = 0) (M : ℝ) :
    S M = 4 * Real.pi * M ^ 2 := by
  have hq : ∀ x, HasDerivAt (fun y : ℝ => 4 * Real.pi * y ^ 2) (8 * Real.pi * x) x := by
    intro x
    have := (hasDerivAt_pow 2 x).const_mul (4 * Real.pi)
    convert this using 1
    push_cast
    ring
  have hd : ∀ x, HasDerivAt (fun y => S y - 4 * Real.pi * y ^ 2) 0 x := by
    intro x
    have := (hS x).sub (hq x)
    rwa [sub_self] at this
  have hdiff : Differentiable ℝ (fun y => S y - 4 * Real.pi * y ^ 2) := fun x =>
    (hd x).differentiableAt
  have hc := is_const_of_deriv_eq_zero hdiff (fun x => (hd x).deriv) M 0
  simp only [h0] at hc
  linarith [hc, show (4 : ℝ) * Real.pi * (0 : ℝ) ^ 2 = 0 by simp]

/-- **Integration step ONLY**: under the explicit assumption `dS/dM = 8 * π * M` (taking
`T_H = 1 / (8 * π * M)` as given) and `S 0 = 0`, if `A = 16 * π * M^2` (areal radius `2M`),
then `S M = A / 4`. Does NOT derive `T_H`. -/
theorem S_eq_area_div_four (S : ℝ → ℝ)
    (hS : ∀ x, HasDerivAt S (8 * Real.pi * x) x) (h0 : S 0 = 0)
    (M A : ℝ) (hA : A = 16 * Real.pi * M ^ 2) :
    S M = A / 4 := by
  rw [bekenstein_hawking_integration S hS h0 M, hA]
  ring

end Physics.Thermo.CrowdTemperature
