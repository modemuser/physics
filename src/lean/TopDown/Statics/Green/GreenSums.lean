import TopDown.Statics.Green.GreenTrapezoid
import TopDown.Statics.Green.GreenRate

/-!
# Run 968 step 3, part 2 — sums of `φ_{−q}(n) = n^{−q}e^{−c/n}` against integrals (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including φ_pos, φ_continuousOn, integral_φ, φ_mono, sum_cells_le, sum_φ_le.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenSums

open TopDown.Statics.Green.GreenTrapezoid TopDown.Statics.Green.GreenRate
open Set MeasureTheory intervalIntegral Finset Filter Topology

noncomputable section

lemma φ_pos (p c : ℝ) {s : ℝ} (hs : 0 < s) : 0 < φ p c s := by unfold φ; positivity

lemma φ_continuousOn (p c : ℝ) : ContinuousOn (φ p c) (Ioi 0) := fun _ hs =>
  (hasDerivAt_φ p c hs).continuousAt.continuousWithinAt

/-- `φ_{−q}(·, c)` is integrable on `(0, ∞)` and `∫ = Γ(q−1)·c^{1−q}`. -/
theorem integral_φ {q c : ℝ} (hq : 1 < q) (hc : 0 < c) :
    IntegrableOn (φ (-q) c) (Ioi 0) ∧ ∫ s in Ioi (0 : ℝ), φ (-q) c s = Real.Gamma (q - 1) * c ^ (1 - q) := by
  have hs : 0 < q - 1 := by linarith
  have hI := integrable_inv_pow hs
  have hV := integral_inv_pow hs
  -- `φ(c·t) = c^{−q}·t^{−q}e^{−1/t}`
  have hsub : ∀ t ∈ Ioi (0 : ℝ), φ (-q) c (c * t) = c ^ (-q) * (t ^ (-(q - 1 + 1)) * Real.exp (-t⁻¹)) := by
    intro t ht
    have ht : (0 : ℝ) < t := ht
    unfold φ
    rw [Real.mul_rpow hc.le ht.le, show -(q - 1 + 1) = -q by ring]
    have : -c / (c * t) = -t⁻¹ := by field_simp
    rw [this]; ring
  -- integrability: compose with `t ↦ t/c`
  have hI' : IntegrableOn (fun t : ℝ => c ^ (-q) * (t ^ (-(q - 1 + 1)) * Real.exp (-t⁻¹))) (Ioi 0) :=
    hI.const_mul (c ^ (-q))
  have hint : IntegrableOn (fun t => φ (-q) c (c * t)) (Ioi 0) :=
    hI'.congr_fun (fun t ht => (hsub t ht).symm) measurableSet_Ioi
  have key := integral_comp_mul_left_Ioi (φ (-q) c) 0 hc
  rw [mul_zero] at key
  constructor
  · have h := (integrableOn_Ioi_comp_mul_left_iff (φ (-q) c) 0 hc).mp
    rw [mul_zero] at h
    exact h hint
  · have h2 : ∫ t in Ioi (0 : ℝ), φ (-q) c (c * t) = c ^ (-q) * Real.Gamma (q - 1) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hsub, MeasureTheory.integral_const_mul, hV]
    rw [h2, smul_eq_mul] at key
    have hcq : c ^ (1 - q) = c * c ^ (-q) := by
      rw [show 1 - q = 1 + -q by ring, Real.rpow_add hc, Real.rpow_one]
    rw [hcq]
    field_simp at key ⊢
    linarith

/-- `φ_{−q}(·, c)` increases on `(0, c/q]`. -/
lemma φ_mono {q c n N : ℝ} (hq : 0 ≤ q) (hn : 0 < n) (hnN : n ≤ N) (hN : q * N ≤ c) :
    φ (-q) c n ≤ φ (-q) c N := by
  have hN0 : 0 < N := lt_of_lt_of_le hn hnN
  set u := N / n with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hn]; linarith
  have hNu : N = u * n := by rw [hu]; field_simp
  unfold φ
  -- `n^{−q} = N^{−q}·u^q` and `u^q ≤ e^{q(u−1)} ≤ e^{c/n − c/N}`
  have hpow : n ^ (-q) = N ^ (-q) * u ^ q := by
    have hnNu : n = N / u := by rw [hNu]; field_simp
    rw [hnNu, Real.div_rpow hN0.le (by linarith), Real.rpow_neg (by linarith : (0 : ℝ) ≤ u) q, div_inv_eq_mul]
  have huq : u ^ q ≤ Real.exp (q * (u - 1)) := by
    rw [mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp (u - 1)]) hq
  have hgap : q * (u - 1) ≤ -c / N - -c / n := by
    have e : -c / N - -c / n = c * (u - 1) / N := by rw [hNu]; field_simp; ring
    rw [e, le_div_iff₀ hN0]
    nlinarith
  rw [hpow]
  calc N ^ (-q) * u ^ q * Real.exp (-c / n) ≤ N ^ (-q) * Real.exp (q * (u - 1)) * Real.exp (-c / n) := by
        gcongr
    _ = N ^ (-q) * Real.exp (q * (u - 1) + -c / n) := by rw [Real.exp_add]; ring
    _ ≤ N ^ (-q) * Real.exp (-c / N) := by gcongr; linarith

/-- A sum of interval integrals over adjacent unit cells is at most the integral over `(0, ∞)`. -/
lemma sum_cells_le {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (hg0 : ∀ s, 0 < s → 0 ≤ g s) {a : ℝ}
    (ha : 0 < a) (M : ℕ) :
    ∑ k ∈ range M, ∫ s in (a + (k : ℝ))..(a + ((k + 1 : ℕ) : ℝ)), g s ≤ ∫ s in Ioi (0 : ℝ), g s := by
  have hint : ∀ k < M, IntervalIntegrable g volume (a + (k : ℝ)) (a + ((k + 1 : ℕ) : ℝ)) := by
    intro k _
    refine (hg.mono_set ?_).intervalIntegrable
    intro s hs
    rw [Set.uIcc_of_le (by push_cast; linarith)] at hs
    exact lt_of_lt_of_le (by positivity) hs.1
  rw [sum_integral_adjacent_intervals (a := fun k : ℕ => a + (k : ℝ)) hint]
  simp only [Nat.cast_zero, add_zero]
  rw [intervalIntegral.integral_of_le (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])]
  refine setIntegral_mono_set hg ?_ ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun s hs => hg0 s hs))
  · exact Filter.Eventually.of_forall (fun s hs => lt_trans ha hs.1)

/-- **Sum of `φ_{−q}` over `n ≥ n₁` against its integral** (cells `[n−1, n]`):
`Σₖ φ_{−q}(n₁+k) ≤ e^{c/((n₁−1)n₁)}·Γ(q−1)c^{1−q}`, `n₁ ≥ 2`. -/
theorem sum_φ_le {q c : ℝ} (hq : 1 < q) (hc : 0 < c) {n₁ : ℕ} (hn : 2 ≤ n₁) :
    Summable (fun k : ℕ => φ (-q) c (n₁ + k)) ∧
      ∑' k : ℕ, φ (-q) c (n₁ + k) ≤ Real.exp (c / ((n₁ - 1) * n₁)) * (Real.Gamma (q - 1) * c ^ (1 - q)) := by
  obtain ⟨hI, hV⟩ := integral_φ hq hc
  have hn' : (2 : ℝ) ≤ n₁ := by exact_mod_cast hn
  set K := Real.exp (c / ((n₁ - 1) * n₁)) with hK
  have hK0 : 0 < K := Real.exp_pos _
  -- one cell
  have hcell : ∀ k : ℕ, φ (-q) c (n₁ + k) ≤
      K * ∫ s in ((n₁ : ℝ) - 1 + (k : ℝ))..((n₁ : ℝ) - 1 + ((k + 1 : ℕ) : ℝ)), φ (-q) c s := by
    intro k
    set n : ℝ := n₁ + k with hn_def
    have hnk : (2 : ℝ) ≤ n := by rw [hn_def]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have e1 : (n₁ : ℝ) - 1 + ((k + 1 : ℕ) : ℝ) = n := by rw [hn_def]; push_cast; ring
    have e0 : (n₁ : ℝ) - 1 + (k : ℝ) = n - 1 := by rw [hn_def]; ring
    rw [e1, e0]
    have hpt : ∀ s ∈ Icc (n - 1) n, φ (-q) c n ≤ K * φ (-q) c s := by
      intro s hs
      have hs0 : 0 < s := by linarith [hs.1]
      unfold φ
      have h1 : n ^ (-q) ≤ s ^ (-q) := Real.rpow_le_rpow_of_nonpos hs0 hs.2 (by linarith)
      have h2 : Real.exp (-c / n) ≤ K * Real.exp (-c / s) := by
        rw [hK, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hk1 : ((n₁ : ℝ) - 1) * n₁ ≤ (n - 1) * n := by
          have : (n₁ : ℝ) ≤ n := by rw [hn_def]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
          nlinarith
        have hsn : (n - 1) * n ≤ s * n := by nlinarith [hs.1]
        have e : -c / n - -c / s = c * (n - s) / (s * n) := by field_simp; ring
        have hpos1 : 0 < ((n₁ : ℝ) - 1) * n₁ := by nlinarith
        have h3a : c * (n - s) / (s * n) ≤ c / (s * n) :=
          div_le_div_of_nonneg_right (by nlinarith [hs.1, hs.2]) (by positivity)
        have h3b : c / (s * n) ≤ c / ((n₁ - 1) * n₁) :=
          div_le_div_of_nonneg_left hc.le hpos1 (hk1.trans hsn)
        linarith
      calc n ^ (-q) * Real.exp (-c / n) ≤ s ^ (-q) * (K * Real.exp (-c / s)) := by
            gcongr
        _ = K * (s ^ (-q) * Real.exp (-c / s)) := by ring
    have hcont : ContinuousOn (φ (-q) c) (Icc (n - 1) n) :=
      (φ_continuousOn (-q) c).mono (fun s hs => lt_of_lt_of_le (by linarith) hs.1)
    have hII : IntervalIntegrable (φ (-q) c) volume (n - 1) n := hcont.intervalIntegrable_of_Icc (by linarith)
    calc φ (-q) c n = ∫ _ in (n - 1)..n, φ (-q) c n := by simp
      _ ≤ ∫ s in (n - 1)..n, K * φ (-q) c s :=
          intervalIntegral.integral_mono_on (by linarith) (by simp) (hII.const_mul K) hpt
      _ = K * ∫ s in (n - 1)..n, φ (-q) c s := by rw [intervalIntegral.integral_const_mul]
  have hpart : ∀ M, ∑ k ∈ range M, φ (-q) c (n₁ + k) ≤ K * (Real.Gamma (q - 1) * c ^ (1 - q)) := by
    intro M
    calc ∑ k ∈ range M, φ (-q) c (n₁ + k)
        ≤ ∑ k ∈ range M, K * ∫ s in ((n₁ : ℝ) - 1 + (k : ℝ))..((n₁ : ℝ) - 1 + ((k + 1 : ℕ) : ℝ)), φ (-q) c s :=
          sum_le_sum (fun k _ => hcell k)
      _ = K * ∑ k ∈ range M, ∫ s in ((n₁ : ℝ) - 1 + (k : ℝ))..((n₁ : ℝ) - 1 + ((k + 1 : ℕ) : ℝ)), φ (-q) c s := by
          rw [mul_sum]
      _ ≤ K * ∫ s in Ioi (0 : ℝ), φ (-q) c s :=
          mul_le_mul_of_nonneg_left (sum_cells_le hI (fun s hs => (φ_pos _ c hs).le) (by linarith) M) hK0.le
      _ = K * (Real.Gamma (q - 1) * c ^ (1 - q)) := by rw [hV]
  have hnn : ∀ k : ℕ, 0 ≤ φ (-q) c (n₁ + k) := fun k => (φ_pos _ c (by positivity)).le
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

/-- **The trapezoid cells' bound summed** (cells `[n+1, n+2]`):
`Σₖ (n₁+k)^{−q}e^{−c/(n₁+k+1)} ≤ (1 + 2/n₁)^q·Γ(q−1)c^{1−q}`, `n₁ ≥ 1`. -/
theorem sum_ζ_le {q c : ℝ} (hq : 1 < q) (hc : 0 < c) {n₁ : ℕ} (hn : 1 ≤ n₁) :
    Summable (fun k : ℕ => ((n₁ : ℝ) + k) ^ (-q) * Real.exp (-c / ((n₁ : ℝ) + k + 1))) ∧
      ∑' k : ℕ, ((n₁ : ℝ) + k) ^ (-q) * Real.exp (-c / ((n₁ : ℝ) + k + 1)) ≤
        (1 + 2 / (n₁ : ℝ)) ^ q * (Real.Gamma (q - 1) * c ^ (1 - q)) := by
  obtain ⟨hI, hV⟩ := integral_φ hq hc
  have hn' : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn
  set K := (1 + 2 / (n₁ : ℝ)) ^ q with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos (by positivity) q
  have hcell : ∀ k : ℕ, ((n₁ : ℝ) + k) ^ (-q) * Real.exp (-c / ((n₁ : ℝ) + k + 1)) ≤
      K * ∫ s in ((n₁ : ℝ) + 1 + (k : ℝ))..((n₁ : ℝ) + 1 + ((k + 1 : ℕ) : ℝ)), φ (-q) c s := by
    intro k
    set n : ℝ := n₁ + k with hn_def
    have hnk : (1 : ℝ) ≤ n := by rw [hn_def]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have hnn1 : (n₁ : ℝ) ≤ n := by rw [hn_def]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have e0 : (n₁ : ℝ) + 1 + (k : ℝ) = n + 1 := by rw [hn_def]; ring
    have e1 : (n₁ : ℝ) + 1 + ((k + 1 : ℕ) : ℝ) = n + 2 := by rw [hn_def]; push_cast; ring
    have e2 : (n₁ : ℝ) + k + 1 = n + 1 := by rw [hn_def]
    rw [e0, e1, e2]
    have hpt : ∀ s ∈ Icc (n + 1) (n + 2), n ^ (-q) * Real.exp (-c / (n + 1)) ≤ K * φ (-q) c s := by
      intro s hs
      have hs0 : 0 < s := by linarith [hs.1]
      unfold φ
      have h2 : Real.exp (-c / (n + 1)) ≤ Real.exp (-c / s) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hc.le (by linarith) hs.1
      -- `n^{−q} ≤ K·s^{−q}` since `s/n ≤ 1 + 2/n ≤ 1 + 2/n₁`
      have h1 : n ^ (-q) ≤ K * s ^ (-q) := by
        have hsn : s / n ≤ 1 + 2 / (n₁ : ℝ) := by
          rw [div_le_iff₀ (by linarith)]
          have : n * (2 / (n₁ : ℝ)) ≥ 2 := by
            rw [ge_iff_le, mul_div_assoc', le_div_iff₀ (by linarith)]; linarith
          nlinarith [hs.2]
        have hpow : (s / n) ^ q ≤ K := Real.rpow_le_rpow (by positivity) hsn (by linarith)
        have e : n ^ (-q) = (s / n) ^ q * s ^ (-q) := by
          rw [Real.div_rpow hs0.le (by linarith), Real.rpow_neg hs0.le, Real.rpow_neg (by linarith)]
          have : 0 < s ^ q := Real.rpow_pos_of_pos hs0 q
          field_simp
        rw [e]; exact mul_le_mul_of_nonneg_right hpow (by positivity)
      calc n ^ (-q) * Real.exp (-c / (n + 1)) ≤ (K * s ^ (-q)) * Real.exp (-c / s) := by gcongr
        _ = K * (s ^ (-q) * Real.exp (-c / s)) := by ring
    have hcont : ContinuousOn (φ (-q) c) (Icc (n + 1) (n + 2)) :=
      (φ_continuousOn (-q) c).mono (fun s hs => lt_of_lt_of_le (by linarith) hs.1)
    have hII : IntervalIntegrable (φ (-q) c) volume (n + 1) (n + 2) :=
      hcont.intervalIntegrable_of_Icc (by linarith)
    calc n ^ (-q) * Real.exp (-c / (n + 1)) = ∫ _ in (n + 1)..(n + 2), n ^ (-q) * Real.exp (-c / (n + 1)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, show n + 2 - (n + 1) = 1 by ring, one_mul]
      _ ≤ ∫ s in (n + 1)..(n + 2), K * φ (-q) c s :=
          intervalIntegral.integral_mono_on (by linarith) (by simp) (hII.const_mul K) hpt
      _ = K * ∫ s in (n + 1)..(n + 2), φ (-q) c s := by rw [intervalIntegral.integral_const_mul]
  have hpart : ∀ M, ∑ k ∈ range M, ((n₁ : ℝ) + k) ^ (-q) * Real.exp (-c / ((n₁ : ℝ) + k + 1)) ≤
      K * (Real.Gamma (q - 1) * c ^ (1 - q)) := by
    intro M
    calc ∑ k ∈ range M, ((n₁ : ℝ) + k) ^ (-q) * Real.exp (-c / ((n₁ : ℝ) + k + 1))
        ≤ ∑ k ∈ range M, K * ∫ s in ((n₁ : ℝ) + 1 + (k : ℝ))..((n₁ : ℝ) + 1 + ((k + 1 : ℕ) : ℝ)), φ (-q) c s :=
          sum_le_sum (fun k _ => hcell k)
      _ = K * ∑ k ∈ range M, ∫ s in ((n₁ : ℝ) + 1 + (k : ℝ))..((n₁ : ℝ) + 1 + ((k + 1 : ℕ) : ℝ)), φ (-q) c s := by
          rw [mul_sum]
      _ ≤ K * ∫ s in Ioi (0 : ℝ), φ (-q) c s :=
          mul_le_mul_of_nonneg_left (sum_cells_le hI (fun s hs => (φ_pos _ c hs).le) (by linarith) M) hK0.le
      _ = K * (Real.Gamma (q - 1) * c ^ (1 - q)) := by rw [hV]
  have hnn : ∀ k : ℕ, 0 ≤ ((n₁ : ℝ) + k) ^ (-q) * Real.exp (-c / ((n₁ : ℝ) + k + 1)) := fun k => by
    have : (0 : ℝ) < (n₁ : ℝ) + k := by positivity
    positivity
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

end

end TopDown.Statics.Green.GreenSums
