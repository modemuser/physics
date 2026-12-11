import TopDown.Statics.Rule.PairBridgeFromWalkers

/-!
# Stage 8 (run 225) — the merge factorization (F) is exact (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-024
**Shows:**
- Formalises top-down statements including nodeDev_unroll, integral_mul_eq_zero_of_condExp, memW_measurable, integral_mul_nodeDev, condMean_eq_nodeDev, node_test_mean.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Rule.MergeFactor
open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers

open MeasureTheory Finset

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Memory weight: the fraction of a node-count deviation at time `s` that survives to time `t`. -/
def memW (β : ℝ) (P : ℕ → Ω → ℝ) (s t : ℕ) (ω : Ω) : ℝ := ∏ i ∈ Ico s t, (1 - β * P i ω)

/-- The deviation of the conditional mean node count from `n*`, driven by `Z`. -/
def nodeDev (β : ℝ) (P Z : ℕ → Ω → ℝ) (d0 : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => d0
  | t + 1 => fun ω => (1 - β * P t ω) * nodeDev β P Z d0 t ω + Z t ω

/-- Unrolled: `d t = W(0,t)·d 0 + Σ_{s<t} W(s+1,t)·Z s`. -/
lemma nodeDev_unroll (β : ℝ) (P Z : ℕ → Ω → ℝ) (d0 : Ω → ℝ) (t : ℕ) (ω : Ω) :
    nodeDev β P Z d0 t ω =
      memW β P 0 t ω * d0 ω + ∑ s ∈ range t, memW β P (s + 1) t ω * Z s ω := by
  induction t with
  | zero => simp [nodeDev, memW]
  | succ t ih =>
    simp only [nodeDev]
    rw [ih, Finset.sum_range_succ]
    have h1 : memW β P 0 (t + 1) ω = (1 - β * P t ω) * memW β P 0 t ω := by
      unfold memW; rw [Finset.prod_Ico_succ_top (Nat.zero_le t)]; ring
    have h2 : ∀ s ∈ range t, memW β P (s + 1) (t + 1) ω =
        (1 - β * P t ω) * memW β P (s + 1) t ω := by
      intro s hs
      unfold memW
      rw [Finset.prod_Ico_succ_top (by simp at hs; omega)]
      ring
    have h3 : memW β P (t + 1) (t + 1) ω = 1 := by simp [memW]
    have hsum : ∑ s ∈ range t, memW β P (s + 1) (t + 1) ω * Z s ω =
        (1 - β * P t ω) * ∑ s ∈ range t, memW β P (s + 1) t ω * Z s ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s hs => by rw [h2 s hs]; ring)
    rw [h1, hsum, h3]
    ring

/-- **Type blindness kills every memory term.** If `E[Z | 𝒢] = 0` and `G` is `𝒢`-measurable,
then `E[G·Z] = 0`. -/
lemma integral_mul_eq_zero_of_condExp {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) {G Z : Ω → ℝ} (hG : StronglyMeasurable[𝒢] G) (hGZ : Integrable (G * Z) μ)
    (hZi : Integrable Z μ) (hZ : μ[Z | 𝒢] =ᵐ[μ] 0) : ∫ ω, G ω * Z ω ∂μ = 0 := by
  have e1 : ∫ ω, G ω * Z ω ∂μ = ∫ ω, (μ[G * Z | 𝒢]) ω ∂μ := (integral_condExp h𝒢).symm
  have e2 : μ[G * Z | 𝒢] =ᵐ[μ] G * μ[Z | 𝒢] := condExp_mul_of_stronglyMeasurable_left hG hGZ hZi
  rw [e1, integral_congr_ae e2]
  have e3 : G * μ[Z | 𝒢] =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    filter_upwards [hZ] with ω hω
    simp [Pi.mul_apply, hω]
  rw [integral_congr_ae e3]
  simp

/-- Memory weights from `s+1` on are measurable with respect to the future σ-algebra `𝒢 s`. -/
lemma memW_measurable {𝒢 : ℕ → MeasurableSpace Ω} {β : ℝ} {P : ℕ → Ω → ℝ}
    (hPm : ∀ s i, s ≤ i → StronglyMeasurable[𝒢 s] (P i)) (s t : ℕ) :
    StronglyMeasurable[𝒢 s] (memW β P (s + 1) t) := by
  have : memW β P (s + 1) t = ∏ i ∈ Ico (s + 1) t, (fun ω => 1 - β * P i ω) := by
    funext ω; simp [memW, Finset.prod_apply]
  rw [this]
  refine Finset.stronglyMeasurable_prod _ (fun i hi => ?_)
  have hi' : s ≤ i := by simp at hi; omega
  exact (stronglyMeasurable_const.sub (stronglyMeasurable_const.mul (hPm s i hi')))

/-- **Exact memory formula.** For any test variable `Y` that is a function of the walker positions
at time `t` (so `𝒢 s`-measurable for every `s ≤ t`), type blindness gives
`E[Y · d t] = E[Y · W(0,t) · d 0]`: only the initial condition survives. -/
theorem integral_mul_nodeDev {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : ℕ → MeasurableSpace Ω}
    (h𝒢 : ∀ s, 𝒢 s ≤ mΩ) {β : ℝ} {P Z : ℕ → Ω → ℝ} {d0 : Ω → ℝ}
    (hPm : ∀ s i, s ≤ i → StronglyMeasurable[𝒢 s] (P i))
    (hZ : ∀ s, μ[Z s | 𝒢 s] =ᵐ[μ] 0) (hZi : ∀ s, Integrable (Z s) μ)
    (t : ℕ) {Y : Ω → ℝ} (hY : ∀ s, s ≤ t → StronglyMeasurable[𝒢 s] Y)
    (hint0 : Integrable (fun ω => Y ω * (memW β P 0 t ω * d0 ω)) μ)
    (hint : ∀ s ∈ range t, Integrable (fun ω => Y ω * (memW β P (s + 1) t ω * Z s ω)) μ) :
    ∫ ω, Y ω * nodeDev β P Z d0 t ω ∂μ = ∫ ω, Y ω * (memW β P 0 t ω * d0 ω) ∂μ := by
  have hsplit : (fun ω => Y ω * nodeDev β P Z d0 t ω) = fun ω =>
      Y ω * (memW β P 0 t ω * d0 ω) +
        ∑ s ∈ range t, Y ω * (memW β P (s + 1) t ω * Z s ω) := by
    funext ω; rw [nodeDev_unroll, mul_add, Finset.mul_sum]
  rw [hsplit, integral_add hint0 (integrable_finsetSum _ hint), integral_finsetSum _ hint]
  have hzero : ∀ s ∈ range t, ∫ ω, Y ω * (memW β P (s + 1) t ω * Z s ω) ∂μ = 0 := by
    intro s hs
    have hst : s ≤ t := by simp at hs; omega
    have hint' : Integrable ((Y * memW β P (s + 1) t) * Z s) μ :=
      (hint s hs).congr (Filter.Eventually.of_forall (fun ω => by
        simp only [Pi.mul_apply]; ring))
    have := integral_mul_eq_zero_of_condExp (G := Y * memW β P (s + 1) t) (Z := Z s) (h𝒢 s)
      ((hY s hst).mul (memW_measurable (𝒢 := 𝒢) (β := β) (P := P) hPm s t)) hint' (hZi s) (hZ s)
    calc ∫ ω, Y ω * (memW β P (s + 1) t ω * Z s ω) ∂μ
        = ∫ ω, (Y * memW β P (s + 1) t) ω * Z s ω ∂μ := by
          congr 1; funext ω; simp only [Pi.mul_apply]; ring
      _ = 0 := this
  rw [Finset.sum_eq_zero hzero, add_zero]

/-- The conditional mean node count follows `n* + nodeDev`, almost surely, when it obeys the
run-205 recursion. -/
lemma condMean_eq_nodeDev {μ : Measure Ω} {𝒲 : MeasurableSpace Ω} {β θ : ℝ} (hβ : β ≠ 0)
    {P Hh n : ℕ → Ω → ℝ}
    (hrec : ∀ t, μ[n (t + 1) | 𝒲] =ᵐ[μ] fun ω => (1 - β * P t ω) * μ[n t | 𝒲] ω + Hh t ω / 3)
    (t : ℕ) :
    (fun ω => μ[n t | 𝒲] ω - θ ^ 2 / (3 * β)) =ᵐ[μ]
      nodeDev β P (fun s ω => (Hh s ω - θ ^ 2 * P s ω) / 3)
        (fun ω => μ[n 0 | 𝒲] ω - θ ^ 2 / (3 * β)) t := by
  induction t with
  | zero => exact Filter.EventuallyEq.rfl
  | succ t ih =>
    filter_upwards [ih, hrec t] with ω h1 h2
    simp only [nodeDev] at h1 ⊢
    rw [h2, ← h1]
    field_simp
    ring

/-- **The mean of any position test, exactly.** For a test `Y` that is a function of the walker
positions at time `t` (measurable for `𝒲` and for every `𝒢 s`, `s ≤ t`):
`E[Y · n t] = n*·E[Y] + E[Y · W(0,t) · d 0]`. -/
theorem node_test_mean {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ s, 𝒢 s ≤ mΩ) {𝒲 : MeasurableSpace Ω} (h𝒲 : 𝒲 ≤ mΩ)
    {β θ : ℝ} (hβ : β ≠ 0) {P Hh n : ℕ → Ω → ℝ}
    (hPm : ∀ s i, s ≤ i → StronglyMeasurable[𝒢 s] (P i))
    (hrec : ∀ t, μ[n (t + 1) | 𝒲] =ᵐ[μ] fun ω => (1 - β * P t ω) * μ[n t | 𝒲] ω + Hh t ω / 3)
    (hZ : ∀ s, μ[fun ω => (Hh s ω - θ ^ 2 * P s ω) / 3 | 𝒢 s] =ᵐ[μ] 0)
    (hZi : ∀ s, Integrable (fun ω => (Hh s ω - θ ^ 2 * P s ω) / 3) μ)
    (t : ℕ) (hnt : Integrable (n t) μ)
    {Y : Ω → ℝ} (hYW : StronglyMeasurable[𝒲] Y) (hYG : ∀ s, s ≤ t → StronglyMeasurable[𝒢 s] Y)
    (hYi : Integrable Y μ) (hYn : Integrable (fun ω => Y ω * n t ω) μ)
    (hYe : Integrable (fun ω => Y ω * μ[n t | 𝒲] ω) μ)
    (hint0 : Integrable (fun ω => Y ω * (memW β P 0 t ω * (μ[n 0 | 𝒲] ω - θ ^ 2 / (3 * β))))
      μ)
    (hint : ∀ s ∈ range t, Integrable (fun ω => Y ω * (memW β P (s + 1) t ω *
        ((Hh s ω - θ ^ 2 * P s ω) / 3))) μ) :
    ∫ ω, Y ω * n t ω ∂μ = θ ^ 2 / (3 * β) * ∫ ω, Y ω ∂μ +
      ∫ ω, Y ω * (memW β P 0 t ω * (μ[n 0 | 𝒲] ω - θ ^ 2 / (3 * β))) ∂μ := by
  -- tower property
  have e1 : ∫ ω, Y ω * n t ω ∂μ = ∫ ω, Y ω * μ[n t | 𝒲] ω ∂μ := by
    have h1 : ∫ ω, Y ω * n t ω ∂μ = ∫ ω, (μ[Y * n t | 𝒲]) ω ∂μ := (integral_condExp h𝒲).symm
    rw [h1, integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hYW hYn hnt)]
    rfl
  -- split off n*
  have hdev := condMean_eq_nodeDev (θ := θ) hβ hrec t
  have e2 : (fun ω => Y ω * μ[n t | 𝒲] ω) =ᵐ[μ] fun ω => θ ^ 2 / (3 * β) * Y ω +
      Y ω * nodeDev β P (fun s ω => (Hh s ω - θ ^ 2 * P s ω) / 3)
        (fun ω => μ[n 0 | 𝒲] ω - θ ^ 2 / (3 * β)) t ω := by
    filter_upwards [hdev] with ω h
    rw [← h]; ring
  have hdi : Integrable (fun ω => Y ω * nodeDev β P (fun s ω => (Hh s ω - θ ^ 2 * P s ω) / 3)
      (fun ω => μ[n 0 | 𝒲] ω - θ ^ 2 / (3 * β)) t ω) μ := by
    refine (hYe.sub (hYi.const_mul (θ ^ 2 / (3 * β)))).congr ?_
    filter_upwards [hdev] with ω h
    simp only [Pi.sub_apply]
    rw [← h]; ring
  rw [e1, integral_congr_ae e2, integral_add (hYi.const_mul _) hdi, integral_const_mul,
    integral_mul_nodeDev h𝒢 hPm hZ hZi t hYG hint0 hint]

/-- **(F) is exact (run 225).** Under the run-205 recursion and type blindness, for a stationary
start (`E[n 0 | 𝒲] = n*` almost surely) the mean node count is `n* = θ²/(3β)` and the merge
factorization holds exactly: `E[n t · P t] = E[n t] · E[P t]` (`f = 1`). -/
theorem merge_factorization_exact {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ s, 𝒢 s ≤ mΩ) {𝒲 : MeasurableSpace Ω} (h𝒲 : 𝒲 ≤ mΩ)
    {β θ : ℝ} (hβ : β ≠ 0) {P Hh n : ℕ → Ω → ℝ}
    (hPm : ∀ s i, s ≤ i → StronglyMeasurable[𝒢 s] (P i))
    (hPW : ∀ t, StronglyMeasurable[𝒲] (P t))
    (hrec : ∀ t, μ[n (t + 1) | 𝒲] =ᵐ[μ] fun ω => (1 - β * P t ω) * μ[n t | 𝒲] ω + Hh t ω / 3)
    (hstart : μ[n 0 | 𝒲] =ᵐ[μ] fun _ => θ ^ 2 / (3 * β))
    (hZ : ∀ s, μ[fun ω => (Hh s ω - θ ^ 2 * P s ω) / 3 | 𝒢 s] =ᵐ[μ] 0)
    (hZi : ∀ s, Integrable (fun ω => (Hh s ω - θ ^ 2 * P s ω) / 3) μ)
    (t : ℕ) (hnt : Integrable (n t) μ) (hPi : Integrable (P t) μ)
    (hPn : Integrable (fun ω => P t ω * n t ω) μ)
    (hPe : Integrable (fun ω => P t ω * μ[n t | 𝒲] ω) μ)
    (hint1 : ∀ s ∈ range t, Integrable (fun ω => (1 : ℝ) * (memW β P (s + 1) t ω *
        ((Hh s ω - θ ^ 2 * P s ω) / 3))) μ)
    (hintP : ∀ s ∈ range t, Integrable (fun ω => P t ω * (memW β P (s + 1) t ω *
        ((Hh s ω - θ ^ 2 * P s ω) / 3))) μ) :
    ∫ ω, n t ω ∂μ = θ ^ 2 / (3 * β) ∧
      ∫ ω, n t ω * P t ω ∂μ = (∫ ω, n t ω ∂μ) * ∫ ω, P t ω ∂μ := by
  -- with a stationary start the transient vanishes
  have hd0 : ∀ Y : Ω → ℝ, (fun ω => Y ω * (memW β P 0 t ω * (μ[n 0 | 𝒲] ω - θ ^ 2 / (3 * β))))
      =ᵐ[μ] fun _ => (0 : ℝ) := by
    intro Y
    filter_upwards [hstart] with ω h
    rw [h]; ring
  have hmean := node_test_mean (Y := fun _ => (1 : ℝ)) h𝒢 h𝒲 hβ hPm hrec hZ hZi t hnt
    stronglyMeasurable_const (fun _ _ => stronglyMeasurable_const) (integrable_const 1)
    (by simpa using hnt) (by
      have := (integrable_condExp (m := 𝒲) (μ := μ) (f := n t))
      simpa using this)
    ((integrable_zero _ _ μ).congr (hd0 _).symm) hint1
  have hprod := node_test_mean (Y := P t) h𝒢 h𝒲 hβ hPm hrec hZ hZi t hnt (hPW t)
    (fun s hs => hPm s t hs) hPi hPn hPe ((integrable_zero _ _ μ).congr (hd0 _).symm) hintP
  rw [integral_congr_ae (hd0 _)] at hmean hprod
  simp only [integral_zero, add_zero, one_mul, integral_const, probReal_univ,
    smul_eq_mul, mul_one] at hmean hprod
  refine ⟨hmean, ?_⟩
  rw [hmean]
  have : ∫ ω, n t ω * P t ω ∂μ = ∫ ω, P t ω * n t ω ∂μ := by
    congr 1; funext ω; ring
  rw [this, hprod]

/-- **Pair events ⇒ Schwarzschild, with no approximation (run 225).** Take the run-205 lattice
in its exact mean steady state (Stage 6 hypotheses) and one cell `x`. Let its node count `n t` follow
the run-205 rule (conditional recursion `hrec`, merge constant `q = 1/4`, so `β = 1/(12 n₀)`) and let
its pair counts be type-blind with the cell's heat fraction `θ = η x/(τ x + η x)`, from a stationary
start. Then the mean ruler `E[n t]/n₀` is exactly the bridge's ruler at the cell's potential `U`, the
merge factorization holds exactly, and if `0 < U < 2` both Schwarzschild conditions hold at `U`. -/
theorem pair_events_give_schwarzschild_exact {ι : Type*} [Fintype ι] {Pw : ι → ι → ℝ}
    {b k : ι → ℝ} {lam n₀ M : ℝ} {τ η : ι → ℝ}
    (hP : ∀ x y, 0 ≤ Pw x y) (hb : ∀ x, 0 ≤ b x) (hrow : ∀ x, ∑ y, Pw x y + b x = 1)
    (hleak : Leaks Pw b) (hs : MeanSteady Pw b k lam τ η) (hlam : 0 < lam) (hn₀ : 0 < n₀)
    (hM : 0 < M) (x : ι)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ s, 𝒢 s ≤ mΩ)
    {𝒲 : MeasurableSpace Ω} (h𝒲 : 𝒲 ≤ mΩ) {Pc Hh n : ℕ → Ω → ℝ}
    (hPm : ∀ s i, s ≤ i → StronglyMeasurable[𝒢 s] (Pc i))
    (hPW : ∀ t, StronglyMeasurable[𝒲] (Pc t))
    (hrec : ∀ t, μ[n (t + 1) | 𝒲] =ᵐ[μ]
      fun ω => (1 - (1 / 4) / (3 * n₀) * Pc t ω) * μ[n t | 𝒲] ω + Hh t ω / 3)
    (hstart : μ[n 0 | 𝒲] =ᵐ[μ]
      fun _ => (η x / (τ x + η x)) ^ 2 / (3 * ((1 / 4) / (3 * n₀))))
    (hZ : ∀ s, μ[fun ω => (Hh s ω - (η x / (τ x + η x)) ^ 2 * Pc s ω) / 3 | 𝒢 s] =ᵐ[μ] 0)
    (hZi : ∀ s, Integrable (fun ω => (Hh s ω - (η x / (τ x + η x)) ^ 2 * Pc s ω) / 3) μ)
    (t : ℕ) (hnt : Integrable (n t) μ) (hPi : Integrable (Pc t) μ)
    (hPn : Integrable (fun ω => Pc t ω * n t ω) μ)
    (hPe : Integrable (fun ω => Pc t ω * μ[n t | 𝒲] ω) μ)
    (hint1 : ∀ s ∈ range t, Integrable (fun ω => (1 : ℝ) * (memW ((1 / 4) / (3 * n₀)) Pc (s + 1) t ω *
        ((Hh s ω - (η x / (τ x + η x)) ^ 2 * Pc s ω) / 3))) μ)
    (hintP : ∀ s ∈ range t, Integrable (fun ω => Pc t ω * (memW ((1 / 4) / (3 * n₀)) Pc (s + 1) t ω *
        ((Hh s ω - (η x / (τ x + η x)) ^ 2 * Pc s ω) / 3))) μ) :
    (∫ ω, n t ω ∂μ) / n₀ = bridgeRuler (1 / 6) ((1 / 4) / (6 * n₀)) (fun u => lam * Hr u)
        (fun u => lam * (Tr u + Hr u)) (potential lam τ η x) ∧
      ∫ ω, n t ω * Pc t ω ∂μ = (∫ ω, n t ω ∂μ) * ∫ ω, Pc t ω ∂μ ∧
      (0 < potential lam τ η x → potential lam τ η x < 2 →
        S1 M (bridgeClock (fun u => lam * Hr u) (fun u => lam * (Tr u + Hr u)))
            (bridgeRuler (1 / 6) ((1 / 4) / (6 * n₀)) (fun u => lam * Hr u)
              (fun u => lam * (Tr u + Hr u))) (potential lam τ η x) ∧
          S2 M (bridgeRuler (1 / 6) ((1 / 4) / (6 * n₀)) (fun u => lam * Hr u)
              (fun u => lam * (Tr u + Hr u))) (potential lam τ η x)) := by
  have hβ : (1 / 4) / (3 * n₀) ≠ 0 := by positivity
  obtain ⟨hmean, hfact⟩ := merge_factorization_exact h𝒢 h𝒲 hβ hPm hPW hrec hstart hZ hZi t hnt
    hPi hPn hPe hint1 hintP
  obtain ⟨-, -, hcr, hss⟩ := meanfield_gives_schwarzschild hP hb hrow hleak hs hlam hn₀ hM
  refine ⟨?_, hfact, hss x⟩
  rw [hmean, ← (hcr x).2]
  have hσ : τ x + η x = 2 * lam := total_uniform hP hb hrow hleak hs x
  unfold nstar
  rw [hσ]
  field_simp

end

end TopDown.Statics.Rule.MergeFactor
