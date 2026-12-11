import TopDown.Floor.ForgettingBridge

/-!
# Pairwise forgetting (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-063
**Shows:**
- Formalises top-down statements including mset_bool2, prod_real_singleton, pair_cov_le_half, integral_boolCoin_mul, forgetsPair_moment, forget_merge_factor_pair.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

noncomputable section

namespace TopDown.Floor.PairwiseForgetting
open TopDown.Quantum.RaceExists TopDown.Floor.BudgetBias TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.Defs TopDown.Quantum.BornRace TopDown.Floor.RegionBehindHorizon TopDown.Quantum.RaceSteering TopDown.Statics.Rule.MergeFactor TopDown.Statics.Rule.TypeBlindWalkers TopDown.Floor.HorizonFairness TopDown.Floor.ForgettingBridge TopDown.Statics.Rule.PairEvents TopDown.Floor.HorizonCoin

open MeasureTheory ProbabilityTheory Finset

/-! ## 1. The pairwise hypothesis -/

section Pair

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

/-- **Pairwise forgetting.** For any two wall bits, at spots `v, v'` and times `t, t + k`, the joint law
is within `ε k` in total variation of the product of the single laws. -/
def ForgetsPair (μ : Measure Ω) (R : ℕ → Ω → (V → Bool)) (ε : ℕ → ℝ) : Prop :=
  ∀ (t k : ℕ) (v v' : V) (A : Set (Bool × Bool)),
    |μ.real ((fun ω => (R t ω v, R (t + k) ω v')) ⁻¹' A) -
      ((μ.map (fun ω => R t ω v)).prod (μ.map (fun ω => R (t + k) ω v'))).real A| ≤ ε k

lemma mset_bool2 (A : Set (Bool × Bool)) : MeasurableSet A := (Set.to_countable A).measurableSet

/-- The product measure of two single laws on a rectangle of points. -/
lemma prod_real_singleton {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → Bool}
    (hX : Measurable X) (hY : Measurable Y) (a b : Bool) :
    ((μ.map X).prod (μ.map Y)).real ({a} ×ˢ {b}) =
      μ.real {ω | X ω = a} * μ.real {ω | Y ω = b} := by
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    map_measureReal_apply hX (measurableSet_singleton a),
    map_measureReal_apply hY (measurableSet_singleton b)]
  rfl

/-- **For two bits, the covariance is at most half the TV distance** (the diagonal event
`{X = Y}` has `P − Q = 2c`). *Textbook.* -/
theorem pair_cov_le_half {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → Bool}
    (hX : Measurable X) (hY : Measurable Y) {e : ℝ}
    (h : |μ.real ((fun ω => (X ω, Y ω)) ⁻¹' {z : Bool × Bool | z.1 = z.2}) -
      ((μ.map X).prod (μ.map Y)).real {z : Bool × Bool | z.1 = z.2}| ≤ e) :
    |μ.real {ω | X ω = true ∧ Y ω = true} -
      μ.real {ω | X ω = true} * μ.real {ω | Y ω = true}| ≤ e / 2 := by
  set S := {ω | X ω = true}
  set T := {ω | Y ω = true}
  have hS : MeasurableSet S := hX (measurableSet_singleton true)
  have hT : MeasurableSet T := hY (measurableSet_singleton true)
  have hST : {ω | X ω = true ∧ Y ω = true} = S ∩ T := rfl
  -- joint side: P(X = Y) = P(S ∩ T) + 1 − P(S ∪ T)
  have hdiag : (fun ω => (X ω, Y ω)) ⁻¹' {z : Bool × Bool | z.1 = z.2} = (S ∩ T) ∪ (S ∪ T)ᶜ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, S, T]
    rcases Bool.eq_false_or_eq_true (X ω) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (Y ω) with h2 | h2 <;> simp [h1, h2]
  have hdisj : Disjoint (S ∩ T) (S ∪ T)ᶜ :=
    Set.disjoint_left.mpr (fun ω h1 h2 => h2 (Or.inl h1.1))
  have hU := measureReal_union_add_inter (μ := μ) (s := S) hT
  have hjoint : μ.real ((fun ω => (X ω, Y ω)) ⁻¹' {z : Bool × Bool | z.1 = z.2}) =
      μ.real (S ∩ T) + (1 - (μ.real S + μ.real T - μ.real (S ∩ T))) := by
    rw [hdiag, measureReal_union hdisj (hS.union hT).compl,
      probReal_compl_eq_one_sub (hS.union hT)]
    linarith
  -- product side: Q(diag) = pq + (1 − p)(1 − q)
  have hA : {z : Bool × Bool | z.1 = z.2} = ({true} ×ˢ {true}) ∪ ({false} ×ˢ {false}) := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have hAd : Disjoint ({true} ×ˢ {true} : Set (Bool × Bool)) ({false} ×ˢ {false}) := by
    rw [Set.disjoint_left]; rintro ⟨a, b⟩ ⟨ha, -⟩ ⟨hb, -⟩; simp_all
  have hXf : {ω | X ω = false} = Sᶜ := by
    ext ω; simp [S]
  have hYf : {ω | Y ω = false} = Tᶜ := by
    ext ω; simp [T]
  have hprod : ((μ.map X).prod (μ.map Y)).real {z : Bool × Bool | z.1 = z.2} =
      μ.real S * μ.real T + (1 - μ.real S) * (1 - μ.real T) := by
    rw [hA, measureReal_union hAd (mset_bool2 _), prod_real_singleton hX hY,
      prod_real_singleton hX hY, hXf, hYf, probReal_compl_eq_one_sub hS,
      probReal_compl_eq_one_sub hT]
  rw [hjoint, hprod] at h
  rw [hST]
  have : μ.real (S ∩ T) + (1 - (μ.real S + μ.real T - μ.real (S ∩ T))) -
      (μ.real S * μ.real T + (1 - μ.real S) * (1 - μ.real T)) =
      2 * (μ.real (S ∩ T) - μ.real S * μ.real T) := by ring
  rw [this, abs_mul, abs_two] at h
  linarith

/-- The pair moment of two wall bits as a measure. -/
lemma integral_boolCoin_mul {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → Bool}
    (hX : Measurable X) (hY : Measurable Y) :
    ∫ ω, boolCoin (X ω) * boolCoin (Y ω) ∂μ = μ.real {ω | X ω = true ∧ Y ω = true} := by
  have hm : MeasurableSet {ω | X ω = true ∧ Y ω = true} :=
    (hX (measurableSet_singleton true)).inter (hY (measurableSet_singleton true))
  have : (fun ω => boolCoin (X ω) * boolCoin (Y ω)) =
      Set.indicator {ω | X ω = true ∧ Y ω = true} 1 := by
    funext ω
    by_cases h1 : X ω = true <;> by_cases h2 : Y ω = true <;>
      simp [boolCoin, h1, h2, Set.indicator]
  rw [this, integral_indicator_one hm]

/-- **One pair under `ForgetsPair`** (any order of the two times). With single heat chances `θ`, the
pair moment of the bits at `(t, v)` and `(t', v')` is within `ε |t − t'| / 2` of `θ²`. -/
theorem forgetsPair_moment {μ : Measure Ω} [IsProbabilityMeasure μ] {R : ℕ → Ω → (V → Bool)}
    (hRm : ∀ t, Measurable (R t)) {ε : ℕ → ℝ} (hF : ForgetsPair μ R ε) {θ : ℝ}
    (hθ : ∀ t v, μ.real {ω | R t ω v = true} = θ) (t t' : ℕ) (v v' : V) :
    |∫ ω, boolCoin (R t ω v) * boolCoin (R t' ω v') ∂μ - θ ^ 2| ≤
      ε (if t ≤ t' then t' - t else t - t') / 2 := by
  have hb : ∀ t v, Measurable (fun ω => R t ω v) := fun t v => (measurable_pi_apply v).comp (hRm t)
  by_cases h : t ≤ t'
  · simp only [h, ↓reduceIte]
    have h1 := pair_cov_le_half (hb t v) (hb (t + (t' - t)) v') (hF t (t' - t) v v' _)
    rw [Nat.add_sub_cancel' h, hθ, hθ] at h1
    rw [integral_boolCoin_mul (hb t v) (hb t' v'), sq]
    exact h1
  · simp only [h, ↓reduceIte]
    push Not at h
    have h1 := pair_cov_le_half (hb t' v') (hb (t' + (t - t')) v) (hF t' (t - t') v' v _)
    rw [Nat.add_sub_cancel' h.le, hθ, hθ] at h1
    rw [integral_boolCoin_mul (hb t v) (hb t' v'), sq]
    have e : {ω | R t ω v = true ∧ R t' ω v' = true} = {ω | R t' ω v' = true ∧ R t ω v = true} := by
      ext ω; simp [and_comm]
    rw [e]; exact h1

end Pair

/-! ## 2. Goal 2: the merge factor from pairwise forgetting -/

section Bridge

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}
  {W Cell : Type*} [Fintype W] [DecidableEq W] [DecidableEq Cell]

/-- The lag between two read times. -/
def gap (t t' : ℕ) : ℕ := if t ≤ t' then t' - t else t - t'

omit [DecidableEq W] in
/-- **Goal 2 (new to us).** Stage 8's merge factor under pairwise forgetting. At step `s`, walker `w`
carries the bit of wall `ℓ s w` read at time `τ s w`. `δ` bounds `ε(gap)/2` over every pair of distinct
walkers actually used (`hδ`); same-time pairs on different walls are allowed (gap `0`).
Then the pair-moment condition holds with this `δ`, and `|f − 1| ≤ 2r/(1 − r)` with `r = δ/θ²`.
Compared with run 914 (`forget_merge_factor`), the hypothesis is pairwise and the constant is halved
(`δ = ε/2` instead of `ε`). The rest is Stage 8's bookkeeping. -/
theorem forget_merge_factor_pair {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ s, 𝒢 s ≤ mΩ) {𝒲 : MeasurableSpace Ω} (h𝒲 : 𝒲 ≤ mΩ)
    {𝒮 : MeasurableSpace Ω} (h𝒮 : 𝒮 ≤ mΩ) (hind : ∀ s, Indep 𝒮 (𝒢 s) μ)
    {R : ℕ → Ω → (V → Bool)} (hRm : ∀ t, Measurable[𝒮] (R t))
    {ε : ℕ → ℝ} (hF : ForgetsPair μ R ε)
    (τ : ℕ → W → ℕ) (ℓ : ℕ → W → V) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ s w w', w ≠ w' → ε (gap (τ s w) (τ s w')) / 2 ≤ δ)
    {β θ : ℝ} (hβ : 0 < β) (hθ0 : 0 < θ) (hθ : ∀ t v, μ.real {ω | R t ω v = true} = θ)
    {pos : ℕ → W → Ω → Cell} {c : Cell} {n : ℕ → Ω → ℝ}
    (hpos : ∀ s w, MeasurableSet[𝒢 s] {ω | pos s w ω = c})
    (hPm : ∀ s i, s ≤ i → StronglyMeasurable[𝒢 s] (fun ω => pairCount (pos i) c ω))
    (hPW : ∀ t, StronglyMeasurable[𝒲] (fun ω => pairCount (pos t) c ω))
    (hcap : ∀ i ω, 0 ≤ β * pairCount (pos i) c ω ∧ β * pairCount (pos i) c ω ≤ 1)
    (hrec : ∀ t, μ[n (t + 1) | 𝒲] =ᵐ[μ] fun ω =>
      (1 - β * pairCount (pos t) c ω) * μ[n t | 𝒲] ω +
        heatPairCount (pos t) (fun w ω => R (τ t w) ω (ℓ t w)) c ω / 3)
    (hstart : μ[n 0 | 𝒲] =ᵐ[μ] fun _ => θ ^ 2 / (3 * β))
    (t : ℕ) (hnt : Integrable (n t) μ) (hPpos : 0 < ∫ ω, pairCount (pos t) c ω ∂μ)
    (hr : δ / θ ^ 2 < 1) :
    |(∫ ω, n t ω * pairCount (pos t) c ω ∂μ) /
        ((∫ ω, n t ω ∂μ) * ∫ ω, pairCount (pos t) c ω ∂μ) - 1| ≤
      2 * (δ / θ ^ 2) / (1 - δ / θ ^ 2) := by
  let typ : ℕ → W → Ω → Bool := fun s w ω => R (τ s w) ω (ℓ s w)
  have hRm' : ∀ t, Measurable[mΩ] (R t) := fun t => (hRm t).mono h𝒮 le_rfl
  have htyp𝒮 : ∀ s w, MeasurableSet[𝒮] {ω | typ s w ω = true} := fun s w =>
    (measurable_pi_apply (ℓ s w)).comp (hRm (τ s w)) (measurableSet_singleton true)
  have htyp : ∀ s w, MeasurableSet[mΩ] {ω | typ s w ω = true} := fun s w => h𝒮 _ (htyp𝒮 s w)
  have hpair : ∀ s, ∀ p ∈ (univ : Finset W).offDiag, ∀ᵐ ω ∂μ,
      |μ[fun ω => inCell (pos s) c p.1 ω * isHeat (typ s) p.1 ω *
          (inCell (pos s) c p.2 ω * isHeat (typ s) p.2 ω) | 𝒢 s] ω -
        θ ^ 2 * (inCell (pos s) c p.1 ω * inCell (pos s) c p.2 ω)| ≤
        δ * (inCell (pos s) c p.1 ω * inCell (pos s) c p.2 ω) := by
    intro s
    refine pair_bias_given_indep (h𝒢 s) h𝒮 (hind s) (hpos s) (htyp𝒮 s) ?_
    intro p hp
    have hne := (Finset.mem_offDiag.mp hp).2.2
    show |∫ ω, boolCoin (R (τ s p.1) ω (ℓ s p.1)) * boolCoin (R (τ s p.2) ω (ℓ s p.2)) ∂μ -
      θ ^ 2| ≤ δ
    exact (forgetsPair_moment (mΩ := mΩ) hRm' hF hθ (τ s p.1) (τ s p.2) (ℓ s p.1) (ℓ s p.2)).trans
      (hδ s p.1 p.2 hne)
  have hZi : ∀ s, Integrable (fun ω =>
      (heatPairCount (pos s) (typ s) c ω - θ ^ 2 * pairCount (pos s) c ω) / 3) μ := by
    intro s
    have hpm : ∀ w, MeasurableSet[mΩ] {ω | pos s w ω = c} := fun w => h𝒢 s _ (hpos s w)
    exact ((integrable_of_bdd (measurable_heatPairCount hpm (htyp s))
      ((Fintype.card W : ℝ) ^ 2) (abs_heatPairCount_le _ _ c)).sub
      ((integrable_of_bdd (measurable_pairCount hpm) ((Fintype.card W : ℝ) ^ 2)
        (abs_pairCount_le _ c)).const_mul (θ ^ 2))).div_const 3
  exact merge_factor_pairs (typ := typ) h𝒢 h𝒲 hβ hδ0 hθ0 hpos htyp hpair hPm hPW hcap hrec
    hstart hZi t hnt hPpos hr

end Bridge

section BoxBridge

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω} [Fintype V] [DecidableEq V]
  {W Cl : Type*} [Fintype W] [DecidableEq W] [DecidableEq Cl]

omit [Fintype V] [DecidableEq V] [DecidableEq W] in
/-- **Goal 2 for the box (new to us).** Box with any bijective block rule, uniform start, walls reading two
distinct cells, positions independent of the box, and pairwise forgetting with worst used half-TV `δ < 9/16`.
Then `θ = 3/4` is proved and `|f − 1| ≤ 32δ/(9 − 16δ)`. With `δ = ε/2` this is `16ε/(9 − 8ε)`, half of
run 914's `32ε/(9 − 16ε)` to first order. -/
theorem box_merge_factor_pair {μ : Measure Ω} [IsProbabilityMeasure μ] (m : ℕ) (β : Blk ≃ Blk)
    (pw qw : V → Cell m) (hpq : ∀ v, pw v ≠ qw v)
    {X₀ : Ω → State m} (hX₀ : Measurable X₀) (hstart₀ : μ.map X₀ = unif (Cell m))
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ s, 𝒢 s ≤ mΩ) {𝒲 : MeasurableSpace Ω} (h𝒲 : 𝒲 ≤ mΩ)
    (hind : ∀ s, Indep (MeasurableSpace.comap X₀ MeasurableSpace.pi) (𝒢 s) μ)
    {ε : ℕ → ℝ} (hF : ForgetsPair μ (boxReadings m β pw qw X₀) ε)
    (τ : ℕ → W → ℕ) (ℓ : ℕ → W → V) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ s w w', w ≠ w' → ε (gap (τ s w) (τ s w')) / 2 ≤ δ)
    {b : ℝ} (hb : 0 < b)
    {pos : ℕ → W → Ω → Cl} {c : Cl} {n : ℕ → Ω → ℝ}
    (hpos : ∀ s w, MeasurableSet[𝒢 s] {ω | pos s w ω = c})
    (hPm : ∀ s i, s ≤ i → StronglyMeasurable[𝒢 s] (fun ω => pairCount (pos i) c ω))
    (hPW : ∀ t, StronglyMeasurable[𝒲] (fun ω => pairCount (pos t) c ω))
    (hcap : ∀ i ω, 0 ≤ b * pairCount (pos i) c ω ∧ b * pairCount (pos i) c ω ≤ 1)
    (hrec : ∀ t, μ[n (t + 1) | 𝒲] =ᵐ[μ] fun ω =>
      (1 - b * pairCount (pos t) c ω) * μ[n t | 𝒲] ω +
        heatPairCount (pos t) (fun w ω => boxReadings m β pw qw X₀ (τ t w) ω (ℓ t w)) c ω / 3)
    (hstart : μ[n 0 | 𝒲] =ᵐ[μ] fun _ => (3 / 4 : ℝ) ^ 2 / (3 * b))
    (t : ℕ) (hnt : Integrable (n t) μ) (hPpos : 0 < ∫ ω, pairCount (pos t) c ω ∂μ)
    (hδ1 : δ < 9 / 16) :
    |(∫ ω, n t ω * pairCount (pos t) c ω ∂μ) /
        ((∫ ω, n t ω ∂μ) * ∫ ω, pairCount (pos t) c ω ∂μ) - 1| ≤
      32 * δ / (9 - 16 * δ) := by
  have h𝒮 : MeasurableSpace.comap X₀ MeasurableSpace.pi ≤ mΩ := hX₀.comap_le
  have hRm : ∀ t, Measurable[MeasurableSpace.comap X₀ MeasurableSpace.pi]
      (boxReadings m β pw qw X₀ t) := fun t =>
    (measurable_of_countable (fun x : State m => fun v => nandW (pw v) (qw v) (evolve m β t x))).comp
      (comap_measurable X₀)
  have hθ : ∀ t v, μ.real {ω | boxReadings m β pw qw X₀ t ω v = true} = (3 / 4 : ℝ) := by
    intro t v
    have hset : {ω | boxReadings m β pw qw X₀ t ω v = true} =
        X₀ ⁻¹' ((evolve m β t) ⁻¹' {x | nandW (pw v) (qw v) x = true}) := rfl
    rw [hset, measureReal_def, ← Measure.map_apply hX₀ ((Set.to_countable _).measurableSet), hstart₀,
      ← measureReal_def, real_of_preserving (uniform_stays m β t), wall_prob (hpq v)]
  have hr : δ / (3 / 4 : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by norm_num)]; linarith
  have h := forget_merge_factor_pair h𝒢 h𝒲 h𝒮 hind hRm hF τ ℓ hδ0 hδ hb (by norm_num) hθ hpos hPm
    hPW hcap hrec hstart t hnt hPpos hr
  have e : 2 * (δ / (3 / 4 : ℝ) ^ 2) / (1 - δ / (3 / 4) ^ 2) = 32 * δ / (9 - 16 * δ) := by
    have : (9 : ℝ) - 16 * δ ≠ 0 := by linarith
    field_simp
    ring
  rw [e] at h
  exact h

/-! ## 3. Goal 3: a tail bound -/

omit [Fintype V] [DecidableEq V] [DecidableEq W] in
/-- **Goal 3 (new to us).** Suppose pairwise forgetting has a tail `ε(k) ≤ a/k + b` for `k ≥ k₀`
(`a ≥ 0`, `k₀ ≥ 1`), and distinct walkers' marks are read at least `k₀` steps apart. With `E = a/k₀ + b`
and `E < 9/8`:
`|f − 1| ≤ 16E/(9 − 8E)` (`θ = 3/4`).
Run 916 measured, for a single spot, `a ≈ 0.021` and `b ≈ 1/(2L²)`; that this tail holds for every spot
pair is a numerical observation, not proved here. -/
theorem box_merge_factor_tail [Nonempty V] {μ : Measure Ω} [IsProbabilityMeasure μ] (m : ℕ)
    (β : Blk ≃ Blk)
    (pw qw : V → Cell m) (hpq : ∀ v, pw v ≠ qw v)
    {X₀ : Ω → State m} (hX₀ : Measurable X₀) (hstart₀ : μ.map X₀ = unif (Cell m))
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ s, 𝒢 s ≤ mΩ) {𝒲 : MeasurableSpace Ω} (h𝒲 : 𝒲 ≤ mΩ)
    (hind : ∀ s, Indep (MeasurableSpace.comap X₀ MeasurableSpace.pi) (𝒢 s) μ)
    {ε : ℕ → ℝ} (hF : ForgetsPair μ (boxReadings m β pw qw X₀) ε)
    {a b₀ : ℝ} {k₀ : ℕ} (ha : 0 ≤ a) (hk₀ : 1 ≤ k₀)
    (htail : ∀ k, k₀ ≤ k → ε k ≤ a / k + b₀)
    (τ : ℕ → W → ℕ) (ℓ : ℕ → W → V)
    (hspace : ∀ s w w', w ≠ w' → τ s w + k₀ ≤ τ s w' ∨ τ s w' + k₀ ≤ τ s w)
    {b : ℝ} (hb : 0 < b)
    {pos : ℕ → W → Ω → Cl} {c : Cl} {n : ℕ → Ω → ℝ}
    (hpos : ∀ s w, MeasurableSet[𝒢 s] {ω | pos s w ω = c})
    (hPm : ∀ s i, s ≤ i → StronglyMeasurable[𝒢 s] (fun ω => pairCount (pos i) c ω))
    (hPW : ∀ t, StronglyMeasurable[𝒲] (fun ω => pairCount (pos t) c ω))
    (hcap : ∀ i ω, 0 ≤ b * pairCount (pos i) c ω ∧ b * pairCount (pos i) c ω ≤ 1)
    (hrec : ∀ t, μ[n (t + 1) | 𝒲] =ᵐ[μ] fun ω =>
      (1 - b * pairCount (pos t) c ω) * μ[n t | 𝒲] ω +
        heatPairCount (pos t) (fun w ω => boxReadings m β pw qw X₀ (τ t w) ω (ℓ t w)) c ω / 3)
    (hstart : μ[n 0 | 𝒲] =ᵐ[μ] fun _ => (3 / 4 : ℝ) ^ 2 / (3 * b))
    (t : ℕ) (hnt : Integrable (n t) μ) (hPpos : 0 < ∫ ω, pairCount (pos t) c ω ∂μ)
    (hE : a / k₀ + b₀ < 9 / 8) :
    |(∫ ω, n t ω * pairCount (pos t) c ω ∂μ) /
        ((∫ ω, n t ω ∂μ) * ∫ ω, pairCount (pos t) c ω ∂μ) - 1| ≤
      16 * (a / k₀ + b₀) / (9 - 8 * (a / k₀ + b₀)) := by
  set E := a / (k₀ : ℝ) + b₀
  -- ε ≥ 0 (TV of the empty event)
  have hε0 : ∀ k, 0 ≤ ε k := by
    intro k
    have := hF 0 k (Classical.arbitrary V) (Classical.arbitrary V) ∅
    simp at this
    exact this
  · -- `V` may be empty; handle the bound on `ε k₀` only through the tail
    have hk0r : (0 : ℝ) < k₀ := by exact_mod_cast hk₀
    have hE0 : 0 ≤ E := by
      have h1 := htail k₀ le_rfl
      exact (hε0 k₀).trans h1
    have hδ : ∀ s w w', w ≠ w' → ε (gap (τ s w) (τ s w')) / 2 ≤ E / 2 := by
      intro s w w' hne
      have hg : k₀ ≤ gap (τ s w) (τ s w') := by
        unfold gap
        rcases hspace s w w' hne with h | h <;> split_ifs with h' <;> omega
      have hgr : (k₀ : ℝ) ≤ (gap (τ s w) (τ s w') : ℝ) := by exact_mod_cast hg
      have h1 := htail _ hg
      have h2 : a / (gap (τ s w) (τ s w') : ℝ) ≤ a / k₀ :=
        div_le_div_of_nonneg_left ha hk0r hgr
      linarith
    have h := box_merge_factor_pair m β pw qw hpq hX₀ hstart₀ h𝒢 h𝒲 hind hF τ ℓ (by linarith) hδ hb
      hpos hPm hPW hcap hrec hstart t hnt hPpos (by linarith)
    have e : 32 * (E / 2) / (9 - 16 * (E / 2)) = 16 * E / (9 - 8 * E) := by ring_nf
    rw [e] at h
    exact h

end BoxBridge

/-! ## 4. Goal 4: `ForgetsPair` is strictly weaker than `Forgets` -/

section Weaker

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω} [Fintype V]

lemma tv_le_one {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → Bool} (S : Set Ω)
    (A : Set (Bool × Bool)) :
    |μ.real S - ((μ.map X).prod (μ.map Y)).real A| ≤ 1 := by
  rw [abs_le]
  have h1 : μ.real S ≤ 1 := measureReal_le_one
  have h2 : ((μ.map X).prod (μ.map Y)).real A ≤ 1 := measureReal_le_one
  constructor <;> linarith [measureReal_nonneg (μ := μ) (s := S),
    measureReal_nonneg (μ := (μ.map X).prod (μ.map Y)) (s := A)]

/-- **Whole-vector forgetting implies pairwise forgetting** with the same `ε` at lags `≥ k` (and the
trivial bound `1` below). *Textbook* (a pair of bits is a function of the two whole vectors). -/
theorem forgetsPair_of_forgets {μ : Measure Ω} [IsProbabilityMeasure μ] {R : ℕ → Ω → (V → Bool)}
    (hRm : ∀ t, Measurable (R t)) {k : ℕ} {ε : ℝ} (hF : Forgets μ R k ε) :
    ForgetsPair μ R (fun j => if k ≤ j then ε else 1) := by
  intro t j v v' A
  have hb : ∀ t v, Measurable (fun ω => R t ω v) := fun t v => (measurable_pi_apply v).comp (hRm t)
  dsimp only
  split_ifs with hj
  · let F : (V → Bool) × (V → Bool) → Bool × Bool := fun z => (z.1 v, z.2 v')
    have hFm : Measurable F := measurable_of_countable F
    have h := hF t (t + j) (by omega) (F ⁻¹' A)
    have e1 : (fun ω => (R t ω, R (t + j) ω)) ⁻¹' (F ⁻¹' A) =
        (fun ω => (R t ω v, R (t + j) ω v')) ⁻¹' A := rfl
    have e2 : ((μ.map (R t)).prod (μ.map (R (t + j)))).real (F ⁻¹' A) =
        ((μ.map (fun ω => R t ω v)).prod (μ.map (fun ω => R (t + j) ω v'))).real A := by
      have hm : (μ.map (fun ω => R t ω v)).prod (μ.map (fun ω => R (t + j) ω v')) =
          ((μ.map (R t)).prod (μ.map (R (t + j)))).map F := by
        rw [show (fun ω => R t ω v) = (fun r : V → Bool => r v) ∘ R t from rfl,
          show (fun ω => R (t + j) ω v') = (fun r : V → Bool => r v') ∘ R (t + j) from rfl,
          ← Measure.map_map (measurable_pi_apply v) (hRm t),
          ← Measure.map_map (measurable_pi_apply v') (hRm (t + j)),
          Measure.map_prod_map _ _ (measurable_pi_apply v) (measurable_pi_apply v')]
        rfl
      rw [hm, map_measureReal_apply hFm (mset_bool2 A)]
    rw [← e1, ← e2]
    exact h
  · exact tv_le_one _ A

/-- The XOR counterexample. Two fair coins `x = ω 0`, `y = ω 1`; two walls. At time `0` the walls read
`(x, y)`, at time `1` both read `x ⊕ y`, later both read `false`. -/
def xorR : ℕ → (Fin 2 → Bool) → (Fin 2 → Bool)
  | 0, ω => ω
  | 1, ω => fun _ => xor (ω 0) (ω 1)
  | _ + 2, _ => fun _ => false

/-- The lag bound: anything at lag `0`, exactly `0` at every lag `≥ 1`. -/
def xorEps (k : ℕ) : ℝ := if k = 0 then 1 else 0

/-- `ω ↦ (ω v, ω 0 ⊕ ω 1)`, a bijection of two bits. -/
def xorMap (v : Fin 2) (ω : Fin 2 → Bool) : Fin 2 → Bool := ![ω v, xor (ω 0) (ω 1)]

lemma xorMap_bijective (v : Fin 2) : Function.Bijective (xorMap v) := by
  fin_cases v <;> decide

lemma indep_xor (v : Fin 2) :
    IndepFun (fun ω : Fin 2 → Bool => ω v) (fun ω => xor (ω 0) (ω 1)) (unif (Fin 2)) := by
  have h := indepFun_of_preserving (unif_preserved (Equiv.ofBijective _ (xorMap_bijective v)))
    ((coords_iIndep (ι := Fin 2)).indepFun (i := 0) (j := 1) (by decide))
  exact h

lemma xorR_ge2 (n : ℕ) (h : 2 ≤ n) (ω : Fin 2 → Bool) : xorR n ω = fun _ => false := by
  match n, h with
  | n + 2, _ => rfl

lemma tv_zero_of_indep {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → Bool}
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) (A : Set (Bool × Bool)) :
    μ.real ((fun ω => (X ω, Y ω)) ⁻¹' A) - ((μ.map X).prod (μ.map Y)).real A = 0 := by
  rw [← (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h,
    map_measureReal_apply (hX.prodMk hY) (mset_bool2 A), sub_self]

/-- **The XOR family forgets pairwise perfectly** (`ε = 0` at every lag `≥ 1`). -/
theorem xor_forgetsPair : ForgetsPair (unif (Fin 2)) xorR xorEps := by
  intro t k v v' A
  have hm : ∀ t v, Measurable (fun ω : Fin 2 → Bool => xorR t ω v) :=
    fun _ _ => measurable_of_countable _
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [xorEps, ↓reduceIte]
    exact tv_le_one _ A
  · have hk' : xorEps k = 0 := by simp [xorEps, hk.ne']
    rw [hk']
    have hI : IndepFun (fun ω => xorR t ω v) (fun ω => xorR (t + k) ω v') (unif (Fin 2)) := by
      rcases t with _ | _ | t
      · -- t = 0
        by_cases h1 : k = 1
        · subst h1
          exact indep_xor v
        · have : (fun ω => xorR (0 + k) ω v') = fun _ => false := by
            funext ω; rw [xorR_ge2 _ (by omega)]
          rw [this]; exact indepFun_const_right _ _
      · -- t = 1
        have : (fun ω => xorR (1 + k) ω v') = fun _ => false := by
          funext ω; rw [xorR_ge2 _ (by omega)]
        rw [this]; exact indepFun_const_right _ _
      · -- t ≥ 2
        have : (fun ω => xorR (t + 2) ω v) = fun _ => false := by
          funext ω; rw [xorR_ge2 _ (by omega)]
        rw [this]; exact indepFun_const_left _ _
    rw [tv_zero_of_indep (hm _ _) (hm _ _) hI A, abs_zero]

/-- **…but it does not forget as a whole vector**: the time-0 vector determines the time-1 vector.
For the event "`x ⊕ y = 1` at time `0` and wall `0` reads `1` at time `1`" the joint chance is `1/2`
and the product chance is `1/4`. So `Forgets` fails at lag `1` for every `ε < 1/4`. *New to us
(elementary).* -/
theorem xor_not_forgets {ε : ℝ} (hε : ε < 1 / 4) : ¬ Forgets (unif (Fin 2)) xorR 1 ε := by
  intro hF
  have hx : (unif (Fin 2)).real {ω : Fin 2 → Bool | xor (ω 0) (ω 1) = true} = 1 / 2 := by
    have e : {ω : Fin 2 → Bool | xor (ω 0) (ω 1) = true} =
        (Equiv.ofBijective _ (xorMap_bijective 0)) ⁻¹' {z | z 1 = true} := by
      ext ω; simp [xorMap]
    rw [e, real_of_preserving (unif_preserved _), measureReal_def, coord_prob]
    norm_num
  let A : Set ((Fin 2 → Bool) × (Fin 2 → Bool)) :=
    {r : Fin 2 → Bool | xor (r 0) (r 1) = true} ×ˢ {r' : Fin 2 → Bool | r' 0 = true}
  have h := hF 0 1 le_rfl A
  have hjoint : (fun ω => (xorR 0 ω, xorR 1 ω)) ⁻¹' A =
      {ω : Fin 2 → Bool | xor (ω 0) (ω 1) = true} := by
    ext ω; simp [A, xorR]
  have hm0 : Measurable (xorR 0) := measurable_of_countable _
  have hm1 : Measurable (xorR 1) := measurable_of_countable _
  have hprod : (((unif (Fin 2)).map (xorR 0)).prod ((unif (Fin 2)).map (xorR 1))).real A = 1 / 4 := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      map_measureReal_apply hm0 ((Set.to_countable _).measurableSet),
      map_measureReal_apply hm1 ((Set.to_countable _).measurableSet)]
    have e0 : xorR 0 ⁻¹' {r : Fin 2 → Bool | xor (r 0) (r 1) = true} =
        {ω : Fin 2 → Bool | xor (ω 0) (ω 1) = true} := rfl
    have e1 : xorR 1 ⁻¹' {r' : Fin 2 → Bool | r' 0 = true} =
        {ω : Fin 2 → Bool | xor (ω 0) (ω 1) = true} := rfl
    rw [e0, e1, hx]; norm_num
  rw [hjoint, hx, hprod] at h
  norm_num [abs_of_pos] at h
  linarith

/-- **Goal 4 (new to us, elementary).** `ForgetsPair` is strictly weaker than `Forgets`. -/
theorem forgetsPair_strictly_weaker :
    ∃ (R : ℕ → (Fin 2 → Bool) → (Fin 2 → Bool)) (ε : ℕ → ℝ),
      ForgetsPair (unif (Fin 2)) R ε ∧ (∀ k, 1 ≤ k → ε k = 0) ∧
      ∀ e : ℝ, e < 1 / 4 → ¬ Forgets (unif (Fin 2)) R 1 e :=
  ⟨xorR, xorEps, xor_forgetsPair, fun k hk => by simp [xorEps]; omega, fun _ he => xor_not_forgets he⟩

end Weaker

/-! ## 5. Goal 5: the identity box as a control -/

/-- **The identity box fails pairwise forgetting** for any lag bound below `3/8`: the same wall read at
times `t` and `t + k` gives the same bit, so `c = 3/4 − 9/16 = 3/16` and the TV is `2c = 3/8`.
*New to us (elementary).* -/
theorem identity_box_not_forgetsPair {V : Type*} (m : ℕ) (pw qw : V → Cell m) (v : V)
    (hpq : pw v ≠ qw v) {ε : ℕ → ℝ} (k : ℕ) (hε : ε k < 3 / 8) :
    ¬ ForgetsPair (unif (Cell m)) (boxReadings m (Equiv.refl Blk) pw qw id) ε := by
  intro hF
  have hsame : ∀ t x, boxReadings m (Equiv.refl Blk) pw qw id t x v = nandW (pw v) (qw v) x := by
    intro t x; simp [boxReadings, evolve_refl]
  have hm : Measurable (fun x : State m => nandW (pw v) (qw v) x) := measurable_of_countable _
  have h := hF 0 k v v {z : Bool × Bool | z.1 = z.2}
  simp only [hsame] at h
  have hc := pair_cov_le_half hm hm h
  have hp := wall_prob hpq
  simp only [and_self] at hc
  rw [hp] at hc
  rw [abs_le] at hc
  norm_num at hc
  linarith [hc.1, hc.2]

end TopDown.Floor.PairwiseForgetting
