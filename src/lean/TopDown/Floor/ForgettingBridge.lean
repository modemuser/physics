import TopDown.Floor.HorizonFairness
import TopDown.Floor.BudgetBias

/-!
# Run 914, part 3: the forgetting bridge, and the stretch (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including forget_pair_moment, forget_merge_factor, box_merge_factor, boxStep_refl, evolve_refl, identity_box_not_forgets.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

noncomputable section

namespace TopDown.Floor.ForgettingBridge
open TopDown.Quantum.RaceExists TopDown.Floor.BudgetBias TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.Defs TopDown.Quantum.BornRace TopDown.Floor.RegionBehindHorizon TopDown.Quantum.RaceSteering TopDown.Statics.Rule.MergeFactor TopDown.Statics.Rule.TypeBlindWalkers TopDown.Floor.HorizonFairness TopDown.Statics.Rule.PairEvents TopDown.Floor.HorizonCoin

open MeasureTheory ProbabilityTheory Finset

/-! ## 6. The bridge: forgetting as a hypothesis -/

section Bridge

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω} [Fintype V] [DecidableEq V]

/-- **Forgetting (the named hypothesis).** The wall readings `R t : Ω → (V → Bool)` forget within
`k` steps with error `ε` if, for times `t + k ≤ t'`, the joint law of `(R t, R t')` is within `ε` in
total variation (`sup_A |P(A) − Q(A)|`) of the product of the single-time laws. -/
def Forgets (μ : Measure Ω) (R : ℕ → Ω → (V → Bool)) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ t t', t + k ≤ t' → ∀ A : Set ((V → Bool) × (V → Bool)),
    |μ.real ((fun ω => (R t ω, R t' ω)) ⁻¹' A) - ((μ.map (R t)).prod (μ.map (R t'))).real A| ≤ ε

omit [DecidableEq V] in
/-- **Forgetting bounds the pair moment.** Marks `k` or more steps apart: the heat pair moment is
within `ε` of the product of the single heat chances. *Known, our reading.* -/
theorem forget_pair_moment {μ : Measure Ω} [IsProbabilityMeasure μ] {R : ℕ → Ω → (V → Bool)}
    (hRm : ∀ t, Measurable (R t)) {k : ℕ} {ε : ℝ} (hF : Forgets μ R k ε) {t t' : ℕ}
    (htt : t + k ≤ t') (v v' : V) :
    |∫ ω, boolCoin (R t ω v) * boolCoin (R t' ω v') ∂μ -
      μ.real {ω | R t ω v = true} * μ.real {ω | R t' ω v' = true}| ≤ ε := by
  have hA := hF t t' htt ({r | r v = true} ×ˢ {r | r v' = true})
  have hev : (fun ω => (R t ω, R t' ω)) ⁻¹' ({r : V → Bool | r v = true} ×ˢ {r | r v' = true}) =
      {ω | R t ω v = true ∧ R t' ω v' = true} := rfl
  have hint : ∫ ω, boolCoin (R t ω v) * boolCoin (R t' ω v') ∂μ =
      μ.real {ω | R t ω v = true ∧ R t' ω v' = true} := by
    have hm : MeasurableSet {ω | R t ω v = true ∧ R t' ω v' = true} :=
      ((measurable_pi_apply v).comp (hRm t) (measurableSet_singleton true)).inter
        ((measurable_pi_apply v').comp (hRm t') (measurableSet_singleton true))
    have : (fun ω => boolCoin (R t ω v) * boolCoin (R t' ω v')) =
        Set.indicator {ω | R t ω v = true ∧ R t' ω v' = true} 1 := by
      funext ω
      by_cases h1 : R t ω v = true <;> by_cases h2 : R t' ω v' = true <;>
        simp [boolCoin, h1, h2, Set.indicator]
    rw [this, integral_indicator_one hm]
  have hprod : ((μ.map (R t)).prod (μ.map (R t'))).real
      ({r : V → Bool | r v = true} ×ˢ {r | r v' = true}) =
      μ.real {ω | R t ω v = true} * μ.real {ω | R t' ω v' = true} := by
    rw [measureReal_def, Measure.prod_prod,
      Measure.map_apply (hRm t) ((Set.to_countable _).measurableSet),
      Measure.map_apply (hRm t') ((Set.to_countable _).measurableSet), ENNReal.toReal_mul]
    rfl
  rw [hev, hprod] at hA
  rw [hint]; exact hA

variable {W Cell : Type*} [Fintype W] [DecidableEq W] [DecidableEq Cell]

omit [DecidableEq V] [DecidableEq W] in
/-- **Goal 6, the bridge (new to us).** Stage 8's merge factor with marks from a forgetting box.
At step `s` walker `w` carries the mark of wall `ℓ s w` read at time `τ s w`. Hypotheses:
* `hspace`: marks of distinct walkers are read at least `k` steps apart;
* `hF`: the box forgets within `k` steps with error `ε` (`Forgets`);
* `hθ`: every single mark is heat with probability `θ`;
* `hind`: the positions information `𝒢 s` is independent of the box (`𝒮`): the wall only reads.
Then the pair-moment condition holds with `δ = ε`, and
`|f − 1| ≤ 2r/(1 − r)` with `r = ε/θ²`. The rest is Stage 8's bookkeeping. -/
theorem forget_merge_factor {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ s, 𝒢 s ≤ mΩ) {𝒲 : MeasurableSpace Ω} (h𝒲 : 𝒲 ≤ mΩ)
    {𝒮 : MeasurableSpace Ω} (h𝒮 : 𝒮 ≤ mΩ) (hind : ∀ s, Indep 𝒮 (𝒢 s) μ)
    {R : ℕ → Ω → (V → Bool)} (hRm : ∀ t, Measurable[𝒮] (R t))
    {k : ℕ} {ε : ℝ} (hF : Forgets μ R k ε)
    (τ : ℕ → W → ℕ) (ℓ : ℕ → W → V)
    (hspace : ∀ s w w', w ≠ w' → τ s w + k ≤ τ s w' ∨ τ s w' + k ≤ τ s w)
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
    (hr : ε / θ ^ 2 < 1) :
    |(∫ ω, n t ω * pairCount (pos t) c ω ∂μ) /
        ((∫ ω, n t ω ∂μ) * ∫ ω, pairCount (pos t) c ω ∂μ) - 1| ≤
      2 * (ε / θ ^ 2) / (1 - ε / θ ^ 2) := by
  let typ : ℕ → W → Ω → Bool := fun s w ω => R (τ s w) ω (ℓ s w)
  have hRm' : ∀ t, Measurable[mΩ] (R t) := fun t => (hRm t).mono h𝒮 le_rfl
  have htyp𝒮 : ∀ s w, MeasurableSet[𝒮] {ω | typ s w ω = true} := fun s w =>
    (measurable_pi_apply (ℓ s w)).comp (hRm (τ s w)) (measurableSet_singleton true)
  have htyp : ∀ s w, MeasurableSet[mΩ] {ω | typ s w ω = true} := fun s w => h𝒮 _ (htyp𝒮 s w)
  -- δ = ε (nonnegative, since `Forgets` bounds an absolute value)
  have hε : 0 ≤ ε := by
    have := hF 0 k (by omega) ∅
    simp at this
    exact this
  have hpair : ∀ s, ∀ p ∈ (univ : Finset W).offDiag, ∀ᵐ ω ∂μ,
      |μ[fun ω => inCell (pos s) c p.1 ω * isHeat (typ s) p.1 ω *
          (inCell (pos s) c p.2 ω * isHeat (typ s) p.2 ω) | 𝒢 s] ω -
        θ ^ 2 * (inCell (pos s) c p.1 ω * inCell (pos s) c p.2 ω)| ≤
        ε * (inCell (pos s) c p.1 ω * inCell (pos s) c p.2 ω) := by
    intro s
    refine pair_bias_given_indep (h𝒢 s) h𝒮 (hind s) (hpos s) (htyp𝒮 s) ?_
    intro p hp
    have hne := (Finset.mem_offDiag.mp hp).2.2
    show |∫ ω, boolCoin (R (τ s p.1) ω (ℓ s p.1)) * boolCoin (R (τ s p.2) ω (ℓ s p.2)) ∂μ -
      θ ^ 2| ≤ ε
    rcases hspace s p.1 p.2 hne with h | h
    · have := forget_pair_moment (mΩ := mΩ) hRm' hF h (ℓ s p.1) (ℓ s p.2)
      rw [hθ, hθ] at this; rw [sq]; exact this
    · have := forget_pair_moment (mΩ := mΩ) hRm' hF h (ℓ s p.2) (ℓ s p.1)
      rw [hθ, hθ] at this; rw [sq]
      simpa [mul_comm] using this
  have hZi : ∀ s, Integrable (fun ω =>
      (heatPairCount (pos s) (typ s) c ω - θ ^ 2 * pairCount (pos s) c ω) / 3) μ := by
    intro s
    have hpm : ∀ w, MeasurableSet[mΩ] {ω | pos s w ω = c} := fun w => h𝒢 s _ (hpos s w)
    exact ((integrable_of_bdd (measurable_heatPairCount hpm (htyp s))
      ((Fintype.card W : ℝ) ^ 2) (abs_heatPairCount_le _ _ c)).sub
      ((integrable_of_bdd (measurable_pairCount hpm) ((Fintype.card W : ℝ) ^ 2)
        (abs_pairCount_le _ c)).const_mul (θ ^ 2))).div_const 3
  exact merge_factor_pairs (typ := typ) h𝒢 h𝒲 hβ hε hθ0 hpos htyp hpair hPm hPW hcap hrec
    hstart hZi t hnt hPpos hr

end Bridge

/-! ## 6'. The bridge for the box with a uniform start -/

section BoxBridge

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω} [Fintype V] [DecidableEq V]
  {W Cl : Type*} [Fintype W] [DecidableEq W] [DecidableEq Cl]

/-- The wall readings of the box: wall `v` is NAND of cells `pw v, qw v` at time `t`. -/
def boxReadings (m : ℕ) (β : Blk ≃ Blk) (pw qw : V → Cell m) (X₀ : Ω → State m) :
    ℕ → Ω → (V → Bool) :=
  fun t ω v => nandW (pw v) (qw v) (evolve m β t (X₀ ω))

omit [DecidableEq V] [DecidableEq W] in
/-- **Goal 6 for the box (new to us).** Box with any bijective block rule (Critters included),
uniform start (`hstart₀`: the initial state has law `unif`), walls reading two distinct cells each,
positions independent of the box, marks of distinct walkers at least `k` steps apart, and the box
forgets within `k` steps with error `ε < 9/16`. Then `θ = 3/4` is proved, `δ = ε`, and
`|f − 1| ≤ 2r/(1 − r)` with `r = 16ε/9`, that is `|f − 1| ≤ 32ε/(9 − 16ε)`. -/
theorem box_merge_factor {μ : Measure Ω} [IsProbabilityMeasure μ] (m : ℕ) (β : Blk ≃ Blk)
    (pw qw : V → Cell m) (hpq : ∀ v, pw v ≠ qw v)
    {X₀ : Ω → State m} (hX₀ : Measurable X₀) (hstart₀ : μ.map X₀ = unif (Cell m))
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ s, 𝒢 s ≤ mΩ) {𝒲 : MeasurableSpace Ω} (h𝒲 : 𝒲 ≤ mΩ)
    (hind : ∀ s, Indep (MeasurableSpace.comap X₀ MeasurableSpace.pi) (𝒢 s) μ)
    {k : ℕ} {ε : ℝ} (hF : Forgets μ (boxReadings m β pw qw X₀) k ε)
    (τ : ℕ → W → ℕ) (ℓ : ℕ → W → V)
    (hspace : ∀ s w w', w ≠ w' → τ s w + k ≤ τ s w' ∨ τ s w' + k ≤ τ s w)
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
    (hε : ε < 9 / 16) :
    |(∫ ω, n t ω * pairCount (pos t) c ω ∂μ) /
        ((∫ ω, n t ω ∂μ) * ∫ ω, pairCount (pos t) c ω ∂μ) - 1| ≤
      32 * ε / (9 - 16 * ε) := by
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
  have hr : ε / (3 / 4 : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by norm_num)]; linarith
  have h := forget_merge_factor h𝒢 h𝒲 h𝒮 hind hRm hF τ ℓ hspace hb (by norm_num) hθ hpos hPm hPW
    hcap hrec hstart t hnt hPpos hr
  have e : 2 * (ε / (3 / 4 : ℝ) ^ 2) / (1 - ε / (3 / 4) ^ 2) = 32 * ε / (9 - 16 * ε) := by
    have : (9 : ℝ) - 16 * ε ≠ 0 := by linarith
    field_simp
    ring
  rw [e] at h
  exact h

end BoxBridge

/-! ## 7. Stretch: a bijective box that does not forget -/

lemma boxStep_refl (m : ℕ) (o : ℕ) (x : State m) : boxStep m (Equiv.refl Blk) o x = x := by
  simp [boxStep]

lemma evolve_refl (m : ℕ) (n : ℕ) (x : State m) : evolve m (Equiv.refl Blk) n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show boxStep m (Equiv.refl Blk) (n % 2) (evolve m (Equiv.refl Blk) n x) = x
    rw [boxStep_refl, ih]

/-- **Stretch (new to us, elementary).** The identity block rule is a bijection, so static fairness
holds for it (`static_fairness`), but it never forgets: with a uniform start, a wall read at times
`0` and `k` gives the same bit, so the joint heat chance is `3/4` while the product is `9/16`.
Hence `Forgets` fails for every `k` once `ε < 3/16`: the forgetting hypothesis is genuinely needed
and is not implied by static fairness. -/
theorem identity_box_not_forgets {V : Type*} [Fintype V] (m : ℕ) (pw qw : V → Cell m) (v : V)
    (hpq : pw v ≠ qw v) (k : ℕ) {ε : ℝ} (hε : ε < 3 / 16) :
    ¬ Forgets (unif (Cell m)) (boxReadings m (Equiv.refl Blk) pw qw id) k ε := by
  intro hF
  have h := forget_pair_moment (fun t => measurable_of_countable _) hF
    (t := 0) (t' := k) (by omega) v v
  have hsame : ∀ t x, boxReadings m (Equiv.refl Blk) pw qw id t x v = nandW (pw v) (qw v) x := by
    intro t x; simp [boxReadings, evolve_refl]
  simp only [hsame] at h
  have hp := wall_prob hpq
  have hsq : ∀ b : Bool, boolCoin b * boolCoin b = boolCoin b := by
    intro b; cases b <;> simp [boolCoin]
  simp only [hsq] at h
  rw [integral_boolCoin (fun x => nandW (pw v) (qw v) x), hp] at h
  rw [abs_le] at h
  norm_num at h
  linarith [h.1, h.2]

end TopDown.Floor.ForgettingBridge
