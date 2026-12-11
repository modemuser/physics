import TopDown.Statics.Rule.TypeBlindWalkers

/-!
# One assumption under both Schwarzschild and Born: the memoryless race (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-023, QUA-025
**Shows:**
- Formalises top-down statements including race_alpha_first, race_omega_first, race_tie, race_total, race_odds, race_born_limit.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

set_option warn.classDefReducibility false

namespace TopDown.Quantum.BornRace
open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.MergeFactor TopDown.Statics.Rule.TypeBlindWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers

open MeasureTheory ProbabilityTheory Finset Filter Topology

noncomputable section

/-! ## 1. Born: two memoryless clocks race (discrete time) -/

section Born

/-- **α wins strictly.** Two independent discrete clocks fire each step with probabilities `a` and
`w`. The α clock first fires at step `i` with probability `a(1−a)^i`; the ω clock has not fired in
steps `0..i` with probability `(1−w)^(i+1)`. Summing over `i`,
`P(α fires strictly first) = a(1−w)/(a + w − aw)`. *Textbook.* -/
theorem race_alpha_first {a w : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    HasSum (fun i : ℕ => a * (1 - a) ^ i * (1 - w) ^ (i + 1)) (a * (1 - w) / (a + w - a * w)) := by
  have hr0 : 0 ≤ (1 - a) * (1 - w) := mul_nonneg (by linarith) (by linarith)
  have hr1 : (1 - a) * (1 - w) < 1 := by nlinarith
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (a * (1 - w))
  have hden : a + w - a * w = 1 - (1 - a) * (1 - w) := by ring
  rw [hden, div_eq_mul_inv]
  convert h using 1
  funext i; rw [pow_succ, mul_pow]; ring

/-- **ω wins strictly**: `w(1−a)/(a + w − aw)`. *Textbook.* -/
theorem race_omega_first {a w : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    HasSum (fun i : ℕ => w * (1 - w) ^ i * (1 - a) ^ (i + 1)) (w * (1 - a) / (a + w - a * w)) := by
  have hr0 : 0 ≤ (1 - a) * (1 - w) := mul_nonneg (by linarith) (by linarith)
  have hr1 : (1 - a) * (1 - w) < 1 := by nlinarith
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (w * (1 - a))
  have hden : a + w - a * w = 1 - (1 - a) * (1 - w) := by ring
  rw [hden, div_eq_mul_inv]
  convert h using 1
  funext i; rw [pow_succ, mul_pow]; ring

/-- **Tie**: both clocks fire at the same step with probability `aw/(a + w − aw)`. In discrete time a
tie has positive probability; it needs a rule of its own. *Textbook.* -/
theorem race_tie {a w : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    HasSum (fun i : ℕ => a * (1 - a) ^ i * (w * (1 - w) ^ i)) (a * w / (a + w - a * w)) := by
  have hr0 : 0 ≤ (1 - a) * (1 - w) := mul_nonneg (by linarith) (by linarith)
  have hr1 : (1 - a) * (1 - w) < 1 := by nlinarith
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (a * w)
  have hden : a + w - a * w = 1 - (1 - a) * (1 - w) := by ring
  rw [hden, div_eq_mul_inv]
  convert h using 1
  funext i; rw [mul_pow]; ring

/-- The three outcomes exhaust the race: α first, ω first, tie add up to `1`. -/
theorem race_total {a w : ℝ} (ha : 0 < a) (hw : 0 ≤ w) (ha1 : a ≤ 1) :
    a * (1 - w) / (a + w - a * w) + w * (1 - a) / (a + w - a * w) + a * w / (a + w - a * w) = 1 := by
  have hpos : 0 < a + w - a * w := by nlinarith
  field_simp
  ring

/-- **Exact discrete odds.** The strict-win odds are `a/(1−a) : w/(1−w)`, not `a : w`: in discrete
time the Born ratio holds for the odds of the per-step firing probabilities. *Textbook.* -/
theorem race_odds {a w : ℝ} (ha1 : a < 1) (hw1 : w < 1) (hw : 0 < w) (hden : a + w - a * w ≠ 0) :
    (a * (1 - w) / (a + w - a * w)) / (w * (1 - a) / (a + w - a * w)) =
      (a / (1 - a)) / (w / (1 - w)) := by
  have h1 : 1 - a ≠ 0 := by linarith
  have h2 : 1 - w ≠ 0 := by linarith
  have h3 : w ≠ 0 := hw.ne'
  field_simp

/-- **Small-step limit.** Clocks with rates `α` and `ω` fire in a step of length `Δ` with
probabilities `αΔ` and `ωΔ`. As `Δ → 0⁺`, the strict-win probability `a(1−w)/(a + w − aw)` of the α
clock tends to `α/(α + ω)`. *Textbook* (competing exponential clocks). -/
theorem race_born_limit {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    Tendsto (fun Δ : ℝ => α * Δ * (1 - ω * Δ) / (α * Δ + ω * Δ - α * Δ * (ω * Δ)))
      (𝓝[>] 0) (𝓝 (α / (α + ω))) := by
  have hc : ContinuousAt (fun Δ : ℝ => α * (1 - ω * Δ) / (α + ω - α * ω * Δ)) 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp only [mul_zero, sub_zero]; positivity
  have ht := hc.tendsto
  have h0 : α * (1 - ω * 0) / (α + ω - α * ω * 0) = α / (α + ω) := by simp
  rw [h0] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  have hΔ' : (Δ : ℝ) ≠ 0 := (Set.mem_Ioi.mp hΔ).ne'
  have hfac : α * Δ + ω * Δ - α * Δ * (ω * Δ) = Δ * (α + ω - α * ω * Δ) := by ring
  rw [hfac]
  rcases eq_or_ne (α + ω - α * ω * Δ) 0 with hd | hd
  · simp [hd]
  · field_simp

/-- In the same limit the tie probability `aw/(a + w − aw)` tends to `0`. -/
theorem race_tie_vanishes {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    Tendsto (fun Δ : ℝ => α * Δ * (ω * Δ) / (α * Δ + ω * Δ - α * Δ * (ω * Δ)))
      (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun Δ : ℝ => α * ω * Δ / (α + ω - α * ω * Δ)) 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp only [mul_zero, sub_zero]; positivity
  have ht := hc.tendsto
  simp only [mul_zero, zero_div] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  have hΔ' : (Δ : ℝ) ≠ 0 := (Set.mem_Ioi.mp hΔ).ne'
  have : α * Δ + ω * Δ - α * Δ * (ω * Δ) = Δ * (α + ω - α * ω * Δ) := by ring
  rw [this]
  rcases eq_or_ne (α + ω - α * ω * Δ) 0 with hd | hd
  · simp [hd]
  · field_simp


/-- **The race as probability.** Two clocks are random firing steps `Tα`, `Tω`. Hypotheses:
they are independent (`Tα ⟂ᵢ[μ] Tω`), and memoryless: `Tα` is geometric
(`P(Tα = i) = a(1−a)^i`) and `Tω` survives `i + 1` steps with probability `(1−w)^(i+1)`. Then
`P(Tα < Tω) = a(1−w)/(a + w − aw)`. *Textbook.* -/
theorem race_alpha_first_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Tα Tω : Ω → ℕ} {a w : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hmα : Measurable Tα) (hmω : Measurable Tω) (hind : Tα ⟂ᵢ[μ] Tω)
    (hlawα : ∀ i, μ.real (Tα ⁻¹' {i}) = a * (1 - a) ^ i)
    (hlawω : ∀ i, μ.real (Tω ⁻¹' Set.Ioi i) = (1 - w) ^ (i + 1)) :
    μ.real {x | Tα x < Tω x} = a * (1 - w) / (a + w - a * w) := by
  have hU : {x | Tα x < Tω x} = ⋃ i, (Tα ⁻¹' {i} ∩ Tω ⁻¹' Set.Ioi i) := by
    ext x; simp
  have hd : Pairwise (Function.onFun Disjoint fun i => Tα ⁻¹' {i} ∩ Tω ⁻¹' Set.Ioi i) := by
    intro i j hij
    refine Set.disjoint_left.mpr (fun x h1 h2 => hij ?_)
    have e1 : Tα x = i := h1.1
    have e2 : Tα x = j := h2.1
    exact e1.symm.trans e2
  have hm : ∀ i, MeasurableSet (Tα ⁻¹' {i} ∩ Tω ⁻¹' Set.Ioi i) := fun i =>
    (hmα (measurableSet_singleton i)).inter (hmω measurableSet_Ioi)
  have hnn : ∀ i : ℕ, 0 ≤ a * (1 - a) ^ i := fun i => mul_nonneg ha.le (pow_nonneg (by linarith) i)
  have hterm : ∀ i, μ (Tα ⁻¹' {i} ∩ Tω ⁻¹' Set.Ioi i) =
      ENNReal.ofReal (a * (1 - a) ^ i * (1 - w) ^ (i + 1)) := by
    intro i
    rw [hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton i) measurableSet_Ioi,
      ← ofReal_measureReal, ← ofReal_measureReal, hlawα, hlawω, ENNReal.ofReal_mul (hnn i)]
  have hsum := race_alpha_first ha ha1 hw hw1
  have hval : 0 ≤ a * (1 - w) / (a + w - a * w) :=
    div_nonneg (mul_nonneg ha.le (by linarith)) (by nlinarith)
  rw [hU, measureReal_def, measure_iUnion hd hm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hnn i) (pow_nonneg (by linarith) _))
    hsum.summable, hsum.tsum_eq, ENNReal.toReal_ofReal hval]

/-- **Born from the memoryless race.** For two independent memoryless clocks with rates `α`, `ω`
in discrete steps of length `Δ` (per-step firing probabilities `αΔ`, `ωΔ`):
1. exactly, `P(α fires strictly first) = αΔ(1 − ωΔ)/(αΔ + ωΔ − αΔ·ωΔ)` (ties have the remaining
   probability `αΔ·ωΔ/(…)`, see `race_tie`);
2. as `Δ → 0⁺` this tends to `α/(α + ω)` and ties vanish (`race_tie_vanishes`).
In discrete time the ratio `α : ω` holds only in the limit; at finite `Δ` the strict-win odds are
`a/(1−a) : w/(1−w)` (`race_odds`). *Textbook.* -/
theorem race_gives_born {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    (∀ Δ : ℝ, 0 < Δ → α * Δ ≤ 1 → ω * Δ ≤ 1 →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Tα Tω : Ω → ℕ),
        Measurable Tα → Measurable Tω → Tα ⟂ᵢ[μ] Tω →
        (∀ i, μ.real (Tα ⁻¹' {i}) = α * Δ * (1 - α * Δ) ^ i) →
        (∀ i, μ.real (Tω ⁻¹' Set.Ioi i) = (1 - ω * Δ) ^ (i + 1)) →
        μ.real {x | Tα x < Tω x} =
          α * Δ * (1 - ω * Δ) / (α * Δ + ω * Δ - α * Δ * (ω * Δ))) ∧
    Tendsto (fun Δ : ℝ => α * Δ * (1 - ω * Δ) / (α * Δ + ω * Δ - α * Δ * (ω * Δ)))
      (𝓝[>] 0) (𝓝 (α / (α + ω))) :=
  ⟨fun Δ hΔ h1 h2 _ _ μ _ Tα Tω hmα hmω hind hla hlw =>
    race_alpha_first_prob (by positivity) h1 (by positivity) h2 hmα hmω hind hla hlw,
   race_born_limit hα hω⟩

end Born

/-! ## 2. The memoryless race -/

section Race

set_option linter.unusedSectionVars false

variable {Ω W S : Type*} {mΩ : MeasurableSpace Ω} [Fintype W] [DecidableEq W] [Fintype S]
  [DecidableEq S]

/-- What is known about walker `w` alone: its positions and types at all steps. -/
def walkerInfo (pos : ℕ → W → Ω → S) (typ : ℕ → W → Ω → Bool) (w : W) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom
    {E | ∃ i, (∃ T : Set S, E = pos i w ⁻¹' T) ∨ (∃ T : Set Bool, E = typ i w ⁻¹' T)}

/-- Cylinder: every walker's positions at steps `s, …, s+m` lie in the given sets. -/
def futureCyl (pos : ℕ → W → Ω → S) (s m : ℕ) (B : W → ℕ → Set S) : Set Ω :=
  {ω | ∀ w i, i ≤ m → pos (s + i) w ω ∈ B w i}

/-- `𝒢 s`: the information in all walker positions at steps `≥ s` (present and future). -/
def futureInfo (pos : ℕ → W → Ω → S) (s : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {E | ∃ m B, E = futureCyl pos s m B}

/-- The heat fraction of the race's start law in cell `c`. -/
def heatFrac (π : S → Bool → ℝ) (c : S) : ℝ := π c true / (π c false + π c true)

/-- **The memoryless race (hypothesis).** Walkers `W`, cells `S`, positions `pos i w`, types `typ i w`
(`true` = heat).
* `Q x x'`: hop probability, the same for both types (type-blind).
* `C x y y'`: the mark clock. After arriving in `x` with type `y`, the new type is `y'` with
  probability `C x y y'`. It depends only on the walker's own state (memoryless, blind to occupancy).
* `π x y`: the probability of being in `x` with type `y`, the same at every step (stationary).

`window`: the probability of type `y` at step `s` and positions `xs 0, …, xs m` at steps
`s, …, s+m` is `π (xs 0) y` times the hop and clock weights, summed over the unobserved later types
(`futureWeight`, run 897). This is the law of a stationary Markov chain with hop `Q` and clock `C`.

`indep`: different walkers are independent (their clocks and hops never interact). -/
structure MemorylessRace (μ : Measure Ω) (pos : ℕ → W → Ω → S) (typ : ℕ → W → Ω → Bool)
    (π : S → Bool → ℝ) (Q : S → S → ℝ) (C : S → Bool → Bool → ℝ) : Prop where
  /-- Position events are events. -/
  pos_meas : ∀ i w (T : Set S), MeasurableSet (pos i w ⁻¹' T)
  /-- Type events are events. -/
  typ_meas : ∀ i w (T : Set Bool), MeasurableSet (typ i w ⁻¹' T)
  /-- The clock is a probability rule: from each own state, the new types have total probability 1. -/
  clock_rule : ∀ x y, ∑ y' : Bool, C x y y' = 1
  /-- Start probabilities are nonnegative. -/
  start_nonneg : ∀ x y, 0 ≤ π x y
  /-- Window law: stationary start `π`, type-blind hops `Q`, memoryless own-state clock `C`. -/
  window : ∀ w s m (xs : Fin (m + 1) → S) (y : Bool),
    μ.real {ω | typ s w ω = y ∧ ∀ i : Fin (m + 1), pos (s + i) w ω = xs i} =
      π (xs 0) y * futureWeight Q C (xs 0) y (List.ofFn fun i : Fin m => xs i.succ)
  /-- Walkers are independent. -/
  indep : iIndep (walkerInfo pos typ) μ

variable {μ : Measure Ω} {pos : ℕ → W → Ω → S} {typ : ℕ → W → Ω → Bool}
  {π : S → Bool → ℝ} {Q : S → S → ℝ} {C : S → Bool → Bool → ℝ}

lemma walkerInfo_pos (w : W) (i : ℕ) (T : Set S) :
    MeasurableSet[walkerInfo pos typ w] (pos i w ⁻¹' T) :=
  MeasurableSpace.measurableSet_generateFrom ⟨i, Or.inl ⟨T, rfl⟩⟩

lemma walkerInfo_typ (w : W) (i : ℕ) (T : Set Bool) :
    MeasurableSet[walkerInfo pos typ w] (typ i w ⁻¹' T) :=
  MeasurableSpace.measurableSet_generateFrom ⟨i, Or.inr ⟨T, rfl⟩⟩

/-- Every position event at a step `i ≥ s` is known to `𝒢 s`. -/
lemma futureInfo_pos {s i : ℕ} (hi : s ≤ i) (w : W) (T : Set S) :
    MeasurableSet[futureInfo pos s] (pos i w ⁻¹' T) := by
  classical
  have : pos i w ⁻¹' T =
      futureCyl pos s (i - s) (fun w' j => if w' = w ∧ j = i - s then T else Set.univ) := by
    ext ω
    simp only [futureCyl, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h w' j _
      split_ifs with h'
      · obtain ⟨rfl, rfl⟩ := h'
        rwa [Nat.add_sub_cancel' hi]
      · exact Set.mem_univ _
    · intro h
      have := h w (i - s) le_rfl
      simp only [and_self, ite_true] at this
      rwa [Nat.add_sub_cancel' hi] at this
  rw [this]
  exact MeasurableSpace.measurableSet_generateFrom ⟨_, _, rfl⟩

/-- Cylinders are closed under intersection (a π-system). -/
lemma isPiSystem_futureCyl (pos : ℕ → W → Ω → S) (s : ℕ) :
    IsPiSystem {E | ∃ m B, E = futureCyl pos s m B} := by
  classical
  rintro _ ⟨m, B, rfl⟩ _ ⟨m', B', rfl⟩ _
  refine ⟨max m m', fun w i => (if i ≤ m then B w i else Set.univ) ∩
    (if i ≤ m' then B' w i else Set.univ), ?_⟩
  ext ω
  simp only [futureCyl, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩ w i _
    constructor
    · split_ifs with h
      · exact h1 w i h
      · exact Set.mem_univ _
    · split_ifs with h
      · exact h2 w i h
      · exact Set.mem_univ _
  · intro h
    refine ⟨fun w i hi => ?_, fun w i hi => ?_⟩
    · have := (h w i (le_max_of_le_left hi)).1
      rwa [ite_eq_left hi] at this
    · have := (h w i (le_max_of_le_right hi)).2
      rwa [ite_eq_left hi] at this

/-- Cylinders are events. -/
lemma futureCyl_meas (hR : MemorylessRace μ pos typ π Q C) (s m : ℕ) (B : W → ℕ → Set S) :
    MeasurableSet (futureCyl pos s m B) := by
  have : futureCyl pos s m B = ⋂ w, ⋂ i, ⋂ (_ : i ≤ m), pos (s + i) w ⁻¹' B w i := by
    ext ω; simp [futureCyl]
  rw [this]
  exact MeasurableSet.iInter fun w => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => hR.pos_meas _ _ _

lemma futureInfo_le (hR : MemorylessRace μ pos typ π Q C) (s : ℕ) : futureInfo pos s ≤ mΩ :=
  MeasurableSpace.generateFrom_le (fun _ ⟨m, B, hE⟩ => hE ▸ futureCyl_meas hR s m B)

/-- **One walker: the heat fraction on any box of future positions.** If the box pins the
present cell to `c` (`B 0 ⊆ {c}`), then
`P(heat at s and positions in the box) = θ_c · P(positions in the box)`, with `θ_c = heatFrac π c`.
Proof: split the box into single position paths; on each path the window law gives `π c y` times a
weight that does not depend on `y` (`futureWeight_typeBlind`). *Known but our reading.* -/
lemma window_box [IsFiniteMeasure μ] (hR : MemorylessRace μ pos typ π Q C) (w : W) (s m : ℕ)
    (B : Fin (m + 1) → Set S) (c : S) (hB0 : B 0 ⊆ {c}) :
    μ.real {ω | typ s w ω = true ∧ ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B i} =
      heatFrac π c * μ.real {ω | ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B i} := by
  classical
  let T : Fin (m + 1) → Finset S := fun i => univ.filter (· ∈ B i)
  let atom : Bool → (Fin (m + 1) → S) → Set Ω := fun y xs =>
    {ω | typ s w ω = y ∧ ∀ i : Fin (m + 1), pos (s + i) w ω = xs i}
  have htyp : ∀ y, MeasurableSet {ω | typ s w ω = y} := fun y => hR.typ_meas s w {y}
  have hatom : ∀ y xs, MeasurableSet (atom y xs) := by
    intro y xs
    have : atom y xs = {ω | typ s w ω = y} ∩ ⋂ i : Fin (m + 1), pos (s + i) w ⁻¹' {xs i} := by
      ext ω; simp [atom]
    rw [this]
    exact (htyp y).inter (MeasurableSet.iInter fun i => hR.pos_meas _ _ _)
  have hdec : ∀ y, {ω | typ s w ω = y ∧ ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B i} =
      ⋃ xs ∈ Fintype.piFinset T, atom y xs := by
    intro y
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Fintype.mem_piFinset, T,
      Finset.mem_filter, Finset.mem_univ, true_and, atom]
    constructor
    · rintro ⟨hy, hB⟩
      exact ⟨fun i => pos (s + i) w ω, hB, hy, fun i => rfl⟩
    · rintro ⟨xs, hxs, hy, hx⟩
      exact ⟨hy, fun i => by rw [hx i]; exact hxs i⟩
  have hdisj : ∀ y, Set.PairwiseDisjoint (↑(Fintype.piFinset T)) (atom y) := by
    intro y xs _ xs' _ hne
    refine Set.disjoint_left.mpr (fun ω h1 h2 => hne ?_)
    funext i
    exact (h1.2 i).symm.trans (h2.2 i)
  have hsum : ∀ y, μ.real {ω | typ s w ω = y ∧ ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B i} =
      ∑ xs ∈ Fintype.piFinset T, μ.real (atom y xs) := by
    intro y
    rw [hdec y]
    exact measureReal_biUnion_finset (hdisj y) (fun xs _ => hatom y xs)
  have hval : ∀ y, ∀ xs ∈ Fintype.piFinset T, μ.real (atom y xs) =
      π c y * pathWeight Q c (List.ofFn fun i : Fin m => xs i.succ) := by
    intro y xs hxs
    have h0 : xs 0 = c := by
      have := (Fintype.mem_piFinset.mp hxs) 0
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact hB0 this
    show μ.real {ω | typ s w ω = y ∧ ∀ i : Fin (m + 1), pos (s + i) w ω = xs i} = _
    rw [hR.window, futureWeight_typeBlind Q C hR.clock_rule, h0]
  -- the untyped box is the disjoint union of its heat part and its tick part
  have hsplit : μ.real {ω | ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B i} =
      μ.real {ω | typ s w ω = true ∧ ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B i} +
        μ.real {ω | typ s w ω = false ∧ ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B i} := by
    have hU : {ω | ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B i} =
        {ω | typ s w ω = true ∧ ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B i} ∪
          {ω | typ s w ω = false ∧ ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      cases typ s w ω <;> simp
    have hD : Disjoint {ω | typ s w ω = true ∧ ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B i}
        {ω | typ s w ω = false ∧ ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B i} := by
      refine Set.disjoint_left.mpr (fun ω h1 h2 => ?_)
      have := h1.1.symm.trans h2.1
      exact Bool.noConfusion this
    rw [hU, measureReal_union hD]
    rw [hdec false]
    exact MeasurableSet.biUnion (Fintype.piFinset T).countable_toSet (fun xs _ => hatom false xs)
  rw [hsplit, hsum true, hsum false, Finset.sum_congr rfl (hval true),
    Finset.sum_congr rfl (hval false), ← Finset.mul_sum, ← Finset.mul_sum]
  unfold heatFrac
  rcases eq_or_ne (π c false + π c true) 0 with h | h
  · have h1 : π c true = 0 := by
      linarith [hR.start_nonneg c true, hR.start_nonneg c false]
    simp [h1]
  · field_simp
    ring

/-- The product of "in the cell and heat" over a set `A` of walkers is the indicator of "all of `A`
are in the cell and heat". -/
lemma prod_inCell_isHeat (p : W → Ω → S) (ty : W → Ω → Bool) (c : S) (A : Finset W) (ω : Ω) :
    ∏ w ∈ A, inCell p c w ω * isHeat ty w ω =
      Set.indicator {ω | ∀ w ∈ A, p w ω = c ∧ ty w ω = true} (fun _ => (1 : ℝ)) ω := by
  classical
  by_cases h : ∀ w ∈ A, p w ω = c ∧ ty w ω = true
  · rw [Set.indicator_of_mem (by exact h)]
    exact Finset.prod_eq_one (fun w hw => by simp [inCell, isHeat, (h w hw).1, (h w hw).2])
  · rw [Set.indicator_of_notMem (by exact h)]
    push Not at h
    obtain ⟨w, hw, hne⟩ := h
    apply Finset.prod_eq_zero hw
    by_cases h1 : p w ω = c
    · have h2 : ty w ω = false := by simpa using hne h1
      simp [inCell, isHeat, h1, h2]
    · simp [inCell, h1]

lemma prod_inCell (p : W → Ω → S) (c : S) (A : Finset W) (ω : Ω) :
    ∏ w ∈ A, inCell p c w ω = Set.indicator {ω | ∀ w ∈ A, p w ω = c} (fun _ => (1 : ℝ)) ω := by
  classical
  by_cases h : ∀ w ∈ A, p w ω = c
  · rw [Set.indicator_of_mem (by exact h)]
    exact Finset.prod_eq_one (fun w hw => by simp [inCell, h w hw])
  · rw [Set.indicator_of_notMem (by exact h)]
    push Not at h
    obtain ⟨w, hw, hne⟩ := h
    exact Finset.prod_eq_zero hw (by simp [inCell, hne])

/-- **All walkers, on a cylinder.** For a set `A` of walkers and a cylinder `K`:
`P(K and all of A in c and heat) = θ_c^|A| · P(K and all of A in c)`.
Independence splits the event walker by walker; `window_box` handles each walker of `A`. -/
lemma cyl_heat [IsFiniteMeasure μ] (hR : MemorylessRace μ pos typ π Q C) (s m : ℕ)
    (B : W → ℕ → Set S) (c : S) (A : Finset W) :
    μ.real (futureCyl pos s m B ∩ {ω | ∀ w ∈ A, pos s w ω = c ∧ typ s w ω = true}) =
      heatFrac π c ^ A.card * μ.real (futureCyl pos s m B ∩ {ω | ∀ w ∈ A, pos s w ω = c}) := by
  classical
  let E : W → Set Ω := fun w => {ω | (∀ i : Fin (m + 1), pos (s + i) w ω ∈ B w i) ∧
    (w ∈ A → pos s w ω = c ∧ typ s w ω = true)}
  let E' : W → Set Ω := fun w => {ω | (∀ i : Fin (m + 1), pos (s + i) w ω ∈ B w i) ∧
    (w ∈ A → pos s w ω = c)}
  have hfin : ∀ i, i ≤ m → i < m + 1 := fun i hi => Nat.lt_succ_of_le hi
  have hE : futureCyl pos s m B ∩ {ω | ∀ w ∈ A, pos s w ω = c ∧ typ s w ω = true} = ⋂ w, E w := by
    ext ω
    simp only [futureCyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, E]
    constructor
    · rintro ⟨h1, h2⟩ w
      exact ⟨fun i => h1 w i (Nat.lt_succ_iff.mp i.isLt), fun hw => h2 w hw⟩
    · intro h
      exact ⟨fun w i hi => (h w).1 ⟨i, hfin i hi⟩, fun w hw => (h w).2 hw⟩
  have hE' : futureCyl pos s m B ∩ {ω | ∀ w ∈ A, pos s w ω = c} = ⋂ w, E' w := by
    ext ω
    simp only [futureCyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, E']
    constructor
    · rintro ⟨h1, h2⟩ w
      exact ⟨fun i => h1 w i (Nat.lt_succ_iff.mp i.isLt), fun hw => h2 w hw⟩
    · intro h
      exact ⟨fun w i hi => (h w).1 ⟨i, hfin i hi⟩, fun w hw => (h w).2 hw⟩
  have hbox : ∀ w, MeasurableSet[walkerInfo pos typ w]
      {ω | ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B w i} := by
    intro w
    have : {ω | ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B w i} =
        ⋂ i : Fin (m + 1), pos (s + i) w ⁻¹' B w i := by ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun i => walkerInfo_pos w _ _
  have hEm : ∀ w, MeasurableSet[walkerInfo pos typ w] (E w) := by
    intro w
    by_cases hw : w ∈ A
    · have : E w = {ω | ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B w i} ∩
          (pos s w ⁻¹' {c} ∩ typ s w ⁻¹' {true}) := by
        ext ω; simp [E, hw]
      rw [this]
      exact (hbox w).inter ((walkerInfo_pos w s _).inter (walkerInfo_typ w s _))
    · have : E w = {ω | ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B w i} := by
        ext ω; simp [E, hw]
      rw [this]; exact hbox w
  have hE'm : ∀ w, MeasurableSet[walkerInfo pos typ w] (E' w) := by
    intro w
    by_cases hw : w ∈ A
    · have : E' w = {ω | ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B w i} ∩ pos s w ⁻¹' {c} := by
        ext ω; simp [E', hw]
      rw [this]
      exact (hbox w).inter (walkerInfo_pos w s _)
    · have : E' w = {ω | ∀ i : Fin (m + 1), pos (s + i) w ω ∈ B w i} := by
        ext ω; simp [E', hw]
      rw [this]; exact hbox w
  -- walker by walker
  have hper : ∀ w, μ.real (E w) = (if w ∈ A then heatFrac π c else 1) * μ.real (E' w) := by
    intro w
    by_cases hw : w ∈ A
    · rw [ite_eq_left hw]
      let Bc : Fin (m + 1) → Set S := fun i => {z | z ∈ B w i ∧ ((i : ℕ) = 0 → z = c)}
      have h1 : E w = {ω | typ s w ω = true ∧ ∀ i : Fin (m + 1), pos (s + i) w ω ∈ Bc i} := by
        ext ω
        simp only [E, Bc, Set.mem_ofPred_eq, hw, true_implies]
        constructor
        · rintro ⟨hB, hc, ht⟩
          exact ⟨ht, fun i => ⟨hB i, fun h0 => by rw [h0, add_zero]; exact hc⟩⟩
        · rintro ⟨ht, h⟩
          refine ⟨fun i => (h i).1, ?_, ht⟩
          have := (h 0).2 (by simp)
          simpa using this
      have h2 : E' w = {ω | ∀ i : Fin (m + 1), pos (s + i) w ω ∈ Bc i} := by
        ext ω
        simp only [E', Bc, Set.mem_ofPred_eq, hw, true_implies]
        constructor
        · rintro ⟨hB, hc⟩
          exact fun i => ⟨hB i, fun h0 => by rw [h0, add_zero]; exact hc⟩
        · intro h
          refine ⟨fun i => (h i).1, ?_⟩
          have := (h 0).2 (by simp)
          simpa using this
      rw [h1, h2]
      refine window_box hR w s m Bc c ?_
      intro z hz
      exact hz.2 (by simp)
    · rw [ite_eq_right hw, one_mul]
      congr 1
      ext ω
      simp [E, E', hw]
  rw [hE, hE', measureReal_def, measureReal_def, hR.indep.meas_iInter hEm,
    hR.indep.meas_iInter hE'm, ENNReal.toReal_prod, ENNReal.toReal_prod]
  simp_rw [← measureReal_def]
  rw [Finset.prod_congr rfl (fun w _ => hper w), Finset.prod_mul_distrib, Finset.prod_ite_mem,
    Finset.univ_inter, Finset.prod_const]

/-- **Paper glue of run 897, closed: the memoryless race gives the type coins.**
Given present and future positions (`𝒢 s = futureInfo pos s`), the walkers in cell `c` at step `s`
are heat independently with probability `θ_c = π c heat / (π c tick + π c heat)`.
Proof: `cyl_heat` on cylinders, the π–λ argument to all of `𝒢 s`, then the defining property of
conditional expectation. *New to us* (assembled from textbook pieces). -/
theorem race_gives_TypeCoins [IsFiniteMeasure μ] (hR : MemorylessRace μ pos typ π Q C) (s : ℕ)
    (c : S) : TypeCoins μ (futureInfo pos s) (pos s) (typ s) c (heatFrac π c) := by
  classical
  intro A
  set θ := heatFrac π c
  set EA : Set Ω := {ω | ∀ w ∈ A, pos s w ω = c ∧ typ s w ω = true} with hEAdef
  set EA' : Set Ω := {ω | ∀ w ∈ A, pos s w ω = c} with hEA'def
  have h𝒢 := futureInfo_le hR s
  have hEA'G : MeasurableSet[futureInfo pos s] EA' := by
    have : EA' = ⋂ w ∈ A, pos s w ⁻¹' {c} := by ext ω; simp [EA']
    rw [this]
    exact MeasurableSet.biInter A.countable_toSet (fun w _ => futureInfo_pos le_rfl w _)
  have hEA'm : MeasurableSet EA' := h𝒢 _ hEA'G
  have hEAm : MeasurableSet EA := by
    have : EA = ⋂ w ∈ A, (pos s w ⁻¹' {c} ∩ typ s w ⁻¹' {true}) := by ext ω; simp [EA]
    rw [this]
    exact MeasurableSet.biInter A.countable_toSet
      (fun w _ => (hR.pos_meas _ _ _).inter (hR.typ_meas _ _ _))
  have hf : (fun ω => ∏ w ∈ A, inCell (pos s) c w ω * isHeat (typ s) w ω) =
      EA.indicator (fun _ => (1 : ℝ)) := funext (prod_inCell_isHeat (pos s) (typ s) c A)
  have hg : (fun ω => θ ^ A.card * ∏ w ∈ A, inCell (pos s) c w ω) =
      fun ω => θ ^ A.card * EA'.indicator (fun _ => (1 : ℝ)) ω := by
    funext ω; rw [prod_inCell (pos s) c A ω]
  rw [hf, hg]
  have hfi : Integrable (EA.indicator (fun _ => (1 : ℝ))) μ := (integrable_const 1).indicator hEAm
  have hgi : Integrable (fun ω => θ ^ A.card * EA'.indicator (fun _ => (1 : ℝ)) ω) μ :=
    ((integrable_const 1).indicator hEA'm).const_mul _
  -- set integrals are probabilities
  have hIf : ∀ T, MeasurableSet T →
      ∫ x in T, EA.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real (T ∩ EA) := by
    intro T _
    rw [setIntegral_indicator hEAm, setIntegral_const, smul_eq_mul, mul_one]
  have hIg : ∀ T, MeasurableSet T →
      ∫ x in T, θ ^ A.card * EA'.indicator (fun _ => (1 : ℝ)) x ∂μ =
        θ ^ A.card * μ.real (T ∩ EA') := by
    intro T _
    rw [integral_const_mul, setIntegral_indicator hEA'm, setIntegral_const, smul_eq_mul,
      mul_one]
  -- the identity on all of 𝒢 s, by the π–λ argument
  have hall : ∀ T (hT : MeasurableSet[futureInfo pos s] T),
      ∫ x in T, θ ^ A.card * EA'.indicator (fun _ => (1 : ℝ)) x ∂μ =
        ∫ x in T, EA.indicator (fun _ => (1 : ℝ)) x ∂μ := by
    refine MeasurableSpace.induction_on_inter (m := futureInfo pos s)
      (C := fun T _ => ∫ x in T, θ ^ A.card * EA'.indicator (fun _ => (1 : ℝ)) x ∂μ =
        ∫ x in T, EA.indicator (fun _ => (1 : ℝ)) x ∂μ)
      rfl (isPiSystem_futureCyl pos s) ?_ ?_ ?_ ?_
    · simp
    · rintro _ ⟨m, B, rfl⟩
      have hK := futureCyl_meas hR s m B
      rw [hIf _ hK, hIg _ hK]
      exact (cyl_heat hR s m B c A).symm
    · intro T hT hTeq
      have hTm : MeasurableSet T := h𝒢 _ hT
      have huniv : Set.univ = futureCyl pos s 0 (fun _ _ => Set.univ) := by
        ext ω; simp [futureCyl]
      have htot : ∫ x, θ ^ A.card * EA'.indicator (fun _ => (1 : ℝ)) x ∂μ =
          ∫ x, EA.indicator (fun _ => (1 : ℝ)) x ∂μ := by
        have h1 := hIf _ (futureCyl_meas hR s 0 (fun _ _ => Set.univ))
        have h2 := hIg _ (futureCyl_meas hR s 0 (fun _ _ => Set.univ))
        rw [← huniv, setIntegral_univ] at h1 h2
        rw [h1, h2, Set.univ_inter, Set.univ_inter]
        have := cyl_heat hR s 0 (fun _ _ => Set.univ) c A
        rw [← huniv, Set.univ_inter, Set.univ_inter] at this
        exact this.symm
      have e1 := integral_add_compl hTm hgi
      have e2 := integral_add_compl hTm hfi
      linarith
    · intro F hdisj hFm hF
      have hFm' : ∀ i, MeasurableSet (F i) := fun i => h𝒢 _ (hFm i)
      rw [integral_iUnion hFm' hdisj hgi.integrableOn, integral_iUnion hFm' hdisj hfi.integrableOn]
      exact tsum_congr hF
  have hgm : AEStronglyMeasurable[futureInfo pos s]
      (fun ω => θ ^ A.card * EA'.indicator (fun _ => (1 : ℝ)) ω) μ :=
    ((stronglyMeasurable_const.indicator hEA'G).const_mul _).aestronglyMeasurable
  exact (ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hfi (fun T _ _ => hgi.integrableOn)
    (fun T hT _ => hall T hT) hgm).symm

end Race

/-! ## 3. The stationary heat fraction is the lattice's: θ from the clock rates -/

section Lattice

variable {ι : Type*} [Fintype ι]

/-- **Run 205's hops** on cells plus the outside (`none`, the reservoir): from cell `y` to cell `x`
with probability `Pw x y`; from cell `y` out with the rest; from outside into `x` with `κ·b x`;
outside stays outside with the rest. No type argument: type-blind. -/
def hop205 (Pw : ι → ι → ℝ) (b : ι → ℝ) (κ : ℝ) : Option ι → Option ι → ℝ
  | some y, some x => Pw x y
  | some y, none => 1 - ∑ x, Pw x y
  | none, some x => κ * b x
  | none, none => 1 - κ * ∑ x, b x

/-- **Run 205's mark clock.** In cell `x` a tick becomes heat with probability `k x` (the mark fires);
heat stays heat; outside, every walker is redrawn tick or heat with probability `1/2` (the reservoir
holds equal densities). It reads only the walker's own cell and type. -/
def clock205 (k : ι → ℝ) : Option ι → Bool → Bool → ℝ
  | some x, false, true => k x
  | some x, false, false => 1 - k x
  | some _, true, true => 1
  | some _, true, false => 0
  | none, _, _ => 1 / 2

omit [Fintype ι] in
/-- The run-205 clock is a probability rule. -/
lemma clock205_rule (k : ι → ℝ) : ∀ x y, ∑ y' : Bool, clock205 k x y y' = 1 := by
  intro x y
  cases x <;> cases y <;> simp [clock205]

/-- **Stationarity (hypothesis form).** The law `π` is unchanged by one step: hop with `Q`, then clock
`C`. -/
def Stationary {S : Type*} [Fintype S] (π : S → Bool → ℝ) (Q : S → S → ℝ)
    (C : S → Bool → Bool → ℝ) : Prop :=
  ∀ x' y', π x' y' = ∑ x, ∑ y : Bool, π x y * Q x x' * C x' y y'

/-- **A stationary race solves Stage 6's mean equations.** The tick and heat probabilities of a
stationary run-205 race, `τ' = π(·, tick)` and `η' = π(·, heat)`, satisfy `MeanSteady` with reservoir
density `λ' = κ·π(outside, tick)`. *Known but our reading.* -/
theorem race205_meanSteady {Pw : ι → ι → ℝ} {b k : ι → ℝ} {κ : ℝ} {π : Option ι → Bool → ℝ}
    (hst : Stationary π (hop205 Pw b κ) (clock205 k)) :
    MeanSteady Pw b k (κ * π none false) (fun y => π (some y) false) (fun y => π (some y) true) := by
  have hnone : π none true = π none false := by
    rw [hst none true, hst none false]
    simp [clock205]
  constructor
  · intro x
    rw [hst (some x) false]
    simp only [Fintype.sum_option, Fintype.sum_bool, hop205, clock205]
    have : ∑ y, (π (some y) true * Pw x y * 0 + π (some y) false * Pw x y * (1 - k x)) =
        (1 - k x) * ∑ y, Pw x y * π (some y) false := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [this]; ring
  · intro x
    rw [hst (some x) true]
    simp only [Fintype.sum_option, Fintype.sum_bool, hop205, clock205]
    have : ∑ y, (π (some y) true * Pw x y * 1 + π (some y) false * Pw x y * k x) =
        ∑ y, Pw x y * π (some y) true + k x * ∑ y, Pw x y * π (some y) false := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [this, hnone]; ring

/-- **Maximum principle, absolute-value form.** On a leaking lattice, if `|d x|` never exceeds the
hop-weighted average of `|d|` (reservoir value `0`), then `d = 0`. *Textbook* (same proof as
`harmonic_zero`). -/
theorem harmonic_zero_abs {P : ι → ι → ℝ} {b : ι → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hb : ∀ x, 0 ≤ b x) (hrow : ∀ x, ∑ y, P x y + b x = 1) (hleak : Leaks P b) {d : ι → ℝ}
    (hd : ∀ x, |d x| ≤ ∑ y, P x y * |d y|) : ∀ x, d x = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨xm, -, hxm⟩ :=
    Finset.exists_max_image Finset.univ (fun x => |d x|) ⟨x0, Finset.mem_univ _⟩
  have hmax : ∀ y, |d y| ≤ |d xm| := fun y => hxm y (Finset.mem_univ _)
  have hm : 0 < |d xm| := lt_of_lt_of_le (abs_pos.mpr hx0) (hmax x0)
  let A : Set ι := {x | |d x| = |d xm|}
  have hclosed : ∀ x ∈ A, b x = 0 ∧ ∀ y, 0 < P x y → y ∈ A := by
    intro x hx
    have hx' : |d x| = |d xm| := hx
    have h1 : |d x| ≤ ∑ y, P x y * |d y| := hd x
    have h2 : ∑ y, P x y * |d y| ≤ ∑ y, P x y * |d xm| :=
      Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hmax y) (hP x y))
    have h3 : ∑ y, P x y * |d xm| = (1 - b x) * |d xm| := by
      rw [← Finset.sum_mul]; congr 1; linarith [hrow x]
    have hbx : b x = 0 := by
      have : b x * |d xm| ≤ 0 := by nlinarith
      rcases (hb x).lt_or_eq with hlt | heq
      · nlinarith
      · exact heq.symm
    refine ⟨hbx, fun y hy => ?_⟩
    have hsum : ∑ z, P x z * (|d xm| - |d z|) = 0 := by
      have e : ∑ z, P x z * (|d xm| - |d z|) = ∑ z, P x z * |d xm| - ∑ z, P x z * |d z| := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun z _ => by ring)
      have h3' : ∑ y, P x y * |d xm| = |d xm| := by rw [h3, hbx]; ring
      rw [e, h3']
      linarith [h1, h2, h3', hx']
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
      mul_nonneg (hP x z) (by linarith [hmax z]))).mp hsum y (Finset.mem_univ _)
    have : |d xm| - |d y| = 0 := (mul_eq_zero.mp hterm).resolve_left hy.ne'
    show |d y| = |d xm|
    linarith
  obtain ⟨x, hxA, hbpos⟩ := hleak A ⟨xm, rfl⟩ (fun x hx => (hclosed x hx).2)
  linarith [(hclosed x hxA).1]

/-- **Stage 6's mean equations have one solution.** On a leaking lattice with conversion
probabilities `0 ≤ k ≤ 1`, two mean steady states with the same reservoir density are equal.
*Textbook* (maximum principle). -/
theorem meanSteady_unique {P : ι → ι → ℝ} {b k : ι → ℝ} {lam : ℝ} {τ η τ' η' : ι → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hb : ∀ x, 0 ≤ b x) (hrow : ∀ x, ∑ y, P x y + b x = 1)
    (hleak : Leaks P b) (hk : ∀ x, 0 ≤ k x ∧ k x ≤ 1)
    (h1 : MeanSteady P b k lam τ η) (h2 : MeanSteady P b k lam τ' η') :
    (∀ x, τ x = τ' x) ∧ ∀ x, η x = η' x := by
  have hlin : ∀ (f g : ι → ℝ) x, ∑ y, P x y * f y - ∑ y, P x y * g y = ∑ y, P x y * (f y - g y) :=
    fun f g x => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun y _ => by ring)
  have hd : ∀ x, τ x - τ' x = (1 - k x) * ∑ y, P x y * (τ y - τ' y) := by
    intro x
    rw [h1.ticks x, h2.ticks x, ← hlin]; ring
  have hτ : ∀ x, τ x - τ' x = 0 := by
    refine harmonic_zero_abs hP hb hrow hleak (fun x => ?_)
    rw [hd x, abs_mul]
    have hk1 : |1 - k x| ≤ 1 := abs_le.mpr ⟨by linarith [(hk x).2, (hk x).1], by linarith [(hk x).1]⟩
    calc |1 - k x| * |∑ y, P x y * (τ y - τ' y)|
        ≤ 1 * |∑ y, P x y * (τ y - τ' y)| := by gcongr
      _ ≤ ∑ y, |P x y * (τ y - τ' y)| := by rw [one_mul]; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, P x y * |τ y - τ' y| := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [abs_mul, abs_of_nonneg (hP x y)]
  have he : ∀ x, η x - η' x = ∑ y, P x y * (η y - η' y) := by
    intro x
    have hz : ∑ y, P x y * (τ y - τ' y) = 0 :=
      Finset.sum_eq_zero (fun y _ => by rw [hτ y, mul_zero])
    rw [h1.heat x, h2.heat x]
    have e1 := hlin τ τ' x
    have e2 := hlin η η' x
    have e3 : k x * (∑ y, P x y * τ y + b x * lam) - k x * (∑ y, P x y * τ' y + b x * lam) = 0 := by
      rw [← mul_sub, show (∑ y, P x y * τ y + b x * lam) - (∑ y, P x y * τ' y + b x * lam) =
        ∑ y, P x y * τ y - ∑ y, P x y * τ' y by ring, e1, hz, mul_zero]
    linarith
  have hη := harmonic_zero hP hb hrow hleak he
  exact ⟨fun x => by linarith [hτ x], fun x => by linarith [hη x]⟩

/-- Mean steady states scale with the reservoir density. -/
lemma meanSteady_scale {P : ι → ι → ℝ} {b k : ι → ℝ} {lam : ℝ} {τ η : ι → ℝ} (c : ℝ)
    (h : MeanSteady P b k lam τ η) :
    MeanSteady P b k (c * lam) (fun x => c * τ x) (fun x => c * η x) := by
  have hsum : ∀ (f : ι → ℝ) x, ∑ y, P x y * (c * f y) = c * ∑ y, P x y * f y :=
    fun f x => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by ring)
  constructor
  · intro x; rw [hsum, h.ticks x]; ring
  · intro x; rw [hsum, hsum, h.heat x]; ring

/-- **θ from the clock rates.** On a leaking lattice in Stage 6's mean steady state, take a
stationary run-205 race (mark probabilities `k` in the cells, reservoir redraws `1/2`, entry rate
`κ > 0`, some tick weight outside). Its heat fraction in cell `x` is the lattice's
`η x/(τ x + η x)`. *New to us.* -/
theorem race_heat_fraction {Pw : ι → ι → ℝ} {b k : ι → ℝ} {lam κ : ℝ} {τ η : ι → ℝ}
    {π : Option ι → Bool → ℝ}
    (hP : ∀ x y, 0 ≤ Pw x y) (hb : ∀ x, 0 ≤ b x) (hrow : ∀ x, ∑ y, Pw x y + b x = 1)
    (hleak : Leaks Pw b) (hk : ∀ x, 0 ≤ k x ∧ k x ≤ 1) (hs : MeanSteady Pw b k lam τ η)
    (hlam : 0 < lam) (hκ : 0 < κ) (hst : Stationary π (hop205 Pw b κ) (clock205 k))
    (hres : 0 < π none false) (x : ι) :
    heatFrac π (some x) = η x / (τ x + η x) := by
  set lam' := κ * π none false with hlam'
  have hl' : 0 < lam' := mul_pos hκ hres
  set c := lam / lam' with hc
  have hc0 : c ≠ 0 := div_ne_zero hlam.ne' hl'.ne'
  have hscaled := meanSteady_scale c (race205_meanSteady hst)
  have hcl : c * lam' = lam := by rw [hc]; field_simp
  rw [hcl] at hscaled
  obtain ⟨hτ, hη⟩ := meanSteady_unique hP hb hrow hleak hk hs hscaled
  unfold heatFrac
  rw [hτ x, hη x, ← mul_add, mul_div_mul_left _ _ hc0]

end Lattice

/-! ## 4. Schwarzschild from the memoryless race -/

section Final

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Run 900 main theorem: pair events ⇒ Schwarzschild, from the memoryless race.** Same conclusion
as `schwarzschild_from_type_blind_walkers` (run 897), with `TypeCoins` replaced by:
* `race`: walkers run a memoryless race with run 205's type-blind hops `hop205` and mark clock
  `clock205` (window law, independent walkers);
* `hst`: the race law `π` is stationary; `hκ`, `hres`: walkers enter from outside, and some ticks are
  outside;
* `hk`: the mark probabilities `k` are probabilities.
The walker information `𝒲` is now built from the race itself (`⨆ w, walkerInfo pos typ w`), and `θ`
is derived (`race_heat_fraction`), not assumed. *New to us.* -/
theorem schwarzschild_from_memoryless_race {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Pw : ι → ι → ℝ} {b k : ι → ℝ} {lam n₀ M : ℝ} {τ η : ι → ℝ}
    (hP : ∀ x y, 0 ≤ Pw x y) (hb : ∀ x, 0 ≤ b x) (hrow : ∀ x, ∑ y, Pw x y + b x = 1)
    (hleak : Leaks Pw b) (hs : MeanSteady Pw b k lam τ η) (hlam : 0 < lam) (hn₀ : 0 < n₀)
    (hM : 0 < M) (x : ι) (hk : ∀ x, 0 ≤ k x ∧ k x ≤ 1)
    {W : Type*} [Fintype W] [DecidableEq W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : ℕ → MeasurableSpace Ω}
    {pos : ℕ → W → Ω → Option ι} {typ : ℕ → W → Ω → Bool} {π : Option ι → Bool → ℝ} {κ : ℝ}
    {n spl mrg : ℕ → Ω → ℝ} {C : ℝ}
    (race : MemorylessRace μ pos typ π (hop205 Pw b κ) (clock205 k))
    (hst : Stationary π (hop205 Pw b κ) (clock205 k)) (hκ : 0 < κ) (hres : 0 < π none false)
    (nodes : NodeCoins μ (⨆ w, walkerInfo pos typ w) ℱ ((1 / 4) / (3 * n₀)) C
      (fun t => pairCount (pos t) (some x)) (fun t => heatPairCount (pos t) (typ t) (some x))
      n spl mrg)
    (hstart : μ[n 0 | ⨆ w, walkerInfo pos typ w] =ᵐ[μ]
      fun _ => (η x / (τ x + η x)) ^ 2 / (3 * ((1 / 4) / (3 * n₀))))
    (t : ℕ) :
    (∫ ω, n t ω ∂μ) / n₀ = bridgeRuler (1 / 6) ((1 / 4) / (6 * n₀)) (fun u => lam * Hr u)
        (fun u => lam * (Tr u + Hr u)) (potential lam τ η x) ∧
      ∫ ω, n t ω * pairCount (pos t) (some x) ω ∂μ =
        (∫ ω, n t ω ∂μ) * ∫ ω, pairCount (pos t) (some x) ω ∂μ ∧
      (0 < potential lam τ η x → potential lam τ η x < 2 →
        S1 M (bridgeClock (fun u => lam * Hr u) (fun u => lam * (Tr u + Hr u)))
            (bridgeRuler (1 / 6) ((1 / 4) / (6 * n₀)) (fun u => lam * Hr u)
              (fun u => lam * (Tr u + Hr u))) (potential lam τ η x) ∧
          S2 M (bridgeRuler (1 / 6) ((1 / 4) / (6 * n₀)) (fun u => lam * Hr u)
              (fun u => lam * (Tr u + Hr u))) (potential lam τ η x)) := by
  have hθ := race_heat_fraction hP hb hrow hleak hk hs hlam hκ hst hres x
  have walkers : TypeBlindWalkers μ (futureInfo pos) (⨆ w, walkerInfo pos typ w) pos typ
      (some x) (η x / (τ x + η x)) :=
    { future_le := futureInfo_le race
      walkers_le := iSup_le fun w => MeasurableSpace.generateFrom_le (by
        rintro _ ⟨i, ⟨T, rfl⟩ | ⟨T, rfl⟩⟩
        exacts [race.pos_meas i w T, race.typ_meas i w T])
      future_sees_pos := fun s i w hsi => futureInfo_pos hsi w {some x}
      walkers_sees_pos := fun i w =>
        le_iSup (fun w => walkerInfo pos typ w) w _ (walkerInfo_pos w i {some x})
      walkers_sees_typ := fun i w =>
        le_iSup (fun w => walkerInfo pos typ w) w _ (walkerInfo_typ w i {true})
      coins := fun s => by rw [← hθ]; exact race_gives_TypeCoins race s (some x) }
  exact schwarzschild_from_type_blind_walkers hP hb hrow hleak hs hlam hn₀ hM x walkers nodes
    hstart t

end Final

/-! ## 5. Stretch: how memoryless must the race be? -/

section Robust

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Memory weights telescope.** `Σ_{s<t} β·P s·W(s+1,t) = 1 − W(0,t)`: the weights of all
memory terms add up to at most one. *Textbook* (telescoping product). -/
lemma memW_telescope (β : ℝ) (P : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ∑ s ∈ range t, β * P s ω * memW β P (s + 1) t ω = 1 - memW β P 0 t ω := by
  induction t with
  | zero => simp [memW]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have h1 : memW β P 0 (t + 1) ω = (1 - β * P t ω) * memW β P 0 t ω := by
      unfold memW; rw [Finset.prod_Ico_succ_top (Nat.zero_le t)]; ring
    have h2 : ∀ s ∈ range t, β * P s ω * memW β P (s + 1) (t + 1) ω =
        (1 - β * P t ω) * (β * P s ω * memW β P (s + 1) t ω) := by
      intro s hs
      unfold memW
      rw [Finset.prod_Ico_succ_top (by simp at hs; omega)]
      ring
    have h3 : memW β P (t + 1) (t + 1) ω = 1 := by simp [memW]
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ih, h3, h1]
    ring

/-- With the merge cap respected (`0 ≤ β·P ≤ 1`), memory weights lie in `[0, 1]`. -/
lemma memW_mem_unit {β : ℝ} {P : ℕ → Ω → ℝ} (hcap : ∀ i ω, 0 ≤ β * P i ω ∧ β * P i ω ≤ 1)
    (a b : ℕ) (ω : Ω) : 0 ≤ memW β P a b ω ∧ memW β P a b ω ≤ 1 := by
  unfold memW
  exact ⟨Finset.prod_nonneg (fun i _ => by linarith [(hcap i ω).2]),
    Finset.prod_le_one₀ (fun i _ => by linarith [(hcap i ω).2])
      (fun i _ => by linarith [(hcap i ω).1])⟩

/-- **Approximate type coins: the memory bound.** Suppose the type coins fail by at most `ε` per
pair: `|E[Z s | 𝒢 s]| ≤ ε·P s`. With the merge cap respected and a stationary start, for any
nonnegative bounded test `Y` that is a function of the positions at step `t`,
`|E[Y·n t] − n*·E[Y]| ≤ (ε/β)·E[Y]`, with no growth in `t` (the memory weights telescope).
*New to us.* -/
theorem approx_coins_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ s, 𝒢 s ≤ mΩ) {𝒲 : MeasurableSpace Ω} (h𝒲 : 𝒲 ≤ mΩ)
    {β θ ε K : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε) {P H n : ℕ → Ω → ℝ}
    (hPm : ∀ s i, s ≤ i → StronglyMeasurable[𝒢 s] (P i))
    (hcap : ∀ i ω, 0 ≤ β * P i ω ∧ β * P i ω ≤ 1)
    (hrec : ∀ t, μ[n (t + 1) | 𝒲] =ᵐ[μ] fun ω => (1 - β * P t ω) * μ[n t | 𝒲] ω + H t ω / 3)
    (hstart : μ[n 0 | 𝒲] =ᵐ[μ] fun _ => θ ^ 2 / (3 * β))
    (hZb : ∀ s, ∀ᵐ ω ∂μ, |μ[fun ω => (H s ω - θ ^ 2 * P s ω) / 3 | 𝒢 s] ω| ≤ ε * P s ω)
    (hZi : ∀ s, Integrable (fun ω => (H s ω - θ ^ 2 * P s ω) / 3) μ)
    (t : ℕ) (hnt : Integrable (n t) μ) {Y : Ω → ℝ} (hY0 : ∀ ω, 0 ≤ Y ω) (hYb : ∀ ω, Y ω ≤ K)
    (hYW : StronglyMeasurable[𝒲] Y) (hYG : ∀ s, s ≤ t → StronglyMeasurable[𝒢 s] Y)
    (hYn : Integrable (fun ω => Y ω * n t ω) μ) :
    |∫ ω, Y ω * n t ω ∂μ - θ ^ 2 / (3 * β) * ∫ ω, Y ω ∂μ| ≤ ε / β * ∫ ω, Y ω ∂μ := by
  set Z : ℕ → Ω → ℝ := fun s ω => (H s ω - θ ^ 2 * P s ω) / 3 with hZdef
  set nstar := θ ^ 2 / (3 * β) with hnstar
  have hW01 := memW_mem_unit hcap
  have hYm : StronglyMeasurable[mΩ] Y := hYW.mono h𝒲
  have hYi : Integrable Y μ :=
    (integrable_const K).mono' hYm.aestronglyMeasurable (Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hY0 ω)]; exact hYb ω))
  have hYbd : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ K := Eventually.of_forall (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hY0 ω)]; exact hYb ω)
  have hWm : ∀ s, StronglyMeasurable[𝒢 s] (memW β P (s + 1) t) := fun s =>
    memW_measurable (𝒢 := 𝒢) (β := β) (P := P) hPm s t
  have hWbd : ∀ s, ∀ᵐ ω ∂μ, ‖memW β P (s + 1) t ω‖ ≤ 1 := fun s => Eventually.of_forall
    (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW01 _ _ ω).1]; exact (hW01 _ _ ω).2)
  have hterm : ∀ s, Integrable (fun ω => Y ω * (memW β P (s + 1) t ω * Z s ω)) μ := fun s =>
    ((hZi s).bdd_mul ((hWm s).mono (h𝒢 s)).aestronglyMeasurable (hWbd s)).bdd_mul
      hYm.aestronglyMeasurable hYbd
  -- tower property
  have e1 : ∫ ω, Y ω * n t ω ∂μ = ∫ ω, Y ω * μ[n t | 𝒲] ω ∂μ := by
    have h1 : ∫ ω, Y ω * n t ω ∂μ = ∫ ω, (μ[Y * n t | 𝒲]) ω ∂μ := (integral_condExp h𝒲).symm
    rw [h1, integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hYW hYn hnt)]
    rfl
  -- the deviation from n* is the sum of memory terms (stationary start)
  have hdev := condMean_eq_nodeDev (θ := θ) hβ.ne' hrec t
  have e2 : (fun ω => Y ω * μ[n t | 𝒲] ω) =ᵐ[μ] fun ω =>
      nstar * Y ω + ∑ s ∈ range t, Y ω * (memW β P (s + 1) t ω * Z s ω) := by
    filter_upwards [hdev, hstart] with ω h hs0
    simp only [nodeDev_unroll, ← hnstar, hs0, sub_self, mul_zero, zero_add] at h
    rw [← Finset.mul_sum]
    have hZs : ∑ s ∈ range t, memW β P (s + 1) t ω * Z s ω =
        ∑ s ∈ range t, memW β P (s + 1) t ω * ((H s ω - θ ^ 2 * P s ω) / 3) := rfl
    rw [hZs]
    have : μ[n t | 𝒲] ω = nstar + ∑ s ∈ range t, memW β P (s + 1) t ω *
        ((H s ω - θ ^ 2 * P s ω) / 3) := by linarith
    rw [this]; ring
  rw [e1, integral_congr_ae e2, integral_add (hYi.const_mul nstar)
    (integrable_finsetSum _ (fun s _ => hterm s)), integral_const_mul,
    integral_finsetSum _ (fun s _ => hterm s), add_sub_cancel_left]
  -- each memory term is at most ε·E[Y·W·P s]
  have hbound : ∀ s ∈ range t, |∫ ω, Y ω * (memW β P (s + 1) t ω * Z s ω) ∂μ| ≤
      ∫ ω, ε * (Y ω * (memW β P (s + 1) t ω * P s ω)) ∂μ := by
    intro s hs
    have hst : s ≤ t := by simp at hs; omega
    have hG : StronglyMeasurable[𝒢 s] (Y * memW β P (s + 1) t) := (hYG s hst).mul (hWm s)
    have hGZ : Integrable ((Y * memW β P (s + 1) t) * Z s) μ :=
      (hterm s).congr (Eventually.of_forall (fun ω => by simp only [Pi.mul_apply]; ring))
    have hpull : ∫ ω, Y ω * (memW β P (s + 1) t ω * Z s ω) ∂μ =
        ∫ ω, (Y * memW β P (s + 1) t) ω * μ[Z s | 𝒢 s] ω ∂μ := by
      calc ∫ ω, Y ω * (memW β P (s + 1) t ω * Z s ω) ∂μ
          = ∫ ω, ((Y * memW β P (s + 1) t) * Z s) ω ∂μ := by
            congr 1; funext ω; simp only [Pi.mul_apply]; ring
        _ = ∫ ω, (μ[(Y * memW β P (s + 1) t) * Z s | 𝒢 s]) ω ∂μ :=
            (integral_condExp (h𝒢 s)).symm
        _ = ∫ ω, ((Y * memW β P (s + 1) t) * μ[Z s | 𝒢 s]) ω ∂μ :=
            integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hG hGZ (hZi s))
    rw [hpull, ← Real.norm_eq_abs]
    have hPsm : StronglyMeasurable[mΩ] (P s) := (hPm s s le_rfl).mono (h𝒢 s)
    have hgi : Integrable (fun ω => ε * (Y ω * (memW β P (s + 1) t ω * P s ω))) μ := by
      refine (Integrable.const_mul ?_ ε)
      have hPb : ∀ᵐ ω ∂μ, ‖P s ω‖ ≤ 1 / β := Eventually.of_forall (fun ω => by
        have := hcap s ω
        have hP0 : 0 ≤ P s ω := by
          by_contra hneg; push Not at hneg; nlinarith
        rw [Real.norm_eq_abs, abs_of_nonneg hP0, le_div_iff₀ hβ]; linarith [this.2])
      refine (((integrable_const (1 : ℝ)).bdd_mul hPsm.aestronglyMeasurable hPb).bdd_mul
        ((hWm s).mono (h𝒢 s)).aestronglyMeasurable (hWbd s)).bdd_mul
          hYm.aestronglyMeasurable hYbd |>.congr ?_
      exact Eventually.of_forall (fun ω => by simp)
    refine norm_integral_le_of_norm_le hgi ?_
    filter_upwards [hZb s] with ω hω
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (hY0 ω), abs_of_nonneg (hW01 _ _ ω).1]
    have hYW0 : 0 ≤ Y ω * memW β P (s + 1) t ω := mul_nonneg (hY0 ω) (hW01 _ _ ω).1
    calc Y ω * memW β P (s + 1) t ω * |μ[Z s | 𝒢 s] ω|
        ≤ Y ω * memW β P (s + 1) t ω * (ε * P s ω) := mul_le_mul_of_nonneg_left hω hYW0
      _ = ε * (Y ω * (memW β P (s + 1) t ω * P s ω)) := by ring
  -- add up: the weights telescope to at most one
  have hsumi : ∀ s ∈ range t,
      Integrable (fun ω => ε * (Y ω * (memW β P (s + 1) t ω * P s ω))) μ := by
    intro s _
    have hPsm : StronglyMeasurable[mΩ] (P s) := (hPm s s le_rfl).mono (h𝒢 s)
    have hPb : ∀ᵐ ω ∂μ, ‖P s ω‖ ≤ 1 / β := Eventually.of_forall (fun ω => by
      have := hcap s ω
      have hP0 : 0 ≤ P s ω := by
        by_contra hneg; push Not at hneg; nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg hP0, le_div_iff₀ hβ]; linarith [this.2])
    refine (Integrable.const_mul ?_ ε)
    refine (((integrable_const (1 : ℝ)).bdd_mul hPsm.aestronglyMeasurable hPb).bdd_mul
      ((hWm s).mono (h𝒢 s)).aestronglyMeasurable (hWbd s)).bdd_mul
        hYm.aestronglyMeasurable hYbd |>.congr ?_
    exact Eventually.of_forall (fun ω => by simp)
  have htel : ∑ s ∈ range t, ∫ ω, ε * (Y ω * (memW β P (s + 1) t ω * P s ω)) ∂μ =
      ∫ ω, ε / β * (Y ω * (1 - memW β P 0 t ω)) ∂μ := by
    rw [← integral_finsetSum _ hsumi]
    congr 1; funext ω
    rw [← memW_telescope β P t ω, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    field_simp
  have hW0m : StronglyMeasurable[mΩ] (memW β P 0 t) := by
    have : memW β P 0 t = ∏ i ∈ Ico 0 t, (fun ω => 1 - β * P i ω) := by
      funext ω; simp [memW, Finset.prod_apply]
    rw [this]
    exact Finset.stronglyMeasurable_prod _ (fun i _ =>
      stronglyMeasurable_const.sub (stronglyMeasurable_const.mul ((hPm i i le_rfl).mono (h𝒢 i))))
  have h1W : ∀ᵐ ω ∂μ, ‖(1 : ℝ) - memW β P 0 t ω‖ ≤ 1 := Eventually.of_forall (fun ω => by
    have h01 := hW01 0 t ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [h01.2])]; linarith [h01.1])
  have hYW0i : Integrable (fun ω => ε / β * (Y ω * (1 - memW β P 0 t ω))) μ := by
    have hm : AEStronglyMeasurable[mΩ] (fun ω => (1 : ℝ) - memW β P 0 t ω) μ :=
      (hW0m.measurable.const_sub 1).aestronglyMeasurable
    exact ((hYi.bdd_mul hm h1W).congr
      (Eventually.of_forall (fun ω => by ring))).const_mul _
  have hle : ∫ ω, ε / β * (Y ω * (1 - memW β P 0 t ω)) ∂μ ≤ ε / β * ∫ ω, Y ω ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hYW0i (hYi.const_mul _) (fun ω => ?_)
    have h01 := hW01 0 t ω
    have hεβ : 0 ≤ ε / β := div_nonneg hε hβ.le
    exact mul_le_mul_of_nonneg_left (by nlinarith [hY0 ω, h01.1]) hεβ
  calc |∑ s ∈ range t, ∫ ω, Y ω * (memW β P (s + 1) t ω * Z s ω) ∂μ|
      ≤ ∑ s ∈ range t, |∫ ω, Y ω * (memW β P (s + 1) t ω * Z s ω) ∂μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ range t, ∫ ω, ε * (Y ω * (memW β P (s + 1) t ω * P s ω)) ∂μ :=
        Finset.sum_le_sum hbound
    _ = _ := htel
    _ ≤ _ := hle

/-- **From the memory bound to the ruler factor.** If `|E n − n*| ≤ e` and
`|E[nP] − n*·E[P]| ≤ e·E[P]` with `e < n*` and `E[P] > 0`, then the merge factor
`f = E[nP]/(E[n]·E[P])` satisfies `|f − 1| ≤ 2r/(1 − r)` with `r = e/n*`. -/
theorem ruler_factor_bound {En EP EnP nstar e : ℝ} (hn : 0 < nstar) (hP : 0 < EP) (he : 0 ≤ e)
    (hr : e < nstar) (h1 : |En - nstar| ≤ e) (h2 : |EnP - nstar * EP| ≤ e * EP) :
    |EnP / (En * EP) - 1| ≤ 2 * (e / nstar) / (1 - e / nstar) := by
  obtain ⟨l1, u1⟩ := abs_le.mp h1
  have hEn : nstar - e ≤ En := by linarith
  have hEn0 : 0 < En := by linarith
  have hden : 0 < En * EP := mul_pos hEn0 hP
  have hdiff : |EnP - En * EP| ≤ 2 * e * EP := by
    have : |nstar * EP - En * EP| ≤ e * EP := by
      rw [← sub_mul, abs_mul, abs_of_pos hP, abs_sub_comm]; exact mul_le_mul_of_nonneg_right h1 hP.le
    calc |EnP - En * EP| = |(EnP - nstar * EP) + (nstar * EP - En * EP)| := by ring_nf
      _ ≤ |EnP - nstar * EP| + |nstar * EP - En * EP| := abs_add_le _ _
      _ ≤ e * EP + e * EP := add_le_add h2 this
      _ = 2 * e * EP := by ring
  have hf : EnP / (En * EP) - 1 = (EnP - En * EP) / (En * EP) := by field_simp
  rw [hf, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have hr' : 0 < 1 - e / nstar := by rw [sub_pos, div_lt_one hn]; exact hr
  have key : 2 * e * EP ≤ 2 * (e / nstar) / (1 - e / nstar) * (En * EP) := by
    have : 2 * (e / nstar) / (1 - e / nstar) = 2 * e / (nstar - e) := by
      field_simp
    rw [this, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hEn (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg he hP.le))]
  linarith

/-- **Stretch result: how memoryless the race must be.** In Stage 8's setting, if the type coins
fail by at most `ε` per pair (`|E[Z s | 𝒢 s]| ≤ ε·P s`), the merge cap holds (`0 ≤ β·P ≤ 1`), the
start is stationary, and `r = ε/(β·n*) = 3ε/θ² < 1`, then the merge factor obeys
`|f − 1| ≤ 2r/(1 − r)`. For `r ≤ 1/2` this is `|f − 1| ≤ 4r = 12·ε/θ²`. *New to us.* -/
theorem merge_factor_robust {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ s, 𝒢 s ≤ mΩ) {𝒲 : MeasurableSpace Ω} (h𝒲 : 𝒲 ≤ mΩ)
    {β θ ε : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε) (hθ : θ ≠ 0) {P H n : ℕ → Ω → ℝ}
    (hPm : ∀ s i, s ≤ i → StronglyMeasurable[𝒢 s] (P i))
    (hPW : ∀ t, StronglyMeasurable[𝒲] (P t))
    (hcap : ∀ i ω, 0 ≤ β * P i ω ∧ β * P i ω ≤ 1)
    (hrec : ∀ t, μ[n (t + 1) | 𝒲] =ᵐ[μ] fun ω => (1 - β * P t ω) * μ[n t | 𝒲] ω + H t ω / 3)
    (hstart : μ[n 0 | 𝒲] =ᵐ[μ] fun _ => θ ^ 2 / (3 * β))
    (hZb : ∀ s, ∀ᵐ ω ∂μ, |μ[fun ω => (H s ω - θ ^ 2 * P s ω) / 3 | 𝒢 s] ω| ≤ ε * P s ω)
    (hZi : ∀ s, Integrable (fun ω => (H s ω - θ ^ 2 * P s ω) / 3) μ)
    (t : ℕ) (hnt : Integrable (n t) μ) (hPpos : 0 < ∫ ω, P t ω ∂μ)
    (hr : ε / (β * (θ ^ 2 / (3 * β))) < 1) :
    |(∫ ω, n t ω * P t ω ∂μ) / ((∫ ω, n t ω ∂μ) * ∫ ω, P t ω ∂μ) - 1| ≤
      2 * (ε / (β * (θ ^ 2 / (3 * β)))) / (1 - ε / (β * (θ ^ 2 / (3 * β)))) := by
  have hP0 : ∀ ω, 0 ≤ P t ω := fun ω => by
    have := hcap t ω
    by_contra hneg; push Not at hneg; nlinarith
  have hPle : ∀ ω, P t ω ≤ 1 / β := fun ω => by
    rw [le_div_iff₀ hβ]; linarith [(hcap t ω).2]
  have hPbd : ∀ᵐ ω ∂μ, ‖P t ω‖ ≤ 1 / β := Eventually.of_forall (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hP0 ω)]; exact hPle ω)
  have hPn : Integrable (fun ω => P t ω * n t ω) μ :=
    hnt.bdd_mul ((hPW t).mono h𝒲).aestronglyMeasurable hPbd
  have hn1 := approx_coins_bound (Y := fun _ => (1 : ℝ)) (K := 1) h𝒢 h𝒲 hβ hε hPm hcap hrec hstart
    hZb hZi t hnt (fun _ => zero_le_one) (fun _ => le_rfl) stronglyMeasurable_const
    (fun _ _ => stronglyMeasurable_const) (by simpa using hnt)
  have hn2 := approx_coins_bound (Y := P t) (K := 1 / β) h𝒢 h𝒲 hβ hε hPm hcap hrec hstart
    hZb hZi t hnt hP0 hPle (hPW t) (fun s hs => hPm s t hs) hPn
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at hn1
  have hnstar : 0 < θ ^ 2 / (3 * β) := by positivity
  have he : 0 ≤ ε / β := div_nonneg hε hβ.le
  have hr' : ε / β < θ ^ 2 / (3 * β) := by
    have hpos : 0 < β * (θ ^ 2 / (3 * β)) := mul_pos hβ hnstar
    rw [div_lt_one hpos] at hr
    rw [div_lt_iff₀ hβ]; linarith
  have hcomm : ∫ ω, n t ω * P t ω ∂μ = ∫ ω, P t ω * n t ω ∂μ := by
    congr 1; funext ω; ring
  have hrr : ε / (β * (θ ^ 2 / (3 * β))) = ε / β / (θ ^ 2 / (3 * β)) := by
    rw [div_div]
  rw [hrr, hcomm]
  refine ruler_factor_bound hnstar hPpos he hr' hn1 ?_
  rw [mul_comm (ε / β)]
  exact hn2.trans (by rw [mul_comm])

end Robust

end

end TopDown.Quantum.BornRace
