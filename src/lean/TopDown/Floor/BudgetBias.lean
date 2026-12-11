import TopDown.Quantum.RaceSteering
import TopDown.Floor.HorizonCoin

/-!
# The budget bias as a theorem (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-062
**Shows:**
- Formalises top-down statements including perm_two_trans, Exchangeable.integral_comp, Exchangeable.exch2, Exchangeable.comp, card_erase_real, one_lt_card_of_ne.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

noncomputable section

namespace TopDown.Floor.BudgetBias
open TopDown.Quantum.RaceExists TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.Defs TopDown.Quantum.BornRace TopDown.Quantum.RaceSteering TopDown.Statics.Rule.MergeFactor TopDown.Statics.Rule.TypeBlindWalkers TopDown.Statics.Rule.PairEvents TopDown.Floor.HorizonCoin

open MeasureTheory ProbabilityTheory Finset

/-! ## 0. Exchangeability -/

section Exch

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

/-- **Second-order exchangeability.** Equal means, equal second moments, and equal pair moments for
all pairs of distinct indices. -/
structure Exch2 (μ : Measure Ω) (X : ι → Ω → ℝ) : Prop where
  mean : ∀ a b, ∫ ω, X a ω ∂μ = ∫ ω, X b ω ∂μ
  sq : ∀ a b, ∫ ω, X a ω ^ 2 ∂μ = ∫ ω, X b ω ^ 2 ∂μ
  cross : ∀ a b a' b', a ≠ b → a' ≠ b' →
    ∫ ω, X a ω * X b ω ∂μ = ∫ ω, X a' ω * X b' ω ∂μ

/-- **Exchangeability.** Permuting the indices does not change the joint law. -/
def Exchangeable {α : Type*} [MeasurableSpace α] (μ : Measure Ω) (X : ι → Ω → α) : Prop :=
  ∀ σ : Equiv.Perm ι, μ.map (fun ω a => X (σ a) ω) = μ.map (fun ω a => X a ω)

omit [Fintype ι] in
/-- Permutations are 2-transitive: any ordered pair of distinct indices can be moved to any other.
*Textbook.* -/
lemma perm_two_trans {a b a' b' : ι} (hab : a ≠ b) (hab' : a' ≠ b') :
    ∃ σ : Equiv.Perm ι, σ a' = a ∧ σ b' = b := by
  set b'' := Equiv.swap a' a b' with hb''
  have hne : b'' ≠ a := by
    intro h
    have : Equiv.swap a' a b' = Equiv.swap a' a a' := by rw [Equiv.swap_apply_left]; exact h
    exact hab' (Equiv.injective _ this).symm
  refine ⟨Equiv.swap b'' b * Equiv.swap a' a, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm hab
  · show Equiv.swap b'' b b'' = b
    exact Equiv.swap_apply_left _ _

omit [Fintype ι] [DecidableEq ι] in
lemma Exchangeable.integral_comp {μ : Measure Ω} {X : ι → Ω → ℝ} (hX : Exchangeable μ X)
    (hXm : ∀ a, Measurable (X a)) {F : (ι → ℝ) → ℝ} (hF : Measurable F) (σ : Equiv.Perm ι) :
    ∫ ω, F (fun a => X (σ a) ω) ∂μ = ∫ ω, F (fun a => X a ω) ∂μ := by
  have h1 : Measurable (fun ω a => X (σ a) ω) := measurable_pi_iff.mpr (fun a => hXm (σ a))
  have h0 : Measurable (fun ω a => X a ω) := measurable_pi_iff.mpr hXm
  calc ∫ ω, F (fun a => X (σ a) ω) ∂μ = ∫ x, F x ∂(μ.map (fun ω a => X (σ a) ω)) :=
        (integral_map h1.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ x, F x ∂(μ.map (fun ω a => X a ω)) := by rw [hX σ]
    _ = _ := integral_map h0.aemeasurable hF.aestronglyMeasurable

omit [Fintype ι] in
/-- Exchangeable real variables are second-order exchangeable. *Textbook.* -/
theorem Exchangeable.exch2 {μ : Measure Ω} {X : ι → Ω → ℝ} (hX : Exchangeable μ X)
    (hXm : ∀ a, Measurable (X a)) : Exch2 μ X where
  mean a b := by
    have := hX.integral_comp hXm (F := fun x => x b) (measurable_pi_apply b) (Equiv.swap a b)
    simpa [Equiv.swap_apply_right] using this
  sq a b := by
    have := hX.integral_comp hXm (F := fun x => x b ^ 2) ((measurable_pi_apply b).pow_const 2)
      (Equiv.swap a b)
    simpa [Equiv.swap_apply_right] using this
  cross a b a' b' hab hab' := by
    obtain ⟨σ, h1, h2⟩ := perm_two_trans hab hab'
    have := hX.integral_comp hXm (F := fun x => x a' * x b')
      ((measurable_pi_apply a').mul (measurable_pi_apply b')) σ
    simpa [h1, h2] using this

omit [Fintype ι] [DecidableEq ι] in
/-- Functions of exchangeable variables, one fixed function applied wall by wall, are exchangeable.
*Textbook.* -/
theorem Exchangeable.comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω}
    {X : ι → Ω → α} (hX : Exchangeable μ X) (hXm : ∀ a, Measurable (X a)) {g : α → β}
    (hg : Measurable g) : Exchangeable μ (fun a ω => g (X a ω)) := by
  intro σ
  have hG : Measurable (fun (x : ι → α) a => g (x a)) :=
    measurable_pi_iff.mpr (fun a => hg.comp (measurable_pi_apply a))
  have h1 : Measurable (fun ω a => X (σ a) ω) := measurable_pi_iff.mpr (fun a => hXm (σ a))
  have h0 : Measurable (fun ω a => X a ω) := measurable_pi_iff.mpr hXm
  have e1 := Measure.map_map hG h1 (μ := μ)
  have e0 := Measure.map_map hG h0 (μ := μ)
  calc μ.map (fun ω a => g (X (σ a) ω))
      = μ.map ((fun (x : ι → α) a => g (x a)) ∘ (fun ω a => X (σ a) ω)) := rfl
    _ = (μ.map (fun ω a => X (σ a) ω)).map (fun (x : ι → α) a => g (x a)) := e1.symm
    _ = (μ.map (fun ω a => X a ω)).map (fun (x : ι → α) a => g (x a)) := by rw [hX σ]
    _ = μ.map ((fun (x : ι → α) a => g (x a)) ∘ (fun ω a => X a ω)) := e0
    _ = μ.map (fun ω a => g (X a ω)) := rfl

end Exch

/-! ## 1. Goal 1: a fixed budget forces negative covariance -/

section Budget

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

lemma card_erase_real (a : ι) :
    (((univ : Finset ι).erase a).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
  rw [card_erase_of_mem (mem_univ a), card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨a⟩), Nat.cast_one]

omit [DecidableEq ι] in
lemma one_lt_card_of_ne {a b : ι} (hab : a ≠ b) : (1 : ℝ) < Fintype.card ι := by
  exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩

/-- **Goal 1 (textbook).** If the shares `s_1 … s_D` are second-order exchangeable, have finite second
moments and add up to `1` almost surely, then `cov(s_a, s_b) = −Var(s_a)/(D − 1)` for `a ≠ b`. -/
theorem cov_of_fixed_sum {μ : Measure Ω} [IsProbabilityMeasure μ] {s : ι → Ω → ℝ}
    (hX : Exch2 μ s) (hL2 : ∀ a, MemLp (s a) 2 μ) (hsum : ∀ᵐ ω ∂μ, ∑ a, s a ω = 1)
    {a b : ι} (hab : a ≠ b) :
    cov[s a, s b; μ] = -variance (s a) μ / ((Fintype.card ι : ℝ) - 1) := by
  set D : ℝ := (Fintype.card ι : ℝ)
  have hD : 0 < D - 1 := by have := one_lt_card_of_ne hab; linarith
  have hint : ∀ c, Integrable (s c) μ := fun c => (hL2 c).integrable (by norm_num)
  have hint2 : ∀ c d, Integrable (fun ω => s c ω * s d ω) μ := fun c d =>
    (hL2 c).integrable_mul (hL2 d)
  set m := ∫ ω, s a ω ∂μ
  set q := ∫ ω, s a ω ^ 2 ∂μ
  set p := ∫ ω, s a ω * s b ω ∂μ
  -- the means add up to one
  have hDm : D * m = 1 := by
    have h1 : ∫ ω, ∑ c, s c ω ∂μ = 1 := by
      rw [integral_congr_ae hsum]; simp
    rw [integral_finsetSum _ (fun c _ => hint c)] at h1
    rw [← h1, Finset.sum_congr rfl (fun c _ => hX.mean c a)]
    simp [D, m]
  -- `s_a · Σ s = s_a`
  have hrow : q + (D - 1) * p = m := by
    have h1 : ∫ ω, s a ω * ∑ c, s c ω ∂μ = m := by
      refine (integral_congr_ae ?_)
      filter_upwards [hsum] with ω hω
      rw [hω, mul_one]
    simp_rw [Finset.mul_sum] at h1
    rw [integral_finsetSum _ (fun c _ => hint2 a c),
      ← Finset.add_sum_erase _ _ (mem_univ a)] at h1
    have hsq : ∫ ω, s a ω * s a ω ∂μ = q := by
      simp only [q, sq]
    have hoff : ∀ c ∈ (univ : Finset ι).erase a, ∫ ω, s a ω * s c ω ∂μ = p := fun c hc =>
      hX.cross a c a b (Finset.ne_of_mem_erase hc).symm hab
    rw [hsq, Finset.sum_congr rfl hoff, Finset.sum_const, nsmul_eq_mul, card_erase_real] at h1
    rw [← h1]
  have hcov : cov[s a, s b; μ] = p - m * m := by
    rw [covariance_eq_sub (hL2 a) (hL2 b), hX.mean b a]
    rfl
  have hvar : variance (s a) μ = q - m ^ 2 := by
    rw [variance_eq_sub (hL2 a)]
    rfl
  rw [hcov, hvar, eq_div_iff hD.ne']
  linear_combination hrow - m * hDm

end Budget

/-! ## 2–4. Goals 2–4: exchangeable coins -/

section Coins

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]


/-- The number of hot walls, `K = Σ_a c_a`. -/
def hotCount (c : ι → Ω → ℝ) (ω : Ω) : ℝ := ∑ a, c a ω

/-- `K² − K` is the number of ordered pairs of distinct hot walls. -/
lemma hotCount_sq_sub (c : ι → Ω → ℝ) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1) (ω : Ω) :
    hotCount c ω ^ 2 - hotCount c ω =
      ∑ a, ∑ b ∈ (univ : Finset ι).erase a, c a ω * c b ω := by
  classical
  unfold hotCount
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.add_sum_erase _ _ (mem_univ a)]
  have : c a ω * c a ω = c a ω := by rcases hc a ω with h | h <;> simp [h]
  rw [this]; ring

section Integrals

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {c : ι → Ω → ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma coin_integrable (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1) (a : ι) :
    Integrable (c a) μ :=
  integrable_of_bdd (hcm a) 1 (fun ω => by rcases hc a ω with h | h <;> simp [h])

omit [Fintype ι] [DecidableEq ι] in
lemma coin_memLp (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1) (a : ι) :
    MemLp (c a) 2 μ :=
  MemLp.of_bound (hcm a).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun ω => by rcases hc a ω with h | h <;> simp [h]))

omit [DecidableEq ι] in
lemma hotCount_memLp (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1) :
    MemLp (hotCount c) 2 μ := by
  have : hotCount c = ∑ a, c a := by funext ω; simp only [hotCount, Finset.sum_apply]
  rw [this]
  exact memLp_finsetSum' _ (fun a _ => coin_memLp hcm hc a)

omit [Fintype ι] [DecidableEq ι] in
lemma coin_mean_mem (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1) (a : ι) :
    0 ≤ ∫ ω, c a ω ∂μ ∧ ∫ ω, c a ω ∂μ ≤ 1 := by
  constructor
  · exact integral_nonneg (fun ω => by rcases hc a ω with h | h <;> simp [h])
  · calc ∫ ω, c a ω ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
          integral_mono (coin_integrable hcm hc a) (integrable_const 1)
            (fun ω => by rcases hc a ω with h | h <;> simp [h])
      _ = 1 := by simp

/-- **Pair moments add up to `E[K²] − E[K]`** (no exchangeability needed). *Textbook.* -/
theorem sum_pair_moments (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1) :
    ∑ a, ∑ b ∈ (univ : Finset ι).erase a, ∫ ω, c a ω * c b ω ∂μ =
      ∫ ω, hotCount c ω ^ 2 ∂μ - ∫ ω, hotCount c ω ∂μ := by
  have hK := hotCount_memLp (μ := μ) hcm hc
  rw [← integral_sub hK.integrable_sq (hK.integrable (by norm_num))]
  simp_rw [hotCount_sq_sub c hc]
  have hii : ∀ a b, Integrable (fun ω => c a ω * c b ω) μ := fun a b =>
    (coin_memLp hcm hc a).integrable_mul (coin_memLp hcm hc b)
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hii a b))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact (integral_finsetSum _ (fun b _ => hii a b)).symm

omit [DecidableEq ι] in
lemma integral_hotCount (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1)
    {θ : ℝ} (hθ : ∀ a, ∫ ω, c a ω ∂μ = θ) :
    ∫ ω, hotCount c ω ∂μ = (Fintype.card ι : ℝ) * θ := by
  unfold hotCount
  rw [integral_finsetSum _ (fun a _ => coin_integrable hcm hc a)]
  simp [hθ]

/-- **Average pair deviation (no exchangeability; only equal means).** The pair moments averaged
over the `D(D − 1)` ordered pairs of distinct walls satisfy
`p̄ − θ² = (Var K − Dθ(1 − θ)) / (D(D − 1))`. *Textbook (variance of a sum).* -/
theorem avg_pair_dev (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1)
    {θ : ℝ} (hθ : ∀ a, ∫ ω, c a ω ∂μ = θ) :
    (∑ a, ∑ b ∈ (univ : Finset ι).erase a, ∫ ω, c a ω * c b ω ∂μ) -
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * θ ^ 2 =
      variance (hotCount c) μ - (Fintype.card ι : ℝ) * θ * (1 - θ) := by
  rw [sum_pair_moments hcm hc, variance_eq_sub (hotCount_memLp hcm hc)]
  have h1 : ∫ ω, (hotCount c ^ 2) ω ∂μ = ∫ ω, hotCount c ω ^ 2 ∂μ := rfl
  rw [h1, integral_hotCount hcm hc hθ]
  ring

/-- **Goal 2, exact identity (textbook).** For second-order exchangeable `0/1` coins and `a ≠ b`,
`E[c_a c_b] = (E[K²] − E[K]) / (D(D − 1))`. -/
theorem pair_moment_eq (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1)
    (hX : Exch2 μ c) {a b : ι} (hab : a ≠ b) :
    ∫ ω, c a ω * c b ω ∂μ =
      (∫ ω, hotCount c ω ^ 2 ∂μ - ∫ ω, hotCount c ω ∂μ) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  have hD := one_lt_card_of_ne hab
  rw [← sum_pair_moments hcm hc]
  have : ∀ a', ∑ b' ∈ (univ : Finset ι).erase a', ∫ ω, c a' ω * c b' ω ∂μ =
      ((Fintype.card ι : ℝ) - 1) * ∫ ω, c a ω * c b ω ∂μ := by
    intro a'
    rw [Finset.sum_congr rfl (fun b' hb' => hX.cross a' b' a b (Finset.ne_of_mem_erase hb').symm hab),
      Finset.sum_const, nsmul_eq_mul, card_erase_real]
  simp_rw [this]
  rw [Finset.sum_const, card_univ, nsmul_eq_mul, eq_div_iff (by positivity)]
  ring

/-- **Goal 2, deviation form.** With `θ = E[c_a]`,
`E[c_a c_b] − θ² = (Var K − Dθ(1 − θ)) / (D(D − 1))`. -/
theorem pair_dev_eq (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1)
    (hX : Exch2 μ c) {θ : ℝ} (hθ : ∀ a, ∫ ω, c a ω ∂μ = θ) {a b : ι} (hab : a ≠ b) :
    ∫ ω, c a ω * c b ω ∂μ - θ ^ 2 =
      (variance (hotCount c) μ - (Fintype.card ι : ℝ) * θ * (1 - θ)) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  have hD := one_lt_card_of_ne hab
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
    have : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
    positivity
  rw [← avg_pair_dev hcm hc hθ, eq_div_iff hpos.ne']
  have : ∀ a', ∑ b' ∈ (univ : Finset ι).erase a', ∫ ω, c a' ω * c b' ω ∂μ =
      ((Fintype.card ι : ℝ) - 1) * ∫ ω, c a ω * c b ω ∂μ := by
    intro a'
    rw [Finset.sum_congr rfl (fun b' hb' => hX.cross a' b' a b (Finset.ne_of_mem_erase hb').symm hab),
      Finset.sum_const, nsmul_eq_mul, card_erase_real]
  simp_rw [this]
  rw [Finset.sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **Goal 2, the pair bias (textbook).** `ρ = (Var K − Dθ(1 − θ)) / (θ² D (D − 1))`. -/
theorem rho_eq (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1)
    (hX : Exch2 μ c) {θ : ℝ} (hθ0 : θ ≠ 0) (hθ : ∀ a, ∫ ω, c a ω ∂μ = θ) {a b : ι} (hab : a ≠ b) :
    (∫ ω, c a ω * c b ω ∂μ) / θ ^ 2 - 1 =
      (variance (hotCount c) μ - (Fintype.card ι : ℝ) * θ * (1 - θ)) /
        (θ ^ 2 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  have h := pair_dev_eq hcm hc hX hθ hab
  have hD := one_lt_card_of_ne hab
  have hD1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hD0 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0
  rw [div_sub_one hθ2, h]
  field_simp

/-- **Goal 3 (textbook, from `Var K ≥ 0`).** `E[c_a c_b] − θ² ≥ −θ(1 − θ)/(D − 1)`. -/
theorem pair_dev_lower (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1)
    (hX : Exch2 μ c) {θ : ℝ} (hθ : ∀ a, ∫ ω, c a ω ∂μ = θ) {a b : ι} (hab : a ≠ b) :
    -(θ * (1 - θ) / ((Fintype.card ι : ℝ) - 1)) ≤ ∫ ω, c a ω * c b ω ∂μ - θ ^ 2 := by
  rw [pair_dev_eq hcm hc hX hθ hab]
  have hD := one_lt_card_of_ne hab
  have hD1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hV := variance_nonneg (hotCount c) μ
  rw [show -(θ * (1 - θ) / ((Fintype.card ι : ℝ) - 1)) =
      (0 - (Fintype.card ι : ℝ) * θ * (1 - θ)) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) by field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Goal 3, pair-bias form (textbook).** `ρ ≥ −(1 − θ)/(θ(D − 1))`, no other assumption. -/
theorem rho_lower (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1)
    (hX : Exch2 μ c) {θ : ℝ} (hθ0 : 0 < θ) (hθ : ∀ a, ∫ ω, c a ω ∂μ = θ) {a b : ι} (hab : a ≠ b) :
    -((1 - θ) / (θ * ((Fintype.card ι : ℝ) - 1))) ≤ (∫ ω, c a ω * c b ω ∂μ) / θ ^ 2 - 1 := by
  have h := pair_dev_lower hcm hc hX hθ hab
  have hD := one_lt_card_of_ne hab
  have hD1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  rw [div_sub_one (by positivity), le_div_iff₀ (by positivity)]
  have : -((1 - θ) / (θ * ((Fintype.card ι : ℝ) - 1))) * θ ^ 2 =
      -(θ * (1 - θ) / ((Fintype.card ι : ℝ) - 1)) := by field_simp
  linarith

/-- **Goal 4, upper side (textbook algebra).** If `Var K ≤ C · Dθ(1 − θ)`, then
`E[c_a c_b] − θ² ≤ (C − 1)·θ(1 − θ)/(D − 1)`. -/
theorem pair_dev_upper (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1)
    (hX : Exch2 μ c) {θ C : ℝ} (hθ : ∀ a, ∫ ω, c a ω ∂μ = θ)
    (hvar : variance (hotCount c) μ ≤ C * ((Fintype.card ι : ℝ) * θ * (1 - θ)))
    {a b : ι} (hab : a ≠ b) :
    ∫ ω, c a ω * c b ω ∂μ - θ ^ 2 ≤ (C - 1) * (θ * (1 - θ) / ((Fintype.card ι : ℝ) - 1)) := by
  rw [pair_dev_eq hcm hc hX hθ hab]
  have hD := one_lt_card_of_ne hab
  have hD1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  rw [show (C - 1) * (θ * (1 - θ) / ((Fintype.card ι : ℝ) - 1)) =
      (C * ((Fintype.card ι : ℝ) * θ * (1 - θ)) - (Fintype.card ι : ℝ) * θ * (1 - θ)) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Two-sided bound from `−t ≤ x ≤ (C − 1)t`. -/
lemma abs_le_max_of_bounds {x t C : ℝ} (ht : 0 ≤ t) (hlo : -t ≤ x) (hhi : x ≤ (C - 1) * t) :
    |x| ≤ max 1 (C - 1) * t := by
  rw [abs_le]
  constructor
  · have : t ≤ max 1 (C - 1) * t := le_mul_of_one_le_left ht (le_max_left _ _)
    linarith
  · exact hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)

/-- **Goal 4 (new to us in this form).** If `Var K ≤ C · Dθ(1 − θ)`, then
`|E[c_a c_b] − θ²| ≤ max(1, C − 1) · θ(1 − θ)/(D − 1)`. The lower side needs no hypothesis. -/
theorem abs_pair_dev_le (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1)
    (hX : Exch2 μ c) {θ C : ℝ} (hθ : ∀ a, ∫ ω, c a ω ∂μ = θ)
    (hvar : variance (hotCount c) μ ≤ C * ((Fintype.card ι : ℝ) * θ * (1 - θ)))
    {a b : ι} (hab : a ≠ b) :
    |∫ ω, c a ω * c b ω ∂μ - θ ^ 2| ≤
      max 1 (C - 1) * (θ * (1 - θ) / ((Fintype.card ι : ℝ) - 1)) := by
  have hD := one_lt_card_of_ne hab
  have hD1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hθ01 := coin_mean_mem (μ := μ) hcm hc a
  rw [hθ a] at hθ01
  have ht : 0 ≤ θ * (1 - θ) / ((Fintype.card ι : ℝ) - 1) := by
    apply div_nonneg _ hD1.le; nlinarith [hθ01.1, hθ01.2]
  exact abs_le_max_of_bounds ht (pair_dev_lower hcm hc hX hθ hab)
    (pair_dev_upper hcm hc hX hθ hvar hab)

/-- **Goal 4, pair-bias form.** `|ρ| ≤ max(1, C − 1) · (1 − θ)/(θ(D − 1))`. Since `max(1, C − 1) ≤
max(1, |C − 1|)`, this is at least as strong as the form in the brief. -/
theorem abs_rho_le (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1)
    (hX : Exch2 μ c) {θ C : ℝ} (hθ0 : 0 < θ) (hθ : ∀ a, ∫ ω, c a ω ∂μ = θ)
    (hvar : variance (hotCount c) μ ≤ C * ((Fintype.card ι : ℝ) * θ * (1 - θ)))
    {a b : ι} (hab : a ≠ b) :
    |(∫ ω, c a ω * c b ω ∂μ) / θ ^ 2 - 1| ≤
      max 1 (C - 1) * ((1 - θ) / (θ * ((Fintype.card ι : ℝ) - 1))) := by
  have h := abs_pair_dev_le hcm hc hX hθ hvar hab
  have hD := one_lt_card_of_ne hab
  have hD1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hθ2 : (0 : ℝ) < θ ^ 2 := by positivity
  rw [div_sub_one hθ2.ne', abs_div, abs_of_pos hθ2, div_le_iff₀ hθ2]
  have : max 1 (C - 1) * ((1 - θ) / (θ * ((Fintype.card ι : ℝ) - 1))) * θ ^ 2 =
      max 1 (C - 1) * (θ * (1 - θ) / ((Fintype.card ι : ℝ) - 1)) := by
    field_simp
  linarith

end Integrals

end Coins

/-! ## 5. Goal 5: coins from shares -/

section FromShares

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- **Goal 5 (textbook).** If the shares are exchangeable and every wall's coin is the same
measurable function `g` of its own share, the coins are (second-order) exchangeable. -/
theorem coins_exch2 {μ : Measure Ω} {s : ι → Ω → ℝ} (hs : Exchangeable μ s)
    (hsm : ∀ a, Measurable (s a)) {g : ℝ → Bool} (hg : Measurable g) :
    Exch2 μ (fun a ω => boolCoin (g (s a ω))) :=
  (hs.comp hsm (measurable_boolCoin.comp hg)).exch2
    (fun a => (measurable_boolCoin.comp hg).comp (hsm a))

omit [Fintype ι] in
lemma boolCoin_01 (b : Bool) : boolCoin b = 0 ∨ boolCoin b = 1 := by
  cases b <;> simp [boolCoin]

/-- **Goal 5, the budget pair bias.** Exchangeable shares, coins `c_a = g(s_a)`. If
`Var K ≤ C · Dθ(1 − θ)`, then `|E[c_a c_b] − θ²| ≤ max(1, C − 1) · θ(1 − θ)/(D − 1)`.

The fixed budget `Σ s_a = 1` is not a hypothesis here: it enters only through `Var K`, that is,
through the constant `C`. *New to us (the packaging; each step is textbook).* -/
theorem budget_pair_bias {μ : Measure Ω} [IsProbabilityMeasure μ] {s : ι → Ω → ℝ}
    (hs : Exchangeable μ s) (hsm : ∀ a, Measurable (s a)) {g : ℝ → Bool} (hg : Measurable g)
    {θ C : ℝ} (hθ : ∀ a, ∫ ω, boolCoin (g (s a ω)) ∂μ = θ)
    (hvar : variance (hotCount (fun a ω => boolCoin (g (s a ω)))) μ ≤
      C * ((Fintype.card ι : ℝ) * θ * (1 - θ)))
    {a b : ι} (hab : a ≠ b) :
    |∫ ω, boolCoin (g (s a ω)) * boolCoin (g (s b ω)) ∂μ - θ ^ 2| ≤
      max 1 (C - 1) * (θ * (1 - θ) / ((Fintype.card ι : ℝ) - 1)) :=
  abs_pair_dev_le (c := fun a ω => boolCoin (g (s a ω)))
    (fun a => (measurable_boolCoin.comp hg).comp (hsm a)) (fun _ _ => boolCoin_01 _)
    (coins_exch2 hs hsm hg) hθ hvar hab

end FromShares

/-! ## 6. Goal 6: the chain to the merge factor -/

section Chain

variable {Ω W Cell : Type*} {mΩ : MeasurableSpace Ω} [Fintype W] [DecidableEq W]
  [DecidableEq Cell]

omit [DecidableEq W] in
/-- **Independent steering turns an unconditional pair bias into the carried pair bias.** If the
information `𝒢` (positions) is independent of `𝒮` (which decides the coins), and every pair of
distinct walkers has unconditional heat moment within `δ` of `θ²`, then the conditional version
holds, as `merge_factor_pairs` needs it. *Known, our reading.* -/
theorem pair_bias_given_indep {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 𝒮 : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) (h𝒮 : 𝒮 ≤ mΩ) (hind : Indep 𝒮 𝒢 μ)
    {pos : W → Ω → Cell} {typ : W → Ω → Bool} {c : Cell} {θ δ : ℝ}
    (hpos : ∀ w, MeasurableSet[𝒢] {ω | pos w ω = c})
    (htyp : ∀ w, MeasurableSet[𝒮] {ω | typ w ω = true})
    (hdev : ∀ p ∈ (univ : Finset W).offDiag,
      |∫ ω, isHeat typ p.1 ω * isHeat typ p.2 ω ∂μ - θ ^ 2| ≤ δ) :
    ∀ p ∈ (univ : Finset W).offDiag, ∀ᵐ ω ∂μ,
      |μ[fun ω => inCell pos c p.1 ω * isHeat typ p.1 ω * (inCell pos c p.2 ω * isHeat typ p.2 ω) |
          𝒢] ω - θ ^ 2 * (inCell pos c p.1 ω * inCell pos c p.2 ω)| ≤
        δ * (inCell pos c p.1 ω * inCell pos c p.2 ω) := by
  intro p hp
  let a : Ω → ℝ := fun ω => inCell pos c p.1 ω * inCell pos c p.2 ω
  let h : Ω → ℝ := fun ω => isHeat typ p.1 ω * isHeat typ p.2 ω
  have hsplit : (fun ω => inCell pos c p.1 ω * isHeat typ p.1 ω *
      (inCell pos c p.2 ω * isHeat typ p.2 ω)) = a * h := by
    funext ω; simp only [a, h, Pi.mul_apply]; ring
  have ham : Measurable[𝒢] a :=
    (measurable_inCell (hpos p.1)).mul (measurable_inCell (hpos p.2))
  have hhm : Measurable[𝒮] h :=
    (measurable_isHeat (htyp p.1)).mul (measurable_isHeat (htyp p.2))
  have hhi : Integrable h μ := integrable_of_bdd (hhm.mono h𝒮 le_rfl) 1 (fun ω =>
    abs_mul_le_one (abs_isHeat_le _ _ _) (abs_isHeat_le _ _ _))
  have hahi : Integrable (a * h) μ := integrable_of_bdd
    ((ham.mono h𝒢 le_rfl).mul (hhm.mono h𝒮 le_rfl)) 1 (fun ω => by
      rw [Pi.mul_apply]
      exact abs_mul_le_one (abs_mul_le_one (abs_inCell_le _ _ _ _) (abs_inCell_le _ _ _ _))
        (abs_mul_le_one (abs_isHeat_le _ _ _) (abs_isHeat_le _ _ _)))
  rw [hsplit]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left ham.stronglyMeasurable hahi hhi,
    condExp_indep_eq h𝒮 h𝒢 hhm.stronglyMeasurable hind] with ω e1 e2
  rw [e1, Pi.mul_apply, e2]
  have ha0 : 0 ≤ a ω := by
    simp only [a, inCell]; split_ifs <;> norm_num
  have : a ω * ∫ x, h x ∂μ - θ ^ 2 * a ω = (∫ x, h x ∂μ - θ ^ 2) * a ω := by ring
  show |a ω * ∫ x, h x ∂μ - θ ^ 2 * a ω| ≤ δ * a ω
  rw [this, abs_mul, abs_of_nonneg ha0]
  exact mul_le_mul_of_nonneg_right (hdev p hp) ha0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma comap_vec_le {X : ι → Ω → ℝ} (h : ∀ a, Measurable[mΩ] (X a)) :
    MeasurableSpace.comap (fun ω a => X a ω) MeasurableSpace.pi ≤ mΩ :=
  (measurable_pi_iff.mpr h).comap_le

/-- The budget bound's `r = δ/θ²`: `R = max(1, C − 1) · (1 − θ)/(θ(D − 1))`. -/
def budgetR (θ C D : ℝ) : ℝ := max 1 (C - 1) * ((1 - θ) / (θ * (D - 1)))

omit [DecidableEq W] in
/-- **Goal 6, abstract form.** Stage 8's merge factor with the budget pair bias. At every step `s`:
the walls' shares `sh s` are exchangeable, each walker reads its own wall (`ν` injective) through one
coin function `g`, the positions information `𝒢 s` is independent of the shares, and
`Var K ≤ C · Dθ(1 − θ)`. Then
`|f − 1| ≤ 2R/(1 − R)` with `R = max(1, C − 1) · (1 − θ)/(θ(D − 1))`.
The remaining hypotheses are Stage 8's bookkeeping, as in `merge_factor_pairs`. *New to us.* -/
theorem merge_factor_budget {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ s, 𝒢 s ≤ mΩ) {𝒲 : MeasurableSpace Ω} (h𝒲 : 𝒲 ≤ mΩ)
    {sh : ℕ → ι → Ω → ℝ} (hsm : ∀ s a, Measurable[mΩ] (sh s a))
    (hind : ∀ s, Indep (MeasurableSpace.comap (fun ω a => sh s a ω) MeasurableSpace.pi) (𝒢 s) μ)
    (hex : ∀ s, Exchangeable μ (sh s))
    (ν : W → ι) (hν : Function.Injective ν) {g : ℝ → Bool} (hg : Measurable g)
    {β θ C : ℝ} (hβ : 0 < β) (hθ0 : 0 < θ)
    (hθ : ∀ s a, ∫ ω, boolCoin (g (sh s a ω)) ∂μ = θ)
    (hvar : ∀ s, variance (hotCount (fun a ω => boolCoin (g (sh s a ω)))) μ ≤
      C * ((Fintype.card ι : ℝ) * θ * (1 - θ)))
    {pos : ℕ → W → Ω → Cell} {c : Cell} {n : ℕ → Ω → ℝ}
    (hpos : ∀ s w, MeasurableSet[𝒢 s] {ω | pos s w ω = c})
    (hPm : ∀ s i, s ≤ i → StronglyMeasurable[𝒢 s] (fun ω => pairCount (pos i) c ω))
    (hPW : ∀ t, StronglyMeasurable[𝒲] (fun ω => pairCount (pos t) c ω))
    (hcap : ∀ i ω, 0 ≤ β * pairCount (pos i) c ω ∧ β * pairCount (pos i) c ω ≤ 1)
    (hrec : ∀ t, μ[n (t + 1) | 𝒲] =ᵐ[μ] fun ω =>
      (1 - β * pairCount (pos t) c ω) * μ[n t | 𝒲] ω +
        heatPairCount (pos t) (fun w ω => g (sh t (ν w) ω)) c ω / 3)
    (hstart : μ[n 0 | 𝒲] =ᵐ[μ] fun _ => θ ^ 2 / (3 * β))
    (t : ℕ) (hnt : Integrable (n t) μ) (hPpos : 0 < ∫ ω, pairCount (pos t) c ω ∂μ)
    (hR : budgetR θ C (Fintype.card ι) < 1) :
    |(∫ ω, n t ω * pairCount (pos t) c ω ∂μ) /
        ((∫ ω, n t ω ∂μ) * ∫ ω, pairCount (pos t) c ω ∂μ) - 1| ≤
      2 * budgetR θ C (Fintype.card ι) / (1 - budgetR θ C (Fintype.card ι)) := by
  set D : ℝ := (Fintype.card ι : ℝ)
  let typ : ℕ → W → Ω → Bool := fun s w ω => g (sh s (ν w) ω)
  -- there is a pair of walkers, hence two walls
  have hpair_ex : ((univ : Finset W).offDiag).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : (fun ω => pairCount (pos t) c ω) = fun _ => 0 := by
      funext ω; simp [pairCount, hne]
    rw [this] at hPpos; simp at hPpos
  obtain ⟨p₀, hp₀⟩ := hpair_ex
  have hp₀' := Finset.mem_offDiag.mp hp₀
  have hD : 1 < D := one_lt_card_of_ne (hν.ne hp₀'.2.2)
  have hD1 : (0 : ℝ) < D - 1 := by linarith
  -- θ ≤ 1
  have hθ1 : θ ≤ 1 := by
    have := coin_mean_mem (μ := μ) (c := fun a ω => boolCoin (g (sh 0 a ω)))
      (fun a => (measurable_boolCoin.comp hg).comp (hsm 0 a)) (fun _ _ => boolCoin_01 _) (ν p₀.1)
    rw [hθ 0] at this; exact this.2
  set δ := max 1 (C - 1) * (θ * (1 - θ) / (D - 1))
  have hδ : 0 ≤ δ := by
    apply mul_nonneg (le_trans zero_le_one (le_max_left _ _))
    apply div_nonneg _ hD1.le; nlinarith
  have hratio : δ / θ ^ 2 = budgetR θ C D := by
    simp only [δ, budgetR]; field_simp
  have h𝒮 : ∀ s, MeasurableSpace.comap (fun ω a => sh s a ω) MeasurableSpace.pi ≤ mΩ := fun s =>
    comap_vec_le (hsm s)
  have htyp𝒮 : ∀ s w, MeasurableSet[MeasurableSpace.comap (fun ω a => sh s a ω)
      MeasurableSpace.pi] {ω | typ s w ω = true} := fun s w =>
    ⟨{x | g (x (ν w)) = true}, (hg.comp (measurable_pi_apply (ν w))) (measurableSet_singleton true),
      rfl⟩
  have hpair : ∀ s, ∀ p ∈ (univ : Finset W).offDiag, ∀ᵐ ω ∂μ,
      |μ[fun ω => inCell (pos s) c p.1 ω * isHeat (typ s) p.1 ω *
          (inCell (pos s) c p.2 ω * isHeat (typ s) p.2 ω) | 𝒢 s] ω -
        θ ^ 2 * (inCell (pos s) c p.1 ω * inCell (pos s) c p.2 ω)| ≤
        δ * (inCell (pos s) c p.1 ω * inCell (pos s) c p.2 ω) := by
    intro s
    refine pair_bias_given_indep (h𝒢 s) (h𝒮 s) (hind s) (hpos s) (htyp𝒮 s) ?_
    intro p hp
    have hp' := Finset.mem_offDiag.mp hp
    exact budget_pair_bias (hex s) (hsm s) hg (hθ s) (hvar s) (hν.ne hp'.2.2)
  have htyp : ∀ s w, MeasurableSet[mΩ] {ω | typ s w ω = true} := fun s w =>
    h𝒮 s _ (htyp𝒮 s w)
  have hZi : ∀ s, Integrable (fun ω =>
      (heatPairCount (pos s) (typ s) c ω - θ ^ 2 * pairCount (pos s) c ω) / 3) μ := by
    intro s
    have hpm : ∀ w, MeasurableSet[mΩ] {ω | pos s w ω = c} := fun w => h𝒢 s _ (hpos s w)
    refine ((integrable_of_bdd (measurable_heatPairCount hpm (htyp s))
      ((Fintype.card W : ℝ) ^ 2) (abs_heatPairCount_le _ _ c)).sub
      ((integrable_of_bdd (measurable_pairCount hpm) ((Fintype.card W : ℝ) ^ 2)
        (abs_pairCount_le _ c)).const_mul (θ ^ 2))).div_const 3
  have h := merge_factor_pairs (typ := typ) h𝒢 h𝒲 hβ hδ hθ0 hpos htyp hpair hPm hPW hcap hrec
    hstart hZi t hnt hPpos (by rw [hratio]; exact hR)
  rw [hratio] at h
  exact h

/-- For `R ≤ 1/2`, `2R/(1 − R) ≤ 4R`: the merge-factor error is `O(1/D)`. -/
lemma two_r_div_le {R : ℝ} (h0 : 0 ≤ R) (h : R ≤ 1 / 2) : 2 * R / (1 - R) ≤ 4 * R := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Chain

/-! ## 6'. Goal 6 in so(n): sign steering plus the budget -/

section SoNChain

variable {n k : ℕ}

set_option warn.classDefReducibility false

attribute [local instance] signTypeMS signType_msc signType_mul2

lemma measurable_wallShare {ι : Type*} (wall : ι → Fin n × Fin n) {Φ : Mat n → Mat n}
    (hΦm : Measurable Φ) (s : ℕ) (a : ι) :
    Measurable (fun M : Mat n => share (Φ^[s] M) (wall a).1 (wall a).2) :=
  (measurable_pi_apply _).comp ((measurable_pi_apply _).comp
    (measurable_share.comp (hΦm.iterate s)))

lemma comap_wallShare_le {ι : Type*} (wall : ι → Fin n × Fin n) (Φ : Mat n → Mat n) (s : ℕ) :
    MeasurableSpace.comap (fun M a => share (Φ^[s] M) (wall a).1 (wall a).2) MeasurableSpace.pi ≤
      MeasurableSpace.comap (fun M : Mat n => share (Φ^[s] M)) inferInstance := by
  have hF : Measurable (fun (x : Mat n) (a : ι) => x (wall a).1 (wall a).2) :=
    measurable_pi_iff.mpr (fun a => (measurable_pi_apply _).comp (measurable_pi_apply _))
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨_, hF hB, rfl⟩

/-- **Goal 6, end theorem (new to us).** Sign-steered walkers on the so(n) Euler top (run 908), coins
from the walls' shares through one function `g`, walls exchangeable at every step, and
`Var K ≤ C · Dθ(1 − θ)`. Then Stage 8's merge factor satisfies
`|f − 1| ≤ 2R/(1 − R)`, `R = max(1, C − 1) · (1 − θ)/(θ(D − 1))`, which is `O(1/D)`
(`≤ 4R` once `R ≤ 1/2`, `two_r_div_le`).

The walls are any index set `ι` with a map `wall : ι → Fin n × Fin n` to matrix entries; walker `w`
reads wall `ν w`. Hypotheses: `hinv`, `hΦm`, `hΦ`, `hsurj`, `hnz` are run 908's (reflection-invariant
law, equivariant step, independent steering bits, nonzero walls); `hex`, `hθ`, `hvar` are the budget
hypotheses of this run; the rest is Stage 8's bookkeeping. -/
theorem sign_steered_merge_factor {μ : Measure (Mat n)} [IsProbabilityMeasure μ]
    (hinv : ∀ d, MeasurePreserving (refl d) μ μ) {Φ : Mat n → Mat n} (hΦm : Measurable Φ)
    (hΦ : ∀ d M, Φ (refl d M) = refl d (Φ M)) (tS : Fin k → ℕ)
    (S : Fin k → Finset (Fin n × Fin n))
    (hsurj : ∀ u : Fin k → ZMod 2, ∃ d, ∀ i, flipPar d (S i) = u i)
    (hnz : μ {M | ∃ i, steer Φ tS S M i = 0} = 0)
    {ι W Cell : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [DecidableEq Cell]
    (wall : ι → Fin n × Fin n) (ν : W → ι) (hν : Function.Injective ν)
    {g : ℝ → Bool} (hg : Measurable g) (Pos : ℕ → W → (Fin k → SignType) → Cell) (c : Cell)
    {β θ C : ℝ} (hβ : 0 < β) (hθ0 : 0 < θ)
    (hex : ∀ s, Exchangeable μ (fun a M => share (Φ^[s] M) (wall a).1 (wall a).2))
    (hθ : ∀ s a, ∫ M, boolCoin (g (share (Φ^[s] M) (wall a).1 (wall a).2)) ∂μ = θ)
    (hvar : ∀ s, variance (hotCount (fun a M => boolCoin (g (share (Φ^[s] M) (wall a).1
      (wall a).2)))) μ ≤ C * ((Fintype.card ι : ℝ) * θ * (1 - θ)))
    {𝒲 : MeasurableSpace (Mat n)} (h𝒲 : 𝒲 ≤ MeasurableSpace.pi) {N : ℕ → Mat n → ℝ}
    (hPW : ∀ t, StronglyMeasurable[𝒲]
      (fun M => pairCount (fun w M => Pos t w (steer Φ tS S M)) c M))
    (hcap : ∀ i M, 0 ≤ β * pairCount (fun w M => Pos i w (steer Φ tS S M)) c M ∧
      β * pairCount (fun w M => Pos i w (steer Φ tS S M)) c M ≤ 1)
    (hrec : ∀ t, μ[N (t + 1) | 𝒲] =ᵐ[μ] fun M =>
      (1 - β * pairCount (fun w M => Pos t w (steer Φ tS S M)) c M) * μ[N t | 𝒲] M +
        heatPairCount (fun w M => Pos t w (steer Φ tS S M))
          (fun w M => g (share (Φ^[t] M) (wall (ν w)).1 (wall (ν w)).2)) c M / 3)
    (hstart : μ[N 0 | 𝒲] =ᵐ[μ] fun _ => θ ^ 2 / (3 * β))
    (t : ℕ) (hnt : Integrable (N t) μ)
    (hPpos : 0 < ∫ M, pairCount (fun w M => Pos t w (steer Φ tS S M)) c M ∂μ)
    (hR : budgetR θ C (Fintype.card ι) < 1) :
    |(∫ M, N t M * pairCount (fun w M => Pos t w (steer Φ tS S M)) c M ∂μ) /
        ((∫ M, N t M ∂μ) * ∫ M, pairCount (fun w M => Pos t w (steer Φ tS S M)) c M ∂μ) - 1| ≤
      2 * budgetR θ C (Fintype.card ι) / (1 - budgetR θ C (Fintype.card ι)) := by
  have hGm := measurable_steer hΦm tS S
  have h𝒢 : MeasurableSpace.comap (steer Φ tS S) ⊤ ≤ (MeasurableSpace.pi : MeasurableSpace (Mat n)) := by
    rintro _ ⟨A', -, rfl⟩
    exact hGm (Set.toFinite A').measurableSet
  have hsm : ∀ s a, Measurable[MeasurableSpace.pi]
      (fun M : Mat n => share (Φ^[s] M) (wall a).1 (wall a).2) :=
    fun s a => measurable_wallShare wall hΦm s a
  have hind : ∀ s, Indep (MeasurableSpace.comap
      (fun M a => share (Φ^[s] M) (wall a).1 (wall a).2) MeasurableSpace.pi)
      (MeasurableSpace.comap (steer Φ tS S) ⊤) μ := fun s =>
    indep_of_indep_of_le_left (steer_indep_shares hinv hΦm hΦ tS S hsurj hnz s)
      (comap_wallShare_le wall Φ s)
  have hpos : ∀ s w, MeasurableSet[MeasurableSpace.comap (steer Φ tS S) ⊤]
      {M | Pos s w (steer Φ tS S M) = c} := fun s w =>
    ⟨{v | Pos s w v = c}, MeasurableSpace.measurableSet_top, rfl⟩
  have hPm : ∀ s i, s ≤ i → StronglyMeasurable[MeasurableSpace.comap (steer Φ tS S) ⊤]
      (fun M => pairCount (fun w M => Pos i w (steer Φ tS S M)) c M) := by
    intro s i _
    have : Measurable[MeasurableSpace.comap (steer Φ tS S) ⊤]
        (fun M => pairCount (fun w M => Pos i w (steer Φ tS S M)) c M) :=
      measurable_pairCount (fun w => hpos i w)
    exact this.stronglyMeasurable
  exact merge_factor_budget (𝒢 := fun _ => MeasurableSpace.comap (steer Φ tS S) ⊤)
    (pos := fun s w M => Pos s w (steer Φ tS S M)) (fun _ => h𝒢) h𝒲 hsm hind hex ν hν hg hβ hθ0
    hθ hvar hpos hPm hPW hcap hrec hstart t hnt hPpos hR

end SoNChain

/-! ## 7. Stretch: where exchangeability could come from -/

section Symmetry

variable {Ω ι G : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- **Full symmetry ⇒ exchangeable shares.** Law-preserving maps `T g` of the world that permute the
walls (`s a ∘ T g = s (π g a)`) and realize every permutation of the walls make the shares
exchangeable. *Textbook.* -/
theorem exchangeable_of_symmetry {μ : Measure Ω} {s : ι → Ω → ℝ} (hsm : ∀ a, Measurable (s a))
    (T : G → Ω → Ω) (hT : ∀ g, MeasurePreserving (T g) μ μ) (π : G → ι → ι)
    (hequiv : ∀ g a ω, s a (T g ω) = s (π g a) ω)
    (hall : ∀ σ : Equiv.Perm ι, ∃ g, ∀ a, π g a = σ a) : Exchangeable μ s := by
  intro σ
  obtain ⟨g, hg⟩ := hall σ
  have h0 : Measurable (fun ω a => s a ω) := measurable_pi_iff.mpr hsm
  have : (fun ω a => s (σ a) ω) = (fun ω a => s a ω) ∘ T g := by
    funext ω a; simp [hequiv, hg]
  rw [this, ← Measure.map_map h0 (hT g).measurable, (hT g).map_eq]

omit [Fintype ι] [DecidableEq ι] in
/-- **The weakest symmetry the moment bounds need.** If the law-preserving maps act on the walls
transitively (`htrans`) and transitively on unordered pairs of distinct walls (`h2`,
"2-homogeneous"), then any fixed function of the shares, wall by wall, is second-order
exchangeable. *Known, our reading.* -/
theorem exch2_of_symmetry {μ : Measure Ω} {s : ι → Ω → ℝ} (hsm : ∀ a, Measurable (s a))
    (T : G → Ω → Ω) (hT : ∀ g, MeasurePreserving (T g) μ μ) (π : G → ι → ι)
    (hequiv : ∀ g a ω, s a (T g ω) = s (π g a) ω)
    (htrans : ∀ a b, ∃ g, π g a = b)
    (h2 : ∀ a b a' b', a ≠ b → a' ≠ b' →
      ∃ g, (π g a' = a ∧ π g b' = b) ∨ (π g a' = b ∧ π g b' = a))
    {F : ℝ → ℝ} (hF : Measurable F) : Exch2 μ (fun a ω => F (s a ω)) := by
  have key : ∀ g (H : Ω → ℝ), Measurable H → ∫ ω, H (T g ω) ∂μ = ∫ ω, H ω ∂μ := by
    intro g H hH
    rw [← integral_map (hT g).measurable.aemeasurable hH.aestronglyMeasurable, (hT g).map_eq]
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b a' b' hab hab' => ?_⟩
  · obtain ⟨g, hg⟩ := htrans b a
    have := key g (fun ω => F (s b ω)) (hF.comp (hsm b))
    simp only [hequiv, hg] at this
    exact this
  · obtain ⟨g, hg⟩ := htrans b a
    have := key g (fun ω => F (s b ω) ^ 2) ((hF.comp (hsm b)).pow_const 2)
    simp only [hequiv, hg] at this
    exact this
  · obtain ⟨g, hg | hg⟩ := h2 a b a' b' hab hab'
    · have := key g (fun ω => F (s a' ω) * F (s b' ω))
        ((hF.comp (hsm a')).mul (hF.comp (hsm b')))
      simp only [hequiv, hg.1, hg.2] at this
      exact this
    · have := key g (fun ω => F (s a' ω) * F (s b' ω))
        ((hF.comp (hsm a')).mul (hF.comp (hsm b')))
      simp only [hequiv, hg.1, hg.2] at this
      rw [← this]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun ω => mul_comm _ _))

end Symmetry

section Approx

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {c : ι → Ω → ℝ}

/-- **Approximate exchangeability (new to us).** No exchangeability: only equal heat chances `θ`
(any law-preserving symmetry transitive on the walls gives this) and pair moments that differ by
at most `η` between any two pairs of distinct walls. With `Var K ≤ C · Dθ(1 − θ)`,
`|E[c_a c_b] − θ²| ≤ max(1, C − 1) · θ(1 − θ)/(D − 1) + η`.
So an `O(1/D)` spread `η` keeps the whole bound `O(1/D)`; `η = 0` is the exchangeable case. -/
theorem abs_pair_dev_le_approx (hcm : ∀ a, Measurable (c a)) (hc : ∀ a ω, c a ω = 0 ∨ c a ω = 1)
    {θ C η : ℝ} (hθ : ∀ a, ∫ ω, c a ω ∂μ = θ)
    (hη : ∀ a b a' b', a ≠ b → a' ≠ b' →
      |∫ ω, c a ω * c b ω ∂μ - ∫ ω, c a' ω * c b' ω ∂μ| ≤ η)
    (hvar : variance (hotCount c) μ ≤ C * ((Fintype.card ι : ℝ) * θ * (1 - θ)))
    {a b : ι} (hab : a ≠ b) :
    |∫ ω, c a ω * c b ω ∂μ - θ ^ 2| ≤
      max 1 (C - 1) * (θ * (1 - θ) / ((Fintype.card ι : ℝ) - 1)) + η := by
  have havg := avg_pair_dev (μ := μ) hcm hc hθ
  have hD := one_lt_card_of_ne hab
  have hθ01 := coin_mean_mem (μ := μ) hcm hc a
  rw [hθ a] at hθ01
  have hV0 := variance_nonneg (hotCount c) μ
  -- each pair moment is within `η` of the average
  have hnear : |(Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * ∫ ω, c a ω * c b ω ∂μ -
      ∑ a', ∑ b' ∈ (univ : Finset ι).erase a', ∫ ω, c a' ω * c b' ω ∂μ| ≤
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * η := by
    have hdiff : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * ∫ ω, c a ω * c b ω ∂μ -
        ∑ a', ∑ b' ∈ (univ : Finset ι).erase a', ∫ ω, c a' ω * c b' ω ∂μ =
        ∑ a', ∑ b' ∈ (univ : Finset ι).erase a',
          (∫ ω, c a ω * c b ω ∂μ - ∫ ω, c a' ω * c b' ω ∂μ) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_erase_real,
        card_univ]
      ring
    rw [hdiff]
    calc |∑ a', ∑ b' ∈ (univ : Finset ι).erase a',
          (∫ ω, c a ω * c b ω ∂μ - ∫ ω, c a' ω * c b' ω ∂μ)|
        ≤ ∑ a', |∑ b' ∈ (univ : Finset ι).erase a',
          (∫ ω, c a ω * c b ω ∂μ - ∫ ω, c a' ω * c b' ω ∂μ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a', ∑ b' ∈ (univ : Finset ι).erase a',
          |∫ ω, c a ω * c b ω ∂μ - ∫ ω, c a' ω * c b' ω ∂μ| :=
          Finset.sum_le_sum (fun a' _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a' : ι, ∑ _b' ∈ (univ : Finset ι).erase a', η :=
          Finset.sum_le_sum (fun a' _ => Finset.sum_le_sum (fun b' hb' =>
            hη a b a' b' hab (Finset.ne_of_mem_erase hb').symm))
      _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * η := by
          simp only [Finset.sum_const, nsmul_eq_mul, card_erase_real, card_univ]
          ring
  -- pure algebra from here
  generalize (Fintype.card ι : ℝ) = D at *
  generalize variance (hotCount c) μ = V at *
  generalize ∑ a', ∑ b' ∈ (univ : Finset ι).erase a', ∫ ω, c a' ω * c b' ω ∂μ = Sum at *
  generalize ∫ ω, c a ω * c b ω ∂μ = p at *
  have hD1 : 0 < D - 1 := by linarith
  have hN : 0 < D * (D - 1) := by positivity
  have ht : 0 ≤ θ * (1 - θ) / (D - 1) := div_nonneg (by nlinarith) hD1.le
  have hsplit : p - θ ^ 2 = (D * (D - 1) * p - Sum) / (D * (D - 1)) +
      (V - D * θ * (1 - θ)) / (D * (D - 1)) := by
    field_simp; linarith
  have h1 : |(D * (D - 1) * p - Sum) / (D * (D - 1))| ≤ η := by
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]; linarith
  have hlo : -(θ * (1 - θ) / (D - 1)) ≤ (V - D * θ * (1 - θ)) / (D * (D - 1)) := by
    rw [show -(θ * (1 - θ) / (D - 1)) = (0 - D * θ * (1 - θ)) / (D * (D - 1)) by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hN.le
  have hhi : (V - D * θ * (1 - θ)) / (D * (D - 1)) ≤ (C - 1) * (θ * (1 - θ) / (D - 1)) := by
    rw [show (C - 1) * (θ * (1 - θ) / (D - 1)) =
        (C * (D * θ * (1 - θ)) - D * θ * (1 - θ)) / (D * (D - 1)) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hN.le
  have h2 := abs_le_max_of_bounds ht hlo hhi
  rw [hsplit]
  calc |(D * (D - 1) * p - Sum) / (D * (D - 1)) + (V - D * θ * (1 - θ)) / (D * (D - 1))|
      ≤ |(D * (D - 1) * p - Sum) / (D * (D - 1))| + |(V - D * θ * (1 - θ)) / (D * (D - 1))| :=
        abs_add_le _ _
    _ ≤ η + max 1 (C - 1) * (θ * (1 - θ) / (D - 1)) := add_le_add h1 h2
    _ = _ := add_comm _ _

end Approx

end TopDown.Floor.BudgetBias
