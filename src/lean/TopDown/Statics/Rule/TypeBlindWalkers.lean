import TopDown.Statics.Rule.MergeFactor

/-!
# Type-blind walkers close the paper steps of Stage 8 (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-016, STA-024
**Shows:**
- Formalises top-down statements including sum_offDiag_mul, inCell_mul_self, isHeat_mul_self, pairCount_eq, heatPairCount_eq, abs_inCell_le.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Rule.TypeBlindWalkers
open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.MergeFactor TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers

open MeasureTheory Finset

noncomputable section

/-! ## 1. Counting pairs in one cell (exact, finite) -/

section Counting

variable {W ι Ω : Type*} [Fintype W] [DecidableEq W] [DecidableEq ι]

/-- `inCell pos c w ω` is `1` if walker `w` sits in cell `c`, else `0`. -/
def inCell (pos : W → Ω → ι) (c : ι) (w : W) (ω : Ω) : ℝ := if pos w ω = c then 1 else 0

/-- `isHeat typ w ω` is `1` if walker `w` is heat, `0` if it is a tick. -/
def isHeat (typ : W → Ω → Bool) (w : W) (ω : Ω) : ℝ := if typ w ω then 1 else 0

/-- `P`: the number of walker pairs in cell `c`. Sum over ordered pairs `(w, w')` of distinct
walkers (`offDiag`), halved. -/
def pairCount (pos : W → Ω → ι) (c : ι) (ω : Ω) : ℝ :=
  (∑ p ∈ (univ : Finset W).offDiag, inCell pos c p.1 ω * inCell pos c p.2 ω) / 2

/-- `H`: the number of heat–heat pairs in cell `c`. -/
def heatPairCount (pos : W → Ω → ι) (typ : W → Ω → Bool) (c : ι) (ω : Ω) : ℝ :=
  (∑ p ∈ (univ : Finset W).offDiag,
    (inCell pos c p.1 ω * isHeat typ p.1 ω) * (inCell pos c p.2 ω * isHeat typ p.2 ω)) / 2

omit [DecidableEq W] in
/-- Sum over distinct ordered pairs = square of the sum minus the diagonal. *Textbook.* -/
lemma sum_offDiag_mul (g : W → ℝ) :
    ∑ p ∈ (univ : Finset W).offDiag, g p.1 * g p.2 = (∑ w, g w) ^ 2 - ∑ w, g w * g w := by
  classical
  have h1 : ∑ p ∈ (univ : Finset W) ×ˢ univ, g p.1 * g p.2 = (∑ w, g w) ^ 2 := by
    rw [Finset.sum_product, sq, Finset.sum_mul_sum]
  have h2 : ∑ p ∈ (univ : Finset W).diag, g p.1 * g p.2 = ∑ w, g w * g w :=
    Finset.sum_diag _ (fun p => g p.1 * g p.2)
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _), h2] at h1
  linarith

omit [Fintype W] [DecidableEq W] in
lemma inCell_mul_self (pos : W → Ω → ι) (c : ι) (w : W) (ω : Ω) :
    inCell pos c w ω * inCell pos c w ω = inCell pos c w ω := by
  unfold inCell; split_ifs <;> norm_num

omit [Fintype W] [DecidableEq W] in
lemma isHeat_mul_self (typ : W → Ω → Bool) (w : W) (ω : Ω) :
    isHeat typ w ω * isHeat typ w ω = isHeat typ w ω := by
  unfold isHeat; split_ifs <;> norm_num

omit [DecidableEq W] in
/-- **`P = N(N − 1)/2`** with `N` the number of walkers in the cell: the run-205 count
`p_all = a(a−1)/2`. *Textbook.* -/
theorem pairCount_eq (pos : W → Ω → ι) (c : ι) (ω : Ω) :
    pairCount pos c ω =
      ((univ.filter fun w => pos w ω = c).card : ℝ) *
        (((univ.filter fun w => pos w ω = c).card : ℝ) - 1) / 2 := by
  have hN : ∑ w, inCell pos c w ω = ((univ.filter fun w => pos w ω = c).card : ℝ) := by
    simp [inCell, Finset.sum_boole]
  unfold pairCount
  rw [sum_offDiag_mul (fun w => inCell pos c w ω)]
  simp only [inCell_mul_self, hN]
  ring

omit [DecidableEq W] in
/-- **`H = N_h(N_h − 1)/2`** with `N_h` the number of heat walkers in the cell: the run-205 count
`p_hh = h(h−1)/2`. *Textbook.* -/
theorem heatPairCount_eq (pos : W → Ω → ι) (typ : W → Ω → Bool) (c : ι) (ω : Ω) :
    heatPairCount pos typ c ω =
      ((univ.filter fun w => pos w ω = c ∧ typ w ω = true).card : ℝ) *
        (((univ.filter fun w => pos w ω = c ∧ typ w ω = true).card : ℝ) - 1) / 2 := by
  have hN : ∑ w, inCell pos c w ω * isHeat typ w ω =
      ((univ.filter fun w => pos w ω = c ∧ typ w ω = true).card : ℝ) := by
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    unfold inCell isHeat
    by_cases h1 : pos w ω = c <;> by_cases h2 : typ w ω = true <;> simp [h1, h2]
  have hsq : ∀ w, inCell pos c w ω * isHeat typ w ω * (inCell pos c w ω * isHeat typ w ω) =
      inCell pos c w ω * isHeat typ w ω := by
    intro w
    calc inCell pos c w ω * isHeat typ w ω * (inCell pos c w ω * isHeat typ w ω)
        = (inCell pos c w ω * inCell pos c w ω) * (isHeat typ w ω * isHeat typ w ω) := by ring
      _ = _ := by rw [inCell_mul_self, isHeat_mul_self]
  unfold heatPairCount
  rw [sum_offDiag_mul (fun w => inCell pos c w ω * isHeat typ w ω)]
  simp only [hsq, hN]
  ring

omit [Fintype W] [DecidableEq W] in
lemma abs_inCell_le (pos : W → Ω → ι) (c : ι) (w : W) (ω : Ω) : |inCell pos c w ω| ≤ 1 := by
  unfold inCell; split_ifs <;> norm_num

omit [Fintype W] [DecidableEq W] in
lemma abs_isHeat_le (typ : W → Ω → Bool) (w : W) (ω : Ω) : |isHeat typ w ω| ≤ 1 := by
  unfold isHeat; split_ifs <;> norm_num

lemma abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]

omit [DecidableEq W] in
lemma abs_sum_le_card {α : Type*} {s : Finset α} {f : α → ℝ} (h : ∀ i ∈ s, |f i| ≤ 1) :
    |∑ i ∈ s, f i| ≤ s.card := by
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (1 : ℝ) := Finset.sum_le_sum h
    _ = s.card := by simp

omit [DecidableEq W] in
lemma card_offDiag_le : (((univ : Finset W).offDiag.card : ℕ) : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 := by
  rw [Finset.offDiag_card, Finset.card_univ, sq]
  exact_mod_cast Nat.sub_le _ _

omit [DecidableEq W] in
/-- Pair counts are bounded by `|W|²` (finitely many walkers). -/
lemma abs_pairCount_le (pos : W → Ω → ι) (c : ι) (ω : Ω) :
    |pairCount pos c ω| ≤ (Fintype.card W : ℝ) ^ 2 := by
  unfold pairCount
  rw [abs_div, abs_two]
  have := abs_sum_le_card (s := (univ : Finset W).offDiag)
    (f := fun p => inCell pos c p.1 ω * inCell pos c p.2 ω)
    (fun p _ => abs_mul_le_one (abs_inCell_le _ _ _ _) (abs_inCell_le _ _ _ _))
  have hc := card_offDiag_le (W := W)
  have h0 : (0 : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

omit [DecidableEq W] in
lemma abs_heatPairCount_le (pos : W → Ω → ι) (typ : W → Ω → Bool) (c : ι) (ω : Ω) :
    |heatPairCount pos typ c ω| ≤ (Fintype.card W : ℝ) ^ 2 := by
  unfold heatPairCount
  rw [abs_div, abs_two]
  have := abs_sum_le_card (s := (univ : Finset W).offDiag)
    (f := fun p => (inCell pos c p.1 ω * isHeat typ p.1 ω) * (inCell pos c p.2 ω * isHeat typ p.2 ω))
    (fun p _ => abs_mul_le_one (abs_mul_le_one (abs_inCell_le _ _ _ _) (abs_isHeat_le _ _ _))
      (abs_mul_le_one (abs_inCell_le _ _ _ _) (abs_isHeat_le _ _ _)))
  have hc := card_offDiag_le (W := W)
  have h0 : (0 : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

end Counting

/-! ## 2. The type coins and the zero conditional mean of `Z` (paper step (b)) -/

section Coins

variable {Ω W ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype W] [DecidableEq W] [DecidableEq ι]

omit [Fintype W] [DecidableEq W] in
lemma measurable_inCell {m : MeasurableSpace Ω} {pos : W → Ω → ι} {c : ι} {w : W}
    (h : MeasurableSet[m] {ω | pos w ω = c}) : Measurable[m] (inCell pos c w) := by
  have : inCell pos c w = Set.indicator {ω | pos w ω = c} (fun _ => (1 : ℝ)) := by
    funext ω; simp only [inCell, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [this]; exact measurable_const.indicator h

omit [Fintype W] [DecidableEq W] [DecidableEq ι] in
lemma measurable_isHeat {m : MeasurableSpace Ω} {typ : W → Ω → Bool} {w : W}
    (h : MeasurableSet[m] {ω | typ w ω = true}) : Measurable[m] (isHeat typ w) := by
  have : isHeat typ w = Set.indicator {ω | typ w ω = true} (fun _ => (1 : ℝ)) := by
    funext ω; simp only [isHeat, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [this]; exact measurable_const.indicator h

omit [DecidableEq W] in
lemma measurable_pairCount {m : MeasurableSpace Ω} {pos : W → Ω → ι} {c : ι}
    (h : ∀ w, MeasurableSet[m] {ω | pos w ω = c}) : Measurable[m] (pairCount pos c) := by
  classical
  show Measurable[m] fun ω =>
    (∑ p ∈ (univ : Finset W).offDiag, inCell pos c p.1 ω * inCell pos c p.2 ω) / 2
  exact (Finset.measurable_fun_sum (f := fun (p : W × W) (ω : Ω) => inCell pos c p.1 ω * inCell pos c p.2 ω) _
    (fun p _ => (measurable_inCell (h p.1)).mul (measurable_inCell (h p.2)))).div_const 2

omit [DecidableEq W] in
lemma measurable_heatPairCount {m : MeasurableSpace Ω} {pos : W → Ω → ι}
    {typ : W → Ω → Bool} {c : ι}
    (h : ∀ w, MeasurableSet[m] {ω | pos w ω = c}) (h' : ∀ w, MeasurableSet[m] {ω | typ w ω = true}) :
    Measurable[m] (heatPairCount pos typ c) := by
  classical
  show Measurable[m] fun ω => (∑ p ∈ (univ : Finset W).offDiag,
    (inCell pos c p.1 ω * isHeat typ p.1 ω) * (inCell pos c p.2 ω * isHeat typ p.2 ω)) / 2
  exact (Finset.measurable_fun_sum (f := fun (p : W × W) (ω : Ω) =>
    (inCell pos c p.1 ω * isHeat typ p.1 ω) * (inCell pos c p.2 ω * isHeat typ p.2 ω)) _
    (fun p _ => ((measurable_inCell (h p.1)).mul (measurable_isHeat (h' p.1))).mul
      ((measurable_inCell (h p.2)).mul (measurable_isHeat (h' p.2))))).div_const 2

/-- A bounded measurable function on a finite measure space is integrable. *Textbook.* -/
lemma integrable_of_bdd {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hC ω))

/-- **Type coins (model hypothesis).** Given the information `𝒢`, the walkers that sit in cell `c`
are heat independently of each other, each with probability `θ`.

Stated through product moments: for every set `A` of walkers, the conditional mean of
"every walker of `A` is in `c` and is heat" equals `θ^|A|` times "every walker of `A` is in `c`".
For 0/1 variables these product moments fix the whole joint law (inclusion–exclusion), so this is
exactly "i.i.d. Bernoulli(`θ`) types for the walkers in `c`, given `𝒢`". Only `|A| = 2` is used. -/
def TypeCoins (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (pos : W → Ω → ι) (typ : W → Ω → Bool)
    (c : ι) (θ : ℝ) : Prop :=
  ∀ A : Finset W, μ[fun ω => ∏ w ∈ A, inCell pos c w ω * isHeat typ w ω | 𝒢] =ᵐ[μ]
    fun ω => θ ^ A.card * ∏ w ∈ A, inCell pos c w ω

/-- **Paper step (b): `E[Z | 𝒢] = 0`.** If `𝒢` knows which walkers sit in cell `c`, the types are
measurable, and the type coins hold given `𝒢`, then `Z = (H − θ²·P)/3` has conditional mean zero.

Proof idea: `H = ½·Σ_{w ≠ w'} (in·heat)_w (in·heat)_{w'}`; given `𝒢` each pair term averages to
`θ²·in_w·in_{w'}`, and `½·Σ_{w ≠ w'} in_w in_{w'} = P`. *Known but our reading* (Poisson/Bernoulli
marking). -/
theorem condExp_Z_eq_zero {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) {pos : W → Ω → ι} {typ : W → Ω → Bool} {c : ι} {θ : ℝ}
    (hpos : ∀ w, MeasurableSet[𝒢] {ω | pos w ω = c})
    (htyp : ∀ w, MeasurableSet[mΩ] {ω | typ w ω = true})
    (hcoins : TypeCoins μ 𝒢 pos typ c θ) :
    μ[fun ω => (heatPairCount pos typ c ω - θ ^ 2 * pairCount pos c ω) / 3 | 𝒢] =ᵐ[μ] 0 := by
  -- measurability and bounds of the building blocks
  have haG : ∀ w, Measurable[𝒢] (inCell pos c w) := fun w => measurable_inCell (hpos w)
  have ha : ∀ w, Measurable[mΩ] (inCell pos c w) := fun w => (haG w).mono h𝒢 le_rfl
  have hh : ∀ w, Measurable[mΩ] (isHeat typ w) := fun w => measurable_isHeat (htyp w)
  -- the two pieces of one pair term
  let f1 : W × W → Ω → ℝ := fun p ω =>
    inCell pos c p.1 ω * isHeat typ p.1 ω * (inCell pos c p.2 ω * isHeat typ p.2 ω)
  let f2 : W × W → Ω → ℝ := fun p ω => θ ^ 2 * (inCell pos c p.1 ω * inCell pos c p.2 ω)
  let g : W × W → Ω → ℝ := fun p => f1 p - f2 p
  have hf1i : ∀ p, Integrable (f1 p) μ := fun p =>
    integrable_of_bdd (((ha p.1).mul (hh p.1)).mul ((ha p.2).mul (hh p.2))) 1 (fun ω =>
      abs_mul_le_one (abs_mul_le_one (abs_inCell_le _ _ _ _) (abs_isHeat_le _ _ _))
        (abs_mul_le_one (abs_inCell_le _ _ _ _) (abs_isHeat_le _ _ _)))
  have hf2G : ∀ p, StronglyMeasurable[𝒢] (f2 p) := fun p =>
    (((haG p.1).mul (haG p.2)).const_mul (θ ^ 2)).stronglyMeasurable
  have hf2i : ∀ p, Integrable (f2 p) μ := fun p =>
    (integrable_of_bdd ((ha p.1).mul (ha p.2)) 1 (fun ω =>
      abs_mul_le_one (abs_inCell_le _ _ _ _) (abs_inCell_le _ _ _ _))).const_mul (θ ^ 2)
  have hgi : ∀ p, Integrable (g p) μ := fun p => (hf1i p).sub (hf2i p)
  -- each pair term has conditional mean zero
  have hterm : ∀ p ∈ (univ : Finset W).offDiag, μ[g p | 𝒢] =ᵐ[μ] 0 := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hpair : (fun ω => ∏ w ∈ ({p.1, p.2} : Finset W), inCell pos c w ω * isHeat typ w ω) =
        f1 p := by
      funext ω; rw [Finset.prod_pair hne]
    have hcard : ({p.1, p.2} : Finset W).card = 2 := Finset.card_pair hne
    have h1 : μ[f1 p | 𝒢] =ᵐ[μ] f2 p := by
      have := hcoins {p.1, p.2}
      rw [hpair, hcard] at this
      simp only [Finset.prod_pair hne] at this
      exact this
    have h2 : μ[f2 p | 𝒢] = f2 p := condExp_of_stronglyMeasurable h𝒢 (hf2G p) (hf2i p)
    filter_upwards [condExp_sub (hf1i p) (hf2i p) 𝒢, h1] with ω e1 e2
    show μ[f1 p - f2 p | 𝒢] ω = 0
    rw [e1, Pi.sub_apply, e2, h2, sub_self]
  -- reassemble Z
  have hZ : (fun ω => (heatPairCount pos typ c ω - θ ^ 2 * pairCount pos c ω) / 3) =
      (1 / 6 : ℝ) • ∑ p ∈ (univ : Finset W).offDiag, g p := by
    funext ω
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [g, f1, f2, Pi.sub_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
      heatPairCount, pairCount]
    ring
  rw [hZ]
  have hsum := condExp_finsetSum (μ := μ) (s := (univ : Finset W).offDiag) (f := g)
    (fun p _ => hgi p) 𝒢
  have hall : ∀ᵐ ω ∂μ, ∀ p ∈ (univ : Finset W).offDiag, μ[g p | 𝒢] ω = 0 :=
    (Filter.eventually_all_finset _).2 hterm
  filter_upwards [condExp_smul (μ := μ) (1 / 6 : ℝ) (∑ p ∈ (univ : Finset W).offDiag, g p) 𝒢,
    hsum, hall] with ω e1 e2 e3
  rw [e1, Pi.smul_apply, e2, Finset.sum_apply, Finset.sum_eq_zero e3, smul_zero, Pi.zero_apply]

end Coins

/-! ## 3. Coin averages give the node recursion (paper step (a)) -/

section Nodes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Paper step (a): the recursion for the mean node count.** One axis of one cell. The node
count moves by splits `S t` and merges `M t`: `n (t+1) = n t + S t − M t` (node floor and merge cap
not binding). `ℱ t` is everything known before the node update at step `t` (the whole walker
system and the node history); it contains the walker information `𝒲`.
Coin averages: given `ℱ t`, each heat pair splits a node on this axis with probability `1/3`, so
`E[S t | ℱ t] = H t/3`; each pair merges a node on this axis with probability `β·n t`, so
`E[M t | ℱ t] = β·P t·n t`. Then
`E[n (t+1) | 𝒲] = (1 − β·P t)·E[n t | 𝒲] + H t/3`.
*Textbook* (tower property and pull-out). -/
theorem node_recursion {μ : Measure Ω} [IsFiniteMeasure μ] {𝒲 : MeasurableSpace Ω}
    (h𝒲 : 𝒲 ≤ mΩ) {ℱ : ℕ → MeasurableSpace Ω} (hℱ : ∀ t, ℱ t ≤ mΩ) (h𝒲ℱ : ∀ t, 𝒲 ≤ ℱ t)
    {β : ℝ} {P H n S M : ℕ → Ω → ℝ}
    (hPW : ∀ t, Measurable[𝒲] (P t)) (hHW : ∀ t, Measurable[𝒲] (H t))
    (hstep : ∀ t ω, n (t + 1) ω = n t ω + S t ω - M t ω)
    (hsplit : ∀ t, μ[S t | ℱ t] =ᵐ[μ] fun ω => H t ω / 3)
    (hmerge : ∀ t, μ[M t | ℱ t] =ᵐ[μ] fun ω => β * P t ω * n t ω)
    (hni : ∀ t, Integrable (n t) μ) (hSi : ∀ t, Integrable (S t) μ) (hMi : ∀ t, Integrable (M t) μ)
    (hHi : ∀ t, Integrable (H t) μ) (hPni : ∀ t, Integrable (fun ω => P t ω * n t ω) μ) (t : ℕ) :
    μ[n (t + 1) | 𝒲] =ᵐ[μ] fun ω => (1 - β * P t ω) * μ[n t | 𝒲] ω + H t ω / 3 := by
  have e0 : n (t + 1) = n t + S t - M t := funext (hstep t)
  rw [e0]
  -- splits: tower property, then H/3 is already known to 𝒲
  have hS : μ[S t | 𝒲] =ᵐ[μ] fun ω => H t ω / 3 := by
    refine (condExp_condExp_of_le (h𝒲ℱ t) (hℱ t) (μ := μ) (f := S t)).symm.trans ?_
    refine (condExp_congr_ae (hsplit t)).trans (Filter.EventuallyEq.of_eq ?_)
    exact condExp_of_stronglyMeasurable h𝒲 ((hHW t).div_const 3).stronglyMeasurable
      ((hHi t).div_const 3)
  -- merges: tower property, then pull the known factor β·P out
  have hM : μ[M t | 𝒲] =ᵐ[μ] (fun ω => β * P t ω) * μ[n t | 𝒲] := by
    refine (condExp_condExp_of_le (h𝒲ℱ t) (hℱ t) (μ := μ) (f := M t)).symm.trans ?_
    refine (condExp_congr_ae (hmerge t)).trans ?_
    have hfg : Integrable ((fun ω => β * P t ω) * n t) μ :=
      ((hPni t).const_mul β).congr (Filter.Eventually.of_forall (fun ω => by
        simp only [Pi.mul_apply]; ring))
    have := condExp_mul_of_stronglyMeasurable_left (m := 𝒲) (μ := μ)
      ((hPW t).const_mul β).stronglyMeasurable hfg (hni t)
    refine (condExp_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))).trans this
    simp only [Pi.mul_apply]
  filter_upwards [condExp_sub ((hni t).add (hSi t)) (hMi t) 𝒲, condExp_add (hni t) (hSi t) 𝒲,
    hS, hM] with ω e1 e2 e3 e4
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at e1 e2 e4
  rw [e1, e2, e3, e4]
  ring

end Nodes

/-! ## 4. Bounds for the memory weights (part of (c)) -/

section Bounds

variable {Ω : Type*}

/-- The memory weight `W(a,b) = Π_{a ≤ i < b} (1 − β·P i)` is bounded when `P` is. -/
lemma memW_bound {β K : ℝ} {P : ℕ → Ω → ℝ} (hP : ∀ i ω, |P i ω| ≤ K) (a b : ℕ) (ω : Ω) :
    |memW β P a b ω| ≤ (1 + |β| * K) ^ (b - a) := by
  unfold memW
  rw [Finset.abs_prod]
  calc ∏ i ∈ Ico a b, |1 - β * P i ω| ≤ ∏ i ∈ Ico a b, (1 + |β| * K) := by
        refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
        have hb : |β * P i ω| ≤ |β| * K := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hP i ω) (abs_nonneg β)
        obtain ⟨l, u⟩ := abs_le.mp hb
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = (1 + |β| * K) ^ (b - a) := by rw [Finset.prod_const, Nat.card_Ico]

end Bounds

/-! ## 5. Why the type coins hold: type-blind hops (finite, exact) -/

section Markov

variable {ι : Type*}

/-- Weight of a future position path for a walker that starts in cell `x` with type `y`, summed over
all its future types. One step: hop `x → x'` with probability `Q x x'` (the **same for both types**:
type-blind), then the type becomes `y'` with probability `C x' y y'` in the new cell (conversion). -/
def futureWeight (Q : ι → ι → ℝ) (C : ι → Bool → Bool → ℝ) : ι → Bool → List ι → ℝ
  | _, _, [] => 1
  | x, y, x' :: xs => ∑ y' : Bool, Q x x' * C x' y y' * futureWeight Q C x' y' xs

/-- Weight of a position path under the hop rule alone. -/
def pathWeight (Q : ι → ι → ℝ) : ι → List ι → ℝ
  | _, [] => 1
  | x, x' :: xs => Q x x' * pathWeight Q x' xs

/-- **Type-blind hops: the future path carries no type information.** If the type update is a
probability rule (`Σ_{y'} C x y y' = 1`), the weight of any future position path is the same for a
heat walker and a tick walker: it is the hop-only weight. *Known but our reading* (Markov property
with a type-blind kernel). -/
theorem futureWeight_typeBlind (Q : ι → ι → ℝ) (C : ι → Bool → Bool → ℝ)
    (hC : ∀ x y, ∑ y' : Bool, C x y y' = 1) (xs : List ι) :
    ∀ x y, futureWeight Q C x y xs = pathWeight Q x xs := by
  induction xs with
  | nil => intro x y; rfl
  | cons x' xs ih =>
    intro x y
    simp only [futureWeight, pathWeight, ih]
    calc ∑ y' : Bool, Q x x' * C x' y y' * pathWeight Q x' xs
        = Q x x' * pathWeight Q x' xs * ∑ y' : Bool, C x' y y' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = Q x x' * pathWeight Q x' xs := by rw [hC, mul_one]

/-- **Given the present cell and the whole future path, the heat probability is the cell's.**
`ρ x y` is the probability of being in cell `x` with type `y` now. Conditioning on the future path
`xs` (with nonzero weight) leaves the heat probability at `ρ x heat / (ρ x tick + ρ x heat)`. In a
stationary state that ratio is the cell's heat fraction `θ`. *Known but our reading.* -/
theorem heat_given_future (Q : ι → ι → ℝ) (C : ι → Bool → Bool → ℝ)
    (hC : ∀ x y, ∑ y' : Bool, C x y y' = 1) (ρ : ι → Bool → ℝ) (x : ι) (xs : List ι)
    (hw : pathWeight Q x xs ≠ 0) :
    ρ x true * futureWeight Q C x true xs /
        (ρ x false * futureWeight Q C x false xs + ρ x true * futureWeight Q C x true xs) =
      ρ x true / (ρ x false + ρ x true) := by
  rw [futureWeight_typeBlind Q C hC xs x true, futureWeight_typeBlind Q C hC xs x false,
    ← add_mul, mul_div_mul_right _ _ hw]

/-- Weight of a future path when the hop rule depends on the type (`Q y x x'`), no conversion. -/
def futureWeightTyped (Q : Bool → ι → ι → ℝ) (y : Bool) : ι → List ι → ℝ
  | _, [] => 1
  | x, x' :: xs => Q y x x' * futureWeightTyped Q y x' xs

/-- **Heat at half speed breaks type blindness** (run 205's `slow-heat` control).
Two cells. A tick always hops to the other cell; a heat walker hops with probability `1/2` and
otherwise stays. A walker seen to hop next step is heat with probability `1/3`, not the prior `1/2`:
the future path informs the type, and `E[Z | future positions] = 0` fails. -/
theorem speed_bias_example :
    let Q : Bool → Bool → Bool → ℝ := fun y x x' =>
      if y then (if x = x' then 1 / 2 else 1 / 2) else (if x = x' then 0 else 1)
    (1 / 2 : ℝ) * futureWeightTyped Q true false [true] /
        ((1 / 2) * futureWeightTyped Q false false [true] +
          (1 / 2) * futureWeightTyped Q true false [true]) = 1 / 3 := by
  intro Q
  simp only [futureWeightTyped, Q]
  norm_num

end Markov

/-! ## 6. Stage 8 with the paper steps discharged -/

section Final

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The walker model (hypotheses).** `W` is a finite set of walkers.
* `pos i w ω : Option ι` — the cell of walker `w` at step `i` (`none` = outside, in the reservoir).
* `typ i w ω : Bool` — `true` if walker `w` is heat at step `i`, `false` if it is a tick.
* `𝒢 s` — information from walker positions at steps `≥ s` (present and future).
* `𝒲` — the whole walker system (all positions and types at all steps).
* `c` — the cell under study; `θ` — its heat probability. -/
structure TypeBlindWalkers {W ι : Type*} [Fintype W] [DecidableEq W] [DecidableEq ι]
    (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω) (𝒲 : MeasurableSpace Ω)
    (pos : ℕ → W → Ω → Option ι) (typ : ℕ → W → Ω → Bool) (c : Option ι) (θ : ℝ) : Prop where
  /-- `𝒢 s` is information about the system. -/
  future_le : ∀ s, 𝒢 s ≤ mΩ
  /-- `𝒲` is information about the system. -/
  walkers_le : 𝒲 ≤ mΩ
  /-- `𝒢 s` knows, for every step `i ≥ s`, which walkers are in the cell. -/
  future_sees_pos : ∀ s i w, s ≤ i → MeasurableSet[𝒢 s] {ω | pos i w ω = c}
  /-- The walker system knows every position. -/
  walkers_sees_pos : ∀ i w, MeasurableSet[𝒲] {ω | pos i w ω = c}
  /-- The walker system knows every type. -/
  walkers_sees_typ : ∀ i w, MeasurableSet[𝒲] {ω | typ i w ω = true}
  /-- **Type coins.** Given present and future positions, the walkers in the cell at step `s` are
  heat independently with probability `θ`. -/
  coins : ∀ s, TypeCoins μ (𝒢 s) (pos s) (typ s) c θ

/-- **The node model (hypotheses).** One axis of the cell: node count `n`, splits `S`, merges `M`,
merge constant `β`, and the walker pair counts `P` (all pairs) and `H` (heat pairs).
`ℱ t` = everything known before the node update at step `t`. `C` bounds the start and the
per-step splits (finitely many walkers); the merges of each step are bounded, by a bound that may
depend on the step (an integer process without a cap can merge more when it holds more nodes). -/
structure NodeCoins (μ : Measure Ω) (𝒲 : MeasurableSpace Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (β C : ℝ) (P H n S M : ℕ → Ω → ℝ) : Prop where
  history_le : ∀ t, ℱ t ≤ mΩ
  /-- The history before each node update contains the whole walker system (walkers never feel
  the nodes). -/
  walkers_le_history : ∀ t, 𝒲 ≤ ℱ t
  /-- Node bookkeeping; the floor `n ≥ 1` and the merge cap are assumed not to bind. -/
  step : ∀ t ω, n (t + 1) ω = n t ω + S t ω - M t ω
  /-- Coin average for splits: each heat pair splits on this axis with probability `1/3`. -/
  split_mean : ∀ t, μ[S t | ℱ t] =ᵐ[μ] fun ω => H t ω / 3
  /-- Coin average for merges: each pair merges on this axis with probability `β·n`. -/
  merge_mean : ∀ t, μ[M t | ℱ t] =ᵐ[μ] fun ω => β * P t ω * n t ω
  n0_meas : Measurable[mΩ] (n 0)
  split_meas : ∀ t, Measurable[mΩ] (S t)
  merge_meas : ∀ t, Measurable[mΩ] (M t)
  n0_bdd : ∀ ω, |n 0 ω| ≤ C
  split_bdd : ∀ t ω, |S t ω| ≤ C
  merge_bdd : ∀ t, ∃ B, ∀ ω, |M t ω| ≤ B

/-- **Run 897 main theorem: pair events ⇒ Schwarzschild, from the walker model alone.**
The run-205 lattice in its exact mean steady state (Stage 6 hypotheses), one cell `x`, a finite set of
type-blind walkers whose types are coins of probability `θ = η x/(τ x + η x)` given present and future
positions (`TypeBlindWalkers`), node counts driven by split/merge coins with `q = 1/4`
(`NodeCoins`, `β = 1/(12 n₀)`), and a stationary start. Then the mean ruler is the bridge's ruler at the
cell's potential, the merge factorization is exact, and for `0 < U < 2` both Schwarzschild conditions
hold. Compared with `pair_events_give_schwarzschild_exact`, the hypotheses `hrec` (a), `hZ` (b) and all
integrability conditions (c) are now proved. *New to us.* -/
theorem schwarzschild_from_type_blind_walkers {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Pw : ι → ι → ℝ} {b k : ι → ℝ} {lam n₀ M : ℝ} {τ η : ι → ℝ}
    (hP : ∀ x y, 0 ≤ Pw x y) (hb : ∀ x, 0 ≤ b x) (hrow : ∀ x, ∑ y, Pw x y + b x = 1)
    (hleak : Leaks Pw b) (hs : MeanSteady Pw b k lam τ η) (hlam : 0 < lam) (hn₀ : 0 < n₀)
    (hM : 0 < M) (x : ι)
    {W : Type*} [Fintype W] [DecidableEq W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : ℕ → MeasurableSpace Ω} {𝒲 : MeasurableSpace Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {pos : ℕ → W → Ω → Option ι} {typ : ℕ → W → Ω → Bool}
    {n spl mrg : ℕ → Ω → ℝ} {C : ℝ}
    (walkers : TypeBlindWalkers μ 𝒢 𝒲 pos typ (some x) (η x / (τ x + η x)))
    (nodes : NodeCoins μ 𝒲 ℱ ((1 / 4) / (3 * n₀)) C (fun t => pairCount (pos t) (some x))
      (fun t => heatPairCount (pos t) (typ t) (some x)) n spl mrg)
    (hstart : μ[n 0 | 𝒲] =ᵐ[μ]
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
  -- abbreviations
  set θ := η x / (τ x + η x) with hθ
  set β : ℝ := (1 / 4) / (3 * n₀) with hβdef
  set Pc : ℕ → Ω → ℝ := fun t => pairCount (pos t) (some x) with hPc
  set Hh : ℕ → Ω → ℝ := fun t => heatPairCount (pos t) (typ t) (some x) with hHh
  set K : ℝ := (Fintype.card W : ℝ) ^ 2 with hK
  -- measurability of the counts
  have hPG : ∀ s i, s ≤ i → Measurable[𝒢 s] (Pc i) := fun s i hsi =>
    measurable_pairCount (fun w => walkers.future_sees_pos s i w hsi)
  have hPW : ∀ i, Measurable[𝒲] (Pc i) := fun i =>
    measurable_pairCount (fun w => walkers.walkers_sees_pos i w)
  have hHW : ∀ i, Measurable[𝒲] (Hh i) := fun i =>
    measurable_heatPairCount (fun w => walkers.walkers_sees_pos i w)
      (fun w => walkers.walkers_sees_typ i w)
  have hPm : ∀ i, Measurable[mΩ] (Pc i) := fun i => (hPW i).mono walkers.walkers_le le_rfl
  have hHm : ∀ i, Measurable[mΩ] (Hh i) := fun i => (hHW i).mono walkers.walkers_le le_rfl
  -- bounds
  have hPb : ∀ i ω, |Pc i ω| ≤ K := fun i ω => abs_pairCount_le _ _ _
  have hHb : ∀ i ω, |Hh i ω| ≤ K := fun i ω => abs_heatPairCount_le _ _ _ _
  have hnm : ∀ i, Measurable[mΩ] (n i) := by
    intro i
    induction i with
    | zero => exact nodes.n0_meas
    | succ i ih =>
      have : n (i + 1) = n i + spl i - mrg i := funext (nodes.step i)
      rw [this]; exact (ih.add (nodes.split_meas i)).sub (nodes.merge_meas i)
  have hnb : ∀ i, ∃ B, ∀ ω, |n i ω| ≤ B := by
    intro i
    induction i with
    | zero => exact ⟨C, nodes.n0_bdd⟩
    | succ i ih =>
      obtain ⟨B, hB⟩ := ih
      obtain ⟨B', hB'⟩ := nodes.merge_bdd i
      refine ⟨B + C + B', fun ω => ?_⟩
      rw [nodes.step i ω]
      obtain ⟨l1, u1⟩ := abs_le.mp (hB ω)
      obtain ⟨l2, u2⟩ := abs_le.mp (nodes.split_bdd i ω)
      obtain ⟨l3, u3⟩ := abs_le.mp (hB' ω)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- integrability (paper step (c))
  have hPi : ∀ i, Integrable (Pc i) μ := fun i => integrable_of_bdd (hPm i) K (hPb i)
  have hHi : ∀ i, Integrable (Hh i) μ := fun i => integrable_of_bdd (hHm i) K (hHb i)
  have hni : ∀ i, Integrable (n i) μ := fun i =>
    (hnb i).elim fun B hB => integrable_of_bdd (hnm i) B hB
  have hSi : ∀ i, Integrable (spl i) μ := fun i =>
    integrable_of_bdd (nodes.split_meas i) C (nodes.split_bdd i)
  have hMi : ∀ i, Integrable (mrg i) μ := fun i =>
    (nodes.merge_bdd i).elim fun B hB => integrable_of_bdd (nodes.merge_meas i) B hB
  have hPbd : ∀ i, ∀ᵐ ω ∂μ, ‖Pc i ω‖ ≤ K := fun i =>
    Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hPb i ω)
  have hPn : ∀ i, Integrable (fun ω => Pc i ω * n i ω) μ := fun i =>
    (hni i).bdd_mul (hPm i).aestronglyMeasurable (hPbd i)
  have hPe : Integrable (fun ω => Pc t ω * μ[n t | 𝒲] ω) μ :=
    integrable_condExp.bdd_mul (hPm t).aestronglyMeasurable (hPbd t)
  have hZi : ∀ s, Integrable (fun ω => (Hh s ω - θ ^ 2 * Pc s ω) / 3) μ := fun s =>
    ((hHi s).sub ((hPi s).const_mul (θ ^ 2))).div_const 3
  have hmemZ : ∀ s, Integrable (fun ω => memW β Pc (s + 1) t ω *
      ((Hh s ω - θ ^ 2 * Pc s ω) / 3)) μ := fun s =>
    (hZi s).bdd_mul
      ((memW_measurable (𝒢 := fun s => 𝒢 s) (β := β) (P := Pc)
        (fun s i hsi => (hPG s i hsi).stronglyMeasurable) s t).mono (walkers.future_le s)
          |>.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs]; exact memW_bound hPb (s + 1) t ω))
  have hint1 : ∀ s ∈ range t, Integrable (fun ω => (1 : ℝ) * (memW β Pc (s + 1) t ω *
      ((Hh s ω - θ ^ 2 * Pc s ω) / 3))) μ := fun s _ => (hmemZ s).const_mul 1
  have hintP : ∀ s ∈ range t, Integrable (fun ω => Pc t ω * (memW β Pc (s + 1) t ω *
      ((Hh s ω - θ ^ 2 * Pc s ω) / 3))) μ := fun s _ =>
    (hmemZ s).bdd_mul (hPm t).aestronglyMeasurable (hPbd t)
  -- paper step (a): the recursion
  have hrec : ∀ t, μ[n (t + 1) | 𝒲] =ᵐ[μ]
      fun ω => (1 - β * Pc t ω) * μ[n t | 𝒲] ω + Hh t ω / 3 :=
    node_recursion walkers.walkers_le nodes.history_le nodes.walkers_le_history hPW hHW
      nodes.step nodes.split_mean nodes.merge_mean hni hSi hMi hHi hPn
  -- paper step (b): zero conditional mean of Z
  have hZ : ∀ s, μ[fun ω => (Hh s ω - θ ^ 2 * Pc s ω) / 3 | 𝒢 s] =ᵐ[μ] 0 := fun s =>
    condExp_Z_eq_zero (walkers.future_le s) (fun w => walkers.future_sees_pos s s w le_rfl)
      (fun w => walkers.walkers_le _ (walkers.walkers_sees_typ s w)) (walkers.coins s)
  exact pair_events_give_schwarzschild_exact hP hb hrow hleak hs hlam hn₀ hM x
    walkers.future_le walkers.walkers_le
    (fun s i hsi => (hPG s i hsi).stronglyMeasurable) (fun i => (hPW i).stronglyMeasurable)
    hrec hstart hZ hZi t (hni t) (hPi t) (hPn t) hPe hint1 hintP

end Final

end

end TopDown.Statics.Rule.TypeBlindWalkers
