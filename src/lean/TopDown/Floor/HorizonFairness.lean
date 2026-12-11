import TopDown.Floor.RegionBehindHorizon
import TopDown.Floor.HorizonCoin

/-!
# Run 914, part 2: the wall (static fairness) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-062
**Shows:**
- Formalises top-down statements including fairCoin_singleton, unif_singleton, unif_preserved, uniform_stays, coords_iIndep, coord_prob.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

noncomputable section

namespace TopDown.Floor.HorizonFairness
open TopDown.Floor.RegionBehindHorizon TopDown.Floor.HorizonCoin

open MeasureTheory ProbabilityTheory Finset

/-! ## 5. Static fairness -/

section Fair

/-- The fair coin. -/
def fairCoin : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

lemma fairCoin_singleton (b : Bool) : fairCoin {b} = 2⁻¹ := by
  cases b <;> simp [fairCoin]

instance : IsProbabilityMeasure fairCoin := by
  constructor
  simp only [fairCoin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- The uniform law on box states: independent fair coins on all cells. -/
def unif (ι : Type*) [Fintype ι] : Measure (ι → Bool) := Measure.pi (fun _ => fairCoin)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance : IsProbabilityMeasure (unif ι) := by unfold unif; infer_instance

omit [DecidableEq ι] in
lemma unif_singleton (x : ι → Bool) : unif ι {x} = 2⁻¹ ^ Fintype.card ι := by
  rw [← Set.univ_pi_singleton, unif, Measure.pi_pi]
  simp [fairCoin_singleton]

omit [DecidableEq ι] in
/-- **A bijection preserves the uniform law.** *Textbook.* -/
theorem unif_preserved (e : (ι → Bool) ≃ (ι → Bool)) :
    MeasurePreserving e (unif ι) (unif ι) := by
  refine ⟨measurable_of_countable _, ?_⟩
  rw [Measure.ext_iff_singleton]
  intro y
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y)]
  have : e ⁻¹' {y} = {e.symm y} := by
    ext z; simp [Equiv.eq_symm_apply]
  rw [this, unif_singleton, unif_singleton]

/-- **Goal 5a.** If the box starts uniform, it stays uniform after any number of steps. *Textbook.* -/
theorem uniform_stays (m : ℕ) (β : Blk ≃ Blk) (n : ℕ) :
    MeasurePreserving (evolve m β n) (unif (Cell m)) (unif (Cell m)) :=
  unif_preserved _

/-- The wall bit: NAND of two interior cells. `true` = heat. -/
def nandW (p q : ι) (x : ι → Bool) : Bool := !(x p && x q)

omit [DecidableEq ι] in
lemma coords_iIndep : iIndepFun (fun i (x : ι → Bool) => x i) (unif ι) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)

lemma coord_prob (i : ι) : (unif ι) {x | x i = true} = 2⁻¹ := by
  have h := Measure.pi_map_eval (μ := fun _ : ι => fairCoin) i
  simp only [measure_univ, Finset.prod_const_one, one_smul] at h
  have : {x : ι → Bool | x i = true} =
      (Function.eval i : (ι → Bool) → Bool) ⁻¹' ({true} : Set Bool) := rfl
  rw [this, unif, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton true), h,
    fairCoin_singleton]

/-- A wall bit is heat with probability `3/4`. -/
theorem wall_prob {p q : ι} (hpq : p ≠ q) : (unif ι).real {x | nandW p q x = true} = 3 / 4 := by
  have hind := (coords_iIndep (ι := ι)).indepFun hpq
  have hboth : (unif ι) ({x | x p = true} ∩ {x | x q = true}) = 2⁻¹ * 2⁻¹ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind
    have := hind {true} {true} (measurableSet_singleton _) (measurableSet_singleton _)
    simp only [Set.preimage, Set.mem_singleton_iff] at this
    rw [this, coord_prob, coord_prob]
  have hset : {x : ι → Bool | nandW p q x = true} =
      ({x | x p = true} ∩ {x | x q = true})ᶜ := by
    ext x
    simp only [nandW, Set.mem_compl_iff, Set.mem_inter_iff]
    rcases Bool.eq_false_or_eq_true (x p) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (x q) with h2 | h2 <;> simp [h1, h2]
  rw [hset, probReal_compl_eq_one_sub ((Set.to_countable _).measurableSet), measureReal_def, hboth]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- Two wall bits reading disjoint pairs of cells are independent. -/
theorem wall_indep {p q p' q' : ι} (hdisj : Disjoint ({p, q} : Finset ι) {p', q'}) :
    IndepFun (nandW p q) (nandW p' q') (unif ι) := by
  have h := (coords_iIndep (ι := ι)).indepFun_finset {p, q} {p', q'} hdisj
    (fun i => measurable_pi_apply i)
  have hp : p ∈ ({p, q} : Finset ι) := by simp
  have hq : q ∈ ({p, q} : Finset ι) := by simp
  have hp' : p' ∈ ({p', q'} : Finset ι) := by simp
  have hq' : q' ∈ ({p', q'} : Finset ι) := by simp
  exact h.comp (φ := fun y => !(y ⟨p, hp⟩ && y ⟨q, hq⟩))
    (ψ := fun y => !(y ⟨p', hp'⟩ && y ⟨q', hq'⟩)) (measurable_of_countable _)
    (measurable_of_countable _)

omit [DecidableEq ι] in
lemma integral_boolCoin {μ : Measure (ι → Bool)} [IsFiniteMeasure μ] (F : (ι → Bool) → Bool) :
    ∫ x, boolCoin (F x) ∂μ = μ.real {x | F x = true} := by
  have : (fun x => boolCoin (F x)) = Set.indicator {x | F x = true} 1 := by
    funext x; by_cases h : F x = true <;> simp [boolCoin, h, Set.indicator]
  rw [this, integral_indicator_one ((Set.to_countable _).measurableSet)]

omit [DecidableEq ι] in
/-- Transport of independence and of moments along a law-preserving map. -/
lemma indepFun_of_preserving {T : (ι → Bool) → (ι → Bool)}
    (hT : MeasurePreserving T (unif ι) (unif ι)) {F G : (ι → Bool) → Bool}
    (h : IndepFun F G (unif ι)) : IndepFun (fun x => F (T x)) (fun x => G (T x)) (unif ι) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have e1 : (fun x => F (T x)) ⁻¹' s ∩ (fun x => G (T x)) ⁻¹' t = T ⁻¹' (F ⁻¹' s ∩ G ⁻¹' t) := rfl
  have e2 : (fun x => F (T x)) ⁻¹' s = T ⁻¹' (F ⁻¹' s) := rfl
  have e3 : (fun x => G (T x)) ⁻¹' t = T ⁻¹' (G ⁻¹' t) := rfl
  rw [e1, e2, e3, hT.measure_preimage ((Set.to_countable _).measurableSet).nullMeasurableSet,
    hT.measure_preimage ((Set.to_countable _).measurableSet).nullMeasurableSet,
    hT.measure_preimage ((Set.to_countable _).measurableSet).nullMeasurableSet]
  exact h s t hs ht

omit [DecidableEq ι] in
lemma real_of_preserving {T : (ι → Bool) → (ι → Bool)}
    (hT : MeasurePreserving T (unif ι) (unif ι)) (A : Set (ι → Bool)) :
    (unif ι).real (T ⁻¹' A) = (unif ι).real A := by
  rw [measureReal_def, measureReal_def,
    hT.measure_preimage ((Set.to_countable _).measurableSet).nullMeasurableSet]

/-- **Goal 5 (static fairness).** Uniform start (the law of the initial box state is `unif`). At any
single step `n`, two wall bits reading disjoint pairs of cells are independent, each is heat with
probability `3/4`, and the pair moment is exactly `(3/4)²`: the pair bias is zero. This holds for
every bijective block rule `β`, Critters included. *Textbook.* -/
theorem static_fairness (m : ℕ) (β : Blk ≃ Blk) (n : ℕ) {p q p' q' : Cell m} (hpq : p ≠ q)
    (hpq' : p' ≠ q') (hdisj : Disjoint ({p, q} : Finset (Cell m)) {p', q'}) :
    IndepFun (fun x => nandW p q (evolve m β n x)) (fun x => nandW p' q' (evolve m β n x))
      (unif (Cell m)) ∧
    (unif (Cell m)).real {x | nandW p q (evolve m β n x) = true} = 3 / 4 ∧
    ∫ x, boolCoin (nandW p q (evolve m β n x)) * boolCoin (nandW p' q' (evolve m β n x))
      ∂(unif (Cell m)) = (3 / 4) ^ 2 := by
  have hT := uniform_stays m β n
  have hI := indepFun_of_preserving hT (wall_indep hdisj)
  have hP : ∀ {a b : Cell m}, a ≠ b →
      (unif (Cell m)).real {x | nandW a b (evolve m β n x) = true} = 3 / 4 := by
    intro a b hab
    have := real_of_preserving hT {x | nandW a b x = true}
    rw [← wall_prob hab]; exact this
  refine ⟨hI, hP hpq, ?_⟩
  have hI' := hI.comp (φ := boolCoin) (ψ := boolCoin) measurable_boolCoin measurable_boolCoin
  have key := hI'.integral_fun_mul_eq_mul_integral
    (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aestronglyMeasurable
  simp only [Function.comp_apply] at key
  rw [key, integral_boolCoin (fun x => nandW p q (evolve m β n x)),
    integral_boolCoin (fun x => nandW p' q' (evolve m β n x)), hP hpq, hP hpq']
  norm_num

end Fair

end TopDown.Floor.HorizonFairness
