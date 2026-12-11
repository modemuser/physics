import TopDown.Floor.HopCoins

/-!
# The chance of a reading of the box (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-062
**Shows:**
- Formalises top-down statements including unif_real_eq_card, card_reading, reading_chance, reading_chance_step, reading_chance_box, every_dyadic.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

noncomputable section

namespace TopDown.Floor.RegionChance


open TopDown.Floor.RegionBehindHorizon TopDown.Floor.HorizonCoin TopDown.Floor.HorizonFairness
open TopDown.Floor.ForgettingFloor TopDown.Floor.HopCoins TopDown.Floor.HorizonCoin TopDown.Floor.HorizonFairness TopDown.Floor.RegionBehindHorizon

open Finset MeasureTheory ProbabilityTheory

section RegionChance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under the fair start the chance of an event is its number of states over `2ⁿ`. -/
theorem unif_real_eq_card (A : Set (ι → Bool)) [DecidablePred (· ∈ A)] :
    (unif ι).real A = ((univ.filter (· ∈ A)).card : ℝ) / 2 ^ Fintype.card ι := by
  rw [← integral_indicator_one ((Set.to_countable _).measurableSet), integral_unif]
  unfold avg
  rw [Fintype.card_fun, Fintype.card_bool, card_filter]
  push_cast
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ A <;> simp [Set.indicator, h]

/-- The states on which a reading of the cells in `S` says yes: the accepting patterns on `S`, times every
filling of the other cells. -/
theorem card_reading (S : Finset ι) (f : (S → Bool) → Bool) :
    (univ.filter fun x : ι → Bool => f (fun i : S => x i) = true).card =
      (univ.filter fun y : S → Bool => f y = true).card * 2 ^ (Fintype.card ι - S.card) := by
  have hc : Fintype.card {i // i ∉ S} = Fintype.card ι - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have key : Fintype.card {x : ι → Bool // f (fun i : S => x i) = true} =
      Fintype.card ({y : S → Bool // f y = true} × ({i // i ∉ S} → Bool)) :=
    Fintype.card_congr
      (((Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ S) (fun _ => Bool)).subtypeEquiv
        (q := fun z : (S → Bool) × ({i // i ∉ S} → Bool) => f z.1 = true) (fun _ => Iff.rfl)).trans
        (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun y : S → Bool => f y = true)))
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, key, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, hc]

/-- **The chance of a reading.** It says yes with chance (accepting patterns)`/2^|S|`. -/
theorem reading_chance (S : Finset ι) (f : (S → Bool) → Bool) :
    (unif ι).real {x | f (fun i : S => x i) = true} =
      ((univ.filter fun y : S → Bool => f y = true).card : ℝ) / 2 ^ S.card := by
  have hle : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  rw [unif_real_eq_card]
  have h := card_reading S f
  simp only [Set.mem_ofPred_eq]
  rw [h]
  push_cast
  rw [pow_sub₀ (2 : ℝ) two_ne_zero hle]
  field_simp

/-- **At every step.** Fair start, any bijective block rule: the reading at step `n` has the same chance. -/
theorem reading_chance_step (m : ℕ) (β : Blk ≃ Blk) (n : ℕ) (S : Finset (Cell m))
    (f : (S → Bool) → Bool) :
    (unif (Cell m)).real {x | f (fun i : S => evolve m β n x i) = true} =
      ((univ.filter fun y : S → Bool => f y = true).card : ℝ) / 2 ^ S.card := by
  have h := real_of_preserving (uniform_stays m β n) {x | f (fun i : S => x i) = true}
  have e : {x : State m | f (fun i : S => evolve m β n x i) = true} =
      (evolve m β n) ⁻¹' {x | f (fun i : S => x i) = true} := rfl
  rw [e, h, reading_chance]

/-- **Any box.** Nothing is used of what the box does inside: for any step that is a bijection of the
states, a fair start gives the reading the same chance after the step. -/
theorem reading_chance_box (e : (ι → Bool) ≃ (ι → Bool)) (S : Finset ι) (f : (S → Bool) → Bool) :
    (unif ι).real {x | f (fun i : S => e x i) = true} =
      ((univ.filter fun y : S → Bool => f y = true).card : ℝ) / 2 ^ S.card := by
  have h := real_of_preserving (unif_preserved e) {x | f (fun i : S => x i) = true}
  have e' : {x : ι → Bool | f (fun i : S => e x i) = true} =
      e ⁻¹' {x | f (fun i : S => x i) = true} := rfl
  rw [e', h, reading_chance]

/-- **Every chance `a/2^|S|` is a reading.** -/
theorem every_dyadic (S : Finset ι) {a : ℕ} (ha : a ≤ 2 ^ S.card) :
    ∃ f : (S → Bool) → Bool,
      (unif ι).real {x | f (fun i : S => x i) = true} = (a : ℝ) / 2 ^ S.card := by
  have hu : a ≤ (univ : Finset (S → Bool)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]; exact ha
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq hu
  refine ⟨fun y => decide (y ∈ t), ?_⟩
  rw [reading_chance S (fun y => decide (y ∈ t))]
  have : (univ.filter fun y : S → Bool => decide (y ∈ t) = true) = t := by
    ext y; simp
  rw [this, ht]

omit [DecidableEq ι] in
/-- **Readings of disjoint sets of cells are independent.** -/
theorem readings_indep {S T : Finset ι} (hdisj : Disjoint S T) (f : (S → Bool) → Bool)
    (g : (T → Bool) → Bool) :
    IndepFun (fun x : ι → Bool => f (fun i : S => x i)) (fun x : ι → Bool => g (fun i : T => x i))
      (unif ι) :=
  ((coords_iIndep (ι := ι)).indepFun_finset S T hdisj (fun i => measurable_pi_apply i)).comp
    (measurable_of_countable _) (measurable_of_countable _)

end RegionChance


end TopDown.Floor.RegionChance
