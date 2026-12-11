import Mathlib
import Physics.Particles.TheFiveChi

/-!
# The Five χ Are Unique (`TheFiveAreUnique`)

**Records:** CRY-1677
**Shows:**
- Proves the main results (neg_toV8, toV8_inj, rl_pair_self_two, daySum_neg_six_check, daySum_pos_six_check, daySum_eq_neg_six_mem, daySum_eq_pos_six_mem, pair_sum_of_mut_pos1) on the module's objects.
**Does not show:**
- Generalizes to all `256` orders in `InAllOrders` (F8). No `sorry`, no `axiom`, no `native_decide`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.TheFiveAreUnique

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot
  (Vec8 V8 toV8 dotV8 daySum bDualV8 bDualV8_eq)
open Physics.Particles.TheFiveChi
  (bDay chiFive chiFiveV8 toV8_chiFive the_five_chi)

private def rlV8 : List V8 := rl.map toV8

private def isChiV8 (u : V8) : Bool :=
  u == chiFiveV8 0 || u == chiFiveV8 1 || u == chiFiveV8 2 ||
  u == chiFiveV8 3 || u == chiFiveV8 4

private def isNegChiV8 (u : V8) : Bool :=
  let nu : V8 := ⟨-u.x0, -u.x1, -u.x2, -u.x3, -u.x4, -u.x5, -u.x6, -u.x7⟩
  isChiV8 nu

private lemma neg_toV8 (x : Vec8) :
    (⟨-(toV8 x).x0, -(toV8 x).x1, -(toV8 x).x2, -(toV8 x).x3,
      -(toV8 x).x4, -(toV8 x).x5, -(toV8 x).x6, -(toV8 x).x7⟩ : V8) = toV8 (-x) := rfl

private lemma toV8_inj : Function.Injective toV8 := by
  intro a b h
  ext i
  fin_cases i
  · exact congrArg V8.x0 h
  · exact congrArg V8.x1 h
  · exact congrArg V8.x2 h
  · exact congrArg V8.x3 h
  · exact congrArg V8.x4 h
  · exact congrArg V8.x5 h
  · exact congrArg V8.x6 h
  · exact congrArg V8.x7 h

private lemma rl_pair_self_two (x : Vec8) (hx : x ∈ rl) : pair x x = 2 := by
  have hcheck : (rl.all fun u => decide (pair u u = 2)) = true := by decide +kernel
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hcheck x hx)

private lemma daySum_neg_six_check :
    (rlV8.all fun u => !decide (dotV8 u bDualV8 = -6) || isChiV8 u) = true := by
  decide +kernel

private lemma daySum_pos_six_check :
    (rlV8.all fun u => !decide (dotV8 u bDualV8 = 6) || isNegChiV8 u) = true := by
  decide +kernel

private lemma daySum_eq_neg_six_mem (x : Vec8) (hx : x ∈ rl) (hf : daySum x = -6) :
    ∃ k : Fin 5, x = chiFive k := by
  have hmem : toV8 x ∈ rlV8 := List.mem_map_of_mem hx
  have h := List.all_eq_true.mp daySum_neg_six_check (toV8 x) hmem
  have hd : dotV8 (toV8 x) bDualV8 = -6 := by rw [bDualV8_eq]; exact hf
  simp only [hd, decide_true, Bool.not_true, Bool.false_or, isChiV8, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h with (((h0 | h1) | h2) | h3) | h4
  · exact ⟨0, toV8_inj (by rw [toV8_chiFive]; exact h0)⟩
  · exact ⟨1, toV8_inj (by rw [toV8_chiFive]; exact h1)⟩
  · exact ⟨2, toV8_inj (by rw [toV8_chiFive]; exact h2)⟩
  · exact ⟨3, toV8_inj (by rw [toV8_chiFive]; exact h3)⟩
  · exact ⟨4, toV8_inj (by rw [toV8_chiFive]; exact h4)⟩

private lemma daySum_eq_pos_six_mem (x : Vec8) (hx : x ∈ rl) (hf : daySum x = 6) :
    ∃ k : Fin 5, x = -chiFive k := by
  have hmem : toV8 x ∈ rlV8 := List.mem_map_of_mem hx
  have h := List.all_eq_true.mp daySum_pos_six_check (toV8 x) hmem
  have hd : dotV8 (toV8 x) bDualV8 = 6 := by rw [bDualV8_eq]; exact hf
  simp only [hd, decide_true, Bool.not_true, Bool.false_or, isNegChiV8, isChiV8,
    neg_toV8, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h0 | h1) | h2) | h3) | h4
  · exact ⟨0, neg_eq_iff_eq_neg.mp (toV8_inj (by rw [toV8_chiFive]; exact h0))⟩
  · exact ⟨1, neg_eq_iff_eq_neg.mp (toV8_inj (by rw [toV8_chiFive]; exact h1))⟩
  · exact ⟨2, neg_eq_iff_eq_neg.mp (toV8_inj (by rw [toV8_chiFive]; exact h2))⟩
  · exact ⟨3, neg_eq_iff_eq_neg.mp (toV8_inj (by rw [toV8_chiFive]; exact h3))⟩
  · exact ⟨4, neg_eq_iff_eq_neg.mp (toV8_inj (by rw [toV8_chiFive]; exact h4))⟩

private lemma pair_sum_of_mut_pos1 (r : Fin 5 → Vec8)
    (hr : ∀ i, r i ∈ rl) (hmut : ∀ i j : Fin 5, i ≠ j → pair (r i) (r j) = 1) (i : Fin 5) :
    pair (r i) (∑ j : Fin 5, r j) = 6 := by
  have hlin : pair (r i) (∑ j : Fin 5, r j) = ∑ j : Fin 5, pair (r i) (r j) := by
    unfold pair
    simp only [Matrix.mulVec_sum, dotProduct_sum]
  rw [hlin, ← Finset.add_sum_erase Finset.univ (fun j => pair (r i) (r j)) (Finset.mem_univ i)]
  have hself : pair (r i) (r i) = 2 := rl_pair_self_two (r i) (hr i)
  have hother : ∑ j ∈ Finset.univ.erase i, pair (r i) (r j) = 4 := by
    have hconst : ∀ j ∈ Finset.univ.erase i, pair (r i) (r j) = 1 := by
      intro j hj
      exact hmut i j (Finset.ne_of_mem_erase hj).symm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
    norm_num
  linarith

private lemma mut_pos1_inj (r : Fin 5 → Vec8)
    (hr : ∀ i, r i ∈ rl) (hmut : ∀ i j : Fin 5, i ≠ j → pair (r i) (r j) = 1) :
    Function.Injective r := by
  intro i j hij
  by_contra hne
  have h1 : pair (r i) (r j) = 1 := hmut i j hne
  have h2 : pair (r i) (r i) = 2 := rl_pair_self_two (r i) (hr i)
  rw [hij] at h1 h2
  linarith

private lemma neg_chiFive_inj : Function.Injective (fun k : Fin 5 => -chiFive k) := by
  intro j k h
  exact the_five_chi.2.2.1 (neg_inj.mp h)

/-- **Main theorem (`F2`, `CRY-1624` L2):**
    Among all five-root tuples `r : Fin 5 → Vec8` in `rl` with all mutual products `+1`:
    1. If `∑ i, r i = -bDay`, their set is `{chiFive 0, ..., chiFive 4}`.
    2. If `∑ i, r i = bDay`, their set is `{-chiFive 0, ..., -chiFive 4}`.
    (And conversely both `chiFive` and `-chiFive` satisfy these conditions.) -/
theorem the_five_are_unique :
    (∀ r : Fin 5 → Vec8, (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
      ∑ i, r i = -bDay →
      Finset.image r Finset.univ = Finset.image chiFive Finset.univ) ∧
    (∀ r : Fin 5 → Vec8, (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
      ∑ i, r i = bDay →
      Finset.image r Finset.univ = Finset.image (fun k => -chiFive k) Finset.univ) ∧
    (Finset.image chiFive Finset.univ ≠ Finset.image (fun k => -chiFive k) Finset.univ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hmut hsum
    have hsub : Finset.image r Finset.univ ⊆ Finset.image chiFive Finset.univ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      have hp := pair_sum_of_mut_pos1 r hr hmut i
      rw [hsum] at hp
      have hday : daySum (r i) = -6 := by
        have hds := (the_five_chi.2.2.2.2.2.2.2 (r i)).1
        unfold pair at hp hds
        simp only [Matrix.mulVec_neg, dotProduct_neg] at hp
        linarith
      rcases daySum_eq_neg_six_mem (r i) (hr i) hday with ⟨k, hk⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩
    have hcard : (Finset.image r Finset.univ).card = (Finset.image chiFive Finset.univ).card := by
      rw [Finset.card_image_of_injective _ (mut_pos1_inj r hr hmut),
          Finset.card_image_of_injective _ the_five_chi.2.2.1]
    exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  · intro r hr hmut hsum
    have hsub : Finset.image r Finset.univ ⊆ Finset.image (fun k => -chiFive k) Finset.univ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      have hp := pair_sum_of_mut_pos1 r hr hmut i
      rw [hsum] at hp
      have hday : daySum (r i) = 6 := by
        have hds := (the_five_chi.2.2.2.2.2.2.2 (r i)).1
        linarith
      rcases daySum_eq_pos_six_mem (r i) (hr i) hday with ⟨k, hk⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩
    have hcard : (Finset.image r Finset.univ).card =
        (Finset.image (fun k => -chiFive k) Finset.univ).card := by
      rw [Finset.card_image_of_injective _ (mut_pos1_inj r hr hmut),
          Finset.card_image_of_injective _ neg_chiFive_inj]
    exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  · intro heq
    have hmem : chiFive 0 ∈ Finset.image (fun k => -chiFive k) Finset.univ := by
      rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
    have h1 := the_five_chi.2.2.2.2.1 0 k
    rw [← hk] at h1
    have hpos : pair (-chiFive k) (-chiFive k) = 2 := by
      rw [hk]; exact the_five_chi.2.2.2.2.1 0 0
    have hneg : pair (-chiFive k) (-chiFive k) = -pair (-chiFive k) (chiFive k) := by
      unfold pair; simp [Matrix.mulVec_neg, dotProduct_neg]
    rw [hpos] at hneg
    split_ifs at h1 <;> linarith

end Physics.Particles.TheFiveAreUnique
