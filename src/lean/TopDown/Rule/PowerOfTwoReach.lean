import Mathlib
import TopDown.Rule.ThreeWayMeeting

/-!
# The "if" half of BOT-013: on `2^k` links the rule is built from events of two (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-372
**Shows:**
- `gen_pow`: for every `k`, `rule_(2^k)` is a product of events of two and NOTs, with no swaps (`Gen`, a part of `Reach`). Hence `reach_pow`: `Reach (2^k) (ruleM (2^k))`. Written out: `reach_two`, `reach_four`, `reach_eight` (k = 1, 2, 3).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.PowerOfTwoReach

open Matrix
open TopDown.Rule.ThreeWayMeeting (meetM Reach ruleM h2 three_is_out)

/-- The part of `Reach` without swaps: events of two, NOTs, products. -/
inductive Gen : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ → Prop
  | one {n : ℕ} : Gen n 1
  | event {n : ℕ} (i j : Fin n) : i ≠ j → Gen n (meetM i j)
  | not {n : ℕ} (i : Fin n) : Gen n (ThreeWayMeeting.notM i)
  | mul {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ} : Gen n M → Gen n N → Gen n (M * N)

theorem Gen.reach {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : Gen n M) : Reach n M := by
  induction h with
  | one => exact Reach.one
  | event i j hij => exact Reach.event i j hij
  | not i => exact Reach.not i
  | mul _ _ ih1 ih2 => exact Reach.mul ih1 ih2

/-- Any `±1` diagonal is a product of NOTs. -/
theorem gen_signs {N : ℕ} (S : Finset (Fin N)) :
    Gen N (diagonal fun a => if a ∈ S then (-1 : ℝ) else 1) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Gen.one : Gen N 1)
  | insert b S hb ih =>
    have e : (diagonal fun a => if a ∈ insert b S then (-1 : ℝ) else 1) =
        (diagonal fun a => if a ∈ S then (-1 : ℝ) else 1) * ThreeWayMeeting.notM b := by
      unfold ThreeWayMeeting.notM
      rw [diagonal_mul_diagonal]
      congr 1
      funext a
      by_cases h : a = b
      · subst h; simp [hb]
      · simp [h]
    rw [e]
    exact Gen.mul ih (Gen.not b)

section Halves

variable {n : ℕ}

/-- Carry a matrix on the first half of `n + n` links, the second half untouched. -/
noncomputable def liftTop (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks M 0 0 1)

lemma reindex_mul' {A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    reindex (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)) finSumFinEquiv (A * B) =
      reindex finSumFinEquiv finSumFinEquiv A * reindex finSumFinEquiv finSumFinEquiv B := by
  simp [reindex_apply, submatrix_mul_equiv]

lemma cast_ne_nat (a b : Fin n) : Fin.castAdd n a ≠ b.addNat n := by
  intro h
  have := congrArg Fin.val h
  simp at this
  have := a.isLt
  omega

lemma nat_ne_cast (a b : Fin n) : a.addNat n ≠ Fin.castAdd n b := (cast_ne_nat b a).symm

lemma symm_nat (a : Fin n) : (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).symm (a.addNat n) = Sum.inr a :=
  by rw [← Fin.natAdd_eq_addNat]; exact finSumFinEquiv_symm_apply_natAdd a

lemma addNat_inj' (a b : Fin n) : a.addNat n = b.addNat n ↔ a = b := by
  simp [Fin.ext_iff]

lemma liftTop_one : liftTop (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simp [liftTop, reindex_apply, fromBlocks_one]

lemma liftTop_mul (M N : Matrix (Fin n) (Fin n) ℝ) : liftTop (M * N) = liftTop M * liftTop N := by
  unfold liftTop
  rw [← reindex_mul', fromBlocks_multiply]
  simp

lemma liftTop_event (i j : Fin n) :
    liftTop (meetM i j) = meetM (Fin.castAdd n i) (Fin.castAdd n j) := by
  ext x y
  refine Fin.addCases (fun a => ?_) (fun a => ?_) x <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) y <;>
    simp [liftTop, meetM, one_apply, reindex_apply, cast_ne_nat, nat_ne_cast, symm_nat]

lemma liftTop_not (i : Fin n) : liftTop (ThreeWayMeeting.notM i) = ThreeWayMeeting.notM (Fin.castAdd n i) := by
  ext x y
  refine Fin.addCases (fun a => ?_) (fun a => ?_) x <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) y <;>
    simp [liftTop, ThreeWayMeeting.notM, one_apply, diagonal_apply, reindex_apply, cast_ne_nat, nat_ne_cast, symm_nat]

theorem Gen.lift {M : Matrix (Fin n) (Fin n) ℝ} (h : Gen n M) : Gen (n + n) (liftTop M) := by
  induction h with
  | one => rw [liftTop_one]; exact Gen.one
  | event i j hij =>
    rw [liftTop_event]
    exact Gen.event _ _ (fun h => hij (Fin.castAdd_injective _ _ h))
  | not i => rw [liftTop_not]; exact Gen.not _
  | mul _ _ ih1 ih2 => rw [liftTop_mul]; exact Gen.mul ih1 ih2

/-- The round of events of two on the pairs (link `a` of the first half, link `a` of the second),
for the pairs `a` in `B`, other links untouched. -/
noncomputable def Pd (B : Finset (Fin n)) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (diagonal fun a => if a ∈ B then h2 else 1)
      (diagonal fun a => if a ∈ B then h2 else 0)
      (diagonal fun a => if a ∈ B then h2 else 0)
      (diagonal fun a => if a ∈ B then -h2 else 1))

lemma Pd_empty : Pd (∅ : Finset (Fin n)) = 1 := by
  simp [Pd, reindex_apply]

lemma Pd_single (b : Fin n) : Pd {b} = meetM (Fin.castAdd n b) (b.addNat n) := by
  ext x y
  refine Fin.addCases (fun a => ?_) (fun a => ?_) x <;>
    refine Fin.addCases (fun c => ?_) (fun c => ?_) y <;>
    simp [Pd, meetM, diagonal_apply, reindex_apply, cast_ne_nat, nat_ne_cast, symm_nat,
      addNat_inj', Fin.castAdd_inj] <;>
    (try split_ifs <;> simp_all)

lemma Pd_insert {B : Finset (Fin n)} {b : Fin n} (hb : b ∉ B) :
    Pd (insert b B) = Pd B * Pd {b} := by
  unfold Pd
  rw [← reindex_mul', fromBlocks_multiply]
  congr 1
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [diagonal_mul_diagonal]
    rw [diagonal_add]
    refine congrArg diagonal (funext fun a => ?_)
    by_cases h : a = b
    · subst h; simp [hb]
    · simp [h]

theorem gen_Pd (B : Finset (Fin n)) : Gen (n + n) (Pd B) := by
  induction B using Finset.induction_on with
  | empty => rw [Pd_empty]; exact Gen.one
  | insert b B hb ih =>
    rw [Pd_insert hb, Pd_single]
    exact Gen.mul ih (Gen.event _ _ (cast_ne_nat b b))

end Halves

/-- The rule at one link is the identity. -/
lemma ruleM_one : ruleM 1 = 1 := by
  ext a b
  have ha : a = b := Subsingleton.elim a b
  subst ha
  simp [ruleM]
  norm_num

section Step

variable {n : ℕ}

/-- The lower half given a minus. -/
noncomputable def Nbot (n : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 (-1))

lemma Nbot_eq : Nbot n =
    diagonal fun a => if a ∈ (Finset.univ.filter (fun x : Fin (n + n) => n ≤ x.val)) then (-1 : ℝ) else 1 := by
  ext x y
  refine Fin.addCases (fun a => ?_) (fun a => ?_) x <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) y <;>
    simp [Nbot, Finset.mem_filter, Fin.val_castAdd, Fin.val_addNat, not_le.mpr a.isLt, not_le.mpr b.isLt, diagonal_apply, reindex_apply, cast_ne_nat, nat_ne_cast, symm_nat,
      addNat_inj', Fin.castAdd_inj, one_apply] <;>
    (try split_ifs <;> simp_all)

lemma step_rule (hn : 1 ≤ n) :
    ruleM (n + n) = Pd Finset.univ * (liftTop (ruleM n) * Nbot n) * Pd Finset.univ := by
  have hh : h2 * h2 = 1 / 2 := by
    unfold h2
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e1 : liftTop (ruleM n) * Nbot n =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks (ruleM n) 0 0 (-1)) := by
    unfold liftTop Nbot
    rw [← reindex_mul', fromBlocks_multiply]
    simp
  rw [e1]
  unfold Pd
  rw [← reindex_mul', ← reindex_mul']
  ext x y
  refine Fin.addCases (fun a => ?_) (fun a => ?_) x <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) y <;>
    simp [reindex_apply, fromBlocks_multiply, ruleM, diagonal_mul, mul_diagonal, diagonal_apply,
      addNat_inj', Fin.castAdd_inj, cast_ne_nat, nat_ne_cast, symm_nat, one_apply] <;>
    (try split_ifs <;> simp_all) <;>
    (try (push_cast; field_simp; nlinarith [hh]))

end Step

/-- From `n` links to `n + n`. -/
theorem step {N n : ℕ} (hN : N = n + n) (hn : 1 ≤ n) (h : Gen n (ruleM n)) : Gen N (ruleM N) := by
  subst hN
  rw [step_rule hn]
  rw [Nbot_eq]
  exact Gen.mul (Gen.mul (gen_Pd _) (Gen.mul h.lift (gen_signs _))) (gen_Pd _)

/-- **For every `k`, the rule on `2^k` links is a product of events of two and NOTs.** -/
theorem gen_pow (k : ℕ) : Gen (2 ^ k) (ruleM (2 ^ k)) := by
  induction k with
  | zero =>
    show Gen 1 (ruleM 1)
    rw [ruleM_one]; exact Gen.one
  | succ k ih =>
    exact step (by rw [pow_succ]; omega) (Nat.one_le_two_pow) ih

/-- **The "if" half of BOT-013, every `k`: the rule on `2^k` links is in `Reach`.** -/
theorem reach_pow (k : ℕ) : Reach (2 ^ k) (ruleM (2 ^ k)) := (gen_pow k).reach

theorem reach_two : Reach 2 (ruleM 2) := reach_pow 1
theorem reach_four : Reach 4 (ruleM 4) := reach_pow 2
/-- Eight links, the map's own place. -/
theorem reach_eight : Reach 8 (ruleM 8) := reach_pow 3

/-- **The rule at eight links is the matrix of `TickAsRounds`**: for every labelling of the eight
links by the three signs, `scatter8 / 8`. -/
theorem eight_rule_is_scatter8 (e : TopDown.Rule.TickAsRounds.Link ≃ Fin 8) (s t : TopDown.Rule.TickAsRounds.Link) :
    ruleM 8 (e s) (e t) = (TopDown.Rule.TickAsRounds.scatter8 s t : ℝ) / 8 := by
  simp only [ruleM, TopDown.Rule.TickAsRounds.scatter8, EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> push_cast <;> norm_num

/-- **Exactly the powers of two** (`m ≥ 1`): given the event of two as the only meeting (P3, the
definition of `Reach`; real turns; NOTs and swaps free), the all-alike rule at a place of `m` links
is built from events of two exactly when `m` is a power of two. "Three never meet" is this
reading, nothing more. -/
theorem reach_iff_power_of_two {m : ℕ} (hm : 1 ≤ m) :
    Reach m (ruleM m) ↔ ∃ k : ℕ, m = 2 ^ k := by
  constructor
  · intro h
    rcases Nat.lt_or_ge m 2 with h1 | h2'
    · exact ⟨0, by omega⟩
    · exact three_is_out h2' h
  · rintro ⟨k, rfl⟩
    exact reach_pow k

end TopDown.Rule.PowerOfTwoReach
