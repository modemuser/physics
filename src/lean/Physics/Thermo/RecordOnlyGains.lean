import Mathlib
import Physics.E8.Basic

/-!
# A record only gains

**Records:** CRY-1236
**Shows:**
- `joint_card_eq`: for any finite set `S : Finset (X × R)`, `(S.image step).card = S.card`.
- `record_card_nondec`: `(S.image Prod.snd).card ≤ ((S.image step).image Prod.snd).card`.
- `joint_entropy_eq`: for any non-negative weight / probability distribution `p : X × R → ℝ`, the pushforward distribution `pushStep step p` has the exact same joint Shannon entropy `shannonH (pushStep step p) = shannonH p`.
- `record_entropy_mono`: the pushforward marginal on `R` has Shannon entropy at least the old marginal's: `shannonH (marginalR p) ≤ shannonH (marginalR (pushStep step p))`.
**Does not show:**
- None (`MATH` only).
- Strict increase of record entropy (requires an entry depending non-trivially on `X`).
- Any statement about matter, mixing, coarse-graining, or unbounded state-space growth.
**Rests on:** none (mathematics only)
-/

namespace Physics.Thermo.RecordOnlyGains

open Finset

/-! ## §1 Combinatorial theorem (uniform sets) -/

section Combinatorial

variable {X R : Type*} [DecidableEq X] [DecidableEq R]

theorem joint_card_eq (step : X × R → X × R) (hinj : Function.Injective step)
    (S : Finset (X × R)) :
    (S.image step).card = S.card :=
  Finset.card_image_of_injective S hinj

theorem record_card_nondec (step : X × R → X × R) (prev : R → R)
    (hprev : ∀ p : X × R, prev (step p).2 = p.2) (S : Finset (X × R)) :
    (S.image Prod.snd).card ≤ ((S.image step).image Prod.snd).card := by
  have hsub : S.image Prod.snd ⊆ ((S.image step).image Prod.snd).image prev := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    refine Finset.mem_image.mpr ⟨(step p).2, ?_, hprev p⟩
    exact Finset.mem_image.mpr ⟨step p, Finset.mem_image_of_mem step hp, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end Combinatorial

/-! ## §2 Shannon entropy for probability distributions on finite types -/

section Entropy

noncomputable def negXLogX (x : ℝ) : ℝ :=
  if x = 0 then 0 else -x * Real.log x

noncomputable def shannonH {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a : α, negXLogX (p a)

noncomputable def pushStep {X R : Type*} [Fintype X] [Fintype R] [DecidableEq X] [DecidableEq R]
    (step : X × R → X × R) (p : X × R → ℝ) (q : X × R) : ℝ :=
  ∑ a : X × R, if step a = q then p a else 0

noncomputable def marginalR {X R : Type*} [Fintype X] (p : X × R → ℝ) (r : R) : ℝ :=
  ∑ x : X, p (x, r)

private lemma negXLogX_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    negXLogX (∑ i ∈ s, f i) ≤ ∑ i ∈ s, negXLogX (f i) := by
  set S := ∑ i ∈ s, f i
  have hS : 0 ≤ S := Finset.sum_nonneg hf
  by_cases hS0 : S = 0
  · have hzero : ∀ i ∈ s, f i = 0 := fun i hi =>
      le_antisymm (hS0 ▸ Finset.single_le_sum hf hi) (hf i hi)
    have hsum0 : ∑ i ∈ s, negXLogX (f i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [negXLogX, hzero i hi]
    rw [hS0, hsum0]
    simp [negXLogX]
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
    have hterm : ∀ i ∈ s, -f i * Real.log S ≤ negXLogX (f i) := by
      intro i hi
      by_cases hi0 : f i = 0
      · simp [hi0, negXLogX]
      · have hipos : 0 < f i := lt_of_le_of_ne (hf i hi) (Ne.symm hi0)
        have hle : f i ≤ S := Finset.single_le_sum hf hi
        have hlog : Real.log (f i) ≤ Real.log S := Real.log_le_log hipos hle
        simp only [negXLogX, hi0, ↓reduceIte]
        nlinarith [hipos, hlog]
    calc
      negXLogX S = -S * Real.log S := by simp [negXLogX, hS0]
      _ = ∑ i ∈ s, (-f i * Real.log S) := by
            rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]
      _ ≤ ∑ i ∈ s, negXLogX (f i) := Finset.sum_le_sum hterm

theorem joint_entropy_eq {X R : Type*} [Fintype X] [Fintype R] [DecidableEq X] [DecidableEq R]
    (step : X × R → X × R) (hinj : Function.Injective step) (p : X × R → ℝ) :
    shannonH (pushStep step p) = shannonH p := by
  have hpush : ∀ a : X × R, pushStep step p (step a) = p a := by
    intro a
    simp only [pushStep]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [hinj.ne hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hout : ∀ q : X × R, q ∉ Finset.univ.image step → pushStep step p q = 0 := by
    intro q hq
    simp only [pushStep]
    apply Finset.sum_eq_zero
    intro a _
    have hne : step a ≠ q := fun h => hq (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
    simp [hne]
  calc
    shannonH (pushStep step p)
        = ∑ q ∈ Finset.univ, negXLogX (pushStep step p q) := rfl
    _ = ∑ q ∈ Finset.univ.image step, negXLogX (pushStep step p q) +
          ∑ q ∈ Finset.univ \ Finset.univ.image step, negXLogX (pushStep step p q) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image step))]
          ring
    _ = ∑ q ∈ Finset.univ.image step, negXLogX (pushStep step p q) := by
          have hz : ∑ q ∈ Finset.univ \ Finset.univ.image step, negXLogX (pushStep step p q) = 0 := by
            apply Finset.sum_eq_zero
            intro q hq
            rw [hout q (Finset.mem_sdiff.mp hq).2]
            simp [negXLogX]
          rw [hz, add_zero]
    _ = ∑ a ∈ Finset.univ, negXLogX (pushStep step p (step a)) := by
          exact Finset.sum_image (fun a _ b _ h => hinj h)
    _ = ∑ a ∈ Finset.univ, negXLogX (p a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hpush a]

theorem record_entropy_mono {X R : Type*} [Fintype X] [Fintype R] [DecidableEq X] [DecidableEq R]
    (step : X × R → X × R) (prev : R → R)
    (hprev : ∀ p : X × R, prev (step p).2 = p.2)
    (p : X × R → ℝ) (hp : ∀ a, 0 ≤ p a) :
    shannonH (marginalR p) ≤ shannonH (marginalR (pushStep step p)) := by
  have hmarg_nonneg : ∀ r' : R, 0 ≤ marginalR (pushStep step p) r' := by
    intro r'
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro a _
    split_ifs <;> [exact hp a; exact le_rfl]
  have hfib : ∀ r : R,
      marginalR p r = ∑ r' ∈ Finset.univ.filter (fun r' => prev r' = r),
        marginalR (pushStep step p) r' := by
    intro r
    simp only [marginalR, pushStep]
    rw [Finset.sum_filter]
    have hswap1 : ∑ r' : R, (if prev r' = r then ∑ x : X, ∑ a : X × R, if step a = (x, r') then p a else 0 else 0) =
        ∑ r' : R, ∑ x : X, ∑ a : X × R, if step a = (x, r') ∧ prev r' = r then p a else 0 := by
      refine Finset.sum_congr rfl fun r' _ => ?_
      split_ifs with hr'
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
        simp [hr']
      · rw [Finset.sum_eq_zero]; intro x _
        rw [Finset.sum_eq_zero]; intro a _
        simp [hr']
    rw [hswap1]
    rw [Finset.sum_comm]
    have hswap2 : ∑ x : X, ∑ r' : R, ∑ a : X × R, (if step a = (x, r') ∧ prev r' = r then p a else 0) =
        ∑ a : X × R, ∑ x : X, ∑ r' : R, (if step a = (x, r') ∧ prev r' = r then p a else 0) := by
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hswap2]
    have hcollapse : ∀ a : X × R,
        (∑ x : X, ∑ r' : R, (if step a = (x, r') ∧ prev r' = r then p a else 0)) =
          if a.2 = r then p a else 0 := by
      intro a
      rw [← Fintype.sum_prod_type' (fun x r' => if step a = (x, r') ∧ prev r' = r then p a else 0)]
      have huniq : (∑ q : X × R, if step a = q ∧ prev q.2 = r then p a else 0) =
          if prev (step a).2 = r then p a else 0 := by
        rw [Finset.sum_eq_single (step a)]
        · simp
        · intro q _ hqa
          simp [Ne.symm hqa]
        · intro hmem; exact absurd (Finset.mem_univ (step a)) hmem
      rw [huniq, hprev a]
    simp_rw [hcollapse]
    rw [Fintype.sum_prod_type (fun a : X × R => if a.2 = r then p a else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  calc
    shannonH (marginalR p)
        = ∑ r : R, negXLogX (marginalR p r) := rfl
    _ = ∑ r : R, negXLogX (∑ r' ∈ Finset.univ.filter (fun r' => prev r' = r),
          marginalR (pushStep step p) r') := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hfib r]
    _ ≤ ∑ r : R, ∑ r' ∈ Finset.univ.filter (fun r' => prev r' = r),
          negXLogX (marginalR (pushStep step p) r') := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact negXLogX_sum_le _ _ fun r' _ => hmarg_nonneg r'
    _ = ∑ r' : R, negXLogX (marginalR (pushStep step p) r') := by
          exact Finset.sum_fiberwise Finset.univ prev (fun r' => negXLogX (marginalR (pushStep step p) r'))
    _ = shannonH (marginalR (pushStep step p)) := rfl

end Entropy

end Physics.Thermo.RecordOnlyGains

#print axioms Physics.Thermo.RecordOnlyGains.joint_card_eq
#print axioms Physics.Thermo.RecordOnlyGains.record_card_nondec
#print axioms Physics.Thermo.RecordOnlyGains.joint_entropy_eq
#print axioms Physics.Thermo.RecordOnlyGains.record_entropy_mono
