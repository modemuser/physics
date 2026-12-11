import Mathlib
import Physics.SpaceTime.WalkOnLinksLaw
import Physics.SpaceTime.WalkLawRates
import Physics.SpaceTime.DispersionFromRule
import Physics.SpaceTime.WaveEquationOnLinks

/-!
# Ehrenfest relations on the model's rule in time

**Records:** none
**Shows:**
- *Finite-support preservation (`rule_preserves_finite_support`).* Any solution `p` of `DispersionFromRule.Rule` on `ℤ × (Fin 4 → ℤ)` whose initial slices `p 0`, `p 1` have finite support remains finitely supported at every tick `t : ℤ` (neighbour mean spreads support by at most one link step per tick).
- *Exact moments and uniform centroid motion.* For any finitely supported solution `p` of `DispersionFromRule.Rule`:
- Self-adjointness of `nbMean` against any weight (`finsum_mul_nbMean`) gives:
- `totalCount_second_diff`: `S(t+1) - 2 S(t) + S(t-1) = 0`, where `S(t) = ∑ᶠ v, p t v`.
- `firstMoment_second_diff`: `M_i(t+1) - 2 M_i(t) + M_i(t-1) = 0`, where `M_i(t) = ∑ᶠ v, v_i p(t, v)`.
**Does not show:**
- Potential / force equation `d⟨p⟩/dt = -⟨∇V⟩` (needs a position-dependent field on the net).
- Plancherel / stationary-phase theorem equating the quadratic `|ψ|²`-centroid velocity of a continuum `ℓ²(ℤ⁴)` wave packet directly to `∫ |c(P)|² ∇_P ω(P) dP` (finite superpositions of plane waves are not finitely supported on `ℤ⁴`, while `M_i(t)` is linear in `p` and probes `P = 0`).
- That the 8×8 coin matrix produces `cos ω = F` (`WalkOnLinksLaw` NOT-shown list).
- `hp : Rule p` and `hsupp : ∀ t, (Function.support (p t)).Finite` (free rule, finite support).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.EhrenfestOnTheRule

open Real Finset
open Physics.SpaceTime.WalkOnLinksLaw
open Physics.SpaceTime.WalkLawRates
open Physics.SpaceTime.DispersionFromRule
open Physics.SpaceTime.WaveEquationOnLinks

/-! ### 1. Finite-support preservation for `DispersionFromRule.Rule` -/

lemma nbMean_support_subset (g : (Fin 4 → ℤ) → ℝ)
    (hg : (Function.support g).Finite) :
    (Function.support (nbMean g)).Finite := by
  have hsub : Function.support (nbMean g) ⊆
      ⋃ i : Fin 4, ((fun u => u - e i) '' Function.support g ∪
        (fun u => u + e i) '' Function.support g) := by
    intro v hv
    rw [Function.mem_support] at hv
    unfold nbMean at hv
    have hsum : ∑ i : Fin 4, (g (v + e i) + g (v - e i)) ≠ 0 := by
      intro hz; apply hv; rw [hz, mul_zero]
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    rw [Set.mem_iUnion]
    refine ⟨i, ?_⟩
    by_cases h1 : g (v + e i) ≠ 0
    · left
      refine ⟨v + e i, h1, ?_⟩
      abel
    · right
      have h2 : g (v - e i) ≠ 0 := by
        intro h2; apply hi; push Not at h1; rw [h1, h2, add_zero]
      refine ⟨v - e i, h2, ?_⟩
      abel
  refine Set.Finite.subset ?_ hsub
  refine Set.finite_iUnion fun i => ?_
  exact (hg.image _).union (hg.image _)

private lemma support_sub_subset {α : Type*} (f g : α → ℝ)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    (Function.support (fun x => f x - g x)).Finite := by
  refine (hf.union hg).subset ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  apply hx
  rw [hnot.1, hnot.2, sub_zero]

private lemma support_two_mul_subset {α : Type*} (f : α → ℝ)
    (hf : (Function.support f).Finite) :
    (Function.support (fun x => 2 * f x)).Finite := by
  refine hf.subset ?_
  intro x hx
  rw [Function.mem_support] at hx ⊢
  intro h0; apply hx; rw [h0, mul_zero]

lemma rule_step_up_support (p : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p) (t : ℤ)
    (ht : (Function.support (p t)).Finite)
    (htm : (Function.support (p (t - 1))).Finite) :
    (Function.support (p (t + 1))).Finite := by
  have hfun : p (t + 1) = fun v => 2 * nbMean (p t) v - p (t - 1) v := by
    funext v; linarith [hp t v]
  rw [hfun]
  exact support_sub_subset _ _ (support_two_mul_subset _ (nbMean_support_subset _ ht)) htm

lemma rule_step_down_support (p : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p) (t : ℤ)
    (ht : (Function.support (p t)).Finite)
    (htp : (Function.support (p (t + 1))).Finite) :
    (Function.support (p (t - 1))).Finite := by
  have hfun : p (t - 1) = fun v => 2 * nbMean (p t) v - p (t + 1) v := by
    funext v; linarith [hp t v]
  rw [hfun]
  exact support_sub_subset _ _ (support_two_mul_subset _ (nbMean_support_subset _ ht)) htp

theorem rule_preserves_finite_support (p : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p)
    (h0 : (Function.support (p 0)).Finite) (h1 : (Function.support (p 1)).Finite) :
    ∀ t : ℤ, (Function.support (p t)).Finite := by
  have hpos : ∀ n : ℕ,
      (Function.support (p (n : ℤ))).Finite ∧
      (Function.support (p ((n : ℤ) + 1))).Finite := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hup := rule_step_up_support p hp ((n : ℤ) + 1) ih.2 (by simpa using ih.1)
      simpa [add_assoc] using hup
  have hneg : ∀ n : ℕ,
      (Function.support (p (-(n : ℤ)))).Finite ∧
      (Function.support (p (1 - (n : ℤ)))).Finite := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      have hd := rule_step_down_support p hp (-(n : ℤ)) ih.1 (by
        have heq : -(n : ℤ) + 1 = 1 - (n : ℤ) := by ring
        rw [heq]; exact ih.2)
      have heq1 : -(↑(n + 1) : ℤ) = -(n : ℤ) - 1 := by push_cast; ring
      have heq2 : 1 - (↑(n + 1) : ℤ) = -(n : ℤ) := by push_cast; ring
      rw [heq1, heq2]
      exact ⟨hd, ih.1⟩
  intro t
  cases t with
  | ofNat n => exact (hpos n).1
  | negSucc n =>
    have heq : Int.negSucc n = -(↑(n + 1) : ℤ) := rfl
    rw [heq]
    exact (hneg (n + 1)).1

/-! ### 2. Moments and uniform centroid motion for finitely supported `Rule` solutions -/

/-- Total count `S(t) = ∑ v, p(t, v)`. -/
noncomputable def totalCount (p : ℤ → (Fin 4 → ℤ) → ℝ) (t : ℤ) : ℝ :=
  ∑ᶠ v : Fin 4 → ℤ, p t v

/-- First moment along link axis `i`: `M_i(t) = ∑ v, v_i p(t, v)`. -/
noncomputable def firstMoment (p : ℤ → (Fin 4 → ℤ) → ℝ) (t : ℤ) (i : Fin 4) : ℝ :=
  ∑ᶠ v : Fin 4 → ℤ, (v i : ℝ) * p t v

/-- Second moment along link axis `i`: `Q_i(t) = ∑ v, v_i² p(t, v)`. -/
noncomputable def secondMoment (p : ℤ → (Fin 4 → ℤ) → ℝ) (t : ℤ) (i : Fin 4) : ℝ :=
  ∑ᶠ v : Fin 4 → ℤ, (v i : ℝ) ^ 2 * p t v

/-- First moment of the space coordinate `WE.xx v k`. -/
noncomputable def spaceMoment (p : ℤ → (Fin 4 → ℤ) → ℝ) (t : ℤ) (k : Fin 3) : ℝ :=
  ∑ᶠ v : Fin 4 → ℤ, xx v k * p t v

/-- First moment of the lattice proper time `WE.Tt v`. -/
noncomputable def properTimeMoment (p : ℤ → (Fin 4 → ℤ) → ℝ) (t : ℤ) : ℝ :=
  ∑ᶠ v : Fin 4 → ℤ, Tt v * p t v

private lemma fin_mul_g_support {M : Type*} [MulZeroClass M]
    (w g : (Fin 4 → ℤ) → M)
    (hg : (Function.support g).Finite) :
    (Function.support (fun v => w v * g v)).Finite := by
  refine hg.subset ?_
  intro v hv
  rw [Function.mem_support] at hv ⊢
  intro h0; apply hv; rw [h0, mul_zero]

private lemma support_add_finite {α β : Type*} [AddZeroClass β] {f g : α → β}
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    (Function.support (fun x => f x + g x)).Finite := by
  refine (hf.union hg).subset ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  apply hx
  rw [hnot.1, hnot.2, add_zero]

private lemma finsum_const_mul (r : ℝ) {f : (Fin 4 → ℤ) → ℝ}
    (hf : (Function.support f).Finite) :
    ∑ᶠ v : Fin 4 → ℤ, r * f v = r * ∑ᶠ v : Fin 4 → ℤ, f v := by
  set S := hf.toFinset
  have h1 : ∑ᶠ v : Fin 4 → ℤ, r * f v = ∑ v ∈ S, r * f v := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    dsimp [S]
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0; apply hv; show r * f v = 0; rw [h0, mul_zero]
  have h2 : ∑ᶠ v : Fin 4 → ℤ, f v = ∑ v ∈ S, f v := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    dsimp [S]
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact hv
  rw [h1, h2, Finset.mul_sum]

private lemma finsum_const_mulℂ (r : ℂ) {f : (Fin 4 → ℤ) → ℂ}
    (hf : (Function.support f).Finite) :
    ∑ᶠ v : Fin 4 → ℤ, r * f v = r * ∑ᶠ v : Fin 4 → ℤ, f v := by
  set S := hf.toFinset
  have h1 : ∑ᶠ v : Fin 4 → ℤ, r * f v = ∑ v ∈ S, r * f v := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    dsimp [S]
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0; apply hv; show r * f v = 0; rw [h0, mul_zero]
  have h2 : ∑ᶠ v : Fin 4 → ℤ, f v = ∑ v ∈ S, f v := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    dsimp [S]
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact hv
  rw [h1, h2, Finset.mul_sum]

private lemma finsum_sum_fin4 (f : Fin 4 → (Fin 4 → ℤ) → ℝ)
    (hf : ∀ j : Fin 4, (Function.support (f j)).Finite) :
    ∑ᶠ v : Fin 4 → ℤ, ∑ j : Fin 4, f j v = ∑ j : Fin 4, ∑ᶠ v : Fin 4 → ℤ, f j v := by
  simp only [Fin.sum_univ_four]
  have h01 := support_add_finite (hf 0) (hf 1)
  have h012 := support_add_finite h01 (hf 2)
  rw [finsum_add_distrib h012 (hf 3), finsum_add_distrib h01 (hf 2),
    finsum_add_distrib (hf 0) (hf 1)]

private lemma finsum_sum_fin4ℂ (f : Fin 4 → (Fin 4 → ℤ) → ℂ)
    (hf : ∀ j : Fin 4, (Function.support (f j)).Finite) :
    ∑ᶠ v : Fin 4 → ℤ, ∑ j : Fin 4, f j v = ∑ j : Fin 4, ∑ᶠ v : Fin 4 → ℤ, f j v := by
  simp only [Fin.sum_univ_four]
  have h01 := support_add_finite (hf 0) (hf 1)
  have h012 := support_add_finite h01 (hf 2)
  rw [finsum_add_distrib h012 (hf 3), finsum_add_distrib h01 (hf 2),
    finsum_add_distrib (hf 0) (hf 1)]

private lemma fin_shift_mul_support (w g : (Fin 4 → ℤ) → ℝ)
    (hg : (Function.support g).Finite) (a : Fin 4 → ℤ) :
    (Function.support (fun v => w v * g (v + a))).Finite := by
  refine (hg.image (fun u => u - a)).subset ?_
  intro v hv
  rw [Function.mem_support] at hv
  have hga : g (v + a) ≠ 0 := by
    intro h0; apply hv; rw [h0, mul_zero]
  exact ⟨v + a, hga, by abel⟩

/-- Self-adjointness of `nbMean` for any real weight `w` against a finitely supported `g`. -/
lemma finsum_mul_nbMean (w g : (Fin 4 → ℤ) → ℝ) (hg : (Function.support g).Finite) :
    ∑ᶠ v : Fin 4 → ℤ, w v * nbMean g v = ∑ᶠ u : Fin 4 → ℤ, nbMean w u * g u := by
  have h1 : (fun v => w v * nbMean g v) =
      fun v => (1 / 8 : ℝ) * ∑ j : Fin 4, (w v * g (v + e j) + w v * g (v - e j)) := by
    funext v; unfold nbMean; simp only [Fin.sum_univ_four]; ring
  have h2 : (fun u => nbMean w u * g u) =
      fun u => (1 / 8 : ℝ) * ∑ j : Fin 4, (w (u - e j) * g u + w (u + e j) * g u) := by
    funext u; unfold nbMean; simp only [Fin.sum_univ_four]; ring
  rw [h1, h2]
  have hs_add : ∀ j : Fin 4,
      (Function.support (fun v => w v * g (v + e j))).Finite :=
    fun j => fin_shift_mul_support w g hg (e j)
  have hs_sub : ∀ j : Fin 4,
      (Function.support (fun v => w v * g (v - e j))).Finite :=
    fun j => by simpa [sub_eq_add_neg] using fin_shift_mul_support w g hg (-e j)
  have hs_sum : ∀ j : Fin 4,
      (Function.support (fun v => w v * g (v + e j) + w v * g (v - e j))).Finite :=
    fun j => support_add_finite (hs_add j) (hs_sub j)
  have hs_all : (Function.support (fun v =>
      ∑ j : Fin 4, (w v * g (v + e j) + w v * g (v - e j)))).Finite := by
    simp only [Fin.sum_univ_four]
    exact support_add_finite (support_add_finite (support_add_finite (hs_sum 0) (hs_sum 1))
      (hs_sum 2)) (hs_sum 3)
  have hu_add : ∀ j : Fin 4,
      (Function.support (fun u => w (u + e j) * g u)).Finite :=
    fun j => fin_mul_g_support (fun u => w (u + e j)) g hg
  have hu_sub : ∀ j : Fin 4,
      (Function.support (fun u => w (u - e j) * g u)).Finite :=
    fun j => fin_mul_g_support (fun u => w (u - e j)) g hg
  have hu_sum : ∀ j : Fin 4,
      (Function.support (fun u => w (u - e j) * g u + w (u + e j) * g u)).Finite :=
    fun j => support_add_finite (hu_sub j) (hu_add j)
  have hu_all : (Function.support (fun u =>
      ∑ j : Fin 4, (w (u - e j) * g u + w (u + e j) * g u))).Finite := by
    simp only [Fin.sum_univ_four]
    exact support_add_finite (support_add_finite (support_add_finite (hu_sum 0) (hu_sum 1))
      (hu_sum 2)) (hu_sum 3)
  rw [finsum_const_mul (1 / 8 : ℝ) hs_all, finsum_const_mul (1 / 8 : ℝ) hu_all]
  congr 1
  rw [finsum_sum_fin4 (fun j v => w v * g (v + e j) + w v * g (v - e j)) hs_sum,
    finsum_sum_fin4 (fun j u => w (u - e j) * g u + w (u + e j) * g u) hu_sum]
  have hterm : ∀ j : Fin 4,
      ∑ᶠ v : Fin 4 → ℤ, (w v * g (v + e j) + w v * g (v - e j)) =
      ∑ᶠ u : Fin 4 → ℤ, (w (u - e j) * g u + w (u + e j) * g u) := by
    intro j
    rw [finsum_add_distrib (hs_add j) (hs_sub j), finsum_add_distrib (hu_sub j) (hu_add j)]
    congr 1
    · rw [← finsum_comp_equiv (Equiv.subRight (e j))]
      exact finsum_congr fun u => by simp
    · rw [← finsum_comp_equiv (Equiv.addRight (e j))]
      exact finsum_congr fun u => by simp
  exact Finset.sum_congr rfl fun j _ => hterm j

/-- General weighted moment recurrence for any `Rule` solution `p`. -/
lemma weighted_moment_recurrence (w : (Fin 4 → ℤ) → ℝ) (p : ℤ → (Fin 4 → ℤ) → ℝ)
    (hp : Rule p) (hsupp : ∀ t, (Function.support (p t)).Finite) (t : ℤ) :
    (∑ᶠ v, w v * p (t + 1) v) + (∑ᶠ v, w v * p (t - 1) v) =
      2 * ∑ᶠ u, nbMean w u * p t u := by
  have hs1 := fin_mul_g_support w (p (t + 1)) (hsupp (t + 1))
  have hs2 := fin_mul_g_support w (p (t - 1)) (hsupp (t - 1))
  rw [← finsum_add_distrib hs1 hs2]
  have hpt : (fun v => w v * p (t + 1) v + w v * p (t - 1) v) =
      fun v => 2 * (w v * nbMean (p t) v) := by
    funext v
    have h := hp t v
    linear_combination w v * h
  rw [hpt]
  have hsnb := fin_mul_g_support w (nbMean (p t)) (nbMean_support_subset _ (hsupp t))
  rw [finsum_const_mul (2 : ℝ) hsnb, finsum_mul_nbMean w (p t) (hsupp t)]

lemma nbMean_const_one (u : Fin 4 → ℤ) : nbMean (fun _ => (1 : ℝ)) u = 1 := by
  unfold nbMean; simp; norm_num

lemma nbMean_coord (i : Fin 4) (u : Fin 4 → ℤ) :
    nbMean (fun v : Fin 4 → ℤ => (v i : ℝ)) u = (u i : ℝ) := by
  unfold nbMean e
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  fin_cases i <;> simp <;> ring

lemma nbMean_coord_sq (i : Fin 4) (u : Fin 4 → ℤ) :
    nbMean (fun v : Fin 4 → ℤ => (v i : ℝ) ^ 2) u = (u i : ℝ) ^ 2 + 1 / 4 := by
  unfold nbMean e
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  fin_cases i <;> simp <;> ring

lemma nbMean_xx (k : Fin 3) (u : Fin 4 → ℤ) :
    nbMean (fun v => xx v k) u = xx u k := by
  unfold xx nbMean e
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  simp
  ring

lemma nbMean_Tt (u : Fin 4 → ℤ) :
    nbMean Tt u = Tt u := by
  unfold Tt nbMean e
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  simp
  ring

theorem totalCount_second_diff (p : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p)
    (hsupp : ∀ t, (Function.support (p t)).Finite) (t : ℤ) :
    totalCount p (t + 1) - 2 * totalCount p t + totalCount p (t - 1) = 0 := by
  have h := weighted_moment_recurrence (fun _ => 1) p hp hsupp t
  simp only [one_mul, nbMean_const_one] at h
  unfold totalCount
  linarith

theorem firstMoment_second_diff (p : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p)
    (hsupp : ∀ t, (Function.support (p t)).Finite) (t : ℤ) (i : Fin 4) :
    firstMoment p (t + 1) i - 2 * firstMoment p t i + firstMoment p (t - 1) i = 0 := by
  have h := weighted_moment_recurrence (fun v => (v i : ℝ)) p hp hsupp t
  simp only [nbMean_coord] at h
  unfold firstMoment
  linarith

theorem spaceMoment_second_diff (p : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p)
    (hsupp : ∀ t, (Function.support (p t)).Finite) (t : ℤ) (k : Fin 3) :
    spaceMoment p (t + 1) k - 2 * spaceMoment p t k + spaceMoment p (t - 1) k = 0 := by
  have h := weighted_moment_recurrence (fun v => xx v k) p hp hsupp t
  simp only [nbMean_xx] at h
  unfold spaceMoment
  linarith

theorem properTimeMoment_second_diff (p : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p)
    (hsupp : ∀ t, (Function.support (p t)).Finite) (t : ℤ) :
    properTimeMoment p (t + 1) - 2 * properTimeMoment p t + properTimeMoment p (t - 1) = 0 := by
  have h := weighted_moment_recurrence Tt p hp hsupp t
  simp only [nbMean_Tt] at h
  unfold properTimeMoment
  linarith

theorem secondMoment_second_diff (p : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p)
    (hsupp : ∀ t, (Function.support (p t)).Finite) (t : ℤ) (i : Fin 4) :
    secondMoment p (t + 1) i - 2 * secondMoment p t i + secondMoment p (t - 1) i =
      (1 / 2) * totalCount p t := by
  have h := weighted_moment_recurrence (fun v => (v i : ℝ) ^ 2) p hp hsupp t
  have hrhs : (fun u : Fin 4 → ℤ => nbMean (fun v => (v i : ℝ) ^ 2) u * p t u) =
      fun u => (u i : ℝ) ^ 2 * p t u + (1 / 4) * p t u := by
    funext u; rw [nbMean_coord_sq]; ring
  rw [hrhs] at h
  have hq := fin_mul_g_support (fun u : Fin 4 → ℤ => (u i : ℝ) ^ 2) (p t) (hsupp t)
  have hs := fin_mul_g_support (fun _ => (1 / 4 : ℝ)) (p t) (hsupp t)
  rw [finsum_add_distrib hq hs, finsum_const_mul (1 / 4 : ℝ) (hsupp t)] at h
  unfold secondMoment totalCount
  linarith

lemma second_diff_const_quadratic (f : ℤ → ℝ) (c : ℝ)
    (h : ∀ t : ℤ, f (t + 1) - 2 * f t + f (t - 1) = c) (t : ℤ) :
    f t = f 0 + (t : ℝ) * (f 1 - f 0) + ((t : ℝ) * ((t : ℝ) - 1) / 2) * c := by
  have hpos : ∀ n : ℕ,
      f (n : ℤ) = f 0 + (n : ℝ) * (f 1 - f 0) + ((n : ℝ) * ((n : ℝ) - 1) / 2) * c ∧
      f ((n : ℤ) + 1) = f 0 + ((n : ℝ) + 1) * (f 1 - f 0) +
        (((n : ℝ) + 1) * (n : ℝ) / 2) * c := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_add, zero_sub, zero_div, add_zero]
      exact ⟨by simp, by simp⟩
    | succ n ih =>
      refine ⟨by simpa [Nat.cast_succ] using ih.2, ?_⟩
      have hs := h ((n : ℤ) + 1)
      have heq2 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
      rw [heq2] at hs
      have hlin : f ((n : ℤ) + 1 + 1) = 2 * f ((n : ℤ) + 1) - f (n : ℤ) + c := by linarith
      have heq1 : (↑(n + 1) : ℤ) + 1 = (n : ℤ) + 1 + 1 := by push_cast; ring
      rw [heq1, hlin, ih.1, ih.2]
      push_cast; ring
  have hneg : ∀ n : ℕ,
      f (-(n : ℤ)) = f 0 + (-(n : ℝ)) * (f 1 - f 0) + ((-(n : ℝ)) * (-(n : ℝ) - 1) / 2) * c ∧
      f (1 - (n : ℤ)) = f 0 + (1 - (n : ℝ)) * (f 1 - f 0) +
        ((1 - (n : ℝ)) * (-(n : ℝ)) / 2) * c := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zero_mul, sub_zero, zero_div, add_zero]
      exact ⟨by simp, by simp⟩
    | succ n ih =>
      have hs := h (-(n : ℤ))
      have heq1 : -(n : ℤ) + 1 = 1 - (n : ℤ) := by ring
      have heq2 : -(n : ℤ) - 1 = -(↑(n + 1) : ℤ) := by push_cast; ring
      rw [heq1, heq2] at hs
      have hlin : f (-(↑(n + 1) : ℤ)) = 2 * f (-(n : ℤ)) - f (1 - (n : ℤ)) + c := by linarith
      have heq3 : 1 - (↑(n + 1) : ℤ) = -(n : ℤ) := by push_cast; ring
      refine ⟨?_, ?_⟩
      · rw [hlin, ih.1, ih.2]
        push_cast; ring
      · rw [heq3, ih.1]
        push_cast; ring
  cases t with
  | ofNat n => exact (hpos n).1
  | negSucc n =>
    have heq : Int.negSucc n = -(↑(n + 1) : ℤ) := rfl
    rw [heq]
    simpa using (hneg (n + 1)).1

lemma affine_of_second_diff_zero (f : ℤ → ℝ)
    (h : ∀ t : ℤ, f (t + 1) - 2 * f t + f (t - 1) = 0) (t : ℤ) :
    f t = f 0 + (t : ℝ) * (f 1 - f 0) := by
  have hq := second_diff_const_quadratic f 0 h t
  linarith

theorem centroid_uniform_motion (p : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p)
    (hsupp : ∀ t, (Function.support (p t)).Finite)
    (hS : totalCount p 1 = totalCount p 0) (hS0 : totalCount p 0 ≠ 0)
    (t : ℤ) (i : Fin 4) :
    totalCount p t = totalCount p 0 ∧
    firstMoment p t i / totalCount p t =
      firstMoment p 0 i / totalCount p 0 +
        (t : ℝ) * ((firstMoment p 1 i - firstMoment p 0 i) / totalCount p 0) ∧
    secondMoment p t i =
      secondMoment p 0 i + (t : ℝ) * (secondMoment p 1 i - secondMoment p 0 i) +
        ((t : ℝ) * ((t : ℝ) - 1) / 4) * totalCount p 0 := by
  have hSt : totalCount p t = totalCount p 0 := by
    have ha := affine_of_second_diff_zero (totalCount p) (totalCount_second_diff p hp hsupp) t
    rw [hS, sub_self, mul_zero, add_zero] at ha
    exact ha
  have hMt : firstMoment p t i =
      firstMoment p 0 i + (t : ℝ) * (firstMoment p 1 i - firstMoment p 0 i) :=
    affine_of_second_diff_zero (fun s => firstMoment p s i)
      (fun s => firstMoment_second_diff p hp hsupp s i) t
  have hQt : secondMoment p t i =
      secondMoment p 0 i + (t : ℝ) * (secondMoment p 1 i - secondMoment p 0 i) +
        ((t : ℝ) * ((t : ℝ) - 1) / 4) * totalCount p 0 := by
    have hq := second_diff_const_quadratic (fun s => secondMoment p s i)
      ((1 / 2) * totalCount p 0) (fun s => by
        have hs := secondMoment_second_diff p hp hsupp s i
        have hSs : totalCount p s = totalCount p 0 := by
          have ha := affine_of_second_diff_zero (totalCount p) (totalCount_second_diff p hp hsupp) s
          rw [hS, sub_self, mul_zero, add_zero] at ha
          exact ha
        rw [hSs] at hs
        exact hs) t
    linarith
  refine ⟨hSt, ?_, hQt⟩
  rw [hSt, hMt]
  field_simp

/-! ### 3. Discrete Fourier transform of finitely supported `Rule` solutions -/

/-- Discrete space Fourier transform of `p` at time `t` and link momenta `P : Fin 4 → ℝ`. -/
noncomputable def pHat (p : ℤ → (Fin 4 → ℤ) → ℝ) (t : ℤ) (P : Fin 4 → ℝ) : ℂ :=
  ∑ᶠ v : Fin 4 → ℤ,
    (p t v : ℂ) * Complex.exp (-Complex.I * ∑ i : Fin 4, (P i : ℂ) * (v i : ℂ))

private lemma fin_shift_mul_supportℂ (w : (Fin 4 → ℤ) → ℂ) (g : (Fin 4 → ℤ) → ℝ)
    (hg : (Function.support g).Finite) (a : Fin 4 → ℤ) :
    (Function.support (fun v => (g (v + a) : ℂ) * w v)).Finite := by
  refine (hg.image (fun u => u - a)).subset ?_
  intro v hv
  rw [Function.mem_support] at hv
  have hga : g (v + a) ≠ 0 := by
    intro h0; apply hv; rw [h0]; simp
  exact ⟨v + a, hga, by abel⟩

private lemma fin_mul_g_supportℂ (w : (Fin 4 → ℤ) → ℂ) (g : (Fin 4 → ℤ) → ℝ)
    (hg : (Function.support g).Finite) :
    (Function.support (fun v => (g v : ℂ) * w v)).Finite := by
  refine hg.subset ?_
  intro v hv
  rw [Function.mem_support] at hv ⊢
  intro h0; apply hv; rw [h0]; simp

theorem pHat_recurrence (p : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p)
    (hsupp : ∀ t, (Function.support (p t)).Finite) (t : ℤ) (P : Fin 4 → ℝ) :
    pHat p (t + 1) P + pHat p (t - 1) P = 2 * (FP P : ℂ) * pHat p t P := by
  let w : (Fin 4 → ℤ) → ℂ :=
    fun v => Complex.exp (-Complex.I * ∑ i : Fin 4, (P i : ℂ) * (v i : ℂ))
  have hs1 := fin_mul_g_supportℂ w (p (t + 1)) (hsupp (t + 1))
  have hs2 := fin_mul_g_supportℂ w (p (t - 1)) (hsupp (t - 1))
  have hlhs : pHat p (t + 1) P + pHat p (t - 1) P =
      ∑ᶠ v, ((p (t + 1) v : ℂ) * w v + (p (t - 1) v : ℂ) * w v) :=
    (finsum_add_distrib hs1 hs2).symm
  rw [hlhs]
  have hr : (fun v => (p (t + 1) v : ℂ) * w v + (p (t - 1) v : ℂ) * w v) =
      fun v => (2 : ℂ) * ((nbMean (p t) v : ℂ) * w v) := by
    funext v
    have h := congrArg (Complex.ofReal) (hp t v)
    push_cast at h
    linear_combination w v * h
  rw [hr]
  have hsnb := fin_mul_g_supportℂ w (nbMean (p t)) (nbMean_support_subset _ (hsupp t))
  rw [finsum_const_mulℂ (2 : ℂ) hsnb]
  change (2 : ℂ) * ∑ᶠ v, (nbMean (p t) v : ℂ) * w v = 2 * (FP P : ℂ) * pHat p t P
  have hnb : (fun v => (nbMean (p t) v : ℂ) * w v) =
      fun v => (1 / 8 : ℂ) * ∑ j : Fin 4,
        ((p t (v + e j) : ℂ) * w v + (p t (v - e j) : ℂ) * w v) := by
    funext v; unfold nbMean; push_cast; simp only [Fin.sum_univ_four]; ring
  rw [hnb]
  have hs_add : ∀ j : Fin 4,
      (Function.support (fun v => (p t (v + e j) : ℂ) * w v)).Finite :=
    fun j => fin_shift_mul_supportℂ w (p t) (hsupp t) (e j)
  have hs_sub : ∀ j : Fin 4,
      (Function.support (fun v => (p t (v - e j) : ℂ) * w v)).Finite :=
    fun j => by simpa [sub_eq_add_neg] using fin_shift_mul_supportℂ w (p t) (hsupp t) (-e j)
  have hs_sum : ∀ j : Fin 4,
      (Function.support (fun v => (p t (v + e j) : ℂ) * w v + (p t (v - e j) : ℂ) * w v)).Finite :=
    fun j => support_add_finite (hs_add j) (hs_sub j)
  have hs_all : (Function.support (fun v =>
      ∑ j : Fin 4, ((p t (v + e j) : ℂ) * w v + (p t (v - e j) : ℂ) * w v))).Finite := by
    simp only [Fin.sum_univ_four]
    exact support_add_finite (support_add_finite (support_add_finite (hs_sum 0) (hs_sum 1))
      (hs_sum 2)) (hs_sum 3)
  rw [finsum_const_mulℂ (1 / 8 : ℂ) hs_all]
  change (2 : ℂ) * ((1 / 8 : ℂ) * ∑ᶠ v,
      ∑ j : Fin 4, ((p t (v + e j) : ℂ) * w v + (p t (v - e j) : ℂ) * w v)) =
    2 * (FP P : ℂ) * pHat p t P
  rw [finsum_sum_fin4ℂ (fun j v => (p t (v + e j) : ℂ) * w v + (p t (v - e j) : ℂ) * w v) hs_sum]
  have hw_add : ∀ j : Fin 4, ∀ u : Fin 4 → ℤ,
      w (u - e j) = Complex.exp (Complex.I * (P j : ℂ)) * w u := by
    intro j u
    dsimp [w]
    rw [← Complex.exp_add]
    congr 1
    have hsum : ∑ i : Fin 4, (P i : ℂ) * ((u i - e j i : ℤ) : ℂ) =
        (∑ i : Fin 4, (P i : ℂ) * (u i : ℂ)) - (P j : ℂ) := by
      unfold e
      simp only [Fin.sum_univ_four, Pi.single_apply, Int.cast_sub]
      fin_cases j <;> simp <;> ring
    change -Complex.I * ∑ i : Fin 4, (P i : ℂ) * ((u i - e j i : ℤ) : ℂ) = _
    rw [hsum]
    ring
  have hw_sub : ∀ j : Fin 4, ∀ u : Fin 4 → ℤ,
      w (u + e j) = Complex.exp (-Complex.I * (P j : ℂ)) * w u := by
    intro j u
    dsimp [w]
    rw [← Complex.exp_add]
    congr 1
    have hsum : ∑ i : Fin 4, (P i : ℂ) * ((u i + e j i : ℤ) : ℂ) =
        (∑ i : Fin 4, (P i : ℂ) * (u i : ℂ)) + (P j : ℂ) := by
      unfold e
      simp only [Fin.sum_univ_four, Pi.single_apply, Int.cast_add]
      fin_cases j <;> simp <;> ring
    change -Complex.I * ∑ i : Fin 4, (P i : ℂ) * ((u i + e j i : ℤ) : ℂ) = _
    rw [hsum]
    ring
  have hterm : ∀ j : Fin 4,
      ∑ᶠ v : Fin 4 → ℤ, ((p t (v + e j) : ℂ) * w v + (p t (v - e j) : ℂ) * w v) =
      2 * (Real.cos (P j) : ℂ) * pHat p t P := by
    intro j
    rw [finsum_add_distrib (hs_add j) (hs_sub j)]
    have ha : ∑ᶠ v : Fin 4 → ℤ, (p t (v + e j) : ℂ) * w v =
        Complex.exp (Complex.I * (P j : ℂ)) * pHat p t P := by
      rw [← finsum_comp_equiv (Equiv.subRight (e j))]
      have hcon : (fun u => (p t (u - e j + e j) : ℂ) * w (u - e j)) =
          fun u => Complex.exp (Complex.I * (P j : ℂ)) * ((p t u : ℂ) * w u) := by
        funext u
        simp only [sub_add_cancel, hw_add j u]
        ring
      rw [finsum_congr fun u => by
        simpa [Equiv.subRight_apply] using congrFun hcon u]
      rw [finsum_const_mulℂ (Complex.exp (Complex.I * (P j : ℂ)))
        (fin_mul_g_supportℂ w (p t) (hsupp t))]
      rfl
    have hb : ∑ᶠ v : Fin 4 → ℤ, (p t (v - e j) : ℂ) * w v =
        Complex.exp (-Complex.I * (P j : ℂ)) * pHat p t P := by
      rw [← finsum_comp_equiv (Equiv.addRight (e j))]
      have hcon : (fun u => (p t (u + e j - e j) : ℂ) * w (u + e j)) =
          fun u => Complex.exp (-Complex.I * (P j : ℂ)) * ((p t u : ℂ) * w u) := by
        funext u
        simp only [add_sub_cancel_right, hw_sub j u]
        ring
      rw [finsum_congr fun u => by simp only [Equiv.coe_addRight]; exact congrFun hcon u]
      rw [finsum_const_mulℂ (Complex.exp (-Complex.I * (P j : ℂ)))
        (fin_mul_g_supportℂ w (p t) (hsupp t))]
      rfl
    rw [ha, hb]
    have hcos : Complex.exp (Complex.I * (P j : ℂ)) + Complex.exp (-Complex.I * (P j : ℂ)) =
        2 * (Real.cos (P j) : ℂ) := by
      have hexp : ∀ r : ℝ,
          Complex.exp ((r : ℂ) * Complex.I) = (Real.cos r : ℂ) + (Real.sin r : ℂ) * Complex.I := by
        intro r
        apply Complex.ext
        · simp [Complex.exp_ofReal_mul_I_re, Complex.cos_ofReal_re]
        · simp [Complex.exp_ofReal_mul_I_im, Complex.sin_ofReal_re]
      rw [show Complex.I * (P j : ℂ) = ((P j : ℝ) : ℂ) * Complex.I by ring,
        show -Complex.I * (P j : ℂ) = ((-P j : ℝ) : ℂ) * Complex.I by push_cast; ring,
        hexp (P j), hexp (-P j), Real.cos_neg, Real.sin_neg]
      push_cast; ring
    linear_combination pHat p t P * hcos
  simp only [Fin.sum_univ_four]
  rw [hterm 0, hterm 1, hterm 2, hterm 3]
  unfold FP
  simp only [Fin.sum_univ_four]
  push_cast
  ring

theorem pHat_zero (p : ℤ → (Fin 4 → ℤ) → ℝ) (hsupp : ∀ t, (Function.support (p t)).Finite)
    (t : ℤ) :
    pHat p t 0 = (totalCount p t : ℂ) := by
  unfold pHat totalCount
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero,
    Complex.exp_zero, mul_one]
  set S := (hsupp t).toFinset
  have hS1 : ∑ᶠ v : Fin 4 → ℤ, (p t v : ℂ) = ∑ v ∈ S, (p t v : ℂ) := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    dsimp [S]
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0; apply hv; dsimp; rw [h0, Complex.ofReal_zero]
  have hS2 : ∑ᶠ v : Fin 4 → ℤ, p t v = ∑ v ∈ S, p t v := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    dsimp [S]
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact hv
  rw [hS1, hS2]
  push_cast
  rfl

theorem hasDerivAt_pHat_zero (p : ℤ → (Fin 4 → ℤ) → ℝ)
    (hsupp : ∀ t, (Function.support (p t)).Finite) (t : ℤ) (i : Fin 4) :
    HasDerivAt (fun s : ℝ => pHat p t (Function.update 0 i s))
      (-Complex.I * (firstMoment p t i : ℂ)) 0 := by
  set S := (hsupp t).toFinset
  have hfun : (fun s : ℝ => pHat p t (Function.update 0 i s)) =
      fun s : ℝ => ∑ v ∈ S, (p t v : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (v i : ℂ)) := by
    funext s
    unfold pHat
    have hsum_eq : ∀ v : Fin 4 → ℤ,
        ∑ j : Fin 4, ((Function.update (0 : Fin 4 → ℝ) i s j : ℝ) : ℂ) * (v j : ℂ) =
          (s : ℂ) * (v i : ℂ) := by
      intro v
      simp only [Fin.sum_univ_four, Function.update_apply]
      fin_cases i <;> simp
    have heq_fn : (fun v : Fin 4 → ℤ => (p t v : ℂ) *
        Complex.exp (-Complex.I * ∑ j : Fin 4, ((Function.update (0 : Fin 4 → ℝ) i s j : ℝ) : ℂ) * (v j : ℂ))) =
        fun v => (p t v : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (v i : ℂ)) := by
      funext v; rw [hsum_eq v]; ring_nf
    rw [heq_fn]
    apply finsum_eq_sum_of_support_subset
    intro v hv
    dsimp [S]
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0; apply hv; dsimp; rw [h0]; simp
  rw [hfun]
  have hterm : ∀ v ∈ S, HasDerivAt
      (fun s : ℝ => (p t v : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (v i : ℂ)))
      (-Complex.I * ((v i : ℝ) * p t v : ℂ)) 0 := by
    intro v _
    have hlin : HasDerivAt (fun s : ℝ => -Complex.I * (s : ℂ) * (v i : ℂ))
        (-Complex.I * (1 : ℂ) * (v i : ℂ)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
      exact (h1.const_mul (-Complex.I)).mul_const (v i : ℂ)
    have hexp := hlin.cexp
    have hmul := hexp.const_mul (p t v : ℂ)
    convert hmul using 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    push_cast; ring
  have hsum := HasDerivAt.sum hterm
  have hM : firstMoment p t i = ∑ v ∈ S, (v i : ℝ) * p t v := by
    unfold firstMoment
    apply finsum_eq_sum_of_support_subset
    intro v hv
    dsimp [S]
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact fun h0 => hv (by dsimp; rw [h0, mul_zero])
  convert hsum using 1
  · funext s; simp
  · rw [hM]
    push_cast
    rw [Finset.mul_sum]

/-! ### 4. Plane-wave superpositions, group velocity, and momentum-velocity relation -/

/-- Complex plane-wave superposition on `(t, v) ∈ ℤ × ℤ⁴` built from walk modes. -/
noncomputable def waveSuperposition {J : Type*} [Fintype J] (ν : ℝ) (c : J → ℂ)
    (a b d ω : J → ℝ) (t : ℤ) (v : Fin 4 → ℤ) : ℂ :=
  ∑ j : J, c j * Complex.exp
    (Complex.I * (dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - ν * Tt v - ω j * (t : ℝ)))

private lemma travelling_phase_obeys_rule (P : Fin 4 → ℝ) (ω φ : ℝ) (h : cos ω = FP P) :
    Rule (fun t v => cos (ω * t - ∑ i : Fin 4, P i * (v i : ℝ) + φ)) := by
  have hc : FP (fun i => -P i) = FP P := by simp [FP]
  have key : ∀ (t : ℝ) v,
      cos (ω * t - ∑ i : Fin 4, P i * (v i : ℝ) + φ) =
        cw (fun i => -P i) (ω * t + φ) v := by
    intro t v
    unfold cw arg
    congr 1
    simp [sub_eq_add_neg]; ring
  intro t v
  simp only [key]
  rw [mean_cos_wave, hc, ← h]
  unfold cw
  have hx : ∀ s : ℝ, arg (fun i => -P i) s v = arg (fun i => -P i) 0 v + s := by
    intro s; unfold arg; ring
  push_cast
  rw [show ω * ((t : ℝ) + 1) + φ = (ω * t + φ) + ω by ring,
    show ω * ((t : ℝ) - 1) + φ = (ω * t + φ) - ω by ring,
    hx (ω * t + φ + ω), hx (ω * t + φ - ω), hx (ω * t + φ),
    show arg (fun i => -P i) 0 v + (ω * t + φ + ω) =
      (arg (fun i => -P i) 0 v + (ω * t + φ)) + ω by ring,
    show arg (fun i => -P i) 0 v + (ω * t + φ - ω) =
      (arg (fun i => -P i) 0 v + (ω * t + φ)) - ω by ring,
    Real.cos_add, Real.cos_sub]
  ring

private lemma rule_finset_sum {J : Type*} (s : Finset J) (f : J → ℤ → (Fin 4 → ℤ) → ℝ)
    (hf : ∀ j ∈ s, Rule (f j)) :
    Rule (fun t v => ∑ j ∈ s, f j t v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro t v
    simp [nbMean]
  | @insert a s ha ih =>
    have hf_a : Rule (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : Rule (fun t v => ∑ j ∈ s, f j t v) :=
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hsum := rule_add_smul hf_a hf_s 1 1
    simpa [Finset.sum_insert ha] using hsum

theorem waveSuperposition_re_obeys_rule {J : Type*} [Fintype J] (ν : ℝ) (c : J → ℂ)
    (a b d ω : J → ℝ) (hcos : ∀ j, cos (ω j) = F (a j) (b j) (d j) ν) :
    Rule (fun t v => (waveSuperposition ν c a b d ω t v).re) := by
  have hre : (fun (t : ℤ) (v : Fin 4 → ℤ) => (waveSuperposition ν c a b d ω t v).re) =
      fun (t : ℤ) (v : Fin 4 → ℤ) => ∑ j : J, (c j * Complex.exp (Complex.I *
        (dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - ν * Tt v - ω j * (t : ℝ)))).re := by
    funext t v
    unfold waveSuperposition
    simp [Complex.re_sum]
  rw [hre]
  apply rule_finset_sum Finset.univ
  intro j _
  have hmode : ∀ (t : ℤ) (v : Fin 4 → ℤ),
      (c j * Complex.exp (Complex.I *
        (dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - ν * Tt v - ω j * (t : ℝ)))).re =
      (c j).re * Real.cos (ω j * (t : ℝ) - ∑ i : Fin 4, Pw (a j) (b j) (d j) ν i * (v i : ℝ)) +
      (-(c j).im) * Real.cos (ω j * (t : ℝ) - ∑ i : Fin 4, Pw (a j) (b j) (d j) ν i * (v i : ℝ) + Real.pi / 2) := by
    intro t v
    have hph : ∑ i : Fin 4, Pw (a j) (b j) (d j) ν i * (v i : ℝ) =
        dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - ν * Tt v := by
      have hp : ∀ i, Pw (a j) (b j) (d j) ν i = Pk ![2 * a j, 2 * b j, 2 * d j] ν i :=
        fun i => by rw [Pw_eq]
      simp_rw [hp]
      exact phase_identity _ _ _
    rw [hph]
    set θ := dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - ν * Tt v - ω j * (t : ℝ)
    have hneg : ω j * (t : ℝ) - (dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - ν * Tt v) = -θ := by
      dsimp [θ]; ring
    rw [hneg]
    rw [Complex.mul_re, show Complex.I * ((dot ![2 * a j, 2 * b j, 2 * d j] (xx v) : ℂ) -
        (ν : ℂ) * (Tt v : ℂ) - (ω j : ℂ) * ((t : ℝ) : ℂ)) = (θ : ℂ) * Complex.I by
        dsimp [θ]; push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hth : θ = -(ω j * (t : ℝ) - (dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - ν * Tt v)) := by
      dsimp [θ]; ring
    rw [hth, Real.cos_neg, Real.sin_neg, Real.cos_add_pi_div_two]
    ring
  have hfun : (fun (t : ℤ) (v : Fin 4 → ℤ) => (c j * Complex.exp (Complex.I *
      (dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - ν * Tt v - ω j * (t : ℝ)))).re) =
      fun (t : ℤ) (v : Fin 4 → ℤ) =>
        (c j).re * Real.cos (ω j * (t : ℝ) - ∑ i : Fin 4, Pw (a j) (b j) (d j) ν i * (v i : ℝ)) +
        (-(c j).im) * Real.cos (ω j * (t : ℝ) - ∑ i : Fin 4, Pw (a j) (b j) (d j) ν i * (v i : ℝ) + Real.pi / 2) :=
    funext fun t => funext fun v => hmode t v
  rw [hfun]
  have hFP : Real.cos (ω j) = FP (Pw (a j) (b j) (d j) ν) := by
    rw [hcos j, FP_Pw]
  exact rule_add_smul
    (travelling_obeys_rule (Pw (a j) (b j) (d j) ν) (ω j) hFP)
    (travelling_phase_obeys_rule (Pw (a j) (b j) (d j) ν) (ω j) (Real.pi / 2) hFP)
    (c j).re (-(c j).im)

/-- Walk group velocity `∂ω/∂a` along `a = k_x / 2` from `cos ω = F a b d ν`. -/
noncomputable def vgX (a b d ν ω : ℝ) : ℝ :=
  (Real.sin (p1 a b d ν) + Real.sin (p2 a b d ν) -
    Real.sin (p3 a b d ν) - Real.sin (p4 a b d ν)) / (4 * Real.sin ω)

/-- Mode-weighted mean momentum (in half-angle `a`-units). -/
noncomputable def meanMomentumX {J : Type*} [Fintype J] (c : J → ℂ) (a : J → ℝ) : ℝ :=
  ∑ j : J, ‖c j‖ ^ 2 * a j

/-- Mode-weighted mean group velocity `∑ |c_j|² ∂ω/∂a_j`. -/
noncomputable def meanGroupVelX {J : Type*} [Fintype J] (ν : ℝ) (c : J → ℂ)
    (a b d ω : J → ℝ) : ℝ :=
  ∑ j : J, ‖c j‖ ^ 2 * vgX (a j) (b j) (d j) ν (ω j)

/-- Mode-weighted mean relativistic velocity `∑ |c_j|² (a_j / ω_j)`. -/
noncomputable def meanRelVelX {J : Type*} [Fintype J] (c : J → ℂ) (a ω : J → ℝ) : ℝ :=
  ∑ j : J, ‖c j‖ ^ 2 * (a j / ω j)

lemma hasDerivAt_F_a (a b d ν : ℝ) :
    HasDerivAt (fun x => F x b d ν)
      (-(Real.sin (p1 a b d ν) + Real.sin (p2 a b d ν) -
        Real.sin (p3 a b d ν) - Real.sin (p4 a b d ν)) / 4) a := by
  have hp1 : HasDerivAt (fun x => p1 x b d ν) 1 a := by
    unfold p1
    simpa using (((hasDerivAt_id a).add_const b).add_const d).sub_const ν
  have hp2 : HasDerivAt (fun x => p2 x b d ν) 1 a := by
    unfold p2
    simpa using (((hasDerivAt_id a).sub_const b).sub_const d).sub_const ν
  have hp3 : HasDerivAt (fun x => p3 x b d ν) (-1) a := by
    unfold p3
    simpa using ((((hasDerivAt_id a).neg).add_const b).sub_const d).sub_const ν
  have hp4 : HasDerivAt (fun x => p4 x b d ν) (-1) a := by
    unfold p4
    simpa using ((((hasDerivAt_id a).neg).sub_const b).add_const d).sub_const ν
  have hsum := (((hp1.cos.add hp2.cos).add hp3.cos).add hp4.cos).div_const 4
  convert hsum using 1
  · funext x; unfold F; simp only [Pi.add_apply]
  · ring

theorem hasDerivAt_arccos_F_a (a b d ν ω : ℝ) (hω0 : 0 < ω) (hωπ : ω < Real.pi)
    (hcos : Real.cos ω = F a b d ν) :
    0 < Real.sin ω ∧
    HasDerivAt (fun x => Real.arccos (F x b d ν)) (vgX a b d ν ω) a := by
  have hsin_pos : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω0 hωπ
  have hcos_lt : Real.cos ω < 1 := by
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hωπ.le hω0
  have hcos_gt : -1 < Real.cos ω := by
    simpa [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hω0.le le_rfl hωπ
  have harc := Real.hasDerivAt_arccos (by linarith : F a b d ν ≠ -1) (by linarith : F a b d ν ≠ 1)
  have hcomp := harc.comp a (hasDerivAt_F_a a b d ν)
  have hsqrt : Real.sqrt (1 - F a b d ν ^ 2) = Real.sin ω := by
    rw [← hcos]
    have hs : 1 - Real.cos ω ^ 2 = Real.sin ω ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq ω]
    rw [hs, Real.sqrt_sq hsin_pos.le]
  refine ⟨hsin_pos, ?_⟩
  convert hcomp using 1
  · rfl
  · unfold vgX
    rw [hsqrt]
    field_simp

theorem vgX_line_de_broglie (ν a ω : ℝ) (hν0 : 0 < ν) (hνπ : ν < Real.pi / 2)
    (_ha : |a| < Real.pi / 2) (hω0 : 0 < ω) (hωπ : ω < Real.pi)
    (hcos : Real.cos ω = F a 0 0 ν) :
    vgX a 0 0 ν ω = Real.cos ν * Real.sin a / Real.sin ω ∧
    Real.tan ν * (vgX a 0 0 ν ω / Real.sqrt (1 - vgX a 0 0 ν ω ^ 2)) = Real.sin a := by
  have hsin_pos : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω0 hωπ
  have hvg : vgX a 0 0 ν ω = Real.cos ν * Real.sin a / Real.sin ω := by
    unfold vgX p1 p2 p3 p4
    have ha1 : a + 0 + 0 - ν = a + (-ν) := by ring
    have ha2 : a - 0 - 0 - ν = a + (-ν) := by ring
    have ha3 : -a + 0 - 0 - ν = (-a) + (-ν) := by ring
    have ha4 : -a - 0 + 0 - ν = (-a) + (-ν) := by ring
    have hnum : Real.sin (a + 0 + 0 - ν) + Real.sin (a - 0 - 0 - ν) -
        Real.sin (-a + 0 - 0 - ν) - Real.sin (-a - 0 + 0 - ν) =
        4 * Real.cos ν * Real.sin a := by
      rw [ha1, ha2, ha3, ha4]
      simp only [Real.sin_add, Real.sin_neg, Real.cos_neg]
      ring
    rw [hnum]
    field_simp
  refine ⟨hvg, ?_⟩
  have hF : F a 0 0 ν = Real.cos ν * Real.cos a := by rw [plane_F]; simp
  have hsin_sq : Real.sin ω ^ 2 = 1 - (Real.cos ν * Real.cos a) ^ 2 := by
    have hcos' : Real.cos ω = Real.cos ν * Real.cos a := hcos.trans hF
    have hs := Real.sin_sq_add_cos_sq ω
    rw [hcos'] at hs
    linarith
  have hnum : Real.sin ω ^ 2 - (Real.cos ν * Real.sin a) ^ 2 = Real.sin ν ^ 2 := by
    rw [hsin_sq]
    nlinarith [Real.sin_sq_add_cos_sq ν, Real.sin_sq_add_cos_sq a]
  have h1v : 1 - vgX a 0 0 ν ω ^ 2 = Real.sin ν ^ 2 / Real.sin ω ^ 2 := by
    rw [hvg, div_pow, one_sub_div (sq_pos_of_pos hsin_pos).ne', hnum]
  have hsinν_pos : 0 < Real.sin ν :=
    Real.sin_pos_of_pos_of_lt_pi hν0 (by linarith [Real.pi_pos])
  have hcosν_pos : 0 < Real.cos ν :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hνπ⟩
  rw [h1v, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hsinν_pos.le, Real.sqrt_sq hsin_pos.le, hvg,
    Real.tan_eq_sin_div_cos]
  field_simp

private lemma abs_sin_sub_self_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - x| ≤ (1 / 5 : ℝ) * |x| ^ 3 := by
  have hb := Real.sin_bound hx
  have htri : |Real.sin x - x| ≤ |Real.sin x - (x - x ^ 3 / 6)| + |-(x ^ 3 / 6)| := by
    convert abs_add_le (Real.sin x - (x - x ^ 3 / 6)) (-(x ^ 3 / 6)) using 2
    ring
  have h3 : |-(x ^ 3 / 6)| = (1 / 6 : ℝ) * |x| ^ 3 := by
    rw [abs_neg, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    ring
  have h5 : |x| ^ 5 ≤ |x| ^ 3 := by
    have h0 : 0 ≤ |x| := abs_nonneg x
    have h2 : |x| ^ 2 ≤ 1 := by nlinarith
    have h30 : 0 ≤ |x| ^ 3 := by positivity
    calc |x| ^ 5 = |x| ^ 3 * |x| ^ 2 := by ring
      _ ≤ |x| ^ 3 * 1 := mul_le_mul_of_nonneg_left h2 h30
      _ = |x| ^ 3 := mul_one _
  have h30 : 0 ≤ |x| ^ 3 := by positivity
  have h5' : |x| ^ 5 / 100 ≤ |x| ^ 3 / 100 := by linarith
  linarith

private lemma nu_le_omega_3d {a b d ν ε ω : ℝ} (hε1 : ε ≤ 1)
    (hω0 : 0 ≤ ω) (hcos : Real.cos ω = F a b d ν)
    (h1 : |p1 a b d ν| ≤ ε) (h2 : |p2 a b d ν| ≤ ε)
    (h3 : |p3 a b d ν| ≤ ε) (h4 : |p4 a b d ν| ≤ ε) : ν ≤ ω := by
  have hν1 : ν ≤ 1 := by
    have hlin := sum_lin a b d ν
    have b1 := (abs_le.1 h1).1
    have b2 := (abs_le.1 h2).1
    have b3 := (abs_le.1 h3).1
    have b4 := (abs_le.1 h4).1
    linarith
  have hp2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have memIcc : ∀ x : ℝ, |x| ≤ ε → x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun x hx => by
    have hle := abs_le.1 (le_trans hx hε1)
    exact ⟨by linarith, by linarith⟩
  have hc := strictConcaveOn_cos_Icc.concaveOn
  have hp1m := memIcc _ h1
  have hp2m := memIcc _ h2
  have hp3m := memIcc _ h3
  have hp4m := memIcc _ h4
  have h12 : (1 / 2 : ℝ) * Real.cos (p1 a b d ν) + (1 / 2 : ℝ) * Real.cos (p2 a b d ν) ≤
      Real.cos ((1 / 2 : ℝ) * p1 a b d ν + (1 / 2 : ℝ) * p2 a b d ν) :=
    hc.2 hp1m hp2m (by norm_num) (by norm_num) (by norm_num)
  have h34 : (1 / 2 : ℝ) * Real.cos (p3 a b d ν) + (1 / 2 : ℝ) * Real.cos (p4 a b d ν) ≤
      Real.cos ((1 / 2 : ℝ) * p3 a b d ν + (1 / 2 : ℝ) * p4 a b d ν) :=
    hc.2 hp3m hp4m (by norm_num) (by norm_num) (by norm_num)
  have hm12 : (1 / 2 : ℝ) * p1 a b d ν + (1 / 2 : ℝ) * p2 a b d ν ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hp1m.1, hp2m.1], by linarith [hp1m.2, hp2m.2]⟩
  have hm34 : (1 / 2 : ℝ) * p3 a b d ν + (1 / 2 : ℝ) * p4 a b d ν ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hp3m.1, hp4m.1], by linarith [hp3m.2, hp4m.2]⟩
  have h1234 : (1 / 2 : ℝ) * Real.cos ((1 / 2 : ℝ) * p1 a b d ν + (1 / 2 : ℝ) * p2 a b d ν) +
      (1 / 2 : ℝ) * Real.cos ((1 / 2 : ℝ) * p3 a b d ν + (1 / 2 : ℝ) * p4 a b d ν) ≤
      Real.cos ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * p1 a b d ν + (1 / 2 : ℝ) * p2 a b d ν) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * p3 a b d ν + (1 / 2 : ℝ) * p4 a b d ν)) :=
    hc.2 hm12 hm34 (by norm_num) (by norm_num) (by norm_num)
  have havg : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * p1 a b d ν + (1 / 2 : ℝ) * p2 a b d ν) +
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * p3 a b d ν + (1 / 2 : ℝ) * p4 a b d ν) = -ν := by
    linarith [sum_lin a b d ν]
  have hF : F a b d ν ≤ Real.cos ν := by
    unfold F
    rw [havg, Real.cos_neg] at h1234
    linarith
  by_contra hlt
  push Not at hlt
  have hclt := Real.cos_lt_cos_of_nonneg_of_le_pi hω0 (by linarith [Real.pi_gt_three]) hlt
  linarith

theorem omega_mul_vgX_sub_a_bound (a b d ν ε ω : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hcos : Real.cos ω = F a b d ν)
    (h1 : |p1 a b d ν| ≤ ε) (h2 : |p2 a b d ν| ≤ ε)
    (h3 : |p3 a b d ν| ≤ ε) (h4 : |p4 a b d ν| ≤ ε) :
    |ω * vgX a b d ν ω - a| ≤ (3 / 5 : ℝ) * ε ^ 3 := by
  have hωπ : ω < Real.pi := by linarith [Real.pi_gt_three]
  have hsin_pos : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω0 hωπ
  have hsin_lb' : ω * (1 - (11 / 60 : ℝ) * ω ^ 2) ≤ Real.sin ω := by
    have hb := Real.sin_bound (x := ω) (by rw [abs_of_nonneg hω0.le]; exact hω1)
    rw [abs_of_pos hω0] at hb
    have hlow := (abs_le.1 hb).1
    have h5 : ω ^ 5 ≤ ω ^ 3 := by
      have h2 : ω ^ 2 ≤ 1 := by nlinarith
      nlinarith [pow_nonneg hω0.le 3]
    have hexp : ω * (1 - (11 / 60 : ℝ) * ω ^ 2) = ω - (11 / 60 : ℝ) * ω ^ 3 := by ring
    have hω3 : 0 ≤ ω ^ 3 := by positivity
    linarith
  have hsin_ge_half : (4 / 5 : ℝ) * ω ≤ Real.sin ω := by
    have h2 : ω ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hω_sq := omega_sq_le a b d ν ε ω hε0 hε1 hω0.le hω1 hcos h1 h2 h3 h4
  have h_num : |(Real.sin (p1 a b d ν) + Real.sin (p2 a b d ν) -
      Real.sin (p3 a b d ν) - Real.sin (p4 a b d ν)) / 4 - a| ≤ (1 / 5 : ℝ) * ε ^ 3 := by
    have ha4 : 4 * a = p1 a b d ν + p2 a b d ν - p3 a b d ν - p4 a b d ν := by
      unfold p1 p2 p3 p4; ring
    have heq : (Real.sin (p1 a b d ν) + Real.sin (p2 a b d ν) -
        Real.sin (p3 a b d ν) - Real.sin (p4 a b d ν)) / 4 - a =
        ((Real.sin (p1 a b d ν) - p1 a b d ν) + (Real.sin (p2 a b d ν) - p2 a b d ν) -
          (Real.sin (p3 a b d ν) - p3 a b d ν) - (Real.sin (p4 a b d ν) - p4 a b d ν)) / 4 := by
      linarith [ha4]
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have e1 := abs_sin_sub_self_le (le_trans h1 hε1)
    have e2 := abs_sin_sub_self_le (le_trans h2 hε1)
    have e3 := abs_sin_sub_self_le (le_trans h3 hε1)
    have e4 := abs_sin_sub_self_le (le_trans h4 hε1)
    have p3_le : ∀ x : ℝ, |x| ≤ ε → |x| ^ 3 ≤ ε ^ 3 :=
      fun x hx => pow_le_pow_left₀ (abs_nonneg x) hx 3
    have b1 := le_trans e1 (mul_le_mul_of_nonneg_left (p3_le _ h1) (by norm_num))
    have b2 := le_trans e2 (mul_le_mul_of_nonneg_left (p3_le _ h2) (by norm_num))
    have b3 := le_trans e3 (mul_le_mul_of_nonneg_left (p3_le _ h3) (by norm_num))
    have b4 := le_trans e4 (mul_le_mul_of_nonneg_left (p3_le _ h4) (by norm_num))
    have htri : |(Real.sin (p1 a b d ν) - p1 a b d ν) + (Real.sin (p2 a b d ν) - p2 a b d ν) -
        (Real.sin (p3 a b d ν) - p3 a b d ν) - (Real.sin (p4 a b d ν) - p4 a b d ν)| ≤
        |Real.sin (p1 a b d ν) - p1 a b d ν| + |Real.sin (p2 a b d ν) - p2 a b d ν| +
          |Real.sin (p3 a b d ν) - p3 a b d ν| + |Real.sin (p4 a b d ν) - p4 a b d ν| := by
      have t1 := abs_sub ((Real.sin (p1 a b d ν) - p1 a b d ν) + (Real.sin (p2 a b d ν) - p2 a b d ν) -
        (Real.sin (p3 a b d ν) - p3 a b d ν)) (Real.sin (p4 a b d ν) - p4 a b d ν)
      have t2 := abs_sub ((Real.sin (p1 a b d ν) - p1 a b d ν) + (Real.sin (p2 a b d ν) - p2 a b d ν))
        (Real.sin (p3 a b d ν) - p3 a b d ν)
      have t3 := abs_add_le (Real.sin (p1 a b d ν) - p1 a b d ν) (Real.sin (p2 a b d ν) - p2 a b d ν)
      linarith
    linarith
  have ha_le : |a| ≤ ε := by
    have ha : a = (p1 a b d ν + p2 a b d ν - p3 a b d ν - p4 a b d ν) / 4 := by
      unfold p1 p2 p3 p4; ring
    rw [ha, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 4), abs_le]
    have b1 := abs_le.1 h1
    have b2 := abs_le.1 h2
    have b3 := abs_le.1 h3
    have b4 := abs_le.1 h4
    constructor <;> linarith
  set S := (Real.sin (p1 a b d ν) + Real.sin (p2 a b d ν) -
    Real.sin (p3 a b d ν) - Real.sin (p4 a b d ν)) / 4
  have hvg : ω * vgX a b d ν ω - a = (ω / Real.sin ω) * (S - a) + (ω / Real.sin ω - 1) * a := by
    unfold vgX
    dsimp [S]
    field_simp
    ring
  rw [hvg]
  have hrat_pos : 0 ≤ ω / Real.sin ω := div_nonneg hω0.le hsin_pos.le
  have hrat_le : ω / Real.sin ω ≤ 5 / 4 := by
    rw [div_le_iff₀ hsin_pos]; linarith
  have hrat_sub_nn : 0 ≤ ω / Real.sin ω - 1 := by
    have hle : Real.sin ω ≤ ω := Real.sin_le hω0.le
    rw [sub_nonneg, one_le_div hsin_pos]
    exact hle
  have hrat_sub_le : ω / Real.sin ω - 1 ≤ (11 / 48 : ℝ) * ω ^ 2 := by
    rw [div_sub_one hsin_pos.ne', div_le_iff₀ hsin_pos]
    have h1 : ω - Real.sin ω ≤ (11 / 60 : ℝ) * ω ^ 3 := by linarith
    have h2 : (11 / 48 : ℝ) * ω ^ 2 * Real.sin ω ≥ (11 / 48 : ℝ) * ω ^ 2 * ((4 / 5 : ℝ) * ω) :=
      mul_le_mul_of_nonneg_left hsin_ge_half (by positivity)
    linarith
  have hrat_sub_ε : ω / Real.sin ω - 1 ≤ (11 / 32 : ℝ) * ε ^ 2 := by
    have : (11 / 48 : ℝ) * ω ^ 2 ≤ (11 / 48 : ℝ) * ((3 / 2 : ℝ) * ε ^ 2) := by gcongr
    linarith
  have ht1 : |(ω / Real.sin ω) * (S - a)| ≤ (1 / 4 : ℝ) * ε ^ 3 := by
    rw [abs_mul, abs_of_nonneg hrat_pos]
    calc (ω / Real.sin ω) * |S - a| ≤ (5 / 4 : ℝ) * ((1 / 5 : ℝ) * ε ^ 3) :=
          mul_le_mul hrat_le h_num (abs_nonneg _) (by positivity)
      _ = (1 / 4 : ℝ) * ε ^ 3 := by ring
  have ht2 : |(ω / Real.sin ω - 1) * a| ≤ (11 / 32 : ℝ) * ε ^ 3 := by
    rw [abs_mul, abs_of_nonneg hrat_sub_nn]
    calc (ω / Real.sin ω - 1) * |a| ≤ ((11 / 32 : ℝ) * ε ^ 2) * ε :=
          mul_le_mul hrat_sub_ε ha_le (abs_nonneg _) (by positivity)
      _ = (11 / 32 : ℝ) * ε ^ 3 := by ring
  have htri := abs_add_le ((ω / Real.sin ω) * (S - a)) ((ω / Real.sin ω - 1) * a)
  have hε3 : 0 ≤ ε ^ 3 := by positivity
  linarith

theorem vgX_sub_a_div_nu_bound (a b d ν ε ω : ℝ) (hν : 0 < ν) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hcos : Real.cos ω = F a b d ν)
    (h1 : |p1 a b d ν| ≤ ε) (h2 : |p2 a b d ν| ≤ ε)
    (h3 : |p3 a b d ν| ≤ ε) (h4 : |p4 a b d ν| ≤ ε) :
    ν ≤ ω ∧ |vgX a b d ν ω - a / ν| ≤ (3 / 5 : ℝ) * ε ^ 3 / ν + (3 / 4 : ℝ) * ε ^ 3 / ν ^ 3 := by
  have hge : ν ≤ ω := nu_le_omega_3d hε1 hω0.le hcos h1 h2 h3 h4
  refine ⟨hge, ?_⟩
  have h1b := omega_mul_vgX_sub_a_bound a b d ν ε ω hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
  have hdiv : |vgX a b d ν ω - a / ω| ≤ (3 / 5 : ℝ) * ε ^ 3 / ν := by
    have heq : vgX a b d ν ω - a / ω = (ω * vgX a b d ν ω - a) / ω := by
      field_simp
    rw [heq, abs_div, abs_of_pos hω0]
    calc |ω * vgX a b d ν ω - a| / ω ≤ ((3 / 5 : ℝ) * ε ^ 3) / ω :=
          div_le_div_of_nonneg_right h1b hω0.le
      _ ≤ ((3 / 5 : ℝ) * ε ^ 3) / ν :=
          div_le_div_of_nonneg_left (by positivity) hν hge
  have ha_le : |a| ≤ ε := by
    have ha : a = (p1 a b d ν + p2 a b d ν - p3 a b d ν - p4 a b d ν) / 4 := by
      unfold p1 p2 p3 p4; ring
    rw [ha, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 4), abs_le]
    have b1 := abs_le.1 h1
    have b2 := abs_le.1 h2
    have b3 := abs_le.1 h3
    have b4 := abs_le.1 h4
    constructor <;> linarith
  have hω_sq := omega_sq_le a b d ν ε ω hε0 hε1 hω0.le hω1 hcos h1 h2 h3 h4
  have hων_le : ω - ν ≤ (3 / 4 : ℝ) * ε ^ 2 / ν := by
    have hsum_pos : 0 < ω + ν := by linarith
    have h2ν : 2 * ν ≤ ω + ν := by linarith
    have hdiff : (ω - ν) * (ω + ν) ≤ (3 / 2 : ℝ) * ε ^ 2 := by
      have : (ω - ν) * (ω + ν) = ω ^ 2 - ν ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg ν]
    have h2 : (ω - ν) * (2 * ν) ≤ (ω - ν) * (ω + ν) :=
      mul_le_mul_of_nonneg_left h2ν (by linarith)
    rw [le_div_iff₀ hν]
    linarith
  have h2b : |a / ω - a / ν| ≤ (3 / 4 : ℝ) * ε ^ 3 / ν ^ 3 := by
    have heq : a / ω - a / ν = -a * ((ω - ν) / (ω * ν)) := by
      field_simp; ring
    rw [heq, abs_mul, abs_neg, abs_div, abs_of_nonneg (by linarith : 0 ≤ ω - ν),
      abs_of_pos (mul_pos hω0 hν)]
    have hfrac : (ω - ν) / (ω * ν) ≤ ((3 / 4 : ℝ) * ε ^ 2 / ν) / ν ^ 2 := by
      have hων_pos : 0 ≤ ω - ν := by linarith
      have hων_sq : ν ^ 2 ≤ ω * ν := by nlinarith
      calc (ω - ν) / (ω * ν) ≤ (ω - ν) / ν ^ 2 :=
            div_le_div_of_nonneg_left hων_pos (by positivity) hων_sq
        _ ≤ ((3 / 4 : ℝ) * ε ^ 2 / ν) / ν ^ 2 :=
            div_le_div_of_nonneg_right hων_le (by positivity)
    have hmul := mul_le_mul ha_le hfrac (by positivity) hε0
    calc |a| * ((ω - ν) / (ω * ν)) ≤ ε * (((3 / 4 : ℝ) * ε ^ 2 / ν) / ν ^ 2) := hmul
      _ = (3 / 4 : ℝ) * ε ^ 3 / ν ^ 3 := by ring
  have htri : |vgX a b d ν ω - a / ν| ≤ |vgX a b d ν ω - a / ω| + |a / ω - a / ν| := by
    have := abs_add_le (vgX a b d ν ω - a / ω) (a / ω - a / ν)
    simpa [sub_eq_add_neg, add_assoc] using this
  linarith

/-! ### 5. Collecting theorem `ehrenfest_on_the_rule` -/

/-- **Ehrenfest relations on the tower's rule in time (free case, CRY-092).**
Combines:
1. Exact second-difference vanishings (`totalCount`, `firstMoment`, `spaceMoment`,
   `properTimeMoment`) and second-moment spreading `(1/2) totalCount` for any finitely supported
   solution `p` of `DispersionFromRule.Rule`.
2. Exact uniform centroid motion `M_i(t)/S(t) = M_i(0)/S(0) + t · ((M_i(1)-M_i(0))/S(0))` and
   quadratic variance growth when `S(1) = S(0) ≠ 0`.
3. Fourier-mode recurrence of `pHat p t P` with `pHat(t, 0) = S(t)` and
   `∂_{P_i} pHat(t, 0) = -i M_i(t)`.
4. For any finite superposition of walk plane waves (`0 < ω_j ≤ 1`, `cos ω_j = F(a_j, b_j, d_j, ν)`,
   `H(ε)`, `ν > 0`): the real superposition solves `DR.Rule`, each mode has exact walk group
   velocity `vgX = ∂ω/∂a`, and the mode-weighted mean group velocity `∑ |c_j|² ∂ω/∂a_j` agrees
   with `∑ |c_j|² (a_j/ω_j)` to `O(ε³)` and with `(∑ |c_j|² a_j)/ν` (`⟨p⟩/m`) to
   `O(ε³/ν + ε³/ν³)`. -/
theorem ehrenfest_on_the_rule
    (p : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p)
    (hsupp : ∀ t, (Function.support (p t)).Finite) :
    (∀ t, totalCount p (t + 1) - 2 * totalCount p t + totalCount p (t - 1) = 0) ∧
    (∀ t (i : Fin 4),
      firstMoment p (t + 1) i - 2 * firstMoment p t i + firstMoment p (t - 1) i = 0) ∧
    (∀ t (k : Fin 3),
      spaceMoment p (t + 1) k - 2 * spaceMoment p t k + spaceMoment p (t - 1) k = 0) ∧
    (∀ t, properTimeMoment p (t + 1) - 2 * properTimeMoment p t + properTimeMoment p (t - 1) = 0) ∧
    (∀ t (i : Fin 4),
      secondMoment p (t + 1) i - 2 * secondMoment p t i + secondMoment p (t - 1) i =
        (1 / 2) * totalCount p t) ∧
    (totalCount p 1 = totalCount p 0 → totalCount p 0 ≠ 0 → ∀ t (i : Fin 4),
      totalCount p t = totalCount p 0 ∧
      firstMoment p t i / totalCount p t =
        firstMoment p 0 i / totalCount p 0 +
          (t : ℝ) * ((firstMoment p 1 i - firstMoment p 0 i) / totalCount p 0) ∧
      secondMoment p t i =
        secondMoment p 0 i + (t : ℝ) * (secondMoment p 1 i - secondMoment p 0 i) +
          ((t : ℝ) * ((t : ℝ) - 1) / 4) * totalCount p 0) ∧
    (∀ t P, pHat p (t + 1) P + pHat p (t - 1) P = 2 * (FP P : ℂ) * pHat p t P) ∧
    (∀ t (i : Fin 4), pHat p t 0 = (totalCount p t : ℂ) ∧
      HasDerivAt (fun s : ℝ => pHat p t (Function.update 0 i s))
        (-Complex.I * (firstMoment p t i : ℂ)) 0) ∧
    (∀ {J : Type} [Fintype J] (ν ε : ℝ) (_hν : 0 < ν) (_hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1)
      (c : J → ℂ) (a b d ω : J → ℝ)
      (_hω0 : ∀ j, 0 < ω j) (_hω1 : ∀ j, ω j ≤ 1)
      (_hcos : ∀ j, Real.cos (ω j) = F (a j) (b j) (d j) ν)
      (_hH : ∀ j, |p1 (a j) (b j) (d j) ν| ≤ ε ∧ |p2 (a j) (b j) (d j) ν| ≤ ε ∧
        |p3 (a j) (b j) (d j) ν| ≤ ε ∧ |p4 (a j) (b j) (d j) ν| ≤ ε),
      Rule (fun t v => (waveSuperposition ν c a b d ω t v).re) ∧
      (∀ j, HasDerivAt (fun x => Real.arccos (F x (b j) (d j) ν))
        (vgX (a j) (b j) (d j) ν (ω j)) (a j)) ∧
      (∀ j, |ω j * vgX (a j) (b j) (d j) ν (ω j) - a j| ≤ (3 / 5 : ℝ) * ε ^ 3) ∧
      |meanGroupVelX ν c a b d ω - meanRelVelX c a ω| ≤
        (3 / 5 : ℝ) * ε ^ 3 * ∑ j : J, ‖c j‖ ^ 2 / ω j ∧
      |meanGroupVelX ν c a b d ω - meanMomentumX c a / ν| ≤
        (∑ j : J, ‖c j‖ ^ 2) * ((3 / 5 : ℝ) * ε ^ 3 / ν + (3 / 4 : ℝ) * ε ^ 3 / ν ^ 3)) := by
  refine ⟨totalCount_second_diff p hp hsupp, firstMoment_second_diff p hp hsupp,
    spaceMoment_second_diff p hp hsupp, properTimeMoment_second_diff p hp hsupp,
    secondMoment_second_diff p hp hsupp,
    fun hS hS0 t i => centroid_uniform_motion p hp hsupp hS hS0 t i,
    pHat_recurrence p hp hsupp,
    fun t i => ⟨pHat_zero p hsupp t, hasDerivAt_pHat_zero p hsupp t i⟩,
    ?_⟩
  intro J _ ν ε hν hε0 hε1 c a b d ω hω0 hω1 hcos hH
  refine ⟨waveSuperposition_re_obeys_rule ν c a b d ω hcos, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (hasDerivAt_arccos_F_a (a j) (b j) (d j) ν (ω j) (hω0 j)
      (by linarith [hω1 j, Real.pi_gt_three]) (hcos j)).2
  · intro j
    have hj := hH j
    exact omega_mul_vgX_sub_a_bound (a j) (b j) (d j) ν ε (ω j)
      hε0 hε1 (hω0 j) (hω1 j) (hcos j) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
  · unfold meanGroupVelX meanRelVelX
    rw [← Finset.sum_sub_distrib]
    have hle : |∑ j : J, (‖c j‖ ^ 2 * vgX (a j) (b j) (d j) ν (ω j) - ‖c j‖ ^ 2 * (a j / ω j))| ≤
        ∑ j : J, |‖c j‖ ^ 2 * vgX (a j) (b j) (d j) ν (ω j) - ‖c j‖ ^ 2 * (a j / ω j)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ j : J,
        |‖c j‖ ^ 2 * vgX (a j) (b j) (d j) ν (ω j) - ‖c j‖ ^ 2 * (a j / ω j)| ≤
          (3 / 5 : ℝ) * ε ^ 3 * (‖c j‖ ^ 2 / ω j) := by
      intro j
      have hj := hH j
      have hb := omega_mul_vgX_sub_a_bound (a j) (b j) (d j) ν ε (ω j)
        hε0 hε1 (hω0 j) (hω1 j) (hcos j) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
      have hdiv : |vgX (a j) (b j) (d j) ν (ω j) - a j / ω j| ≤ (3 / 5 : ℝ) * ε ^ 3 / ω j := by
        have heq : vgX (a j) (b j) (d j) ν (ω j) - a j / ω j =
            (ω j * vgX (a j) (b j) (d j) ν (ω j) - a j) / ω j := by
          have := (hω0 j).ne'
          field_simp
        rw [heq, abs_div, abs_of_pos (hω0 j)]
        exact div_le_div_of_nonneg_right hb (hω0 j).le
      have hmul : ‖c j‖ ^ 2 * vgX (a j) (b j) (d j) ν (ω j) - ‖c j‖ ^ 2 * (a j / ω j) =
          ‖c j‖ ^ 2 * (vgX (a j) (b j) (d j) ν (ω j) - a j / ω j) := by ring
      rw [hmul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc ‖c j‖ ^ 2 * |vgX (a j) (b j) (d j) ν (ω j) - a j / ω j| ≤
            ‖c j‖ ^ 2 * ((3 / 5 : ℝ) * ε ^ 3 / ω j) :=
          mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
        _ = (3 / 5 : ℝ) * ε ^ 3 * (‖c j‖ ^ 2 / ω j) := by ring
    calc _ ≤ ∑ j : J, |‖c j‖ ^ 2 * vgX (a j) (b j) (d j) ν (ω j) - ‖c j‖ ^ 2 * (a j / ω j)| := hle
      _ ≤ ∑ j : J, (3 / 5 : ℝ) * ε ^ 3 * (‖c j‖ ^ 2 / ω j) :=
        Finset.sum_le_sum fun j _ => hterm j
      _ = (3 / 5 : ℝ) * ε ^ 3 * ∑ j : J, ‖c j‖ ^ 2 / ω j := by rw [← Finset.mul_sum]
  · unfold meanGroupVelX meanMomentumX
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    have hle : |∑ j : J, (‖c j‖ ^ 2 * vgX (a j) (b j) (d j) ν (ω j) - ‖c j‖ ^ 2 * a j / ν)| ≤
        ∑ j : J, |‖c j‖ ^ 2 * vgX (a j) (b j) (d j) ν (ω j) - ‖c j‖ ^ 2 * a j / ν| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ j : J,
        |‖c j‖ ^ 2 * vgX (a j) (b j) (d j) ν (ω j) - ‖c j‖ ^ 2 * a j / ν| ≤
          ‖c j‖ ^ 2 * ((3 / 5 : ℝ) * ε ^ 3 / ν + (3 / 4 : ℝ) * ε ^ 3 / ν ^ 3) := by
      intro j
      have hj := hH j
      have hb := (vgX_sub_a_div_nu_bound (a j) (b j) (d j) ν ε (ω j) hν
        hε0 hε1 (hω0 j) (hω1 j) (hcos j) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2).2
      have hmul : ‖c j‖ ^ 2 * vgX (a j) (b j) (d j) ν (ω j) - ‖c j‖ ^ 2 * a j / ν =
          ‖c j‖ ^ 2 * (vgX (a j) (b j) (d j) ν (ω j) - a j / ν) := by ring
      rw [hmul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    calc _ ≤ ∑ j : J, |‖c j‖ ^ 2 * vgX (a j) (b j) (d j) ν (ω j) - ‖c j‖ ^ 2 * a j / ν| := hle
      _ ≤ ∑ j : J, ‖c j‖ ^ 2 * ((3 / 5 : ℝ) * ε ^ 3 / ν + (3 / 4 : ℝ) * ε ^ 3 / ν ^ 3) :=
        Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : J, ‖c j‖ ^ 2) * ((3 / 5 : ℝ) * ε ^ 3 / ν + (3 / 4 : ℝ) * ε ^ 3 / ν ^ 3) := by
        rw [← Finset.sum_mul]

#print axioms ehrenfest_on_the_rule

end Physics.SpaceTime.EhrenfestOnTheRule
