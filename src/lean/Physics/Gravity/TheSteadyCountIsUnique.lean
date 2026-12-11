import Mathlib
import Physics.Gravity.SteadyCountsOnTheNet
import Physics.Gravity.HarmonicOnTheNet

/-!
# The steady count is unique (the maximum principle on the net)

**Records:** CRY-1701
**Shows:**
- Counts that hop to their eight neighbours, are steady, are in balance with a finite steady source and vanish far away are unique, and they are the sum of the sources' visit counts; and `G` itself vanishes far in every direction.
- `VanishesFar f`: for every `ε > 0` there is a box `[-R, R]³` outside which `|f| < ε`.
- `q_far`, `p_far`: `q m k = 0` when `m < |k|`, so `p m n = 0` when `m < |n i|` for some axis `i`.
- `G_vanishes_far : VanishesFar G` (the tail of the summable majorant `(m+1)^(-3/2)`; no rate).
- `harmonic_vanishing_far_is_zero`: `f n = (1/8) ∑_σ f (n + sgn σ)` for all `n` and `VanishesFar f` give `f = 0` (a positive value would have a maximum in a finite box, which is a maximum everywhere, is passed on to the neighbour `(1,1,1)` again and again, and so reaches the far region: contradiction).
**Does not show:**
- The rate `1/ρ` off the six axes (`|n| G n → 2/π` in every direction).
- That a body at rest is a steady additive source.
- That the excess `u` of the shares is such a count.
- The periodic boxes of other files (`Place n`): everything here is on the infinite net.
**Rests on:** BodySelfFieldExcluded
-/

namespace Physics.Gravity.TheSteadyCountIsUnique

open Filter Topology
open Physics.Gravity.SteadyCountsOnTheNet
open Physics.Gravity.HarmonicOnTheNet (all_six_axes_far_field)

/-- `f` is small outside a large enough box. -/
def VanishesFar (f : (Fin 3 → ℤ) → ℝ) : Prop :=
  ∀ ε > 0, ∃ R : ℕ, ∀ n, (∃ i, (R : ℤ) < |n i|) → |f n| < ε

/-! ## The visit count vanishes far -/

/-- A walk of `m` steps is not further than `m` from its start. -/
lemma q_far (m : ℕ) (k : ℤ) (h : (m : ℤ) < |k|) : q m k = 0 := by
  unfold q
  split_ifs with hd
  · obtain ⟨j, hj⟩ := hd
    have hdiv : ((m : ℤ) + k) / 2 = j := by omega
    rw [hdiv]
    unfold bn
    split_ifs with h0
    · have hk : (m : ℤ) < k := by
        rcases abs_cases k with ⟨hk, _⟩ | ⟨hk, _⟩ <;> omega
      have : m < j.toNat := by omega
      simp [Nat.choose_eq_zero_of_lt this]
    · simp
  · rfl

lemma p_far (m : ℕ) (n : Fin 3 → ℤ) (i : Fin 3) (h : (m : ℤ) < |n i|) : p m n = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (q_far m (n i) h)

/-- The summable majorant of `summable_bound`. -/
private noncomputable def bound (m : ℕ) : ℝ := (((m : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 3

private lemma bound_summable : Summable bound := summable_bound

lemma G_le_tail (n : Fin 3 → ℤ) (i : Fin 3) (K : ℕ) (hK : (K : ℤ) = |n i|) :
    G n ≤ ∑' m, bound (m + K) := by
  have hs := visit_summable n
  have h0 : ∑ m ∈ Finset.range K, p m n = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    apply p_far m n i
    have hm' : (m : ℤ) < (K : ℤ) := by exact_mod_cast Finset.mem_range.mp hm
    rw [← hK]; exact hm'
  have h1 : G n = ∑' m, p (m + K) n := by
    have h := hs.sum_add_tsum_nat_add K
    rw [h0, zero_add] at h
    exact h.symm
  rw [h1]
  exact Summable.tsum_le_tsum (fun m => p_le (m + K) n) ((summable_nat_add_iff K).mpr hs)
    ((summable_nat_add_iff K).mpr bound_summable)

/-- The visit count vanishes far, in every direction. -/
theorem G_vanishes_far : VanishesFar G := by
  intro ε hε
  have ht := tendsto_sum_nat_add bound
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
  refine ⟨N, fun n ⟨i, hi⟩ => ?_⟩
  have hc : (((n i).natAbs : ℕ) : ℤ) = |n i| := Int.natCast_natAbs _
  have hK : N ≤ (n i).natAbs := by
    have : (N : ℤ) < (((n i).natAbs : ℕ) : ℤ) := by rw [hc]; exact hi
    exact le_of_lt (by exact_mod_cast this)
  have h := hN _ hK
  rw [Real.dist_eq, sub_zero] at h
  have h2 := G_le_tail n i _ hc
  rw [abs_of_nonneg (G_nonneg n)]
  exact lt_of_le_of_lt h2 (lt_of_le_of_lt (le_abs_self _) h)

/-! ## Closure of `VanishesFar` -/

lemma VanishesFar.zero : VanishesFar (fun _ => 0) := fun ε hε => ⟨0, fun _ _ => by simpa using hε⟩

lemma VanishesFar.add {f g : (Fin 3 → ℤ) → ℝ} (hf : VanishesFar f) (hg : VanishesFar g) :
    VanishesFar (fun n => f n + g n) := by
  intro ε hε
  obtain ⟨R1, h1⟩ := hf (ε / 2) (by linarith)
  obtain ⟨R2, h2⟩ := hg (ε / 2) (by linarith)
  refine ⟨max R1 R2, fun n ⟨i, hi⟩ => ?_⟩
  have e1 : (R1 : ℤ) ≤ ((max R1 R2 : ℕ) : ℤ) := by exact_mod_cast le_max_left _ _
  have e2 : (R2 : ℤ) ≤ ((max R1 R2 : ℕ) : ℤ) := by exact_mod_cast le_max_right _ _
  have a1 := abs_lt.mp (h1 n ⟨i, lt_of_le_of_lt e1 hi⟩)
  have a2 := abs_lt.mp (h2 n ⟨i, lt_of_le_of_lt e2 hi⟩)
  exact abs_lt.mpr ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩

lemma VanishesFar.const_mul {f : (Fin 3 → ℤ) → ℝ} (hf : VanishesFar f) (c : ℝ) :
    VanishesFar (fun n => c * f n) := by
  intro ε hε
  by_cases hc : c = 0
  · exact ⟨0, fun n _ => by simpa [hc] using hε⟩
  · have hc' : 0 < |c| := abs_pos.mpr hc
    obtain ⟨R, hR⟩ := hf (ε / |c|) (div_pos hε hc')
    refine ⟨R, fun n hn => ?_⟩
    have := hR n hn
    rw [abs_mul]
    calc |c| * |f n| < |c| * (ε / |c|) := mul_lt_mul_of_pos_left this hc'
      _ = ε := by field_simp

lemma VanishesFar.sub {f g : (Fin 3 → ℤ) → ℝ} (hf : VanishesFar f) (hg : VanishesFar g) :
    VanishesFar (fun n => f n - g n) := by
  have := hf.add (hg.const_mul (-1))
  simpa [sub_eq_add_neg] using this

lemma VanishesFar.translate {f : (Fin 3 → ℤ) → ℝ} (hf : VanishesFar f) (y : Fin 3 → ℤ) :
    VanishesFar (fun n => f (n - y)) := by
  intro ε hε
  obtain ⟨R, hR⟩ := hf ε hε
  refine ⟨R + ∑ i, (y i).natAbs, fun n ⟨i, hi⟩ => hR (n - y) ⟨i, ?_⟩⟩
  have h1 : (y i).natAbs ≤ ∑ j, (y j).natAbs :=
    Finset.single_le_sum (f := fun j => (y j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : (((y i).natAbs : ℕ) : ℤ) = |y i| := Int.natCast_natAbs _
  have h3 : |n i| ≤ |n i - y i| + |y i| := by
    have := abs_add_le (n i - y i) (y i)
    simpa using this
  have h4 : ((∑ j, (y j).natAbs : ℕ) : ℤ) ≥ |y i| := by rw [← h2]; exact_mod_cast h1
  push_cast at hi h4 ⊢
  simp only [Pi.sub_apply]
  linarith

lemma VanishesFar.finset_sum {ι : Type*} (F : Finset ι) (f : ι → (Fin 3 → ℤ) → ℝ)
    (hf : ∀ y ∈ F, VanishesFar (f y)) : VanishesFar (fun n => ∑ y ∈ F, f y n) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using VanishesFar.zero
  | insert a F ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a F)).add
      (ih (fun y hy => hf y (Finset.mem_insert_of_mem hy)))
    refine fun ε hε => ?_
    obtain ⟨R, hR⟩ := h1 ε hε
    exact ⟨R, fun n hn => by simpa [Finset.sum_insert ha] using hR n hn⟩

/-! ## The maximum principle -/

private lemma card_sum_const (M : ℝ) : (∑ _σ : Fin 3 → Bool, M) = 8 * M := by
  simp [Finset.sum_const, Finset.card_univ]

/-- One side of the maximum principle. -/
lemma harmonic_vanishing_far_nonpos (f : (Fin 3 → ℤ) → ℝ)
    (hh : ∀ n, f n = (1 / 8) * ∑ σ : Fin 3 → Bool, f (n + sgn σ)) (hv : VanishesFar f) :
    ∀ n, f n ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha⟩ := hcon
  obtain ⟨R, hR⟩ := hv (f a) ha
  set B : Finset (Fin 3 → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(R : ℤ)) R) with hB
  have hmem : ∀ y, y ∉ B → ∃ i, (R : ℤ) < |y i| := by
    intro y hy
    by_contra hc
    push Not at hc
    apply hy
    rw [hB, Fintype.mem_piFinset]
    intro i
    have := abs_le.mp (hc i)
    exact Finset.mem_Icc.mpr this
  have haB : a ∈ B := by
    by_contra hc
    have := hR a (hmem a hc)
    linarith [le_abs_self (f a)]
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image B f ⟨a, haB⟩
  set M := f x₀ with hMdef
  have hM : f a ≤ M := hmax a haB
  have hglob : ∀ y, f y ≤ M := by
    intro y
    by_cases hy : y ∈ B
    · exact hmax y hy
    · have := hR y (hmem y hy)
      linarith [le_abs_self (f y)]
  -- a point at the maximum hands it on to its neighbour `(1,1,1)`
  have hstep : ∀ x, f x = M → f (x + sgn (fun _ => true)) = M := by
    intro x hx
    have h1 := hh x
    rw [hx] at h1
    have h2 : (∑ σ : Fin 3 → Bool, f (x + sgn σ)) = ∑ _σ : Fin 3 → Bool, M := by
      rw [card_sum_const]; linarith
    exact (Finset.sum_eq_sum_iff_of_le (fun σ _ => hglob (x + sgn σ))).mp h2 _ (Finset.mem_univ _)
  have hline : ∀ k : ℕ, f (fun i => x₀ i + (k : ℤ)) = M := by
    intro k
    induction k with
    | zero => simp [hMdef]
    | succ k ih =>
      have := hstep _ ih
      have e : (fun i => x₀ i + (k : ℤ)) + sgn (fun _ => true) = fun i => x₀ i + ((k + 1 : ℕ) : ℤ) := by
        funext i; simp [sgn]; ring
      rw [e] at this; exact this
  have hx0 : -(R : ℤ) ≤ x₀ 0 := by
    have := Fintype.mem_piFinset.mp hx₀ 0
    exact (Finset.mem_Icc.mp this).1
  have hfar := hR (fun i => x₀ i + ((2 * R + 1 : ℕ) : ℤ)) ⟨0, by
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    push_cast; linarith⟩
  rw [hline] at hfar
  linarith [le_abs_self M]

/-- **The maximum principle.** A count that is the mean of its eight neighbours everywhere and vanishes far
is zero. -/
theorem harmonic_vanishing_far_is_zero (f : (Fin 3 → ℤ) → ℝ)
    (hh : ∀ n, f n = (1 / 8) * ∑ σ : Fin 3 → Bool, f (n + sgn σ)) (hv : VanishesFar f) :
    f = 0 := by
  funext n
  have h1 := harmonic_vanishing_far_nonpos f hh hv n
  have h2 := harmonic_vanishing_far_nonpos (fun n => -1 * f n)
    (fun n => by
      have := hh n
      rw [← Finset.mul_sum]; linarith)
    (hv.const_mul (-1)) n
  simp only [Pi.zero_apply]
  linarith

/-- Two counts in balance with the same source, both vanishing far, are the same count. -/
theorem steady_count_unique (f g S : (Fin 3 → ℤ) → ℝ)
    (hf : ∀ n, f n - (1 / 8) * ∑ σ : Fin 3 → Bool, f (n + sgn σ) = S n)
    (hg : ∀ n, g n - (1 / 8) * ∑ σ : Fin 3 → Bool, g (n + sgn σ) = S n)
    (vf : VanishesFar f) (vg : VanishesFar g) : f = g := by
  have h := harmonic_vanishing_far_is_zero (fun n => f n - g n)
    (fun n => by
      have h1 := hf n; have h2 := hg n
      rw [Finset.sum_sub_distrib]; linarith)
    (vf.sub vg)
  funext n
  have := congrFun h n
  simp only [Pi.zero_apply] at this
  linarith

private lemma balance_const_mul (s : ℝ) (n : Fin 3 → ℤ) :
    s * G n - (1 / 8) * ∑ σ : Fin 3 → Bool, s * G (n + sgn σ) = if n = 0 then s else 0 := by
  have h := visit_count_balance n
  rw [← Finset.mul_sum]
  have : s * G n - 1 / 8 * (s * ∑ σ : Fin 3 → Bool, G (n + sgn σ))
      = s * (G n - 1 / 8 * ∑ σ : Fin 3 → Bool, G (n + sgn σ)) := by ring
  rw [this, h]
  split_ifs <;> simp

/-- A steady count in balance with a point source of strength `s` at `0` and vanishing far is `s G`. -/
theorem steady_count_is_the_visit_count (f : (Fin 3 → ℤ) → ℝ) (s : ℝ)
    (hf : ∀ n, f n - (1 / 8) * ∑ σ : Fin 3 → Bool, f (n + sgn σ) = if n = 0 then s else 0)
    (vf : VanishesFar f) : ∀ n, f n = s * G n := by
  have h := steady_count_unique f (fun n => s * G n) (fun n => if n = 0 then s else 0) hf
    (balance_const_mul s) vf (G_vanishes_far.const_mul s)
  exact fun n => congrFun h n

/-- A finite source: the sum of the sources' visit counts is in balance with it, vanishes far, and is the
only count that does both. -/
theorem steady_count_of_a_finite_source (F : Finset (Fin 3 → ℤ)) (s : (Fin 3 → ℤ) → ℝ) :
    (∀ n, (∑ y ∈ F, s y * G (n - y))
        - (1 / 8) * ∑ σ : Fin 3 → Bool, ∑ y ∈ F, s y * G (n + sgn σ - y)
        = if n ∈ F then s n else 0) ∧
    VanishesFar (fun n => ∑ y ∈ F, s y * G (n - y)) ∧
    (∀ f : (Fin 3 → ℤ) → ℝ,
      (∀ n, f n - (1 / 8) * ∑ σ : Fin 3 → Bool, f (n + sgn σ) = if n ∈ F then s n else 0) →
      VanishesFar f → f = fun n => ∑ y ∈ F, s y * G (n - y)) := by
  have hbal : ∀ n, (∑ y ∈ F, s y * G (n - y))
        - (1 / 8) * ∑ σ : Fin 3 → Bool, ∑ y ∈ F, s y * G (n + sgn σ - y)
        = if n ∈ F then s n else 0 := by
    intro n
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have : ∀ y ∈ F, s y * G (n - y) - 1 / 8 * ∑ σ : Fin 3 → Bool, s y * G (n + sgn σ - y)
        = if n = y then s y else 0 := by
      intro y _
      have e : ∀ σ : Fin 3 → Bool, n + sgn σ - y = (n - y) + sgn σ := fun σ => by abel
      simp only [e]
      rw [balance_const_mul (s y) (n - y)]
      simp only [sub_eq_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  have hvan : VanishesFar (fun n => ∑ y ∈ F, s y * G (n - y)) :=
    VanishesFar.finset_sum F (fun y n => s y * G (n - y))
      (fun y _ => (G_vanishes_far.translate y).const_mul (s y))
  exact ⟨hbal, hvan, fun f hf vf =>
    steady_count_unique f _ (fun n => if n ∈ F then s n else 0) hf hbal vf hvan⟩

/-- The far field on the six axes: `2k · f → 2 s / π`. -/
theorem the_far_field_on_the_axes (f : (Fin 3 → ℤ) → ℝ) (s : ℝ)
    (hf : ∀ n, f n - (1 / 8) * ∑ σ : Fin 3 → Bool, f (n + sgn σ) = if n = 0 then s else 0)
    (vf : VanishesFar f) (ax : Fin 3) (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) :
    Tendsto (fun k : ℕ => (2 * (k : ℝ)) * f (fun i => if i = ax then 2 * sg * (k : ℤ) else 0))
      atTop (𝓝 (2 * s / Real.pi)) := by
  have h := (all_six_axes_far_field ax sg hsg).1
  have h2 := h.const_mul s
  have e : s * (2 / Real.pi) = 2 * s / Real.pi := by ring
  rw [e] at h2
  refine h2.congr (fun k => ?_)
  rw [steady_count_is_the_visit_count f s hf vf]
  ring

end Physics.Gravity.TheSteadyCountIsUnique

#print axioms Physics.Gravity.TheSteadyCountIsUnique.G_vanishes_far
#print axioms Physics.Gravity.TheSteadyCountIsUnique.harmonic_vanishing_far_is_zero
#print axioms Physics.Gravity.TheSteadyCountIsUnique.steady_count_is_the_visit_count
#print axioms Physics.Gravity.TheSteadyCountIsUnique.steady_count_of_a_finite_source
#print axioms Physics.Gravity.TheSteadyCountIsUnique.the_far_field_on_the_axes
