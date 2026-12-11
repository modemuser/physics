import Physics.Stack.MovedFrame
import Mixed.Bridge.RestOnArmPairs

/-!
# No still count on the stack's roots gives the field at rest a source

**Records:** CRY-208
**Shows:**
- `diff_ridge`, `sum_killed`: a ridge `x ↦ g (ℓ x)` is killed by the difference along `d` when `ℓ d = 0` (`diff_ridge`), and a finite sum of ridges `r k` with kernel steps `d k` is killed by the composition of the differences along the `d k` (`sum_killed`, any list of ridges).
- `diff_meanS`, `prodDiff_meanS`: differences commute with a mean over any fixed finite set of steps (any finite `S` and any divisor), so with `avg` (`avg_eq_meanS`) and `avg12` (`avg12_eq_meanS`).
- `prodDiff_pt_ne`: the composition of differences along nonzero steps, applied to the point source, is not the zero function.
- `no_balance_meanS`, `no_ridge_balance_avg`, `no_ridge_balance_avg12`, and the same in the sign `mean less f = minus the point` (`no_ridge_balance_avg_neg`, `no_ridge_balance_avg12_neg`): no finite sum of ridge functions satisfies the balance with a point source, for the eight-step mean and the twelve-step mean.
- `stack_is_ridge_sum`, `no_still_count_avg`, `no_still_count_avg12`: for the 240 roots (`rootList P8`, and any other finite list of vectors), the amount a still count gives the places is a sum of ridges with `ℓ_α x = pair α (RestOnShifts.emb x) = lin (coef α) x`, so it has no source.
**Does not show:**
- Anything about counts that change from day to day, or that carry the place or the day as a label of their own (those are not still counts on the roots, and are not ridge sums).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.NoStillCount

noncomputable section

open TopDown.Statics.Green.GreenFunction Mixed.Bridge.RestOnArmPairs

/-! ## Differences -/

/-- The difference along the step `d`. -/
def diff (d : Z3) (f : Z3 → ℝ) : Z3 → ℝ := fun x => f (x + d) - f x

/-- The composition of the differences along a list of steps. -/
def prodDiff : List Z3 → (Z3 → ℝ) → (Z3 → ℝ)
  | [], f => f
  | d :: ds, f => diff d (prodDiff ds f)

theorem diff_comm (d e : Z3) (f : Z3 → ℝ) : diff d (diff e f) = diff e (diff d f) := by
  funext x
  simp only [diff]
  rw [add_right_comm x d e]
  ring

theorem diff_add (d : Z3) (f g : Z3 → ℝ) : diff d (f + g) = diff d f + diff d g := by
  funext x; simp only [diff, Pi.add_apply]; ring

theorem diff_sub (d : Z3) (f g : Z3 → ℝ) : diff d (f - g) = diff d f - diff d g := by
  funext x; simp only [diff, Pi.sub_apply]; ring

theorem diff_zero (d : Z3) : diff d (0 : Z3 → ℝ) = 0 := by
  funext x; simp [diff]

theorem prodDiff_add (ds : List Z3) (f g : Z3 → ℝ) :
    prodDiff ds (f + g) = prodDiff ds f + prodDiff ds g := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [prodDiff, ih, diff_add]

theorem prodDiff_sub (ds : List Z3) (f g : Z3 → ℝ) :
    prodDiff ds (f - g) = prodDiff ds f - prodDiff ds g := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [prodDiff, ih, diff_sub]

theorem prodDiff_zero (ds : List Z3) : prodDiff ds (0 : Z3 → ℝ) = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [prodDiff, ih, diff_zero]

theorem diff_prodDiff (d : Z3) (ds : List Z3) (f : Z3 → ℝ) :
    diff d (prodDiff ds f) = prodDiff ds (diff d f) := by
  induction ds with
  | nil => rfl
  | cons e ds ih => simp only [prodDiff, diff_comm d e, ih]

/-! ## Item 1: ridge functions are killed -/

/-- The linear form with whole coefficients `a` on whole triples. -/
def lin (a x : Z3) : ℤ := a 0 * x 0 + a 1 * x 1 + a 2 * x 2

theorem lin_add (a x d : Z3) : lin a (x + d) = lin a x + lin a d := by
  simp only [lin, Pi.add_apply]; ring

/-- **A ridge is killed by the difference along a step it is constant on.** -/
theorem diff_ridge (a d : Z3) (g : ℤ → ℝ) (h : lin a d = 0) :
    diff d (fun x => g (lin a x)) = 0 := by
  funext x
  simp [diff, lin_add, h]

/-- The explicit whole kernel vector of a linear form on three whole numbers. -/
def kvec (a : Z3) : Z3 := if a 0 = 0 ∧ a 1 = 0 then ![1, 0, 0] else ![a 1, -a 0, 0]

theorem kvec_ne (a : Z3) : kvec a ≠ 0 := by
  unfold kvec
  split_ifs with h
  · intro hz; have := congrFun hz 0; simp at this
  · intro hz
    have h0 := congrFun hz 0
    have h1 := congrFun hz 1
    simp at h0 h1
    exact h ⟨h1, h0⟩

theorem lin_kvec (a : Z3) : lin a (kvec a) = 0 := by
  unfold kvec
  split_ifs with h
  · simp [lin, h.1, h.2]
  · simp [lin]; ring

/-- **A finite sum of ridges is killed by the product of the differences.** -/
theorem sum_killed {ι : Type*} (r : ι → Z3 → ℝ) (d : ι → Z3) (hr : ∀ k, diff (d k) (r k) = 0)
    (L : List ι) :
    prodDiff (L.map d) (fun x => (L.map fun k => r k x).sum) = 0 := by
  induction L with
  | nil => funext x; simp [prodDiff]
  | cons k L ih =>
    have e : (fun x => ((k :: L).map fun k => r k x).sum)
        = r k + (fun x => (L.map fun k => r k x).sum) := by
      funext x; simp
    rw [List.map_cons, e, prodDiff, prodDiff_add, ih, add_zero, diff_prodDiff, hr, prodDiff_zero]

/-! ## Item 2: differences commute with a mean -/

/-- The mean over a fixed finite set of steps, with a divisor. -/
def meanS (S : Finset Z3) (c : ℝ) (f : Z3 → ℝ) : Z3 → ℝ := fun x => (∑ e ∈ S, f (x + e)) / c

theorem avg_eq_meanS : avg = meanS steps 8 := rfl

theorem avg12_eq_meanS : avg12 = meanS steps12 12 := rfl

theorem diff_meanS (S : Finset Z3) (c : ℝ) (d : Z3) (f : Z3 → ℝ) :
    diff d (meanS S c f) = meanS S c (diff d f) := by
  funext x
  simp only [diff, meanS, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [add_right_comm x d e]

theorem prodDiff_meanS (S : Finset Z3) (c : ℝ) (ds : List Z3) (f : Z3 → ℝ) :
    prodDiff ds (meanS S c f) = meanS S c (prodDiff ds f) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [prodDiff, ih, diff_meanS]

theorem meanS_zero (S : Finset Z3) (c : ℝ) : meanS S c (0 : Z3 → ℝ) = 0 := by
  funext x; simp [meanS]

/-! ## Item 3: the point source is not killed -/

/-- The point source at the origin. -/
def pt : Z3 → ℝ := fun x => if x = 0 then 1 else 0

theorem finite_diff (d : Z3) (h : Z3 → ℝ) (hfin : (Function.support h).Finite) :
    (Function.support (diff d h)).Finite := by
  refine (hfin.union (hfin.image fun y => y - d)).subset ?_
  intro x hx
  by_cases hxx : h x = 0
  · right
    refine ⟨x + d, ?_, by simp⟩
    intro h2
    apply hx
    simp [diff, hxx, h2]
  · left; exact hxx

theorem diff_ne (h : Z3 → ℝ) (hfin : (Function.support h).Finite) (hne : h ≠ 0) (d : Z3)
    (hd : d ≠ 0) : diff d h ≠ 0 := by
  intro hz
  obtain ⟨x0, hx0⟩ : ∃ x, h x ≠ 0 := by
    by_contra hh; push Not at hh; exact hne (funext hh)
  have per : ∀ n : ℕ, h (x0 + n • d) = h x0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := congrFun hz (x0 + n • d)
      simp only [diff, Pi.zero_apply, sub_eq_zero] at this
      rw [succ_nsmul, ← add_assoc, this, ih]
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra hh; push Not at hh; exact hd (funext hh)
  have inj : Function.Injective (fun n : ℕ => x0 + n • d) := by
    intro n m hnm
    have := congrFun hnm i
    simp only [Pi.add_apply, nsmul_eq_mul, add_right_inj] at this
    have h2 : (n : ℤ) = m := mul_right_cancel₀ hi this
    exact_mod_cast h2
  exact (Set.infinite_of_injective_forall_mem inj
    (fun n => show x0 + n • d ∈ Function.support h from by
      simp only [Function.mem_support]; rw [per]; exact hx0)) hfin

theorem prodDiff_pt_ne (ds : List Z3) (hds : ∀ d ∈ ds, d ≠ 0) :
    (Function.support (prodDiff ds pt)).Finite ∧ prodDiff ds pt ≠ 0 := by
  induction ds with
  | nil =>
    refine ⟨(Set.finite_singleton (0 : Z3)).subset ?_, ?_⟩
    · intro x hx
      by_contra hx0
      have hne : x ≠ 0 := hx0
      exact hx (by simp [prodDiff, pt, hne])
    · intro h; have := congrFun h 0; simp [prodDiff, pt] at this
  | cons d ds ih =>
    obtain ⟨h1, h2⟩ := ih (fun e he => hds e (List.mem_cons_of_mem _ he))
    exact ⟨finite_diff d _ h1, diff_ne _ h1 h2 d (hds d (List.mem_cons_self ..))⟩

/-! ## Item 4: no ridge sum balances with a point source -/

/-- **The general form.** For any mean over a finite set of steps: if the composition of differences
along nonzero steps kills `f`, then `f - mean f` is not the point source. -/
theorem no_balance_meanS (S : Finset Z3) (c : ℝ) (ds : List Z3) (hds : ∀ d ∈ ds, d ≠ 0)
    (f : Z3 → ℝ) (hf : prodDiff ds f = 0) : ¬ ∀ x, f x - meanS S c f x = pt x := by
  intro h
  have e : f - meanS S c f = pt := funext h
  have := congrArg (prodDiff ds) e
  rw [prodDiff_sub, prodDiff_meanS, hf, meanS_zero, sub_zero] at this
  exact (prodDiff_pt_ne ds hds).2 (this.symm ▸ rfl)

/-- A finite sum of ridge functions on the whole triples: a list of (coefficient triple, profile). -/
def RidgeSum (f : Z3 → ℝ) : Prop :=
  ∃ L : List (Z3 × (ℤ → ℝ)), ∀ x, f x = (L.map fun p => p.2 (lin p.1 x)).sum

theorem ridgeSum_killed {f : Z3 → ℝ} (hf : RidgeSum f) :
    ∃ ds : List Z3, (∀ d ∈ ds, d ≠ 0) ∧ prodDiff ds f = 0 := by
  obtain ⟨L, hL⟩ := hf
  refine ⟨L.map fun p => kvec p.1, ?_, ?_⟩
  · intro d hd
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hd
    exact kvec_ne _
  · have e : f = fun x => (L.map fun p => (fun x => p.2 (lin p.1 x)) x).sum := funext hL
    rw [e]
    exact sum_killed (fun p x => p.2 (lin p.1 x)) (fun p => kvec p.1)
      (fun p => diff_ridge _ _ _ (lin_kvec _)) L

theorem no_ridge_balance_meanS (S : Finset Z3) (c : ℝ) {f : Z3 → ℝ} (hf : RidgeSum f) :
    ¬ ∀ x, f x - meanS S c f x = pt x := by
  obtain ⟨ds, hds, hk⟩ := ridgeSum_killed hf
  exact no_balance_meanS S c ds hds f hk

/-- The eight-step mean: the balance `f - avg f = point source` has no ridge-sum solution. -/
theorem no_ridge_balance_avg {f : Z3 → ℝ} (hf : RidgeSum f) : ¬ ∀ x, f x - avg f x = pt x :=
  no_ridge_balance_meanS steps 8 hf

/-- The twelve-step mean. -/
theorem no_ridge_balance_avg12 {f : Z3 → ℝ} (hf : RidgeSum f) :
    ¬ ∀ x, f x - avg12 f x = pt x :=
  no_ridge_balance_meanS steps12 12 hf

/-- The other sign: `avg f - f = minus the point source`. -/
theorem no_ridge_balance_avg_neg {f : Z3 → ℝ} (hf : RidgeSum f) :
    ¬ ∀ x, avg f x - f x = - pt x := by
  intro h; exact no_ridge_balance_avg hf fun x => by linarith [h x]

theorem no_ridge_balance_avg12_neg {f : Z3 → ℝ} (hf : RidgeSum f) :
    ¬ ∀ x, avg12 f x - f x = - pt x := by
  intro h; exact no_ridge_balance_avg12 hf fun x => by linarith [h x]

/-! ## Item 5: the stack's roots -/

open Physics.E8.Storeys Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
  Physics.Stack.MovedFrame Mixed.Bridge.RestOnShifts

/-- The coefficients of the linear form `x ↦ pair α (RestOnShifts.emb x)`. -/
def coef (α : Fin 8 → ℤ) : Z3 := ![Physics.E8.FirstFiveStoreys.pair α FourIsAChi.rI, Physics.E8.FirstFiveStoreys.pair α FourIsAChi.rJ, Physics.E8.FirstFiveStoreys.pair α FourIsAChi.rK]

theorem pair_emb_lin (α : Fin 8 → ℤ) (x : Z3) : Physics.E8.FirstFiveStoreys.pair α (RestOnShifts.emb x) = lin (coef α) x := by
  unfold RestOnShifts.emb lin coef
  simp only [Physics.E8.FirstFiveStoreys.pair_add_right, pair_smul_right']
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- **The amount a still count gives a place:** the sum over a list of roots of the count read off
the moved frame, `c α (pair α (RestOnShifts.emb x))`. -/
def stillAmount (R : List (Fin 8 → ℤ)) (c : (Fin 8 → ℤ) → ℤ → ℝ) (x : Z3) : ℝ :=
  (R.map fun α => c α (Physics.E8.FirstFiveStoreys.pair α (RestOnShifts.emb x))).sum

theorem stack_is_ridge_sum (R : List (Fin 8 → ℤ)) (c : (Fin 8 → ℤ) → ℤ → ℝ) :
    RidgeSum (stillAmount R c) := by
  refine ⟨R.map fun α => (coef α, c α), fun x => ?_⟩
  simp only [stillAmount, List.map_map, Function.comp_def, pair_emb_lin]

/-- **No still count on the stack's roots has a source, eight steps.** -/
theorem no_still_count_avg (R : List (Fin 8 → ℤ)) (c : (Fin 8 → ℤ) → ℤ → ℝ) :
    ¬ ∀ x, stillAmount R c x - avg (stillAmount R c) x = pt x :=
  no_ridge_balance_avg (stack_is_ridge_sum R c)

/-- Twelve steps. -/
theorem no_still_count_avg12 (R : List (Fin 8 → ℤ)) (c : (Fin 8 → ℤ) → ℤ → ℝ) :
    ¬ ∀ x, stillAmount R c x - avg12 (stillAmount R c) x = pt x :=
  no_ridge_balance_avg12 (stack_is_ridge_sum R c)

/-- The same for the 240 roots (the certified list `rootList P8`), both means. -/
theorem no_still_count_roots (c : (Fin 8 → ℤ) → ℤ → ℝ) :
    (¬ ∀ x, stillAmount (rootList (k := 8) P8) c x
        - avg (stillAmount (rootList (k := 8) P8) c) x = pt x) ∧
    (¬ ∀ x, stillAmount (rootList (k := 8) P8) c x
        - avg12 (stillAmount (rootList (k := 8) P8) c) x = pt x) :=
  ⟨no_still_count_avg _ c, no_still_count_avg12 _ c⟩

/-- The count read off the moved frame of the place `x` is the count at the frame number
`pair α (RestOnShifts.emb x)` (the reading, by `rfl`/unfolding: `moved β α = ofPair α (pair α β)`). -/
theorem moved_frame_number (x : Z3) (α : Fin 8 → ℤ) :
    moved (RestOnShifts.emb x) α = ofPair α (Physics.E8.FirstFiveStoreys.pair α (RestOnShifts.emb x)) := rfl

end

end Mixed.Bridge.NoStillCount
