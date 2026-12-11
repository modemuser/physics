import Mathlib
import Physics.SpaceTime.RuleInTimeOnLinks

/-!
# Feynman's sum over paths for the model's own step

**Records:** CRY-605, CRY-606
**Shows:**
- the model's one-tick step on link states is a kernel on the finite set of links: `scatter (chain Net n hn) 8 f = K *ᵥ f` with `K ℓ ℓ' = (1/4)·[ℓ' arrives where ℓ leaves] − [ℓ' = rev ℓ]` (`chain scatter eq kernel`).
- The `t`-tick step is the matrix power: `scatter^[t] f = K^t *ᵥ f` (`chain iterate eq pow`).
- A general lemma for any square matrix over a commutative semiring (`pow_succ_apply_eq_sum_paths`): `(K^(t+1)) i j` is the sum, over all `q : Fin t → ι` of intermediate points, of the product of the `t+1` entries along the path `j → q 0 → … → q (t-1) → i` (`wt`).
- For the E8 construction (`chain weight`): the weight of a path of links is `0` if some step is not allowed (consecutive links must meet at a place), and otherwise `(1/4)^passes · (−3/4)^turnBacks`, with `passes` the steps that go on and `turnBacks` the steps back along the same line (`chain sum over paths`).
- The classical count: the entrywise square of the kernel has entries `1/16` and `9/16` (`CountsAreWalkers`); its `t`-step is the sum over the same paths of the squared weights, no interference (`chain count sum over paths`, `chain count weight`).
**Does not show:**
- The action / phase form `e^{iS}`; the continuum limit; anything with phases or fields (Aharonov–Bohm); that amounts on links scatter (the old premise LINKS/SCATTER stays); that the weights `1/4`, `−3/4` are the model's (they are the old `scatter` with `q = 8`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.SumOverPathsOnLinks

open Finset Matrix Physics.Util.FiniteNet Physics.SpaceTime.RuleInTimeOnLinks

set_option linter.unusedSectionVars false

/-! ### The general lemma -/

section General

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

/-- Weight of the path `j → q 0 → … → q (t-1) → i` of `t+1` steps: the product of the kernel
entries along it. -/
def wt (K : Matrix ι ι R) : (t : ℕ) → ι → (Fin t → ι) → ι → R
  | 0, i, _, j => K i j
  | t + 1, i, q, j => K (q 0) j * wt K t i (Fin.tail q) (q 0)

/-- **Sum over paths** for any finite matrix: `(K^(t+1)) i j = Σ_q wt K t i q j`. -/
theorem pow_succ_apply_eq_sum_paths (K : Matrix ι ι R) :
    ∀ (t : ℕ) (i j : ι), (K ^ (t + 1)) i j = ∑ q : Fin t → ι, wt K t i q j := by
  intro t
  induction t with
  | zero => intro i j; simp [wt]
  | succ t ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    have h : ∀ x, (K ^ (t + 1)) i x * K x j =
        ∑ q : Fin t → ι, K x j * wt K t i q x := by
      intro x
      rw [ih, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun q _ => mul_comm _ _)
    simp_rw [h]
    rw [← Fintype.sum_prod_type', ← (Fin.consEquiv (fun _ : Fin (t + 1) => ι)).sum_comp]
    refine Finset.sum_congr rfl (fun ⟨x, q⟩ _ => ?_)
    simp [wt, Fin.consEquiv]

/-- The weight of the squared kernel (entrywise square) is the square of the weight. -/
theorem wt_map_sq (K : Matrix ι ι R) :
    ∀ (t : ℕ) (i : ι) (q : Fin t → ι) (j : ι),
      wt (K.map (fun x => x ^ 2)) t i q j = (wt K t i q j) ^ 2 := by
  intro t
  induction t with
  | zero => intro i q j; simp [wt]
  | succ t ih => intro i q j; simp [wt, ih, mul_pow]

/-- Sum over paths with squared entries: the entrywise square's `t+1`-step. -/
theorem pow_succ_apply_map_sq (K : Matrix ι ι R) (t : ℕ) (i j : ι) :
    ((K.map (fun x => x ^ 2)) ^ (t + 1)) i j = ∑ q : Fin t → ι, (wt K t i q j) ^ 2 := by
  rw [pow_succ_apply_eq_sum_paths]
  exact Finset.sum_congr rfl (fun q _ => wt_map_sq K t i q j)

end General

/-! ### The tower's step as a kernel on links -/

section Tower

variable (n : ℕ) [NeZero n] (hn : 2 ≤ n)

/-- The tower's one-tick kernel on links. An amount on link `ℓ'` goes, at the place it arrives at,
to each of the other seven links leaving that place with amplitude `1/4`, and back along its own
line (`ℓ = rev ℓ'`) with amplitude `1/4 - 1 = -3/4`; to links leaving elsewhere, `0`.
`K ℓ ℓ'` = amplitude from `ℓ'` to `ℓ`. -/
noncomputable def K : Matrix (Link n) (Link n) ℝ :=
  Matrix.of fun l l' =>
    (1 / 4 : ℝ) * (if (towerNet n hn).dst l' = (towerNet n hn).src l then 1 else 0) -
      (if l' = (towerNet n hn).rev l then 1 else 0)

/-- The one-tick step is the kernel `K` applied to the link state. -/
theorem tower_scatter_eq_kernel (f : Link n → ℝ) :
    scatter (towerNet n hn) 8 f = K n hn *ᵥ f := by
  funext l
  have hp : (towerNet n hn).p f ((towerNet n hn).src l) =
      ∑ l', (if (towerNet n hn).dst l' = (towerNet n hn).src l then f l' else 0) := by
    unfold Net.p
    rw [Finset.sum_filter]
  unfold scatter
  rw [hp]
  simp only [K, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum]
  simp [ite_mul]
  norm_num

/-- The `t`-tick step is the `t`-th power of the kernel. -/
theorem tower_iterate_eq_pow (t : ℕ) (f : Link n → ℝ) :
    (scatter (towerNet n hn) 8)^[t] f = (K n hn ^ t) *ᵥ f := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, tower_scatter_eq_kernel, Matrix.mulVec_mulVec, pow_succ]

/-- The next link `a` may follow the previous link `b`: `b` arrives where `a` leaves. -/
def Ok (a b : Link n) : Prop := (towerNet n hn).dst b = (towerNet n hn).src a

/-- A step is a turn-back when `a` is `b` reversed. -/
def Back (a b : Link n) : Prop := a = (towerNet n hn).rev b

open Classical

/-- The entries of `K`: `-3/4` back along the line, `1/4` onward at the same place, else `0`. -/
theorem K_entry (a b : Link n) :
    K n hn a b = if Ok n hn a b then (if Back n hn a b then (-3 / 4 : ℝ) else 1 / 4) else 0 := by
  have hb : Back n hn a b ↔ b = (towerNet n hn).rev a := by
    unfold Back
    constructor
    · intro h; have := congrArg (towerNet n hn).rev h; rw [(towerNet n hn).rev_rev] at this
      exact this.symm
    · intro h; rw [h, (towerNet n hn).rev_rev]
  have hok : Back n hn a b → Ok n hn a b := by
    intro h
    unfold Ok
    unfold Back at h
    rw [h, (towerNet n hn).src_rev]
  simp only [K, Matrix.of_apply]
  by_cases h1 : (towerNet n hn).dst b = (towerNet n hn).src a <;> by_cases h2 : b = (towerNet n hn).rev a
  · have h1o : Ok n hn a b := h1
    have h2b : Back n hn a b := hb.2 h2
    rw [if_pos h1, if_pos h2, if_pos h1o, if_pos h2b]; norm_num
  · have h1o : Ok n hn a b := h1
    have h2b : ¬ Back n hn a b := fun h => h2 (hb.1 h)
    rw [if_pos h1, if_neg h2, if_pos h1o, if_neg h2b]; norm_num
  · have h1o : ¬ Ok n hn a b := h1
    have h2b : Back n hn a b := hb.2 h2
    exact absurd (hok h2b) h1o
  · have h1o : ¬ Ok n hn a b := h1
    have h2b : ¬ Back n hn a b := fun h => h2 (hb.1 h)
    rw [if_neg h1, if_neg h2, if_neg h1o]; norm_num

/-! ### Paths of links: allowed steps, passes, turn-backs -/

/-- A path `j → q 0 → … → q (t-1) → i` of `t+1` steps is allowed when every step is. -/
def Allowed : (t : ℕ) → Link n → (Fin t → Link n) → Link n → Prop
  | 0, i, _, j => Ok n hn i j
  | t + 1, i, q, j => Ok n hn (q 0) j ∧ Allowed t i (Fin.tail q) (q 0)

/-- The number of steps of the path that go on (not back along the same line), among allowed
steps. -/
noncomputable def passes : (t : ℕ) → Link n → (Fin t → Link n) → Link n → ℕ
  | 0, i, _, j => if Ok n hn i j ∧ ¬ Back n hn i j then 1 else 0
  | t + 1, i, q, j =>
      (if Ok n hn (q 0) j ∧ ¬ Back n hn (q 0) j then 1 else 0) + passes t i (Fin.tail q) (q 0)

/-- The number of steps of the path that turn back along their own line. -/
noncomputable def turnBacks : (t : ℕ) → Link n → (Fin t → Link n) → Link n → ℕ
  | 0, i, _, j => if Back n hn i j then 1 else 0
  | t + 1, i, q, j =>
      (if Back n hn (q 0) j then 1 else 0) + turnBacks t i (Fin.tail q) (q 0)

/-- **The weight of a path of links** (the product of the one-tick amplitudes along it): `0` if
some step is not allowed (consecutive links must meet at a place), and otherwise
`(1/4)^passes · (-3/4)^turnBacks`. -/
theorem tower_weight :
    ∀ (t : ℕ) (i : Link n) (q : Fin t → Link n) (j : Link n),
      wt (K n hn) t i q j =
        if Allowed n hn t i q j then
          (1 / 4 : ℝ) ^ passes n hn t i q j * (-3 / 4 : ℝ) ^ turnBacks n hn t i q j
        else 0 := by
  intro t
  induction t with
  | zero =>
    intro i q j
    simp only [wt, K_entry, Allowed]
    by_cases h1 : Ok n hn i j <;> by_cases h2 : Back n hn i j <;>
      simp [h1, h2, passes, turnBacks]
  | succ t ih =>
    intro i q j
    simp only [wt, ih, K_entry, Allowed, passes, turnBacks]
    by_cases h1 : Ok n hn (q 0) j <;> by_cases h2 : Back n hn (q 0) j <;>
      by_cases h3 : Allowed n hn t i (Fin.tail q) (q 0) <;>
      simp [h1, h2, h3, pow_add] <;> ring

/-- **Feynman's sum over paths for the tower's own step.** The amplitude to go from link `j` to
link `i` in `t+1` ticks is the sum over all paths of intermediate links of the product of the
one-tick amplitudes, each path with weight `(1/4)^passes (-3/4)^turnBacks` if allowed, else `0`. -/
theorem tower_sum_over_paths (t : ℕ) (i j : Link n) :
    (K n hn ^ (t + 1)) i j = ∑ q : Fin t → Link n,
      (if Allowed n hn t i q j then
        (1 / 4 : ℝ) ^ passes n hn t i q j * (-3 / 4 : ℝ) ^ turnBacks n hn t i q j
      else 0) := by
  rw [pow_succ_apply_eq_sum_paths]
  exact Finset.sum_congr rfl (fun q _ => tower_weight n hn t i q j)

/-- The classical count of walkers (`CountsAreWalkers`): the entrywise square of the kernel has
entries `1/16` (on) and `9/16` (back); its `t+1`-step is the sum over the same paths of the
squared amplitudes, no interference. -/
theorem tower_count_sum_over_paths (t : ℕ) (i j : Link n) :
    ((K n hn).map (fun x => x ^ 2) ^ (t + 1)) i j =
      ∑ q : Fin t → Link n, (wt (K n hn) t i q j) ^ 2 :=
  pow_succ_apply_map_sq (K n hn) t i j

/-- The same, with the weights written out: `(1/16)^passes (9/16)^turnBacks` on allowed paths. -/
theorem tower_count_weight (t : ℕ) (i j : Link n) :
    ((K n hn).map (fun x => x ^ 2) ^ (t + 1)) i j = ∑ q : Fin t → Link n,
      (if Allowed n hn t i q j then
        (1 / 16 : ℝ) ^ passes n hn t i q j * (9 / 16 : ℝ) ^ turnBacks n hn t i q j
      else 0) := by
  rw [tower_count_sum_over_paths]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [tower_weight]
  split_ifs
  · rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm _ 2, pow_mul, pow_mul]
    norm_num
  · simp

end Tower

end Physics.SpaceTime.SumOverPathsOnLinks
