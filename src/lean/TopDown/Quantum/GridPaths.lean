import TopDown.Quantum.FeynmanPaths
import TopDown.Quantum.GridInTime

/-!
# Bodies that move by themselves: the sum over a body's own paths (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-020, QUA-050
**Shows:**
- Formalises top-down statements including pathWeightT_cons, run_eq_path_sum_indicator, run_eq_path_sum, turned_path_weight, turns_are_reading, given_field_reads_in_full.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.GridPaths

open Finset

section Paths

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]

/-- Steps `Ms 0, Ms 1, …, Ms (n−1)` taken in turn. -/
def run (Ms : ℕ → Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 1
  | n + 1 => Ms 0 * run (fun t => Ms (t + 1)) n

/-- The weight of a path under steps that change: each step taken at its own tick. -/
def pathWeightT (Ms : ℕ → Matrix ι ι R) {n : ℕ} (p : Fin (n + 1) → ι) : R :=
  ∏ t : Fin n, Ms t (p t.castSucc) (p t.succ)

omit [Fintype ι] [DecidableEq ι] in
theorem pathWeightT_cons (Ms : ℕ → Matrix ι ι R) {n : ℕ} (k : ι) (q : Fin (n + 1) → ι) :
    pathWeightT Ms (Fin.cons k q : Fin (n + 2) → ι) =
      Ms 0 k (q 0) * pathWeightT (fun t => Ms (t + 1)) q := by
  unfold pathWeightT
  rw [Fin.prod_univ_succ]
  congr 1

/-- The sum over paths with the two ends written as factors. -/
theorem run_eq_path_sum_indicator (Ms : ℕ → Matrix ι ι R) (n : ℕ) (i j : ι) :
    run Ms n i j =
      ∑ p : Fin (n + 1) → ι,
        if p 0 = i ∧ p (Fin.last n) = j then pathWeightT Ms p else 0 := by
  induction n generalizing i Ms with
  | zero =>
    rw [run, Matrix.one_apply]
    rw [Fintype.sum_eq_single (fun _ => i)]
    · simp [pathWeightT, eq_comm]
    · intro p hp
      have : p 0 ≠ i := fun h => hp (funext fun t => by rw [Fin.fin_one_eq_zero t, h])
      simp [this]
  | succ n ih =>
    rw [run, Matrix.mul_apply, FeynmanPaths.sum_cons]
    have hlast : ∀ (k : ι) (q : Fin (n + 1) → ι),
        (Fin.cons k q : Fin (n + 2) → ι) (Fin.last (n + 1)) = q (Fin.last n) := by
      intro k q
      rw [← Fin.succ_last, Fin.cons_succ]
    simp only [Fin.cons_zero, pathWeightT_cons, hlast, ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_eq_single (q 0) (fun k hk => by simp [Ne.symm hk]),
      Fintype.sum_eq_single i (fun k hk => by simp [hk])]
    simp

/-- **Steps that change from tick to tick are a sum over paths.** -/
theorem run_eq_path_sum (Ms : ℕ → Matrix ι ι R) (n : ℕ) (i j : ι) :
    run Ms n i j =
      ∑ p ∈ univ.filter (fun p : Fin (n + 1) → ι => p 0 = i ∧ p (Fin.last n) = j),
        pathWeightT Ms p := by
  rw [run_eq_path_sum_indicator, Finset.sum_filter]

omit [Fintype ι] [DecidableEq ι] in
/-- **A turn where the body is, then the step.** The weight of a path is its weight under the
fixed step times the product of the turns it met. -/
theorem turned_path_weight (S : Matrix ι ι R) (e : ℕ → ι → R) {n : ℕ} (p : Fin (n + 1) → ι) :
    pathWeightT (fun t => Matrix.of fun i j => e t i * S i j) p =
      (∏ t : Fin n, e t (p t.castSucc)) * FeynmanPaths.pathWeight S p := by
  simp only [pathWeightT, FeynmanPaths.pathWeight, Matrix.of_apply, Finset.prod_mul_distrib]

end Paths

/-- **The product of the turns along a path is the reading along it.** -/
theorem turns_are_reading {ι : Type*} (m : ℝ) (u : ℕ → ι → ℝ) {n : ℕ} (p : Fin (n + 1) → ι) :
    ∏ t : Fin n, Complex.exp (-(Complex.I * ((m * u t (p t.castSucc) : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ((∑ t : Fin n, m * u t (p t.castSucc) : ℝ) : ℂ))) := by
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_neg_distrib]

/-- **In a given field the pair's part of the count is one full reading.** -/
theorem given_field_reads_in_full {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (hK : K.transpose = K)
    (sa sb Ua Ub : ι → ℝ) (ha : K.mulVec Ua = -sa) (hb : K.mulVec Ub = -sb) :
    (1 / 2) * (sa ⬝ᵥ Ub) + (1 / 2) * (sb ⬝ᵥ Ua) = sa ⬝ᵥ Ub := by
  rw [GridInTime.readings_agree K hK sa sb Ua Ub ha hb]
  ring

/-- **If the other body has one history**, the sum over pairs of paths is that history's weight
times the sum over this body's paths. -/
theorem one_history_gives_walk {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq Q]
    (w : P → ℂ) (c : P → Q → ℂ) (q0 : Q) (v0 : ℂ) :
    ∑ p, ∑ q, w p * (if q = q0 then v0 else 0) * c p q = v0 * ∑ p, w p * c p q0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_eq_single q0 (fun q hq => by simp [hq])]
  simp
  ring

/-- **No pair part: a product.** -/
theorem no_pair_part_is_product {P Q : Type*} [Fintype P] [Fintype Q]
    (w f : P → ℂ) (v g : Q → ℂ) :
    ∑ p, ∑ q, w p * v q * (f p * g q) = (∑ p, w p * f p) * ∑ q, v q * g q := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

end TopDown.Quantum.GridPaths
