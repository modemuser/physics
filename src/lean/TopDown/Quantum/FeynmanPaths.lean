import Mathlib

/-!
# A power of a step matrix is a sum over paths (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-019
**Shows:**
- Formalises top-down statements including sum_cons, pathWeight_cons, pow_eq_path_sum_indicator, pow_eq_path_sum, turn_weight, turn_weight_total.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.FeynmanPaths

open Finset

section FeynmanPaths

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]

/-- The weight of a path `p` of `n` steps: the product of the weights of its steps. -/
def pathWeight (M : Matrix ι ι R) {n : ℕ} (p : Fin (n + 1) → ι) : R :=
  ∏ t : Fin n, M (p t.castSucc) (p t.succ)

omit [DecidableEq ι] in
/-- A sum over all lists of `n + 2` states is a sum over the first state and the rest. -/
theorem sum_cons {n : ℕ} (f : (Fin (n + 2) → ι) → R) :
    ∑ p, f p = ∑ k : ι, ∑ q : Fin (n + 1) → ι, f (Fin.cons k q) := by
  refine ((Fin.consEquiv (fun _ : Fin (n + 2) => ι)).sum_comp f).symm.trans ?_
  exact Fintype.sum_prod_type _

omit [Fintype ι] [DecidableEq ι] in
/-- The weight of a path whose first state is `k` and whose rest is `q`: the first step
times the weight of the rest. -/
theorem pathWeight_cons (M : Matrix ι ι R) {n : ℕ} (k : ι) (q : Fin (n + 1) → ι) :
    pathWeight M (Fin.cons k q : Fin (n + 2) → ι) = M k (q 0) * pathWeight M q := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  congr 1

/-- A power of a step matrix is a sum over paths, with the two end conditions written as
indicator factors. -/
theorem pow_eq_path_sum_indicator (M : Matrix ι ι R) (n : ℕ) (i j : ι) :
    (M ^ n) i j =
      ∑ p : Fin (n + 1) → ι,
        if p 0 = i ∧ p (Fin.last n) = j then pathWeight M p else 0 := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    rw [Fintype.sum_eq_single (fun _ => i)]
    · simp [pathWeight, eq_comm]
    · intro p hp
      have : p 0 ≠ i := fun h => hp (funext fun t => by rw [Fin.fin_one_eq_zero t, h])
      simp [this]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, sum_cons]
    have hlast : ∀ (k : ι) (q : Fin (n + 1) → ι),
        (Fin.cons k q : Fin (n + 2) → ι) (Fin.last (n + 1)) = q (Fin.last n) := by
      intro k q
      rw [← Fin.succ_last, Fin.cons_succ]
    simp only [Fin.cons_zero, pathWeight_cons, hlast, ih, Finset.mul_sum]
    -- on both sides, sum over the first state last
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    -- left: the first state of the rest must be the state reached by the first step;
    -- right: the first state must be `i`
    rw [Fintype.sum_eq_single (q 0) (fun k hk => by simp [Ne.symm hk]),
      Fintype.sum_eq_single i (fun k hk => by simp [hk])]
    simp

/-- **A power of a step matrix is a sum over paths.**  The entry `(M ^ n) i j` is the sum
of the weights of all paths of `n` steps that start at `i` and end at `j`. -/
theorem pow_eq_path_sum (M : Matrix ι ι R) (n : ℕ) (i j : ι) :
    (M ^ n) i j =
      ∑ p ∈ univ.filter (fun p : Fin (n + 1) → ι => p 0 = i ∧ p (Fin.last n) = j),
        ∏ t : Fin n, M (p t.castSucc) (p t.succ) := by
  rw [pow_eq_path_sum_indicator, Finset.sum_filter]
  rfl

end FeynmanPaths

section Turns

variable {R : Type*} [CommRing R]

/-- The two-state step table.  Keeping the direction costs `c`; turning from `true` to
`false` costs `s`; turning from `false` to `true` costs `-s`. -/
def flip (c s : R) : Bool → Bool → R
  | true, true => c
  | false, false => c
  | true, false => s
  | false, true => -s

/-- The number of steps on which the direction is kept. -/
def stays {n : ℕ} (d : Fin (n + 1) → Bool) : ℕ :=
  (univ.filter fun t : Fin n => d t.castSucc = d t.succ).card

/-- The number of turns from `true` to `false`. -/
def turnsDown {n : ℕ} (d : Fin (n + 1) → Bool) : ℕ :=
  (univ.filter fun t : Fin n => d t.castSucc = true ∧ d t.succ = false).card

/-- The number of turns from `false` to `true`. -/
def turnsUp {n : ℕ} (d : Fin (n + 1) → Bool) : ℕ :=
  (univ.filter fun t : Fin n => d t.castSucc = false ∧ d t.succ = true).card

/-- **The weight of a zigzag.**  The weight of a sequence of directions depends only on
how often it goes straight and how often it turns each way. -/
theorem turn_weight (c s : R) {n : ℕ} (d : Fin (n + 1) → Bool) :
    ∏ t : Fin n, flip c s (d t.castSucc) (d t.succ) =
      c ^ stays d * s ^ turnsDown d * (-s) ^ turnsUp d := by
  have step : ∀ a b : Bool, flip c s a b =
      c ^ (if a = b then 1 else 0) * s ^ (if a = true ∧ b = false then 1 else 0) *
        (-s) ^ (if a = false ∧ b = true then 1 else 0) := by
    intro a b
    cases a <;> cases b <;> simp [flip]
  simp only [step, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, stays, turnsDown,
    turnsUp, Finset.card_filter]

/-- Every step is a stay or a turn one way or the other: the three counts add to `n`. -/
theorem turn_weight_total {n : ℕ} (d : Fin (n + 1) → Bool) :
    stays d + turnsDown d + turnsUp d = n := by
  simp only [stays, turnsDown, turnsUp, Finset.card_filter, ← Finset.sum_add_distrib]
  have : ∀ t : Fin n,
      (if d t.castSucc = d t.succ then 1 else 0) +
        (if d t.castSucc = true ∧ d t.succ = false then 1 else 0) +
        (if d t.castSucc = false ∧ d t.succ = true then 1 else 0) = 1 := by
    intro t
    cases d t.castSucc <;> cases d t.succ <;> simp
  simp [this]

/-- The two-state table as a matrix. -/
def flipMatrix (c s : R) : Matrix Bool Bool R := Matrix.of (flip c s)

/-- **The two-state coin as a sum over zigzags.**  The entry `(flipMatrix c s ^ n) a b`
is the sum, over all sequences of directions from `a` to `b`, of
`c ^ stays * s ^ turnsDown * (-s) ^ turnsUp`. -/
theorem flip_pow_eq_zigzag_sum (c s : R) (n : ℕ) (a b : Bool) :
    (flipMatrix c s ^ n) a b =
      ∑ d ∈ univ.filter (fun d : Fin (n + 1) → Bool => d 0 = a ∧ d (Fin.last n) = b),
        c ^ stays d * s ^ turnsDown d * (-s) ^ turnsUp d := by
  rw [pow_eq_path_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← turn_weight]
  rfl

/-- **Without mass there is no turn.**  With `s = 0` every zigzag that turns at least once
has the weight nothing: of all the ways from one event to another only the one unbroken run
counts. -/
theorem massless_no_turn (c : R) {n : ℕ} (d : Fin (n + 1) → Bool)
    (h : 0 < turnsDown d + turnsUp d) :
    c ^ stays d * (0 : R) ^ turnsDown d * (-(0 : R)) ^ turnsUp d = 0 := by
  rcases Nat.eq_zero_or_pos (turnsDown d) with h0 | h0
  · have h1 : turnsUp d ≠ 0 := by omega
    rw [neg_zero, zero_pow h1, mul_zero]
  · rw [zero_pow (Nat.pos_iff_ne_zero.mp h0), mul_zero, zero_mul]

/-- The unbroken run, with `c = 1`, has the weight one whatever its length. -/
theorem unbroken_run_weight {n : ℕ} (d : Fin (n + 1) → Bool) (hd : turnsDown d = 0)
    (hu : turnsUp d = 0) : (1 : R) ^ stays d * (0 : R) ^ turnsDown d * (-(0 : R)) ^ turnsUp d = 1 := by
  rw [hd, hu]; simp

end Turns

end TopDown.Quantum.FeynmanPaths
