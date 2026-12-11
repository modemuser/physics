import Mathlib

/-!
# One boolean map fed its own answer and a bit from outside: the third (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-282
**Shows:**
- `allWords_length`: there are `2^k` words of length `k`.
- `J_succ`: with `J k x0` the number of words of length `k` after which the boolean map is on, starting from `x0`, `J (k+1) x0 + J k x0 = 2^k` (the boolean map is on after `k+1` steps exactly when the last outside bit is off and it was off before).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.SelfFedNor

/-- One NOR on `Bool`: on exactly when both inputs are off. -/
def step (x b : Bool) : Bool := !(x || b)

/-- The NOR after the outside bits `w`, in order, starting from `x0`. -/
def final (x0 : Bool) (w : List Bool) : Bool := w.foldl step x0

theorem final_snoc (x0 : Bool) (w : List Bool) (b : Bool) :
    final x0 (w ++ [b]) = step (final x0 w) b := by
  simp [final, List.foldl_append]

/-- All words of `k` outside bits, each once. -/
def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allWords k).flatMap (fun w => [w ++ [false], w ++ [true]])

theorem allWords_length (k : ℕ) : (allWords k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allWords, List.length_flatMap]
    have : ∀ w : List (List Bool), (List.map (fun a : List Bool => ([a ++ [false], a ++ [true]] : List (List Bool)).length) w).sum = 2 * w.length := by
      intro w
      induction w with
      | nil => simp
      | cons a t iht => simp; omega
    rw [this, ih]; ring

/-- The number of words of length `k` after which the NOR is on. -/
def J (k : ℕ) (x0 : Bool) : ℕ := (allWords k).countP (fun w => final x0 w)

theorem J_zero (x0 : Bool) : J 0 x0 = if x0 then 1 else 0 := by
  cases x0 <;> simp [J, allWords, final]

theorem J_succ (k : ℕ) (x0 : Bool) : J (k + 1) x0 + J k x0 = 2 ^ k := by
  have key : ∀ L : List (List Bool),
      (L.flatMap (fun w => [w ++ [false], w ++ [true]])).countP (fun w => final x0 w)
        = L.countP (fun w => !(final x0 w)) := by
    intro L
    induction L with
    | nil => simp
    | cons a t iht =>
      rw [List.flatMap_cons, List.countP_append, iht]
      simp only [List.countP_cons, List.countP_nil, final_snoc]
      cases h : final x0 a <;> simp [step] <;> omega
  have h1 : J (k + 1) x0 = (allWords k).countP (fun w => !(final x0 w)) := by
    simp only [J, allWords]; exact key _
  have h2 := List.length_eq_countP_add_countP (l := allWords k) (p := fun w => final x0 w)
  rw [allWords_length] at h2
  have h3 : (allWords k).countP (fun w => decide (¬ (final x0 w) = true))
      = (allWords k).countP (fun w => !(final x0 w)) := by
    apply List.countP_congr; intro w _; cases final x0 w <;> simp
  rw [h3] at h2
  rw [h1]; unfold J; omega

theorem three_J (k : ℕ) (x0 : Bool) :
    (3 : ℤ) * (J k x0 : ℤ) = 2 ^ k - (-1) ^ k * (1 - 3 * (if x0 then 1 else 0)) := by
  induction k with
  | zero => cases x0 <;> simp [J_zero]
  | succ k ih =>
    have h := J_succ k x0
    have h' : (J (k + 1) x0 : ℤ) = 2 ^ k - J k x0 := by
      have : ((J (k + 1) x0 + J k x0 : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) := by rw [h]
      push_cast at this; linarith
    rw [h']
    have : (3 : ℤ) * (2 ^ k - J k x0) = 3 * 2 ^ k - (2 ^ k - (-1) ^ k * (1 - 3 * (if x0 then 1 else 0))) := by
      rw [← ih]; ring
    rw [this]; ring

theorem share_J (k : ℕ) (x0 : Bool) :
    (J k x0 : ℚ) / 2 ^ k
      = 1 / 3 - (-1) ^ k * (1 - 3 * (if x0 then 1 else 0)) / (3 * 2 ^ k) := by
  have h := three_J k x0
  have h' : (3 : ℚ) * (J k x0 : ℚ) = 2 ^ k - (-1) ^ k * (1 - 3 * (if x0 then 1 else 0)) := by
    exact_mod_cast h
  have hp : (2 : ℚ) ^ k ≠ 0 := by positivity
  field_simp
  linarith

theorem share_close (k : ℕ) (x0 : Bool) :
    |(J k x0 : ℚ) / 2 ^ k - 1 / 3| ≤ 2 / (3 * 2 ^ k) := by
  rw [share_J]
  have hp : (0 : ℚ) < 2 ^ k := by positivity
  have hs : |((-1 : ℚ) ^ k)| = 1 := by simp
  have hx : |(1 : ℚ) - 3 * (if x0 then 1 else 0)| ≤ 2 := by
    cases x0 <;> norm_num
  have : (1 : ℚ) / 3 - (-1) ^ k * (1 - 3 * (if x0 then 1 else 0)) / (3 * 2 ^ k) - 1 / 3
      = -((-1) ^ k * (1 - 3 * (if x0 then 1 else 0))) / (3 * 2 ^ k) := by ring
  rw [this, abs_div, abs_neg, abs_mul, hs, one_mul, abs_of_pos (by positivity : (0 : ℚ) < 3 * 2 ^ k)]
  exact div_le_div_of_nonneg_right hx (by positivity)

theorem mean_two_starts (k : ℕ) :
    ((J k false : ℚ) / 2 ^ k + (J k true : ℚ) / 2 ^ k) / 2
      = 1 / 3 + (-1) ^ k / (3 * 2 ^ (k + 1)) := by
  rw [share_J, share_J]
  have hp : (2 : ℚ) ^ k ≠ 0 := by positivity
  simp only [Bool.false_eq_true, ite_false, ite_true]
  field_simp
  ring

theorem fixed_point (m : ℚ) : m = (1 - m) / 2 ↔ m = 1 / 3 := by
  constructor <;> intro h <;> linarith

theorem fixed_two_ninths : (1 / 3 : ℚ) * (1 - 1 / 3) = 2 / 9 := by norm_num

theorem fixed_point_share (r m : ℚ) (hr : r ≠ 2) :
    m = (1 - m) * (1 - r) ↔ m = (1 - r) / (2 - r) := by
  have h2 : (2 : ℚ) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  rw [eq_div_iff h2]
  constructor <;> intro h <;> linarith

theorem fixed_share_half : ((1 : ℚ) - 1 / 2) / (2 - 1 / 2) = 1 / 3 := by norm_num

theorem share_spread (r : ℚ) (hr : r ≠ 2) :
    (1 - r) / (2 - r) * (1 - (1 - r) / (2 - r)) = (1 - r) / (2 - r) ^ 2 := by
  have h2 : (2 : ℚ) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  field_simp
  ring

end TopDown.Floor.SelfFedNor
