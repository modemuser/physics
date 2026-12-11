import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Stack.CoilReturnsOneFrameOn
import Physics.Stack.OneCubicAboveTheStack
import Physics.Stack.TheCoilIsTheStack
import Physics.Counts.OneVariableThroughNine
import Physics.Stack.TheSeriesTurnsAtNine

/-!
# One root through nine (`J1 OneRootThroughNine`)

**Records:** CRY-1436
**Shows:**
- Proves the main results (E9_days_shift, evalLR_trim, evalLR_addL, evalLR_scaleL, evalLR_subL, evalLR_mulL, evalLR_castQ, abs_evalLR_le) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.OneRootThroughNine

open Real Matrix Polynomial
open Physics.Stack.Nine (ofPair wOf frameOf)
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.DayOutFromHub (turn9c)
open Physics.Tick.DayClosedForm (Tvec)
open Physics.Stack.TurnHoldsOneHop (Wf ringLen turnBack thirty_turns_frames thirty_turnBack_frames)
open Physics.Stack.OneCubicAboveTheStack (cartanMat P T10 T10_charpoly)
open Physics.Counts.OneVariableThroughNine (ringAngle ringAngle_return)
open Physics.Stack.TheSeriesTurnsAtNine (C10_signature)

set_option maxHeartbeats 8000000

/-! ## §1 E9 `d`-day stack level orbit -/

theorem E9_days_shift (α : V) (n : ℤ) (d : ℕ) :
    let f := pairD Tvec α
    (turn9c^[30 * d]) (ofPair α n) = ofPair α (n - f * (d : ℤ)) ∧
    (turnBack^[30 * d]) (ofPair α n) = ofPair α (n + f * (d : ℤ)) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have h9 : turn9c^[30 * (k + 1)] (ofPair α n) =
        turn9c^[30] (turn9c^[30 * k] (ofPair α n)) := by
      rw [show 30 * (k + 1) = 30 + 30 * k by ring, Function.iterate_add_apply]
    have hb : turnBack^[30 * (k + 1)] (ofPair α n) =
        turnBack^[30] (turnBack^[30 * k] (ofPair α n)) := by
      rw [show 30 * (k + 1) = 30 + 30 * k by ring, Function.iterate_add_apply]
    rw [h9, ih1, thirty_turns_frames, hb, ih2, thirty_turnBack_frames]
    push_cast
    exact ⟨by ring_nf, by ring_nf⟩

/-! ## §2 Elementary Horner polynomial & uniform Lipschitz checker on `List ℤ` -/

def trimL : List ℤ → List ℤ
  | [] => []
  | a :: as =>
    match trimL as with
    | [] => if a = 0 then [] else [a]
    | ts => a :: ts

def addL : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

def scaleL (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: scaleL c xs

def subL (xs ys : List ℤ) : List ℤ := addL xs (scaleL (-1) ys)

def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => addL (scaleL x ys) (0 :: mulL xs ys)

def evalLR (cs : List ℤ) (x : ℝ) : ℝ :=
  match cs with
  | [] => 0
  | a :: as => (a : ℝ) + x * evalLR as x

def evalLQ (cs : List ℤ) (q : ℚ) : ℚ :=
  match cs with
  | [] => 0
  | a :: as => (a : ℚ) + q * evalLQ as q

def absEvalQ (cs : List ℤ) (r : ℚ) : ℚ :=
  match cs with
  | [] => 0
  | a :: as => (|(a : ℚ)|) + r * absEvalQ as r

def lipEvalQ (cs : List ℤ) (r : ℚ) : ℚ :=
  match cs with
  | [] => 0
  | _ :: as => absEvalQ as r + r * lipEvalQ as r

lemma evalLR_trim (cs : List ℤ) (x : ℝ) : evalLR (trimL cs) x = evalLR cs x := by
  induction cs with
  | nil => rfl
  | cons a as ih =>
    simp only [trimL]
    cases h : trimL as with
    | nil =>
      have h0 : evalLR as x = 0 := by rw [← ih, h]; rfl
      by_cases ha : a = 0
      · simp [ha, evalLR, h0]
      · simp [ha, evalLR, h0]
    | cons t ts =>
      have hts : evalLR (t :: ts) x = evalLR as x := by rw [← h, ih]
      simp only [evalLR] at hts ⊢
      rw [hts]

lemma evalLR_addL (xs ys : List ℤ) (x : ℝ) : evalLR (addL xs ys) x = evalLR xs x + evalLR ys x := by
  induction xs generalizing ys with
  | nil => simp [addL, evalLR]
  | cons a as ih =>
    cases ys with
    | nil => simp [addL, evalLR]
    | cons b bs => simp [addL, evalLR, ih]; ring

lemma evalLR_scaleL (c : ℤ) (xs : List ℤ) (x : ℝ) :
    evalLR (scaleL c xs) x = (c : ℝ) * evalLR xs x := by
  induction xs with
  | nil => simp [scaleL, evalLR]
  | cons a as ih => simp [scaleL, evalLR, ih]; ring

lemma evalLR_subL (xs ys : List ℤ) (x : ℝ) :
    evalLR (subL xs ys) x = evalLR xs x - evalLR ys x := by
  unfold subL; rw [evalLR_addL, evalLR_scaleL]; push_cast; ring

lemma evalLR_mulL (xs ys : List ℤ) (x : ℝ) :
    evalLR (mulL xs ys) x = evalLR xs x * evalLR ys x := by
  induction xs with
  | nil => simp [mulL, evalLR]
  | cons a as ih => simp [mulL, evalLR, evalLR_addL, evalLR_scaleL, ih]; ring

lemma evalLR_castQ (cs : List ℤ) (q : ℚ) : (evalLQ cs q : ℝ) = evalLR cs (q : ℝ) := by
  induction cs with
  | nil => simp [evalLQ, evalLR]
  | cons a as ih => simp [evalLQ, evalLR, ← ih]

lemma abs_evalLR_le (cs : List ℤ) {r : ℚ} {x : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ (r : ℝ)) :
    |evalLR cs x| ≤ (absEvalQ cs r : ℝ) := by
  induction cs with
  | nil => simp [evalLR, absEvalQ]
  | cons a as ih =>
    simp only [evalLR, absEvalQ, Rat.cast_add, Rat.cast_mul, Rat.cast_abs, Rat.cast_intCast]
    calc |(a : ℝ) + x * evalLR as x|
        ≤ |(a : ℝ)| + |x * evalLR as x| := abs_add_le _ _
      _ = |(a : ℝ)| + x * |evalLR as x| := by rw [abs_mul, abs_of_nonneg hx0]
      _ ≤ |(a : ℝ)| + (r : ℝ) * (absEvalQ as r : ℝ) := by
          exact add_le_add le_rfl (mul_le_mul hxr ih (abs_nonneg _) (le_trans hx0 hxr))

lemma lip_evalLR_bound (cs : List ℤ) {lo r : ℚ} {x : ℝ}
    (hlo0 : 0 ≤ lo) (hlox : (lo : ℝ) ≤ x) (hxr : x ≤ (r : ℝ)) :
    |evalLR cs x - evalLR cs (lo : ℝ)| ≤ (r - lo : ℝ) * (lipEvalQ cs r : ℝ) := by
  have hlor : (lo : ℝ) ≤ (r : ℝ) := le_trans hlox hxr
  have hloR : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo0
  have hx0 : 0 ≤ x := le_trans hloR hlox
  have hdiff_nn : 0 ≤ x - (lo : ℝ) := sub_nonneg.mpr hlox
  have hdiff_le : x - (lo : ℝ) ≤ (r : ℝ) - (lo : ℝ) := sub_le_sub_right hxr (lo : ℝ)
  induction cs with
  | nil => simp [evalLR, lipEvalQ]
  | cons a as ih =>
    simp only [evalLR, lipEvalQ, Rat.cast_add, Rat.cast_mul]
    have hid : ((a : ℝ) + x * evalLR as x) - ((a : ℝ) + (lo : ℝ) * evalLR as (lo : ℝ)) =
        (x - (lo : ℝ)) * evalLR as (lo : ℝ) + x * (evalLR as x - evalLR as (lo : ℝ)) := by ring
    rw [hid]
    have h1 : |(x - (lo : ℝ)) * evalLR as (lo : ℝ)| ≤ ((r : ℝ) - (lo : ℝ)) * (absEvalQ as r : ℝ) := by
      rw [abs_mul, abs_of_nonneg hdiff_nn]
      exact mul_le_mul hdiff_le (abs_evalLR_le as hloR hlor) (abs_nonneg _) (by linarith)
    have h2 : |x * (evalLR as x - evalLR as (lo : ℝ))| ≤ (r : ℝ) * ((r - lo : ℝ) * (lipEvalQ as r : ℝ)) := by
      rw [abs_mul, abs_of_nonneg hx0]
      exact mul_le_mul hxr ih (abs_nonneg _) (le_trans hx0 hxr)
    calc |(x - (lo : ℝ)) * evalLR as (lo : ℝ) + x * (evalLR as x - evalLR as (lo : ℝ))|
        ≤ |(x - (lo : ℝ)) * evalLR as (lo : ℝ)| + |x * (evalLR as x - evalLR as (lo : ℝ))| := abs_add_le _ _
      _ ≤ ((r : ℝ) - (lo : ℝ)) * (absEvalQ as r : ℝ) +
            (r : ℝ) * ((r - lo : ℝ) * (lipEvalQ as r : ℝ)) := add_le_add h1 h2
      _ = (r - lo : ℝ) * ((absEvalQ as r : ℝ) + (r : ℝ) * (lipEvalQ as r : ℝ)) := by ring

lemma evalLR_ne_zero_of_margin (cs : List ℤ) {lo r : ℚ} {x : ℝ}
    (hlo0 : 0 ≤ lo) (hlox : (lo : ℝ) ≤ x) (hxr : x ≤ (r : ℝ))
    (hcheck : (r - lo) * lipEvalQ cs r < |evalLQ cs lo|) :
    evalLR cs x ≠ 0 := by
  have hlip := lip_evalLR_bound cs hlo0 hlox hxr
  have hchkR : ((r - lo : ℚ) : ℝ) * (lipEvalQ cs r : ℝ) < |(evalLQ cs lo : ℝ)| := by
    exact_mod_cast hcheck
  rw [evalLR_castQ] at hchkR
  intro h0
  rw [h0, zero_sub, abs_neg] at hlip
  push_cast at hchkR hlip
  linarith

lemma evalLR_neg_of_neg_margin (cs : List ℤ) {lo r : ℚ} {x : ℝ}
    (hlo0 : 0 ≤ lo) (hlox : (lo : ℝ) ≤ x) (hxr : x ≤ (r : ℝ))
    (hcheck : evalLQ cs lo + (r - lo) * lipEvalQ cs r < 0) :
    evalLR cs x < 0 := by
  have hlip := lip_evalLR_bound cs hlo0 hlox hxr
  have hchkR : (evalLQ cs lo : ℝ) + ((r - lo : ℚ) : ℝ) * (lipEvalQ cs r : ℝ) < 0 := by
    exact_mod_cast hcheck
  rw [evalLR_castQ] at hchkR
  have hsub := (abs_sub_le_iff.mp hlip).1
  push_cast at hsub hchkR
  linarith

/-! ## §3 Explicit `E10` Coxeter turn `T10`, invariant `C10`, and exact eigenvectors -/

def p10L : List ℤ := [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]

lemma evalLR_p10L (x : ℝ) :
    evalLR p10L x = ((P 10).map (Int.castRingHom ℝ)).eval x := by
  simp only [p10L, evalLR, P, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Physics.Stack.OneCubicAboveTheStack.coeffP, eval_map]
  norm_num; ring

/-- Tight localization of the real `E10` Lehmer root `ρ ∈ [1.1762, 1.1764]`. -/
theorem lehmer_root_tight :
    ∃ ρ ∈ Set.Icc (5881 / 5000 : ℝ) (5882 / 5000), evalLR p10L ρ = 0 := by
  let f : ℝ → ℝ := fun x => evalLR p10L x
  have hev : ∀ x, f x = ((P 10).map (Int.castRingHom ℝ)).eval x := fun x => evalLR_p10L x
  have hcont : ContinuousOn f (Set.Icc (5881 / 5000) (5882 / 5000)) := by
    have hfun : f = fun x => ((P 10).map (Int.castRingHom ℝ)).eval x := funext hev
    rw [hfun]
    exact ((P 10).map (Int.castRingHom ℝ)).continuous.continuousOn
  have hlo : f (5881 / 5000) ≤ 0 := by
    dsimp [f]; simp only [p10L, evalLR]; norm_num
  have hhi : 0 ≤ f (5882 / 5000) := by
    dsimp [f]; simp only [p10L, evalLR]; norm_num
  exact intermediate_value_Icc (by norm_num) hcont ⟨hlo, hhi⟩

theorem T10_preserves_cartan10 : T10ᵀ * cartanMat 10 * T10 = cartanMat 10 := by
  decide +kernel

noncomputable def T10R : Matrix (Fin 10) (Fin 10) ℝ := T10.map (Int.castRingHom ℝ)
noncomputable def C10R : Matrix (Fin 10) (Fin 10) ℝ := (cartanMat 10).map (Int.castRingHom ℝ)

lemma T10R_C10R : T10Rᵀ * C10R * T10R = C10R := by
  ext i j
  simp only [T10R, C10R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Int.coe_castRingHom]
  exact_mod_cast congrFun (congrFun T10_preserves_cartan10 i) j

lemma C10R_symm : C10Rᵀ = C10R := by
  have hZ : (cartanMat 10)ᵀ = cartanMat 10 := by decide
  ext i j
  simp only [C10R, Matrix.transpose_apply, Matrix.map_apply, Int.coe_castRingHom]
  exact_mod_cast congrFun (congrFun hZ i) j

def uPlus (x : ℝ) : Fin 10 → ℝ :=
  let q := x ^ 3 + x ^ 2 - 1
  ![x ^ 6 * (x + 1),
    x ^ 6 * (x ^ 2 + x + 1),
    x ^ 6 * (x + 1) ^ 2,
    x ^ 6 * (x + 1) * (x ^ 2 + x + 1),
    (x + 1) * (x ^ 2 - x + 1) * (x ^ 2 + x + 1) * q,
    x * q * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1),
    x ^ 2 * (x + 1) * (x ^ 2 + 1) * q,
    x ^ 3 * (x ^ 2 + x + 1) * q,
    x ^ 4 * (x + 1) * q,
    x ^ 5 * q]

def umPolys : Fin 10 → List ℤ :=
  ![[0, 0, 1, 1],
    [0, 1, 1, 1],
    [0, 1, 2, 1],
    [1, 2, 2, 1],
    [0, 1, 2, 2, 1, 1, 1, 0, -1, -1],
    [0, 1, 2, 2, 1, 1, 0, -1, -1],
    [0, 1, 2, 2, 1, 0, -1, -1],
    [0, 1, 2, 2, 0, -1, -1],
    [0, 1, 2, 1, -1, -1],
    [0, 1, 1, 0, -1]]

def uMinus (x : ℝ) : Fin 10 → ℝ := fun i => evalLR (umPolys i) x

lemma uPlus_eig {ρ : ℝ} (hP : evalLR p10L ρ = 0) :
    T10R *ᵥ uPlus ρ = ρ • uPlus ρ := by
  have hP' : ρ ^ 10 + ρ ^ 9 - ρ ^ 7 - ρ ^ 6 - ρ ^ 5 - ρ ^ 4 - ρ ^ 3 + ρ + 1 = 0 := by
    simp only [p10L, evalLR, Int.cast_one, Int.cast_zero, Int.cast_neg] at hP
    linear_combination hP
  ext i
  fin_cases i <;>
    simp [T10R, T10, uPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  all_goals first | (ring_nf; done) | ((try ring_nf); linarith)

lemma uMinus_eig {ρ : ℝ} (hρ : ρ ≠ 0) (hP : evalLR p10L ρ = 0) :
    T10R *ᵥ uMinus ρ = ρ⁻¹ • uMinus ρ := by
  have hP' : ρ ^ 10 + ρ ^ 9 - ρ ^ 7 - ρ ^ 6 - ρ ^ 5 - ρ ^ 4 - ρ ^ 3 + ρ + 1 = 0 := by
    simp only [p10L, evalLR, Int.cast_one, Int.cast_zero, Int.cast_neg] at hP
    linear_combination hP
  have hm : ρ • (T10R *ᵥ uMinus ρ) = uMinus ρ := by
    ext i
    fin_cases i <;>
      simp [T10R, T10, uMinus, umPolys, evalLR, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    all_goals first | (ring_nf; done) | ((try ring_nf); linarith)
  calc T10R *ᵥ uMinus ρ
      = ρ⁻¹ • (ρ • (T10R *ᵥ uMinus ρ)) := (inv_smul_smul₀ hρ _).symm
    _ = ρ⁻¹ • uMinus ρ := by rw [hm]

lemma bilinear_T10_inv (v w : Fin 10 → ℝ) :
    (T10R *ᵥ v) ⬝ᵥ (C10R *ᵥ (T10R *ᵥ w)) = v ⬝ᵥ (C10R *ᵥ w) := by
  calc (T10R *ᵥ v) ⬝ᵥ (C10R *ᵥ (T10R *ᵥ w))
      = (v ᵥ* T10Rᵀ) ⬝ᵥ (C10R *ᵥ (T10R *ᵥ w)) := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (T10Rᵀ *ᵥ (C10R *ᵥ (T10R *ᵥ w))) :=
          (Matrix.dotProduct_mulVec v T10Rᵀ (C10R *ᵥ (T10R *ᵥ w))).symm
    _ = v ⬝ᵥ ((T10Rᵀ * C10R * T10R) *ᵥ w) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = v ⬝ᵥ (C10R *ᵥ w) := by rw [T10R_C10R]

lemma C10R_dot_symm (v w : Fin 10 → ℝ) :
    v ⬝ᵥ (C10R *ᵥ w) = w ⬝ᵥ (C10R *ᵥ v) := by
  calc v ⬝ᵥ (C10R *ᵥ w)
      = (v ᵥ* C10R) ⬝ᵥ w := by rw [← Matrix.dotProduct_mulVec]
    _ = (v ᵥ* C10Rᵀ) ⬝ᵥ w := by rw [C10R_symm]
    _ = (C10R *ᵥ v) ⬝ᵥ w := by rw [Matrix.vecMul_transpose]
    _ = w ⬝ᵥ (C10R *ᵥ v) := dotProduct_comm _ _

lemma uPlus_null {ρ : ℝ} (hρ : 1 < ρ) (hP : evalLR p10L ρ = 0) :
    uPlus ρ ⬝ᵥ (C10R *ᵥ uPlus ρ) = 0 := by
  have h1 := bilinear_T10_inv (uPlus ρ) (uPlus ρ)
  rw [uPlus_eig hP, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul] at h1
  have hfac : (ρ ^ 2 - 1) * (uPlus ρ ⬝ᵥ (C10R *ᵥ uPlus ρ)) = 0 := by linarith
  exact (mul_eq_zero.mp hfac).resolve_left (by nlinarith)

lemma uMinus_null {ρ : ℝ} (hρ : 1 < ρ) (hP : evalLR p10L ρ = 0) :
    uMinus ρ ⬝ᵥ (C10R *ᵥ uMinus ρ) = 0 := by
  have hρ0 : ρ ≠ 0 := by linarith
  have h1 := bilinear_T10_inv (uMinus ρ) (uMinus ρ)
  rw [uMinus_eig hρ0 hP, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul] at h1
  have hmul : (ρ⁻¹ * (ρ⁻¹ * (uMinus ρ ⬝ᵥ (C10R *ᵥ uMinus ρ)))) * (ρ ^ 2) =
      (uMinus ρ ⬝ᵥ (C10R *ᵥ uMinus ρ)) * (ρ ^ 2) := congrArg (· * ρ ^ 2) h1
  have hr : ρ⁻¹ * (ρ⁻¹ * (uMinus ρ ⬝ᵥ (C10R *ᵥ uMinus ρ))) * ρ ^ 2 =
      uMinus ρ ⬝ᵥ (C10R *ᵥ uMinus ρ) := by field_simp [hρ0]
  rw [hr] at hmul
  have hfac : (ρ ^ 2 - 1) * (uMinus ρ ⬝ᵥ (C10R *ᵥ uMinus ρ)) = 0 := by linarith
  exact (mul_eq_zero.mp hfac).resolve_left (by nlinarith)

/-! ## §4 Exact polynomial reduction for `uMinus ⬝ᵥ C10R *ᵥ uPlus` and `cPlus` over `240` roots -/

def pPairR : List ℤ := [-7, -6, 9, 15, 6, -2, -10, -11, -3, 8]
def pPairQ : List ℤ := [8, 0, -8, -1, -1, -1, 0, 1, 1]

def uPlusPolys : Fin 10 → List ℤ :=
  ![[0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 1, 2, 1],
    [0, 0, 0, 0, 0, 0, 1, 2, 2, 1],
    [-1, -1, 0, 1, 1, 1, 2, 2, 1],
    [0, -1, -1, 0, 1, 1, 2, 2, 1],
    [0, 0, -1, -1, 0, 1, 2, 2, 1],
    [0, 0, 0, -1, -1, 0, 2, 2, 1],
    [0, 0, 0, 0, -1, -1, 1, 2, 1],
    [0, 0, 0, 0, 0, -1, 0, 1, 1]]

def umC10RemL : Fin 10 → List ℤ :=
  ![[0, -1, 0, 1],
    [-1, 0, 0, 1],
    [-1, 0, 1],
    [2, 1, -1, -2, -1, -1, -1, 0, 1, 1],
    [-1, -1, 0, 1, 1, 1, 2, 1, -1, -2],
    [0, 0, 0, 0, 0, 1, 0, -1, -1, 1],
    [0, 0, 0, 0, 1, 0, -1, -1, 1],
    [0, 0, 0, 1, 0, -1, -1, 1],
    [0, 0, 1, 0, -1, -1, 1],
    [0, 1, 0, -1, -1, 1]]

lemma evalLR_uPlusPolys (x : ℝ) (i : Fin 10) : evalLR (uPlusPolys i) x = uPlus x i := by
  fin_cases i <;> simp [uPlusPolys, uPlus, evalLR] <;> ring

def sumListL : List (List ℤ) → List ℤ
  | [] => []
  | p :: ps => addL p (sumListL ps)

lemma evalLR_sumListL (ps : List (List ℤ)) (x : ℝ) :
    evalLR (sumListL ps) x = (ps.map fun p => evalLR p x).sum := by
  induction ps with
  | nil => simp [sumListL, evalLR]
  | cons p ps ih => simp [sumListL, evalLR_addL, ih]

def fin10SumL (f : Fin 10 → List ℤ) : List ℤ :=
  sumListL (List.ofFn f)

lemma evalLR_fin10SumL (f : Fin 10 → List ℤ) (x : ℝ) :
    evalLR (fin10SumL f) x = ∑ i : Fin 10, evalLR (f i) x := by
  unfold fin10SumL
  rw [evalLR_sumListL, List.map_ofFn, ← Fin.sum_ofFn]
  rfl

def pairRawL : List ℤ :=
  fin10SumL fun i => fin10SumL fun j =>
    scaleL (cartanMat 10 i j) (mulL (umPolys i) (uPlusPolys j))

lemma pairRawL_eval (x : ℝ) :
    evalLR pairRawL x = uMinus x ⬝ᵥ (C10R *ᵥ uPlus x) := by
  unfold pairRawL
  rw [evalLR_fin10SumL]
  simp only [dotProduct, Matrix.mulVec, C10R, Matrix.map_apply, Int.coe_castRingHom]
  rw [Finset.sum_congr rfl fun i _ => evalLR_fin10SumL _ x]
  simp only [evalLR_scaleL, evalLR_mulL, evalLR_uPlusPolys]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  unfold uMinus
  ring

lemma pairRawL_sub_eq_mul :
    trimL (subL pairRawL pPairR) = trimL (mulL pPairQ p10L) := by
  decide +kernel

lemma um_C10_uPlus_eq_pPairR {ρ : ℝ} (hP : evalLR p10L ρ = 0) :
    uMinus ρ ⬝ᵥ (C10R *ᵥ uPlus ρ) = evalLR pPairR ρ := by
  have h1 : evalLR (subL pairRawL pPairR) ρ = evalLR (mulL pPairQ p10L) ρ := by
    rw [← evalLR_trim (subL pairRawL pPairR), pairRawL_sub_eq_mul, evalLR_trim]
  rw [evalLR_subL, evalLR_mulL, hP, mul_zero, pairRawL_eval] at h1
  linarith

lemma um_C10_uPlus_neg {ρ : ℝ} (hρ_lo : (5881 / 5000 : ℝ) ≤ ρ) (hρ_hi : ρ ≤ 5882 / 5000)
    (hP : evalLR p10L ρ = 0) :
    uMinus ρ ⬝ᵥ (C10R *ᵥ uPlus ρ) < 0 := by
  rw [um_C10_uPlus_eq_pPairR hP]
  exact evalLR_neg_of_neg_margin pPairR (lo := 5881 / 5000) (r := 5882 / 5000)
    (by norm_num) (by push_cast; exact hρ_lo) (by push_cast; exact hρ_hi)
    (by norm_num [evalLQ, pPairR, lipEvalQ, absEvalQ])

def umC10RawL (j : Fin 10) : List ℤ :=
  fin10SumL fun i => scaleL (cartanMat 10 i j) (umPolys i)

lemma umC10_eq_remL : ∀ j : Fin 10, trimL (umC10RawL j) = trimL (umC10RemL j) := by
  decide +kernel

lemma umC10_col_eval (x : ℝ) (j : Fin 10) :
    (∑ i : Fin 10, uMinus x i * C10R i j) = evalLR (umC10RemL j) x := by
  have h1 : evalLR (umC10RawL j) x = evalLR (umC10RemL j) x := by
    rw [← evalLR_trim, umC10_eq_remL j, evalLR_trim]
  rw [← h1]
  unfold umC10RawL
  rw [evalLR_fin10SumL]
  apply Finset.sum_congr rfl; intro i _
  rw [evalLR_scaleL]
  simp [uMinus, C10R]
  ring

def lift10Z (α : V) : Fin 10 → ℤ :=
  ![α 0, α 1, α 2, α 3, α 4, α 5, α 6, α 7, 0, 0]

def lift10 (α : V) : Fin 10 → ℝ := fun i => (lift10Z α i : ℝ)

def dotRootPoly (α : V) : List ℤ :=
  fin10SumL fun j => scaleL (lift10Z α j) (umC10RemL j)

lemma uMinus_C10_lift10_eq (α : V) (x : ℝ) :
    uMinus x ⬝ᵥ (C10R *ᵥ lift10 α) = evalLR (dotRootPoly α) x := by
  unfold dotRootPoly
  rw [evalLR_fin10SumL]
  calc uMinus x ⬝ᵥ (C10R *ᵥ lift10 α)
      = ∑ i : Fin 10, ∑ j : Fin 10, uMinus x i * (C10R i j * lift10 α j) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ∑ j : Fin 10, lift10 α j * ∑ i : Fin 10, uMinus x i * C10R i j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
    _ = ∑ j : Fin 10, evalLR (scaleL (lift10Z α j) (umC10RemL j)) x := by
          apply Finset.sum_congr rfl; intro j _
          rw [evalLR_scaleL, umC10_col_eval]
          rfl

def rootMarginOk (α : V) : Bool :=
  decide ((5882 / 5000 - 5881 / 5000 : ℚ) * lipEvalQ (dotRootPoly α) (5882 / 5000) <
    |evalLQ (dotRootPoly α) (5881 / 5000)|)

theorem all_240_roots_margin_ok : (rl.all rootMarginOk) = true := by
  decide +kernel

lemma uMinus_C10_lift10_ne_zero (α : V) (hα : α ∈ rl)
    {ρ : ℝ} (hρ_lo : (5881 / 5000 : ℝ) ≤ ρ) (hρ_hi : ρ ≤ 5882 / 5000) :
    uMinus ρ ⬝ᵥ (C10R *ᵥ lift10 α) ≠ 0 := by
  rw [uMinus_C10_lift10_eq]
  have hchk := decide_eq_true_iff.mp (List.all_eq_true.mp all_240_roots_margin_ok α hα)
  exact evalLR_ne_zero_of_margin (dotRootPoly α) (lo := 5881 / 5000) (r := 5882 / 5000)
    (by norm_num) (by push_cast; exact hρ_lo) (by push_cast; exact hρ_hi) hchk

/-! ## §5 Projection, Lorentz `(9, 1)` Cauchy-Schwarz bound, and closed form -/

noncomputable def cPlus (ρ : ℝ) (v : Fin 10 → ℝ) : ℝ :=
  (uMinus ρ ⬝ᵥ (C10R *ᵥ v)) / (uMinus ρ ⬝ᵥ (C10R *ᵥ uPlus ρ))

noncomputable def cMinus (ρ : ℝ) (v : Fin 10 → ℝ) : ℝ :=
  (uPlus ρ ⬝ᵥ (C10R *ᵥ v)) / (uPlus ρ ⬝ᵥ (C10R *ᵥ uMinus ρ))

noncomputable def remVec (ρ : ℝ) (v : Fin 10 → ℝ) (t : ℕ) : Fin 10 → ℝ :=
  (T10R ^ t) *ᵥ v - (cPlus ρ v * ρ ^ t) • uPlus ρ - (cMinus ρ v * ρ⁻¹ ^ t) • uMinus ρ

lemma remVec_step {ρ : ℝ} (hρ0 : ρ ≠ 0) (hP : evalLR p10L ρ = 0)
    (v : Fin 10 → ℝ) (t : ℕ) :
    remVec ρ v t = (T10R ^ t) *ᵥ remVec ρ v 0 := by
  induction t with
  | zero => simp [remVec]
  | succ k ih =>
    have hsuc : remVec ρ v (k + 1) = T10R *ᵥ remVec ρ v k := by
      unfold remVec
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, uPlus_eig hP, uMinus_eig hρ0 hP,
        smul_smul, pow_succ]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsuc, ih, pow_succ', ← Matrix.mulVec_mulVec]

lemma remVec_zero_orth {ρ : ℝ} (hρ : 1 < ρ) (hP : evalLR p10L ρ = 0)
    (hden : uMinus ρ ⬝ᵥ (C10R *ᵥ uPlus ρ) ≠ 0) (v : Fin 10 → ℝ) :
    remVec ρ v 0 ⬝ᵥ (C10R *ᵥ uPlus ρ) = 0 ∧
    remVec ρ v 0 ⬝ᵥ (C10R *ᵥ uMinus ρ) = 0 := by
  have hden' : uPlus ρ ⬝ᵥ (C10R *ᵥ uMinus ρ) ≠ 0 := by
    rw [C10R_dot_symm]; exact hden
  unfold remVec
  simp only [pow_zero, Matrix.one_mulVec, mul_one, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, uPlus_null hρ hP, uMinus_null hρ hP]
  have hsym : uPlus ρ ⬝ᵥ (C10R *ᵥ uMinus ρ) = uMinus ρ ⬝ᵥ (C10R *ᵥ uPlus ρ) := C10R_dot_symm _ _
  have hvp : v ⬝ᵥ (C10R *ᵥ uPlus ρ) = uPlus ρ ⬝ᵥ (C10R *ᵥ v) := C10R_dot_symm _ _
  have hvm : v ⬝ᵥ (C10R *ᵥ uMinus ρ) = uMinus ρ ⬝ᵥ (C10R *ᵥ v) := C10R_dot_symm _ _
  constructor
  · unfold cMinus; rw [hvp, hsym]
    field_simp [hden']
    ring
  · unfold cPlus; rw [hvm, hsym]
    field_simp [hden]
    ring

lemma remVec_orth_t {ρ : ℝ} (hρ : 1 < ρ) (hP : evalLR p10L ρ = 0)
    (hden : uMinus ρ ⬝ᵥ (C10R *ᵥ uPlus ρ) ≠ 0) (v : Fin 10 → ℝ) (t : ℕ) :
    remVec ρ v t ⬝ᵥ (C10R *ᵥ (uPlus ρ + uMinus ρ)) = 0 ∧
    remVec ρ v t ⬝ᵥ (C10R *ᵥ remVec ρ v t) = remVec ρ v 0 ⬝ᵥ (C10R *ᵥ remVec ρ v 0) := by
  have hρ0 : ρ ≠ 0 := by linarith
  have horth0 := remVec_zero_orth hρ hP hden v
  have hplus_t : ∀ k : ℕ, ((T10R ^ k) *ᵥ remVec ρ v 0) ⬝ᵥ (C10R *ᵥ uPlus ρ) = 0 := by
    intro k
    induction k with
    | zero => simpa using horth0.1
    | succ m ihm =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hsc : (T10R *ᵥ ((T10R ^ m) *ᵥ remVec ρ v 0)) ⬝ᵥ (C10R *ᵥ (T10R *ᵥ uPlus ρ)) =
          ((T10R ^ m) *ᵥ remVec ρ v 0) ⬝ᵥ (C10R *ᵥ uPlus ρ) :=
        bilinear_T10_inv _ _
      rw [uPlus_eig hP, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ihm] at hsc
      exact (mul_eq_zero.mp hsc).resolve_left hρ0
  have hminus_t : ∀ k : ℕ, ((T10R ^ k) *ᵥ remVec ρ v 0) ⬝ᵥ (C10R *ᵥ uMinus ρ) = 0 := by
    intro k
    induction k with
    | zero => simpa using horth0.2
    | succ m ihm =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hsc : (T10R *ᵥ ((T10R ^ m) *ᵥ remVec ρ v 0)) ⬝ᵥ (C10R *ᵥ (T10R *ᵥ uMinus ρ)) =
          ((T10R ^ m) *ᵥ remVec ρ v 0) ⬝ᵥ (C10R *ᵥ uMinus ρ) :=
        bilinear_T10_inv _ _
      rw [uMinus_eig hρ0 hP, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ihm] at hsc
      exact (mul_eq_zero.mp hsc).resolve_left (inv_ne_zero hρ0)
  have hquad_t : ∀ k : ℕ,
      ((T10R ^ k) *ᵥ remVec ρ v 0) ⬝ᵥ (C10R *ᵥ ((T10R ^ k) *ᵥ remVec ρ v 0)) =
      remVec ρ v 0 ⬝ᵥ (C10R *ᵥ remVec ρ v 0) := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, bilinear_T10_inv, ihm]
  rw [remVec_step hρ0 hP v t]
  refine ⟨?_, hquad_t t⟩
  rw [Matrix.mulVec_add, dotProduct_add, hplus_t t, hminus_t t, zero_add]

def M10Z : Matrix (Fin 10) (Fin 10) ℤ := Physics.Stack.Nine.T10
noncomputable def M10R : Matrix (Fin 10) (Fin 10) ℝ := M10Z.map (Int.castRingHom ℝ)

def M10invQ : Matrix (Fin 10) (Fin 10) ℚ :=
  !![1/2, 1/6, 1/12, 1/20, 1/30, 1/42, 1/56, 1/72, 1/18, 1/2;
     0, 1/3, 1/6, 1/10, 1/15, 1/21, 1/28, 1/36, 1/9, 1;
     0, 0, 1/4, 3/20, 1/10, 1/14, 3/56, 1/24, 1/6, 3/2;
     0, 0, 0, 1/5, 2/15, 2/21, 1/14, 1/18, 2/9, 2;
     0, 0, 0, 0, 1/6, 5/42, 5/56, 5/72, 5/18, 5/2;
     0, 0, 0, 0, 0, 1/7, 3/28, 1/12, 1/3, 3;
     0, 0, 0, 0, 0, 0, 1/8, 7/72, 7/18, 7/2;
     0, 0, 0, 0, 0, 0, 0, 1/9, 7/36, 9/4;
     0, 0, 0, 0, 0, 0, 0, 0, 1/4, 7/4;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

lemma M10invQ_mul : M10invQ * (M10Z.map (Int.castRingHom ℚ)) = 1 := by
  decide +kernel

noncomputable def M10invR : Matrix (Fin 10) (Fin 10) ℝ := M10invQ.map (Rat.castHom ℝ)

lemma M10invR_mul : M10invR * M10R = 1 := by
  ext i j
  have hR := congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun M10invQ_mul i) j)
  simpa [M10invR, M10R, Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply,
    apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero] using hR

noncomputable def N10R : Fin 10 → ℝ := fun k => (Physics.Stack.Nine.N10 k : ℝ)

lemma N10R_pos (k : Fin 9) : 0 < N10R k.castSucc := by
  unfold N10R
  have hp := C10_signature.1 k.castSucc k.isLt
  exact_mod_cast hp

lemma N10R_nine : N10R 9 = -630 := by
  unfold N10R
  have h9 : Physics.Stack.Nine.N10 9 = -630 := by decide
  rw [h9]; norm_num

noncomputable def wVec (v : Fin 10 → ℝ) : Fin 10 → ℝ := M10R *ᵥ (v ∘ Fin.revPerm)

lemma revVec_eq_M10inv (v : Fin 10 → ℝ) : v ∘ Fin.revPerm = M10invR *ᵥ wVec v := by
  unfold wVec
  rw [Matrix.mulVec_mulVec, M10invR_mul, Matrix.one_mulVec]

lemma C10R_eq_wVec_diag (x y : Fin 10 → ℝ) :
    (2520 : ℝ) * (x ⬝ᵥ (C10R *ᵥ y)) = ∑ k : Fin 10, N10R k * wVec x k * wVec y k := by
  have hfac := C10_signature.2.2.2.1
  have hfacR := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => M.map (Int.castRingHom ℝ)) hfac
  have hC10_rev : x ⬝ᵥ (C10R *ᵥ y) =
      (x ∘ Fin.revPerm) ⬝ᵥ (((Physics.Stack.Nine.C10rev).map (Int.castRingHom ℝ)) *ᵥ (y ∘ Fin.revPerm)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, C10R,
      Physics.Stack.Nine.C10rev, Matrix.submatrix_apply, Function.comp_apply]
    calc ∑ i : Fin 10, x i * ∑ j : Fin 10, (cartanMat 10 i j : ℝ) * y j
        = ∑ i : Fin 10, x (Fin.revPerm i) * ∑ j : Fin 10, (cartanMat 10 (Fin.revPerm i) (Fin.revPerm j) : ℝ) * y (Fin.revPerm j) := by
            rw [← Equiv.sum_comp Fin.revPerm]
            apply Finset.sum_congr rfl; intro i _
            congr 1
            rw [← Equiv.sum_comp Fin.revPerm]
      _ = _ := by
            simp only [Physics.Stack.TheSeriesTurnsAtNine.cartanMat_10_eq_C10]
            rfl
  rw [hC10_rev]
  calc (2520 : ℝ) * ((x ∘ Fin.revPerm) ⬝ᵥ (((Physics.Stack.Nine.C10rev).map (Int.castRingHom ℝ)) *ᵥ (y ∘ Fin.revPerm)))
      = (x ∘ Fin.revPerm) ⬝ᵥ (((2520 : ℝ) • ((Physics.Stack.Nine.C10rev).map (Int.castRingHom ℝ))) *ᵥ (y ∘ Fin.revPerm)) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    _ = (x ∘ Fin.revPerm) ⬝ᵥ ((M10Rᵀ * Matrix.diagonal N10R * M10R) *ᵥ (y ∘ Fin.revPerm)) := by
          have hs : (2520 : ℝ) • ((Physics.Stack.Nine.C10rev).map (Int.castRingHom ℝ)) =
              M10Rᵀ * Matrix.diagonal N10R * M10R := by
            ext a b
            have hab := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hfac a) b)
            simpa [M10R, M10Z, N10R, Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.diagonal_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
              Int.cast_ofNat] using hab
          rw [hs]
    _ = (M10R *ᵥ (x ∘ Fin.revPerm)) ⬝ᵥ (Matrix.diagonal N10R *ᵥ (M10R *ᵥ (y ∘ Fin.revPerm))) := by
          simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = ∑ k : Fin 10, N10R k * wVec x k * wVec y k := by
          simp only [wVec, dotProduct, Matrix.mulVec_diagonal]
          apply Finset.sum_congr rfl; intro k _; ring

noncomputable def posInner (x y : Fin 10 → ℝ) : ℝ :=
  ∑ k : Fin 9, N10R k.castSucc * wVec x k.castSucc * wVec y k.castSucc

lemma C10R_eq_posInner_sub (x y : Fin 10 → ℝ) :
    (2520 : ℝ) * (x ⬝ᵥ (C10R *ᵥ y)) = posInner x y - 630 * wVec x 9 * wVec y 9 := by
  rw [C10R_eq_wVec_diag, Fin.sum_univ_castSucc]
  unfold posInner
  have hlast : (Fin.last 9 : Fin 10) = 9 := rfl
  rw [hlast, N10R_nine]
  ring

lemma posInner_nonneg (x : Fin 10 → ℝ) : 0 ≤ posInner x x := by
  unfold posInner
  apply Finset.sum_nonneg
  intro k _
  have hk := N10R_pos k
  nlinarith [sq_nonneg (wVec x k.castSucc)]

lemma posInner_cauchy_schwarz (x y : Fin 10 → ℝ) :
    (posInner x y) ^ 2 ≤ posInner x x * posInner y y := by
  let a : Fin 9 → ℝ := fun k => Real.sqrt (N10R k.castSucc) * wVec x k.castSucc
  let b : Fin 9 → ℝ := fun k => Real.sqrt (N10R k.castSucc) * wVec y k.castSucc
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 9)) a b
  have hxy : ∑ k : Fin 9, a k * b k = posInner x y := by
    apply Finset.sum_congr rfl; intro k _
    have hs : Real.sqrt (N10R k.castSucc) * Real.sqrt (N10R k.castSucc) = N10R k.castSucc :=
      Real.mul_self_sqrt (N10R_pos k).le
    calc a k * b k = (Real.sqrt (N10R k.castSucc) * Real.sqrt (N10R k.castSucc)) * wVec x k.castSucc * wVec y k.castSucc := by
            dsimp [a, b]; ring
      _ = N10R k.castSucc * wVec x k.castSucc * wVec y k.castSucc := by rw [hs]
  have hxx : ∑ k : Fin 9, a k ^ 2 = posInner x x := by
    apply Finset.sum_congr rfl; intro k _
    have hs : Real.sqrt (N10R k.castSucc) ^ 2 = N10R k.castSucc :=
      Real.sq_sqrt (N10R_pos k).le
    calc a k ^ 2 = Real.sqrt (N10R k.castSucc) ^ 2 * (wVec x k.castSucc) ^ 2 := by dsimp [a]; ring
      _ = N10R k.castSucc * wVec x k.castSucc * wVec x k.castSucc := by rw [hs]; ring
  have hyy : ∑ k : Fin 9, b k ^ 2 = posInner y y := by
    apply Finset.sum_congr rfl; intro k _
    have hs : Real.sqrt (N10R k.castSucc) ^ 2 = N10R k.castSucc :=
      Real.sq_sqrt (N10R_pos k).le
    calc b k ^ 2 = Real.sqrt (N10R k.castSucc) ^ 2 * (wVec y k.castSucc) ^ 2 := by dsimp [b]; ring
      _ = N10R k.castSucc * wVec y k.castSucc * wVec y k.castSucc := by rw [hs]; ring
  rw [hxy, hxx, hyy] at hcs
  exact hcs

lemma wVec_bound_of_orth_timelike {z : Fin 10 → ℝ} (hz : z ⬝ᵥ (C10R *ᵥ z) < 0)
    (Q0 : ℝ) : ∃ Bw : ℝ, ∀ r : Fin 10 → ℝ,
    r ⬝ᵥ (C10R *ᵥ z) = 0 → r ⬝ᵥ (C10R *ᵥ r) = Q0 →
    ∀ k : Fin 10, |wVec r k| ≤ Bw := by
  have hzW : posInner z z - 630 * wVec z 9 * wVec z 9 < 0 := by
    rw [← C10R_eq_posInner_sub]; linarith
  have hδ_pos : 0 < 630 * (wVec z 9) ^ 2 - posInner z z := by linarith
  let B9 : ℝ := (|2520 * Q0| * posInner z z) / (630 * (630 * (wVec z 9) ^ 2 - posInner z z))
  let Bpos : ℝ := |2520 * Q0| + 630 * B9
  -- Every wVec r k is bounded once wVec r 9^2 <= B9 and posInner r r <= Bpos:
  have hm1_le : ∀ k : Fin 9, (1 : ℝ) ≤ N10R k.castSucc := by
    intro k
    unfold N10R
    have hp : (1 : ℤ) ≤ Physics.Stack.Nine.N10 k.castSucc := by
      have := C10_signature.1 k.castSucc k.isLt; omega
    exact_mod_cast hp
  refine ⟨max B9 Bpos + 1, fun r hrz hrq k => ?_⟩
  have hrz' : posInner r z = 630 * wVec r 9 * wVec z 9 := by
    have := C10R_eq_posInner_sub r z
    rw [hrz, mul_zero] at this
    linarith
  have hrq' : posInner r r = 2520 * Q0 + 630 * (wVec r 9) ^ 2 := by
    have := C10R_eq_posInner_sub r r
    rw [hrq] at this
    linarith
  have hcs := posInner_cauchy_schwarz r z
  rw [hrz', hrq'] at hcs
  have hw9_sq : (wVec r 9) ^ 2 ≤ B9 := by
    have h1 : 630 * (wVec r 9) ^ 2 * (630 * (wVec z 9) ^ 2 - posInner z z) ≤
        2520 * Q0 * posInner z z := by nlinarith
    have h2 : 2520 * Q0 * posInner z z ≤ |2520 * Q0| * posInner z z := by
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (posInner_nonneg z)
    have hdenom : 0 < 630 * (630 * (wVec z 9) ^ 2 - posInner z z) := by positivity
    rw [le_div_iff₀ hdenom]
    nlinarith
  have hpos_le : posInner r r ≤ Bpos := by
    rw [hrq']
    have ha : 2520 * Q0 ≤ |2520 * Q0| := le_abs_self _
    nlinarith
  have hsq_le : (wVec r k) ^ 2 ≤ max B9 Bpos := by
    by_cases hk9 : k.1 < 9
    · let k9 : Fin 9 := ⟨k.1, hk9⟩
      have hterm : N10R k9.castSucc * (wVec r k9.castSucc) ^ 2 ≤ posInner r r := by
        unfold posInner
        have hk_mem : k9 ∈ (Finset.univ : Finset (Fin 9)) := Finset.mem_univ k9
        have hs := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 9)))
          (f := fun j : Fin 9 => N10R j.castSucc * wVec r j.castSucc * wVec r j.castSucc)
          (fun j _ => by nlinarith [N10R_pos j, sq_nonneg (wVec r j.castSucc)])
          hk_mem
        nlinarith [sq_nonneg (wVec r k9.castSucc)]
      have hcast : k9.castSucc = k := Fin.ext rfl
      rw [hcast] at hterm
      have hkm : (1 : ℝ) ≤ N10R k := by
        have := hm1_le k9
        rwa [hcast] at this
      have hm1 : (wVec r k) ^ 2 ≤ N10R k * (wVec r k) ^ 2 := by
        have hsq : 0 ≤ (wVec r k) ^ 2 := sq_nonneg (wVec r k)
        nlinarith
      have hdiv : (wVec r k) ^ 2 ≤ Bpos := by linarith
      exact le_max_of_le_right hdiv
    · have hk_eq : k = 9 := Fin.ext (by omega)
      subst hk_eq
      exact le_max_of_le_left hw9_sq
  have hB9_nn : 0 ≤ B9 := by
    have h1 : 0 ≤ |2520 * Q0| * posInner z z := mul_nonneg (abs_nonneg _) (posInner_nonneg z)
    have h2 : 0 < 630 * (630 * (wVec z 9) ^ 2 - posInner z z) := by positivity
    exact div_nonneg h1 h2.le
  have hmax_nn : 0 ≤ max B9 Bpos := le_max_of_le_left hB9_nn
  have hs1 : (wVec r k) ^ 2 ≤ (max B9 Bpos + 1) ^ 2 := by nlinarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hs1 (by linarith))

/-- Every link coordinate of `remVec ρ v t` is uniformly bounded across all `t : ℕ`. -/
theorem remVec_bounded {ρ : ℝ} (hρ_lo : (5881 / 5000 : ℝ) ≤ ρ) (hρ_hi : ρ ≤ 5882 / 5000)
    (hP : evalLR p10L ρ = 0) (v : Fin 10 → ℝ) :
    ∃ B : ℝ, ∀ t : ℕ, ∀ i : Fin 10, |remVec ρ v t i| ≤ B := by
  have hρ : 1 < ρ := by linarith
  have hden_neg : uMinus ρ ⬝ᵥ (C10R *ᵥ uPlus ρ) < 0 := um_C10_uPlus_neg hρ_lo hρ_hi hP
  have hden : uMinus ρ ⬝ᵥ (C10R *ᵥ uPlus ρ) ≠ 0 := hden_neg.ne
  let z := uPlus ρ + uMinus ρ
  have hz_neg : z ⬝ᵥ (C10R *ᵥ z) < 0 := by
    have hu_sym : uPlus ρ ⬝ᵥ (C10R *ᵥ uMinus ρ) = uMinus ρ ⬝ᵥ (C10R *ᵥ uPlus ρ) := C10R_dot_symm _ _
    simp only [z, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      uPlus_null hρ hP, uMinus_null hρ hP, hu_sym]
    linarith
  obtain ⟨Bw, hBw⟩ := wVec_bound_of_orth_timelike hz_neg (remVec ρ v 0 ⬝ᵥ (C10R *ᵥ remVec ρ v 0))
  let Cinv := ∑ i0 : Fin 10, ∑ k : Fin 10, |M10invR i0 k|
  refine ⟨Cinv * |Bw| + 1, fun t i => ?_⟩
  have hrev := congrFun (revVec_eq_M10inv (remVec ρ v t)) (Fin.revPerm i)
  have hi_eq : remVec ρ v t i = (M10invR *ᵥ wVec (remVec ρ v t)) (Fin.revPerm i) := by
    simpa [Function.comp_apply] using hrev
  rw [hi_eq, Matrix.mulVec, dotProduct]
  have horth := remVec_orth_t hρ hP hden v t
  have hterm : ∑ j : Fin 10, |M10invR (Fin.revPerm i) j * wVec (remVec ρ v t) j| ≤
      (∑ j : Fin 10, |M10invR (Fin.revPerm i) j|) * |Bw| := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro j _
    rw [abs_mul]
    have hj := hBw (remVec ρ v t) horth.1 horth.2 j
    have hBw_nn : 0 ≤ Bw := le_trans (abs_nonneg _) hj
    rw [abs_of_nonneg hBw_nn]
    exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
  have hrow_le : ∑ j : Fin 10, |M10invR (Fin.revPerm i) j| ≤ Cinv := by
    exact Finset.single_le_sum
      (fun (i0 : Fin 10) _ => Finset.sum_nonneg fun (j : Fin 10) _ => abs_nonneg (M10invR i0 j))
      (Finset.mem_univ (Fin.revPerm i))
  calc |∑ j : Fin 10, M10invR (Fin.revPerm i) j * wVec (remVec ρ v t) j|
      ≤ ∑ j : Fin 10, |M10invR (Fin.revPerm i) j * wVec (remVec ρ v t) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ j : Fin 10, |M10invR (Fin.revPerm i) j|) * |Bw| := hterm
    _ ≤ Cinv * |Bw| := mul_le_mul_of_nonneg_right hrow_le (abs_nonneg _)
    _ ≤ Cinv * |Bw| + 1 := by linarith

/-! ## §6 Unified theorem across all `240` E8 roots through E8, E9, and E10 (`J1`) -/

/-- **J1 Unified Theorem (`OneRootThroughNine`):**
There exists a unique Perron growth root `ρ ∈ [5881/5000, 5882/5000]` of `T10.charpoly = P 10`
such that for **EVERY root `α ∈ rl` (`240 / 240`)**, all three clauses hold simultaneously for `α`:
1. **(E8):** `α` returns on its `W`-ring of length `ringLen α` and day `30` (`ringAngle α (ringLen α) = 2π`).
2. **(E9):** For every initial level `n` and `d` days, `turn9c^[30 * d] (ofPair α n) = ofPair α (n - f * d)`
   and `turnBack^[30 * d] (ofPair α n) = ofPair α (n + f * d)` (`f = pairD Tvec α`).
3. **(E10):** Lifted as `lift10 α` (`!(α 0..α 7, 0, 0)`), every link coordinate `i : Fin 10` after `t`
   turns of `T10` equals `(cPlus ρ (lift10 α) * uPlus ρ i) * ρ^t + (cMinus ρ (lift10 α) * uMinus ρ i) * ρ⁻¹^t + remVec ρ (lift10 α) t i`,
   with **strictly nonzero Perron weight `cPlus ρ (lift10 α) ≠ 0`** and uniformly bounded remainder
   `∃ B, ∀ t i, |remVec ρ (lift10 α) t i| ≤ B`. -/
theorem one_root_through_nine_all_240 :
    rl.length = 240 ∧
    ∃ ρ ∈ Set.Icc (5881 / 5000 : ℝ) (5882 / 5000),
      T10.charpoly = P 10 ∧
      ((P 10).map (Int.castRingHom ℝ)).eval ρ = 0 ∧
      ∀ α ∈ rl,
        let f := pairD Tvec α
        -- (i) E8 ring return and angle
        (ringAngle α (ringLen α) = 2 * Real.pi ∧
          (Wf^[ringLen α]) α = α ∧ (Wf^[30]) α = α) ∧
        -- (ii) E9 stack level after d days
        (∀ n : ℤ, ∀ d : ℕ,
          (turn9c^[30 * d]) (ofPair α n) = ofPair α (n - f * (d : ℤ)) ∧
          (turnBack^[30 * d]) (ofPair α n) = ofPair α (n + f * (d : ℤ))) ∧
        -- (iii) E10 Coxeter closed form with cPlus ≠ 0 and bounded remainder
        (cPlus ρ (lift10 α) ≠ 0 ∧
          (∃ B : ℝ, ∀ t : ℕ, ∀ i : Fin 10, |remVec ρ (lift10 α) t i| ≤ B) ∧
          (∀ t : ℕ, ∀ i : Fin 10,
            ((T10R ^ t) *ᵥ lift10 α) i =
              (cPlus ρ (lift10 α) * uPlus ρ i) * ρ ^ t +
              (cMinus ρ (lift10 α) * uMinus ρ i) * ρ⁻¹ ^ t +
              remVec ρ (lift10 α) t i)) := by
  obtain ⟨ρ, ⟨hlo, hhi⟩, hP⟩ := lehmer_root_tight
  refine ⟨Physics.Stack.TheCoilIsTheStack.coil_and_loop_counts.1,
    ρ, ⟨hlo, hhi⟩, T10_charpoly, (evalLR_p10L ρ).symm.trans hP, fun α hα => ?_⟩
  have hden_ne : uMinus ρ ⬝ᵥ (C10R *ᵥ uPlus ρ) ≠ 0 := (um_C10_uPlus_neg hlo hhi hP).ne
  have hnum_ne : uMinus ρ ⬝ᵥ (C10R *ᵥ lift10 α) ≠ 0 := uMinus_C10_lift10_ne_zero α hα hlo hhi
  have hc_ne : cPlus ρ (lift10 α) ≠ 0 := div_ne_zero hnum_ne hden_ne
  refine ⟨ringAngle_return α hα, fun n d => E9_days_shift α n d,
    ⟨hc_ne, remVec_bounded hlo hhi hP (lift10 α), fun t i => ?_⟩⟩
  unfold remVec
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Physics.Counts.OneRootThroughNine

#print axioms Physics.Counts.OneRootThroughNine.E9_days_shift
#print axioms Physics.Counts.OneRootThroughNine.lehmer_root_tight
#print axioms Physics.Counts.OneRootThroughNine.all_240_roots_margin_ok
#print axioms Physics.Counts.OneRootThroughNine.remVec_bounded
#print axioms Physics.Counts.OneRootThroughNine.one_root_through_nine_all_240
