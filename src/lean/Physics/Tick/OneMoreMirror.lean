import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.MeetingsOfTwo
import Physics.SpaceTime.ATowerAtEveryPixel

/-!
# One More Mirror (`OneMoreMirror`)

**Records:** CRY-1647
**Shows:**
- Proves the main results (E8_transpose_p8, E8_eq_tab_p8, pair_symm_p8, E8_mulVec_dot_eq_pair, reflE8Vec_mulVec, reflE8Vec_mulVec_cancel, reflE8Vec_sq, reflE8Vec_pair) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.OneMoreMirror

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W W_pow_30)
open Physics.Tick.CountsOfARoot (Vec8 Mat8 V8 toV8 ofV8 dotV8 daySum bDualV8 bDualV8_eq)
open Physics.SpaceTime.ATowerAtEveryPixel (rl_iff_pair_two)

/-- Reflection matrix `s_b` of a root `b` in E8: `s_b v = v - ⟨b, v⟩ b`. -/
def reflE8Vec (b : Vec8) : Mat8 :=
  Matrix.of fun i j => (if i = j then 1 else 0) - b i * (E8 *ᵥ b) j

/-- Step with one more mirror `b`: `W_b := W * s_b` (`s_b` applied first). -/
def stepWithMirror (b : Vec8) : Mat8 := W * reflE8Vec b

/-- Inverse step `(W * s_b)⁻¹ = s_b * W ^ 29`. -/
def stepInv (b : Vec8) : Mat8 := reflE8Vec b * W ^ 29

private lemma E8_transpose_p8 : E8ᵀ = E8 := by decide

private lemma E8_eq_tab_p8 : E8 =
    !![ 2,  0, -1,  0,  0,  0,  0,  0;
        0,  2,  0, -1,  0,  0,  0,  0;
       -1,  0,  2, -1,  0,  0,  0,  0;
        0, -1, -1,  2, -1,  0,  0,  0;
        0,  0,  0, -1,  2, -1,  0,  0;
        0,  0,  0,  0, -1,  2, -1,  0;
        0,  0,  0,  0,  0, -1,  2, -1;
        0,  0,  0,  0,  0,  0, -1,  2] := by decide

private lemma pair_symm_p8 (x y : Vec8) : pair x y = pair y x := by
  unfold pair
  calc x ⬝ᵥ (E8 *ᵥ y) = (x ᵥ* E8) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
    _ = (x ᵥ* E8ᵀ) ⬝ᵥ y := by rw [E8_transpose_p8]
    _ = (E8 *ᵥ x) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
    _ = y ⬝ᵥ (E8 *ᵥ x) := dotProduct_comm _ _

private lemma E8_mulVec_dot_eq_pair (b v : Vec8) : (E8 *ᵥ b) ⬝ᵥ v = pair b v := by
  rw [dotProduct_comm]; exact (pair_symm_p8 b v).symm

lemma reflE8Vec_mulVec (b v : Vec8) : reflE8Vec b *ᵥ v = v - (pair b v) • b := by
  ext i
  have hlhs : (reflE8Vec b *ᵥ v) i =
      ∑ j : Fin 8, ((if i = j then (1 : ℤ) else 0) - b i * (E8 *ᵥ b) j) * v j := rfl
  rw [hlhs]
  have hdot : (∑ j : Fin 8, ((if i = j then (1 : ℤ) else 0) - b i * (E8 *ᵥ b) j) * v j) =
      v i - b i * ((E8 *ᵥ b) ⬝ᵥ v) := by
    simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, dotProduct, mul_assoc, ← Finset.mul_sum]
  rw [hdot, E8_mulVec_dot_eq_pair]
  simp [Pi.sub_apply]; ring

private lemma reflE8Vec_mulVec_cancel (b v : Vec8) (hb : pair b b = 2) :
    reflE8Vec b *ᵥ (reflE8Vec b *ᵥ v) = v := by
  rw [reflE8Vec_mulVec, reflE8Vec_mulVec]
  have hp : pair b (v - pair b v • b) = - pair b v := by
    unfold pair
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    change pair b v - pair b v * pair b b = - pair b v
    rw [hb]; ring
  rw [hp]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma reflE8Vec_sq (b : Vec8) (hb : pair b b = 2) : reflE8Vec b * reflE8Vec b = 1 := by
  ext i j
  have h := congrFun (reflE8Vec_mulVec_cancel b (Pi.single j 1) hb) i
  rw [Matrix.mulVec_mulVec] at h
  have h1 : ((reflE8Vec b * reflE8Vec b) *ᵥ Pi.single j (1 : ℤ)) i = (reflE8Vec b * reflE8Vec b) i j := by
    simp [Matrix.mulVec_single]
  rw [h1] at h
  simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using h

lemma reflE8Vec_pair (b x y : Vec8) (hb : pair b b = 2) :
    pair (reflE8Vec b *ᵥ x) (reflE8Vec b *ᵥ y) = pair x y := by
  rw [reflE8Vec_mulVec, reflE8Vec_mulVec]
  have h1 : ∀ u w : Vec8, pair (u - pair b u • b) w = pair u w - pair b u * pair b w := by
    intro u w
    unfold pair
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have h2 : pair (x - pair b x • b) (y - pair b y • b) =
      pair (x - pair b x • b) y - pair b y * pair b (x - pair b x • b) := by
    rw [pair_symm_p8, h1 y (x - pair b x • b), pair_symm_p8 y _, pair_symm_p8 b _]
  have h3 : pair b (x - pair b x • b) = - pair b x := by
    unfold pair
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    change pair b x - pair b x * pair b b = - pair b x
    rw [hb]; ring
  rw [h2, h1, h3]
  ring

lemma W_preserves_E8 : Wᵀ * E8 * W = E8 := by decide +kernel

private lemma W_pair (x y : Vec8) : pair (W *ᵥ x) (W *ᵥ y) = pair x y := by
  unfold pair
  calc (W *ᵥ x) ⬝ᵥ (E8 *ᵥ (W *ᵥ y))
      = (x ᵥ* Wᵀ) ⬝ᵥ (E8 *ᵥ (W *ᵥ y)) := by rw [Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (Wᵀ *ᵥ (E8 *ᵥ (W *ᵥ y))) := (Matrix.dotProduct_mulVec x Wᵀ (E8 *ᵥ (W *ᵥ y))).symm
    _ = x ⬝ᵥ ((Wᵀ * E8 * W) *ᵥ y) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = x ⬝ᵥ (E8 *ᵥ y) := by rw [W_preserves_E8]

private lemma W_pow_pair (k : ℕ) (x y : Vec8) : pair ((W ^ k) *ᵥ x) ((W ^ k) *ᵥ y) = pair x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, W_pair, ih]

lemma stepWithMirror_pair (b x y : Vec8) (hb : pair b b = 2) :
    pair (stepWithMirror b *ᵥ x) (stepWithMirror b *ᵥ y) = pair x y := by
  rw [stepWithMirror, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, W_pair, reflE8Vec_pair b x y hb]

lemma stepInv_pair (b x y : Vec8) (hb : pair b b = 2) :
    pair (stepInv b *ᵥ x) (stepInv b *ᵥ y) = pair x y := by
  rw [stepInv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, reflE8Vec_pair b _ _ hb, W_pow_pair]

lemma stepWithMirror_mul_stepInv (b : Vec8) (hb : pair b b = 2) :
    stepWithMirror b * stepInv b = 1 := by
  unfold stepWithMirror stepInv
  calc W * reflE8Vec b * (reflE8Vec b * W ^ 29)
      = W * ((reflE8Vec b * reflE8Vec b) * W ^ 29) := by simp [Matrix.mul_assoc]
    _ = W * W ^ 29 := by rw [reflE8Vec_sq b hb, one_mul]
    _ = W ^ 30 := (pow_succ' W 29).symm
    _ = 1 := W_pow_30

lemma stepInv_mul_stepWithMirror (b : Vec8) (hb : pair b b = 2) :
    stepInv b * stepWithMirror b = 1 := by
  unfold stepWithMirror stepInv
  calc reflE8Vec b * W ^ 29 * (W * reflE8Vec b)
      = reflE8Vec b * ((W ^ 29 * W) * reflE8Vec b) := by simp [Matrix.mul_assoc]
    _ = reflE8Vec b * ((W ^ 30) * reflE8Vec b) := by rw [← pow_succ W 29]
    _ = reflE8Vec b * reflE8Vec b := by rw [W_pow_30, one_mul]
    _ = 1 := reflE8Vec_sq b hb

lemma stepWithMirror_mem_rl {b a : Vec8} (hb : b ∈ rl) (ha : a ∈ rl) :
    stepWithMirror b *ᵥ a ∈ rl := by
  rw [rl_iff_pair_two]
  rw [stepWithMirror_pair b a a ((rl_iff_pair_two b).mp hb)]
  exact (rl_iff_pair_two a).mp ha

lemma stepInv_mem_rl {b a : Vec8} (hb : b ∈ rl) (ha : a ∈ rl) :
    stepInv b *ᵥ a ∈ rl := by
  rw [rl_iff_pair_two]
  rw [stepInv_pair b a a ((rl_iff_pair_two b).mp hb)]
  exact (rl_iff_pair_two a).mp ha

/-- Every `stepWithMirror b` permutes `rl.toFinset` bijectively, leaving every root sum invariant. -/
theorem mean_sum_invariant_under_step (b : Vec8) (hb : b ∈ rl) (g : Vec8 → ℤ) :
    ∑ a ∈ rl.toFinset, g (stepWithMirror b *ᵥ a) = ∑ a ∈ rl.toFinset, g a := by
  have hb2 : pair b b = 2 := (rl_iff_pair_two b).mp hb
  refine Finset.sum_bij (fun a _ => stepWithMirror b *ᵥ a) ?_ ?_ ?_ ?_
  · intro a ha
    exact List.mem_toFinset.mpr (stepWithMirror_mem_rl hb (List.mem_toFinset.mp ha))
  · intro a₁ _ a₂ _ h
    have h1 := congrArg (stepInv b *ᵥ ·) h
    simpa only [Matrix.mulVec_mulVec, stepInv_mul_stepWithMirror b hb2, Matrix.one_mulVec] using h1
  · intro a ha
    refine ⟨stepInv b *ᵥ a, List.mem_toFinset.mpr (stepInv_mem_rl hb (List.mem_toFinset.mp ha)), ?_⟩
    simp only [Matrix.mulVec_mulVec, stepWithMirror_mul_stepInv b hb2, Matrix.one_mulVec]
  · intro a _; rfl

/-! ### Unboxed `MV8` matrix representation and order certification across all `240` roots -/

private structure MV8 where
  r0 : V8
  r1 : V8
  r2 : V8
  r3 : V8
  r4 : V8
  r5 : V8
  r6 : V8
  r7 : V8
  deriving DecidableEq

private def idMV8 : MV8 :=
  ⟨⟨1,0,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0,0⟩, ⟨0,0,0,1,0,0,0,0⟩,
   ⟨0,0,0,0,1,0,0,0⟩, ⟨0,0,0,0,0,1,0,0⟩, ⟨0,0,0,0,0,0,1,0⟩, ⟨0,0,0,0,0,0,0,1⟩⟩

private def mulRowMV8 (u : V8) (B : MV8) : V8 :=
  ⟨u.x0 * B.r0.x0 + u.x1 * B.r1.x0 + u.x2 * B.r2.x0 + u.x3 * B.r3.x0 + u.x4 * B.r4.x0 + u.x5 * B.r5.x0 + u.x6 * B.r6.x0 + u.x7 * B.r7.x0,
   u.x0 * B.r0.x1 + u.x1 * B.r1.x1 + u.x2 * B.r2.x1 + u.x3 * B.r3.x1 + u.x4 * B.r4.x1 + u.x5 * B.r5.x1 + u.x6 * B.r6.x1 + u.x7 * B.r7.x1,
   u.x0 * B.r0.x2 + u.x1 * B.r1.x2 + u.x2 * B.r2.x2 + u.x3 * B.r3.x2 + u.x4 * B.r4.x2 + u.x5 * B.r5.x2 + u.x6 * B.r6.x2 + u.x7 * B.r7.x2,
   u.x0 * B.r0.x3 + u.x1 * B.r1.x3 + u.x2 * B.r2.x3 + u.x3 * B.r3.x3 + u.x4 * B.r4.x3 + u.x5 * B.r5.x3 + u.x6 * B.r6.x3 + u.x7 * B.r7.x3,
   u.x0 * B.r0.x4 + u.x1 * B.r1.x4 + u.x2 * B.r2.x4 + u.x3 * B.r3.x4 + u.x4 * B.r4.x4 + u.x5 * B.r5.x4 + u.x6 * B.r6.x4 + u.x7 * B.r7.x4,
   u.x0 * B.r0.x5 + u.x1 * B.r1.x5 + u.x2 * B.r2.x5 + u.x3 * B.r3.x5 + u.x4 * B.r4.x5 + u.x5 * B.r5.x5 + u.x6 * B.r6.x5 + u.x7 * B.r7.x5,
   u.x0 * B.r0.x6 + u.x1 * B.r1.x6 + u.x2 * B.r2.x6 + u.x3 * B.r3.x6 + u.x4 * B.r4.x6 + u.x5 * B.r5.x6 + u.x6 * B.r6.x6 + u.x7 * B.r7.x6,
   u.x0 * B.r0.x7 + u.x1 * B.r1.x7 + u.x2 * B.r2.x7 + u.x3 * B.r3.x7 + u.x4 * B.r4.x7 + u.x5 * B.r5.x7 + u.x6 * B.r6.x7 + u.x7 * B.r7.x7⟩

private def mulMV8 (A B : MV8) : MV8 :=
  ⟨mulRowMV8 A.r0 B, mulRowMV8 A.r1 B, mulRowMV8 A.r2 B, mulRowMV8 A.r3 B,
   mulRowMV8 A.r4 B, mulRowMV8 A.r5 B, mulRowMV8 A.r6 B, mulRowMV8 A.r7 B⟩

private def powMV8 (A : MV8) : ℕ → MV8
  | 0 => idMV8
  | n + 1 => mulMV8 (powMV8 A n) A

private def toMV8 (A : Mat8) : MV8 :=
  ⟨toV8 (A 0), toV8 (A 1), toV8 (A 2), toV8 (A 3),
   toV8 (A 4), toV8 (A 5), toV8 (A 6), toV8 (A 7)⟩

private def e8MulV8 (v : V8) : V8 :=
  ⟨2 * v.x0 - v.x2, 2 * v.x1 - v.x3, -v.x0 + 2 * v.x2 - v.x3,
   -v.x1 - v.x2 + 2 * v.x3 - v.x4, -v.x3 + 2 * v.x4 - v.x5,
   -v.x4 + 2 * v.x5 - v.x6, -v.x5 + 2 * v.x6 - v.x7, -v.x6 + 2 * v.x7⟩

private def wMV8 : MV8 :=
  ⟨⟨0, -1, -2, 1, 1, 0, 0, 0⟩, ⟨0, -3, -2, 2, 1, 0, 0, 0⟩,
   ⟨1, -3, -4, 3, 1, 0, 0, 0⟩, ⟨0, -5, -5, 5, 1, 0, 0, 0⟩,
   ⟨0, -4, -4, 4, 0, 1, 0, 0⟩, ⟨0, -3, -3, 3, 0, 0, 1, 0⟩,
   ⟨0, -2, -2, 2, 0, 0, 0, 1⟩, ⟨0, -1, -1, 1, 0, 0, 0, 0⟩⟩

private def rowRefl (bi : ℤ) (i : Fin 8) (d : V8) : V8 :=
  ⟨(if i = 0 then 1 else 0) - bi * d.x0, (if i = 1 then 1 else 0) - bi * d.x1,
   (if i = 2 then 1 else 0) - bi * d.x2, (if i = 3 then 1 else 0) - bi * d.x3,
   (if i = 4 then 1 else 0) - bi * d.x4, (if i = 5 then 1 else 0) - bi * d.x5,
   (if i = 6 then 1 else 0) - bi * d.x6, (if i = 7 then 1 else 0) - bi * d.x7⟩

private def reflMV8 (u : V8) : MV8 :=
  let d := e8MulV8 u
  ⟨rowRefl u.x0 0 d, rowRefl u.x1 1 d, rowRefl u.x2 2 d, rowRefl u.x3 3 d,
   rowRefl u.x4 4 d, rowRefl u.x5 5 d, rowRefl u.x6 6 d, rowRefl u.x7 7 d⟩

private def orderOfV8 (u : V8) : ℕ :=
  let A := mulMV8 wMV8 (reflMV8 u)
  let rec scan (fuel k : ℕ) (cur : MV8) : ℕ :=
    if cur = idMV8 then k
    else match fuel with
    | 0 => 0
    | f + 1 => scan f (k + 1) (mulMV8 cur A)
  scan 32 1 A

private lemma scan_eq_iff (A : MV8) : ∀ (fuel k : ℕ) (cur : MV8),
    cur = powMV8 A k → k ≥ 1 →
    orderOfV8.scan A fuel k cur ≥ 1 →
    powMV8 A (orderOfV8.scan A fuel k cur) = idMV8 ∧
      ∀ m, k ≤ m → m < orderOfV8.scan A fuel k cur → powMV8 A m ≠ idMV8 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k cur hcur hk
    simp only [orderOfV8.scan]
    split_ifs with heq
    · intro _; exact ⟨hcur ▸ heq, fun m hkm hlt => by omega⟩
    · intro h0; omega
  | succ f ih =>
    intro k cur hcur hk
    simp only [orderOfV8.scan]
    split_ifs with heq
    · intro _; exact ⟨hcur ▸ heq, fun m hkm hlt => by omega⟩
    · intro hres
      have hnxt := ih (k + 1) (mulMV8 cur A) (by rw [hcur]; rfl) (by omega) hres
      refine ⟨hnxt.1, fun m hkm hlt => ?_⟩
      by_cases hmk : m = k
      · subst hmk; rwa [← hcur]
      · exact hnxt.2 m (by omega) hlt

private lemma toMV8_inj (A B : Mat8) (h : toMV8 A = toMV8 B) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [toMV8, toV8]

private lemma toMV8_one : toMV8 (1 : Mat8) = idMV8 := by
  simp only [toMV8, idMV8, toV8, Matrix.one_apply]
  decide

private lemma toV8_mul_row (A B : Mat8) (i : Fin 8) :
    toV8 ((A * B) i) = mulRowMV8 (toV8 (A i)) (toMV8 B) := by
  simp only [toV8, mulRowMV8, toMV8, Matrix.mul_apply, Fin.sum_univ_eight]

private lemma toMV8_mul (A B : Mat8) : toMV8 (A * B) = mulMV8 (toMV8 A) (toMV8 B) := by
  simp only [toMV8, mulMV8]
  congr 1 <;> apply toV8_mul_row

private lemma toMV8_pow (A : Mat8) (n : ℕ) : toMV8 (A ^ n) = powMV8 (toMV8 A) n := by
  induction n with
  | zero => simp [powMV8, toMV8_one]
  | succ n ih => rw [pow_succ, powMV8, toMV8_mul, ih]

private lemma toMV8_W : toMV8 W = wMV8 := by decide +kernel

private lemma e8MulV8_eq (b : Vec8) : e8MulV8 (toV8 b) = toV8 (E8 *ᵥ b) := by
  rw [E8_eq_tab_p8]
  simp only [e8MulV8, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [V8.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma toMV8_refl (b : Vec8) : toMV8 (reflE8Vec b) = reflMV8 (toV8 b) := by
  simp only [toMV8, reflMV8, e8MulV8_eq]
  simp only [rowRefl, reflE8Vec, toV8, Matrix.of_apply]

private lemma toMV8_step (b : Vec8) :
    toMV8 (stepWithMirror b) = mulMV8 wMV8 (reflMV8 (toV8 b)) := by
  rw [stepWithMirror, toMV8_mul, toMV8_W, toMV8_refl]

private lemma powMV8_one (A : MV8) : powMV8 A 1 = A := by
  rcases A with ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩⟩
  simp [powMV8, idMV8, mulMV8, mulRowMV8]

/-- Matrix multiplicative order of `stepWithMirror b`. -/
def matOrder (b : Vec8) : ℕ := orderOfV8 (toV8 b)

lemma matOrder_spec (b : Vec8) (hpos : 1 ≤ matOrder b) :
    (stepWithMirror b) ^ (matOrder b) = 1 ∧
      ∀ m : ℕ, 1 ≤ m → m < matOrder b → (stepWithMirror b) ^ m ≠ 1 := by
  unfold matOrder orderOfV8 at *
  set A := mulMV8 wMV8 (reflMV8 (toV8 b))
  have hs := scan_eq_iff A 32 1 A (powMV8_one A).symm (by omega) hpos
  refine ⟨toMV8_inj _ _ ?_, fun m hm1 hm2 heq => ?_⟩
  · rw [toMV8_pow, toMV8_step, toMV8_one]
    exact hs.1
  · have hm' := hs.2 m hm1 hm2
    have htm := congrArg toMV8 heq
    rw [toMV8_pow, toMV8_step, toMV8_one] at htm
    exact hm' htm

/-! ### Exact `8`-slice certification over `rlV8 := rl.map toV8` -/

private def rlV8_p8 : List V8 := rl.map toV8

private def pairOfV8 (u : V8) : ℕ × ℕ :=
  (Int.natAbs (dotV8 u bDualV8), orderOfV8 u)

private def bucketsP8 : List (ℕ × ℕ) :=
  [(1,30),(2,14),(2,18),(3,9),(3,12),(4,8),(5,5),(6,6),(0,6),(0,10),(0,12),(0,15)]

private def slicePairs (k : ℕ) : List (ℕ × ℕ) :=
  ((rlV8_p8.drop (30 * k)).take 30).map pairOfV8

private def histOfPairs (ps : List (ℕ × ℕ)) : List ℕ :=
  bucketsP8.map fun b => ps.countP (fun p => decide (p = b))

private lemma rl_len_p8 : rlV8_p8.length = 240 := by decide +kernel
private lemma rl_nodup_p8 : rl.Nodup := List.Nodup.of_map toV8 (by decide +kernel : rlV8_p8.Nodup)

private lemma h0_pairs : histOfPairs (slicePairs 0) = [8, 5, 4, 3, 3, 4, 1, 1, 0, 0, 1, 0] := by decide +kernel
private lemma h1_pairs : histOfPairs (slicePairs 1) = [7, 4, 4, 3, 2, 4, 2, 1, 0, 0, 3, 0] := by decide +kernel
private lemma h2_pairs : histOfPairs (slicePairs 2) = [8, 3, 3, 2, 2, 3, 1, 1, 4, 2, 0, 1] := by decide +kernel
private lemma h3_pairs : histOfPairs (slicePairs 3) = [7, 3, 4, 2, 3, 4, 2, 2, 1, 1, 1, 0] := by decide +kernel
private lemma h4_pairs : histOfPairs (slicePairs 4) = [8, 5, 4, 3, 3, 4, 1, 1, 0, 0, 1, 0] := by decide +kernel
private lemma h5_pairs : histOfPairs (slicePairs 5) = [7, 4, 4, 3, 2, 4, 2, 1, 0, 0, 3, 0] := by decide +kernel
private lemma h6_pairs : histOfPairs (slicePairs 6) = [8, 3, 3, 2, 2, 3, 1, 1, 4, 2, 0, 1] := by decide +kernel
private lemma h7_pairs : histOfPairs (slicePairs 7) = [7, 3, 4, 2, 3, 4, 2, 2, 1, 1, 1, 0] := by decide +kernel

private lemma ord_pos_s0 : ((rlV8_p8.drop 0).take 30).all (fun u => decide (1 ≤ orderOfV8 u)) = true := by decide +kernel
private lemma ord_pos_s1 : ((rlV8_p8.drop 30).take 30).all (fun u => decide (1 ≤ orderOfV8 u)) = true := by decide +kernel
private lemma ord_pos_s2 : ((rlV8_p8.drop 60).take 30).all (fun u => decide (1 ≤ orderOfV8 u)) = true := by decide +kernel
private lemma ord_pos_s3 : ((rlV8_p8.drop 90).take 30).all (fun u => decide (1 ≤ orderOfV8 u)) = true := by decide +kernel
private lemma ord_pos_s4 : ((rlV8_p8.drop 120).take 30).all (fun u => decide (1 ≤ orderOfV8 u)) = true := by decide +kernel
private lemma ord_pos_s5 : ((rlV8_p8.drop 150).take 30).all (fun u => decide (1 ≤ orderOfV8 u)) = true := by decide +kernel
private lemma ord_pos_s6 : ((rlV8_p8.drop 180).take 30).all (fun u => decide (1 ≤ orderOfV8 u)) = true := by decide +kernel
private lemma ord_pos_s7 : ((rlV8_p8.drop 210).take 30).all (fun u => decide (1 ≤ orderOfV8 u)) = true := by decide +kernel

private lemma rlV8_split_slices :
    rlV8_p8 = ((rlV8_p8.drop 0).take 30) ++ ((rlV8_p8.drop 30).take 30) ++
              ((rlV8_p8.drop 60).take 30) ++ ((rlV8_p8.drop 90).take 30) ++
              ((rlV8_p8.drop 120).take 30) ++ ((rlV8_p8.drop 150).take 30) ++
              ((rlV8_p8.drop 180).take 30) ++ ((rlV8_p8.drop 210).take 30) := by
  decide +kernel

private lemma hist_add_8 (k ord : ℕ) :
    (rlV8_p8.map pairOfV8).countP (fun p => decide (p = (k, ord))) =
    (List.range 8).foldl (fun acc i => acc + (slicePairs i).countP (fun p => decide (p = (k, ord)))) 0 := by
  have hsplit : rlV8_p8.map pairOfV8 =
      slicePairs 0 ++ slicePairs 1 ++ slicePairs 2 ++ slicePairs 3 ++
      slicePairs 4 ++ slicePairs 5 ++ slicePairs 6 ++ slicePairs 7 := by
    conv_lhs => rw [rlV8_split_slices]
    simp only [List.map_append, slicePairs]
  rw [hsplit]
  simp only [List.countP_append, List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons,
    List.foldl_nil, zero_add]

private lemma countBucket_eq (idx k ord : ℕ) (hb : bucketsP8[idx]? = some (k, ord)) :
    (rl.filter (fun b => decide (Int.natAbs (daySum b) = k ∧ matOrder b = ord))).length =
    ((slicePairs 0).countP (fun p => decide (p = (k, ord))) +
     (slicePairs 1).countP (fun p => decide (p = (k, ord))) +
     (slicePairs 2).countP (fun p => decide (p = (k, ord))) +
     (slicePairs 3).countP (fun p => decide (p = (k, ord))) +
     (slicePairs 4).countP (fun p => decide (p = (k, ord))) +
     (slicePairs 5).countP (fun p => decide (p = (k, ord))) +
     (slicePairs 6).countP (fun p => decide (p = (k, ord))) +
     (slicePairs 7).countP (fun p => decide (p = (k, ord)))) := by
  have hmap : (rl.filter (fun b => decide (Int.natAbs (daySum b) = k ∧ matOrder b = ord))).length =
      (rlV8_p8.map pairOfV8).countP (fun p => decide (p = (k, ord))) := by
    rw [rlV8_p8, List.map_map, ← List.countP_eq_length_filter, List.countP_map]
    congr 1
    ext b
    exact decide_eq_decide.mpr (by
      simp only [Function.comp_def, pairOfV8, matOrder, bDualV8_eq, Prod.mk.injEq])
  rw [hmap, hist_add_8]
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil, zero_add]

/-- Count of roots in `rl` with `|daySum b| = k` and `matOrder b = ord`. -/
def countAbsFOrder (k ord : ℕ) : ℕ :=
  (rl.filter (fun b => decide (Int.natAbs (daySum b) = k ∧ matOrder b = ord))).length

private lemma all_ord_pos_rl (b : Vec8) (hb : b ∈ rl) : 1 ≤ matOrder b := by
  have hm : toV8 b ∈ rlV8_p8 := List.mem_map.mpr ⟨b, hb, rfl⟩
  rw [rlV8_split_slices] at hm
  simp only [List.mem_append] at hm
  rcases hm with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp ord_pos_s0 _ h)
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp ord_pos_s1 _ h)
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp ord_pos_s2 _ h)
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp ord_pos_s3 _ h)
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp ord_pos_s4 _ h)
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp ord_pos_s5 _ h)
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp ord_pos_s6 _ h)
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp ord_pos_s7 _ h)

/-- Helper linking `histOfPairs (slicePairs s)[idx]` to `countP`. -/
private lemma slice_count_get (s idx k ord : ℕ)
    (hi : bucketsP8[idx]? = some (k, ord)) :
    (slicePairs s).countP (fun p => decide (p = (k, ord))) = (histOfPairs (slicePairs s))[idx]?.getD 0 := by
  simp [histOfPairs, List.getElem?_map, hi]

/-- **Main theorem (`P8`, `CRY-1619`):**
    1. Every `stepWithMirror b` (`W * s_b`) preserves `E8`, maps `rl` bijectively onto `rl`, and
       keeps every root sum invariant (`mean_sum_invariant_under_step`).
    2. Every `b ∈ rl` has verified matrix multiplicative order `matOrder b` (`W_b ^ d = 1` and
       `W_b ^ m ≠ 1` for `1 ≤ m < d`).
    3. Grouped by `|daySum b|`, the exact counts of `( |daySum b|, ord(W * s_b) )` across all
       `240` roots are:
       `(|f|=1, 30): 60`, `(|f|=2, 14): 30`, `(|f|=2, 18): 30`, `(|f|=3, 9): 20`, `(|f|=3, 12): 20`,
       `(|f|=4, 8): 30`, `(|f|=5, 5): 12`, `(|f|=6, 6): 10`,
       `(f=0, 6): 10`, `(f=0, 10): 6`, `(f=0, 12): 10`, `(f=0, 15): 2`. -/
theorem one_more_mirror :
    (∀ b ∈ rl, (stepWithMirror b)ᵀ * E8 * stepWithMirror b = E8) ∧
    (∀ b ∈ rl, ∀ g : Vec8 → ℤ,
      ∑ a ∈ rl.toFinset, g (stepWithMirror b *ᵥ a) = ∑ a ∈ rl.toFinset, g a) ∧
    (∀ b ∈ rl, (stepWithMirror b) ^ (matOrder b) = 1 ∧
      ∀ m : ℕ, 1 ≤ m → m < matOrder b → (stepWithMirror b) ^ m ≠ 1) ∧
    (countAbsFOrder 1 30 = 60 ∧
     countAbsFOrder 2 14 = 30 ∧ countAbsFOrder 2 18 = 30 ∧
     countAbsFOrder 3 9  = 20 ∧ countAbsFOrder 3 12 = 20 ∧
     countAbsFOrder 4 8  = 30 ∧
     countAbsFOrder 5 5  = 12 ∧
     countAbsFOrder 6 6  = 10 ∧
     countAbsFOrder 0 6  = 10 ∧ countAbsFOrder 0 10 = 6 ∧
     countAbsFOrder 0 12 = 10 ∧ countAbsFOrder 0 15 = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    have hb2 : pair b b = 2 := (rl_iff_pair_two b).mp hb
    ext i j
    have h1 := stepWithMirror_pair b (Pi.single i 1) (Pi.single j 1) hb2
    unfold pair at h1
    calc ((stepWithMirror b)ᵀ * E8 * stepWithMirror b) i j
        = (Pi.single i (1 : ℤ)) ⬝ᵥ (((stepWithMirror b)ᵀ * E8 * stepWithMirror b) *ᵥ Pi.single j 1) := by
            simp [Matrix.mulVec_single]
      _ = (stepWithMirror b *ᵥ Pi.single i 1) ⬝ᵥ (E8 *ᵥ (stepWithMirror b *ᵥ Pi.single j 1)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = E8 i j := by rw [h1]; simp [Matrix.mulVec_single]
  · intro b hb g; exact mean_sum_invariant_under_step b hb g
  · intro b hb; exact matOrder_spec b (all_ord_pos_rl b hb)
  · have solveB : ∀ (idx k ord n0 n1 n2 n3 n4 n5 n6 n7 : ℕ),
        bucketsP8[idx]? = some (k, ord) →
        (histOfPairs (slicePairs 0))[idx]?.getD 0 = n0 →
        (histOfPairs (slicePairs 1))[idx]?.getD 0 = n1 →
        (histOfPairs (slicePairs 2))[idx]?.getD 0 = n2 →
        (histOfPairs (slicePairs 3))[idx]?.getD 0 = n3 →
        (histOfPairs (slicePairs 4))[idx]?.getD 0 = n4 →
        (histOfPairs (slicePairs 5))[idx]?.getD 0 = n5 →
        (histOfPairs (slicePairs 6))[idx]?.getD 0 = n6 →
        (histOfPairs (slicePairs 7))[idx]?.getD 0 = n7 →
        countAbsFOrder k ord = n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 := by
      intro idx k ord n0 n1 n2 n3 n4 n5 n6 n7 hbk e0 e1 e2 e3 e4 e5 e6 e7
      unfold countAbsFOrder
      rw [countBucket_eq idx k ord hbk, slice_count_get 0 idx k ord hbk, slice_count_get 1 idx k ord hbk,
        slice_count_get 2 idx k ord hbk, slice_count_get 3 idx k ord hbk, slice_count_get 4 idx k ord hbk,
        slice_count_get 5 idx k ord hbk, slice_count_get 6 idx k ord hbk, slice_count_get 7 idx k ord hbk,
        e0, e1, e2, e3, e4, e5, e6, e7]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (solveB 0  1 30 8 7 8 7 8 7 8 7 rfl (by simp [h0_pairs]) (by simp [h1_pairs]) (by simp [h2_pairs]) (by simp [h3_pairs]) (by simp [h4_pairs]) (by simp [h5_pairs]) (by simp [h6_pairs]) (by simp [h7_pairs]))
    · exact (solveB 1  2 14 5 4 3 3 5 4 3 3 rfl (by simp [h0_pairs]) (by simp [h1_pairs]) (by simp [h2_pairs]) (by simp [h3_pairs]) (by simp [h4_pairs]) (by simp [h5_pairs]) (by simp [h6_pairs]) (by simp [h7_pairs]))
    · exact (solveB 2  2 18 4 4 3 4 4 4 3 4 rfl (by simp [h0_pairs]) (by simp [h1_pairs]) (by simp [h2_pairs]) (by simp [h3_pairs]) (by simp [h4_pairs]) (by simp [h5_pairs]) (by simp [h6_pairs]) (by simp [h7_pairs]))
    · exact (solveB 3  3  9 3 3 2 2 3 3 2 2 rfl (by simp [h0_pairs]) (by simp [h1_pairs]) (by simp [h2_pairs]) (by simp [h3_pairs]) (by simp [h4_pairs]) (by simp [h5_pairs]) (by simp [h6_pairs]) (by simp [h7_pairs]))
    · exact (solveB 4  3 12 3 2 2 3 3 2 2 3 rfl (by simp [h0_pairs]) (by simp [h1_pairs]) (by simp [h2_pairs]) (by simp [h3_pairs]) (by simp [h4_pairs]) (by simp [h5_pairs]) (by simp [h6_pairs]) (by simp [h7_pairs]))
    · exact (solveB 5  4  8 4 4 3 4 4 4 3 4 rfl (by simp [h0_pairs]) (by simp [h1_pairs]) (by simp [h2_pairs]) (by simp [h3_pairs]) (by simp [h4_pairs]) (by simp [h5_pairs]) (by simp [h6_pairs]) (by simp [h7_pairs]))
    · exact (solveB 6  5  5 1 2 1 2 1 2 1 2 rfl (by simp [h0_pairs]) (by simp [h1_pairs]) (by simp [h2_pairs]) (by simp [h3_pairs]) (by simp [h4_pairs]) (by simp [h5_pairs]) (by simp [h6_pairs]) (by simp [h7_pairs]))
    · exact (solveB 7  6  6 1 1 1 2 1 1 1 2 rfl (by simp [h0_pairs]) (by simp [h1_pairs]) (by simp [h2_pairs]) (by simp [h3_pairs]) (by simp [h4_pairs]) (by simp [h5_pairs]) (by simp [h6_pairs]) (by simp [h7_pairs]))
    · exact (solveB 8  0  6 0 0 4 1 0 0 4 1 rfl (by simp [h0_pairs]) (by simp [h1_pairs]) (by simp [h2_pairs]) (by simp [h3_pairs]) (by simp [h4_pairs]) (by simp [h5_pairs]) (by simp [h6_pairs]) (by simp [h7_pairs]))
    · exact (solveB 9  0 10 0 0 2 1 0 0 2 1 rfl (by simp [h0_pairs]) (by simp [h1_pairs]) (by simp [h2_pairs]) (by simp [h3_pairs]) (by simp [h4_pairs]) (by simp [h5_pairs]) (by simp [h6_pairs]) (by simp [h7_pairs]))
    · exact (solveB 10 0 12 1 3 0 1 1 3 0 1 rfl (by simp [h0_pairs]) (by simp [h1_pairs]) (by simp [h2_pairs]) (by simp [h3_pairs]) (by simp [h4_pairs]) (by simp [h5_pairs]) (by simp [h6_pairs]) (by simp [h7_pairs]))
    · exact (solveB 11 0 15 0 0 1 0 0 0 1 0 rfl (by simp [h0_pairs]) (by simp [h1_pairs]) (by simp [h2_pairs]) (by simp [h3_pairs]) (by simp [h4_pairs]) (by simp [h5_pairs]) (by simp [h6_pairs]) (by simp [h7_pairs]))

end Physics.Tick.OneMoreMirror
