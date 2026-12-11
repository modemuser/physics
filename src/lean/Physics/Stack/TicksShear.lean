import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# The tick's shear

**Records:** CRY-1239
**Shows:**
- `T_pow_30_eq_eichler`, `T_eq_Etick_mul_W12`: `T j ^ 30 = Ej j = E(n_j, -bPos)` and `T j = Etick j * W12 = E(n_j, -theta) * diag(W, I_4)` for all `j : Fin 4`.
- `Xday_cubed`, `day_shear_eq`: `Xday j ^ 3 = 0` and `(2 : ℤ) • Ej j = 2 • 1 + 2 • Xday j + Xday j ^ 2` (equivalently `EjQ j = 1 + XdayQ j + XdayQ j ^ 2 / 2` in `EjQ_expansion`).
- `Xtick_cubed`, `tick_shear_eq`, `EtickQ_expansion`: `Xtick j ^ 3 = 0` and `EtickQ j = 1 + XtickQ j + XtickQ j ^ 2 / 2`.
- `Xday_on_E8`, `Xtick_on_E8`: for every `v : Fin 8 → ℤ`, `Xday j *ᵥ embedE8 v = pair v (-b) • nVec j` and `Xtick j *ᵥ embedE8 (W *ᵥ v) = pair (W *ᵥ v) theta • nVec j`.
- `Xday_sq_universal`, `Xtick_sq_universal`, `Xday_sq_eq_15_Xtick_sq`: for every `x : Fin 12 → ℤ`, `(Xday j ^ 2) *ᵥ x = (-30 * pair12 x (nVec j)) • nVec j` and `(Xtick j ^ 2) *ᵥ x = (-2 * pair12 x (nVec j)) • nVec j`, so `(Xday j) ^ 2 = 15 • (Xtick j) ^ 2` and both vanish on `embedE8 v` (independent of the E8 label).
**Does not show:**
- `E8Storeys.E8`, `Roof.pair`, `ThreeAndFamilies.rl`, `TickIsThreeClocks.W`, `c8`, `theta`, `b`.
- Split-basis `E12 = E8 + L` with Gram `G12 = diag(E8, 1 - J_4)` and outward ticks `T j` (copied from `earlier stage/TheDayIsAShear.lean`).
- That the quadratic term `X^2 / 2` acts as a dynamical gravitational source on link modes.
- Outward order only; other reflection orderings are not checked here.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TicksShear

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Tick.TickIsThreeClocks (W theta c8 b)

set_option maxHeartbeats 4000000

def G12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then E8 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if j.1 < 8 then 0 else if i = j then 0 else -1

def pair12 (u v : Fin 12 → ℤ) : ℤ := u ⬝ᵥ (G12 *ᵥ v)

def embedE8 (v : Fin 8 → ℤ) : Fin 12 → ℤ :=
  fun i => if hi : i.1 < 8 then v ⟨i.1, hi⟩ else 0

def nVec (j : Fin 4) : Fin 12 → ℤ :=
  fun i => if i.1 = 8 + j.1 then 1 else 0

def theta12 : Fin 12 → ℤ := embedE8 theta
def beta (j : Fin 4) : Fin 12 → ℤ := -nVec j - theta12

def refl12 (r : Fin 12 → ℤ) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - r i * (G12 *ᵥ r) j

def c8_12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then c8 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if i = j then 1 else 0

def W12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then W ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if i = j then 1 else 0

def T (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := refl12 (beta j) * c8_12

def vDay : Fin 12 → ℤ := embedE8 b
def vTick : Fin 12 → ℤ := -theta12

/-- Eichler shear `E(n, v) x = x + ⟨x, n⟩ v - ⟨x, v⟩ n - hv2 ⟨x, n⟩ n`. -/
def eichler (n v : Fin 12 → ℤ) (hv2 : ℤ) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) + v i * (G12 *ᵥ n) j - n i * (G12 *ᵥ v) j - hv2 * n i * (G12 *ᵥ n) j

/-- First-order shear generator `X(n, v) x = ⟨x, n⟩ v - ⟨x, v⟩ n`. -/
def Xgen (n v : Fin 12 → ℤ) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j => v i * (G12 *ᵥ n) j - n i * (G12 *ᵥ v) j

def Ej (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := eichler (nVec j) vDay 15
def Xday (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := Xgen (nVec j) vDay

def Etick (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := eichler (nVec j) vTick 1
def Xtick (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := Xgen (nVec j) vTick

private def T2 (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := T j * T j
private def T4 (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := T2 j * T2 j
private def T8 (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := T4 j * T4 j
private def T3 (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := T2 j * T j
private def T7 (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := T4 j * T3 j
private def T15 (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := T8 j * T7 j

private lemma T_pow_15_eq (j : Fin 4) : T j ^ 15 = T15 j := by
  have h2 : T j ^ 2 = T2 j := by rw [pow_two]; rfl
  have h4 : T j ^ 4 = T4 j := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, h2]; rfl
  have h8 : T j ^ 8 = T8 j := by rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add, h4]; rfl
  have h3 : T j ^ 3 = T3 j := by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, h2]; rfl
  have h7 : T j ^ 7 = T7 j := by rw [show (7 : ℕ) = 4 + 3 from rfl, pow_add, h4, h3]; rfl
  rw [show (15 : ℕ) = 8 + 7 from rfl, pow_add, h8, h7]; rfl

theorem T_pow_30_eq_eichler (j : Fin 4) : T j ^ 30 = Ej j := by
  rw [show (30 : ℕ) = 15 + 15 from rfl, pow_add, T_pow_15_eq]
  fin_cases j <;> decide +kernel

theorem T_eq_Etick_mul_W12 (j : Fin 4) : T j = Etick j * W12 := by
  fin_cases j <;> decide +kernel

theorem Xday_cubed (j : Fin 4) : Xday j ^ 3 = 0 := by
  fin_cases j <;> decide +kernel

theorem Xtick_cubed (j : Fin 4) : Xtick j ^ 3 = 0 := by
  fin_cases j <;> decide +kernel

theorem day_shear_eq (j : Fin 4) :
    (2 : ℤ) • Ej j = (2 : ℤ) • 1 + (2 : ℤ) • Xday j + Xday j ^ 2 := by
  fin_cases j <;> decide +kernel

theorem tick_shear_eq (j : Fin 4) :
    (2 : ℤ) • Etick j = (2 : ℤ) • 1 + (2 : ℤ) • Xtick j + Xtick j ^ 2 := by
  fin_cases j <;> decide +kernel

private lemma cast_rat_mul (A B : Matrix (Fin 12) (Fin 12) ℤ) :
    (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast := by
  ext i k; simp [Matrix.mul_apply, Matrix.map_apply]

theorem EjQ_expansion (j : Fin 4) :
    let EjQ := (Ej j).map (Int.cast : ℤ → ℚ)
    let XQ := (Xday j).map (Int.cast : ℤ → ℚ)
    EjQ = 1 + XQ + ((1 : ℚ) / 2) • (XQ ^ 2) := by
  intro EjQ XQ
  have hz := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) (day_shear_eq j)
  have hpow : (Xday j ^ 2).map (Int.cast : ℤ → ℚ) = XQ ^ 2 := by
    rw [pow_two, pow_two, cast_rat_mul]
  ext i k
  have hik := congrArg (fun M => M i k) hz
  have hpk := congrArg (fun M => M i k) hpow
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hik hpk ⊢
  rw [hpk] at hik
  dsimp [EjQ, XQ] at hik ⊢
  by_cases hik2 : i = k <;> simp [hik2] at hik ⊢ <;> linarith

theorem EtickQ_expansion (j : Fin 4) :
    let EtQ := (Etick j).map (Int.cast : ℤ → ℚ)
    let XQ := (Xtick j).map (Int.cast : ℤ → ℚ)
    EtQ = 1 + XQ + ((1 : ℚ) / 2) • (XQ ^ 2) := by
  intro EtQ XQ
  have hz := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) (tick_shear_eq j)
  have hpow : (Xtick j ^ 2).map (Int.cast : ℤ → ℚ) = XQ ^ 2 := by
    rw [pow_two, pow_two, cast_rat_mul]
  ext i k
  have hik := congrArg (fun M => M i k) hz
  have hpk := congrArg (fun M => M i k) hpow
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hik hpk ⊢
  rw [hpk] at hik
  dsimp [EtQ, XQ] at hik ⊢
  by_cases hik2 : i = k <;> simp [hik2] at hik ⊢ <;> linarith

private lemma Xgen_on_E8 (j : Fin 4) (u v : Fin 8 → ℤ) :
    Xgen (nVec j) (embedE8 u) *ᵥ embedE8 v = pair v (-u) • nVec j := by
  have hG_orth : ∀ k : Fin 8, (G12 *ᵥ nVec j) ⟨k.1, by omega⟩ = 0 := by
    intro k; fin_cases j <;> fin_cases k <;> decide +kernel
  ext i
  change ∑ k : Fin 12, (embedE8 u i * (G12 *ᵥ nVec j) k - nVec j i * (G12 *ᵥ embedE8 u) k) * embedE8 v k =
    pair v (-u) * nVec j i
  have hsum1 : ∑ k : Fin 12, (embedE8 u i * (G12 *ᵥ nVec j) k) * embedE8 v k = 0 := by
    apply Finset.sum_eq_zero; intro k _
    by_cases hk : k.1 < 8
    · have hk' : k = ⟨(⟨k.1, hk⟩ : Fin 8).1, by omega⟩ := by ext; rfl
      rw [hk', hG_orth ⟨k.1, hk⟩]; ring
    · simp [embedE8, hk]
  have hsum2 : ∑ k : Fin 12, (nVec j i * (G12 *ᵥ embedE8 u) k) * embedE8 v k =
      nVec j i * (∑ k : Fin 8, v k * (E8 *ᵥ u) k) := by
    have hsplit : ∑ k : Fin 12, (nVec j i * (G12 *ᵥ embedE8 u) k) * embedE8 v k =
        ∑ k : Fin 8, (nVec j i * (G12 *ᵥ embedE8 u) ⟨k.1, by omega⟩) * v k := by
      rw [Fin.sum_univ_add (a := 8) (b := 4)]
      have hz2 : ∑ k : Fin 4,
          (nVec j i * (G12 *ᵥ embedE8 u) (Fin.natAdd 8 k)) * embedE8 v (Fin.natAdd 8 k) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        have h0 : embedE8 v (Fin.natAdd 8 k) = 0 := by
          dsimp [embedE8, Fin.natAdd]
          split_ifs with h <;> [omega; rfl]
        rw [h0, mul_zero]
      rw [hz2, add_zero]
      apply Finset.sum_congr rfl; intro k _
      have hcast : Fin.castAdd 4 k = ⟨k.1, by omega⟩ := rfl
      rw [hcast]
      dsimp [embedE8]
      simp [k.isLt]
    rw [hsplit, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    have hGu : (G12 *ᵥ embedE8 u) ⟨k.1, by omega⟩ = (E8 *ᵥ u) k := by
      change ∑ m : Fin 12, G12 ⟨k.1, by omega⟩ m * embedE8 u m = ∑ m : Fin 8, E8 k m * u m
      rw [Fin.sum_univ_add (a := 8) (b := 4)]
      have hz : ∑ m : Fin 4, G12 ⟨k.1, by omega⟩ (Fin.natAdd 8 m) * embedE8 u (Fin.natAdd 8 m) = 0 := by
        apply Finset.sum_eq_zero; intro m _
        have h0 : embedE8 u (Fin.natAdd 8 m) = 0 := by
          dsimp [embedE8, Fin.natAdd]
          split_ifs with h <;> [omega; rfl]
        rw [h0, mul_zero]
      rw [hz, add_zero]
      apply Finset.sum_congr rfl; intro m _
      simp [G12, embedE8, Fin.castAdd, k.isLt, m.isLt]
    rw [hGu]; ring
  have h12 : ∑ k : Fin 12, (embedE8 u i * (G12 *ᵥ nVec j) k - nVec j i * (G12 *ᵥ embedE8 u) k) * embedE8 v k =
      (∑ k : Fin 12, (embedE8 u i * (G12 *ᵥ nVec j) k) * embedE8 v k) -
      (∑ k : Fin 12, (nVec j i * (G12 *ᵥ embedE8 u) k) * embedE8 v k) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [h12, hsum1, hsum2, zero_sub]
  simp only [pair, dotProduct, Matrix.mulVec_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

private lemma embedE8_neg (u : Fin 8 → ℤ) : embedE8 (-u) = -embedE8 u := by
  ext i; dsimp [embedE8]; split_ifs <;> simp

theorem Xday_on_E8 (j : Fin 4) (v : Fin 8 → ℤ) :
    Xday j *ᵥ embedE8 v = pair v (-b) • nVec j :=
  Xgen_on_E8 j b v

theorem Xtick_on_E8 (j : Fin 4) (v : Fin 8 → ℤ) :
    Xtick j *ᵥ embedE8 (W *ᵥ v) = pair (W *ᵥ v) theta • nVec j := by
  have h := Xgen_on_E8 j (-theta) (W *ᵥ v)
  rw [embedE8_neg, show (-embedE8 theta : Fin 12 → ℤ) = vTick from rfl] at h
  simpa [Xtick, neg_neg] using h

def nForm (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i k => nVec j i * (G12 *ᵥ nVec j) k

theorem Xday_sq_eq_matrix (j : Fin 4) : Xday j ^ 2 = (-30 : ℤ) • nForm j := by
  fin_cases j <;> decide +kernel

theorem Xtick_sq_eq_matrix (j : Fin 4) : Xtick j ^ 2 = (-2 : ℤ) • nForm j := by
  fin_cases j <;> decide +kernel

theorem Xday_sq_eq_15_Xtick_sq (j : Fin 4) : Xday j ^ 2 = (15 : ℤ) • (Xtick j ^ 2) := by
  rw [Xday_sq_eq_matrix j, Xtick_sq_eq_matrix j, smul_smul]; norm_num

private lemma nForm_mulVec (j : Fin 4) (x : Fin 12 → ℤ) :
    nForm j *ᵥ x = pair12 x (nVec j) • nVec j := by
  ext i
  change ∑ k : Fin 12, (nVec j i * (G12 *ᵥ nVec j) k) * x k =
    (∑ k : Fin 12, x k * (G12 *ᵥ nVec j) k) * nVec j i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem Xday_sq_universal (j : Fin 4) (x : Fin 12 → ℤ) :
    (Xday j ^ 2) *ᵥ x = (-30 * pair12 x (nVec j)) • nVec j := by
  rw [Xday_sq_eq_matrix j, Matrix.smul_mulVec, nForm_mulVec, smul_smul]

theorem Xtick_sq_universal (j : Fin 4) (x : Fin 12 → ℤ) :
    (Xtick j ^ 2) *ᵥ x = (-2 * pair12 x (nVec j)) • nVec j := by
  rw [Xtick_sq_eq_matrix j, Matrix.smul_mulVec, nForm_mulVec, smul_smul]

end Physics.Stack.TicksShear

#print axioms Physics.Stack.TicksShear.T_pow_30_eq_eichler
#print axioms Physics.Stack.TicksShear.T_eq_Etick_mul_W12
#print axioms Physics.Stack.TicksShear.Xday_cubed
#print axioms Physics.Stack.TicksShear.Xtick_cubed
#print axioms Physics.Stack.TicksShear.day_shear_eq
#print axioms Physics.Stack.TicksShear.tick_shear_eq
#print axioms Physics.Stack.TicksShear.EjQ_expansion
#print axioms Physics.Stack.TicksShear.EtickQ_expansion
#print axioms Physics.Stack.TicksShear.Xday_on_E8
#print axioms Physics.Stack.TicksShear.Xtick_on_E8
#print axioms Physics.Stack.TicksShear.Xday_sq_eq_15_Xtick_sq
#print axioms Physics.Stack.TicksShear.Xday_sq_universal
#print axioms Physics.Stack.TicksShear.Xtick_sq_universal
