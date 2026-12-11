import Mathlib
import Physics.Tick.TickIsThreeClocks

/-!
# A day of each tick is a shear along its link

**Records:** CRY-1058
**Shows:**
- `eichler_hyps`: `⟨n_j, n_j⟩ = 0`, `⟨vDay, n_j⟩ = 0`, and `⟨vDay, vDay⟩ = 30` for `j = 0..3`.
- `eichler_isometry`: `(Ej j)ᵀ * G12 * Ej j = G12` for `j = 0..3`.
- `T_pow_30_eq_eichler`: `T j ^ 30 = Ej j` for `j = 0..3` via explicit repeated squaring.
- `T30_on_roots`: for all `α ∈ rl` and `j : Fin 4`, `(T j ^ 30) *ᵥ embedE8 α = embedE8 α - pair α b • nVec j`.
- `T30_on_own_link`, `T30_on_other_link`: `(T j ^ 30) *ᵥ nVec j = nVec j` and for `k ≠ j`, `(T j ^ 30) *ᵥ nVec k = nVec k + embedE8 bPos + (15 : ℤ) • nVec j`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl` (`240` E8 roots), and `TickIsThreeClocks` (`c8`, `theta`, `b`).
- Split-basis `E12 = E8 + L` and outward ticks `T_j` (same definitions as `FourTicksOnTheRoots`, copied here so this file checks standalone).
- Outward order `DayOutFromHub.outOrder` only; the other `255` orientations are not proved here.
- General Eichler isometry lemma for arbitrary `n, v` (verified here for these 4 matrices).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TheDayIsAShear

set_option maxHeartbeats 1000000

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (theta c8 b)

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

def T (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := refl12 (beta j) * c8_12

/-- `bPos = -TickIsThreeClocks.b = (3, 6, 8, 15, 10, 6, 3, 1)` (`run 1842`'s `b_day`). -/
def bPos : Fin 8 → ℤ := -b

/-- `vDay = -bPos = TickIsThreeClocks.b` embedded in `E12`. -/
def vDay : Fin 12 → ℤ := embedE8 b

/-- Eichler shear matrix `E(n, v) x = x + ⟨x, n⟩ v - ⟨x, v⟩ n - hv2 ⟨x, n⟩ n`
where `hv2 = (1/2) ⟨v, v⟩` (`15` for `vDay`). -/
def eichler (n v : Fin 12 → ℤ) (hv2 : ℤ) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) + v i * (G12 *ᵥ n) j - n i * (G12 *ᵥ v) j - hv2 * n i * (G12 *ᵥ n) j

/-- Day shear `Ej j = E(n_{j+1}, -bPos) = E(n_{j+1}, b)`. -/
def Ej (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := eichler (nVec j) vDay 15

theorem eichler_hyps : ∀ j : Fin 4,
    pair12 (nVec j) (nVec j) = 0 ∧ pair12 vDay (nVec j) = 0 ∧ pair12 vDay vDay = 30 := by
  intro j
  fin_cases j <;> decide +kernel

theorem eichler_isometry : ∀ j : Fin 4, (Ej j)ᵀ * G12 * Ej j = G12 := by
  intro j
  fin_cases j <;> decide +kernel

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

theorem T_pow_30_eq_eichler : ∀ j : Fin 4, T j ^ 30 = Ej j := by
  intro j
  rw [show (30 : ℕ) = 15 + 15 from rfl, pow_add, T_pow_15_eq]
  fin_cases j <;> decide +kernel

theorem T30_on_roots : ∀ j : Fin 4, ∀ α ∈ rl,
    (T j ^ 30) *ᵥ embedE8 α = embedE8 α - pair α b • nVec j := by
  intro j
  rw [T_pow_30_eq_eichler j]
  have hall : (rl.all fun α =>
      decide (Ej j *ᵥ embedE8 α = embedE8 α - pair α b • nVec j)) = true := by
    fin_cases j <;> decide +kernel
  intro α hα
  exact of_decide_eq_true (List.all_eq_true.mp hall α hα)

theorem T30_on_own_link : ∀ j : Fin 4, (T j ^ 30) *ᵥ nVec j = nVec j := by
  intro j
  rw [T_pow_30_eq_eichler j]
  fin_cases j <;> decide +kernel

theorem T30_on_other_link : ∀ j k : Fin 4, j ≠ k →
    (T j ^ 30) *ᵥ nVec k = nVec k + embedE8 bPos + (15 : ℤ) • nVec j := by
  intro j k hjk
  rw [T_pow_30_eq_eichler j]
  fin_cases j <;> fin_cases k <;> simp at hjk <;> decide +kernel

private lemma Ej_on_bPos : ∀ j : Fin 4,
    Ej j *ᵥ embedE8 bPos = embedE8 bPos + (30 : ℤ) • nVec j := by
  intro j
  fin_cases j <;> decide +kernel

private lemma Ej_on_own_link : ∀ j : Fin 4, Ej j *ᵥ nVec j = nVec j := by
  intro j
  fin_cases j <;> decide +kernel

private lemma Ej_on_other_link : ∀ j k : Fin 4, j ≠ k →
    Ej j *ᵥ nVec k = nVec k + embedE8 bPos + (15 : ℤ) • nVec j := by
  intro j k hjk
  fin_cases j <;> fin_cases k <;> simp at hjk <;> decide +kernel

theorem eichler_pow_other_link (j k : Fin 4) (hjk : j ≠ k) (m : ℕ) :
    (Ej j ^ m) *ᵥ nVec k =
      nVec k + (m : ℤ) • embedE8 bPos + (15 * (m : ℤ) ^ 2) • nVec j := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [Ej_on_other_link j k hjk, Ej_on_bPos j, Ej_on_own_link j]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

theorem T_infinite_order (j : Fin 4) (m : ℕ) (hm : 0 < m) : (T j) ^ m ≠ 1 := by
  intro h1
  have h30 : (T j ^ 30) ^ m = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]
  rw [T_pow_30_eq_eichler j] at h30
  let k : Fin 4 := if j = 0 then 1 else 0
  have hjk : j ≠ k := by fin_cases j <;> decide
  have hv := congrArg (fun M => M *ᵥ nVec k) h30
  rw [Matrix.one_mulVec, eichler_pow_other_link j k hjk m] at hv
  have h0 := congrArg (fun v => v 0) hv
  have hn0 : nVec k 0 = 0 := by unfold nVec; exact if_neg (by omega)
  have hj0 : nVec j 0 = 0 := by unfold nVec; exact if_neg (by omega)
  have hb0 : embedE8 bPos 0 = 3 := by decide
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hn0, hj0, hb0] at h0
  omega

#print axioms eichler_hyps
#print axioms eichler_isometry
#print axioms T_pow_30_eq_eichler
#print axioms T30_on_roots
#print axioms T30_on_own_link
#print axioms T30_on_other_link
#print axioms eichler_pow_other_link
#print axioms T_infinite_order

end Physics.SpaceTime.TheDayIsAShear
