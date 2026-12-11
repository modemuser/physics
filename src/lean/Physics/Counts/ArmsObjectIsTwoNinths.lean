import Mathlib
import Physics.Tick.TickIsThreeClocks

/-!
# The arm's object is two ninths

**Records:** CRY-1240
**Shows:**
- `eps5 sub theta norm all`: for every `n ∈ {9, 10, 11, 12, 13, 14, 15, 16}`, `pairQ (cartanMat n) (eps5Q n - thetaQ n) (eps5Q n - thetaQ n) = (14 - (n : ℚ)) / ((n : ℚ) - 3)`.
- `eps5_sub_theta_values`: explicit values `5/6`, `4/7`, `3/8`, `2/9`, `1/10`, `0`, `-1/12`, `-2/13` at `n = 9..16`, and negativity for `n = 15, 16`.
- `norm formula decomp`: `30 - (n - 8) * (n - 9) = (14 - n) * (n - 3)` for all `n : ℚ`, recording the `E8` hub coweight (`|ω_4|^2 = 30`) plus `n - 8` null-link Gram (`-k(k-1)`).
**Does not show:**
- `TickIsThreeClocks.theta` (`(2, 3, 4, 6, 5, 4, 3, 2)` in Bourbaki coordinates).
- Explicit Cartan matrices `cartanMat n` (`n = 9..16`) and arm vectors `eps5Q n` (`eps_5` in `earlier stage/TheArmsRing.lean`, index `4 : Fin (n - 3)`).
- That `2/9` is the charged-lepton Koide phase or why `n = 12` is selected over `n = 13`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.ArmsObjectIsTwoNinths

open Matrix
open Physics.Tick.TickIsThreeClocks (theta)

set_option maxHeartbeats 4000000

def cartanMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    let a := i.1 + 1
    let b := j.1 + 1
    if a = b then 2
    else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨
            (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
            (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
            (4 ≤ a ∧ a + 1 = b) ∨ (4 ≤ b ∧ b + 1 = a) then -1
    else 0

def pairZ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, u i * C i j * v j

def pairQ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, u i * (C i j : ℚ) * v j

def thetaN (n : ℕ) (i : Fin n) : ℤ :=
  if h : i.1 < 8 then theta ⟨i.1, h⟩ else 0

def thetaQ (n : ℕ) (i : Fin n) : ℚ := (thetaN n i : ℚ)

/-- `(n - 3) • eps_5` in `ℤ^n` (corresponding to `epsScaledZ n ⟨4, ...⟩` of `TheArmsRing`). -/
def eps5ScaledZ (n : ℕ) (i : Fin n) : ℤ :=
  if i.1 < 4 then 0
  else if i.1 < 8 then (i.1 - 3 : ℤ)
  else (i.1 - 3 : ℤ) - (n - 3 : ℤ)

def eps5Q (n : ℕ) (i : Fin n) : ℚ := (eps5ScaledZ n i : ℚ) / (n - 3 : ℚ)

def diff5Z (n : ℕ) (i : Fin n) : ℤ :=
  eps5ScaledZ n i - (n - 3 : ℤ) * thetaN n i

private lemma diff5_pairQ_eq {n : ℕ} (hn : (n - 3 : ℚ) ≠ 0) :
    pairQ (cartanMat n) (eps5Q n - thetaQ n) (eps5Q n - thetaQ n) =
      (pairZ (cartanMat n) (diff5Z n) (diff5Z n) : ℚ) / ((n - 3 : ℚ) * (n - 3 : ℚ)) := by
  unfold pairQ pairZ eps5Q thetaQ diff5Z
  have hvec : ∀ i : Fin n, (eps5ScaledZ n i : ℚ) / (↑n - 3) - ↑(thetaN n i) =
      ((eps5ScaledZ n i : ℚ) - (↑n - 3) * ↑(thetaN n i)) / (↑n - 3) := by
    intro i; field_simp
  have hterm : ∀ i j : Fin n,
      ((eps5ScaledZ n i : ℚ) / (↑n - 3) - ↑(thetaN n i)) * (cartanMat n i j : ℚ) *
        ((eps5ScaledZ n j : ℚ) / (↑n - 3) - ↑(thetaN n j)) =
      (((eps5ScaledZ n i : ℚ) - (↑n - 3) * ↑(thetaN n i)) * (cartanMat n i j : ℚ) *
        ((eps5ScaledZ n j : ℚ) - (↑n - 3) * ↑(thetaN n j))) / ((↑n - 3) * (↑n - 3)) := by
    intro i j
    rw [hvec i, hvec j]
    field_simp
  simp_rw [Pi.sub_apply]
  simp_rw [hterm, ← Finset.sum_div]
  push_cast
  rfl

private lemma diff5_Z_9  : pairZ (cartanMat 9)  (diff5Z 9)  (diff5Z 9)  = 30 := by decide +kernel
private lemma diff5_Z_10 : pairZ (cartanMat 10) (diff5Z 10) (diff5Z 10) = 28 := by decide +kernel
private lemma diff5_Z_11 : pairZ (cartanMat 11) (diff5Z 11) (diff5Z 11) = 24 := by decide +kernel
private lemma diff5_Z_12 : pairZ (cartanMat 12) (diff5Z 12) (diff5Z 12) = 18 := by decide +kernel
private lemma diff5_Z_13 : pairZ (cartanMat 13) (diff5Z 13) (diff5Z 13) = 10 := by decide +kernel
private lemma diff5_Z_14 : pairZ (cartanMat 14) (diff5Z 14) (diff5Z 14) = 0 := by decide +kernel
private lemma diff5_Z_15 : pairZ (cartanMat 15) (diff5Z 15) (diff5Z 15) = -12 := by decide +kernel
private lemma diff5_Z_16 : pairZ (cartanMat 16) (diff5Z 16) (diff5Z 16) = -26 := by decide +kernel

theorem eps5_sub_theta_values :
    pairQ (cartanMat 9)  (eps5Q 9  - thetaQ 9)  (eps5Q 9  - thetaQ 9)  = 5 / 6 ∧
    pairQ (cartanMat 10) (eps5Q 10 - thetaQ 10) (eps5Q 10 - thetaQ 10) = 4 / 7 ∧
    pairQ (cartanMat 11) (eps5Q 11 - thetaQ 11) (eps5Q 11 - thetaQ 11) = 3 / 8 ∧
    pairQ (cartanMat 12) (eps5Q 12 - thetaQ 12) (eps5Q 12 - thetaQ 12) = 2 / 9 ∧
    pairQ (cartanMat 13) (eps5Q 13 - thetaQ 13) (eps5Q 13 - thetaQ 13) = 1 / 10 ∧
    pairQ (cartanMat 14) (eps5Q 14 - thetaQ 14) (eps5Q 14 - thetaQ 14) = 0 ∧
    pairQ (cartanMat 15) (eps5Q 15 - thetaQ 15) (eps5Q 15 - thetaQ 15) = -1 / 12 ∧
    pairQ (cartanMat 16) (eps5Q 16 - thetaQ 16) (eps5Q 16 - thetaQ 16) = -2 / 13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [diff5_pairQ_eq (by norm_num), diff5_Z_9]; norm_num
  · rw [diff5_pairQ_eq (by norm_num), diff5_Z_10]; norm_num
  · rw [diff5_pairQ_eq (by norm_num), diff5_Z_11]; norm_num
  · rw [diff5_pairQ_eq (by norm_num), diff5_Z_12]; norm_num
  · rw [diff5_pairQ_eq (by norm_num), diff5_Z_13]; norm_num
  · rw [diff5_pairQ_eq (by norm_num), diff5_Z_14]; norm_num
  · rw [diff5_pairQ_eq (by norm_num), diff5_Z_15]; norm_num
  · rw [diff5_pairQ_eq (by norm_num), diff5_Z_16]; norm_num

theorem eps5_sub_theta_norm_all :
    pairQ (cartanMat 9)  (eps5Q 9  - thetaQ 9)  (eps5Q 9  - thetaQ 9)  = (14 - 9 : ℚ) / (9 - 3) ∧
    pairQ (cartanMat 10) (eps5Q 10 - thetaQ 10) (eps5Q 10 - thetaQ 10) = (14 - 10 : ℚ) / (10 - 3) ∧
    pairQ (cartanMat 11) (eps5Q 11 - thetaQ 11) (eps5Q 11 - thetaQ 11) = (14 - 11 : ℚ) / (11 - 3) ∧
    pairQ (cartanMat 12) (eps5Q 12 - thetaQ 12) (eps5Q 12 - thetaQ 12) = (14 - 12 : ℚ) / (12 - 3) ∧
    pairQ (cartanMat 13) (eps5Q 13 - thetaQ 13) (eps5Q 13 - thetaQ 13) = (14 - 13 : ℚ) / (13 - 3) ∧
    pairQ (cartanMat 14) (eps5Q 14 - thetaQ 14) (eps5Q 14 - thetaQ 14) = (14 - 14 : ℚ) / (14 - 3) ∧
    pairQ (cartanMat 15) (eps5Q 15 - thetaQ 15) (eps5Q 15 - thetaQ 15) = (14 - 15 : ℚ) / (15 - 3) ∧
    pairQ (cartanMat 16) (eps5Q 16 - thetaQ 16) (eps5Q 16 - thetaQ 16) = (14 - 16 : ℚ) / (16 - 3) := by
  rcases eps5_sub_theta_values with ⟨h9, h10, h11, h12, h13, h14, h15, h16⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> [rw [h9]; rw [h10]; rw [h11]; rw [h12]; rw [h13]; rw [h14]; rw [h15]; rw [h16]] <;> norm_num

theorem norm_formula_decomp (n : ℚ) :
    30 - (n - 8) * (n - 9) = (14 - n) * (n - 3) := by
  ring

end Physics.Counts.ArmsObjectIsTwoNinths

#print axioms Physics.Counts.ArmsObjectIsTwoNinths.eps5_sub_theta_values
#print axioms Physics.Counts.ArmsObjectIsTwoNinths.eps5_sub_theta_norm_all
#print axioms Physics.Counts.ArmsObjectIsTwoNinths.norm_formula_decomp
