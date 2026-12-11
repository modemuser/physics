import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.HubLessTurn

/-!
# Conjugacy of the hub-less turn to the tick

**Records:** CRY-1040
**Shows:**
- `gMat_mul_gInvMat`, `gInvMat_mul_gMat`: `gMat * gInvMat = 1` and `gInvMat * gMat = 1` where `gInvMat = wordMat wordG.reverse`.
- `gMat_conj_W_eq_H`: `gMat * W = H * gMat` (hence `gMat * W * gInvMat = H`).
- `gMat_fixed_line`, `gMat_gamma_eq_neg_alpha2`: `gMat *ᵥ (-b) = omega4`, `gMat *ᵥ b = -omega4`, and `gMat *ᵥ γ = -alpha_2`.
- `H_pow_eq_conj_W_pow`: for every `k : ℕ`, `H ^ k = gMat * W ^ k * gInvMat` (hence `H` and `W` have the exact same order `30` and integer spectrum / cycle structure on the roots).
- `g66Mat_invol_and_b`: the `66`-reflection Weyl word `word66` obeys `g66Mat * g66Mat = 1` and `g66Mat *ᵥ b = omega4`.
**Does not show:**
- `TickIsThreeClocks` (`W`, `b`), `HubLessTurn` (`H`, `reflSimple`, `omega4`), the `40`-reflection word `wordG` from `sims/run1829/part4.py`, and the `66`-reflection word `word66` from `sims/run1825/results.json`.
- Lift of the `40`-reflection conjugator `g` to the `12 × 12` lattice `E12 = E8 + L` (`TH = G Mc G⁻¹` fixing `n₁..n₄` and `δ`, computed in `sims/run1829/part4.py`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.HubLessConjugateToTick

open Matrix Physics.E8.Storeys
open Physics.Tick.TickIsThreeClocks (W b)
open Physics.Tick.HubLessTurn (H reflSimple omega4)

/-- Matrix product `reflSimple w[0] * reflSimple w[1] * ...` along a list of `0`-based node indices. -/
def wordMat (wd : List (Fin 8)) : Matrix (Fin 8) (Fin 8) ℤ :=
  wd.foldl (fun M k => M * reflSimple k) 1

/-- Explicit `40`-reflection Weyl word (`0`-based) from `sims/run1829/part4.py`. -/
def wordG : List (Fin 8) :=
  [3, 4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6,
   7, 4, 3, 2, 1, 3, 4, 5, 6, 2, 3, 4, 5, 3, 4, 3, 0, 2, 1, 0]

def gMat : Matrix (Fin 8) (Fin 8) ℤ := wordMat wordG
def gInvMat : Matrix (Fin 8) (Fin 8) ℤ := wordMat wordG.reverse

private def gamma : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -1, -1]
private def alpha2 : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 0, 0, 0]

theorem wordG_length : wordG.length = 40 := by decide

theorem gMat_mul_gInvMat : gMat * gInvMat = 1 := by decide +kernel
theorem gInvMat_mul_gMat : gInvMat * gMat = 1 := by decide +kernel

theorem gMat_conj_W_eq_H : gMat * W = H * gMat := by decide +kernel

theorem H_eq_gMat_W_gInvMat : H = gMat * W * gInvMat := by
  calc H = H * 1 := (Matrix.mul_one H).symm
    _ = H * (gMat * gInvMat) := by rw [gMat_mul_gInvMat]
    _ = (H * gMat) * gInvMat := by rw [Matrix.mul_assoc]
    _ = (gMat * W) * gInvMat := by rw [gMat_conj_W_eq_H]

theorem gMat_fixed_line :
    gMat *ᵥ (-b) = omega4 ∧ gMat *ᵥ b = -omega4 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

theorem gMat_gamma_eq_neg_alpha2 :
    gMat *ᵥ gamma = -alpha2 := by
  decide +kernel

theorem H_pow_eq_conj_W_pow (k : ℕ) : H ^ k = gMat * W ^ k * gInvMat := by
  induction k with
  | zero =>
    simp [gMat_mul_gInvMat]
  | succ n ih =>
    calc H ^ (n + 1) = H ^ n * H := pow_succ H n
      _ = (gMat * W ^ n * gInvMat) * (gMat * W * gInvMat) := by rw [ih, ← H_eq_gMat_W_gInvMat]
      _ = gMat * W ^ n * (gInvMat * gMat) * W * gInvMat := by simp only [Matrix.mul_assoc]
      _ = gMat * (W ^ n * W) * gInvMat := by simp [gInvMat_mul_gMat, Matrix.mul_assoc]
      _ = gMat * W ^ (n + 1) * gInvMat := by rw [← pow_succ]

/-- Explicit `66`-reflection Weyl involution (`0`-based) from `sims/run1825/results.json` (`CRY-971`). -/
def word66 : List (Fin 8) :=
  [3, 1, 2, 0, 3, 4, 3, 1, 2, 0, 3, 4, 5, 4, 3, 1, 2, 0, 3, 2, 4, 5,
   6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 6, 7, 6, 5, 4, 3, 1, 2,
   0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 7, 6, 5, 4, 3]

def g66Mat : Matrix (Fin 8) (Fin 8) ℤ := wordMat word66

theorem g66Mat_invol_and_b :
    word66.length = 66 ∧ g66Mat * g66Mat = 1 ∧ g66Mat *ᵥ b = omega4 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel⟩

#print axioms wordG_length
#print axioms gMat_mul_gInvMat
#print axioms gInvMat_mul_gMat
#print axioms gMat_conj_W_eq_H
#print axioms H_eq_gMat_W_gInvMat
#print axioms gMat_fixed_line
#print axioms gMat_gamma_eq_neg_alpha2
#print axioms H_pow_eq_conj_W_pow
#print axioms g66Mat_invol_and_b

end Physics.Particles.HubLessConjugateToTick
