import Mathlib
import Physics.Tick.TickIsThreeClocks

/-!
# The half day is the mirror in `γ`

**Records:** CRY-1031
**Shows:**
- `W15_eq_sGamma`: `W15 = sGamma` and `W ^ 15 = sGamma`, where `sGamma v = v - ⟨v, γ⟩ γ` is the reflection in `γ = (-1, -2, -2, -3, -2, -2, -1, -1)`.
- `W15_invol_ne_one`: `W15 ≠ 1`, `W15 * W15 = 1`, and `W ^ 30 = 1`.
- `W_gamma_neg`: `W *ᵥ γ = -γ` and `sGamma *ᵥ γ = -γ`.
- `pair_gamma_mod2_eq_pair_b_mod2_all`: for EVERY `v : Fin 8 → ℤ`, `⟨v, γ⟩ % 2 = ⟨v, b⟩ % 2`.
- `pair_gamma_mod2_eq_f_all_roots`: for EVERY root `r ∈ rl`, `⟨r, γ⟩ % 2 = ⟨r, b⟩ % 2`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, and `TickIsThreeClocks` (`W`, `W15`, `b`).
- Outward order only (`DayOutFromHub.outOrder`); the other `255` orientations are not shown.
- The `248`-dimensional lifted mirror `w^^15 = n_γ` (computed in `run 1839`, `CRY-1004`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.HalfDayIsMirror

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks

/-- The clock-of-two root `γ = (-1, -2, -2, -3, -2, -2, -1, -1)` (`W γ = -γ`). -/
def gamma : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -1, -1]

/-- Integer vector `(b - γ) / 2 = (-1, -2, -3, -6, -4, -2, -1, 0)`. -/
def uMinus : Fin 8 → ℤ := ![-1, -2, -3, -6, -4, -2, -1, 0]

/-- Reflection matrix `s_γ` (`v ↦ v - ⟨v, γ⟩ γ`). -/
def sGamma : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - gamma i * (E8 *ᵥ gamma) j

theorem W15_eq_sGamma : W15 = sGamma ∧ W ^ 15 = sGamma := by
  have h : W15 = sGamma := by decide +kernel
  exact ⟨h, W_pow_15.trans h⟩

theorem W15_invol_ne_one : W15 ≠ 1 ∧ W15 * W15 = 1 ∧ W ^ 30 = 1 :=
  ⟨by decide +kernel, W15_sq, W_pow_30⟩

theorem W_gamma_neg : W *ᵥ gamma = -gamma ∧ sGamma *ᵥ gamma = -gamma :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem pair_gamma_mod2_eq_pair_b_mod2_all (v : Fin 8 → ℤ) :
    pair v gamma % 2 = pair v b % 2 := by
  have hdiff : E8 *ᵥ b - E8 *ᵥ gamma = (2 : ℤ) • (E8 *ᵥ uMinus) := by
    rw [← Matrix.mulVec_sub, show b - gamma = (2 : ℤ) • uMinus from by decide, Matrix.mulVec_smul]
  have hp := congrArg (dotProduct v) hdiff
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hp
  change pair v b - pair v gamma = 2 * pair v uMinus at hp
  omega

theorem pair_gamma_mod2_eq_f_all_roots (r : Fin 8 → ℤ) (_hr : r ∈ rl) :
    pair r gamma % 2 = pair r b % 2 :=
  pair_gamma_mod2_eq_pair_b_mod2_all r

#print axioms W15_eq_sGamma
#print axioms W15_invol_ne_one
#print axioms W_gamma_neg
#print axioms pair_gamma_mod2_eq_pair_b_mod2_all
#print axioms pair_gamma_mod2_eq_f_all_roots

end Physics.Tick.HalfDayIsMirror
