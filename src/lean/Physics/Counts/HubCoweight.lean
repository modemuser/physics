import Mathlib
import Physics.Tick.DayOutFromHub

/-!
# The `2/9` of the hub coweight

**Records:** CRY-1018, CRY-1037
**Shows:**
- Shown (exact integer/rational arithmetic & `field_simp; ring`; no `sorry`, no `axiom`, no `native_decide`).**
- `e8_hub_coweight_eq`: `E8 *ᵥ omega4 = e4`, `E8 *ᵥ rhoE8 = 1`, `9 • omega4 = 2 • rhoE8 - twoRhoL`, `pair omega4 omega4 = 30`, `pair rhoE8 omega4 = 135`, and `(30 : ℚ) / 135 = 2 / 9`.
- `e6_e7_hub_coweight_eq`: `7 • omegaE6 = 2 • rhoE6 - twoRhoLE6` (`⟨ω,ω⟩ = 6`, `⟨ρ,ω⟩ = 21`, ratio `2/7`), and `8 • omegaE7 = twoRhoE7 - twoRhoLE7` (`⟨ω,ω⟩ = 12`, `⟨ρ,ω⟩ = 48`, ratio `1/4`).
- `T_pqr_hub_identity`: pure rational algebra for `H = p*q*r / D` (`D = p*q + q*r + r*p - p*q*r`) with `let`-bound `om2 := H` and `rhoOm := H*(p+q+r-1)/2`: `H * (2 - ∑(p-1)/p) = 1` and `om2 / rhoOm = 2 / (p + q + r - 1)`.
**Does not show:**
- `E8Storeys.E8` Cartan matrix and Bourbaki node numbering; `E6`, `E7` Cartan matrices; rational parameters `p, q, r : ℚ` in `T_pqr_hub_identity`.
- Lean verification that `twoRhoL`, `twoRhoLE6`, `twoRhoLE7` equal `2 ρ_L` of the hubless subdiagrams `L` (this and Cartan-hypothesis proofs for `E₆, E₇, E₈` are done in `TpqrHubIdentity`).
- Derivation of `⟨ω_h, ω_h⟩ = H` and `⟨ρ, ω_h⟩ = H*(p+q+r-1)/2` from a `T_{p,q,r}` Cartan matrix for arbitrary `p, q, r` (`om2` and `rhoOm` are `let`-bound definitions inside `T_pqr_hub_identity`).
- Derivation of Koide's phase `δ = 2/9` from `ω_4` (`CRY-974`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.HubCoweight

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)

/-- Hub coweight `ω_4` (fourth column of `E8⁻¹`) in simple-root coordinates. -/
def omega4 : Fin 8 → ℤ := ![10, 15, 20, 30, 24, 18, 12, 6]

/-- E8 Weyl vector `ρ` (`E8 *ᵥ rhoE8 = ![1,1,1,1,1,1,1,1]`) in simple-root coordinates. -/
def rhoE8 : Fin 8 → ℤ := ![46, 68, 91, 135, 110, 84, 57, 29]

/-- Twice the Weyl vector `2 ρ_L` of `L = A₁ × A₂ × A₄` (`E8` minus hub node `4`). -/
def twoRhoL : Fin 8 → ℤ := ![2, 1, 2, 0, 4, 6, 6, 4]

/-- Exact E8 `2/9` identity (`9 ω_4 = 2(ρ - ρ_L)`), `‖ω_4‖² = 30`, `⟨ρ, ω_4⟩ = 135`. -/
theorem e8_hub_coweight_eq :
    E8 *ᵥ omega4 = ![0, 0, 0, 1, 0, 0, 0, 0] ∧
    E8 *ᵥ rhoE8 = ![1, 1, 1, 1, 1, 1, 1, 1] ∧
    (9 : ℤ) • omega4 = (2 : ℤ) • rhoE8 - twoRhoL ∧
    pair omega4 omega4 = 30 ∧
    pair rhoE8 omega4 = 135 ∧
    ((30 : ℚ) / 135 = 2 / 9) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by norm_num⟩

/-- `E₆` (`6 × 6`) Cartan matrix (Bourbaki node order; hub = node `4`, index `3`). -/
def E6C : Matrix (Fin 6) (Fin 6) ℤ :=
  !![ 2,  0, -1,  0,  0,  0;
      0,  2,  0, -1,  0,  0;
     -1,  0,  2, -1,  0,  0;
      0, -1, -1,  2, -1,  0;
      0,  0,  0, -1,  2, -1;
      0,  0,  0,  0, -1,  2]

/-- `E₇` (`7 × 7`) Cartan matrix (Bourbaki node order; hub = node `4`, index `3`). -/
def E7C : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 2,  0, -1,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0;
      0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0, -1,  2]

def omegaE6 : Fin 6 → ℤ := ![2, 3, 4, 6, 4, 2]
def rhoE6 : Fin 6 → ℤ := ![8, 11, 15, 21, 15, 8]
def twoRhoLE6 : Fin 6 → ℤ := ![2, 1, 2, 0, 2, 2]

def omegaE7 : Fin 7 → ℤ := ![4, 6, 8, 12, 9, 6, 3]
def twoRhoE7 : Fin 7 → ℤ := ![34, 49, 66, 96, 75, 52, 27]
def twoRhoLE7 : Fin 7 → ℤ := ![2, 1, 2, 0, 3, 4, 3]

/-- Exact `E₆` (`2/7`) and `E₇` (`1/4`) hub coweight identities. -/
theorem e6_e7_hub_coweight_eq :
    E6C *ᵥ omegaE6 = ![0, 0, 0, 1, 0, 0] ∧
    E6C *ᵥ rhoE6 = ![1, 1, 1, 1, 1, 1] ∧
    (7 : ℤ) • omegaE6 = (2 : ℤ) • rhoE6 - twoRhoLE6 ∧
    (omegaE6 ⬝ᵥ (E6C *ᵥ omegaE6) = 6) ∧
    (rhoE6 ⬝ᵥ (E6C *ᵥ omegaE6) = 21) ∧
    ((6 : ℚ) / 21 = 2 / 7) ∧
    E7C *ᵥ omegaE7 = ![0, 0, 0, 1, 0, 0, 0] ∧
    E7C *ᵥ twoRhoE7 = ![2, 2, 2, 2, 2, 2, 2] ∧
    (8 : ℤ) • omegaE7 = twoRhoE7 - twoRhoLE7 ∧
    (omegaE7 ⬝ᵥ (E7C *ᵥ omegaE7) = 12) ∧
    (twoRhoE7 ⬝ᵥ (E7C *ᵥ omegaE7) = 96) ∧
    ((12 : ℚ) / 48 = 1 / 4) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by norm_num,
    by decide, by decide, by decide, by decide, by decide, by norm_num⟩

/-- Rational ratio identity with `let`-bound `om2 := H` and `rhoOm := H*(p+q+r-1)/2`
(`H = p*q*r / (p*q + q*r + r*p - p*q*r)`). -/
theorem T_pqr_hub_identity (p q r : ℚ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hD : p * q + q * r + r * p - p * q * r ≠ 0)
    (hS : p + q + r - 1 ≠ 0) :
    let D := p * q + q * r + r * p - p * q * r
    let H := p * q * r / D
    let om2 := H
    let rhoOm := H * (p + q + r - 1) / 2
    H * (2 - ((p - 1) / p + (q - 1) / q + (r - 1) / r)) = 1 ∧
    om2 / rhoOm = 2 / (p + q + r - 1) := by
  dsimp only
  have hH : p * q * r / (p * q + q * r + r * p - p * q * r) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hp hq) hr) hD
  constructor
  · have hlin : 2 - ((p - 1) / p + (q - 1) / q + (r - 1) / r) =
        (p * q + q * r + r * p - p * q * r) / (p * q * r) := by
      field_simp
      ring
    rw [hlin, div_mul_div_cancel₀ hD, div_self (mul_ne_zero (mul_ne_zero hp hq) hr)]
  · generalize hHeq : p * q * r / (p * q + q * r + r * p - p * q * r) = H
    have hH' : H ≠ 0 := hHeq ▸ hH
    field_simp [hH', hS]

#print axioms e8_hub_coweight_eq
#print axioms e6_e7_hub_coweight_eq
#print axioms T_pqr_hub_identity

end Physics.Counts.HubCoweight
