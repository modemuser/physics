import Mathlib
import Physics.E8.Roof

/-!
# Hub coweight ratio for `E₆`, `E₇`, `E₈`

**Records:** CRY-1038
**Shows:**
- `hub_ratio_of_cartan_eq`: conditional identity for ANY integer Cartan matrix `G : Matrix (Fin n) (Fin n) ℤ` with `G *ᵥ ω = e_hub`, `G *ᵥ ρ₂ = 2 • 1`, and `(p + q + r - 1) • ω = ρ₂ - ρ₂_L` where `ρ₂_L ⬝ᵥ e_hub = 0`: then `(ω ⬝ᵥ (G *ᵥ ω) : ℚ) = (2 / (p + q + r - 1 : ℚ)) * ((ρ₂ ⬝ᵥ (G *ᵥ ω) : ℚ) / 2)`.
- `e6_cartan_hub_identity`: for `E6C` (`p, q, r = 2, 3, 3`), `E6C *ᵥ ω = e₃`, `E6C *ᵥ ρ = 1`, `L = A₁ × A₂ × A₂` satisfies `E6LC *ᵥ rhoLE6_sub = 2 • 1`, `(2 + 3 + 3 - 1) • ω = 2 • ρ - 2ρ_L`, `⟨ω, ω⟩ = 6`, `⟨ρ, ω⟩ = 21`, and `(6 : ℚ) / 21 = 2 / (2 + 3 + 3 - 1)`.
- `e7_cartan_hub_identity`: for `E7C` (`p, q, r = 2, 3, 4`), `E7C *ᵥ ω = e₃`, `E7C *ᵥ (2ρ) = 2 • 1`, `L = A₁ × A₂ × A₃` satisfies `E7LC *ᵥ twoRhoLE7_sub = 2 • 1`, `(2 + 3 + 4 - 1) • ω = 2ρ - 2ρ_L`, `⟨ω, ω⟩ = 12`, `⟨2ρ, ω⟩ = 96`, and `(12 : ℚ) / 48 = 2 / (2 + 3 + 4 - 1) = 1 / 4`.
- `e8_cartan_hub_identity`: for `E8Storeys.E8` (`p, q, r = 2, 3, 5`), `E8 *ᵥ ω = e₃`, `E8 *ᵥ ρ = 1`, `L = A₁ × A₂ × A₄` satisfies `E8LC *ᵥ twoRhoLE8_sub = 2 • 1`, `(2 + 3 + 5 - 1) • ω = 2 • ρ - 2ρ_L`, `⟨ω, ω⟩ = 30`, `⟨ρ, ω⟩ = 135`, and `(30 : ℚ) / 135 = 2 / (2 + 3 + 5 - 1) = 2 / 9`.
**Does not show:**
- Integer Cartan matrices `E6C : Matrix (Fin 6) (Fin 6) ℤ`, `E7C : Matrix (Fin 7) (Fin 7) ℤ`, `E8C = E8Storeys.E8 : Matrix (Fin 8) (Fin 8) ℤ` in Bourbaki numbering (hub = node `4`, index `3`).
- A symbolic closed-form proof for arbitrary `T_{p,q,r}` arm lengths `(p, q, r)` outside `E₆, E₇, E₈`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TpqrHubIdentity

open Matrix Physics.E8.Storeys

/-- General conditional lemma from Cartan-matrix hypotheses `(G *ᵥ ω = e_hub, G *ᵥ ρ₂ = 2 • 1)`
to the ratio `⟨ω, ω⟩ = (2 / (p + q + r - 1)) * ⟨ρ, ω⟩` (with `ρ = ρ₂ / 2`). -/
theorem hub_ratio_of_cartan_eq {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℤ) (hub : Fin n)
    (ω ρ₂ ρ₂L : Fin n → ℤ) (p q r : ℕ)
    (hpqr : (p + q + r : ℚ) - 1 ≠ 0)
    (h_om : G *ᵥ ω = Pi.single hub 1)
    (_h_rho : G *ᵥ ρ₂ = fun _ => 2)
    (h_rel : ((p + q + r : ℤ) - 1) • ω = ρ₂ - ρ₂L)
    (h_L_hub : ρ₂L hub = 0) :
    ((ω ⬝ᵥ (G *ᵥ ω) : ℤ) : ℚ) =
      (2 / ((p + q + r : ℚ) - 1)) * (((ρ₂ ⬝ᵥ (G *ᵥ ω) : ℤ) : ℚ) / 2) := by
  have h1 : ω ⬝ᵥ (G *ᵥ ω) = ω hub := by
    rw [h_om, dotProduct_single, mul_one]
  have h2 : ρ₂ ⬝ᵥ (G *ᵥ ω) = ρ₂ hub := by
    rw [h_om, dotProduct_single, mul_one]
  have h3 : ((p + q + r : ℤ) - 1) * ω hub = ρ₂ hub := by
    have hv := congrFun h_rel hub
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, h_L_hub, sub_zero] at hv
    exact hv
  rw [h1, h2]
  have h3q : (((p + q + r : ℚ) - 1) * (ω hub : ℚ)) = (ρ₂ hub : ℚ) := by
    exact_mod_cast h3
  rw [← h3q]
  field_simp [hpqr]

/-! ## `E₆ = T_{2,3,3}` -/

def E6C : Matrix (Fin 6) (Fin 6) ℤ :=
  !![ 2,  0, -1,  0,  0,  0;
      0,  2,  0, -1,  0,  0;
     -1,  0,  2, -1,  0,  0;
      0, -1, -1,  2, -1,  0;
      0,  0,  0, -1,  2, -1;
      0,  0,  0,  0, -1,  2]

/-- Hubless `E₆` subdiagram `L = A₂ × A₁ × A₂` on Bourbaki indices `[0, 2, 1, 4, 5]`. -/
def E6LC : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 2, -1,  0,  0,  0;
     -1,  2,  0,  0,  0;
      0,  0,  2,  0,  0;
      0,  0,  0,  2, -1;
      0,  0,  0, -1,  2]

def omegaE6 : Fin 6 → ℤ := ![2, 3, 4, 6, 4, 2]
def rhoE6 : Fin 6 → ℤ := ![8, 11, 15, 21, 15, 8]
def twoRhoLE6 : Fin 6 → ℤ := ![2, 1, 2, 0, 2, 2]
def twoRhoLE6_sub : Fin 5 → ℤ := ![2, 2, 1, 2, 2]

theorem e6_cartan_hub_identity :
    E6C *ᵥ omegaE6 = Pi.single (3 : Fin 6) 1 ∧
    E6C *ᵥ rhoE6 = ![1, 1, 1, 1, 1, 1] ∧
    E6LC *ᵥ twoRhoLE6_sub = ![2, 2, 2, 2, 2] ∧
    (7 : ℤ) • omegaE6 = (2 : ℤ) • rhoE6 - twoRhoLE6 ∧
    omegaE6 ⬝ᵥ (E6C *ᵥ omegaE6) = 6 ∧
    rhoE6 ⬝ᵥ (E6C *ᵥ omegaE6) = 21 ∧
    ((omegaE6 ⬝ᵥ (E6C *ᵥ omegaE6) : ℤ) : ℚ) =
      (2 / ((2 + 3 + 3 : ℚ) - 1)) * ((rhoE6 ⬝ᵥ (E6C *ᵥ omegaE6) : ℤ) : ℚ) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have h := hub_ratio_of_cartan_eq E6C 3 omegaE6 ((2 : ℤ) • rhoE6) twoRhoLE6 2 3 3
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have hdot : (((2 : ℤ) • rhoE6) ⬝ᵥ (E6C *ᵥ omegaE6) : ℤ) = 2 * (rhoE6 ⬝ᵥ (E6C *ᵥ omegaE6)) := by
    decide
  rw [hdot] at h
  push_cast at h
  linarith

/-! ## `E₇ = T_{2,3,4}` -/

def E7C : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 2,  0, -1,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0;
      0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0, -1,  2]

/-- Hubless `E₇` subdiagram `L = A₂ × A₁ × A₃` on Bourbaki indices `[0, 2, 1, 4, 5, 6]`. -/
def E7LC : Matrix (Fin 6) (Fin 6) ℤ :=
  !![ 2, -1,  0,  0,  0,  0;
     -1,  2,  0,  0,  0,  0;
      0,  0,  2,  0,  0,  0;
      0,  0,  0,  2, -1,  0;
      0,  0,  0, -1,  2, -1;
      0,  0,  0,  0, -1,  2]

def omegaE7 : Fin 7 → ℤ := ![4, 6, 8, 12, 9, 6, 3]
def twoRhoE7 : Fin 7 → ℤ := ![34, 49, 66, 96, 75, 52, 27]
def twoRhoLE7 : Fin 7 → ℤ := ![2, 1, 2, 0, 3, 4, 3]
def twoRhoLE7_sub : Fin 6 → ℤ := ![2, 2, 1, 3, 4, 3]

theorem e7_cartan_hub_identity :
    E7C *ᵥ omegaE7 = Pi.single (3 : Fin 7) 1 ∧
    E7C *ᵥ twoRhoE7 = ![2, 2, 2, 2, 2, 2, 2] ∧
    E7LC *ᵥ twoRhoLE7_sub = ![2, 2, 2, 2, 2, 2] ∧
    (8 : ℤ) • omegaE7 = twoRhoE7 - twoRhoLE7 ∧
    omegaE7 ⬝ᵥ (E7C *ᵥ omegaE7) = 12 ∧
    twoRhoE7 ⬝ᵥ (E7C *ᵥ omegaE7) = 96 ∧
    ((omegaE7 ⬝ᵥ (E7C *ᵥ omegaE7) : ℤ) : ℚ) =
      (2 / ((2 + 3 + 4 : ℚ) - 1)) * (((twoRhoE7 ⬝ᵥ (E7C *ᵥ omegaE7) : ℤ) : ℚ) / 2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact hub_ratio_of_cartan_eq E7C 3 omegaE7 twoRhoE7 twoRhoLE7 2 3 4
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-! ## `E₈ = T_{2,3,5}` -/

/-- Hubless `E₈` subdiagram `L = A₂ × A₁ × A₄` on Bourbaki indices `[0, 2, 1, 4, 5, 6, 7]`. -/
def E8LC : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 2, -1,  0,  0,  0,  0,  0;
     -1,  2,  0,  0,  0,  0,  0;
      0,  0,  2,  0,  0,  0,  0;
      0,  0,  0,  2, -1,  0,  0;
      0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0, -1,  2]

def omegaE8 : Fin 8 → ℤ := ![10, 15, 20, 30, 24, 18, 12, 6]
def rhoE8 : Fin 8 → ℤ := ![46, 68, 91, 135, 110, 84, 57, 29]
def twoRhoLE8 : Fin 8 → ℤ := ![2, 1, 2, 0, 4, 6, 6, 4]
def twoRhoLE8_sub : Fin 7 → ℤ := ![2, 2, 1, 4, 6, 6, 4]

theorem e8_cartan_hub_identity :
    E8 *ᵥ omegaE8 = Pi.single (3 : Fin 8) 1 ∧
    E8 *ᵥ rhoE8 = ![1, 1, 1, 1, 1, 1, 1, 1] ∧
    E8LC *ᵥ twoRhoLE8_sub = ![2, 2, 2, 2, 2, 2, 2] ∧
    (9 : ℤ) • omegaE8 = (2 : ℤ) • rhoE8 - twoRhoLE8 ∧
    omegaE8 ⬝ᵥ (E8 *ᵥ omegaE8) = 30 ∧
    rhoE8 ⬝ᵥ (E8 *ᵥ omegaE8) = 135 ∧
    ((omegaE8 ⬝ᵥ (E8 *ᵥ omegaE8) : ℤ) : ℚ) =
      (2 / ((2 + 3 + 5 : ℚ) - 1)) * ((rhoE8 ⬝ᵥ (E8 *ᵥ omegaE8) : ℤ) : ℚ) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have h := hub_ratio_of_cartan_eq E8 3 omegaE8 ((2 : ℤ) • rhoE8) twoRhoLE8 2 3 5
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have hdot : (((2 : ℤ) • rhoE8) ⬝ᵥ (E8 *ᵥ omegaE8) : ℤ) = 2 * (rhoE8 ⬝ᵥ (E8 *ᵥ omegaE8)) := by
    decide
  rw [hdot] at h
  push_cast at h
  linarith

#print axioms hub_ratio_of_cartan_eq
#print axioms e6_cartan_hub_identity
#print axioms e7_cartan_hub_identity
#print axioms e8_cartan_hub_identity

end Physics.Tick.TpqrHubIdentity
