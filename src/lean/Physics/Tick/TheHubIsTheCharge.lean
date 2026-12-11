import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.HubLessTurn

/-!
# The hub is the electric charge

**Records:** CRY-1178
**Shows:**
- `Q_pairing_all_roots`: `∀ r ∈ rl, pair r Q6_B = 3 * pair r alpha2 + pair r Yv6`.
- `hub_is_charge_plus_colour`: `6 • alpha4 = -Q6_B - (2 • alpha1 + 4 • alpha3)` in `ℤ`, `alpha4Q = -Q_BQ - wColQ` in `ℚ`, `pairQ Q_BQ wColQ = 0`, `pairQ Q_BQ Q_BQ = 4 / 3`, `pairQ wColQ wColQ = 2 / 3`, and `pairQ alpha4Q alpha4Q = 2`.
- `colour_orbit_sum_is_minus_three_Q`: `orbit4 = [alpha4, alpha4 + alpha3, alpha4 + alpha3 + alpha1]` is the colour `A_2` Weyl orbit `{alpha4, s_3 alpha4, s_1 (s_3 alpha4)}`, and for every `r : Vec8`, `2 * (pair r alpha4 + pair r (alpha4 + alpha3) + pair r (alpha4 + alpha3 + alpha1)) = -pair r Q6_B`.
- `tick bit and conjugate hub`: `v = W^29 *ᵥ theta` satisfies `∀ r ∈ rl, pair (W *ᵥ r) theta = pair r v`, and `g8` satisfies `g8ᵀ * E8 * g8 = E8`, `g8 * W = H * g8`, `g8 *ᵥ v = alpha4`, `g8 *ᵥ theta = thetaB`, so `∀ r ∈ rl, pair (H *ᵥ (g8 *ᵥ r)) thetaB = pair (g8 *ᵥ r) alpha4`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `TickIsThreeClocks` (`W`, `theta`), `HubLessTurn.H`.
- Reading B charge vectors `Yv6` (`HyperchargeAndTheSO10Charge`, reproduced here since `earlier stage` has no `.olean`), `alpha1..alpha4`, and `g8` from `sims/earlier stage/lib_batch9.py`.
- Reading A's place term `(4/5) Y_A + c'_2`.
- Outward reflection order only (`W`), with `H` as the fixed hub-less turn.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheHubIsTheCharge

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W theta)
open Physics.Tick.HubLessTurn (H)

set_option maxHeartbeats 8000000

abbrev Vec8 := Fin 8 → ℤ
abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ

def alpha1 : Vec8 := ![1, 0, 0, 0, 0, 0, 0, 0]
def alpha2 : Vec8 := ![0, 1, 0, 0, 0, 0, 0, 0]
def alpha3 : Vec8 := ![0, 0, 1, 0, 0, 0, 0, 0]
def alpha4 : Vec8 := ![0, 0, 0, 1, 0, 0, 0, 0]
def Yv6 : Vec8 := ![-2, -3, -4, -6, 0, 0, 0, 0]
def Q6_B : Vec8 := 3 • alpha2 + Yv6
def wCol6 : Vec8 := 2 • alpha1 + 4 • alpha3

def E8Q : Matrix (Fin 8) (Fin 8) ℚ := E8.map (Int.castRingHom ℚ)
def pairQ (u v : Fin 8 → ℚ) : ℚ := u ⬝ᵥ (E8Q *ᵥ v)
def toQ (v : Vec8) (d : ℚ) : Fin 8 → ℚ := fun k => (v k : ℚ) / d

def alpha4Q : Fin 8 → ℚ := toQ alpha4 1
def Q_BQ : Fin 8 → ℚ := toQ Q6_B 6
def wColQ : Fin 8 → ℚ := toQ wCol6 6

def refl8 (s r : Vec8) : Vec8 := r - pair r s • s

def g8 : Mat8 :=
  ![![0, -1, -1, 2, 0, -1, 0, 0],
    ![-1, -1, -1, 3, -1, 0, -1, 0],
    ![-1, -2, -1, 4, -1, -1, 0, -1],
    ![-2, -3, -2, 6, -1, -1, -1, -1],
    ![-2, -2, -1, 4, 0, -1, -1, -1],
    ![-1, -2, -1, 3, 0, 0, -1, -1],
    ![-1, -1, -1, 2, 0, 0, 0, -1],
    ![-1, -1, 0, 1, 0, 0, 0, 0]]

def thetaB : Vec8 := ![1, 1, 1, 1, 1, 1, 1, 1]
def vBit : Vec8 := ![-2, -3, -4, -5, -4, -3, -2, -1]

theorem Q_pairing_all_roots :
    ∀ r ∈ rl, pair r Q6_B = 3 * pair r alpha2 + pair r Yv6 := by
  intro r _
  dsimp only [Q6_B, pair]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul]
  norm_num

theorem hub_is_charge_plus_colour :
    (6 : ℤ) • alpha4 = -Q6_B - (2 • alpha1 + 4 • alpha3) ∧
    alpha4Q = -Q_BQ - wColQ ∧
    pairQ Q_BQ wColQ = 0 ∧
    pairQ Q_BQ Q_BQ = 4 / 3 ∧
    pairQ wColQ wColQ = 2 / 3 ∧
    pairQ alpha4Q alpha4Q = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext k; fin_cases k <;> decide
  · ext k; fin_cases k <;> (dsimp [alpha4Q, Q_BQ, wColQ, toQ, alpha4, Q6_B, wCol6, alpha1, alpha2, alpha3, Yv6]; norm_num)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem colour_orbit_sum_is_minus_three_Q :
    refl8 alpha3 alpha4 = alpha4 + alpha3 ∧
    refl8 alpha1 (refl8 alpha3 alpha4) = alpha4 + alpha3 + alpha1 ∧
    (∀ r : Vec8, 2 * (pair r alpha4 + pair r (alpha4 + alpha3) + pair r (alpha4 + alpha3 + alpha1)) = -pair r Q6_B) := by
  refine ⟨?_, ?_, ?_⟩
  · ext k; fin_cases k <;> decide
  · ext k; fin_cases k <;> decide
  · intro r
    have hid : (2 : ℤ) • (alpha4 + (alpha4 + alpha3) + (alpha4 + alpha3 + alpha1)) = -Q6_B := by
      ext k; fin_cases k <;> decide
    have hlin : ∀ u v : Vec8, pair r (u + v) = pair r u + pair r v := fun u v => by
      dsimp only [pair]; simp [Matrix.mulVec_add, dotProduct_add]
    have hsm : ∀ (c : ℤ) (u : Vec8), pair r (c • u) = c * pair r u := fun c u => by
      dsimp only [pair]; rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hneg : ∀ u : Vec8, pair r (-u) = -pair r u := fun u => by
      dsimp only [pair]; simp [Matrix.mulVec_neg, dotProduct_neg]
    calc 2 * (pair r alpha4 + pair r (alpha4 + alpha3) + pair r (alpha4 + alpha3 + alpha1))
        = 2 * pair r (alpha4 + (alpha4 + alpha3) + (alpha4 + alpha3 + alpha1)) := by
            rw [← hlin, ← hlin]
      _ = pair r ((2 : ℤ) • (alpha4 + (alpha4 + alpha3) + (alpha4 + alpha3 + alpha1))) := (hsm 2 _).symm
      _ = pair r (-Q6_B) := by rw [hid]
      _ = -pair r Q6_B := hneg Q6_B

private lemma pair_isometry (M : Mat8) (hiso : Mᵀ * E8 * M = E8) (u v : Vec8) :
    pair (M *ᵥ u) (M *ᵥ v) = pair u v := by
  change (M *ᵥ u) ⬝ᵥ (E8 *ᵥ (M *ᵥ v)) = u ⬝ᵥ (E8 *ᵥ v)
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hiso]

theorem tick_bit_and_conjugate_hub :
    W *ᵥ vBit = theta ∧
    Wᵀ * E8 * W = E8 ∧
    g8ᵀ * E8 * g8 = E8 ∧
    g8 * W = H * g8 ∧
    g8 *ᵥ vBit = alpha4 ∧
    g8 *ᵥ theta = thetaB ∧
    (∀ r : Vec8, pair (W *ᵥ r) theta = pair r vBit) ∧
    (∀ r : Vec8, pair (H *ᵥ (g8 *ᵥ r)) thetaB = pair (g8 *ᵥ r) alpha4) := by
  have hWv : W *ᵥ vBit = theta := by decide +kernel
  have hWiso : Wᵀ * E8 * W = E8 := by decide +kernel
  have hgiso : g8ᵀ * E8 * g8 = E8 := by decide +kernel
  have hgW : g8 * W = H * g8 := by decide +kernel
  have hgv : g8 *ᵥ vBit = alpha4 := by decide +kernel
  have hgth : g8 *ᵥ theta = thetaB := by decide +kernel
  refine ⟨hWv, hWiso, hgiso, hgW, hgv, hgth, ?_, ?_⟩
  · intro r
    rw [← hWv]
    exact pair_isometry W hWiso r vBit
  · intro r
    calc pair (H *ᵥ (g8 *ᵥ r)) thetaB
        = pair ((H * g8) *ᵥ r) (g8 *ᵥ theta) := by rw [← mulVec_mulVec, hgth]
      _ = pair (g8 *ᵥ (W *ᵥ r)) (g8 *ᵥ theta) := by rw [← hgW, mulVec_mulVec]
      _ = pair (W *ᵥ r) theta := pair_isometry g8 hgiso _ _
      _ = pair r vBit := by rw [← hWv]; exact pair_isometry W hWiso r vBit
      _ = pair (g8 *ᵥ r) (g8 *ᵥ vBit) := (pair_isometry g8 hgiso r vBit).symm
      _ = pair (g8 *ᵥ r) alpha4 := by rw [hgv]

#print axioms Q_pairing_all_roots
#print axioms hub_is_charge_plus_colour
#print axioms colour_orbit_sum_is_minus_three_Q
#print axioms tick_bit_and_conjugate_hub

end Physics.Tick.TheHubIsTheCharge
