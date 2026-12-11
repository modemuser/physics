import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.HubLessTurn

/-!
# Two adjacent objects mark the anomaly-free U(1)

**Records:** CRY-1120
**Shows:**
- `chiral_64_valid`: `M_A` and `M_B` have `64` distinct roots in `rl`, disjoint from their negatives, and `M_B = M_A.map (gMat *ᵥ ·)` with `gMat * W = H * gMat`.
- `anomalies_readingA_turning_five`: on `M_A` under `(C_A, gamma)`, all six anomaly sums for `Y_A/5 + s * cT_m` vanish iff `(m = 1 ∨ m = 2) ∧ s = false` (`-1`).
- `anomalies_readingB_turning_five`: on `M_B` under `(C_B, alpha_2)`, all six anomaly sums for `gMat *ᵥ (Y_A/5 + s * cT_m)` vanish iff `(m = 1 ∨ m = 2) ∧ s = false` (`-1`).
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `TickIsThreeClocks.W`, `HubLessTurn.H`.
- Transcribed `wordG` , `sixYA`, `fiveCT`, `M_B` (old `64` chiral roots), and `C_A, C_B` simple roots from `sims/earlier stage/DataDump/dump_A5_A11.py`.
- Uniqueness/uniformity (`24` hits each) over all `60` conjugators `g0 * c` (computed in `B7`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.TwoAdjacentObjectsMarkTheCharge

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W)
open Physics.Tick.HubLessTurn (H)

set_option maxHeartbeats 2000000

def reflSimple (k : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then E8 k j else 0)
def wordMat : List (Fin 8) → Matrix (Fin 8) (Fin 8) ℤ
  | [] => 1
  | k :: ks => reflSimple k * wordMat ks
def wordG : List (Fin 8) := [3, 4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7, 4, 3, 2, 1, 3, 4, 5, 6, 2, 3, 4, 5, 3, 4, 3, 0, 2, 1, 0]
def gMat : Matrix (Fin 8) (Fin 8) ℤ := wordMat wordG

def cA1 : Fin 8 → ℤ := ![-1, -1, -2, -2, -1, -1, -1, 0]
def cA2 : Fin 8 → ℤ := ![-1, -1, -1, -2, -2, -1, -1, -1]
def cB1 : Fin 8 → ℤ := ![-1, 0, 0, 0, 0, 0, 0, 0]
def cB2 : Fin 8 → ℤ := ![0, 0, -1, 0, 0, 0, 0, 0]
def gamA : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -1, -1]
def a2B : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 0, 0, 0]
def sixYA : Fin 8 → ℤ := ![-3, -6, -8, -15, -10, -6, -3, -1]
def fiveCT : Fin 5 → (Fin 8 → ℤ) :=
  ![![2, -1, 2, 0, 0, -1, -3, -1],
    ![-3, -1, -3, -5, -5, -6, -3, -1],
    ![-3, -6, -8, -10, -10, -6, -3, -1],
    ![2, 4, 7, 10, 10, 9, 7, 4],
    ![2, 4, 2, 5, 5, 4, 2, -1]]

def MA : List (Fin 8 → ℤ) := [
  ![1, 0, 1, 1, 1, 1, 0, 0],
  ![1, 1, 2, 2, 2, 1, 0, 0],
  ![-1, -2, -2, -3, -2, -2, -2, -1],
  ![0, -1, 0, -1, -1, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, -1, 0],
  ![1, 1, 2, 2, 1, 1, 0, 0],
  ![-1, -2, -2, -3, -3, -2, -2, -1],
  ![-1, -1, -1, -2, -2, -2, -2, -1],
  ![1, 0, 1, 1, 1, 0, 0, 0],
  ![2, 2, 3, 4, 3, 2, 1, 1],
  ![0, -1, -1, -1, -1, -1, -1, 0],
  ![0, 0, 0, 0, 0, -1, -1, 0],
  ![1, 0, 1, 1, 0, 0, 0, 0],
  ![1, 1, 2, 2, 1, 0, 0, 0],
  ![-1, -2, -2, -3, -3, -3, -2, -1],
  ![0, 0, 0, 0, -1, -1, -1, 0],
  ![1, 1, 1, 2, 2, 2, 1, 0],
  ![1, 2, 2, 3, 3, 2, 1, 0],
  ![-1, -1, -2, -2, -1, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, 0, -1],
  ![0, 1, 0, 1, 1, 1, 0, 0],
  ![1, 2, 2, 3, 2, 2, 1, 0],
  ![-1, -1, -2, -2, -2, -1, -1, -1],
  ![-1, 0, -1, -1, -1, -1, -1, -1],
  ![1, 1, 1, 2, 2, 1, 1, 0],
  ![2, 3, 3, 5, 4, 3, 2, 1],
  ![0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 1, 0, 0, 0],
  ![1, 1, 1, 2, 1, 1, 1, 0],
  ![1, 2, 2, 3, 2, 1, 1, 0],
  ![-1, -1, -2, -2, -2, -2, -1, -1],
  ![0, 1, 0, 1, 0, 0, 0, 0],
  ![0, -1, -1, -2, -1, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0],
  ![-2, -3, -4, -6, -4, -3, -2, -1],
  ![-1, -2, -2, -4, -3, -2, -1, -1],
  ![-1, -1, -2, -3, -2, -1, -1, 0],
  ![0, 0, 0, -1, -1, 0, 0, 0],
  ![-2, -3, -4, -6, -5, -3, -2, -1],
  ![-2, -2, -3, -5, -4, -3, -2, -1],
  ![0, -1, -1, -2, -1, -1, 0, 0],
  ![1, 1, 1, 1, 1, 1, 1, 1],
  ![-1, -2, -3, -4, -3, -2, -1, 0],
  ![-1, -1, -2, -3, -2, -2, -1, 0],
  ![0, -1, -1, -2, -2, -1, 0, 0],
  ![0, 0, 0, -1, -1, -1, 0, 0],
  ![-2, -3, -4, -6, -5, -4, -2, -1],
  ![-1, -1, -2, -3, -3, -2, -1, 0],
  ![1, 1, 2, 3, 3, 3, 2, 1],
  ![1, 2, 3, 4, 4, 3, 2, 1],
  ![-1, -1, -1, -1, 0, 0, 0, 0],
  ![0, 0, 1, 1, 1, 1, 1, 0],
  ![0, 1, 1, 2, 2, 2, 1, 1],
  ![1, 2, 3, 4, 3, 3, 2, 1],
  ![-1, -1, -1, -1, -1, 0, 0, 0],
  ![-1, 0, 0, 0, 0, 0, 0, 0],
  ![1, 1, 2, 3, 3, 2, 2, 1],
  ![2, 3, 4, 6, 5, 4, 3, 2],
  ![0, 0, 0, 1, 1, 1, 1, 1],
  ![0, 1, 1, 2, 2, 1, 1, 1],
  ![1, 1, 2, 3, 2, 2, 2, 1],
  ![1, 2, 3, 4, 3, 2, 2, 1],
  ![-1, -1, -1, -1, -1, -1, 0, 0],
  ![0, 1, 1, 2, 1, 1, 1, 1]
]
def MB : List (Fin 8 → ℤ) := [
  ![0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 1, 1, 0, 0],
  ![0, 0, 0, 1, 1, 1, 0, 0],
  ![0, 0, 1, 1, 1, 1, 0, 0],
  ![0, 1, 0, 1, 1, 1, 0, 0],
  ![0, 1, 1, 1, 1, 1, 0, 0],
  ![0, 1, 1, 2, 1, 1, 0, 0],
  ![0, 1, 1, 2, 2, 1, 0, 0],
  ![1, 0, 1, 1, 1, 1, 0, 0],
  ![1, 1, 1, 1, 1, 1, 0, 0],
  ![1, 1, 1, 2, 1, 1, 0, 0],
  ![1, 1, 1, 2, 2, 1, 0, 0],
  ![1, 1, 2, 2, 1, 1, 0, 0],
  ![1, 1, 2, 2, 2, 1, 0, 0],
  ![1, 1, 2, 3, 2, 1, 0, 0],
  ![1, 2, 2, 3, 2, 1, 0, 0],
  ![0, 0, 0, 0, 0, 1, 1, 0],
  ![0, 0, 0, 0, 1, 1, 1, 0],
  ![0, 0, 0, 1, 1, 1, 1, 0],
  ![0, 0, 1, 1, 1, 1, 1, 0],
  ![0, 1, 0, 1, 1, 1, 1, 0],
  ![0, 1, 1, 1, 1, 1, 1, 0],
  ![0, 1, 1, 2, 1, 1, 1, 0],
  ![0, 1, 1, 2, 2, 1, 1, 0],
  ![1, 0, 1, 1, 1, 1, 1, 0],
  ![1, 1, 1, 1, 1, 1, 1, 0],
  ![1, 1, 1, 2, 1, 1, 1, 0],
  ![1, 1, 1, 2, 2, 1, 1, 0],
  ![1, 1, 2, 2, 1, 1, 1, 0],
  ![1, 1, 2, 2, 2, 1, 1, 0],
  ![1, 1, 2, 3, 2, 1, 1, 0],
  ![1, 2, 2, 3, 2, 1, 1, 0],
  ![-2, -3, -4, -6, -5, -3, -2, -1],
  ![-2, -3, -4, -6, -4, -3, -2, -1],
  ![-2, -3, -4, -5, -4, -3, -2, -1],
  ![-2, -3, -3, -5, -4, -3, -2, -1],
  ![-2, -2, -4, -5, -4, -3, -2, -1],
  ![-2, -2, -3, -5, -4, -3, -2, -1],
  ![-2, -2, -3, -4, -4, -3, -2, -1],
  ![-2, -2, -3, -4, -3, -3, -2, -1],
  ![-1, -3, -3, -5, -4, -3, -2, -1],
  ![-1, -2, -3, -5, -4, -3, -2, -1],
  ![-1, -2, -3, -4, -4, -3, -2, -1],
  ![-1, -2, -3, -4, -3, -3, -2, -1],
  ![-1, -2, -2, -4, -4, -3, -2, -1],
  ![-1, -2, -2, -4, -3, -3, -2, -1],
  ![-1, -2, -2, -3, -3, -3, -2, -1],
  ![-1, -1, -2, -3, -3, -3, -2, -1],
  ![0, 0, 0, 0, 0, 1, 1, 1],
  ![0, 0, 0, 0, 1, 1, 1, 1],
  ![0, 0, 0, 1, 1, 1, 1, 1],
  ![0, 0, 1, 1, 1, 1, 1, 1],
  ![0, 1, 0, 1, 1, 1, 1, 1],
  ![0, 1, 1, 1, 1, 1, 1, 1],
  ![0, 1, 1, 2, 1, 1, 1, 1],
  ![0, 1, 1, 2, 2, 1, 1, 1],
  ![1, 0, 1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 2, 1, 1, 1, 1],
  ![1, 1, 1, 2, 2, 1, 1, 1],
  ![1, 1, 2, 2, 1, 1, 1, 1],
  ![1, 1, 2, 2, 2, 1, 1, 1],
  ![1, 1, 2, 3, 2, 1, 1, 1],
  ![1, 2, 2, 3, 2, 1, 1, 1]
]

def thirtyY_A (m : Fin 5) (plus : Bool) : Fin 8 → ℤ :=
  if plus then sixYA + (6 : ℤ) • fiveCT m else sixYA - (6 : ℤ) • fiveCT m
def thirtyY_B (m : Fin 5) (plus : Bool) : Fin 8 → ℤ := gMat *ᵥ thirtyY_A m plus

-- Cleared-denominator integer anomaly sums (with y = 30 * Y):
-- 6 * su3_3 = - sum x^3, 180 * su3_2_u1 = sum y * x^2, 60 * su2_2_u1 = sum y * t^2,
-- 27000 * u1_3 = sum y^3, 30 * grav = sum y, 2 * w = sum t^2 (mod 4 = 0 for even doublets)
def anomFreeScaled (a b sw yv : Fin 8 → ℤ) (S : List (Fin 8 → ℤ)) : Bool :=
  let s_su3_3 := (S.map fun r => let x := pair r a + 2 * pair r b; - (x * x * x)).sum
  let s_su3_2 := (S.map fun r => let x := pair r a + 2 * pair r b; pair r yv * (x * x)).sum
  let s_su2_2 := (S.map fun r => let t := pair r sw; pair r yv * (t * t)).sum
  let s_u1_3  := (S.map fun r => let y := pair r yv; y * y * y).sum
  let s_grav  := (S.map fun r => pair r yv).sum
  let s_w2    := (S.map fun r => let t := pair r sw; t * t).sum
  decide (s_su3_3 = 0 ∧ s_su3_2 = 0 ∧ s_su2_2 = 0 ∧ s_u1_3 = 0 ∧ s_grav = 0 ∧ s_w2 % 4 = 0)

theorem chiral_64_valid :
    MA.length = 64 ∧ MA.Nodup ∧ (∀ r ∈ MA, r ∈ rl ∧ -r ∉ MA) ∧
    MB.length = 64 ∧ MB.Nodup ∧ (∀ r ∈ MB, r ∈ rl ∧ -r ∉ MB) ∧
    MB = MA.map (gMat *ᵥ ·) ∧ gMat * W = H * gMat := by
  refine ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem anomalies_readingA_turning_five :
    ∀ (m : Fin 5) (s : Bool),
      anomFreeScaled cA1 cA2 gamA (thirtyY_A m s) MA = true ↔ ((m = 1 ∨ m = 2) ∧ s = false) := by
  intro m s; fin_cases m <;> fin_cases s <;> decide +kernel

theorem anomalies_readingB_turning_five :
    ∀ (m : Fin 5) (s : Bool),
      anomFreeScaled cB1 cB2 a2B (thirtyY_B m s) MB = true ↔ ((m = 1 ∨ m = 2) ∧ s = false) := by
  intro m s; fin_cases m <;> fin_cases s <;> decide +kernel

#print axioms chiral_64_valid
#print axioms anomalies_readingA_turning_five
#print axioms anomalies_readingB_turning_five

end Physics.Particles.TwoAdjacentObjectsMarkTheCharge
