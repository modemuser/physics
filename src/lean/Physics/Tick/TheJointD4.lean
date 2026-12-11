import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.HubLessTurn

/-!
# The joint D4 of the clocks of three

**Records:** CRY-1117
**Shows:**
- `joint_fixed_24`: filtering `ThreeAndFamilies.rl` by `a3 *ᵥ r = r ∧ b3 *ᵥ r = r` gives exactly `jointD4Roots` (`24` distinct roots).
- `joint_D4_system`: `jd4Simple` has the `D_4` Cartan matrix, every root in `jointD4Roots` is an all-nonnegative or all-nonpositive integer combination of `jd4Simple` by `jd4Coeffs`, and `jointD4Roots` is closed under all `24 × 24` reflections `s - pair s r • r`.
- `orth_4space_and_omega`: `U_zbasis` (`8 × 4` rank-`4` integer basis) is orthogonal to `jd4Simple`, preserved by `a3` and `b3` (`a3 * U = U * a3U`, `b3 * U = U * b3U`), and `Omega4` satisfies `Omega4^2 + Omega4 + 1 = 0` and commutes with `a3U` and `b3U`.
- `relation_to_CA_CB_D4`: `CA` (`6` roots killed by `1 + W^10 + W^20`) and `CB` (`6` roots killed by `1 + H^10 + H^20`) lie in `d4CACB` (`24` distinct roots in `rl`, reflection-closed with `D_4` Cartan matrix), and `∀ r ∈ jointD4Roots, ∀ s ∈ d4CACB, pair r s = 0` (mutually orthogonal and disjoint).
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `TickIsThreeClocks.W10`, `HubLessTurn.H10`.
- Transcribed `jointD4Roots`, `jd4Simple`, `jd4Coeffs`, `U_zbasis`, `Omega4`, `CA`, `CB`, and `d4CACB` from `sims/earlier stage/DataDump/dump.py`; Lean checks every identity directly.
- Outward reflection order only (`W`); `H` is earlier stage/10's fixed hub-less turn.
- Full `Q(ω)^2` complex-reflection representation classification beyond the integer `Omega4`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheJointD4

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W10)
open Physics.Tick.HubLessTurn (H10)

set_option maxHeartbeats 2000000

def a3 : Matrix (Fin 8) (Fin 8) ℤ := W10
def b3 : Matrix (Fin 8) (Fin 8) ℤ := H10

def jointD4Roots : List (Fin 8 → ℤ) := [
  ![0, -1, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0],
  ![-1, -2, -2, -3, -2, -1, 0, 0],
  ![-1, -1, -2, -3, -2, -1, 0, 0],
  ![1, 1, 2, 3, 2, 1, 0, 0],
  ![1, 2, 2, 3, 2, 1, 0, 0],
  ![-1, -2, -2, -3, -3, -2, -1, 0],
  ![-1, -1, -2, -3, -3, -2, -1, 0],
  ![0, 0, 0, 0, -1, -1, -1, 0],
  ![0, 0, 0, 0, 1, 1, 1, 0],
  ![1, 1, 2, 3, 3, 2, 1, 0],
  ![1, 2, 2, 3, 3, 2, 1, 0],
  ![-2, -3, -4, -6, -5, -4, -2, -1],
  ![-1, -2, -2, -3, -3, -3, -2, -1],
  ![-1, -2, -2, -3, -2, -2, -1, -1],
  ![-1, -1, -2, -3, -3, -3, -2, -1],
  ![-1, -1, -2, -3, -2, -2, -1, -1],
  ![0, 0, 0, 0, 0, -1, -1, -1],
  ![0, 0, 0, 0, 0, 1, 1, 1],
  ![1, 1, 2, 3, 2, 2, 1, 1],
  ![1, 1, 2, 3, 3, 3, 2, 1],
  ![1, 2, 2, 3, 2, 2, 1, 1],
  ![1, 2, 2, 3, 3, 3, 2, 1],
  ![2, 3, 4, 6, 5, 4, 2, 1]
]

def jd4Simple : Fin 4 → (Fin 8 → ℤ) :=
  ![![0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 2, 3, 2, 1, 0, 0],
    ![0, 0, 0, 0, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 1, 1, 1]]

def jd4Coeffs : List (Fin 4 → ℤ) := [
  ![-1, 0, 0, 0],
  ![1, 0, 0, 0],
  ![-1, -1, 0, 0],
  ![0, -1, 0, 0],
  ![0, 1, 0, 0],
  ![1, 1, 0, 0],
  ![-1, -1, -1, 0],
  ![0, -1, -1, 0],
  ![0, 0, -1, 0],
  ![0, 0, 1, 0],
  ![0, 1, 1, 0],
  ![1, 1, 1, 0],
  ![-1, -2, -1, -1],
  ![-1, -1, -1, -1],
  ![-1, -1, 0, -1],
  ![0, -1, -1, -1],
  ![0, -1, 0, -1],
  ![0, 0, 0, -1],
  ![0, 0, 0, 1],
  ![0, 1, 0, 1],
  ![0, 1, 1, 1],
  ![1, 1, 0, 1],
  ![1, 1, 1, 1],
  ![1, 2, 1, 1]
]

def d4Cartan : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![2, -1, 0, 0], ![-1, 2, -1, -1], ![0, -1, 2, 0], ![0, -1, 0, 2]]

def reflVec (r s : Fin 8 → ℤ) : Fin 8 → ℤ := s - pair s r • r

theorem joint_fixed_24 :
    jointD4Roots.length = 24 ∧ jointD4Roots.Nodup ∧
    (∀ r ∈ jointD4Roots, r ∈ rl) ∧
    (∀ r ∈ rl, (a3 *ᵥ r = r ∧ b3 *ᵥ r = r) ↔ r ∈ jointD4Roots) := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem joint_D4_system :
    (∀ i : Fin 4, jd4Simple i ∈ jointD4Roots) ∧
    (Matrix.of fun i j => pair (jd4Simple i) (jd4Simple j)) = d4Cartan ∧
    ((List.finRange 24).all fun i =>
      let r := jointD4Roots.get (i.cast (by decide))
      let c := jd4Coeffs.get (i.cast (by decide))
      r = ∑ k : Fin 4, c k • jd4Simple k ∧
      ((∀ k, 0 ≤ c k) ∨ (∀ k, c k ≤ 0))) = true ∧
    (jointD4Roots.all fun r => jointD4Roots.all fun s =>
      decide (reflVec r s ∈ jointD4Roots)) = true := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

def U_zbasis : Matrix (Fin 8) (Fin 4) ℤ :=
  ![![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![1, 0, 0, 0],
    ![0, 0, 2, 0],
    ![0, 0, 1, 1],
    ![0, 0, 1, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

def a3U : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, -1, 0, 4],
    ![-1, 0, 0, 2],
    ![-1, -1, 1, 2],
    ![0, -1, 0, 1]]

def b3U : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 1, 2, 0],
    ![-1, 0, 2, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

def Omega4 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 2, -4],
    ![1, -1, 0, -2],
    ![0, 0, 1, -3],
    ![0, 0, 1, -2]]

theorem orth_4space_and_omega :
    (∀ i : Fin 4, ∀ j : Fin 4, pair (jd4Simple i) (fun r => U_zbasis r j) = 0) ∧
    (U_zbasisᵀ * U_zbasis).det ≠ 0 ∧
    a3 * U_zbasis = U_zbasis * a3U ∧
    b3 * U_zbasis = U_zbasis * b3U ∧
    Omega4 * Omega4 + Omega4 + 1 = 0 ∧
    Omega4 * a3U = a3U * Omega4 ∧
    Omega4 * b3U = b3U * Omega4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def CA_roots : List (Fin 8 → ℤ) := [
  ![-1, -1, -2, -2, -1, -1, -1, 0],
  ![1, 1, 2, 2, 1, 1, 1, 0],
  ![-2, -2, -3, -4, -3, -2, -2, -1],
  ![-1, -1, -1, -2, -2, -1, -1, -1],
  ![1, 1, 1, 2, 2, 1, 1, 1],
  ![2, 2, 3, 4, 3, 2, 2, 1]
]

def CB_roots : List (Fin 8 → ℤ) := [
  ![-1, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 0, 0]
]

def d4CACB : List (Fin 8 → ℤ) := [
  ![-1, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 0, 0],
  ![-1, -1, -2, -2, -1, -1, -1, 0],
  ![-1, -1, -1, -2, -1, -1, -1, 0],
  ![0, -1, -1, -2, -1, -1, -1, 0],
  ![0, 1, 1, 2, 1, 1, 1, 0],
  ![1, 1, 1, 2, 1, 1, 1, 0],
  ![1, 1, 2, 2, 1, 1, 1, 0],
  ![-2, -2, -3, -4, -3, -2, -2, -1],
  ![-1, -2, -3, -4, -3, -2, -2, -1],
  ![-1, -2, -2, -4, -3, -2, -2, -1],
  ![-1, -1, -2, -2, -2, -1, -1, -1],
  ![-1, -1, -1, -2, -2, -1, -1, -1],
  ![0, -1, -1, -2, -2, -1, -1, -1],
  ![0, 1, 1, 2, 2, 1, 1, 1],
  ![1, 1, 1, 2, 2, 1, 1, 1],
  ![1, 1, 2, 2, 2, 1, 1, 1],
  ![1, 2, 2, 4, 3, 2, 2, 1],
  ![1, 2, 3, 4, 3, 2, 2, 1],
  ![2, 2, 3, 4, 3, 2, 2, 1]
]

def d4CACBSimple : Fin 4 → (Fin 8 → ℤ) :=
  ![![0, 0, 1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 2, 1, 1, 1, 0],
    ![0, 1, 1, 2, 2, 1, 1, 1]]

theorem relation_to_CA_CB_D4 :
    d4CACB.length = 24 ∧ d4CACB.Nodup ∧
    (CA_roots.length = 6 ∧ CA_roots.Nodup ∧ ∀ r ∈ CA_roots, r ∈ rl) ∧
    (CB_roots.length = 6 ∧ CB_roots.Nodup ∧ ∀ r ∈ CB_roots, r ∈ rl) ∧
    (∀ r ∈ rl, ((1 + a3 + a3 * a3) *ᵥ r = 0) ↔ r ∈ CA_roots) ∧
    (∀ r ∈ rl, ((1 + b3 + b3 * b3) *ᵥ r = 0) ↔ r ∈ CB_roots) ∧
    (∀ r ∈ CA_roots, r ∈ d4CACB) ∧ (∀ r ∈ CB_roots, r ∈ d4CACB) ∧
    (∀ r ∈ d4CACB, r ∈ rl) ∧
    (∀ i : Fin 4, d4CACBSimple i ∈ d4CACB) ∧
    (Matrix.of fun i j => pair (d4CACBSimple i) (d4CACBSimple j)) = d4Cartan ∧
    (d4CACB.all fun r => d4CACB.all fun s => decide (reflVec r s ∈ d4CACB)) = true ∧
    (jointD4Roots.all fun r => d4CACB.all fun s => decide (pair r s = 0 ∧ r ≠ s)) = true := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, by decide +kernel⟩

#print axioms joint_fixed_24
#print axioms joint_D4_system
#print axioms orth_4space_and_omega
#print axioms relation_to_CA_CB_D4

end Physics.Tick.TheJointD4
