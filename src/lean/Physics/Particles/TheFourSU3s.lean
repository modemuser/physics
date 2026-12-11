import Mathlib
import Physics.Particles.ThreeAndFamilies

/-!
# The four SU(3)s and trinification

**Records:** CRY-1123
**Shows:**
- `quad_Qold_orthogonal_A2s`: each of the four `A_2` factors has `6` distinct roots in `rl`, the `A_2` Cartan matrix on its simple pair, reflection closure, and pairwise `pair r s = 0` between distinct factors (`24` distinct adjoint roots in total).
- `trinification_24_plus_8x27`: the residue map `t4 : (Fin 8 → ℤ) → Fin 4 → ZMod 3` splits `rl` into `24` roots at `(0,0,0,0)` (exactly `adj24`) and `27` roots in each of the `8` stated classes (`24 + 8 * 27 = 240`), with `0` roots outside those `9` classes.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`.
- Transcribed `Q_old` four `A_2` lists and simple pairs from `sims/earlier stage/DataDump/dump_A5_A11.py`.
- Reading B `Q_old` only (`11200` quad enumeration and `W^5/H^5` orbits stay computed in `CRY-1098`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.TheFourSU3s

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)

set_option maxHeartbeats 2000000

def a2Factor0 : List (Fin 8 → ℤ) := [
  ![-1, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 0, 0]
]
def a2Factor1 : List (Fin 8 → ℤ) := [
  ![0, -1, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0],
  ![-1, -2, -2, -3, -3, -3, -2, -1],
  ![-1, -1, -2, -3, -3, -3, -2, -1],
  ![1, 1, 2, 3, 3, 3, 2, 1],
  ![1, 2, 2, 3, 3, 3, 2, 1]
]
def a2Factor2 : List (Fin 8 → ℤ) := [
  ![0, 0, 0, 0, -1, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0],
  ![-2, -3, -4, -6, -5, -3, -2, -1],
  ![-2, -3, -4, -6, -4, -3, -2, -1],
  ![2, 3, 4, 6, 4, 3, 2, 1],
  ![2, 3, 4, 6, 5, 3, 2, 1]
]
def a2Factor3 : List (Fin 8 → ℤ) := [
  ![0, 0, 0, 0, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, -1, -1],
  ![0, 0, 0, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 1, 1]
]

def a2Factor (k : Fin 4) : List (Fin 8 → ℤ) :=
  match k.val with
  | 0 => a2Factor0 | 1 => a2Factor1 | 2 => a2Factor2 | _ => a2Factor3

def simpPair (k : Fin 4) : (Fin 8 → ℤ) × (Fin 8 → ℤ) :=
  match k.val with
  | 0 => (![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0])
  | 1 => (![0, 1, 0, 0, 0, 0, 0, 0], ![1, 1, 2, 3, 3, 3, 2, 1])
  | 2 => (![0, 0, 0, 0, 1, 0, 0, 0], ![2, 3, 4, 6, 4, 3, 2, 1])
  | _ => (![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1])

def adj24 : List (Fin 8 → ℤ) := a2Factor0 ++ a2Factor1 ++ a2Factor2 ++ a2Factor3
def a2Cartan : Matrix (Fin 2) (Fin 2) ℤ := ![![2, -1], ![-1, 2]]

theorem quad_Qold_orthogonal_A2s :
    (∀ k : Fin 4, (a2Factor k).length = 6 ∧ (a2Factor k).Nodup ∧ (∀ r ∈ a2Factor k, r ∈ rl) ∧
      (simpPair k).1 ∈ a2Factor k ∧ (simpPair k).2 ∈ a2Factor k ∧
      pair (simpPair k).1 (simpPair k).1 = 2 ∧ pair (simpPair k).2 (simpPair k).2 = 2 ∧
      pair (simpPair k).1 (simpPair k).2 = -1 ∧
      (∀ r ∈ a2Factor k, ∀ s ∈ a2Factor k, s - pair s r • r ∈ a2Factor k)) ∧
    (∀ i j : Fin 4, i ≠ j → ∀ r ∈ a2Factor i, ∀ s ∈ a2Factor j, pair r s = 0) ∧
    (adj24.length = 24 ∧ adj24.Nodup) := by
  refine ⟨?_, ?_, by decide⟩
  · intro k; fin_cases k <;> decide +kernel
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide +kernel

def t4 (r : Fin 8 → ℤ) : Fin 4 → ZMod 3 :=
  fun k => ((pair r (simpPair k).1 - pair r (simpPair k).2 : ℤ) : ZMod 3)

def cls0 : Fin 4 → ZMod 3 := ![0, 0, 0, 0]
def cls1a : Fin 4 → ZMod 3 := ![0, 1, 1, 1]
def cls1b : Fin 4 → ZMod 3 := ![0, 2, 2, 2]
def cls2a : Fin 4 → ZMod 3 := ![1, 1, 0, 2]
def cls2b : Fin 4 → ZMod 3 := ![2, 2, 0, 1]
def cls3a : Fin 4 → ZMod 3 := ![1, 0, 2, 1]
def cls3b : Fin 4 → ZMod 3 := ![2, 0, 1, 2]
def cls4a : Fin 4 → ZMod 3 := ![1, 2, 1, 0]
def cls4b : Fin 4 → ZMod 3 := ![2, 1, 2, 0]

def nineClasses : List (Fin 4 → ZMod 3) :=
  [cls0, cls1a, cls1b, cls2a, cls2b, cls3a, cls3b, cls4a, cls4b]

theorem trinification_24_plus_8x27 :
    (rl.filter (fun r => decide (t4 r = cls0))).length = 24 ∧
    (∀ r ∈ rl, t4 r = cls0 ↔ r ∈ adj24) ∧
    (rl.filter (fun r => decide (t4 r = cls1a))).length = 27 ∧
    (rl.filter (fun r => decide (t4 r = cls1b))).length = 27 ∧
    (rl.filter (fun r => decide (t4 r = cls2a))).length = 27 ∧
    (rl.filter (fun r => decide (t4 r = cls2b))).length = 27 ∧
    (rl.filter (fun r => decide (t4 r = cls3a))).length = 27 ∧
    (rl.filter (fun r => decide (t4 r = cls3b))).length = 27 ∧
    (rl.filter (fun r => decide (t4 r = cls4a))).length = 27 ∧
    (rl.filter (fun r => decide (t4 r = cls4b))).length = 27 ∧
    (∀ r ∈ rl, t4 r ∈ nineClasses) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms quad_Qold_orthogonal_A2s
#print axioms trinification_24_plus_8x27

end Physics.Particles.TheFourSU3s
