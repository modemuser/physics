import Mathlib
import Physics.Particles.ThreeAndFamilies

/-!
# Only the electric charge is universal

**Records:** CRY-1179
**Shows:**
- `constraints_in_rl`: all `20` Higgs roots and `50` colour-difference pairs of Reading A, and all `12` Higgs roots and `32` colour-difference pairs of Reading B, consist of roots in `rl`.
- `only_charge_is_universal_readingA`: `c : Fin 8 → ℚ` vanishes on `hA` and `cdA` iff `∃ t : ℚ, c = t • Q_AQ` (dimension `1`).
- `only_charge_and_BL_readingB`: `c : Fin 8 → ℚ` vanishes on `hB` and `cdB` iff `∃ t₁ t₂ : ℚ, c = t₁ • Q_BQ + t₂ • BL_BQ` (dimension `2`), and `Q_BQ`, `BL_BQ` are linearly independent.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`.
- Transcribed neutral Higgs-type root lists and quark colour-difference pairs (`hA`, `cdA` in Reading A; `hB`, `cdB` in Reading B) from `lib_batch9.py` (all checked to lie in `rl`), plus explicit `7 × 7` and `6 × 6` unimodular inverse witnesses `inv7`, `inv6`.
- This is the definition of the unbroken Cartan charge(s) checked on the roots; nothing about particle masses follows from it.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.OnlyTheChargeIsUniversal

open Matrix Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)

set_option maxHeartbeats 8000000

abbrev Vec8 := Fin 8 → ℤ
abbrev Vec8Q := Fin 8 → ℚ

def E8Q : Matrix (Fin 8) (Fin 8) ℚ := E8.map (Int.castRingHom ℚ)
def pairQ (u v : Vec8Q) : ℚ := u ⬝ᵥ (E8Q *ᵥ v)
def toQ (v : Vec8) (d : ℚ) : Vec8Q := fun k => (v k : ℚ) / d

-- Reading A constraints
def hA : List Vec8 := [
  ![0, -1, 0, -1, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 0],
  ![-1, -2, -2, -3, -2, -1, 0, 0],
  ![-1, -1, -1, -2, -1, -1, 0, 0],
  ![1, 1, 1, 2, 1, 1, 0, 0],
  ![1, 2, 2, 3, 2, 1, 0, 0],
  ![0, 0, 0, 0, -1, -1, -1, 0],
  ![0, 0, 0, 0, 1, 1, 1, 0],
  ![-2, -3, -4, -6, -5, -4, -2, -1],
  ![-1, -3, -3, -5, -4, -3, -2, -1],
  ![-1, -2, -3, -4, -3, -2, -1, -1],
  ![-1, -2, -2, -4, -3, -3, -2, -1],
  ![-1, -1, -2, -3, -2, -2, -1, -1],
  ![0, -1, -1, -2, -1, -1, -1, -1],
  ![0, 1, 1, 2, 1, 1, 1, 1],
  ![1, 1, 2, 3, 2, 2, 1, 1],
  ![1, 2, 2, 4, 3, 3, 2, 1],
  ![1, 2, 3, 4, 3, 2, 1, 1],
  ![1, 3, 3, 5, 4, 3, 2, 1],
  ![2, 3, 4, 6, 5, 4, 2, 1]
]

def cdA : List (Vec8 × Vec8) := [
  (![-1, -1, -2, -2, -1, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0]),
  (![-1, -1, -2, -2, -1, -1, 0, 0], ![-2, -2, -3, -4, -3, -2, -1, -1]),
  (![0, -1, -1, -1, 0, 0, 0, 0], ![1, 0, 1, 1, 1, 1, 1, 0]),
  (![0, -1, -1, -1, 0, 0, 0, 0], ![-1, -2, -2, -3, -2, -1, -1, -1]),
  (![0, 0, 0, 0, 1, 0, 0, 0], ![1, 1, 2, 2, 2, 1, 1, 0]),
  (![0, 0, 0, 0, 1, 0, 0, 0], ![-1, -1, -1, -2, -1, -1, -1, -1]),
  (![-2, -3, -4, -6, -5, -4, -3, -2], ![-1, -2, -3, -4, -3, -3, -2, -1]),
  (![-2, -3, -4, -6, -5, -4, -3, -2], ![0, -1, -1, -2, -2, -2, -1, -1]),
  (![0, -1, 0, -1, -1, -1, 0, 0], ![-1, -2, -2, -3, -2, -2, -1, 0]),
  (![0, -1, 0, -1, -1, -1, 0, 0], ![-2, -3, -3, -5, -4, -3, -2, -1]),
  (![-1, 0, -1, -1, -1, 0, 0, 0], ![0, 1, 0, 1, 1, 1, 1, 1]),
  (![-1, 0, -1, -1, -1, 0, 0, 0], ![1, 2, 2, 3, 2, 2, 2, 1]),
  (![0, 0, 0, 0, 0, 1, 0, 0], ![1, 1, 1, 2, 2, 2, 1, 1]),
  (![0, 0, 0, 0, 0, 1, 0, 0], ![2, 2, 3, 4, 3, 3, 2, 1]),
  (![0, 1, 1, 1, 1, 1, 0, 0], ![1, 2, 2, 3, 3, 2, 1, 1]),
  (![0, 1, 1, 1, 1, 1, 0, 0], ![2, 3, 4, 5, 4, 3, 2, 1]),
  (![1, 1, 1, 1, 0, 0, 0, 0], ![0, 0, -1, -1, -1, -1, -1, 0]),
  (![1, 1, 1, 1, 0, 0, 0, 0], ![-1, -1, -2, -3, -3, -2, -2, -1]),
  (![-1, -1, -1, -2, -2, -1, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]),
  (![-1, -1, -1, -2, -2, -1, -1, 0], ![1, 1, 2, 2, 1, 1, 1, 1]),
  (![-1, -1, -2, -2, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 0]),
  (![-1, -1, -2, -2, -1, 0, 0, 0], ![1, 1, 1, 2, 2, 2, 2, 1]),
  (![-1, 0, -1, -1, 0, 0, 0, 0], ![0, 1, 1, 1, 1, 1, 1, 0]),
  (![-1, 0, -1, -1, 0, 0, 0, 0], ![1, 2, 2, 3, 3, 2, 2, 1]),
  (![0, 0, -1, -1, -1, -1, 0, 0], ![-2, -2, -4, -5, -4, -3, -2, -1]),
  (![0, 0, -1, -1, -1, -1, 0, 0], ![-1, -1, -2, -3, -3, -2, -1, -1]),
  (![-1, -1, -1, -2, -2, -1, 0, 0], ![-2, -2, -3, -4, -3, -2, -1, 0]),
  (![-1, -1, -1, -2, -2, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1]),
  (![0, 0, 0, 0, 1, 1, 0, 0], ![1, 1, 2, 2, 2, 2, 1, 0]),
  (![0, 0, 0, 0, 1, 1, 0, 0], ![2, 2, 3, 4, 4, 3, 2, 1]),
  (![1, 0, 0, 0, 0, 0, 0, 0], ![-1, -2, -3, -4, -3, -2, -2, -1]),
  (![1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, -1, -2, -2, -1, -1, -1]),
  (![0, -1, 0, -1, -1, 0, 0, 0], ![-1, -2, -2, -3, -2, -1, -1, 0]),
  (![0, -1, 0, -1, -1, 0, 0, 0], ![1, 0, 1, 1, 1, 1, 1, 1]),
  (![1, 1, 1, 1, 1, 0, 0, 0], ![-1, -1, -2, -3, -2, -2, -2, -1]),
  (![1, 1, 1, 1, 1, 0, 0, 0], ![0, 0, 0, -1, -1, -1, -1, -1]),
  (![0, 0, 1, 0, 0, 0, 0, 0], ![-1, -1, -1, -2, -1, -1, -1, 0]),
  (![0, 0, 1, 0, 0, 0, 0, 0], ![1, 1, 2, 2, 2, 1, 1, 1]),
  (![0, -1, -1, -2, -2, -2, -1, 0], ![-2, -3, -4, -6, -5, -4, -3, -1]),
  (![0, -1, -1, -2, -2, -2, -1, 0], ![-1, -2, -2, -4, -4, -3, -2, -1]),
  (![-1, 0, -1, 0, 0, 0, 0, 0], ![0, 1, 1, 2, 1, 1, 1, 0]),
  (![-1, 0, -1, 0, 0, 0, 0, 0], ![1, 2, 2, 4, 3, 2, 2, 1]),
  (![0, 0, 0, 1, 1, 1, 0, 0], ![1, 1, 2, 3, 2, 2, 1, 0]),
  (![0, 0, 0, 1, 1, 1, 0, 0], ![2, 2, 3, 5, 4, 3, 2, 1]),
  (![0, 1, 1, 2, 2, 1, 0, 0], ![1, 2, 3, 4, 3, 2, 1, 0]),
  (![0, 1, 1, 2, 2, 1, 0, 0], ![2, 3, 4, 6, 5, 3, 2, 1]),
  (![1, 1, 1, 2, 1, 0, 0, 0], ![-1, -1, -2, -2, -2, -2, -2, -1]),
  (![1, 1, 1, 2, 1, 0, 0, 0], ![0, 0, 0, 0, -1, -1, -1, -1]),
  (![0, 0, 1, 1, 0, 0, 0, 0], ![-1, -1, -1, -1, -1, -1, -1, 0]),
  (![0, 0, 1, 1, 0, 0, 0, 0], ![1, 1, 2, 3, 2, 1, 1, 1])
]

-- Reading B constraints
def hB : List Vec8 := [
  ![-1, -2, -2, -3, -2, -2, -1, 0],
  ![-1, -1, -2, -3, -3, -2, -1, 0],
  ![1, 1, 2, 3, 3, 2, 1, 0],
  ![1, 2, 2, 3, 2, 2, 1, 0],
  ![-1, -2, -2, -3, -2, -2, -2, -1],
  ![-1, -2, -2, -3, -2, -2, -1, -1],
  ![-1, -1, -2, -3, -3, -2, -2, -1],
  ![-1, -1, -2, -3, -3, -2, -1, -1],
  ![1, 1, 2, 3, 3, 2, 1, 1],
  ![1, 1, 2, 3, 3, 2, 2, 1],
  ![1, 2, 2, 3, 2, 2, 1, 1],
  ![1, 2, 2, 3, 2, 2, 2, 1]
]

def cdB : List (Vec8 × Vec8) := [
  (![0, 0, 0, 1, 1, 1, 0, 0], ![0, 0, 1, 1, 1, 1, 0, 0]),
  (![0, 0, 0, 1, 1, 1, 0, 0], ![1, 0, 1, 1, 1, 1, 0, 0]),
  (![0, 1, 1, 2, 2, 1, 0, 0], ![1, 1, 1, 2, 2, 1, 0, 0]),
  (![0, 1, 1, 2, 2, 1, 0, 0], ![1, 1, 2, 2, 2, 1, 0, 0]),
  (![0, 1, 0, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 1, 1, 0, 0]),
  (![0, 1, 0, 1, 1, 1, 0, 0], ![1, 1, 1, 1, 1, 1, 0, 0]),
  (![0, 1, 1, 2, 1, 1, 0, 0], ![1, 1, 1, 2, 1, 1, 0, 0]),
  (![0, 1, 1, 2, 1, 1, 0, 0], ![1, 1, 2, 2, 1, 1, 0, 0]),
  (![0, 0, 0, 1, 1, 1, 1, 0], ![0, 0, 1, 1, 1, 1, 1, 0]),
  (![0, 0, 0, 1, 1, 1, 1, 0], ![1, 0, 1, 1, 1, 1, 1, 0]),
  (![0, 1, 1, 2, 2, 1, 1, 0], ![1, 1, 1, 2, 2, 1, 1, 0]),
  (![0, 1, 1, 2, 2, 1, 1, 0], ![1, 1, 2, 2, 2, 1, 1, 0]),
  (![0, 1, 0, 1, 1, 1, 1, 0], ![0, 1, 1, 1, 1, 1, 1, 0]),
  (![0, 1, 0, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 1, 1, 1, 0]),
  (![0, 1, 1, 2, 1, 1, 1, 0], ![1, 1, 1, 2, 1, 1, 1, 0]),
  (![0, 1, 1, 2, 1, 1, 1, 0], ![1, 1, 2, 2, 1, 1, 1, 0]),
  (![0, 0, 0, 1, 1, 1, 1, 1], ![0, 0, 1, 1, 1, 1, 1, 1]),
  (![0, 0, 0, 1, 1, 1, 1, 1], ![1, 0, 1, 1, 1, 1, 1, 1]),
  (![0, 1, 1, 2, 2, 1, 1, 1], ![1, 1, 1, 2, 2, 1, 1, 1]),
  (![0, 1, 1, 2, 2, 1, 1, 1], ![1, 1, 2, 2, 2, 1, 1, 1]),
  (![0, 1, 0, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 1, 1, 1]),
  (![0, 1, 0, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1]),
  (![0, 1, 1, 2, 1, 1, 1, 1], ![1, 1, 1, 2, 1, 1, 1, 1]),
  (![0, 1, 1, 2, 1, 1, 1, 1], ![1, 1, 2, 2, 1, 1, 1, 1]),
  (![-2, -3, -4, -5, -4, -3, -2, -1], ![-2, -3, -3, -5, -4, -3, -2, -1]),
  (![-2, -3, -4, -5, -4, -3, -2, -1], ![-1, -3, -3, -5, -4, -3, -2, -1]),
  (![-2, -2, -3, -4, -3, -3, -2, -1], ![-1, -2, -3, -4, -3, -3, -2, -1]),
  (![-2, -2, -3, -4, -3, -3, -2, -1], ![-1, -2, -2, -4, -3, -3, -2, -1]),
  (![-2, -2, -4, -5, -4, -3, -2, -1], ![-2, -2, -3, -5, -4, -3, -2, -1]),
  (![-2, -2, -4, -5, -4, -3, -2, -1], ![-1, -2, -3, -5, -4, -3, -2, -1]),
  (![-2, -2, -3, -4, -4, -3, -2, -1], ![-1, -2, -3, -4, -4, -3, -2, -1]),
  (![-2, -2, -3, -4, -4, -3, -2, -1], ![-1, -2, -2, -4, -4, -3, -2, -1])
]

def q3_A : Vec8 := ![0, 0, -1, -3, -2, 0, 0, 1]
def Q_AQ : Vec8Q := toQ q3_A 3

def Q6_B : Vec8 := ![-2, 0, -4, -6, 0, 0, 0, 0]
def BL3_B : Vec8 := ![-2, -3, -4, -6, -3, 0, 0, 0]
def Q_BQ : Vec8Q := toQ Q6_B 6
def BL_BQ : Vec8Q := toQ BL3_B 3

def u1_B : Vec8 := ![1, 0, 2, 3, 0, 0, 0, 0]
def u2_B : Vec8 := ![0, 1, 0, 0, 1, 0, 0, 0]
def u1_BQ : Vec8Q := toQ u1_B 1
def u2_BQ : Vec8Q := toQ u2_B 1

def pivVecsA : Fin 7 → Vec8 := ![
  ![0, -1, 0, -1, 0, 0, 0, 0],
  ![-1, -2, -2, -3, -2, -1, 0, 0],
  ![-1, -1, -1, -2, -1, -1, 0, 0],
  ![0, 0, 0, 0, -1, -1, -1, 0],
  ![-2, -3, -4, -6, -5, -4, -2, -1],
  ![-1, -1, -2, -2, -1, -1, -1, 0],
  ![1, 1, 1, 2, 2, 1, 1, 1]
]

def pivVecsB : Fin 6 → Vec8 := ![
  ![-1, -2, -2, -3, -2, -2, -1, 0],
  ![-1, -1, -2, -3, -3, -2, -1, 0],
  ![-1, -2, -2, -3, -2, -2, -2, -1],
  ![-1, -2, -2, -3, -2, -2, -1, -1],
  ![0, 0, -1, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0]
]

def M7 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![0, -1, -1, 1, 0, 0, 0],
    ![0, -1, 0, 0, 0, 1, 0],
    ![-1, 0, -1, 1, -1, 1, 0],
    ![0, 0, 1, -1, 0, -1, 1],
    ![0, 0, 0, 0, -1, 1, 0],
    ![0, 0, 0, 1, 0, -1, 1],
    ![1, 0, 0, 1, -1, 0, 1]]

def inv7 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![0, 0, 0, 0, -1, -1, 1],
    ![-1, 0, 1, 0, -2, -1, 1],
    ![0, 0, -2, -1, 4, 3, -2],
    ![0, 0, -1, -1, 2, 2, -1],
    ![-1, 1, 1, 0, -3, -1, 1],
    ![-1, 1, 1, 0, -2, -1, 1],
    ![-1, 1, 2, 1, -4, -2, 2]]

def M6 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![0, 0, 1, -1, 0, 1],
    ![0, 0, -1, 0, 0, 1],
    ![0, 0, 1, 0, -1, 0],
    ![0, 0, 1, -1, 1, -1],
    ![-2, 1, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, 0]]

def inv6 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![0, 0, 0, 0, -1, 1],
    ![0, 0, 0, 0, -1, 2],
    ![1, -2, -1, -1, 0, 0],
    ![1, -3, -2, -2, 0, 0],
    ![1, -2, -2, -1, 0, 0],
    ![1, -1, -1, -1, 0, 0]]

def vecToList8 (v : Vec8) : List ℤ := (List.finRange 8).map v

private lemma vecToList8_inj (u v : Vec8) (h : vecToList8 u = vecToList8 v) : u = v := by
  ext i
  have hi : (vecToList8 u).getD i.1 0 = (vecToList8 v).getD i.1 0 := by rw [h]
  fin_cases i <;> exact hi

theorem constraints_in_rl :
    (∀ r ∈ hA, r ∈ rl) ∧
    (∀ p ∈ cdA, p.1 ∈ rl ∧ p.2 ∈ rl) ∧
    (∀ r ∈ hB, r ∈ rl) ∧
    (∀ p ∈ cdB, p.1 ∈ rl ∧ p.2 ∈ rl) := by
  have ha1 : (hA.all fun r => (rl.map vecToList8).contains (vecToList8 r)) = true := by decide +kernel
  have ha2 : (cdA.all fun p => (rl.map vecToList8).contains (vecToList8 p.1) &&
                               (rl.map vecToList8).contains (vecToList8 p.2)) = true := by decide +kernel
  have hb1 : (hB.all fun r => (rl.map vecToList8).contains (vecToList8 r)) = true := by decide +kernel
  have hb2 : (cdB.all fun p => (rl.map vecToList8).contains (vecToList8 p.1) &&
                               (rl.map vecToList8).contains (vecToList8 p.2)) = true := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have h1 := List.all_eq_true.mp ha1 r hr
    rw [List.contains_iff_mem, List.mem_map] at h1
    rcases h1 with ⟨x, hx, heq⟩
    exact vecToList8_inj x r heq ▸ hx
  · intro p hp
    have h1 := List.all_eq_true.mp ha2 p hp
    simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_map] at h1
    rcases h1.1 with ⟨x1, hx1, heq1⟩
    rcases h1.2 with ⟨x2, hx2, heq2⟩
    exact ⟨vecToList8_inj x1 p.1 heq1 ▸ hx1, vecToList8_inj x2 p.2 heq2 ▸ hx2⟩
  · intro r hr
    have h1 := List.all_eq_true.mp hb1 r hr
    rw [List.contains_iff_mem, List.mem_map] at h1
    rcases h1 with ⟨x, hx, heq⟩
    exact vecToList8_inj x r heq ▸ hx
  · intro p hp
    have h1 := List.all_eq_true.mp hb2 p hp
    simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_map] at h1
    rcases h1.1 with ⟨x1, hx1, heq1⟩
    rcases h1.2 with ⟨x2, hx2, heq2⟩
    exact ⟨vecToList8_inj x1 p.1 heq1 ▸ hx1, vecToList8_inj x2 p.2 heq2 ▸ hx2⟩

private lemma E8_symm : E8ᵀ = E8 := by decide +kernel

private lemma pairQ_left_smul (t : ℚ) (u v : Vec8Q) : pairQ u (t • v) = t * pairQ u v := by
  dsimp only [pairQ]
  simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma pairQ_left_add (u v₁ v₂ : Vec8Q) : pairQ u (v₁ + v₂) = pairQ u v₁ + pairQ u v₂ := by
  dsimp only [pairQ]
  simp [Matrix.mulVec_add, dotProduct_add]

private lemma pairQ_left_sub (u v₁ v₂ : Vec8Q) : pairQ u (v₁ - v₂) = pairQ u v₁ - pairQ u v₂ := by
  dsimp only [pairQ]
  simp [Matrix.mulVec_sub, dotProduct_sub]

private lemma pairQ_right_sub (u₁ u₂ v : Vec8Q) : pairQ (u₁ - u₂) v = pairQ u₁ v - pairQ u₂ v := by
  dsimp only [pairQ]
  simp [sub_dotProduct]

private lemma pairQ_toQ_left (r : Vec8) (v : Vec8) (d : ℚ) (_hd : d ≠ 0) :
    pairQ (toQ r 1) (toQ v d) = ((r ⬝ᵥ (E8 *ᵥ v) : ℤ) : ℚ) / d := by
  simp only [pairQ, toQ, E8Q, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
  push_cast
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

private def e8basis (j : Fin 8) : Vec8 := fun k => if k = j then 1 else 0

private lemma pairQ_toQ_basis (v : Vec8) (d : Vec8Q) :
    pairQ (toQ v 1) d = ∑ j : Fin 8, ((v ⬝ᵥ (E8 *ᵥ e8basis j) : ℤ) : ℚ) * d j := by
  have hL : pairQ (toQ v 1) d = ∑ j : Fin 8, (∑ i : Fin 8, (v i : ℚ) * (E8 i j : ℚ)) * d j := by
    simp only [pairQ, toQ, E8Q, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
    simp only [div_one, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    ring
  rw [hL]
  apply Finset.sum_congr rfl; intro j _
  dsimp only [dotProduct, Matrix.mulVec, e8basis]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  push_cast; rfl

private lemma mat_map_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin p) ℤ) :
    A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) = (A * B).map (Int.castRingHom ℚ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]

private lemma q3A_pair_zero :
    (hA.all fun r => r ⬝ᵥ (E8 *ᵥ q3_A) == 0) = true ∧
    (cdA.all fun p => p.1 ⬝ᵥ (E8 *ᵥ q3_A) == p.2 ⬝ᵥ (E8 *ᵥ q3_A)) = true := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private lemma pivA_from_constraints (c : Vec8Q)
    (hh : ∀ r ∈ hA, pairQ (toQ r 1) c = 0)
    (hc : ∀ p ∈ cdA, pairQ (toQ p.1 1) c = pairQ (toQ p.2 1) c) :
    ∀ i : Fin 7, pairQ (toQ (pivVecsA i) 1) c = 0 := by
  intro i
  fin_cases i
  · exact hh (pivVecsA 0) (by decide +kernel)
  · exact hh (pivVecsA 1) (by decide +kernel)
  · exact hh (pivVecsA 2) (by decide +kernel)
  · exact hh (pivVecsA 3) (by decide +kernel)
  · exact hh (pivVecsA 4) (by decide +kernel)
  · have h := hc _ (List.get_mem cdA ⟨0, by decide⟩)
    have hZ : ∀ k : Fin 8, pivVecsA 5 k = (cdA.get ⟨0, by decide⟩).1 k - (cdA.get ⟨0, by decide⟩).2 k := by
      intro k; fin_cases k <;> decide
    have hsub : toQ (pivVecsA 5) 1 =
        toQ (cdA.get ⟨0, by decide⟩).1 1 - toQ (cdA.get ⟨0, by decide⟩).2 1 := by
      ext k; simp only [toQ, div_one, Pi.sub_apply, hZ k, Int.cast_sub]
    change pairQ (toQ (pivVecsA 5) 1) c = 0
    rw [hsub, pairQ_right_sub, h, sub_self]
  · have h := hc _ (List.get_mem cdA ⟨1, by decide⟩)
    have hZ : ∀ k : Fin 8, pivVecsA 6 k = (cdA.get ⟨1, by decide⟩).1 k - (cdA.get ⟨1, by decide⟩).2 k := by
      intro k; fin_cases k <;> decide
    have hsub : toQ (pivVecsA 6) 1 =
        toQ (cdA.get ⟨1, by decide⟩).1 1 - toQ (cdA.get ⟨1, by decide⟩).2 1 := by
      ext k; simp only [toQ, div_one, Pi.sub_apply, hZ k, Int.cast_sub]
    change pairQ (toQ (pivVecsA 6) 1) c = 0
    rw [hsub, pairQ_right_sub, h, sub_self]

theorem only_charge_is_universal_readingA (c : Vec8Q) :
    ((∀ r ∈ hA, pairQ (toQ r 1) c = 0) ∧
     (∀ p ∈ cdA, pairQ (toQ p.1 1) c = pairQ (toQ p.2 1) c)) ↔
    ∃ t : ℚ, c = t • Q_AQ := by
  constructor
  · rintro ⟨hh, hc⟩
    have hpiv := pivA_from_constraints c hh hc
    have hq_piv : ∀ i : Fin 7, pairQ (toQ (pivVecsA i) 1) Q_AQ = 0 := by
      intro i
      have h0 : (pivVecsA i) ⬝ᵥ (E8 *ᵥ q3_A) = 0 := by
        fin_cases i <;> decide +kernel
      rw [Q_AQ, pairQ_toQ_left _ _ 3 (by norm_num), h0]; norm_num
    let t : ℚ := -3 * c 2
    let d : Vec8Q := c - t • Q_AQ
    have hd2 : d 2 = 0 := by
      dsimp [d, t, Q_AQ, toQ, q3_A]; ring
    have hdpiv : ∀ i : Fin 7, pairQ (toQ (pivVecsA i) 1) d = 0 := fun i => by
      rw [pairQ_left_sub, pairQ_left_smul, hpiv i, hq_piv i, mul_zero, sub_zero]
    let drop2 : Fin 7 → Fin 8 := ![0, 1, 3, 4, 5, 6, 7]
    let M7Q : Matrix (Fin 7) (Fin 7) ℚ := M7.map (Int.castRingHom ℚ)
    let inv7Q : Matrix (Fin 7) (Fin 7) ℚ := inv7.map (Int.castRingHom ℚ)
    have hrow : ∀ i : Fin 7, (M7Q *ᵥ (fun j => d (drop2 j))) i = pairQ (toQ (pivVecsA i) 1) d := by
      have hM7_eq : ∀ i j : Fin 7, M7 i j = (pivVecsA i) ⬝ᵥ (E8 *ᵥ e8basis (drop2 j)) := by
        intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
      intro i
      rw [pairQ_toQ_basis]
      dsimp only [M7Q, Matrix.mulVec, dotProduct]
      simp only [Matrix.map_apply, Int.coe_castRingHom, hM7_eq]
      rw [Fin.sum_univ_seven, Fin.sum_univ_eight]
      simp only [drop2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hd2, mul_zero, add_zero]
      dsimp only [dotProduct, Matrix.mulVec]
    have hM7d : M7Q *ᵥ (fun j => d (drop2 j)) = 0 := by
      ext i; rw [hrow i, hdpiv i]; rfl
    have hinv : inv7Q * M7Q = 1 := by
      have hi : inv7 * M7 = 1 := by decide +kernel
      calc inv7Q * M7Q = (inv7 * M7).map (Int.castRingHom ℚ) := mat_map_mul inv7 M7
        _ = (1 : Matrix (Fin 7) (Fin 7) ℤ).map (Int.castRingHom ℚ) := by rw [hi]
        _ = 1 := by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hd_drop : (fun j => d (drop2 j)) = 0 := by
      calc (fun j => d (drop2 j)) = (1 : Matrix (Fin 7) (Fin 7) ℚ) *ᵥ (fun j => d (drop2 j)) := (one_mulVec _).symm
        _ = (inv7Q * M7Q) *ᵥ (fun j => d (drop2 j)) := by rw [hinv]
        _ = inv7Q *ᵥ (M7Q *ᵥ (fun j => d (drop2 j))) := (mulVec_mulVec _ _ _).symm
        _ = inv7Q *ᵥ 0 := by rw [hM7d]
        _ = 0 := mulVec_zero _
    have hd0 : d = 0 := by
      ext k
      fin_cases k
      · exact congrFun hd_drop 0
      · exact congrFun hd_drop 1
      · exact hd2
      · exact congrFun hd_drop 2
      · exact congrFun hd_drop 3
      · exact congrFun hd_drop 4
      · exact congrFun hd_drop 5
      · exact congrFun hd_drop 6
    refine ⟨t, ?_⟩
    ext k
    have hdk := congrFun hd0 k
    dsimp [d] at hdk
    simp only [Pi.smul_apply, smul_eq_mul] at hdk ⊢
    linarith
  · rintro ⟨t, rfl⟩
    refine ⟨?_, ?_⟩
    · intro r hr
      have h0 : r ⬝ᵥ (E8 *ᵥ q3_A) = 0 :=
        beq_iff_eq.mp (List.all_eq_true.mp q3A_pair_zero.1 r hr)
      rw [pairQ_left_smul, Q_AQ, pairQ_toQ_left _ _ 3 (by norm_num), h0]; norm_num
    · intro p hp
      have heq : p.1 ⬝ᵥ (E8 *ᵥ q3_A) = p.2 ⬝ᵥ (E8 *ᵥ q3_A) :=
        beq_iff_eq.mp (List.all_eq_true.mp q3A_pair_zero.2 p hp)
      rw [pairQ_left_smul, pairQ_left_smul, Q_AQ,
          pairQ_toQ_left _ _ 3 (by norm_num), pairQ_toQ_left _ _ 3 (by norm_num), heq]

-- Reading B proofs
private lemma QB_BL_pair_zero :
    (hB.all fun r => r ⬝ᵥ (E8 *ᵥ Q6_B) == 0) = true ∧
    (cdB.all fun p => p.1 ⬝ᵥ (E8 *ᵥ Q6_B) == p.2 ⬝ᵥ (E8 *ᵥ Q6_B)) = true ∧
    (hB.all fun r => r ⬝ᵥ (E8 *ᵥ BL3_B) == 0) = true ∧
    (cdB.all fun p => p.1 ⬝ᵥ (E8 *ᵥ BL3_B) == p.2 ⬝ᵥ (E8 *ᵥ BL3_B)) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma pivB_from_constraints (c : Vec8Q)
    (hh : ∀ r ∈ hB, pairQ (toQ r 1) c = 0)
    (hc : ∀ p ∈ cdB, pairQ (toQ p.1 1) c = pairQ (toQ p.2 1) c) :
    ∀ i : Fin 6, pairQ (toQ (pivVecsB i) 1) c = 0 := by
  intro i
  fin_cases i
  · exact hh (pivVecsB 0) (by decide +kernel)
  · exact hh (pivVecsB 1) (by decide +kernel)
  · exact hh (pivVecsB 2) (by decide +kernel)
  · exact hh (pivVecsB 3) (by decide +kernel)
  · have h := hc _ (List.get_mem cdB ⟨0, by decide⟩)
    have hZ : ∀ k : Fin 8, pivVecsB 4 k = (cdB.get ⟨0, by decide⟩).1 k - (cdB.get ⟨0, by decide⟩).2 k := by
      intro k; fin_cases k <;> decide
    have hsub : toQ (pivVecsB 4) 1 =
        toQ (cdB.get ⟨0, by decide⟩).1 1 - toQ (cdB.get ⟨0, by decide⟩).2 1 := by
      ext k; simp only [toQ, div_one, Pi.sub_apply, hZ k, Int.cast_sub]
    change pairQ (toQ (pivVecsB 4) 1) c = 0
    rw [hsub, pairQ_right_sub, h, sub_self]
  · have h := hc _ (List.get_mem cdB ⟨1, by decide⟩)
    have hZ : ∀ k : Fin 8, pivVecsB 5 k = (cdB.get ⟨1, by decide⟩).1 k - (cdB.get ⟨1, by decide⟩).2 k := by
      intro k; fin_cases k <;> decide
    have hsub : toQ (pivVecsB 5) 1 =
        toQ (cdB.get ⟨1, by decide⟩).1 1 - toQ (cdB.get ⟨1, by decide⟩).2 1 := by
      ext k; simp only [toQ, div_one, Pi.sub_apply, hZ k, Int.cast_sub]
    change pairQ (toQ (pivVecsB 5) 1) c = 0
    rw [hsub, pairQ_right_sub, h, sub_self]

theorem only_charge_and_BL_readingB (c : Vec8Q) :
    ((∀ r ∈ hB, pairQ (toQ r 1) c = 0) ∧
     (∀ p ∈ cdB, pairQ (toQ p.1 1) c = pairQ (toQ p.2 1) c)) ↔
    ∃ t₁ t₂ : ℚ, c = t₁ • Q_BQ + t₂ • BL_BQ := by
  constructor
  · rintro ⟨hh, hc⟩
    have hpiv := pivB_from_constraints c hh hc
    have hQ_piv : ∀ i : Fin 6, pairQ (toQ (pivVecsB i) 1) Q_BQ = 0 := fun i => by
      have h0 : (pivVecsB i) ⬝ᵥ (E8 *ᵥ Q6_B) = 0 := by fin_cases i <;> decide +kernel
      rw [Q_BQ, pairQ_toQ_left _ _ 6 (by norm_num), h0]; norm_num
    have hBL_piv : ∀ i : Fin 6, pairQ (toQ (pivVecsB i) 1) BL_BQ = 0 := fun i => by
      have h0 : (pivVecsB i) ⬝ᵥ (E8 *ᵥ BL3_B) = 0 := by fin_cases i <;> decide +kernel
      rw [BL_BQ, pairQ_toQ_left _ _ 3 (by norm_num), h0]; norm_num
    have hu1_eq : u1_BQ = (-3 : ℚ) • Q_BQ := by
      ext k; fin_cases k <;> (dsimp [u1_BQ, Q_BQ, toQ, u1_B, Q6_B]; norm_num)
    have hu2_eq : u2_BQ = (2 : ℚ) • Q_BQ - BL_BQ := by
      ext k; fin_cases k <;> (dsimp [u2_BQ, Q_BQ, BL_BQ, toQ, u2_B, Q6_B, BL3_B]; norm_num)
    let a : ℚ := c 0
    let b : ℚ := c 1
    let d : Vec8Q := c - (a • u1_BQ + b • u2_BQ)
    have hd01 : d 0 = 0 ∧ d 1 = 0 := by
      constructor <;> (dsimp [d, a, b, u1_BQ, u2_BQ, toQ, u1_B, u2_B]; ring)
    have hdpiv : ∀ i : Fin 6, pairQ (toQ (pivVecsB i) 1) d = 0 := fun i => by
      rw [pairQ_left_sub, pairQ_left_add, pairQ_left_smul, pairQ_left_smul,
          hu1_eq, hu2_eq, pairQ_left_smul, pairQ_left_sub, pairQ_left_smul,
          hpiv i, hQ_piv i, hBL_piv i]
      ring
    let drop01 : Fin 6 → Fin 8 := ![2, 3, 4, 5, 6, 7]
    let M6Q : Matrix (Fin 6) (Fin 6) ℚ := M6.map (Int.castRingHom ℚ)
    let inv6Q : Matrix (Fin 6) (Fin 6) ℚ := inv6.map (Int.castRingHom ℚ)
    have hrow : ∀ i : Fin 6, (M6Q *ᵥ (fun j => d (drop01 j))) i = pairQ (toQ (pivVecsB i) 1) d := by
      have hM6_eq : ∀ i j : Fin 6, M6 i j = (pivVecsB i) ⬝ᵥ (E8 *ᵥ e8basis (drop01 j)) := by
        intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
      intro i
      rw [pairQ_toQ_basis]
      dsimp only [M6Q, Matrix.mulVec, dotProduct]
      simp only [Matrix.map_apply, Int.coe_castRingHom, hM6_eq]
      rw [Fin.sum_univ_six, Fin.sum_univ_eight]
      simp only [drop01, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hd01.1, hd01.2, mul_zero, zero_add]
      dsimp only [dotProduct, Matrix.mulVec]
    have hM6d : M6Q *ᵥ (fun j => d (drop01 j)) = 0 := by
      ext i; rw [hrow i, hdpiv i]; rfl
    have hinv : inv6Q * M6Q = 1 := by
      have hi : inv6 * M6 = 1 := by decide +kernel
      calc inv6Q * M6Q = (inv6 * M6).map (Int.castRingHom ℚ) := mat_map_mul inv6 M6
        _ = (1 : Matrix (Fin 6) (Fin 6) ℤ).map (Int.castRingHom ℚ) := by rw [hi]
        _ = 1 := by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hd_drop : (fun j => d (drop01 j)) = 0 := by
      calc (fun j => d (drop01 j)) = (1 : Matrix (Fin 6) (Fin 6) ℚ) *ᵥ (fun j => d (drop01 j)) := (one_mulVec _).symm
        _ = (inv6Q * M6Q) *ᵥ (fun j => d (drop01 j)) := by rw [hinv]
        _ = inv6Q *ᵥ (M6Q *ᵥ (fun j => d (drop01 j))) := (mulVec_mulVec _ _ _).symm
        _ = inv6Q *ᵥ 0 := by rw [hM6d]
        _ = 0 := mulVec_zero _
    have hd0 : d = 0 := by
      ext k
      fin_cases k
      · exact hd01.1
      · exact hd01.2
      · exact congrFun hd_drop 0
      · exact congrFun hd_drop 1
      · exact congrFun hd_drop 2
      · exact congrFun hd_drop 3
      · exact congrFun hd_drop 4
      · exact congrFun hd_drop 5
    refine ⟨-3 * a + 2 * b, -b, ?_⟩
    ext k
    have hdk := congrFun hd0 k
    have h1k := congrFun hu1_eq k
    have h2k := congrFun hu2_eq k
    dsimp [d] at hdk
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdk h1k h2k ⊢
    rw [h1k, h2k] at hdk
    linarith
  · rintro ⟨t₁, t₂, rfl⟩
    refine ⟨?_, ?_⟩
    · intro r hr
      have hQ : r ⬝ᵥ (E8 *ᵥ Q6_B) = 0 := beq_iff_eq.mp (List.all_eq_true.mp QB_BL_pair_zero.1 r hr)
      have hB : r ⬝ᵥ (E8 *ᵥ BL3_B) = 0 := beq_iff_eq.mp (List.all_eq_true.mp QB_BL_pair_zero.2.2.1 r hr)
      rw [pairQ_left_add, pairQ_left_smul, pairQ_left_smul,
          Q_BQ, BL_BQ, pairQ_toQ_left _ _ 6 (by norm_num), pairQ_toQ_left _ _ 3 (by norm_num),
          hQ, hB]; norm_num
    · intro p hp
      have hQ : p.1 ⬝ᵥ (E8 *ᵥ Q6_B) = p.2 ⬝ᵥ (E8 *ᵥ Q6_B) :=
        beq_iff_eq.mp (List.all_eq_true.mp QB_BL_pair_zero.2.1 p hp)
      have hB : p.1 ⬝ᵥ (E8 *ᵥ BL3_B) = p.2 ⬝ᵥ (E8 *ᵥ BL3_B) :=
        beq_iff_eq.mp (List.all_eq_true.mp QB_BL_pair_zero.2.2.2 p hp)
      rw [pairQ_left_add, pairQ_left_add, pairQ_left_smul, pairQ_left_smul,
          pairQ_left_smul, pairQ_left_smul, Q_BQ, BL_BQ,
          pairQ_toQ_left _ _ 6 (by norm_num), pairQ_toQ_left _ _ 6 (by norm_num),
          pairQ_toQ_left _ _ 3 (by norm_num), pairQ_toQ_left _ _ 3 (by norm_num), hQ, hB]

theorem Q_BL_linearly_independent (t₁ t₂ : ℚ) (h : t₁ • Q_BQ + t₂ • BL_BQ = 0) :
    t₁ = 0 ∧ t₂ = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  dsimp [Q_BQ, BL_BQ, toQ, Q6_B, BL3_B] at h0 h1
  constructor <;> linarith

#print axioms constraints_in_rl
#print axioms only_charge_is_universal_readingA
#print axioms only_charge_and_BL_readingB
#print axioms Q_BL_linearly_independent

end Physics.Tick.OnlyTheChargeIsUniversal
