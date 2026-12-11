import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.HubLessTurn

/-!
# The tick's clock of five is E13's restricted to E8

**Records:** CRY-1210
**Shows:**
- `stay20_exact`: `stay20.length = 20`, `stay20.Nodup`, `stay20 ⊆ rl`, and for every `r ∈ rl`, `H13 ^ 6 *ᵥ embed13 r` stays in `E8` (`coords 8..12 = 0`) iff `r ∈ stay20`.
- `H13_pow6_eq_H8_pow6_on_stay20`: for every `r ∈ stay20`, `(H13 ^ 6) *ᵥ embed13 r = embed13 ((H ^ 6) *ᵥ r)`.
- `stay40_exact`: `stay40.length = 40`, `stay40.Nodup`, `stay40 ⊆ rl`, and for every `r ∈ rl`, `H13 ^ 3 *ᵥ embed13 r` stays in `E8` (`coords 8..12 = 0`) iff `r ∈ stay40`.
- `H13_pow3_eq_H8_pow3_on_stay40`: for every `r ∈ stay40`, `(H13 ^ 3) *ᵥ embed13 r = embed13 ((H ^ 3) *ᵥ r)`.
**Does not show:**
- `ThreeAndFamilies.rl` (`240` certified `E8` roots) and `HubLessTurn.H` (`H_8`), `HubLessTurn.H3`, `HubLessTurn.H6`.
- Explicit `13 × 13` matrix `H13` and its intermediate powers `H13_2, H13_3, H13_6`, plus the explicit lists `stay20` (`20` roots) and `stay40` (`40` roots).
- Conjugacy `g8 W g8⁻¹ = H` (proved in `earlier stage/Hub Less Conjugate To Tick` and `earlier stage/TheArmsRing`).
- Cycle type on all `240` roots for `W^6` vs `H^6`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TheTicksClockIsThirteens

open Matrix
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.HubLessTurn (H H3 H6)

set_option maxHeartbeats 8000000

def H13 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0]

def H13_2 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0]

def H13_3 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, -1, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]

def H13_6 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 1;
     0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0]

private lemma H13_pow_2 : H13 ^ 2 = H13_2 := by
  rw [pow_two]; decide +kernel
private lemma H13_pow_3 : H13 ^ 3 = H13_3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, H13_pow_2]; decide +kernel
private lemma H13_pow_6 : H13 ^ 6 = H13_6 := by
  rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, H13_pow_3]; decide +kernel

private lemma H8_pow_3 : H ^ 3 = H3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one]
  decide +kernel

private lemma H8_pow_6 : H ^ 6 = H6 := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, pow_add, pow_one]
  decide +kernel

def embed13 (r : Fin 8 → ℤ) (i : Fin 13) : ℤ :=
  if h : i.1 < 8 then r ⟨i.1, h⟩ else 0

def inE8 (v : Fin 13 → ℤ) : Bool :=
  v 8 == 0 && v 9 == 0 && v 10 == 0 && v 11 == 0 && v 12 == 0

def stay20 : List (Fin 8 → ℤ) := [
  ![-1, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0],
  ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0],
  ![-1, -1, -1, -1, 0, 0, 0, 0], ![-1, 0, -1, -1, 0, 0, 0, 0],
  ![0, -1, -1, -1, 0, 0, 0, 0], ![0, -1, 0, -1, 0, 0, 0, 0],
  ![0, 0, -1, -1, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 0], ![0, 1, 1, 1, 0, 0, 0, 0],
  ![1, 0, 1, 1, 0, 0, 0, 0], ![1, 1, 1, 1, 0, 0, 0, 0]
]

def stay40 : List (Fin 8 → ℤ) := [
  ![-1, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0],
  ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0],
  ![-1, -1, -1, -1, -1, -1, -1, 0], ![-1, 0, -1, -1, -1, -1, -1, 0],
  ![0, -1, -1, -1, -1, -1, -1, 0], ![0, -1, 0, -1, -1, -1, -1, 0],
  ![0, 0, -1, -1, -1, -1, -1, 0], ![0, 0, 0, -1, -1, -1, -1, 0],
  ![0, 0, 0, 1, 1, 1, 1, 0], ![0, 0, 1, 1, 1, 1, 1, 0],
  ![0, 1, 0, 1, 1, 1, 1, 0], ![0, 1, 1, 1, 1, 1, 1, 0],
  ![1, 0, 1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 1, 1, 1, 0],
  ![-1, -1, -2, -2, -2, -2, -2, -1], ![-1, -1, -1, -2, -2, -2, -2, -1],
  ![-1, -1, -1, -1, -1, -1, -1, -1], ![-1, 0, -1, -1, -1, -1, -1, -1],
  ![0, -1, -1, -2, -2, -2, -2, -1], ![0, -1, -1, -1, -1, -1, -1, -1],
  ![0, -1, 0, -1, -1, -1, -1, -1], ![0, 0, -1, -1, -1, -1, -1, -1],
  ![0, 0, 0, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 1, 1, 1, 1],
  ![0, 0, 1, 1, 1, 1, 1, 1], ![0, 1, 0, 1, 1, 1, 1, 1],
  ![0, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 2, 2, 2, 2, 1],
  ![1, 0, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2, 2, 1]
]

private lemma stay20_len : stay20.length = 20 := by decide
private lemma stay20_nodup : stay20.Nodup := by decide +kernel
private lemma stay20_sub_rl : (stay20.all (fun r => rl.contains r)) = true := by decide +kernel
private lemma stay20_iff_rl :
    (rl.all (fun r => inE8 (H13_6 *ᵥ embed13 r) == stay20.contains r)) = true := by
  decide +kernel

theorem stay20_exact :
    stay20.length = 20 ∧ stay20.Nodup ∧ (∀ r ∈ stay20, r ∈ rl) ∧
    (∀ r ∈ rl, inE8 ((H13 ^ 6) *ᵥ embed13 r) = true ↔ r ∈ stay20) := by
  refine ⟨stay20_len, stay20_nodup, ?_, ?_⟩
  · intro r hr
    have h := List.all_eq_true.mp stay20_sub_rl r hr
    exact List.contains_iff_mem.mp h
  · intro r hr
    rw [H13_pow_6]
    have h := List.all_eq_true.mp stay20_iff_rl r hr
    rw [beq_iff_eq] at h
    rw [h, List.contains_iff_mem]

theorem H13_pow6_eq_H8_pow6_on_stay20 :
    ∀ r ∈ stay20, (H13 ^ 6) *ᵥ embed13 r = embed13 ((H ^ 6) *ᵥ r) := by
  rw [H13_pow_6, H8_pow_6]
  decide +kernel

private lemma stay40_len : stay40.length = 40 := by decide
private lemma stay40_nodup : stay40.Nodup := by decide +kernel
private lemma stay40_sub_rl : (stay40.all (fun r => rl.contains r)) = true := by decide +kernel
private lemma stay40_iff_rl :
    (rl.all (fun r => inE8 (H13_3 *ᵥ embed13 r) == stay40.contains r)) = true := by
  decide +kernel

theorem stay40_exact :
    stay40.length = 40 ∧ stay40.Nodup ∧ (∀ r ∈ stay40, r ∈ rl) ∧
    (∀ r ∈ rl, inE8 ((H13 ^ 3) *ᵥ embed13 r) = true ↔ r ∈ stay40) := by
  refine ⟨stay40_len, stay40_nodup, ?_, ?_⟩
  · intro r hr
    have h := List.all_eq_true.mp stay40_sub_rl r hr
    exact List.contains_iff_mem.mp h
  · intro r hr
    rw [H13_pow_3]
    have h := List.all_eq_true.mp stay40_iff_rl r hr
    rw [beq_iff_eq] at h
    rw [h, List.contains_iff_mem]

theorem H13_pow3_eq_H8_pow3_on_stay40 :
    ∀ r ∈ stay40, (H13 ^ 3) *ᵥ embed13 r = embed13 ((H ^ 3) *ᵥ r) := by
  rw [H13_pow_3, H8_pow_3]
  decide +kernel

#print axioms stay20_exact
#print axioms H13_pow6_eq_H8_pow6_on_stay20
#print axioms stay40_exact
#print axioms H13_pow3_eq_H8_pow3_on_stay40

end Physics.SpaceTime.TheTicksClockIsThirteens
