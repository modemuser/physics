import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame

/-!
# Charge in Ticks (`ChargeInTicks`)

**Records:** CRY-1637
**Shows:**
- Proves the main results (seDual_coord_eq, soDual_coord_eq, sumEven_eq_dotV8, sumOdd_eq_dotV8, y5_diff_formula, all_240_charge_fast, charge_in_ticks) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ChargeInTicks

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot
open Physics.Tick.ClassesInTheTicksFrame

/-- Even-tick bit sum `S_e r = ∑_{k<15} bit r (2k)`. -/
def sumEven (r : Vec8) : ℤ :=
  ∑ k : Fin 15, bit r ⟨2 * k.1, by omega⟩

/-- Odd-tick bit sum `S_o r = ∑_{k<15} bit r (2k + 1)`. -/
def sumOdd (r : Vec8) : ℤ :=
  ∑ k : Fin 15, bit r ⟨2 * k.1 + 1, by omega⟩

/-- Precomputed `V8` dual covector for `sumEven` (`∑_{k<15} thetaDualV8 (2k)`). -/
def seDualV8 : V8 := ⟨-1, 6, -1, 3, -8, 7, -8, 7⟩

/-- Precomputed `V8` dual covector for `sumOdd` (`∑_{k<15} thetaDualV8 (2k+1)`). -/
def soDualV8 : V8 := ⟨-1, -9, -1, 3, 7, -8, 7, -8⟩

private lemma seDual_coord_eq :
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1, by omega⟩).x0) = seDualV8.x0 ∧
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1, by omega⟩).x1) = seDualV8.x1 ∧
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1, by omega⟩).x2) = seDualV8.x2 ∧
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1, by omega⟩).x3) = seDualV8.x3 ∧
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1, by omega⟩).x4) = seDualV8.x4 ∧
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1, by omega⟩).x5) = seDualV8.x5 ∧
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1, by omega⟩).x6) = seDualV8.x6 ∧
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1, by omega⟩).x7) = seDualV8.x7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private lemma soDual_coord_eq :
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1 + 1, by omega⟩).x0) = soDualV8.x0 ∧
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1 + 1, by omega⟩).x1) = soDualV8.x1 ∧
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1 + 1, by omega⟩).x2) = soDualV8.x2 ∧
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1 + 1, by omega⟩).x3) = soDualV8.x3 ∧
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1 + 1, by omega⟩).x4) = soDualV8.x4 ∧
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1 + 1, by omega⟩).x5) = soDualV8.x5 ∧
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1 + 1, by omega⟩).x6) = soDualV8.x6 ∧
    (∑ k : Fin 15, (thetaDualV8 ⟨2 * k.1 + 1, by omega⟩).x7) = soDualV8.x7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

lemma sumEven_eq_dotV8 (r : Vec8) : sumEven r = dotV8 (toV8 r) seDualV8 := by
  unfold sumEven
  have hbit : ∀ k : Fin 15, bit r ⟨2 * k.1, by omega⟩ = dotV8 (toV8 r) (thetaDualV8 ⟨2 * k.1, by omega⟩) :=
    fun k => bit_eq_dotV8 r ⟨2 * k.1, by omega⟩
  simp only [hbit, dotV8, Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := seDual_coord_eq
  rw [c0, c1, c2, c3, c4, c5, c6, c7]

lemma sumOdd_eq_dotV8 (r : Vec8) : sumOdd r = dotV8 (toV8 r) soDualV8 := by
  unfold sumOdd
  have hbit : ∀ k : Fin 15, bit r ⟨2 * k.1 + 1, by omega⟩ = dotV8 (toV8 r) (thetaDualV8 ⟨2 * k.1 + 1, by omega⟩) :=
    fun k => bit_eq_dotV8 r ⟨2 * k.1 + 1, by omega⟩
  simp only [hbit, dotV8, Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := soDual_coord_eq
  rw [c0, c1, c2, c3, c4, c5, c6, c7]

/-- Scaled weak isospin `10 * T3 = y5 r 3 - y5 r 4` (`= 5 * (y_3 - y_4)`). -/
def tenT3 (r : Vec8) : ℤ := y5 r 3 - y5 r 4

/-- Scaled hypercharge `6 * Y = -daySum r`. -/
def sixY (r : Vec8) : ℤ := -daySum r

/-- Scaled electric charge `30 * Q = 3 * tenT3 + 5 * sixY`. -/
def thirtyQ (r : Vec8) : ℤ := 3 * tenT3 r + 5 * sixY r

private lemma y5_diff_formula (r : Vec8) :
    3 * (y5 r 3 - y5 r 4) = dotV8 (toV8 r) seDualV8 - dotV8 (toV8 r) soDualV8 := by
  have h3 : y5 r 3 = -r 0 + r 1 - r 2 + 3 * r 3 - 3 * r 4 + 2 * r 5 - 3 * r 6 + 2 * r 7 := by
    rw [y5, pair]
    have hc : ∀ j : Fin 8, (E8 *ᵥ c5Tick 3) j = ![-1, 1, -1, 3, -3, 2, -3, 2] j := by
      intro j; fin_cases j <;> decide
    simp only [dotProduct, Fin.sum_univ_eight, hc]
    norm_num; ring
  have h4 : y5 r 4 = -r 0 - 4 * r 1 - r 2 + 3 * r 3 + 2 * r 4 - 3 * r 5 + 2 * r 6 - 3 * r 7 := by
    rw [y5, pair]
    have hc : ∀ j : Fin 8, (E8 *ᵥ c5Tick 4) j = ![-1, -4, -1, 3, 2, -3, 2, -3] j := by
      intro j; fin_cases j <;> decide
    simp only [dotProduct, Fin.sum_univ_eight, hc]
    norm_num; ring
  rw [h3, h4]
  simp only [dotV8, toV8, seDualV8, soDualV8]
  ring

private def chargeTableOkV8 (u : V8) : Bool :=
  let Se := dotV8 u seDualV8
  let So := dotV8 u soDualV8
  let sY := -(Se + So)
  let tT := Se - So
  let q15 := -(2 * Se + 3 * So)
  decide (q15 * 2 = tT + 5 * sY)

private lemma all_240_charge_fast :
    rl.all (fun r => chargeTableOkV8 (toV8 r)) = true := by
  decide +kernel

/-- **Main theorem (`Q1`, `CRY-1567`):**
    For EVERY vector `r : Vec8` (hence every E8 root):
    1. `sumEven r + sumOdd r = daySum r`, so `6 * Y = -(sumEven r + sumOdd r)`.
    2. `3 * tenT3 r = sumEven r - sumOdd r` (`30 * T3 = S_e - S_o`).
    3. `thirtyQ r = -2 * (2 * sumEven r + 3 * sumOdd r)` (`15 * Q = -(2 S_e + 3 S_o)`).
    4. Conversely `sumEven r = -3 * (sixY r / 6) ...` in cleared integer form:
       `2 * sumEven r = sixY_neg + ...` i.e. `2 * sumEven r = 3 * tenT3 r - sixY r` and
       `2 * sumOdd r = -3 * tenT3 r - sixY r`. -/
theorem charge_in_ticks (r : Vec8) :
    sumEven r + sumOdd r = daySum r ∧
    sixY r = -(sumEven r + sumOdd r) ∧
    3 * tenT3 r = sumEven r - sumOdd r ∧
    thirtyQ r = -2 * (2 * sumEven r + 3 * sumOdd r) ∧
    2 * sumEven r = 3 * tenT3 r - sixY r ∧
    2 * sumOdd r = -3 * tenT3 r - sixY r ∧
    (∀ a ∈ rl, chargeTableOkV8 (toV8 a) = true) := by
  have he := sumEven_eq_dotV8 r
  have ho := sumOdd_eq_dotV8 r
  have hb := bDualV8_eq r
  have hsum : sumEven r + sumOdd r = daySum r := by
    rw [he, ho, ← hb]
    simp only [dotV8, seDualV8, soDualV8, bDualV8]
    ring
  have hY : sixY r = -(sumEven r + sumOdd r) := by
    unfold sixY; rw [hsum]
  have hT3 : 3 * tenT3 r = sumEven r - sumOdd r := by
    unfold tenT3
    rw [he, ho, y5_diff_formula r]
  have hQ : thirtyQ r = -2 * (2 * sumEven r + 3 * sumOdd r) := by
    unfold thirtyQ
    linarith [hY, hT3]
  refine ⟨hsum, hY, hT3, hQ, by linarith, by linarith, fun a ha => ?_⟩
  exact List.all_eq_true.mp all_240_charge_fast a ha

end Physics.Particles.ChargeInTicks