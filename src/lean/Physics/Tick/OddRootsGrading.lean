import Mathlib
import Physics.Tick.TickIsThreeClocks

/-!
# The `ℤ₂` grading of E8 by odd `⟨α, γ⟩`

**Records:** CRY-1032
**Shows:**
- `odd_iff_f_odd`: for all `r ∈ rl`, `⟨r, γ⟩` is odd iff `f = ⟨r, b⟩` is odd.
- `root_partition_counts`: `rl` (`240` roots) partitions into `126` roots with `⟨r, γ⟩ = 0`, `2` roots with `⟨r, γ⟩ = ±2` (namely `±γ`), and `112` odd roots (`126 + 2 + 112 = 240`).
- `z2_grading_all`, `z2_grading_roots`: for all `a, c : Fin 8 → ℤ` (and hence for every pair `a, c ∈ rl` with `a + c ∈ rl`, covering all `240 × 240` pairs without `decide`), odd + odd is even, odd + even is odd, and even + even is even.
- `odd_pairs_and_clock_split`: the `112` odd roots are closed under `r ↦ -r` (`56` opposite pairs), satisfy `⟨r, γ⟩ ∈ {+1, -1}` (`56` each), and are swapped between `+1` and `-1` by the half-day mirror `s_γ` (`56` clock-of-two doublets).
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, and `TickIsThreeClocks` (`W`, `W15`, `b`).
- Outward order only (`DayOutFromHub.outOrder`).
- Identification of the even subalgebra as `E₇ + A₁` (done in `E7InsideE8` at the root-system level) or the odd module `(56, 2)` as a Lie-algebra representation (`run 1838`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.OddRootsGrading

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks

/-- The clock-of-two root `γ = (-1, -2, -2, -3, -2, -2, -1, -1)`. -/
def gamma : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -1, -1]

/-- Integer vector `(b - γ) / 2 = (-1, -2, -3, -6, -4, -2, -1, 0)`. -/
def uMinus : Fin 8 → ℤ := ![-1, -2, -3, -6, -4, -2, -1, 0]

/-- Reflection matrix `s_γ` (`v ↦ v - ⟨v, γ⟩ γ`). -/
def sGamma : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - gamma i * (E8 *ᵥ gamma) j

/-- Oddness under `γ`: `⟨v, γ⟩` is odd. -/
def isOdd (v : Fin 8 → ℤ) : Prop := pair v gamma % 2 ≠ 0

instance (v : Fin 8 → ℤ) : Decidable (isOdd v) := by
  unfold isOdd; infer_instance

def oddRoots : List (Fin 8 → ℤ) := rl.filter fun r => decide (isOdd r)
def zeroRoots : List (Fin 8 → ℤ) := rl.filter fun r => decide (pair r gamma = 0)
def a1Roots : List (Fin 8 → ℤ) := rl.filter fun r => decide (pair r gamma = 2 ∨ pair r gamma = -2)

theorem odd_iff_f_odd (r : Fin 8 → ℤ) (_hr : r ∈ rl) :
    isOdd r ↔ pair r b % 2 ≠ 0 := by
  have hdiff : E8 *ᵥ b - E8 *ᵥ gamma = (2 : ℤ) • (E8 *ᵥ uMinus) := by
    rw [← Matrix.mulVec_sub, show b - gamma = (2 : ℤ) • uMinus from by decide, Matrix.mulVec_smul]
  have hp := congrArg (dotProduct r) hdiff
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hp
  change pair r b - pair r gamma = 2 * pair r uMinus at hp
  unfold isOdd
  omega

theorem root_partition_counts :
    rl.length = 240 ∧
    oddRoots.length = 112 ∧
    zeroRoots.length = 126 ∧
    a1Roots.length = 2 ∧
    (126 + 2 + 112 = 240) ∧
    (∀ r ∈ a1Roots, r = gamma ∨ r = -gamma) ∧
    (∀ r ∈ rl, isOdd r ∨ pair r gamma = 0 ∨ pair r gamma = 2 ∨ pair r gamma = -2) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, ?_, ?_⟩
  · have ha : (a1Roots.all fun r => decide (r = gamma ∨ r = -gamma)) = true := by decide +kernel
    intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp ha r hr)
  · have hall : (rl.all fun r => decide (isOdd r ∨ pair r gamma = 0 ∨ pair r gamma = 2 ∨ pair r gamma = -2)) = true := by
      decide +kernel
    intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private lemma pair_add_gamma (a c : Fin 8 → ℤ) :
    pair (a + c) gamma = pair a gamma + pair c gamma := by
  simp only [pair, add_dotProduct]

/-- Exact `ℤ₂` grading for ALL `a, c : Fin 8 → ℤ`. -/
theorem z2_grading_all (a c : Fin 8 → ℤ) :
    (isOdd a → isOdd c → ¬ isOdd (a + c)) ∧
    (isOdd a → ¬ isOdd c → isOdd (a + c)) ∧
    (¬ isOdd a → ¬ isOdd c → ¬ isOdd (a + c)) := by
  have h := pair_add_gamma a c
  unfold isOdd
  omega

/-- Exact `ℤ₂` grading on all `240 × 240` pairs `(a, c)` of E8 roots (`a + c ∈ rl`). -/
theorem z2_grading_roots (a : Fin 8 → ℤ) (_ha : a ∈ rl) (c : Fin 8 → ℤ) (_hc : c ∈ rl)
    (_hsum : a + c ∈ rl) :
    (isOdd a → isOdd c → ¬ isOdd (a + c)) ∧
    (isOdd a → ¬ isOdd c → isOdd (a + c)) ∧
    (¬ isOdd a → ¬ isOdd c → ¬ isOdd (a + c)) :=
  z2_grading_all a c

/-- The `112` odd roots form `56` opposite pairs `(r, -r)` and split `56 + 56` by
`⟨r, γ⟩ = +1` vs `-1`, exchanged by `s_γ`. -/
theorem odd_pairs_and_clock_split :
    (oddRoots.filter fun r => decide (pair r gamma = 1)).length = 56 ∧
    (oddRoots.filter fun r => decide (pair r gamma = -1)).length = 56 ∧
    (∀ r ∈ oddRoots, -r ∈ oddRoots) ∧
    (∀ r ∈ oddRoots, pair r gamma = 1 ∨ pair r gamma = -1) ∧
    (∀ r ∈ oddRoots, sGamma *ᵥ r ∈ oddRoots ∧ pair (sGamma *ᵥ r) gamma = -pair r gamma) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hall : (oddRoots.all fun r => decide (-r ∈ oddRoots)) = true := by decide +kernel
    intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  · have hall : (oddRoots.all fun r => decide (pair r gamma = 1 ∨ pair r gamma = -1)) = true := by
      decide +kernel
    intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  · have hall : (oddRoots.all fun r =>
        decide (sGamma *ᵥ r ∈ oddRoots ∧ pair (sGamma *ᵥ r) gamma = -pair r gamma)) = true := by
      decide +kernel
    intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

#print axioms odd_iff_f_odd
#print axioms root_partition_counts
#print axioms z2_grading_all
#print axioms z2_grading_roots
#print axioms odd_pairs_and_clock_split

end Physics.Tick.OddRootsGrading
