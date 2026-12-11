import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Mixed.Gravity.GravityPremisesOnTheTower
import Physics.Counts.TheStep
import Physics.Counts.UpAndDown

/-!
# The Structure Under the Clock and the Ruler (`ClockAndRulerStructure`)

**Records:** CRY-1596
**Shows:**
- Proves the main results (clock_and_ruler_collected) on the module's objects.
**Does not show:**
- `CRY-640` / `CRY-1394`: Why clock = `α/ω` and ruler = `(2ω)²` rather than another function of `(α, ω)` (not produced by the field; taken as the two working rules).
- `CRY-649`: Ruler `(2ω)²` from "two bits make a place" needs one additional assumption; clock "NOT derived".
- `CRY-660`, `CRY-662`: Clock `α/ω` from fair dealing of one event of two among `L` places needs an explicit slot-dealing assumption (`3` of `36` driver/divisor pairs work).
- `CRY-1250`: On the `23` rings of `W`, `α/ω` and `4ω³/α` hold only if the two slots are drawn at independent ring phases (consecutive ticks give `N = 0` on several rings).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.ClockAndRulerStructure

open Physics.Gravity.TwoRulesGiveSchwarzschild (alpha omega N psi tau C C_eq_N_div local_speed)
open Mixed.Gravity.GravityPremisesOnTheTower (Dir nbT revT tower_rule_supplied)
open Physics.Gravity.CountsAreWalkers (Balance count)
open Physics.SpaceTime.RuleInTimeOnLinks (Place)
open Physics.Counts.ThreeCoordinates (Hinge)
open Physics.Counts.UpAndDown (hingeOfCounts up_from_counts down_formulas)

/-- **Collected structure under the clock `N = α/ω` and ruler `ψ² = (2ω)²`:**
    1. From arbitrary step counts `E > 0, Q > 0`, `up_from_counts` determines `(u, N, ψ², θ, φ)`
       and `down_formulas` recovers `ω = 1/(1 + N)` and `α = 1 - ω`.
    2. From the two working rules (`N = α/ω`, `ψ² = (2ω)²`), crossing time per link `τ = ψ² (ω/α)`
       satisfies `C = N / ψ²` and local light speed `ψ² / (τ N) = 1`.
    3. On any finite net (`Place n`) with stationary tick and bit links under the budget
       `count ft x + count fh x = 2 * lam` (`tower_rule_supplied`), tick/bit ratio equals `N(U)`
       and `(count fh x / lam)² = ψ(U)²` for `U = (count fh x - count ft x) / lam`. -/
theorem clock_and_ruler_collected :
    (∀ (E Q : ℕ) (hE : 0 < E) (hQ : 0 < Q),
      let h := hingeOfCounts E Q hE hQ
      h.N = (E : ℝ) / (Q : ℝ) ∧ h.psi ^ 2 = (2 * (Q : ℝ) / ((E : ℝ) + (Q : ℝ))) ^ 2) ∧
    (∀ h : Hinge, h.omega = 1 / (1 + h.N) ∧ h.alpha = 1 - h.omega) ∧
    (∀ U : ℝ, -2 < U → U < 2 → C U = N U / psi U ^ 2 ∧ psi U ^ 2 / (tau U * N U) = 1) ∧
    (∀ (n : ℕ) [NeZero n] (lam : ℝ) (hlam : 0 < lam)
      (ft fh : Place n → Dir → ℝ),
      Balance (nbT n) (revT n) ft →
      Balance (nbT n) (revT n) fh →
      (∀ x, count ft x + count fh x = 2 * lam) →
      ∀ x : Place n,
        let U : ℝ := TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x
        count ft x / count fh x = N U ∧ (count fh x / lam) ^ 2 = psi U ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E Q hE hQ
    have hu := up_from_counts E Q hE hQ
    exact ⟨hu.2.1, hu.2.2.1⟩
  · intro h
    have hd := down_formulas h
    exact ⟨hd.1.trans hd.2.1, hd.2.2.2.2⟩
  · intro U h1 h2
    exact ⟨C_eq_N_div h1 h2, local_speed h1 h2⟩
  · intro n _ lam hlam ft fh hft hfh htot x
    have hr := tower_rule_supplied n hlam ft fh hft hfh htot x
    exact ⟨hr.2.2.2.1, hr.2.2.2.2⟩

end Mixed.Gravity.ClockAndRulerStructure
