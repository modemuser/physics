import Mathlib
import Physics.Gravity.SteadyCountsOnTheNet
import Physics.Gravity.FarFieldOfTheCounts
import Mixed.Gravity.GravityPremisesOnTheTower

/-!
# How `u` Spreads Harmonically (`HarmonicSpread`)

**Records:** CRY-1595
**Shows:**
- Proves the main results (harmonic_spread_collected) on the module's objects.
**Does not show:**
- Full-sphere off-axis far-field asymptotics `|G n - 2/(π ‖n‖)| ≤ C / ‖n‖^3` ("NOT shown (e)" in `SteadyCountsOnTheNet`, computed in runs `CRY-572`, `CRY-1364`).
- Deriving `u = (count fh - count ft)/(count fh + count ft) = M / (2 ρ)` dynamically from two species plus a marking body (computed/reading in `CRY-775`).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.HarmonicSpread

open Filter Topology
open Physics.Gravity.CountsAreWalkers (Balance count qq)
open Physics.SpaceTime.RuleInTimeOnLinks (Place)
open Mixed.Gravity.GravityPremisesOnTheTower
  (Dir nbT revT tower_mean_value tower_harmonic_stationary)
open Physics.Gravity.SteadyCountsOnTheNet
  (G sgn steady_counts_on_the_net visit_count_balance visit_count_at_origin)
open Physics.Gravity.FarFieldOfTheCounts
  (far_field_of_the_counts tendsto_two_mul_axis_G tendsto_axis_G_zero axis_G_le_div)

/-- **Discrete harmonic mean-value, 3D lattice Poisson balance, and on-axis `1/ρ` asymptotic
    fall-off (`G.3`)**: proves the mean-value / stationary equivalence on `Place n`, the infinite
    3D lattice Green-function equation for `G`, and `‖x‖ * G x → 2 / π` along `![2k, 0, 0]`. -/
theorem harmonic_spread_collected :
    (∀ (n : ℕ) [NeZero n] (f : Place n → Dir → ℝ),
      Balance (nbT n) (revT n) f → ∀ x : Place n, 8 * count f x = ∑ c : Dir, count f (nbT n x c)) ∧
    (∀ (n : ℕ) [NeZero n] (m : Place n → ℝ),
      (∀ x : Place n, 8 * m x = ∑ c : Dir, m (nbT n x c)) →
      Balance (nbT n) (revT n)
        (fun x c => 1 / (2 * (qq Dir - 2)) * (m (nbT n x c) + (1 - 4 / qq Dir) * m x)) ∧
      ∀ x : Place n,
        count (fun x c => 1 / (2 * (qq Dir - 2)) * (m (nbT n x c) + (1 - 4 / qq Dir) * m x)) x =
          m x) ∧
    (∀ n : Fin 3 → ℤ, G n - (1 / 8) * ∑ σ : Fin 3 → Bool, G (n + sgn σ) = if n = 0 then 1 else 0) ∧
    (G 0 = ∑' n : ℕ, ((Nat.centralBinom n : ℝ) / 4 ^ n) ^ 3) ∧
    Tendsto (fun k : ℕ =>
      Real.sqrt (∑ i : Fin 3, ((![2 * (k : ℤ), 0, 0] i : ℝ)) ^ 2) * G ![2 * (k : ℤ), 0, 0])
      atTop (𝓝 (2 / Real.pi)) ∧
    Tendsto (fun k : ℕ => G ![2 * (k : ℤ), 0, 0]) atTop (𝓝 0) ∧
    (∀ k : ℕ, 2 ≤ k → G ![2 * (k : ℤ), 0, 0] ≤ Real.sqrt (3 * Real.pi) / (2 * (k : ℝ))) := by
  have hnet := steady_counts_on_the_net
  have hfar := far_field_of_the_counts
  exact ⟨fun n _ f hf x => tower_mean_value n f hf x,
    fun n _ m hm => tower_harmonic_stationary n m hm,
    hnet.2.2.2.2.2.1, hnet.2.2.2.2.2.2, hfar.2.1, hfar.2.2.1, hfar.2.2.2⟩

end Mixed.Gravity.HarmonicSpread
