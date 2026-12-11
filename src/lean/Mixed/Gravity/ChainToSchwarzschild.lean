import Mathlib
import Mixed.Gravity.RadialHarmonicOnTheShares
import Mixed.Gravity.EinsteinAtRestFromTheShares

/-!
# From Radial Harmonic `u` to Vacuum Einstein (`ChainToSchwarzschild`)

**Records:** CRY-1591
**Shows:**
- Proves the main results (radial_harmonic_to_vacuum) on the module's objects.
**Does not show:**
- Does not derive the radial harmonic equation itself from the discrete walk dynamics (see `G5`).
- Does not derive why clock is `α/ω` and ruler is `(2ω)²` from pure counts (`G6` / `CRY-640`).
**Rests on:** ClockAndRulerRules, HarmonicShares, RadialHarmonicExcess
-/

namespace Mixed.Gravity.ChainToSchwarzschild

open Filter Topology
open Physics.Gravity.TwoRulesGiveSchwarzschild (alpha omega N psi C)
open Mixed.Gravity.RadialHarmonicOnTheShares (radial_harmonic_on_the_shares)
open Mixed.Gravity.EinsteinAtRestFromTheShares
  (r3 space4 gShares4 gShares4Inv ricci4 einstein4 einstein4_gShares4)

/-- **End-to-end chain from radial harmonic ODE to 4D vacuum Einstein:**
    if `U : ℝ → ℝ` solves `U'' + (2/ρ) U' = 0` on `(0, ∞)`, tends to `0` at infinity, and has
    Gauss flux `4 π M` (`0 ≤ M`), then `U(ρ) = M / ρ` gives `N = (1 - u)/(1 + u)`, `ψ = 1 + u`
    (with `u = U/2 = M/(2ρ)`), and for every spacetime point `X` outside the horizon
    (`M < 2 r3(space4 X)`), all `16` components of `ricci4` and `einstein4` for `gShares4 M` vanish. -/
theorem radial_harmonic_to_vacuum
    (U : ℝ → ℝ)
    (hODE : ∀ ρ > 0, HasDerivAt (fun r => deriv U r) (-(2 / ρ) * deriv U ρ) ρ ∧
      DifferentiableAt ℝ U ρ)
    (hTop : Tendsto U atTop (𝓝 0))
    (M : ℝ) (hM : 0 ≤ M)
    (hFlux : ∃ ρ₀ > 0, -4 * Real.pi * ρ₀ ^ 2 * deriv U ρ₀ = 4 * Real.pi * M) :
    (∀ ρ > 0,
      U ρ = M / ρ ∧
      alpha (U ρ) = (1 - M / (2 * ρ)) / 2 ∧
      omega (U ρ) = (1 + M / (2 * ρ)) / 2 ∧
      psi (U ρ) = 1 + M / (2 * ρ) ∧
      (-2 < M / ρ → N (U ρ) = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)))) ∧
    (∀ X : Fin 4 → ℝ, M < 2 * r3 (space4 X) →
      gShares4 M X * gShares4Inv M X = 1 ∧
      ∀ μ ν : Fin 4,
        ricci4 (gShares4 M) (gShares4Inv M) X μ ν = 0 ∧
        einstein4 (gShares4 M) (gShares4Inv M) X μ ν = 0) := by
  have hRad := (radial_harmonic_on_the_shares U hODE).2 hTop M hFlux
  refine ⟨fun ρ hρ => ?_, fun X hMr => einstein4_gShares4 hM hMr⟩
  obtain ⟨hU, _, ha, ho, hp, hN, _⟩ := hRad ρ hρ
  exact ⟨hU, ha, ho, hp, hN⟩

end Mixed.Gravity.ChainToSchwarzschild
