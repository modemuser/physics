import Mathlib
import Physics.Gravity.NothingInside
import Physics.Gravity.TwoRulesGiveSchwarzschild

/-!
# Nothing Inside the Sphere `u = 1` (`NothingInsideOneStatement`)

**Records:** CRY-1670
**Shows:**
- Proves the main results (paper_dict_eq, arealRU_eq_arealR, nothing_inside_one_statement) on the module's objects.
**Does not show:**
- Does not prove a singularity-free dynamical theorem or that no dynamical place reaches `α = 0` (remaining part of `B38`).
- Does not state the chart inversion as a Lorentzian metric isometry (`N → -N`).
**Rests on:** ClockAndRulerRules, CountsNonNegative, HarmonicShares, RadialHarmonicExcess
-/

namespace Physics.Gravity.NothingInsideOneStatement

open Physics.Gravity.TwoRulesGiveSchwarzschild (alpha omega N psi C horizon)
open Physics.Gravity.PerihelionFromTheShares (arealR)
open Physics.Gravity.NothingInside (isoInv counts_bound_u_le_one nothing_inside_horizon)

/-- Paper-native empty-tick share `α(u) = (1 - u)/2`. -/
noncomputable def alphaU (u : ℝ) : ℝ := (1 - u) / 2
/-- Paper-native bit share `ω(u) = (1 + u)/2`. -/
noncomputable def omegaU (u : ℝ) : ℝ := (1 + u) / 2
/-- Paper-native ruler `ψ(u) = 1 + u`. -/
noncomputable def psiU (u : ℝ) : ℝ := 1 + u
/-- Paper-native clock `N(u) = α(u) / ω(u)`. -/
noncomputable def NU (u : ℝ) : ℝ := alphaU u / omegaU u
/-- Paper-native areal radius `R(ρ) = ρ ψ(M / (2ρ))²`. -/
noncomputable def arealRU (M ρ : ℝ) : ℝ := ρ * psiU (M / (2 * ρ)) ^ 2

theorem paper_dict_eq (u : ℝ) :
    alphaU u = alpha (2 * u) ∧
    omegaU u = omega (2 * u) ∧
    psiU u = psi (2 * u) ∧
    NU u = N (2 * u) := by
  simp only [alphaU, omegaU, psiU, NU, alpha, omega, psi, N]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem arealRU_eq_arealR (M ρ : ℝ) : arealRU M ρ = arealR M ρ := by
  unfold arealRU arealR psiU psi omega
  have h : 1 + M / (2 * ρ) = 2 * ((1 + M / ρ / 2) / 2) := by ring
  rw [h]

/-- **One unified theorem (`B38` in part, in the paper's `u`):**
    1. Whole counts `E, Q ∈ ℕ` (`Q > 0`) give `0 ≤ E/(E+Q)` and `u = (Q - E)/(E + Q) ≤ 1`,
       whereas `u > 1` gives `alphaU u < 0` (no place has shares beyond `u = 1`).
    2. For `M > 0`, at `u = 1` (`ρ = M/2`), `alphaU 1 = 0`, `NU 1 = 0`, `psiU 1 ^ 2 = 4`, and
       `arealRU M (M/2) = 2M`; for every `ρ > 0`, `arealRU M ρ ≥ 2M` (with equality iff
       `ρ = M/2`), `arealRU M (isoInv M ρ) = arealRU M ρ`, and `isoInv M` is an involution
       exchanging `(0, M/2)` with `(M/2, ∞)`. -/
theorem nothing_inside_one_statement {M : ℝ} (hM : 0 < M) :
    (∀ E Q : ℕ, 0 < Q →
      0 ≤ (E : ℝ) / ((E : ℝ) + (Q : ℝ)) ∧
      ((Q : ℝ) - (E : ℝ)) / ((E : ℝ) + (Q : ℝ)) ≤ 1) ∧
    (∀ u : ℝ, 1 < u → alphaU u < 0) ∧
    (alphaU 1 = 0 ∧ NU 1 = 0 ∧ psiU 1 ^ 2 = 4 ∧ arealRU M (M / 2) = 2 * M) ∧
    (∀ ρ : ℝ, 0 < ρ →
      2 * M ≤ arealRU M ρ ∧
      (arealRU M ρ = 2 * M ↔ ρ = M / 2) ∧
      arealRU M (isoInv M ρ) = arealRU M ρ ∧
      isoInv M (isoInv M ρ) = ρ ∧
      (ρ < M / 2 ↔ M / 2 < isoInv M ρ)) := by
  have hc := counts_bound_u_le_one
  obtain ⟨_, hRhalf, hAll⟩ := nothing_inside_horizon hM
  refine ⟨hc.1, ?_, ?_, ?_⟩
  · intro u hu
    rw [(paper_dict_eq u).1]
    exact (hc.2 u hu).2
  · refine ⟨by unfold alphaU; norm_num, by unfold NU alphaU omegaU; norm_num,
      by unfold psiU; norm_num, ?_⟩
    rw [arealRU_eq_arealR]
    exact hRhalf
  · intro ρ hρ
    obtain ⟨h1, h2, h3, h4, h5⟩ := hAll ρ hρ
    simp only [arealRU_eq_arealR]
    exact ⟨h1, h2, h3, h4, h5⟩

end Physics.Gravity.NothingInsideOneStatement
