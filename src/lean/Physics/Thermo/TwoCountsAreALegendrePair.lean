import Mathlib
import Physics.Thermo.CrowdTemperature

/-!
# Two counts are a Legendre pair

**Records:** CRY-1237
**Shows:**
- `legendre_pair`: for reals `0 < Q < B`, `α = 1 - Q / B`, `ω = Q / B`, `N = α / ω`: `B * binaryEntropy (Q / B) = Q * Real.log N - B * Real.log α`.
- `hasDerivAt_total_entropy`: for `0 < Q < B`, `HasDerivAt (fun q => B * binaryEntropy (q / B)) (Real.log ((1 - Q / B) / (Q / B))) Q`.
- `binom_step_ratio`: restates `CrowdTemperature.binom_one_step` for `Q < B`: `C(B, Q + 1) / C(B, Q) = (B - Q) / (Q + 1)`.
**Does not show:**
- None (`MATH` only).
- Identification of `E = Q` with a physical Hamiltonian or temperature `T_c = 1 / ln N` outside definition.
**Rests on:** none (mathematics only)
-/

namespace Physics.Thermo.TwoCountsAreALegendrePair

open Physics.Thermo.CrowdTemperature

theorem legendre_pair {B Q : ℝ} (hQ : 0 < Q) (hQB : Q < B) :
    let ω := Q / B
    let α := 1 - Q / B
    let N := α / ω
    B * binaryEntropy (Q / B) = Q * Real.log N - B * Real.log α := by
  intro ω α N
  have hB : 0 < B := lt_trans hQ hQB
  have hω : 0 < ω := div_pos hQ hB
  have hα : 0 < α := sub_pos.mpr ((div_lt_one hB).mpr hQB)
  have hlogN : Real.log N = Real.log α - Real.log ω := Real.log_div hα.ne' hω.ne'
  simp only [binaryEntropy]
  rw [hlogN]
  have hQeq : B * ω = Q := by dsimp [ω]; field_simp
  have hαeq : 1 - ω = α := rfl
  rw [hαeq]
  calc
    B * (-ω * Real.log ω - α * Real.log α)
        = -(B * ω) * Real.log ω - B * α * Real.log α := by ring
    _ = -Q * Real.log ω - B * (1 - Q / B) * Real.log α := by rw [hQeq]
    _ = -Q * Real.log ω - (B - Q) * Real.log α := by
          have : B * (1 - Q / B) = B - Q := by field_simp
          rw [this]
    _ = Q * (Real.log α - Real.log ω) - B * Real.log α := by ring

theorem hasDerivAt_total_entropy {B Q : ℝ} (hQ : 0 < Q) (hQB : Q < B) :
    HasDerivAt (fun q : ℝ => B * binaryEntropy (q / B))
      (Real.log ((1 - Q / B) / (Q / B))) Q := by
  have hB : 0 < B := lt_trans hQ hQB
  have h1 : HasDerivAt binaryEntropy (Real.log ((1 - Q / B) / (Q / B))) (Q / B) :=
    hasDerivAt_binaryEntropy (div_pos hQ hB) ((div_lt_one hB).mpr hQB)
  have h2 : HasDerivAt (fun q : ℝ => q / B) (1 / B) Q := by
    simpa using (hasDerivAt_id Q).div_const B
  have hcomp := h1.comp Q h2
  have hscaled : HasDerivAt (fun q : ℝ => B * binaryEntropy (q / B))
      (B * (Real.log ((1 - Q / B) / (Q / B)) * (1 / B))) Q := hcomp.const_mul B
  rw [show Real.log ((1 - Q / B) / (Q / B)) =
      B * (Real.log ((1 - Q / B) / (Q / B)) * (1 / B)) by field_simp]
  exact hscaled

theorem binom_step_ratio {B Q : ℕ} (hQB : Q < B) :
    (Nat.choose B (Q + 1) : ℝ) / (Nat.choose B Q : ℝ) = ((B : ℝ) - Q) / (Q + 1) :=
  binom_one_step B Q hQB

end Physics.Thermo.TwoCountsAreALegendrePair

#print axioms Physics.Thermo.TwoCountsAreALegendrePair.legendre_pair
#print axioms Physics.Thermo.TwoCountsAreALegendrePair.hasDerivAt_total_entropy
#print axioms Physics.Thermo.TwoCountsAreALegendrePair.binom_step_ratio
