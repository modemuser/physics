import Mathlib
import TopDown.Charge.MaxwellEquations

/-!
# The force on a charged body, from the two tables (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-032, MAT-033
**Shows:**
- Formalises top-down statements including force_two_tables, pull_per_table, pull_neutral, pull_neutral_equal_tables, coulomb_energy, coulomb_force.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Charge.LorentzForce

/-! ## Part 1: at rest -/

/-- **The force from two tables.** Minus the slope of the energy is the sum of the two clocks'
pulls with the body's weights, and equals `−m·dN − q·dΦ`. -/
theorem force_two_tables (m q dNp dNm : ℝ) :
    -((m - q) / 2 * dNp + (m + q) / 2 * dNm) = (m - q) / 2 * (-dNp) + (m + q) / 2 * (-dNm) ∧
      (m - q) / 2 * (-dNp) + (m + q) / 2 * (-dNm)
        = -m * ((dNp + dNm) / 2) - q * ((dNm - dNp) / 2) := by
  constructor <;> ring

/-- **Each table pulls; the body takes the mean.** `−dE/E` is the two tables' pulls `−dN±/N±`
weighted by the part of the body's energy in each clock. -/
theorem pull_per_table (m q Np Nm dNp dNm : ℝ) (hp : Np ≠ 0) (hm : Nm ≠ 0) :
    -((m - q) / 2 * dNp + (m + q) / 2 * dNm) / ((m - q) / 2 * Np + (m + q) / 2 * Nm)
      = ((m - q) / 2 * Np * (-dNp / Np) + (m + q) / 2 * Nm * (-dNm / Nm))
        / ((m - q) / 2 * Np + (m + q) / 2 * Nm) := by
  congr 1
  field_simp
  ring

/-- **No charge: CellChi's rule.** With `q = 0`, `−dE/E = −dN/N`, `N` the mean of the clocks and
`dN` the mean of their slopes. -/
theorem pull_neutral (m Np Nm dNp dNm : ℝ) (hmass : m ≠ 0) :
    -((m - 0) / 2 * dNp + (m + 0) / 2 * dNm) / ((m - 0) / 2 * Np + (m + 0) / 2 * Nm)
      = -((dNp + dNm) / 2) / ((Np + Nm) / 2) := by
  rw [show (m - 0) / 2 * dNp + (m + 0) / 2 * dNm = m * ((dNp + dNm) / 2) by ring,
    show (m - 0) / 2 * Np + (m + 0) / 2 * Nm = m * ((Np + Nm) / 2) by ring,
    ← mul_neg, mul_div_mul_left _ _ hmass]

/-- With `q = 0` and the two tables equal, the pull is `−dN/N`. -/
theorem pull_neutral_equal_tables (m N dN : ℝ) (hmass : m ≠ 0) :
    -((m - 0) / 2 * dN + (m + 0) / 2 * dN) / ((m - 0) / 2 * N + (m + 0) / 2 * N) = -dN / N := by
  rw [pull_neutral m N N dN dN hmass]
  congr 1 <;> ring

/-- **The energy in the first-order clocks.** With `N± = 1 − (M ± Q)/r`, exactly
`E = m − (mM − qQ)/r`. -/
theorem coulomb_energy (m q M Q r : ℝ) :
    (m - q) / 2 * (1 - (M + Q) / r) + (m + q) / 2 * (1 - (M - Q) / r)
      = m - (m * M - q * Q) / r := by
  ring

/-- **Newton and Coulomb.** The slope in `r` of the energy in the first-order clocks is
`(mM − qQ)/r²`, so the force along `r` is `−mM/r² + qQ/r²`. -/
theorem coulomb_force (m q M Q r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s => (m - q) / 2 * (1 - (M + Q) / s) + (m + q) / 2 * (1 - (M - Q) / s))
      ((m * M - q * Q) / r ^ 2) r := by
  have hf : (fun s => (m - q) / 2 * (1 - (M + Q) / s) + (m + q) / 2 * (1 - (M - Q) / s))
      = fun s => m - (m * M - q * Q) * s⁻¹ := by
    funext s
    rw [coulomb_energy, div_eq_mul_inv]
  rw [hf]
  have h := ((hasDerivAt_inv hr).const_mul (m * M - q * Q)).const_sub m
  convert h using 1
  field_simp

/-- **The force's two parts.** Minus the slope is Newton's pull plus Coulomb's push. -/
theorem coulomb_force_parts (m q M Q r : ℝ) :
    -((m * M - q * Q) / r ^ 2) = -(m * M) / r ^ 2 + q * Q / r ^ 2 := by
  ring

/-- **Coulomb over Newton.** Between two like bodies the ratio of the two forces is `(q/m)²`,
whatever the distance. -/
theorem force_ratio (m q r : ℝ) (hr : r ≠ 0) (hm : m ≠ 0) :
    (q * q / r ^ 2) / (m * m / r ^ 2) = (q / m) ^ 2 := by
  field_simp

/-- **The phase on a link.** Read with the clocks' weights, the two tables' flows give the mass
times the mean flow plus the charge times half the difference. -/
theorem two_tables_link_phase (m q Fp Fm : ℝ) :
    (m - q) / 2 * Fp + (m + q) / 2 * Fm = m * ((Fp + Fm) / 2) + q * ((Fm - Fp) / 2) := by
  ring

/-! ## Part 2: in motion -/

open TopDown.Charge.MaxwellEquations

variable {A : Type*} [CommRing A] (D : Fin 4 → Derivation ℤ A A)

/-- The cross product of two space vectors. -/
def cross (v w : Fin 3 → A) : Fin 3 → A :=
  ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

/-- The gradient of a potential. -/
def grad (Φ : A) : Fin 3 → A := fun i => Ds D i Φ

/-- A derivation passes a constant factor. -/
theorem D_const_mul (a : Fin 4) (c x : A) (hc : D a c = 0) : D a (c * x) = c * D a x := by
  rw [Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul]

/-- **`v × curl Av`.** For any `v`, `(v × curl Av) i = Σⱼ vⱼ Dᵢ(Av j) − Σⱼ vⱼ Dⱼ(Av i)`. -/
theorem cross_curl (v Av : Fin 3 → A) (i : Fin 3) :
    cross v (curl D Av) i
      = ∑ j, v j * Ds D i (Av j) - ∑ j, v j * Ds D j (Av i) := by
  fin_cases i <;>
  simp [cross, curl, Ds, Fin.sum_univ_three] <;> ring

/-- **The Lorentz force from the coupling.** For `L_int = −qΦ + q v·Av` with `v` constant, the
interaction part of the Euler–Lagrange expression, the slope `Dᵢ L_int` less the time change of
`q Av i` along the motion, is `q (E i + (v × B) i)`. -/
theorem lorentz_from_coupling (q Φ : A) (v Av : Fin 3 → A) (hv : ∀ a j, D a (v j) = 0)
    (i : Fin 3) :
    -(q * Ds D i Φ) + q * Ds D i (∑ j, v j * Av j)
        - q * (D 0 (Av i) + ∑ j, v j * Ds D j (Av i))
      = q * (E D Φ Av i + cross v (B D Av) i) := by
  have hs : Ds D i (∑ j, v j * Av j) = ∑ j, v j * Ds D i (Av j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => D_const_mul D _ _ _ (hv _ j)
  rw [hs, B, cross_curl, E]
  ring

/-- **The field of a moving source.** With `Av i = Vᵢ Φ`, `V` constant, the magnetic field is
`∇Φ × V`, each component. -/
theorem moving_source_B (Φ : A) (V : Fin 3 → A) (hV : ∀ a j, D a (V j) = 0) (i : Fin 3) :
    B D (fun j => V j * Φ) i = cross (grad D Φ) V i := by
  fin_cases i <;>
  simp [B, curl, cross, grad, Ds, D_const_mul D _ _ _ (hV _ _)] <;> ring

/-- **A rigidly carried field keeps the gauge.** With `Av i = Vᵢ Φ`, `V` constant, and
`D₀ Φ = −Σⱼ Vⱼ Dⱼ Φ`, the gauge condition `D₀ Φ + div Av = 0` holds. -/
theorem moving_source_gauge (Φ : A) (V : Fin 3 → A) (hV : ∀ a j, D a (V j) = 0)
    (hrigid : D 0 Φ = -∑ j, V j * Ds D j Φ) :
    D 0 Φ + div D (fun j => V j * Φ) = 0 := by
  rw [hrigid]
  simp [div, Ds, Fin.sum_univ_three, D_const_mul D _ _ _ (hV _ _)]
  ring

/-- **Parallel currents.** Two charges moving side by side with velocity `(V, 0, 0)`, the line
between them across the motion (`∇Φ = (0, g, 0)`), the field carried rigidly: the electric field
is `(0, −g, 0)` and the force on the second is `(0, q·(−g)·(1 − V²), 0)`. -/
theorem parallel_currents (q Φ V g : A) (hV : ∀ a, D a V = 0)
    (h0 : Ds D 0 Φ = 0) (h1 : Ds D 1 Φ = g) (h2 : Ds D 2 Φ = 0)
    (hrigid : D 0 Φ = -∑ j, (![V, 0, 0] : Fin 3 → A) j * Ds D j Φ) :
    (∀ i, E D Φ (fun j => (![V, 0, 0] : Fin 3 → A) j * Φ) i = (![0, -g, 0] : Fin 3 → A) i) ∧
    ∀ i, q * (E D Φ (fun j => (![V, 0, 0] : Fin 3 → A) j * Φ) i
        + cross ![V, 0, 0] (B D (fun j => (![V, 0, 0] : Fin 3 → A) j * Φ)) i)
      = (![0, q * (-g) * (1 - V ^ 2), 0] : Fin 3 → A) i := by
  have hc : ∀ a j, D a ((![V, 0, 0] : Fin 3 → A) j) = 0 := by
    intro a j; fin_cases j <;> simp [hV]
  have ht : D 0 Φ = 0 := by
    rw [hrigid]; simp [Fin.sum_univ_three, h0]
  have hB : ∀ k, B D (fun j => (![V, 0, 0] : Fin 3 → A) j * Φ) k
      = cross (grad D Φ) ![V, 0, 0] k := moving_source_B D Φ _ hc
  have hE : ∀ i, E D Φ (fun j => (![V, 0, 0] : Fin 3 → A) j * Φ) i
      = (![0, -g, 0] : Fin 3 → A) i := by
    intro i
    fin_cases i <;> simp [E, D_const_mul D _ _ _ (hV _), ht, h0, h1, h2]
  refine ⟨hE, fun i => ?_⟩
  rw [hE]
  have hBf : B D (fun j => (![V, 0, 0] : Fin 3 → A) j * Φ) = cross (grad D Φ) ![V, 0, 0] :=
    funext hB
  rw [hBf]
  fin_cases i <;> simp [cross, grad, h0, h1, h2]; ring

end TopDown.Charge.LorentzForce
