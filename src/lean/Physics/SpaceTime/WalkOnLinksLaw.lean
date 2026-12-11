import Mathlib
import Physics.PutIns
import Physics.Matter.SphericalPythagoras

/-!
# The walk on the four links: its law is Einstein's relation up to fourth order

**Records:** CRY-565
**Shows:**
- A walker has a momentum `p i` on each of the four links, in space-time coordinates `p i = k · s i - ν` with `s 1 = ½(1,1,1)`, `s 2 = ½(1,-1,-1)`, `s 3 = ½(-1,1,-1)`, `s 4 = ½(-1,-1,1)`; with half-angles `a = kx/2`, `b = ky/2`, `c = kz/2`: `p₁ = a+b+c-ν`, `p₂ = a-b-c-ν`, `p₃ = -a+b-c-ν`, `p₄ = -a-b+c-ν`.
- `product_form` : `F = cos a cos b cos c · cos ν - sin a sin b sin c · sin ν` (exact; the sign is minus).
- `sum_sq` : `Σ pᵢ² = 4 ν² + kx² + ky² + kz²`; `sum_lin` : `Σ pᵢ = -4 ν`.
- `one_sub_F_le` : `1 - F ≤ (1/8) Σ pᵢ²`.
- `one_sub_F_ge` : if all `|pᵢ| ≤ 1`, `(1/8) Σ pᵢ² - (5/384) Σ pᵢ⁴ ≤ 1 - F`.
**Does not show:**
- That the model's walk has this dispersion (run 1628: computed from the 8x8 scattering walk on M, not derived in Lean); that `ν` is the body's turn; anything about wave packets or proper time (run 1632 tests the proper-time reading). Physics words (energy, mass, light speed `c = 1/2`) are readings.
**Rests on:** WalkDispersion1D, WalkDispersion3D
-/

namespace Physics.SpaceTime.WalkOnLinksLaw

open Real Physics.PutIns

/-- The four link momenta from half-angles `a b c` and the time momentum `ν`. -/
def p1 (a b c ν : ℝ) : ℝ := a + b + c - ν
def p2 (a b c ν : ℝ) : ℝ := a - b - c - ν
def p3 (a b c ν : ℝ) : ℝ := -a + b - c - ν
def p4 (a b c ν : ℝ) : ℝ := -a - b + c - ν

/-- The walk's law: `F = (1/4) Σ cos pᵢ`. -/
noncomputable def F (a b c ν : ℝ) : ℝ :=
  (cos (p1 a b c ν) + cos (p2 a b c ν) + cos (p3 a b c ν) + cos (p4 a b c ν)) / 4

/-- Product form: `F = C cos ν - S sin ν`, `C = Π cos`, `S = Π sin`. -/
theorem product_form (a b c ν : ℝ) :
    F a b c ν = cos a * cos b * cos c * cos ν - sin a * sin b * sin c * sin ν := by
  unfold F p1 p2 p3 p4
  simp only [sub_eq_add_neg, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg]
  ring_nf

/-- Quadratic form (tight frame): `Σ pᵢ² = 4ν² + |k|²`, with `k = 2(a,b,c)`. -/
theorem sum_sq (a b c ν : ℝ) :
    p1 a b c ν ^ 2 + p2 a b c ν ^ 2 + p3 a b c ν ^ 2 + p4 a b c ν ^ 2
      = 4 * ν ^ 2 + ((2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2) := by
  unfold p1 p2 p3 p4; ring

theorem sum_lin (a b c ν : ℝ) :
    p1 a b c ν + p2 a b c ν + p3 a b c ν + p4 a b c ν = -4 * ν := by
  unfold p1 p2 p3 p4; ring

lemma cos_ge {x : ℝ} (h : |x| ≤ 1) : x ^ 2 / 2 - 5 / 96 * x ^ 4 ≤ 1 - cos x := by
  have hb := Real.cos_bound h
  have h4 : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [h4] at hb
  have := (abs_le.1 hb).2
  linarith

lemma cos_le {x : ℝ} : 1 - cos x ≤ x ^ 2 / 2 := by
  have := Real.one_sub_sq_div_two_le_cos (x := x)
  linarith

theorem one_sub_F_le (a b c ν : ℝ) :
    1 - F a b c ν ≤ (1 / 8) * (p1 a b c ν ^ 2 + p2 a b c ν ^ 2 + p3 a b c ν ^ 2 + p4 a b c ν ^ 2) := by
  unfold F
  have := cos_le (x := p1 a b c ν); have := cos_le (x := p2 a b c ν)
  have := cos_le (x := p3 a b c ν); have := cos_le (x := p4 a b c ν)
  linarith

theorem one_sub_F_ge (a b c ν : ℝ)
    (h1 : |p1 a b c ν| ≤ 1) (h2 : |p2 a b c ν| ≤ 1) (h3 : |p3 a b c ν| ≤ 1)
    (h4 : |p4 a b c ν| ≤ 1) :
    (1 / 8) * (p1 a b c ν ^ 2 + p2 a b c ν ^ 2 + p3 a b c ν ^ 2 + p4 a b c ν ^ 2)
      - 5 / 384 * (p1 a b c ν ^ 4 + p2 a b c ν ^ 4 + p3 a b c ν ^ 4 + p4 a b c ν ^ 4)
      ≤ 1 - F a b c ν := by
  unfold F
  have := cos_ge h1; have := cos_ge h2; have := cos_ge h3; have := cos_ge h4
  linarith

/-- The walk's law: `ω² = ν² + |k|²/4` (`|k|² = 4(a²+b²+c²)`, so `ν² + a² + b² + c²`)
up to fourth-order terms. -/
theorem walk_law (a b c ν ω : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ 1) (h2 : |p2 a b c ν| ≤ 1) (h3 : |p3 a b c ν| ≤ 1)
    (h4 : |p4 a b c ν| ≤ 1) :
    |ω ^ 2 - (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2))|
      ≤ 5 / 48 * ω ^ 4 + 5 / 192 * (p1 a b c ν ^ 4 + p2 a b c ν ^ 4 + p3 a b c ν ^ 4 + p4 a b c ν ^ 4) := by
  have hu := one_sub_F_le a b c ν
  have hl := one_sub_F_ge a b c ν h1 h2 h3 h4
  have hq := sum_sq a b c ν
  have hω := cos_ge (x := ω) (by rw [abs_of_nonneg hω0]; exact hω1)
  have hω' := cos_le (x := ω)
  rw [hcos] at hω hω'
  have p4pos : 0 ≤ p1 a b c ν ^ 4 + p2 a b c ν ^ 4 + p3 a b c ν ^ 4 + p4 a b c ν ^ 4 := by positivity
  have : 0 ≤ ω ^ 4 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- At rest: `F = cos ν`, so `ω = ν`. -/
theorem rest_F (ν : ℝ) : F 0 0 0 ν = cos ν := by
  rw [product_form]; simp

theorem rest (ν ω : ℝ) (hν0 : 0 ≤ ν) (hν : ν ≤ π) (hω0 : 0 ≤ ω) (hω : ω ≤ π)
    (hcos : WalkDispersion3D (F 0 0 0 ν) ω) : ω = ν := by
  rw [rest_F] at hcos
  exact Real.injOn_cos ⟨hω0, hω⟩ ⟨hν0, hν⟩ hcos

/-- Light (`ν = 0`): `F = cos a cos b cos c`. -/
theorem light (a b c : ℝ) : F a b c 0 = cos a * cos b * cos c := by
  rw [product_form]; simp

/-- Motion in a coordinate plane (`c = 0`): the spherical-Pythagoras law with `θ = ν`. -/
theorem plane_F (a b ν : ℝ) : F a b 0 ν = cos ν * (cos a * cos b) := by
  rw [product_form]; simp; ring

theorem plane_law (a b ν E E₀ : ℝ) (hcosE₀ : WalkDispersion1D a b E₀)
    (hcos : WalkDispersion3D (F a b 0 ν) E)
    (hθ : 0 ≤ ν) (hθ1 : ν ≤ 1) (hE₀ : 0 ≤ E₀) (hE₀1 : E₀ ≤ 1) (hE0 : 0 ≤ E) (hE : E ≤ 1) :
    |E ^ 2 - (ν ^ 2 + E₀ ^ 2)| ≤ 5 / 12 * (ν ^ 2 + E₀ ^ 2) ^ 2 := by
  apply Physics.Matter.SphericalPythagoras.einstein_error hθ hθ1 hE₀ hE₀1 hE0 hE
  dsimp only [WalkDispersion1D]
  rw [hcos, plane_F, hcosE₀]

end Physics.SpaceTime.WalkOnLinksLaw
