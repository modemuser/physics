import Mathlib

/-!
# What can be read: the algebra of the χ paper (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-028, QUA-035
**Shows:**
- Formalises top-down statements including clock_blind, product_sees, chronon_det, wave_is_square, difference_squared, grid_det.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.ChiAlgebra

open Matrix

/-- The node's state as a 2 × 2 complex matrix. -/
def node (α ω cr ci : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(α : ℂ), (cr : ℂ) + (ci : ℂ) * Complex.I; (cr : ℂ) - (ci : ℂ) * Complex.I, (ω : ℂ)]

/-- **Sum, difference and quotient do not contain the coherence**: the diagonal of the node's state
is `α`, `ω` whatever `c` is. So the budget `α + ω`, the field `2(ω − α)` and the clock `α/ω` are
blind to it. -/
theorem clock_blind (α ω cr ci : ℝ) :
    node α ω cr ci 0 0 = (α : ℂ) ∧ node α ω cr ci 1 1 = (ω : ℂ) := by
  constructor <;> simp [node]

/-- **Only the product notices it**: `det = α·ω − |c|²`. -/
theorem product_sees (α ω cr ci : ℝ) :
    (node α ω cr ci).det = ((α * ω - (cr ^ 2 + ci ^ 2) : ℝ) : ℂ) := by
  simp only [node, Matrix.det_fin_two_of]
  push_cast
  linear_combination (ci : ℂ) ^ 2 * Complex.I_sq

/-- **A chronon seen along its third axis**: `χ = t·1 + x·σ` has the diagonal `t + x₃`, `t − x₃`
and the off-diagonal `x₁ ∓ i·x₂`; its determinant is `t² − |x|²`. -/
theorem chronon_det (t x1 x2 x3 : ℝ) :
    (node (t + x3) (t - x3) x1 (-x2)).det = ((t ^ 2 - (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) : ℝ) : ℂ) := by
  rw [product_sees]
  congr 1
  ring

/-- **The wave's two numbers are a square.** For a direction with the parts `x₁`, `x₂` across a
line of sight, "direction twice" without trace has the two numbers `x₁² − x₂²` and `2·x₁·x₂`: the
real and the imaginary part of `(x₁ + i·x₂)²`. -/
theorem wave_is_square (x1 x2 : ℝ) :
    ((x1 : ℂ) + (x2 : ℂ) * Complex.I) ^ 2
      = ((x1 ^ 2 - x2 ^ 2 : ℝ) : ℂ) + ((2 * x1 * x2 : ℝ) : ℂ) * Complex.I := by
  push_cast
  linear_combination (x2 : ℂ) ^ 2 * Complex.I_sq

/-- **The difference, squared, is three counts**: `(t − x)²/t = t − 2x + x²/t`. -/
theorem difference_squared (t x : ℝ) (ht : t ≠ 0) : (t - x) ^ 2 / t = t - 2 * x + x ^ 2 / t := by
  field_simp
  ring

/-- **Each side sees the grid taken twice**: for the grid `M` of a pair, `det (M·Mᵀ) = (det M)²`. -/
theorem grid_det (M : Matrix (Fin 2) (Fin 2) ℝ) : (M * Mᵀ).det = M.det ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_transpose]
  ring

/-- **The correlation of two marks on the shared grid.** With the four cells
`½cos²(b−a)`, `½sin²(b−a)`, `½sin²(b−a)`, `½cos²(b−a)`, the correlation is `cos 2(b − a)`. -/
theorem bell_correlation (a b : ℝ) :
    Real.cos (b - a) ^ 2 / 2 - Real.sin (b - a) ^ 2 / 2 - Real.sin (b - a) ^ 2 / 2
      + Real.cos (b - a) ^ 2 / 2 = Real.cos (2 * (b - a)) := by
  rw [Real.cos_two_mul, Real.sin_sq]
  ring

/-- **Bell's value**: with the correlation `cos 2(b − a)` and the settings `a = 0, π/4`,
`b = π/8, 3π/8`, the sum of Bell's test is `2·√2`. -/
theorem bell_value :
    Real.cos (2 * (Real.pi / 8 - 0)) - Real.cos (2 * (3 * Real.pi / 8 - 0))
      + Real.cos (2 * (Real.pi / 8 - Real.pi / 4)) + Real.cos (2 * (3 * Real.pi / 8 - Real.pi / 4))
      = 2 * Real.sqrt 2 := by
  have h1 : 2 * (Real.pi / 8 - 0) = Real.pi / 4 := by ring
  have h2 : 2 * (3 * Real.pi / 8 - 0) = Real.pi - Real.pi / 4 := by ring
  have h3 : 2 * (Real.pi / 8 - Real.pi / 4) = -(Real.pi / 4) := by ring
  have h4 : 2 * (3 * Real.pi / 8 - Real.pi / 4) = Real.pi / 4 := by ring
  rw [h1, h2, h3, h4, Real.cos_pi_sub, Real.cos_neg, Real.cos_pi_div_four]
  ring

/-- **The rule is the square of a turn.** The count along a line, `(t − x)²/t`, is the square of
`√t − x/√t`: the turn at a site is the square root of the count, `T = √t` for the ticking and
`X = x/√t` for the direction. -/
theorem rule_is_turn_squared (t x : ℝ) (ht : 0 < t) :
    (t - x) ^ 2 / t = (Real.sqrt t - x / Real.sqrt t) ^ 2 := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  field_simp
  rw [h2]
  ring

/-- **A site reads its chronon twice, without the mixed part.** With the ruler flip `(ca, sa)` and a
direction of size `(cb, sb)` whose part along the line is `bn`, the law of one direction slows motion
along the line by `1 − ca² (1 − sb² bn²)`. That is `T² + Xn²` for the chronon `T = sa`,
`Xn = ca · sb · bn`: the ticking twice and the direction twice. The rule's `(T − Xn)²` has `− 2 T Xn`
besides, which a site does not read. -/
theorem site_reads_twice (ca sa sb bn : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) :
    1 - ca ^ 2 * (1 - sb ^ 2 * bn ^ 2) = sa ^ 2 + (ca * sb * bn) ^ 2
      ∧ (sa - ca * sb * bn) ^ 2 = (sa ^ 2 + (ca * sb * bn) ^ 2) - 2 * sa * (ca * sb * bn) := by
  constructor
  · linear_combination (-1 : ℝ) * ha
  · ring

/-- **Across the line, direction twice is `c` twice.** For the parts `x₁`, `x₂` of a direction across
a line and `c = x₁ + i x₂`: the three entries of "direction twice" across the line are half of
`|c|² ± Re c²` and half of `Im c²`. The size is what the clock sees, the square what the wave sees. -/
theorem across_twice (x1 x2 : ℝ) :
    let c : ℂ := (x1 : ℂ) + (x2 : ℂ) * Complex.I
    x1 ^ 2 = (Complex.normSq c + (c ^ 2).re) / 2
      ∧ x2 ^ 2 = (Complex.normSq c - (c ^ 2).re) / 2
      ∧ x1 * x2 = (c ^ 2).im / 2 := by
  intro c
  have hn : Complex.normSq c = x1 ^ 2 + x2 ^ 2 := by
    simp [c, Complex.normSq_apply]; ring
  have hsq : c ^ 2 = ((x1 ^ 2 - x2 ^ 2 : ℝ) : ℂ) + ((2 * x1 * x2 : ℝ) : ℂ) * Complex.I :=
    wave_is_square x1 x2
  have hre : (c ^ 2).re = x1 ^ 2 - x2 ^ 2 := by
    rw [hsq]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : (c ^ 2).im = 2 * x1 * x2 := by
    rw [hsq]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hn, hre, him]
  refine ⟨by ring, by ring, by ring⟩

/-! ## One chronon at a site, several sources

A site holds four numbers, a chronon. If the chronons of several sources arrive there and add, the
site holds their sum, and reads the sum twice. That is not the sum of each read twice. -/

/-- **One source: the three counts are one chronon.** With the field `t` and the flow `x` of one
source at a site, the tensor count along the line is the flow twice over the field, and the rule is
the square of field less flow, over the field: nothing but `t` and `x` is needed. -/
theorem one_source_three_counts (t x : ℝ) (ht : t ≠ 0) :
    t - 2 * x + x ^ 2 / t = (t - x) ^ 2 / t := (difference_squared t x ht).symm

/-- **Two sources: what the sum misses.** Each read twice, less the sum read twice, is
`t₁ t₂ / (t₁ + t₂)` times the difference of the two speeds `x₁/t₁ − x₂/t₂`, squared. -/
theorem two_sources_spread (t1 t2 x1 x2 : ℝ) (h1 : 0 < t1) (h2 : 0 < t2) :
    x1 ^ 2 / t1 + x2 ^ 2 / t2 - (x1 + x2) ^ 2 / (t1 + t2)
      = t1 * t2 / (t1 + t2) * (x1 / t1 - x2 / t2) ^ 2 := by
  have h12 : t1 + t2 ≠ 0 := (add_pos h1 h2).ne'
  field_simp
  ring

/-- The same for the whole rule: the two rules added, less the rule of the added chronon. The
field and the flow add, so their parts cancel, and what is left is the tensor count's. -/
theorem two_sources_rule (t1 t2 x1 x2 : ℝ) (h1 : 0 < t1) (h2 : 0 < t2) :
    (t1 - x1) ^ 2 / t1 + (t2 - x2) ^ 2 / t2 - ((t1 + t2) - (x1 + x2)) ^ 2 / (t1 + t2)
      = t1 * t2 / (t1 + t2) * (x1 / t1 - x2 / t2) ^ 2 := by
  have h12 : t1 + t2 ≠ 0 := (add_pos h1 h2).ne'
  field_simp
  ring

/-- **Any number of sources: the sum read twice is never more than each read twice.** -/
theorem sum_twice_le {ι : Type*} (s : Finset ι) (t x : ι → ℝ) (ht : ∀ i ∈ s, 0 < t i) :
    (∑ i ∈ s, x i) ^ 2 / (∑ i ∈ s, t i) ≤ ∑ i ∈ s, x i ^ 2 / t i :=
  Finset.sq_sum_div_le_sum_sq_div s x ht

/-- **A pair seen from far away, in the frame where its momentum adds to nothing.** Two sources
with equal field at the site and opposite flows: the sum read twice has no tensor count at all,
while each read twice has `2 x² / t`. All of the pair's tensor count there is in the difference
of the speeds. -/
theorem pair_at_rest_no_count (t x : ℝ) :
    (x + -x) ^ 2 / (t + t) = 0 ∧ x ^ 2 / t + (-x) ^ 2 / t = 2 * x ^ 2 / t := by
  constructor
  · simp
  · ring

end TopDown.Chi.ChiAlgebra
