import Mathlib

/-!
# What a body writes and how fast it ticks (the old box W46, for one body) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-057, BOD-058, BOD-060, BOD-061, BOD-067, BOD-069, BOD-071
**Shows:**
- Formalises top-down statements including shares, per_bit_is_rate_over_ticks, static_is_rate_times_bits, forced_is_rate_over_meetings, first_orders, static_against_per_bit.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.WriteAndTick

/-- **The shares and the field.** -/
theorem shares (α ω u : ℝ) (h : α + ω = 1) (hu : u = ω - α) :
    2 * α = 1 - u ∧ 2 * ω = 1 + u ∧ 4 * α * ω = 1 - u ^ 2 := by
  subst hu
  refine ⟨by linarith, by linarith, ?_⟩
  have : ω = 1 - α := by linarith
  subst this
  ring

/-- **What a body writes is its rate over twice the share of ticks.** -/
theorem per_bit_is_rate_over_ticks (μ α ω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) :
    μ / (2 * ω) = μ * α / ω / (2 * α) := by
  field_simp

/-- **The static cell writes its rate times twice the share of bits.** -/
theorem static_is_rate_times_bits (μ α ω : ℝ) (hω : ω ≠ 0) :
    μ * (2 * α) = μ * α / ω * (2 * ω) := by
  field_simp

/-- **The forced source is the rate over the meetings.** -/
theorem forced_is_rate_over_meetings (μ α ω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) :
    μ / (2 * ω) ^ 2 = μ * α / ω / (4 * α * ω) := by
  field_simp
  ring

/-- **To first order**: the rate and the forced source fall by all of the potential, the static
cell and `μ/(2ω)` by half of it. Each is given with what is left over. -/
theorem first_orders (u : ℝ) (h1 : 1 + u ≠ 0) :
    (1 - u) / (1 + u) = 1 - 2 * u + 2 * u ^ 2 / (1 + u) ∧
      1 / (1 + u) ^ 2 = 1 - 2 * u + u ^ 2 * (3 + 2 * u) / (1 + u) ^ 2 ∧
      1 / (1 + u) = 1 - u + u ^ 2 / (1 + u) := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **The static cell against `μ/(2ω)`**: the factor between them is the meetings `4αω`. -/
theorem static_against_per_bit (μ α ω : ℝ) (hω : ω ≠ 0) :
    μ * (2 * α) = μ * (4 * α * ω) / (2 * ω) := by
  field_simp
  ring

/-! ## The lead tested: "a cell marks a share of the meetings"

The lead: a cell's own rate is its share `k` times the meetings
`4αω`. -/

/-- **The lead gives back the static rule unchanged.** A body of own rate `k·4αω` that writes
its own rate over `2ω` writes `k·2α`: what the static paper's cell writes already. -/
theorem lead_is_the_static_rule (k α ω : ℝ) (hω : ω ≠ 0) :
    k * (4 * α * ω) / (2 * ω) = k * (2 * α) := by
  field_simp
  ring

/-- **How fast such a cell ticks, seen from far**: as the square of twice the tick share, not
as the clock. -/
theorem static_cell_rate (k α ω : ℝ) (hω : ω ≠ 0) :
    k * (4 * α * ω) * (α / ω) = k * (2 * α) ^ 2 := by
  field_simp
  ring

/-- **The static paper's own rise in far mass is that rate.** Two cells by the static rule,
`a = P·(1 − b·G/2)` and `b = Q·(1 − a·G/2)` (`HalfPotential.source_half`; `G` one over the
distance). Bringing the first in raises the far mass from `Q` to `a + b`, by
`P·(1 − b·G/2)·(1 − Q·G/2)`: `P` times twice the tick share where it is, with the other as it
is, times the same with the other as it was alone. For a light first cell the two are the same
and the rise is `P·(2α)²`. -/
theorem static_rise (a b P Q G : ℝ) (hP : a = P * (1 - b * G / 2))
    (hQ : b = Q * (1 - a * G / 2)) :
    a + b - Q = P * (1 - b * G / 2) * (1 - Q * G / 2) := by
  linear_combination (1 - Q * G / 2) * hP + hQ

/-- **The square of the tick share against the clock**: they differ by the meetings. -/
theorem square_against_clock (α ω : ℝ) (hω : ω ≠ 0) :
    (2 * α) ^ 2 = α / ω * (4 * α * ω) := by
  field_simp
  ring

/-! ## One mark for each bounce (25 Nov)

We, adopted 24 Nov: a body's marks say that it ticked. Tried 25 Nov: a body makes one mark
for each bounce. Then what it writes in a far tick is its rate of ticking, `μ·α/ω`, in the
field `u`: `μ·(1 − u)/(1 + u)`. -/

/-- **One mark a bounce: all of the potential at first order.** The rate's slope in the field at
`u = 0` is `−2μ`: in the static paper's potential `U = 2u`, the whole of it. (The static cell
`μ·(1 − u)` has slope `−μ`: half.) -/
theorem one_mark_a_bounce_first_order (μ : ℝ) :
    HasDerivAt (fun u : ℝ => μ * (1 - u) / (1 + u)) (-2 * μ) 0 ∧
      HasDerivAt (fun u : ℝ => μ * (1 - u)) (-μ) 0 := by
  have h1 : HasDerivAt (fun u : ℝ => μ * (1 - u)) (-μ) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_sub 1).const_mul μ
    simpa using this
  have h2 : HasDerivAt (fun u : ℝ => 1 + u) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  refine ⟨?_, h1⟩
  have h := h1.div h2 (by norm_num)
  convert h using 1
  norm_num
  ring

/-- **What momentum forces is the slope of the rate, not the rate.** At any field the forced
source `μ/(1 + u)²` is minus half the slope of the rate `μ·(1 − u)/(1 + u)`. -/
theorem forced_is_slope_of_rate (μ u : ℝ) (hu : 1 + u ≠ 0) :
    HasDerivAt (fun v : ℝ => μ * (1 - v) / (1 + v)) (-2 * (μ / (1 + u) ^ 2)) u := by
  have h1 : HasDerivAt (fun v : ℝ => μ * (1 - v)) (-μ) u := by
    have := ((hasDerivAt_id u).const_sub 1).const_mul μ
    simpa using this
  have h2 : HasDerivAt (fun v : ℝ => 1 + v) 1 u := by
    simpa using (hasDerivAt_id u).const_add 1
  have h := h1.div h2 hu
  convert h using 1
  field_simp
  ring

/-- **The two differ by the meetings of ticks with bits.** One mark a bounce writes the forced
amount times `1 − u²` (which is `4αω`): they agree to first order and differ at second. -/
theorem one_mark_against_forced (μ u : ℝ) (hu : 1 + u ≠ 0) :
    μ * (1 - u) / (1 + u) = μ / (1 + u) ^ 2 * (1 - u ^ 2) := by
  field_simp
  ring

/-- **In the rapidity, one mark a bounce IS what momentum forces.** Write the clock as
`e^{−2φ}` (`WaysBalance.clock_is_exp_rapidity`: `φ` the rapidity, the field `u = tanh φ`). The
rate `μ·e^{−2φ}` has the slope `−2` times itself: the rate and (minus half) its slope are the
same. So if what the marks add up to is `φ`, not `u`, a body that writes its rate keeps
momentum exactly. -/
theorem one_mark_is_forced_in_rapidity (μ φ : ℝ) :
    HasDerivAt (fun x : ℝ => μ * Real.exp (-(2 * x))) (-2 * (μ * Real.exp (-(2 * φ)))) φ := by
  have h1 : HasDerivAt (fun x : ℝ => -(2 * x)) (-2) φ := by
    have h0 : HasDerivAt (fun x : ℝ => (-2) * x) (-2) φ := by
      simpa using (hasDerivAt_id φ).const_mul (-2 : ℝ)
    convert h0 using 1
    funext x
    ring
  have h := (h1.exp).const_mul μ
  convert h using 1
  ring

/-- **And only then.** If a body's rate `N` is, at every field, in a fixed proportion to its own
slope (`N' = −c·N`: what it writes is what momentum forces), then `N·e^{c·f}` does not change:
the rate is an exponential of the quantity that adds. -/
theorem rate_is_exponential_of_what_adds (N : ℝ → ℝ) (c : ℝ)
    (h : ∀ f, HasDerivAt N (-c * N f) f) (f : ℝ) :
    HasDerivAt (fun x => N x * Real.exp (c * x)) 0 f := by
  have h1 : HasDerivAt (fun x : ℝ => c * x) c f := by
    simpa using (hasDerivAt_id f).const_mul c
  have h2 := (h f).mul h1.exp
  convert h2 using 1
  ring

/-- **The field and the rapidity cannot both add.** On a line, at a place between two
neighbours with fields `v` and `w`: if the field there is the mean of theirs, and the rapidity
there is the mean of theirs (the clock's square is the product of their clocks), then the two
neighbours have the same field, or the place is where the field is nothing. -/
theorem field_and_rapidity_cannot_both_add (u v w : ℝ) (hu : 1 + u ≠ 0) (hv : 1 + v ≠ 0)
    (hw : 1 + w ≠ 0) (hfield : u = (v + w) / 2)
    (hrap : ((1 - u) / (1 + u)) ^ 2 = (1 - v) / (1 + v) * ((1 - w) / (1 + w))) :
    (v + w) * (v - w) ^ 2 = 0 := by
  subst hfield
  have h2 : (2 + v + w) ≠ 0 := by
    intro h; apply hu; linarith
  rw [div_pow, div_mul_div_comm, div_eq_div_iff (pow_ne_zero 2 hu) (mul_ne_zero hv hw)] at hrap
  nlinarith [hrap]

end TopDown.Body.WriteAndTick
