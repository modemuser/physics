import TopDown.Body.WriteAndTick

/-!
# Writing into both: ticks used inside, bits shown outside (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-072, BOD-073, BOD-075, BOD-076, EIN-093
**Shows:**
- Formalises top-down statements including field_step_is_weighted_rapidity_step, forced_is_two_writings, two_writings_keep_momentum, shown_is_used_times_clock, one_field_is_the_forced_amount, family_keeps_momentum.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.TwoWritings

/-- **Both, on two nets.** Fields join as speeds do; then clocks multiply and the field's step is
the rapidity's step (read as a field) times the meetings across the link. -/
theorem field_step_is_weighted_rapidity_step (u v t : ℝ) (h : v * (1 + u * t) = u + t)
    (hu : 1 + u ≠ 0) (hv : 1 + v ≠ 0) (ht : 1 + t ≠ 0) :
    v - u = (1 - u * v) * t ∧
      (1 - v) / (1 + v) = (1 - u) / (1 + u) * ((1 - t) / (1 + t)) := by
  constructor
  · linear_combination h
  · rw [div_mul_div_comm, div_eq_div_iff hv (mul_ne_zero hu ht)]
    linear_combination (-2 : ℝ) * h

/-- **The forced amount is two writings**: own rate and seen rate, each over the bits' share. -/
theorem forced_is_two_writings (μ u : ℝ) (hu : 1 + u ≠ 0) :
    2 * μ / (1 + u) ^ 2 = μ / (1 + u) + μ * ((1 - u) / (1 + u)) / (1 + u) := by
  field_simp
  ring

/-- The strength with which body `a` (own rate `μa`, at a place with `Ta`, `Ha`) is pulled by a
body that uses ticks `tb` and shows bits `hb`: minus the slopes of its energy `μa·T/H` in the
ticks' field (`T = 1 − u_T`) and in the bits' field (`H = 1 + u_H`), times what `b` writes. -/
noncomputable def pull (μa Ta Ha tb hb : ℝ) : ℝ := μa * (tb / Ha + Ta / Ha ^ 2 * hb)

/-- **Two writings keep momentum.** Ticks used `μ/H`, bits shown `μ·(T/H)/H`: what `a` feels from
`b` is what `b` feels from `a`. -/
theorem two_writings_keep_momentum (μa μb Ta Ha Tb Hb : ℝ) (ha : Ha ≠ 0) (hb : Hb ≠ 0) :
    pull μa Ta Ha (μb / Hb) (μb * (Tb / Hb) / Hb) =
      pull μb Tb Hb (μa / Ha) (μa * (Ta / Ha) / Ha) := by
  unfold pull
  field_simp

/-- **What shows is what was used times the clock.** -/
theorem shown_is_used_times_clock (μ T H : ℝ) (hH : H ≠ 0) :
    μ * (T / H) / H = μ / H * (T / H) := by
  field_simp

/-- **With one field the two writings are the forced amount.** -/
theorem one_field_is_the_forced_amount (μ T H : ℝ) (hH : H ≠ 0) (h : T + H = 2) :
    μ / H + μ * (T / H) / H = 2 * μ / H ^ 2 := by
  have : T = 2 - H := by linarith
  subst this
  field_simp
  ring

/-! ## The whole family, its budget, and the clock's rule (25 Nov, later)

The two writings are `own = μ/H` and `seen = μ·(T/H)/H`. -/

/-- **The whole family keeps momentum.** Ticks used `A·own + B·seen`, bits shown
`B·own + C·seen`, the same three numbers for every body: what `a` feels from `b` is what `b` feels
from `a`. (`A = C = 1`, `B = 0` is `two_writings_keep_momentum`.) -/
theorem family_keeps_momentum (A B C μa μb Ta Ha Tb Hb : ℝ) (ha : Ha ≠ 0) (hb : Hb ≠ 0) :
    pull μa Ta Ha (A * (μb / Hb) + B * (μb * (Tb / Hb) / Hb))
        (B * (μb / Hb) + C * (μb * (Tb / Hb) / Hb)) =
      pull μb Tb Hb (A * (μa / Ha) + B * (μa * (Ta / Ha) / Ha))
        (B * (μa / Ha) + C * (μa * (Ta / Ha) / Ha)) := by
  unfold pull
  field_simp
  ring

/-- **One body alone** (far from all others, `T = H = 1`) uses as many ticks as it shows bits
exactly when `A = C`. Then ticks' and bits' fields are one field round it, and it is the static
paper's body. -/
theorem one_body_alone (A B C μ : ℝ) (hμ : μ ≠ 0) :
    A * (μ / 1) + B * (μ * (1 / 1) / 1) = B * (μ / 1) + C * (μ * (1 / 1) / 1) ↔ A = C := by
  constructor
  · intro h
    have : (A - C) * μ = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hμ
    linarith
  · intro h; rw [h]; ring

/-- **The budget of the family** (`C = A`): ticks used less bits shown is
`(A − B)·μ·(H − T)/H²`. -/
theorem budget_of_the_family (A B μ T H : ℝ) (hH : H ≠ 0) :
    (A * (μ / H) + B * (μ * (T / H) / H)) - (B * (μ / H) + A * (μ * (T / H) / H)) =
      (A - B) * μ * (H - T) / H ^ 2 := by
  field_simp
  ring

/-- **The budget picks one member.** If a body in a field (`H ≠ T`) uses as many ticks as it
shows bits, then `A = B`: equal shares, the single field. -/
theorem budget_picks_equal_shares (A B μ T H : ℝ) (hH : H ≠ 0) (hμ : μ ≠ 0) (hTH : H ≠ T)
    (h : A * (μ / H) + B * (μ * (T / H) / H) = B * (μ / H) + A * (μ * (T / H) / H)) : A = B := by
  have e := budget_of_the_family A B μ T H hH
  rw [h, sub_self] at e
  have h2 : (A - B) * μ * (H - T) = 0 := by
    have := e.symm
    rw [div_eq_zero_iff] at this
    rcases this with h3 | h3
    · exact h3
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3) hH
  have hne : H - T ≠ 0 := sub_ne_zero.mpr hTH
  have h3 : (A - B) * μ = 0 := (mul_eq_zero.mp h2).resolve_right hne
  have h4 : A - B = 0 := (mul_eq_zero.mp h3).resolve_right hμ
  linarith

/-- **Half and whole.** With bits shown at the own rate over the bits' share and ticks used at
the seen rate (`A = C = 0`, `B = 1`), in one field `u`: the bits' writing is `μ/(1 + u)`, half
the potential at first order; the mean of the two is the forced amount `μ/(1 + u)²`, the
whole. -/
theorem half_and_whole (μ u : ℝ) (hu : 1 + u ≠ 0) :
    (μ / (1 + u) + μ * ((1 - u) / (1 + u)) / (1 + u)) / 2 = μ / (1 + u) ^ 2 := by
  field_simp
  ring

/-! ## Keeping the budget (25 Nov, evening)

-/

/-- **The shares add to one in every member.** Whatever the ticks' and the bits' counts at a
place, the shares `α = T/(T + H)`, `ω = H/(T + H)` add to one, and the clock `α/ω` is `T/H`. What
the family changes is the total `T + H`, not this. -/
theorem shares_add_to_one_always (T H : ℝ) (h : T + H ≠ 0) (hH : H ≠ 0) :
    T / (T + H) + H / (T + H) = 1 ∧ (T / (T + H)) / (H / (T + H)) = T / H := by
  constructor
  · rw [← add_div, div_self h]
  · field_simp

/-- **With the total kept, a body writes its own rate over the ruler.** Equal shares of the two
writings, where `T + H = 2`: `μ/H²`, and `H²` is the ruler (the meetings of two bits). -/
theorem total_kept_own_rate_over_ruler (μ T H : ℝ) (hH : H ≠ 0) (h : T + H = 2) :
    (μ / H + μ * (T / H) / H) / 2 = μ / H ^ 2 := by
  rw [one_field_is_the_forced_amount μ T H hH h]
  ring

/-- **Two bodies at rest, the whole rule: short by twice.** Two bodies of own rates `μ₁`, `μ₂`
write `σ₁`, `σ₂`; the field of each at the other is `k` times what it writes. With the whole
rule `σ = μ/(1 + u)²`, what is seen from far, `σ₁ + σ₂`, falls short of `μ₁ + μ₂` by
`4·k·σ₁·σ₂` and a term with `k²`. -/
theorem short_by_twice (μ1 μ2 σ1 σ2 k : ℝ) (h1 : σ1 * (1 + k * σ2) ^ 2 = μ1)
    (h2 : σ2 * (1 + k * σ1) ^ 2 = μ2) :
    (μ1 + μ2) - (σ1 + σ2) = 4 * k * σ1 * σ2 + k ^ 2 * σ1 * σ2 * (σ1 + σ2) := by
  rw [← h1, ← h2]
  ring

/-- **The half rule: short by once.** With `σ = μ/(1 + u)`, the shortfall is `2·k·σ₁·σ₂`,
exactly. -/
theorem short_by_once (μ1 μ2 σ1 σ2 k : ℝ) (h1 : σ1 * (1 + k * σ2) = μ1)
    (h2 : σ2 * (1 + k * σ1) = μ2) :
    (μ1 + μ2) - (σ1 + σ2) = 2 * k * σ1 * σ2 := by
  rw [← h1, ← h2]
  ring

section clock
variable {R : Type*} [CommRing R] (D : Fin 3 → Derivation ℤ R R)

/-- **The clock's rule is the ticks' rule.** For a clock `N` and a ruler's root `ψ` (the bits'
field `H`): the clock's own expression, the steps of `ψ²·(step of N)` added up, is
`ψ·(Laplacian of N·ψ) − N·ψ·(Laplacian of ψ)`. So where the bits' field adds (`Laplacian of ψ`
nothing), the clock obeys its rule exactly when `T = N·ψ`, the ticks' field, adds. -/
theorem clock_rule_is_ticks_rule (N ψ : R) :
    D 0 (ψ * ψ * D 0 N) + D 1 (ψ * ψ * D 1 N) + D 2 (ψ * ψ * D 2 N) =
      ψ * (D 0 (D 0 (N * ψ)) + D 1 (D 1 (N * ψ)) + D 2 (D 2 (N * ψ))) -
        N * ψ * (D 0 (D 0 ψ) + D 1 (D 1 ψ) + D 2 (D 2 ψ)) := by
  simp only [Derivation.leibniz, smul_eq_mul, map_add]
  ring

end clock

end TopDown.Body.TwoWritings
