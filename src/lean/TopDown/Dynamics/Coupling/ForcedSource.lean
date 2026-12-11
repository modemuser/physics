import TopDown.Statics.Curvature.PPN

/-!
# The source is forced by the conservation of momentum (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-032, EIN-008, EIN-016, EIN-095, STA-050, WAL-098
**Shows:**
- Formalises top-down statements including sum_pick, total_force_zero_iff, forced_proportional, hasDerivAt_H, forcedSource_rest, forcedSource_rest_slope.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- H from ticks and bits.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Coupling.ForcedSource

open Finset

noncomputable section

/-! ## Momentum is conserved only if the source is the coupling -/

lemma sum_pick {n : ℕ} (f : Fin n → ℝ) (a₀ : Fin n) :
    ∑ a, f a * (if a = a₀ then 1 else 0) = f a₀ := by
  simp

/-- **The forces add up to zero for every arrangement exactly when `c_a·σ_b = c_b·σ_a`.** -/
theorem total_force_zero_iff {n : ℕ} (c σ : Fin n → ℝ) :
    (∀ K : Fin n → Fin n → ℝ, (∀ a b, K a b = -K b a) → ∑ a, ∑ b, c a * σ b * K a b = 0) ↔
      ∀ a b, c a * σ b = c b * σ a := by
  constructor
  · intro h a₀ b₀
    let ia : Fin n → ℝ := fun a => if a = a₀ then 1 else 0
    let ib : Fin n → ℝ := fun a => if a = b₀ then 1 else 0
    have hK := h (fun a b => ia a * ib b - ib a * ia b) (fun a b => by ring)
    have e : ∑ a, ∑ b, c a * σ b * (ia a * ib b - ib a * ia b) =
        (∑ a, c a * ia a) * (∑ b, σ b * ib b) - (∑ a, c a * ib a) * (∑ b, σ b * ia b) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e, sum_pick, sum_pick, sum_pick, sum_pick] at hK
    linarith
  · intro h K hK
    have hswap : ∑ a, ∑ b, c a * σ b * K a b = ∑ a, ∑ b, c b * σ a * K b a := Finset.sum_comm
    have hneg : ∑ a, ∑ b, c b * σ a * K b a = -∑ a, ∑ b, c a * σ b * K a b := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hK b a, ← h a b]; ring
    linarith

/-- **The source strength is the coupling, up to one constant for all bodies.** -/
theorem forced_proportional {n : ℕ} (c σ : Fin n → ℝ) (h : ∀ a b, c a * σ b = c b * σ a)
    {b₀ : Fin n} (hb : σ b₀ ≠ 0) : ∀ a, c a = c b₀ / σ b₀ * σ a := by
  intro a
  have := h a b₀
  field_simp
  linarith

/-! ## The coupling of paper I's body -/

/-- The energy of a body with dispersion `E` and momentum `p` in the field `U`:
clock `(1 − U/2)/(1 + U/2)` times `E` at the momentum rescaled by the ruler `(1 + U/2)²`. -/
def H (E : ℝ → ℝ) (p U : ℝ) : ℝ := (1 - U / 2) / (1 + U / 2) * E (p / (1 + U / 2) ^ 2)

/-- The forced source: `(E(q) + (1 − U/2)·q·E'(q))/(1 + U/2)²` with `q = p/(1 + U/2)²`. -/
def forcedSource (E : ℝ → ℝ) (E' p U : ℝ) : ℝ :=
  (E (p / (1 + U / 2) ^ 2) + (1 - U / 2) * (p / (1 + U / 2) ^ 2) * E') / (1 + U / 2) ^ 2

/-- **The coupling of the body to the field**: `∂H/∂U = −forcedSource`. -/
theorem hasDerivAt_H {E : ℝ → ℝ} {E' p U : ℝ} (hψ : 1 + U / 2 ≠ 0)
    (hE : HasDerivAt E E' (p / (1 + U / 2) ^ 2)) :
    HasDerivAt (fun u => H E p u) (-forcedSource E E' p U) U := by
  have hid : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) U := (hasDerivAt_id U).div_const 2
  have hψ' : HasDerivAt (fun u : ℝ => 1 + u / 2) (1 / 2) U := hid.const_add 1
  have hnum : HasDerivAt (fun u : ℝ => 1 - u / 2) (-(1 / 2)) U := hid.const_sub 1
  have hN := hnum.div hψ' hψ
  have hq : HasDerivAt (fun u : ℝ => p / (1 + u / 2) ^ 2)
      ((0 * (1 + U / 2) ^ 2 - p * (2 * (1 + U / 2) ^ (2 - 1) * (1 / 2))) / ((1 + U / 2) ^ 2) ^ 2) U :=
    (hasDerivAt_const U p).div (hψ'.pow 2) (pow_ne_zero 2 hψ)
  have hEq := hE.comp U hq
  have h := hN.mul hEq
  have hfun : (fun u => H E p u) =
      ((fun u : ℝ => 1 - u / 2) / fun u => 1 + u / 2) * E ∘ fun u => p / (1 + u / 2) ^ 2 := by
    funext u; rfl
  rw [hfun]
  convert h using 1
  unfold forcedSource
  simp only [Function.comp_apply, Pi.div_apply, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
  have h1 : 1 - U / 2 = 2 - (1 + U / 2) := by ring
  rw [h1]
  generalize E (p / (1 + U / 2) ^ 2) = e
  generalize 1 + U / 2 = ψ at hψ ⊢
  field_simp
  ring

/-- **A body at rest writes its mass divided by the local ruler.** -/
theorem forcedSource_rest (E : ℝ → ℝ) (E' U : ℝ) :
    forcedSource E E' 0 U = E 0 / (1 + U / 2) ^ 2 := by
  unfold forcedSource
  simp

/-- **To first order the source of a body at rest falls by the full potential**: the slope of
`m/(1 + U/2)²` at `U = 0` is `−m`. -/
theorem forcedSource_rest_slope (m : ℝ) :
    HasDerivAt (fun U : ℝ => m / (1 + U / 2) ^ 2) (-m) 0 := by
  have hid : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
  have hψ' : HasDerivAt (fun u : ℝ => 1 + u / 2) (1 / 2) 0 := hid.const_add 1
  have h := (hasDerivAt_const (0 : ℝ) m).div (hψ'.pow 2) (by norm_num)
  convert h using 1
  norm_num

/-- **Without a field a moving body writes `E + p·E'`**: its energy plus momentum times speed. -/
theorem forcedSource_flat (E : ℝ → ℝ) (E' p : ℝ) : forcedSource E E' p 0 = E p + p * E' := by
  unfold forcedSource
  simp

/-- For `E = √(m² + p²)` and speed `v`, `E + p·E' = m(1 + v²)/√(1 − v²)`. -/
theorem rel_source {m v : ℝ} (hm : 0 < m) (hv : v ^ 2 < 1) :
    √(m ^ 2 + (m * v / √(1 - v ^ 2)) ^ 2) +
        (m * v / √(1 - v ^ 2)) * ((m * v / √(1 - v ^ 2)) / √(m ^ 2 + (m * v / √(1 - v ^ 2)) ^ 2)) =
      m * (1 + v ^ 2) / √(1 - v ^ 2) := by
  have hs : 0 < 1 - v ^ 2 := by linarith
  have hsq : 0 < √(1 - v ^ 2) := Real.sqrt_pos.mpr hs
  have hs2 : √(1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt hs.le
  have hE : √(m ^ 2 + (m * v / √(1 - v ^ 2)) ^ 2) = m / √(1 - v ^ 2) := by
    have e : m ^ 2 + (m * v / √(1 - v ^ 2)) ^ 2 = (m / √(1 - v ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, hs2]
      field_simp
      ring
    rw [e, Real.sqrt_sq (by positivity)]
  rw [hE]
  have hne : √(1 - v ^ 2) ≠ 0 := hsq.ne'
  have hm0 : m ≠ 0 := hm.ne'
  have e2 : (m * v / √(1 - v ^ 2)) * ((m * v / √(1 - v ^ 2)) / (m / √(1 - v ^ 2))) =
      m * v ^ 2 / √(1 - v ^ 2) := by
    field_simp
  rw [e2]
  ring

/-- **With the forced source the two source parameters vanish.** A kinetic coefficient `3` and a
cross coefficient `−2` in the time–time part, whatever the internal-energy and pressure
coefficients and the vector part, give `α₃ = 0` and `ζ₂ = 0`. -/
theorem forced_params (p : TopDown.Statics.Curvature.PPN.Params) (ie pr vec : ℝ)
    (h : TopDown.Statics.Curvature.PPN.ppn p = TopDown.Statics.Curvature.PPN.toStandard (TopDown.Statics.Curvature.PPN.retarded 3 (-2) ie pr vec)) : p.α₃ = 0 ∧ p.ζ₂ = 0 := by
  obtain ⟨-, -, -, -, -, -, h3, h2, -, -⟩ := (TopDown.Statics.Curvature.PPN.ppn_eq_iff p 3 (-2) ie pr vec).mp h
  exact ⟨by linarith, by linarith⟩

/-! ## At rest, in ticks and bits -/

/-- **The clock falls with the field at the rate one over the ruler**:
`d/dU [(1 − U/2)/(1 + U/2)] = −1/(1 + U/2)²`. This is why a body at rest must write its mass over
the local ruler. -/
theorem clock_slope {U : ℝ} (hψ : 1 + U / 2 ≠ 0) :
    HasDerivAt (fun u : ℝ => (1 - u / 2) / (1 + u / 2)) (-(1 / (1 + U / 2) ^ 2)) U := by
  have h := hasDerivAt_H (E := fun _ => (1 : ℝ)) (E' := 0) (p := 0) hψ (hasDerivAt_const _ _)
  have e1 : (fun u => H (fun _ => (1 : ℝ)) 0 u) = fun u : ℝ => (1 - u / 2) / (1 + u / 2) := by
    funext u; simp [H]
  have e2 : forcedSource (fun _ => (1 : ℝ)) 0 0 U = 1 / (1 + U / 2) ^ 2 := by simp [forcedSource]
  rw [e1, e2] at h
  exact h

/-- **One written tick slows the clock by `(τ + η)/(η(η + 1))`.** With `τ` ticks and `η` bits in a
cell the clock reads `τ/η`; writing one tick down makes it `(τ − 1)/(η + 1)`. For many ticks and
bits the loss is the budget over the square of the bits. -/
theorem one_conversion {τ η : ℝ} (hη : η ≠ 0) (hη1 : η + 1 ≠ 0) :
    τ / η - (τ - 1) / (η + 1) = (τ + η) / (η * (η + 1)) := by
  field_simp
  ring

/-- The amount written by a body of strength `c` on one site whose own field is `Q·g`, as a
function of the source strength `Q`: `Q·(1 + Q·g/2)² = c` says `Q = c/(1 + U/2)²` with `U = Q·g`. -/
def demand (g Q : ℝ) : ℝ := Q * (1 + Q * g / 2) ^ 2

lemma demand_strict {g : ℝ} (hg : 0 ≤ g) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    demand g a < demand g b := by
  unfold demand
  have hb : 0 ≤ b := ha.trans hab.le
  have h0 : 0 ≤ 1 + a * g / 2 := by positivity
  have h1 : 1 + a * g / 2 ≤ 1 + b * g / 2 := by nlinarith
  have h2 : (1 + a * g / 2) ^ 2 ≤ (1 + b * g / 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
  calc a * (1 + a * g / 2) ^ 2 ≤ a * (1 + b * g / 2) ^ 2 := mul_le_mul_of_nonneg_left h2 ha
    _ < b * (1 + b * g / 2) ^ 2 := mul_lt_mul_of_pos_right hab (by positivity)

/-- **One body on one site has exactly one static state under the forced rule**, at any
strength: for `c ≥ 0` and `g ≥ 0` there is exactly one `Q ≥ 0` with `Q = c/(1 + Q·g/2)²`. -/
theorem forced_cell_unique {c g : ℝ} (hc : 0 ≤ c) (hg : 0 ≤ g) :
    ∃! Q : ℝ, 0 ≤ Q ∧ demand g Q = c := by
  have hcont : ContinuousOn (demand g) (Set.Icc 0 c) := by
    unfold demand; fun_prop
  have h0 : demand g 0 = 0 := by simp [demand]
  have hcc : c ≤ demand g c := by
    unfold demand
    have : 1 ≤ (1 + c * g / 2) ^ 2 := by
      have : 1 ≤ 1 + c * g / 2 := by nlinarith [mul_nonneg hc hg]
      nlinarith
    nlinarith
  have hmem : c ∈ Set.Icc (demand g 0) (demand g c) := ⟨by rw [h0]; exact hc, hcc⟩
  obtain ⟨Q, hQ, hQc⟩ := intermediate_value_Icc hc hcont hmem
  refine ⟨Q, ⟨hQ.1, hQc⟩, ?_⟩
  rintro Q' ⟨hQ'0, hQ'c⟩
  rcases lt_trichotomy Q' Q with h | h | h
  · have := demand_strict hg hQ'0 h; linarith
  · exact h
  · have := demand_strict hg hQ.1 h; linarith

/-- **Ticks are left on the site exactly while the strength is below `8/g`.** With `U = Q·g` the
field on the site, `U < 2` (the tick share is positive) if and only if `c < 8/g`. Above that the
body would have to write more ticks than arrive. -/
theorem forced_cell_ticks {c g Q : ℝ} (hg : 0 < g) (hQ : 0 ≤ Q) (hQc : demand g Q = c) :
    Q * g < 2 ↔ c < 8 / g := by
  have h8 : demand g (2 / g) = 8 / g := by
    unfold demand; field_simp; ring
  have h2g : 0 ≤ 2 / g := by positivity
  constructor
  · intro h
    have hlt : Q < 2 / g := by rw [lt_div_iff₀ hg]; exact h
    have := demand_strict hg.le hQ hlt
    rw [hQc, h8] at this
    exact this
  · intro h
    by_contra hnot
    push Not at hnot
    have hge : 2 / g ≤ Q := by rw [div_le_iff₀ hg]; exact hnot
    rcases hge.lt_or_eq with hlt | heq
    · have := demand_strict hg.le h2g hlt
      rw [hQc, h8] at this
      linarith
    · rw [← heq, h8] at hQc
      linarith

/-! ## In motion, in steps, beats and runs

Without a field the forced amount is `E + p·v`. For a body with `E = √(m² + p²)` this has three
readings in the body's own terms. A body is a zigzag at full speed: runs to the right of length
`L_r` and to the left of length `L_l`, with a flip between. Its speed is `(L_r − L_l)/(L_r + L_l)`,
and the product `L_r·L_l = 1/m²` does not depend on the speed: at rest both runs are `1/m` long. -/

/-- **Beats and crossings.** `E + p·v = m·(m/E) + 2·p·v`: the mass once per beat of the body's own
clock (`m/E` beats per step) and twice the momentum per site crossed (`v = p/E` sites per step). -/
theorem beats_and_crossings {m p : ℝ} (hm : 0 < m) :
    √(m ^ 2 + p ^ 2) + p * (p / √(m ^ 2 + p ^ 2)) =
      m * (m / √(m ^ 2 + p ^ 2)) + 2 * (p * (p / √(m ^ 2 + p ^ 2))) := by
  have hpos : 0 < m ^ 2 + p ^ 2 := by positivity
  have hE : 0 < √(m ^ 2 + p ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : √(m ^ 2 + p ^ 2) ^ 2 = m ^ 2 + p ^ 2 := Real.sq_sqrt hpos.le
  field_simp
  nlinarith

/-- **The two kinds of run.** With `r = (1 + v)/2` the share of steps to the right and
`l = (1 − v)/2` to the left: the forced amount is `E + p` per step to the right and `E − p` per
step to the left, and the body's own phase is the other way round. -/
theorem run_rates (E p v : ℝ) :
    (1 + v) / 2 * (E + p) + (1 - v) / 2 * (E - p) = E + p * v ∧
      (1 + v) / 2 * (E - p) + (1 - v) / 2 * (E + p) = E - p * v :=
  ⟨by ring, by ring⟩

/-- **Each run writes the square of its length.** A zigzag with runs `L_r = D/m` and
`L_l = 1/(m·D)` (`D` the Doppler factor) has `L_r·L_l = 1/m²`, energy and momentum
`E ± p = m²·L_r, m²·L_l`, speed `(L_r − L_l)/(L_r + L_l)`, forced amount per step
`m²·(L_r² + L_l²)/(L_r + L_l)`, and `2/(L_r + L_l)` flips per step, which is its own phase rate
`E − p·v`. -/
theorem run_squares {m D : ℝ} (hm : 0 < m) (hD : 0 < D) :
    let Lr := D / m
    let Ll := 1 / (m * D)
    let E := m * (D + 1 / D) / 2
    let p := m * (D - 1 / D) / 2
    Lr * Ll = 1 / m ^ 2 ∧ E ^ 2 - p ^ 2 = m ^ 2 ∧ E + p = m ^ 2 * Lr ∧ E - p = m ^ 2 * Ll ∧
      p / E = (Lr - Ll) / (Lr + Ll) ∧
      m ^ 2 * (Lr ^ 2 + Ll ^ 2) / (Lr + Ll) = E + p * (p / E) ∧
      2 / (Lr + Ll) = E - p * (p / E) := by
  intro Lr Ll E p
  have hm0 : m ≠ 0 := hm.ne'
  have hD0 : D ≠ 0 := hD.ne'
  have hD2 : D ^ 2 + 1 ≠ 0 := by positivity
  have hE : E = m * (D ^ 2 + 1) / (2 * D) := by simp only [E]; field_simp
  have hp : p = m * (D ^ 2 - 1) / (2 * D) := by simp only [p]; field_simp
  have hLr : Lr = D / m := rfl
  have hLl : Ll = 1 / (m * D) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLr, hLl]; field_simp
  · rw [hE, hp]; field_simp; ring
  · rw [hE, hp, hLr]; field_simp; ring
  · rw [hE, hp, hLl]; field_simp; ring
  · rw [hE, hp, hLr, hLl]; field_simp
  · rw [hE, hp, hLr, hLl]; field_simp; ring
  · rw [hE, hp, hLr, hLl]; field_simp; ring

/-- The first `L` odd numbers add up to `L²`: a run of `L` steps writes its square if the `k`-th
step writes `2k − 1`. -/
theorem sum_odd (L : ℕ) : ∑ k ∈ Finset.range L, (2 * k + 1) = L ^ 2 := by
  induction L with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **At rest in a field: one bit per flip, over the product.** A body at rest flips `m·α/ω` times
per step (its beats run at the local clock) and must write `m/(2ω)²`; so each flip writes
`1/(4αω)`, one over the product of the two shares. -/
theorem flip_over_product {m α ω : ℝ} (hα : α ≠ 0) (hω : ω ≠ 0) :
    m / (2 * ω) ^ 2 = m * (α / ω) * (1 / (4 * α * ω)) := by
  field_simp
  ring

/-! ## The walk in one dimension, clock only

Paper I's body in one dimension is a walk with a right-moving and a left-moving amplitude and the
flip angle `θ`; its energy `E` obeys `cos E = cos θ·cos p`. With whole steps the field can enter
only through the flip angle, `θ = m·N(U)`: the body's beats run at the local clock. -/

/-- **The energy of the walk rises with the flip angle at the rate `sin θ·cos p / sin E`.** (In the
walk this is the overlap of the right and the left amplitude; run 1011 checks that to rounding.) -/
theorem walk_flip_slope {θ p : ℝ} (h : (Real.cos θ * Real.cos p) ^ 2 < 1) :
    HasDerivAt (fun a : ℝ => Real.arccos (Real.cos a * Real.cos p))
      (Real.sin θ * Real.cos p / √(1 - (Real.cos θ * Real.cos p) ^ 2)) θ := by
  have h1 : Real.cos θ * Real.cos p ≠ -1 := by
    intro e; rw [e] at h; norm_num at h
  have h2 : Real.cos θ * Real.cos p ≠ 1 := by
    intro e; rw [e] at h; norm_num at h
  have hin : HasDerivAt (fun a : ℝ => Real.cos a * Real.cos p) (-Real.sin θ * Real.cos p) θ :=
    (Real.hasDerivAt_cos θ).mul_const (Real.cos p)
  have h3 := (Real.hasDerivAt_arccos h1 h2).comp θ hin
  have h4 : HasDerivAt (fun a : ℝ => Real.arccos (Real.cos a * Real.cos p)) _ θ := h3
  exact h4.congr_deriv (by ring)

/-- **The forced amount of the clock-only walk**: `−dE/dU = m/(1 + U/2)² · sin θ·cos p / sin E`
with `θ = m·(1 − U/2)/(1 + U/2)`: the mass times the overlap of the two amplitudes, over the
ruler. One bit per flip, over the ruler. -/
theorem clock_only_source {m p U : ℝ} (hψ : 1 + U / 2 ≠ 0)
    (h : (Real.cos (m * ((1 - U / 2) / (1 + U / 2))) * Real.cos p) ^ 2 < 1) :
    HasDerivAt (fun u : ℝ => Real.arccos (Real.cos (m * ((1 - u / 2) / (1 + u / 2))) * Real.cos p))
      (-(m / (1 + U / 2) ^ 2 * (Real.sin (m * ((1 - U / 2) / (1 + U / 2))) * Real.cos p /
        √(1 - (Real.cos (m * ((1 - U / 2) / (1 + U / 2))) * Real.cos p) ^ 2)))) U := by
  have hθ : HasDerivAt (fun u : ℝ => m * ((1 - u / 2) / (1 + u / 2))) (m * -(1 / (1 + U / 2) ^ 2)) U :=
    (clock_slope hψ).const_mul m
  have h1 : Real.cos (m * ((1 - U / 2) / (1 + U / 2))) * Real.cos p ≠ -1 := by
    intro e; rw [e] at h; norm_num at h
  have h2 : Real.cos (m * ((1 - U / 2) / (1 + U / 2))) * Real.cos p ≠ 1 := by
    intro e; rw [e] at h; norm_num at h
  have hin := (hθ.cos).mul_const (Real.cos p)
  have h3 := (Real.hasDerivAt_arccos h1 h2).comp U hin
  have h4 : HasDerivAt (fun u : ℝ => Real.arccos (Real.cos (m * ((1 - u / 2) / (1 + u / 2))) * Real.cos p)) _ U := h3
  exact h4.congr_deriv (by ring)

/-! ## A walk with whole steps that feels the ruler

With whole steps a step is always one site, so the ruler cannot shorten a step. It can make the
body dwell: let the flip angle be `μ + θ` at one step and `μ − θ` at the next. The part `θ` flips
and flips back, so a share of the amplitude goes there and back and stays where it was after two
steps. Half the trace of the two steps together is
`cos(μ+θ)·cos(μ−θ)·cos 2p − sin(μ+θ)·sin(μ−θ)`, the cosine of the phase turned in two steps
(by hand: the product of two rotations). -/

lemma two_angle_algebra (a a' b b' x x' : ℝ) (ha : a + a' = 1) (hb : b + b' = 1) (hx : x + x' = 1) :
    1 - ((a' * b - a * b') * (x' - x) - (a * b - a' * b')) = 2 * (a * x' + b * x) := by
  have e1 : a' = 1 - a := by linarith
  have e2 : b' = 1 - b := by linarith
  have e3 : x' = 1 - x := by linarith
  subst e1 e2 e3
  ring

/-- **The walk with two flip angles in turn.** With `E` the phase per step (half the phase of two
steps), `sin² E = sin² μ·cos² p + cos² θ·sin² p`: stated as
`1 − cos(2E) = 2·(sin² μ·cos² p + cos² θ·sin² p)` for the half trace above. For small angles and
momenta `E² = μ² + cos² θ·p²`: a body of mass `μ` in which light runs at `cos θ` sites per step.
With `μ = 0` the walk is light slowed down, `sin E = cos θ·sin p`, and has no mass. -/
theorem two_angle_dispersion (μ θ p : ℝ) :
    1 - (Real.cos (μ + θ) * Real.cos (μ - θ) * Real.cos (2 * p) - Real.sin (μ + θ) * Real.sin (μ - θ)) =
      2 * (Real.sin μ ^ 2 * Real.cos p ^ 2 + Real.cos θ ^ 2 * Real.sin p ^ 2) := by
  have e1 : Real.cos (μ + θ) * Real.cos (μ - θ) =
      Real.cos μ ^ 2 * Real.cos θ ^ 2 - Real.sin μ ^ 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_add, Real.cos_sub]; ring
  have e2 : Real.sin (μ + θ) * Real.sin (μ - θ) =
      Real.sin μ ^ 2 * Real.cos θ ^ 2 - Real.cos μ ^ 2 * Real.sin θ ^ 2 := by
    rw [Real.sin_add, Real.sin_sub]; ring
  have hp := Real.sin_sq_add_cos_sq p
  have e3 : Real.cos (2 * p) = Real.cos p ^ 2 - Real.sin p ^ 2 := by
    rw [Real.cos_two_mul]; linarith
  rw [e1, e2, e3]
  have hθ : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq θ
  have h := two_angle_algebra (Real.sin μ ^ 2) (Real.cos μ ^ 2) (Real.cos θ ^ 2) (Real.sin θ ^ 2)
    (Real.sin p ^ 2) (Real.cos p ^ 2) (Real.sin_sq_add_cos_sq μ) hθ hp
  linarith

/-- The rate at which the speed of light `N/L = (1 − U/2)/(1 + U/2)³` falls with the field:
`(U/2 − 2)/(1 + U/2)⁴`, which is `−2` in a weak field. Light must write twice its momentum. -/
theorem light_speed_slope {U : ℝ} (hψ : 1 + U / 2 ≠ 0) :
    HasDerivAt (fun u : ℝ => (1 - u / 2) / (1 + u / 2) ^ 3) ((U / 2 - 2) / (1 + U / 2) ^ 4) U := by
  have hid : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) U := (hasDerivAt_id U).div_const 2
  have hψ' : HasDerivAt (fun u : ℝ => 1 + u / 2) (1 / 2) U := hid.const_add 1
  have hnum : HasDerivAt (fun u : ℝ => 1 - u / 2) (-(1 / 2)) U := hid.const_sub 1
  have h := hnum.div (hψ'.pow 3) (pow_ne_zero 3 hψ)
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, show (3 - 1 : ℕ) = 2 from rfl, Nat.cast_ofNat]
  have h1 : 1 - U / 2 = 2 - (1 + U / 2) := by ring
  have h2 : U / 2 - 2 = (1 + U / 2) - 3 := by ring
  rw [h1, h2]
  generalize 1 + U / 2 = ψ at hψ ⊢
  field_simp
  ring

end

/-! ## The forced sources of a pair, added up -/

/-- **A pair in orbit weighs its total energy.** To first order each body writes its energy plus
its momentum times its speed, less its mass times the potential of the other: in all
`M + K + V − 2W` with `K` the energy of motion, `V` the sum of momentum times speed and `W` the
energy of attraction. Where `V = W`, which the virial theorem gives for the mean over a bound
orbit in a `1/r` attraction, that is `M + K − W`. -/
theorem pair_in_orbit (M K V W : ℝ) (hV : V = W) : M + K + V - 2 * W = M + K - W := by
  rw [hV]; ring

/-- On a circle `K = W/2` and `V = 2K`: the sum is `M − W/2` at every instant. -/
theorem pair_on_circle (M K W : ℝ) (hK : 2 * K = W) : M + K + 2 * K - 2 * W = M - W / 2 := by
  linarith

/-- **A pair held at rest.** Each source reduced by all of the other's potential, plus `m₁m₂/d`
for what holds them apart (the stress along a strut of length `d` under the force `m₁m₂/d²`), is
each source reduced by half the other's potential: paper I's rule (`HalfPotential.source_half`). -/
theorem pair_held (m1 m2 d : ℝ) :
    m1 * (1 - m2 / d) + m2 * (1 - m1 / d) + m1 * m2 / d
      = m1 * (1 - m2 / d / 2) + m2 * (1 - m1 / d / 2) := by
  ring

end TopDown.Dynamics.Coupling.ForcedSource
