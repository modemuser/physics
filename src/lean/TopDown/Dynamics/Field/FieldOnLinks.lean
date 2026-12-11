import TopDown.Dynamics.Coupling.WalkMomentum
import TopDown.Dynamics.Field.FieldWalk

/-!
# The field on its links: movers, energy, momentum, and the push at a site (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-012, EIN-019
**Shows:**
- Formalises top-down statements including sum_coord, sum_steps_const, mover_arriving, site_scatter, site_energy, site_push.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Field.FieldOnLinks

open Finset Function TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Dynamics.Field.WaveEnergyBound TopDown.Dynamics.Field.TickEnergy

noncomputable section

/-! ## The eight steps -/

/-- The components of the eight steps cancel. -/
lemma sum_coord (i : Fin 3) : ∑ e ∈ steps, (e i : ℝ) = 0 := by
  have h : ∑ e ∈ steps, ((-e) i : ℝ) = ∑ e ∈ steps, (e i : ℝ) :=
    Finset.sum_equiv (Equiv.neg Z3)
      (fun e => ⟨fun h => TopDown.Statics.Green.GreenSlopeBcc.neg_mem_steps h, fun h => by simpa using TopDown.Statics.Green.GreenSlopeBcc.neg_mem_steps h⟩)
      (fun e _ => rfl)
  have hneg : ∀ e : Z3, ((-e) i : ℝ) = -(e i : ℝ) := fun e => by simp
  simp only [hneg, sum_neg_distrib] at h
  linarith

lemma sum_steps_const (c : ℝ) : ∑ _e ∈ steps, c = 8 * c := by
  rw [sum_const, card_steps, nsmul_eq_mul]; push_cast; ring

/-! ## At one site -/

/-- The mover on the link from `x` to `x + e` between two successive field values. -/
def mover (U₁ U₀ : Z3 → ℝ) (x e : Z3) : ℝ := U₁ x - U₀ (x + e)

/-- The mover that arrives at `x` from its neighbour `x + e`. -/
lemma mover_arriving (U₁ U₀ : Z3 → ℝ) (x e : Z3) : mover U₁ U₀ (x + e) (-e) = U₁ (x + e) - U₀ x := by
  unfold mover; rw [add_neg_cancel_right]

/-- **What leaves a site is twice the mean of what arrived, minus itself**, plus `2g·s` where
something is written. `U₀, U₁, U₂` are three successive field values. -/
theorem site_scatter {U₀ U₁ U₂ s : Z3 → ℝ} {g : ℝ} (x : Z3)
    (h : U₂ x + U₀ x = 2 * avg U₁ x + 2 * g * s x) (e : Z3) :
    mover U₂ U₁ x e = 2 * ((∑ e' ∈ steps, mover U₁ U₀ (x + e') (-e')) / 8)
      - mover U₁ U₀ (x + e) (-e) + 2 * g * s x := by
  simp only [mover_arriving]
  rw [sum_sub_distrib, sum_steps_const]
  unfold mover
  have ha : avg U₁ x = (∑ e' ∈ steps, U₁ (x + e')) / 8 := rfl
  rw [ha] at h
  linarith

/-- **Energy is kept at every site**, in empty space: the eight movers that leave carry the sum of
squares of the eight that arrived. -/
theorem site_energy {U₀ U₁ U₂ : Z3 → ℝ} (x : Z3) (h : U₂ x + U₀ x = 2 * avg U₁ x) :
    ∑ e ∈ steps, mover U₂ U₁ x e ^ 2 = ∑ e ∈ steps, mover U₁ U₀ (x + e) (-e) ^ 2 := by
  simp only [mover_arriving]
  unfold mover
  have ha : ∑ e ∈ steps, U₁ (x + e) = 8 * avg U₁ x := by unfold avg; ring
  have e1 : ∀ e : Z3, (U₂ x - U₁ (x + e)) ^ 2
      = U₂ x ^ 2 - 2 * U₂ x * U₁ (x + e) + U₁ (x + e) ^ 2 := fun e => by ring
  have e2 : ∀ e : Z3, (U₁ (x + e) - U₀ x) ^ 2
      = U₀ x ^ 2 - 2 * U₀ x * U₁ (x + e) + U₁ (x + e) ^ 2 := fun e => by ring
  simp only [e1, e2, sum_add_distrib, sum_sub_distrib, sum_steps_const, ← mul_sum, ha]
  have h2 : U₂ x = 2 * avg U₁ x - U₀ x := by linarith
  rw [h2]; ring

/-- **The push at a site**, in empty space. A mover carries `e·d²` along its link; the ones that
arrive move against their `e`. The momentum of the eight that leave minus that of the eight that
arrived is twice the spread of the field among the eight neighbours, counted with direction. -/
theorem site_push {U₀ U₁ U₂ : Z3 → ℝ} (x : Z3) (h : U₂ x + U₀ x = 2 * avg U₁ x) (i : Fin 3) :
    ∑ e ∈ steps, (e i : ℝ) * mover U₂ U₁ x e ^ 2
        + ∑ e ∈ steps, (e i : ℝ) * mover U₁ U₀ (x + e) (-e) ^ 2
      = 2 * ∑ e ∈ steps, (e i : ℝ) * (U₁ (x + e) - avg U₁ x) ^ 2 := by
  simp only [mover_arriving]
  unfold mover
  have h2 : U₂ x = 2 * avg U₁ x - U₀ x := by linarith
  have key : ∀ e : Z3, (e i : ℝ) * (U₂ x - U₁ (x + e)) ^ 2 + (e i : ℝ) * (U₁ (x + e) - U₀ x) ^ 2
      = 2 * ((e i : ℝ) * (U₁ (x + e) - avg U₁ x) ^ 2) + 2 * (avg U₁ x - U₀ x) ^ 2 * (e i : ℝ) := by
    intro e; rw [h2]; ring
  rw [← sum_add_distrib, sum_congr rfl fun e _ => key e, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_coord, mul_zero, add_zero]

/-! ## Over the lattice -/

lemma tsum_shift (f : Z3 → ℝ) (d : Z3) : ∑' x, f (x + d) = ∑' x, f x :=
  (Equiv.addRight d).tsum_eq f

lemma fs_sq {f : Z3 → ℝ} (hf : FS f) : FS (fun x => f x ^ 2) := by
  have : (fun x => f x ^ 2) = fun x => f x * f x := by funext x; ring
  rw [this]; exact hf.mul_left f

/-- The lattice's own derivative along the axis `i`: the mean over the eight neighbours, each
counted with the sign of its step along that axis. -/
def Dl (i : Fin 3) (f : Z3 → ℝ) (x : Z3) : ℝ := (∑ e ∈ steps, (e i : ℝ) * f (x + e)) / 8

/-- **The field's energy is the sum of the squares of the movers**:
`∑ₓ ∑ₑ d(x,e)² = 8·∑ₓ [U₁² + U₀² − 2·U₁·avg U₀]`. -/
theorem energy_on_links {U₁ U₀ : Z3 → ℝ} (h1 : FS U₁) (h0 : FS U₀) :
    ∑' x, ∑ e ∈ steps, mover U₁ U₀ x e ^ 2
      = 8 * (∑' x, U₁ x ^ 2 + ∑' x, U₀ x ^ 2 - 2 * ∑' x, U₁ x * avg U₀ x) := by
  have hx : ∀ x, ∑ e ∈ steps, mover U₁ U₀ x e ^ 2
      = 8 * U₁ x ^ 2 - 16 * (U₁ x * avg U₀ x) + ∑ e ∈ steps, U₀ (x + e) ^ 2 := by
    intro x
    unfold mover
    have e1 : ∀ e : Z3, (U₁ x - U₀ (x + e)) ^ 2 = U₁ x ^ 2 - 2 * U₁ x * U₀ (x + e) + U₀ (x + e) ^ 2 :=
      fun e => by ring
    have ha : ∑ e ∈ steps, U₀ (x + e) = 8 * avg U₀ x := by unfold avg; ring
    simp only [e1, sum_add_distrib, sum_sub_distrib, sum_steps_const, ← mul_sum, ha]
    ring
  have s1 : Summable fun x => 8 * U₁ x ^ 2 := ((fs_sq h1).summable).mul_left 8
  have s2 : Summable fun x => 16 * (U₁ x * avg U₀ x) := ((h1.mul_left (avg U₀)).summable).mul_left 16
  have s3 : ∀ e ∈ steps, Summable fun x => U₀ (x + e) ^ 2 := fun e _ => (fs_sq (h0.shift e)).summable
  have s3' : Summable fun x => ∑ e ∈ steps, U₀ (x + e) ^ 2 := summable_sum s3
  rw [tsum_congr hx, Summable.tsum_add (s1.sub s2) s3', Summable.tsum_sub s1 s2, tsum_mul_left,
    tsum_mul_left, Summable.tsum_finsetSum s3]
  have e3 : ∀ e ∈ steps, ∑' x, U₀ (x + e) ^ 2 = ∑' x, U₀ x ^ 2 := fun e _ =>
    tsum_shift (fun y => U₀ y ^ 2) e
  rw [sum_congr rfl e3, sum_steps_const]
  ring

/-- **The field's momentum is the sum of the squares of the movers, each with the direction of its
link**: `∑ₓ ∑ₑ eᵢ·d(x,e)² = −16·∑ₓ U₁·Dᵢ U₀`. -/
theorem momentum_on_links {U₁ U₀ : Z3 → ℝ} (h1 : FS U₁) (h0 : FS U₀) (i : Fin 3) :
    ∑' x, ∑ e ∈ steps, (e i : ℝ) * mover U₁ U₀ x e ^ 2 = -16 * ∑' x, U₁ x * Dl i U₀ x := by
  have hx : ∀ x, ∑ e ∈ steps, (e i : ℝ) * mover U₁ U₀ x e ^ 2
      = -16 * (U₁ x * Dl i U₀ x) + ∑ e ∈ steps, (e i : ℝ) * U₀ (x + e) ^ 2 := by
    intro x
    unfold mover
    have e1 : ∀ e : Z3, (e i : ℝ) * (U₁ x - U₀ (x + e)) ^ 2
        = U₁ x ^ 2 * (e i : ℝ) - 2 * U₁ x * ((e i : ℝ) * U₀ (x + e)) + (e i : ℝ) * U₀ (x + e) ^ 2 :=
      fun e => by ring
    have hd : ∑ e ∈ steps, (e i : ℝ) * U₀ (x + e) = 8 * Dl i U₀ x := by unfold Dl; ring
    simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_coord, hd]
    ring
  have hD : FS (Dl i U₀) := by
    have : Dl i U₀ = fun x => ∑ e ∈ steps, ((e i : ℝ) / 8) * U₀ (x + e) := by
      funext x; unfold Dl; rw [sum_div]
      exact sum_congr rfl fun e _ => by ring
    rw [this]
    refine FS.sum steps (fun e x => ((e i : ℝ) / 8) * U₀ (x + e)) fun e _ => ?_
    have h := (h0.shift e).mul_right (fun _ => (e i : ℝ) / 8)
    simpa using h
  have s2 : Summable fun x => -16 * (U₁ x * Dl i U₀ x) := ((h1.mul_left (Dl i U₀)).summable).mul_left (-16)
  have s3 : ∀ e ∈ steps, Summable fun x => (e i : ℝ) * U₀ (x + e) ^ 2 := fun e _ =>
    ((fs_sq (h0.shift e)).summable).mul_left _
  rw [tsum_congr hx, Summable.tsum_add s2 (summable_sum s3), tsum_mul_left, Summable.tsum_finsetSum s3]
  have e3 : ∀ e ∈ steps, ∑' x, (e i : ℝ) * U₀ (x + e) ^ 2 = (e i : ℝ) * ∑' x, U₀ x ^ 2 := fun e _ => by
    rw [tsum_mul_left, tsum_shift (fun y => U₀ y ^ 2) e]
  rw [sum_congr rfl e3, ← sum_mul, sum_coord, zero_mul, add_zero]

/-- **The pushes cancel over the lattice**: `∑ₓ ∑ₑ eᵢ·(U(x+e) − avg U(x))² = 0`. -/
theorem push_sum {U : Z3 → ℝ} (hU : FS U) (i : Fin 3) :
    ∑' x, ∑ e ∈ steps, (e i : ℝ) * (U (x + e) - avg U x) ^ 2 = 0 := by
  -- the same sum as in `momentum_on_links`, with `avg U` in the place of `U₁`
  have hA : FS (avg U) := TickEnergy.fs_avg hU
  have hm := momentum_on_links hA hU i
  have hx : ∀ x, ∑ e ∈ steps, (e i : ℝ) * (U (x + e) - avg U x) ^ 2
      = ∑ e ∈ steps, (e i : ℝ) * mover (avg U) U x e ^ 2 := by
    intro x; unfold mover
    exact sum_congr rfl fun e _ => by ring
  rw [tsum_congr hx, hm]
  -- `∑ₓ avg U·Dᵢ U = 0`: the mean is symmetric and the derivative antisymmetric
  have hz : ∑' x, avg U x * Dl i U x = 0 := by
    have hD : ∀ x, avg U x * Dl i U x = (1 / 8 : ℝ) * ∑ e ∈ steps, (e i : ℝ) * (avg U x * U (x + e)) := by
      intro x
      have : ∑ e ∈ steps, (e i : ℝ) * (avg U x * U (x + e)) = avg U x * ∑ e ∈ steps, (e i : ℝ) * U (x + e) := by
        rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
      rw [this]; unfold Dl; ring
    have s : ∀ e ∈ steps, Summable fun x => (e i : ℝ) * (avg U x * U (x + e)) := fun e _ =>
      ((hA.mul_left _).summable).mul_left _
    rw [tsum_congr hD, tsum_mul_left, Summable.tsum_finsetSum s]
    have hc : ∀ e ∈ steps, ∑' x, (e i : ℝ) * (avg U x * U (x + e)) = (e i : ℝ) * cor e (avg U) U := fun e _ => by
      rw [tsum_mul_left]; rfl
    rw [sum_congr rfl hc]
    -- pair `e` with `−e`: `cor (−e) (avg U) U = cor e U (avg U) = cor e (avg U) U`
    have hsym : ∀ e : Z3, cor (-e) (avg U) U = cor e (avg U) U := by
      intro e
      have h1 : cor (-e) (avg U) U = cor e U (avg U) := cor_neg e U (avg U)
      rw [h1]
      -- `∑ₓ U(x)·avg U(x+e) = ∑ₓ avg U(x)·U(x+e)`: the mean is symmetric and commutes with shifts
      have a1 : cor e U (avg U) = Ba U (fun y => U (y + e)) := by
        unfold cor Ba
        refine tsum_congr fun x => ?_
        congr 1
        unfold avg
        congr 1
        exact sum_congr rfl fun d _ => by rw [add_right_comm]
      have a2 : cor e (avg U) U = Ba (fun y => U (y + e)) U := by
        unfold cor Ba
        exact tsum_congr fun x => mul_comm _ _
      rw [a1, a2]
      exact Ba_comm hU (hU.shift e)
    have hre : ∑ e ∈ steps, ((-e) i : ℝ) * cor (-e) (avg U) U = ∑ e ∈ steps, (e i : ℝ) * cor e (avg U) U :=
      Finset.sum_equiv (Equiv.neg Z3)
        (fun e => ⟨fun h => TopDown.Statics.Green.GreenSlopeBcc.neg_mem_steps h, fun h => by simpa using TopDown.Statics.Green.GreenSlopeBcc.neg_mem_steps h⟩)
        (fun e _ => rfl)
    have hneg : ∑ e ∈ steps, ((-e) i : ℝ) * cor (-e) (avg U) U = -∑ e ∈ steps, (e i : ℝ) * cor e (avg U) U := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun e _ => by rw [hsym e]; simp
    have : ∑ e ∈ steps, (e i : ℝ) * cor e (avg U) U = 0 := by linarith
    rw [this, mul_zero]
  rw [hz, mul_zero]

/-! ## Two lines of arithmetic -/

/-- The three powers radiated by two bodies in orbit add up to general relativity's formula:
the field `q/30 + 13T²/30`, the label `−q/3`, the potential of the stress `q/2 − T²/2`, with
`q = Q⃛:Q⃛` and `T` its trace. -/
theorem radiated_sum (q T : ℝ) :
    (q / 30 + 13 / 30 * T ^ 2) + (-(q / 3)) + (q / 2 - T ^ 2 / 2) = (q - T ^ 2 / 3) / 5 := by
  ring

/-- What light along a unit direction `n` sees. With `U = Φ + W_kk`, `h₀₀ = 2U`, `h₀ₙ = −4·L·n`
and `hₙₙ = 2Φ − 2W_kk + 4W_nn`, the sum `h₀₀ + 2h₀ₙ + hₙₙ` is four times `Φ − 2·L·n + W_nn`, and for
one body that is the potential of `m·(1 − n·v)²`. -/
theorem light_along (Φ Wkk Ln Wnn : ℝ) :
    2 * (Φ + Wkk) + 2 * (-4 * Ln) + (2 * Φ - 2 * Wkk + 4 * Wnn) = 4 * (Φ - 2 * Ln + Wnn) := by
  ring

theorem count_along (m nv : ℝ) : m - 2 * (m * nv) + m * nv ^ 2 = m * (1 - nv) ^ 2 := by
  ring

/-! ## On the links only the field travels -/

/-- **After two steps a link amplitude is what it was, plus twice the change of the reading along
its link.** For the walk of `FieldWalk.lean`, any state, matter on any sites. So nothing on the links
changes over two steps except by the field: a part of the walk that the reading does not show stays
where it is. One walk carries one travelling thing. -/
theorem links_two_steps (k : Z3 → ℝ) (s : FieldWalk.St) (y e : Z3) :
    (FieldWalk.step k (FieldWalk.step k s)).b y e
      = s.b y e + 2 * (FieldWalk.read k (FieldWalk.step k s) (y + e) - FieldWalk.read k s y) := by
  show 2 * FieldWalk.read k (FieldWalk.step k s) (y + e) - FieldWalk.out k s (y + e + -e) (- -e) = _
  rw [add_neg_cancel_right, neg_neg]
  unfold FieldWalk.out
  ring

/-- **What the reading does not show stays.** If the reading of a walk vanishes at two successive
steps at the two ends of a link, the amplitude on that link is the same two steps later. -/
theorem silent_stays (k : Z3 → ℝ) (s : FieldWalk.St) (y e : Z3)
    (h0 : FieldWalk.read k s y = 0) (h1 : FieldWalk.read k (FieldWalk.step k s) (y + e) = 0) :
    (FieldWalk.step k (FieldWalk.step k s)).b y e = s.b y e := by
  rw [links_two_steps, h0, h1]; ring

/-! ## The weights are forced -/

section Weights

open TopDown.Dynamics.Coupling.WalkMomentum

variable {A V : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module A V]

/-- **The weight of a potential's energy is fixed by its place in a body's energy.** Let a potential
obey the rule in time with the source `src`, and let the energy of the bodies change in one step by
`c` times the work `½·I(src·(U(t+1) − U(t−1)))` (for the field `U` itself `c = −1`: a body's energy
changes by `−σ·∂ₜU`; for the label, which enters as `+4·L·p`, `c = 4`; for a ruler by direction,
`−2·W·pp/E`, `c = −2`). Then the bodies' energy plus `−c` times the potential's energy `Ef` is kept. -/
theorem weight_forced (S : Setting A V) (g : ℝ) (hg : g ≠ 0) {U₀ U₁ U₂ src : A}
    (h : U₂ + U₀ = S.avg U₁ + S.avg U₁ + (2 * g) • src) (c Eb₀ Eb₁ : ℝ)
    (hb : Eb₁ - Eb₀ = c * ((1 / 2) * S.I (src * (U₂ - U₀)))) :
    Eb₁ + -c * Ef S g U₁ U₂ = Eb₀ + -c * Ef S g U₀ U₁ := by
  have hf := field_energy S g hg h
  linear_combination hb - c * hf

/-- **And no other weight will do**, as soon as the sources do work: if the bodies' energy plus `w`
times the potential's energy is kept in a step in which the work is not zero, then `w = −c`. -/
theorem weight_unique (S : Setting A V) (g : ℝ) (hg : g ≠ 0) {U₀ U₁ U₂ src : A}
    (h : U₂ + U₀ = S.avg U₁ + S.avg U₁ + (2 * g) • src) (c w Eb₀ Eb₁ : ℝ)
    (hb : Eb₁ - Eb₀ = c * ((1 / 2) * S.I (src * (U₂ - U₀))))
    (hw : S.I (src * (U₂ - U₀)) ≠ 0)
    (hkept : Eb₁ + w * Ef S g U₁ U₂ = Eb₀ + w * Ef S g U₀ U₁) : w = -c := by
  have hf := field_energy S g hg h
  have h1 : (w + c) * ((1 / 2) * S.I (src * (U₂ - U₀))) = 0 := by
    linear_combination hkept - hb - w * hf
  have h2 : (1 / 2 : ℝ) * S.I (src * (U₂ - U₀)) ≠ 0 := mul_ne_zero (by norm_num) hw
  have h3 : w + c = 0 := (mul_eq_zero.mp h1).resolve_right h2
  linarith

end Weights

/-! ## The tie between two potentials is kept by the rule -/

/-- The quantity that ties a potential `Φ` to three others `L 0, L 1, L 2`: the change of `Φ` over
two steps plus the differences of the `L i` along three lattice vectors `a i`. -/
def tie (a : Fin 3 → Z3) (Φ : ℕ → Z3 → ℝ) (L : Fin 3 → ℕ → Z3 → ℝ) (t : ℕ) (x : Z3) : ℝ :=
  Φ (t + 2) x - Φ t x + ∑ i, (L i (t + 1) (x + a i) - L i (t + 1) (x - a i))

lemma avg_shift_add (f : Z3 → ℝ) (d x : Z3) : avg (fun y => f (y + d)) x = avg f (x + d) := by
  unfold avg
  congr 1
  exact sum_congr rfl fun e _ => by
    show f (x + e + d) = f (x + d + e)
    rw [add_right_comm]

lemma avg_shift_sub (f : Z3 → ℝ) (d x : Z3) : avg (fun y => f (y - d)) x = avg f (x - d) := by
  unfold avg
  congr 1
  exact sum_congr rfl fun e _ => by
    show f (x + e - d) = f (x - d + e)
    rw [show x + e - d = x - d + e by abel]

/-- **The tie obeys the rule with no source, if the sources obey the bookkeeping.** `Φ` and the
`L i` obey the rule in time with the sources `s0` and `sv i`. If the sources satisfy
`s0(t+2) − s0(t) + ∑ᵢ (sv i (t+1, x + aᵢ) − sv i (t+1, x − aᵢ)) = 0` (what a site holds changes by
what crosses to its neighbours), then `tie` obeys the rule in empty space. -/
theorem tie_rule (a : Fin 3 → Z3) (g : ℝ) (Φ s0 : ℕ → Z3 → ℝ) (L sv : Fin 3 → ℕ → Z3 → ℝ)
    (hΦ : ∀ t x, Φ (t + 2) x + Φ t x = 2 * avg (Φ (t + 1)) x + 2 * g * s0 (t + 1) x)
    (hL : ∀ i t x, L i (t + 2) x + L i t x = 2 * avg (L i (t + 1)) x + 2 * g * sv i (t + 1) x)
    (hs : ∀ t x, s0 (t + 2) x - s0 t x + ∑ i, (sv i (t + 1) (x + a i) - sv i (t + 1) (x - a i)) = 0)
    (t : ℕ) (x : Z3) :
    tie a Φ L (t + 2) x + tie a Φ L t x = 2 * avg (tie a Φ L (t + 1)) x := by
  have hav : avg (tie a Φ L (t + 1)) x
      = avg (Φ (t + 3)) x - avg (Φ (t + 1)) x
        + ∑ i, (avg (L i (t + 2)) (x + a i) - avg (L i (t + 2)) (x - a i)) := by
    have e : tie a Φ L (t + 1) = fun y => Φ (t + 3) y - Φ (t + 1) y
        + ((L 0 (t + 2) (y + a 0) - L 0 (t + 2) (y - a 0))
          + (L 1 (t + 2) (y + a 1) - L 1 (t + 2) (y - a 1))
          + (L 2 (t + 2) (y + a 2) - L 2 (t + 2) (y - a 2))) := by
      funext y; unfold tie; rw [Fin.sum_univ_three]
    rw [e, Fin.sum_univ_three, ← avg_shift_add (L 0 (t + 2)), ← avg_shift_sub (L 0 (t + 2)),
      ← avg_shift_add (L 1 (t + 2)), ← avg_shift_sub (L 1 (t + 2)),
      ← avg_shift_add (L 2 (t + 2)), ← avg_shift_sub (L 2 (t + 2))]
    unfold avg
    simp only [sum_add_distrib, sum_sub_distrib]
    ring
  rw [hav]
  unfold tie
  simp only [Fin.sum_univ_three] at hs ⊢
  have p1 := hΦ (t + 2) x
  have p0 := hΦ t x
  have q0p := hL 0 (t + 1) (x + a 0)
  have q0m := hL 0 (t + 1) (x - a 0)
  have q1p := hL 1 (t + 1) (x + a 1)
  have q1m := hL 1 (t + 1) (x - a 1)
  have q2p := hL 2 (t + 1) (x + a 2)
  have q2m := hL 2 (t + 1) (x - a 2)
  have c := hs (t + 1) x
  linear_combination p1 - p0 + q0p - q0m + q1p - q1m + q2p - q2m + 2 * g * c

/-- **The tie is kept**: if it holds at two successive steps it holds for ever. -/
theorem tie_kept (a : Fin 3 → Z3) (g : ℝ) (Φ s0 : ℕ → Z3 → ℝ) (L sv : Fin 3 → ℕ → Z3 → ℝ)
    (hΦ : ∀ t x, Φ (t + 2) x + Φ t x = 2 * avg (Φ (t + 1)) x + 2 * g * s0 (t + 1) x)
    (hL : ∀ i t x, L i (t + 2) x + L i t x = 2 * avg (L i (t + 1)) x + 2 * g * sv i (t + 1) x)
    (hs : ∀ t x, s0 (t + 2) x - s0 t x + ∑ i, (sv i (t + 1) (x + a i) - sv i (t + 1) (x - a i)) = 0)
    (h0 : ∀ x, tie a Φ L 0 x = 0) (h1 : ∀ x, tie a Φ L 1 x = 0) :
    ∀ t x, tie a Φ L t x = 0 := by
  have key : ∀ t, (∀ x, tie a Φ L t x = 0) ∧ (∀ x, tie a Φ L (t + 1) x = 0) := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1⟩
    | succ t ih =>
      refine ⟨ih.2, fun x => ?_⟩
      have r := tie_rule a g Φ s0 L sv hΦ hL hs t x
      have z : avg (tie a Φ L (t + 1)) x = 0 := by
        have : tie a Φ L (t + 1) = fun _ => 0 := funext ih.2
        rw [this]; unfold avg; simp
      rw [ih.1 x, z] at r
      linarith
  exact fun t => (key t).1

end

end TopDown.Dynamics.Field.FieldOnLinks
