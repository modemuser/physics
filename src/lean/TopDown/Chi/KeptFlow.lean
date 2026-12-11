import TopDown.Chi.PairOfChi
import TopDown.Chi.StepQIsStepE

/-!
# The walk's own kept four numbers, and the back and forth (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-109, BOT-110, BOT-111
**Shows:**
- Formalises top-down statements including up_sq, dn_sq, place_flow, qa_cases, move_amount, moveInv_amount.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.KeptFlow

open Quaternion TopDown.Dynamics.Body.DiracWalk TopDown.Dynamics.Body.DwellFlip TopDown.Chi.ChiFromQuaternion TopDown.Chi.ManyChi
  TopDown.Statics.Green.GreenFunction

noncomputable section

/-! ## The flow of one half along an axis -/

/-- The quaternion unit of each axis. -/
def qa (a : Fin 3) : ℍ[ℝ] := ![Iq, Jq, Kq] a

/-- **Forward part**: its square is `(|χ|² + d)/2`, `d` the χ's direction along the axis. -/
theorem up_sq (a : Fin 3) (χ : ℍ[ℝ]) :
    normSq (up (qa a) χ) = (normSq χ + dirOf χ a) / 2 := by
  fin_cases a <;>
    (simp [up, qa, dirOf, Iq, Jq, Kq, normSq_def']; ring)

/-- **Backward part**: its square is `(|χ|² − d)/2`. -/
theorem dn_sq (a : Fin 3) (χ : ℍ[ℝ]) :
    normSq (dn (qa a) χ) = (normSq χ - dirOf χ a) / 2 := by
  fin_cases a <;>
    (simp [dn, qa, dirOf, Iq, Jq, Kq, normSq_def']; ring)

/-- **What a place sends forward minus what it sends back is its direction along the axis.** -/
theorem place_flow (a : Fin 3) (χ : ℍ[ℝ]) :
    normSq (up (qa a) χ) - normSq (dn (qa a) χ) = dirOf χ a := by
  rw [up_sq, dn_sq]; ring

lemma qa_cases (a : Fin 3) : qa a = Iq ∨ qa a = Jq ∨ qa a = Kq := by
  fin_cases a <;> simp [qa]

/-- **The amount after the first half's move, one axis**: the amount at `n` after the move is
half of `ρ + d` from the place behind plus half of `ρ − d` from the place ahead. (Not the
continuity equation itself.) -/
theorem move_amount (a : Fin 3) (ψ : Z3 → ℍ[ℝ]) (n : Z3) :
    normSq (move (qa a) a ψ n)
      = (normSq (ψ (n - ax a)) + dirOf (ψ (n - ax a)) a) / 2
        + (normSq (ψ (n + ax a)) - dirOf (ψ (n + ax a)) a) / 2 := by
  rw [move_eq, split_sq (qa_cases a), up_sq, dn_sq]

/-- **The amount after the second half's move**: the parent walk moves it the other way (with the
conjugate), so its flow is `−dirOf M`. -/
theorem moveInv_amount (a : Fin 3) (ψ : Z3 → ℍ[ℝ]) (n : Z3) :
    normSq (moveInv (qa a) a ψ n)
      = (normSq (ψ (n + ax a)) + dirOf (ψ (n + ax a)) a) / 2
        + (normSq (ψ (n - ax a)) - dirOf (ψ (n - ax a)) a) / 2 := by
  rw [moveInv_eq, split_sq (qa_cases a), up_sq, dn_sq]

/-! ## The kept four numbers and their determinant -/

/-- **The determinant of the kept four numbers** `(|P|² + |M|²; dirOf P − dirOf M)` is
`4(c_re² + c_i²)`, `c = P̄·M`. `PairOfChi`'s algebra with one sign changed (the direction of
`M·j` is minus that of `M`); the content is the sign, which the borrowed walk gives. -/
theorem kept_det (P M : ℍ[ℝ]) :
    det4 (normSq P + normSq M) (fun n => dirOf P n - dirOf M n)
      = 4 * ((star P * M).re ^ 2 + (star P * M).imI ^ 2) := by
  simp [det4, dot, dirOf, Iq, normSq_def']
  ring

/-- **It is nothing exactly when `c_re = c_i = 0`**, the two directions exactly opposite
(`PairOfChi.opposite_iff`). -/
theorem kept_det_zero_iff (P M : ℍ[ℝ]) :
    det4 (normSq P + normSq M) (fun n => dirOf P n - dirOf M n) = 0
      ↔ (star P * M).re = 0 ∧ (star P * M).imI = 0 := by
  rw [kept_det]
  constructor
  · intro h
    have h1 : (star P * M).re ^ 2 + (star P * M).imI ^ 2 = 0 := by linarith
    exact ⟨by nlinarith [sq_nonneg (star P * M).re, sq_nonneg (star P * M).imI],
      by nlinarith [sq_nonneg (star P * M).re, sq_nonneg (star P * M).imI]⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]; ring

/-- **It is never more than `4|P|²|M|²`**, which is never more than the amount squared. Equal to
`4|P|²|M|²` exactly when `c_j = c_k = 0`, the two directions the same (`PairOfChi.same_iff`). -/
theorem kept_det_le (P M : ℍ[ℝ]) :
    det4 (normSq P + normSq M) (fun n => dirOf P n - dirOf M n) ≤ 4 * (normSq P * normSq M) ∧
    4 * (normSq P * normSq M) ≤ (normSq P + normSq M) ^ 2 := by
  constructor
  · rw [kept_det, ← TopDown.Chi.PairOfChi.cross_norm]
    nlinarith [sq_nonneg (star P * M).imJ, sq_nonneg (star P * M).imK]
  · nlinarith [sq_nonneg (normSq P - normSq M)]

/-! ## The pair of steps: a change of view and its undoing -/

/-- The plain step: half the mass flip, the move, half the mass flip. -/
def plain (μ : ℝ) (w : ℍ[ℝ]) : Module.End ℝ Amp := flE (μ / 2) * mvE w * flE (μ / 2)

/-- **The pair `+θ` then `−θ` regrouped**: `twoE·F = F·(D(−θ)·A·D(θ))·A`. This is the definition
of the pair rewritten (associativity), not a finding. -/
theorem twoE_sandwich (μ θ : ℝ) (w : ℍ[ℝ]) :
    twoE μ θ w * flE (μ / 2)
      = flE (μ / 2) * (dwE (-θ) * plain μ w * dwE θ) * plain μ w := by
  unfold twoE stepE plain
  simp only [mul_assoc]

lemma GE_flE (a : ℝ) : GE * flE a = flE (-a) * GE := by
  rw [flE_neg]; unfold flE
  exact flip_turned GE rotE _ _ GE_rotE

/-- **The dwell generator turns the plain step into the plain step undone.** The one real fact
of this part. -/
theorem dwell_reverses (μ : ℝ) (w : ℍ[ℝ]) :
    GE * plain μ w = (flE (-(μ / 2)) * mvE (star w) * flE (-(μ / 2))) * GE := by
  unfold plain
  rw [← mul_assoc, ← mul_assoc, GE_flE, mul_assoc (flE _) GE, GE_mvE, ← mul_assoc,
    mul_assoc _ GE, GE_flE]
  simp only [mul_assoc]

lemma flE_inv (a : ℝ) : flE a * flE (-a) = 1 := by
  rw [flE_neg]; unfold flE
  exact (flip_unit rotE _ _ rotE_sq (cs a)).1

lemma flE_inv' (a : ℝ) : flE (-a) * flE a = 1 := by
  have := flE_inv (-a); rwa [neg_neg] at this

/-- The plain step undone. -/
def plainBack (μ : ℝ) (w : ℍ[ℝ]) : Module.End ℝ Amp :=
  flE (-(μ / 2)) * mvE (star w) * flE (-(μ / 2))

/-- **At `θ = π/2` the pair of steps is nothing**: the step, then the step turned by the dwell
generator, which is the step back (`dwell_reverses`). -/
theorem twoE_quarter (μ : ℝ) {w : ℍ[ℝ]} (hw : normSq w = 1) :
    twoE μ (Real.pi / 2) w = 1 := by
  have d1 : dwE (Real.pi / 2) = GE := by simp [dwE]
  have d2 : dwE (-(Real.pi / 2)) = -GE := by simp [dwE]; module
  have hrev : dwE (-(Real.pi / 2)) * plain μ w * dwE (Real.pi / 2) = plainBack μ w := by
    have n1 : ∀ X Y : Module.End ℝ Amp, -X * Y = -(X * Y) := fun X Y => neg_mul X Y
    rw [d1, d2]
    erw [n1, n1]
    rw [dwell_reverses, mul_assoc, GE_sq]
    have n2 : ∀ X : Module.End ℝ Amp, -(X * -1) = X := fun X => by
      apply end_ext; intro a b
      simp
      rw [show ((-a, -b) : ℍ[ℝ] × ℍ[ℝ]) = -(a, b) from rfl, map_neg, neg_neg]
    erw [n2]
    rfl
  have hinv : plainBack μ w * plain μ w = 1 := by
    unfold plainBack plain
    calc _ = flE (-(μ / 2)) * mvE (star w) * (flE (-(μ / 2)) * flE (μ / 2)) * mvE w * flE (μ / 2) := by
            simp only [mul_assoc]
      _ = flE (-(μ / 2)) * (mvE (star w) * mvE w) * flE (μ / 2) := by
            rw [flE_inv', mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [mvE_mul' hw, mul_one, flE_inv']
  have key : twoE μ (Real.pi / 2) w * flE (μ / 2) = flE (μ / 2) := by
    rw [twoE_sandwich, hrev, mul_assoc, hinv, mul_one]
  calc twoE μ (Real.pi / 2) w = twoE μ (Real.pi / 2) w * (flE (μ / 2) * flE (-(μ / 2))) := by
          rw [flE_inv, mul_one]
    _ = flE (μ / 2) * flE (-(μ / 2)) := by rw [← mul_assoc, key]
    _ = 1 := flE_inv _

/-! ## The walk with one flip axis: the same shape -/

/-- Two flips about one axis are one flip by the sum of the angles. -/
theorem flE_add (a b : ℝ) : flE a * flE b = flE (a + b) := by
  unfold flE
  rw [Real.cos_add, Real.sin_add]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, rotE_sq]
  module

/-- **Flips `μ + θ` then `μ − θ` about one axis** (the walk of `DiracWalk.twoStep`, as maps), the
same regrouping as `twoE_sandwich` plus `flE_add`:
`F(μ − θ)·W·F(μ + θ)·W = F(μ)·(F(−θ)·W·F(θ))·F(μ)·W`, `W` the move. -/
theorem twoB_sandwich (μ θ : ℝ) (w : ℍ[ℝ]) :
    flE (μ - θ) * mvE w * (flE (μ + θ) * mvE w)
      = flE μ * (flE (-θ) * mvE w * flE θ) * flE μ * mvE w := by
  have e1 : flE (μ - θ) = flE μ * flE (-θ) := by rw [flE_add]; ring_nf
  have e2 : flE (μ + θ) = flE θ * flE μ := by rw [flE_add]; ring_nf
  rw [e1, e2]
  simp only [mul_assoc]

/-! ## One axis: the back-and-forth law under the hypothesis of one band pair -/

lemma mvE_lin (a b : ℝ) (u v : ℍ[ℝ]) : mvE (a • u + b • v) = a • mvE u + b • mvE v := by
  apply end_ext; intro x y
  simp [mvE, add_mul]

lemma qx_split (k : ℝ) : qx k = Real.cos k • qx 0 + Real.sin k • qx (Real.pi / 2) := by
  ext <;> simp [qx]

lemma star_qx_split (k : ℝ) :
    star (qx k) = Real.cos k • star (qx 0) + Real.sin k • star (qx (Real.pi / 2)) := by
  rw [qx_split k, star_add, Quaternion.star_smul, Quaternion.star_smul]

/-- **Under the hypothesis, `cos E` is a first harmonic.** For any fixed maps `X`, `Y` (the step is
the move along an axis, then `X`; its undoing `Y`, then the move back), if step plus undoing is
`2 f(k)` times the identity at every wave number `k` (assumed), then
`f(k) = cos k · f(0) + sin k · f(π/2)`. One axis only. -/
theorem one_tick_first_harmonic (X Y : Module.End ℝ Amp) (f : ℝ → ℝ)
    (h : ∀ k, X * mvE (qx k) + mvE (star (qx k)) * Y = (2 * f k) • (1 : Module.End ℝ Amp)) (k : ℝ) :
    f k = Real.cos k * f 0 + Real.sin k * f (Real.pi / 2) := by
  have e : X * mvE (qx k) + mvE (star (qx k)) * Y
      = Real.cos k • (X * mvE (qx 0) + mvE (star (qx 0)) * Y)
        + Real.sin k • (X * mvE (qx (Real.pi / 2)) + mvE (star (qx (Real.pi / 2))) * Y) := by
    conv_lhs => rw [qx_split k, star_add, Quaternion.star_smul, Quaternion.star_smul, mvE_lin, mvE_lin]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
    abel
  rw [h, h, h] at e
  have e2 := congrArg (fun T : Module.End ℝ Amp => (T ((1 : ℍ[ℝ]), (0 : ℍ[ℝ]))).1.re) e
  simp at e2
  linarith

/-- **Under that hypothesis the law needs no ruler or the heaviest body.** If `cos E(k)` is a first
harmonic in `k` and `cos² E = 1 − (S² cos² k + c² sin² k)` at every `k` (the law of
`MassAngleKnot.lawSq`), then `(1 − S²)(1 − c²) = 0`. -/
theorem no_one_tick_back_and_forth (f : ℝ → ℝ) (a b S c : ℝ)
    (hf : ∀ k, f k = Real.cos k * a + Real.sin k * b)
    (hlaw : ∀ k, f k ^ 2 = 1 - (S ^ 2 * Real.cos k ^ 2 + c ^ 2 * Real.sin k ^ 2)) :
    (1 - S ^ 2) * (1 - c ^ 2) = 0 := by
  have h0 := hlaw 0
  have h1 := hlaw (Real.pi / 2)
  have h2 := hlaw (Real.pi / 4)
  rw [hf] at h0 h1 h2
  simp at h0 h1
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four] at h2
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hab : a * b = 0 := by nlinarith [hs]
  have : (1 - S ^ 2) * (1 - c ^ 2) = (a * b) ^ 2 := by nlinarith [h0, h1]
  rw [this, hab]; ring

/-- **Hence, under the hypothesis**: a step "the move, then a fixed map" whose step plus undoing
is `2 f(k)` times the identity has the back-and-forth law with rest sine `S` and light `c` only if
`(1 − S²)(1 − c²) = 0`. One axis; a step that is not of this kind is not covered. -/
theorem no_steady_back_and_forth (X Y : Module.End ℝ Amp) (f : ℝ → ℝ) (S c : ℝ)
    (h : ∀ k, X * mvE (qx k) + mvE (star (qx k)) * Y = (2 * f k) • (1 : Module.End ℝ Amp))
    (hlaw : ∀ k, f k ^ 2 = 1 - (S ^ 2 * Real.cos k ^ 2 + c ^ 2 * Real.sin k ^ 2)) :
    (1 - S ^ 2) * (1 - c ^ 2) = 0 :=
  no_one_tick_back_and_forth f (f 0) (f (Real.pi / 2)) S c
    (one_tick_first_harmonic X Y f h) hlaw

end

end TopDown.Chi.KeptFlow
