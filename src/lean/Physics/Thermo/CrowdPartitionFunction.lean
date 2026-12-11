import Mathlib
import Physics.Tick.DayClosedForm

/-!
# The frame crowd partition function on E₈ and residual entropy ln 5

**Records:** CRY-922
**Shows:**
- **Shown (`#print axioms`: standard `[propext, Classical.choice, Quot.sound]` only; no `sorry`, no `axiom`, no `native_decide`).**
- `frame_counts_Tvec`: pairing `DayClosedForm.Tvec` with the 240 roots `DayClosedForm.rl` yields counts `(5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5)` on `-6..6` (`pairD_Tvec_mem_Icc`).
- `frameZ_eq_cosh`: the partition sum `∑_{v ∈ rl} exp(-β * pairD Tvec v)` equals `28 + 60 cosh β + 60 cosh(2β) + 40 cosh(3β) + 30 cosh(4β) + 12 cosh(5β) + 10 cosh(6β)`.
- `frameZ_zero`, `frameE_zero`, `frameS_zero`: at `β = 0`, `Z(0) = 240`, `E(0) = 0`, `S(0) = Real.log 240`, and `frameVar_zero : Z''(0) / Z(0) = 15 / 2`.
- `hasDerivAt_frameZ`, `hasDerivAt_frameZ'`, `hasDerivAt_frameS`, `frameC_nonneg`: exact derivatives of `Z`, `Z'`, `S`, and non-negativity of heat capacity `C(β) ≥ 0`.
**Does not show:**
- The 240 roots `DayClosedForm.rl` of `E₈`, the day vector `DayClosedForm.Tvec`, and the Cartan form `DayClosedForm.pairD` (`CRY-858`, `CRY-864`).
- The maximum value `2.02466` of heat capacity `C(β)` at `β ≈ 1.10538` (numerical root-finding).
**Rests on:** none (mathematics only)
-/

namespace Physics.Thermo.CrowdPartitionFunction

open Real Filter Topology Finset
open Physics.Tick.DayClosedForm (Tvec)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.ThreeSixtyFours (V pairD)

/-! ## §1 Exact root counts of `pairD Tvec` on `rl` -/

/-- The frame numbers `pairD Tvec v` on the 240 roots of `E₈`. -/
def rootFrames : List ℤ := rl.map (pairD Tvec)

theorem rootFrames_length : rootFrames.length = 240 := by decide +kernel

theorem rootFrames_mem_Icc : ∀ k ∈ rootFrames, k ∈ Finset.Icc (-6 : ℤ) 6 := by decide +kernel

/-- Exact multiplicities on `-6..6`: `[5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5]`. -/
theorem frame_counts_Tvec :
    rootFrames.count (-6) = 5 ∧ rootFrames.count (-5) = 6 ∧
    rootFrames.count (-4) = 15 ∧ rootFrames.count (-3) = 20 ∧
    rootFrames.count (-2) = 30 ∧ rootFrames.count (-1) = 30 ∧
    rootFrames.count 0 = 28 ∧
    rootFrames.count 1 = 30 ∧ rootFrames.count 2 = 30 ∧
    rootFrames.count 3 = 20 ∧ rootFrames.count 4 = 15 ∧
    rootFrames.count 5 = 6 ∧ rootFrames.count 6 = 5 := by
  decide +kernel

private lemma list_map_sum_eq_counts (g : ℤ → ℝ) :
    ∀ l : List ℤ, (∀ x ∈ l, x ∈ Finset.Icc (-6 : ℤ) 6) →
      (l.map g).sum = ∑ k ∈ Finset.Icc (-6 : ℤ) 6, (l.count k : ℝ) * g k
  | [], _ => by simp
  | a :: t, hmem => by
    have ha : a ∈ Finset.Icc (-6 : ℤ) 6 := hmem a (by simp)
    have ht : ∀ x ∈ t, x ∈ Finset.Icc (-6 : ℤ) 6 := fun x hx => hmem x (by simp [hx])
    rw [List.map_cons, List.sum_cons, list_map_sum_eq_counts g t ht]
    have hsplit : ∀ k ∈ Finset.Icc (-6 : ℤ) 6,
        (((a :: t).count k : ℕ) : ℝ) * g k =
          (if k = a then g a else 0) + ((t.count k : ℕ) : ℝ) * g k := by
      intro k _
      by_cases hka : k = a
      · subst hka
        simp
        ring
      · have hne : a ≠ k := Ne.symm hka
        simp [hka, hne]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [ha]

private lemma sum_Icc_neg6_6 (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (-6 : ℤ) 6, f k =
      f (-6) + f (-5) + f (-4) + f (-3) + f (-2) + f (-1) + f 0 +
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  have hmem : (Finset.Icc (-6 : ℤ) 6) =
      {-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6} := by decide
  rw [hmem]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- Root-sum reduction to the exact 13-term multiplicity formula. -/
theorem root_sum_eq (g : ℤ → ℝ) :
    (rl.map fun v => g (pairD Tvec v)).sum =
      28 * g 0 +
      30 * (g (-1) + g 1) +
      30 * (g (-2) + g 2) +
      20 * (g (-3) + g 3) +
      15 * (g (-4) + g 4) +
      6 * (g (-5) + g 5) +
      5 * (g (-6) + g 6) := by
  have hcomp : (rl.map fun v => g (pairD Tvec v)) = rootFrames.map g := by
    simp [rootFrames, List.map_map, Function.comp_def]
  rw [hcomp, list_map_sum_eq_counts g rootFrames rootFrames_mem_Icc, sum_Icc_neg6_6]
  rcases frame_counts_Tvec with
    ⟨hm6, hm5, hm4, hm3, hm2, hm1, h0, h1, h2, h3, h4, h5, h6⟩
  simp only [hm6, hm5, hm4, hm3, hm2, hm1, h0, h1, h2, h3, h4, h5, h6]
  norm_num
  ring

/-! ## §2 Partition function, derivatives, and thermodynamics -/

/-- Raw partition sum over all 240 roots of `E₈`: `Z(β) = ∑_{v ∈ rl} exp(-β * ⟨Tvec, v⟩)`. -/
noncomputable def frameZ (β : ℝ) : ℝ :=
  (rl.map fun v => Real.exp (-(β * (pairD Tvec v : ℝ)))).sum

/-- Closed cosh form of the partition function. -/
noncomputable def frameZClosed (β : ℝ) : ℝ :=
  28 + 60 * Real.cosh β + 60 * Real.cosh (2 * β) + 40 * Real.cosh (3 * β) +
    30 * Real.cosh (4 * β) + 12 * Real.cosh (5 * β) + 10 * Real.cosh (6 * β)

private lemma exp_neg_add_exp_pos (x : ℝ) :
    Real.exp (-(x)) + Real.exp x = 2 * Real.cosh x := by
  rw [Real.cosh_eq]
  ring

theorem frameZ_eq_cosh (β : ℝ) : frameZ β = frameZClosed β := by
  unfold frameZ frameZClosed
  rw [root_sum_eq (fun k => Real.exp (-(β * (k : ℝ))))]
  have h0 : -(β * ((0 : ℤ) : ℝ)) = 0 := by simp
  have hm1 : -(β * ((-1 : ℤ) : ℝ)) = β := by simp
  have hp1 : -(β * ((1 : ℤ) : ℝ)) = -β := by simp
  have hm2 : -(β * ((-2 : ℤ) : ℝ)) = 2 * β := by push_cast; ring
  have hp2 : -(β * ((2 : ℤ) : ℝ)) = -(2 * β) := by push_cast; ring
  have hm3 : -(β * ((-3 : ℤ) : ℝ)) = 3 * β := by push_cast; ring
  have hp3 : -(β * ((3 : ℤ) : ℝ)) = -(3 * β) := by push_cast; ring
  have hm4 : -(β * ((-4 : ℤ) : ℝ)) = 4 * β := by push_cast; ring
  have hp4 : -(β * ((4 : ℤ) : ℝ)) = -(4 * β) := by push_cast; ring
  have hm5 : -(β * ((-5 : ℤ) : ℝ)) = 5 * β := by push_cast; ring
  have hp5 : -(β * ((5 : ℤ) : ℝ)) = -(5 * β) := by push_cast; ring
  have hm6 : -(β * ((-6 : ℤ) : ℝ)) = 6 * β := by push_cast; ring
  have hp6 : -(β * ((6 : ℤ) : ℝ)) = -(6 * β) := by push_cast; ring
  rw [h0, hm1, hp1, hm2, hp2, hm3, hp3, hm4, hp4, hm5, hp5, hm6, hp6, Real.exp_zero]
  have e1 := Real.cosh_eq β
  have e2 := Real.cosh_eq (2 * β)
  have e3 := Real.cosh_eq (3 * β)
  have e4 := Real.cosh_eq (4 * β)
  have e5 := Real.cosh_eq (5 * β)
  have e6 := Real.cosh_eq (6 * β)
  linarith

theorem frameZ_pos (β : ℝ) : 0 < frameZ β := by
  rw [frameZ_eq_cosh]
  unfold frameZClosed
  have h1 : 0 < Real.cosh β := Real.cosh_pos β
  have h2 : 0 < Real.cosh (2 * β) := Real.cosh_pos (2 * β)
  have h3 : 0 < Real.cosh (3 * β) := Real.cosh_pos (3 * β)
  have h4 : 0 < Real.cosh (4 * β) := Real.cosh_pos (4 * β)
  have h5 : 0 < Real.cosh (5 * β) := Real.cosh_pos (5 * β)
  have h6 : 0 < Real.cosh (6 * β) := Real.cosh_pos (6 * β)
  linarith

theorem frameZ_zero : frameZ 0 = 240 := by
  rw [frameZ_eq_cosh]
  unfold frameZClosed
  simp
  norm_num

noncomputable def frameZ' (β : ℝ) : ℝ :=
  60 * Real.sinh β + 120 * Real.sinh (2 * β) + 120 * Real.sinh (3 * β) +
    120 * Real.sinh (4 * β) + 60 * Real.sinh (5 * β) + 60 * Real.sinh (6 * β)

noncomputable def frameZ'' (β : ℝ) : ℝ :=
  60 * Real.cosh β + 240 * Real.cosh (2 * β) + 360 * Real.cosh (3 * β) +
    480 * Real.cosh (4 * β) + 300 * Real.cosh (5 * β) + 360 * Real.cosh (6 * β)

theorem hasDerivAt_frameZ (β : ℝ) : HasDerivAt frameZ (frameZ' β) β := by
  have heq : frameZ = frameZClosed := funext frameZ_eq_cosh
  rw [heq]
  unfold frameZClosed frameZ'
  have hc0 : HasDerivAt (fun _ : ℝ => (28 : ℝ)) 0 β := hasDerivAt_const β 28
  have hc1 : HasDerivAt (fun t => 60 * Real.cosh t) (60 * Real.sinh β) β :=
    (Real.hasDerivAt_cosh β).const_mul 60
  have hd2 : HasDerivAt (fun t : ℝ => 2 * t) 2 β := by
    simpa using (hasDerivAt_id β).const_mul 2
  have hc2 : HasDerivAt (fun t => 60 * Real.cosh (2 * t)) (60 * (Real.sinh (2 * β) * 2)) β :=
    ((Real.hasDerivAt_cosh (2 * β)).comp β hd2).const_mul 60
  have hd3 : HasDerivAt (fun t : ℝ => 3 * t) 3 β := by
    simpa using (hasDerivAt_id β).const_mul 3
  have hc3 : HasDerivAt (fun t => 40 * Real.cosh (3 * t)) (40 * (Real.sinh (3 * β) * 3)) β :=
    ((Real.hasDerivAt_cosh (3 * β)).comp β hd3).const_mul 40
  have hd4 : HasDerivAt (fun t : ℝ => 4 * t) 4 β := by
    simpa using (hasDerivAt_id β).const_mul 4
  have hc4 : HasDerivAt (fun t => 30 * Real.cosh (4 * t)) (30 * (Real.sinh (4 * β) * 4)) β :=
    ((Real.hasDerivAt_cosh (4 * β)).comp β hd4).const_mul 30
  have hd5 : HasDerivAt (fun t : ℝ => 5 * t) 5 β := by
    simpa using (hasDerivAt_id β).const_mul 5
  have hc5 : HasDerivAt (fun t => 12 * Real.cosh (5 * t)) (12 * (Real.sinh (5 * β) * 5)) β :=
    ((Real.hasDerivAt_cosh (5 * β)).comp β hd5).const_mul 12
  have hd6 : HasDerivAt (fun t : ℝ => 6 * t) 6 β := by
    simpa using (hasDerivAt_id β).const_mul 6
  have hc6 : HasDerivAt (fun t => 10 * Real.cosh (6 * t)) (10 * (Real.sinh (6 * β) * 6)) β :=
    ((Real.hasDerivAt_cosh (6 * β)).comp β hd6).const_mul 10
  have hall := (((((hc0.add hc1).add hc2).add hc3).add hc4).add hc5).add hc6
  refine hall.congr_deriv ?_
  ring

theorem hasDerivAt_frameZ' (β : ℝ) : HasDerivAt frameZ' (frameZ'' β) β := by
  unfold frameZ' frameZ''
  have hc1 : HasDerivAt (fun t => 60 * Real.sinh t) (60 * Real.cosh β) β :=
    (Real.hasDerivAt_sinh β).const_mul 60
  have hd2 : HasDerivAt (fun t : ℝ => 2 * t) 2 β := by
    simpa using (hasDerivAt_id β).const_mul 2
  have hc2 : HasDerivAt (fun t => 120 * Real.sinh (2 * t)) (120 * (Real.cosh (2 * β) * 2)) β :=
    ((Real.hasDerivAt_sinh (2 * β)).comp β hd2).const_mul 120
  have hd3 : HasDerivAt (fun t : ℝ => 3 * t) 3 β := by
    simpa using (hasDerivAt_id β).const_mul 3
  have hc3 : HasDerivAt (fun t => 120 * Real.sinh (3 * t)) (120 * (Real.cosh (3 * β) * 3)) β :=
    ((Real.hasDerivAt_sinh (3 * β)).comp β hd3).const_mul 120
  have hd4 : HasDerivAt (fun t : ℝ => 4 * t) 4 β := by
    simpa using (hasDerivAt_id β).const_mul 4
  have hc4 : HasDerivAt (fun t => 120 * Real.sinh (4 * t)) (120 * (Real.cosh (4 * β) * 4)) β :=
    ((Real.hasDerivAt_sinh (4 * β)).comp β hd4).const_mul 120
  have hd5 : HasDerivAt (fun t : ℝ => 5 * t) 5 β := by
    simpa using (hasDerivAt_id β).const_mul 5
  have hc5 : HasDerivAt (fun t => 60 * Real.sinh (5 * t)) (60 * (Real.cosh (5 * β) * 5)) β :=
    ((Real.hasDerivAt_sinh (5 * β)).comp β hd5).const_mul 60
  have hd6 : HasDerivAt (fun t : ℝ => 6 * t) 6 β := by
    simpa using (hasDerivAt_id β).const_mul 6
  have hc6 : HasDerivAt (fun t => 60 * Real.sinh (6 * t)) (60 * (Real.cosh (6 * β) * 6)) β :=
    ((Real.hasDerivAt_sinh (6 * β)).comp β hd6).const_mul 60
  have hall := ((((hc1.add hc2).add hc3).add hc4).add hc5).add hc6
  refine hall.congr_deriv ?_
  ring

/-- Mean energy `E(β) = -Z'(β) / Z(β)` and entropy `S(β) = log Z(β) + β E(β)`. -/
noncomputable def frameE (β : ℝ) : ℝ := -frameZ' β / frameZ β
noncomputable def frameS (β : ℝ) : ℝ := Real.log (frameZ β) + β * frameE β
noncomputable def frameC (β : ℝ) : ℝ :=
  β ^ 2 * (frameZ'' β / frameZ β - (frameZ' β / frameZ β) ^ 2)

theorem frameE_zero : frameE 0 = 0 := by
  simp [frameE, frameZ']

theorem frameS_zero : frameS 0 = Real.log 240 := by
  simp [frameS, frameZ_zero]

theorem frameVar_zero : frameZ'' 0 / frameZ 0 = 15 / 2 := by
  rw [frameZ_zero]
  unfold frameZ''
  simp
  norm_num

theorem frameZ''_eq_root_sum (β : ℝ) :
    frameZ'' β =
      (rl.map fun v => ((pairD Tvec v : ℝ) ^ 2) * Real.exp (-(β * (pairD Tvec v : ℝ)))).sum := by
  rw [root_sum_eq (fun k => ((k : ℝ) ^ 2) * Real.exp (-(β * (k : ℝ))))]
  unfold frameZ''
  have e1 := Real.cosh_eq β
  have e2 := Real.cosh_eq (2 * β)
  have e3 := Real.cosh_eq (3 * β)
  have e4 := Real.cosh_eq (4 * β)
  have e5 := Real.cosh_eq (5 * β)
  have e6 := Real.cosh_eq (6 * β)
  have hpow : ∀ k : ℕ, Real.exp (-(β * ((k : ℤ) : ℝ))) = Real.exp (-(k * β)) := fun k => by
    congr 1; push_cast; ring
  have hpowm : ∀ k : ℕ, Real.exp (-(β * ((-k : ℤ) : ℝ))) = Real.exp (k * β) := fun k => by
    congr 1; push_cast; ring
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  norm_num [neg_mul]
  ring_nf at e1 e2 e3 e4 e5 e6 ⊢
  linarith

theorem frameZ'_eq_root_sum (β : ℝ) :
    -frameZ' β =
      (rl.map fun v => (pairD Tvec v : ℝ) * Real.exp (-(β * (pairD Tvec v : ℝ)))).sum := by
  rw [root_sum_eq (fun k => (k : ℝ) * Real.exp (-(β * (k : ℝ))))]
  unfold frameZ'
  have e1 := Real.sinh_eq β
  have e2 := Real.sinh_eq (2 * β)
  have e3 := Real.sinh_eq (3 * β)
  have e4 := Real.sinh_eq (4 * β)
  have e5 := Real.sinh_eq (5 * β)
  have e6 := Real.sinh_eq (6 * β)
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  norm_num [neg_mul]
  ring_nf at e1 e2 e3 e4 e5 e6 ⊢
  linarith

private lemma sum_sub_sq_expand (β μ : ℝ) :
    ∀ l : List V,
      (l.map fun v => ((pairD Tvec v : ℝ) - μ) ^ 2 * Real.exp (-(β * (pairD Tvec v : ℝ)))).sum =
        (l.map fun v => (pairD Tvec v : ℝ) ^ 2 * Real.exp (-(β * (pairD Tvec v : ℝ)))).sum -
          2 * μ * (l.map fun v => (pairD Tvec v : ℝ) * Real.exp (-(β * (pairD Tvec v : ℝ)))).sum +
          μ ^ 2 * (l.map fun v => Real.exp (-(β * (pairD Tvec v : ℝ)))).sum
  | [] => by simp
  | v :: vs => by
    simp only [List.map_cons, List.sum_cons, sum_sub_sq_expand β μ vs]
    ring

/-- Statistical variance `Z'' Z - (Z')^2 ≥ 0`, hence `frameC β ≥ 0` for all `β`. -/
theorem frameC_nonneg (β : ℝ) : 0 ≤ frameC β := by
  have hZ : 0 < frameZ β := frameZ_pos β
  have hvar : 0 ≤ frameZ'' β / frameZ β - (frameZ' β / frameZ β) ^ 2 := by
    set μ : ℝ := -frameZ' β / frameZ β
    have hsum_nn :
        0 ≤ (rl.map fun v => ((pairD Tvec v : ℝ) - μ) ^ 2 *
          Real.exp (-(β * (pairD Tvec v : ℝ)))).sum := by
      apply List.sum_nonneg
      intro x hx
      rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
      exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hexp := sum_sub_sq_expand β μ rl
    rw [hexp, ← frameZ''_eq_root_sum, ← frameZ'_eq_root_sum] at hsum_nn
    change 0 ≤ frameZ'' β - 2 * μ * (-frameZ' β) + μ ^ 2 * frameZ β at hsum_nn
    have hdiv : 0 ≤ (frameZ'' β - 2 * μ * (-frameZ' β) + μ ^ 2 * frameZ β) / frameZ β :=
      div_nonneg hsum_nn hZ.le
    have hid2 :
        (frameZ'' β - 2 * μ * (-frameZ' β) + μ ^ 2 * frameZ β) / frameZ β =
          frameZ'' β / frameZ β - (frameZ' β / frameZ β) ^ 2 := by
      dsimp [μ]
      field_simp [hZ.ne']
      ring
    linarith [hid2 ▸ hdiv]
  exact mul_nonneg (sq_nonneg β) hvar

/-- Exact derivative of entropy: `S'(β) = -β * (Z'' Z - (Z')^2) / Z^2 = -frameC β / β` (at `β ≠ 0`). -/
theorem hasDerivAt_frameS (β : ℝ) :
    HasDerivAt frameS (-β * (frameZ'' β * frameZ β - (frameZ' β) ^ 2) / (frameZ β) ^ 2) β := by
  have hZ : frameZ β ≠ 0 := (frameZ_pos β).ne'
  have hlog : HasDerivAt (fun t => Real.log (frameZ t)) (frameZ' β / frameZ β) β :=
    (hasDerivAt_frameZ β).log hZ
  have hE : HasDerivAt frameE
      (((-frameZ'' β) * frameZ β - (-frameZ' β) * frameZ' β) / (frameZ β) ^ 2) β := by
    unfold frameE
    exact (hasDerivAt_frameZ' β).neg.div (hasDerivAt_frameZ β) hZ
  have hprod : HasDerivAt (fun t => t * frameE t)
      (1 * frameE β + β * (((-frameZ'' β) * frameZ β - (-frameZ' β) * frameZ' β) / (frameZ β) ^ 2)) β :=
    (hasDerivAt_id β).mul hE
  have htot := hlog.add hprod
  refine htot.congr_deriv ?_
  unfold frameE
  field_simp [hZ]
  ring

/-! ## §3 Residual entropy `S(β) → log 5` as `β → ∞` -/

private lemma exp_neg_mul_tendsto_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun β : ℝ => Real.exp (-(d * β))) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hd))

private lemma mul_exp_neg_mul_tendsto_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun β : ℝ => β * Real.exp (-(d * β))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun β : ℝ => (d * β) * Real.exp (-(d * β))) atTop (𝓝 0) :=
    h1.comp (tendsto_id.const_mul_atTop hd)
  have h3 := h2.const_mul (1 / d)
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards with β
  field_simp [hd.ne']

/-- Scaled remainder of `frameZ` after factoring `exp(6β)`: `frameZ β = exp(6β) * (5 + zTail β)`. -/
noncomputable def zTail (β : ℝ) : ℝ :=
  6 * Real.exp (-(1 * β)) + 15 * Real.exp (-(2 * β)) + 20 * Real.exp (-(3 * β)) +
  30 * Real.exp (-(4 * β)) + 30 * Real.exp (-(5 * β)) + 28 * Real.exp (-(6 * β)) +
  30 * Real.exp (-(7 * β)) + 30 * Real.exp (-(8 * β)) + 20 * Real.exp (-(9 * β)) +
  15 * Real.exp (-(10 * β)) + 6 * Real.exp (-(11 * β)) + 5 * Real.exp (-(12 * β))

/-- Scaled numerator of `6 + E(β)` after factoring `exp(6β)`. -/
noncomputable def eNumTail (β : ℝ) : ℝ :=
  6 * Real.exp (-(1 * β)) + 30 * Real.exp (-(2 * β)) + 60 * Real.exp (-(3 * β)) +
  120 * Real.exp (-(4 * β)) + 150 * Real.exp (-(5 * β)) + 168 * Real.exp (-(6 * β)) +
  210 * Real.exp (-(7 * β)) + 240 * Real.exp (-(8 * β)) + 180 * Real.exp (-(9 * β)) +
  150 * Real.exp (-(10 * β)) + 66 * Real.exp (-(11 * β)) + 60 * Real.exp (-(12 * β))

private lemma exp_mul_exp_sub (a b β : ℝ) :
    Real.exp (a * β) * Real.exp (-(b * β)) = Real.exp ((a - b) * β) := by
  rw [← Real.exp_add]; ring_nf

private lemma frameZ_factor (β : ℝ) :
    frameZ β = Real.exp (6 * β) * (5 + zTail β) := by
  rw [frameZ_eq_cosh]
  unfold frameZClosed zTail
  rw [Real.cosh_eq β, Real.cosh_eq (2 * β), Real.cosh_eq (3 * β), Real.cosh_eq (4 * β),
      Real.cosh_eq (5 * β), Real.cosh_eq (6 * β)]
  simp only [mul_add, mul_left_comm (Real.exp (6 * β))]
  rw [exp_mul_exp_sub 6 1 β, exp_mul_exp_sub 6 2 β, exp_mul_exp_sub 6 3 β,
      exp_mul_exp_sub 6 4 β, exp_mul_exp_sub 6 5 β, exp_mul_exp_sub 6 6 β,
      exp_mul_exp_sub 6 7 β, exp_mul_exp_sub 6 8 β, exp_mul_exp_sub 6 9 β,
      exp_mul_exp_sub 6 10 β, exp_mul_exp_sub 6 11 β, exp_mul_exp_sub 6 12 β]
  norm_num [Real.exp_zero]
  ring_nf

private lemma zTail_tendsto_zero : Tendsto zTail atTop (𝓝 0) := by
  unfold zTail
  have t1 := (exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 1)).const_mul 6
  have t2 := (exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 2)).const_mul 15
  have t3 := (exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 3)).const_mul 20
  have t4 := (exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 4)).const_mul 30
  have t5 := (exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 5)).const_mul 30
  have t6 := (exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 6)).const_mul 28
  have t7 := (exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 7)).const_mul 30
  have t8 := (exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 8)).const_mul 30
  have t9 := (exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 9)).const_mul 20
  have t10 := (exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 10)).const_mul 15
  have t11 := (exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 11)).const_mul 6
  have t12 := (exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 12)).const_mul 5
  have hall := (((((((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9).add t10).add t11).add t12)
  simpa using hall

private lemma beta_eNumTail_tendsto_zero : Tendsto (fun β => β * eNumTail β) atTop (𝓝 0) := by
  have heq : (fun β => β * eNumTail β) = fun β =>
      6 * (β * Real.exp (-(1 * β))) + 30 * (β * Real.exp (-(2 * β))) +
      60 * (β * Real.exp (-(3 * β))) + 120 * (β * Real.exp (-(4 * β))) +
      150 * (β * Real.exp (-(5 * β))) + 168 * (β * Real.exp (-(6 * β))) +
      210 * (β * Real.exp (-(7 * β))) + 240 * (β * Real.exp (-(8 * β))) +
      180 * (β * Real.exp (-(9 * β))) + 150 * (β * Real.exp (-(10 * β))) +
      66 * (β * Real.exp (-(11 * β))) + 60 * (β * Real.exp (-(12 * β))) := by
    funext β; unfold eNumTail; ring
  rw [heq]
  have t1 := (mul_exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 1)).const_mul 6
  have t2 := (mul_exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 2)).const_mul 30
  have t3 := (mul_exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 3)).const_mul 60
  have t4 := (mul_exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 4)).const_mul 120
  have t5 := (mul_exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 5)).const_mul 150
  have t6 := (mul_exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 6)).const_mul 168
  have t7 := (mul_exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 7)).const_mul 210
  have t8 := (mul_exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 8)).const_mul 240
  have t9 := (mul_exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 9)).const_mul 180
  have t10 := (mul_exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 10)).const_mul 150
  have t11 := (mul_exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 11)).const_mul 66
  have t12 := (mul_exp_neg_mul_tendsto_zero (by norm_num : (0:ℝ) < 12)).const_mul 60
  have hall := (((((((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9).add t10).add t11).add t12)
  simpa using hall

private lemma frameZ_add_six_mul_eq (β : ℝ) :
    6 * frameZ β - frameZ' β = Real.exp (6 * β) * eNumTail β := by
  rw [frameZ_eq_cosh]
  unfold frameZClosed frameZ' eNumTail
  rw [Real.cosh_eq β, Real.cosh_eq (2 * β), Real.cosh_eq (3 * β), Real.cosh_eq (4 * β),
      Real.cosh_eq (5 * β), Real.cosh_eq (6 * β),
      Real.sinh_eq β, Real.sinh_eq (2 * β), Real.sinh_eq (3 * β), Real.sinh_eq (4 * β),
      Real.sinh_eq (5 * β), Real.sinh_eq (6 * β)]
  simp only [mul_add, mul_left_comm (Real.exp (6 * β))]
  rw [exp_mul_exp_sub 6 1 β, exp_mul_exp_sub 6 2 β, exp_mul_exp_sub 6 3 β,
      exp_mul_exp_sub 6 4 β, exp_mul_exp_sub 6 5 β, exp_mul_exp_sub 6 6 β,
      exp_mul_exp_sub 6 7 β, exp_mul_exp_sub 6 8 β, exp_mul_exp_sub 6 9 β,
      exp_mul_exp_sub 6 10 β, exp_mul_exp_sub 6 11 β, exp_mul_exp_sub 6 12 β]
  norm_num [Real.exp_zero]
  ring_nf

/-- Residual entropy of the frame crowd: `S(β) → ln 5` as `β → ∞`. -/
theorem frameS_tendsto_log_five :
    Tendsto frameS atTop (𝓝 (Real.log 5)) := by
  have hz5 : Tendsto (fun β => 5 + zTail β) atTop (𝓝 (5 + 0)) :=
    tendsto_const_nhds.add zTail_tendsto_zero
  rw [add_zero] at hz5
  have hlog : Tendsto (fun β => Real.log (5 + zTail β)) atTop (𝓝 (Real.log 5)) :=
    (Real.continuousAt_log (by norm_num : (5 : ℝ) ≠ 0)).tendsto.comp hz5
  have hterm : Tendsto (fun β => (β * eNumTail β) * (5 + zTail β)⁻¹) atTop (𝓝 (0 * (5 : ℝ)⁻¹)) :=
    beta_eNumTail_tendsto_zero.mul (hz5.inv₀ (by norm_num))
  rw [zero_mul] at hterm
  have hsum := hlog.add hterm
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards with β
  have hzTailPos : 0 < 5 + zTail β := by
    unfold zTail
    positivity
  have hZeq := frameZ_factor β
  have hEeq := frameZ_add_six_mul_eq β
  unfold frameS frameE
  rw [hZeq, Real.log_mul (Real.exp_pos (6 * β)).ne' hzTailPos.ne', Real.log_exp]
  have hZne : Real.exp (6 * β) * (5 + zTail β) ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' hzTailPos.ne'
  rw [← hZeq] at hZne ⊢
  have hex : 6 + -frameZ' β / frameZ β = (6 * frameZ β - frameZ' β) / frameZ β := by
    field_simp [hZne]; ring
  have hex2 : β * (6 * frameZ β - frameZ' β) / frameZ β =
      (β * eNumTail β) * (5 + zTail β)⁻¹ := by
    rw [hEeq, hZeq]
    have hexp : Real.exp (6 * β) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp, hzTailPos.ne']
  have hex3 : 6 * β + Real.log (5 + zTail β) + β * (-frameZ' β / frameZ β) =
      Real.log (5 + zTail β) + β * (6 + -frameZ' β / frameZ β) := by ring
  rw [hex3, hex]
  have hex4 : β * ((6 * frameZ β - frameZ' β) / frameZ β) =
      β * (6 * frameZ β - frameZ' β) / frameZ β := by ring
  rw [hex4, hex2]

#print axioms rootFrames_length
#print axioms rootFrames_mem_Icc
#print axioms frame_counts_Tvec
#print axioms root_sum_eq
#print axioms frameZ_eq_cosh
#print axioms frameZ_pos
#print axioms frameZ_zero
#print axioms hasDerivAt_frameZ
#print axioms hasDerivAt_frameZ'
#print axioms frameE_zero
#print axioms frameS_zero
#print axioms frameVar_zero
#print axioms frameC_nonneg
#print axioms hasDerivAt_frameS
#print axioms frameS_tendsto_log_five

end Physics.Thermo.CrowdPartitionFunction
