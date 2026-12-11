import Mathlib
import Mixed.Gravity.TheSlopeIntoTheMetric

/-!
# The join from the shares of a place to the slope of the metric, outside a radius

**Records:** CRY-1700
**Shows:**
- `radial_harmonic_outside`: a function with `u'' + (2/ρ) u' = 0` on `ρ > ρ₁ ≥ 0` is `a + b/ρ` there, with `u' = -b/ρ²`.
- `the_join_outside_a_radius`: shares `α(ρ) + ω(ρ) = 1` with `α(ρ) > 0` (every place has empty ticks) for `ρ > ρ₁`; the excess `u = ω - α` radial harmonic on `ρ > ρ₁` only, vanishing far away, with flux `-4π ρ₀² u'(ρ₀) = 2π M`, `M > 0`.
- `the_join_has_a_witness`: for every `M > 0` the shares `α = (1 - M/(2ρ))/2`, `ω = (1 + M/(2ρ))/2` with `ρ₁ = M/2` satisfy every hypothesis: the theorem is not empty and the bound `M/2 ≤ ρ₁` is reached.
- The congruence lemmas (two metrics that agree near a point have the same Ricci and Einstein tensors there) are stated here in public form.
**Does not show:**
- Why the excess of a body's shares obeys the radial equation outside it (CRY-775; B 36).
- The two rules, clock `α/ω` and ruler `2ω` (CRY-640; B 33).
- Whole counts: the shares here are real numbers. Whole counts at single places on this profile are CRY-1175.
- Anything at or inside `ρ₁`.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.TheJoinOutsideARadius

open Filter Topology Set
open Physics.Gravity.TwoRulesGiveSchwarzschild (alpha omega N psi)
open Mixed.Gravity.RadialHarmonicOnTheShares
  (radial_harmonic_ode radial_harmonic_params_unique radial_harmonic_iff)
open Mixed.Gravity.EinsteinAtRestFromTheShares
  (r3 continuous_r3 space4 update4 update4_eq_self partial4 partialS4 christoffel4
   ricci4 scalarCurv4 einstein4 static4 static4Inv gShares4 gShares4Inv einstein4_gShares4)
open Mixed.Gravity.TheSlopeIntoTheMetric (gFromSlope gFromSlopeInv)

/-! ## Metrics that agree near a point have the same curvature there -/

lemma continuous_space4 : Continuous space4 :=
  continuous_pi fun i => continuous_apply i.succ

lemma continuous_update4 (X : Fin 4 → ℝ) (a : Fin 4) :
    Continuous (fun s => update4 X a s) := by
  refine continuous_pi fun j => ?_
  by_cases h : j = a
  · simp only [update4, h, ite_true]; exact continuous_id
  · simp only [update4, h, ite_false]; exact continuous_const

lemma partial4_congr_nhds {g g' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X : Fin 4 → ℝ} (h : g =ᶠ[𝓝 X] g') (a μ ν : Fin 4) :
    partial4 g a X μ ν = partial4 g' a X μ ν := by
  unfold partial4
  have hcomp : (fun s => g (update4 X a s) μ ν) =ᶠ[𝓝 (X a)]
      (fun s => g' (update4 X a s) μ ν) := by
    have ht : ContinuousAt (fun s => update4 X a s) (X a) :=
      (continuous_update4 X a).continuousAt
    have hmem : ∀ᶠ s in 𝓝 (X a), g (update4 X a s) = g' (update4 X a s) := by
      have ht' : Filter.Tendsto (fun s => update4 X a s) (𝓝 (X a)) (𝓝 X) := by
        simpa [update4_eq_self] using ht.tendsto
      exact ht'.eventually h
    refine hmem.mono fun s hs => congrFun (congrFun hs μ) ν
  exact hcomp.deriv_eq

lemma partialS4_congr_nhds {f f' : (Fin 4 → ℝ) → ℝ}
    {X : Fin 4 → ℝ} (h : f =ᶠ[𝓝 X] f') (a : Fin 4) :
    partialS4 f a X = partialS4 f' a X := by
  unfold partialS4
  have hcomp : (fun s => f (update4 X a s)) =ᶠ[𝓝 (X a)]
      (fun s => f' (update4 X a s)) := by
    have ht : ContinuousAt (fun s => update4 X a s) (X a) :=
      (continuous_update4 X a).continuousAt
    have ht' : Filter.Tendsto (fun s => update4 X a s) (𝓝 (X a)) (𝓝 X) := by
      simpa [update4_eq_self] using ht.tendsto
    exact ht'.eventually h
  exact hcomp.deriv_eq

lemma christoffel4_congr_nhds {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X : Fin 4 → ℝ} (hg : g =ᶠ[𝓝 X] g') (hInv : gInv =ᶠ[𝓝 X] gInv') (κ μ ν : Fin 4) :
    christoffel4 g gInv X κ μ ν = christoffel4 g' gInv' X κ μ ν := by
  unfold christoffel4
  have hInv0 : gInv X = gInv' X := hInv.eq_of_nhds
  have hsum :
      (∑ lam : Fin 4, gInv X κ lam *
        (partial4 g μ X ν lam + partial4 g ν X μ lam - partial4 g lam X μ ν)) =
      (∑ lam : Fin 4, gInv' X κ lam *
        (partial4 g' μ X ν lam + partial4 g' ν X μ lam - partial4 g' lam X μ ν)) := by
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [hInv0, partial4_congr_nhds hg μ ν lam, partial4_congr_nhds hg ν μ lam,
      partial4_congr_nhds hg lam μ ν]
  rw [hsum]

lemma ricci4_congr_nhds {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X : Fin 4 → ℝ} (hg : g =ᶠ[𝓝 X] g') (hInv : gInv =ᶠ[𝓝 X] gInv') (μ ν : Fin 4) :
    ricci4 g gInv X μ ν = ricci4 g' gInv' X μ ν := by
  have hC : ∀ κ α β : Fin 4,
      (fun Y => christoffel4 g gInv Y κ α β) =ᶠ[𝓝 X]
      (fun Y => christoffel4 g' gInv' Y κ α β) := by
    intro κ α β
    filter_upwards [eventually_eventually_nhds.mpr hg, eventually_eventually_nhds.mpr hInv]
      with Y hgY hInvY
    exact christoffel4_congr_nhds hgY hInvY κ α β
  unfold ricci4
  congr 1
  · refine Finset.sum_congr rfl fun κ _ => ?_
    rw [partialS4_congr_nhds (hC κ μ ν) κ, partialS4_congr_nhds (hC κ μ κ) ν]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun lam _ => by
    rw [christoffel4_congr_nhds hg hInv κ κ lam, christoffel4_congr_nhds hg hInv lam μ ν,
      christoffel4_congr_nhds hg hInv κ ν lam, christoffel4_congr_nhds hg hInv lam μ κ]

lemma scalarCurv4_congr_nhds {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X : Fin 4 → ℝ} (hg : g =ᶠ[𝓝 X] g') (hInv : gInv =ᶠ[𝓝 X] gInv') :
    scalarCurv4 g gInv X = scalarCurv4 g' gInv' X := by
  unfold scalarCurv4
  have hInv0 : gInv X = gInv' X := hInv.eq_of_nhds
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [hInv0, ricci4_congr_nhds hg hInv μ ν]

lemma einstein4_congr_nhds {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X : Fin 4 → ℝ} (hg : g =ᶠ[𝓝 X] g') (hInv : gInv =ᶠ[𝓝 X] gInv') (μ ν : Fin 4) :
    einstein4 g gInv X μ ν = einstein4 g' gInv' X μ ν := by
  unfold einstein4
  rw [ricci4_congr_nhds hg hInv μ ν, scalarCurv4_congr_nhds hg hInv, hg.eq_of_nhds]

/-! ## The radial equation outside a radius -/

/-- A solution of `u'' + (2/ρ) u' = 0` on `ρ > ρ₁ ≥ 0` is `a + b/ρ` there. -/
theorem radial_harmonic_outside (u : ℝ → ℝ) (ρ₁ : ℝ) (hρ₁ : 0 ≤ ρ₁)
    (hODE : ∀ ρ > ρ₁, HasDerivAt (fun r => deriv u r) (-(2 / ρ) * deriv u ρ) ρ ∧
      DifferentiableAt ℝ u ρ) :
    ∃ a b : ℝ,
      (∀ ρ > ρ₁, u ρ = a + b / ρ) ∧
      (∀ ρ > ρ₁, deriv u ρ = -b / ρ ^ 2) := by
  have hbase : ρ₁ + 1 ∈ Ioi ρ₁ := by show ρ₁ < ρ₁ + 1; linarith
  have hf : ∀ ρ ∈ Ioi ρ₁, HasDerivAt (fun r => r ^ 2 * deriv u r) 0 ρ := by
    intro ρ hρ
    have hρpos : 0 < ρ := lt_of_le_of_lt hρ₁ hρ
    have hρ0 : ρ ≠ 0 := hρpos.ne'
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * ρ) ρ := by
      simpa using hasDerivAt_pow 2 ρ
    have h2 : HasDerivAt (fun r => deriv u r) (-(2 / ρ) * deriv u ρ) ρ := (hODE ρ hρ).1
    have hmul := h1.mul h2
    refine hmul.congr_deriv ?_
    field_simp [hρ0]
    ring
  have hf_const : ∀ ρ ∈ Ioi ρ₁,
      ρ ^ 2 * deriv u ρ = (ρ₁ + 1) ^ 2 * deriv u (ρ₁ + 1) := fun ρ hρ =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hf x hx).deriv) hρ hbase
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (ρ₁ + 1) ^ 2 * deriv u (ρ₁ + 1) := ⟨_, rfl⟩
  have hderiv : ∀ ρ > ρ₁, deriv u ρ = c / ρ ^ 2 := by
    intro ρ hρ
    have hρpos : 0 < ρ := lt_of_le_of_lt hρ₁ hρ
    have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρpos.ne'
    have heq : ρ ^ 2 * deriv u ρ = c := by rw [hc]; exact hf_const ρ hρ
    rw [eq_div_iff hρ2]
    linarith
  have hg : ∀ ρ ∈ Ioi ρ₁, HasDerivAt (fun r => u r + c / r) 0 ρ := by
    intro ρ hρ
    have hρpos : 0 < ρ := lt_of_le_of_lt hρ₁ hρ
    have hρ0 : ρ ≠ 0 := hρpos.ne'
    have hU' : HasDerivAt u (deriv u ρ) ρ := (hODE ρ hρ).2.hasDerivAt
    have hdiv : HasDerivAt (fun r : ℝ => c / r) (-c / ρ ^ 2) ρ := by
      have h := (hasDerivAt_const ρ c).div (hasDerivAt_id' ρ) hρ0
      refine h.congr_deriv ?_
      ring
    have hadd := hU'.add hdiv
    refine hadd.congr_deriv ?_
    rw [hderiv ρ hρ]
    ring
  have hg_const : ∀ ρ ∈ Ioi ρ₁, u ρ + c / ρ = u (ρ₁ + 1) + c / (ρ₁ + 1) := fun ρ hρ =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hg x hx).deriv) hρ hbase
  refine ⟨u (ρ₁ + 1) + c / (ρ₁ + 1), -c, fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · have h := hg_const ρ hρ
    have e : -c / ρ = -(c / ρ) := by ring
    rw [e]; linarith
  · rw [hderiv ρ hρ]; ring

/-! ## The join -/

/-- **The join.** Shares with empty ticks at every place outside `ρ₁`, whose excess is radial
harmonic outside `ρ₁`, vanishes far away and has flux `2πM`: then the excess is `M/(2ρ)`, the
shares, clock and ruler are the tower's at `U = M/ρ`, the radius `ρ₁` is at least `M/2`, and the
metric built from the slope `2(ω - α)` is the shares' metric near every point outside `ρ₁`, with
Ricci and Einstein tensors zero there. -/
theorem the_join_outside_a_radius
    (α ω : ℝ → ℝ) (ρ₁ M : ℝ) (hρ₁ : 0 ≤ ρ₁) (hM : 0 < M)
    (hsum : ∀ ρ > ρ₁, α ρ + ω ρ = 1)
    (hα : ∀ ρ > ρ₁, 0 < α ρ)
    (hODE : ∀ ρ > ρ₁,
      HasDerivAt (fun r => deriv (fun s => ω s - α s) r)
        (-(2 / ρ) * deriv (fun s => ω s - α s) ρ) ρ ∧
      DifferentiableAt ℝ (fun s => ω s - α s) ρ)
    (hTop : Tendsto (fun s => ω s - α s) atTop (𝓝 0))
    (hFlux : ∃ ρ₀ > ρ₁,
      -4 * Real.pi * ρ₀ ^ 2 * deriv (fun s => ω s - α s) ρ₀ = 2 * Real.pi * M) :
    (∀ ρ > ρ₁,
      ω ρ - α ρ = M / (2 * ρ) ∧
      α ρ = alpha (M / ρ) ∧ ω ρ = omega (M / ρ) ∧
      α ρ / ω ρ = N (M / ρ) ∧ 2 * ω ρ = psi (M / ρ)) ∧
    M / 2 ≤ ρ₁ ∧
    (∀ X : Fin 4 → ℝ, ρ₁ < r3 (space4 X) →
      (gFromSlope (fun s => 2 * (ω s - α s)) =ᶠ[𝓝 X] gShares4 M) ∧
      gFromSlope (fun s => 2 * (ω s - α s)) X * gFromSlopeInv (fun s => 2 * (ω s - α s)) X = 1 ∧
      ∀ μ ν : Fin 4,
        ricci4 (gFromSlope (fun s => 2 * (ω s - α s)))
          (gFromSlopeInv (fun s => 2 * (ω s - α s))) X μ ν = 0 ∧
        einstein4 (gFromSlope (fun s => 2 * (ω s - α s)))
          (gFromSlopeInv (fun s => 2 * (ω s - α s))) X μ ν = 0) := by
  obtain ⟨a, b, hu, hdu⟩ := radial_harmonic_outside (fun s => ω s - α s) ρ₁ hρ₁ hODE
  -- a = 0 from the limit far away
  have ha : a = 0 := by
    have hdiv : Tendsto (fun ρ : ℝ => b / ρ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim : Tendsto (fun ρ : ℝ => a + b / ρ) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.add hdiv
    have hlimU : Tendsto (fun s => ω s - α s) atTop (𝓝 a) := by
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop ρ₁] with ρ hρ
      exact (hu ρ hρ).symm
    exact tendsto_nhds_unique hlimU hTop
  -- b = M/2 from the flux
  have hb : b = M / 2 := by
    obtain ⟨ρ₀, hρ₀, hfl⟩ := hFlux
    have hρ₀pos : 0 < ρ₀ := lt_of_le_of_lt hρ₁ hρ₀
    have hρ2 : ρ₀ ^ 2 ≠ 0 := pow_ne_zero 2 hρ₀pos.ne'
    rw [hdu ρ₀ hρ₀] at hfl
    have h1 : -4 * Real.pi * ρ₀ ^ 2 * (-b / ρ₀ ^ 2) = 4 * Real.pi * b := by
      field_simp [hρ2]
    rw [h1] at hfl
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h2 : Real.pi * (4 * b - 2 * M) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hpi.ne'
    · linarith
  have hu' : ∀ ρ > ρ₁, ω ρ - α ρ = M / (2 * ρ) := by
    intro ρ hρ
    have h : ω ρ - α ρ = a + b / ρ := hu ρ hρ
    rw [h, ha, hb]
    have hρ0 : ρ ≠ 0 := (lt_of_le_of_lt hρ₁ hρ).ne'
    field_simp [hρ0]
    ring
  -- the radius is at least M/2: a place with empty ticks has u < 1
  have hρ₁M : M / 2 ≤ ρ₁ := by
    by_contra hlt
    have hlt := not_le.mp hlt
    have h1 := hu' (M / 2) hlt
    have h2 := hsum (M / 2) hlt
    have h3 := hα (M / 2) hlt
    have h4 : M / (2 * (M / 2)) = 1 := by field_simp [hM.ne']
    rw [h4] at h1
    linarith
  have hU : ∀ ρ > ρ₁, 2 * (ω ρ - α ρ) = M / ρ := by
    intro ρ hρ
    rw [hu' ρ hρ]
    have hρ0 : ρ ≠ 0 := (lt_of_le_of_lt hρ₁ hρ).ne'
    field_simp [hρ0]
  refine ⟨fun ρ hρ => ?_, hρ₁M, fun X hX => ?_⟩
  · have hρpos : 0 < ρ := lt_of_le_of_lt hρ₁ hρ
    have hρ0 : ρ ≠ 0 := hρpos.ne'
    have h1 := hu' ρ hρ
    have h2 := hsum ρ hρ
    have h3 := hU ρ hρ
    have hαeq : α ρ = alpha (M / ρ) := by unfold alpha; rw [← h3]; linarith
    have hωeq : ω ρ = omega (M / ρ) := by unfold omega; rw [← h3]; linarith
    refine ⟨h1, hαeq, hωeq, ?_, ?_⟩
    · unfold N; rw [← hαeq, ← hωeq]
    · unfold psi; rw [← hωeq]
  · -- the metric
    have hopen : IsOpen {Y : Fin 4 → ℝ | ρ₁ < r3 (space4 Y)} :=
      isOpen_lt continuous_const (continuous_r3.comp continuous_space4)
    have hnhds : ∀ᶠ Y in 𝓝 X, ρ₁ < r3 (space4 Y) := hopen.mem_nhds hX
    have hg : gFromSlope (fun s => 2 * (ω s - α s)) =ᶠ[𝓝 X] gShares4 M := by
      refine hnhds.mono fun Y hY => ?_
      unfold gFromSlope gShares4 static4
      dsimp only
      rw [hU (r3 (space4 Y)) hY]
    have hgInv : gFromSlopeInv (fun s => 2 * (ω s - α s)) =ᶠ[𝓝 X] gShares4Inv M := by
      refine hnhds.mono fun Y hY => ?_
      unfold gFromSlopeInv gShares4Inv static4Inv
      dsimp only
      rw [hU (r3 (space4 Y)) hY]
    have hMr : M < 2 * r3 (space4 X) := by linarith
    have hE := einstein4_gShares4 hM.le hMr
    refine ⟨hg, ?_, fun μ ν => ?_⟩
    · rw [hg.eq_of_nhds, hgInv.eq_of_nhds]
      exact hE.1
    · rw [ricci4_congr_nhds hg hgInv μ ν, einstein4_congr_nhds hg hgInv μ ν]
      exact hE.2 μ ν

/-- **The theorem is not empty, and its bound is reached.** For every `M > 0` the shares
`α = (1 - M/(2ρ))/2`, `ω = (1 + M/(2ρ))/2` with `ρ₁ = M/2` satisfy every hypothesis of
`the_join_outside_a_radius`. -/
theorem the_join_has_a_witness (M : ℝ) (hM : 0 < M) :
    ∃ α ω : ℝ → ℝ, ∃ ρ₁ : ℝ,
      ρ₁ = M / 2 ∧ 0 ≤ ρ₁ ∧
      (∀ ρ > ρ₁, α ρ + ω ρ = 1) ∧
      (∀ ρ > ρ₁, 0 < α ρ) ∧
      (∀ ρ > ρ₁,
        HasDerivAt (fun r => deriv (fun s => ω s - α s) r)
          (-(2 / ρ) * deriv (fun s => ω s - α s) ρ) ρ ∧
        DifferentiableAt ℝ (fun s => ω s - α s) ρ) ∧
      Tendsto (fun s => ω s - α s) atTop (𝓝 0) ∧
      (∃ ρ₀ > ρ₁,
        -4 * Real.pi * ρ₀ ^ 2 * deriv (fun s => ω s - α s) ρ₀ = 2 * Real.pi * M) := by
  have hfun : (fun s : ℝ => (1 + M / (2 * s)) / 2 - (1 - M / (2 * s)) / 2) =
      fun s => 0 + (M / 2) / s := by
    funext s; ring
  have hODEall : ∀ ρ > 0,
      HasDerivAt (fun r => deriv (fun s : ℝ => (1 + M / (2 * s)) / 2 - (1 - M / (2 * s)) / 2) r)
        (-(2 / ρ) * deriv (fun s : ℝ => (1 + M / (2 * s)) / 2 - (1 - M / (2 * s)) / 2) ρ) ρ ∧
      DifferentiableAt ℝ (fun s : ℝ => (1 + M / (2 * s)) / 2 - (1 - M / (2 * s)) / 2) ρ :=
    (radial_harmonic_iff _).2 ⟨0, M / 2, fun ρ _ => by ring⟩
  refine ⟨fun s => (1 - M / (2 * s)) / 2, fun s => (1 + M / (2 * s)) / 2, M / 2, rfl,
    by positivity, fun ρ _ => by ring, fun ρ hρ => ?_, fun ρ hρ => ?_, ?_, ⟨M, by linarith, ?_⟩⟩
  · have hρpos : 0 < ρ := by linarith
    have h1 : M / (2 * ρ) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  · exact hODEall ρ (by linarith)
  · rw [hfun]
    have hdiv : Tendsto (fun s : ℝ => (M / 2) / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using hdiv
  · obtain ⟨a, b, hU, _, hflux⟩ := radial_harmonic_ode _ hODEall
    have hab : a = 0 ∧ b = M / 2 := by
      apply radial_harmonic_params_unique
      intro ρ hρ
      rw [← hU ρ hρ]; ring
    rw [hflux M hM, hab.2]
    ring

end Mixed.Gravity.TheJoinOutsideARadius

#print axioms Mixed.Gravity.TheJoinOutsideARadius.the_join_outside_a_radius
#print axioms Mixed.Gravity.TheJoinOutsideARadius.the_join_has_a_witness
