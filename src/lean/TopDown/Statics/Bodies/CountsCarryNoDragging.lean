import TopDown.Statics.Rule.PairBridgeFromWalkers

/-!
# Stage 9 (run 226a) — rotation: the counts carry no frame dragging; conserved labels do (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-001, STA-061, STA-062
**Shows:**
- Formalises top-down statements including no_circulation, labels_follow_heat, arealR_eq, arealR_pos, hasDerivAt_arealR, Hr_pos.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Bodies.CountsCarryNoDragging
open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers

open Real Filter Topology Set Finset

noncomputable section

/-! ## 1. No circulation for gradient currents -/

/-- **The mean current of the counts circulates nowhere off matter.** For any function `f` on
cells (ticks, heat or total) and any closed walk `γ` of length `n` (`γ n = γ 0`), the unbiased
bond currents `(f (γ i) − f (γ (i+1)))/6` sum to zero. -/
theorem no_circulation {ι : Type*} (f : ι → ℝ) (γ : ℕ → ι) (n : ℕ) (hclosed : γ n = γ 0) :
    ∑ i ∈ range n, (f (γ i) - f (γ (i + 1))) / 6 = 0 := by
  rw [← Finset.sum_div]
  have := Finset.sum_range_sub (fun i => f (γ i)) n
  have h2 : ∑ i ∈ range n, (f (γ i) - f (γ (i + 1))) = -(f (γ n) - f (γ 0)) := by
    rw [← this, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h2, hclosed]; ring

/-! ## 2. Labels follow the heat -/

/-- **Labels of a uniformly moving source.** On a leaking lattice, let `E` be the mean density of
conversion heat (heat made in matter; it hops and drains like any walker) and `W` one component of
the mean label sum. Both obey the same hop equation, with sources `s` (conversions per step) and
`v·s`. Then `W = v·E` in every cell: a uniformly moving source's label field is its potential
times its velocity. -/
theorem labels_follow_heat {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} {b : ι → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hb : ∀ x, 0 ≤ b x) (hrow : ∀ x, ∑ y, P x y + b x = 1)
    (hleak : Leaks P b) {s E W : ι → ℝ} (v : ℝ)
    (hE : ∀ x, E x = ∑ y, P x y * E y + s x) (hW : ∀ x, W x = ∑ y, P x y * W y + v * s x) :
    ∀ x, W x = v * E x := by
  have hz := harmonic_zero hP hb hrow hleak (d := fun x => W x - v * E x) (fun x => by
    have e : ∑ y, P x y * (W y - v * E y) = ∑ y, P x y * W y - v * ∑ y, P x y * E y := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    show W x - v * E x = ∑ y, P x y * (W y - v * E y)
    rw [e, hW x, hE x]; ring)
  intro x
  have h : W x - v * E x = 0 := hz x
  linarith

/-! ## 3. Labels per node: slowly rotating Kerr at all `M` -/

/-- Areal radius of the rule at isotropic radius `r`: `R = r·H(M/r)²`. -/
def arealR (M r : ℝ) : ℝ := r * Hr (M / r) ^ 2

lemma arealR_eq (M : ℝ) {r : ℝ} (hr : r ≠ 0) : arealR M r = r + M + M ^ 2 / (4 * r) := by
  unfold arealR Hr; field_simp; ring

lemma arealR_pos {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) : 0 < arealR M r := by
  rw [arealR_eq M hr.ne']; positivity

lemma hasDerivAt_arealR (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (arealR M) (1 - M ^ 2 / (4 * r ^ 2)) r := by
  have hfun : ∀ᶠ x in 𝓝 r, x + M + M ^ 2 / (4 * x) = arealR M x := by
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx using (arealR_eq M hx).symm
  have h : HasDerivAt (fun x => x + M + M ^ 2 / (4 * x)) (1 - M ^ 2 / (4 * r ^ 2)) r := by
    have h1 := ((hasDerivAt_id r).add_const M).add
      ((hasDerivAt_id r |>.const_mul 4).inv (by simpa using hr) |>.const_mul (M ^ 2))
    convert h1 using 1
    · funext x; simp [div_eq_mul_inv]
    · simp only [id]; field_simp; ring
  exact h.congr_of_eventuallyEq (hfun.mono fun x hx => hx.symm)

/-- **Hartle's exterior equation** (first integral of `(R⁴ω')' = 0`), in the isotropic radius:
`dω/dr = C·(dR/dr)/R⁴` for `r > M/2` (outside the horizon), for one constant `C`. -/
def HartleExterior (M : ℝ) (ω : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ r, M / 2 < r → HasDerivAt ω (C * (1 - M ^ 2 / (4 * r ^ 2)) / arealR M r ^ 4) r

/-- The dragging rate of the read-out `g_tφ = −4·W_φ·F(U)` with the dipole label count
`W_φ = J sin²θ/(2r)` and `g_φφ = H⁴ r² sin²θ` (the `sin²θ` cancels): `ω = −g_tφ/g_φφ`. -/
def dragRate (F : ℝ → ℝ) (M J r : ℝ) : ℝ :=
  4 * (J / (2 * r)) * F (M / r) / (Hr (M / r) ^ 4 * r ^ 2)

lemma Hr_pos {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) : 0 < Hr (M / r) := by
  unfold Hr; positivity

/-- **Labels per node give Hartle's dragging.** With `F = 1/H²`, `ω = 2J/R³`. -/
theorem labels_per_node_drag {M J r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    dragRate (fun u => 1 / Hr u ^ 2) M J r = 2 * J / arealR M r ^ 3 := by
  have hH := (Hr_pos hM hr).ne'
  unfold dragRate arealR
  field_simp
  ring

/-- **Textbook check:** `ω = 2J/R³` satisfies Hartle's exterior equation (with `C = −6J`). -/
theorem hartle_holds {M : ℝ} (hM : 0 ≤ M) (J : ℝ) :
    HartleExterior M (fun r => 2 * J / arealR M r ^ 3) := by
  refine ⟨-6 * J, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hR := arealR_pos hM hr0
  have hd := ((hasDerivAt_arealR M hr0.ne').pow 3).inv
    (by simpa only [Pi.pow_apply] using (pow_pos hR 3).ne') |>.const_mul (2 * J)
  convert hd using 1
  · funext x; simp [div_eq_mul_inv]
  · simp only [Pi.pow_apply]; field_simp; ring

/-- **Uniqueness of Hartle's exterior with a non-rotating far field.** If `ω` satisfies Hartle's
exterior equation and `ω → 0` far away, then `ω = −C/(3R³)` outside the horizon. -/
theorem hartle_unique {M : ℝ} (hM : 0 < M) {ω : ℝ → ℝ} {C : ℝ}
    (hω : ∀ r, M / 2 < r → HasDerivAt ω (C * (1 - M ^ 2 / (4 * r ^ 2)) / arealR M r ^ 4) r)
    (hlim : Tendsto ω atTop (𝓝 0)) :
    ∀ r, M / 2 < r → ω r = -C / (3 * arealR M r ^ 3) := by
  set g : ℝ → ℝ := fun r => ω r + C / (3 * arealR M r ^ 3) with hg
  have hgd : ∀ r ∈ Ioi (M / 2), HasDerivAt g 0 r := by
    intro r hr
    have hr0 : 0 < r := by have : M / 2 < r := hr; linarith
    have hR := arealR_pos hM.le hr0
    have h1 := ((hasDerivAt_arealR M hr0.ne').pow 3).const_mul 3 |>.inv
      (by simpa only [Pi.pow_apply] using (mul_pos (by norm_num : (0:ℝ) < 3) (pow_pos hR 3)).ne')
      |>.const_mul C
    have h2 := (hω r hr).add h1
    convert h2 using 1
    · funext x; simp [hg, div_eq_mul_inv]
    · simp only [Pi.pow_apply]; field_simp; ring
  have hconst : ∀ r ∈ Ioi (M / 2), g r = g (M + 1) := fun r hr =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hgd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hgd x hx).deriv) hr (by show M / 2 < M + 1; linarith)
  -- g → 0 at infinity, so the constant is 0
  have hR_top : Tendsto (arealR M) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [arealR_eq M hr.ne']; simp only [id]
    have : 0 ≤ M ^ 2 / (4 * r) := by positivity
    linarith
  have hglim : Tendsto g atTop (𝓝 0) := by
    have h3 : Tendsto (fun r => C / (3 * arealR M r ^ 3)) atTop (𝓝 0) := by
      have : Tendsto (fun r => 3 * arealR M r ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hR_top |>.const_mul_atTop
          (by norm_num : (0 : ℝ) < 3)
      exact tendsto_const_nhds.div_atTop this
    simpa using hlim.add h3
  have hev : g =ᶠ[atTop] fun _ => g (M + 1) := by
    filter_upwards [eventually_gt_atTop (M / 2)] with r hr using hconst r hr
  have hc : g (M + 1) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hglim
  intro r hr
  have h : ω r + C / (3 * arealR M r ^ 3) = 0 := by rw [← hc]; exact hconst r hr
  rw [neg_div]
  have e : C / (3 * arealR M r ^ 3) = -(-C / (3 * arealR M r ^ 3)) := by ring
  linarith

/-- **Labels per node is the only read-out.** Let the dragging come from the dipole label count
through `g_tφ = −4·W_φ·F(U)`, with `F(u) → 1` as `u → 0⁺` (labels read plainly far away). If the
resulting `ω` satisfies Hartle's exterior equation outside the horizon, then `F = 1/H²` there:
the dragging is labels per node. -/
theorem labels_per_node_unique {M J : ℝ} (hM : 0 < M) (hJ : J ≠ 0) {F : ℝ → ℝ}
    (hF : Tendsto F (𝓝[>] 0) (𝓝 1)) (hH : HartleExterior M (dragRate F M J)) :
    ∀ r, M / 2 < r → F (M / r) = 1 / Hr (M / r) ^ 2 := by
  obtain ⟨C, hC⟩ := hH
  -- M/r → 0⁺
  have hu : Tendsto (fun r => M / r) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (tendsto_const_nhds : Tendsto (fun _ : ℝ => M) atTop (𝓝 M)).div_atTop tendsto_id
    · filter_upwards [eventually_gt_atTop 0] with r hr using div_pos hM hr
  have hFr : Tendsto (fun r => F (M / r)) atTop (𝓝 1) := hF.comp hu
  have hHr : Tendsto (fun r => Hr (M / r)) atTop (𝓝 1) := by
    have : Tendsto (fun r => M / r) atTop (𝓝 0) := tendsto_nhdsWithin_iff.mp hu |>.1
    simpa [Hr] using (this.div_const 2).const_add 1
  -- ω → 0
  have hlim : Tendsto (dragRate F M J) atTop (𝓝 0) := by
    have hr3 : Tendsto (fun r : ℝ => (r ^ 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0))
    have := ((hFr.mul ((hHr.pow 4).inv₀ (by norm_num))).mul hr3).const_mul (2 * J)
    simp only [one_pow, inv_one, mul_one, mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    unfold dragRate; field_simp; ring
  have hω := hartle_unique hM hC hlim
  -- so 2J F(u)/(H⁴ r³) = −C/(3 r³ H⁶), i.e. F(u)·H(u)² = −C/(6J) for all r > M/2
  have hk : ∀ r, M / 2 < r → F (M / r) * Hr (M / r) ^ 2 = -C / (6 * J) := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hH0 := (Hr_pos hM.le hr0).ne'
    have e := hω r hr
    unfold dragRate arealR at e
    field_simp at e
    field_simp
    linear_combination (1 / 2 : ℝ) * e
  -- the left side → 1·1 far away, so −C/(6J) = 1
  have hk1 : -C / (6 * J) = 1 := by
    have h1 : Tendsto (fun r => F (M / r) * Hr (M / r) ^ 2) atTop (𝓝 (1 * 1 ^ 2)) :=
      hFr.mul (hHr.pow 2)
    have hev : (fun r => F (M / r) * Hr (M / r) ^ 2) =ᶠ[atTop] fun _ => -C / (6 * J) := by
      filter_upwards [eventually_gt_atTop (M / 2)] with r hr using hk r hr
    have := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) h1
    simpa using this
  intro r hr
  have hH0 := (Hr_pos hM.le (by linarith : (0 : ℝ) < r)).ne'
  have := hk r hr
  rw [hk1] at this
  field_simp
  linarith

end

end TopDown.Statics.Bodies.CountsCarryNoDragging
