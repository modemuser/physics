import TopDown.Statics.Rule.BendingSecondOrder

/-!
# STA-035, STA-041, STA-042: the body's rays are the geodesics of clock and ruler (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-129, STA-076
**Shows:**
- `shell_of_energy`, `energy_of_shell`: the body's energy `H` and the mass shell of the metric are the same condition: `G = 0` with `p_t = −E` holds exactly when `E = H` (`E > 0`).
- `hasDerivAt_G_*`, `hasDerivAt_H_*`, `H_*_eq`: the four partial derivatives of `G` and of `H`, and `∂H/∂q = (∂G/∂q) / (∂G/∂p_t)` on the shell for `q = r, p_r, p_φ`, with `∂G/∂p_t = E/N² > 0`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Rule.GeodesicEquation

open Real MeasureTheory TopDown.Statics.Rule.Defs TopDown.Statics.Rule.Schwarzschild

noncomputable section

/-! ## The two Hamiltonians -/

/-- `|p|²` with `p = (p_r, p_φ)` in the plane polar coordinates `(r, φ)`. -/
def S2 (r pr pφ : ℝ) : ℝ := pr ^ 2 + pφ ^ 2 / r ^ 2

/-- The square under the root: `m² + |p|²/L²`. -/
def sB (m : ℝ) (L : ℝ → ℝ) (r pr pφ : ℝ) : ℝ := m ^ 2 + S2 r pr pφ / L r ^ 2

/-- The body's energy `H = N · √(m² + |p|²/L²)`. -/
def Hb (m : ℝ) (N L : ℝ → ℝ) (r pr pφ : ℝ) : ℝ := N r * √(sB m L r pr pφ)

/-- The geodesic Hamiltonian `½ (g^{μν} p_μ p_ν + m²)` of `−N² dt² + L² (dr² + r² dφ²)`:
`½ (−p_t²/N² + p_r²/L² + p_φ²/(L² r²) + m²)`. -/
def Gg (m : ℝ) (N L : ℝ → ℝ) (r pr pφ pt : ℝ) : ℝ :=
  (-(pt ^ 2) / N r ^ 2 + sB m L r pr pφ) / 2

/-! ## The shell: the same condition -/

lemma sB_nonneg (m : ℝ) (L : ℝ → ℝ) {r : ℝ} (pr pφ : ℝ) : 0 ≤ sB m L r pr pφ := by
  unfold sB S2; positivity

/-- On `pt = −H` the geodesic Hamiltonian is nothing. -/
theorem shell_of_energy (m : ℝ) (N L : ℝ → ℝ) {r : ℝ} (hN : N r ≠ 0) (pr pφ : ℝ) :
    Gg m N L r pr pφ (-(Hb m N L r pr pφ)) = 0 := by
  unfold Hb
  have h := Real.sq_sqrt (sB_nonneg m L (r := r) pr pφ)
  have : (-(N r * √(sB m L r pr pφ))) ^ 2 = N r ^ 2 * sB m L r pr pφ := by
    rw [neg_sq, mul_pow, h]
  rw [Gg, this]
  field_simp
  ring

/-- Conversely, on the shell with `E > 0` and `pt = −E`, `E` is the body's energy. -/
theorem energy_of_shell (m : ℝ) (N L : ℝ → ℝ) {r : ℝ} (hN : 0 < N r) (pr pφ E : ℝ)
    (hE : 0 < E) (h : Gg m N L r pr pφ (-E) = 0) : E = Hb m N L r pr pφ := by
  have hN' : N r ≠ 0 := hN.ne'
  have h2 : E ^ 2 = N r ^ 2 * sB m L r pr pφ := by
    unfold Gg at h
    field_simp at h
    linarith
  unfold Hb
  rw [← Real.sqrt_sq hE.le, h2, Real.sqrt_mul (by positivity), Real.sqrt_sq hN.le]

/-! ## Partial derivatives of the square under the root -/

section partials

variable (m : ℝ) (N L : ℝ → ℝ) (r pr pφ : ℝ)

lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

lemma hasDerivAt_sB_pr (hL : L r ≠ 0) :
    HasDerivAt (fun x => sB m L r x pφ) (2 * pr / L r ^ 2) pr := by
  have h := (((hasDerivAt_sq pr).add_const (pφ ^ 2 / r ^ 2)).div_const (L r ^ 2)).const_add
    (m ^ 2)
  refine HasDerivAt.congr_deriv (f := fun x => sB m L r x pφ) h ?_
  ring

lemma hasDerivAt_sB_pphi (hL : L r ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun x => sB m L r pr x) (2 * pφ / (r ^ 2 * L r ^ 2)) pφ := by
  have h := ((((hasDerivAt_sq pφ).div_const (r ^ 2)).const_add (pr ^ 2)).div_const
    (L r ^ 2)).const_add (m ^ 2)
  refine HasDerivAt.congr_deriv (f := fun x => sB m L r pr x) h ?_
  field_simp

/-- `∂(sB)/∂r` at fixed momenta. -/
def sBr (L : ℝ → ℝ) (L' : ℝ) (r pr pφ : ℝ) : ℝ :=
  -(2 * pφ ^ 2) / (r ^ 3 * L r ^ 2) - 2 * S2 r pr pφ * L' / L r ^ 3

lemma hasDerivAt_sB_r {L' : ℝ} (hL : L r ≠ 0) (hr : r ≠ 0) (hLd : HasDerivAt L L' r) :
    HasDerivAt (fun x => sB m L x pr pφ) (sBr L L' r pr pφ) r := by
  have hL2 : HasDerivAt (fun x => L x ^ 2) (2 * L r * L') r := by
    have e : (fun x => L x ^ 2) = L * L := by funext x; simp [sq]
    rw [e]
    exact (hLd.mul hLd).congr_deriv (by ring)
  have hB : HasDerivAt (fun x => pr ^ 2 + pφ ^ 2 / x ^ 2)
      (-(pφ ^ 2 * (2 * r)) / (r ^ 2) ^ 2) r := by
    have := ((hasDerivAt_const r (pφ ^ 2)).div (hasDerivAt_sq r) (pow_ne_zero 2 hr)).const_add
      (pr ^ 2)
    refine HasDerivAt.congr_deriv (f := fun x => pr ^ 2 + pφ ^ 2 / x ^ 2) this ?_
    ring
  have hC := hB.div hL2 (pow_ne_zero 2 hL)
  have h := hC.const_add (m ^ 2)
  refine HasDerivAt.congr_deriv (f := fun x => sB m L x pr pφ) h ?_
  unfold sBr S2
  field_simp

lemma hasDerivAt_G_pr (pt : ℝ) (hL : L r ≠ 0) :
    HasDerivAt (fun x => Gg m N L r x pφ pt) (pr / L r ^ 2) pr := by
  have h := ((hasDerivAt_sB_pr m L r pr pφ hL).const_add (-(pt ^ 2) / N r ^ 2)).div_const 2
  refine HasDerivAt.congr_deriv (f := fun x => Gg m N L r x pφ pt) h ?_
  ring

lemma hasDerivAt_G_pphi (pt : ℝ) (hL : L r ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun x => Gg m N L r pr x pt) (pφ / (r ^ 2 * L r ^ 2)) pφ := by
  have h := ((hasDerivAt_sB_pphi m L r pr pφ hL hr).const_add (-(pt ^ 2) / N r ^ 2)).div_const 2
  refine HasDerivAt.congr_deriv (f := fun x => Gg m N L r pr x pt) h ?_
  ring

lemma hasDerivAt_G_pt (hN : N r ≠ 0) (pt : ℝ) :
    HasDerivAt (fun x => Gg m N L r pr pφ x) (-pt / N r ^ 2) pt := by
  have h := ((((hasDerivAt_sq pt).neg).div_const (N r ^ 2)).add_const
    (sB m L r pr pφ)).div_const 2
  refine HasDerivAt.congr_deriv (f := fun x => Gg m N L r pr pφ x) h ?_
  ring

/-- `∂G/∂r` at fixed momenta. -/
def Gr (N L : ℝ → ℝ) (N' L' : ℝ) (r pr pφ pt : ℝ) : ℝ :=
  (2 * pt ^ 2 * N' / N r ^ 3 + sBr L L' r pr pφ) / 2

lemma hasDerivAt_G_r (pt : ℝ) {N' L' : ℝ} (hN : N r ≠ 0) (hL : L r ≠ 0) (hr : r ≠ 0)
    (hNd : HasDerivAt N N' r) (hLd : HasDerivAt L L' r) :
    HasDerivAt (fun x => Gg m N L x pr pφ pt) (Gr N L N' L' r pr pφ pt) r := by
  have hN2 : HasDerivAt (fun x => N x ^ 2) (2 * N r * N') r := by
    have e : (fun x => N x ^ 2) = N * N := by funext x; simp [sq]
    rw [e]
    exact (hNd.mul hNd).congr_deriv (by ring)
  have hA : HasDerivAt (fun x => -(pt ^ 2) / N x ^ 2)
      ((0 * N r ^ 2 - -(pt ^ 2) * (2 * N r * N')) / (N r ^ 2) ^ 2) r :=
    (hasDerivAt_const r (-(pt ^ 2))).div hN2 (pow_ne_zero 2 hN)
  have h := (hA.add (hasDerivAt_sB_r m L r pr pφ hL hr hLd)).div_const 2
  refine HasDerivAt.congr_deriv (f := fun x => Gg m N L x pr pφ pt) h ?_
  unfold Gr
  field_simp
  ring

end partials

/-! ## Partial derivatives of `H` -/

section partialsH

variable (m : ℝ) (N L : ℝ → ℝ) (r pr pφ : ℝ)

lemma hasDerivAt_H_pr (hpos : 0 < sB m L r pr pφ) (hL : L r ≠ 0) :
    HasDerivAt (fun x => Hb m N L r x pφ) (N r * pr / (L r ^ 2 * √(sB m L r pr pφ))) pr := by
  have h := ((hasDerivAt_sB_pr m L r pr pφ hL).sqrt hpos.ne').const_mul (N r)
  have hs : (0 : ℝ) < √(sB m L r pr pφ) := Real.sqrt_pos.mpr hpos
  refine HasDerivAt.congr_deriv (f := fun x => Hb m N L r x pφ) h ?_
  first | (field_simp; done) | (field_simp; ring)

lemma hasDerivAt_H_pphi (hpos : 0 < sB m L r pr pφ) (hL : L r ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun x => Hb m N L r pr x)
      (N r * pφ / (r ^ 2 * L r ^ 2 * √(sB m L r pr pφ))) pφ := by
  have h := ((hasDerivAt_sB_pphi m L r pr pφ hL hr).sqrt hpos.ne').const_mul (N r)
  have hs : (0 : ℝ) < √(sB m L r pr pφ) := Real.sqrt_pos.mpr hpos
  refine HasDerivAt.congr_deriv (f := fun x => Hb m N L r pr x) h ?_
  first | (field_simp; done) | (field_simp; ring)

/-- `∂H/∂r` at fixed momenta. -/
def Hr (m : ℝ) (N L : ℝ → ℝ) (N' L' : ℝ) (r pr pφ : ℝ) : ℝ :=
  N' * √(sB m L r pr pφ) + N r * (sBr L L' r pr pφ / (2 * √(sB m L r pr pφ)))

lemma hasDerivAt_H_r {N' L' : ℝ} (hpos : 0 < sB m L r pr pφ) (hL : L r ≠ 0) (hr : r ≠ 0)
    (hNd : HasDerivAt N N' r) (hLd : HasDerivAt L L' r) :
    HasDerivAt (fun x => Hb m N L x pr pφ) (Hr m N L N' L' r pr pφ) r :=
  hNd.mul ((hasDerivAt_sB_r m L r pr pφ hL hr hLd).sqrt hpos.ne')

end partialsH

/-! ## Hamilton's equations of `H` are the geodesic equations of the metric -/

section identify

variable (m : ℝ) (N L : ℝ → ℝ) (r pr pφ : ℝ)

/-- On the shell, `∂G/∂p_t = E/N²`, with `E = H`. -/
theorem Gpt_on_shell :
    -(-(Hb m N L r pr pφ)) / N r ^ 2 = Hb m N L r pr pφ / N r ^ 2 := by ring

theorem H_pr_eq (hpos : 0 < sB m L r pr pφ) (hN : 0 < N r) (hL : L r ≠ 0) :
    N r * pr / (L r ^ 2 * √(sB m L r pr pφ)) =
      (pr / L r ^ 2) / (-(-(Hb m N L r pr pφ)) / N r ^ 2) := by
  have hs : (0 : ℝ) < √(sB m L r pr pφ) := Real.sqrt_pos.mpr hpos
  unfold Hb
  have : N r ≠ 0 := hN.ne'
  field_simp

theorem H_pphi_eq (hpos : 0 < sB m L r pr pφ) (hN : 0 < N r) (hL : L r ≠ 0) (hr : r ≠ 0) :
    N r * pφ / (r ^ 2 * L r ^ 2 * √(sB m L r pr pφ)) =
      (pφ / (r ^ 2 * L r ^ 2)) / (-(-(Hb m N L r pr pφ)) / N r ^ 2) := by
  have hs : (0 : ℝ) < √(sB m L r pr pφ) := Real.sqrt_pos.mpr hpos
  unfold Hb
  have : N r ≠ 0 := hN.ne'
  field_simp

theorem H_r_eq {N' L' : ℝ} (hpos : 0 < sB m L r pr pφ) (hN : 0 < N r) (hL : L r ≠ 0) :
    Hr m N L N' L' r pr pφ =
      Gr N L N' L' r pr pφ (-(Hb m N L r pr pφ)) / (-(-(Hb m N L r pr pφ)) / N r ^ 2) := by
  have hs : (0 : ℝ) < √(sB m L r pr pφ) := Real.sqrt_pos.mpr hpos
  have hsq := Real.sq_sqrt hpos.le
  have : N r ≠ 0 := hN.ne'
  unfold Hr Gr Hb
  rw [neg_sq, mul_pow, hsq]
  field_simp
  linear_combination (2 * N') * hsq

end identify

/-! ## Radial equation and the orbit -/

/-- On the shell (`E = H`, `J = p_φ`): `p_r² = L²(E²/N² − m²) − J²/r²`. -/
theorem radial_shell (m : ℝ) (N L : ℝ → ℝ) {r : ℝ} (hN : N r ≠ 0) (hL : L r ≠ 0) (hr : r ≠ 0)
    (pr pφ : ℝ) :
    pr ^ 2 = L r ^ 2 * (Hb m N L r pr pφ ^ 2 / N r ^ 2 - m ^ 2) - pφ ^ 2 / r ^ 2 := by
  have h := Real.sq_sqrt (sB_nonneg m L (r := r) pr pφ)
  unfold Hb
  rw [mul_pow, h]
  unfold sB S2
  field_simp
  ring

/-- The orbit's slope: `dφ/dr = (∂H/∂p_φ)/(∂H/∂p_r) = (J/r²)/p_r`. -/
theorem orbit_slope (m : ℝ) (N L : ℝ → ℝ) {r : ℝ} (pr pφ : ℝ) (hpos : 0 < sB m L r pr pφ)
    (hN : 0 < N r) (hL : L r ≠ 0) (hr : r ≠ 0) :
    (N r * pφ / (r ^ 2 * L r ^ 2 * √(sB m L r pr pφ))) /
        (N r * pr / (L r ^ 2 * √(sB m L r pr pφ))) = (pφ / r ^ 2) / pr := by
  have hs : (0 : ℝ) < √(sB m L r pr pφ) := Real.sqrt_pos.mpr hpos
  have : N r ≠ 0 := hN.ne'
  by_cases hpr : pr = 0
  · simp [hpr]
  · field_simp

/-- Light on the shell: `p_r² = E²(n² − b²/r²)`, `n = L/N`, `b = J/E`. -/
theorem light_orbit {N L : ℝ → ℝ} {r : ℝ} (hN : 0 < N r) (hL : 0 < L r) (hr : 0 < r)
    (pr pφ : ℝ) (hE : 0 < Hb 0 N L r pr pφ) :
    pr ^ 2 = Hb 0 N L r pr pφ ^ 2 *
      ((L r / N r) ^ 2 - (pφ / Hb 0 N L r pr pφ) ^ 2 / r ^ 2) := by
  have h := radial_shell 0 N L hN.ne' hL.ne' hr.ne' pr pφ
  rw [h]
  have := hE.ne'
  field_simp
  ring

/-- Bouguer's rule form: for `pr > 0` on the shell of light, with `b = J/E`, `x = b/r`,
`n = L/N`: `dφ/dr = (b/r²)/√(n² − x²)`. -/
theorem bouguer {N L : ℝ → ℝ} {r : ℝ} (hN : 0 < N r) (hL : 0 < L r) (hr : 0 < r)
    (pr pφ : ℝ) (hE : 0 < Hb 0 N L r pr pφ) (hpr : 0 < pr) :
    (pφ / r ^ 2) / pr =
      ((pφ / Hb 0 N L r pr pφ) / r ^ 2) /
        √((L r / N r) ^ 2 - ((pφ / Hb 0 N L r pr pφ) / r) ^ 2) := by
  have h := light_orbit hN hL hr pr pφ hE
  set E := Hb 0 N L r pr pφ with hEdef
  have hE0 : E ≠ 0 := hE.ne'
  have hrad : pr = E * √((L r / N r) ^ 2 - ((pφ / E) / r) ^ 2) := by
    have e1 : ((L r / N r) ^ 2 - ((pφ / E) / r) ^ 2) = (pr / E) ^ 2 := by
      rw [div_pow pr E 2, h]; field_simp
    rw [e1, Real.sqrt_sq (by positivity)]
    field_simp
  have hsq : 0 < √((L r / N r) ^ 2 - ((pφ / E) / r) ^ 2) := by
    by_contra hc
    have : √((L r / N r) ^ 2 - ((pφ / E) / r) ^ 2) = 0 := le_antisymm (not_lt.mp hc)
      (Real.sqrt_nonneg _)
    rw [this] at hrad
    simp at hrad
    linarith
  rw [hrad]
  field_simp

/-! ## The rule's own clock and ruler: the sweep integrand of STA-042 -/

/-- For the rule's `N = Nr(M/r)`, `L = Lr(M/r)`, the light orbit's slope is
`(b/r²)/√(nsq(εx) − x²)` with `ε = M/b`, `x = b/r`: the integrand of
`BendingSecondOrder.sweep`, times `b/r²` (`= −dx/dr`). -/
theorem rule_orbit {M b r : ℝ} (hb : b ≠ 0) (hr : r ≠ 0) :
    ((fun r : ℝ => Lr (M / r)) r / (fun r : ℝ => Nr (M / r)) r) ^ 2 - (b / r) ^ 2 =
      BendingSecondOrder.nsq (M / b * (b / r)) - (b / r) ^ 2 := by
  have : M / b * (b / r) = M / r := by field_simp
  rw [this]
  rfl

/-! ## The angle swept on a finite stretch -/

/-- On every finite stretch `r₁ ≤ r₂` (`0 < r₁`) the angle swept, the integral of
`g(b/r) · b/r²` over `r`, is the integral of `g` over `x ∈ [b/r₂, b/r₁]`, for `g` continuous
there (`g` the sweep integrand). -/
theorem swept_angle_substitution {b r1 r2 : ℝ} {g : ℝ → ℝ} (hb : 0 < b) (h1 : 0 < r1)
    (h12 : r1 ≤ r2) (hg : ContinuousOn g (Set.Icc (b / r2) (b / r1))) :
    ∫ r in r1..r2, g (b / r) * (b / r ^ 2) = ∫ x in (b / r2)..(b / r1), g x := by
  have hu : Set.uIcc r1 r2 = Set.Icc r1 r2 := Set.uIcc_of_le h12
  have hpos : ∀ r ∈ Set.uIcc r1 r2, 0 < r := by
    intro r hr; rw [hu] at hr; linarith [hr.1]
  have hder : ∀ x ∈ Set.uIcc r1 r2,
      HasDerivAt (fun r : ℝ => b / r) (-(b / x ^ 2)) x := by
    intro x hx
    have hx0 := (hpos x hx).ne'
    have := (hasDerivAt_const x b).div (hasDerivAt_id x) hx0
    refine HasDerivAt.congr_deriv (f := fun r : ℝ => b / r) this ?_
    first | (simp; done) | (simp; ring)
  have hcont : ContinuousOn (fun r : ℝ => -(b / r ^ 2)) (Set.uIcc r1 r2) := by
    apply ContinuousOn.neg
    apply ContinuousOn.div continuousOn_const (continuousOn_pow 2)
    intro r hr; exact pow_ne_zero 2 (hpos r hr).ne'
  have himg : ContinuousOn g ((fun r : ℝ => b / r) '' Set.uIcc r1 r2) := by
    apply hg.mono
    rintro y ⟨r, hr, rfl⟩
    rw [hu] at hr
    have hr0 : 0 < r := by linarith [hr.1]
    constructor
    · exact div_le_div_of_nonneg_left hb.le hr0 hr.2
    · exact div_le_div_of_nonneg_left hb.le h1 hr.1
  have key := intervalIntegral.integral_comp_mul_deriv' hder hcont himg
  have e : (fun r : ℝ => (g ∘ fun r : ℝ => b / r) r * (-(b / r ^ 2))) =
      fun r => -(g (b / r) * (b / r ^ 2)) := by
    ext r; simp
  rw [e, intervalIntegral.integral_neg, intervalIntegral.integral_symm (b / r2)] at key
  linarith

end

end TopDown.Statics.Rule.GeodesicEquation
