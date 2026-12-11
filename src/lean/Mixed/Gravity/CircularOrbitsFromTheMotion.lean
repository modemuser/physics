import Mathlib
import Mixed.Gravity.PhotonSphereAndLastOrbit
import Mixed.Gravity.GeodesicWithAngles

/-!
# A circle in the actual motion forces `V_iso' = 0`; circular motions exist iff `R > 3M`,

**Records:** CRY-823
**Shows:**
- **Forward (`circle_forces_V_deriv_zero`).** Let `X, X', X'' : ℝ → Fin 4 → ℝ` be `C²` (`HasDerivAt` for `X`, `X'` componentwise), solve all four components of `geodesicEq4 M` (the `christoffel4` geodesic equation of `gShares4 M`), have unit norm `metric Norm4 = -1`, stay at `r3 (space4 (X τ)) = ρ₀` with `X τ 3 = 0` (a.
- **Converse (`exists_circular_motion`).** For every `R > 3M`, at `ρ₀ = isoRho M R`, `L = √(M R²/(R - 3M))`, `E = √(V_iso M L ρ₀)`, `Ω = L/(ρ₀² s⁴)`, `T₀ = E/n²` the uniform rotation `X τ = (T₀ τ, ρ₀ cos Ω τ, ρ₀ sin Ω τ, 0)` solves all four geodesic components, has unit norm, `X' 0 0 > 0` and `angMom4 M (X 0) (X' 0) 0 1.
- **Hamilton form (`IsCircularMotion`, `geodesic_of_circular`).** The motion is taken as a solution of Hamilton's equations of `H_ray3 M m` (`m > 0`, affine parameter = proper time, i.e. `α = m`) via `hamilton_ray3_iff_geodesic4`; the geodesic equations and unit norm follow (and conversely for the construction).
- **Collecting theorem `circle_in_the_motion_iff`** (`M > 0`, `ρ₀ > M/2`, `m > 0`):
- `(∃ circular motion at ρ₀) ↔ 3 M < arealR M ρ₀`;
**Does not show:**
- Stability is the effective-potential statement (local minimum, sign of `V_iso''`), as in `PhotonSphereAndLastOrbit`; no theorem here follows perturbed solutions of the full equations of motion (no Lyapunov or linearised-equation statement; the epicyclic frequencies are in `stage.Epicyclic Precession From The Shares`).
- Only planar circles (`X τ 3 = 0`) with constant `ρ`; inclined or non-uniform motions and eccentric orbits are not treated. `X τ 3 = 0` is a hypothesis (choice of plane), the rotation about the axis through `x` is not proved to be the only plane-preserving circle.
- The unit norm `-1` is the proper-time normalisation (`α = m` in `hamilton_ray3_iff_geodesic4`); other affine normalisations rescale `L` per unit mass and are not restated here.
- The photon sphere (light) is `PhotonSphereAndLastOrbit`, unchanged.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.CircularOrbitsFromTheMotion

open Real Filter Topology Finset
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Mixed.Gravity.EinsteinAtRestFromTheShares
open Physics.Gravity.EpicyclicPrecessionFromTheShares
open Mixed.Gravity.GeodesicWithAngles
open Mixed.Gravity.PhotonSphereAndLastOrbit

noncomputable section

lemma core_key (M ρ s n T v2 : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hn : n ≠ 0)
    (hM2 : M = 2 * ρ * (s - 1)) (hns : n * s = 2 - s)
    (E2 : -(n ^ 2 * T ^ 2) + s ^ 4 * v2 = -1) :
    (-v2 + n * M * T ^ 2 / (ρ * s ^ 6) + M * v2 / (ρ * s)) * (n * ρ * s ^ 6) =
      M - s ^ 4 * v2 * (ρ * s ^ 2 - 3 * M) := by
  have h1 : (-v2 + n * M * T ^ 2 / (ρ * s ^ 6) + M * v2 / (ρ * s)) * (n * ρ * s ^ 6)
      = -v2 * n * ρ * s ^ 6 + M * (n ^ 2 * T ^ 2) + M * n * s ^ 5 * v2 := by
    field_simp
  rw [h1]
  have h2 : n ^ 2 * T ^ 2 = 1 + s ^ 4 * v2 := by linarith
  rw [h2]
  have h3 : n * s ^ 6 = s ^ 5 * (2 - s) := by
    have : n * s ^ 6 = (n * s) * s ^ 5 := by ring
    rw [this, hns]; ring
  have h4 : n * s ^ 5 = s ^ 4 * (2 - s) := by
    have : n * s ^ 5 = (n * s) * s ^ 4 := by ring
    rw [this, hns]; ring
  have e1 : -v2 * n * ρ * s ^ 6 = -v2 * ρ * (n * s ^ 6) := by ring
  have e2 : M * n * s ^ 5 * v2 = M * v2 * (n * s ^ 5) := by ring
  rw [e1, e2, h3, h4]
  rw [hM2]; ring


lemma hd_rcos (ρ a τ : ℝ) :
    HasDerivAt (fun s => ρ * Real.cos (a * s)) (-(ρ * a * Real.sin (a * τ))) τ := by
  have h := (((hasDerivAt_id' τ).const_mul a).cos).const_mul ρ
  refine h.congr_deriv ?_
  ring

lemma hd_rsin (ρ a τ : ℝ) :
    HasDerivAt (fun s => ρ * Real.sin (a * s)) (ρ * a * Real.cos (a * τ)) τ := by
  have h := (((hasDerivAt_id' τ).const_mul a).sin).const_mul ρ
  refine h.congr_deriv ?_
  ring

lemma hd_neg_rsin (ρ a τ : ℝ) :
    HasDerivAt (fun s => -(ρ * a * Real.sin (a * s))) (-(ρ * a ^ 2 * Real.cos (a * τ))) τ := by
  have h := (((hasDerivAt_id' τ).const_mul a).sin).const_mul (ρ * a)
  refine h.neg.congr_deriv ?_
  ring

lemma hd_rcos' (ρ a τ : ℝ) :
    HasDerivAt (fun s => ρ * a * Real.cos (a * s)) (-(ρ * a ^ 2 * Real.sin (a * τ))) τ := by
  have h := (((hasDerivAt_id' τ).const_mul a).cos).const_mul (ρ * a)
  refine h.congr_deriv ?_
  ring

/-- The forward direction: a planar motion at constant isotropic radius `ρ₀ > M/2` that solves
the geodesic equations (all four components of `geodesicEq4`) with unit norm forces
`V_iso' (ρ₀) = 0`, with `L` the angular momentum `angMom4 0 1` of the motion. -/
theorem circle_forces_V_deriv_zero {M ρ₀ : ℝ} (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (X X' X'' : ℝ → Fin 4 → ℝ)
    (hder : ∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
      HasDerivAt (fun s => X' s μ) (X'' τ μ) τ)
    (hgeo : ∀ τ κ, geodesicEq4 M X X' X'' τ κ)
    (hnorm : ∀ τ, metricNorm4 M (X τ) (X' τ) = -1)
    (hrad : ∀ τ, r3 (space4 (X τ)) = ρ₀)
    (hplane : ∀ τ, X τ 3 = 0) (τ : ℝ) :
    deriv (V_iso M (angMom4 M (X τ) (X' τ) 0 1)) ρ₀ = 0 := by
  have hρpos : 0 < ρ₀ := by linarith
  have hMr : ∀ τ, M < 2 * r3 (space4 (X τ)) := fun τ => by rw [hrad τ]; linarith
  have hsum : ∀ τ, X τ 1 * X τ 1 + X τ 2 * X τ 2 + X τ 3 * X τ 3 = ρ₀ ^ 2 := fun τ => by
    have h := r3_sq (x := space4 (X τ))
    rw [hrad τ] at h
    simp only [space4] at h
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h
    have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
    rw [h3] at h
    nlinarith [h]
  -- x . v = 0
  have hxv : ∀ τ, X τ 1 * X' τ 1 + X τ 2 * X' τ 2 + X τ 3 * X' τ 3 = 0 := fun τ => by
    have h1 := (((hder τ 1).1.mul (hder τ 1).1).add ((hder τ 2).1.mul (hder τ 2).1)).add
      ((hder τ 3).1.mul (hder τ 3).1)
    have h0 : HasDerivAt (fun s => X s 1 * X s 1 + X s 2 * X s 2 + X s 3 * X s 3) 0 τ := by
      have : (fun s => X s 1 * X s 1 + X s 2 * X s 2 + X s 3 * X s 3) = fun _ => ρ₀ ^ 2 :=
        funext hsum
      rw [this]; exact hasDerivAt_const _ _
    have := h1.unique h0
    linarith
  have hv3 : ∀ τ, X' τ 3 = 0 := fun τ => by
    have h0 : HasDerivAt (fun s => X s 3) 0 τ := by
      have : (fun s => X s 3) = fun _ => (0 : ℝ) := funext hplane
      rw [this]; exact hasDerivAt_const _ _
    exact (hder τ 3).1.unique h0
  have ha3 : ∀ τ, X'' τ 3 = 0 := fun τ => by
    have h0 : HasDerivAt (fun s => X' s 3) 0 τ := by
      have : (fun s => X' s 3) = fun _ => (0 : ℝ) := funext hv3
      rw [this]; exact hasDerivAt_const _ _
    exact (hder τ 3).2.unique h0
  have hxa : ∀ τ, X τ 1 * X'' τ 1 + X τ 2 * X'' τ 2 + X τ 3 * X'' τ 3 =
      -(X' τ 1 * X' τ 1 + X' τ 2 * X' τ 2 + X' τ 3 * X' τ 3) := fun τ => by
    have h1 := (((hder τ 1).1.mul (hder τ 1).2).add ((hder τ 2).1.mul (hder τ 2).2)).add
      ((hder τ 3).1.mul (hder τ 3).2)
    have h0 : HasDerivAt (fun s => X s 1 * X' s 1 + X s 2 * X' s 2 + X s 3 * X' s 3) 0 τ := by
      have : (fun s => X s 1 * X' s 1 + X s 2 * X' s 2 + X s 3 * X' s 3) = fun _ => (0 : ℝ) :=
        funext hxv
      rw [this]; exact hasDerivAt_const _ _
    have := h1.unique h0
    linarith
  -- the geodesic equations at τ
  obtain ⟨_, hk⟩ := (geodesicEq4_iff hM.le (hMr τ)).1 (fun κ => hgeo τ κ)
  have hr := hrad τ
  set s := psi (M / ρ₀) with hs_def
  set n := N (M / ρ₀) with hn_def
  have hsval : s = 1 + M / (2 * ρ₀) := psi_isotropic M ρ₀
  have hspos : 0 < s := by rw [hsval]; positivity
  have hn_pos : 0 < n := by
    have := NShares_pos hM.le (hMr τ)
    rw [hr] at this; exact this
  have hns : n * s = 2 - s := by
    have hU : -2 < M / ρ₀ := by
      have : 0 ≤ M / ρ₀ := by positivity
      linarith
    have h : n = 2 / s - 1 := N_eq_two_div_psi_sub_one hU
    rw [h]
    field_simp
  have hM2 : M = 2 * ρ₀ * (s - 1) := by
    rw [hsval]; field_simp; ring
  set T := X' τ 0 with hT
  set c := -M / (2 * ρ₀ ^ 3) with hc
  have hdψ : ∀ k : Fin 3, dpsiShares M (space4 (X τ)) k = c * space4 (X τ) k := fun k => by
    unfold dpsiShares; rw [hr, hc]; ring
  have hdN : ∀ k : Fin 3, dNShares M (space4 (X τ)) k = -2 * (c * space4 (X τ) k) / s ^ 2 :=
    fun k => by unfold dNShares; rw [hdψ, hr]
  have hk0 := hk 0
  have hk1 := hk 1
  have hk2 := hk 2
  have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  simp only [hdψ, hdN, hr, ← hs_def, ← hn_def, Fin.sum_univ_three, space4, normSq3,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3] at hk0 hk1 hk2
  set V2 := X' τ 1 * X' τ 1 + X' τ 2 * X' τ 2 + X' τ 3 * X' τ 3 with hV2
  have hA : -V2 + (n * (-2 * c / s ^ 2) / s ^ 4) * ρ₀ ^ 2 * T ^ 2 -
      (2 / s) * c * ρ₀ ^ 2 * V2 = 0 := by
    linear_combination X τ 1 * hk0 + X τ 2 * hk1 + X τ 3 * hk2 - hxa τ
      - ((n * (-2 * c / s ^ 2) / s ^ 4) * T ^ 2 - (2 / s) * c * V2) * hsum τ
      - (4 / s) * c * (X τ 1 * X' τ 1 + X τ 2 * X' τ 2 + X τ 3 * X' τ 3) * hxv τ
  have E1 : -V2 + n * M * T ^ 2 / (ρ₀ * s ^ 6) + M * V2 / (ρ₀ * s) = 0 := by
    have : -V2 + n * M * T ^ 2 / (ρ₀ * s ^ 6) + M * V2 / (ρ₀ * s) =
        -V2 + (n * (-2 * c / s ^ 2) / s ^ 4) * ρ₀ ^ 2 * T ^ 2 -
      (2 / s) * c * ρ₀ ^ 2 * V2 := by
      rw [hc]; field_simp; ring
    rw [this]; exact hA
  have E2 : -(n ^ 2 * T ^ 2) + s ^ 4 * V2 = -1 := by
    have h := hnorm τ
    unfold metricNorm4 normSq3 at h
    simp only [hr, space4, h3, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ← hs_def, ← hn_def] at h
    rw [hV2]; linear_combination h
  have hkey := core_key M ρ₀ s n T V2 hρpos hspos hn_pos.ne' hM2 hns E2
  rw [E1, zero_mul] at hkey
  -- L² = s^8 ρ² V2
  have hL2 : angMom4 M (X τ) (X' τ) 0 1 ^ 2 = s ^ 8 * ρ₀ ^ 2 * V2 := by
    unfold angMom4
    simp only [hr, space4, h3, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ← hs_def]
    have e3 := hplane τ
    have e4 := hv3 τ
    have e5 := hsum τ
    have e6 := hxv τ
    rw [e3] at e5 e6
    rw [e4] at e6
    have hid : (X τ 1 * X' τ 2 - X τ 2 * X' τ 1) ^ 2 =
        (X τ 1 * X τ 1 + X τ 2 * X τ 2) * (X' τ 1 * X' τ 1 + X' τ 2 * X' τ 2) -
          (X τ 1 * X' τ 1 + X τ 2 * X' τ 2) ^ 2 := by ring
    have e7 : X τ 1 * X' τ 1 + X τ 2 * X' τ 2 = 0 := by linarith
    have e8 : X τ 1 * X τ 1 + X τ 2 * X τ 2 = ρ₀ ^ 2 := by linarith
    have e9 : V2 = X' τ 1 * X' τ 1 + X' τ 2 * X' τ 2 := by rw [hV2, e4]; ring
    have : (s ^ 4 * (X τ 1 * X' τ 2 - X τ 2 * X' τ 1)) ^ 2 =
        s ^ 8 * (X τ 1 * X' τ 2 - X τ 2 * X' τ 1) ^ 2 := by ring
    rw [this, hid, e7, e8, e9]; ring
  set L := angMom4 M (X τ) (X' τ) 0 1 with hL
  rw [(V_iso_hasDerivAt M L ρ₀ hM.le hρpos).deriv]
  have hR : arealR M ρ₀ = ρ₀ * s ^ 2 := rfl
  unfold V_eff_areal_deriv
  rw [hR]
  have : M * (ρ₀ * s ^ 2) ^ 2 - L ^ 2 * (ρ₀ * s ^ 2 - 3 * M) = 0 := by
    rw [hL2]
    have : M * (ρ₀ * s ^ 2) ^ 2 - s ^ 8 * ρ₀ ^ 2 * V2 * (ρ₀ * s ^ 2 - 3 * M) =
        ρ₀ ^ 2 * s ^ 4 * (M - s ^ 4 * V2 * (ρ₀ * s ^ 2 - 3 * M)) := by ring
    rw [this, ← hkey]; ring
  rw [this]; simp

/-- The converse: for every `R > 3M` the uniform rotation
`X τ = (T₀ τ, ρ₀ cos Ω τ, ρ₀ sin Ω τ, 0)` at `ρ₀ = isoRho M R` solves all four components of
the geodesic equation with unit norm, with `L = √(M R²/(R - 3M))`. -/
theorem exists_circular_motion (M R : ℝ) (hM : 0 < M) (hR3 : 3 * M < R) :
    let ρ₀ := isoRho M R
    let L := Real.sqrt (M * R ^ 2 / (R - 3 * M))
    M / 2 < ρ₀ ∧ arealR M ρ₀ = R ∧
    ∃ X X' X'' : ℝ → Fin 4 → ℝ,
      (∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
        HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) ∧
      (∀ τ κ, geodesicEq4 M X X' X'' τ κ) ∧
      (∀ τ, metricNorm4 M (X τ) (X' τ) = -1) ∧
      (∀ τ, r3 (space4 (X τ)) = ρ₀) ∧ (∀ τ, X τ 3 = 0) ∧ 0 < X' 0 0 ∧
      angMom4 M (X 0) (X' 0) 0 1 = L := by
  intro ρ₀ L
  have hR2 : 2 * M < R := by linarith
  have hρ₀ : M / 2 < ρ₀ := isoRho_gt_half_M M R hM hR2
  have hρpos : 0 < ρ₀ := by linarith
  have hRe : arealR M ρ₀ = R := arealR_isoRho M R hM hR2
  have hd_pos : 0 < R - 3 * M := by linarith
  have hRpos : 0 < R := by linarith
  refine ⟨hρ₀, hRe, ?_⟩
  have hL2 : L ^ 2 = M * arealR M ρ₀ ^ 2 / (arealR M ρ₀ - 3 * M) := by
    rw [hRe]; exact Real.sq_sqrt (by positivity)
  have hR3' : 3 * M < arealR M ρ₀ := by rwa [hRe]
  have hcirc : deriv (V_iso M L) ρ₀ = 0 := (V_iso_circular_iff M L ρ₀ hM hρ₀ hR3').2 hL2
  have hVpos : 0 < V_iso M L ρ₀ := (circular_energy_and_L_pos M L ρ₀ hM hρ₀ hcirc).2.2.2.2.1
  have hLpos : 0 < L := Real.sqrt_pos.2 (by positivity)
  obtain ⟨s, hs_def⟩ : ∃ s, s = psi (M / ρ₀) := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n, n = N (M / ρ₀) := ⟨_, rfl⟩
  have hsval : s = 1 + M / (2 * ρ₀) := by rw [hs_def]; exact psi_isotropic M ρ₀
  have hspos : 0 < s := by rw [hsval]; positivity
  have hn_pos : 0 < n := by
    have hU : -2 < M / ρ₀ := by
      have : 0 ≤ M / ρ₀ := by positivity
      linarith
    rw [hn_def, N_isotropic M ρ₀ hU]
    have h1 : 0 < 1 - M / (2 * ρ₀) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have h2 : 0 < 1 + M / (2 * ρ₀) := by positivity
    exact div_pos h1 h2
  have hns : n * s = 2 - s := by
    have hU : -2 < M / ρ₀ := by
      have : 0 ≤ M / ρ₀ := by positivity
      linarith
    have h : n = 2 / s - 1 := by rw [hn_def, hs_def]; exact N_eq_two_div_psi_sub_one hU
    rw [h]; field_simp
  have hM2 : M = 2 * ρ₀ * (s - 1) := by rw [hsval]; field_simp; ring
  set E := Real.sqrt (V_iso M L ρ₀) with hE
  have hEpos : 0 < E := Real.sqrt_pos.2 hVpos
  have hE2 : E ^ 2 = V_iso M L ρ₀ := Real.sq_sqrt hVpos.le
  have hV : V_iso M L ρ₀ = n ^ 2 * (1 + L ^ 2 / (ρ₀ ^ 2 * s ^ 4)) := by
    rw [hn_def, hs_def]; rfl
  set T₀ := E / n ^ 2 with hT₀
  set Ω := L / (ρ₀ ^ 2 * s ^ 4) with hΩ
  have hT₀pos : 0 < T₀ := by positivity
  have hnT : n ^ 2 * T₀ ^ 2 = 1 + L ^ 2 / (ρ₀ ^ 2 * s ^ 4) := by
    have : n ^ 2 * T₀ ^ 2 = E ^ 2 / n ^ 2 := by rw [hT₀]; field_simp
    rw [this, hE2, hV]; field_simp
  have hsΩ : s ^ 4 * (ρ₀ ^ 2 * Ω ^ 2) = L ^ 2 / (ρ₀ ^ 2 * s ^ 4) := by
    rw [hΩ]; field_simp
  have E2 : -(n ^ 2 * T₀ ^ 2) + s ^ 4 * (ρ₀ ^ 2 * Ω ^ 2) = -1 := by
    rw [hnT, hsΩ]; ring
  have hkey := core_key M ρ₀ s n T₀ (ρ₀ ^ 2 * Ω ^ 2) hρpos hspos hn_pos.ne' hM2 hns
    (by linarith [E2])
  have hRs : R = ρ₀ * s ^ 2 := by rw [← hRe, arealR, hs_def]
  have hLR : s ^ 4 * (ρ₀ ^ 2 * Ω ^ 2) * (ρ₀ * s ^ 2 - 3 * M) = M := by
    rw [hsΩ, ← hRs, hL2, hRe]
    have hρs : ρ₀ ^ 2 * s ^ 4 = R ^ 2 := by rw [hRs]; ring
    rw [hρs]; field_simp
    exact div_self (by linarith : 0 < R - M * 3).ne'
  have E1 : -(ρ₀ ^ 2 * Ω ^ 2) + n * M * T₀ ^ 2 / (ρ₀ * s ^ 6) + M * (ρ₀ ^ 2 * Ω ^ 2) / (ρ₀ * s) = 0 := by
    have hne : n * ρ₀ * s ^ 6 ≠ 0 := by positivity
    rw [hLR] at hkey
    rw [sub_self] at hkey
    exact (mul_eq_zero.1 hkey).resolve_right hne
  set c := -M / (2 * ρ₀ ^ 3) with hc
  have hbr : -Ω ^ 2 + (n * (-2 * c / s ^ 2) / s ^ 4) * T₀ ^ 2 - (2 / s) * c * (ρ₀ ^ 2 * Ω ^ 2) = 0 := by
    have : ρ₀ ^ 2 * (-Ω ^ 2 + (n * (-2 * c / s ^ 2) / s ^ 4) * T₀ ^ 2 -
        (2 / s) * c * (ρ₀ ^ 2 * Ω ^ 2)) =
        -(ρ₀ ^ 2 * Ω ^ 2) + n * M * T₀ ^ 2 / (ρ₀ * s ^ 6) + M * (ρ₀ ^ 2 * Ω ^ 2) / (ρ₀ * s) := by
      rw [hc]; field_simp; ring
    rw [E1] at this
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have hcs : ∀ τ, Real.sin (Ω * τ) ^ 2 + Real.cos (Ω * τ) ^ 2 = 1 :=
    fun τ => Real.sin_sq_add_cos_sq (Ω * τ)
  have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  have hrad' : ∀ τ : ℝ, r3 (space4 (![T₀ * τ, ρ₀ * Real.cos (Ω * τ),
      ρ₀ * Real.sin (Ω * τ), 0] : Fin 4 → ℝ)) = ρ₀ := by
    intro τ
    show Real.sqrt ((ρ₀ * Real.cos (Ω * τ)) ^ 2 + (ρ₀ * Real.sin (Ω * τ)) ^ 2 + 0 ^ 2) = ρ₀
    have : (ρ₀ * Real.cos (Ω * τ)) ^ 2 + (ρ₀ * Real.sin (Ω * τ)) ^ 2 + 0 ^ 2 = ρ₀ ^ 2 := by
      linear_combination ρ₀ ^ 2 * hcs τ
    rw [this]; exact Real.sqrt_sq hρpos.le
  refine ⟨fun τ => ![T₀ * τ, ρ₀ * Real.cos (Ω * τ), ρ₀ * Real.sin (Ω * τ), 0],
    fun τ => ![T₀, -(ρ₀ * Ω * Real.sin (Ω * τ)), ρ₀ * Ω * Real.cos (Ω * τ), 0],
    fun τ => ![0, -(ρ₀ * Ω ^ 2 * Real.cos (Ω * τ)), -(ρ₀ * Ω ^ 2 * Real.sin (Ω * τ)), 0],
    ?_, ?_, ?_, hrad', ?_, ?_, ?_⟩
  · intro τ μ
    fin_cases μ
    · refine ⟨?_, ?_⟩
      · show HasDerivAt (fun s => T₀ * s) T₀ τ
        simpa using (hasDerivAt_id' τ).const_mul T₀
      · show HasDerivAt (fun _ => T₀) 0 τ
        exact hasDerivAt_const _ _
    · exact ⟨hd_rcos ρ₀ Ω τ, hd_neg_rsin ρ₀ Ω τ⟩
    · exact ⟨hd_rsin ρ₀ Ω τ, hd_rcos' ρ₀ Ω τ⟩
    · refine ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  · intro τ κ
    have hr := hrad' τ
    have hMr : M < 2 * r3 (space4 (![T₀ * τ, ρ₀ * Real.cos (Ω * τ),
      ρ₀ * Real.sin (Ω * τ), 0] : Fin 4 → ℝ)) := by
      have : r3 (space4 (![T₀ * τ, ρ₀ * Real.cos (Ω * τ),
        ρ₀ * Real.sin (Ω * τ), 0] : Fin 4 → ℝ)) = ρ₀ := hr
      rw [this]; linarith
    have hdψ : ∀ k : Fin 3, dpsiShares M (space4 (![T₀ * τ, ρ₀ * Real.cos (Ω * τ),
        ρ₀ * Real.sin (Ω * τ), 0] : Fin 4 → ℝ)) k = c * space4 (![T₀ * τ, ρ₀ * Real.cos (Ω * τ),
        ρ₀ * Real.sin (Ω * τ), 0] : Fin 4 → ℝ) k := fun k => by
      unfold dpsiShares; rw [hr, hc]; ring
    have hdN : ∀ k : Fin 3, dNShares M (space4 (![T₀ * τ, ρ₀ * Real.cos (Ω * τ),
        ρ₀ * Real.sin (Ω * τ), 0] : Fin 4 → ℝ)) k = -2 * (c * space4 (![T₀ * τ,
        ρ₀ * Real.cos (Ω * τ), ρ₀ * Real.sin (Ω * τ), 0] : Fin 4 → ℝ) k) / s ^ 2 :=
      fun k => by unfold dNShares; rw [hdψ, hr, ← hs_def]
    refine (geodesicEq4_iff hM.le hMr).2 ⟨?_, ?_⟩ κ
    · simp only [hdN, hr, ← hs_def, ← hn_def, Fin.sum_univ_three, space4, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, h3]
      show (0 : ℝ) + 2 * (-2 * (c * (ρ₀ * Real.cos (Ω * τ))) / s ^ 2 * (-(ρ₀ * Ω * Real.sin (Ω * τ))) +
        -2 * (c * (ρ₀ * Real.sin (Ω * τ))) / s ^ 2 * (ρ₀ * Ω * Real.cos (Ω * τ)) +
        -2 * (c * 0) / s ^ 2 * 0) / n * T₀ = 0
      ring
    · intro k
      simp only [hdN, hdψ, hr, ← hs_def, ← hn_def, Fin.sum_univ_three, space4, normSq3,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3]
      fin_cases k
      · show -(ρ₀ * Ω ^ 2 * Real.cos (Ω * τ)) +
          n * (-2 * (c * (ρ₀ * Real.cos (Ω * τ))) / s ^ 2) / s ^ 4 * T₀ ^ 2 +
          4 / s * (c * (ρ₀ * Real.cos (Ω * τ)) * (-(ρ₀ * Ω * Real.sin (Ω * τ))) +
            c * (ρ₀ * Real.sin (Ω * τ)) * (ρ₀ * Ω * Real.cos (Ω * τ)) + c * 0 * 0) *
            (-(ρ₀ * Ω * Real.sin (Ω * τ))) -
          2 / s * (c * (ρ₀ * Real.cos (Ω * τ))) *
            ((-(ρ₀ * Ω * Real.sin (Ω * τ))) ^ 2 + (ρ₀ * Ω * Real.cos (Ω * τ)) ^ 2 + 0 ^ 2) = 0
        linear_combination (ρ₀ * Real.cos (Ω * τ)) * hbr -
          (2 / s) * c * ρ₀ ^ 3 * Ω ^ 2 * Real.cos (Ω * τ) * hcs τ
      · show -(ρ₀ * Ω ^ 2 * Real.sin (Ω * τ)) +
          n * (-2 * (c * (ρ₀ * Real.sin (Ω * τ))) / s ^ 2) / s ^ 4 * T₀ ^ 2 +
          4 / s * (c * (ρ₀ * Real.cos (Ω * τ)) * (-(ρ₀ * Ω * Real.sin (Ω * τ))) +
            c * (ρ₀ * Real.sin (Ω * τ)) * (ρ₀ * Ω * Real.cos (Ω * τ)) + c * 0 * 0) *
            (ρ₀ * Ω * Real.cos (Ω * τ)) -
          2 / s * (c * (ρ₀ * Real.sin (Ω * τ))) *
            ((-(ρ₀ * Ω * Real.sin (Ω * τ))) ^ 2 + (ρ₀ * Ω * Real.cos (Ω * τ)) ^ 2 + 0 ^ 2) = 0
        linear_combination (ρ₀ * Real.sin (Ω * τ)) * hbr -
          (2 / s) * c * ρ₀ ^ 3 * Ω ^ 2 * Real.sin (Ω * τ) * hcs τ
      · show (0 : ℝ) +
          n * (-2 * (c * 0) / s ^ 2) / s ^ 4 * T₀ ^ 2 +
          4 / s * (c * (ρ₀ * Real.cos (Ω * τ)) * (-(ρ₀ * Ω * Real.sin (Ω * τ))) +
            c * (ρ₀ * Real.sin (Ω * τ)) * (ρ₀ * Ω * Real.cos (Ω * τ)) + c * 0 * 0) * 0 -
          2 / s * (c * 0) *
            ((-(ρ₀ * Ω * Real.sin (Ω * τ))) ^ 2 + (ρ₀ * Ω * Real.cos (Ω * τ)) ^ 2 + 0 ^ 2) = 0
        ring
  · intro τ
    have hr := hrad' τ
    unfold metricNorm4 normSq3
    simp only [hr, ← hs_def, ← hn_def, space4, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3]
    show -(n ^ 2) * T₀ ^ 2 + s ^ 4 * ((-(ρ₀ * Ω * Real.sin (Ω * τ))) ^ 2 +
      (ρ₀ * Ω * Real.cos (Ω * τ)) ^ 2 + 0 ^ 2) = -1
    linear_combination E2 + (s ^ 4 * (ρ₀ ^ 2 * Ω ^ 2)) * hcs τ
  · intro τ; rfl
  · exact hT₀pos
  · have hr := hrad' 0
    unfold angMom4
    simp only [hr, ← hs_def, space4, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3]
    show s ^ 4 * (ρ₀ * Real.cos (Ω * 0) * (ρ₀ * Ω * Real.cos (Ω * 0)) -
      ρ₀ * Real.sin (Ω * 0) * (-(ρ₀ * Ω * Real.sin (Ω * 0)))) = L
    simp only [mul_zero, Real.cos_zero, Real.sin_zero]
    rw [hΩ]; field_simp
    ring

/-! ## Hamilton form and the collecting theorem -/

/-- A planar circular motion at isotropic radius `ρ₀` that solves Hamilton's equations of
`H_ray3 M m` (mass `m`) with affine parameter `τ` proper time (`α = m`):
`dt/dτ = H/(m N²)`, `dx^i/dτ = (∂H/∂p_i) dt/dτ`, `dp_i/dτ = -(∂H/∂x^i) dt/dτ`. The trajectory
`X` is a `C²` curve in `Fin 4 → ℝ` (`X 0 = t`, `X 1, X 2, X 3` = the three space coordinates), with
constant `r3 (space4 (X τ)) = ρ₀` and `X τ 3 = 0` (the plane). -/
def IsCircularMotion (M m ρ₀ : ℝ) (X X' X'' : ℝ → Fin 4 → ℝ) : Prop :=
  (∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
      HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) ∧
  (∃ p p' : ℝ → Fin 3 → ℝ,
      (∀ τ i, HasDerivAt (fun s => p s i) (p' τ i) τ) ∧
      (∀ τ,
        0 < m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4 ∧
        X' τ 0 = H_ray3 M m (space4 (X τ)) (p τ) / (m * N (M / r3 (space4 (X τ))) ^ 2) ∧
        (∀ i : Fin 3, X' τ i.succ = dH_ray3_dp M m (space4 (X τ)) (p τ) i * X' τ 0) ∧
        (∀ i : Fin 3, p' τ i = -dH_ray3_dx M m (space4 (X τ)) (p τ) i * X' τ 0))) ∧
  (∀ τ, r3 (space4 (X τ)) = ρ₀) ∧ (∀ τ, X τ 3 = 0)

/-- Hamilton's equations (with `α = m`) give the geodesic equations with unit norm. -/
lemma geodesic_of_circular {M m ρ₀ : ℝ} (hM : 0 < M) (hρ₀ : M / 2 < ρ₀) (hm : 0 < m)
    {X X' X'' : ℝ → Fin 4 → ℝ} (h : IsCircularMotion M m ρ₀ X X' X'') :
    (∀ τ κ, geodesicEq4 M X X' X'' τ κ) ∧ (∀ τ, metricNorm4 M (X τ) (X' τ) = -1) ∧
      0 < X' 0 0 := by
  obtain ⟨hder, hH, hrad, _⟩ := h
  have hMr : ∀ τ, M < 2 * r3 (space4 (X τ)) := fun τ => by rw [hrad τ]; linarith
  obtain ⟨hgeo, hpos, hn0⟩ := (hamilton_ray3_iff_geodesic4 hM.le hm X X' X'' hMr hder).1 hH
  refine ⟨hgeo, fun τ => ?_, hpos⟩
  have hcons := geodesic4_conserved hM.le X X' X'' hMr hder hgeo τ
  rw [hcons.2.2.2.1, hn0, div_self hm.ne']
  norm_num

/-- **Circular motions exist exactly for `R > 3M`; a circle in the actual motion forces
`V_iso'(ρ₀) = 0`; hence `L² = M R²/(R - 3M)`; and the circle is a local minimum of `V_iso`
(stable in the effective potential) exactly for `R > 6M`.** For `M > 0`, `ρ₀ > M/2`, `m > 0`,
`R = arealR M ρ₀ = ρ₀ ψ(M/ρ₀)²`. -/
theorem circle_in_the_motion_iff (M ρ₀ m : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀) (hm : 0 < m) :
    ((∃ X X' X'' : ℝ → Fin 4 → ℝ, IsCircularMotion M m ρ₀ X X' X'') ↔
      3 * M < arealR M ρ₀) ∧
    (∀ X X' X'' : ℝ → Fin 4 → ℝ, IsCircularMotion M m ρ₀ X X' X'' →
      (∀ τ, angMom4 M (X τ) (X' τ) 0 1 = angMom4 M (X 0) (X' 0) 0 1) ∧
      deriv (V_iso M (angMom4 M (X 0) (X' 0) 0 1)) ρ₀ = 0 ∧
      3 * M < arealR M ρ₀ ∧
      angMom4 M (X 0) (X' 0) 0 1 ^ 2 = M * arealR M ρ₀ ^ 2 / (arealR M ρ₀ - 3 * M) ∧
      (IsLocalMin (V_iso M (angMom4 M (X 0) (X' 0) 0 1)) ρ₀ ↔ 6 * M < arealR M ρ₀) ∧
      (0 < deriv (deriv (V_iso M (angMom4 M (X 0) (X' 0) 0 1))) ρ₀ ↔ 6 * M < arealR M ρ₀)) := by
  have hρpos : 0 < ρ₀ := by linarith
  -- forward: any circular motion
  have fwd : ∀ X X' X'' : ℝ → Fin 4 → ℝ, IsCircularMotion M m ρ₀ X X' X'' →
      (∀ τ, angMom4 M (X τ) (X' τ) 0 1 = angMom4 M (X 0) (X' 0) 0 1) ∧
      deriv (V_iso M (angMom4 M (X 0) (X' 0) 0 1)) ρ₀ = 0 := by
    intro X X' X'' h
    obtain ⟨hgeo, hnorm, _⟩ := geodesic_of_circular hM hρ₀ hm h
    obtain ⟨hder, _, hrad, hplane⟩ := h
    have hMr : ∀ τ, M < 2 * r3 (space4 (X τ)) := fun τ => by rw [hrad τ]; linarith
    refine ⟨fun τ => ?_, ?_⟩
    · exact (geodesic4_conserved hM.le X X' X'' hMr hder hgeo τ).2.2.2.2 0 1 |>.2
    · exact circle_forces_V_deriv_zero hM hρ₀ X X' X'' hder hgeo hnorm hrad hplane 0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨X, X', X'', h⟩
    have := (fwd X X' X'' h).2
    exact ((V_iso_circular_iff_all M _ ρ₀ hM hρ₀).1 this).1
  · intro hR3
    set R := arealR M ρ₀ with hR
    obtain ⟨hρ', hRe, X, X', X'', hder, hgeo, hnorm, hrad, hplane, hpos, _⟩ :=
      exists_circular_motion M R hM hR3
    have hρeq : isoRho M R = ρ₀ := by
      rcases lt_trichotomy (isoRho M R) ρ₀ with hlt | heq | hgt
      · have := arealR_strictMono hM.le hρ' hlt
        rw [hRe] at this; exact absurd this (lt_irrefl _)
      · exact heq
      · have := arealR_strictMono hM.le hρ₀ hgt
        rw [hRe] at this; exact absurd this (lt_irrefl _)
    rw [hρeq] at hrad
    refine ⟨X, X', X'', hder, ?_, hrad, hplane⟩
    have hMr : ∀ τ, M < 2 * r3 (space4 (X τ)) := fun τ => by rw [hrad τ]; linarith
    exact (hamilton_ray3_iff_geodesic4 hM.le hm X X' X'' hMr hder).2
      ⟨hgeo, hpos, by rw [hnorm 0, div_self hm.ne']; norm_num⟩
  · intro X X' X'' h
    obtain ⟨hcons, hV⟩ := fwd X X' X'' h
    set L := angMom4 M (X 0) (X' 0) 0 1 with hL
    obtain ⟨hR3, hL2⟩ := (V_iso_circular_iff_all M L ρ₀ hM hρ₀).1 hV
    have hmin := (V_iso_localMin_iff M L ρ₀ hM hρ₀ hV).2.2.2
    have hstab := (V_iso_stable_iff M L ρ₀ hM hρ₀ hV).1
    exact ⟨hcons, hV, hR3, hL2, hmin, hstab⟩


end

end Mixed.Gravity.CircularOrbitsFromTheMotion

#print axioms Mixed.Gravity.CircularOrbitsFromTheMotion.circle_in_the_motion_iff
