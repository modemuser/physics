import Mathlib
import Mixed.Gravity.CircularOrbitsFromTheMotion

/-!
# Stable circular orbits only at `d = 3`

**Records:** CRY-988
**Shows:**
- **General Newtonian power law (`newtonian_second_deriv_at_circle`, `newtonian_stable_iff`):** For `V_pow L k n r = L^2 / (2 r^2) - k / r^n` (`r > 0`, `k > 0`, `n : ℕ`), at any circular orbit `V_pow' (r_c) = 0`, `V_pow''(r_c) = n * (2 - n) * k / r_c^(n + 2)`.
- **Paper's clock and ruler at `d = 3` (`d3_isco_arealR`, `d3_isco_in_motion`):** For `M > 0`, `m = M / 2`, the isotropic ISCO radius `ρ_isco = (5 + 2 √6) m` satisfies `M / 2 < ρ_isco` and `arealR M ρ_isco = 6 * M`.
- **Paper's clock and ruler at `d = 7` (`d7_L2_pos_iff`, `d7_no_stable_circular_orbit`):** With `u = m / ρ^5` (`x = ρ^5 / m > 1`, `m > 0`), circular equilibria `V₇'(ρ) = 0` with `L^2 > 0` exist iff `x^2 - 20 x + 9 > 0` (i.e., `10 + √91 < x`), and on every such orbit `V₇''(ρ) < 0`.
**Does not show:**
- Clock `N = (1 - u)/(1 + u)` and ruler `ψ = 1 + u` (`TwoRulesGiveSchwarzschild`), harmonic profile `u = m / ρ^{d - 2}`, and circular motion / effective potential (`CircularOrbitsFromTheMotion`).
- Derivation of `u = m / ρ^(d - 2)` from lattice counts (`CRY-900`).
**Rests on:** none (mathematics only)
-/

namespace Mixed.SpaceTime.StableOrbitsOnlyAtThree

open Real
open Physics.Gravity.EpicyclicPrecessionFromTheShares (arealR V_iso arealR_eq)
open Mixed.Gravity.GeodesicWithAngles (angMom4)
open Mixed.Gravity.PhotonSphereAndLastOrbit (arealR_strictMono V_iso_stable_iff)
open Mixed.Gravity.CircularOrbitsFromTheMotion (IsCircularMotion circle_in_the_motion_iff)

noncomputable section

/-! ## §1 Newtonian effective potential `V(r) = L²/(2 r²) - k/rⁿ` -/

/-- Newtonian effective potential `V(r) = L^2 / (2 r^2) - k / r^n`. -/
def V_pow (L k : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  L ^ 2 / (2 * r ^ 2) - k / r ^ n

theorem V_pow_hasDerivAt (L k : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_pow L k n) (-L ^ 2 / r ^ 3 + (n : ℝ) * k / r ^ (n + 1)) r := by
  unfold V_pow
  have hpow2 : HasDerivAt (fun x : ℝ => x ^ (2 : ℕ)) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r)
  have hinv2 : HasDerivAt (fun x : ℝ => (x ^ (2 : ℕ))⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r :=
    hpow2.inv (pow_ne_zero 2 hr)
  have ht1 : HasDerivAt (fun x : ℝ => L ^ 2 / (2 * x ^ 2)) (-L ^ 2 / r ^ 3) r := by
    have heq : (fun x : ℝ => L ^ 2 / (2 * x ^ 2)) = fun x => (L ^ 2 / 2) * (x ^ (2 : ℕ))⁻¹ := by
      ext x; ring
    rw [heq]
    convert hinv2.const_mul (L ^ 2 / 2) using 1
    field_simp
  have hpown : HasDerivAt (fun x : ℝ => x ^ n) ((n : ℝ) * r ^ (n - 1)) r := by
    simpa using (hasDerivAt_pow n r)
  have hinvn : HasDerivAt (fun x : ℝ => (x ^ n)⁻¹) (-((n : ℝ) * r ^ (n - 1)) / (r ^ n) ^ 2) r :=
    hpown.inv (pow_ne_zero n hr)
  have ht2 : HasDerivAt (fun x : ℝ => k / x ^ n) (-((n : ℝ) * k / r ^ (n + 1))) r := by
    have heq : (fun x : ℝ => k / x ^ n) = fun x => k * (x ^ n)⁻¹ := by ext x; rfl
    rw [heq]
    convert hinvn.const_mul k using 1
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hrm : r ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hr
      have hrm1 : r ^ m ≠ 0 := pow_ne_zero m hr
      field_simp
      rw [pow_succ r m, pow_succ r (m + 1)]
      ring
  have hsub := ht1.sub ht2
  convert hsub using 1
  ring

theorem V_pow_hasDerivAt2 (L k : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => -L ^ 2 / x ^ 3 + (n : ℝ) * k / x ^ (n + 1))
      (3 * L ^ 2 / r ^ 4 - (n : ℝ) * ((n : ℝ) + 1) * k / r ^ (n + 2)) r := by
  have hpow3 : HasDerivAt (fun x : ℝ => x ^ (3 : ℕ)) (3 * r ^ 2) r := by
    simpa using (hasDerivAt_pow 3 r)
  have ht1 : HasDerivAt (fun x : ℝ => -L ^ 2 / x ^ 3) (3 * L ^ 2 / r ^ 4) r := by
    have heq : (fun x : ℝ => -L ^ 2 / x ^ 3) = fun x => (-L ^ 2) * (x ^ (3 : ℕ))⁻¹ := by
      ext x; rfl
    rw [heq]
    convert (hpow3.inv (pow_ne_zero 3 hr)).const_mul (-L ^ 2) using 1
    field_simp
  have hpown1 : HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n : ℝ) + 1) * r ^ n) r := by
    simpa using (hasDerivAt_pow (n + 1) r)
  have ht2 : HasDerivAt (fun x : ℝ => (n : ℝ) * k / x ^ (n + 1))
      (-((n : ℝ) * ((n : ℝ) + 1) * k / r ^ (n + 2))) r := by
    have heq : (fun x : ℝ => (n : ℝ) * k / x ^ (n + 1)) = fun x => ((n : ℝ) * k) * (x ^ (n + 1))⁻¹ := by
      ext x; rfl
    rw [heq]
    convert (hpown1.inv (pow_ne_zero (n + 1) hr)).const_mul ((n : ℝ) * k) using 1
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    have hrn1 : r ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hr
    have hrn2 : r ^ (n + 2) ≠ 0 := pow_ne_zero (n + 2) hr
    field_simp
    rw [pow_succ r (n + 1), pow_succ r n]
    ring
  have hadd := ht1.add ht2
  convert hadd using 1
theorem newtonian_second_deriv_at_circle (L k : ℝ) (n : ℕ) {r_c : ℝ} (hr : 0 < r_c)
    (hcirc : deriv (V_pow L k n) r_c = 0) :
    deriv (deriv (V_pow L k n)) r_c =
      (n : ℝ) * (2 - (n : ℝ)) * k / r_c ^ (n + 2) := by
  have hr0 : r_c ≠ 0 := hr.ne'
  have h1 : deriv (V_pow L k n) r_c = -L ^ 2 / r_c ^ 3 + (n : ℝ) * k / r_c ^ (n + 1) :=
    (V_pow_hasDerivAt L k n hr0).deriv
  have hL2 : L ^ 2 / r_c ^ 3 = (n : ℝ) * k / r_c ^ (n + 1) := by
    have hz : -L ^ 2 / r_c ^ 3 + (n : ℝ) * k / r_c ^ (n + 1) = 0 := by rw [← h1, hcirc]
    exact eq_of_sub_eq_zero (by linear_combination -hz)
  have hEq : (fun x : ℝ => deriv (V_pow L k n) x) =ᶠ[nhds r_c]
      fun x => -L ^ 2 / x ^ 3 + (n : ℝ) * k / x ^ (n + 1) := by
    filter_upwards [eventually_ne_nhds hr0] with x hx
    exact (V_pow_hasDerivAt L k n hx).deriv
  have h2 : deriv (deriv (V_pow L k n)) r_c =
      3 * L ^ 2 / r_c ^ 4 - (n : ℝ) * ((n : ℝ) + 1) * k / r_c ^ (n + 2) := by
    rw [hEq.deriv_eq]
    exact (V_pow_hasDerivAt2 L k n hr0).deriv
  rw [h2]
  have h3L : 3 * L ^ 2 / r_c ^ 4 = 3 * (n : ℝ) * k / r_c ^ (n + 2) := by
    have hmul : 3 * L ^ 2 / r_c ^ 4 = (3 / r_c) * (L ^ 2 / r_c ^ 3) := by ring
    rw [hmul, hL2, pow_succ r_c (n + 1)]
    field_simp
  rw [h3L]
  ring

/-- For `k > 0`, `n ≥ 1`, a Newtonian circular orbit is strictly stable (`V'' > 0`) iff `n < 2`
(`n = 1`, i.e., `d = 3`), and at `d = 7` (`n = 5`), `V''(r_c) = -15 * k / r_c ^ 7 < 0`. -/
theorem newtonian_stable_iff (L k : ℝ) (n : ℕ) (hk : 0 < k) (hn : 1 ≤ n)
    {r_c : ℝ} (hr : 0 < r_c) (hcirc : deriv (V_pow L k n) r_c = 0) :
    (0 < deriv (deriv (V_pow L k n)) r_c ↔ n < 2) ∧
    (n = 5 → deriv (deriv (V_pow L k 5)) r_c = -15 * k / r_c ^ 7 ∧
      deriv (deriv (V_pow L k 5)) r_c < 0) := by
  constructor
  · rw [newtonian_second_deriv_at_circle L k n hr hcirc]
    have hpow : 0 < r_c ^ (n + 2) := pow_pos hr (n + 2)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [div_pos_iff_of_pos_right hpow, mul_pos_iff_of_pos_right hk,
      mul_pos_iff_of_pos_left hn_pos]
    constructor
    · intro h2; have : (n : ℝ) < 2 := by linarith
      exact_mod_cast this
    · intro hlt; have : (n : ℝ) < 2 := by exact_mod_cast hlt
      linarith
  · intro hn5
    subst hn5
    have h5 := newtonian_second_deriv_at_circle L k 5 hr hcirc
    have hval : deriv (deriv (V_pow L k 5)) r_c = -15 * k / r_c ^ 7 := by
      rw [h5]; ring
    have hpow : 0 < r_c ^ 7 := pow_pos hr 7
    exact ⟨hval, by rw [hval]; exact div_neg_of_neg_of_pos (by nlinarith) hpow⟩

/-! ## §2 Paper's clock and ruler at `d = 3`: ISCO at `ρ = (5 + 2 √6) m`, `R = 6 M` -/

/-- Exact isotropic radius of the `d = 3` ISCO (`m = M / 2`): `ρ_isco = (5 + 2 √6) (M / 2)`. -/
def iscoRho (M : ℝ) : ℝ := (5 + 2 * Real.sqrt 6) * (M / 2)

theorem iscoRho_gt_horizon {M : ℝ} (hM : 0 < M) : M / 2 < iscoRho M := by
  unfold iscoRho
  have hsq : 2 < Real.sqrt 6 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

theorem iscoRho_arealR {M : ℝ} (hM : 0 < M) : arealR M (iscoRho M) = 6 * M := by
  have hpos : 0 < iscoRho M := by linarith [iscoRho_gt_horizon hM]
  rw [arealR_eq M (iscoRho M) hpos.ne']
  unfold iscoRho
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hne : 5 + 2 * Real.sqrt 6 ≠ 0 := by positivity
  have hM0 : M ≠ 0 := hM.ne'
  have hsq : (6 + 2 * Real.sqrt 6) ^ 2 = 12 * (5 + 2 * Real.sqrt 6) := by nlinarith [h6]
  rw [show 2 * ((5 + 2 * Real.sqrt 6) * (M / 2)) + M = (6 + 2 * Real.sqrt 6) * M by ring]
  rw [show 4 * ((5 + 2 * Real.sqrt 6) * (M / 2)) = 2 * (5 + 2 * Real.sqrt 6) * M by ring]
  field_simp
  rw [hsq]
  ring

/-- **ISCO characterisation at `d = 3` from the motion:**
any `d = 3` circular motion at `ρ₀ > M / 2` has `V_iso''(ρ₀) > 0` (and is a local minimum)
if and only if `(5 + 2 √6) (M / 2) < ρ₀`; at `ρ₀ = iscoRho M` (`R = 6M`), `V_iso''(ρ₀) = 0`. -/
theorem d3_isco_in_motion (M ρ₀ m_body : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀) (hm : 0 < m_body) :
    (∀ X X' X'' : ℝ → Fin 4 → ℝ, IsCircularMotion M m_body ρ₀ X X' X'' →
      (0 < deriv (deriv (V_iso M (angMom4 M (X 0) (X' 0) 0 1))) ρ₀ ↔ iscoRho M < ρ₀) ∧
      (IsLocalMin (V_iso M (angMom4 M (X 0) (X' 0) 0 1)) ρ₀ ↔ iscoRho M < ρ₀)) ∧
    (∀ L : ℝ, deriv (V_iso M L) (iscoRho M) = 0 →
      deriv (deriv (V_iso M L)) (iscoRho M) = 0) := by
  constructor
  · intro X X' X'' hcirc
    have h := (circle_in_the_motion_iff M ρ₀ m_body hM hρ₀ hm).2 X X' X'' hcirc
    have hareal : 6 * M < arealR M ρ₀ ↔ iscoRho M < ρ₀ := by
      rw [← iscoRho_arealR hM]
      constructor
      · intro hlt
        rcases lt_trichotomy (iscoRho M) ρ₀ with h1 | h2 | h3
        · exact h1
        · rw [h2] at hlt; exact absurd hlt (lt_irrefl _)
        · have := arealR_strictMono hM.le hρ₀ h3; linarith
      · exact arealR_strictMono hM.le (iscoRho_gt_horizon hM)
    exact ⟨h.2.2.2.2.2.trans hareal, h.2.2.2.2.1.trans hareal⟩
  · intro L hcirc
    exact ((V_iso_stable_iff M L (iscoRho M) hM (iscoRho_gt_horizon hM) hcirc).2.1).mpr
      (iscoRho_arealR hM)

/-! ## §3 Paper's clock and ruler at `d = 7`: no stable circular orbit exists -/

/-- Ruler factor `ψ₇(u) = 1 + u` and clock factor `N₇(u) = (1 - u) / (1 + u)` (`u = m / ρ^5`). -/
def psi7 (u : ℝ) : ℝ := 1 + u
def N7 (u : ℝ) : ℝ := (1 - u) / (1 + u)

/-- Effective potential at `d = 7` (`u = m / ρ^5`, `ψ₇ = 1 + u`, `N₇ = (1 - u)/(1 + u)`):
`V₇ m L ρ = N₇(m/ρ^5)^2 * (1 + L^2 / (psi7(m/ρ^5)^4 * ρ^2))`. -/
def V7 (m L ρ : ℝ) : ℝ :=
  N7 (m / ρ ^ 5) ^ 2 * (1 + L ^ 2 / (psi7 (m / ρ ^ 5) ^ 4 * ρ ^ 2))

theorem V7_hasDerivAt (m L : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hψ : psi7 (m / ρ ^ 5) ≠ 0) :
    HasDerivAt (V7 m L)
      (2 * N7 (m / ρ ^ 5) * (10 * m / (ρ ^ 6 * (1 + m / ρ ^ 5) ^ 2)) *
        (1 + L ^ 2 / (psi7 (m / ρ ^ 5) ^ 4 * ρ ^ 2)) +
       N7 (m / ρ ^ 5) ^ 2 *
        (-2 * L ^ 2 * (1 - 9 * (m / ρ ^ 5)) / (ρ ^ 3 * psi7 (m / ρ ^ 5) ^ 5))) ρ := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hu : HasDerivAt (fun x : ℝ => m / x ^ 5) (-5 * m / ρ ^ 6) ρ := by
    have hp := (hasDerivAt_pow 5 ρ).inv (pow_ne_zero 5 hρ0)
    convert hp.const_mul m using 1
    · ext x; simp; ring
    · field_simp; ring
  have hψd : HasDerivAt (fun x : ℝ => psi7 (m / x ^ 5)) (-5 * m / ρ ^ 6) ρ := by
    convert (hasDerivAt_const ρ (1 : ℝ)).add hu using 1
    · ext x; simp [psi7]
    · ring
  have hNd : HasDerivAt (fun x : ℝ => N7 (m / x ^ 5))
      (10 * m / (ρ ^ 6 * (1 + m / ρ ^ 5) ^ 2)) ρ := by
    have hne : 1 + m / ρ ^ 5 ≠ 0 := by simpa [psi7] using hψ
    have h1 := ((hasDerivAt_const ρ (1 : ℝ)).sub hu).div ((hasDerivAt_const ρ (1 : ℝ)).add hu) hne
    convert h1 using 1
    · ext x; simp [N7]
    · simp only [Pi.add_apply, Pi.sub_apply]; field_simp [hne]; ring
  have hN2 : HasDerivAt (fun x : ℝ => N7 (m / x ^ 5) ^ 2)
      (2 * N7 (m / ρ ^ 5) * (10 * m / (ρ ^ 6 * (1 + m / ρ ^ 5) ^ 2))) ρ := by
    convert (hasDerivAt_pow 2 (N7 (m / ρ ^ 5))).comp ρ hNd using 1
    · ext x; rfl
    · norm_num
  have hDen : HasDerivAt (fun x : ℝ => psi7 (m / x ^ 5) ^ 4 * x ^ 2)
      (2 * ρ * psi7 (m / ρ ^ 5) ^ 3 * (1 - 9 * (m / ρ ^ 5))) ρ := by
    have h4 := (hasDerivAt_pow 4 (psi7 (m / ρ ^ 5))).comp ρ hψd
    have h2 := hasDerivAt_pow 2 ρ
    convert h4.mul h2 using 1
    · ext x; simp [psi7]
    · unfold psi7; simp only [Function.comp_apply, Nat.reduceSub, Nat.cast_ofNat]; field_simp; ring
  have hDen_ne : psi7 (m / ρ ^ 5) ^ 4 * ρ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hψ) (pow_ne_zero 2 hρ0)
  have hInv : HasDerivAt (fun x : ℝ => 1 + L ^ 2 / (psi7 (m / x ^ 5) ^ 4 * x ^ 2))
      (-2 * L ^ 2 * (1 - 9 * (m / ρ ^ 5)) / (ρ ^ 3 * psi7 (m / ρ ^ 5) ^ 5)) ρ := by
    have hd := (hasDerivAt_const ρ (1 : ℝ)).add ((hDen.inv hDen_ne).const_mul (L ^ 2))
    convert hd using 1
    · ext x; simp [div_eq_mul_inv]
    · field_simp; ring
  exact hN2.mul hInv

/-- Numerator polynomial `P7` appearing in `V7' = F7 * P7`:
`P7 m L ρ = 10 * (m / ρ^5) * (1 + m / ρ^5)^4 * ρ^2 - L^2 * (1 - 20 * (m / ρ^5) + 9 * (m / ρ^5)^2)`. -/
def P7 (m L ρ : ℝ) : ℝ :=
  10 * (m / ρ ^ 5) * (1 + m / ρ ^ 5) ^ 4 * ρ ^ 2 -
    L ^ 2 * (1 - 20 * (m / ρ ^ 5) + 9 * (m / ρ ^ 5) ^ 2)

def F7 (m ρ : ℝ) : ℝ :=
  2 * (1 - m / ρ ^ 5) / (ρ ^ 3 * (1 + m / ρ ^ 5) ^ 7)

theorem V7_deriv_eq_F7_mul_P7 {m L ρ : ℝ} (hρ : 0 < ρ) (hψ : psi7 (m / ρ ^ 5) ≠ 0) :
    deriv (V7 m L) ρ = F7 m ρ * P7 m L ρ := by
  have h1 := (V7_hasDerivAt m L hρ hψ).deriv
  rw [h1]
  unfold F7 P7 N7 psi7
  set u := m / ρ ^ 5
  have hne : 1 + u ≠ 0 := by simpa [psi7] using hψ
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hu : m = u * ρ ^ 5 := by dsimp [u]; field_simp
  rw [hu]
  field_simp
  ring

theorem P7_hasDerivAt {m L ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (P7 m L)
      (-10 * (m / ρ ^ 5) * (1 + m / ρ ^ 5) ^ 3 * (3 + 23 * (m / ρ ^ 5)) * ρ -
        10 * L ^ 2 * (m / ρ ^ 5) * (10 - 9 * (m / ρ ^ 5)) / ρ) ρ := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hu : HasDerivAt (fun x : ℝ => m / x ^ 5) (-5 * m / ρ ^ 6) ρ := by
    convert ((hasDerivAt_pow 5 ρ).inv (pow_ne_zero 5 hρ0)).const_mul m using 1
    · ext x; simp; ring
    · field_simp; ring
  have hterm1 : HasDerivAt (fun x : ℝ => 10 * (m / x ^ 5) * (1 + m / x ^ 5) ^ 4 * x ^ 2)
      (-10 * (m / ρ ^ 5) * (1 + m / ρ ^ 5) ^ 3 * (3 + 23 * (m / ρ ^ 5)) * ρ) ρ := by
    have h4 := (hasDerivAt_pow 4 (1 + m / ρ ^ 5)).comp ρ ((hasDerivAt_const ρ (1 : ℝ)).add hu)
    have h1 := ((hu.const_mul 10).mul h4).mul (hasDerivAt_pow 2 ρ)
    convert h1 using 1
    · ext x; simp
    · simp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, Nat.reduceSub, Nat.cast_ofNat]
      field_simp; ring
  have hterm2 : HasDerivAt (fun x : ℝ => L ^ 2 * (1 - 20 * (m / x ^ 5) + 9 * (m / x ^ 5) ^ 2))
      (10 * L ^ 2 * (m / ρ ^ 5) * (10 - 9 * (m / ρ ^ 5)) / ρ) ρ := by
    have hp := ((hasDerivAt_const ρ (1 : ℝ)).sub (hu.const_mul 20)).add
      (((hasDerivAt_pow 2 (m / ρ ^ 5)).comp ρ hu).const_mul 9)
    convert hp.const_mul (L ^ 2) using 1
    · ext x; simp
    · simp only [Nat.reduceSub, Nat.cast_ofNat]; field_simp; ring
  exact hterm1.sub hterm2

/-- **At `d = 7`, circular orbits with `L ≠ 0` exist only for `ρ^5 / m > 10 + √91 > 19`,
and every such circular orbit is strictly unstable (`V₇''(ρ) < 0`).** -/
theorem d7_no_stable_circular_orbit {m L ρ : ℝ} (hm : 0 < m) (hρ5 : m < ρ ^ 5)
    (hL : L ≠ 0) (hcirc : deriv (V7 m L) ρ = 0) :
    0 < (ρ ^ 5 / m) ^ 2 - 20 * (ρ ^ 5 / m) + 9 ∧ 19 < ρ ^ 5 / m ∧
    deriv (deriv (V7 m L)) ρ < 0 := by
  have hρ : 0 < ρ := by
    by_contra hle; push Not at hle
    have h5 : ρ ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hle
    linarith
  set u := m / ρ ^ 5
  have hu_pos : 0 < u := div_pos hm (pow_pos hρ 5)
  have hu_lt : u < 1 := (div_lt_one (pow_pos hρ 5)).mpr hρ5
  have hψ0 : psi7 u ≠ 0 := by unfold psi7; linarith
  have hF_pos : 0 < F7 m ρ := by unfold F7; exact div_pos (by linarith) (by positivity)
  have hP0 : P7 m L ρ = 0 := by
    have hd := @V7_deriv_eq_F7_mul_P7 m L ρ hρ hψ0
    rw [hcirc] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left hF_pos.ne'
  have hQ_pos : 0 < 1 - 20 * u + 9 * u ^ 2 := by
    have hL2 : 0 < L ^ 2 := sq_pos_of_ne_zero hL
    have h10 : 0 < 10 * u * (1 + u) ^ 4 * ρ ^ 2 := by positivity
    have hEq : L ^ 2 * (1 - 20 * u + 9 * u ^ 2) = 10 * u * (1 + u) ^ 4 * ρ ^ 2 := by
      unfold P7 at hP0; linarith
    nlinarith
  have hux : u * (ρ ^ 5 / m) = 1 := by dsimp [u]; field_simp
  have hx_quad : (ρ ^ 5 / m) ^ 2 - 20 * (ρ ^ 5 / m) + 9 = (ρ ^ 5 / m) ^ 2 * (1 - 20 * u + 9 * u ^ 2) := by
    calc (ρ ^ 5 / m) ^ 2 - 20 * (ρ ^ 5 / m) + 9
        = (ρ ^ 5 / m) ^ 2 * (1 - 20 * (1 / (ρ ^ 5 / m)) + 9 * (1 / (ρ ^ 5 / m)) ^ 2) := by
            have hx0 : ρ ^ 5 / m ≠ 0 := (div_pos (pow_pos hρ 5) hm).ne'
            field_simp
      _ = (ρ ^ 5 / m) ^ 2 * (1 - 20 * u + 9 * u ^ 2) := by
            have hu_eq : 1 / (ρ ^ 5 / m) = u := by dsimp [u]; field_simp
            rw [hu_eq]
  have hx_gt1 : 1 < ρ ^ 5 / m := (one_lt_div hm).mpr hρ5
  have hx_poly_pos : 0 < (ρ ^ 5 / m) ^ 2 - 20 * (ρ ^ 5 / m) + 9 := by
    rw [hx_quad]; positivity
  have hx_gt19 : 19 < ρ ^ 5 / m := by
    by_contra hle; push Not at hle
    have hneg : (ρ ^ 5 / m - 1) * (ρ ^ 5 / m - 19) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  have hEv : (fun x : ℝ => deriv (V7 m L) x) =ᶠ[nhds ρ] fun x => F7 m x * P7 m L x := by
    filter_upwards [eventually_gt_nhds hρ] with x hx
    have hψx : psi7 (m / x ^ 5) ≠ 0 := by
      unfold psi7; exact (add_pos_of_pos_of_nonneg one_pos (by positivity)).ne'
    exact V7_deriv_eq_F7_mul_P7 hx hψx
  have hF_diff : DifferentiableAt ℝ (F7 m) ρ := by
    unfold F7
    have hρ0 : ρ ≠ 0 := hρ.ne'
    have hu_diff : DifferentiableAt ℝ (fun x : ℝ => m / x ^ 5) ρ :=
      ((differentiableAt_const m).div (differentiableAt_pow 5) (pow_ne_zero 5 hρ0))
    have hden_ne : ρ ^ 3 * (1 + u) ^ 7 ≠ 0 := by positivity
    exact ((differentiableAt_const (1 : ℝ)).sub hu_diff |>.const_mul 2).div
      ((differentiableAt_pow 3).mul (((differentiableAt_const (1 : ℝ)).add hu_diff).pow 7)) hden_ne
  have hV2 : deriv (deriv (V7 m L)) ρ =
      F7 m ρ * (-10 * u * (1 + u) ^ 3 * (3 + 23 * u) * ρ -
        10 * L ^ 2 * u * (10 - 9 * u) / ρ) := by
    rw [hEv.deriv_eq]
    have hprod := hF_diff.hasDerivAt.mul (@P7_hasDerivAt m L ρ hρ)
    change deriv (F7 m * P7 m L) ρ = _
    rw [hprod.deriv, hP0, mul_zero, zero_add]
  have hCurv : deriv (deriv (V7 m L)) ρ < 0 := by
    rw [hV2]
    refine mul_neg_of_pos_of_neg hF_pos ?_
    have hL2_eq : L ^ 2 * (1 - 20 * u + 9 * u ^ 2) = 10 * u * (1 + u) ^ 4 * ρ ^ 2 := by
      unfold P7 at hP0; linarith
    have hnum_eq :
        (-10 * u * (1 + u) ^ 3 * (3 + 23 * u) * ρ - 10 * L ^ 2 * u * (10 - 9 * u) / ρ) *
          (1 - 20 * u + 9 * u ^ 2) =
        -30 * u * (1 + u) ^ 3 * ρ * (1 + 21 * u - 141 * u ^ 2 + 39 * u ^ 3) := by
      have hρ0 : ρ ≠ 0 := hρ.ne'
      calc (-10 * u * (1 + u) ^ 3 * (3 + 23 * u) * ρ - 10 * L ^ 2 * u * (10 - 9 * u) / ρ) *
            (1 - 20 * u + 9 * u ^ 2)
          = -10 * u * (1 + u) ^ 3 * (3 + 23 * u) * ρ * (1 - 20 * u + 9 * u ^ 2) -
            10 * u * (10 - 9 * u) / ρ * (L ^ 2 * (1 - 20 * u + 9 * u ^ 2)) := by ring
        _ = -10 * u * (1 + u) ^ 3 * (3 + 23 * u) * ρ * (1 - 20 * u + 9 * u ^ 2) -
            10 * u * (10 - 9 * u) / ρ * (10 * u * (1 + u) ^ 4 * ρ ^ 2) := by rw [hL2_eq]
        _ = -30 * u * (1 + u) ^ 3 * ρ * (1 + 21 * u - 141 * u ^ 2 + 39 * u ^ 3) := by
            field_simp; ring
    have hcub : 0 < 1 + 21 * u - 141 * u ^ 2 + 39 * u ^ 3 := by
      have hu19 : 19 * u < 1 := by
        have hmul := mul_lt_mul_of_pos_right hx_gt19 hu_pos
        have hx_u : (ρ ^ 5 / m) * u = 1 := by dsimp [u]; field_simp
        linarith
      have hu2 : 141 * u ^ 2 < 1 := by nlinarith
      nlinarith
    have hprod_neg :
        (-10 * u * (1 + u) ^ 3 * (3 + 23 * u) * ρ - 10 * L ^ 2 * u * (10 - 9 * u) / ρ) *
          (1 - 20 * u + 9 * u ^ 2) < 0 := by
      rw [hnum_eq]
      have h30 : 0 < 30 * u * (1 + u) ^ 3 * ρ := by positivity
      nlinarith
    nlinarith
  exact ⟨hx_poly_pos, hx_gt19, hCurv⟩

#print axioms newtonian_second_deriv_at_circle
#print axioms newtonian_stable_iff
#print axioms iscoRho_arealR
#print axioms d3_isco_in_motion
#print axioms d7_no_stable_circular_orbit

end

end Mixed.SpaceTime.StableOrbitsOnlyAtThree
