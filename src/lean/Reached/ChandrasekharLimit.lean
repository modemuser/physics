import Mathlib
import Reached.DegeneracyPressure
import Reached.NewtonAndRedshift
import Reached.SpecialRelativity

/-!
# The Chandrasekhar Limit

**Records:** CRY-140, CRY-445
**Shows:**
- Composes `DegeneracyPressure` (`E_NR_gas`, `E_UR_gas`, `K_NR_coeff`, `K_UR_coeff`, `g_s = 2`) on a sphere of volume `V_sphere R = (4 / 3) * pi * R ^ 3` with `Newton And Redshift` (`Phi_N`, `g_N`) radial shell integration `alpha_G = 3 / 5` (`-(3 / 5) * G * M ^ 2 / R`).
- Proves exact non-relativistic `5 / 3` equilibrium stabilization: unique strict global minimum at `R_eq_NR = 2 * A_NR / (B_G * N ^ (1 / 3))` (`HasDerivAt` first & second derivatives, exact square completion, mass-radius law `N * R_eq ^ 3 = const`).
- Proves exact ultra-relativistic `4 / 3` Chandrasekhar instability: critical particle number `N_Ch = (A_UR / B_G) ^ (3 / 2)` and critical mass `M_Ch = mu_e * m_B * N_Ch` (with uniform sphere coefficient `(15 / 16) * sqrt(5 * pi)`), separating stable pressure-dominated regime (`N < N_Ch`), neutral marginal equilibrium.
- Uses Newtonian self-gravity with uniform-sphere / polytropic parameter `alpha_G` rather than solving the Lane-Emden `n = 3` numerical root or general-relativistic TOV equations; constants `(G, m_e, m_B, mu_e, c)` are symbolic (`hbar = 1`), and post-collapse dynamics remain open.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/ChandrasekharLimit] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the.
**Rests on:** none (mathematics only)
-/

namespace Reached.ChandrasekharLimit

open Matrix BigOperators Filter Topology MeasureTheory Set intervalIntegral
open scoped Topology
open Reached.PlancksLaw
open Reached.DegeneracyPressure
open Reached.NewtonAndRedshift
open Reached.SpecialRelativity

/-! ## §1 Chandrasekhar Limit (`CRY-140`): Uniform-Sphere Gravity, NR `5/3` Equilibrium, and UR `4/3` Collapse -/

/-- Spherical star volume `V(R) = (4 / 3) * pi * R ^ 3`. -/
noncomputable def V_sphere (R : ℝ) : ℝ :=
  (4 / 3 : ℝ) * Real.pi * R ^ 3

/-- Newtonian gravitational self-energy `E_grav(R) = -alpha_G * G * M ^ 2 / R`. -/
noncomputable def E_grav_star (αG G M R : ℝ) : ℝ :=
  -αG * G * M ^ 2 / R

/-- Non-relativistic Fermi polytropic prefactor `A_NR = K_NR(2, m_e) / ((4 / 3) * pi) ^ (2 / 3)`. -/
noncomputable def A_NR_star (m_e : ℝ) : ℝ :=
  K_NR_coeff 2 m_e / ((4 / 3 : ℝ) * Real.pi) ^ (2 / 3 : ℝ)

/-- Ultra-relativistic Fermi polytropic prefactor `A_UR = K_UR(2, c) / ((4 / 3) * pi) ^ (1 / 3)`. -/
noncomputable def A_UR_star (c : ℝ) : ℝ :=
  K_UR_coeff 2 c / ((4 / 3 : ℝ) * Real.pi) ^ (1 / 3 : ℝ)

/-- Gravitational particle-number coupling `B_G = alpha_G * G * (mu_e * m_B) ^ 2`. -/
noncomputable def B_G_star (αG G μ_e m_B : ℝ) : ℝ :=
  αG * G * (μ_e * m_B) ^ 2

/-- Total non-relativistic polytropic star energy `E_tot_NR(N, R) = A_NR * N^(5/3) / R^2 - B_G * N^2 / R`. -/
noncomputable def E_tot_NR (A_NR B_G N R : ℝ) : ℝ :=
  A_NR * N ^ (5 / 3 : ℝ) / R ^ 2 - B_G * N ^ 2 / R

/-- Unique non-relativistic equilibrium radius `R_eq = 2 * A_NR / (B_G * N ^ (1 / 3))`. -/
noncomputable def R_eq_NR (A_NR B_G N : ℝ) : ℝ :=
  2 * A_NR / (B_G * N ^ (1 / 3 : ℝ))

/-- Total ultra-relativistic polytropic star energy `E_tot_UR(N, R) = (A_UR * N^(4/3) - B_G * N^2) / R`. -/
noncomputable def E_tot_UR (A_UR B_G N R : ℝ) : ℝ :=
  (A_UR * N ^ (4 / 3 : ℝ) - B_G * N ^ 2) / R

/-- Exact Chandrasekhar critical particle number `N_Ch = (A_UR / B_G) ^ (3 / 2)`. -/
noncomputable def N_Ch (A_UR B_G : ℝ) : ℝ :=
  (A_UR / B_G) ^ (3 / 2 : ℝ)

/-- Exact Chandrasekhar critical mass `M_Ch = mu_e * m_B * N_Ch`. -/
noncomputable def M_Ch (μ_e m_B A_UR B_G : ℝ) : ℝ :=
  μ_e * m_B * N_Ch A_UR B_G

/-- Exact relativistic Fermi kinetic energy density `(2 / (2 pi^2)) * int_0^kF (E_rel - m_e c^2) k^2 dk`. -/
noncomputable def u_rel_kin (m_e c kF : ℝ) : ℝ :=
  (2 / (2 * Real.pi ^ 2)) * ∫ k in (0 : ℝ)..kF, (E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2

private lemma rpow_one_third_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    x ^ (1 / 3 : ℝ) < y ^ (1 / 3 : ℝ) := by
  have hy : 0 ≤ y := le_trans hx hxy.le
  by_contra hle
  push Not at hle
  have h3 : (y ^ (1 / 3 : ℝ)) ^ 3 ≤ (x ^ (1 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hy _) hle 3
  rw [← Real.rpow_natCast (y ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hy,
    ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx,
    show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h3
  linarith

private lemma rpow_two_thirds_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    x ^ (2 / 3 : ℝ) < y ^ (2 / 3 : ℝ) := by
  have hy : 0 ≤ y := le_trans hx hxy.le
  by_contra hle
  push Not at hle
  have h3 : (y ^ (2 / 3 : ℝ)) ^ 3 ≤ (x ^ (2 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hy _) hle 3
  rw [← Real.rpow_natCast (y ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hy,
    ← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hx,
    show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast] at h3
  nlinarith

private lemma uniform_sphere_shell_integral (G M R : ℝ) (hR : 0 < R) :
    let ρ := M / V_sphere R
    0 < V_sphere R ∧
    (∫ r in (0 : ℝ)..R, -(G * ((4 / 3 : ℝ) * Real.pi * ρ * r ^ 3) * (4 * Real.pi * ρ * r ^ 2)) / r) =
      -(3 / 5 : ℝ) * G * M ^ 2 / R ∧
    (∫ r in (0 : ℝ)..R, Phi_N G ((4 / 3 : ℝ) * Real.pi * ρ * r ^ 3) r * (4 * Real.pi * ρ * r ^ 2)) =
      E_grav_star (3 / 5) G M R ∧
    (∀ r : ℝ, 0 < r →
      -(r * g_N G ((4 / 3 : ℝ) * Real.pi * ρ * r ^ 3) r) =
        Phi_N G ((4 / 3 : ℝ) * Real.pi * ρ * r ^ 3) r) := by
  intro ρ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hV_pos : 0 < V_sphere R := by unfold V_sphere; positivity
  have hfn : (fun r : ℝ => -(G * ((4 / 3 : ℝ) * Real.pi * ρ * r ^ 3) * (4 * Real.pi * ρ * r ^ 2)) / r) =
      fun r : ℝ => (-(16 / 3 : ℝ) * G * Real.pi ^ 2 * ρ ^ 2) * r ^ 4 := by
    funext r
    by_cases hr : r = 0
    · subst hr; simp
    · field_simp [hr]; ring
  have hint : (∫ r in (0 : ℝ)..R, -(G * ((4 / 3 : ℝ) * Real.pi * ρ * r ^ 3) * (4 * Real.pi * ρ * r ^ 2)) / r) =
      -(3 / 5 : ℝ) * G * M ^ 2 / R := by
    rw [hfn, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num), sub_zero]
    dsimp only [ρ]
    unfold V_sphere
    field_simp [hR.ne', hpi.ne']
    ring
  have hphi_eq : (fun r : ℝ => Phi_N G ((4 / 3 : ℝ) * Real.pi * ρ * r ^ 3) r * (4 * Real.pi * ρ * r ^ 2)) =
      fun r : ℝ => -(G * ((4 / 3 : ℝ) * Real.pi * ρ * r ^ 3) * (4 * Real.pi * ρ * r ^ 2)) / r := by
    funext r; unfold Phi_N; ring
  refine ⟨hV_pos, hint, ?_, fun r hr => ?_⟩
  · rw [hphi_eq, hint]; unfold E_grav_star; ring
  · unfold g_N Phi_N; field_simp [hr.ne']

private lemma A_NR_star_eq (m_e : ℝ) (hm : 0 < m_e) :
    0 < A_NR_star m_e ∧
    A_NR_star m_e = (9 / 20 : ℝ) * ((3 * Real.pi ^ 2 / 2) ^ (1 / 3 : ℝ)) / m_e := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hK_pos : 0 < K_NR_coeff 2 m_e := by
    unfold K_NR_coeff
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hA_pos : 0 < A_NR_star m_e := by
    unfold A_NR_star
    exact div_pos hK_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hR_pos : 0 < (9 / 20 : ℝ) * ((3 * Real.pi ^ 2 / 2) ^ (1 / 3 : ℝ)) / m_e := by
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)) hm
  have hpowL : (A_NR_star m_e) ^ 3 = (2187 / 16000 : ℝ) * Real.pi ^ 2 / m_e ^ 3 := by
    unfold A_NR_star K_NR_coeff
    rw [div_pow, mul_pow, ← Real.rpow_natCast ((6 * Real.pi ^ 2 / 2) ^ (5 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (((4 / 3 : ℝ) * Real.pi) ^ (2 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity),
      show (5 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    field_simp [hm.ne', hpi.ne']
    ring
  have hpowR : ((9 / 20 : ℝ) * ((3 * Real.pi ^ 2 / 2) ^ (1 / 3 : ℝ)) / m_e) ^ 3 =
      (2187 / 16000 : ℝ) * Real.pi ^ 2 / m_e ^ 3 := by
    rw [div_pow, mul_pow, ← Real.rpow_natCast ((3 * Real.pi ^ 2 / 2) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity),
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    ring
  have heq : A_NR_star m_e = (9 / 20 : ℝ) * ((3 * Real.pi ^ 2 / 2) ^ (1 / 3 : ℝ)) / m_e := by
    set a := A_NR_star m_e
    set b := (9 / 20 : ℝ) * ((3 * Real.pi ^ 2 / 2) ^ (1 / 3 : ℝ)) / m_e
    have hdiff : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by
      have : (a - b) * (a ^ 2 + a * b + b ^ 2) = a ^ 3 - b ^ 3 := by ring
      rw [this, hpowL, hpowR, sub_self]
    have hpos : 0 < a ^ 2 + a * b + b ^ 2 := by positivity
    nlinarith
  exact ⟨hA_pos, heq⟩

private lemma A_UR_star_eq (c : ℝ) (hc : 0 < c) :
    0 < A_UR_star c ∧
    A_UR_star c = (3 / 4 : ℝ) * ((9 * Real.pi / 4) ^ (1 / 3 : ℝ)) * c := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hK_pos : 0 < K_UR_coeff 2 c := by
    unfold K_UR_coeff
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hA_pos : 0 < A_UR_star c := by
    unfold A_UR_star
    exact div_pos hK_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hR_pos : 0 < (3 / 4 : ℝ) * ((9 * Real.pi / 4) ^ (1 / 3 : ℝ)) * c := by
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)) hc
  have hpowL : (A_UR_star c) ^ 3 = (243 / 256 : ℝ) * Real.pi * c ^ 3 := by
    unfold A_UR_star K_UR_coeff
    rw [div_pow, mul_pow, ← Real.rpow_natCast ((6 * Real.pi ^ 2 / 2) ^ (4 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (((4 / 3 : ℝ) * Real.pi) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity),
      show (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_natCast, Real.rpow_one]
    field_simp [hpi.ne']
    ring
  have hpowR : ((3 / 4 : ℝ) * ((9 * Real.pi / 4) ^ (1 / 3 : ℝ)) * c) ^ 3 =
      (243 / 256 : ℝ) * Real.pi * c ^ 3 := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((9 * Real.pi / 4) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity),
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    ring
  have heq : A_UR_star c = (3 / 4 : ℝ) * ((9 * Real.pi / 4) ^ (1 / 3 : ℝ)) * c := by
    set a := A_UR_star c
    set b := (3 / 4 : ℝ) * ((9 * Real.pi / 4) ^ (1 / 3 : ℝ)) * c
    have hdiff : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by
      have : (a - b) * (a ^ 2 + a * b + b ^ 2) = a ^ 3 - b ^ 3 := by ring
      rw [this, hpowL, hpowR, sub_self]
    have hpos : 0 < a ^ 2 + a * b + b ^ 2 := by positivity
    nlinarith
  exact ⟨hA_pos, heq⟩

private lemma E_NR_sphere_eq (m_e N R : ℝ) (hN : 0 < N) (hR : 0 < R) :
    E_NR_gas 2 m_e N (V_sphere R) = A_NR_star m_e * N ^ (5 / 3 : ℝ) / R ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc43 : 0 < (4 / 3 : ℝ) * Real.pi := by positivity
  have hR3 : 0 < R ^ 3 := pow_pos hR 3
  have hV_pos : 0 < V_sphere R := by unfold V_sphere; positivity
  unfold E_NR_gas u_NR_of_n A_NR_star
  rw [Real.div_rpow hN.le hV_pos.le]
  have hV53 : (V_sphere R) ^ (5 / 3 : ℝ) =
      ((4 / 3 : ℝ) * Real.pi) ^ (2 / 3 : ℝ) * V_sphere R * R ^ 2 := by
    have hmul : (V_sphere R) ^ (5 / 3 : ℝ) =
        ((4 / 3 : ℝ) * Real.pi) ^ (5 / 3 : ℝ) * (R ^ 3) ^ (5 / 3 : ℝ) := by
      unfold V_sphere
      exact Real.mul_rpow hc43.le hR3.le
    have hR5 : (R ^ 3) ^ (5 / 3 : ℝ) = R ^ 5 := by
      rw [← Real.rpow_natCast R 3, ← Real.rpow_mul hR.le,
        show ((3 : ℕ) : ℝ) * (5 / 3 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpi53 : ((4 / 3 : ℝ) * Real.pi) ^ (5 / 3 : ℝ) =
        ((4 / 3 : ℝ) * Real.pi) ^ (2 / 3 : ℝ) * ((4 / 3 : ℝ) * Real.pi) := by
      rw [show (5 / 3 : ℝ) = (2 / 3 : ℝ) + 1 by norm_num, Real.rpow_add hc43, Real.rpow_one]
    rw [hmul, hR5, hpi53]
    unfold V_sphere
    ring
  have hc_ne : ((4 / 3 : ℝ) * Real.pi) ^ (2 / 3 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hc43 _).ne'
  rw [hV53]
  field_simp [hV_pos.ne', hR.ne', hc_ne]

private lemma E_UR_sphere_eq (c N R : ℝ) (hN : 0 < N) (hR : 0 < R) :
    E_UR_gas 2 c N (V_sphere R) = A_UR_star c * N ^ (4 / 3 : ℝ) / R := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc43 : 0 < (4 / 3 : ℝ) * Real.pi := by positivity
  have hR3 : 0 < R ^ 3 := pow_pos hR 3
  have hV_pos : 0 < V_sphere R := by unfold V_sphere; positivity
  unfold E_UR_gas u_UR_of_n A_UR_star
  rw [Real.div_rpow hN.le hV_pos.le]
  have hV43 : (V_sphere R) ^ (4 / 3 : ℝ) =
      ((4 / 3 : ℝ) * Real.pi) ^ (1 / 3 : ℝ) * V_sphere R * R := by
    have hmul : (V_sphere R) ^ (4 / 3 : ℝ) =
        ((4 / 3 : ℝ) * Real.pi) ^ (4 / 3 : ℝ) * (R ^ 3) ^ (4 / 3 : ℝ) := by
      unfold V_sphere
      exact Real.mul_rpow hc43.le hR3.le
    have hR4 : (R ^ 3) ^ (4 / 3 : ℝ) = R ^ 4 := by
      rw [← Real.rpow_natCast R 3, ← Real.rpow_mul hR.le,
        show ((3 : ℕ) : ℝ) * (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpi43 : ((4 / 3 : ℝ) * Real.pi) ^ (4 / 3 : ℝ) =
        ((4 / 3 : ℝ) * Real.pi) ^ (1 / 3 : ℝ) * ((4 / 3 : ℝ) * Real.pi) := by
      have hexp : ((4 / 3 : ℝ) * Real.pi) ^ ((1 / 3 : ℝ) + 1) =
          ((4 / 3 : ℝ) * Real.pi) ^ (1 / 3 : ℝ) * ((4 / 3 : ℝ) * Real.pi) := by
        rw [Real.rpow_add hc43, Real.rpow_one]
      rw [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num] at hexp
      exact hexp
    rw [hmul, hR4, hpi43]
    unfold V_sphere
    ring
  have hc_ne : ((4 / 3 : ℝ) * Real.pi) ^ (1 / 3 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hc43 _).ne'
  rw [hV43]
  field_simp [hV_pos.ne', hR.ne', hc_ne]

private lemma E_tot_NR_derivs_and_min (A_NR B_G N R : ℝ)
    (hA : 0 < A_NR) (hB : 0 < B_G) (hN : 0 < N) (hR : 0 < R) :
    let R_eq := R_eq_NR A_NR B_G N
    0 < R_eq ∧
    HasDerivAt (fun r => E_tot_NR A_NR B_G N r)
      (-2 * A_NR * N ^ (5 / 3 : ℝ) / R ^ 3 + B_G * N ^ 2 / R ^ 2) R ∧
    HasDerivAt (fun r => -2 * A_NR * N ^ (5 / 3 : ℝ) / r ^ 3 + B_G * N ^ 2 / r ^ 2)
      (6 * A_NR * N ^ (5 / 3 : ℝ) / R ^ 4 - 2 * B_G * N ^ 2 / R ^ 3) R ∧
    ((-2 * A_NR * N ^ (5 / 3 : ℝ) / R ^ 3 + B_G * N ^ 2 / R ^ 2 = 0) ↔ R = R_eq) ∧
    0 < 6 * A_NR * N ^ (5 / 3 : ℝ) / R_eq ^ 4 - 2 * B_G * N ^ 2 / R_eq ^ 3 ∧
    E_tot_NR A_NR B_G N R_eq = -(B_G ^ 2 * N ^ (7 / 3 : ℝ)) / (4 * A_NR) ∧
    E_tot_NR A_NR B_G N R - E_tot_NR A_NR B_G N R_eq =
      (B_G * N ^ 2 / (2 * R_eq * R ^ 2)) * (R - R_eq) ^ 2 ∧
    E_tot_NR A_NR B_G N R_eq ≤ E_tot_NR A_NR B_G N R ∧
    (R ≠ R_eq → E_tot_NR A_NR B_G N R_eq < E_tot_NR A_NR B_G N R) ∧
    N * R_eq ^ 3 = (2 * A_NR / B_G) ^ 3 := by
  intro R_eq
  have hN13 : 0 < N ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hN _
  have hN53 : 0 < N ^ (5 / 3 : ℝ) := Real.rpow_pos_of_pos hN _
  have hReq_pos : 0 < R_eq := by
    dsimp only [R_eq]; unfold R_eq_NR
    exact div_pos (mul_pos two_pos hA) (mul_pos hB hN13)
  have hN2_split : N ^ 2 = N ^ (5 / 3 : ℝ) * N ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hN, show (5 / 3 : ℝ) + (1 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hN73_split : N ^ (7 / 3 : ℝ) = N ^ 2 * N ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast N 2, ← Real.rpow_add hN,
      show ((2 : ℕ) : ℝ) + (1 / 3 : ℝ) = (7 / 3 : ℝ) by norm_num]
  have hN53_Req : 2 * A_NR * N ^ (5 / 3 : ℝ) = B_G * N ^ 2 * R_eq := by
    dsimp only [R_eq]
    unfold R_eq_NR
    rw [hN2_split]
    field_simp [hB.ne', hN13.ne']
  have hid : HasDerivAt (fun r : ℝ => r) 1 R := hasDerivAt_id R
  have hd1 : HasDerivAt (fun r => E_tot_NR A_NR B_G N r)
      (-2 * A_NR * N ^ (5 / 3 : ℝ) / R ^ 3 + B_G * N ^ 2 / R ^ 2) R := by
    have ha := (hasDerivAt_const R (A_NR * N ^ (5 / 3 : ℝ))).fun_div
      (hasDerivAt_pow 2 R) (pow_ne_zero 2 hR.ne')
    have hb := (hasDerivAt_const R (B_G * N ^ 2)).fun_div hid hR.ne'
    change HasDerivAt (fun r => A_NR * N ^ (5 / 3 : ℝ) / r ^ 2 - B_G * N ^ 2 / r) _ R
    refine (ha.fun_sub hb).congr_deriv ?_
    field_simp [hR.ne']; ring
  have hd2 : HasDerivAt (fun r => -2 * A_NR * N ^ (5 / 3 : ℝ) / r ^ 3 + B_G * N ^ 2 / r ^ 2)
      (6 * A_NR * N ^ (5 / 3 : ℝ) / R ^ 4 - 2 * B_G * N ^ 2 / R ^ 3) R := by
    have ha := (hasDerivAt_const R (-2 * A_NR * N ^ (5 / 3 : ℝ))).fun_div
      (hasDerivAt_pow 3 R) (pow_ne_zero 3 hR.ne')
    have hb := (hasDerivAt_const R (B_G * N ^ 2)).fun_div
      (hasDerivAt_pow 2 R) (pow_ne_zero 2 hR.ne')
    refine (ha.fun_add hb).congr_deriv ?_
    field_simp [hR.ne']; ring
  have hstat : (-2 * A_NR * N ^ (5 / 3 : ℝ) / R ^ 3 + B_G * N ^ 2 / R ^ 2 = 0) ↔ R = R_eq := by
    have hmul : -2 * A_NR * N ^ (5 / 3 : ℝ) / R ^ 3 + B_G * N ^ 2 / R ^ 2 =
        (B_G * N ^ 2 * (R - R_eq)) / R ^ 3 := by
      have : 2 * A_NR * N ^ (5 / 3 : ℝ) = B_G * N ^ 2 * R_eq := hN53_Req
      field_simp [hR.ne']
      linarith
    rw [hmul, div_eq_zero_iff]
    constructor
    · intro h
      rcases h with hnum | hden
      · have hbn : B_G * N ^ 2 ≠ 0 := by positivity
        have := (mul_eq_zero.mp hnum).resolve_left hbn
        linarith
      · exfalso; exact pow_ne_zero 3 hR.ne' hden
    · intro hR_eq
      left
      rw [hR_eq, sub_self, mul_zero]
  have hd2_pos : 0 < 6 * A_NR * N ^ (5 / 3 : ℝ) / R_eq ^ 4 - 2 * B_G * N ^ 2 / R_eq ^ 3 := by
    have heq : 6 * A_NR * N ^ (5 / 3 : ℝ) / R_eq ^ 4 - 2 * B_G * N ^ 2 / R_eq ^ 3 =
        B_G * N ^ 2 / R_eq ^ 3 := by
      have : 6 * A_NR * N ^ (5 / 3 : ℝ) = 3 * (B_G * N ^ 2 * R_eq) := by linarith [hN53_Req]
      field_simp [hReq_pos.ne']
      linarith
    rw [heq]
    positivity
  have hEeq : E_tot_NR A_NR B_G N R_eq = -(B_G ^ 2 * N ^ (7 / 3 : ℝ)) / (4 * A_NR) := by
    unfold E_tot_NR
    dsimp only [R_eq]
    unfold R_eq_NR
    rw [hN73_split, hN2_split]
    field_simp [hA.ne', hB.ne', hN13.ne']
    ring
  have hdiff : E_tot_NR A_NR B_G N R - E_tot_NR A_NR B_G N R_eq =
      (B_G * N ^ 2 / (2 * R_eq * R ^ 2)) * (R - R_eq) ^ 2 := by
    unfold E_tot_NR
    have hA_eq : A_NR * N ^ (5 / 3 : ℝ) = (1 / 2 : ℝ) * (B_G * N ^ 2 * R_eq) := by
      linarith [hN53_Req]
    rw [hA_eq]
    field_simp [hR.ne', hReq_pos.ne']
    ring
  have hle : E_tot_NR A_NR B_G N R_eq ≤ E_tot_NR A_NR B_G N R := by
    have hnn : 0 ≤ (B_G * N ^ 2 / (2 * R_eq * R ^ 2)) * (R - R_eq) ^ 2 := by positivity
    linarith [hdiff, hnn]
  have hlt : R ≠ R_eq → E_tot_NR A_NR B_G N R_eq < E_tot_NR A_NR B_G N R := by
    intro hne
    have hsq : 0 < (R - R_eq) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hpos : 0 < (B_G * N ^ 2 / (2 * R_eq * R ^ 2)) * (R - R_eq) ^ 2 := by positivity
    linarith [hdiff, hpos]
  have hMR3 : N * R_eq ^ 3 = (2 * A_NR / B_G) ^ 3 := by
    dsimp only [R_eq]
    unfold R_eq_NR
    have hden : (B_G * N ^ (1 / 3 : ℝ)) ^ 3 = B_G ^ 3 * N := by
      rw [mul_pow, ← Real.rpow_natCast (N ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hN.le,
        show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [div_pow, hden]
    field_simp [hB.ne', hN.ne']
  exact ⟨hReq_pos, hd1, hd2, hstat, hd2_pos, hEeq, hdiff, hle, hlt, hMR3⟩

private lemma E_tot_UR_sign_and_collapse (A_UR B_G : ℝ) (hA : 0 < A_UR) (hB : 0 < B_G) :
    0 < N_Ch A_UR B_G ∧
    (∀ N R : ℝ, 0 < N → N < N_Ch A_UR B_G → 0 < R → 0 < E_tot_UR A_UR B_G N R) ∧
    (∀ R : ℝ, 0 < R → E_tot_UR A_UR B_G (N_Ch A_UR B_G) R = 0) ∧
    (∀ N : ℝ, N_Ch A_UR B_G < N →
      (∀ R : ℝ, 0 < R →
        E_tot_UR A_UR B_G N R < 0 ∧
        HasDerivAt (fun r => E_tot_UR A_UR B_G N r) (-(A_UR * N ^ (4 / 3 : ℝ) - B_G * N ^ 2) / R ^ 2) R ∧
        0 < -(A_UR * N ^ (4 / 3 : ℝ) - B_G * N ^ 2) / R ^ 2) ∧
      Tendsto (fun R => E_tot_UR A_UR B_G N R) (𝓝[>] 0) atBot) := by
  have hNCh_pos : 0 < N_Ch A_UR B_G := by
    unfold N_Ch; exact Real.rpow_pos_of_pos (div_pos hA hB) _
  have hNCh_23 : (N_Ch A_UR B_G) ^ (2 / 3 : ℝ) = A_UR / B_G := by
    unfold N_Ch
    rw [← Real.rpow_mul (div_pos hA hB).le,
      show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hfac : ∀ N : ℝ, 0 < N →
      A_UR * N ^ (4 / 3 : ℝ) - B_G * N ^ 2 =
        B_G * N ^ (4 / 3 : ℝ) * ((N_Ch A_UR B_G) ^ (2 / 3 : ℝ) - N ^ (2 / 3 : ℝ)) := by
    intro N hN
    have hN2 : N ^ 2 = N ^ (4 / 3 : ℝ) * N ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hN, show (4 / 3 : ℝ) + (2 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hNCh_23, hN2]
    field_simp [hB.ne']
  refine ⟨hNCh_pos, fun N R hN hlt hR => ?_, fun R hR => ?_, fun N hgt => ?_⟩
  · have h23 : N ^ (2 / 3 : ℝ) < (N_Ch A_UR B_G) ^ (2 / 3 : ℝ) :=
      rpow_two_thirds_lt hN.le hlt
    have hN43 : 0 < N ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hN _
    have hnum_pos : 0 < A_UR * N ^ (4 / 3 : ℝ) - B_G * N ^ 2 := by
      rw [hfac N hN]
      exact mul_pos (mul_pos hB hN43) (sub_pos.mpr h23)
    unfold E_tot_UR
    exact div_pos hnum_pos hR
  · unfold E_tot_UR
    rw [hfac (N_Ch A_UR B_G) hNCh_pos, sub_self, mul_zero, zero_div]
  · have hN_pos : 0 < N := lt_trans hNCh_pos hgt
    have h23 : (N_Ch A_UR B_G) ^ (2 / 3 : ℝ) < N ^ (2 / 3 : ℝ) :=
      rpow_two_thirds_lt hNCh_pos.le hgt
    have hN43 : 0 < N ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    set C_N := A_UR * N ^ (4 / 3 : ℝ) - B_G * N ^ 2
    have hC_neg : C_N < 0 := by
      dsimp only [C_N]
      rw [hfac N hN_pos]
      exact mul_neg_of_pos_of_neg (mul_pos hB hN43) (sub_neg.mpr h23)
    refine ⟨fun R hR => ?_, ?_⟩
    · have hid : HasDerivAt (fun r : ℝ => r) 1 R := hasDerivAt_id R
      have hd := (hasDerivAt_const R C_N).fun_div hid hR.ne'
      have hfun : (fun r => C_N / r) = fun r => E_tot_UR A_UR B_G N r := rfl
      rw [hfun] at hd
      refine ⟨div_neg_of_neg_of_pos hC_neg hR, hd.congr_deriv (by ring), ?_⟩
      exact div_pos (neg_pos.mpr hC_neg) (sq_pos_of_pos hR)
    · rw [Filter.tendsto_atBot]
      intro b
      set M : ℝ := max (-b) 1 + 1
      have hM_pos : 0 < M := by dsimp only [M]; positivity
      have hbM : -b < M := by dsimp only [M]; linarith [le_max_left (-b) 1]
      set δ : ℝ := (-C_N) / M
      have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hC_neg) hM_pos
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with R ⟨hR0, hRδ⟩
      have hdiv : M < (-C_N) / R := by
        have h1 : (-C_N) / δ < (-C_N) / R := div_lt_div_of_pos_left (neg_pos.mpr hC_neg) hR0 hRδ
        have hδ_eq : (-C_N) / δ = M := by
          dsimp only [δ]
          field_simp [hM_pos.ne', hC_neg.ne]
        linarith
      unfold E_tot_UR
      have hneg_lt : C_N / R < b := by
        have : -b < (-C_N) / R := lt_trans hbM hdiv
        linarith [show (-C_N) / R = -(C_N / R) by ring]
      exact hneg_lt.le

private lemma uniform_sphere_chandrasekhar_exact (c G μ_e m_B : ℝ)
    (hc : 0 < c) (hG : 0 < G) (hμ : 0 < μ_e) (hmB : 0 < m_B) :
    N_Ch (A_UR_star c) (B_G_star (3 / 5) G μ_e m_B) =
      (15 / 16 : ℝ) * Real.sqrt (5 * Real.pi) * (c / (G * (μ_e * m_B) ^ 2)) ^ (3 / 2 : ℝ) ∧
    M_Ch μ_e m_B (A_UR_star c) (B_G_star (3 / 5) G μ_e m_B) =
      (15 / 16 : ℝ) * Real.sqrt (5 * Real.pi) * (c / G) ^ (3 / 2 : ℝ) / (μ_e * m_B) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hA_eq := A_UR_star_eq c hc
  have hA_pos : 0 < A_UR_star c := hA_eq.1
  have hB_pos : 0 < B_G_star (3 / 5) G μ_e m_B := by unfold B_G_star; positivity
  have hL_pos : 0 < N_Ch (A_UR_star c) (B_G_star (3 / 5) G μ_e m_B) := by
    unfold N_Ch; exact Real.rpow_pos_of_pos (div_pos hA_pos hB_pos) _
  have hC_pos : 0 < c / (G * (μ_e * m_B) ^ 2) := by positivity
  have hR_pos : 0 < (15 / 16 : ℝ) * Real.sqrt (5 * Real.pi) * (c / (G * (μ_e * m_B) ^ 2)) ^ (3 / 2 : ℝ) := by
    exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
      (Real.rpow_pos_of_pos hC_pos _)
  have hA3 : (A_UR_star c) ^ 3 = (243 / 256 : ℝ) * Real.pi * c ^ 3 := by
    rw [hA_eq.2, mul_pow, mul_pow, ← Real.rpow_natCast ((9 * Real.pi / 4) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity),
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    ring
  have hL2 : (N_Ch (A_UR_star c) (B_G_star (3 / 5) G μ_e m_B)) ^ 2 =
      (1125 / 256 : ℝ) * Real.pi * (c / (G * (μ_e * m_B) ^ 2)) ^ 3 := by
    unfold N_Ch
    rw [← Real.rpow_natCast ((A_UR_star c / B_G_star (3 / 5) G μ_e m_B) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul (div_pos hA_pos hB_pos).le,
      show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      div_pow, hA3]
    unfold B_G_star
    field_simp [hG.ne', hμ.ne', hmB.ne']
    ring
  have hR2 : ((15 / 16 : ℝ) * Real.sqrt (5 * Real.pi) * (c / (G * (μ_e * m_B) ^ 2)) ^ (3 / 2 : ℝ)) ^ 2 =
      (1125 / 256 : ℝ) * Real.pi * (c / (G * (μ_e * m_B) ^ 2)) ^ 3 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast ((c / (G * (μ_e * m_B) ^ 2)) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul hC_pos.le,
      show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hN_eq : N_Ch (A_UR_star c) (B_G_star (3 / 5) G μ_e m_B) =
      (15 / 16 : ℝ) * Real.sqrt (5 * Real.pi) * (c / (G * (μ_e * m_B) ^ 2)) ^ (3 / 2 : ℝ) := by
    nlinarith [hL2, hR2, hL_pos, hR_pos]
  have hM_eq : M_Ch μ_e m_B (A_UR_star c) (B_G_star (3 / 5) G μ_e m_B) =
      (15 / 16 : ℝ) * Real.sqrt (5 * Real.pi) * (c / G) ^ (3 / 2 : ℝ) / (μ_e * m_B) ^ 2 := by
    unfold M_Ch
    rw [hN_eq]
    have hsplit : (c / (G * (μ_e * m_B) ^ 2)) ^ (3 / 2 : ℝ) =
        (c / G) ^ (3 / 2 : ℝ) / ((μ_e * m_B) ^ 2) ^ (3 / 2 : ℝ) := by
      rw [show c / (G * (μ_e * m_B) ^ 2) = (c / G) / (μ_e * m_B) ^ 2 by ring]
      exact Real.div_rpow (by positivity) (by positivity) _
    have hpow3 : ((μ_e * m_B) ^ 2) ^ (3 / 2 : ℝ) = (μ_e * m_B) ^ 3 := by
      rw [← Real.rpow_natCast (μ_e * m_B) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hsplit, hpow3]
    field_simp [hμ.ne', hmB.ne']
  exact ⟨hN_eq, hM_eq⟩

private lemma u_rel_kin_lt_u_UR (m_e c kF : ℝ) (hm : 0 < m_e) (hc : 0 < c) (hkF : 0 < kF) :
    u_rel_kin m_e c kF < u_UR_kF 2 c kF := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM0_pos : 0 < m_e * c ^ 2 := by positivity
  have hden_pos : 0 < m_e * c ^ 2 + c * kF := by positivity
  set δ : ℝ := (m_e * c ^ 3) / (m_e * c ^ 2 + c * kF)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hErel_eq : ∀ k : ℝ, E_rel m_e c ![k, 0, 0] = Real.sqrt ((m_e * c ^ 2) ^ 2 + (c * k) ^ 2) := by
    intro k
    unfold E_rel
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    congr 1; ring
  have hpt : ∀ k ∈ Set.Icc (0 : ℝ) kF,
      (E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2 ≤ (c * k) * k ^ 2 - δ * k ^ 3 := by
    intro k ⟨hk0, hkkF⟩
    rw [hErel_eq k]
    set E := Real.sqrt ((m_e * c ^ 2) ^ 2 + (c * k) ^ 2)
    have hE_nn : 0 ≤ E := Real.sqrt_nonneg _
    have hE_sq : E ^ 2 = (m_e * c ^ 2) ^ 2 + (c * k) ^ 2 := Real.sq_sqrt (by positivity)
    have hE_le : E ≤ m_e * c ^ 2 + c * k := by
      have hck : 0 ≤ c * k := mul_nonneg hc.le hk0
      have hsum_nn : 0 ≤ m_e * c ^ 2 + c * k := by linarith
      have hsq : E ^ 2 ≤ (m_e * c ^ 2 + c * k) ^ 2 := by
        rw [hE_sq]
        have : 0 ≤ 2 * (m_e * c ^ 2) * (c * k) := by positivity
        linarith [show (m_e * c ^ 2 + c * k) ^ 2 = (m_e * c ^ 2) ^ 2 + (c * k) ^ 2 + 2 * (m_e * c ^ 2) * (c * k) by ring]
      by_contra hlt
      push Not at hlt
      have h1 : (m_e * c ^ 2 + c * k) * (m_e * c ^ 2 + c * k) ≤ (m_e * c ^ 2 + c * k) * E :=
        mul_le_mul_of_nonneg_left hlt.le hsum_nn
      have hE_pos : 0 < E := lt_of_le_of_lt hsum_nn hlt
      have h2 : (m_e * c ^ 2 + c * k) * E < E * E :=
        mul_lt_mul_of_pos_right hlt hE_pos
      linarith [show (m_e * c ^ 2 + c * k) ^ 2 = (m_e * c ^ 2 + c * k) * (m_e * c ^ 2 + c * k) by ring,
        show E ^ 2 = E * E by ring]
    have hsum_pos : 0 < m_e * c ^ 2 + c * k + E := by linarith [hM0_pos, mul_nonneg hc.le hk0, hE_nn]
    have hsum_le : m_e * c ^ 2 + c * k + E ≤ 2 * (m_e * c ^ 2 + c * kF) := by
      have : c * k ≤ c * kF := mul_le_mul_of_nonneg_left hkkF hc.le
      linarith
    have hgap_eq : c * k - (E - m_e * c ^ 2) =
        (2 * m_e * c ^ 3 * k) / (m_e * c ^ 2 + c * k + E) := by
      rw [eq_div_iff hsum_pos.ne']
      linear_combination -hE_sq
    have hgap_ge : δ * k ≤ c * k - (E - m_e * c ^ 2) := by
      rw [hgap_eq]
      have h1 : (2 * m_e * c ^ 3 * k) / (2 * (m_e * c ^ 2 + c * kF)) ≤
          (2 * m_e * c ^ 3 * k) / (m_e * c ^ 2 + c * k + E) :=
        div_le_div_of_nonneg_left (by positivity) hsum_pos hsum_le
      have h2 : δ * k = (2 * m_e * c ^ 3 * k) / (2 * (m_e * c ^ 2 + c * kF)) := by
        dsimp only [δ]; field_simp [hden_pos.ne']
      linarith
    have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
    have hmul := mul_le_mul_of_nonneg_right hgap_ge hk2
    linarith [show (c * k - (E - m_e * c ^ 2)) * k ^ 2 = (c * k) * k ^ 2 - (E - m_e * c ^ 2) * k ^ 2 by ring,
      show (δ * k) * k ^ 2 = δ * k ^ 3 by ring]
  have hcont1 : Continuous (fun k : ℝ => (E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2) := by
    have h1 : Continuous (fun k : ℝ => E_rel m_e c ![k, 0, 0]) := by
      have : (fun k : ℝ => E_rel m_e c ![k, 0, 0]) =
          fun k : ℝ => Real.sqrt ((m_e * c ^ 2) ^ 2 + (c * k) ^ 2) := funext hErel_eq
      rw [this]
      fun_prop
    fun_prop
  have hcont2 : Continuous (fun k : ℝ => (c * k) * k ^ 2 - δ * k ^ 3) := by fun_prop
  have hmono : (∫ k in (0 : ℝ)..kF, (E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2) ≤
      ∫ k in (0 : ℝ)..kF, (c * k) * k ^ 2 - δ * k ^ 3 :=
    intervalIntegral.integral_mono_on hkF.le
      (hcont1.intervalIntegrable 0 kF) (hcont2.intervalIntegrable 0 kF) hpt
  have hsub : (∫ k in (0 : ℝ)..kF, (c * k) * k ^ 2 - δ * k ^ 3) =
      (∫ k in (0 : ℝ)..kF, (c * k) * k ^ 2) - δ * (kF ^ 4 / 4) := by
    have ha : Continuous (fun k : ℝ => (c * k) * k ^ 2) := by fun_prop
    have hb : Continuous (fun k : ℝ => δ * k ^ 3) := by fun_prop
    rw [intervalIntegral.integral_sub (ha.intervalIntegrable 0 kF) (hb.intervalIntegrable 0 kF),
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num), sub_zero]
    ring
  have htail_pos : 0 < δ * (kF ^ 4 / 4) := by positivity
  have hint_lt : (∫ k in (0 : ℝ)..kF, (E_rel m_e c ![k, 0, 0] - m_e * c ^ 2) * k ^ 2) <
      ∫ k in (0 : ℝ)..kF, (c * k) * k ^ 2 := by linarith
  unfold u_rel_kin u_UR_kF
  exact mul_lt_mul_of_pos_left hint_lt (by positivity)

/-- **Section 1 Theorem (`Chandrasekhar_PolytropicEquilibrium_NRMinimum_And_URCollapseLimit`, `CRY-140` / `COS-015`, `shape, not a result`):**
1. **Uniform-Sphere Shell Integration (`alpha_G = 3 / 5`):** Exact radial `intervalIntegral` of
   `NewtonAndRedshift.Phi_N` / `g_N` gives `-(3 / 5) * G * M ^ 2 / R`.
2. **Gas-Star Coupling (`g_s = 2`):** Links `DegeneracyPressure.E_NR_gas` and `E_UR_gas` on
   `V_sphere R` directly to `E_tot_NR` (`~ N^(5/3) / R^2 - N^2 / R`) and `E_tot_UR`
   (`~ (N^(4/3) - N^2) / R`), with exact coefficients `A_NR_star m_e` and `A_UR_star c`.
3. **NR `5 / 3` Stabilization:** Proves via `HasDerivAt` a UNIQUE strict global minimum at
   `R_eq_NR = 2 * A_NR / (B_G * N ^ (1 / 3))` (`E_tot_NR''(R_eq) > 0`, exact square completion,
   mass-radius law `N * R_eq ^ 3 = const`, `R_eq` strictly decreasing as mass grows).
4. **UR `4 / 3` Chandrasekhar Collapse Threshold:** Proves exact critical number
   `N_Ch = (A_UR / B_G) ^ (3 / 2)` and critical mass `M_Ch = mu_e * m_B * N_Ch`, with
   `E_tot_UR > 0` for `0 < N < N_Ch`, `E_tot_UR = 0` for all `R > 0` at `N = N_Ch`, and
   `E_tot_UR < 0`, `dE_tot_UR/dR > 0`, `Tendsto (E_tot_UR) (𝓝[>] 0) atBot` (`-> -infinity`)
   for `N > N_Ch`, plus exact uniform-sphere coefficient `(15 / 16) * sqrt(5 * pi)`.
5. **Relativistic Softening & Lattice UV Contrast:** `u_rel_kin < u_UR_kF` (via `E_rel`) and
   finite positive `FCCBrillouin864` total dispersion sum. -/
theorem Chandrasekhar_PolytropicEquilibrium_NRMinimum_And_URCollapseLimit :
    (∀ G M R : ℝ, 0 < R →
      let ρ := M / V_sphere R
      0 < V_sphere R ∧
      (∫ r in (0 : ℝ)..R, -(G * ((4 / 3 : ℝ) * Real.pi * ρ * r ^ 3) * (4 * Real.pi * ρ * r ^ 2)) / r) =
        -(3 / 5 : ℝ) * G * M ^ 2 / R ∧
      (∫ r in (0 : ℝ)..R, Phi_N G ((4 / 3 : ℝ) * Real.pi * ρ * r ^ 3) r * (4 * Real.pi * ρ * r ^ 2)) =
        E_grav_star (3 / 5) G M R ∧
      (∀ r : ℝ, 0 < r →
        -(r * g_N G ((4 / 3 : ℝ) * Real.pi * ρ * r ^ 3) r) =
          Phi_N G ((4 / 3 : ℝ) * Real.pi * ρ * r ^ 3) r)) ∧
    (∀ m_e c αG G μ_e m_B N R : ℝ, 0 < m_e → 0 < c → 0 < N → 0 < R →
      E_NR_gas 2 m_e N (V_sphere R) = A_NR_star m_e * N ^ (5 / 3 : ℝ) / R ^ 2 ∧
      E_UR_gas 2 c N (V_sphere R) = A_UR_star c * N ^ (4 / 3 : ℝ) / R ∧
      E_NR_gas 2 m_e N (V_sphere R) + E_grav_star αG G (μ_e * m_B * N) R =
        E_tot_NR (A_NR_star m_e) (B_G_star αG G μ_e m_B) N R ∧
      E_UR_gas 2 c N (V_sphere R) + E_grav_star αG G (μ_e * m_B * N) R =
        E_tot_UR (A_UR_star c) (B_G_star αG G μ_e m_B) N R ∧
      0 < A_NR_star m_e ∧
      A_NR_star m_e = (9 / 20 : ℝ) * ((3 * Real.pi ^ 2 / 2) ^ (1 / 3 : ℝ)) / m_e ∧
      0 < A_UR_star c ∧
      A_UR_star c = (3 / 4 : ℝ) * ((9 * Real.pi / 4) ^ (1 / 3 : ℝ)) * c) ∧
    (∀ A_NR B_G N R : ℝ, 0 < A_NR → 0 < B_G → 0 < N → 0 < R →
      let R_eq := R_eq_NR A_NR B_G N
      0 < R_eq ∧
      HasDerivAt (fun r => E_tot_NR A_NR B_G N r)
        (-2 * A_NR * N ^ (5 / 3 : ℝ) / R ^ 3 + B_G * N ^ 2 / R ^ 2) R ∧
      HasDerivAt (fun r => -2 * A_NR * N ^ (5 / 3 : ℝ) / r ^ 3 + B_G * N ^ 2 / r ^ 2)
        (6 * A_NR * N ^ (5 / 3 : ℝ) / R ^ 4 - 2 * B_G * N ^ 2 / R ^ 3) R ∧
      ((-2 * A_NR * N ^ (5 / 3 : ℝ) / R ^ 3 + B_G * N ^ 2 / R ^ 2 = 0) ↔ R = R_eq) ∧
      0 < 6 * A_NR * N ^ (5 / 3 : ℝ) / R_eq ^ 4 - 2 * B_G * N ^ 2 / R_eq ^ 3 ∧
      E_tot_NR A_NR B_G N R_eq = -(B_G ^ 2 * N ^ (7 / 3 : ℝ)) / (4 * A_NR) ∧
      E_tot_NR A_NR B_G N R - E_tot_NR A_NR B_G N R_eq =
        (B_G * N ^ 2 / (2 * R_eq * R ^ 2)) * (R - R_eq) ^ 2 ∧
      E_tot_NR A_NR B_G N R_eq ≤ E_tot_NR A_NR B_G N R ∧
      (R ≠ R_eq → E_tot_NR A_NR B_G N R_eq < E_tot_NR A_NR B_G N R) ∧
      N * R_eq ^ 3 = (2 * A_NR / B_G) ^ 3 ∧
      (∀ N1 N2 : ℝ, 0 < N1 → N1 < N2 → R_eq_NR A_NR B_G N2 < R_eq_NR A_NR B_G N1)) ∧
    (∀ A_UR B_G : ℝ, 0 < A_UR → 0 < B_G →
      0 < N_Ch A_UR B_G ∧
      (∀ N R : ℝ, 0 < N → N < N_Ch A_UR B_G → 0 < R → 0 < E_tot_UR A_UR B_G N R) ∧
      (∀ R : ℝ, 0 < R → E_tot_UR A_UR B_G (N_Ch A_UR B_G) R = 0) ∧
      (∀ N : ℝ, N_Ch A_UR B_G < N →
        (∀ R : ℝ, 0 < R →
          E_tot_UR A_UR B_G N R < 0 ∧
          HasDerivAt (fun r => E_tot_UR A_UR B_G N r)
            (-(A_UR * N ^ (4 / 3 : ℝ) - B_G * N ^ 2) / R ^ 2) R ∧
          0 < -(A_UR * N ^ (4 / 3 : ℝ) - B_G * N ^ 2) / R ^ 2) ∧
        Tendsto (fun R => E_tot_UR A_UR B_G N R) (𝓝[>] 0) atBot)) ∧
    (∀ c G μ_e m_B : ℝ, 0 < c → 0 < G → 0 < μ_e → 0 < m_B →
      N_Ch (A_UR_star c) (B_G_star (3 / 5) G μ_e m_B) =
        (15 / 16 : ℝ) * Real.sqrt (5 * Real.pi) * (c / (G * (μ_e * m_B) ^ 2)) ^ (3 / 2 : ℝ) ∧
      M_Ch μ_e m_B (A_UR_star c) (B_G_star (3 / 5) G μ_e m_B) =
        (15 / 16 : ℝ) * Real.sqrt (5 * Real.pi) * (c / G) ^ (3 / 2 : ℝ) / (μ_e * m_B) ^ 2) ∧
    ((∀ m_e c kF : ℝ, 0 < m_e → 0 < c → 0 < kF → u_rel_kin m_e c kF < u_UR_kF 2 c kF) ∧
      0 < ∑ k : FCCBrillouin864, omegaFCC_grid k) := by
  refine ⟨uniform_sphere_shell_integral, ?_, ?_, E_tot_UR_sign_and_collapse,
    uniform_sphere_chandrasekhar_exact, ⟨u_rel_kin_lt_u_UR, ?_⟩⟩
  · intro m_e c αG G μ_e m_B N R hm hc hN hR
    have hNR := E_NR_sphere_eq m_e N R hN hR
    have hUR := E_UR_sphere_eq c N R hN hR
    have hANR := A_NR_star_eq m_e hm
    have hAUR := A_UR_star_eq c hc
    have hcombNR : E_NR_gas 2 m_e N (V_sphere R) + E_grav_star αG G (μ_e * m_B * N) R =
        E_tot_NR (A_NR_star m_e) (B_G_star αG G μ_e m_B) N R := by
      rw [hNR]; unfold E_grav_star E_tot_NR B_G_star; ring
    have hcombUR : E_UR_gas 2 c N (V_sphere R) + E_grav_star αG G (μ_e * m_B * N) R =
        E_tot_UR (A_UR_star c) (B_G_star αG G μ_e m_B) N R := by
      rw [hUR]; unfold E_grav_star E_tot_UR B_G_star; ring
    exact ⟨hNR, hUR, hcombNR, hcombUR, hANR.1, hANR.2, hAUR.1, hAUR.2⟩
  · intro A_NR B_G N R hA hB hN hR
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := E_tot_NR_derivs_and_min A_NR B_G N R hA hB hN hR
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun N1 N2 hN1 h12 => ?_⟩
    unfold R_eq_NR
    have hN2 : 0 < N2 := lt_trans hN1 h12
    have h13 : N1 ^ (1 / 3 : ℝ) < N2 ^ (1 / 3 : ℝ) := rpow_one_third_lt hN1.le h12
    have hden1 : 0 < B_G * N1 ^ (1 / 3 : ℝ) := mul_pos hB (Real.rpow_pos_of_pos hN1 _)
    have hden2 : B_G * N1 ^ (1 / 3 : ℝ) < B_G * N2 ^ (1 / 3 : ℝ) := mul_lt_mul_of_pos_left h13 hB
    exact div_lt_div_of_pos_left (by positivity) hden1 hden2
  · exact Pauli_FermiSea_ZeroTemperature_EnergyGap_And_1DBoxPressure.2.2.2.1

#print axioms Chandrasekhar_PolytropicEquilibrium_NRMinimum_And_URCollapseLimit

end Reached.ChandrasekharLimit
