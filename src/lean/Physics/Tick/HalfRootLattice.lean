import Mathlib
import Physics.Tick.TickIsThreeClocks

/-!
# The half-root lattice in the plane of `b` and `γ`

**Records:** CRY-1030
**Shows:**
- `b_eq_betaC`, `gamma_in_rl`, `gamma_props`: `b = DayOutFromHub.betaC`, `γ ∈ rl`, `pair γ γ = 2`, `pair b b = 30`, `pair b γ = 0`, and `W *ᵥ γ = -γ`.
- `half_sum_diff_integral`: `uPlus := (-2, -4, -5, -9, -6, -4, -2, -1)` and `uMinus := (-1, -2, -3, -6, -4, -2, -1, 0)` satisfy `2 • uPlus = b + γ`, `2 • uMinus = b - γ`, `pair uPlus uPlus = 8`, and `pair uMinus uMinus = 8`.
- `b_half_not_integral`, `gamma_half_not_integral`, `uPlus_not_in_Z_b_gamma`: neither `b/2` step `γ/2` is an integer vector, and `uPlus ∉ ℤb + ℤγ` (so `ℤb + ℤγ` has index `2` inside `ℤb + ℤγ + ℤuPlus`).
- `plane_int_points_iff`: for EVERY `v : Fin 8 → ℤ`, `v` lies in the rational plane spanned by `b` and `γ` iff `∃ m n k : ℤ, v = m • b + n • γ + k • uPlus`.
**Does not show:**
- `E8Storeys.E8` Cartan matrix, `ThreeAndFamilies.rl`, and `TickIsThreeClocks` (`W`, `b`).
- Outward order only (`DayOutFromHub.outOrder`).
- Consequence for lifted orders: `(t w^)^30 = 1` iff `c = ⟨x, b⟩ ∈ 1/2 + ℤ` (computed in `C1`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.HalfRootLattice

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.DayOutFromHub (betaC)
open Physics.Tick.TickIsThreeClocks

/-- The clock-of-two root `γ = (-1, -2, -2, -3, -2, -2, -1, -1)` (`W γ = -γ`). -/
def gamma : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -1, -1]

/-- Integer vector `uPlus = (b + γ) / 2 = (-2, -4, -5, -9, -6, -4, -2, -1)`. -/
def uPlus : Fin 8 → ℤ := ![-2, -4, -5, -9, -6, -4, -2, -1]

/-- Integer vector `uMinus = (b - γ) / 2 = (-1, -2, -3, -6, -4, -2, -1, 0)`. -/
def uMinus : Fin 8 → ℤ := ![-1, -2, -3, -6, -4, -2, -1, 0]

theorem b_eq_betaC : b = betaC := rfl

theorem gamma_in_rl : gamma ∈ rl := by decide +kernel

theorem gamma_props :
    pair gamma gamma = 2 ∧
    pair b b = 30 ∧
    pair b gamma = 0 ∧
    W *ᵥ gamma = -gamma := by
  refine ⟨by decide, by decide, by decide, by decide +kernel⟩

theorem half_sum_diff_integral :
    (2 : ℤ) • uPlus = b + gamma ∧
    (2 : ℤ) • uMinus = b - gamma ∧
    pair uPlus uPlus = 8 ∧
    pair uMinus uMinus = 8 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem b_half_not_integral : ¬ ∃ v : Fin 8 → ℤ, (2 : ℤ) • v = b := by
  rintro ⟨v, hv⟩
  have h0 := congrFun hv 0
  change 2 * v 0 = -3 at h0
  omega

theorem gamma_half_not_integral : ¬ ∃ v : Fin 8 → ℤ, (2 : ℤ) • v = gamma := by
  rintro ⟨v, hv⟩
  have h0 := congrFun hv 0
  change 2 * v 0 = -1 at h0
  omega

theorem uPlus_not_in_Z_b_gamma : ¬ ∃ m n : ℤ, uPlus = m • b + n • gamma := by
  rintro ⟨m, n, h⟩
  have h0 := congrFun h 0
  have h7 := congrFun h 7
  change (-2 : ℤ) = m * (-3) + n * (-1) at h0
  change (-1 : ℤ) = m * (-1) + n * (-1) at h7
  omega

/-- The integer points of the rational plane spanned by `b` and `γ` are exactly
`ℤ • b + ℤ • γ + ℤ • ((b + γ)/2)`. -/
theorem plane_int_points_iff (v : Fin 8 → ℤ) :
    (∃ x y : ℚ, ∀ i : Fin 8, (v i : ℚ) = x * (b i : ℚ) + y * (gamma i : ℚ)) ↔
    (∃ m n k : ℤ, v = m • b + n • gamma + k • uPlus) := by
  constructor
  · rintro ⟨x, y, hxy⟩
    have h6 := hxy 6
    have h7 := hxy 7
    have hb6 : (b 6 : ℚ) = -3 := by decide
    have hb7 : (b 7 : ℚ) = -1 := by decide
    have hg6 : (gamma 6 : ℚ) = -1 := by decide
    have hg7 : (gamma 7 : ℚ) = -1 := by decide
    rw [hb6, hg6] at h6
    rw [hb7, hg7] at h7
    have hx : (2 : ℚ) * x = (v 7 : ℚ) - (v 6 : ℚ) := by linarith
    have hy : (2 : ℚ) * y = (v 6 : ℚ) - 3 * (v 7 : ℚ) := by linarith
    refine ⟨0, v 6 - 2 * v 7, v 7 - v 6, ?_⟩
    ext i
    have hi := hxy i
    have h2 : (2 : ℚ) * (v i : ℚ) =
        2 * (((0 : ℤ) * b i + (v 6 - 2 * v 7) * gamma i + (v 7 - v 6) * uPlus i : ℤ) : ℚ) := by
      have hu : (2 : ℤ) • uPlus = b + gamma := half_sum_diff_integral.1
      have hui : (2 : ℚ) * (uPlus i : ℚ) = (b i : ℚ) + (gamma i : ℚ) := by
        exact_mod_cast congrFun hu i
      calc (2 : ℚ) * (v i : ℚ)
          = (2 * x) * (b i : ℚ) + (2 * y) * (gamma i : ℚ) := by rw [hi]; ring
        _ = ((v 7 : ℚ) - (v 6 : ℚ)) * (b i : ℚ) + ((v 6 : ℚ) - 3 * (v 7 : ℚ)) * (gamma i : ℚ) := by
            rw [hx, hy]
        _ = ((v 7 : ℚ) - (v 6 : ℚ)) * ((b i : ℚ) + (gamma i : ℚ)) + 2 * ((v 6 : ℚ) - 2 * (v 7 : ℚ)) * (gamma i : ℚ) := by ring
        _ = ((v 7 : ℚ) - (v 6 : ℚ)) * (2 * (uPlus i : ℚ)) + 2 * ((v 6 : ℚ) - 2 * (v 7 : ℚ)) * (gamma i : ℚ) := by rw [hui]
        _ = 2 * (((0 : ℤ) * b i + (v 6 - 2 * v 7) * gamma i + (v 7 - v 6) * uPlus i : ℤ) : ℚ) := by
            push_cast; ring
    have hq : (v i : ℚ) = (((0 : ℤ) • b + (v 6 - 2 * v 7) • gamma + (v 7 - v 6) • uPlus) i : ℤ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    exact Int.cast_injective hq
  · rintro ⟨m, n, k, rfl⟩
    refine ⟨(m : ℚ) + (k : ℚ) / 2, (n : ℚ) + (k : ℚ) / 2, ?_⟩
    intro i
    have hu : (2 : ℤ) • uPlus = b + gamma := half_sum_diff_integral.1
    have hui : (2 : ℚ) * (uPlus i : ℚ) = (b i : ℚ) + (gamma i : ℚ) := by
      exact_mod_cast congrFun hu i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ((m * b i + n * gamma i + k * uPlus i : ℤ) : ℚ)
        = (m : ℚ) * (b i : ℚ) + (n : ℚ) * (gamma i : ℚ) + ((k : ℚ) / 2) * (2 * (uPlus i : ℚ)) := by
          push_cast; ring
      _ = (m : ℚ) * (b i : ℚ) + (n : ℚ) * (gamma i : ℚ) + ((k : ℚ) / 2) * ((b i : ℚ) + (gamma i : ℚ)) := by
          rw [hui]
      _ = ((m : ℚ) + (k : ℚ) / 2) * (b i : ℚ) + ((n : ℚ) + (k : ℚ) / 2) * (gamma i : ℚ) := by ring

#print axioms b_eq_betaC
#print axioms gamma_in_rl
#print axioms gamma_props
#print axioms half_sum_diff_integral
#print axioms b_half_not_integral
#print axioms gamma_half_not_integral
#print axioms uPlus_not_in_Z_b_gamma
#print axioms plane_int_points_iff

end Physics.Tick.HalfRootLattice
