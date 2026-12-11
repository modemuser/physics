import Physics.E8.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# AnyBoxTurnedInsideOut

**Records:** CRY-1285
**Shows:**
- `kelvin sq Norm identity`: exact 3D Euclidean identity `| (R²/|x|²) x - x_i |² = (|x_i|²/|x|²) | x - (R²/|x_i|²) x_i |²`.
- `kelvin_point_mass`, `kelvin_sum_point_masses`: Kelvin transform of a finite sum of point sources `M_i / (2 |x - x_i|)` is the sum of image point sources `(M_i R / |x_i|) / (2 |x - x_i*|)` (method of images).
- `kelvin_central_to_const`, `kelvin_const_to_central`: central source `M₀ / (2 |x'|)` gives constant `M₀ / (2 R)`, and constant `c` gives central source `(2 c R) / (2 |x|)`.
- `general_sphere_N_mobius`: under coordinate inversion `ρ ↦ R²/ρ` of `u(ρ) = M/(2ρ)`, `N_inv = ((1 - u_R²) - (1 + u_R²) N) / ((1 + u_R²) - (1 - u_R²) N)` where `u_R = M/(2R)`.
- `general_sphere_N_neg_iff_limit`: `N_inv = -N` (for `N ≠ 1`, `N ≠ -1`) iff `R = M/2`.
**Does not show:**
- Does not treat the dynamic step under inversion or the BCC lattice (checked numerically: spatial inversion does not preserve the BCC graph).
**Rests on:** ClockRule, PositiveShares
-/

namespace Physics.Counts.AnyBoxTurnedInsideOut

open Finset

def sqNorm (x : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, (x i) ^ 2

noncomputable def norm3 (x : Fin 3 → ℝ) : ℝ := Real.sqrt (sqNorm x)

noncomputable def invVec (R : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (R ^ 2 / sqNorm x) * x i

theorem sqNorm_nonneg (x : Fin 3 → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem norm3_pos_of_sqNorm_pos {x : Fin 3 → ℝ} (hx : 0 < sqNorm x) : 0 < norm3 x :=
  Real.sqrt_pos.mpr hx

theorem kelvin_sqNorm_identity (R : ℝ) (x xi : Fin 3 → ℝ)
    (hx : sqNorm x ≠ 0) (hxi : sqNorm xi ≠ 0) :
    sqNorm (fun i => invVec R x i - xi i) =
      (sqNorm xi / sqNorm x) * sqNorm (fun i => x i - invVec R xi i) := by
  have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by
    simpa [sqNorm, Fin.sum_univ_three] using hx
  have hxi' : xi 0 ^ 2 + xi 1 ^ 2 + xi 2 ^ 2 ≠ 0 := by
    simpa [sqNorm, Fin.sum_univ_three] using hxi
  simp only [invVec, sqNorm, Fin.sum_univ_three]
  field_simp [hx', hxi']
  ring

theorem kelvin_point_mass (R Mi : ℝ) (x xi : Fin 3 → ℝ)
    (hR : 0 < R) (hx : 0 < sqNorm x) (hxi : 0 < sqNorm xi)
    (hdiff : 0 < sqNorm (fun i => x i - invVec R xi i)) :
    (R / norm3 x) * (Mi / (2 * norm3 (fun i => invVec R x i - xi i))) =
      (Mi * R / norm3 xi) / (2 * norm3 (fun i => x i - invVec R xi i)) := by
  have hnx : 0 < norm3 x := norm3_pos_of_sqNorm_pos hx
  have hnxi : 0 < norm3 xi := norm3_pos_of_sqNorm_pos hxi
  have hndiff : 0 < norm3 (fun i => x i - invVec R xi i) := norm3_pos_of_sqNorm_pos hdiff
  have hid : norm3 (fun i => invVec R x i - xi i) =
      (norm3 xi / norm3 x) * norm3 (fun i => x i - invVec R xi i) := by
    unfold norm3
    rw [kelvin_sqNorm_identity R x xi hx.ne' hxi.ne']
    rw [Real.sqrt_mul (div_nonneg (sqNorm_nonneg xi) (sqNorm_nonneg x)),
      Real.sqrt_div (sqNorm_nonneg xi)]
  rw [hid]
  field_simp [hR.ne', hnx.ne', hnxi.ne', hndiff.ne']

theorem kelvin_sum_point_masses {n : ℕ} (R : ℝ) (M_i : Fin n → ℝ) (x_i : Fin n → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (hR : 0 < R) (hx : 0 < sqNorm x)
    (hxi : ∀ j, 0 < sqNorm (x_i j))
    (hdiff : ∀ j, 0 < sqNorm (fun i => x i - invVec R (x_i j) i)) :
    (R / norm3 x) * (∑ j : Fin n, M_i j / (2 * norm3 (fun i => invVec R x i - x_i j i))) =
      ∑ j : Fin n, (M_i j * R / norm3 (x_i j)) / (2 * norm3 (fun i => x i - invVec R (x_i j) i)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact kelvin_point_mass R (M_i j) x (x_i j) hR hx (hxi j) (hdiff j)

theorem norm3_invVec (R : ℝ) (x : Fin 3 → ℝ) (hR : 0 < R) (hx : 0 < sqNorm x) :
    norm3 (invVec R x) = R ^ 2 / norm3 x := by
  unfold norm3
  have hsq : sqNorm (invVec R x) = (R ^ 2) ^ 2 / sqNorm x := by
    have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by
      simpa [sqNorm, Fin.sum_univ_three] using hx.ne'
    simp only [invVec, sqNorm, Fin.sum_univ_three]
    field_simp [hx']
  rw [hsq, Real.sqrt_div (sq_nonneg (R ^ 2)), Real.sqrt_sq (sq_nonneg R)]

theorem kelvin_central_to_const (R M0 : ℝ) (x : Fin 3 → ℝ) (hR : 0 < R) (hx : 0 < sqNorm x) :
    (R / norm3 x) * (M0 / (2 * norm3 (invVec R x))) = M0 / (2 * R) := by
  rw [norm3_invVec R x hR hx]
  have hnx : norm3 x ≠ 0 := (norm3_pos_of_sqNorm_pos hx).ne'
  field_simp [hR.ne', hnx]

theorem kelvin_const_to_central (R c : ℝ) (x : Fin 3 → ℝ) (hx : 0 < sqNorm x) :
    (R / norm3 x) * c = (2 * c * R) / (2 * norm3 x) := by
  have hnx : norm3 x ≠ 0 := (norm3_pos_of_sqNorm_pos hx).ne'
  field_simp [hnx]

noncomputable def N_of_u (u : ℝ) : ℝ := (1 - u) / (1 + u)

theorem general_sphere_N_mobius (M R ρ : ℝ)
    (hM : M ≠ 0) (hR : R ≠ 0) (hρ : ρ ≠ 0)
    (h1pu : 1 + M / (2 * ρ) ≠ 0) (h1pui : 1 + M / (2 * (R ^ 2 / ρ)) ≠ 0) :
    N_of_u (M / (2 * (R ^ 2 / ρ))) =
      ((1 - (M / (2 * R)) ^ 2) - (1 + (M / (2 * R)) ^ 2) * N_of_u (M / (2 * ρ))) /
        ((1 + (M / (2 * R)) ^ 2) - (1 - (M / (2 * R)) ^ 2) * N_of_u (M / (2 * ρ))) := by
  unfold N_of_u
  set u : ℝ := M / (2 * ρ)
  set uR : ℝ := M / (2 * R)
  have hu : u ≠ 0 := div_ne_zero hM (mul_ne_zero two_ne_zero hρ)
  have h_inv_u : M / (2 * (R ^ 2 / ρ)) = uR ^ 2 / u := by
    dsimp only [u, uR]; field_simp [hR, hρ]
  have hu_add : u + uR ^ 2 ≠ 0 := by
    have hmul : u + uR ^ 2 = u * (1 + uR ^ 2 / u) := by field_simp [hu]
    rw [hmul, ← h_inv_u]
    exact mul_ne_zero hu h1pui
  have heq : (1 + uR ^ 2) - (1 - uR ^ 2) * ((1 - u) / (1 + u)) = 2 * (u + uR ^ 2) / (1 + u) := by
    field_simp [h1pu]; ring
  rw [h_inv_u, heq]
  have h1pui' : 1 + uR ^ 2 / u ≠ 0 := by rwa [← h_inv_u]
  field_simp [hu, h1pu, h1pui', hu_add]
  ring

theorem general_sphere_N_neg_iff_limit (M R ρ : ℝ)
    (hM : 0 < M) (hR : 0 < R) (hρ : 0 < ρ) (h1pui : 1 + M / (2 * (R ^ 2 / ρ)) ≠ 0) :
    N_of_u (M / (2 * (R ^ 2 / ρ))) = -N_of_u (M / (2 * ρ)) ↔ R = M / 2 := by
  unfold N_of_u
  have h1pu : 1 + M / (2 * ρ) ≠ 0 := by positivity
  rw [← neg_div, div_eq_div_iff h1pui h1pu]
  have h_eq : (1 - M / (2 * (R ^ 2 / ρ))) * (1 + M / (2 * ρ)) -
      -(1 - M / (2 * ρ)) * (1 + M / (2 * (R ^ 2 / ρ))) =
      2 * (1 - M ^ 2 / (4 * R ^ 2)) := by
    field_simp [hR.ne', hρ.ne']
    ring
  constructor
  · intro h
    have h0 : 2 * (1 - M ^ 2 / (4 * R ^ 2)) = 0 := by linarith [h, h_eq]
    have h1 : M ^ 2 / (4 * R ^ 2) = 1 := by linarith
    have h2 : M ^ 2 = (2 * R) ^ 2 := by
      field_simp [hR.ne'] at h1
      linarith
    have h3 : M = 2 * R := (sq_eq_sq₀ hM.le (by positivity)).mp h2
    linarith
  · intro hR_eq
    subst hR_eq
    have h_zero : 2 * (1 - M ^ 2 / (4 * (M / 2) ^ 2)) = 0 := by
      field_simp [hM.ne']
      ring
    linarith [h_eq, h_zero]

theorem general_sphere_ruler_iff_limit (M R : ℝ) (hM : 0 < M) (hR : 0 < R) :
    (∀ ρ : ℝ, 0 < ρ → (R / ρ) * (1 + M / (2 * (R ^ 2 / ρ))) = 1 + M / (2 * ρ)) ↔ R = M / 2 := by
  constructor
  · intro h
    have h1 := h 1 one_pos
    have h2 := h 2 (by norm_num)
    have hd : ((R / 1) * (1 + M / (2 * (R ^ 2 / 1))) - (1 + M / (2 * 1))) -
        ((R / 2) * (1 + M / (2 * (R ^ 2 / 2))) - (1 + M / (2 * 2))) =
        (R - M / 2) / 2 := by
      field_simp [hR.ne']
      ring
    linarith
  · intro hR_eq ρ hρ
    subst hR_eq
    field_simp [hM.ne', hρ.ne']
    ring

#print axioms kelvin_sqNorm_identity
#print axioms kelvin_point_mass
#print axioms kelvin_sum_point_masses
#print axioms norm3_invVec
#print axioms kelvin_central_to_const
#print axioms kelvin_const_to_central
#print axioms general_sphere_N_mobius
#print axioms general_sphere_N_neg_iff_limit
#print axioms general_sphere_ruler_iff_limit

end Physics.Counts.AnyBoxTurnedInsideOut
