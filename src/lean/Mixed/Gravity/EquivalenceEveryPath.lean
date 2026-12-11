import Mathlib
import Physics.Gravity.GravityTests
import Mixed.Gravity.GravityPremisesOnTheTower

/-!
# The weak equivalence principle for every path, from `GP.chain H`

**Records:** CRY-174, CRY-769
**Shows:**
- Write `H m = chain H (fun s => √(m² + s²)) M`, the model's ray Hamiltonian `N(M/r) · E(|p|/ψ²)` with `E(s) = √(m² + s²)`.
- `chain H scale`: for `m > 0`, `H_m(x, y, p, q) = m · H_1(x, y, p/m, q/m)` (any `M`, any `x y`).
- `deriv_scale_*`: the partial derivatives of `H_m` are those of `H_1` at the rescaled momenta (`∂_p H_m = ∂_p H_1`, `∂_x H_m = m · ∂_x H_1`, and likewise for `q`, `y`).
- `rescaled_solves_mass_one` (main theorem): if `(X, Y, P, Q)` solves Hamilton's equations of `H_m` near `t₀` (`X' = ∂H/∂p`, `Y' = ∂H/∂q`, `P' = -∂H/∂x`, `Q' = -∂H/∂y`, the form of `stage/Equivalence On The chain Pair`), then `(X, Y, P/m, Q/m)` solves Hamilton's equations of `H_1`: the same path `(X, Y)` in the same.
- `motion_independent_of_mass`: the vector field in the variables `(x, y, u, v)`, `u = P/m`, `v = Q/m`, is one and the same for every `m > 0`: `X' = f_X(X,Y,P/m,Q/m)`, `(P/m)' = f_P(X,Y,P/m,Q/m)` with `f` built from `H_1` alone.
**Does not show:**
- Uniqueness of solutions (Picard–Lindelöf) is not used: so no theorem that two trajectories with the same initial data coincide for all times; the second derivative of `X` is not computed (it is the derivative of `f_X` along the state, m-free by 4, but its smoothness is not proved).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.EquivalenceEveryPath

open Filter Topology Real
open Physics.Gravity.TwoRulesGiveSchwarzschild
open TopDown.Statics.Light.LightBending
open Mixed.Gravity.GravityPremisesOnTheTower

/-- The tower's Hamiltonian with `E(s) = √(m² + s²)`. -/
noncomputable abbrev HP (m M : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ :=
  towerH (fun s => √(m ^ 2 + s ^ 2)) M

theorem towerH_scale {m : ℝ} (hm : 0 < m) (M x y p q : ℝ) :
    HP m M x y p q = m * HP 1 M x y (p / m) (q / m) := by
  unfold HP towerH
  dsimp only
  have hrad : rad (p / m) (q / m) = rad p q / m := by
    unfold rad
    rw [div_pow, div_pow, ← add_div, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hm.le]
  rw [hrad]
  set s := rad p q / psi (M / rad x y) ^ 2 with hs
  have : rad p q / m / psi (M / rad x y) ^ 2 = s / m := by rw [hs]; field_simp
  rw [this]
  have h2 : √(m ^ 2 + s ^ 2) = m * √(1 ^ 2 + (s / m) ^ 2) := by
    have : m ^ 2 + s ^ 2 = m ^ 2 * (1 ^ 2 + (s / m) ^ 2) := by field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hm.le]
  rw [h2]; ring

theorem deriv_scale_p {m : ℝ} (hm : 0 < m) (M x y p q : ℝ) :
    deriv (fun p' => HP m M x y p' q) p =
      deriv (fun p' => HP 1 M x y p' (q / m)) (p / m) := by
  have hf : (fun p' => HP m M x y p' q) =
      fun p' => m * ((fun s => HP 1 M x y s (q / m)) (m⁻¹ * p')) := by
    funext p'; rw [towerH_scale hm]; simp [div_eq_inv_mul]
  rw [hf, deriv_const_mul_field']
  show m * deriv (fun p' => (fun s => HP 1 M x y s (q / m)) (m⁻¹ * p')) p = _
  rw [deriv_comp_mul_left m⁻¹ (fun s => HP 1 M x y s (q / m)) p]
  simp [div_eq_inv_mul, hm.ne']

theorem deriv_scale_q {m : ℝ} (hm : 0 < m) (M x y p q : ℝ) :
    deriv (fun q' => HP m M x y p q') q =
      deriv (fun q' => HP 1 M x y (p / m) q') (q / m) := by
  have hf : (fun q' => HP m M x y p q') =
      fun q' => m * ((fun s => HP 1 M x y (p / m) s) (m⁻¹ * q')) := by
    funext q'; rw [towerH_scale hm]; simp [div_eq_inv_mul]
  rw [hf, deriv_const_mul_field']
  show m * deriv (fun q' => (fun s => HP 1 M x y (p / m) s) (m⁻¹ * q')) q = _
  rw [deriv_comp_mul_left m⁻¹ (fun s => HP 1 M x y (p / m) s) q]
  simp [div_eq_inv_mul, hm.ne']

theorem deriv_scale_x {m : ℝ} (hm : 0 < m) (M x y p q : ℝ) :
    deriv (fun x' => HP m M x' y p q) x =
      m * deriv (fun x' => HP 1 M x' y (p / m) (q / m)) x := by
  have hf : (fun x' => HP m M x' y p q) =
      fun x' => m * HP 1 M x' y (p / m) (q / m) := by
    funext x'; exact towerH_scale hm _ _ _ _ _
  rw [hf, deriv_const_mul_field']

theorem deriv_scale_y {m : ℝ} (hm : 0 < m) (M x y p q : ℝ) :
    deriv (fun y' => HP m M x y' p q) y =
      m * deriv (fun y' => HP 1 M x y' (p / m) (q / m)) y := by
  have hf : (fun y' => HP m M x y' p q) =
      fun y' => m * HP 1 M x y' (p / m) (q / m) := by
    funext y'; exact towerH_scale hm _ _ _ _ _
  rw [hf, deriv_const_mul_field']

/-- **Main theorem.** A solution of Hamilton's equations of the tower's `H_m` is, after dividing
the momenta by `m`, a solution of those of `H_1`: the same path in the same time. -/
theorem rescaled_solves_mass_one {m M : ℝ} (hm : 0 < m)
    (X Y P Q : ℝ → ℝ) (t₀ : ℝ)
    (hX : ∀ᶠ t in 𝓝 t₀, HasDerivAt X (deriv (fun p => HP m M (X t) (Y t) p (Q t)) (P t)) t)
    (hY : ∀ᶠ t in 𝓝 t₀, HasDerivAt Y (deriv (fun q => HP m M (X t) (Y t) (P t) q) (Q t)) t)
    (hP : ∀ᶠ t in 𝓝 t₀, HasDerivAt P (-deriv (fun x => HP m M x (Y t) (P t) (Q t)) (X t)) t)
    (hQ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Q (-deriv (fun y => HP m M (X t) y (P t) (Q t)) (Y t)) t) :
    (∀ᶠ t in 𝓝 t₀, HasDerivAt X
      (deriv (fun p => HP 1 M (X t) (Y t) p (Q t / m)) (P t / m)) t) ∧
    (∀ᶠ t in 𝓝 t₀, HasDerivAt Y
      (deriv (fun q => HP 1 M (X t) (Y t) (P t / m) q) (Q t / m)) t) ∧
    (∀ᶠ t in 𝓝 t₀, HasDerivAt (fun t => P t / m)
      (-deriv (fun x => HP 1 M x (Y t) (P t / m) (Q t / m)) (X t)) t) ∧
    (∀ᶠ t in 𝓝 t₀, HasDerivAt (fun t => Q t / m)
      (-deriv (fun y => HP 1 M (X t) y (P t / m) (Q t / m)) (Y t)) t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hX] with t h
    rwa [deriv_scale_p hm] at h
  · filter_upwards [hY] with t h
    rwa [deriv_scale_q hm] at h
  · filter_upwards [hP] with t h
    have := h.div_const m
    rw [deriv_scale_x hm] at this
    convert this using 1
    field_simp
  · filter_upwards [hQ] with t h
    have := h.div_const m
    rw [deriv_scale_y hm] at this
    convert this using 1
    field_simp

/-- The mass-free vector field of the tower's `H_1` in the variables `(x, y, u, v)`. -/
noncomputable def fX (M x y u v : ℝ) : ℝ := deriv (fun p => HP 1 M x y p v) u
noncomputable def fY (M x y u v : ℝ) : ℝ := deriv (fun q => HP 1 M x y u q) v
noncomputable def fU (M x y u v : ℝ) : ℝ := -deriv (fun x' => HP 1 M x' y u v) x
noncomputable def fV (M x y u v : ℝ) : ℝ := -deriv (fun y' => HP 1 M x y' u v) y

/-- Mass does not enter the motion: in `(x, y, P/m, Q/m)` the equations are the same for every
`m > 0`, `m` appearing nowhere. -/
theorem motion_independent_of_mass {m M : ℝ} (hm : 0 < m)
    (X Y P Q : ℝ → ℝ) (t₀ : ℝ)
    (hX : ∀ᶠ t in 𝓝 t₀, HasDerivAt X (deriv (fun p => HP m M (X t) (Y t) p (Q t)) (P t)) t)
    (hY : ∀ᶠ t in 𝓝 t₀, HasDerivAt Y (deriv (fun q => HP m M (X t) (Y t) (P t) q) (Q t)) t)
    (hP : ∀ᶠ t in 𝓝 t₀, HasDerivAt P (-deriv (fun x => HP m M x (Y t) (P t) (Q t)) (X t)) t)
    (hQ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Q (-deriv (fun y => HP m M (X t) y (P t) (Q t)) (Y t)) t) :
    ∀ᶠ t in 𝓝 t₀,
      HasDerivAt X (fX M (X t) (Y t) (P t / m) (Q t / m)) t ∧
      HasDerivAt Y (fY M (X t) (Y t) (P t / m) (Q t / m)) t ∧
      HasDerivAt (fun t => P t / m) (fU M (X t) (Y t) (P t / m) (Q t / m)) t ∧
      HasDerivAt (fun t => Q t / m) (fV M (X t) (Y t) (P t / m) (Q t / m)) t := by
  obtain ⟨h1, h2, h3, h4⟩ := rescaled_solves_mass_one hm X Y P Q t₀ hX hY hP hQ
  filter_upwards [h1, h2, h3, h4] with t a b c d
  exact ⟨a, b, c, d⟩

/-- Two bodies of masses `m₁, m₂ > 0` in the same state per mass at an instant have the same
velocity and the same rate of change of momentum per mass: the mass cancels. -/
theorem same_state_same_rates {m₁ m₂ M : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (X₁ Y₁ P₁ Q₁ X₂ Y₂ P₂ Q₂ : ℝ → ℝ) (t₀ : ℝ)
    (hX₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt X₁ (deriv (fun p => HP m₁ M (X₁ t) (Y₁ t) p (Q₁ t)) (P₁ t)) t)
    (hY₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Y₁ (deriv (fun q => HP m₁ M (X₁ t) (Y₁ t) (P₁ t) q) (Q₁ t)) t)
    (hP₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt P₁ (-deriv (fun x => HP m₁ M x (Y₁ t) (P₁ t) (Q₁ t)) (X₁ t)) t)
    (hQ₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Q₁ (-deriv (fun y => HP m₁ M (X₁ t) y (P₁ t) (Q₁ t)) (Y₁ t)) t)
    (hX₂ : ∀ᶠ t in 𝓝 t₀, HasDerivAt X₂ (deriv (fun p => HP m₂ M (X₂ t) (Y₂ t) p (Q₂ t)) (P₂ t)) t)
    (hY₂ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Y₂ (deriv (fun q => HP m₂ M (X₂ t) (Y₂ t) (P₂ t) q) (Q₂ t)) t)
    (hP₂ : ∀ᶠ t in 𝓝 t₀, HasDerivAt P₂ (-deriv (fun x => HP m₂ M x (Y₂ t) (P₂ t) (Q₂ t)) (X₂ t)) t)
    (hQ₂ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Q₂ (-deriv (fun y => HP m₂ M (X₂ t) y (P₂ t) (Q₂ t)) (Y₂ t)) t)
    (hx : X₁ t₀ = X₂ t₀) (hy : Y₁ t₀ = Y₂ t₀)
    (hp : P₁ t₀ / m₁ = P₂ t₀ / m₂) (hq : Q₁ t₀ / m₁ = Q₂ t₀ / m₂) :
    deriv X₁ t₀ = deriv X₂ t₀ ∧ deriv Y₁ t₀ = deriv Y₂ t₀ ∧
    deriv (fun t => P₁ t / m₁) t₀ = deriv (fun t => P₂ t / m₂) t₀ ∧
    deriv (fun t => Q₁ t / m₁) t₀ = deriv (fun t => Q₂ t / m₂) t₀ := by
  obtain ⟨a1, b1, c1, d1⟩ := (motion_independent_of_mass h₁ X₁ Y₁ P₁ Q₁ t₀ hX₁ hY₁ hP₁ hQ₁).self_of_nhds
  obtain ⟨a2, b2, c2, d2⟩ := (motion_independent_of_mass h₂ X₂ Y₂ P₂ Q₂ t₀ hX₂ hY₂ hP₂ hQ₂).self_of_nhds
  rw [a1.deriv, a2.deriv, b1.deriv, b2.deriv, c1.deriv, c2.deriv, d1.deriv, d2.deriv, hx, hy, hp, hq]
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms rescaled_solves_mass_one
#print axioms same_state_same_rates

end Mixed.Gravity.EquivalenceEveryPath
