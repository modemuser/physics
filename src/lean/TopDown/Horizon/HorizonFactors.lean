import TopDown.Horizon.HorizonCells

/-!
# Where the factors of the wall come from (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-031, WAL-035, WAL-039, WAL-056
**Shows:**
- Formalises top-down statements including hop_share, ruler_times_clock, thirty_two_local, wall_one_number, thirty_two_far, slope_at_wall.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- That all readings of a horizon are functions of the boosted place. The route by ways (WAL-050) gets κ/(2π) as a consequence, given W and R.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.HorizonFactors

open Real

/-! ## Item 1: the 1/32 -/

/-- BOTTOM (algebra with `q` a letter). A hop that spreads a slope evenly over `q` links carries
`1/q` of it on each; with the eight links of the lattice, `1/8`. The geometry is the lattice's. -/
theorem hop_share (q d : ℝ) (hq : q ≠ 0) : d / q = 1 / q * d ∧ (1 : ℝ) / 8 * d = d / 8 := by
  constructor
  · field_simp
  · ring

/-- BOTTOM. The four of `4αω` is ruler times clock: `(2ω)²·(α/ω) = 4αω`. -/
theorem ruler_times_clock (α ω : ℝ) (hω : ω ≠ 0) : (2 * ω) ^ 2 * (α / ω) = 4 * α * ω := by
  field_simp; ring

/-- BOTTOM. Per local tick, `32 = 8 × 4`: `(1/8)·dα/(4αω) = (1/32)·dα/(αω)`, and it is the
`Membrane.flux_in_nodes` count. -/
theorem thirty_two_local (α ω dα : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) :
    1 / 8 * dα / (4 * α * ω) = 1 / 32 * dα / (α * ω) ∧
      1 / 8 * ((2 * ω) ^ 2 * dα) / (2 * ω) ^ 4 / (α / ω) = 1 / 8 * dα / (4 * α * ω) := by
  constructor
  · field_simp; ring
  · rw [Membrane.flux_in_nodes α ω dα hα hω]; field_simp; ring

/-- BOTTOM. Next to a wall, `α = κℓ`, `ω = 1`, slope `κ`: crossing bits times the nodes to the
wall are `1/32` for every wall (`Membrane.wall_flux`). -/
theorem wall_one_number (κ ℓ : ℝ) (hκ : κ ≠ 0) (hℓ : ℓ ≠ 0) :
    1 / 8 * κ / (4 * (κ * ℓ) * 1) * ℓ = 1 / 32 := by
  rw [← Membrane.wall_flux κ ℓ hκ hℓ]; field_simp; ring

/-- BOTTOM. Per far tick and per unit of wall area: the slope per coordinate length is `L·d`
(`d` per unit length), the area is `L²` coordinate areas, so the hop gives `(1/8)·d/L`. At the
wall `L = (1+1)² = 4` and `d = κ`: `κ/32`. The `4` is the ruler alone. -/
theorem thirty_two_far (L d κ : ℝ) (hL : L ≠ 0) :
    1 / 8 * (L * d) / L ^ 2 = 1 / 8 * d / L ∧ ((1 : ℝ) + 1) ^ 2 = 4 ∧ 1 / 8 * κ / 4 = κ / 32 := by
  refine ⟨?_, by norm_num, by ring⟩
  field_simp

/-- BOTTOM. The tick share of one body, `α(r) = (1 − M/(2r))/2`, has the slope `M/(4r²)`; at
`r = M/2` this is `1/M`. -/
theorem slope_at_wall (M r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => (1 - M / (2 * x)) / 2) (M / (4 * r ^ 2)) r ∧
      (M ≠ 0 → M / (4 * (M / 2) ^ 2) = 1 / M) := by
  constructor
  · have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
    have h2 := ((h1.const_mul (M / 2)).const_sub 1).div_const 2
    have e : (fun x : ℝ => (1 - M / (2 * x)) / 2) = fun x => (1 - M / 2 * x⁻¹) / 2 := by
      funext x; rw [div_mul_eq_div_div, div_eq_mul_inv (M / 2)]
    rw [e]
    convert h2 using 1
    field_simp; ring
  · intro hM; field_simp; ring

/-- BOTTOM. The route through the wall's own numbers: slope `1/M`, the hop's `1/8`, the wall's
area `16 = (1+1)⁴` times the coordinate area: `(1/8)(1/M)/16 = 1/(128M) = κ/32`, `κ = 1/(4M)`. -/
theorem wall_route (M : ℝ) (hM : M ≠ 0) :
    ((1 : ℝ) + 1) ^ 4 = 16 ∧ 1 / 8 * (1 / M) / 16 = 1 / (128 * M) ∧
      1 / (128 * M) = 1 / (4 * M) / 32 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> field_simp <;> ring

/-! ## Item 2: π/16 -/

/-- BOTTOM, identities. With temperature counted in turns (`κ` a turn), the heat of a unit of wall
is `κ/32`; the `π/16` is the `2π` of one turn over `32`. -/
theorem pi_over_sixteen (κ : ℝ) :
    κ / 32 = 2 * π / 32 * (κ / (2 * π)) ∧ 2 * π / 32 = π / 16 := by
  have hp : π ≠ 0 := pi_ne_zero
  constructor
  · field_simp
  · ring

/-! ## Item 3: the first half -/

/-- BOTTOM for the share `κ/(4π)` (`HorizonCells.mass_share`, Gauss); TEXTBOOK for reading
`κ/(2π)` as the temperature. Their ratio is a half: a full turn over a sphere's whole angle, and
`4π` is two full turns. -/
theorem share_over_temp (κ : ℝ) :
    κ / (4 * π) = 1 / 2 * (κ / (2 * π)) ∧ 4 * π = 2 * (2 * π) := by
  have hp : π ≠ 0 := pi_ne_zero
  constructor
  · field_simp; ring
  · ring

/-! ## Item 4: the second half and the quarter -/

/-- BOTTOM. `S(M) = s·16πM²` has the slope `2S/M`: the entropy goes as the square of the mass. -/
theorem area_entropy_slope (s M : ℝ) :
    HasDerivAt (fun x : ℝ => s * (16 * π * x ^ 2)) (2 * (s * (16 * π * M ^ 2)) / M) M := by
  have h := ((hasDerivAt_pow 2 M).const_mul (16 * π)).const_mul s
  convert h using 1
  field_simp; push_cast; ring

/-- TEXTBOOK premise (first law `T·S' = 1`). With the slope `2S/M`, `T·S = M/2`. -/
theorem first_law_half (T S M : ℝ) (hM : M ≠ 0) (hlaw : T * (2 * S / M) = 1) : T * S = M / 2 := by
  field_simp at hlaw ⊢
  linarith

/-- TEXTBOOK premises (the temperature `κ/(2π)`; `T·s = share/2` from `first_law_half` and
`HorizonCells.local_temp_entropy`). With the share `κ/(4π)`, `s = 1/4`: one half from "a turn is half
a sphere's angle", one from "entropy goes as the square of the mass". -/
theorem quarter_is_half_times_half (κ T share s : ℝ) (hκ : κ ≠ 0)
    (hT : T = κ / (2 * π)) (hshare : share = κ / (4 * π)) (hlaw : T * s = share / 2) :
    s = 1 / 4 ∧ share / T = 1 / 2 := by
  have hp : π ≠ 0 := pi_ne_zero
  subst hT hshare
  constructor
  · field_simp at hlaw
    linarith
  · field_simp; ring

/-- TEXTBOOK premise (first law `T·S' = 1`). If the entropy went as `c·M^p` (`p ≥ 1` whole), the
factor would be `1/p`: `T·S = M/p`. The square gives the half. -/
theorem power_law_factor (T c M : ℝ) (p : ℕ) (hp : 1 ≤ p)
    (hlaw : T * ((p : ℝ) * c * M ^ (p - 1)) = 1) :
    HasDerivAt (fun x : ℝ => c * x ^ p) ((p : ℝ) * c * M ^ (p - 1)) M ∧
      T * (c * M ^ p) = M / p := by
  constructor
  · have h := (hasDerivAt_pow p M).const_mul c
    convert h using 1; ring
  · have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hlaw
    rw [pow_succ]
    field_simp
    linear_combination M * hlaw

/-! ## Item 5: the lattice's part -/

/-- BOTTOM. Heat to mass is `× 8/π` and cancels the hop's `1/8`: `(8/π)(κ/32) = κ/(4π)`
(`HorizonCells.heat_to_mass_share`). The `8/π` is `Membrane.heat_through_sphere`'s `πM/8` turned
round, so this holds by construction. -/
theorem lattice_cancels (κ M : ℝ) :
    8 / π * (κ / 32) = κ / (4 * π) ∧ 8 / π * (π * M / 8) = M := by
  have hp : π ≠ 0 := pi_ne_zero
  refine ⟨HorizonCells.heat_to_mass_share κ, ?_⟩
  field_simp

/-! ## Item 6: small numbers -/

/-- BOTTOM, arithmetic only, no claim of cause: links × tables, links × tables × kinds, links ×
entries of one table, tables × entries. -/
theorem small_products :
    (8 : ℕ) * 2 = 16 ∧ (8 : ℕ) * 2 * 2 = 32 ∧ (8 : ℕ) * 4 = 32 ∧ (4 : ℕ) * 4 = 16 := by
  decide

/-! ## Item 7: the smallest wall -/

/-- BOTTOM. The continuum wall area of the smallest body, far mass `4/(πG₀)` cells
(`Membrane.smallest_mass`): `16π·(4/(πG₀))² = 256/(πG₀²)` cell areas. -/
theorem smallest_wall_area (G₀ : ℝ) (hG : G₀ ≠ 0) :
    16 * π * (4 / (π * G₀)) ^ 2 = 256 / (π * G₀ ^ 2) := by
  have hp : π ≠ 0 := pi_ne_zero
  field_simp; ring

/-- BOTTOM (numbers). For `1.393 < G₀ < 1.394` that area lies between `41` and `43` cell areas:
about 42 cells for a body of one cell, so the continuum formulas say nothing about one cell. -/
theorem smallest_wall_cells (G₀ : ℝ) (h1 : 1.393 < G₀) (h2 : G₀ < 1.394) :
    41 < 16 * π * (4 / (π * G₀)) ^ 2 ∧ 16 * π * (4 / (π * G₀)) ^ 2 < 43 := by
  have hG : G₀ ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
  rw [smallest_wall_area G₀ hG]
  have p1 := pi_gt_d2
  have p2 := pi_lt_d2
  have g1 : (1.940449 : ℝ) < G₀ ^ 2 := by nlinarith
  have g2 : G₀ ^ 2 < (1.943236 : ℝ) := by nlinarith
  have hpos : 0 < π * G₀ ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-! ## Item 8: what one unit of wall shows in one full turn -/

/-- BOTTOM, identities given the turn time `2π/κ` (`HorizonEntropy.period_inverse`). In one full turn
a unit of wall makes `(κ/32)·(2π/κ) = π/16` of heat, the same for every wall whatever its mass. -/
theorem heat_per_turn (κ : ℝ) (hκ : κ ≠ 0) :
    κ * (2 * π / κ) = 2 * π ∧ κ / 32 * (2 * π / κ) = π / 16 := by
  have hp : π ≠ 0 := pi_ne_zero
  refine ⟨(HorizonEntropy.period_inverse κ hκ).1, ?_⟩
  field_simp; ring

/-- BOTTOM, identities. For the whole wall: the heat a tick `πM/8` times the turn time `2π/κ`,
`κ = 1/(4M)`, is `π²M²`; and the per-unit `π/16` times the area `16πM²` is the same. -/
theorem whole_wall_per_turn (M : ℝ) (hM : M ≠ 0) :
    π * M / 8 * (2 * π / (1 / (4 * M))) = π ^ 2 * M ^ 2 ∧
      π / 16 * (16 * π * M ^ 2) = π ^ 2 * M ^ 2 := by
  constructor
  · field_simp; ring
  · ring

/-- TEXTBOOK premises (`T = κ/(2π)`; `T·s = share/2`). In mass units a unit of wall shows
`(8/π)(π/16) = 1/2`, that is share `κ/(4π)` times the turn time `2π/κ`; and `s` is half of it:
the entropy of a unit of wall is half of what it shows, in mass times time, in one full turn. -/
theorem entropy_half_of_shown (κ T share s : ℝ) (hκ : κ ≠ 0)
    (hT : T = κ / (2 * π)) (hshare : share = κ / (4 * π)) (hlaw : T * s = share / 2) :
    8 / π * (π / 16) = 1 / 2 ∧ share * (2 * π / κ) = 1 / 2 ∧
      s = 1 / 2 * (share * (2 * π / κ)) := by
  have hp : π ≠ 0 := pi_ne_zero
  have hs := (quarter_is_half_times_half κ T share s hκ hT hshare hlaw).1
  have hsh : share * (2 * π / κ) = 1 / 2 := by rw [hshare]; field_simp; ring
  refine ⟨by field_simp; ring, hsh, ?_⟩
  rw [hsh, hs]; norm_num

/-- BOTTOM, algebra given `Membrane.two_masses` (a bit of heat is worth `8/(πg)` of phase). A wall
cell shows `(π/16)·8/(πg) = 1/(2g)` of phase in one turn; its entropy `1/(4g)`
(`HorizonCells.per_cell`) is half of that; with `g = 8/(π²G₀)`, `1/(2g) = π²G₀/16`. -/
theorem cell_phase_per_turn (g G₀ : ℝ) (hg : g ≠ 0) (hG : G₀ ≠ 0) :
    π / 16 * (8 / (π * g)) = 1 / (2 * g) ∧ 1 / (4 * g) = 1 / 2 * (1 / (2 * g)) ∧
      1 / (2 * (8 / (π ^ 2 * G₀))) = π ^ 2 * G₀ / 16 := by
  have hp : π ≠ 0 := pi_ne_zero
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

end TopDown.Horizon.HorizonFactors
