import TopDown.Horizon.HorizonEntropy

/-!
# Temperature as a ratio of ways, and the wall cell by cell (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-011, WAL-013, WAL-015, WAL-033, WAL-038
**Shows:**
- Formalises top-down statements including ways_up, ways_down, ways_down_ratio, up_down_inverse, clock_times_inverse, log_clock_is_slope.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Before using 'temperature' say which weight is meant. The older theorems are kept and marked (25 Nov); that (ii) is exactly N^q is not proven (only for large counts).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.HorizonCells

open Real

/-! ## Part A -/

/-- BOTTOM. One more bit: `C(n, m+1)·(m+1) = C(n, m)·(n − m)` (Thermo's `boltzmann_step`). -/
theorem ways_up (n m : ℕ) : n.choose (m + 1) * (m + 1) = n.choose m * (n - m) :=
  Thermodynamics.boltzmann_step n m

/-- BOTTOM. One bit fewer (a tick given back): `C(n, m−1)·(n − m + 1) = C(n, m)·m`. -/
theorem ways_down (n m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ n) :
    n.choose (m - 1) * (n - m + 1) = n.choose m * m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := Thermodynamics.boltzmann_step n k
  have e : n - (k + 1) + 1 = n - k := by omega
  simp only [Nat.add_sub_cancel, e]
  rw [h]

/-- BOTTOM. So one bit fewer changes the number of ways by `m/(n − m + 1)`. -/
theorem ways_down_ratio (n m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ n) :
    (n.choose (m - 1) : ℝ) / (n.choose m : ℝ) = (m : ℝ) / ((n : ℝ) - m + 1) := by
  have h := ways_down n m h1 h2
  have hc : (n.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h2).ne'
  have hd : ((n : ℝ) - m + 1) ≠ 0 := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  have h' : (n.choose (m - 1) : ℝ) * ((n : ℝ) - m + 1) = (n.choose m : ℝ) * m := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    rw [Nat.cast_sub h2] at this
    exact this
  rw [div_eq_div_iff hc hd]
  linarith

/-- BOTTOM. The factor for one more bit at `m − 1`, `(n − (m−1))/m`, times the factor for one bit
fewer at `m`, `m/(n − m + 1)`, is one: the two are exact inverses. -/
theorem up_down_inverse (n m : ℝ) (h1 : 1 ≤ m) (h2 : m ≤ n) :
    (n - (m - 1)) / m * (m / (n - m + 1)) = 1 := by
  have hm : m ≠ 0 := by linarith
  have hd : n - m + 1 ≠ 0 := by linarith
  have e : n - (m - 1) = n - m + 1 := by ring
  rw [e]; field_simp

/-- BOTTOM. In shares: the factor for one more bit is the clock `α/ω`, for one more tick `ω/α`;
their product is one. -/
theorem clock_times_inverse (α ω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) : α / ω * (ω / α) = 1 := by
  field_simp

/-- BOTTOM. The logarithm of the clock is the slope of the entropy of a draw. -/
theorem log_clock_is_slope (α ω : ℝ) (hα : 0 < α) (hω : 0 < ω) (hb : α + ω = 1) :
    HasDerivAt binEntropy (log (α / ω)) ω := by
  rw [← Thermodynamics.entropy_slope_is_potential α ω hα hω hb]
  exact Thermodynamics.entropy_slope ω hω.ne' (by linarith)

/-- A cell's heat temperature: bits over ticks, `ω/α`. -/
noncomputable def temp (α ω : ℝ) : ℝ := ω / α

/-- BOTTOM. Temperature times clock is one at every cell. -/
theorem temp_times_clock (α ω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) : temp α ω * (α / ω) = 1 := by
  unfold temp; field_simp

/-- BOTTOM. So the number `T α/ω` of Tolman's balance is one, not free. -/
theorem far_number_is_one (α ω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) : temp α ω * α / ω = 1 := by
  unfold temp; field_simp

/-- TEXTBOOK premise (Boltzmann's weight, as in `Thermodynamics.tolman_balance`). Two cells, each at its
own `temp`, give light of one phase per step the same weight: they are in balance. -/
theorem all_cells_balance (E αA ωA αB ωB : ℝ) (hE : E ≠ 0) (h1 : αA ≠ 0) (h2 : ωA ≠ 0)
    (h3 : αB ≠ 0) (h4 : ωB ≠ 0) :
    exp (-(E * ωA / αA) / temp αA ωA) = exp (-(E * ωB / αB) / temp αB ωB) := by
  have tA : temp αA ωA ≠ 0 := by unfold temp; exact div_ne_zero h2 h1
  have tB : temp αB ωB ≠ 0 := by unfold temp; exact div_ne_zero h4 h3
  rw [Thermodynamics.tolman_balance E αA ωA αB ωB _ _ hE h1 h2 h3 h4 tA tB,
    far_number_is_one αA ωA h1 h2, far_number_is_one αB ωB h3 h4]

/-- BOTTOM. In flat space, `α = ω`, the temperature is one. -/
theorem temp_flat (a : ℝ) (ha : a ≠ 0) : temp a a = 1 := by
  unfold temp; exact div_self ha

/-- BOTTOM. For one body, `α = (1−u)/2`, `ω = (1+u)/2`: `temp = (1+u)/(1−u)`. -/
theorem temp_one_body (u : ℝ) (hu : u ≠ 1) : temp ((1 - u) / 2) ((1 + u) / 2) = (1 + u) / (1 - u) := by
  have h : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  unfold temp; field_simp

/-- BOTTOM. `q` bits of heat at a cell make `q × clock` of entropy (`Membrane.entropy_made`
with the far temperature one). -/
theorem entropy_made_far_one (q α ω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) :
    q / temp α ω = q * (α / ω) := by
  unfold temp
  have := Membrane.entropy_made q α ω 1 hα hω one_ne_zero
  rw [one_mul, div_one] at this
  exact this

/-! ## Part B -/

/-- BOTTOM. `M = A κ/(4π)` with `A = 16πM²`, `κ = 1/(4M)` (`Membrane.wall_sum`): each unit of the
wall's area carries the share `κ/(4π)` of the mass. -/
theorem mass_share (M : ℝ) (hM : M ≠ 0) :
    16 * π * M ^ 2 * (1 / (4 * M)) / (4 * π) = M ∧
      M / (16 * π * M ^ 2) = 1 / (4 * M) / (4 * π) := by
  have hp : π ≠ 0 := pi_ne_zero
  have e := Membrane.wall_sum M hM
  constructor
  · rw [← e]; field_simp; ring
  · field_simp; ring

/-- BOTTOM. The heat a tick through the wall, `πM/8` (`Membrane.heat_through_sphere` with
`A = M/2`), over the area `16πM²` is `κ/32` a unit of area. -/
theorem heat_share (M : ℝ) (hM : M ≠ 0) :
    1 / 8 * ((M / 2) / (2 * (M / 2) ^ 2)) * (4 * π * (M / 2) ^ 2) = π * M / 8 ∧
      π * M / 8 / (16 * π * M ^ 2) = 1 / (4 * M) / 32 := by
  have hp : π ≠ 0 := pi_ne_zero
  constructor
  · rw [Membrane.heat_through_sphere (M / 2) (M / 2) (by positivity)]; ring
  · field_simp; ring

/-- BOTTOM. The project's mass is `8/π` times the heat a tick; per unit of area,
`8/π × κ/32 = κ/(4π)`. -/
theorem heat_to_mass_share (κ : ℝ) : 8 / π * (κ / 32) = κ / (4 * π) := by
  have hp : π ≠ 0 := pi_ne_zero
  field_simp; ring

/-- BOTTOM. With `S = s A`: `T∞ s A = M/2` is `T∞ s = κ/(8π)`, half the mass share of a unit of
area. No `c` is needed. -/
theorem local_temp_entropy (M T s : ℝ) (hM : M ≠ 0) :
    T * s * (16 * π * M ^ 2) = M / 2 ↔ T * s = 1 / (4 * M) / (8 * π) := by
  have hp : π ≠ 0 := pi_ne_zero
  have hA : 16 * π * M ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    field_simp
    have : T * s = M / 2 / (16 * π * M ^ 2) := by rw [← h]; field_simp
    rw [this]; field_simp; ring
  · intro h; rw [h]; field_simp; ring

/-- TEXTBOOK premise (the first law, `T∞ S'(M) = 1`). If every wall has the same entropy `s` a unit
of area, `S(x) = s·16πx²`, then `T∞ = 1/(32π s M) = κ/(8π s)`: the far temperature goes as the pull,
with `c = 1/(8πs)`. -/
theorem alike_gives_pull (s M T d : ℝ) (S : ℝ → ℝ) (hs : 0 < s) (hM : 0 < M)
    (hSdef : S = fun x => s * (16 * π * x ^ 2)) (hd : HasDerivAt S d M) (hlaw : T * d = 1) :
    T = 1 / (32 * π * s * M) ∧ T = 1 / (8 * π * s) * (1 / (4 * M)) := by
  have hp : π ≠ 0 := pi_ne_zero
  have h0 : HasDerivAt S (s * (16 * π * (2 * M))) M := by
    rw [hSdef]
    have := ((hasDerivAt_pow 2 M).const_mul (16 * π)).const_mul s
    convert this using 1; push_cast; ring
  have hdd : d = s * (16 * π * (2 * M)) := hd.unique h0
  rw [hdd] at hlaw
  have hT : T = 1 / (32 * π * s * M) := by
    have hne : 32 * π * s * M ≠ 0 := by positivity
    field_simp
    linarith
  refine ⟨hT, ?_⟩
  rw [hT]; field_simp; ring

/-- TEXTBOOK premise (first law). Conversely, `T∞ = cκ`, i.e. the slope `4x/c` at every `x`, with
`S 0 = 0`, gives `S(M) = (1/(8πc))·16πM²`: one `s = 1/(8πc)` for every wall
(`HorizonEntropy.family_unique`). -/
theorem pull_gives_alike (c : ℝ) (S : ℝ → ℝ) (hc : c ≠ 0) (hS : ∀ x, HasDerivAt S (4 * x / c) x)
    (h0 : S 0 = 0) (M : ℝ) : S M = 1 / (8 * π * c) * (16 * π * M ^ 2) := by
  have hp : π ≠ 0 := pi_ne_zero
  rw [HorizonEntropy.family_unique c S hS h0 M]
  field_simp; ring

/-- BOTTOM. At one mass `M > 0` and `s > 0`: the first law `T∞ · 32π s M = 1` holds exactly when
`T∞ = cκ` with `c = 1/(8πs)`. -/
theorem alike_iff_pull (s M T : ℝ) (hs : 0 < s) (hM : 0 < M) :
    T * (32 * π * s * M) = 1 ↔ T = 1 / (8 * π * s) * (1 / (4 * M)) := by
  have hp : 0 < π := pi_pos
  constructor
  · intro h
    have hne : 32 * π * s * M ≠ 0 := by positivity
    have : T = 1 / (32 * π * s * M) := by field_simp; linarith
    rw [this]; field_simp; ring
  · intro h; rw [h]; field_simp; ring

/-- BOTTOM. `s = 1/(8πc)` is a quarter exactly when `c = 1/(2π)` (as `HorizonEntropy.quarter_iff`). -/
theorem quarter_s_iff (c : ℝ) (hc : c ≠ 0) : 1 / (8 * π * c) = 1 / 4 ↔ c = 1 / (2 * π) := by
  have h := HorizonEntropy.quarter_iff 1 c one_ne_zero hc
  simpa using h

/-- BOTTOM. With a Planck area `g` cell areas and `s = 1/4`: a wall cell holds `1/(4g)` nats and
the mass share `κ/(4πg)`; with `T∞ = κ/(2π)` that share is `2 T∞ × (entropy of the cell)`. -/
theorem per_cell (κ g : ℝ) (hg : g ≠ 0) :
    1 / 4 / g = 1 / (4 * g) ∧ κ / (4 * π) / g = κ / (4 * π * g) ∧
      κ / (4 * π * g) = 2 * (κ / (2 * π)) * (1 / (4 * g)) := by
  have hp : π ≠ 0 := pi_ne_zero
  refine ⟨by field_simp, by field_simp, by field_simp⟩

/-- BOTTOM. No `s > 0` makes `1/(32π s M) = 1` at two different masses: the wall's far temperature
is not the far cells' own `temp = ω/α`, which is one for every body. It is a second number. -/
theorem crystal_temp_not_far (M₁ M₂ : ℝ) (h1 : 0 < M₁) (h2 : 0 < M₂) (hne : M₁ ≠ M₂) :
    ¬ ∃ s : ℝ, 0 < s ∧ 1 / (32 * π * s * M₁) = 1 ∧ 1 / (32 * π * s * M₂) = 1 := by
  rintro ⟨s, hs, e1, e2⟩
  have hp : 0 < π := pi_pos
  have a1 : 32 * π * s * M₁ = 1 := by
    have hne1 : 32 * π * s * M₁ ≠ 0 := by positivity
    field_simp at e1; linarith
  have a2 : 32 * π * s * M₂ = 1 := by
    have hne2 : 32 * π * s * M₂ ≠ 0 := by positivity
    field_simp at e2; linarith
  have hk : 0 < 32 * π * s := by positivity
  apply hne
  have : 32 * π * s * M₁ = 32 * π * s * M₂ := by rw [a1, a2]
  exact mul_left_cancel₀ hk.ne' this

/-- BOTTOM, identities only, no claim about cause. The heat a tick of a unit of wall area is
`κ/32 = (π/16)·(κ/(2π))`; in mass units (`× 8/π`) it is `(κ/(2π))/2`. -/
theorem heat_in_temp (κ : ℝ) :
    κ / 32 = π / 16 * (κ / (2 * π)) ∧ 8 / π * (κ / 32) = κ / (2 * π) / 2 := by
  have hp : π ≠ 0 := pi_ne_zero
  constructor <;> field_simp <;> ring

end TopDown.Horizon.HorizonCells
