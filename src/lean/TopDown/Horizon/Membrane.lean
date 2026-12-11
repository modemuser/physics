import TopDown.Cosmos.SwellingWorld

/-!
# The membrane (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-055, BOT-220, STA-004, STA-064, STA-065, WAL-002, WAL-003, WAL-005, WAL-011, WAL-028, WAL-029, WAL-030, WAL-031, WAL-056, WAL-057, WAL-058, WAL-063
**Shows:**
- Formalises top-down statements including inside_alone, outside_step, outside_from_reading, inside_clock, wall_shows_inside, horizon_area.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Re-derivation on a general net.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.Membrane

open TopDown.Cosmos.SwellingWorld

variable {I O R : Type*}

/-- Inside and outside after `n` steps. The inside steps by `g`; the outside by `f`, from its own
state and the wall's reading of the inside. -/
def run (g : I → I) (read : I → R) (f : O → R → O) (i0 : I) (o0 : O) : ℕ → I × O
  | 0 => (i0, o0)
  | n + 1 => (g (run g read f i0 o0 n).1, f (run g read f i0 o0 n).2 (read (run g read f i0 o0 n).1))

/-- **The inside goes its own way.** -/
theorem inside_alone (g : I → I) (read : I → R) (f : O → R → O) (i0 : I) (o0 : O) (n : ℕ) :
    (run g read f i0 o0 n).1 = g^[n] i0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show g (run g read f i0 o0 n).1 = g^[n + 1] i0
    rw [ih, Function.iterate_succ_apply']

/-- The outside's next step. -/
theorem outside_step (g : I → I) (read : I → R) (f : O → R → O) (i0 : I) (o0 : O) (n : ℕ) :
    (run g read f i0 o0 (n + 1)).2 = f (run g read f i0 o0 n).2 (read (g^[n] i0)) := by
  show f (run g read f i0 o0 n).2 (read (run g read f i0 o0 n).1) = _
  rw [inside_alone]

/-- **A box can be used unopened.** Two insides that show the same at the wall at every step give
the same outside at every step. -/
theorem outside_from_reading {I' : Type*} (g : I → I) (read : I → R) (g' : I' → I') (read' : I' → R)
    (f : O → R → O) (i0 : I) (i0' : I') (o0 : O)
    (h : ∀ n, read (g^[n] i0) = read' (g'^[n] i0')) (n : ℕ) :
    (run g read f i0 o0 n).2 = (run g' read' f i0' o0 n).2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [outside_step, outside_step, ih, h n]

/-- **The inside's clock seen from outside.** -/
theorem inside_clock (φ : ℝ) : boostT φ 0 1 / boostE φ 0 1 = Real.tanh φ := by
  unfold boostT boostE
  rw [Real.tanh_eq_sinh_div_cosh]; simp

/-- **A wall cell shows the inside:** the heat rule with no rule put in. `aτ`, `aη` arrive; `w` is
the inside's share of bits. -/
theorem wall_shows_inside (aτ aη w : ℝ) (hB : aτ + aη ≠ 0) :
    (aτ + aη) * w - aη = (aτ + aη) * (w - aη / (aτ + aη)) := by
  field_simp

/-- The area of the wall that reads everything, counted in nodes. -/
theorem horizon_area (M : ℝ) :
    4 * Real.pi * (M / 2) ^ 2 * ((2 * (1 : ℝ)) ^ 2) ^ 2 = 4 * Real.pi * (2 * M) ^ 2 := by ring

/-- The heat of a matter cell with the share `k`. -/
theorem heat_of_share (k c h a : ℝ) (hk : k ≠ 0) (hh : h ≠ 0) (h1 : h = k * a)
    (h2 : a = 1 / 2 - c * h) : 1 / h = 2 / k + 2 * c := by
  have ha : a = h / k := by rw [h1]; field_simp
  rw [ha] at h2
  field_simp at h2 ⊢
  linarith

/-- **The share is a ratio of two sizes.** -/
theorem share_is_scale (k c h h₁ b : ℝ) (_hk : k ≠ 0) (_hh : h ≠ 0) (hh₁ : h₁ ≠ 0)
    (e : 1 / h = 2 / k + 2 * c) (e₁ : 1 / h₁ = 2 / 1 + 2 * c) (hb : h = h₁ / b) (hb0 : b ≠ 0) :
    1 / k - 1 = (b - 1) / (2 * h₁) := by
  have e2 : 1 / h = b / h₁ := by rw [hb]; field_simp
  have e3 : b / h₁ = b * (1 / h₁) := by ring
  rw [e2, e3, e₁] at e
  have e4 : 1 / (2 * h₁) = (1 / h₁) / 2 := by field_simp
  have e5 : (b - 1) / (2 * h₁) = (b - 1) * (1 / (2 * h₁)) := by ring
  rw [e5, e4, e₁]
  have : 2 / k = 2 * (1 / k) := by ring
  rw [this] at e
  linarith

/-- **Drawn again.** With `s = 1/k − 1 = (b − 1) g`, the share for `c b` is `c s + (c − 1) g`. -/
theorem drawn_again (g b c : ℝ) : (c * b - 1) * g = c * ((b - 1) * g) + (c - 1) * g := by ring

/-- **One-way is the mark.** A cell with `k = 1`: ticks `(1 − 1) a = 0`, bits everything. -/
theorem one_way_is_the_mark (aτ aη : ℝ) :
    (1 - 1) * aτ = 0 ∧ aη + 1 * aτ = aτ + aη := by
  constructor <;> ring

/-- The share of ticks is nothing exactly at `u = 1`. -/
theorem wall_place (u : ℝ) : (1 - u) / 2 = 0 ↔ u = 1 := by
  constructor <;> intro h <;> linarith

/-- **The inside is the outside in a mirror.** -/
theorem inside_is_mirror (u : ℝ) (hu : u ≠ 0) (hu1 : 1 + u ≠ 0) :
    (1 + 1 / u) / 2 = ((1 + u) / 2) / u ∧ (1 - 1 / u) / 2 = -((1 - u) / 2) / u ∧
      (1 - 1 / u) / 2 + (1 + 1 / u) / 2 = 1 ∧
      ((1 - 1 / u) / 2) / ((1 + 1 / u) / 2) = -(((1 - u) / 2) / ((1 + u) / 2)) := by
  have h2 : u + 1 ≠ 0 := by rwa [add_comm] at hu1
  refine ⟨by field_simp; ring, by field_simp; ring, by ring, ?_⟩
  field_simp
  ring

/-- **The inside is as large as the outside.** `r' = r u²` is `(M/2)²/r` when `u = M/2r`. -/
theorem inside_same_size (r u : ℝ) (hu : u ≠ 0) :
    (r * u ^ 2) * (1 + 1 / u) ^ 2 = r * (1 + u) ^ 2 := by
  field_simp
  ring

/-- **Every level is a wall:** with the tick share `(1 − A/r)/2` the slope times the area of the
sphere does not depend on the sphere. -/
theorem every_level_a_wall (A r : ℝ) (hr : r ≠ 0) :
    A / (2 * r ^ 2) * (4 * Real.pi * r ^ 2) = 2 * Real.pi * A := by
  field_simp
  ring

/-- The rise of the clock per node at the wall: `M/(r²(1+u)⁴)` at `r = M/2`, `u = 1`. -/
theorem wall_pull (M : ℝ) (hM : M ≠ 0) : M / ((M / 2) ^ 2 * (1 + 1) ^ 4) = 1 / (4 * M) := by
  field_simp
  ring

/-- That rate times the wall's area over `4π` is the mass. -/
theorem wall_sum (M : ℝ) (hM : M ≠ 0) :
    1 / (4 * M) * (4 * Real.pi * (2 * M) ^ 2) / (4 * Real.pi) = M := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **The first law at the wall.** The area `16π M²` changes by `32π M` per unit of mass. -/
theorem wall_first_law (M : ℝ) (hM : M ≠ 0) : 1 / (4 * M) / (8 * Real.pi) * (32 * Real.pi * M) = 1 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **Every wall looks alike from near by.** If the clock is `κ ℓ` and temperature times clock is
one number `T∞`, then temperature times the nodes to the wall is `T∞/κ`. -/
theorem near_wall_alike (κ ℓ T Tfar : ℝ) (hκ : κ ≠ 0) (hbal : T * (κ * ℓ) = Tfar) :
    T * ℓ = Tfar / κ := by
  field_simp
  linarith

/-- The heat through any sphere. -/
theorem heat_through_sphere (A r : ℝ) (hr : r ≠ 0) :
    1 / 8 * (A / (2 * r ^ 2)) * (4 * Real.pi * r ^ 2) = Real.pi * A / 4 := by
  field_simp
  ring

/-- The crossing bits per node of area and per local tick. `dα` is the slope of `α` per node;
the slope per cell is `(2ω)² dα`, a node of area is `1/(2ω)⁴` of a cell's, the clock is `α/ω`. -/
theorem flux_in_nodes (α ω dα : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) :
    1 / 8 * ((2 * ω) ^ 2 * dα) / (2 * ω) ^ 4 / (α / ω) = 1 / 32 * dα / (α * ω) := by
  field_simp
  ring

/-- **One number for every wall.** -/
theorem wall_flux (κ ℓ : ℝ) (hκ : κ ≠ 0) (hℓ : ℓ ≠ 0) :
    1 / 32 * κ / (κ * ℓ * 1) * ℓ = 1 / 32 := by
  field_simp

/-- **Two masses, one number between them.** -/
theorem two_masses (M g E h : ℝ) (hg : g ≠ 0) (hh : h ≠ 0) (h1 : M = 8 / Real.pi * h)
    (h2 : M = g * E) : E / h = 8 / (Real.pi * g) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have : E = 8 / Real.pi * h / g := by
    rw [← h1, h2]; field_simp
  rw [this]; field_simp

/-- The heat of the smallest wall. -/
theorem smallest_heat (G h : ℝ) (hG : G ≠ 0) (hh : h ≠ 0) (e : 1 / h = 2 / 1 + 2 * (G - 1)) :
    h = 1 / (2 * G) := by
  have : 1 / h = 2 * G := by rw [e]; ring
  field_simp at this ⊢
  linarith

/-- Its far mass in cells. -/
theorem smallest_mass (G : ℝ) (hG : G ≠ 0) :
    8 / Real.pi * (1 / (2 * G)) = 4 / (Real.pi * G) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Far mass over phase for the smallest body, if its phase is a quarter turn a tick. -/
theorem newton_in_cells (G : ℝ) (hG : G ≠ 0) :
    4 / (Real.pi * G) / (Real.pi / 2) = 8 / (Real.pi ^ 2 * G) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Then a bit of heat is worth `π G` of phase. -/
theorem phase_for_a_bit (G : ℝ) (hG : G ≠ 0) :
    8 / (Real.pi * (8 / (Real.pi ^ 2 * G))) = Real.pi * G := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- **A lighter body is a larger drawing.** -/
theorem lighter_is_larger (g θ b : ℝ) (hg : g ≠ 0) (hθ : θ ≠ 0) (hb : b ≠ 0)
    (h : g * θ = g * (Real.pi / 2) / b) : b = Real.pi / 2 / θ := by
  field_simp at h ⊢
  linarith

/-- The cell in Planck lengths. -/
theorem cell_in_planck (g lP a : ℝ) (_hg : 0 < g) (ha : 0 < a) (hl : 0 < lP) (h : g = (lP / a) ^ 2) :
    a = lP / Real.sqrt g := by
  have hs : Real.sqrt g = lP / a := by
    rw [h, Real.sqrt_sq (div_pos hl ha).le]
  rw [hs]; field_simp

/-- The heaviest body in Planck masses, and its far mass in Planck lengths. With `x = lP/a`,
the mass angle `π/2` is `(π/2) x` Planck masses, and `g π/2` cells are `g (π/2)/x` Planck lengths. -/
theorem heaviest_in_planck (g x : ℝ) (hx : x ≠ 0) (h : g = x ^ 2) :
    g * (Real.pi / 2) / x = Real.pi / 2 * x := by
  rw [h]; field_simp

/-- Where the old step's odd part passes the mass's own part of the speed. -/
theorem old_step_odd_part (m ξ p : ℝ) (hp : p ≠ 0) (hξ : ξ ≠ 0) (h : p ^ 3 = m ^ 2 / (4 * ξ)) :
    2 * ξ * p = m ^ 2 / (2 * p ^ 2) := by
  field_simp at h ⊢
  linarith

/-- Heat over temperature, with the temperature `Tfar · ω/α`. -/
theorem entropy_made (q α ω Tfar : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) (hT : Tfar ≠ 0) :
    q / (Tfar * (ω / α)) = q * (α / ω) / Tfar := by
  field_simp

/-- **A wall's heat is not seen as entropy outside.** -/
theorem wall_entropy_unseen (q ω Tfar : ℝ) : q * (0 / ω) / Tfar = 0 := by simp

end TopDown.Horizon.Membrane
