import TopDown.Quantum.PalindromeWalk
import Mixed.Particles.HandedSlab

/-!
# What the hand of the fixed order is (BOT-339; QUA-127, MAT-119, BOD-043; runs 1440, 1441, 1443)

**Records:** BOT-354, MAT-161, QUA-137, QUA-138
**Shows:**
- **The table for the half trace** (`r`, `rMirror`). `r_perm_swap01`, `r_perm_swap12`: `r` is the same under any exchange of two momentum components (so under all six permutations). `r_signs`: with signs `s₁, s₂, s₃ = ±1` on the three components, `r` becomes `ccc + s₁s₂s₃·sss`.
- **The walk undone and read at `−p` is the reversed order** (`time_reversal`; undoing alone, at `p`, gives the reversed order with every hop reversed, `second_hand_is_both`; `p → −p` alone also reverses the law, `r_inversion`): the walk undone, at momentum `−p`, is `weylMirror p`, as quaternions (this is.
- **The reversed order is the walk turned a quarter turn** (`quarter_turn`, `another_third`, `mirror_is_quarter_turn`): turning place and spin together by a quarter turn about `z` carries the walk `x, y, z` to the walk `y, x, z`, which is the reversed order `z, y, x` started at another third.
- **The doubler is the walk's inversion image** (`doubler_is_inverted`): near `(π/2, π/2, π/2)` the walk is, up to the fixed spin turn `j`, the walk at `−p`. With `HandedSlab.doubler_law_is_mirror`: the doubler's law is `ccc − sss`, cubic `+2abc` (`doubler_re`).
- **Inversion of the whole body** (`step_swap`, `body_inverted`): exchanging the two hands and sending `p` to `−p` carries the body `step a (weyl p)` to `step (−a) (weylMirror p)`: the body with the reversed order (the sign of the flip angle is a relabelling).
**Does not show:**
- That the fixed order is forced: it is presumed (BOT-339). The walk is borrowed (QUA-005, BOD-040).
- That a step of the ring of three is a third of the walk's tick, or that its three nodes are the three axes: the ring statements are counting only.
- The statement in places that "multiply by `i^(x+y+z)` and reflect `y`" commutes with the body's step for any flip angle even in `y` (computed, run 1440, on a torus 8 × 4 × 4; here only its form on plane waves, `doubler_is_inverted` and `HandedSlab.doubler_is_reflected`).
- Anything about slabs (computed, runs 1283 and 1441), or about what tells a particle from its doubler: the walk tells them apart only as mirror images (opposite hands, opposite cubics) and, at a flip-angle horizon with no `W`, prefers neither (computed).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Quantum.FixedOrderHand

open Quaternion Real TopDown.Dynamics.Body.DiracWalk TopDown.Dynamics.Body.MassLaw Mixed.Particles.HandedSlab

/-! ## The half trace and the cube's 48 symmetries -/

/-- The half trace of the walk in the map's order. -/
noncomputable def r (x y z : ℝ) : ℝ := cos x * cos y * cos z + sin x * sin y * sin z

/-- The half trace of the walk in the reversed order. -/
noncomputable def rMirror (x y z : ℝ) : ℝ := cos x * cos y * cos z - sin x * sin y * sin z

theorem r_is_walk (x y z : ℝ) : (weyl ![x, y, z]).re = r x y z := by
  rw [weyl_re]; simp [r]

theorem rMirror_is_reversed (x y z : ℝ) : (weylMirror ![x, y, z]).re = rMirror x y z := by
  rw [weylMirror_re]; simp [rMirror]

theorem r_perm_swap01 (x y z : ℝ) : r y x z = r x y z := by unfold r; ring

theorem r_perm_swap12 (x y z : ℝ) : r x z y = r x y z := by unfold r; ring

/-- **Signs on the three components**: the handed part takes the product of the signs. -/
theorem r_signs {s₁ s₂ s₃ : ℝ} (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1) (h₃ : s₃ = 1 ∨ s₃ = -1)
    (x y z : ℝ) : r (s₁ * x) (s₂ * y) (s₃ * z) =
      cos x * cos y * cos z + s₁ * s₂ * s₃ * (sin x * sin y * sin z) := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
    simp [r, cos_neg, sin_neg]

/-- Kept: a third turn about the body diagonal `(1, 1, 1)`. -/
theorem r_third_turn (x y z : ℝ) : r y z x = r x y z := by unfold r; ring

/-- Kept: a half turn about the axis `z`. -/
theorem r_half_turn_axis (x y z : ℝ) : r (-x) (-y) z = r x y z := by
  simp [r, cos_neg, sin_neg]

/-- Kept: a quarter turn about `z` with the mirror in the plane across it. -/
theorem r_quarter_mirror (x y z : ℝ) : r (-y) x (-z) = r x y z := by
  simp [r, cos_neg, sin_neg]; ring

/-- **Not kept: a quarter turn about an axis** gives the reversed order's law. -/
theorem r_quarter_turn (x y z : ℝ) : r (-y) x z = rMirror x y z := by
  simp [r, rMirror, cos_neg, sin_neg]; ring

/-- Not kept: a half turn about a face diagonal. -/
theorem r_half_turn_face (x y z : ℝ) : r y x (-z) = rMirror x y z := by
  simp [r, rMirror, cos_neg, sin_neg]; ring

/-- Not kept: the inversion `p → −p`. -/
theorem r_inversion (x y z : ℝ) : r (-x) (-y) (-z) = rMirror x y z := by
  simp [r, rMirror, cos_neg, sin_neg]; ring

/-- Not kept: a mirror in a coordinate plane. -/
theorem r_coord_mirror (x y z : ℝ) : r x y (-z) = rMirror x y z := by
  simp [r, rMirror, cos_neg, sin_neg]; ring

/-! ## Time reversal, a quarter turn, the doubler -/

/-- **Time reversal is the reversed order**: the walk undone at `−p` is the walk with the thirds in
the other order at `p`. -/
theorem time_reversal (p : Fin 3 → ℝ) : star (weyl (-p)) = weylMirror p := by
  rw [TopDown.Quantum.PalindromeWalk.weyl_neg, star_star]

/-- **A quarter turn of place and spin about `z`** carries the walk `x, y, z` to the walk `y, x, z`.
(`1 − k` is the spin's quarter turn, up to its size: it sends `i` to `−j` and `j` to `i`.) -/
theorem quarter_turn (x y z : ℝ) :
    (1 - Kq) * weyl ![-y, x, z] = (qy y * qx x * qz z) * (1 - Kq) := by
  rw [weyl3]
  ext <;> simp [qx, qy, qz, Kq, cos_neg, sin_neg] <;> ring

/-- The walk `y, x, z` is the reversed order `z, y, x` started at another third. -/
theorem another_third (x y z : ℝ) :
    weylMirror ![x, y, z] * qz z = qz z * (qy y * qx x * qz z) := by
  show qz z * qy y * qx x * qz z = qz z * (qy y * qx x * qz z)
  simp only [mul_assoc]

/-- **The reversed order is the walk turned a quarter turn**, started at another third. -/
theorem mirror_is_quarter_turn (x y z : ℝ) :
    weylMirror ![x, y, z] * (qz z * (1 - Kq)) = (qz z * (1 - Kq)) * weyl ![-y, x, z] := by
  rw [← mul_assoc, another_third, mul_assoc (qz z) (1 - Kq), quarter_turn]
  simp only [mul_assoc]

/-- **The doubler is the walk's inversion image**, up to the fixed spin turn `j`. -/
theorem doubler_is_inverted (a b c : ℝ) :
    weyl ![Real.pi / 2 + a, Real.pi / 2 + b, Real.pi / 2 + c] * Jq = Jq * weyl ![-a, -b, -c] := by
  rw [doubler_is_reflected, weyl3, weyl3]
  ext <;> simp [qx, qy, qz, Jq, cos_neg, sin_neg] <;> ring

/-- The doubler's half trace: the reversed order's, so its cubic has the other sign. -/
theorem doubler_re (a b c : ℝ) :
    (weyl ![Real.pi / 2 + a, Real.pi / 2 + b, Real.pi / 2 + c]).re = rMirror a b c := by
  rw [doubler_law_is_mirror, rMirror_is_reversed]

/-! ## The body: two hands -/

/-- Exchanging the two hands of a step with the move undone gives the step with the flip the other
way. -/
theorem step_swap (a : ℝ) (m : ℍ[ℝ]) :
    (step a (star m)).submatrix (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) =
      step (-a) m := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [step, cos_neg, sin_neg]

/-- **Inversion of the whole body** (hands exchanged, `p → −p`) is the body with the reversed order. -/
theorem body_inverted (a : ℝ) (p : Fin 3 → ℝ) :
    (step a (weyl (-p))).submatrix (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) =
      step (-a) (weylMirror p) := by
  rw [TopDown.Quantum.PalindromeWalk.weyl_neg, step_swap]

/-- **The map's second hand**: reversed order and reversed hops together. -/
theorem second_hand_is_both (p : Fin 3 → ℝ) : star (weyl p) = weylMirror (-p) :=
  (TopDown.Quantum.PalindromeWalk.weylMirror_neg p).symm

/-- So the second hand has the first hand's half trace, cubic and all. -/
theorem second_hand_re (p : Fin 3 → ℝ) : (weylMirror (-p)).re = (weyl p).re := by
  rw [← second_hand_is_both]; simp

/-! ## A ring of three one-way gates: the direction is the wiring (counting only) -/

/-- One tick of a ring of three NOTs, gate `i` reading gate `i − 1`. -/
def tickF (s : Bool × Bool × Bool) : Bool × Bool × Bool := (!s.2.2, !s.1, !s.2.1)

/-- The same ring with every wire reversed: gate `i` reads gate `i + 1`. -/
def tickR (s : Bool × Bool × Bool) : Bool × Bool × Bool := (!s.2.1, !s.2.2, !s.1)

/-- The gate that differs from the other two, if there is one. -/
def oddOne (s : Bool × Bool × Bool) : Option (Fin 3) :=
  if s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 then some 0
  else if s.2.1 ≠ s.1 ∧ s.2.1 ≠ s.2.2 then some 1
  else if s.2.2 ≠ s.1 ∧ s.2.2 ≠ s.2.1 then some 2
  else none

/-- **The odd one out moves one gate a tick, the way the wires point.** -/
theorem ring_forward : ∀ s : Bool × Bool × Bool, ∀ i : Fin 3,
    oddOne s = some i → oddOne (tickF s) = some (i + 1) := by decide

/-- **With every wire reversed it moves the other way.** -/
theorem ring_reversed : ∀ s : Bool × Bool × Bool, ∀ i : Fin 3,
    oddOne s = some i → oddOne (tickR s) = some (i - 1) := by decide

end Mixed.Quantum.FixedOrderHand
