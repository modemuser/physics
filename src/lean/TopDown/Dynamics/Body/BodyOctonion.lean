import TopDown.Dynamics.Body.MassLaw

/-!
# The body's pair of quaternions as an octonion (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-044
**Shows:**
- Formalises top-down statements including osq_omul, omul_left_alt, omul_right_alt, two_mult, omul_undo, two_mult_law.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Body.BodyOctonion

open Quaternion TopDown.Dynamics.Body.MassLaw

noncomputable section

/-- The size squared of a pair of quaternions. -/
def osq (x : ℍ[ℝ] × ℍ[ℝ]) : ℝ := normSq x.1 + normSq x.2

/-- The conjugate: `(a, b) ↦ (ā, −b)`. -/
def ostar (x : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] := (star x.1, -x.2)

/-- The inner product of two pairs, as eight real numbers each. -/
def odot (x y : ℍ[ℝ] × ℍ[ℝ]) : ℝ :=
  x.1.re * y.1.re + x.1.imI * y.1.imI + x.1.imJ * y.1.imJ + x.1.imK * y.1.imK
    + x.2.re * y.2.re + x.2.imI * y.2.imI + x.2.imJ * y.2.imJ + x.2.imK * y.2.imK

/-- **Sizes multiply.** -/
theorem osq_omul (x y : ℍ[ℝ] × ℍ[ℝ]) : osq (omul x y) = osq x * osq y := by
  simp only [osq, omul, Quaternion.normSq_def']
  simp
  ring

/-- **The left alternative law**: `x·(x·y) = (x·x)·y`. -/
theorem omul_left_alt (x y : ℍ[ℝ] × ℍ[ℝ]) : omul x (omul x y) = omul (omul x x) y := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [omul] <;> ring

/-- **The right alternative law**: `(y·x)·x = y·(x·x)`. -/
theorem omul_right_alt (x y : ℍ[ℝ] × ℍ[ℝ]) : omul (omul y x) x = omul y (omul x x) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [omul] <;> ring

/-- **Two multiplications in a row.** For any `a`, `b`, `x`:
`a·(b̄·x) + b·(ā·x) = 2⟨a, b⟩·x`. -/
theorem two_mult (a b x : ℍ[ℝ] × ℍ[ℝ]) :
    omul a (omul (ostar b) x) + omul b (omul (ostar a) x) = (2 * odot a b) • x := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [omul, ostar, odot] <;> ring

/-- **A multiplication is undone by the conjugate**, up to the size: `ā·(a·x) = |a|²·x`. -/
theorem omul_undo (a x : ℍ[ℝ] × ℍ[ℝ]) : omul (ostar a) (omul a x) = osq a • x := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [omul, ostar, osq, Quaternion.normSq_def'] <;> ring

/-- **The law of two multiplications**: "multiply by `b`, then by `a`" plus its inverse
"multiply by `ā`, then by `b̄`" is twice the real part of `a·b`. For `a`, `b` of size one the
inverse is what it is called (`omul_undo`), so every phase of the map `x ↦ a·(b·x)` is
`±E` with `cos E = Re(a·b)`. With `b = (w, 0)` the move and `a = Q` any octonion of size one this
is the law of a step for every direction of `Q` at once. -/
theorem two_mult_law (a b x : ℍ[ℝ] × ℍ[ℝ]) :
    omul a (omul b x) + omul (ostar b) (omul (ostar a) x) = (2 * (omul a b).1.re) • x := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [omul, ostar] <;> ring

/-- **Flips along two directions at right angles anticommute**: if `a` and `b` have no real part
and `⟨a, b⟩ = 0`, then `a·(b·x) = −b·(a·x)`. So the seven flips of the octonion anticommute. -/
theorem flips_anticommute (a b x : ℍ[ℝ] × ℍ[ℝ]) (ha : a.1.re = 0) (hb : b.1.re = 0)
    (hab : odot a b = 0) : omul a (omul b x) = -omul b (omul a x) := by
  have h := two_mult a b x
  have ea : ostar a = -a := by
    refine Prod.ext ?_ ?_
    · ext <;> simp [ostar, ha]
    · simp [ostar]
  have eb : ostar b = -b := by
    refine Prod.ext ?_ ?_
    · ext <;> simp [ostar, hb]
    · simp [ostar]
  have n1 : ∀ u v : ℍ[ℝ] × ℍ[ℝ], omul (-u) v = -omul u v := fun u v => by
    refine Prod.ext ?_ ?_ <;> simp [omul] <;> abel
  have n2 : ∀ u v : ℍ[ℝ] × ℍ[ℝ], omul u (-v) = -omul u v := fun u v => by
    refine Prod.ext ?_ ?_ <;> simp [omul] <;> abel
  rw [ea, eb, n1, n1, n2, n2, hab, mul_zero, zero_smul] at h
  have h2 : omul a (omul b x) + omul b (omul a x) = 0 := by
    have := congrArg Neg.neg h
    rw [add_comm]
    simpa [neg_add] using this
  exact eq_neg_of_add_eq_zero_left h2

/-- **It does not associate**: `(i·j)·ℓ ≠ i·(j·ℓ)` with `ℓ = (0, 1)`. -/
theorem not_associative :
    omul (omul (DiracWalk.Iq, 0) (DiracWalk.Jq, 0)) (0, 1) ≠ omul (DiracWalk.Iq, 0) (omul (DiracWalk.Jq, 0) (0, 1)) := by
  intro h
  have h2 := congrArg (fun z : ℍ[ℝ] × ℍ[ℝ] => z.2.imK) h
  simp [omul, DiracWalk.Iq, DiracWalk.Jq] at h2
  norm_num at h2

/-- **The mirror of an axis is three flips.** Multiplying by `(0, k)`, then `(0, j)`, then by the
unit `q` of the axis is `χ ↦ −q·χ·i` on the first quaternion: the spin along the axis that
`DiracWalk.move` uses to send one part of the amplitude on and the other back. -/
theorem mirror_is_three_flips (q : ℍ[ℝ]) (Ψ : ℍ[ℝ] × ℍ[ℝ]) :
    omul (q, 0) (omul (0, DiracWalk.Jq) (omul (0, DiracWalk.Kq) Ψ))
      = (-(q * Ψ.1 * DiracWalk.Iq), -(star q * Ψ.2 * DiracWalk.Iq)) := by
  rw [phase_is_two_flips]
  simp [omul, mul_assoc]

end

/-! ## Every turn of the body is one unit or two

The body's four complex numbers have sixteen turns that keep the phase. Four kinds are one
multiplication by a unit: the move (`MassLaw.move_is_omul`, units `i, j, k`), the mass
(`MassLaw.flip_is_omul`, unit `(0,1)`) and the dwell (`MassLaw.dwell_is_omul`, unit `(0,i)`). The rest
are two multiplications in a row: the phase (`MassLaw.phase_is_two_flips`), and the four below. -/

/-- Two moves in a row: `(a,0)·((b,0)·Ψ) = (a·b·Ψ₁, ā·b̄·Ψ₂)`. -/
theorem two_moves (a b : ℍ[ℝ]) (Ψ : ℍ[ℝ] × ℍ[ℝ]) :
    omul (a, 0) (omul (b, 0) Ψ) = (a * b * Ψ.1, star a * star b * Ψ.2) := by
  simp [omul, mul_assoc]

/-- **Spin is two units of momentum.** Multiplying by `k`, then by `j`, turns both halves alike, by
`i` from the left: the spin about the first axis. Likewise for the other two axes. -/
theorem spin_is_two_moves (Ψ : ℍ[ℝ] × ℍ[ℝ]) :
    omul (DiracWalk.Jq, 0) (omul (DiracWalk.Kq, 0) Ψ) = (DiracWalk.Iq * Ψ.1, DiracWalk.Iq * Ψ.2)
      ∧ omul (DiracWalk.Kq, 0) (omul (DiracWalk.Iq, 0) Ψ) = (DiracWalk.Jq * Ψ.1, DiracWalk.Jq * Ψ.2)
      ∧ omul (DiracWalk.Iq, 0) (omul (DiracWalk.Jq, 0) Ψ) = (DiracWalk.Kq * Ψ.1, DiracWalk.Kq * Ψ.2) := by
  have hjk : DiracWalk.Jq * DiracWalk.Kq = DiracWalk.Iq := by ext <;> simp [DiracWalk.Iq, DiracWalk.Jq, DiracWalk.Kq]
  have hki : DiracWalk.Kq * DiracWalk.Iq = DiracWalk.Jq := by ext <;> simp [DiracWalk.Iq, DiracWalk.Jq, DiracWalk.Kq]
  have hij : DiracWalk.Iq * DiracWalk.Jq = DiracWalk.Kq := by ext <;> simp [DiracWalk.Iq, DiracWalk.Jq, DiracWalk.Kq]
  have hI : star DiracWalk.Iq = -DiracWalk.Iq := by ext <;> simp [DiracWalk.Iq]
  have hJ : star DiracWalk.Jq = -DiracWalk.Jq := by ext <;> simp [DiracWalk.Jq]
  have hK : star DiracWalk.Kq = -DiracWalk.Kq := by ext <;> simp [DiracWalk.Kq]
  refine ⟨?_, ?_, ?_⟩
  · rw [two_moves, hJ, hK, neg_mul_neg, hjk]
  · rw [two_moves, hK, hI, neg_mul_neg, hki]
  · rw [two_moves, hI, hJ, neg_mul_neg, hij]

/-- **The turn of a direction is a unit of momentum times the unit of the dwell.** Multiplying by
`(0, i)`, the dwell's unit, and then by `(q, 0)`: the two halves change places, each turned by `q`
from the left and by `i` from the right. For a unit `q` of momentum (`q̄ = −q`) the second half
comes with a minus: the quarter turn of the mass, for spin along `q`, with the phase. That is the
flip `τ_y σ_q` of `DirectionFlip.direction_law`. -/
theorem direction_is_move_dwell (q : ℍ[ℝ]) (Ψ : ℍ[ℝ] × ℍ[ℝ]) :
    omul (q, 0) (omul (0, DiracWalk.Iq) Ψ) = (q * Ψ.2 * DiracWalk.Iq, star q * Ψ.1 * DiracWalk.Iq) := by
  have hI : star DiracWalk.Iq = -DiracWalk.Iq := by ext <;> simp [DiracWalk.Iq]
  simp [omul, hI, mul_assoc]

/-- A unit of momentum times the unit of the mass: `(q,0)·((0,1)·Ψ) = (−q·Ψ₂, q̄·Ψ₁)`. -/
theorem move_mass (q : ℍ[ℝ]) (Ψ : ℍ[ℝ] × ℍ[ℝ]) :
    omul (q, 0) (omul (0, 1) Ψ) = (-(q * Ψ.2), star q * Ψ.1) := by
  simp [omul]

/-- The unit of the mass times the unit of the dwell: the two halves stay, and take the phase with
opposite signs. -/
theorem mass_dwell (Ψ : ℍ[ℝ] × ℍ[ℝ]) :
    omul (0, 1) (omul (0, DiracWalk.Iq) Ψ) = (-(Ψ.1 * DiracWalk.Iq), Ψ.2 * DiracWalk.Iq) := by
  have hI : star DiracWalk.Iq = -DiracWalk.Iq := by ext <;> simp [DiracWalk.Iq]
  simp [omul, hI]

/-- **The turn of a direction is not one multiplication**, from the left or from the right: no
octonion `c` has `i·((0,i)·Ψ) = c·Ψ` for all `Ψ`, and none has `i·((0,i)·Ψ) = Ψ·c`. -/
theorem direction_not_one_mul :
    (¬ ∃ c : ℍ[ℝ] × ℍ[ℝ], ∀ Ψ, omul (DiracWalk.Iq, 0) (omul (0, DiracWalk.Iq) Ψ) = omul c Ψ)
      ∧ (¬ ∃ c : ℍ[ℝ] × ℍ[ℝ], ∀ Ψ, omul (DiracWalk.Iq, 0) (omul (0, DiracWalk.Iq) Ψ) = omul Ψ c) := by
  constructor
  · rintro ⟨c, h⟩
    have h1 := h (1, 0)
    have h2 := h (DiracWalk.Jq, 0)
    rw [direction_is_move_dwell] at h1 h2
    have c1 : c.1.imJ = 0 := by
      have := congrArg (fun z : ℍ[ℝ] × ℍ[ℝ] => z.1.imJ) h1
      simp [omul, DiracWalk.Iq] at this; linarith
    have c2 : c.2.re = 1 := by
      have := congrArg (fun z : ℍ[ℝ] × ℍ[ℝ] => z.2.re) h1
      simp [omul, DiracWalk.Iq] at this; linarith
    have := congrArg (fun z : ℍ[ℝ] × ℍ[ℝ] => z.2.imJ) h2
    simp [omul, DiracWalk.Iq, DiracWalk.Jq] at this
    linarith
  · rintro ⟨c, h⟩
    have h1 := h (1, 0)
    have h2 := h (DiracWalk.Iq, 0)
    rw [direction_is_move_dwell] at h1 h2
    have c2 : c.2.re = 1 := by
      have := congrArg (fun z : ℍ[ℝ] × ℍ[ℝ] => z.2.re) h1
      simp [omul, DiracWalk.Iq] at this; linarith
    have := congrArg (fun z : ℍ[ℝ] × ℍ[ℝ] => z.2.imI) h2
    simp [omul, DiracWalk.Iq] at this
    linarith

end TopDown.Dynamics.Body.BodyOctonion
