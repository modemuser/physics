import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.ThreeRings

/-!
# The Ring of Two (`TheRingOfTwo`)

**Records:** CRY-1635
**Shows:**
- Proves the main results (u2_props_int, ring_of_two) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheRingOfTwo

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks
open Physics.Tick.ThreeRings

/-- The highest-spin / W-boson-channel root spanning the `-1` eigenspace of `W`. -/
def u2 : Fin 8 → ℤ := ![1, 2, 2, 3, 2, 2, 1, 1]

/-- Rational version `u2Q : Fin 8 → ℚ` of `u2`. -/
def u2Q : Fin 8 → ℚ := fun i => (u2 i : ℚ)

/-- Reflection in `u2` on `E8`: `x ↦ x - ⟨u2, x⟩ u2`. -/
def reflU2 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - u2 i * (E8 *ᵥ u2) j

private lemma u2_props_int :
    u2 ∈ rl ∧
    pair u2 u2 = 2 ∧
    W *ᵥ u2 = -u2 ∧
    W15 = reflU2 ∧
    P2_30 *ᵥ u2 = (30 : ℤ) • u2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Theorem (`W5`, `TheRingOfTwo`):**
    1. `u2 = ![1, 2, 2, 3, 2, 2, 1, 1]` is a root of `E8` (`u2 ∈ rl` and `⟨u2, u2⟩ = 2`).
    2. `W *ᵥ u2 = -u2` and `W^15` equals the single E8 reflection `reflU2` in `u2`.
    3. Over `ℚ`, the range of `P2` (the ring of two) is `Submodule.span ℚ {u2Q}`. -/
theorem ring_of_two :
    u2 ∈ rl ∧
    pair u2 u2 = 2 ∧
    W *ᵥ u2 = -u2 ∧
    W15 = reflU2 ∧
    P2 *ᵥ u2Q = u2Q ∧
    LinearMap.range (Matrix.toLin' P2) = Submodule.span ℚ {u2Q} := by
  obtain ⟨hrl, hnorm, heig, hw15, hp2⟩ := u2_props_int
  have hp2q : P2 *ᵥ u2Q = u2Q := by
    ext i
    have hi := congrFun hp2 i
    rw [P2, Matrix.smul_mulVec]
    simp only [u2Q, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      smul_eq_mul, nsmul_eq_mul] at hi ⊢
    have hi' : (∑ x : Fin 8, (P2_30 i x : ℚ) * (u2 x : ℚ)) = (30 : ℚ) * (u2 i : ℚ) := by
      exact_mod_cast hi
    rw [hi']
    ring
  have hle : Submodule.span ℚ {u2Q} ≤ LinearMap.range (Matrix.toLin' P2) := by
    rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨u2Q, ?_⟩
    simpa [Matrix.toLin'_apply] using hp2q
  have hu2_ne : u2Q ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [u2Q, u2] at this
  have hrank_span : Module.finrank ℚ (Submodule.span ℚ {u2Q}) = 1 :=
    finrank_span_singleton hu2_ne
  have hrank_range : Module.finrank ℚ (LinearMap.range (Matrix.toLin' P2)) = 1 :=
    four_ring_projections.2.2.2.2.2.2.2.1
  have heq : Submodule.span ℚ {u2Q} = LinearMap.range (Matrix.toLin' P2) :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank_span, hrank_range])
  exact ⟨hrl, hnorm, heig, hw15, hp2q, heq.symm⟩

end Physics.Tick.TheRingOfTwo
