import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Stack.OwnTimeIsTheEmptyTicks
import Physics.Particles.TheReadersRings

/-!
# The Reader's Tick (`TheReadersTick`)

**Records:** CRY-1641
**Shows:**
- Proves the main results (W_pow_mod30_tick, the_readers_tick) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.TheReadersTick

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks
open Physics.Tick.CountsOfARoot
open Physics.Stack.OwnTimeIsTheEmptyTicks
open Physics.Particles.TheReadersRings

private lemma W_pow_mod30_tick (n : ℕ) : W ^ n = W ^ (n % 30) := by
  conv_lhs => rw [← Nat.div_add_mod n 30, pow_add, pow_mul, W_pow_30, one_pow, one_mul]

/-- **Main theorem (`Q5`, `CRY-1567`, `CRY-1557`):**
    1. Every size-`2` reader `r ∈ rl` (`!isSmallBit r`) has a unique `(t₀ : Fin 30, sgn : Bool)` such that
       `(W ^ t₀.1) *ᵥ r = (if sgn then (1 : ℤ) else -1) • theta`, `W ^ t₀.1` commutes with `W`, and
       for all `t : Fin 30`:
       `bit r t = (if sgn then (1 : ℤ) else -1) * bit theta ⟨(t.1 + 30 - t₀.1) % 30, Nat.mod_lt _ (by decide)⟩`.
    2. All `30` shifts `t₀ : Fin 30` are realized by both `+` and `-` readers in `rl`. -/
theorem the_readers_tick :
    (∀ r ∈ rl, !isSmallBit r →
      ∃! p : Fin 30 × Bool,
        (W ^ p.1.1) *ᵥ r = (if p.2 then (1 : ℤ) else -1) • theta ∧
        W ^ p.1.1 * W = W * W ^ p.1.1 ∧
        ∀ t : Fin 30,
          bit r t = (if p.2 then (1 : ℤ) else -1) *
            bit theta ⟨(t.1 + 30 - p.1.1) % 30, Nat.mod_lt _ (by decide)⟩) ∧
    (∀ t₀ : Fin 30, ∀ sgn : Bool,
      let r := readerOf t₀ sgn
      r ∈ rl ∧ !isSmallBit r ∧
      (W ^ t₀.1) *ᵥ r = (if sgn then (1 : ℤ) else -1) • theta ∧
      W ^ t₀.1 * W = W * W ^ t₀.1 ∧
      ∀ t : Fin 30,
        bit r t = (if sgn then (1 : ℤ) else -1) *
          bit theta ⟨(t.1 + 30 - t₀.1) % 30, Nat.mod_lt _ (by decide)⟩) := by
  have hcomm : ∀ n : ℕ, W ^ n * W = W * W ^ n := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc]
  have hbit_shift : ∀ (r : Vec8) (t₀ : Fin 30) (sgn : Bool),
      (W ^ t₀.1) *ᵥ r = (if sgn then (1 : ℤ) else -1) • theta →
      ∀ t : Fin 30,
        bit r t = (if sgn then (1 : ℤ) else -1) *
          bit theta ⟨(t.1 + 30 - t₀.1) % 30, Nat.mod_lt _ (by decide)⟩ := by
    intro r t₀ sgn hr t
    unfold bit
    have hpow : W ^ t.1 = W ^ ((t.1 + 30 - t₀.1) % 30) * W ^ t₀.1 := by
      rw [← pow_add, W_pow_mod30_tick ((t.1 + 30 - t₀.1) % 30 + t₀.1)]
      have hm : ((t.1 + 30 - t₀.1) % 30 + t₀.1) % 30 = t.1 := by omega
      rw [hm, W_pow_mod30_tick t.1]
    rw [hpow, ← Matrix.mulVec_mulVec, hr, Matrix.mulVec_smul]
    unfold pair
    rw [smul_dotProduct, smul_eq_mul]
  refine ⟨fun r hr hn => ?_, fun t₀ sgn => ?_⟩
  · obtain ⟨⟨p, hp, huniq⟩, _⟩ := (the_readers_rings.1 r hr hn)
    refine ⟨p, ⟨hp, hcomm p.1.1, hbit_shift r p.1 p.2 hp⟩, fun q hq => huniq q hq.1⟩
  · have hm := the_readers_rings.2.1 t₀ sgn
    exact ⟨hm.1, hm.2.1, hm.2.2, hcomm t₀.1, hbit_shift (readerOf t₀ sgn) t₀ sgn hm.2.2⟩

end Physics.Particles.TheReadersTick