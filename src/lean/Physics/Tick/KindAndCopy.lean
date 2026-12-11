import Mathlib
import Physics.Tick.TheJoint
import Physics.Stack.ProductsAndRemainder

/-!
# Kind and Copy (`KindAndCopy`)

**Records:** CRY-1533
**Shows:**
- §1 `p15_card_83`: `(p_1, p_2, p_3, p_4, p_5)` takes exact `83` distinct tuples across `rl`.
- §2 `weylA3_orbit_size_counts`, `p15_separates_weylA3_orbits`: two roots `u, v ∈ rl` have the same `(p_1..p_5)` tuple **iff** there exists `M ∈ weylA3List` with `M *ᵥ u = v` (`W(A3)` orbit equivalence); the `83` orbits partition `rl` by size into `40` fixed (`size 1`, `v 5 = v 6 = v 7 = 0`), `32` size-`4` orbits (`128`.
**Does not show:**
- `rl` (`240` roots), `weylA3List` (`24` matrices of `W(A3)`), and `pAt` (`p_1..p_5`).
- Reading B species names (`u, d, e, nu` × 3 colours + conjugates = `32` size-4 orbits).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.KindAndCopy

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulVec8_eq)
open Physics.Tick.TheJoint (weylA3List weylA3_fixes_p1_to_p5)
open Physics.Stack.ProductsAndRemainder (pAt pAt_eq_pair)

set_option maxHeartbeats 4000000

def p15 (v : Vec8) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (pAt v 0, pAt v 1, pAt v 2, pAt v 3, pAt v 4)

def p15Key (v : Vec8) : ℤ :=
  (pAt v 0 + 4) + 10 * ((pAt v 1 + 4) + 10 * ((pAt v 2 + 4) + 10 * ((pAt v 3 + 4) + 10 * (pAt v 4 + 4))))

def a3OrbitSize (u : Vec8) : ℕ :=
  (rl.filter fun v => decide (p15Key v = p15Key u)).length

theorem p15_card_83 : (rl.map p15Key).eraseDup.length = 83 := by
  decide +kernel

private lemma p15Key_bounds :
    ∀ v ∈ rl,
      (-4 < pAt v 0 ∧ pAt v 0 < 6) ∧
      (-4 < pAt v 1 ∧ pAt v 1 < 6) ∧
      (-4 < pAt v 2 ∧ pAt v 2 < 6) ∧
      (-4 < pAt v 3 ∧ pAt v 3 < 6) ∧
      (-4 < pAt v 4 ∧ pAt v 4 < 6) := by
  intro v hv
  have hb : rl.all (fun w =>
      decide (-4 < pAt w 0 && pAt w 0 < 6) &&
      decide (-4 < pAt w 1 && pAt w 1 < 6) &&
      decide (-4 < pAt w 2 && pAt w 2 < 6) &&
      decide (-4 < pAt w 3 && pAt w 3 < 6) &&
      decide (-4 < pAt w 4 && pAt w 4 < 6)) = true := by decide +kernel
  have hw := List.all_eq_true.mp hb v hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  exact ⟨⟨hw.1.1.1.1.1, hw.1.1.1.1.2⟩, ⟨hw.1.1.1.2.1, hw.1.1.1.2.2⟩,
         ⟨hw.1.1.2.1, hw.1.1.2.2⟩, ⟨hw.1.2.1, hw.1.2.2⟩, hw.2⟩

private lemma p15Key_eq_iff (u : Vec8) (hu : u ∈ rl) (v : Vec8) (hv : v ∈ rl) :
    p15Key u = p15Key v ↔ p15 u = p15 v := by
  constructor
  · intro hk
    obtain ⟨u0, u1, u2, u3, u4⟩ := p15Key_bounds u hu
    obtain ⟨v0, v1, v2, v3, v4⟩ := p15Key_bounds v hv
    simp only [p15Key] at hk
    have h0 : pAt u 0 = pAt v 0 := by omega
    have h1 : pAt u 1 = pAt v 1 := by omega
    have h2 : pAt u 2 = pAt v 2 := by omega
    have h3 : pAt u 3 = pAt v 3 := by omega
    have h4 : pAt u 4 = pAt v 4 := by omega
    simp [p15, h0, h1, h2, h3, h4]
  · intro hp
    simp only [p15, Prod.mk.injEq] at hp
    simp [p15Key, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]

private lemma p15Key_orbit_check :
    rl.all (fun u =>
      rl.all (fun v =>
        if p15Key u == p15Key v then decide (∃ M ∈ weylA3List, mulVec8 M u = v)
        else true)) = true := by
  decide +kernel

theorem p15_separates_weylA3_orbits (u : Vec8) (hu : u ∈ rl) (v : Vec8) (hv : v ∈ rl) :
    p15 u = p15 v ↔ ∃ M ∈ weylA3List, M *ᵥ u = v := by
  rw [← p15Key_eq_iff u hu v hv]
  constructor
  · intro hk
    have h := List.all_eq_true.mp (List.all_eq_true.mp p15Key_orbit_check u hu) v hv
    simp only [hk, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    rcases h with ⟨M, hM, hMv⟩
    exact ⟨M, hM, by rw [mulVec8_eq]; exact hMv⟩
  · rintro ⟨M, hM, rfl⟩
    have h15 : p15 (M *ᵥ u) = p15 u := by
      simp only [p15, ← pAt_eq_pair]
      have h0 := weylA3_fixes_p1_to_p5 M hM u 0 (by decide)
      have h1 := weylA3_fixes_p1_to_p5 M hM u 1 (by decide)
      have h2 := weylA3_fixes_p1_to_p5 M hM u 2 (by decide)
      have h3 := weylA3_fixes_p1_to_p5 M hM u 3 (by decide)
      have h4 := weylA3_fixes_p1_to_p5 M hM u 4 (by decide)
      simp [h0, h1, h2, h3, h4]
    have hmu : M *ᵥ u ∈ rl := hv
    rw [p15Key_eq_iff u hu (M *ᵥ u) hmu]
    exact h15.symm

theorem weylA3_orbit_size_counts :
    (rl.filter fun u => decide (a3OrbitSize u = 1)).length = 40 ∧
    (rl.filter fun u => decide (a3OrbitSize u = 4)).length = 128 ∧
    (rl.filter fun u => decide (a3OrbitSize u = 6)).length = 60 ∧
    (rl.filter fun u => decide (a3OrbitSize u = 12)).length = 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Physics.Tick.KindAndCopy
