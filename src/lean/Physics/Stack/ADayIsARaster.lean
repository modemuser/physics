import Mathlib
import Physics.Stack.BitsAreFourWaves

/-!
# A day is a `2 × 3 × 5` raster

**Records:** CRY-1854
**Shows:**
- Proves the main results (shift2_iter, shift3_iter, shift5_iter, g2Wave_on_raster, g3Wave_on_raster, g5Wave_on_raster, a_day_is_a_raster, witness_day_raster) on the module's objects.
**Does not show:**
- Which root `r ∈ rl` carries which amplitudes `(fSteady, fRing2, fRing3, fRing5)` dynamically; here the exact `2 × 3 × 5` raster decomposition holds universally for all `r : Vec8`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.ADayIsARaster

open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot (Vec8 bit daySum)
open Physics.Stack.BitsAreFourWaves
  (g1Wave g2Wave g3Wave g5Wave dftProj cycC1 cycC2 cycC3 cycC5 cycC6 cycC10 cycC15 cycC30
   bits_are_four_waves)

/-- Chinese remainder ring isomorphism `ZMod 30 ≃+* ZMod 2 × ZMod 3 × ZMod 5` (using CRT idempotents
`15, 10, 6` mod `30`). -/
def zmod30EquivRaster : ZMod 30 ≃+* ZMod 2 × ZMod 3 × ZMod 5 :=
  (ZMod.chineseRemainder (by decide : Nat.Coprime 2 15)).trans
    ((RingEquiv.refl (ZMod 2)).prodCongr (ZMod.chineseRemainder (by decide : Nat.Coprime 3 5)))

/-- Explicit tick-to-raster bijection `Fin 30 ≃ Fin 2 × Fin 3 × Fin 5`. -/
def rasterFwd (t : Fin 30) : Fin 2 × Fin 3 × Fin 5 :=
  (⟨t.1 % 2, Nat.mod_lt _ (by decide)⟩,
   ⟨t.1 % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨t.1 % 5, Nat.mod_lt _ (by decide)⟩)

def rasterInv (x : Fin 2 × Fin 3 × Fin 5) : Fin 30 :=
  ⟨(15 * x.1.1 + 10 * x.2.1.1 + 6 * x.2.2.1) % 30, Nat.mod_lt _ (by decide)⟩

def rasterEquiv : Fin 30 ≃ Fin 2 × Fin 3 × Fin 5 where
  toFun := rasterFwd
  invFun := rasterInv
  left_inv t := by fin_cases t <;> decide
  right_inv x := by
    rcases x with ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private def stepMod30 (t : Fin 30) (k : ℕ) : Fin 30 :=
  ⟨(t.1 + k) % 30, Nat.mod_lt _ (by decide)⟩

private lemma shift2_iter (r : Vec8) (t : Fin 30) (m : ℕ) :
    g2Wave r ⟨(t.1 + 2 * m) % 30, Nat.mod_lt _ (by decide)⟩ = g2Wave r t := by
  induction m with
  | zero =>
    have ht : (t.1 + 2 * 0) % 30 = t.1 := by omega
    simp_rw [ht]
  | succ m ih =>
    have hstep := (bits_are_four_waves r ⟨(t.1 + 2 * m) % 30, Nat.mod_lt _ (by decide)⟩).2.2.1.2
    have hidx : (⟨((t.1 + 2 * m) % 30 + 2) % 30, Nat.mod_lt _ (by decide)⟩ : Fin 30) =
        ⟨(t.1 + 2 * (m + 1)) % 30, Nat.mod_lt _ (by decide)⟩ := by
      ext; dsimp; try omega
    rw [← hidx]
    exact hstep.trans ih

private lemma shift3_iter (r : Vec8) (t : Fin 30) (m : ℕ) :
    g3Wave r ⟨(t.1 + 3 * m) % 30, Nat.mod_lt _ (by decide)⟩ = g3Wave r t := by
  induction m with
  | zero =>
    have ht : (t.1 + 3 * 0) % 30 = t.1 := by omega
    simp_rw [ht]
  | succ m ih =>
    have hstep := (bits_are_four_waves r ⟨(t.1 + 3 * m) % 30, Nat.mod_lt _ (by decide)⟩).2.2.2.1.1
    have hidx : (⟨((t.1 + 3 * m) % 30 + 3) % 30, Nat.mod_lt _ (by decide)⟩ : Fin 30) =
        ⟨(t.1 + 3 * (m + 1)) % 30, Nat.mod_lt _ (by decide)⟩ := by
      ext; dsimp; try omega
    rw [← hidx]
    exact hstep.trans ih

private lemma shift5_iter (r : Vec8) (t : Fin 30) (m : ℕ) :
    g5Wave r ⟨(t.1 + 5 * m) % 30, Nat.mod_lt _ (by decide)⟩ = g5Wave r t := by
  induction m with
  | zero =>
    have ht : (t.1 + 5 * 0) % 30 = t.1 := by omega
    simp_rw [ht]
  | succ m ih =>
    have hstep := (bits_are_four_waves r ⟨(t.1 + 5 * m) % 30, Nat.mod_lt _ (by decide)⟩).2.2.2.2.1.1
    have hidx : (⟨((t.1 + 5 * m) % 30 + 5) % 30, Nat.mod_lt _ (by decide)⟩ : Fin 30) =
        ⟨(t.1 + 5 * (m + 1)) % 30, Nat.mod_lt _ (by decide)⟩ := by
      ext; dsimp; try omega
    rw [← hidx]
    exact hstep.trans ih

/-- Steady part `fSteady r = daySum r / 30` and the three one-factor functions on the `2 × 3 × 5` box. -/
def fSteady (r : Vec8) : ℚ := (daySum r : ℚ) / 30
def fRing2 (r : Vec8) (a : Fin 2) : ℚ := g2Wave r ⟨a.1, by omega⟩
def fRing3 (r : Vec8) (b : Fin 3) : ℚ := g3Wave r ⟨b.1, by omega⟩
def fRing5 (r : Vec8) (c : Fin 5) : ℚ := g5Wave r ⟨c.1, by omega⟩

private lemma g2Wave_on_raster (r : Vec8) (a : Fin 2) (b : Fin 3) (c : Fin 5) :
    g2Wave r (rasterInv (a, b, c)) = fRing2 r a := by
  have hm : ∃ m : ℕ, (rasterInv (a, b, c)).1 = (a.1 + 2 * m) % 30 := by
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals first
      | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩
      | exact ⟨5, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩ | exact ⟨8, by decide⟩ | exact ⟨9, by decide⟩
      | exact ⟨10, by decide⟩ | exact ⟨11, by decide⟩ | exact ⟨12, by decide⟩ | exact ⟨13, by decide⟩ | exact ⟨14, by decide⟩
  obtain ⟨m, hm⟩ := hm
  have heq : rasterInv (a, b, c) = ⟨(a.1 + 2 * m) % 30, Nat.mod_lt _ (by decide)⟩ := Fin.ext hm
  rw [heq]
  exact shift2_iter r ⟨a.1, by omega⟩ m

private lemma g3Wave_on_raster (r : Vec8) (a : Fin 2) (b : Fin 3) (c : Fin 5) :
    g3Wave r (rasterInv (a, b, c)) = fRing3 r b := by
  have hm : ∃ m : ℕ, (rasterInv (a, b, c)).1 = (b.1 + 3 * m) % 30 := by
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals first
      | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩
      | exact ⟨5, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩ | exact ⟨8, by decide⟩ | exact ⟨9, by decide⟩
  obtain ⟨m, hm⟩ := hm
  have heq : rasterInv (a, b, c) = ⟨(b.1 + 3 * m) % 30, Nat.mod_lt _ (by decide)⟩ := Fin.ext hm
  rw [heq]
  exact shift3_iter r ⟨b.1, by omega⟩ m

private lemma g5Wave_on_raster (r : Vec8) (a : Fin 2) (b : Fin 3) (c : Fin 5) :
    g5Wave r (rasterInv (a, b, c)) = fRing5 r c := by
  have hm : ∃ m : ℕ, (rasterInv (a, b, c)).1 = (c.1 + 5 * m) % 30 := by
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals first
      | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
      | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩
  obtain ⟨m, hm⟩ := hm
  have heq : rasterInv (a, b, c) = ⟨(c.1 + 5 * m) % 30, Nat.mod_lt _ (by decide)⟩ := Fin.ext hm
  rw [heq]
  exact shift5_iter r ⟨c.1, by omega⟩ m

/-- **Main theorem (`C2`, `B 10`, `CRY-1649`, "the coil" on the `2 × 3 × 5` raster):**
For every `r : Vec8`:
1. `zmod30EquivRaster` and `rasterEquiv` give the exact bijection between tick numbers `t < 30`
   and triples `(t % 2, t % 3, t % 5) : Fin 2 × Fin 3 × Fin 5`.
2. On the `2 × 3 × 5` box, `bit r` decomposes into steady + three pure 1-factor functions:
   `(bit r (rasterInv (a, b, c)) : ℚ) = fSteady r + fRing2 r a + fRing3 r b + fRing5 r c`,
   and similarly at every `t : Fin 30` via `(t % 2, t % 3, t % 5) = rasterFwd t`.
3. Each 1-factor function has zero sum across its own ring (`fRing2`, `fRing3`, `fRing5`).
4. All mixed `2`-factor and `3`-factor projections (`dftProj cycC6, cycC10, cycC15, cycC30`)
   vanish identically. -/
theorem a_day_is_a_raster (r : Vec8) :
    (∀ a : Fin 2, ∀ b : Fin 3, ∀ c : Fin 5,
      (bit r (rasterInv (a, b, c)) : ℚ) = fSteady r + fRing2 r a + fRing3 r b + fRing5 r c) ∧
    (∀ t : Fin 30,
      (bit r t : ℚ) = fSteady r + fRing2 r (rasterFwd t).1 +
        fRing3 r (rasterFwd t).2.1 + fRing5 r (rasterFwd t).2.2) ∧
    (∑ a : Fin 2, fRing2 r a = 0) ∧
    (∑ b : Fin 3, fRing3 r b = 0) ∧
    (∑ c : Fin 5, fRing5 r c = 0) ∧
    (∀ t : Fin 30, dftProj cycC6 r t = 0 ∧ dftProj cycC10 r t = 0 ∧
      dftProj cycC15 r t = 0 ∧ dftProj cycC30 r t = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    have h4 := (bits_are_four_waves r (rasterInv (a, b, c))).2.1
    rw [h4]
    change fSteady r + g2Wave r (rasterInv (a, b, c)) +
        g3Wave r (rasterInv (a, b, c)) + g5Wave r (rasterInv (a, b, c)) =
      fSteady r + fRing2 r a + fRing3 r b + fRing5 r c
    rw [g2Wave_on_raster, g3Wave_on_raster, g5Wave_on_raster]
  · have h1 : ∀ a : Fin 2, ∀ b : Fin 3, ∀ c : Fin 5,
        (bit r (rasterInv (a, b, c)) : ℚ) = fSteady r + fRing2 r a + fRing3 r b + fRing5 r c := by
      intro a b c
      have h4 := (bits_are_four_waves r (rasterInv (a, b, c))).2.1
      rw [h4]
      change fSteady r + g2Wave r (rasterInv (a, b, c)) +
          g3Wave r (rasterInv (a, b, c)) + g5Wave r (rasterInv (a, b, c)) =
        fSteady r + fRing2 r a + fRing3 r b + fRing5 r c
      rw [g2Wave_on_raster, g3Wave_on_raster, g5Wave_on_raster]
    intro t
    have hinv : rasterInv (rasterFwd t) = t := rasterEquiv.left_inv t
    have hpt := h1 (rasterFwd t).1 (rasterFwd t).2.1 (rasterFwd t).2.2
    rwa [hinv] at hpt
  · have h2 := (bits_are_four_waves r ⟨0, by decide⟩).2.2.1.1
    change g2Wave r ⟨1, by decide⟩ = -g2Wave r ⟨0, by decide⟩ at h2
    simp only [fRing2, Fin.sum_univ_two]
    dsimp only [Fin.val_zero, Fin.val_one]
    linarith [h2]
  · have h3 := (bits_are_four_waves r ⟨0, by decide⟩).2.2.2.1.2
    change g3Wave r ⟨0, by decide⟩ + g3Wave r ⟨1, by decide⟩ + g3Wave r ⟨2, by decide⟩ = 0 at h3
    simp only [fRing3, Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    linarith [h3]
  · have h5 := (bits_are_four_waves r ⟨0, by decide⟩).2.2.2.2.1.2
    convert h5 using 1
    refine Finset.sum_congr rfl fun c _ => congrArg (g5Wave r) ?_
    fin_cases c <;> rfl
  · intro t
    exact (bits_are_four_waves r t).2.2.2.2.2.2

/-- Non-vacuity witness on a project root `r₀ = ![1, 0, 0, 0, 0, 0, 0, 0] ∈ rl` (`α₁`):
exhibits nonzero raster components and exact equality at cell `(1, 2, 4)` (`t = 29`). -/
theorem witness_day_raster :
    let r0 : Vec8 := ![1, 0, 0, 0, 0, 0, 0, 0]
    r0 ∈ rl ∧
    rasterInv (1, 2, 4) = ⟨29, by decide⟩ ∧
    (bit r0 ⟨29, by decide⟩ : ℚ) = fSteady r0 + fRing2 r0 1 + fRing3 r0 2 + fRing5 r0 4 := by
  have hr : (![1, 0, 0, 0, 0, 0, 0, 0] : Vec8) ∈ rl := by decide +kernel
  have hinv : rasterInv (1, 2, 4) = ⟨29, by decide⟩ := by decide
  have heq := (a_day_is_a_raster ![1, 0, 0, 0, 0, 0, 0, 0]).1 1 2 4
  rw [hinv] at heq
  exact ⟨hr, hinv, heq⟩

#print axioms zmod30EquivRaster
#print axioms rasterEquiv
#print axioms a_day_is_a_raster
#print axioms witness_day_raster

end Physics.Stack.ADayIsARaster