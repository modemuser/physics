import Mathlib
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame

/-!
# Left and Right Have Different Counts (`LeftAndRightHaveDifferentCounts`)

**Records:** CRY-1690
**Shows:**
- Proves the main results (chiral_counts_exact, left_and_right_disjoint_counts, no_map_exchanges_hands, no_bit_preserving_map_exchanges_hands, neg_preserves_counts) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.LeftAndRightHaveDifferentCounts

open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W theta)
open Physics.Tick.CountsOfARoot
  (Vec8 bit bitsOf emptyCount carryCount daySum)
open Physics.Tick.ClassesInTheTicksFrame
  (TickKind tickKind classes_are_whole_multiplets)

/-- Left-handed matter multiplets (`Q`, `L`) and their conjugates (`Qbar`, `Lbar`). -/
def isLeftHanded : TickKind → Bool
  | .Q | .Qbar | .L | .Lbar => true
  | _ => false

/-- Right-handed matter multiplets (`d^c`, `u^c`, `e^c`) and their conjugates. -/
def isRightHanded : TickKind → Bool
  | .dC | .dBar | .uC | .uBar | .eC | .eBar => true
  | _ => false

/-- Strict matter-only left/right predicates (`Q, L` vs `d^c, u^c, e^c`). -/
def isLeftMatter : TickKind → Bool
  | .Q | .L => true
  | _ => false

def isRightMatter : TickKind → Bool
  | .dC | .uC | .eC => true
  | _ => false

/-- Exact `(emptyCount, carryCount)` of each chiral kind on `rl`. -/
theorem chiral_counts_exact :
    ∀ r ∈ rl,
      ((tickKind r = .Q ∨ tickKind r = .Qbar) → emptyCount r = 14 ∧ carryCount r = 16) ∧
      ((tickKind r = .L ∨ tickKind r = .Lbar) → emptyCount r = 15 ∧ carryCount r = 15) ∧
      ((tickKind r = .dC ∨ tickKind r = .dBar) → emptyCount r = 16 ∧ carryCount r = 14) ∧
      ((tickKind r = .uC ∨ tickKind r = .uBar) → emptyCount r = 18 ∧ carryCount r = 12) ∧
      ((tickKind r = .eC ∨ tickKind r = .eBar) → emptyCount r = 24 ∧ carryCount r = 6) := by
  intro r hr
  have hc := classes_are_whole_multiplets.1 r hr
  refine ⟨fun h => hc.2.2.1.mp h, fun h => hc.2.2.2.1.mp ?_,
    fun h => hc.2.2.2.2.1.mp h, fun h => hc.2.2.2.2.2.1.mp ?_,
    fun h => hc.2.2.2.2.2.2.1.mp h⟩
  · rcases h with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
  · rcases h with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]

/-- **Sharp separation:** no left-handed root in `rl` shares `(emptyCount, carryCount)` (or `bitsOf`)
    with any right-handed root in `rl`. -/
theorem left_and_right_disjoint_counts :
    ∀ r₁ ∈ rl, ∀ r₂ ∈ rl,
      isLeftHanded (tickKind r₁) = true →
      isRightHanded (tickKind r₂) = true →
      (emptyCount r₁, carryCount r₁) ≠ (emptyCount r₂, carryCount r₂) ∧
      bitsOf r₁ ≠ bitsOf r₂ := by
  intro r₁ hr₁ r₂ hr₂ hL hR
  have hc₁ := chiral_counts_exact r₁ hr₁
  have hc₂ := chiral_counts_exact r₂ hr₂
  have h1 : (emptyCount r₁ = 14 ∧ carryCount r₁ = 16) ∨
      (emptyCount r₁ = 15 ∧ carryCount r₁ = 15) := by
    cases hk : tickKind r₁ <;> simp [isLeftHanded, hk] at hL
    · exact Or.inl (hc₁.1 (Or.inl hk))
    · exact Or.inl (hc₁.1 (Or.inr hk))
    · exact Or.inr (hc₁.2.1 (Or.inl hk))
    · exact Or.inr (hc₁.2.1 (Or.inr hk))
  have h2 : (emptyCount r₂ = 16 ∧ carryCount r₂ = 14) ∨
      (emptyCount r₂ = 18 ∧ carryCount r₂ = 12) ∨
      (emptyCount r₂ = 24 ∧ carryCount r₂ = 6) := by
    cases hk : tickKind r₂ <;> simp [isRightHanded, hk] at hR
    · exact Or.inl (hc₂.2.2.1 (Or.inl hk))
    · exact Or.inl (hc₂.2.2.1 (Or.inr hk))
    · exact Or.inr (Or.inl (hc₂.2.2.2.1 (Or.inl hk)))
    · exact Or.inr (Or.inl (hc₂.2.2.2.1 (Or.inr hk)))
    · exact Or.inr (Or.inr (hc₂.2.2.2.2 (Or.inl hk)))
    · exact Or.inr (Or.inr (hc₂.2.2.2.2 (Or.inr hk)))
  have hne : (emptyCount r₁, carryCount r₁) ≠ (emptyCount r₂, carryCount r₂) := by
    intro heq
    have hE : emptyCount r₁ = emptyCount r₂ := congrArg Prod.fst heq
    rcases h1 with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases h2 with ⟨b, _⟩ | ⟨b, _⟩ | ⟨b, _⟩ <;> omega
  refine ⟨hne, fun hbits => hne ?_⟩
  unfold emptyCount carryCount
  rw [hbits]

/-- **Impossibility of exchanging hands:**
    No map `f : Vec8 → Vec8` that preserves `(emptyCount, carryCount)` (in particular, no map
    preserving `bitsOf`) can map any left-handed root in `rl` to a right-handed root in `rl`,
    or exchange `isLeftMatter` with `isRightMatter`. -/
theorem no_map_exchanges_hands (f : Vec8 → Vec8)
    (hf : ∀ r ∈ rl, emptyCount (f r) = emptyCount r ∧ carryCount (f r) = carryCount r) :
    (∀ r ∈ rl, f r ∈ rl → isLeftHanded (tickKind r) = true → isRightHanded (tickKind (f r)) = false) ∧
    (∀ r ∈ rl, f r ∈ rl → isRightHanded (tickKind r) = true → isLeftHanded (tickKind (f r)) = false) := by
  constructor <;> intro r hr hfr hkind
  · by_contra hcon
    have hR : isRightHanded (tickKind (f r)) = true := by
      cases hc : isRightHanded (tickKind (f r)) <;> simp_all
    have hdisj := (left_and_right_disjoint_counts r hr (f r) hfr hkind hR).1
    exact hdisj (Prod.ext (hf r hr).1.symm (hf r hr).2.symm)
  · by_contra hcon
    have hL : isLeftHanded (tickKind (f r)) = true := by
      cases hc : isLeftHanded (tickKind (f r)) <;> simp_all
    have hdisj := (left_and_right_disjoint_counts (f r) hfr r hr hL hkind).1
    exact hdisj (Prod.ext (hf r hr).1 (hf r hr).2)

/-- Corollary for bit-preserving maps. -/
theorem no_bit_preserving_map_exchanges_hands (f : Vec8 → Vec8)
    (hf : ∀ r ∈ rl, bitsOf (f r) = bitsOf r) :
    ∀ r ∈ rl, f r ∈ rl →
      (isLeftHanded (tickKind r) = true → isRightHanded (tickKind (f r)) = false) ∧
      (isRightHanded (tickKind r) = true → isLeftHanded (tickKind (f r)) = false) := by
  have hc : ∀ r ∈ rl, emptyCount (f r) = emptyCount r ∧ carryCount (f r) = carryCount r := by
    intro r hr; unfold emptyCount carryCount; rw [hf r hr]; exact ⟨rfl, rfl⟩
  have hn := no_map_exchanges_hands f hc
  intro r hr hfr
  exact ⟨hn.1 r hr hfr, hn.2 r hr hfr⟩

/-- Exact effect of root negation `r ↦ -r`: preserves every bit's zero/nonzero status, hence keeps
    `(emptyCount, carryCount)` invariant while negating `daySum` and swapping each kind with its conjugate. -/
theorem neg_preserves_counts (r : Vec8) :
    (∀ t : Fin 30, bit (-r) t = -bit r t) ∧
    emptyCount (-r) = emptyCount r ∧
    carryCount (-r) = carryCount r ∧
    daySum (-r) = -daySum r := by
  have hbit : ∀ t : Fin 30, bit (-r) t = -bit r t := by
    intro t; unfold bit pair
    rw [Matrix.mulVec_neg, neg_dotProduct]
  have hbits : bitsOf (-r) = (bitsOf r).map Neg.neg := by
    unfold bitsOf; rw [List.map_map]
    refine List.map_congr_left fun t _ => ?_
    exact hbit t
  have heq0 : ∀ x : ℤ, decide (-x = 0) = decide (x = 0) := fun x => by
    simp [neg_eq_zero]
  have hne0 : ∀ x : ℤ, decide (-x ≠ 0) = decide (x ≠ 0) := fun x => by
    simp [neg_eq_zero]
  refine ⟨hbit, ?_, ?_, ?_⟩
  · unfold emptyCount; rw [hbits, List.countP_map]
    exact List.countP_congr fun x _ => by simp [neg_eq_zero]
  · unfold carryCount; rw [hbits, List.countP_map]
    exact List.countP_congr fun x _ => by simp [neg_eq_zero]
  · unfold daySum pair
    rw [neg_dotProduct]

end Physics.Tick.LeftAndRightHaveDifferentCounts
