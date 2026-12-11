import TopDown.Quantum.RecordsMeet

/-!
# Which of Bell's assumptions the map keeps: marks at the far places, on any local net (QUA-120) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-122
**Shows:**
- `far_holding_blind_A`, `far_holding_blind_B`: what `A` holds at tick `t` does not change with `b` while `B` is not within `t` links of `A`, and the other way round (`reading_place_blind`, reused). This is parameter independence, from local steps and settings entering at their own place (both hypotheses).
- `far_marks_at_most_two`: with both places out of each other's reach at tick `t`, Bell's sum of the marks read at `A` and at `B`, averaged over the past, is at most 2 in size. This is the textbook CHSH bound (`GatherAndBell.bell_average`), here with its locality premise derived from local steps on any net.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

noncomputable section

namespace TopDown.Quantum.BellWhichAssumption

open Finset TopDown.Region.RegionBalance TopDown.Quantum.RecordsMeet TopDown.Quantum.GatherAndBell

variable {ι L X H : Type*} (N : Net ι L)

/-- **A's holding is blind to B's setting** while `B` is not within `t` links of `A`. -/
theorem far_holding_blind_A (A B : ι)
    (step : Bool → Bool → H → ℕ → (ι → X) → ι → X) (s₀ : Bool → Bool → H → ι → X)
    (hloc : ∀ a b h k, IsLocal N (step a b h k))
    (hB : ∀ a b b' h k s v, v ≠ B → step a b h k s v = step a b' h k s v)
    (hB₀ : ∀ a b b' h v, v ≠ B → s₀ a b h v = s₀ a b' h v)
    (t : ℕ) (hBA : ¬ Within N t B A) (a b : Bool) (h : H) :
    run (step a b h) (s₀ a b h) t A = run (step a false h) (s₀ a false h) t A :=
  reading_place_blind N A B (fun a b => step a b h) (fun a b => s₀ a b h)
    (fun a b k => hloc a b h k) (fun a b b' k s v hv => hB a b b' h k s v hv)
    (fun a b b' v hv => hB₀ a b b' h v hv) a b false t hBA

/-- **B's holding is blind to A's setting** while `A` is not within `t` links of `B`. -/
theorem far_holding_blind_B (A B : ι)
    (step : Bool → Bool → H → ℕ → (ι → X) → ι → X) (s₀ : Bool → Bool → H → ι → X)
    (hloc : ∀ a b h k, IsLocal N (step a b h k))
    (hA : ∀ a a' b h k s v, v ≠ A → step a b h k s v = step a' b h k s v)
    (hA₀ : ∀ a a' b h v, v ≠ A → s₀ a b h v = s₀ a' b h v)
    (t : ℕ) (hAB : ¬ Within N t A B) (a b : Bool) (h : H) :
    run (step a b h) (s₀ a b h) t B = run (step false b h) (s₀ false b h) t B :=
  reading_place_blind N B A (fun b a => step a b h) (fun b a => s₀ a b h)
    (fun b a k => hloc a b h k) (fun b a a' k s v hv => hA a a' b h k s v hv)
    (fun b a a' v hv => hA₀ a a' b h v hv) b a false t hAB

/-- **Marks read at the two far places, out of each other's reach, give at most 2.** Any net, any
content, any local steps; settings entering only at their own place; the shared past weighted
the same for every choice of settings. -/
theorem far_marks_at_most_two (A B : ι)
    (step : Bool → Bool → H → ℕ → (ι → X) → ι → X) (s₀ : Bool → Bool → H → ι → X)
    (hloc : ∀ a b h k, IsLocal N (step a b h k))
    (hA : ∀ a a' b h k s v, v ≠ A → step a b h k s v = step a' b h k s v)
    (hA₀ : ∀ a a' b h v, v ≠ A → s₀ a b h v = s₀ a' b h v)
    (hB : ∀ a b b' h k s v, v ≠ B → step a b h k s v = step a b' h k s v)
    (hB₀ : ∀ a b b' h v, v ≠ B → s₀ a b h v = s₀ a b' h v)
    (t : ℕ) (hBA : ¬ Within N t B A) (hAB : ¬ Within N t A B)
    (mA mB : X → Bool) (s : Finset H) (w : H → ℝ) (hw : ∀ h ∈ s, 0 ≤ w h)
    (hsum : ∑ h ∈ s, w h = 1) :
    |∑ h ∈ s, w h *
        (sgn (mA (run (step false false h) (s₀ false false h) t A))
            * sgn (mB (run (step false false h) (s₀ false false h) t B))
          - sgn (mA (run (step false true h) (s₀ false true h) t A))
            * sgn (mB (run (step false true h) (s₀ false true h) t B))
          + sgn (mA (run (step true false h) (s₀ true false h) t A))
            * sgn (mB (run (step true false h) (s₀ true false h) t B))
          + sgn (mA (run (step true true h) (s₀ true true h) t A))
            * sgn (mB (run (step true true h) (s₀ true true h) t B)))| ≤ 2 := by
  have bA := far_holding_blind_A N A B step s₀ hloc hB hB₀ t hBA
  have bB := far_holding_blind_B N A B step s₀ hloc hA hA₀ t hAB
  have key := bell_average s w hw hsum
    (fun x h => mA (run (step x false h) (s₀ x false h) t A))
    (fun y h => mB (run (step false y h) (s₀ false y h) t B))
  simp only [bellSum] at key
  simp only [bA _ true, bB true _]
  exact key

/-- **Above 2 needs reach**: if the averaged sum of marks read at `A` and `B` passes 2, then one
of the two places is within `t` links of the other at the tick the marks are read. -/
theorem above_two_needs_reach (A B : ι)
    (step : Bool → Bool → H → ℕ → (ι → X) → ι → X) (s₀ : Bool → Bool → H → ι → X)
    (hloc : ∀ a b h k, IsLocal N (step a b h k))
    (hA : ∀ a a' b h k s v, v ≠ A → step a b h k s v = step a' b h k s v)
    (hA₀ : ∀ a a' b h v, v ≠ A → s₀ a b h v = s₀ a' b h v)
    (hB : ∀ a b b' h k s v, v ≠ B → step a b h k s v = step a b' h k s v)
    (hB₀ : ∀ a b b' h v, v ≠ B → s₀ a b h v = s₀ a b' h v)
    (t : ℕ) (mA mB : X → Bool) (s : Finset H) (w : H → ℝ) (hw : ∀ h ∈ s, 0 ≤ w h)
    (hsum : ∑ h ∈ s, w h = 1)
    (habove : 2 < |∑ h ∈ s, w h *
        (sgn (mA (run (step false false h) (s₀ false false h) t A))
            * sgn (mB (run (step false false h) (s₀ false false h) t B))
          - sgn (mA (run (step false true h) (s₀ false true h) t A))
            * sgn (mB (run (step false true h) (s₀ false true h) t B))
          + sgn (mA (run (step true false h) (s₀ true false h) t A))
            * sgn (mB (run (step true false h) (s₀ true false h) t B))
          + sgn (mA (run (step true true h) (s₀ true true h) t A))
            * sgn (mB (run (step true true h) (s₀ true true h) t B)))|) :
    Within N t B A ∨ Within N t A B := by
  by_contra hc
  rw [not_or] at hc
  have := far_marks_at_most_two N A B step s₀ hloc hA hA₀ hB hB₀ t hc.1 hc.2 mA mB s w hw hsum
  linarith

end TopDown.Quantum.BellWhichAssumption
