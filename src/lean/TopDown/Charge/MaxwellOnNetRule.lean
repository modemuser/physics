import Mathlib
import TopDown.Charge.MaxwellOnNet

/-!
# The scattering rule on a net: what it gives of Ampère's and Gauss's laws (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-024
**Shows:**
- `step_of_difference`: the electric count on a line, the difference `e = a v w − a w v`, changes in a step by the step of the sum `S` (the total arriving at a cell) along the line: `e (t+1) v w = e t v w − j t v w` with `j t v w = c (S w − S v)`.
- `current_antisymm`: the current `j` turns sign with the link.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Charge.MaxwellOnNetRule

open TopDown.Charge.MaxwellOnNet

variable {V : Type*} [Fintype V] (Adj : V → V → Prop) [DecidableRel Adj]

/-- The total arriving at a cell `v` at step `t`. -/
def S (a : ℕ → V → V → ℝ) (t : ℕ) (v : V) : ℝ := ∑ u, a t u v

/-- The electric count on the line `v w`: the difference of the two opposite links. -/
def e (a : ℕ → V → V → ℝ) (t : ℕ) (v w : V) : ℝ := a t v w - a t w v

/-- The current the rule makes: `c` times the step of the sum along the line. -/
def j (c : ℝ) (a : ℕ → V → V → ℝ) (t : ℕ) (v w : V) : ℝ :=
  if Adj v w then c * (S a t w - S a t v) else 0

/-- The scattering rule in time: out along a line, `c` times the sum arriving, minus what arrived
along that line; nothing where there is no line. -/
def Rule (c : ℝ) (a : ℕ → V → V → ℝ) : Prop :=
  ∀ t v w, a (t + 1) v w = if Adj v w then c * S a t v - a t w v else 0

/-- Amounts live on lines only. -/
def OnLines (a : ℕ → V → V → ℝ) : Prop := ∀ t v w, ¬ Adj v w → a t v w = 0

variable {Adj}

/-- **Ampère's law for the rule**: the electric count on a line changes in a step by minus the
current; no magnetic part. -/
theorem step_of_difference (hs : ∀ v w, Adj v w → Adj w v) {c : ℝ} {a : ℕ → V → V → ℝ} (hr : Rule Adj c a)
    (h0 : OnLines Adj a) (t : ℕ) (v w : V) :
    e a (t + 1) v w = e a t v w - j Adj c a t v w := by
  by_cases h : Adj v w
  · have h' : Adj w v := hs _ _ h
    have r1 := hr t v w
    have r2 := hr t w v
    simp only [e, j, r1, r2, h, h', if_true]
    ring
  · have h' : ¬ Adj w v := fun h'' => h (hs _ _ h'')
    have r1 := hr t v w
    have r2 := hr t w v
    simp only [e, j, r1, r2, h, h', if_false]
    rw [h0 t v w h, h0 t w v h']
    simp

/-- The same, as Ampère's law with Maxwell's term in the shape of `MaxwellOnNet.gauss_stays_true`:
the change of the electric count is a magnetic part, here nothing, minus the current. -/
theorem rule_is_ampere (hs : ∀ v w, Adj v w → Adj w v) {c : ℝ} {a : ℕ → V → V → ℝ} (hr : Rule Adj c a)
    (h0 : OnLines Adj a) :
    ∀ t u v, e a (t + 1) u v - e a t u v = (fun _ _ _ => (0 : ℝ)) t u v - j Adj c a t u v := by
  intro t u v
  rw [step_of_difference hs hr h0]
  ring

/-- The current turns sign when the link is turned round. -/
theorem current_antisymm (hs : ∀ v w, Adj v w → Adj w v) (c : ℝ) (a : ℕ → V → V → ℝ) (t : ℕ) :
    Antisymm (j Adj c a t) := by
  intro v w
  by_cases h : Adj v w
  · have h' : Adj w v := hs _ _ h
    simp only [j, h, h', if_true]
    ring
  · have h' : ¬ Adj w v := fun h'' => h (hs _ _ h'')
    simp [j, h, h']

/-- **The divergence of the electric count at a cell** changes by minus the current out of it. -/
theorem divergence_step (hs : ∀ v w, Adj v w → Adj w v) {c : ℝ} {a : ℕ → V → V → ℝ} (hr : Rule Adj c a)
    (h0 : OnLines Adj a) (t : ℕ) (v : V) :
    ∑ u, e a (t + 1) v u = ∑ u, e a t v u - ∑ u, j Adj c a t v u := by
  simp only [step_of_difference hs hr h0, Finset.sum_sub_distrib]

/-- **Gauss's law with the rule**: with a charge kept by the current the rule makes,
`Σ_u e t v u − ρ t v` is the same at every step. -/
theorem gauss_with_the_rule (hs : ∀ v w, Adj v w → Adj w v) {c : ℝ} {a : ℕ → V → V → ℝ}
    (hr : Rule Adj c a) (h0 : OnLines Adj a) (ρ : ℕ → V → ℝ)
    (hρ : ∀ t v, ρ (t + 1) v = ρ t v - ∑ u, j Adj c a t v u) (t : ℕ) (v : V) :
    ∑ u, e a t v u - ρ t v = ∑ u, e a 0 v u - ρ 0 v :=
  gauss_stays_true (fun t u v => e a t u v) (fun _ _ _ => 0) (j Adj c a) ρ
    (rule_is_ampere hs hr h0) (fun _ _ => by simp) hρ t v

/-- **The circulation of the electric count round a closed path along lines is kept.** -/
theorem circulation_kept (hs : ∀ v w, Adj v w → Adj w v) {c : ℝ} {a : ℕ → V → V → ℝ} (hr : Rule Adj c a)
    (h0 : OnLines Adj a) (p : List V) (hp : ∀ x ∈ links p, Adj x.1 x.2) (t : ℕ) :
    circ (e a (t + 1)) p = circ (e a t) p := by
  have h1 : circ (e a (t + 1)) p = circ (e a t) p - circ (j Adj c a t) p := by
    rw [← circ_sub]
    unfold circ
    congr 1
    apply List.map_congr_left
    intro x _
    exact step_of_difference hs hr h0 t x.1 x.2
  have h2 : circ (j Adj c a t) p = circ (fun u v => c * S a t v - c * S a t u) p := by
    unfold circ
    congr 1
    apply List.map_congr_left
    intro x hx
    simp only [j, hp x hx, if_true]
    ring
  have h3 : circ (fun u v => c * S a t v - c * S a t u) p = 0 := by
    exact gradient_round_a_loop (fun x => c * S a t x) p
  rw [h1, h2, h3, sub_zero]

end TopDown.Charge.MaxwellOnNetRule
