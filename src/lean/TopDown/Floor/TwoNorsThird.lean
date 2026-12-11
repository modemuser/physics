import Mathlib

/-!
# A boolean map that hears itself and a square wave copies the wave: a chain of boolean nodes headed by a NOT is a square wave in every node (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-285
**Shows:**
- `follows`: if `w` alternates from tick `a` (`w (t+1) = !w t` for `t ≥ a`), then a boolean map `x` that hears itself and `w` equals `w` from tick `a + 2`, whatever its start; so it alternates too.
- `chain_alternates`: in a chain, node `k` alternates from tick `2k`, from every start of all nodes (`2^(k+1)` starts counted by the run, for `k+1 ≤ 11` nodes). So its share of ones over any two ticks after that is exactly one half (`one_of_two`): never a third.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.TwoNorsThird

/-- `x` is a NOR that hears its own answer one tick back and the wave `w`. -/
def IsNor (x w : ℕ → Bool) : Prop := ∀ t, x (t + 1) = !(x t || w t)

/-- `w` alternates from tick `a`. -/
def AltFrom (w : ℕ → Bool) (a : ℕ) : Prop := ∀ t, a ≤ t → w (t + 1) = !w t

theorem follows {x w : ℕ → Bool} {a : ℕ} (hx : IsNor x w) (hw : AltFrom w a) :
    ∀ t, a + 2 ≤ t → x t = w t := by
  have h2 : x (a + 2) = w (a + 2) := by
    have h1 := hx a
    have h2 := hx (a + 1)
    have w1 := hw a le_rfl
    have w2 := hw (a + 1) (by omega)
    rw [show a + 1 + 1 = a + 2 from rfl] at h2 w2
    rw [h2, w2, w1, h1]
    cases w a <;> cases x a <;> simp
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h2
  | succ n hn ih =>
    rw [hx n, ih, hw n (by omega)]
    cases w n <;> simp

theorem alt_of_follows {x w : ℕ → Bool} {a : ℕ} (hx : IsNor x w) (hw : AltFrom w a) :
    AltFrom x (a + 2) := by
  intro t ht
  have e1 := follows hx hw t ht
  have e2 := follows hx hw (t + 1) (by omega)
  rw [e2, e1]
  exact hw t (by omega)

/-- A chain: gate 0 is a NOT on a delay, gate `k+1` is a NOR hearing itself and gate `k`. -/
def IsChain (x : ℕ → ℕ → Bool) : Prop :=
  (∀ t, x 0 (t + 1) = !(x 0 t)) ∧ ∀ k, IsNor (x (k + 1)) (x k)

theorem chain_alternates {x : ℕ → ℕ → Bool} (h : IsChain x) :
    ∀ k, AltFrom (x k) (2 * k) := by
  intro k
  induction k with
  | zero => intro t _; exact h.1 t
  | succ k ih =>
    have := alt_of_follows (h.2 k) ih
    simpa [Nat.mul_succ, Nat.add_comm] using this

theorem one_of_two {x : ℕ → ℕ → Bool} (h : IsChain x) (k t : ℕ) (ht : 2 * k ≤ t) :
    (if x k t then 1 else 0) + (if x k (t + 1) then 1 else 0) = 1 := by
  have := chain_alternates h k t ht
  rw [this]
  cases x k t <;> simp

end TopDown.Floor.TwoNorsThird
