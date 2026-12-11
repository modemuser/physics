import Mathlib
import TopDown.Floor.HubAndBox

/-!
# The part is the whole: two exact cases (BOT-268, our holon picture) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-281, COS-049
**Shows:**
- A wiring by a monoid: node `(x, t)` hands on to `(x * a t, t + 1)` and `(x * b t, t + 1)`; the grown graph is every node reached from the first node `(1, 0)`.
- The XOR row: `xorRow d x i = x (i - d) xor x (i + d)` on any commutative group of places. `xorRow_twice`: two ticks are one tick of the same rule at twice the spacing (textbook: over the field of two, squaring is additive, `(T⁻ᵈ + Tᵈ)² = T⁻²ᵈ + T²ᵈ`); `xorRow_pow`: `2^k` ticks are one tick at spacing `2^k • d`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Cosmos.PartIsWhole

/-! ## 1. A wiring by a monoid: the part below a gate is a copy of the whole -/

section MonoidWiring

variable {M : Type*} [Monoid M] [IsLeftCancelMul M]

/-- Gate `u` hands on to gate `v`: one layer on, by the step `a` or `b` of `u`'s layer. -/
def Feeds (a b : ℕ → M) (u v : M × ℕ) : Prop :=
  v.2 = u.2 + 1 ∧ (v.1 = u.1 * a u.2 ∨ v.1 = u.1 * b u.2)

/-- The part below a gate: every gate it reaches forward (itself included). -/
def Future (a b : ℕ → M) (g : M × ℕ) : Set (M × ℕ) :=
  {v | Relation.ReflTransGen (Feeds a b) g v}

/-- The map that lays the whole onto the part below `(g, s)`. -/
def shiftMap (g : M) (s : ℕ) (u : M × ℕ) : M × ℕ := (g * u.1, s + u.2)

theorem shiftMap_injective (g : M) (s : ℕ) : Function.Injective (shiftMap g s) := by
  rintro ⟨x, k⟩ ⟨y, l⟩ h
  simp only [shiftMap, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  exact Prod.ext (mul_left_cancel h1) (by omega)

/-- **The map carries the hand-on relation, both ways**, the steps of the copy being those of the
part's own layer on. -/
theorem feeds_shift (a b : ℕ → M) (g : M) (s : ℕ) (u v : M × ℕ) :
    Feeds (fun t => a (s + t)) (fun t => b (s + t)) u v ↔
      Feeds a b (shiftMap g s u) (shiftMap g s v) := by
  obtain ⟨x, k⟩ := u
  obtain ⟨y, l⟩ := v
  simp only [Feeds, shiftMap]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨by omega, Or.inl (by rw [h2, mul_assoc])⟩
    · exact ⟨by omega, Or.inr (by rw [h2, mul_assoc])⟩
  · rintro ⟨h1, h2 | h2⟩
    · refine ⟨by omega, Or.inl ?_⟩
      rw [mul_assoc] at h2
      exact mul_left_cancel h2
    · refine ⟨by omega, Or.inr ?_⟩
      rw [mul_assoc] at h2
      exact mul_left_cancel h2

/-- **The part below `(g, s)` is the image of the whole, grown with the steps from layer `s` on.** -/
theorem future_eq_image (a b : ℕ → M) (g : M) (s : ℕ) :
    Future a b (g, s) =
      shiftMap g s '' Future (fun t => a (s + t)) (fun t => b (s + t)) (1, 0) := by
  ext v
  constructor
  · intro hv
    simp only [Future, Set.mem_ofPred_eq] at hv
    induction hv with
    | refl => exact ⟨(1, 0), Relation.ReflTransGen.refl, by simp [shiftMap]⟩
    | tail _ hwv ih =>
      obtain ⟨u, hu, rfl⟩ := ih
      rename_i w _
      obtain ⟨h1, h2⟩ := hwv
      obtain ⟨x, k⟩ := u
      simp only [shiftMap] at h1 h2
      rcases h2 with h2 | h2
      · refine ⟨(x * a (s + k), k + 1), Relation.ReflTransGen.tail hu ⟨rfl, Or.inl rfl⟩, ?_⟩
        obtain ⟨y, l⟩ := w
        simp only [shiftMap] at h1 h2 ⊢
        rw [h2, h1, mul_assoc]; rfl
      · refine ⟨(x * b (s + k), k + 1), Relation.ReflTransGen.tail hu ⟨rfl, Or.inr rfl⟩, ?_⟩
        obtain ⟨y, l⟩ := w
        simp only [shiftMap] at h1 h2 ⊢
        rw [h2, h1, mul_assoc]; rfl
  · rintro ⟨u, hu, rfl⟩
    simp only [Future, Set.mem_ofPred_eq] at hu ⊢
    induction hu with
    | refl =>
      simp only [shiftMap, mul_one, add_zero]
      exact Relation.ReflTransGen.refl
    | tail _ hwv ih =>
      exact Relation.ReflTransGen.tail ih ((feeds_shift a b g s _ _).mp hwv)

/-- **The part is the whole**: with the same two steps at every layer, the part below every gate
is the image of the whole graph from the first gate, by a one-to-one map that carries the
hand-on relation onto itself, both ways. -/
theorem part_is_whole (a b : M) (g : M) (s : ℕ) :
    Future (fun _ => a) (fun _ => b) (g, s) =
        shiftMap g s '' Future (fun _ => a) (fun _ => b) (1, 0) ∧
      Function.Injective (shiftMap g s) ∧
      ∀ u v, Feeds (fun _ => a) (fun _ => b) u v ↔
        Feeds (fun _ => a) (fun _ => b) (shiftMap g s u) (shiftMap g s v) :=
  ⟨future_eq_image (fun _ => a) (fun _ => b) g s, shiftMap_injective g s,
    feeds_shift (fun _ => a) (fun _ => b) g s⟩

end MonoidWiring

/-! ## 2. The XOR row: two ticks are the same rule at twice the spacing -/

section XorRow

variable {P : Type*} [AddCommGroup P]

/-- Each place takes the XOR of the two places `d` away. -/
def xorRow (d : P) (x : P → Bool) : P → Bool := fun i => xor (x (i - d)) (x (i + d))

/-- **Two ticks are one tick of the same rule at twice the spacing.** -/
theorem xorRow_twice (d : P) (x : P → Bool) : xorRow d (xorRow d x) = xorRow (d + d) x := by
  funext i
  simp only [xorRow]
  have e1 : i - d + d = i := sub_add_cancel i d
  have e2 : i + d - d = i := add_sub_cancel_right i d
  have e3 : i - d - d = i - (d + d) := by abel
  have e4 : i + d + d = i + (d + d) := by abel
  rw [e1, e2, e3, e4]
  cases x (i - (d + d)) <;> cases x i <;> cases x (i + (d + d)) <;> rfl

/-- **`2^k` ticks are one tick at spacing `2^k • d`.** -/
theorem xorRow_pow (d : P) (k : ℕ) (x : P → Bool) :
    (xorRow d)^[2 ^ k] x = xorRow ((2 ^ k) • d) x := by
  induction k generalizing x with
  | zero => simp [Function.iterate_one]
  | succ k ih =>
    have hf : (xorRow d)^[2 ^ k] = xorRow ((2 ^ k) • d) := funext ih
    rw [pow_succ, Function.iterate_mul, hf]
    show xorRow _ (xorRow _ x) = _
    rw [xorRow_twice, ← add_nsmul, ← two_mul, mul_comm]

/-- **The ring of eight of `HubAndBox`: two ticks of `ringA` are the same rule with the neighbours
two places off** (each chord a number `0 .. 255`, slot `i` its bit `i`). -/
theorem ringA_twice : ∀ c : Fin 256,
    TopDown.Floor.HubAndBox.ringA (TopDown.Floor.HubAndBox.ringA c.val) =
      (TopDown.Floor.HubAndBox.rot c.val 2 ^^^ TopDown.Floor.HubAndBox.rot c.val 6) % 256 := by
  decide +kernel

/-- **On the ring of eight, four ticks of the XOR row give nothing, for every start**: four ticks are
one tick at spacing four, and the two places four away are the same place. -/
theorem ring_eight_four_ticks (x : ZMod 8 → Bool) : (xorRow (1 : ZMod 8))^[4] x = fun _ => false := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, xorRow_pow]
  have h4 : (2 ^ 2 : ℕ) • (1 : ZMod 8) = 4 := by decide
  rw [h4]
  funext i
  have e : i - 4 = i + 4 := by
    have : (8 : ZMod 8) = 0 := rfl
    linear_combination (-1 : ZMod 8) * this
  simp only [xorRow]
  rw [e]
  cases x (i + 4) <;> rfl

end XorRow

end TopDown.Cosmos.PartIsWhole
