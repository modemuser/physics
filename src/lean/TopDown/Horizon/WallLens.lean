import TopDown.Horizon.WallTape
import TopDown.Region.RegionSettles

/-!
# The lens: when the tape finds the needle (WAL-123) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-127
**Shows:**
- (1) `with_end_states`: if the step with its discard is one-to-one, the two tapes together with the two end states fix `δ`. Trivial: it is `WallTape.wallRun_injective` twice. And `end_states_needed`: a step that is one-to-one and writes nothing (`A = 1`, `D = 0`) shows that this says nothing about the tapes alone.
- (2) The tapes alone, what the outside sees. `written_eq_iff`: two tapes are equal exactly when they agree tick by tick (any step). `written_add` (the lens is linear, part (4)): for a linear step, the tape of `x + δ` is the entrywise sum of the tapes of `x` and of `δ`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.WallLens

open TopDown.Horizon.WallTape

/-! ## Tapes, for any step -/

section General

variable {S E : Type*}

theorem written_length (step : S → S × E) (s : S) (n : ℕ) : (written step s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [written, ih]

/-- Two tapes of `n` ticks are equal exactly when they agree tick by tick. -/
theorem written_eq_iff (step : S → S × E) (s s' : S) (n : ℕ) :
    written step s n = written step s' n ↔
      ∀ j < n, discard step ((inner step)^[j] s) = discard step ((inner step)^[j] s') := by
  induction n with
  | zero => simp [written]
  | succ n ih =>
    simp only [written, List.cons.injEq, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact h2 j h
      · exact h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩

/-- Equal tapes after `n` ticks have equal newest `n` entries. -/
theorem new_entries_eq (step : S → S × E) (s s' : S) (t t' : Tape E) (n : ℕ)
    (h : (wallRun step n (s, t)).2 = (wallRun step n (s', t')).2) :
    written step s n = written step s' n := by
  rw [tape_is_worked_out, tape_is_worked_out] at h
  exact List.append_inj_left h (by rw [written_length, written_length])

end General

/-! ## The linear step -/

section Linear

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The linear inside step `x ↦ A x`, writing the entry `D x`. -/
def linStep (A : V →ₗ[K] V) (D : V →ₗ[K] W) (x : V) : V × W := (A x, D x)

/-- `δ` is never seen by the tape: `D (Aʲ δ) = 0` for every `j`. -/
def Unseen (A : V →ₗ[K] V) (D : V →ₗ[K] W) (δ : V) : Prop := ∀ j : ℕ, D ((A ^ j) δ) = 0

theorem discard_lin (A : V →ₗ[K] V) (D : V →ₗ[K] W) (y : V) :
    WallTape.discard (linStep A D) y = D y := rfl

theorem inner_iter (A : V →ₗ[K] V) (D : V →ₗ[K] W) (j : ℕ) (x : V) :
    (inner (linStep A D))^[j] x = (A ^ j) x := by
  rw [Module.End.pow_apply]; rfl

theorem linear_written_eq_iff (A : V →ₗ[K] V) (D : V →ₗ[K] W) (x y : V) (n : ℕ) :
    written (linStep A D) x n = written (linStep A D) y n ↔
      ∀ j < n, D ((A ^ j) x) = D ((A ^ j) y) := by
  rw [written_eq_iff]; simp only [inner_iter]; rfl

/-- **(4) The lens is linear.** The tape of `x + δ` is the entrywise sum of the tapes of `x` and
of `δ`. -/
theorem written_add (A : V →ₗ[K] V) (D : V →ₗ[K] W) (x δ : V) : ∀ n : ℕ,
    written (linStep A D) (x + δ) n =
      List.zipWith (· + ·) (written (linStep A D) x n) (written (linStep A D) δ n)
  | 0 => rfl
  | n + 1 => by
    simp only [written, List.zipWith_cons_cons, written_add A D x δ n, inner_iter, discard_lin,
      map_add]

theorem written_smul (A : V →ₗ[K] V) (D : V →ₗ[K] W) (c : K) (δ : V) : ∀ n : ℕ,
    written (linStep A D) (c • δ) n = (written (linStep A D) δ n).map (c • ·)
  | 0 => rfl
  | n + 1 => by
    simp only [written, List.map_cons, written_smul A D c δ n, inner_iter, discard_lin, map_smul]

/-- **An unseen needle is never found.** The run with it writes exactly the tape of the run
without it, after any number of ticks. -/
theorem unseen_needle_never_found (A : V →ₗ[K] V) (D : V →ₗ[K] W) (δ : V) (hδ : Unseen A D δ)
    (x : V) (t : Tape W) (n : ℕ) :
    (wallRun (linStep A D) n (x + δ, t)).2 = (wallRun (linStep A D) n (x, t)).2 := by
  rw [tape_is_worked_out, tape_is_worked_out]
  congr 1
  rw [linear_written_eq_iff]
  intro j _
  rw [map_add, map_add, hδ j, add_zero]

/-- The tape after `n` ticks fixes the state exactly when nothing nonzero is unseen in the first
`n` ticks. -/
theorem tape_sees_at_iff (A : V →ₗ[K] V) (D : V →ₗ[K] W) (n : ℕ) :
    (∀ x y, written (linStep A D) x n = written (linStep A D) y n → x = y) ↔
      ∀ δ, (∀ j < n, D ((A ^ j) δ) = 0) → δ = 0 := by
  constructor
  · intro h δ hδ
    apply h δ 0
    rw [linear_written_eq_iff]
    intro j hj; rw [hδ j hj, map_zero, map_zero]
  · intro h x y hxy
    rw [linear_written_eq_iff] at hxy
    have := h (x - y) (fun j hj => by rw [map_sub, map_sub, hxy j hj, sub_self])
    exact sub_eq_zero.1 this

/-- **Cayley and Hamilton.** A `δ` unseen in the first `dim` ticks is unseen for ever. -/
theorem unseen_of_first [FiniteDimensional K V] (A : V →ₗ[K] V) (D : V →ₗ[K] W) (δ : V)
    (h : ∀ j < Module.finrank K V, D ((A ^ j) δ) = 0) : Unseen A D δ := by
  intro m
  set p := A.charpoly with hpdef
  have hp : p.Monic := LinearMap.charpoly_monic A
  have hdeg : p.natDegree = Module.finrank K V := LinearMap.charpoly_natDegree A
  have hA : A ^ m = Polynomial.aeval A (Polynomial.X ^ m %ₘ p) := by
    have := congrArg (Polynomial.aeval A) (Polynomial.modByMonic_add_div (Polynomial.X ^ m) p)
    rw [map_add, map_mul, hpdef, LinearMap.aeval_self_charpoly, zero_mul, add_zero, map_pow,
      Polynomial.aeval_X] at this
    exact this.symm
  rw [hA, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [LinearMap.smul_apply, map_smul]
  by_cases hi : i < Module.finrank K V
  · rw [h i hi, smul_zero]
  · have hlt : (Polynomial.X ^ m %ₘ p).degree < (i : WithBot ℕ) := by
      refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hp) ?_
      rw [Polynomial.degree_eq_natDegree hp.ne_zero, hdeg]
      exact_mod_cast not_lt.1 hi
    rw [Polynomial.coeff_eq_zero_of_degree_lt hlt, zero_smul]

/-- `dim` ticks of tape are enough once nothing nonzero is unseen. -/
theorem tape_sees_by_dim [FiniteDimensional K V] (A : V →ₗ[K] V) (D : V →ₗ[K] W)
    (hobs : ∀ δ, Unseen A D δ → δ = 0) (n : ℕ) (hn : Module.finrank K V ≤ n) :
    ∀ x y, written (linStep A D) x n = written (linStep A D) y n → x = y :=
  (tape_sees_at_iff A D n).2 fun δ hδ =>
    hobs δ (unseen_of_first A D δ fun j hj => hδ j (lt_of_lt_of_le hj hn))

/-- **(2) The tape finds every needle after some number of ticks exactly when nothing nonzero is
unseen.** One direction holds by the definition of `Unseen`. The content is the other: nothing
unseen gives that `dim` ticks suffice (Cayley and Hamilton, the textbook observability theorem). -/
theorem tape_finds_iff [FiniteDimensional K V] (A : V →ₗ[K] V) (D : V →ₗ[K] W) :
    (∃ n, ∀ x y, written (linStep A D) x n = written (linStep A D) y n → x = y) ↔
      ∀ δ, Unseen A D δ → δ = 0 := by
  constructor
  · rintro ⟨n, hn⟩ δ hδ
    exact (tape_sees_at_iff A D n).1 hn δ fun j _ => hδ j
  · intro hobs
    exact ⟨_, tape_sees_by_dim A D hobs _ le_rfl⟩

/-- **(2) The tapes alone find the needle.** If nothing nonzero is unseen and `n ≥ dim`: two
pairs of runs (each pair: without and with a needle) whose tapes agree have the same needle,
whatever their starts and earlier tapes. -/
theorem tapes_alone_find_needle [FiniteDimensional K V] (A : V →ₗ[K] V) (D : V →ₗ[K] W)
    (hobs : ∀ δ, Unseen A D δ → δ = 0) (n : ℕ) (hn : Module.finrank K V ≤ n)
    (x x' δ δ' : V) (t t' : Tape W)
    (h0 : (wallRun (linStep A D) n (x, t)).2 = (wallRun (linStep A D) n (x', t')).2)
    (h1 : (wallRun (linStep A D) n (x + δ, t)).2 = (wallRun (linStep A D) n (x' + δ', t')).2) :
    δ = δ' := by
  have e0 := (linear_written_eq_iff A D _ _ n).1 (new_entries_eq _ _ _ _ _ n h0)
  have e1 := (linear_written_eq_iff A D _ _ n).1 (new_entries_eq _ _ _ _ _ n h1)
  apply tape_sees_by_dim A D hobs n hn
  rw [linear_written_eq_iff]
  intro j hj
  have a0 := e0 j hj
  have a1 := e1 j hj
  rw [map_add, map_add, map_add, map_add, a0] at a1
  exact add_left_cancel a1

/-- **The lens.** If nothing nonzero is unseen and `n ≥ dim`, a map from the two tapes (without,
with the needle) gives back the needle. A choice (`Classical.choice`), not a construction; it
depends on `A`, `D` and `n`, and the two runs share their earlier tape. -/
theorem lens_exists [FiniteDimensional K V] (A : V →ₗ[K] V) (D : V →ₗ[K] W)
    (hobs : ∀ δ, Unseen A D δ → δ = 0) (n : ℕ) (hn : Module.finrank K V ≤ n) :
    ∃ lens : Tape W → Tape W → V, ∀ (x δ : V) (t : Tape W),
      lens (wallRun (linStep A D) n (x, t)).2 (wallRun (linStep A D) n (x + δ, t)).2 = δ := by
  classical
  let P : Tape W → Tape W → V × V × Tape W → Prop := fun T0 T1 p =>
    T0 = (wallRun (linStep A D) n (p.1, p.2.2)).2 ∧
      T1 = (wallRun (linStep A D) n (p.1 + p.2.1, p.2.2)).2
  refine ⟨fun T0 T1 => if h : ∃ p, P T0 T1 p then h.choose.2.1 else 0, ?_⟩
  intro x δ t
  have hex : ∃ p, P (wallRun (linStep A D) n (x, t)).2 (wallRun (linStep A D) n (x + δ, t)).2 p :=
    ⟨(x, δ, t), rfl, rfl⟩
  simp only [dif_pos hex]
  obtain ⟨h0, h1⟩ := hex.choose_spec
  exact (tapes_alone_find_needle A D hobs n hn _ _ _ _ _ _ h0 h1).symm

/-- **(1) With the end states, trivially.** If the step with its discard is one-to-one, the two
tapes with the two end states fix the needle. -/
theorem with_end_states (A : V →ₗ[K] V) (D : V →ₗ[K] W) (hinj : Function.Injective (linStep A D))
    (n : ℕ) (x x' δ δ' : V) (t t' : Tape W)
    (h0 : wallRun (linStep A D) n (x, t) = wallRun (linStep A D) n (x', t'))
    (h1 : wallRun (linStep A D) n (x + δ, t) = wallRun (linStep A D) n (x' + δ', t')) :
    δ = δ' := by
  have e0 := congrArg Prod.fst (wallRun_injective _ hinj n h0)
  have e1 := congrArg Prod.fst (wallRun_injective _ hinj n h1)
  simp only at e0 e1
  rw [e0] at e1
  exact add_left_cancel e1

/-- **(1) says nothing of the tapes alone.** A step that keeps its inside and writes nothing is
one-to-one, and every needle is unseen. -/
theorem end_states_needed :
    Function.Injective (linStep (1 : ℝ →ₗ[ℝ] ℝ) (0 : ℝ →ₗ[ℝ] ℝ)) ∧
      Unseen (1 : ℝ →ₗ[ℝ] ℝ) (0 : ℝ →ₗ[ℝ] ℝ) 1 := by
  refine ⟨fun a b h => ?_, fun j => rfl⟩
  have := congrArg Prod.fst h
  simpa [linStep] using this

/-- **The eraser with the lens.** Rewind, subtract what the lens read from the two tapes, replay:
the run that never had the needle. `lens_exists` gives such a `lens` when nothing nonzero is
unseen and `n ≥ dim`. The lens is given the tape of the run without the needle, so this is not
the needled run's tape alone; it also needs the step, the needle's tick `n`, and one needle. -/
theorem eraser_by_lens (A : V →ₗ[K] V) (D : V →ₗ[K] W) (n : ℕ) (lens : Tape W → Tape W → V)
    (hlens : ∀ (x δ : V) (t : Tape W),
      lens (wallRun (linStep A D) n (x, t)).2 (wallRun (linStep A D) n (x + δ, t)).2 = δ)
    (back : V × W → V) (hb : ∀ s, back (linStep A D s) = s) (s₀ : V) (t₀ : Tape W) (k : ℕ)
    (δ : V) :
    let y := wallRun (linStep A D) k (s₀, t₀)
    let z := (undo back)^[n] (wallRun (linStep A D) n (y.1 + δ, y.2))
    wallRun (linStep A D) n
        (z.1 - lens (wallRun (linStep A D) n y).2 (wallRun (linStep A D) n (y.1 + δ, y.2)).2, z.2)
      = wallRun (linStep A D) (k + n) (s₀, t₀) := by
  intro y z
  have hl := hlens y.1 δ y.2
  simp only [Prod.mk.eta] at hl
  rw [hl]
  exact eraser (linStep A D) back hb (· + δ) (· - δ) (fun s => add_sub_cancel_right s δ) s₀ t₀ k n

/-- **Smeared in time.** An inside of two amounts; each tick the second moves into the first's
place and the first is written. One tick of tape misses a needle in the second; two find all. -/
def smearA : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := LinearMap.inl ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ ℝ

theorem smear_needs_two :
    ¬ (∀ x y, written (linStep smearA (LinearMap.fst ℝ ℝ ℝ)) x 1 =
        written (linStep smearA (LinearMap.fst ℝ ℝ ℝ)) y 1 → x = y) ∧
      (∀ x y, written (linStep smearA (LinearMap.fst ℝ ℝ ℝ)) x 2 =
        written (linStep smearA (LinearMap.fst ℝ ℝ ℝ)) y 2 → x = y) := by
  refine ⟨fun h => ?_, fun x y hxy => ?_⟩
  · have := h (0, 0) (0, 1) (by
      rw [linear_written_eq_iff]; intro j hj
      obtain rfl : j = 0 := by omega
      simp)
    simp at this
  · rw [linear_written_eq_iff] at hxy
    have h0 := hxy 0 (by norm_num)
    have h1 := hxy 1 (by norm_num)
    simp only [pow_zero, Module.End.one_apply, LinearMap.fst_apply, pow_one, smearA,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply, LinearMap.inl_apply] at h0 h1
    exact Prod.ext h0 h1

/-! ## (3) Two eyes -/

variable {W₁ W₂ : Type*} [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]

/-- The α eye on a step writing pairs is the linear step writing the first part. -/
theorem alpha_eye (A : V →ₗ[K] V) (D₁ : V →ₗ[K] W₁) (D₂ : V →ₗ[K] W₂) :
    throughEye Prod.fst (linStep A (D₁.prod D₂)) = linStep A D₁ := rfl

/-- The ω eye: the second part. -/
theorem omega_eye (A : V →ₗ[K] V) (D₁ : V →ₗ[K] W₁) (D₂ : V →ₗ[K] W₂) :
    throughEye Prod.snd (linStep A (D₁.prod D₂)) = linStep A D₂ := rfl

/-- **(3)** Unseen by both eyes exactly when unseen by each. -/
theorem unseen_pair_iff (A : V →ₗ[K] V) (D₁ : V →ₗ[K] W₁) (D₂ : V →ₗ[K] W₂) (δ : V) :
    Unseen A (D₁.prod D₂) δ ↔ Unseen A D₁ δ ∧ Unseen A D₂ δ := by
  constructor
  · intro h
    exact ⟨fun j => congrArg Prod.fst (h j), fun j => congrArg Prod.snd (h j)⟩
  · rintro ⟨h1, h2⟩ j
    exact Prod.ext (h1 j) (h2 j)

/-- **(3) Each eye alone misses, both together see.** Two amounts kept; the first written as
the code entry, the second as the heat entry. -/
theorem two_eyes_lens :
    (∀ δ, Unseen (1 : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
        ((LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)) δ → δ = 0) ∧
      Unseen (1 : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (LinearMap.fst ℝ ℝ ℝ) (0, 1) ∧
      Unseen (1 : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (LinearMap.snd ℝ ℝ ℝ) (1, 0) := by
  refine ⟨fun δ h => ?_, fun j => by simp, fun j => by simp⟩
  have := h 0
  simpa using this

end Linear

/-! ## (4) Linear while no piece changes -/

section Piecewise

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*}

/-- The product of the linear maps of the pieces the run from `x` passes through. -/
def along (g : V → V) (piece : V → ι) (L : ι → V →ₗ[K] V) (x : V) : ℕ → V →ₗ[K] V
  | 0 => LinearMap.id
  | n + 1 => L (piece (g^[n] x)) ∘ₗ along g piece L x n

/-- **(4)** For a step linear on each piece, while the two runs are in the same piece at every
tick, the change is a linear map of `δ`, fixed by the run without the needle. -/
theorem piecewise_linear_while_same_piece (g : V → V) (piece : V → ι) (L : ι → V →ₗ[K] V)
    (hg : ∀ x, g x = L (piece x) x) (x δ : V) : ∀ n : ℕ,
    (∀ j < n, piece (g^[j] (x + δ)) = piece (g^[j] x)) →
      g^[n] (x + δ) = g^[n] x + along g piece L x n δ
  | 0, _ => rfl
  | n + 1, h => by
    have ih := piecewise_linear_while_same_piece g piece L hg x δ n
      (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hg, hg (g^[n] x),
      h n (Nat.lt_succ_self n), ih, map_add]
    rfl

/-- The entries written by a linear discard change linearly too, while no piece changes. -/
theorem entries_linear_while_same_piece {W : Type*} [AddCommGroup W] [Module K W] (g : V → V)
    (piece : V → ι) (L : ι → V →ₗ[K] V) (hg : ∀ x, g x = L (piece x) x) (D : V →ₗ[K] W)
    (x δ : V) (n : ℕ) (h : ∀ j < n, piece (g^[j] (x + δ)) = piece (g^[j] x)) :
    D (g^[n] (x + δ)) - D (g^[n] x) = D (along g piece L x n δ) := by
  rw [piecewise_linear_while_same_piece g piece L hg x δ n h, map_add, add_sub_cancel_left]

end Piecewise

/-- A sign-snap of one amount: slope `a` at or above `0`, `b` below. -/
noncomputable def snap (a b u : ℝ) : ℝ := if 0 ≤ u then a * u else b * u

/-- **(4) The snap is linear exactly while no sign flips.** With two different slopes, the change
from `u` to `u + d` is the linear prediction exactly when `u` and `u + d` are on the same side
(or `u + d` lands on `0`). -/
theorem snap_linear_iff (a b u d : ℝ) (hab : a ≠ b) :
    snap a b (u + d) - snap a b u = (if 0 ≤ u then a else b) * d ↔
      ((0 ≤ u ↔ 0 ≤ u + d) ∨ u + d = 0) := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  unfold snap
  by_cases h1 : 0 ≤ u <;> by_cases h2 : 0 ≤ u + d
  · rw [if_pos h2, if_pos h1, if_pos h1]
    exact ⟨fun _ => Or.inl ⟨fun _ => h2, fun _ => h1⟩, fun _ => by ring⟩
  · rw [if_neg h2, if_pos h1, if_pos h1]
    constructor
    · intro h
      have : (b - a) * (u + d) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hba
      · exact Or.inr h'
    · rintro (h | h)
      · exact absurd (h.1 h1) h2
      · exact absurd (h ▸ le_refl (0 : ℝ)) h2
  · rw [if_pos h2, if_neg h1, if_neg h1]
    constructor
    · intro h
      have : (a - b) * (u + d) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hab'
      · exact Or.inr h'
    · rintro (h | h)
      · exact absurd (h.2 h2) h1
      · linear_combination (a - b) * h
  · rw [if_neg h2, if_neg h1, if_neg h1]
    exact ⟨fun _ => Or.inl ⟨fun h => absurd h h1, fun h => absurd h h2⟩, fun _ => by ring⟩

/-! ## What the tape never sees is what the inside keeps -/

section Kept

open TopDown.Region.RegionSettles

variable {K M : Type*} [Fintype K] [Fintype M]

/-- **Unseen for ever is kept for ever.** For a step whose squares balance (after, plus written,
equals before), `v` is never seen by the tape exactly when it keeps its squares at every tick. -/
theorem unseen_iff_kept (T : (K → ℝ) → (K → ℝ)) (Dd : (K → ℝ) → (M → ℝ))
    (hbal : ∀ v, squares (T v) + squares (Dd v) = squares v) (v : K → ℝ) :
    (∀ j, Dd (T^[j] v) = 0) ↔ ∀ n, squares (T^[n] v) = squares v := by
  constructor
  · intro h n
    induction n with
    | zero => rfl
    | succ n ih =>
      have := hbal (T^[n] v)
      rw [h n, squares_zero, add_zero] at this
      rw [Function.iterate_succ_apply', this, ih]
  · intro h j
    have hb := hbal (T^[j] v)
    have h1 := h (j + 1)
    rw [Function.iterate_succ_apply'] at h1
    rw [h1, h j] at hb
    exact eq_zero_of_squares (by linarith)

theorem squares_iter_le (T : (K → ℝ) → (K → ℝ)) (Dd : (K → ℝ) → (M → ℝ))
    (hbal : ∀ v, squares (T v) + squares (Dd v) = squares v) (v : K → ℝ) (n : ℕ) :
    squares (T^[n] v) ≤ squares v := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := hbal (T^[n] v)
    have := squares_nonneg (Dd (T^[n] v))
    rw [Function.iterate_succ_apply']; linarith

/-- **Every nonzero filling leaks exactly when no nonzero filling is unseen.** -/
theorem leaks_iff_tape_sees (T : (K → ℝ) → (K → ℝ)) (Dd : (K → ℝ) → (M → ℝ))
    (hbal : ∀ v, squares (T v) + squares (Dd v) = squares v) :
    (∀ v, v ≠ 0 → ∃ n, squares (T^[n] v) < squares v) ↔
      ∀ v, (∀ j, Dd (T^[j] v) = 0) → v = 0 := by
  constructor
  · intro h v hv
    by_contra hne
    obtain ⟨n, hn⟩ := h v hne
    rw [(unseen_iff_kept T Dd hbal v).1 hv n] at hn
    exact lt_irrefl _ hn
  · intro h v hv
    have : ¬ ∀ j, Dd (T^[j] v) = 0 := fun hu => hv (h v hu)
    push Not at this
    obtain ⟨j, hj⟩ := this
    refine ⟨j + 1, ?_⟩
    have hb := hbal (T^[j] v)
    have hpos : 0 < squares (Dd (T^[j] v)) :=
      lt_of_le_of_ne (squares_nonneg _) (fun h0 => hj (eq_zero_of_squares h0.symm))
    have := squares_iter_le T Dd hbal v j
    rw [Function.iterate_succ_apply']; linarith

end Kept

section Region

open TopDown.Region.RegionSettles TopDown.Region.RegionBalance Finset

variable {ι L : Type*} [Fintype L] [DecidableEq ι]

/-- A region's tape: each tick, what is sent out over the edge (`inl`), and what the echo drops
because it is off the inner links (`inr`; nothing after the first tick). -/
noncomputable def regionTape (N : Net ι L) (q : ℝ) (R : Finset ι) (x : L → ℝ) : L ⊕ L → ℝ
  | Sum.inl l => if N.src l ∈ R ∧ N.dst l ∉ R then tick N q (inside N R x) l else 0
  | Sum.inr l => x l - inside N R x l

theorem region_balance_tape (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) (x : L → ℝ) :
    squares (echo N q R x) + squares (regionTape N q R x) = squares x := by
  have hb := echo_balance N q hq R hcard x
  have hsplit : squares (regionTape N q R x) =
      ∑ l ∈ univ.filter (fun l => N.src l ∈ R ∧ N.dst l ∉ R), tick N q (inside N R x) l ^ 2
        + ∑ l, (x l - inside N R x l) ^ 2 := by
    unfold squares
    rw [Fintype.sum_sum_type, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [regionTape]; split_ifs <;> simp
  have hin : squares (inside N R x) + ∑ l, (x l - inside N R x l) ^ 2 = squares x := by
    unfold squares
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [inside]; split_ifs <;> ring
  rw [hsplit]; linarith

/-- **A region leaks exactly when its tape sees every filling.** Not joined to the lens theorems.
For a region of
`RegionSettles`, `Leaks` holds exactly when no nonzero filling is unseen by the region's tape:
the kept fillings are exactly the needles that no tape of the region ever finds. -/
theorem region_leaks_iff_tape_sees (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) :
    Leaks N q R ↔ ∀ x, (∀ j, regionTape N q R ((echo N q R)^[j] x) = 0) → x = 0 := by
  rw [← leaks_iff_tape_sees _ _ (region_balance_tape N q hq R hcard)]
  constructor
  · intro h x hx
    obtain ⟨n, hn⟩ := leaks_all N q hq R hcard h x hx
    exact ⟨n, by rwa [← Module.End.pow_apply]⟩
  · intro h x _ hx
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨n, by rwa [Module.End.pow_apply]⟩

end Region

end TopDown.Horizon.WallLens
