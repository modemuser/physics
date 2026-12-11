import TopDown.Horizon.TapeAndMirror

/-!
# One quarter-turn tick turns the mirrored replay into a plain `−i·R` (second read of runs 1287 to 1292) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-187
**Shows:**
- **Shown (any finite net; `src (rev l) = dst l`, `rev (rev l) = l`, `q x` the number of links that reach `x`; the field of turns `θ : P → ℝ` is ANY real field, it may differ from place to place).**
- `step_quarter`: the tick with `θ = π/2` at every place is `−i·R` (as a map on the amounts), because `cos (π/2) = 0` kills the sum and `e^{iπ/2} = i`. Needs no hypothesis on the net.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.ReplayByQuarterTurn

set_option linter.unusedSectionVars false

open Complex TopDown.Horizon.MirrorFourLinks TopDown.Horizon.MirrorIsTimeBackward

section Net

variable {P L : Type*} [Fintype L] [DecidableEq P] (src dst : L → P) (rev : L → L)

/-- **The tick with the quarter turn at every place is `−i·R`.** -/
theorem step_quarter_apply (q : P → ℝ) (ψ : L → ℂ) (l : L) :
    step src dst rev q (fun _ => Real.pi / 2) ψ l = (-I) * R rev ψ l := by
  have h : exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
    rw [exp_I_re_im, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  simp only [step, Real.cos_pi_div_two, h, R]
  simp

theorem step_quarter (q : P → ℝ) (ψ : L → ℂ) :
    step src dst rev q (fun _ => Real.pi / 2) ψ = fun l => (-I) * R rev ψ l :=
  funext (step_quarter_apply src dst rev q ψ)

/-- The tick is linear: a number times the state goes through. -/
theorem step_smul (q θ : P → ℝ) (c : ℂ) (ψ : L → ℂ) :
    step src dst rev q θ (fun l => c * ψ l) = fun l => c * step src dst rev q θ ψ l := by
  funext l
  have : arrive dst (fun l => c * ψ l) (src l) = c * arrive dst ψ (src l) := by
    unfold arrive; rw [Finset.mul_sum]
  simp only [step, this]
  ring

theorem step_iterate_smul (q θ : P → ℝ) (c : ℂ) (ψ : L → ℂ) (k : ℕ) :
    (step src dst rev q θ)^[k] (fun l => c * ψ l) = fun l => c * (step src dst rev q θ)^[k] ψ l := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step_smul]
    funext l
    rw [Function.iterate_succ_apply']

variable (hsr : ∀ l, src (rev l) = dst l) (hinv : ∀ l, rev (rev l) = l)
  (q : P → ℝ) (hq : ∀ x, q x = nIn dst x)
include hsr hinv hq

/-- **The replay.** Plain rule `T` ticks, one tick with the quarter turn at every place, then `T`
ticks of the mirrored rule: `−i·R` of the start, for every start. -/
theorem replay_quarter (θ : P → ℝ) (T : ℕ) (ψ : L → ℂ) :
    (step src dst rev q (fun y => -θ y))^[T]
        (step src dst rev q (fun _ => Real.pi / 2) ((step src dst rev q θ)^[T] ψ)) =
      fun l => (-I) * R rev ψ l := by
  rw [step_quarter]
  have hR : (fun l => (-I) * R rev ((step src dst rev q θ)^[T] ψ) l)
      = fun l => (-I) * (R rev ((step src dst rev q θ)^[T] ψ)) l := rfl
  rw [hR, step_iterate_smul]
  have := TopDown.Horizon.TapeAndMirror.mirror_replay src dst rev hsr hinv q θ hq ψ T T le_rfl
  rw [this]
  simp

/-- **Every start comes back as its link-reversed self times `−i`** (pointwise form). -/
theorem replay_returns_reversed (θ : P → ℝ) (T : ℕ) (ψ : L → ℂ) (l : L) :
    (step src dst rev q (fun y => -θ y))^[T]
        (step src dst rev q (fun _ => Real.pi / 2) ((step src dst rev q θ)^[T] ψ)) l =
      (-I) * ψ (rev l) := by
  rw [replay_quarter src dst rev hsr hinv q hq]; rfl

/-- **Half way**: after the quarter-turn tick and `t ≤ T` mirrored ticks the state is `−i·R` of the
plain state at tick `T − t`. -/
theorem halfway_quarter (θ : P → ℝ) (T t : ℕ) (ht : t ≤ T) (ψ : L → ℂ) :
    (step src dst rev q (fun y => -θ y))^[t]
        (step src dst rev q (fun _ => Real.pi / 2) ((step src dst rev q θ)^[T] ψ)) =
      fun l => (-I) * R rev ((step src dst rev q θ)^[T - t] ψ) l := by
  rw [step_quarter]
  have hR : (fun l => (-I) * R rev ((step src dst rev q θ)^[T] ψ) l)
      = fun l => (-I) * (R rev ((step src dst rev q θ)^[T] ψ)) l := rfl
  rw [hR, step_iterate_smul]
  have := TopDown.Horizon.TapeAndMirror.mirror_replay src dst rev hsr hinv q θ hq ψ t T ht
  rw [this]

/-- Total density: after the replay the sum of squared sizes over all links is the start's. -/
theorem replay_total_density (θ : P → ℝ) (T : ℕ) (ψ : L → ℂ) :
    ∑ l, normSq ((step src dst rev q (fun y => -θ y))^[T]
        (step src dst rev q (fun _ => Real.pi / 2) ((step src dst rev q θ)^[T] ψ)) l) =
      ∑ l, normSq (ψ l) := by
  have e : ∀ l, normSq ((step src dst rev q (fun y => -θ y))^[T]
        (step src dst rev q (fun _ => Real.pi / 2) ((step src dst rev q θ)^[T] ψ)) l) =
      normSq (ψ (rev l)) := by
    intro l
    rw [replay_returns_reversed src dst rev hsr hinv q hq, map_mul]
    simp
  simp only [e]
  exact Equiv.sum_comp (⟨rev, rev, hinv, hinv⟩ : L ≃ L) (fun l => normSq (ψ l))

/-- **At each place** the density that arrives at `x` after the replay (links reaching `x`) is the
start's density on the links leaving `x`: `R` carries the links reaching `x` onto those leaving it. -/
theorem replay_in_density (θ : P → ℝ) (T : ℕ) (ψ : L → ℂ) (x : P) :
    ∑ m ∈ Finset.univ.filter (fun m => dst m = x), normSq ((step src dst rev q (fun y => -θ y))^[T]
        (step src dst rev q (fun _ => Real.pi / 2) ((step src dst rev q θ)^[T] ψ)) m) =
      ∑ l ∈ Finset.univ.filter (fun l => src l = x), normSq (ψ l) := by
  have e : ∀ m, normSq ((step src dst rev q (fun y => -θ y))^[T]
        (step src dst rev q (fun _ => Real.pi / 2) ((step src dst rev q θ)^[T] ψ)) m) =
      normSq (ψ (rev m)) := by
    intro m
    rw [replay_returns_reversed src dst rev hsr hinv q hq, map_mul]
    simp
  simp only [e]
  refine Finset.sum_bij (fun m _ => rev m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    rw [hsr, hm]
  · intro a _ b _ h
    simpa [hinv] using congrArg rev h
  · intro l hl
    refine ⟨rev l, ?_, hinv l⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    have h2 := hsr (rev l)
    rw [hinv] at h2
    exact h2.symm.trans hl
  · intro m _; rfl

end Net

/-! ## The quarter turn at one place only is not a replay (one tiny net) -/

section OnePlace

/-- Two places, two links: link `0` leaves place `0`, link `1` leaves place `1`; `rev` swaps them,
so link `0` reaches place `1` and link `1` reaches place `0`. Each place is reached by one link,
so `q = 1`. -/
def sw (l : Fin 2) : Fin 2 := 1 - l

/-- The field with the quarter turn at place `0` only, and no turn at place `1`. -/
noncomputable def oneField (x : Fin 2) : ℝ := if x = 0 then Real.pi / 2 else 0

theorem arrive_sw (ψ : Fin 2 → ℂ) (x : Fin 2) : arrive sw ψ x = ψ (sw x) := by
  have : Finset.univ.filter (fun m : Fin 2 => sw m = x) = {sw x} := by
    revert x; decide
  unfold arrive; rw [this]; simp

theorem step_sw (θ : Fin 2 → ℝ) (ψ : Fin 2 → ℂ) (l : Fin 2) :
    step id sw sw (fun _ => (1 : ℝ)) θ ψ l =
      ((2 * Real.cos (θ l) : ℝ) - exp ((θ l : ℂ) * I)) * ψ (sw l) := by
  simp only [step, arrive_sw, id]
  simp
  ring

/-- **With the quarter turn at one place only, the composite (plain `T = 1` tick at no turn, the
one-place tick, the mirrored `T = 1` tick) is not `−i·R`**: on the start that is `1` on link `1`
and `0` on link `0`, link `0` carries `1`, while `−i·R` of it carries `−i`. Checked on this net
only, and for this field of turns (`θ = 0`). -/
theorem quarter_one_place_not_replay :
    ¬ (∀ ψ : Fin 2 → ℂ,
      step id sw sw (fun _ => (1 : ℝ)) (fun y => -(fun _ : Fin 2 => (0 : ℝ)) y)
        (step id sw sw (fun _ => (1 : ℝ)) oneField
          (step id sw sw (fun _ => (1 : ℝ)) (fun _ : Fin 2 => (0 : ℝ)) ψ)) =
        fun l => (-I) * R sw ψ l) := by
  intro h
  have h0 := congrFun (h (fun l => if l = 1 then (1 : ℂ) else 0)) 0
  simp only [step_sw, R] at h0
  have e1 : sw 0 = 1 := by decide
  have e2 : sw 1 = 0 := by decide
  simp [e1, e2, oneField] at h0
  norm_num at h0
  have := congrArg Complex.im h0
  simp at this

end OnePlace

end TopDown.Horizon.ReplayByQuarterTurn
