import TopDown.Horizon.WallTape
import TopDown.Horizon.MirrorIsTimeBackward

/-!
# The tape and the mirror: run backward off the tape, and run backward with no tape (WAL-177) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-178, WAL-179, WAL-180
**Shows:**
- (A1, a step with a wall) `withWall U w` is the inside step `U` followed by the wall `w`, which gives the next state and one entry.
- (A2, an exact inside) `exact_inside_rewinds`, `exact_inside_tape_from_end`: if the inside part of a step has a left inverse, then the start is given back from the end inside state alone, and the whole tape is worked out from the end inside state: the tape holds nothing the inside lacks, and running backward never.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.TapeAndMirror

set_option linter.unusedSectionVars false

/-! ## A step with a wall: run backward off the tape (A1) -/

section Wall

open TopDown.Horizon.WallTape

variable {S E : Type*}

/-- A step with a wall: the exact inside step `U`, then the wall `w`, which gives the next state
and the entry it throws away. -/
def withWall (U : S → S) (w : S → S × E) : S → S × E := fun s => w (U s)

/-- The way back: the wall's way back, fed the entry, then `U` run backward. -/
def backWith (Uinv : S → S) (wback : S × E → S) : S × E → S := fun p => Uinv (wback p)

/-- **(A1) `U` run backward after the wall's way back, fed the entry, undoes the step.** -/
theorem withWall_back (U Uinv : S → S) (hU : ∀ s, Uinv (U s) = s) (w : S → S × E)
    (wback : S × E → S) (hw : ∀ s, wback (w s) = s) (s : S) :
    backWith Uinv wback (withWall U w s) = s := by
  simp only [backWith, withWall, hw, hU]

/-- **(A1) `n` undos off the tape after `n` ticks give back the start, tape and all.** -/
theorem rewind_with_wall (U Uinv : S → S) (hU : ∀ s, Uinv (U s) = s) (w : S → S × E)
    (wback : S × E → S) (hw : ∀ s, wback (w s) = s) (n : ℕ) (x : S × Tape E) :
    (undo (backWith Uinv wback))^[n] (wallRun (withWall U w) n x) = x :=
  rewind _ _ (withWall_back U Uinv hU w wback hw) n x

/-- **(A1) Any exact way back is this one** on every pair the step can reach. -/
theorem back_forced (U Uinv : S → S) (hU : ∀ s, Uinv (U s) = s) (w : S → S × E)
    (wback : S × E → S) (hw : ∀ s, wback (w s) = s) (back : S × E → S)
    (hb : ∀ s, back (withWall U w s) = s) (p : S × E) (hp : p ∈ Set.range (withWall U w)) :
    back p = backWith Uinv wback p := by
  obtain ⟨s, rfl⟩ := hp
  rw [hb, withWall_back U Uinv hU w wback hw]

/-- For an exact `U`, the step with its entry is one-to-one exactly when the wall with its entry
is. -/
theorem withWall_injective_iff (U : S → S) (hU : Function.Bijective U) (w : S → S × E) :
    Function.Injective (withWall U w) ↔ Function.Injective w := by
  constructor
  · intro h a b hab
    obtain ⟨a', rfl⟩ := hU.2 a
    obtain ⟨b', rfl⟩ := hU.2 b
    have : a' = b' := h (by simp only [withWall, hab])
    rw [this]
  · intro h a b hab
    exact hU.1 (h hab)

/-- Forward and back are inverse on what the forward run reaches. -/
theorem joint_undo_on_range (step : S → S × E) (back : S × E → S) (hb : ∀ s, back (step s) = s)
    (y : S × Tape E) (hy : y ∈ Set.range (joint step)) : joint step (undo back y) = y := by
  obtain ⟨x, rfl⟩ := hy
  rw [undo_joint step back hb]

/-- Off an empty tape the undo stands still. -/
theorem undo_empty (back : S × E → S) (s : S) : undo back (s, ([] : Tape E)) = (s, []) := rfl

/-- **(A1) A lossy wall needs the tape.** If the wall's inside part throws something away, then for
an exact `U` no map of the inside state after `n ≥ 1` ticks gives back the start. -/
theorem lossy_wall_needs_tape (U : S → S) (hU : Function.Bijective U) (w : S → S × E)
    (hw : ¬ Function.Injective (inner w)) (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ f : S → S, ∀ s, f ((inner (withWall U w))^[n] s) = s := by
  apply no_rewind_from_inside _ _ n hn
  intro h
  apply hw
  intro a b hab
  obtain ⟨a', rfl⟩ := hU.2 a
  obtain ⟨b', rfl⟩ := hU.2 b
  have : a' = b' := h hab
  rw [this]

/-! ## An exact inside needs no tape (A2) -/

/-- **(A2)** If the inside part of a step has a left inverse `g`, the start is given back from
the end inside state alone. -/
theorem exact_inside_rewinds (step : S → S × E) (g : S → S) (hg : ∀ s, g (inner step s) = s)
    (n : ℕ) (s : S) (t : Tape E) : g^[n] (wallRun step n (s, t)).1 = s := by
  rw [inside_alone]
  exact (Function.LeftInverse.iterate hg n) s

/-- **(A2)** ... and the whole tape is worked out from the end inside state: it holds nothing the
inside lacks. -/
theorem exact_inside_tape_from_end (step : S → S × E) (g : S → S)
    (hg : ∀ s, g (inner step s) = s) (n : ℕ) (s : S) (t : Tape E) :
    (wallRun step n (s, t)).2 = WallTape.written step (g^[n] (wallRun step n (s, t)).1) n ++ t := by
  rw [exact_inside_rewinds step g hg n s t]
  exact tape_is_worked_out step s t n

end Wall

/-! ## The mirrored rule on any finite net (A2, A3) -/

section Net

open Complex TopDown.Horizon.MirrorFourLinks TopDown.Horizon.MirrorIsTimeBackward

variable {P L : Type*} [Fintype L] [DecidableEq P] (src dst : L → P) (rev : L → L)

/-- The mirrored step run backward is the plain step with the links reversed. -/
theorem mirror_back (hsr : ∀ l, src (rev l) = dst l) (hinv : ∀ l, rev (rev l) = l)
    (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x) (ψ : L → ℂ) :
    R rev (step src dst rev q θ (R rev (step src dst rev q (fun y => -θ y) ψ))) = ψ := by
  rw [step_R_step_neg src dst rev hsr hinv q θ hq, R_R rev hinv]

/-- **(A2) The mirrored rule needs no tape**, whatever mark is written beside it: its way back is
`R ∘ step θ ∘ R` on the inside state alone. -/
theorem mirror_needs_no_tape {E : Type*} (hsr : ∀ l, src (rev l) = dst l)
    (hinv : ∀ l, rev (rev l) = l) (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x)
    (mark : (L → ℂ) → E) (n : ℕ) (ψ : L → ℂ) (t : WallTape.Tape E) :
    (fun φ => R rev (step src dst rev q θ (R rev φ)))^[n]
      (WallTape.wallRun (fun φ => (step src dst rev q (fun y => -θ y) φ, mark φ)) n (ψ, t)).1 = ψ :=
  exact_inside_rewinds _ _ (fun φ => mirror_back src dst rev hsr hinv q θ hq φ) n ψ t

/-- **(A2)** The tape the mirrored rule writes is worked out from its end state. -/
theorem mirror_tape_from_end {E : Type*} (hsr : ∀ l, src (rev l) = dst l)
    (hinv : ∀ l, rev (rev l) = l) (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x)
    (mark : (L → ℂ) → E) (n : ℕ) (ψ : L → ℂ) (t : WallTape.Tape E) :
    let st := fun φ => (step src dst rev q (fun y => -θ y) φ, mark φ)
    (WallTape.wallRun st n (ψ, t)).2 =
      WallTape.written st ((fun φ => R rev (step src dst rev q θ (R rev φ)))^[n]
        (WallTape.wallRun st n (ψ, t)).1) n ++ t :=
  exact_inside_tape_from_end _ _ (fun φ => mirror_back src dst rev hsr hinv q θ hq φ) n ψ t

/-- **(A3) From the reversed state the mirrored rule retraces the plain run.** -/
theorem mirror_replay (hsr : ∀ l, src (rev l) = dst l) (hinv : ∀ l, rev (rev l) = l)
    (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x) (ψ : L → ℂ) :
    ∀ k n : ℕ, k ≤ n →
      (step src dst rev q (fun y => -θ y))^[k] (R rev ((step src dst rev q θ)^[n] ψ)) =
        R rev ((step src dst rev q θ)^[n - k] ψ) := by
  intro k
  induction k with
  | zero => intro n _; rfl
  | succ k ih =>
    intro n hk
    rw [Function.iterate_succ_apply', ih n (by omega)]
    have : n - k = (n - (k + 1)) + 1 := by omega
    rw [this, Function.iterate_succ_apply']
    exact step_neg_R_step src dst rev hsr hinv q θ hq _

/-- What arrives at a place after a tick, reversed: the arrival before, times `e^{−iθ}`. -/
theorem arrive_R_step_plain (hsr : ∀ l, src (rev l) = dst l) (hinv : ∀ l, rev (rev l) = l)
    (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x) (φ : L → ℂ) (x : P) :
    normSq (arrive dst (R rev (step src dst rev q θ φ)) x) = normSq (arrive dst φ x) := by
  have h := arrive_R_step src dst rev hsr hinv q (fun y => -θ y) φ x
  simp only [neg_neg] at h
  rw [h, map_mul]
  by_cases hn : nIn dst x = 0
  · have h0 : arrive dst φ x = 0 := by
      unfold arrive
      have : Finset.univ.filter (fun m => dst m = x) = ∅ := Finset.card_eq_zero.mp hn
      rw [this]; simp
    simp [h0]
  · have hq' : (q x : ℂ) = (nIn dst x : ℂ) := by rw [hq x]; push_cast; rfl
    have hn' : (nIn dst x : ℂ) ≠ 0 := by exact_mod_cast hn
    have e1 := MirrorFourLinks.exp_I_re_im (θ x)
    have hc : (nIn dst x : ℂ) * ((2 * Real.cos (-θ x) / q x : ℝ) : ℂ) - exp ((θ x : ℂ) * I) =
        exp (((-θ x : ℝ) : ℂ) * I) := by
      have e2 := MirrorFourLinks.exp_I_re_im (-θ x)
      rw [Real.cos_neg, Real.sin_neg] at e2
      rw [Real.cos_neg, e1, e2]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg]
      rw [hq']
      field_simp
      ring
    rw [hc]
    have : normSq (exp (((-θ x : ℝ) : ℂ) * I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
    rw [this, one_mul]

/-- The sum of the squares arriving at a place after a tick, reversed, is the sum before. -/
theorem squares_R_step (hsr : ∀ l, src (rev l) = dst l) (hinv : ∀ l, rev (rev l) = l)
    (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x) (φ : L → ℂ) (x : P) :
    ∑ m ∈ Finset.univ.filter (fun m => dst m = x), normSq (R rev (step src dst rev q θ φ) m) =
      ∑ m ∈ Finset.univ.filter (fun m => dst m = x), normSq (φ m) := by
  set F := Finset.univ.filter (fun m => dst m = x) with hF
  set c : ℂ := ((2 * Real.cos (θ x) / q x : ℝ) : ℂ)
  set e : ℂ := exp ((θ x : ℂ) * I)
  set a : ℂ := arrive dst φ x
  have hterm : ∀ m ∈ F, R rev (step src dst rev q θ φ) m = c * a - e * φ m := by
    intro m hm
    have hd := (Finset.mem_filter.mp hm).2
    simp only [R, step]
    rw [hsr, hd, hinv]
  rw [Finset.sum_congr rfl (fun m hm => by rw [hterm m hm])]
  have hexp : ∀ m, normSq (c * a - e * φ m) =
      normSq (c * a) + normSq (φ m) - 2 * (c * a * (starRingEnd ℂ) (e * φ m)).re := by
    intro m
    rw [Complex.normSq_sub, Complex.normSq_mul e]
    have : normSq e = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
    rw [this, one_mul]
  simp only [hexp]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum]
  have hsum : ∑ m ∈ F, (c * a * (starRingEnd ℂ) (e * φ m)).re =
      (c * a * (starRingEnd ℂ) (e * a)).re := by
    rw [← Complex.re_sum, ← Finset.mul_sum, ← map_sum, ← Finset.mul_sum]
    rfl
  rw [hsum]
  -- the cross term cancels the first: n c² |a|² = 2 c cos θ |a|²
  have hcard : (F.card : ℝ) = q x := by rw [hq x]; rfl
  have key : (F.card • normSq (c * a) : ℝ) = 2 * (c * a * (starRingEnd ℂ) (e * a)).re := by
    rw [nsmul_eq_mul, hcard]
    have e1 := MirrorFourLinks.exp_I_re_im (θ x)
    simp only [c, e]
    rw [e1]
    by_cases hq0 : q x = 0
    · simp [hq0]
    · rw [Complex.normSq_mul, map_mul, Complex.normSq_ofReal]
      have hre : ((((2 * Real.cos (θ x) / q x : ℝ) : ℂ)) * a *
          ((starRingEnd ℂ) ((Real.cos (θ x) : ℂ) + (Real.sin (θ x) : ℂ) * I) * (starRingEnd ℂ) a)).re
          = (2 * Real.cos (θ x) / q x) * Real.cos (θ x) * normSq a := by
        have : a * (starRingEnd ℂ) a = (normSq a : ℂ) := Complex.mul_conj a
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        have h2 : (((2 * Real.cos (θ x) / q x : ℝ) : ℂ)) * a *
            (((Real.cos (θ x) : ℂ) + (Real.sin (θ x) : ℂ) * -I) * (starRingEnd ℂ) a) =
            (((2 * Real.cos (θ x) / q x : ℝ) : ℂ)) *
              ((Real.cos (θ x) : ℂ) + (Real.sin (θ x) : ℂ) * -I) * (a * (starRingEnd ℂ) a) := by ring
        rw [h2, this]
        simp [Complex.mul_re]
        left
        rw [Complex.cos_ofReal_re]
      rw [hre]
      field_simp
  rw [key]
  ring

/-- **A place's tick keeps what it writes**: the reversed result of a tick writes, at every place,
what the state before the tick wrote (WAL-085's amount). -/
theorem written_R_step (hsr : ∀ l, src (rev l) = dst l) (hinv : ∀ l, rev (rev l) = l)
    (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x) (φ : L → ℂ) (x : P) :
    MirrorFourLinks.written dst q (R rev (step src dst rev q θ φ)) x =
      MirrorFourLinks.written dst q φ x := by
  unfold MirrorFourLinks.written
  rw [arrive_R_step_plain src dst rev hsr hinv q θ hq, squares_R_step src dst rev hsr hinv q θ hq]

/-- **(A3) The replay writes entry for entry, in reverse order, with the same sign.** The `k`-th
tick of the mirrored replay from `R ψₙ` writes at every place what the `(n−k−1)`-th tick of the
forward run wrote there. -/
theorem mirror_replay_writes (hsr : ∀ l, src (rev l) = dst l) (hinv : ∀ l, rev (rev l) = l)
    (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x) (ψ : L → ℂ) (k n : ℕ) (hk : k + 1 ≤ n) (x : P) :
    MirrorFourLinks.written dst q
        ((step src dst rev q (fun y => -θ y))^[k] (R rev ((step src dst rev q θ)^[n] ψ))) x =
      MirrorFourLinks.written dst q ((step src dst rev q θ)^[n - k - 1] ψ) x := by
  rw [mirror_replay src dst rev hsr hinv q θ hq ψ k n (by omega)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h2 : k + 1 + j - k - 1 = j := by omega
  have h1 : k + 1 + j - k = j + 1 := by omega
  rw [h2, h1, Function.iterate_succ_apply']
  exact written_R_step src dst rev hsr hinv q θ hq _ x

/-- `C` twice is nothing. -/
theorem C_C (hinv : ∀ l, rev (rev l) = l) (ψ : L → ℂ) : C rev (C rev ψ) = ψ := by
  funext l; simp [C, cj, R, hinv]

/-- **(A3) The plain rule also retraces**, from `C ψₙ` (links reversed, amounts conjugated). -/
theorem plain_replay (hsr : ∀ l, src (rev l) = dst l) (hinv : ∀ l, rev (rev l) = l)
    (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x) (ψ : L → ℂ) :
    ∀ k n : ℕ, k ≤ n →
      (step src dst rev q θ)^[k] (C rev ((step src dst rev q θ)^[n] ψ)) =
        C rev ((step src dst rev q θ)^[n - k] ψ) := by
  have one : ∀ φ, step src dst rev q θ (C rev (step src dst rev q θ φ)) = C rev φ := by
    intro φ
    have h := (time_reversal src dst rev hsr hinv q θ hq φ).2
    calc step src dst rev q θ (C rev (step src dst rev q θ φ))
        = C rev (C rev (step src dst rev q θ (C rev (step src dst rev q θ φ)))) := (C_C rev hinv _).symm
      _ = C rev φ := by rw [h]
  intro k
  induction k with
  | zero => intro n _; rfl
  | succ k ih =>
    intro n hk
    rw [Function.iterate_succ_apply', ih n (by omega)]
    have : n - k = (n - (k + 1)) + 1 := by omega
    rw [this, Function.iterate_succ_apply']
    exact one _

/-- Conjugation keeps what is written. -/
theorem written_cj (q : P → ℝ) (ψ : L → ℂ) (x : P) :
    MirrorFourLinks.written dst q (cj ψ) x = MirrorFourLinks.written dst q ψ x := by
  unfold MirrorFourLinks.written
  rw [arrive_cj]
  simp [cj]

/-- **(A3) The plain replay writes the same, entry for entry, in reverse order.** -/
theorem plain_replay_writes (hsr : ∀ l, src (rev l) = dst l) (hinv : ∀ l, rev (rev l) = l)
    (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x) (ψ : L → ℂ) (k n : ℕ) (hk : k + 1 ≤ n) (x : P) :
    MirrorFourLinks.written dst q
        ((step src dst rev q θ)^[k] (C rev ((step src dst rev q θ)^[n] ψ))) x =
      MirrorFourLinks.written dst q ((step src dst rev q θ)^[n - k - 1] ψ) x := by
  rw [plain_replay src dst rev hsr hinv q θ hq ψ k n (by omega)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h2 : k + 1 + j - k - 1 = j := by omega
  have h1 : k + 1 + j - k = j + 1 := by omega
  rw [h2, h1, Function.iterate_succ_apply']
  show MirrorFourLinks.written dst q (cj (R rev _)) x = _
  rw [written_cj, written_R_step src dst rev hsr hinv q θ hq]

end Net

end TopDown.Horizon.TapeAndMirror
