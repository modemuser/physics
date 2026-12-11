import TopDown.Horizon.Membrane
import TopDown.Horizon.PlaceShows

/-!
# The wall is the tape (WAL-122) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-123
**Shows:**
- (a) `tape_only_adds`, `earlier_tape_kept`: the tape grows by one entry a tick, and every earlier tape is the tail of every later one: no step changes what is on it.
- (b) `joint_injective_iff`: the joint step is one-to-one exactly when the step with its discard is (`step` injective). `wallRun_injective`: then the end pair fixes the start, after any number of ticks. `can_rewind_iff`: a `back` exists exactly then; `rewind`: `n` undos after `n` ticks give back the start exactly.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.WallTape

variable {S E : Type*}

/-! ## The definitions -/

/-- The inside part of a step. -/
def inner (step : S → S × E) (s : S) : S := (step s).1

/-- What a step throws away: its entry. -/
def discard (step : S → S × E) (s : S) : E := (step s).2

/-- The tape: the list of entries, the newest at the front. The wall. -/
abbrev Tape (E : Type*) := List E

/-- The joint step on (inside, tape): the inside steps, the entry is written on the tape. -/
def joint (step : S → S × E) (x : S × Tape E) : S × Tape E :=
  ((step x.1).1, (step x.1).2 :: x.2)

/-- `n` ticks of the joint step. -/
def wallRun (step : S → S × E) (n : ℕ) (x : S × Tape E) : S × Tape E := (joint step)^[n] x

/-- What the outside sees: the tape, nothing of the inside. -/
def outsideSees (x : S × Tape E) : Tape E := x.2

/-- What the inside sees: the inside state, nothing of the tape. -/
def insideSees (x : S × Tape E) : S := x.1

/-- The tape that `n` ticks from `s` write, worked out from the start (newest first). -/
def written (step : S → S × E) (s : S) : ℕ → Tape E
  | 0 => []
  | n + 1 => discard step ((inner step)^[n] s) :: written step s n

/-- Undo one tick: read the newest entry with the inside state, put back the state before, take
the entry off. On an empty tape it does nothing. -/
def undo (back : S × E → S) : S × Tape E → S × Tape E
  | (s, e :: t) => (back (s, e), t)
  | (s, []) => (s, [])

/-- The step seen through an eye that keeps only `look` of each entry. -/
def throughEye {E' : Type*} (look : E → E') (step : S → S × E) (s : S) : S × E' :=
  ((step s).1, look (step s).2)

theorem wallRun_succ (step : S → S × E) (n : ℕ) (x : S × Tape E) :
    wallRun step (n + 1) x = joint step (wallRun step n x) :=
  Function.iterate_succ_apply' _ _ _

/-- The tape is the membrane's outside: the wall reads the discard, the outside writes it. -/
theorem wallRun_eq_membrane (step : S → S × E) (s : S) (t : Tape E) (n : ℕ) :
    wallRun step n (s, t) =
      Membrane.run (inner step) (discard step) (fun t e => e :: t) s t n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wallRun_succ, ih]; rfl

/-- The inside goes its own way (`Membrane.inside_alone`): the tape never writes back. -/
theorem inside_alone (step : S → S × E) (s : S) (t : Tape E) (n : ℕ) :
    (wallRun step n (s, t)).1 = (inner step)^[n] s := by
  rw [wallRun_eq_membrane]; exact Membrane.inside_alone _ _ _ _ _ n

/-! ## (a) The tape only grows -/

/-- **(a) The wall only adds.** After `n` ticks the tape is `n` entries longer and the old tape is
its tail, unchanged. -/
theorem tape_only_adds (step : S → S × E) (x : S × Tape E) (n : ℕ) :
    x.2 <:+ (wallRun step n x).2 ∧ (wallRun step n x).2.length = x.2.length + n := by
  induction n with
  | zero => exact ⟨List.suffix_refl _, rfl⟩
  | succ n ih =>
    rw [wallRun_succ]
    refine ⟨ih.1.trans (List.suffix_cons _ _), ?_⟩
    simp only [joint, List.length_cons, ih.2]; omega

/-- Every earlier tape is the tail of every later one. -/
theorem earlier_tape_kept (step : S → S × E) (x : S × Tape E) {m n : ℕ} (h : m ≤ n) :
    (wallRun step m x).2 <:+ (wallRun step n x).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have : wallRun step (m + k) x = wallRun step k (wallRun step m x) := by
    simp only [wallRun]; rw [Nat.add_comm, Function.iterate_add_apply]
  rw [this]; exact (tape_only_adds step _ k).1

/-! ## (b) With the tape, the run can be undone -/

/-- **(b)** The joint step is one-to-one exactly when the step with its discard is. -/
theorem joint_injective_iff (step : S → S × E) :
    Function.Injective (joint step) ↔ Function.Injective step := by
  constructor
  · intro h s s' hss
    have := @h (s, []) (s', []) (by simp only [joint, hss])
    exact congrArg Prod.fst this
  · rintro h ⟨s, t⟩ ⟨s', t'⟩ heq
    simp only [joint, Prod.mk.injEq, List.cons.injEq] at heq
    obtain ⟨h1, h2, h3⟩ := heq
    have : s = s' := h (Prod.ext h1 h2)
    rw [this, h3]

/-- With the tape, the pair after `n` ticks fixes the start. -/
theorem wallRun_injective (step : S → S × E) (h : Function.Injective step) (n : ℕ) :
    Function.Injective (wallRun step n) :=
  ((joint_injective_iff step).2 h).iterate n

/-- A way back exists exactly when the step with its discard is one-to-one. -/
theorem can_rewind_iff [Nonempty S] (step : S → S × E) :
    Function.Injective step ↔ ∃ back : S × E → S, ∀ s, back (step s) = s :=
  ⟨fun h => ⟨Function.invFun step, Function.leftInverse_invFun h⟩,
   fun ⟨_, hb⟩ => Function.LeftInverse.injective hb⟩

theorem undo_joint (step : S → S × E) (back : S × E → S) (hb : ∀ s, back (step s) = s)
    (x : S × Tape E) : undo back (joint step x) = x := by
  obtain ⟨s, t⟩ := x
  simp only [joint, undo, Prod.mk.eta, hb]

/-- **(b) Run backwards (run 526).** `n` undos after `n` ticks give back the start exactly. -/
theorem rewind (step : S → S × E) (back : S × E → S) (hb : ∀ s, back (step s) = s) (n : ℕ)
    (x : S × Tape E) : (undo back)^[n] (wallRun step n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wallRun_succ, Function.iterate_succ_apply, undo_joint step back hb, ih]

/-! ## (c) Without the tape, it cannot -/

/-- **(c)** If the inside part alone is not one-to-one, two different starts reach the same inside
state after any `n ≥ 1` ticks, whatever the tapes. -/
theorem inside_alone_merges (step : S → S × E) (h : ¬ Function.Injective (inner step))
    (n : ℕ) (hn : 1 ≤ n) : ∃ s s', s ≠ s' ∧ ∀ t t' : Tape E,
      (wallRun step n (s, t)).1 = (wallRun step n (s', t')).1 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨a, b, hab, hne⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨a, b, hne, fun t t' => ?_⟩
  rw [inside_alone, inside_alone, Nat.add_comm, Function.iterate_succ_apply,
    Function.iterate_succ_apply, hab]

/-- **(c)** No map of the inside state gives back the start. -/
theorem no_rewind_from_inside (step : S → S × E) (h : ¬ Function.Injective (inner step))
    (n : ℕ) (hn : 1 ≤ n) : ¬ ∃ f : S → S, ∀ s, f ((inner step)^[n] s) = s := by
  rintro ⟨f, hf⟩
  obtain ⟨s, s', hne, hss⟩ := inside_alone_merges step h n hn
  have := hss [] []
  rw [inside_alone, inside_alone] at this
  exact hne (by rw [← hf s, ← hf s', this])

/-! ## (d) The tape can be worked out, not seen -/

/-- **(d)** The tape is fixed by the start and the step. -/
theorem tape_is_worked_out (step : S → S × E) (s : S) (t : Tape E) (n : ℕ) :
    (wallRun step n (s, t)).2 = written step s n ++ t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wallRun_succ]
    show (step (wallRun step n (s, t)).1).2 :: (wallRun step n (s, t)).2 = _
    rw [ih, inside_alone]; rfl

/-- **(d)** For a step that is one-to-one with its discard and really throws something away, two
runs end in the same inside state with different tapes. -/
theorem tape_not_seen_inside (step : S → S × E) (hinj : Function.Injective step)
    (h : ¬ Function.Injective (inner step)) (n : ℕ) (hn : 1 ≤ n) :
    ∃ s s', (inner step)^[n] s = (inner step)^[n] s' ∧ written step s n ≠ written step s' n := by
  obtain ⟨s, s', hne, hss⟩ := inside_alone_merges step h n hn
  have hend := hss [] []
  refine ⟨s, s', by rwa [inside_alone, inside_alone] at hend, fun hw => hne ?_⟩
  exact congrArg Prod.fst (wallRun_injective step hinj n (a₁ := (s, [])) (a₂ := (s', []))
    (Prod.ext hend (by rw [tape_is_worked_out, tape_is_worked_out, hw])))

/-- **(d)** No map of the end state gives the tape. -/
theorem no_tape_from_inside (step : S → S × E) (hinj : Function.Injective step)
    (h : ¬ Function.Injective (inner step)) (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ G : S → Tape E, ∀ s, G ((inner step)^[n] s) = written step s n := by
  rintro ⟨G, hG⟩
  obtain ⟨s, s', hend, hw⟩ := tape_not_seen_inside step hinj h n hn
  exact hw (by rw [← hG s, ← hG s', hend])

/-! ## (e) The two eyes -/

/-- **(e)** Through an eye, the run can be undone exactly when the step through that eye is
one-to-one. -/
theorem eye_rewinds_iff {E' : Type*} (look : E → E') (step : S → S × E) :
    Function.Injective (joint (throughEye look step)) ↔
      Function.Injective (throughEye look step) :=
  joint_injective_iff _

/-- Both eyes together are the whole entry. -/
theorem both_eyes_whole {A W : Type*} (step : S → S × (A × W)) :
    throughEye id step = step := rfl

/-- **(e)** If one eye is enough, both are. -/
theorem one_eye_enough_both_enough {E' : Type*} (look : E → E') (step : S → S × E)
    (h : Function.Injective (throughEye look step)) : Function.Injective step := by
  intro a b hab
  apply h
  simp only [throughEye, hab]

/-- The example of `two_eyes_needed`: two bits, reset every tick; the first written as the code
entry (α), the second as the heat entry (ω). -/
def resetTwo (s : Bool × Bool) : (Bool × Bool) × (Bool × Bool) := ((false, false), s)

/-- **(e)** Undone with both eyes, with neither alone. -/
theorem two_eyes_needed :
    Function.Injective resetTwo ∧ ¬ Function.Injective (throughEye Prod.fst resetTwo) ∧
      ¬ Function.Injective (throughEye Prod.snd resetTwo) := by
  refine ⟨fun a b h => congrArg Prod.snd h, fun h => ?_, fun h => ?_⟩
  · have := @h (true, false) (true, true) rfl
    simp at this
  · have := @h (false, true) (true, true) rfl
    simp at this

/-! ## (f) Rewind, take the needle out, replay -/

/-- Every undo takes one entry off the tape. -/
theorem undo_takes_off (back : S × E → S) (s : S) (e : E) (t : Tape E) :
    (undo back (s, e :: t)).2 = t := rfl

/-- **(f)** Rewinding with the tape, changing the state, and replaying is the same as changing it
before the run. -/
theorem rewind_edit_replay (step : S → S × E) (back : S × E → S) (hb : ∀ s, back (step s) = s)
    (cut : S → S) (n : ℕ) (x : S × Tape E) :
    wallRun step n (cut ((undo back)^[n] (wallRun step n x)).1,
        ((undo back)^[n] (wallRun step n x)).2) = wallRun step n (cut x.1, x.2) := by
  rw [rewind step back hb]

/-- **(f) The eraser (run 540).** A needle put in after `k` ticks from `s₀`; `n` ticks later,
rewind `n`, take the needle out, replay `n`: this is the run that never had the needle, tape and
all. Assumes the needle is an unrecorded change of state with an exact inverse (`cut`). -/
theorem eraser (step : S → S × E) (back : S × E → S) (hb : ∀ s, back (step s) = s)
    (needle cut : S → S) (hcut : ∀ s, cut (needle s) = s) (s₀ : S) (t₀ : Tape E) (k n : ℕ) :
    let y := (undo back)^[n]
      (wallRun step n (needle (wallRun step k (s₀, t₀)).1, (wallRun step k (s₀, t₀)).2))
    wallRun step n (cut y.1, y.2) = wallRun step (k + n) (s₀, t₀) := by
  simp only
  rw [rewind step back hb, hcut]
  simp only [wallRun]
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- **(f) The scar is on the tape (runs 527, 540).** Replay from a changed state over the same
tape. If the inside ends where it did (it has healed), the tapes differ, and neither is the
tail of the other: the replayed tape is not the old one with something added. -/
theorem scar_on_tape (step : S → S × E) (hinj : Function.Injective step) (x : S × Tape E) (s' : S)
    (hne : s' ≠ x.1) (n : ℕ) (heal : (wallRun step n (s', x.2)).1 = (wallRun step n x).1) :
    (wallRun step n (s', x.2)).2 ≠ (wallRun step n x).2 ∧
      ¬ (wallRun step n x).2 <:+ (wallRun step n (s', x.2)).2 ∧
      ¬ (wallRun step n (s', x.2)).2 <:+ (wallRun step n x).2 := by
  have hdiff : (wallRun step n (s', x.2)).2 ≠ (wallRun step n x).2 := by
    intro htape
    exact hne (congrArg Prod.fst (wallRun_injective step hinj n (Prod.ext heal htape)))
  have hlen : (wallRun step n (s', x.2)).2.length = (wallRun step n x).2.length := by
    rw [(tape_only_adds step _ n).2, (tape_only_adds step x n).2]
  exact ⟨hdiff, fun h => hdiff (h.eq_of_length hlen.symm).symm,
    fun h => hdiff (h.eq_of_length hlen)⟩

/-! ## (g) The sides are different, but kind of not -/

/-- The two views together are the joint state. -/
theorem views_are_whole (x : S × Tape E) : (insideSees x, outsideSees x) = x := rfl

/-- The inside is not a function of the tape, in general: a turn of one bit that throws nothing
away writes the same entries from both starts. -/
theorem inside_not_seen_on_tape :
    let step : Bool → Bool × Unit := fun s => (!s, ())
    (wallRun step 1 (true, [])).2 = (wallRun step 1 (false, [])).2 ∧
      (wallRun step 1 (true, [])).1 ≠ (wallRun step 1 (false, [])).1 := by
  decide

/-- But for a step that copies its whole inside onto the tape, the tape fixes the inside. -/
theorem copy_step_tape_shows_inside (g : S → S) (n : ℕ) (x : S × Tape S) :
    ((wallRun (fun s => (g s, s)) (n + 1) x).2.head?).map g =
      some (wallRun (fun s => (g s, s)) (n + 1) x).1 := by
  rw [wallRun_succ]; rfl

/-- **(g) Merged starts wrote different tapes.** For a step that is one-to-one with its discard,
the starts that end in one inside state `u` have different tapes. -/
theorem lost_inside_is_on_tape (step : S → S × E) (hinj : Function.Injective step) (n : ℕ)
    (u : S) : Set.InjOn (fun s => written step s n) {s | (inner step)^[n] s = u} := by
  intro s hs s' hs' hw
  apply congrArg Prod.fst (wallRun_injective step hinj n (a₁ := (s, [])) (a₂ := (s', [])) _)
  refine Prod.ext ?_ ?_
  · rw [inside_alone, inside_alone]; exact hs.trans hs'.symm
  · rw [tape_is_worked_out, tape_is_worked_out]; simpa using hw

/-- **(g), counted.** On a finite inside, the number of starts that merged into `u` is the
number of different tapes they wrote (tapes, not entries). -/
theorem lost_count_is_tape_count [Fintype S] [DecidableEq S] [DecidableEq E]
    (step : S → S × E) (hinj : Function.Injective step) (n : ℕ) (u : S) :
    ((Finset.univ.filter (fun s => (inner step)^[n] s = u)).image (fun s => written step s n)).card
      = (Finset.univ.filter (fun s => (inner step)^[n] s = u)).card := by
  apply Finset.card_image_of_injOn
  intro s hs s' hs' hw
  apply lost_inside_is_on_tape step hinj n u _ _ hw
  · simpa using hs
  · simpa using hs'

/-! ## Waves and bits -/

/-- **A place's tick is one-to-one** when its turns are not nothing
(`PlaceShows.turns_can_be_undone`). -/
theorem place_tick_one_to_one {K : Type*} [Field K] [CharZero K] (a b : K) (ha : a ≠ 0)
    (hb : b ≠ 0) : Function.Injective (TopDown.Rule.FourLinks.tick a b) := by
  intro x y h
  have hx := PlaceShows.turns_can_be_undone a b a⁻¹ b⁻¹ (mul_inv_cancel₀ ha) (mul_inv_cancel₀ hb) x
  have hy := PlaceShows.turns_can_be_undone a b a⁻¹ b⁻¹ (mul_inv_cancel₀ ha) (mul_inv_cancel₀ hb) y
  rw [h, hy] at hx
  simp only [Prod.mk.injEq] at hx
  have h16 : (16 : K) ≠ 0 := by norm_num
  obtain ⟨h1, h2, h3, h4⟩ := hx
  exact Prod.ext (mul_left_cancel₀ h16 h1).symm
    (Prod.ext (mul_left_cancel₀ h16 h2).symm
      (Prod.ext (mul_left_cancel₀ h16 h3).symm (mul_left_cancel₀ h16 h4).symm))

/-- **One place's waves need no tape.** An inside that steps by a place's tick
(`FourLinks.tick`) is undone from the inside alone after any number of ticks, whatever it writes.
Not stated for the eight links or a net. -/
theorem turns_need_no_tape {K : Type*} [Field K] [CharZero K] (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (step : TopDown.Rule.FourLinks.Four K → TopDown.Rule.FourLinks.Four K × E) (hstep : ∀ x, (step x).1 = TopDown.Rule.FourLinks.tick a b x)
    (n : ℕ) : Function.Injective (inner step)^[n] := by
  have : inner step = TopDown.Rule.FourLinks.tick a b := funext hstep
  rw [this]; exact (place_tick_one_to_one a b ha hb).iterate n

/-- **A countable tape cannot undo a step that merges uncountably many states.** If the entries
are countable and uncountably many starts merge into one inside state, the step with its discard
is not one-to-one. Says nothing if the inside is not a continuum, nor if the rest of the amount
is kept elsewhere. -/
theorem whole_marks_cannot_keep [Countable E] (step : S → S × E) (u : S)
    (h : ¬ {s | inner step s = u}.Countable) : ¬ Function.Injective step := by
  intro hinj
  apply h
  have hinjOn : Set.InjOn (discard step) {s | inner step s = u} := fun a ha b hb hab =>
    hinj (Prod.ext (show inner step a = inner step b from ha.trans hb.symm) hab)
  exact (Set.mapsTo_univ _ _).countable_of_injOn hinjOn Set.countable_univ

/-- A step that wipes a real amount and writes any count can never be undone. -/
theorem wiping_an_amount (count : ℝ → ℕ) :
    ¬ Function.Injective (fun x : ℝ => ((0 : ℝ), count x)) := by
  apply whole_marks_cannot_keep _ 0
  have : {s : ℝ | inner (fun x : ℝ => ((0 : ℝ), count x)) s = 0} = Set.univ := by
    ext s; simp [inner]
  rw [this]; exact Cardinal.not_countable_real

end TopDown.Horizon.WallTape
