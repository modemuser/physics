import TopDown.Horizon.WallTape

/-!
# One wall, two sides (WAL-123, reading (iii)) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-128
**Shows:**
- (a) `wall_only_adds`, `sides_only_add`, `earlier_wall_kept`: every act leaves the old wall as the tail of the new one; so does every run; so does each side's own tape. This says only that a list we only add to only grows; P4 is the definition here, not a result.
- (b) `net_is_edited`: after ANY list of ticks, undos and unrecorded changes, the inside of the two-sided run is the inside of WallTape's edited run, and the net is WallTape's edited tape. This holds by construction: the undo reads the head of the net, and `erase` removes that same head.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.WallTwoSides

open TopDown.Horizon.WallTape

/-- The two sides of one wall. -/
inductive Side
  | one
  | two
  deriving DecidableEq

/-- The wall: one list of entries, newest first, each with the side it was written on. -/
abbrev Wall (E : Type*) := List (Side × E)

variable {S E : Type*}

/-- The tape of side `k`: its entries, newest first. -/
def sideOf (k : Side) (w : Wall E) : Tape E :=
  w.filterMap (fun x => if x.1 = k then some x.2 else none)

/-- Side one's own tape. -/
notation "side1" => sideOf Side.one

/-- Side two's own tape. -/
notation "side2" => sideOf Side.two

@[simp] theorem sideOf_nil (k : Side) : sideOf k ([] : Wall E) = [] := rfl

@[simp] theorem sideOf_cons_same (k : Side) (e : E) (w : Wall E) :
    sideOf k ((k, e) :: w) = e :: sideOf k w := by
  simp [sideOf]

@[simp] theorem side1_cons_two (e : E) (w : Wall E) :
    sideOf Side.one ((Side.two, e) :: w) = sideOf Side.one w := by
  simp [sideOf]

@[simp] theorem side2_cons_one (e : E) (w : Wall E) :
    sideOf Side.two ((Side.one, e) :: w) = sideOf Side.two w := by
  simp [sideOf]

theorem sideOf_append (k : Side) (u w : Wall E) : sideOf k (u ++ w) = sideOf k u ++ sideOf k w := by
  simp [sideOf, List.filterMap_append]

variable [DecidableEq E]

/-- The net: side one's tape with side two's entries taken off, from the oldest end. -/
def net : Wall E → Tape E
  | [] => []
  | (Side.one, e) :: w => e :: net w
  | (Side.two, e) :: w => (net w).erase e

/-- A forward tick on side one: the entry is added on side one. -/
def tick2 (step : S → S × E) (x : S × Wall E) : S × Wall E :=
  ((step x.1).1, (Side.one, (step x.1).2) :: x.2)

/-- An undo on side one: the newest standing entry is read, the inside put back, and the entry
ADDED on side two. With nothing standing, nothing happens. -/
def undo2 (back : S × E → S) (x : S × Wall E) : S × Wall E :=
  match net x.2 with
  | [] => x
  | e :: _ => (back (x.1, e), (Side.two, e) :: x.2)

/-- An act: a tick, an undo, or an unrecorded change of the inside. -/
inductive Act (S : Type*)
  | tick
  | undo
  | poke (f : S → S)

/-- One act on WallTape's (inside, tape): the tape edited. -/
def doEdited (step : S → S × E) (back : S × E → S) : Act S → S × Tape E → S × Tape E
  | .tick, x => joint step x
  | .undo, x => undo back x
  | .poke f, x => (f x.1, x.2)

/-- One act on (inside, wall): the wall with two sides. -/
def doTwo (step : S → S × E) (back : S × E → S) : Act S → S × Wall E → S × Wall E
  | .tick, x => tick2 step x
  | .undo, x => undo2 back x
  | .poke f, x => (f x.1, x.2)

/-- A list of acts, first act first, on the edited tape. -/
def runEdited (step : S → S × E) (back : S × E → S) (h : List (Act S)) (x : S × Tape E) :
    S × Tape E :=
  h.foldl (fun y a => doEdited step back a y) x

/-- A list of acts, first act first, on the wall with two sides. -/
def runTwo (step : S → S × E) (back : S × E → S) (h : List (Act S)) (x : S × Wall E) :
    S × Wall E :=
  h.foldl (fun y a => doTwo step back a y) x

theorem runTwo_append (step : S → S × E) (back : S × E → S) (h₁ h₂ : List (Act S))
    (x : S × Wall E) : runTwo step back (h₁ ++ h₂) x = runTwo step back h₂ (runTwo step back h₁ x) := by
  simp [runTwo, List.foldl_append]

/-! ## (a) The wall only adds, and so does each side -/

/-- **(a)** Every act leaves the old wall as the tail of the new one. -/
theorem act_only_adds (step : S → S × E) (back : S × E → S) (a : Act S) (x : S × Wall E) :
    x.2 <:+ (doTwo step back a x).2 := by
  obtain ⟨s, w⟩ := x
  cases a with
  | tick => exact List.suffix_cons _ _
  | undo =>
    simp only [doTwo, undo2]
    split
    · exact List.suffix_refl _
    · exact List.suffix_cons _ _
  | poke f => exact List.suffix_refl _

/-- **(a) The wall only adds.** After any run the old wall is the tail of the new one. -/
theorem wall_only_adds (step : S → S × E) (back : S × E → S) (h : List (Act S)) :
    ∀ x : S × Wall E, x.2 <:+ (runTwo step back h x).2 := by
  induction h with
  | nil => intro x; exact List.suffix_refl _
  | cons a h ih =>
    intro x
    exact (act_only_adds step back a x).trans (ih (doTwo step back a x))

/-- **(a)** The wall after the first part of a run is the tail of the wall after the whole. -/
theorem earlier_wall_kept (step : S → S × E) (back : S × E → S) (h₁ h₂ : List (Act S))
    (x : S × Wall E) : (runTwo step back h₁ x).2 <:+ (runTwo step back (h₁ ++ h₂) x).2 := by
  rw [runTwo_append]; exact wall_only_adds step back h₂ _

omit [DecidableEq E] in
/-- A tail of the wall gives a tail of each side's tape. -/
theorem sideOf_suffix (k : Side) {w w' : Wall E} (h : w <:+ w') : sideOf k w <:+ sideOf k w' := by
  obtain ⟨p, rfl⟩ := h
  rw [sideOf_append]; exact List.suffix_append _ _

/-- **(a) Each side only adds.** A list we only add to only grows; this is not P4 shown. -/
theorem sides_only_add (step : S → S × E) (back : S × E → S) (h : List (Act S)) (x : S × Wall E) :
    side1 x.2 <:+ side1 (runTwo step back h x).2 ∧ side2 x.2 <:+ side2 (runTwo step back h x).2 :=
  ⟨sideOf_suffix _ (wall_only_adds step back h x), sideOf_suffix _ (wall_only_adds step back h x)⟩

/-- **(a) A mark on side two is a taking back on side one, counted.** On a wall where, for every
kind of entry, side one's count is the net's count plus side two's, every act keeps it so. -/
theorem act_keeps_counts (step : S → S × E) (back : S × E → S) (a : Act S) (x : S × Wall E)
    (hx : ∀ e, (side1 x.2).count e = (net x.2).count e + (side2 x.2).count e) :
    ∀ e, (side1 (doTwo step back a x).2).count e =
      (net (doTwo step back a x).2).count e + (side2 (doTwo step back a x).2).count e := by
  obtain ⟨s, w⟩ := x
  intro e
  cases a with
  | tick =>
    simp only [doTwo, tick2, sideOf_cons_same, side2_cons_one, net, List.count_cons]
    have := hx e; simp only at this; omega
  | undo =>
    simp only [doTwo, undo2]
    split
    · exact hx e
    · rename_i f t hnet
      simp only [side1_cons_two, sideOf_cons_same, net, hnet, List.erase_cons_head,
        List.count_cons]
      have := hx e; simp only [hnet, List.count_cons] at this; omega
  | poke f => exact hx e

/-- **(a), counted.** From an empty wall, after any run, for every kind of entry: the count on
side one is the count in the net plus the count on side two. -/
theorem counts_balance (step : S → S × E) (back : S × E → S) (h : List (Act S)) (s : S) (e : E) :
    (side1 (runTwo step back h (s, [])).2).count e =
      (net (runTwo step back h (s, [])).2).count e + (side2 (runTwo step back h (s, [])).2).count e := by
  suffices H : ∀ x : S × Wall E,
      (∀ e, (side1 x.2).count e = (net x.2).count e + (side2 x.2).count e) →
      ∀ e, (side1 (runTwo step back h x).2).count e =
        (net (runTwo step back h x).2).count e + (side2 (runTwo step back h x).2).count e from
    H (s, []) (fun _ => by simp [net]) e
  induction h with
  | nil => intro x hx; exact hx
  | cons a h ih =>
    intro x hx
    exact ih (doTwo step back a x) (act_keeps_counts step back a x hx)

/-- Lengths: side one's count of entries is the net's plus side two's. -/
theorem act_keeps_lengths (step : S → S × E) (back : S × E → S) (a : Act S) (x : S × Wall E)
    (hx : (side1 x.2).length = (net x.2).length + (side2 x.2).length) :
    (side1 (doTwo step back a x).2).length =
      (net (doTwo step back a x).2).length + (side2 (doTwo step back a x).2).length := by
  obtain ⟨s, w⟩ := x
  cases a with
  | tick =>
    simp only [doTwo, tick2, sideOf_cons_same, side2_cons_one, net, List.length_cons]
    simp only at hx; omega
  | undo =>
    simp only [doTwo, undo2]
    split
    · exact hx
    · rename_i f t hnet
      simp only [side1_cons_two, sideOf_cons_same, net, hnet, List.erase_cons_head,
        List.length_cons]
      simp only [hnet, List.length_cons] at hx; omega
  | poke f => exact hx

/-- **(a), lengths.** From an empty wall: `|side1| = |net| + |side2|`. -/
theorem lengths_balance (step : S → S × E) (back : S × E → S) (h : List (Act S)) (s : S) :
    (side1 (runTwo step back h (s, [])).2).length =
      (net (runTwo step back h (s, [])).2).length + (side2 (runTwo step back h (s, [])).2).length := by
  suffices H : ∀ x : S × Wall E,
      (side1 x.2).length = (net x.2).length + (side2 x.2).length →
      (side1 (runTwo step back h x).2).length =
        (net (runTwo step back h x).2).length + (side2 (runTwo step back h x).2).length from
    H (s, []) (by simp [net])
  induction h with
  | nil => intro x hx; exact hx
  | cons a h ih =>
    intro x hx
    exact ih (doTwo step back a x) (act_keeps_lengths step back a x hx)

omit [DecidableEq E] in
/-- The net count read from side two is minus the net count read from side one (arithmetic). -/
theorem net_count_from_other_side (w : Wall E) :
    ((side2 w).length : ℤ) - (side1 w).length = -(((side1 w).length : ℤ) - (side2 w).length) := by
  ring

/-! ## (b) The net view is the edited tape -/

/-- One act: the two-sided wall, read as its net, does what the edited tape does. -/
theorem act_net_is_edited (step : S → S × E) (back : S × E → S) (a : Act S) (s : S)
    (w : Wall E) :
    ((doTwo step back a (s, w)).1, net (doTwo step back a (s, w)).2) =
      doEdited step back a (s, net w) := by
  cases a with
  | tick => rfl
  | undo =>
    simp only [doTwo, doEdited, undo2]
    split
    · rename_i hnet; simp only [hnet, undo]
    · rename_i e t hnet
      simp only [net, hnet, List.erase_cons_head, undo]
  | poke f => rfl

/-- **(b) Reading (iii) gives reading (i) as its net view.** After any list of ticks, undos and
unrecorded changes, the inside of the two-sided run is the edited run's inside, and the net of
the wall is the edited tape. This holds by construction (the undo reads the head of the net and
`erase` removes that same head): the two-sided wall is an only-growing log of acts whose replay is
WallTape's edited tape. It renames the edit and does not show the two-sided reading is forced.
No order of undos is assumed only because an undo takes back nothing but the newest standing
entry. -/
theorem net_is_edited (step : S → S × E) (back : S × E → S) (h : List (Act S)) :
    ∀ (s : S) (w : Wall E),
      ((runTwo step back h (s, w)).1, net (runTwo step back h (s, w)).2) =
        runEdited step back h (s, net w) := by
  induction h with
  | nil => intro s w; rfl
  | cons a h ih =>
    intro s w
    simp only [runTwo, runEdited, List.foldl_cons]
    have := ih (doTwo step back a (s, w)).1 (doTwo step back a (s, w)).2
    simp only [runTwo, runEdited, Prod.mk.eta] at this
    rw [this, act_net_is_edited]

/-! ## (c) What one side sees, and what both see -/

/-- **(c) One side alone does not see the edits.** For every step, after a tick, and after a tick
and its undo, side one's tape is the same; the nets differ. -/
theorem side_one_alone_blind (step : S → S × E) (back : S × E → S) (s : S) :
    side1 (runTwo step back [.tick] (s, [])).2 = side1 (runTwo step back [.tick, .undo] (s, [])).2 ∧
      net (runTwo step back [.tick] (s, [])).2 ≠ net (runTwo step back [.tick, .undo] (s, [])).2 := by
  simp [runTwo, doTwo, tick2, undo2, net]

/-- `n` ticks on the two-sided wall add the tape of `n` plain ticks on side one. -/
theorem ticks_two (step : S → S × E) (back : S × E → S) (n : ℕ) (s : S) (w : Wall E) :
    runTwo step back (List.replicate n .tick) (s, w) =
      ((inner step)^[n] s, (written step s n).map (fun e => (Side.one, e)) ++ w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', runTwo_append, ih]
    simp only [runTwo, List.foldl_cons, List.foldl_nil, doTwo, tick2, written,
      Function.iterate_succ_apply', List.map_cons, List.cons_append]
    rfl

/-- **(c) With an exact `back`, the two sides' counts fix the net and the inside.** From an
empty wall, after any list of ticks and undos, the inside is `k` plain steps from the start and
the net is the tape of `k` plain ticks, where `k = |side1| − |side2|`. -/
theorem counts_fix_net (step : S → S × E) (back : S × E → S) (hb : ∀ s, back (step s) = s)
    (h : List (Act S)) (hh : ∀ a ∈ h, a = .tick ∨ a = .undo) (s₀ : S) :
    let x := runTwo step back h (s₀, [])
    x.1 = (inner step)^[(side1 x.2).length - (side2 x.2).length] s₀ ∧
      net x.2 = written step s₀ ((side1 x.2).length - (side2 x.2).length) := by
  intro x
  suffices H : ∀ (h : List (Act S)), (∀ a ∈ h, a = .tick ∨ a = .undo) →
      ∀ (k : ℕ) (w : Wall E), net w = written step s₀ k →
        (side1 w).length = k + (side2 w).length →
        ∃ k', (runTwo step back h ((inner step)^[k] s₀, w)).1 = (inner step)^[k'] s₀ ∧
          net (runTwo step back h ((inner step)^[k] s₀, w)).2 = written step s₀ k' ∧
          (side1 (runTwo step back h ((inner step)^[k] s₀, w)).2).length =
            k' + (side2 (runTwo step back h ((inner step)^[k] s₀, w)).2).length by
    obtain ⟨k', h1, h2, h3⟩ := H h hh 0 [] rfl rfl
    have hk : (side1 x.2).length - (side2 x.2).length = k' := by
      show (side1 (runTwo step back h (s₀, [])).2).length -
        (side2 (runTwo step back h (s₀, [])).2).length = k'
      have := h3; simp only [Function.iterate_zero, id] at this; omega
    rw [hk]
    exact ⟨h1, h2⟩
  intro h
  induction h with
  | nil => intro _ k w hn hl; exact ⟨k, rfl, hn, hl⟩
  | cons a h ih =>
    intro hh k w hn hl
    have hrest : ∀ b ∈ h, b = .tick ∨ b = .undo := fun b hb' => hh b (List.mem_cons_of_mem _ hb')
    rcases hh a List.mem_cons_self with rfl | rfl
    · -- a tick
      have hl' : (side1 ((Side.one, discard step ((inner step)^[k] s₀)) :: w)).length =
          (k + 1) + (side2 ((Side.one, discard step ((inner step)^[k] s₀)) :: w)).length := by
        simp only [sideOf_cons_same, side2_cons_one, List.length_cons, hl]
        omega
      have := ih hrest (k + 1) ((Side.one, discard step ((inner step)^[k] s₀)) :: w)
        (by simp only [net, hn, written]) hl'
      simpa [runTwo, List.foldl_cons, doTwo, tick2, Function.iterate_succ_apply', WallTape.inner,
        WallTape.discard] using this
    · -- an undo
      cases k with
      | zero =>
        have := ih hrest 0 w hn hl
        have e : doTwo step back Act.undo ((inner step)^[0] s₀, w) = ((inner step)^[0] s₀, w) := by
          simp only [doTwo, undo2, hn, written]
        simp only [runTwo, List.foldl_cons]
        rw [e]; exact this
      | succ m =>
        have e : doTwo step back Act.undo ((inner step)^[m + 1] s₀, w) =
            ((inner step)^[m] s₀, (Side.two, discard step ((inner step)^[m] s₀)) :: w) := by
          simp only [doTwo, undo2, hn, written]
          rw [Function.iterate_succ_apply']
          simp only [WallTape.inner, WallTape.discard, Prod.mk.eta, hb]
        have hl' : (side1 ((Side.two, discard step ((inner step)^[m] s₀)) :: w)).length =
            m + (side2 ((Side.two, discard step ((inner step)^[m] s₀)) :: w)).length := by
          simp only [side1_cons_two, sideOf_cons_same, List.length_cons]
          omega
        have := ih hrest m ((Side.two, discard step ((inner step)^[m] s₀)) :: w)
          (by simp only [net, hn, written, List.erase_cons_head]) hl'
        simp only [runTwo, List.foldl_cons]
        rw [e]; exact this

/-- The example of `two_tapes_apart_blind`: a one-bit inside that turns and writes its bit. -/
def flip (s : Bool) : Bool × Bool := (!s, s)

/-- The exact way back of `flip`. -/
def flipBack (x : Bool × Bool) : Bool := !x.1

theorem flipBack_exact (s : Bool) : flipBack (flip s) = s := by cases s <;> rfl

/-- **(c) The two tapes taken apart do not fix the net.** With one unrecorded change (`poke not`)
the two histories leave the same tape on side one and the same on side two, and different nets. -/
theorem two_tapes_apart_blind :
    let h₁ : List (Act Bool) := [.tick, .undo, .poke (fun b => !b), .tick, .tick]
    let h₂ : List (Act Bool) := [.tick, .tick, .tick, .undo]
    side1 (runTwo flip flipBack h₁ (true, [])).2 = side1 (runTwo flip flipBack h₂ (true, [])).2 ∧
      side2 (runTwo flip flipBack h₁ (true, [])).2 = side2 (runTwo flip flipBack h₂ (true, [])).2 ∧
      net (runTwo flip flipBack h₁ (true, [])).2 ≠ net (runTwo flip flipBack h₂ (true, [])).2 := by
  decide

/-- The example of `edits_need_time_order`: one inside state, one kind of entry. -/
def still (_ : Unit) : Unit × Unit := ((), ())

/-- **(c) The two tapes taken apart do not show the edits, even with ticks and undos only.** Two
histories leave the same two tapes; after their first two acts the nets differ. The walls, read
in time order, differ. -/
theorem edits_need_time_order :
    let h₁ : List (Act Unit) := [.tick, .undo, .tick]
    let h₂ : List (Act Unit) := [.tick, .tick, .undo]
    side1 (runTwo still Prod.fst h₁ ((), [])).2 = side1 (runTwo still Prod.fst h₂ ((), [])).2 ∧
      side2 (runTwo still Prod.fst h₁ ((), [])).2 = side2 (runTwo still Prod.fst h₂ ((), [])).2 ∧
      net (runTwo still Prod.fst (h₁.take 2) ((), [])).2 ≠
        net (runTwo still Prod.fst (h₂.take 2) ((), [])).2 ∧
      (runTwo still Prod.fst h₁ ((), [])).2 ≠ (runTwo still Prod.fst h₂ ((), [])).2 := by
  decide

/-- **(c) From the one wall in time order the edits are seen.** The net at the end of any first
part of a run is the net of a tail of the final wall. -/
theorem edits_seen_on_wall (step : S → S × E) (back : S × E → S) (h₁ h₂ : List (Act S))
    (x : S × Wall E) : ∃ v, v <:+ (runTwo step back (h₁ ++ h₂) x).2 ∧
      net v = net (runTwo step back h₁ x).2 :=
  ⟨_, earlier_wall_kept step back h₁ h₂ x, rfl⟩

/-! ## (d) Rewind, cut the needle, replay, on two sides -/

theorem net_ones (l : Tape E) (w : Wall E) :
    net (l.map (fun e => (Side.one, e)) ++ w) = l ++ net w := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.map_cons, List.cons_append, net, ih]

omit [DecidableEq E] in
theorem sideOf_ones_one (l : Tape E) : sideOf Side.one (l.map (fun e => (Side.one, e))) = l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.map_cons, sideOf_cons_same, ih]

omit [DecidableEq E] in
theorem sideOf_ones_two (l : Tape E) : sideOf Side.two (l.map (fun e => (Side.one, e))) = [] := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.map_cons, side2_cons_one, ih]

omit [DecidableEq E] in
theorem sideOf_twos_one (l : Tape E) : sideOf Side.one (l.map (fun e => (Side.two, e))) = [] := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.map_cons, side1_cons_two, ih]

omit [DecidableEq E] in
theorem sideOf_twos_two (l : Tape E) : sideOf Side.two (l.map (fun e => (Side.two, e))) = l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.map_cons, sideOf_cons_same, ih]

/-- `n` undos after `n` ticks from `s` (exact `back`): the inside is back at `s`, the `n` entries
are ADDED on side two in reverse order, and the net is what stood before. -/
theorem undos_two (step : S → S × E) (back : S × E → S) (hb : ∀ s, back (step s) = s) (s : S)
    (n : ℕ) : ∀ (t : Tape E) (w : Wall E), net w = written step s n ++ t →
      runTwo step back (List.replicate n .undo) ((inner step)^[n] s, w) =
        (s, (written step s n).reverse.map (fun e => (Side.two, e)) ++ w) ∧
      net (runTwo step back (List.replicate n .undo) ((inner step)^[n] s, w)).2 = t := by
  induction n with
  | zero =>
    intro t w hn
    simp only [written, List.nil_append] at hn
    exact ⟨rfl, hn⟩
  | succ n ih =>
    intro t w hn
    have e : doTwo step back Act.undo ((inner step)^[n + 1] s, w) =
        ((inner step)^[n] s, (Side.two, discard step ((inner step)^[n] s)) :: w) := by
      simp only [doTwo, undo2, hn, written, List.cons_append]
      rw [Function.iterate_succ_apply']
      simp only [WallTape.inner, WallTape.discard, Prod.mk.eta, hb]
    have hn' : net ((Side.two, discard step ((inner step)^[n] s)) :: w) = written step s n ++ t := by
      simp only [net, hn, written, List.cons_append, List.erase_cons_head]
    obtain ⟨h1, h2⟩ := ih t _ hn'
    rw [List.replicate_succ]
    simp only [runTwo, List.foldl_cons, e] at h1 h2 ⊢
    refine ⟨?_, h2⟩
    rw [h1]
    simp only [written, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append]

omit [DecidableEq E] in
theorem written_add (step : S → S × E) (s : S) (k n : ℕ) :
    written step ((inner step)^[k] s) n ++ written step s k = written step s (k + n) := by
  induction n with
  | zero => simp [written]
  | succ n ih =>
    simp only [written, List.cons_append, ih]
    rw [← Function.iterate_add_apply, Nat.add_comm n k]
    rfl

/-- **(d) Run 540 on two sides.** `k` ticks, the needle, `n` ticks, `n` undos, the cut, `n`
ticks, from an empty wall. The inside and the net are the run that never had the needle; side
one holds the replay, the needled stretch and the first `k` ticks; side two holds the needled
stretch in reverse; nothing was taken off. -/
theorem rewind_cut_replay_two_sides (step : S → S × E) (back : S × E → S)
    (hb : ∀ s, back (step s) = s) (needle cut : S → S) (hcut : ∀ s, cut (needle s) = s)
    (s₀ : S) (k n : ℕ) :
    let h : List (Act S) := List.replicate k .tick ++ [.poke needle] ++ List.replicate n .tick ++
      List.replicate n .undo ++ [.poke cut] ++ List.replicate n .tick
    let x := runTwo step back h (s₀, [])
    let s₁ := needle ((inner step)^[k] s₀)
    (x.1, net x.2) = wallRun step (k + n) (s₀, []) ∧
      side1 x.2 = written step ((inner step)^[k] s₀) n ++ written step s₁ n ++ written step s₀ k ∧
      side2 x.2 = (written step s₁ n).reverse ∧
      (side1 x.2).length = k + 2 * n ∧ (side2 x.2).length = n := by
  intro h x s₁
  -- the stages
  have A := ticks_two step back k s₀ []
  have B := ticks_two step back n s₁ ((written step s₀ k).map (fun e => (Side.one, e)) ++ [])
  have hnB : net ((written step s₁ n).map (fun e => (Side.one, e)) ++
      ((written step s₀ k).map (fun e => (Side.one, e)) ++ [])) =
      written step s₁ n ++ written step s₀ k := by
    rw [net_ones, net_ones]; simp [net]
  obtain ⟨C, hnC⟩ := undos_two step back hb s₁ n _ _ hnB
  have D := ticks_two step back n ((inner step)^[k] s₀)
    ((written step s₁ n).reverse.map (fun e => (Side.two, e)) ++
      ((written step s₁ n).map (fun e => (Side.one, e)) ++
        ((written step s₀ k).map (fun e => (Side.one, e)) ++ [])))
  have hx : x = ((inner step)^[n] ((inner step)^[k] s₀),
      (written step ((inner step)^[k] s₀) n).map (fun e => (Side.one, e)) ++
      ((written step s₁ n).reverse.map (fun e => (Side.two, e)) ++
      ((written step s₁ n).map (fun e => (Side.one, e)) ++
      ((written step s₀ k).map (fun e => (Side.one, e)) ++ [])))) := by
    show runTwo step back h (s₀, []) = _
    simp only [h, runTwo_append]
    rw [A]
    simp only [runTwo, List.foldl_cons, List.foldl_nil, doTwo] at B C D ⊢
    rw [B, C]
    simp only [s₁, hcut]
    exact D
  have hnet : net x.2 = written step s₀ (k + n) := by
    rw [hx]
    simp only [net_ones]
    have := hnC
    rw [C] at this
    rw [this, written_add]
  have hs1 : side1 x.2 = written step ((inner step)^[k] s₀) n ++ written step s₁ n ++
      written step s₀ k := by
    rw [hx]
    simp only [sideOf_append, sideOf_ones_one, sideOf_twos_one, List.nil_append, List.append_nil,
      List.append_assoc]
  have hs2 : side2 x.2 = (written step s₁ n).reverse := by
    rw [hx]
    simp only [sideOf_append, sideOf_ones_two, sideOf_twos_two, List.nil_append, List.append_nil]
  have hlen : ∀ s m, (written step s m).length = m := by
    intro s m; induction m with
    | zero => rfl
    | succ m ih => simp [written, ih]
  refine ⟨?_, hs1, hs2, ?_, ?_⟩
  · refine Prod.ext ?_ ?_
    · show x.1 = (wallRun step (k + n) (s₀, [])).1
      rw [inside_alone, hx]
      show (inner step)^[n] ((inner step)^[k] s₀) = _
      rw [← Function.iterate_add_apply, Nat.add_comm n k]
    · show net x.2 = (wallRun step (k + n) (s₀, [])).2
      rw [hnet, tape_is_worked_out, List.append_nil]
  · rw [hs1]; simp only [List.length_append, hlen]; omega
  · rw [hs2]; simp only [List.length_reverse, hlen]

end TopDown.Horizon.WallTwoSides
