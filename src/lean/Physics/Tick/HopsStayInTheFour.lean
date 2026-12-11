import Physics.Tick.HopAndDay
import Physics.Stack.Nine
import Physics.E8.FirstFiveStoreys

/-!
# A hop in the stack never leaves the four's 24 roots; a shift moves no root

**Records:** CRY-123
**Shows:**
- `four_closed` (a finite check by `decide +kernel`, 24 by 24 = 576 mirrors, each result looked up among the 24): for every `r` and `a` in `Space.first4L` (the 24 roots made by nodes 2 to 5), the E8 mirror `a - pair a r • r` is again in `Space.first4L`.
- `wOf_mirrorR`: for every nine-vector `v` and every `r`, `m`: the E8 part of `mirrorR (ofPair r m) v` is `wOf v - pair (wOf v) r • r` (a mirror of E9 acts on the E8 part by the E8 mirror, whatever the frame `m` it is taken at).
- `hop_in_four` (the box's statement): for every `r` and `a` in `first4L` and whole `n`, `m`: the mirror in the root `r` of the first four taken at frame `m` carries the root `a` at frame `n` to a root `b` of `first4L` at frame `n - pair a r * m`: `mirrorR (ofPair r m) (ofPair a n) = ofPair b k` with `b ∈ first4L` and.
- `word_in_four`: for every list of mirrors in roots of the four taken at any frames (any length), applied to any nine-vector whose E8 part is among the 24, the E8 part of the result is among the 24 again. So a word of hops along the four's roots reaches no new root, only new frame numbers.
- `shift_keeps_part`, `shift_fixes_roots`: for EVERY vector `β` and every nine-vector `v`, `wOf (shiftBy β v) = wOf v` (the shift moves the frame count only; from `Nine.shiftBy`, `wOf_delta`), so a shift by any vector moves no root's E8 part at all, and by `Nine.shiftBy_ofPair`, `ofPair a n` goes to `ofPair a (n + pair.
**Does not show:**
- `Space.first4L` as the list of the roots of nodes 2 to 5, and the reading of a root as a "place", a hop as a "step" and a shift as "a place far away" (our reading, `HopAndDay`); none of these is used in a theorem, only the objects.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.HopsStayInTheFour

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
  Physics.Tick.HopAndDay

/-- The E8 mirror of `a` in `r`, written with the pairing of `Roof` (the same pairing as
`Space.pair`: `v ⬝ᵥ (E8 *ᵥ w)`). -/
theorem four_closed :
    ∀ r ∈ Physics.E8.FirstFiveStoreys.first4L, ∀ a ∈ Physics.E8.FirstFiveStoreys.first4L,
      a - Physics.E8.Roof.pair a r • r ∈ Physics.E8.FirstFiveStoreys.first4L := by
  decide +kernel

/-- **The mirror of E9 in `ofPair r m` acts on the E8 part by the E8 mirror**, whatever `m`. -/
theorem wOf_mirrorR (r : Fin 8 → ℤ) (m : ℤ) (v : Fin 9 → ℤ) :
    wOf (mirrorR (ofPair r m) v) = wOf v - Physics.E8.Roof.pair (wOf v) r • r := by
  unfold mirrorR
  rw [wOf_sub, wOf_smul, form_polar, wOf_ofPair]

/-- **A hop stays in the four.** The mirror in a root `r` of the first four, taken at frame `m`,
carries a root `a` of the first four at frame `n` to a root `b` of the first four at frame
`n - pair a r * m`. -/
theorem hop_in_four (r a : Fin 8 → ℤ) (hr : r ∈ Physics.E8.FirstFiveStoreys.first4L)
    (ha : a ∈ Physics.E8.FirstFiveStoreys.first4L) (n m : ℤ) :
    ∃ b ∈ Physics.E8.FirstFiveStoreys.first4L,
      mirrorR (ofPair r m) (ofPair a n) = ofPair b (n - Physics.E8.Roof.pair a r * m) :=
  ⟨a - Physics.E8.Roof.pair a r • r, four_closed r hr a ha, mirror_ofPair a r n m⟩

/-- **Any word of mirrors in roots of the four, taken at any frames, keeps the E8 part among the
24.** (The list holds pairs `(root, frame)`; the first of the list is applied last.) -/
theorem word_in_four (l : List ((Fin 8 → ℤ) × ℤ))
    (hl : ∀ p ∈ l, p.1 ∈ Physics.E8.FirstFiveStoreys.first4L) (v : Fin 9 → ℤ)
    (hv : wOf v ∈ Physics.E8.FirstFiveStoreys.first4L) :
    wOf (l.foldr (fun p w => mirrorR (ofPair p.1 p.2) w) v) ∈ Physics.E8.FirstFiveStoreys.first4L := by
  induction l with
  | nil => simpa using hv
  | cons p l ih =>
    have hp : p.1 ∈ Physics.E8.FirstFiveStoreys.first4L := hl p (List.mem_cons_self ..)
    have ih' := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    simp only [List.foldr_cons]
    rw [wOf_mirrorR]
    exact four_closed p.1 hp _ ih'

/-- **A shift moves the frame count only.** For every vector `β` and every nine-vector `v`. -/
theorem shift_keeps_part (β : Fin 8 → ℤ) (v : Fin 9 → ℤ) : wOf (shiftBy β v) = wOf v := by
  unfold shiftBy
  rw [wOf_add, wOf_smul, wOf_delta, smul_zero, add_zero]

/-- **A shift moves no root of the stack's E8 part**: `ofPair a n` goes to `ofPair a (n + pair a β)`,
the same root `a` at another frame number. -/
theorem shift_fixes_roots (β a : Fin 8 → ℤ) (n : ℤ) :
    wOf (shiftBy β (ofPair a n)) = a ∧ shiftBy β (ofPair a n) = ofPair a (n + Physics.E8.Roof.pair a β) :=
  ⟨by rw [shift_keeps_part, wOf_ofPair], shiftBy_ofPair β a n⟩

end Physics.Tick.HopsStayInTheFour
