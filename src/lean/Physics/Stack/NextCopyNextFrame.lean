import Physics.Particles.ThreeAndTheFourth
import Physics.Tick.HopAndDay
import Physics.Tick.DayOutFromHub
import Physics.Tick.DayClosedForm
import Physics.Tick.ChargeAbove
import Mathlib

/-!
# The next copy at the next frame is one mirror of the stack

**Records:** CRY-248
**Shows:**
- Shown (finite checks by `decide +kernel` over the twelve carriers and the 16 members of a copy (12 x 16 and 12 x 16 x 16 cases; the counts over the 240 roots); algebra by `ring`/`omega`; no `sorry`, no new axiom, no `native_decide`).**
- §1 `carrier_labels_nought`, `carrier_meets`, `carrier_keeps_labels`, `carrier_member_unique`: for each of the twelve ordered pairs `(a, b)` of different copies, the carrier `c` (`carry_unique`: the one root that carries copy `a` onto copy `b`) pairs to minus one with every root of copy `a` (each member of `a` meets.
- §2 `next_copy_next_frame`: in the stack, the mirror in `(c, frame 1)` sends `(member of a, frame n)` to `(the same-named member of b, frame n + 1)` for every member and every `n`; the mirror in `(c, frame -1)` sends it to frame `n - 1`. One use of `HopAndDay.hop` and item 1.
- §3 `betaC_is_minus_Tvec`, `shift_is_minus_frames`: the tie of the two files' vectors.
- §4 `day_parts_shifts` (re-export of `DayClosedForm.day_parts`, `parts_orth`, `parts_sq`: the day is minus the charge's three-times direction plus the colour ladder plus the room's ladder, whole vectors at right angles, squares 12, 8, 10, adding to 30), `day_is_sum` (for every vector, its pairing with the day's vector.
**Does not show:**
- That the day acts as such a hop (the day is thirty turns of the nine mirrors, a shift, not one mirror; the carrier's mirror is another shift-like step of the stack, and nothing here makes the machine do it); that the frame count of the stack IS the generation (the copies and the frames are two lists in one structure,.
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Stack.NextCopyNextFrame

open Physics.E8.Storeys Matrix Physics.E8.Ground
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.Families (lab)
open Physics.Particles.ThreeAndFamilies (rl cp)
open Physics.Particles.ThreeAndTheFourth (carryTab nodeOne nodeTwo nodeThree carry_moves)
open Physics.Stack.Nine (ofPair)
open Physics.Tick.HopAndDay (mirrorR hop ofPair_add)
open Physics.Tick.ChargeAbove (hypAVec elecAVec)
open Physics.Tick.DayClosedForm (Tvec cV Lc Lr)
open Physics.Particles.Sixteen (q3)

/-! ## §1 The carrier keeps the labels -/

/-- **Put in.** The five labels of a root: the two colour pairings (nodes 1 and 3), the weak pairing
(node 2), hypercharge (`hypAVec`) and charge (`elecAVec`, three times the charge). -/
def labels (v : V) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (pairD v nodeOne, pairD v nodeThree, pairD v nodeTwo, hypAVec ⬝ᵥ v, elecAVec ⬝ᵥ v)

/-- **(1) All five labels of every carrier are nought.** -/
theorem carrier_labels_nought : ∀ p ∈ carryTab, labels p.2.2 = (0, 0, 0, 0, 0) := by
  decide +kernel

/-- **(1) Each member of copy `a` meets the carrier**: the pairing is minus one. -/
theorem carrier_meets : ∀ p ∈ carryTab, ∀ v ∈ cp (lab p.1), pairD v p.2.2 = -1 := by
  decide +kernel

/-- **(1) The carrier keeps the labels**: `member + c` is in copy `b` and has the labels of the
member. -/
theorem carrier_keeps_labels : ∀ p ∈ carryTab, ∀ v ∈ cp (lab p.1),
    (v + p.2.2) ∈ cp (lab p.2.1) ∧ labels (v + p.2.2) = labels v := by
  decide +kernel

/-- **(1) And it is the only member of copy `b` with those labels.** -/
theorem carrier_member_unique : ∀ p ∈ carryTab, ∀ v ∈ cp (lab p.1), ∀ w ∈ cp (lab p.2.1),
    labels w = labels v → w = v + p.2.2 := by
  decide +kernel

/-! ## §2 One mirror of the stack -/

/-- `Roof.pair` (the pairing `HopAndDay` and `DayOutFromHub` use) is `pairD`. -/
theorem roof_pair_eq (v w : V) : Physics.E8.Roof.pair v w = pairD v w := by
  rw [Physics.Tick.ThreeSixtyFours.pairD_eq]
  rfl

/-- **(2) The next copy at the next frame is one mirror of the stack.** For each ordered pair of
different copies, with `c` the carrier from `a` to `b`, every member `v` of copy `a` and every frame
`n`: the mirror in `(c, frame 1)` sends `(v, n)` to `(v + c, n + 1)`, and `v + c` is the member of
copy `b` with the same labels; the mirror in `(c, frame -1)` sends `(v, n)` to `(v + c, n - 1)`. -/
theorem next_copy_next_frame : ∀ p ∈ carryTab, ∀ v ∈ cp (lab p.1), ∀ n : ℤ,
    mirrorR (ofPair p.2.2 1) (ofPair v n) = ofPair (v + p.2.2) (n + 1) ∧
    mirrorR (ofPair p.2.2 (-1)) (ofPair v n) = ofPair (v + p.2.2) (n - 1) ∧
    (v + p.2.2) ∈ cp (lab p.2.1) ∧ labels (v + p.2.2) = labels v ∧
    (∀ w ∈ cp (lab p.2.1), labels w = labels v → w = v + p.2.2) := by
  intro p hp v hv n
  have hm : Physics.E8.Roof.pair v p.2.2 = -1 := by
    rw [roof_pair_eq]
    exact carrier_meets p hp v hv
  obtain ⟨h1, h2⟩ := carrier_keeps_labels p hp v hv
  refine ⟨hop v p.2.2 n 1 hm, ?_, h1, h2, fun w hw hl => carrier_member_unique p hp v hv w hw hl⟩
  rw [hop v p.2.2 n (-1) hm, sub_eq_add_neg]

/-- **(2) The step down a frame at the other copy is the stack root `(c, -1)`**: `(v + c, n)` is
`(v, n + 1)` plus `(c, -1)`. -/
theorem frame_down_is_carrier (v c : V) (n : ℤ) :
    ofPair (v + c) n = ofPair v (n + 1) + ofPair c (-1) := by
  rw [← ofPair_add]
  congr 1
  ring

/-! ## §3 The day on the carriers -/

/-- **Put in** (run 1390, the sums of the room's places): the rungs of the four copies on the room's
ladder. Only differences are used. -/
def copyRung : Fin 4 → ℤ := ![1, 0, -1, -2]

/-- **(3) The tie of the two files' vectors**: `DayOutFromHub`'s shift vector is minus `DayClosedForm`'s
day. -/
theorem betaC_is_minus_Tvec : Physics.Tick.DayOutFromHub.betaC = -Tvec := by decide +kernel

theorem pairD_comm (v w : V) : pairD v w = pairD w v := by
  unfold pairD
  ring

theorem pairD_neg_right (v w : V) : pairD v (-w) = -pairD v w := by
  unfold pairD
  simp only [Pi.neg_apply]
  ring

theorem pairD_add_right (v w u : V) : pairD v (w + u) = pairD v w + pairD v u := by
  unfold pairD
  simp only [Pi.add_apply]
  ring

theorem pairD_add_left (v w u : V) : pairD (v + w) u = pairD v u + pairD w u := by
  rw [pairD_comm, pairD_add_right, pairD_comm u v, pairD_comm u w]

theorem pairD_neg_left (v w : V) : pairD (-v) w = -pairD v w := by
  rw [pairD_comm, pairD_neg_right, pairD_comm]

/-- **(3) The two sign conventions.** The frame count moves under thirty turns by `pair v betaC`
(`DayOutFromHub.thirty_is_shift_out`), which is minus `pairD Tvec v`, the day's frames of the run and
of this file. -/
theorem shift_is_minus_frames (v : V) :
    Physics.E8.Roof.pair v Physics.Tick.DayOutFromHub.betaC = -pairD Tvec v := by
  rw [roof_pair_eq, betaC_is_minus_Tvec, pairD_neg_right, pairD_comm]

/-- **(3) The carrier from copy `a` to copy `b` is moved by exactly the difference of the two
copies' rungs on the room's ladder, and has no charge part and no colour part.** -/
theorem carrier_moves : ∀ p ∈ carryTab,
    pairD Tvec p.2.2 = copyRung p.2.1 - copyRung p.1 ∧
    pairD Lr p.2.2 = copyRung p.2.1 - copyRung p.1 ∧
    pairD cV p.2.2 = 0 ∧ pairD Lc p.2.2 = 0 := by
  decide +kernel

/-- **(3) For every member `m` of copy `a` and its image `m + c` in copy `b`, the day moves them by
amounts that differ by the day's value on `c`, the difference of the two copies' rungs.** -/
theorem member_moves : ∀ p ∈ carryTab, ∀ m ∈ cp (lab p.1),
    pairD Tvec (m + p.2.2) = pairD Tvec m + pairD Tvec p.2.2 ∧
    pairD Tvec (m + p.2.2) - pairD Tvec m = copyRung p.2.1 - copyRung p.1 := by
  intro p hp m _
  have h := (carrier_moves p hp).1
  rw [pairD_add_right]
  exact ⟨rfl, by rw [h]; ring⟩

/-- **(3) The member's own number (its frames less its copy's rung) is the same for the member and
its image in the next copy.** -/
theorem own_number : ∀ p ∈ carryTab, ∀ m ∈ cp (lab p.1),
    pairD Tvec (m + p.2.2) - copyRung p.2.1 = pairD Tvec m - copyRung p.1 := by
  intro p hp m hm
  have := (member_moves p hp m hm).2
  linarith

/-- **(3) The own number is a function of the labels**: any two members of any two of the four
copies with the same five labels have the same own number (finite check: 16 x 16 pairs of copies
and members). -/
theorem own_number_by_labels : ∀ i j : Fin 4, ∀ v ∈ cp (lab i), ∀ w ∈ cp (lab j), labels v = labels w →
    pairD Tvec v - copyRung i = pairD Tvec w - copyRung j := by
  decide +kernel

/-! ## §4 The three parts as whole shifts, and the counts at rest -/

/-- **(4) The day is minus the charge's three-times direction plus the colour ladder plus the room's
ladder; the three are whole vectors at right angles, of squares 12, 8, 10 (adding to the day's 30).**
Re-exported from `DayClosedForm`. -/
theorem day_parts_shifts :
    Tvec = -cV + Lc + Lr ∧ (pairD cV Lc = 0 ∧ pairD cV Lr = 0 ∧ pairD Lc Lr = 0) ∧
    (pairD cV cV = 12 ∧ pairD Lc Lc = 8 ∧ pairD Lr Lr = 10 ∧ pairD Tvec Tvec = 30) :=
  ⟨Physics.Tick.DayClosedForm.day_parts, Physics.Tick.DayClosedForm.parts_orth,
    Physics.Tick.DayClosedForm.parts_sq⟩

/-- **(4) For every vector, the pairing with the day's vector is minus its pairing with the charge's
direction (three times the charge) plus its pairing with the colour ladder plus its pairing with the
room's ladder.** -/
theorem day_is_sum (v : V) : pairD Tvec v = -pairD cV v + pairD Lc v + pairD Lr v := by
  rw [Physics.Tick.DayClosedForm.day_parts, pairD_add_left, pairD_add_left, pairD_neg_left]

/-- **(4) The counts at rest** (finite check over the 240 roots): the roots that pair to nought with the
charge part number 46, with the colour ladder 126, with the room's ladder 60, with the whole day 28. -/
theorem rest_counts :
    (rl.filter fun v => pairD cV v = 0).length = 46 ∧
    (rl.filter fun v => pairD Lc v = 0).length = 126 ∧
    (rl.filter fun v => pairD Lr v = 0).length = 60 ∧
    (rl.filter fun v => pairD Tvec v = 0).length = 28 := by
  decide +kernel

/-! ## §5 One unit of charge is not a whole shift -/

/-- **(5) The charge's own direction is not a vector of the lattice.** The vector `cV` has
`pairD cV v = q3 v` (three times the charge) for every `v`. (i) No whole vector `w` has `3 w = cV`;
(ii) no whole vector `w` pairs with every root to a third of `q3 v` (to the charge Q itself); (iii)
`cV` is primitive: `k w = cV` only for `k = 1` or `k = -1`. -/
theorem charge_unit_not_whole :
    (∀ v : V, pairD cV v = q3 v) ∧
    (¬ ∃ w : V, (3 : ℤ) • w = cV) ∧
    (¬ ∃ w : V, ∀ v ∈ rl, 3 * pairD w v = q3 v) ∧
    (∀ (k : ℤ) (w : V), k • w = cV → k = 1 ∨ k = -1) := by
  refine ⟨Physics.Tick.DayClosedForm.charge_pairing, ?_, ?_, ?_⟩
  · rintro ⟨w, hw⟩
    have h0 := congrFun hw 0
    simp [Physics.Tick.DayClosedForm.cV] at h0
    omega
  · rintro ⟨w, hw⟩
    have h := hw _ Physics.Tick.DayOutFromHub.rootM_mem
    rw [Physics.Tick.DayOutFromHub.q3_rootM] at h
    omega
  · intro k w hw
    have h0 := congrFun hw 0
    simp [Physics.Tick.DayClosedForm.cV] at h0
    exact Int.eq_one_or_neg_one_of_mul_eq_neg_one h0

end Physics.Stack.NextCopyNextFrame
