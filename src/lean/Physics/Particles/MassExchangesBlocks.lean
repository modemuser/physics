import Physics.Particles.SpinInTheBlocks

/-!
# The mass pairing exchanges the two half blocks of every copy of the sixteen

**Records:** CRY-195
**Shows:**
- Shown (finite checks over the 192 roots of `restL`, the 240 certified roots `rl`, the 24 roots of the first four, and lists of at most 64 pairs; `decide +kernel`; no `sorry`, no new axiom, no `native_decide`). Computed first in Python (`/tmp`, integers), then proved here.**
- §1 `mass_on_copies` (item 1): for every root `v` of every one of the eight copies: `massPair v` is in the same copy; it is an involution; along `F_v0` its four doubled values are those of `v` with entries 2, 3, 4 negated and entry 1 kept (`negThree`); along `S_v0` those of `v` with entry 1 negated and the rest kept.
- §2 (item 2) `six_mirrors`: the mass pairing is a product of SIX mirrors in roots of class 0: with `u1, u2, u3` the second, third and fourth wires of `F_v0` and `w5` its fifth wire, the roots are `(u_j + w5)/2` then `(u_j - w5)/2` for `j = 1, 2, 3` (`six_shape`), each a root of `Cls 0` (`six_in_class0`), applied first.
- §3 (item 3) `axes_match`: for every root `h` of the first four, the roots of the four at right angles to `h` are six, three lines (closed under minus); for each of the frames `F_v0`, `F_v1`, `F_v2` exactly one line (two roots) has its nonzero doubled values on the same two wires as `h`; and each of the six roots does.
- §4 (item 4) `within_half`: for each copy `t` and each of its two half blocks (four-sign label `+1` or `-1`): the difference `v - w` of two roots of the half block that pair to one is a root of the first four, and every one of the 24 roots of the first four is such a difference from exactly two ordered pairs.
**Does not show:**
- E8 and its node order; the first four, the second four, the three blocks `Cls 0, 1, 2`, the eight copies of the sixteen, the frames `F_v0`, `S_v0`, `F_v1`, `F_v2` and the fifth wire `w5` (all from the files above, with their status words).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.MassExchangesBlocks

open Physics.E8.Storeys Matrix Physics.E8.FirstFiveStoreys Physics.Tick.ThreeSixtyFours
  Physics.Particles.SpinInTheBlocks
open Physics.Particles.Families (Trip trip Copy eight)
open Physics.Particles.ThreeAndFamilies (rl copy_rest_check mem_copy)

/-! ## The mass pairing as plain mirrors -/

/-- `Sixteen.massPair` written with the plain mirrors `mir`: the four mirrors in `a1`, `b1`, `a2`, `b2`
of `Sixteen`, first to last. -/
def massM (v : V) : V :=
  mir Physics.Particles.Sixteen.b2 (mir Physics.Particles.Sixteen.a2
    (mir Physics.Particles.Sixteen.b1 (mir Physics.Particles.Sixteen.a1 v)))

theorem massPair_eq_massM (v : V) : Physics.Particles.Sixteen.massPair v = massM v := by
  have h : ∀ r w : V, Physics.Particles.Sixteen.refR r w = mir r w := by
    intro r w
    unfold Physics.Particles.Sixteen.refR mir
    rw [pairD_eq]
    rfl
  unfold Physics.Particles.Sixteen.massPair massM
  rw [h, h, h, h]

/-- Entries 2, 3, 4 negated, entry 1 kept. -/
def negThree : List ℤ → List ℤ
  | [a, b, c, e] => [a, -b, -c, -e]
  | l => l

/-- Entry 1 negated, the rest kept. -/
def negFirst : List ℤ → List ℤ
  | [a, b, c, e] => [-a, b, c, e]
  | l => l

/-- The product of the five signs: the four of `F_v0` and the one along the fifth wire `w5`. -/
def f5 (v : V) : ℤ := (dpat F_v0 v).prod * pairD v w5

/-- The five-sign product of a copy: minus one on four of the eight, plus one on their mirrors
(computed in Python and checked below). -/
def f5t (t : Trip) : ℤ :=
  if t = (1, 0, 0) ∨ t = (1, 1, 0) ∨ t = (1, 1, 1) ∨ t = (-3, -2, -1) then -1 else 1

/-! ## §1 The mass pairing on the eight copies -/

/-- **(1) On every root of every copy of the sixteen.** The pairing stays in the copy, is an involution,
negates entries 2, 3, 4 of the pattern along `F_v0` and entry 1 of the pattern along `S_v0`, negates the
value along `w5`, and a root pairs to nought with its image. 128 roots. -/
theorem mass_on_copies :
    ∀ v ∈ restL, trip v ∈ eight →
      (massM v ∈ restL ∧ trip (massM v) = trip v ∧ massM (massM v) = v) ∧
      dpat F_v0 (massM v) = negThree (dpat F_v0 v) ∧
      dpat S_v0 (massM v) = negFirst (dpat S_v0 v) ∧
      pairD (massM v) w5 = - pairD v w5 ∧ pairD v (massM v) = 0 := by
  decide +kernel

/-- The four-sign label is negated, the fifth sign is negated, the five-sign product is kept. -/
theorem mass_flips_label :
    ∀ v ∈ restL, trip v ∈ eight →
      (dpat F_v0 (massM v)).prod = - (dpat F_v0 v).prod ∧
      f5 (massM v) = f5 v := by
  decide +kernel

/-- **The five-sign product is a constant of each copy**, minus one on the four copies
`(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)` and plus one on their mirrors; and the value along the fifth wire
is `+1` or `-1` on every root of every copy. -/
theorem five_sign_by_copy :
    ∀ v ∈ restL, trip v ∈ eight →
      (pairD v w5 = 1 ∨ pairD v w5 = -1) ∧ f5 v = f5t (trip v) := by
  decide +kernel

theorem five_sign_kept :
    ∀ v ∈ restL, trip v ∈ eight → f5 (massM v) = f5 v :=
  fun v hv ht => (mass_flips_label v hv ht).2

/-- A root of a copy of the sixteen is in `restL` with that triple, and conversely. -/
theorem copy_list {t : Trip} (ht : t ∈ eight) {v : V} (hv : v ∈ Copy t) :
    v ∈ restL ∧ trip v = t := by
  obtain ⟨hr, h⟩ := mem_copy.1 hv
  exact ⟨copy_rest_check v (Physics.Particles.Families.mem_rl.1 hr) (by rw [h]; exact ht), h⟩

theorem list_copy {t : Trip} {v : V} (hv : v ∈ restL) (h : trip v = t) : v ∈ Copy t :=
  mem_copy.2 ⟨restL_root hv, h⟩

/-- On the 192 roots the four-sign label names the block: block 0, 1, 2 have label 0, 1, -1. -/
theorem cls_prod :
    ∀ v ∈ restL, (fpat v ∈ Pc 0 ↔ (dpat F_v0 v).prod = 0) ∧
      (fpat v ∈ Pc 1 ↔ (dpat F_v0 v).prod = 1) ∧ (fpat v ∈ Pc 2 ↔ (dpat F_v0 v).prod = -1) := by
  decide +kernel

theorem mem_cls1 {v : V} : v ∈ Cls 1 ↔ v ∈ restL ∧ (dpat F_v0 v).prod = 1 :=
  ⟨fun h => ⟨h.1, ((cls_prod v h.1).2.1).1 h.2⟩, fun h => ⟨h.1, ((cls_prod v h.1).2.1).2 h.2⟩⟩

theorem mem_cls2 {v : V} : v ∈ Cls 2 ↔ v ∈ restL ∧ (dpat F_v0 v).prod = -1 :=
  ⟨fun h => ⟨h.1, ((cls_prod v h.1).2.2).1 h.2⟩, fun h => ⟨h.1, ((cls_prod v h.1).2.2).2 h.2⟩⟩

/-- **(1) The mass pairing keeps each copy and exchanges its two half blocks.** For every copy of the
eight and every root `v` of it: the image is in the same copy; a root of `Cls 1` goes to `Cls 2` and
a root of `Cls 2` to `Cls 1`; the two pair to nought. -/
theorem mass_exchanges_halves {t : Trip} (ht : t ∈ eight) {v : V} (hv : v ∈ Copy t) :
    Physics.Particles.Sixteen.massPair v ∈ Copy t ∧
      (v ∈ Cls 1 → Physics.Particles.Sixteen.massPair v ∈ Cls 2) ∧
      (v ∈ Cls 2 → Physics.Particles.Sixteen.massPair v ∈ Cls 1) ∧
      pair v (Physics.Particles.Sixteen.massPair v) = 0 := by
  obtain ⟨hl, htr⟩ := copy_list ht hv
  have h := mass_on_copies v hl (by rw [htr]; exact ht)
  have hm := mass_flips_label v hl (by rw [htr]; exact ht)
  obtain ⟨⟨h1, h2, -⟩, -, -, -, h6⟩ := h
  rw [massPair_eq_massM]
  refine ⟨list_copy h1 (by rw [h2, htr]), fun hc => ?_, fun hc => ?_, by rw [pair_eq_D]; exact h6⟩
  · have hp := (mem_cls1.1 hc).2
    exact mem_cls2.2 ⟨h1, by rw [hm.1, hp]⟩
  · have hp := (mem_cls2.1 hc).2
    exact mem_cls1.2 ⟨h1, by rw [hm.1, hp]; rfl⟩

/-- **(1) Onto.** The pairing carries `Cls 1 ∩ Copy t` onto `Cls 2 ∩ Copy t`, and back, for every copy. -/
theorem mass_image_halves {t : Trip} (ht : t ∈ eight) :
    Physics.Particles.Sixteen.massPair '' (Cls 1 ∩ Copy t) = Cls 2 ∩ Copy t ∧
    Physics.Particles.Sixteen.massPair '' (Cls 2 ∩ Copy t) = Cls 1 ∩ Copy t := by
  have key : ∀ a b : ℕ, (∀ v ∈ Copy t, v ∈ Cls a → Physics.Particles.Sixteen.massPair v ∈ Cls b) →
      (∀ v ∈ Copy t, v ∈ Cls b → Physics.Particles.Sixteen.massPair v ∈ Cls a) →
      Physics.Particles.Sixteen.massPair '' (Cls a ∩ Copy t) = Cls b ∩ Copy t := by
    intro a b hab hba
    ext w
    constructor
    · rintro ⟨v, ⟨hv1, hvc⟩, rfl⟩
      exact ⟨hab v hvc hv1, (mass_exchanges_halves ht hvc).1⟩
    · rintro ⟨hw1, hwc⟩
      have hr := (mem_copy.1 hwc).1
      refine ⟨Physics.Particles.Sixteen.massPair w, ⟨hba w hwc hw1, (mass_exchanges_halves ht hwc).1⟩,
        (Physics.Particles.Sixteen.massPair_root hr).2⟩
  exact ⟨key 1 2 (fun v hv h => (mass_exchanges_halves ht hv).2.1 h)
      (fun v hv h => (mass_exchanges_halves ht hv).2.2.1 h),
    key 2 1 (fun v hv h => (mass_exchanges_halves ht hv).2.2.1 h)
      (fun v hv h => (mass_exchanges_halves ht hv).2.1 h)⟩

/-! ## §2 The mass pairing as six mirrors in roots of class 0 -/

/-- The six roots: `(u_j + w5)/2`, `(u_j - w5)/2` for `j = 1, 2, 3`, where `u_j` is the `(j+1)`-th wire of
`F_v0` and `w5` the fifth wire. -/
def sixRoots : List V :=
  [![-1, 0, -1, -1, 0, 0, 0, 0], ![1, 1, 1, 1, 1, 0, 0, 0], ![-1, 0, -1, 0, 0, 0, 0, 0],
    ![1, 1, 1, 2, 1, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 2, 2, 1, 0, 0, 0]]

/-- The mirrors in a list of roots, first to last. -/
def mirWord (l : List V) (v : V) : V := l.foldl (fun x r => mir r x) v

/-- Twice each of the six roots is a wire of `F_v0` (the second, third, fourth) plus or minus `w5`. -/
theorem six_shape :
    (2 : ℤ) • sixRoots.getD 0 0 = F_v0.getD 1 0 + w5 ∧ (2 : ℤ) • sixRoots.getD 1 0 = F_v0.getD 1 0 - w5 ∧
    (2 : ℤ) • sixRoots.getD 2 0 = F_v0.getD 2 0 + w5 ∧ (2 : ℤ) • sixRoots.getD 3 0 = F_v0.getD 2 0 - w5 ∧
    (2 : ℤ) • sixRoots.getD 4 0 = F_v0.getD 3 0 + w5 ∧ (2 : ℤ) • sixRoots.getD 5 0 = F_v0.getD 3 0 - w5 := by
  decide +kernel

/-- Each of the six is a root (square 2) in `Cls 0`, and none has a wire of the roof (ceilings 5, 6, 7
nought: they are roots of storey 5). -/
theorem six_in_class0 :
    ∀ r ∈ sixRoots, r ∈ restL ∧ fpat r ∈ Pc 0 ∧ pairD r r = 2 ∧ r 5 = 0 ∧ r 6 = 0 ∧ r 7 = 0 := by
  decide +kernel

/-- The two roots of one pair are at right angles; roots of different pairs are not (pairing `+1` or
`-1`). So it is not six mirrors at right angles. -/
theorem six_pairing :
    (∀ j < 3, pairD (sixRoots.getD (2 * j) 0) (sixRoots.getD (2 * j + 1) 0) = 0) ∧
    (∀ i < 6, ∀ j < 6, i / 2 ≠ j / 2 →
      pairD (sixRoots.getD i 0) (sixRoots.getD j 0) = 1 ∨
        pairD (sixRoots.getD i 0) (sixRoots.getD j 0) = -1) := by
  decide +kernel

/-- **(2) The mass pairing is the product of six mirrors in roots of class 0**, on all 240 roots. -/
theorem six_mirrors : ∀ v ∈ rl, mirWord sixRoots v = massM v := by
  decide +kernel

/-- The same, for `Sixteen.massPair` itself, on every root of E8. -/
theorem six_mirrors_massPair {v : V} (hv : IsRoot E8 v) :
    mirWord sixRoots v = Physics.Particles.Sixteen.massPair v := by
  rw [massPair_eq_massM]
  exact six_mirrors v (Physics.Particles.Families.mem_rl.1 hv)

/-! ## §3 The three frames name a place's three axes -/

/-- Which of the four wires of a frame carry a nonzero doubled value of `v`. -/
def supp (F : List V) (v : V) : List Bool := (dpat F v).map fun x => decide (x ≠ 0)

/-- The roots of the first four at right angles to `h`. -/
def perpTo (h : V) : List V := first4L.filter fun r => pairD h r == 0

/-- **(3) Three frames, three axes.** For every root `h` of the first four: the roots of the four at
right angles to `h` are six, closed under minus (three lines); for each of the three frames exactly one
line (two roots) has its nonzero doubled values on the same two wires as `h`; and each of the six roots
does so in exactly one of the three frames. So the three lines are different and the frames and the
lines are matched one to one. 24 places. -/
theorem axes_match :
    ∀ h ∈ first4L,
      (perpTo h).length = 6 ∧ (∀ r ∈ perpTo h, -r ∈ perpTo h) ∧
      (∀ F ∈ [F_v0, F_v1, F_v2],
        ((perpTo h).filter fun r => supp F r == supp F h).length = 2) ∧
      (∀ r ∈ perpTo h,
        ([F_v0, F_v1, F_v2].filter fun F => supp F r == supp F h).length = 1) := by
  decide +kernel

/-- The first four has 24 roots, each with exactly two nonzero doubled values in every frame. -/
theorem first_four_two_wires :
    first4L.length = 24 ∧ ∀ h ∈ first4L, ∀ F ∈ [F_v0, F_v1, F_v2],
      ((supp F h).filter id).length = 2 := by
  decide +kernel

/-! ## §4 A place as a difference of two roots of one half block -/

/-- The half block of a copy with four-sign label `s` (`+1` for block 1, `-1` for block 2). -/
def Hs (t : Trip) (s : ℤ) : List V :=
  restL.filter fun v => decide (trip v = t ∧ (dpat F_v0 v).prod = s)

theorem mem_Hs {t : Trip} {s : ℤ} {v : V} :
    v ∈ Hs t s ↔ v ∈ restL ∧ trip v = t ∧ (dpat F_v0 v).prod = s := by
  simp [Hs]

/-- The ordered pairs, `v` from `A` and `w` from `B`, that pair to one. -/
def meets (A B : List V) : List (V × V) :=
  (A.flatMap fun v => B.map fun w => (v, w)).filter fun p => pairD p.1 p.2 == 1

/-- Their differences. -/
def diffs (A B : List V) : List V := (meets A B).map fun p => p.1 - p.2

/-- **(4) Inside a half block.** For each of the eight copies and each of its two half blocks: the
difference of two roots that pair to one is a root of the first four, and every root of the first four is
that difference from exactly two ordered pairs. -/
theorem within_half :
    ∀ t ∈ eight, ∀ s ∈ [(1 : ℤ), -1],
      (∀ d ∈ diffs (Hs t s) (Hs t s), d ∈ first4L) ∧
      (∀ r ∈ first4L, (diffs (Hs t s) (Hs t s)).count r = 2) := by
  decide +kernel

/-- **(4) Between the half blocks.** For each copy: the differences (`v` of label `+1`, `w` of label
`-1`, pairing one) are 8 different roots, each from exactly four ordered pairs; each is a root of
block 0 (`Cls 0`: label nought), of storey 5 (ceilings 5, 6, 7 nought), with doubled value along `w5`
twice the copy's five-sign product; and they are exactly the roots with those properties. -/
theorem between_halves :
    ∀ t ∈ eight,
      (diffs (Hs t 1) (Hs t (-1))).dedup.length = 8 ∧
      (∀ d ∈ diffs (Hs t 1) (Hs t (-1)), (diffs (Hs t 1) (Hs t (-1))).count d = 4) ∧
      (∀ d ∈ diffs (Hs t 1) (Hs t (-1)), d ∈ restL ∧ fpat d ∈ Pc 0 ∧ d 5 = 0 ∧ d 6 = 0 ∧ d 7 = 0 ∧
        pairD d w5 = 2 * f5t t) := by
  decide +kernel

theorem between_set :
    ∀ t ∈ eight, ∀ d ∈ restL,
      (fpat d ∈ Pc 0 ∧ d 5 = 0 ∧ d 6 = 0 ∧ d 7 = 0 ∧ pairD d w5 = 2 * f5t t) ↔
        d ∈ diffs (Hs t 1) (Hs t (-1)) := by
  decide +kernel

/-- The roots of block 0 in storey 5 (ceilings 5, 6, 7 nought) are 16: eight with value `-2` along `w5`
and eight with `+2`. -/
theorem class0_storey5 :
    (restL.filter fun d => decide (fpat d ∈ Pc 0 ∧ d 5 = 0 ∧ d 6 = 0 ∧ d 7 = 0)).length = 16 ∧
    (restL.filter fun d => decide (fpat d ∈ Pc 0 ∧ d 5 = 0 ∧ d 6 = 0 ∧ d 7 = 0 ∧
      pairD d w5 = 2)).length = 8 ∧
    (restL.filter fun d => decide (fpat d ∈ Pc 0 ∧ d 5 = 0 ∧ d 6 = 0 ∧ d 7 = 0 ∧
      pairD d w5 = -2)).length = 8 := by
  decide +kernel

/-- **(4) No two roots of one copy meet.** Two different roots of a copy pair to nought or to one,
never to minus one (and a root pairs to two with itself). -/
theorem no_meeting :
    ∀ t ∈ eight, ∀ v ∈ restL, ∀ w ∈ restL, trip v = t → trip w = t →
      (v = w ∧ pairD v w = 2) ∨ (v ≠ w ∧ (pairD v w = 0 ∨ pairD v w = 1)) := by
  decide +kernel

/-- The same for roots of a copy as roots of E8: no two roots of one copy pair to minus one. -/
theorem copy_no_minus_one {t : Trip} (ht : t ∈ eight) {v w : V} (hv : v ∈ Copy t)
    (hw : w ∈ Copy t) : pair v w ≠ -1 := by
  obtain ⟨hl, htr⟩ := copy_list ht hv
  obtain ⟨hl', htr'⟩ := copy_list ht hw
  have h := no_meeting t ht v hl w hl' htr htr'
  rw [pair_eq_D]
  rcases h with ⟨-, h⟩ | ⟨-, h | h⟩ <;> omega

/-- The within-half statement for the sets: a difference of two roots of one half block of a copy that
pair to one is a root of the first four. -/
theorem within_half_sets {t : Trip} (ht : t ∈ eight) {c : ℕ} (hc : c = 1 ∨ c = 2) {v w : V}
    (hv : v ∈ Cls c ∩ Copy t) (hw : w ∈ Cls c ∩ Copy t) (h : pair v w = 1) : v - w ∈ First4 := by
  have key : ∀ s : ℤ, (s = 1 ∨ s = -1) → (v ∈ Cls c → (dpat F_v0 v).prod = s) →
      (w ∈ Cls c → (dpat F_v0 w).prod = s) → v - w ∈ First4 := by
    intro s hs hvs hws
    obtain ⟨hvl, hvt⟩ := copy_list ht hv.2
    obtain ⟨hwl, hwt⟩ := copy_list ht hw.2
    have hvH : v ∈ Hs t s := mem_Hs.2 ⟨hvl, hvt, hvs hv.1⟩
    have hwH : w ∈ Hs t s := mem_Hs.2 ⟨hwl, hwt, hws hw.1⟩
    have hmem : v - w ∈ diffs (Hs t s) (Hs t s) := by
      unfold diffs meets
      rw [List.mem_map]
      refine ⟨(v, w), ?_, rfl⟩
      rw [List.mem_filter]
      refine ⟨?_, by show (pairD v w == 1) = true; rw [beq_iff_eq, pairD_eq]; exact h⟩
      rw [List.mem_flatMap]
      exact ⟨v, hvH, List.mem_map.2 ⟨w, hwH, rfl⟩⟩
    have hs' : s ∈ [(1 : ℤ), -1] := by rcases hs with rfl | rfl <;> simp
    exact (mem_first4L _).1 ((within_half t ht s hs').1 _ hmem)
  rcases hc with rfl | rfl
  · exact key 1 (Or.inl rfl) (fun h => (mem_cls1.1 h).2) (fun h => (mem_cls1.1 h).2)
  · exact key (-1) (Or.inr rfl) (fun h => (mem_cls2.1 h).2) (fun h => (mem_cls2.1 h).2)

end Physics.Particles.MassExchangesBlocks
