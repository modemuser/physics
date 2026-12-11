import Physics.Stack.StepsFromNeighbours
import Physics.Tick.HopAndDay
import Physics.E8.FirstFiveStoreys

/-!
# Split a root, keep one half; two such hops

**Records:** CRY-186
**Shows:**
- Splits inside the four. `split_pair`: for any three roots with `a + b = h` we get `pair a b = -1` and `pair a h = 1` (from `|h|² = 2`; a proof from the form, no list). `ways h` is the list of ordered pairs `(a, b)` of roots of the four with `a + b = h`.
- Split and keep one half. `kept_fst`, `kept_snd`: the kept half over the 8 members of `ways h` is exactly `nbrs h` (equal as lists, so also a `List.Perm`), and so is the other half; `kept_inj`: a member is fixed by its kept half (`b = h - a`).
- Two hops from `rOne`. `diffs` are the 64 differences `n - n'` of ordered pairs of halves of `rOne` (`nbrs rOne`).
- The frame change of two hops up. `two_hops_frame`: for roots `a, a'` meeting `h` the mirror in `a'` at frame 1 after the mirror in `a` at frame 1, applied to `h` at frame 0, ends at frame `2 - pair a a'` (for any vectors with these two pairings).
- What is NOT given. `E8L` is the list of the 240 roots (`rootList`, `mem_E8L`). `profile_rOne`: the pairings of the 240 roots with `rOne` are `-2, -1, 0, 1, 2` for 1, 56, 126, 56, 1 roots (`rOne` is a simple root).
**Does not show:**
- The four (nodes 2 to 5 of E8, CRY-018). That a root is a place and a split kept is a hop (our reading, we 28 Nov; model status: our reading). That the address stays in its four. Fair shares as the reading of "each way alike".
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.FairHops

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
  Physics.Tick.HopAndDay Physics.Stack.StepsFromNeighbours

/-! ## Splits of a root of the four -/

/-- The roots of the four that meet `h` (`pair r h = -1`): the opposites of the halves. -/
def meetsH (h : Fin 8 → ℤ) : List (Fin 8 → ℤ) := F4.filter fun r => decide (pair r h = -1)

/-- The ordered pairs `(a, b)` of roots of the four with `a + b = h`. -/
def ways (h : Fin 8 → ℤ) : List ((Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  F4.flatMap fun a => (F4.filter fun b => decide (a + b = h)).map fun b => (a, b)

theorem mem_ways (h a b : Fin 8 → ℤ) : (a, b) ∈ ways h ↔ a ∈ F4 ∧ b ∈ F4 ∧ a + b = h := by
  simp only [ways, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', ⟨hb', hab⟩, rfl, rfl⟩
    exact ⟨ha', hb', hab⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩

/-- **A split of a root into two roots**: both halves pair `+1` with it, and meet each other. -/
theorem split_pair (a b h : Fin 8 → ℤ) (ha : pair a a = 2) (hb : pair b b = 2) (hh : pair h h = 2)
    (hab : a + b = h) : pair a b = -1 ∧ pair a h = 1 := by
  subst hab
  have c := pair_comm b a
  rw [pair_add_left, pair_add_right, pair_add_right] at hh
  have e : pair a (a + b) = pair a a + pair a b := pair_add_right a a b
  constructor <;> linarith

theorem four_ways :
    ∀ h ∈ F4, (ways h).length = 8 ∧ ∀ p ∈ ways h, p.1 ≠ p.2 ∧ (p.2, p.1) ∈ ways h := by
  decide +kernel

/-- The halves of `h` are exactly the roots of the four that have a partner in the four. -/
theorem nbrs_are_halves :
    ∀ h ∈ F4, ∀ a ∈ F4, (∃ b ∈ F4, a + b = h) ↔ a ∈ nbrs h := by
  decide +kernel

theorem nbrs_nodup : ∀ h ∈ F4, (nbrs h).Nodup ∧ (nbrs h).length = 8 := by decide +kernel

theorem meets_are_opposites :
    ∀ h ∈ F4, (meetsH h).length = 8 ∧ ((meetsH h).map fun x => -x).Perm (nbrs h) := by
  decide +kernel

theorem halves_sum : ∀ h ∈ F4, (nbrs h).sum = (4 : ℤ) • h := by decide +kernel

theorem meets_sum : ∀ h ∈ F4, (meetsH h).sum = (-4 : ℤ) • h := by decide +kernel

/-- The halves and the roots that meet `h` are two different sets. -/
theorem halves_not_meets : ∀ h ∈ F4, ∀ x ∈ nbrs h, x ∉ meetsH h := by decide +kernel

/-! ## Split and keep one half -/

theorem kept_fst : ∀ h ∈ F4, ((ways h).map Prod.fst) = nbrs h := by decide +kernel

theorem kept_snd : ∀ h ∈ F4, ((ways h).map Prod.snd).Perm (nbrs h) := by decide +kernel

theorem kept_perm : ∀ h ∈ F4, ((ways h).map Prod.fst).Perm (nbrs h) := by
  intro h hh
  rw [kept_fst h hh]

/-- The kept half fixes the way: `b = h - a`. -/
theorem kept_inj : ∀ h ∈ F4, ∀ p ∈ ways h, p.2 = h - p.1 := by decide +kernel

theorem half_is_half :
    ∀ h ∈ F4, ∀ n ∈ nbrs h, h - n ∈ nbrs h ∧ h - n ≠ n ∧ n ∈ F4 ∧ h - n ∈ F4 := by
  decide +kernel

/-- The stack's hop is "keep the half `h - n`": the mirror in a root `a` meeting `h`, a frame up,
sends `h` to `h + a`, and for `n = -a` that is `h - n`. -/
theorem hop_lands_on_a_half (h n : Fin 8 → ℤ) (hn : pair h (-n) = -1) :
    mirrorR (ofPair (-n) 1) (ofPair h 0) = ofPair (h - n) 1 := by
  rw [hop h (-n) 0 1 hn]
  simp [sub_eq_add_neg]

/-! ## Two hops from `rOne` -/

/-- The 64 differences `n - n'` of ordered pairs of halves of `rOne`. -/
def diffs : List (Fin 8 → ℤ) := (nbrs rOne).flatMap fun n => (nbrs rOne).map fun n' => n - n'

/-- The weight of one axis: nought twice, plus or minus one once (shares a half; a quarter each). -/
def wt (x : ℤ) : ℕ := if x = 0 then 2 else 1

/-- The number of nought coordinates. -/
def zc (t : ℤ × ℤ × ℤ) : ℕ :=
  (if t.1 = 0 then 1 else 0) + (if t.2.1 = 0 then 1 else 0) + (if t.2.2 = 0 then 1 else 0)

theorem diffs_card : diffs.length = 64 := by decide +kernel

/-- **The product law.** The number of the 64 pairs with difference `emb (x, y, z)` is
`w x * w y * w z`, for all 27 points. -/
theorem diff_law :
    ∀ t ∈ triples, diffs.countP (fun d => decide (d = emb t)) = wt t.1 * wt t.2.1 * wt t.2.2 := by
  decide +kernel

/-- No other difference occurs. -/
theorem diff_only : ∀ d ∈ diffs, ∃ t ∈ triples, d = emb t := by
  intro d hd
  simp only [diffs, List.mem_flatMap, List.mem_map] at hd
  obtain ⟨n, hn, n', hn', rfl⟩ := hd
  obtain ⟨t, ht, e⟩ := diffs_cube.1 n hn n' hn'
  exact ⟨t, ht, e⟩

theorem diff_total : (triples.map fun t => wt t.1 * wt t.2.1 * wt t.2.2).sum = 64 := by
  decide +kernel

theorem diff_classes : ∀ t ∈ triples, diffs.countP (fun d => decide (d = emb t)) = 2 ^ zc t := by
  decide +kernel

/-- The 27 points: 1 with three noughts, 6 with two, 12 with one, 8 with none. -/
theorem triples_by_zeros :
    (triples.filter fun t => zc t = 3).length = 1 ∧ (triples.filter fun t => zc t = 2).length = 6 ∧
    (triples.filter fun t => zc t = 1).length = 12 ∧ (triples.filter fun t => zc t = 0).length = 8 := by
  decide +kernel

/-! ## The frame change of two hops up -/

theorem pair_neg_left' (a b : Fin 8 → ℤ) : pair (-a) b = -pair a b := by
  simp [pair, neg_dotProduct]

theorem pair_neg_right' (a b : Fin 8 → ℤ) : pair a (-b) = -pair a b := by
  simp [pair, Matrix.mulVec_neg, dotProduct_neg]

/-- **Two hops up.** For `a, a'` meeting `h`, the mirror in `a'` a frame up after the mirror in `a`
a frame up, applied to `h` at frame 0, ends at frame `2 - pair a a'`. -/
theorem two_hops_frame (h a a' : Fin 8 → ℤ) (ha : pair h a = -1) (ha' : pair h a' = -1) :
    frameOf (mirrorR (ofPair a' 1) (mirrorR (ofPair a 1) (ofPair h 0))) = 2 - pair a a' := by
  rw [hop h a 0 1 ha, mirror_ofPair, frameOf_ofPair, pair_add_left, ha']
  ring

theorem two_hops_frame_halves (h n n' : Fin 8 → ℤ) (hn : pair h n = 1) (hn' : pair h n' = 1) :
    frameOf (mirrorR (ofPair (-n') 1) (mirrorR (ofPair (-n) 1) (ofPair h 0))) = 2 - pair n n' := by
  have e1 : pair h (-n) = -1 := by rw [pair_neg_right', hn]
  have e2 : pair h (-n') = -1 := by rw [pair_neg_right', hn']
  rw [two_hops_frame h (-n) (-n') e1 e2, pair_neg_left', pair_neg_right']
  ring

/-- The frame change is half the square length of `n - n'`. -/
theorem frame_half_norm (n n' : Fin 8 → ℤ) (hn : n ∈ F4) (hn' : n' ∈ F4) :
    2 * (2 - pair n n') = pair (n - n') (n - n') := by
  have a := root_norm_two n ((mem_F4 n).1 hn).1
  have b := root_norm_two n' ((mem_F4 n').1 hn').1
  rw [norm_diff n n' a b]
  ring

/-- **The rule.** When `n - n' = emb (x, y, z)` the frame change is `x² + y² + z²`: 0 for nought,
1 for a face vector, 2 for an edge vector, 3 for a step. -/
theorem frame_rule :
    ∀ n ∈ nbrs rOne, ∀ n' ∈ nbrs rOne, ∀ t ∈ triples, n - n' = emb t →
      2 - pair n n' = t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 := by
  decide +kernel

/-- The 64 pairs give frame change 0, 1, 2, 3 in 8, 24, 24, 8 pairs. -/
theorem frame_counts :
    ((nbrs rOne).flatMap fun n => (nbrs rOne).map fun n' => 2 - pair n n').count 0 = 8 ∧
    ((nbrs rOne).flatMap fun n => (nbrs rOne).map fun n' => 2 - pair n n').count 1 = 24 ∧
    ((nbrs rOne).flatMap fun n => (nbrs rOne).map fun n' => 2 - pair n n').count 2 = 24 ∧
    ((nbrs rOne).flatMap fun n => (nbrs rOne).map fun n' => 2 - pair n n').count 3 = 8 := by
  decide +kernel

/-! ## What is not given: the 28 splits in E8 -/

/-- The 240 roots of E8. -/
def E8L : List (Fin 8 → ℤ) := rootList (k := 8) P8

theorem mem_E8L (v : Fin 8 → ℤ) : v ∈ E8L ↔ IsRoot E8 v := cert8.mem_rootList.symm

theorem E8L_card : E8L.length = 240 := by decide +kernel

/-- The roots of E8 pairing `+1` with `h`. -/
def halvesE8 (h : Fin 8 → ℤ) : List (Fin 8 → ℤ) := E8L.filter fun r => decide (pair r h = 1)

/-- **The profile** of the pairings of the 240 roots with `rOne`: `-2, -1, 0, 1, 2` for
`1, 56, 126, 56, 1` roots. -/
theorem profile_rOne :
    (E8L.filter fun r => pair r rOne = -2).length = 1 ∧
    (E8L.filter fun r => pair r rOne = -1).length = 56 ∧
    (E8L.filter fun r => pair r rOne = 0).length = 126 ∧
    (E8L.filter fun r => pair r rOne = 1).length = 56 ∧
    (E8L.filter fun r => pair r rOne = 2).length = 1 := by
  decide +kernel

theorem rOne_root : pair rOne rOne = 2 := by decide +kernel

theorem partner_E8 : ∀ a ∈ halvesE8 rOne, rOne - a ∈ halvesE8 rOne ∧ rOne - a ≠ a := by
  decide +kernel

/-- **A split in E8 is a root pairing `+1`.** Pairs `(a, b)` of roots of E8 with `a + b = rOne` are
exactly the roots `a` pairing `+1` with `rOne`, with `b = rOne - a`. -/
theorem splits_iff (a b : Fin 8 → ℤ) :
    (a ∈ E8L ∧ b ∈ E8L ∧ a + b = rOne) ↔ (a ∈ halvesE8 rOne ∧ b = rOne - a) := by
  constructor
  · rintro ⟨ha, hb, hab⟩
    have na := root_norm_two a ((mem_E8L a).1 ha)
    have nb := root_norm_two b ((mem_E8L b).1 hb)
    have s := split_pair a b rOne na nb rOne_root hab
    refine ⟨?_, ?_⟩
    · simp only [halvesE8, List.mem_filter, decide_eq_true_eq]
      exact ⟨ha, s.2⟩
    · rw [← hab]; abel
  · rintro ⟨ha, rfl⟩
    have h1 := (partner_E8 a ha).1
    simp only [halvesE8, List.mem_filter, decide_eq_true_eq] at ha h1
    exact ⟨ha.1, h1.1, by abel⟩

/-- **56 ordered splits of `rOne` in E8**, hence 28 unordered ones. -/
theorem splits_card : (halvesE8 rOne).length = 56 := by decide +kernel

theorem splits_pairs :
    (halvesE8 rOne).length = 2 * 28 ∧
    ∀ a ∈ halvesE8 rOne, rOne - a ∈ halvesE8 rOne ∧ rOne - a ≠ a ∧ rOne - (rOne - a) = a := by
  refine ⟨by decide +kernel, fun a ha => ⟨(partner_E8 a ha).1, (partner_E8 a ha).2, ?_⟩⟩
  abel

/-- **Only 4 of the 28 splits are inside the four.** Of the 56 halves in E8, 8 lie in the four
(`nbrs rOne`); a half is in the four exactly when its other half is; the other 48 halves (24 splits)
have neither half in the four. -/
theorem inside_four :
    (halvesE8 rOne).filter (fun a => decide (a ∈ F4)) = nbrs rOne ∧
    (∀ a ∈ halvesE8 rOne, a ∈ F4 ↔ rOne - a ∈ F4) ∧
    ((halvesE8 rOne).filter fun a => decide (a ∉ F4 ∧ rOne - a ∉ F4)).length = 48 := by
  decide +kernel

end Physics.SpaceTime.FairHops
