import Physics.Tick.ThreeSixtyFours
import Physics.Particles.Families
import Physics.Tick.ChargeAbove

/-!
# The three classes of 64 against the eight copies of the sixteen

**Records:** CRY-122
**Shows:**
- Shown (finite checks over the 240 certified roots, the 192, or lists of them; `decide +kernel`; no `sorry`, no new axiom, no `native_decide`).**
- §1 (item 1) `copy_split`: each of the EIGHT copies of the sixteen has 0 roots in class 0, 8 in class 1 and 8 in class 2 (and none in either four: `copy_not_in_fours`). So the 8 + 8 split of `Sixteen.Up` is the same for every copy, and every copy uses the same pair of classes, 1 and 2 (`copy_cls_cover`).
- §2 (item 2) What `Tm` does to the copies. `T_on_copies`: for each copy `t` of the sixteen, the 8 roots of its class-1 half go to ONE triple `s1 t` and the 8 of its class-2 half go to ONE other triple `s2 t` (the table `imgTab`).
- §3 (item 3) Charges along the two eights. `charge_split`: for EVERY root, `2 x 3Q` (that is `2 q3`) is a function of the first-eight patterns plus a function of the second-eight patterns, `ef (fpat v) + eb (bpat v)`, with `ef(f) = f0 - 2 f1 - 4 f2 + f3` and `eb(b) = b0 + 2 b1 + b2 + 2 b3`; hypercharge (reading A) is.
**Does not show:**
- E8 and its node order; the first four, its blind set, `Tm`, the three classes and their numbering (all from `ThreeSixtyFours`); a copy `Copy t` is the set of roots with the triple `t` of upper ceilings (`Families`); the charge forms of `ChargeAbove` (the model's readings, textbook).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ThreeAndFamilies

open Physics.E8.Storeys Matrix Physics.E8.FirstFiveStoreys Physics.Tick.ThreeSixtyFours
open Physics.Particles.Families (Trip trip Copy eight cnt)

/-- The 240 certified roots as a list. -/
abbrev rl : List V := rootList (k := 8) P8

theorem mem_copy {t : Trip} {v : V} : v ∈ Copy t ↔ IsRoot E8 v ∧ trip v = t := Iff.rfl

/-! ## §1 The eight copies against the three classes -/

theorem copy_cls_set (t : Trip) (c : ℕ) :
    Copy t ∩ Cls c = {v | v ∈ restL ∧ (trip v = t ∧ fpat v ∈ Pc c)} := by
  ext v
  constructor
  · rintro ⟨hc, hl, hf⟩
    exact ⟨hl, (mem_copy.1 hc).2, hf⟩
  · rintro ⟨hl, ht, hf⟩
    exact ⟨mem_copy.2 ⟨restL_root hl, ht⟩, hl, hf⟩

/-- **(1) The split of each copy of the sixteen.** 0 roots in class 0, 8 in class 1, 8 in class 2,
for each of the eight copies. -/
theorem copy_split : ∀ t ∈ eight, ∀ c < 3, (Copy t ∩ Cls c).ncard = [0, 8, 8].getD c 0 := by
  have key : ∀ t ∈ eight, ∀ c < 3, (restL.filter fun v =>
      decide (trip v = t ∧ fpat v ∈ Pc c)).length = [0, 8, 8].getD c 0 := by decide +kernel
  intro t ht c hc
  rw [copy_cls_set]
  exact (ncard_list restL restL_nodup _).trans (key t ht c hc)

theorem copy_rest_check : ∀ v ∈ rl, trip v ∈ eight → v ∈ restL := by decide +kernel

/-- No root of a copy of the sixteen lies in the first four or the second four. -/
theorem copy_not_in_fours {t : Trip} (ht : t ∈ eight) : ∀ v ∈ Copy t, v ∉ Gset := by
  intro v hv
  have hl : v ∈ restL := copy_rest_check v (Families.mem_rl.1 (mem_copy.1 hv).1)
    (by rw [(mem_copy.1 hv).2]; exact ht)
  exact ((mem_restL v).1 hl).2

theorem copy_cls_check : ∀ v ∈ rl, trip v ∈ eight → (v ∈ restL ∧ (fpat v ∈ Pc 1 ∨ fpat v ∈ Pc 2)) := by
  decide +kernel

/-- Each root of a copy of the sixteen is in class 1 or class 2. -/
theorem copy_cls_cover {t : Trip} (ht : t ∈ eight) : ∀ v ∈ Copy t, v ∈ Cls 1 ∨ v ∈ Cls 2 := by
  intro v hv
  obtain ⟨hr, h⟩ := mem_copy.1 hv
  obtain ⟨hl, h1 | h2⟩ := copy_cls_check v (Families.mem_rl.1 hr) (by rw [h]; exact ht)
  · exact Or.inl ⟨hl, h1⟩
  · exact Or.inr ⟨hl, h2⟩

theorem eight_check : ∀ v ∈ rl, (trip v ∈ eight ↔ (v ∈ restL ∧ (fpat v ∈ Pc 1 ∨ fpat v ∈ Pc 2))) := by
  decide +kernel

/-- **The eight copies together are exactly class 1 and class 2** (128 = 64 + 64). -/
theorem eight_union {v : V} (hv : IsRoot E8 v) : trip v ∈ eight ↔ (v ∈ Cls 1 ∨ v ∈ Cls 2) := by
  rw [eight_check v (Families.mem_rl.1 hv)]
  constructor
  · rintro ⟨hl, h | h⟩
    · exact Or.inl ⟨hl, h⟩
    · exact Or.inr ⟨hl, h⟩
  · rintro (⟨hl, h⟩ | ⟨hl, h⟩)
    · exact ⟨hl, Or.inl h⟩
    · exact ⟨hl, Or.inr h⟩

/-- Class 0 holds no copy of the sixteen: each of its roots lies in the 40-copy at triple 0 or in
a copy of 10. -/
theorem class0_no_sixteen :
    ∀ v ∈ restL, fpat v ∈ Pc 0 → (trip v = (0, 0, 0) ∨ cnt (trip v) = 10) ∧ cnt (trip v) ≠ 16 := by
  decide +kernel

/-- The eight rows: for each copy of the sixteen (in the order of `eight`), the one second-eight
pattern `bpat` held by its class-1 half and the one held by its class-2 half. DATA. -/
def rowTab : List (Trip × List ℤ × List ℤ) :=
  [((1, 0, 0), [0, 0, -1, 0], [0, 0, -1, 1]),
   ((-1, 0, 0), [0, 0, 1, 0], [0, 0, 1, -1]),
   ((1, 1, 0), [0, -1, 1, 0], [0, -1, 1, 1]),
   ((-1, -1, 0), [0, 1, -1, 0], [0, 1, -1, -1]),
   ((1, 1, 1), [-1, 1, 0, -1], [-1, 1, 0, 0]),
   ((-1, -1, -1), [1, -1, 0, 1], [1, -1, 0, 0]),
   ((-3, -2, -1), [1, 0, 0, -1], [1, 0, 0, 0]),
   ((3, 2, 1), [-1, 0, 0, 1], [-1, 0, 0, 0])]

theorem rowTab_trips : rowTab.map (·.1) = eight := by decide +kernel

/-- **(1) A copy is a row.** On a copy of the sixteen the class-1 roots all have the pattern
`p.2.1` and the class-2 roots all have `p.2.2` in the second eight; none is in class 0. -/
theorem row_check : ∀ v ∈ rl, ∀ p ∈ rowTab, trip v = p.1 →
    (fpat v ∈ Pc 1 → bpat v = p.2.1) ∧ (fpat v ∈ Pc 2 → bpat v = p.2.2) ∧ fpat v ∉ Pc 0 := by
  decide +kernel

/-- The eight copies use the eight different rows of class 1 and the eight different rows of
class 2. -/
theorem rows_distinct :
    ((rowTab.map (·.2.1)).Nodup ∧ ∀ q ∈ rowTab.map (·.2.1), q ∈ Qc 1) ∧
    ((rowTab.map (·.2.2)).Nodup ∧ ∀ q ∈ rowTab.map (·.2.2), q ∈ Qc 2) := by decide +kernel

/-- The half of a copy in class `c` runs through all eight first-eight patterns of the class. -/
theorem half_is_row : ∀ t ∈ eight, ∀ c ∈ [1, 2], ∀ f ∈ Pc c, ∃ v ∈ restL, trip v = t ∧ fpat v = f := by
  decide +kernel

/-! ## §2 What `Tm` does to the copies -/

/-- For each copy of the sixteen: the triple the class-1 half goes to, and the triple the class-2
half goes to, under `Tm`. DATA (the calculator), verified by `T_on_copies`. -/
def imgTab : List (Trip × Trip × Trip) :=
  [((1, 0, 0), (3, 2, 1), (2, 2, 1)),
   ((-1, 0, 0), (-3, -2, -1), (-2, -2, -1)),
   ((1, 1, 0), (-1, -1, -1), (-2, -1, -1)),
   ((-1, -1, 0), (1, 1, 1), (2, 1, 1)),
   ((1, 1, 1), (-1, -1, 0), (-2, -1, 0)),
   ((-1, -1, -1), (1, 1, 0), (2, 1, 0)),
   ((-3, -2, -1), (1, 0, 0), (0, 0, 0)),
   ((3, 2, 1), (-1, 0, 0), (0, 0, 0))]

theorem T_on_copies : ∀ v ∈ rl, ∀ p ∈ imgTab, trip v = p.1 →
    (fpat v ∈ Pc 1 → trip (Tm *ᵥ v) = p.2.1) ∧ (fpat v ∈ Pc 2 → trip (Tm *ᵥ v) = p.2.2) := by
  decide +kernel

theorem imgTab_shape :
    imgTab.map (·.1) = eight ∧
    ((imgTab.map (·.2.1)).Nodup ∧ ∀ s ∈ imgTab.map (·.2.1), s ∈ eight) ∧
    ∀ p ∈ imgTab, p.2.2 ∉ eight ∧ p.2.2 ≠ p.2.1 := by decide +kernel

/-- The permutation of the eight copies: the class-1 half of `t` goes onto the class-2 half of
`sig t`. -/
def sig (t : Trip) : Trip := ((imgTab.lookup t).map (·.1)).getD (0, 0, 0)

theorem sig_cycles : ∀ t ∈ eight,
    sig (sig (sig (sig t))) = t ∧ sig t ≠ t ∧ sig (sig (sig t)) ≠ t := by decide +kernel

/-- The roots of a copy, as a list. -/
def cp (t : Trip) : List V := rl.filter fun v => decide (trip v = t)

theorem mem_cp {t : Trip} {v : V} : v ∈ cp t ↔ v ∈ Copy t := by
  unfold cp
  rw [List.mem_filter, mem_copy, Families.mem_rl]
  simp

/-- `Tm` carries no copy of the sixteen onto one copy: two roots of the same copy go to different
copies. -/
theorem T_splits_eight : ∀ t ∈ eight,
    ∃ v ∈ cp t, ∃ w ∈ cp t, trip (Tm *ᵥ v) ≠ trip (Tm *ᵥ w) := by decide +kernel

/-- Every copy with more than one root is split by `Tm`: its roots go to at least two copies. -/
theorem T_splits_all : ∀ v ∈ rl, cnt (trip v) = 1 ∨
    ∃ w ∈ cp (trip v), trip (Tm *ᵥ w) ≠ trip (Tm *ᵥ v) := by decide +kernel

theorem singles_twelve : (rl.filter fun v => decide (cnt (trip v) = 1)).length = 12 := by
  decide +kernel

/-! ### No set made of copies is cycled in three -/

/-- Two copies are linked when some root of one and some root of the other have the same `Tm`-image
copy, or the same `Tm`^2-image copy. -/
def edgeB (s t : Trip) : Bool :=
  (cp s).any fun v => (cp t).any fun w =>
    (trip (Tm *ᵥ v) == trip (Tm *ᵥ w)) ||
      (trip (Tm *ᵥ (Tm *ᵥ v)) == trip (Tm *ᵥ (Tm *ᵥ w)))

def chainB : Trip → List Trip → Bool
  | _, [] => true
  | a, b :: l => edgeB a b && chainB b l

/-- Five walks (copy to linked copy), one for each connected piece; found by the calculator, DATA,
verified below. -/
def walks : List (Trip × List Trip) :=
  [((-4, -3, -2), [(-1, -1, -1), (-2, -1, -1), (0, -1, -1), (-2, -1, -1), (1, 1, 0), (0, 1, 0),
      (2, 1, 0), (0, 1, 0), (1, 1, 0), (4, 3, 1), (1, 1, 0), (-2, -1, -1), (-1, -1, -1),
      (-4, -3, -2)]),
   ((-4, -3, -1), [(-1, -1, 0), (-2, -1, 0), (0, -1, 0), (-2, -1, 0), (1, 1, 1), (0, 1, 1),
      (2, 1, 1), (0, 1, 1), (1, 1, 1), (4, 3, 2), (1, 1, 1), (-2, -1, 0), (-1, -1, 0),
      (-4, -3, -1)]),
   ((-4, -2, -1), [(-3, -2, -1), (-2, -2, -1), (1, 0, 0), (-1, 0, 0), (0, 0, 0), (3, 2, 1),
      (2, 2, 1), (4, 2, 1), (2, 2, 1), (3, 2, 1), (0, 0, 0), (-1, 0, 0), (1, 0, 0), (-2, -2, -1),
      (-3, -2, -1), (-4, -2, -1)]),
   ((0, 0, -1), []),
   ((0, 0, 1), [])]

theorem walks_chain : ∀ p ∈ walks, chainB p.1 p.2 = true := by decide +kernel

theorem walks_nonempty : ∀ p ∈ walks, ∀ t ∈ p.1 :: p.2, cp t ≠ [] := by decide +kernel

/-- Every root and its `Tm`-image lie in one and the same walk. -/
theorem walks_cover : ∀ v ∈ rl, ∃ p ∈ walks,
    trip v ∈ p.1 :: p.2 ∧ trip (Tm *ᵥ v) ∈ p.1 :: p.2 := by decide +kernel

theorem edgeB_sound {s t : Trip} (h : edgeB s t = true) :
    ∃ v ∈ cp s, ∃ w ∈ cp t, trip (Tm *ᵥ v) = trip (Tm *ᵥ w) ∨
      trip (Tm *ᵥ (Tm *ᵥ v)) = trip (Tm *ᵥ (Tm *ᵥ w)) := by
  simp only [edgeB, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨v, hv, w, hw, hh⟩ := h
  exact ⟨v, hv, w, hw, hh⟩

/-- A set `A` of roots is made of whole copies in three positions: `A`, `Tm`(A) and `Tm`(`Tm`(A))
each take all or none of the roots of a copy. Stated on `A` itself. -/
structure Closed (A : Set V) : Prop where
  p0 : ∀ v w, IsRoot E8 v → IsRoot E8 w → trip v = trip w → (v ∈ A ↔ w ∈ A)
  p1 : ∀ v w, IsRoot E8 v → IsRoot E8 w → trip (Tm *ᵥ v) = trip (Tm *ᵥ w) → (v ∈ A ↔ w ∈ A)
  p2 : ∀ v w, IsRoot E8 v → IsRoot E8 w →
    trip (Tm *ᵥ (Tm *ᵥ v)) = trip (Tm *ᵥ (Tm *ᵥ w)) → (v ∈ A ↔ w ∈ A)

/-- Two copies are alike for `A` when they are both in or both out. -/
def Same (A : Set V) (s t : Trip) : Prop := ∀ x ∈ Copy s, ∀ y ∈ Copy t, (x ∈ A ↔ y ∈ A)

theorem same_symm {A : Set V} {s t : Trip} (h : Same A s t) : Same A t s :=
  fun x hx y hy => (h y hy x hx).symm

theorem same_trans {A : Set V} {s t u : Trip} (hne : (Copy t).Nonempty) (h1 : Same A s t)
    (h2 : Same A t u) : Same A s u := by
  intro x hx y hy
  obtain ⟨m, hm⟩ := hne
  exact (h1 x hx m hm).trans (h2 m hm y hy)

theorem same_of_edge {A : Set V} (hA : Closed A) {s t : Trip} (h : edgeB s t = true) :
    Same A s t := by
  obtain ⟨v, hv, w, hw, hh⟩ := edgeB_sound h
  intro x hx y hy
  obtain ⟨hxr, hxt⟩ := mem_copy.1 hx
  obtain ⟨hyr, hyt⟩ := mem_copy.1 hy
  obtain ⟨hvr, hvt⟩ := mem_copy.1 (mem_cp.1 hv)
  obtain ⟨hwr, hwt⟩ := mem_copy.1 (mem_cp.1 hw)
  have e1 : x ∈ A ↔ v ∈ A := hA.p0 x v hxr hvr (hxt.trans hvt.symm)
  have e3 : w ∈ A ↔ y ∈ A := hA.p0 w y hwr hyr (hwt.trans hyt.symm)
  have e2 : v ∈ A ↔ w ∈ A := by
    rcases hh with h' | h'
    · exact hA.p1 v w hvr hwr h'
    · exact hA.p2 v w hvr hwr h'
  exact e1.trans (e2.trans e3)

theorem walk_same {A : Set V} (hA : Closed A) :
    ∀ (l : List Trip) (a : Trip), (Copy a).Nonempty → (∀ t ∈ l, (Copy t).Nonempty) →
      chainB a l = true → ∀ t ∈ l, Same A a t := by
  intro l
  induction l with
  | nil => intro a _ _ _ t ht; simp at ht
  | cons b l ih =>
    intro a ha hne hc t ht
    simp only [chainB, Bool.and_eq_true] at hc
    have hb : (Copy b).Nonempty := hne b (by simp)
    have hab := same_of_edge hA hc.1
    rcases List.mem_cons.1 ht with h | ht'
    · rw [h]; exact hab
    · exact same_trans hb hab (ih b hb (fun t ht => hne t (by simp [ht])) hc.2 t ht')

theorem walk_all {A : Set V} (hA : Closed A) (a : Trip) (l : List Trip)
    (hne : ∀ t ∈ a :: l, (Copy t).Nonempty) (hc : chainB a l = true) :
    ∀ s ∈ a :: l, ∀ t ∈ a :: l, Same A s t := by
  have h0 := walk_same hA l a (hne a (by simp)) (fun t ht => hne t (by simp [ht])) hc
  have h1 : ∀ t ∈ a :: l, Same A a t := by
    intro t ht
    rcases List.mem_cons.1 ht with h | ht'
    · rw [h]
      intro x hx y hy
      obtain ⟨hxr, hxt⟩ := mem_copy.1 hx
      obtain ⟨hyr, hyt⟩ := mem_copy.1 hy
      exact hA.p0 x y hxr hyr (hxt.trans hyt.symm)
    · exact h0 t ht'
  intro s hs t ht
  exact same_trans (hne a (by simp)) (same_symm (h1 s hs)) (h1 t ht)

theorem copy_nonempty {t : Trip} (h : cp t ≠ []) : (Copy t).Nonempty := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  exact ⟨x, mem_cp.1 hx⟩

/-- A set made of whole copies in three positions is kept by `Tm`, root by root. -/
theorem closed_T_inv {A : Set V} (hA : Closed A) {x : V} (hx : IsRoot E8 x) :
    x ∈ A ↔ Tm *ᵥ x ∈ A := by
  obtain ⟨p, hp, h1, h2⟩ := walks_cover x (Families.mem_rl.1 hx)
  have hne : ∀ t ∈ p.1 :: p.2, (Copy t).Nonempty := fun t ht =>
    copy_nonempty (walks_nonempty p hp t ht)
  exact walk_all hA p.1 p.2 hne (walks_chain p hp) _ h1 _ h2 x (mem_copy.2 ⟨hx, rfl⟩)
    (Tm *ᵥ x) (mem_copy.2 ⟨T_root hx, rfl⟩)

/-- The image of a set under `Tm`. -/
def Img (A : Set V) : Set V := (fun v => Tm *ᵥ v) '' A

theorem T_inj {x y : V} (h : Tm *ᵥ x = Tm *ᵥ y) : x = y :=
  calc x = Tm *ᵥ (Tm *ᵥ (Tm *ᵥ x)) := (T_cube x).symm
    _ = Tm *ᵥ (Tm *ᵥ (Tm *ᵥ y)) := by rw [h]
    _ = y := T_cube y

theorem mem_img {A : Set V} {v : V} : Tm *ᵥ v ∈ Img A ↔ v ∈ A := by
  constructor
  · rintro ⟨w, hw, h⟩
    have := T_inj h
    subst this
    exact hw
  · intro h
    exact ⟨v, h, rfl⟩

/-- **(2) No three-cycle of copies.** Let `A` be a set of roots such that `A`, `Tm`(A) and
`Tm`(`Tm`(A)) are each a union of whole copies (copies by the three upper ceilings, any of the 27
triples, any sizes). Then `Tm`(A) = A. -/
theorem no_three_cycle (A : Set V) (hA : A ⊆ {v | IsRoot E8 v})
    (h0 : ∀ v w, IsRoot E8 v → IsRoot E8 w → trip v = trip w → (v ∈ A ↔ w ∈ A))
    (h1 : ∀ v w, IsRoot E8 v → IsRoot E8 w → trip v = trip w → (v ∈ Img A ↔ w ∈ Img A))
    (h2 : ∀ v w, IsRoot E8 v → IsRoot E8 w → trip v = trip w →
      (v ∈ Img (Img A) ↔ w ∈ Img (Img A))) : Img A = A := by
  have hC : Closed A :=
    { p0 := h0
      p1 := fun v w hv hw h =>
        mem_img.symm.trans ((h1 _ _ (T_root hv) (T_root hw) h).trans mem_img)
      p2 := fun v w hv hw h =>
        (mem_img.symm.trans mem_img.symm).trans
          ((h2 _ _ (T_root (T_root hv)) (T_root (T_root hw)) h).trans (mem_img.trans mem_img)) }
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (closed_T_inv hC (hA hv)).1 hv
  · intro hx
    have h1' := (closed_T_inv hC (hA hx)).1 hx
    have h2' := (closed_T_inv hC (T_root (hA hx))).1 h1'
    exact ⟨Tm *ᵥ (Tm *ᵥ x), h2', T_cube x⟩

/-- So a nonempty set of roots made of copies in three positions is never carried to a disjoint
set: `Tm` cycles no three such sets. -/
theorem no_cycle (A : Set V) (hA : A ⊆ {v | IsRoot E8 v}) (hne : A.Nonempty)
    (h0 : ∀ v w, IsRoot E8 v → IsRoot E8 w → trip v = trip w → (v ∈ A ↔ w ∈ A))
    (h1 : ∀ v w, IsRoot E8 v → IsRoot E8 w → trip v = trip w → (v ∈ Img A ↔ w ∈ Img A))
    (h2 : ∀ v w, IsRoot E8 v → IsRoot E8 w → trip v = trip w →
      (v ∈ Img (Img A) ↔ w ∈ Img (Img A))) : ¬ Disjoint A (Img A) := by
  intro hd
  rw [no_three_cycle A hA h0 h1 h2] at hd
  have h' := Set.disjoint_iff_inter_eq_empty.1 hd
  rw [Set.inter_self] at h'
  exact hne.ne_empty h'

/-! ## §3 The charges along the two eights -/

/-- The first-eight part of `2 q3` (`q3 = 3Q` in thirds), on the patterns `[f0, f1, f2, f3]`. -/
def ef : List ℤ → ℤ
  | [a, b, c, d] => a - 2 * b - 4 * c + d
  | _ => 0

/-- The second-eight part (the same in the electric and the hypercharge). -/
def eb : List ℤ → ℤ
  | [a, b, c, d] => a + 2 * b + c + 2 * d
  | _ => 0

/-- The first-eight part of the hypercharge (reading A). -/
def hf : List ℤ → ℤ
  | [a, b, c, d] => -2 * a - 2 * b - 4 * c + d
  | _ => 0

/-- **(3) The split.** On every vector: `2 q3 = ef (fpat) + eb (bpat)`. -/
theorem charge_split (v : V) : 2 * Sixteen.q3 v = ef (fpat v) + eb (bpat v) := by
  simp only [Sixteen.q3, Physics.E8.Ground.ceiling, ef, eb, fpat, bpat, pairD, b0, b1, b2, b3]
  simp
  ring

theorem hyp_split (v : V) : Physics.Tick.ChargeAbove.hypAVec ⬝ᵥ v = hf (fpat v) + eb (bpat v) := by
  simp only [Physics.Tick.ChargeAbove.hypAVec, hf, eb, fpat, bpat, pairD, b0, b1, b2, b3]
  simp [dotProduct, Fin.sum_univ_succ]
  ring

theorem weak_split (v : V) : Physics.Tick.ChargeAbove.weakVec ⬝ᵥ v = (fpat v).headD 0 := by
  simp only [Physics.Tick.ChargeAbove.weakVec, fpat, pairD]
  simp [dotProduct, Fin.sum_univ_succ]
  ring

/-- The second-eight part on the eight patterns of each class. -/
theorem second_eight_values : ∀ c < 3, (Qc c).map eb =
    [[0, 0, 0, -2, 2, 0, 0, 0], [1, -1, -1, -1, 1, 1, 1, -1],
      [-1, 1, 1, 1, -1, -1, -1, 1]].getD c [] := by decide +kernel

/-- The first-eight part on the eight patterns of each class. -/
theorem first_eight_values : ∀ c < 3, (Pc c).map ef =
    [[0, -6, 2, -2, 2, -2, 6, 0], [-1, -5, 3, -3, 3, -3, 5, 1],
      [-3, -3, 5, -1, 1, -5, 3, 3]].getD c [] := by decide +kernel

/-- Classes 1 and 2 have the same eight values on the first eight, in another order. -/
theorem ef_classes_12 : ((Pc 1).map ef).Perm ((Pc 2).map ef) := by decide +kernel

/-- The weak charge on the first eight is the same list for each class; the second eight does not
enter it. -/
theorem weak_first : ∀ c < 3, (Pc c).map (fun l => l.headD 0) = [-1, -1, 0, 0, 0, 0, 1, 1] := by
  decide +kernel

/-- On the sixteen (`Up`, the copy at triple (1,0,0)): the class-1 roots sit at `eb = -1` and the
class-2 roots at `eb = +1`. -/
theorem up_rows_1 : ∀ v ∈ rl, v 5 = 1 → v 6 = 0 → v 7 = 0 →
    (fpat v ∈ Pc 1 → eb (bpat v) = -1) := by decide +kernel

theorem up_rows_2 : ∀ v ∈ rl, v 5 = 1 → v 6 = 0 → v 7 = 0 →
    (fpat v ∈ Pc 2 → eb (bpat v) = 1) := by decide +kernel

/-- The sixteen's charge table is one table of eight used twice: the class-2 half has the charges
`3Q` of the class-1 half, each raised by exactly 1. -/
theorem up_shift :
    ((restL.filter fun v => decide (v 5 = 1 ∧ v 6 = 0 ∧ v 7 = 0 ∧ fpat v ∈ Pc 2)).map
        Sixteen.q3).Perm
      ((restL.filter fun v => decide (v 5 = 1 ∧ v 6 = 0 ∧ v 7 = 0 ∧ fpat v ∈ Pc 1)).map
        fun v => Sixteen.q3 v + 1) := by decide +kernel

/-! ## What this says of three (a reading, not a theorem)

**Put in, the tower's own words.** The tower reads three generations as the three slabs 6, 7, 8
(`Families.generationSlab`: "E8 wheel at 2/9", runs 708, 709; status word: *our reading*), and its
family triangle as node 8 with the closing node (`Families.familyTriangle`; MAT-149, one of four
commuting triangles alike; status word: *reading*, "textbook 4A2" for the count).

**Reading.** The three alike classes of 64 are NOT three families in the sense "one copy of the
sixteen each": excluded as so worded, by `copy_split`, `eight_union` and `class0_no_sixteen`
(class 0 holds no copy of the sixteen, and each of the eight copies is half in class 1 and half in
class 2, never in one class), and `Tm` does not cycle copies (`T_splits_eight`, `no_three_cycle`).
What stays open: that the three classes are three families in another sense (the third class is
where the second half of each copy is turned to, `imgTab`; and the three 27s of `Families` are the
other three in E8); tried here: copies, the turn, the charges of `Sixteen` and `ChargeAbove`; not
tried: the representation content of a class (D4 x D4), the three 27s against the three classes, and
anything with gates (parked). A match of the count three with no mechanism so far: an open lead,
not a coincidence.
-/

end Physics.Particles.ThreeAndFamilies
