import Mathlib
import Physics.Matter.TheFrameUnderTheCharges
import Physics.Matter.ABodyGivesOffAFrame

/-!
# The sheddings of the roots (`TheSheddingsOfTheRoots`)

**Records:** CRY-1838
**Shows:**
- `sheddings_all_pairs`: among all `240 × 240` ordered pairs `(a, b)` of roots in `rl`,
- `oneLinkPairs.length = 608` (differing on exactly one link `j`),
- on every pair `(a, b)` of `rl` differing on one link `j` by `c ≠ 0`, `c = 4 ∨ c = -4`, and `massSq (frame4 a) - massSq (frame4 b) = 2 * c * (ownTime (frame4 a) - frame4 a j)`.
- `sheddings_timelike`: `144` ordered pairs go between two time-like frames (`0 < massSq`) with `massSq (frame4 b) < massSq (frame4 a)`, and `36` lie on each link `j : Fin 4`.
- `sheddings_to_space_like_step`: `64` ordered pairs go from `|ownTime (frame4 a)| = 6` (`massSq = 22`) to `|ownTime (frame4 b)| = 2` (`massSq = -2`), with `16` on each link (`32` with `T = 6 → 2` and `32` with `T = -6 → -2`).
**Does not show:**
- Which sheddings keep kind, charge, or colour (52 vs 92 of `run 1970`);
- Other orders of the nine reflections (`256` orders);
- Bodies of several roots; any rate or measurement.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.TheSheddingsOfTheRoots

open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8)
open Physics.Tick.TheSquareOfTheCopies (f08 f18 f28 f38)
open Physics.SpaceTime.TurningGenerationsTurnsLinks (frame4)
open Physics.Matter.ABodyGivesOffAFrame
  (onLink ownTime massSq a_body_gives_off_a_frame)
open Physics.Matter.TheFrameUnderTheCharges (shifted frame4_eq)

set_option maxHeartbeats 8000000

abbrev Fr4 := ℤ × ℤ × ℤ × ℤ
abbrev Key3 := ℤ × ℤ × ℤ

def vecToFr4 (v : Vec8) : Fr4 := (f08 v, f18 v, f28 v, f38 v)

def fr4ToFn (f : Fr4) : Fin 4 → ℤ
  | 0 => f.1
  | 1 => f.2.1
  | 2 => f.2.2.1
  | 3 => f.2.2.2

lemma fr4ToFn_vecToFr4 (v : Vec8) : fr4ToFn (vecToFr4 v) = frame4 v := by
  rw [frame4_eq]
  ext i
  fin_cases i <;> simp [fr4ToFn, vecToFr4, shifted]

def fr4OwnTime (f : Fr4) : ℤ := f.1 + f.2.1 + f.2.2.1 + f.2.2.2

def fr4MassSq (f : Fr4) : ℤ :=
  let t := fr4OwnTime f
  t * t - (f.1 * f.1 + f.2.1 * f.2.1 + f.2.2.1 * f.2.2.1 + f.2.2.2 * f.2.2.2)

lemma fr4OwnTime_eq (f : Fr4) : fr4OwnTime f = ownTime (fr4ToFn f) := by
  simp [fr4OwnTime, ownTime, fr4ToFn, Fin.sum_univ_four]

lemma fr4MassSq_eq (f : Fr4) : fr4MassSq f = massSq (fr4ToFn f) := by
  simp [fr4MassSq, fr4OwnTime, massSq, Physics.Matter.ABodyGivesOffAFrame.pair,
    fr4ToFn, Fin.sum_univ_four]

def fr4DiffAt (a b : Fr4) (j : Fin 4) : ℤ :=
  match j with
  | 0 => a.1 - b.1
  | 1 => a.2.1 - b.2.1
  | 2 => a.2.2.1 - b.2.2.1
  | 3 => a.2.2.2 - b.2.2.2

def dropCoord (j : Fin 4) (f : Fr4) : Key3 :=
  match j with
  | 0 => (f.2.1, f.2.2.1, f.2.2.2)
  | 1 => (f.1, f.2.2.1, f.2.2.2)
  | 2 => (f.1, f.2.1, f.2.2.2)
  | 3 => (f.1, f.2.1, f.2.2.1)

def fr4OnOneLink (a b : Fr4) (j : Fin 4) : Bool :=
  match j with
  | 0 => a.1 != b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1 && a.2.2.2 == b.2.2.2
  | 1 => a.1 == b.1 && a.2.1 != b.2.1 && a.2.2.1 == b.2.2.1 && a.2.2.2 == b.2.2.2
  | 2 => a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 != b.2.2.1 && a.2.2.2 == b.2.2.2
  | 3 => a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1 && a.2.2.2 != b.2.2.2

lemma fr4OnOneLink_dropCoord {a b : Fr4} {j : Fin 4} (h : fr4OnOneLink a b j = true) :
    dropCoord j a = dropCoord j b := by
  fin_cases j <;> simp only [fr4OnOneLink, dropCoord, Bool.and_eq_true, bne_iff_ne,
    beq_iff_eq, Prod.ext_iff] at h ⊢ <;> tauto

lemma fr4OnOneLink_disjoint {a b : Fr4} {j k : Fin 4} (hjk : j ≠ k)
    (hj : fr4OnOneLink a b j = true) : fr4OnOneLink a b k = false := by
  by_contra htf
  simp only [Bool.not_eq_false] at htf
  fin_cases j <;> fin_cases k <;>
    simp only [fr4OnOneLink, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hj htf <;>
    simp_all

def fr4OneLink (a b : Fr4) : Bool :=
  fr4OnOneLink a b 0 || fr4OnOneLink a b 1 || fr4OnOneLink a b 2 || fr4OnOneLink a b 3

private lemma fr4OneLink_of_onLink {a b : Fr4} :
    ∀ j : Fin 4, fr4OnOneLink a b j = true → fr4OneLink a b = true
  | 0, h => by simp [fr4OneLink, h]
  | 1, h => by simp [fr4OneLink, h]
  | 2, h => by simp [fr4OneLink, h]
  | 3, h => by simp [fr4OneLink, h]

private lemma forall_fin4 (P : Fin 4 → Prop) : (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i => by fin_cases i <;> assumption⟩

lemma fr4OnOneLink_iff (a b : Fr4) (j : Fin 4) :
    fr4OnOneLink a b j = true ↔
      (fr4DiffAt a b j ≠ 0 ∧ ∀ i, fr4ToFn a i = fr4ToFn b i + onLink (fr4DiffAt a b j) j i) := by
  rw [forall_fin4]
  fin_cases j <;> dsimp only <;>
    simp [fr4OnOneLink, fr4DiffAt, fr4ToFn, onLink] <;>
    constructor <;> intro H <;> omega

lemma fr4OneLink_iff (a b : Fr4) :
    fr4OneLink a b = true ↔
      ∃ j c, c ≠ 0 ∧ ∀ i, fr4ToFn a i = fr4ToFn b i + onLink c j i := by
  constructor
  · intro h
    simp only [fr4OneLink, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact ⟨0, fr4DiffAt a b 0, (fr4OnOneLink_iff a b 0).1 h⟩
    · exact ⟨1, fr4DiffAt a b 1, (fr4OnOneLink_iff a b 1).1 h⟩
    · exact ⟨2, fr4DiffAt a b 2, (fr4OnOneLink_iff a b 2).1 h⟩
    · exact ⟨3, fr4DiffAt a b 3, (fr4OnOneLink_iff a b 3).1 h⟩
  · rintro ⟨j, c, hc, h⟩
    have hc_eq : c = fr4DiffAt a b j := by
      have hi := h j
      fin_cases j <;> simp [fr4ToFn, onLink, fr4DiffAt] at hi ⊢ <;> omega
    subst hc_eq
    exact fr4OneLink_of_onLink j ((fr4OnOneLink_iff a b j).2 ⟨hc, h⟩)

def insertKey (j : Fin 4) (x : Fr4) : List (List Fr4) → List (List Fr4)
  | [] => [[x]]
  | B :: bs =>
    if dropCoord j x == dropCoord j B.head! then
      (x :: B) :: bs
    else
      B :: insertKey j x bs

private lemma insertKey_flatten_perm (j : Fin 4) (x : Fr4) (bs : List (List Fr4)) :
    (insertKey j x bs).flatten.Perm (x :: bs.flatten) := by
  induction bs with
  | nil => simp [insertKey]
  | cons B bs ih =>
    unfold insertKey
    by_cases h : (dropCoord j x == dropCoord j B.head!) = true
    · simp [h]
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.flatten_cons]
      exact (List.Perm.append_left B ih).trans List.perm_middle

private lemma insertKey_all_key (j : Fin 4) (x : Fr4) (bs : List (List Fr4))
    (hkeys : ∀ B ∈ bs, B.all (fun y => dropCoord j y == dropCoord j B.head!) = true) :
    ∀ B ∈ insertKey j x bs, B.all (fun y => dropCoord j y == dropCoord j B.head!) = true := by
  induction bs with
  | nil => intro B hB; simp [insertKey] at hB; rw [hB]; simp
  | cons B₀ bs ih =>
    unfold insertKey
    intro B hB
    by_cases h : (dropCoord j x == dropCoord j B₀.head!) = true
    · simp only [h, ↓reduceIte, List.mem_cons] at hB
      rcases hB with hEq | hB
      · subst hEq
        have h0 := hkeys B₀ (by simp)
        simp only [List.head!_cons, List.all_cons, beq_self_eq_true, Bool.true_and,
          List.all_eq_true] at h0 ⊢
        intro y hy
        exact beq_iff_eq.2 ((beq_iff_eq.1 (h0 y hy)).trans (beq_iff_eq.1 h).symm)
      · exact hkeys B (by simp [hB])
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hB
      rcases hB with hEq | hB
      · subst hEq; exact hkeys B (by simp)
      · exact ih (fun B' h' => hkeys B' (by simp [h'])) B hB

private lemma mem_insertKey_head (j : Fin 4) (x : Fr4) (bs : List (List Fr4)) (k : Key3)
    (hk : k ∈ (insertKey j x bs).map fun B => dropCoord j B.head!) :
    k = dropCoord j x ∨ k ∈ bs.map fun B => dropCoord j B.head! := by
  induction bs with
  | nil => simp [insertKey] at hk; exact Or.inl hk
  | cons B₀ bs ih =>
    unfold insertKey at hk
    by_cases h : (dropCoord j x == dropCoord j B₀.head!) = true
    · simp only [h, ↓reduceIte, List.map_cons, List.mem_cons, List.head!_cons] at hk
      rcases hk with rfl | hk
      · exact Or.inl rfl
      · exact Or.inr (by simp [hk])
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact Or.inr (by simp)
      · rcases ih hk with rfl | hk2
        · exact Or.inl rfl
        · exact Or.inr (by simp [hk2])

private lemma insertKey_nodup (j : Fin 4) (x : Fr4) (bs : List (List Fr4))
    (hnd : (bs.map fun B => dropCoord j B.head!).Nodup) :
    ((insertKey j x bs).map fun B => dropCoord j B.head!).Nodup := by
  induction bs with
  | nil => simp [insertKey]
  | cons B₀ bs ih =>
    unfold insertKey
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases h : (dropCoord j x == dropCoord j B₀.head!) = true
    · simp only [h, ↓reduceIte, List.map_cons, List.head!_cons, List.nodup_cons]
      rw [beq_iff_eq.1 h]
      exact hnd
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rcases mem_insertKey_head j x bs _ hmem with heq | hmem2
      · exact (beq_iff_eq.not.1 (Bool.eq_false_iff.1 h)) heq.symm
      · exact hnd.1 hmem2

def rlFr : List Fr4 := rl.map vecToFr4
def allPairsFr : List (Fr4 × Fr4) := rlFr.flatMap fun a => rlFr.map fun b => (a, b)
def oneLinkPairs : List (Fr4 × Fr4) := allPairsFr.filter fun p => fr4OneLink p.1 p.2

def bucketsOf (j : Fin 4) : List (List Fr4) :=
  rlFr.foldr (insertKey j) []

private lemma countP_perm_pairs {L₁ L₂ : List Fr4} (hp : L₁.Perm L₂) (P : Fr4 × Fr4 → Bool) :
    (L₁.flatMap fun a => L₁.map fun b => (a, b)).countP P =
    (L₂.flatMap fun a => L₂.map fun b => (a, b)).countP P := by
  have hmap : ∀ (A B : List Fr4),
      (A.flatMap fun a => B.map fun b => (a, b)).countP P =
      (A.map fun a => B.countP (fun b => P (a, b))).sum := by
    intro A B
    induction A with
    | nil => simp
    | cons a A ih => simp [List.flatMap_cons, List.countP_append, List.countP_map, ih]; rfl
  rw [hmap L₁ L₁, hmap L₂ L₂]
  have hp2 : ∀ a : Fr4, L₁.countP (fun b => P (a, b)) = L₂.countP (fun b => P (a, b)) :=
    fun a => hp.countP_eq _
  simp_rw [hp2]
  exact (hp.map _).sum_eq

private lemma countP_flatMap_append (A B C : List Fr4) (P : Fr4 × Fr4 → Bool) :
    (A.flatMap fun a => (B ++ C).map fun b => (a, b)).countP P =
    (A.flatMap fun a => B.map fun b => (a, b)).countP P +
    (A.flatMap fun a => C.map fun b => (a, b)).countP P := by
  induction A with
  | nil => simp
  | cons x A ih =>
    have hmap : (B ++ C).map (fun b => (x, b)) = B.map (fun b => (x, b)) ++ C.map (fun b => (x, b)) :=
      List.map_append
    rw [List.flatMap_cons, hmap, List.countP_append, List.flatMap_cons, List.flatMap_cons,
      List.countP_append, List.countP_append, List.countP_append, ih]
    omega

private lemma buckets_valid (j : Fin 4) :
    rlFr.Perm (bucketsOf j).flatten ∧
    (∀ B ∈ bucketsOf j, B.all (fun x => dropCoord j x == dropCoord j B.head!) = true) ∧
    ((bucketsOf j).map fun B => dropCoord j B.head!).Nodup := by
  suffices h : ∀ L : List Fr4,
      L.Perm (L.foldr (insertKey j) []).flatten ∧
      (∀ B ∈ L.foldr (insertKey j) [], B.all (fun x => dropCoord j x == dropCoord j B.head!) = true) ∧
      ((L.foldr (insertKey j) []).map fun B => dropCoord j B.head!).Nodup from h rlFr
  intro L
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    refine ⟨?_, insertKey_all_key j x _ ih.2.1, insertKey_nodup j x _ ih.2.2⟩
    exact ((insertKey_flatten_perm j x _).trans (List.Perm.cons x ih.1.symm)).symm

private lemma countP_buckets_eq {j : Fin 4} {bs : List (List Fr4)} {Q : Fr4 × Fr4 → Bool}
    (hkeys : ∀ B ∈ bs, B.all (fun x => dropCoord j x == dropCoord j B.head!) = true)
    (hnodup : (bs.map fun B => dropCoord j B.head!).Nodup) :
    ((bs.flatten.flatMap fun a => bs.flatten.map fun b => (a, b)).countP
      fun p => fr4OnOneLink p.1 p.2 j && Q p) =
    (bs.map fun B => (B.flatMap fun a => B.map fun b => (a, b)).countP
      fun p => fr4OnOneLink p.1 p.2 j && Q p).sum := by
  induction bs with
  | nil => simp
  | cons B bs ih =>
    simp only [List.flatten_cons, List.flatMap_append, List.sum_cons,
      List.map_cons, List.nodup_cons] at hnodup ⊢
    have hB : B.all (fun x => dropCoord j x == dropCoord j B.head!) = true := hkeys B (by simp)
    have hbs : ∀ B' ∈ bs, B'.all (fun x => dropCoord j x == dropCoord j B'.head!) = true :=
      fun B' h => hkeys B' (by simp [h])
    have hdisj : ∀ a ∈ B, ∀ b ∈ bs.flatten, fr4OnOneLink a b j = false ∧ fr4OnOneLink b a j = false := by
      intro a ha b hb
      rw [List.mem_flatten] at hb
      obtain ⟨B', hB'mem, hb'⟩ := hb
      have ha_k : dropCoord j a = dropCoord j B.head! := beq_iff_eq.1 (List.all_eq_true.1 hB a ha)
      have hb_k : dropCoord j b = dropCoord j B'.head! := beq_iff_eq.1 (List.all_eq_true.1 (hbs B' hB'mem) b hb')
      have hne : dropCoord j a ≠ dropCoord j b := by
        rw [ha_k, hb_k]
        intro heq
        apply hnodup.1
        rw [heq]
        exact List.mem_map.2 ⟨B', hB'mem, rfl⟩
      constructor
      · by_contra htf; simp only [Bool.not_eq_false] at htf
        exact hne (fr4OnOneLink_dropCoord htf)
      · by_contra htf; simp only [Bool.not_eq_false] at htf
        exact hne (fr4OnOneLink_dropCoord htf).symm
    have hcross1 : ((B.flatMap fun a => bs.flatten.map fun b => (a, b)).countP
        fun p => fr4OnOneLink p.1 p.2 j && Q p) = 0 := by
      rw [List.countP_eq_zero]
      intro p hp
      rw [List.mem_flatMap] at hp; obtain ⟨a, ha, hp⟩ := hp
      rw [List.mem_map] at hp; obtain ⟨b, hb, rfl⟩ := hp
      simp [(hdisj a ha b hb).1]
    have hcross2 : ((bs.flatten.flatMap fun a => B.map fun b => (a, b)).countP
        fun p => fr4OnOneLink p.1 p.2 j && Q p) = 0 := by
      rw [List.countP_eq_zero]
      intro p hp
      rw [List.mem_flatMap] at hp; obtain ⟨a, ha, hp⟩ := hp
      rw [List.mem_map] at hp; obtain ⟨b, hb, rfl⟩ := hp
      simp [(hdisj b hb a ha).2]
    rw [List.countP_append, countP_flatMap_append B B bs.flatten,
      countP_flatMap_append bs.flatten B bs.flatten, hcross1, hcross2, add_zero, zero_add,
      ih hbs hnodup.2]

private lemma countP_onLink_buckets (j : Fin 4) (Q : Fr4 × Fr4 → Bool) :
    (allPairsFr.countP fun p => fr4OnOneLink p.1 p.2 j && Q p) =
    ((bucketsOf j).map fun B => (B.flatMap fun a => B.map fun b => (a, b)).countP
      fun p => fr4OnOneLink p.1 p.2 j && Q p).sum := by
  have hv := buckets_valid j
  have hp := countP_perm_pairs hv.1 (fun p => fr4OnOneLink p.1 p.2 j && Q p)
  unfold allPairsFr
  rw [hp]
  exact countP_buckets_eq hv.2.1 hv.2.2

private lemma countP_oneLink_eq_sum (Q : Fr4 × Fr4 → Bool) :
    (allPairsFr.countP fun p => fr4OneLink p.1 p.2 && Q p) =
    ∑ j : Fin 4, (allPairsFr.countP fun p => fr4OnOneLink p.1 p.2 j && Q p) := by
  rw [Fin.sum_univ_four]
  induction allPairsFr with
  | nil => simp
  | cons p L ih =>
    simp only [List.countP_cons, ih]
    have hdisj : ∀ j k : Fin 4, j ≠ k → fr4OnOneLink p.1 p.2 j = true → fr4OnOneLink p.1 p.2 k = false :=
      fun j k hjk hj => fr4OnOneLink_disjoint hjk hj
    by_cases hq : Q p = true
    · by_cases h0 : fr4OnOneLink p.1 p.2 0 = true
      · have h1 := hdisj 0 1 (by decide) h0
        have h2 := hdisj 0 2 (by decide) h0
        have h3 := hdisj 0 3 (by decide) h0
        simp [fr4OneLink, h0, h1, h2, h3, hq]; omega
      · by_cases h1 : fr4OnOneLink p.1 p.2 1 = true
        · have h2 := hdisj 1 2 (by decide) h1
          have h3 := hdisj 1 3 (by decide) h1
          simp [fr4OneLink, h0, h1, h2, h3, hq]; omega
        · by_cases h2 : fr4OnOneLink p.1 p.2 2 = true
          · have h3 := hdisj 2 3 (by decide) h2
            simp [fr4OneLink, h0, h1, h2, h3, hq]; omega
          · by_cases h3 : fr4OnOneLink p.1 p.2 3 = true
            · simp [fr4OneLink, h0, h1, h2, h3, hq]; omega
            · simp [fr4OneLink, h0, h1, h2, h3, hq]
    · simp [hq]

private lemma oneLink_counts_fast :
    (∑ j : Fin 4, ((bucketsOf j).map fun B =>
      (B.flatMap fun a => B.map fun b => (a, b)).countP
        fun p => fr4OnOneLink p.1 p.2 j && true).sum) = 608 ∧
    (∀ j : Fin 4, ((bucketsOf j).map fun B =>
      (B.flatMap fun a => B.map fun b => (a, b)).countP
        fun p => fr4OnOneLink p.1 p.2 j &&
          decide (0 < fr4MassSq p.1 && 0 < fr4MassSq p.2 && fr4MassSq p.2 < fr4MassSq p.1)).sum = 36) ∧
    (∀ j : Fin 4, ((bucketsOf j).map fun B =>
      (B.flatMap fun a => B.map fun b => (a, b)).countP
        fun p => fr4OnOneLink p.1 p.2 j &&
          decide ((fr4OwnTime p.1 = 6 ∨ fr4OwnTime p.1 = -6) ∧
                  (fr4OwnTime p.2 = 2 ∨ fr4OwnTime p.2 = -2))).sum = 16) ∧
    (∑ j : Fin 4, ((bucketsOf j).map fun B =>
      (B.flatMap fun a => B.map fun b => (a, b)).countP
        fun p => fr4OnOneLink p.1 p.2 j &&
          decide (fr4OwnTime p.1 = 6 ∧ fr4OwnTime p.2 = 2)).sum) = 32 ∧
    (∑ j : Fin 4, ((bucketsOf j).map fun B =>
      (B.flatMap fun a => B.map fun b => (a, b)).countP
        fun p => fr4OnOneLink p.1 p.2 j &&
          decide (fr4OwnTime p.1 = -6 ∧ fr4OwnTime p.2 = -2)).sum) = 32 ∧
    (∀ j : Fin 4, ((bucketsOf j).all fun B => B.all fun a => B.all fun b =>
      !fr4OnOneLink a b j || decide (fr4DiffAt a b j = 4 ∨ fr4DiffAt a b j = -4)) = true) := by
  refine ⟨by decide +kernel, fun j => by fin_cases j <;> decide +kernel,
    fun j => by fin_cases j <;> decide +kernel,
    by decide +kernel, by decide +kernel, fun j => by fin_cases j <;> decide +kernel⟩

/-- **1. All one-link pairs (`608` pairs, always `c = ±4`):** -/
theorem sheddings_all_pairs :
    oneLinkPairs.length = 608 ∧
    (∀ a ∈ rl, ∀ b ∈ rl, ∀ j : Fin 4, ∀ c : ℤ, c ≠ 0 →
      (∀ i, frame4 a i = frame4 b i + onLink c j i) →
      (c = 4 ∨ c = -4) ∧
      massSq (frame4 a) - massSq (frame4 b) =
        2 * c * (ownTime (frame4 a) - frame4 a j)) := by
  refine ⟨?_, ?_⟩
  · rw [oneLinkPairs, ← List.countP_eq_length_filter]
    have h := countP_oneLink_eq_sum (fun _ => true)
    simp only [Bool.and_true] at h
    rw [h]
    have h2 : ∀ j : Fin 4,
        (allPairsFr.countP fun p => fr4OnOneLink p.1 p.2 j) =
        ((bucketsOf j).map fun B => (B.flatMap fun a => B.map fun b => (a, b)).countP
          fun p => fr4OnOneLink p.1 p.2 j && true).sum := fun j => by
      simpa [Bool.and_true] using countP_onLink_buckets j (fun _ => true)
    simp_rw [h2]
    exact oneLink_counts_fast.1
  · intro a ha b hb j c hc hstep
    have hfn : ∀ i, fr4ToFn (vecToFr4 a) i = fr4ToFn (vecToFr4 b) i + onLink c j i := by
      simpa [fr4ToFn_vecToFr4] using hstep
    have hc_eq : c = fr4DiffAt (vecToFr4 a) (vecToFr4 b) j := by
      have hi := hfn j
      fin_cases j <;> simp [fr4ToFn, onLink, fr4DiffAt] at hi ⊢ <;> omega
    have hon : fr4OnOneLink (vecToFr4 a) (vecToFr4 b) j = true :=
      (fr4OnOneLink_iff _ _ j).2 ⟨hc_eq ▸ hc, hc_eq ▸ hfn⟩
    have ha_tab : vecToFr4 a ∈ (bucketsOf j).flatten :=
      (buckets_valid j).1.mem_iff.1 (List.mem_map.2 ⟨a, ha, rfl⟩)
    have hb_tab : vecToFr4 b ∈ (bucketsOf j).flatten :=
      (buckets_valid j).1.mem_iff.1 (List.mem_map.2 ⟨b, hb, rfl⟩)
    rw [List.mem_flatten] at ha_tab hb_tab
    obtain ⟨Ba, hBa, haBa⟩ := ha_tab
    obtain ⟨Bb, hBb, hbBb⟩ := hb_tab
    have hdrop : dropCoord j (vecToFr4 a) = dropCoord j (vecToFr4 b) := fr4OnOneLink_dropCoord hon
    have hka : dropCoord j (vecToFr4 a) = dropCoord j Ba.head! :=
      beq_iff_eq.1 (List.all_eq_true.1 ((buckets_valid j).2.1 Ba hBa) _ haBa)
    have hkb : dropCoord j (vecToFr4 b) = dropCoord j Bb.head! :=
      beq_iff_eq.1 (List.all_eq_true.1 ((buckets_valid j).2.1 Bb hBb) _ hbBb)
    have hB_eq : Ba = Bb := by
      have hhd : dropCoord j Ba.head! = dropCoord j Bb.head! := by rw [← hka, ← hkb, hdrop]
      have hnd := (buckets_valid j).2.2
      clear hka hkb hdrop haBa hbBb hon hc_eq hfn hstep ha hb a b c hc
      revert hBa hBb hnd
      generalize bucketsOf j = L
      intro hBa hBb hnd
      induction L with
      | nil => simp at hBa
      | cons B bs ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [List.mem_cons] at hBa hBb
        rcases hBa with rfl | hBa <;> rcases hBb with rfl | hBb
        · rfl
        · exact False.elim (hnd.1 (hhd ▸ List.mem_map.2 ⟨Bb, hBb, rfl⟩))
        · exact False.elim (hnd.1 (hhd.symm ▸ List.mem_map.2 ⟨Ba, hBa, rfl⟩))
        · exact ih hBa hBb hnd.2
    subst hB_eq
    have hchk := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1
      (oneLink_counts_fast.2.2.2.2.2 j) Ba hBa) _ haBa) _ hbBb
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
    have hpm : c = 4 ∨ c = -4 := by
      rw [hc_eq]
      exact hchk.resolve_left (by simp [hon])
    exact ⟨hpm, (a_body_gives_off_a_frame (frame4 a) (frame4 b) c j hstep).1⟩

/-- **2. Time-like sheddings (`144`, `36` per link).** -/
theorem sheddings_timelike :
    (oneLinkPairs.countP fun p =>
      decide (0 < fr4MassSq p.1 && 0 < fr4MassSq p.2 && fr4MassSq p.2 < fr4MassSq p.1)) = 144 ∧
    (∀ j : Fin 4,
      (oneLinkPairs.countP fun p =>
        decide (0 < fr4MassSq p.1 && 0 < fr4MassSq p.2 && fr4MassSq p.2 < fr4MassSq p.1) &&
        fr4OnOneLink p.1 p.2 j) = 36) := by
  have hlink : ∀ j : Fin 4,
      (oneLinkPairs.countP fun p =>
        decide (0 < fr4MassSq p.1 && 0 < fr4MassSq p.2 && fr4MassSq p.2 < fr4MassSq p.1) &&
        fr4OnOneLink p.1 p.2 j) = 36 := by
    intro j
    rw [oneLinkPairs, List.countP_filter]
    have hcomm : (fun p : Fr4 × Fr4 =>
        (decide (0 < fr4MassSq p.1 && 0 < fr4MassSq p.2 && fr4MassSq p.2 < fr4MassSq p.1) &&
          fr4OnOneLink p.1 p.2 j) && fr4OneLink p.1 p.2) =
        (fun p : Fr4 × Fr4 =>
          fr4OnOneLink p.1 p.2 j &&
            decide (0 < fr4MassSq p.1 && 0 < fr4MassSq p.2 && fr4MassSq p.2 < fr4MassSq p.1)) := by
      funext p
      by_cases hj : fr4OnOneLink p.1 p.2 j = true
      · have h1 : fr4OneLink p.1 p.2 = true := fr4OneLink_of_onLink j hj
        simp [hj, h1]
      · simp [hj]
    rw [hcomm, countP_onLink_buckets]
    exact oneLink_counts_fast.2.1 j
  refine ⟨?_, hlink⟩
  rw [oneLinkPairs, List.countP_filter]
  have hcomm : (fun p : Fr4 × Fr4 =>
      decide (0 < fr4MassSq p.1 && 0 < fr4MassSq p.2 && fr4MassSq p.2 < fr4MassSq p.1) &&
      fr4OneLink p.1 p.2) =
      (fun p : Fr4 × Fr4 =>
        fr4OneLink p.1 p.2 &&
        decide (0 < fr4MassSq p.1 && 0 < fr4MassSq p.2 && fr4MassSq p.2 < fr4MassSq p.1)) := by
    funext p; exact Bool.and_comm _ _
  rw [hcomm, countP_oneLink_eq_sum]
  simp_rw [countP_onLink_buckets, oneLink_counts_fast.2.1]
  decide

/-- **3. Sheddings from `|T| = 6` (`m² = 22`) to the space-like step `|T| = 2` (`m² = -2`): `64` (`16` per link).** -/
theorem sheddings_to_space_like_step :
    (oneLinkPairs.countP fun p =>
      decide ((fr4OwnTime p.1 = 6 ∨ fr4OwnTime p.1 = -6) ∧
              (fr4OwnTime p.2 = 2 ∨ fr4OwnTime p.2 = -2))) = 64 ∧
    (∀ j : Fin 4,
      (oneLinkPairs.countP fun p =>
        decide ((fr4OwnTime p.1 = 6 ∨ fr4OwnTime p.1 = -6) ∧
                (fr4OwnTime p.2 = 2 ∨ fr4OwnTime p.2 = -2)) &&
        fr4OnOneLink p.1 p.2 j) = 16) ∧
    (oneLinkPairs.countP fun p =>
      decide (fr4OwnTime p.1 = 6 ∧ fr4OwnTime p.2 = 2)) = 32 ∧
    (oneLinkPairs.countP fun p =>
      decide (fr4OwnTime p.1 = -6 ∧ fr4OwnTime p.2 = -2)) = 32 := by
  have hlink : ∀ j : Fin 4,
      (oneLinkPairs.countP fun p =>
        decide ((fr4OwnTime p.1 = 6 ∨ fr4OwnTime p.1 = -6) ∧
                (fr4OwnTime p.2 = 2 ∨ fr4OwnTime p.2 = -2)) &&
        fr4OnOneLink p.1 p.2 j) = 16 := by
    intro j
    rw [oneLinkPairs, List.countP_filter]
    have hcomm : (fun p : Fr4 × Fr4 =>
        (decide ((fr4OwnTime p.1 = 6 ∨ fr4OwnTime p.1 = -6) ∧
                 (fr4OwnTime p.2 = 2 ∨ fr4OwnTime p.2 = -2)) &&
          fr4OnOneLink p.1 p.2 j) && fr4OneLink p.1 p.2) =
        (fun p : Fr4 × Fr4 =>
          fr4OnOneLink p.1 p.2 j &&
            decide ((fr4OwnTime p.1 = 6 ∨ fr4OwnTime p.1 = -6) ∧
                    (fr4OwnTime p.2 = 2 ∨ fr4OwnTime p.2 = -2))) := by
      funext p
      by_cases hj : fr4OnOneLink p.1 p.2 j = true
      · have h1 : fr4OneLink p.1 p.2 = true := fr4OneLink_of_onLink j hj
        simp [hj, h1]
      · simp [hj]
    rw [hcomm, countP_onLink_buckets]
    exact oneLink_counts_fast.2.2.1 j
  refine ⟨?_, hlink, ?_, ?_⟩
  · rw [oneLinkPairs, List.countP_filter]
    have hcomm : (fun p : Fr4 × Fr4 =>
        decide ((fr4OwnTime p.1 = 6 ∨ fr4OwnTime p.1 = -6) ∧
                (fr4OwnTime p.2 = 2 ∨ fr4OwnTime p.2 = -2)) && fr4OneLink p.1 p.2) =
        (fun p : Fr4 × Fr4 =>
          fr4OneLink p.1 p.2 &&
          decide ((fr4OwnTime p.1 = 6 ∨ fr4OwnTime p.1 = -6) ∧
                  (fr4OwnTime p.2 = 2 ∨ fr4OwnTime p.2 = -2))) := by
      funext p; exact Bool.and_comm _ _
    rw [hcomm, countP_oneLink_eq_sum]
    simp_rw [countP_onLink_buckets, oneLink_counts_fast.2.2.1]
    decide
  · rw [oneLinkPairs, List.countP_filter]
    have hcomm : (fun p : Fr4 × Fr4 =>
        decide (fr4OwnTime p.1 = 6 ∧ fr4OwnTime p.2 = 2) && fr4OneLink p.1 p.2) =
        (fun p : Fr4 × Fr4 =>
          fr4OneLink p.1 p.2 && decide (fr4OwnTime p.1 = 6 ∧ fr4OwnTime p.2 = 2)) := by
      funext p; exact Bool.and_comm _ _
    rw [hcomm, countP_oneLink_eq_sum]
    simp_rw [countP_onLink_buckets]
    exact oneLink_counts_fast.2.2.2.1
  · rw [oneLinkPairs, List.countP_filter]
    have hcomm : (fun p : Fr4 × Fr4 =>
        decide (fr4OwnTime p.1 = -6 ∧ fr4OwnTime p.2 = -2) && fr4OneLink p.1 p.2) =
        (fun p : Fr4 × Fr4 =>
          fr4OneLink p.1 p.2 && decide (fr4OwnTime p.1 = -6 ∧ fr4OwnTime p.2 = -2)) := by
      funext p; exact Bool.and_comm _ _
    rw [hcomm, countP_oneLink_eq_sum]
    simp_rw [countP_onLink_buckets]
    exact oneLink_counts_fast.2.2.2.2.1

/-- **Witness 1 (time-like shedding).** -/
theorem witness_timelike_shedding :
    let a : Vec8 := ![-2, -3, -4, -6, -5, -3, -2, -1]
    let b : Vec8 := ![1, 0, 1, 1, 1, 1, 0, 0]
    a ∈ rl ∧ b ∈ rl ∧
    (∀ i, frame4 a i = frame4 b i + onLink (-4) 0 i) ∧
    0 < massSq (frame4 a) ∧ 0 < massSq (frame4 b) ∧ massSq (frame4 b) < massSq (frame4 a) := by
  dsimp only
  have hm : (![-2,-3,-4,-6,-5,-3,-2,-1] : Vec8) ∈ rl ∧ (![1,0,1,1,1,1,0,0] : Vec8) ∈ rl := by
    decide +kernel
  have hf : fr4ToFn (vecToFr4 ![-2,-3,-4,-6,-5,-3,-2,-1]) =
      fun i => fr4ToFn (vecToFr4 ![1,0,1,1,1,1,0,0]) i + onLink (-4) 0 i := by
    ext i; fin_cases i <;> decide
  have hmA : fr4MassSq (vecToFr4 ![-2,-3,-4,-6,-5,-3,-2,-1]) = 70 := by decide
  have hmB : fr4MassSq (vecToFr4 ![1,0,1,1,1,1,0,0]) = 22 := by decide
  rw [fr4ToFn_vecToFr4, fr4ToFn_vecToFr4] at hf
  rw [fr4MassSq_eq, fr4ToFn_vecToFr4] at hmA hmB
  refine ⟨hm.1, hm.2, fun i => congrFun hf i, by omega, by omega, by omega⟩

/-- **Witness 2 (shedding to the space-like step `T = 2, m² = -2`).** -/
theorem witness_space_like_shedding :
    let a : Vec8 := ![-1, -2, -3, -4, -4, -3, -2, -1]
    let b : Vec8 := ![0, 0, 1, 1, 1, 1, 1, 1]
    a ∈ rl ∧ b ∈ rl ∧
    (∀ i, frame4 a i = frame4 b i + onLink 4 3 i) ∧
    ownTime (frame4 a) = 6 ∧ ownTime (frame4 b) = 2 ∧
    massSq (frame4 a) = 22 ∧ massSq (frame4 b) = -2 := by
  dsimp only
  have hm : (![-1,-2,-3,-4,-4,-3,-2,-1] : Vec8) ∈ rl ∧ (![0,0,1,1,1,1,1,1] : Vec8) ∈ rl := by
    decide +kernel
  have hf : fr4ToFn (vecToFr4 ![-1,-2,-3,-4,-4,-3,-2,-1]) =
      fun i => fr4ToFn (vecToFr4 ![0,0,1,1,1,1,1,1]) i + onLink 4 3 i := by
    ext i; fin_cases i <;> decide
  have htA : fr4OwnTime (vecToFr4 ![-1,-2,-3,-4,-4,-3,-2,-1]) = 6 := by decide
  have htB : fr4OwnTime (vecToFr4 ![0,0,1,1,1,1,1,1]) = 2 := by decide
  have hmA : fr4MassSq (vecToFr4 ![-1,-2,-3,-4,-4,-3,-2,-1]) = 22 := by decide
  have hmB : fr4MassSq (vecToFr4 ![0,0,1,1,1,1,1,1]) = -2 := by decide
  rw [fr4ToFn_vecToFr4, fr4ToFn_vecToFr4] at hf
  rw [fr4OwnTime_eq, fr4ToFn_vecToFr4] at htA htB
  rw [fr4MassSq_eq, fr4ToFn_vecToFr4] at hmA hmB
  exact ⟨hm.1, hm.2, fun i => congrFun hf i, htA, htB, hmA, hmB⟩

end Physics.Matter.TheSheddingsOfTheRoots

#print axioms Physics.Matter.TheSheddingsOfTheRoots.sheddings_all_pairs
#print axioms Physics.Matter.TheSheddingsOfTheRoots.sheddings_timelike
#print axioms Physics.Matter.TheSheddingsOfTheRoots.sheddings_to_space_like_step
#print axioms Physics.Matter.TheSheddingsOfTheRoots.witness_timelike_shedding
#print axioms Physics.Matter.TheSheddingsOfTheRoots.witness_space_like_shedding