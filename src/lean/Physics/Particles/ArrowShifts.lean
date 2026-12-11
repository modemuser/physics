import Physics.Particles.ArrowSplits
import Physics.Tick.DayIsHub

/-!
# Which shifts of the stack split every copy of the sixteen from its mirror?

**Records:** CRY-124
**Shows:**
- Finite checks are `decide +kernel` over the 240 certified roots (sizes: one pass of 240 roots times four copies of sixteen, or 7 times 240 for the mirrors); the rest are short proofs.
- The criterion.* (a) Necessary for every shift: a split copy has a nonzero SUM of pairings (`split_sum_ne`; the sum is the pairing with the copy's sum of roots, `copySum`, `E8_copySum`). That is not sufficient: the day's shift has a nonzero sum on the copy (1,0,0) and still splits nothing (`centroid_not_enough`).
- The shifts that split nothing.* NOT a sublattice. The lattice `K` of shifts whose pairings with every copy's sum of roots are all nought is exactly the root lattice of storey 5 (the shifts with coefficients 6, 7, 8 equal to nought, `cen_zero_iff`: rank 5), and it splits nothing (`D5_noSplit`).
- Shifts that split all four.* On the `DBlind` shifts, which are exactly `up x y z` (nodes 6, 7, 8 directions; `blind_eq_up`), copy `i` is split exactly when `xs x y z i` is not nought (`split_up_iff`, `xs = (x, x+y, x+y+z, -(3x+2y+z))`), all four when all four are not nought (`allSplit_up_iff`).
- Mirrors that keep the copies.* If an isometry `g` carries each of the eight copies onto a copy (`Keeps`) and keeps the form (`Isom`), then `Split (g d) (pi t)` iff `Split d t` (`keeps_split`): `g d` splits none exactly when `d` does (`keeps_noSplit`) and all exactly when `d` does (`keeps_allSplit`).
**Does not show:**
- `ArrowCandidate`: reading a shift that splits every copy as the machine's arrow. Said once: that is a reading. the E8 construction status of the surrounding words ("matter", "family") is that of `ArrowSplits`: our hunch, naming.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ArrowShifts

open Matrix Physics.E8.Storeys Physics.E8.Ground Physics.Particles.Families Physics.Particles.ArrowSplits
open Physics.E8.Roof (pair)
open Physics.Stack.Nine (E8inv word refl_refl pair_refl pair_comm)
open Physics.Tick.DayIsHub (hVec d70 word_pair word_d70)

/-! ## §0 Splitting -/

/-- A shift `d` splits the copy `Copy t` when all its sixteen roots move one strict way. -/
def Split (d : Fin 8 → ℤ) (t : Trip) : Prop :=
  (∀ v ∈ Copy t, 0 < moves d v) ∨ (∀ v ∈ Copy t, moves d v < 0)

/-- Splits none of the eight copies. -/
def NoSplit (d : Fin 8 → ℤ) : Prop := ∀ t ∈ eight, ¬ Split d t

/-- Splits every one of the eight copies (all four mirror pairs). -/
def AllSplit (d : Fin 8 → ℤ) : Prop := ∀ t ∈ eight, Split d t

/-- The same test as a Boolean on the certified list. -/
def splitB (d : Fin 8 → ℤ) (t : Trip) : Bool :=
  (copyList t).all (fun v => decide (0 < pair v d)) ||
    (copyList t).all (fun v => decide (pair v d < 0))

theorem split_iff_splitB (d : Fin 8 → ℤ) (t : Trip) : Split d t ↔ splitB d t = true := by
  unfold Split splitB moves
  simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl fun v hv => h v (mem_copyList.2 hv)
    · exact Or.inr fun v hv => h v (mem_copyList.2 hv)
  · rintro (h | h)
    · exact Or.inl fun v hv => h v (mem_copyList.1 hv)
    · exact Or.inr fun v hv => h v (mem_copyList.1 hv)

/-- A shift splits a copy exactly when it splits its mirror. -/
theorem split_neg (d : Fin 8 → ℤ) (t : Trip) : Split d (-t) ↔ Split d t := by
  have h := mirror_flips d t
  unfold Split
  constructor
  · rintro (h1 | h1)
    · exact Or.inr (h.2.2 h1)
    · exact Or.inl (h.1.2 h1)
  · rintro (h1 | h1)
    · exact Or.inr (h.1.1 h1)
    · exact Or.inl (h.2.1 h1)

/-- The tower's four copies, as a list of triples. -/
def labL : List Trip := [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-3, -2, -1)]

theorem mem_eight_iff : ∀ t ∈ eight, t ∈ labL ∨ -t ∈ labL := by decide

theorem labL_eight : ∀ t ∈ labL, t ∈ eight ∧ -t ∈ eight := by decide

theorem lab_mem_eight : ∀ i : Fin 4, lab i ∈ eight := by decide

theorem lab_mem_labL : ∀ i : Fin 4, lab i ∈ labL := by decide

theorem lab_cases : ∀ t ∈ labL, ∃ i : Fin 4, lab i = t := by
  intro t ht
  simp only [labL, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

theorem noSplit_iff (d : Fin 8 → ℤ) : NoSplit d ↔ ∀ t ∈ labL, ¬ Split d t := by
  constructor
  · intro h t ht
    exact h t (labL_eight t ht).1
  · intro h t ht hs
    rcases mem_eight_iff t ht with h1 | h1
    · exact h t h1 hs
    · exact h (-t) h1 ((split_neg d t).2 hs)

theorem allSplit_iff (d : Fin 8 → ℤ) : AllSplit d ↔ ∀ t ∈ labL, Split d t := by
  constructor
  · intro h t ht
    exact h t (labL_eight t ht).1
  · intro h t ht
    rcases mem_eight_iff t ht with h1 | h1
    · exact h t h1
    · exact (split_neg d t).1 (h (-t) h1)

def noB (d : Fin 8 → ℤ) : Bool := labL.all fun t => !(splitB d t)

def allB (d : Fin 8 → ℤ) : Bool := labL.all fun t => splitB d t

/-- The number of the four mirror pairs that `d` splits (a count of the tower's four copies). -/
def pc (d : Fin 8 → ℤ) : ℕ := (labL.filter fun t => splitB d t).length

theorem noSplit_iff_noB (d : Fin 8 → ℤ) : NoSplit d ↔ noB d = true := by
  rw [noSplit_iff]
  simp only [noB, List.all_eq_true, Bool.not_eq_true', split_iff_splitB]
  constructor
  · intro h t ht
    by_contra hc
    exact h t ht (by simpa using hc)
  · intro h t ht hs
    have := h t ht
    simp [hs] at this

theorem allSplit_iff_allB (d : Fin 8 → ℤ) : AllSplit d ↔ allB d = true := by
  rw [allSplit_iff]
  simp only [allB, List.all_eq_true, split_iff_splitB]

/-- A shift and its negative split the same copies; so do its positive multiples. -/
theorem split_negd (d : Fin 8 → ℤ) (t : Trip) : Split (-d) t ↔ Split d t := by
  have h : ∀ v, moves (-d) v = -moves d v := fun v => pair_neg_right v d
  unfold Split
  simp only [h]
  constructor
  · rintro (h1 | h1)
    · exact Or.inr fun v hv => by have := h1 v hv; omega
    · exact Or.inl fun v hv => by have := h1 v hv; omega
  · rintro (h1 | h1)
    · exact Or.inr fun v hv => by have := h1 v hv; omega
    · exact Or.inl fun v hv => by have := h1 v hv; omega

theorem noSplit_neg (d : Fin 8 → ℤ) : NoSplit (-d) ↔ NoSplit d := by
  unfold NoSplit
  simp only [split_negd]

theorem noSplit_smul (n : ℤ) (hn : 0 < n) (d : Fin 8 → ℤ) : NoSplit (n • d) ↔ NoSplit d := by
  have h : ∀ v, moves (n • d) v = n * moves d v := fun v => pair_smul_right' n v d
  have key : ∀ t, Split (n • d) t ↔ Split d t := by
    intro t
    unfold Split
    simp only [h]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl fun v hv => by have := h1 v hv; nlinarith
      · exact Or.inr fun v hv => by have := h1 v hv; nlinarith
    · rintro (h1 | h1)
      · exact Or.inl fun v hv => by have := h1 v hv; nlinarith
      · exact Or.inr fun v hv => by have := h1 v hv; nlinarith
  unfold NoSplit
  simp only [key]

/-! ## §1 The criterion -/

theorem copyList_ne : ∀ t ∈ eight, copyList t ≠ [] := by decide +kernel

/-- The sum of the roots of a copy. -/
def copySum (t : Trip) : Fin 8 → ℤ := (copyList t).sum

/-- The sum of the sixteen values is the pairing with the sum of the roots. -/
theorem vals_sum (d : Fin 8 → ℤ) (t : Trip) : (vals d t).sum = pair (copySum t) d :=
  (map_list_sum (dirHom d) (copyList t)).symm

theorem sum_pos_of {l : List ℤ} (hl : ∀ x ∈ l, 0 < x) (hne : l ≠ []) : 0 < l.sum := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a l ih =>
    simp only [List.sum_cons]
    have ha := hl a (by simp)
    by_cases h : l = []
    · subst h; simpa using ha
    · have := ih (fun x hx => hl x (by simp [hx])) h; omega

theorem sum_neg_of {l : List ℤ} (hl : ∀ x ∈ l, x < 0) (hne : l ≠ []) : l.sum < 0 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a l ih =>
    simp only [List.sum_cons]
    have ha := hl a (by simp)
    by_cases h : l = []
    · subst h; simpa using ha
    · have := ih (fun x hx => hl x (by simp [hx])) h; omega

/-- (a) A split copy has a nonzero sum of pairings. Necessary for every shift. -/
theorem split_sum_ne {d : Fin 8 → ℤ} {t : Trip} (ht : t ∈ eight) (h : Split d t) :
    pair (copySum t) d ≠ 0 := by
  rw [← vals_sum]
  have hne : vals d t ≠ [] := by
    have := copyList_ne t ht
    simpa [vals] using this
  rcases h with h | h
  · have := sum_pos_of (l := vals d t) (fun x hx => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact h v (mem_copyList.2 hv)) hne
    omega
  · have := sum_neg_of (l := vals d t) (fun x hx => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact h v (mem_copyList.2 hv)) hne
    omega

/-- The sum of the roots of a copy of the eight, seen through the form: only nodes 6, 7, 8 show. -/
theorem E8_copySum : ∀ t ∈ eight, E8 *ᵥ copySum t =
    ![0, 0, 0, 0, 0, 12 * t.1 - 16 * t.2.1, -16 * t.1 + 32 * t.2.1 - 16 * t.2.2,
      -16 * t.2.1 + 32 * t.2.2] := by
  decide +kernel

theorem cen_eq (t : Trip) (ht : t ∈ eight) (d : Fin 8 → ℤ) :
    pair (copySum t) d = (12 * t.1 - 16 * t.2.1) * d 5 +
      (-16 * t.1 + 32 * t.2.1 - 16 * t.2.2) * d 6 + (-16 * t.2.1 + 32 * t.2.2) * d 7 := by
  rw [pair_comm]
  unfold pair
  rw [E8_copySum t ht]
  simp [dotProduct, Fin.sum_univ_succ] <;> ring

/-- The shifts for which every copy's pairing sum is nought: exactly the shifts with coefficients
6, 7, 8 equal to nought, the root lattice of storey 5 (rank 5). -/
theorem cen_zero_iff (d : Fin 8 → ℤ) :
    (∀ t ∈ eight, pair (copySum t) d = 0) ↔ d 5 = 0 ∧ d 6 = 0 ∧ d 7 = 0 := by
  constructor
  · intro h
    have h1 := h (1, 0, 0) (by decide)
    have h2 := h (1, 1, 0) (by decide)
    have h3 := h (1, 1, 1) (by decide)
    rw [cen_eq _ (by decide)] at h1 h2 h3
    norm_num at h1 h2 h3
    omega
  · rintro ⟨h5, h6, h7⟩ t ht
    rw [cen_eq t ht, h5, h6, h7]
    ring

/-- The root lattice of storey 5 splits nothing. -/
theorem D5_noSplit (d : Fin 8 → ℤ) (h5 : d 5 = 0) (h6 : d 6 = 0) (h7 : d 7 = 0) : NoSplit d := by
  intro t ht hs
  exact split_sum_ne ht hs ((cen_zero_iff d).2 ⟨h5, h6, h7⟩ t ht)

/-- The day's shift is outside that lattice and still splits nothing. -/
theorem beta_not_D5 : ¬ (dBeta 5 = 0 ∧ dBeta 6 = 0 ∧ dBeta 7 = 0) := by decide

theorem beta_noSplit : NoSplit dBeta := by
  intro t ht hs
  obtain ⟨⟨a, ha, hneg⟩, ⟨b, hb, hpos⟩⟩ := beta_mixed t ht
  rcases hs with h | h
  · have := h a (mem_copyList.2 ha)
    unfold moves at this
    omega
  · have := h b (mem_copyList.2 hb)
    unfold moves at this
    omega

/-- A nonzero sum of pairings is not enough: on the first copy the day's shift has sum -24 and
still splits nothing. -/
theorem centroid_not_enough :
    pair (copySum (1, 0, 0)) dBeta = -24 ∧ ¬ Split dBeta (1, 0, 0) := by
  refine ⟨by decide +kernel, fun h => beta_noSplit (1, 0, 0) (by decide) h⟩

/-- (b) Shifts that pair to nought with nodes 1 to 5. -/
def DBlind (d : Fin 8 → ℤ) : Prop := ∀ i : Fin 8, i.val < 5 → (E8 *ᵥ d) i = 0

instance (d : Fin 8 → ℤ) : Decidable (DBlind d) :=
  inferInstanceAs (Decidable (∀ i : Fin 8, i.val < 5 → (E8 *ᵥ d) i = 0))

/-- For such a shift every root of a copy moves by the same number. -/
theorem blind_const {d : Fin 8 → ℤ} (hd : DBlind d) {t : Trip} {v : Fin 8 → ℤ} (hv : v ∈ Copy t) :
    pair v d = t.1 * (E8 *ᵥ d) 5 + t.2.1 * (E8 *ᵥ d) 6 + t.2.2 * (E8 *ᵥ d) 7 := by
  have h := hv.2
  simp only [trip, ceiling] at h
  have h5 : v 5 = t.1 := congrArg Prod.fst h
  have h6 : v 6 = t.2.1 := congrArg (fun p => p.2.1) h
  have h7 : v 7 = t.2.2 := congrArg (fun p => p.2.2) h
  rw [pair_eq_sum, Fin.sum_univ_eight, hd 0 (by decide), hd 1 (by decide), hd 2 (by decide),
    hd 3 (by decide), hd 4 (by decide), h5, h6, h7]
  ring

theorem split_blind_iff {d : Fin 8 → ℤ} (hd : DBlind d) {t : Trip} (ht : t ∈ eight) :
    Split d t ↔ t.1 * (E8 *ᵥ d) 5 + t.2.1 * (E8 *ᵥ d) 6 + t.2.2 * (E8 *ᵥ d) 7 ≠ 0 := by
  obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil _ (copyList_ne t ht)
  have hv0' : v0 ∈ Copy t := mem_copyList.2 hv0
  constructor
  · rintro (h | h)
    · have := h v0 hv0'
      unfold moves at this
      rw [blind_const hd hv0'] at this
      omega
    · have := h v0 hv0'
      unfold moves at this
      rw [blind_const hd hv0'] at this
      omega
  · intro hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · right
      intro v hv
      unfold moves
      rw [blind_const hd hv]
      exact hl
    · left
      intro v hv
      unfold moves
      rw [blind_const hd hv]
      exact hl

/-- THE CLEAN CRITERION, for shifts that pair to nought with nodes 1 to 5: the copy is split exactly
when a pairing of a root of the copy with the shift is not nought (then every pairing is the same
and not nought). -/
theorem split_blind_pairing {d : Fin 8 → ℤ} (hd : DBlind d) {t : Trip} (ht : t ∈ eight) :
    Split d t ↔ ∃ v ∈ Copy t, pair v d ≠ 0 := by
  obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil _ (copyList_ne t ht)
  have hv0' : v0 ∈ Copy t := mem_copyList.2 hv0
  rw [split_blind_iff hd ht]
  constructor
  · intro h
    exact ⟨v0, hv0', by rw [blind_const hd hv0']; exact h⟩
  · rintro ⟨v, hv, hne⟩
    rw [blind_const hd hv] at hne
    exact hne

/-! ### The commutant: shifts `up x y z` -/

theorem E8_fund (k : Fin 8) : E8 *ᵥ fund k = Pi.single k 1 := by
  unfold fund
  rw [Matrix.mulVec_mulVec, E8_mul_inv, Matrix.one_mulVec]

theorem lbl_up (x y z : ℤ) : E8 *ᵥ up x y z = ![0, 0, 0, 0, 0, x, y, z] := by
  unfold up
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, E8_fund, E8_fund, E8_fund]
  funext i
  fin_cases i <;> simp [Pi.single_apply]

theorem up_blind (x y z : ℤ) : DBlind (up x y z) := by
  intro i hi
  rw [lbl_up]
  match i, hi with
  | ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, _ => rfl
  | ⟨2, _⟩, _ => rfl
  | ⟨3, _⟩, _ => rfl
  | ⟨4, _⟩, _ => rfl
  | ⟨k + 5, _⟩, hi => exact absurd hi (by show ¬ (k + 5 < 5); omega)

/-- Every shift that pairs to nought with nodes 1 to 5 is `up x y z` (with `x, y, z` its pairings
with nodes 6, 7, 8). -/
theorem blind_eq_up {d : Fin 8 → ℤ} (hd : DBlind d) :
    d = up ((E8 *ᵥ d) 5) ((E8 *ᵥ d) 6) ((E8 *ᵥ d) 7) := by
  have h : E8 *ᵥ d = E8 *ᵥ up ((E8 *ᵥ d) 5) ((E8 *ᵥ d) 6) ((E8 *ᵥ d) 7) := by
    rw [lbl_up]
    funext i
    match i with
    | ⟨0, _⟩ => exact hd ⟨0, by omega⟩ (by show (0:ℕ) < 5; norm_num)
    | ⟨1, _⟩ => exact hd ⟨1, by omega⟩ (by show (1:ℕ) < 5; norm_num)
    | ⟨2, _⟩ => exact hd ⟨2, by omega⟩ (by show (2:ℕ) < 5; norm_num)
    | ⟨3, _⟩ => exact hd ⟨3, by omega⟩ (by show (3:ℕ) < 5; norm_num)
    | ⟨4, _⟩ => exact hd ⟨4, by omega⟩ (by show (4:ℕ) < 5; norm_num)
    | ⟨5, _⟩ => rfl
    | ⟨6, _⟩ => rfl
    | ⟨7, _⟩ => rfl
  have e : E8inv * E8 = 1 := Physics.Stack.Nine.E8inv_mul
  calc d = E8inv *ᵥ (E8 *ᵥ d) := by rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
    _ = E8inv *ᵥ (E8 *ᵥ up ((E8 *ᵥ d) 5) ((E8 *ᵥ d) 6) ((E8 *ᵥ d) 7)) := by rw [← h]
    _ = up ((E8 *ᵥ d) 5) ((E8 *ᵥ d) 6) ((E8 *ᵥ d) 7) := by
      rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]

/-- Along `up x y z` the copy `lab i` is split exactly when `xs x y z i` is not nought. -/
theorem split_up_iff (x y z : ℤ) (i : Fin 4) : Split (up x y z) (lab i) ↔ xs x y z i ≠ 0 := by
  have ht := lab_mem_eight i
  obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil _ (copyList_ne _ ht)
  have hv0' : v0 ∈ Copy (lab i) := mem_copyList.2 hv0
  have key : ∀ v ∈ Copy (lab i), moves (up x y z) v = xs x y z i :=
    fun v hv => lab_moves_up x y z i hv
  constructor
  · rintro (h | h)
    · have := h v0 hv0'; rw [key v0 hv0'] at this; omega
    · have := h v0 hv0'; rw [key v0 hv0'] at this; omega
  · intro hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · right; intro v hv; rw [key v hv]; exact hl
    · left; intro v hv; rw [key v hv]; exact hl

theorem allSplit_up_iff (x y z : ℤ) : AllSplit (up x y z) ↔ ∀ i : Fin 4, xs x y z i ≠ 0 := by
  rw [allSplit_iff]
  constructor
  · intro h i
    exact (split_up_iff x y z i).1 (h (lab i) (lab_mem_labL i))
  · intro h t ht
    obtain ⟨i, rfl⟩ := lab_cases t ht
    exact (split_up_iff x y z i).2 (h i)

/-- The length squared of `up x y z` is the sum of the squares of the four values: the form of the
root lattice of type A3 (four numbers adding to nought). -/
theorem norm_up (x y z : ℤ) : pair (up x y z) (up x y z) =
    (xs x y z 0) ^ 2 + (xs x y z 1) ^ 2 + (xs x y z 2) ^ 2 + (xs x y z 3) ^ 2 := by
  rw [pair_eq_sum, lbl_up]
  simp [Fin.sum_univ_succ, up, fund_five, fund_six, fund_seven, θ, xs]
  ring

theorem sq_pos_of (u : ℤ) (h : u ≠ 0) : 1 ≤ u ^ 2 := by
  have : 0 < u ^ 2 := by positivity
  omega

/-- The shortest shift of the commutant that splits all four pairs has length squared 4. -/
theorem allSplit_up_norm_ge (x y z : ℤ) (h : AllSplit (up x y z)) :
    4 ≤ pair (up x y z) (up x y z) := by
  rw [norm_up]
  have h' := (allSplit_up_iff x y z).1 h
  have a0 := sq_pos_of _ (h' 0)
  have a1 := sq_pos_of _ (h' 1)
  have a2 := sq_pos_of _ (h' 2)
  have a3 := sq_pos_of _ (h' 3)
  omega

/-- The six. -/
def six : List (ℤ × ℤ × ℤ) :=
  [(1, 0, -2), (1, -2, 2), (1, -2, 0), (-1, 2, 0), (-1, 2, -2), (-1, 0, 2)]

/-- Splitting all four with length squared 4: exactly six shifts of the commutant. -/
theorem allSplit_up_norm_four (x y z : ℤ) :
    (AllSplit (up x y z) ∧ pair (up x y z) (up x y z) = 4) ↔ (x, y, z) ∈ six := by
  constructor
  · rintro ⟨h, hn⟩
    rw [norm_up] at hn
    have h' := (allSplit_up_iff x y z).1 h
    have a0 := sq_pos_of _ (h' 0)
    have a1 := sq_pos_of _ (h' 1)
    have a2 := sq_pos_of _ (h' 2)
    have a3 := sq_pos_of _ (h' 3)
    have n0 := h' 0
    have n1 := h' 1
    have n2 := h' 2
    have n3 := h' 3
    have e0 : xs x y z 0 = x := by simp [xs]
    have e1 : xs x y z 1 = x + y := by simp [xs]
    have e2 : xs x y z 2 = x + y + z := by simp [xs]
    have e3 : xs x y z 3 = -(3 * x + 2 * y + z) := by simp [xs]
    generalize xs x y z 0 = p at *
    generalize xs x y z 1 = q at *
    generalize xs x y z 2 = r at *
    generalize xs x y z 3 = s at *
    have bp : -1 ≤ p ∧ p ≤ 1 := by constructor <;> nlinarith
    have bq : -1 ≤ q ∧ q ≤ 1 := by constructor <;> nlinarith
    have br : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith
    have bs : -1 ≤ s ∧ s ≤ 1 := by constructor <;> nlinarith
    have hp : p = -1 ∨ p = 1 := by omega
    have hq : q = -1 ∨ q = 1 := by omega
    have hr : r = -1 ∨ r = 1 := by omega
    have hs : s = -1 ∨ s = 1 := by omega
    simp only [six, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
      rcases hs with rfl | rfl <;> omega
  · intro h
    simp only [six, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    refine ⟨(allSplit_up_iff _ _ _).2 (fun i => ?_), ?_⟩ <;>
    first
    | (fin_cases i <;> simp [xs])
    | (rw [norm_up]; norm_num [xs])

/-! ### (c) The translation form, for every shift -/

/-- The translations that carry the first copy onto the four copies. -/
def tau : Fin 4 → (Fin 8 → ℤ) :=
  ![0, Pi.single 6 1, Pi.single 6 1 + Pi.single 7 1, -(![2, 3, 4, 6, 5, 4, 2, 1] : Fin 8 → ℤ)]

theorem tau_copy : ∀ i : Fin 4, (∀ v ∈ copyList (lab i), v - tau i ∈ copyList (lab 0)) ∧
    (∀ w ∈ copyList (lab 0), w + tau i ∈ copyList (lab i)) := by
  decide +kernel

theorem tau_blind : ∀ i : Fin 4, DBlind (tau i) := by decide +kernel

theorem mem_copy_tau (i : Fin 4) (v : Fin 8 → ℤ) :
    v ∈ Copy (lab i) ↔ v - tau i ∈ Copy (lab 0) := by
  constructor
  · intro h
    exact mem_copyList.2 ((tau_copy i).1 v (mem_copyList.1 h))
  · intro h
    have := mem_copyList.2 ((tau_copy i).2 _ (mem_copyList.1 h))
    rwa [sub_add_cancel] at this

theorem moves_add (d w τ : Fin 8 → ℤ) : moves d (w + τ) = moves d w + moves d τ := by
  simp [moves, pair, add_dotProduct]

/-- THE EXACT CRITERION FOR EVERY SHIFT: copy `i` of the four is split exactly when the sixteen
values of the FIRST copy, each moved by the shift's value `moves d (tau i)` on the translation,
keep one strict sign. -/
theorem split_translate (d : Fin 8 → ℤ) (i : Fin 4) :
    Split d (lab i) ↔
      ((∀ w ∈ Copy (lab 0), 0 < moves d w + moves d (tau i)) ∨
        (∀ w ∈ Copy (lab 0), moves d w + moves d (tau i) < 0)) := by
  have key : ∀ P : ℤ → Prop, (∀ v ∈ Copy (lab i), P (moves d v)) ↔
      ∀ w ∈ Copy (lab 0), P (moves d w + moves d (tau i)) := by
    intro P
    constructor
    · intro h w hw
      have hw' : w + tau i ∈ Copy (lab i) := by
        rw [mem_copy_tau, add_sub_cancel_right]; exact hw
      have := h _ hw'
      rwa [moves_add] at this
    · intro h v hv
      have hw := (mem_copy_tau i v).1 hv
      have := h _ hw
      rwa [← moves_add, sub_add_cancel] at this
  unfold Split
  rw [key (fun x => 0 < x), key (fun x => x < 0)]

/-! ## §2 Roots, and a non-lattice -/

/-- Of the 240 roots: 228 split nothing, the other 12 split exactly two pairs and pair to nought
with nodes 1 to 5; none splits all four. (240 roots times four copies of sixteen.) -/
theorem roots_pc : ∀ r ∈ rootList (k := 8) P8, pc r = 0 ∨ (pc r = 2 ∧ DBlind r) := by
  decide +kernel

theorem roots_pc_counts :
    ((rootList (k := 8) P8).filter fun r => decide (pc r = 0)).length = 228 ∧
    ((rootList (k := 8) P8).filter fun r => decide (pc r = 2)).length = 12 := by
  decide +kernel

theorem no_root_all_four : ∀ r ∈ rootList (k := 8) P8, allB r = false := by decide +kernel

theorem root_not_allSplit {r : Fin 8 → ℤ} (hr : IsRoot E8 r) : ¬ AllSplit r := by
  intro h
  have := (allSplit_iff_allB r).1 h
  have h2 := no_root_all_four r (mem_rl.1 hr)
  rw [h2] at this
  exact absurd this (by decide)

/-- Two roots that split nothing whose sum splits one pair: the set of shifts that split nothing is
not closed under addition. -/
def wr : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -1, 0, 0]
def ws : Fin 8 → ℤ := ![-1, 0, -1, -1, -1, -1, 0, 0]

theorem noSplit_not_closed :
    IsRoot E8 wr ∧ IsRoot E8 ws ∧ NoSplit wr ∧ NoSplit ws ∧ ¬ NoSplit (wr + ws) ∧
      pc (wr + ws) = 1 := by
  refine ⟨mem_rl.2 (by decide +kernel), mem_rl.2 (by decide +kernel),
    (noSplit_iff_noB _).2 (by decide +kernel), (noSplit_iff_noB _).2 (by decide +kernel), ?_,
    by decide +kernel⟩
  intro h
  have := (noSplit_iff_noB _).1 h
  revert this
  decide +kernel

/-- A shift that splits all four and is not in the commutant: length squared 10. -/
def nb : Fin 8 → ℤ := ![-4, -5, -7, -10, -8, -6, -6, -3]

theorem nonblind_all_four : AllSplit nb ∧ ¬ DBlind nb ∧ pair nb nb = 10 := by
  refine ⟨(allSplit_iff_allB _).2 (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-! ## §3 Mirrors that keep the copies -/

/-- A map keeps the form. -/
def Isom (g : (Fin 8 → ℤ) → (Fin 8 → ℤ)) : Prop := ∀ u v, pair (g u) (g v) = pair u v

/-- A map carries each of the eight copies onto a copy, and every copy of the eight is such an
image. -/
def Keeps (g : (Fin 8 → ℤ) → (Fin 8 → ℤ)) : Prop :=
  ∃ π : Trip → Trip, (∀ t ∈ eight, π t ∈ eight) ∧ (∀ t ∈ eight, ∃ s ∈ eight, π s = t) ∧
    ∀ t ∈ eight, g '' Copy t = Copy (π t)

theorem keeps_split {g : (Fin 8 → ℤ) → (Fin 8 → ℤ)} (hi : Isom g) {π : Trip → Trip}
    (hπ : ∀ t ∈ eight, g '' Copy t = Copy (π t)) (d : Fin 8 → ℤ) {t : Trip} (ht : t ∈ eight) :
    Split (g d) (π t) ↔ Split d t := by
  unfold Split
  rw [← hπ t ht]
  simp only [Set.forall_mem_image]
  have : ∀ v, moves (g d) (g v) = moves d v := fun v => hi v d
  simp only [this]

theorem keeps_noSplit {g : (Fin 8 → ℤ) → (Fin 8 → ℤ)} (hi : Isom g) (hk : Keeps g)
    (d : Fin 8 → ℤ) : NoSplit (g d) ↔ NoSplit d := by
  obtain ⟨π, h1, h2, h3⟩ := hk
  constructor
  · intro h t ht hs
    exact h (π t) (h1 t ht) ((keeps_split hi h3 d ht).2 hs)
  · intro h t' ht' hs
    obtain ⟨s, hs', rfl⟩ := h2 t' ht'
    exact h s hs' ((keeps_split hi h3 d hs').1 hs)

theorem keeps_allSplit {g : (Fin 8 → ℤ) → (Fin 8 → ℤ)} (hi : Isom g) (hk : Keeps g)
    (d : Fin 8 → ℤ) : AllSplit (g d) ↔ AllSplit d := by
  obtain ⟨π, h1, h2, h3⟩ := hk
  constructor
  · intro h t ht
    exact (keeps_split hi h3 d ht).1 (h (π t) (h1 t ht))
  · intro h t' ht'
    obtain ⟨s, hs', rfl⟩ := h2 t' ht'
    exact (keeps_split hi h3 d hs').2 (h s hs')

theorem keeps_id : Keeps (fun v => v) :=
  ⟨fun t => t, fun t ht => ht, fun t ht => ⟨t, ht, rfl⟩, fun t _ => Set.image_id _⟩

theorem keeps_comp {g f : (Fin 8 → ℤ) → (Fin 8 → ℤ)} (hg : Keeps g) (hf : Keeps f) :
    Keeps (fun v => g (f v)) := by
  obtain ⟨π, a1, a2, a3⟩ := hg
  obtain ⟨σ, b1, b2, b3⟩ := hf
  refine ⟨fun t => π (σ t), fun t ht => a1 _ (b1 t ht), fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := a2 t ht
    obtain ⟨r, hr, rfl⟩ := b2 s hs
    exact ⟨r, hr, rfl⟩
  · rw [← Set.image_image g f, b3 t ht, a3 _ (b1 t ht)]

/-- How the mirror of node `i + 1` moves a triple (for `i` not 5): nodes 1 to 5 leave it, node 7
and node 8 change coefficient 6, respectively 7. -/
def piRefl (i : Fin 8) (t : Trip) : Trip :=
  if i = 6 then (t.1, t.1 + t.2.2 - t.2.1, t.2.2)
  else if i = 7 then (t.1, t.2.1, t.2.1 - t.2.2) else t

theorem trip_refl : ∀ i : Fin 8, i ≠ 5 → ∀ v ∈ rootList (k := 8) P8,
    trip (refl E8 i v) = piRefl i (trip v) := by
  decide +kernel

theorem piRefl_eight : ∀ i : Fin 8, i ≠ 5 → ∀ t ∈ eight,
    piRefl i t ∈ eight ∧ piRefl i (piRefl i t) = t := by
  decide

/-- Every mirror except node 6's carries each copy of the eight onto a copy of the eight. -/
theorem keeps_refl (i : Fin 8) (hi : i ≠ 5) : Keeps (refl E8 i) := by
  refine ⟨piRefl i, fun t ht => (piRefl_eight i hi t ht).1,
    fun t ht => ⟨piRefl i t, (piRefl_eight i hi t ht).1, (piRefl_eight i hi t ht).2⟩,
    fun t ht => ?_⟩
  ext x
  constructor
  · rintro ⟨v, ⟨hv, htv⟩, rfl⟩
    refine ⟨IsRoot.refl i hv, ?_⟩
    rw [trip_refl i hi v (mem_rl.1 hv), htv]
  · rintro ⟨hx, htx⟩
    refine ⟨refl E8 i x, ⟨IsRoot.refl i hx, ?_⟩, refl_refl i x⟩
    rw [trip_refl i hi x (mem_rl.1 hx), htx, (piRefl_eight i hi t ht).2]

theorem keeps_word : ∀ l : List (Fin 8), (∀ i ∈ l, i ≠ 5) → Keeps (word l)
  | [], _ => keeps_id
  | (i :: l), h => by
    show Keeps (fun v => refl E8 i (word l v))
    exact keeps_comp (keeps_refl i (h i (by simp)))
      (keeps_word l (fun j hj => h j (by simp [hj])))

theorem isom_word (l : List (Fin 8)) : Isom (word l) := fun u v => word_pair l u v

/-- Every image of the day's shift under a word in the mirrors that keep the copies splits no copy. -/
theorem beta_orbit_noSplit (l : List (Fin 8)) (hl : ∀ i ∈ l, i ≠ 5) :
    NoSplit (word l dBeta) :=
  (keeps_noSplit (isom_word l) (keeps_word l hl) dBeta).2 beta_noSplit

/-- The hub's direction splits exactly one of the four pairs (copy (-3,-2,-1) is wholly back). -/
theorem hub_pc : pc hVec = 1 := by decide +kernel

theorem hub_not_noSplit : ¬ NoSplit hVec := by
  intro h
  have := (noSplit_iff_noB _).1 h
  revert this
  decide +kernel

/-- No word in the mirrors that keep the copies carries the hub's direction to the day's shift: the
one splits a pair, the other none. -/
theorem no_word_carries_h_to_beta (l : List (Fin 8)) (hl : ∀ i ∈ l, i ≠ 5) :
    word l hVec ≠ dBeta := by
  intro h
  have h1 : NoSplit (word l hVec) := by rw [h]; exact beta_noSplit
  exact hub_not_noSplit ((keeps_noSplit (isom_word l) (keeps_word l hl) hVec).1 h1)

/-- The same for any isometry that keeps the copies. -/
theorem no_keeping_carry {g : (Fin 8 → ℤ) → (Fin 8 → ℤ)} (hi : Isom g) (hk : Keeps g) :
    g hVec ≠ dBeta := by
  intro h
  have h1 : NoSplit (g hVec) := by rw [h]; exact beta_noSplit
  exact hub_not_noSplit ((keeps_noSplit hi hk hVec).1 h1)

/-- The 70 mirrors that carry the hub's direction to the day's shift use node 6's mirror 8 times. -/
theorem d70_count_six : d70.count 5 = 8 ∧ d70.length = 70 := by decide

theorem hub_to_beta : word d70 hVec = dBeta := word_d70

/-- Under all eight mirrors the day's shift does have images that split: after the words [5,4,3]
and [5,6,4,5,3,4] one pair, respectively two pairs, are split. -/
theorem beta_images_split : pc (word [5, 4, 3] dBeta) = 1 ∧ pc (word [5, 6, 4, 5, 3, 4] dBeta) = 2 := by
  decide +kernel

/-! ## Put in: the reading, never a theorem -/

/-- PUT IN. Our hunch (28 Nov, quoted in the header): the machine's arrow gives a direction, Reading a shift that splits every copy of
the sixteen from its mirror as a candidate for that arrow. Status: our hunch; a reading, not shown
for the machine. -/
def ArrowCandidate (d : Fin 8 → ℤ) : Prop := AllSplit d

end Physics.Particles.ArrowShifts
