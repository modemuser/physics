import Physics.Stack.LineOfSix
import Mathlib

/-!
# Four seats, the level count, the seam

**Records:** CRY-254
**Shows:**
- Shown (finite checks by `decide +kernel`, each over the 240 roots or the 4 x 16 members, with the algebra in the frame number `n` done by hand-written lemmas; no `sorry`, no new axiom, no `native_decide`).**
- §2 `seats_finite`, `seats_closed`, `seats_reach`, `orbit_exact`, `mirror_orbit`: under the three mirrors (forward steps; each mirror is its own inverse, and a finite set closed under the forward steps of bijections is closed under the group) the orbit of `(a member of copy 1, frame n)` is exactly the four stack roots:.
- §3 `level_kept`, `level_on_members`, `level_on_orbit`: for EVERY E8 vector `h` (so for the 240 roots) and every `n`, the level count `4 n + <h, w6>` is kept by each of the three mirrors; a member reads 1, 1, 1, -3 in copies 1 to 4 at frame 0, so every one of the four seats of an orbit reads `4 n + 1`.
- §4 `seam_counts`, `seam_copies`, `closing_is_top_mirror_then_shift`, `top_mirror_in_frame`: the roots that pair with θ to other than nought are 114 (56 at +1, 56 at -1, θ at +2, -θ at -2, nothing else); the pairing is 0, 0, +1, -1 on every member of copy 1, 2, 3, 4; the closing mirror is the top root's own mirror.
- §5 `only_carriers`, `carriers_into_fourth`: a root `β` of E8 with `α + β` in the fourth copy for some `α` in copy 1, 2 or 3 is one of the three carriers into the fourth (`carryTab`), all five labels nought, and each of the three does carry (it is the existing `carry_unique`, assembled).
**Does not show:**
- E8 and Bourbaki's node order (`Ground`); the closing node of E9 hung on node 8 (`Nine`, textbook).
- The four copies `lab 0` to `lab 3` (copy 1 to copy 4) and the five labels of a root (`NextCopyNextFrame.labels`): the model's readings, status "our reading". A copy is not called a generation here. "A member's namesakes" means the members of the other copies with the same five labels.
- The three mirrors: of node 7, of node 8 and of the closing node, as mirrors of the nine-vectors `ofPair h n` (E8 part `h`, frame number `n`), `Step` below. That the machine takes these mirrors, in this order or any, is NOT shown (a picture of ours).
- The sign of the frame count: the closing mirror sends `(h, n)` to `(mir θ h, n + <h, θ>)` (`LineOfSix.closing_frame`), so the files give: copy 3 at frame `n` goes to copy 4 at frame `n + 1` (the pairing of a member of copy 3 with θ is +1, of copy 4 is -1).
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Particles.FourSeats

open Physics.E8.Storeys Matrix Physics.E8.Ground
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.Families (lab)
open Physics.Particles.ThreeAndFamilies (rl cp mem_cp)
open Physics.Particles.ThreeAndTheFourth (carryTab carry_unique carry_moves)
open Physics.Stack.Nine (ofPair wOf frameOf shiftBy wOf_ofPair frameOf_ofPair)
open Physics.Tick.HopAndDay (mirrorR)
open Physics.Stack.NextCopyNextFrame (labels carrier_labels_nought)
open Physics.Stack.LineOfSix (mir n7 n8 closing_frame node_mirrors_keep_frames)

/-! ## §1 Put in, and small lemmas -/

/-- **Put in (a name).** Node 6's fundamental weight: pairs to 1 with node 6's root, to 0 with the
other seven. The note's "a quarter of node 6's direction" is a quarter of it. -/
def w6 : V := ![6, 9, 12, 18, 15, 12, 8, 4]

/-- **Put in.** The frame offset of the copy's seat: 0 for copies 1, 2, 3 and 1 for copy 4. -/
def seat : Fin 4 → ℤ := ![0, 0, 0, 1]

/-- The permutation of the four copies by the mirror of node 7, of node 8, and of the closing node. -/
def s7 : Fin 4 → Fin 4 := ![1, 0, 2, 3]
def s8 : Fin 4 → Fin 4 := ![0, 2, 1, 3]
def sc : Fin 4 → Fin 4 := ![0, 1, 3, 2]

/-- The pairing with θ that a member of copy `i` has (the frame step of the closing mirror). -/
def seamStep : Fin 4 → ℤ := ![0, 0, 1, -1]

/-- The level count of a nine-vector: four times the frame number plus the pairing of its E8 part
with `w6`. -/
def level (x : Fin 9 → ℤ) : ℤ := 4 * frameOf x + pairD (wOf x) w6

/-- The three mirrors, as one step: the mirror of node 7, of node 8, or of the closing node. -/
def Step (x y : Fin 9 → ℤ) : Prop :=
  y = mirrorR (ofPair n7 0) x ∨ y = mirrorR (ofPair n8 0) x ∨ y = mirrorR (ofPair (-θ) 1) x

theorem pairD_mir_left (r h w : V) : pairD (mir r h) w = pairD h w - pairD h r * pairD r w := by
  simp only [mir, pairD, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem pairD_neg_theta : pairD θ θ = 2 := by decide +kernel
theorem pairD_n7_w6 : pairD n7 w6 = 0 := by decide +kernel
theorem pairD_n8_w6 : pairD n8 w6 = 0 := by decide +kernel
theorem pairD_theta_w6 : pairD θ w6 = 4 := by decide +kernel

theorem node7_ofPair (h : V) (n : ℤ) :
    mirrorR (ofPair n7 0) (ofPair h n) = ofPair (mir n7 h) n := node_mirrors_keep_frames 6 h n

theorem node8_ofPair (h : V) (n : ℤ) :
    mirrorR (ofPair n8 0) (ofPair h n) = ofPair (mir n8 h) n := node_mirrors_keep_frames 7 h n

/-- The top root's own mirror, inside a frame: the frame number is kept. -/
theorem top_mirror_ofPair (h : V) (n : ℤ) :
    mirrorR (ofPair θ 0) (ofPair h n) = ofPair (mir θ h) n := by
  rw [Physics.Tick.HopAndDay.mirror_ofPair, Physics.Stack.NextCopyNextFrame.roof_pair_eq]
  unfold mir
  simp

theorem step7 (h : V) (n : ℤ) : Step (ofPair h n) (ofPair (mir n7 h) n) :=
  Or.inl (node7_ofPair h n).symm

theorem step8 (h : V) (n : ℤ) : Step (ofPair h n) (ofPair (mir n8 h) n) :=
  Or.inr (Or.inl (node8_ofPair h n).symm)

theorem stepc (h : V) (n : ℤ) : Step (ofPair h n) (ofPair (mir θ h) (n + pairD h θ)) :=
  Or.inr (Or.inr (closing_frame h n).symm)

/-! ## §2 Four seats -/

theorem seat_s7 : ∀ i, seat (s7 i) = seat i := by decide
theorem seat_s8 : ∀ i, seat (s8 i) = seat i := by decide
theorem seat_sc : ∀ i, seat (sc i) = seat i + seamStep i := by decide

/-- **(1) Closure, finite part (4 x 16 members).** Each of the three mirrors sends a member of copy
`i` to a member of the copy `s7 i`, `s8 i`, `sc i`, with the five labels kept; the closing mirror's
frame step (the pairing with θ) is the difference of the seats. -/
theorem seats_finite7 : ∀ i : Fin 4, ∀ v ∈ cp (lab i),
    mir n7 v ∈ cp (lab (s7 i)) ∧ labels (mir n7 v) = labels v := by
  decide +kernel

theorem seats_finite8 : ∀ i : Fin 4, ∀ v ∈ cp (lab i),
    mir n8 v ∈ cp (lab (s8 i)) ∧ labels (mir n8 v) = labels v := by
  decide +kernel

theorem seats_finitec : ∀ i : Fin 4, ∀ v ∈ cp (lab i),
    mir θ v ∈ cp (lab (sc i)) ∧ labels (mir θ v) = labels v ∧ pairD v θ = seamStep i := by
  decide +kernel

/-- **(1) Closure, finite part (4 x 16 members), the three together.** -/
theorem seats_finite : ∀ i : Fin 4, ∀ v ∈ cp (lab i),
    (mir n7 v ∈ cp (lab (s7 i)) ∧ labels (mir n7 v) = labels v) ∧
    (mir n8 v ∈ cp (lab (s8 i)) ∧ labels (mir n8 v) = labels v) ∧
    (mir θ v ∈ cp (lab (sc i)) ∧ labels (mir θ v) = labels v ∧ pairD v θ = seamStep i) :=
  fun i v hv => ⟨seats_finite7 i v hv, seats_finite8 i v hv, seats_finitec i v hv⟩

/-- The chain of namesakes: copy 1's member `v`, its image under node 7's mirror, then node 8's,
then the closing node's E8 part. -/
def chain (v : V) : Fin 4 → V :=
  ![v, mir n7 v, mir n8 (mir n7 v), mir θ (mir n8 (mir n7 v))]

/-- **(1) Reach, finite part (4 x 16 x 16).** The chain stays in the copies, keeps the labels, and each
element is the ONLY member of its copy with those labels. -/
theorem chain_finite : ∀ i : Fin 4, ∀ v ∈ cp (lab 0),
    chain v i ∈ cp (lab i) ∧ labels (chain v i) = labels v ∧
      ∀ w ∈ cp (lab i), labels w = labels v → w = chain v i := by
  decide +kernel

/-- **The four seats of a member `v` of copy 1 at frame `n`**: its namesake in copy `i`, at frame
`n + seat i`. -/
def Seats (v : V) (n : ℤ) : Set (Fin 9 → ℤ) :=
  {y | ∃ i : Fin 4, ∃ w ∈ cp (lab i), labels w = labels v ∧ y = ofPair w (n + seat i)}

/-- **(1) The four are closed under the three mirrors.** -/
theorem seats_closed (v : V) (n : ℤ) {x y : Fin 9 → ℤ} (hx : x ∈ Seats v n) (hs : Step x y) :
    y ∈ Seats v n := by
  obtain ⟨i, w, hw, hl, rfl⟩ := hx
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2, c3⟩⟩ := seats_finite i w hw
  rcases hs with rfl | rfl | rfl
  · rw [node7_ofPair]
    exact ⟨s7 i, mir n7 w, a1, a2.trans hl, by rw [seat_s7]⟩
  · rw [node8_ofPair]
    exact ⟨s8 i, mir n8 w, b1, b2.trans hl, by rw [seat_s8]⟩
  · rw [closing_frame]
    refine ⟨sc i, mir θ w, c1, c2.trans hl, ?_⟩
    rw [seat_sc, c3]
    congr 1
    ring

/-- **(3) The pairing with θ of every member**: 0, 0, +1, -1 on copies 1, 2, 3, 4 (finite check over
4 x 16 members). The signs the files give. -/
theorem seam_copies : ∀ i : Fin 4, ∀ v ∈ cp (lab i), pairD v θ = seamStep i := by
  decide +kernel

theorem reach_all (v : V) (hv : v ∈ cp (lab 0)) (n : ℤ) :
    ∀ i : Fin 4, Relation.ReflTransGen Step (ofPair v n) (ofPair (chain v i) (n + seat i)) := by
  have hc3 : pairD (mir n8 (mir n7 v)) θ = 1 := seam_copies 2 (chain v 2) (chain_finite 2 v hv).1
  intro i
  fin_cases i
  · show Relation.ReflTransGen Step (ofPair v n) (ofPair v (n + 0))
    rw [add_zero]
  · show Relation.ReflTransGen Step (ofPair v n) (ofPair (mir n7 v) (n + 0))
    rw [add_zero]
    exact Relation.ReflTransGen.single (step7 v n)
  · show Relation.ReflTransGen Step (ofPair v n) (ofPair (mir n8 (mir n7 v)) (n + 0))
    rw [add_zero]
    exact (Relation.ReflTransGen.single (step7 v n)).tail (step8 _ n)
  · show Relation.ReflTransGen Step (ofPair v n)
      (ofPair (mir θ (mir n8 (mir n7 v))) (n + 1))
    have := ((Relation.ReflTransGen.single (step7 v n)).tail (step8 _ n)).tail
      (stepc (mir n8 (mir n7 v)) n)
    rw [hc3] at this
    exact this

/-- **(1) The orbit of a member of copy 1 at frame `n` under the three mirrors is exactly the four
seats.** (Forward closure of the three mirrors; see the header.) -/
theorem orbit_exact (v : V) (hv : v ∈ cp (lab 0)) (n : ℤ) (y : Fin 9 → ℤ) :
    Relation.ReflTransGen Step (ofPair v n) y ↔ y ∈ Seats v n := by
  constructor
  · intro hr
    induction hr with
    | refl => exact ⟨0, v, hv, rfl, by simp [seat]⟩
    | tail _ hs ih => exact seats_closed v n ih hs
  · rintro ⟨i, w, hw, hl, rfl⟩
    obtain ⟨-, -, hu⟩ := chain_finite i v hv
    have : w = chain v i := hu w hw hl
    subst this
    exact reach_all v hv n i

/-- The mirrors commute with turning a vector round. -/
theorem ofPair_neg (w : V) (m : ℤ) : ofPair (-w) (-m) = -ofPair w m := by
  ext k
  fin_cases k <;> (simp [ofPair]; try ring)

theorem mirrorR_neg (r x : Fin 9 → ℤ) : mirrorR r (-x) = -mirrorR r x := by
  unfold mirrorR
  rw [neg_dotProduct, neg_smul]
  abel

theorem step_neg {x y : Fin 9 → ℤ} (h : Step x y) : Step (-x) (-y) := by
  rcases h with h | h | h
  · exact Or.inl (by rw [h, mirrorR_neg])
  · exact Or.inr (Or.inl (by rw [h, mirrorR_neg]))
  · exact Or.inr (Or.inr (by rw [h, mirrorR_neg]))

theorem rtg_neg {x y : Fin 9 → ℤ} (h : Relation.ReflTransGen Step x y) :
    Relation.ReflTransGen Step (-x) (-y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (step_neg hs)

/-- **The four seats of a mirror member `u` (the negative of a member of copy 1) at frame `n`**:
the mirror members of copy `i` at frame `n - seat i`. -/
def MSeats (u : V) (n : ℤ) : Set (Fin 9 → ℤ) :=
  {y | ∃ i : Fin 4, ∃ w : V, -w ∈ cp (lab i) ∧ labels (-w) = labels (-u) ∧
    y = ofPair w (n - seat i)}

/-- **(1) Mirror members: copies 1, 2, 3 at frame `n`, copy 4 at frame `n - 1`.** -/
theorem mirror_orbit (u : V) (hu : -u ∈ cp (lab 0)) (n : ℤ) (y : Fin 9 → ℤ) :
    Relation.ReflTransGen Step (ofPair u n) y ↔ y ∈ MSeats u n := by
  constructor
  · intro hr
    have h2 : Relation.ReflTransGen Step (ofPair (-u) (-n)) (-y) := by
      have := rtg_neg hr
      rwa [← ofPair_neg] at this
    obtain ⟨i, w, hw, hl, he⟩ := (orbit_exact (-u) hu (-n) (-y)).1 h2
    refine ⟨i, -w, by simpa using hw, by simpa using hl, ?_⟩
    have e : ofPair (-w) (n - seat i) = -ofPair w (-n + seat i) := by
      rw [← ofPair_neg]
      congr 1
      ring
    rw [e, ← he, neg_neg]
  · rintro ⟨i, w, hw, hl, rfl⟩
    have h1 := (orbit_exact (-u) hu (-n) (ofPair (-w) (-n + seat i))).2 ⟨i, -w, hw, hl, rfl⟩
    have h2 := rtg_neg h1
    have e1 : -ofPair (-u) (-n) = ofPair u n := by rw [← ofPair_neg, neg_neg]; simp
    have e2 : -ofPair (-w) (-n + seat i) = ofPair w (n - seat i) := by
      rw [← ofPair_neg, neg_neg]
      congr 1
      ring
    rwa [e1, e2] at h2

/-! ## §3 The level count -/

theorem level_ofPair (a : V) (m : ℤ) : level (ofPair a m) = 4 * m + pairD a w6 := by
  unfold level
  rw [wOf_ofPair, frameOf_ofPair]

/-- **(2) The level count is kept by each of the three mirrors**, for every E8 vector (so for every
one of the 240 roots) and every frame number. -/
theorem level_kept (h : V) (n : ℤ) :
    level (mirrorR (ofPair n7 0) (ofPair h n)) = level (ofPair h n) ∧
    level (mirrorR (ofPair n8 0) (ofPair h n)) = level (ofPair h n) ∧
    level (mirrorR (ofPair (-θ) 1) (ofPair h n)) = level (ofPair h n) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [node7_ofPair, level_ofPair, level_ofPair, pairD_mir_left, pairD_n7_w6]
    ring
  · rw [node8_ofPair, level_ofPair, level_ofPair, pairD_mir_left, pairD_n8_w6]
    ring
  · rw [closing_frame, level_ofPair, level_ofPair, pairD_mir_left, pairD_theta_w6]
    ring

/-- **Put in (reading, then checked).** What a member reads on `w6`: 1, 1, 1, -3 in copies 1 to 4. -/
def readW : Fin 4 → ℤ := ![1, 1, 1, -3]

/-- **(2) Every member of copy `i` reads `readW i` on `w6`** (finite check, 4 x 16 members). -/
theorem level_on_members : ∀ i : Fin 4, ∀ v ∈ cp (lab i), pairD v w6 = readW i := by
  decide +kernel

theorem seat_read : ∀ i : Fin 4, 4 * seat i + readW i = 1 := by decide

/-- **(2) All four seats of an orbit read the same level count, `4 n + 1`.** -/
theorem level_on_orbit (v : V) (n : ℤ) {y : Fin 9 → ℤ} (hy : y ∈ Seats v n) :
    level y = 4 * n + 1 := by
  obtain ⟨i, w, hw, -, rfl⟩ := hy
  rw [level_ofPair, level_on_members i w hw]
  have := seat_read i
  linarith

/-! ## §4 The seam -/

/-- **(3) The roots that pair with θ to other than nought** (finite check over the 240 roots): 114,
of which 56 at +1, 56 at -1, θ alone at +2 and -θ alone at -2, and no other value. -/
theorem seam_counts :
    (rl.filter fun h => pairD h θ ≠ 0).length = 114 ∧
    (rl.filter fun h => pairD h θ = 1).length = 56 ∧
    (rl.filter fun h => pairD h θ = -1).length = 56 ∧
    (∀ h ∈ rl, (pairD h θ = 2 ↔ h = θ)) ∧ (∀ h ∈ rl, (pairD h θ = -2 ↔ h = -θ)) ∧
    (∀ h ∈ rl, pairD h θ = -2 ∨ pairD h θ = -1 ∨ pairD h θ = 0 ∨ pairD h θ = 1 ∨ pairD h θ = 2) := by
  decide +kernel

/-- **(3) The closing mirror is the top root's own mirror (inside a frame) followed by the shift of
the frame by the pairing**: the shift by `-θ` (`Nine.shiftBy`), which moves `(h, n)` to
`(h, n + <h, -θ>)`; after the mirror the E8 part is `mir θ h`, whose pairing with `-θ` is `<h, θ>`. -/
theorem closing_is_top_mirror_then_shift (h : V) (n : ℤ) :
    mirrorR (ofPair (-θ) 1) (ofPair h n) = shiftBy (-θ) (mirrorR (ofPair θ 0) (ofPair h n)) := by
  rw [closing_frame, top_mirror_ofPair, Physics.Stack.Nine.shiftBy_ofPair,
    Physics.Stack.NextCopyNextFrame.roof_pair_eq, Physics.Stack.NextCopyNextFrame.pairD_neg_right,
    pairD_mir_left, pairD_neg_theta]
  congr 1
  ring

/-- **(5) The top root's own mirror swaps copies 3 and 4 inside a frame with the five labels kept,
and fixes every member of copies 1 and 2** (finite check, 4 x 16 members). -/
theorem top_mirror_copies : ∀ i : Fin 4, ∀ v ∈ cp (lab i),
    mir θ v ∈ cp (lab (sc i)) ∧ labels (mir θ v) = labels v ∧ (i.val < 2 → mir θ v = v) := by
  decide +kernel

/-! ## §5 Only carriers reach the fourth -/

theorem carriers_exist : ∀ i : Fin 4, i ≠ 3 → ∃ p ∈ carryTab, p.1 = i ∧ p.2.1 = 3 := by
  decide +kernel

/-- **(4) Only a carrier reaches the fourth copy from the other three.** If `β` is a root of E8 and
`α + β` is in copy 4 for some `α` in copy 1, 2 or 3, then `β` is the carrier of the table from that
copy to the fourth, and all its five labels are nought (from `carry_unique`, 12 x 240 x 16). -/
theorem only_carriers (β : V) (hβ : β ∈ rl) (i : Fin 4) (hi : i ≠ 3) (α : V)
    (hα : α ∈ cp (lab i)) (h : α + β ∈ cp (lab 3)) :
    ∃ p ∈ carryTab, p.1 = i ∧ p.2.1 = 3 ∧ β = p.2.2 ∧ labels β = (0, 0, 0, 0, 0) := by
  obtain ⟨p, hp, h1, h2⟩ := carriers_exist i hi
  have hb : β = p.2.2 :=
    carry_unique p hp β hβ ⟨α, by rw [h1]; exact hα, by rw [h2]; exact of_decide_eq_true (List.mem_filter.1 h).2⟩
  refine ⟨p, hp, h1, h2, hb, ?_⟩
  rw [hb]
  exact carrier_labels_nought p hp

/-- **(4) And each of the three does carry**: the carrier into the fourth has all labels nought and
takes every member of its copy to a member of the fourth copy. -/
theorem carriers_into_fourth : ∀ p ∈ carryTab, p.2.1 = 3 →
    labels p.2.2 = (0, 0, 0, 0, 0) ∧ ∀ v ∈ cp (lab p.1), v + p.2.2 ∈ cp (lab 3) := by
  intro p hp h
  refine ⟨carrier_labels_nought p hp, fun v hv => ?_⟩
  have := carry_moves p hp v hv
  rwa [h] at this

end Physics.Particles.FourSeats
