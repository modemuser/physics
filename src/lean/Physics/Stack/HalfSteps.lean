import Physics.Particles.FourSeats
import Physics.Tick.DayClosedForm
import Mathlib

/-!
# The two half-steps, a straight line in the stack

**Records:** CRY-259, CRY-271
**Shows:**
- Shown (all proofs; finite checks have their sizes given; no `sorry`, no new axiom, no `native_decide`).**
- §2 The straight line. `halfF_eq`, `halfG_eq` (coordinates). With `X5`, `X4` the sums of mark times count over the five's nodes and the four's nodes (the closing node's count being the frame): `F_X`, `G_X`: for EVERY nine-vector `halfF` sends `(X5, X4)` to `(2 X4 - X5, X4)` and `halfG` sends it to `(X5, 2 X5 - X4)`.
- §3 The frame in the line. `S_eq`: `X5 + X4 = 120 * frame + Wt (E8 part)` with `Wt w = 2 w_0 + 3 w_1 + 4 w_2 + 6 w_3 + 5 w_4 + 4 w_5 + 3 w_6 + 2 w_7` (marks times the node coordinates in the files' numbering; the coordinates of `Nine.wOf`). `frame_straight`: `120 (n_k - n_0) = 2 k f + Wt(start)
- Wt(stand)`, the note's formula without a division. `Wt_bound`: for the 240 roots `Wt` lies in `[-119, 119]`, attained by `θ` and `-θ` (240 cases).
- §4 The day. `Tday = (1, 0, 0, 3, 0, 2, 0, 1)` is half the marks on the four (`Tday_four`), and minus half the marks on the five with the closing root `-θ` (`Tday_five`); `T_pairs`: node by node its pairing with the node's root is plus the mark (nodes 1, 4, 6, 8) or minus the mark (nodes 2, 3, 5, 7), and with the.
**Does not show:**
- That the machine's step is the nine mirrors, done as the five and then the four (NOT shown: a picture, "E8 is just a machine which ticks", CRY-020).
- Which half is first. The statements are for the five first (`alt`); `alt_S` and its companions say what changes when the four is first (the sign of the straight line turns).
- The names: copies 1 to 4 are `lab 0` to `lab 3`, the five labels of a root are `NextCopyNextFrame.labels` (colour from nodes 1 and 3, weak from node 2, hypercharge and charge from `ChargeAbove`): the model's readings, status "our reading".
- The sign for matter: that the copies' members are matter and their negatives mirror members (as `FourSeats`).
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Physics.Stack.HalfSteps

open Physics.E8.Storeys Matrix Physics.E8.Ground
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.Families (lab)
open Physics.Particles.ThreeAndFamilies (rl cp)
open Physics.Particles.ThreeAndTheFourth (nodeOne nodeTwo nodeThree)
open Physics.Stack.Nine (C9 delta mirror9 ofPair wOf frameOf form9 IsRoot9)
open Physics.Stack.NextCopyNextFrame (labels)
open Physics.Particles.FourSeats (seamStep)
open Physics.Tick.DayClosedForm (Sv outE Tvec)

/-! ## §1 Put in: the two half-steps -/

/-- **Put in (the five, as mirrors of E9).** The product of the mirrors of the closing node and of
nodes 7, 5, 2, 3 (indices 8, 6, 4, 1, 2). The order is fixed here; it does not matter. -/
def halfF (v : Fin 9 → ℤ) : Fin 9 → ℤ :=
  mirror9 8 (mirror9 6 (mirror9 4 (mirror9 1 (mirror9 2 v))))

/-- **Put in (the four, as mirrors of E9).** The product of the mirrors of nodes 8, 6, 4 (the hub), 1
(indices 7, 5, 3, 0). -/
def halfG (v : Fin 9 → ℤ) : Fin 9 → ℤ :=
  mirror9 7 (mirror9 5 (mirror9 3 (mirror9 0 v)))

theorem Cv0 (v : Fin 9 → ℤ) : (C9 *ᵥ v) 0 = 2 * v 0 - v 2 := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, CartanMatrix.E] <;> ring
theorem Cv1 (v : Fin 9 → ℤ) : (C9 *ᵥ v) 1 = 2 * v 1 - v 3 := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, CartanMatrix.E] <;> ring
theorem Cv2 (v : Fin 9 → ℤ) : (C9 *ᵥ v) 2 = 2 * v 2 - v 0 - v 3 := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, CartanMatrix.E] <;> ring
theorem Cv3 (v : Fin 9 → ℤ) : (C9 *ᵥ v) 3 = 2 * v 3 - v 1 - v 2 - v 4 := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, CartanMatrix.E] <;> ring
theorem Cv4 (v : Fin 9 → ℤ) : (C9 *ᵥ v) 4 = 2 * v 4 - v 3 - v 5 := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, CartanMatrix.E] <;> ring
theorem Cv5 (v : Fin 9 → ℤ) : (C9 *ᵥ v) 5 = 2 * v 5 - v 4 - v 6 := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, CartanMatrix.E] <;> ring
theorem Cv6 (v : Fin 9 → ℤ) : (C9 *ᵥ v) 6 = 2 * v 6 - v 5 - v 7 := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, CartanMatrix.E] <;> ring
theorem Cv7 (v : Fin 9 → ℤ) : (C9 *ᵥ v) 7 = 2 * v 7 - v 6 - v 8 := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, CartanMatrix.E] <;> ring
theorem Cv8 (v : Fin 9 → ℤ) : (C9 *ᵥ v) 8 = 2 * v 8 - v 7 := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, CartanMatrix.E] <;> ring

theorem mirror9_coord (i k : Fin 9) (v : Fin 9 → ℤ) :
    mirror9 i v k = if k = i then v i - (C9 *ᵥ v) i else v k := by
  unfold mirror9
  by_cases h : k = i
  · subst h; simp
  · simp [h, Pi.single_apply]

/-- **The five, in coordinates.** Each of its nodes' coordinate becomes minus itself plus the
neighbours'; the four's nodes are untouched. -/
theorem halfF_eq (v : Fin 9 → ℤ) : halfF v =
    ![v 0, -v 1 + v 3, -v 2 + v 0 + v 3, v 3, -v 4 + v 3 + v 5, v 5, -v 6 + v 5 + v 7, v 7,
      -v 8 + v 7] := by
  funext k
  fin_cases k <;>
    simp [halfF, mirror9_coord, Cv0, Cv1, Cv2, Cv3, Cv4, Cv5, Cv6, Cv7, Cv8] <;> ring

/-- **The four, in coordinates.** -/
theorem halfG_eq (v : Fin 9 → ℤ) : halfG v =
    ![-v 0 + v 2, v 1, v 2, -v 3 + v 1 + v 2 + v 4, v 4, -v 5 + v 4 + v 6, v 6,
      -v 7 + v 6 + v 8, v 8] := by
  funext k
  fin_cases k <;>
    simp [halfG, mirror9_coord, Cv0, Cv1, Cv2, Cv3, Cv4, Cv5, Cv6, Cv7, Cv8] <;> ring

theorem halfF_invol (v : Fin 9 → ℤ) : halfF (halfF v) = v := by
  funext k
  fin_cases k <;> simp [halfF_eq] <;> ring

theorem halfG_invol (v : Fin 9 → ℤ) : halfG (halfG v) = v := by
  funext k
  fin_cases k <;> simp [halfG_eq] <;> ring

theorem form9_halfF (v : Fin 9 → ℤ) : form9 (halfF v) = form9 v := by
  unfold halfF
  rw [Physics.Stack.Nine.mirror9_form, Physics.Stack.Nine.mirror9_form,
    Physics.Stack.Nine.mirror9_form, Physics.Stack.Nine.mirror9_form,
    Physics.Stack.Nine.mirror9_form]

theorem form9_halfG (v : Fin 9 → ℤ) : form9 (halfG v) = form9 v := by
  unfold halfG
  rw [Physics.Stack.Nine.mirror9_form, Physics.Stack.Nine.mirror9_form,
    Physics.Stack.Nine.mirror9_form, Physics.Stack.Nine.mirror9_form]

/-! ## §2 The straight line -/

/-- The five's weighted count: mark times count over the closing node (mark 1, count = the frame)
and nodes 7, 5, 2, 3. -/
def X5 (v : Fin 9 → ℤ) : ℤ :=
  delta 8 * v 8 + delta 6 * v 6 + delta 4 * v 4 + delta 1 * v 1 + delta 2 * v 2

/-- The four's weighted count: mark times count over nodes 8, 6, 4 (the hub), 1. -/
def X4 (v : Fin 9 → ℤ) : ℤ := delta 7 * v 7 + delta 5 * v 5 + delta 3 * v 3 + delta 0 * v 0

/-- `f`: the four's count minus the five's. -/
def fday (v : Fin 9 → ℤ) : ℤ := X4 v - X5 v

/-- `S`: the two counts added. -/
def S (v : Fin 9 → ℤ) : ℤ := X5 v + X4 v

/-- **The squared marks add to 60 on each set.** -/
theorem marks_sq :
    delta 8 ^ 2 + delta 6 ^ 2 + delta 4 ^ 2 + delta 1 ^ 2 + delta 2 ^ 2 = 60 ∧
      delta 7 ^ 2 + delta 5 ^ 2 + delta 3 ^ 2 + delta 0 ^ 2 = 60 := by
  decide

/-- **The five sends `(X5, X4)` to `(2 X4 - X5, X4)`**, for every nine-vector. -/
theorem F_X (v : Fin 9 → ℤ) : X5 (halfF v) = 2 * X4 v - X5 v ∧ X4 (halfF v) = X4 v := by
  refine ⟨?_, ?_⟩ <;> simp [X5, X4, halfF_eq, delta] <;> ring

/-- **The four sends `(X5, X4)` to `(X5, 2 X5 - X4)`**, for every nine-vector. -/
theorem G_X (v : Fin 9 → ℤ) : X5 (halfG v) = X5 v ∧ X4 (halfG v) = 2 * X5 v - X4 v := by
  refine ⟨?_, ?_⟩ <;> simp [X5, X4, halfG_eq, delta] <;> ring

/-- **Each half-step turns `f` over.** -/
theorem F_f (v : Fin 9 → ℤ) : fday (halfF v) = -fday v := by
  obtain ⟨h1, h2⟩ := F_X v
  unfold fday; rw [h1, h2]; ring

theorem G_f (v : Fin 9 → ℤ) : fday (halfG v) = -fday v := by
  obtain ⟨h1, h2⟩ := G_X v
  unfold fday; rw [h1, h2]; ring

/-- `|f|` is kept by each half-step. -/
theorem F_abs (v : Fin 9 → ℤ) : (fday (halfF v)).natAbs = (fday v).natAbs := by
  rw [F_f, Int.natAbs_neg]

theorem G_abs (v : Fin 9 → ℤ) : (fday (halfG v)).natAbs = (fday v).natAbs := by
  rw [G_f, Int.natAbs_neg]

/-- **The sum moves by `+2 f` under the five** (`f` the value before the step). -/
theorem F_S (v : Fin 9 → ℤ) : S (halfF v) = S v + 2 * fday v := by
  obtain ⟨h1, h2⟩ := F_X v
  unfold S fday; rw [h1, h2]; ring

/-- **The sum moves by `-2 f` under the four** (`f` the value before the step). -/
theorem G_S (v : Fin 9 → ℤ) : S (halfG v) = S v - 2 * fday v := by
  obtain ⟨h1, h2⟩ := G_X v
  unfold S fday; rw [h1, h2]; ring

/-- **Alternate half-steps, the five first**: `k` of them, the five at even places (counting from 0)
and the four at odd ones. -/
def alt : ℕ → (Fin 9 → ℤ) → (Fin 9 → ℤ)
  | 0, v => v
  | k + 1, v => if k % 2 = 0 then halfF (alt k v) else halfG (alt k v)

theorem alt_succ (k : ℕ) (v : Fin 9 → ℤ) :
    alt (k + 1) v = if k % 2 = 0 then halfF (alt k v) else halfG (alt k v) := rfl

/-- **After `k` alternate half-steps `f` is `f` (k even) or `-f` (k odd).** -/
theorem alt_f (k : ℕ) (v : Fin 9 → ℤ) :
    fday (alt k v) = if k % 2 = 0 then fday v else -fday v := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    rw [alt_succ]
    by_cases hk : k % 2 = 0
    · have h1 : ¬ (k + 1) % 2 = 0 := by omega
      rw [if_pos hk, F_f, ih, if_pos hk, if_neg h1]
    · have h1 : (k + 1) % 2 = 0 := by omega
      rw [if_neg hk, G_f, ih, if_neg hk, if_pos h1, neg_neg]

/-- **The straight line.** After `k` alternate half-steps, the five first, `X5 + X4` has moved by
exactly `2 k f`, `f = X4 - X5` at the start. With the four first it is `-2 k f`. -/
theorem alt_S (k : ℕ) (v : Fin 9 → ℤ) : S (alt k v) = S v + 2 * (k : ℤ) * fday v := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    rw [alt_succ]
    by_cases hk : k % 2 = 0
    · have hf : fday (alt k v) = fday v := by rw [alt_f, if_pos hk]
      rw [if_pos hk, F_S, ih, hf]; push_cast; ring
    · have hf : fday (alt k v) = -fday v := by rw [alt_f, if_neg hk]
      rw [if_neg hk, G_S, ih, hf]; push_cast; ring

/-! ## §3 The frame in the line -/

/-- The mark-weighted count of an E8 part: marks `2, 3, 4, 6, 5, 4, 3, 2` times the node
coordinates in the files' numbering. -/
def Wt (w : Fin 8 → ℤ) : ℤ :=
  2 * w 0 + 3 * w 1 + 4 * w 2 + 6 * w 3 + 5 * w 4 + 4 * w 5 + 3 * w 6 + 2 * w 7

/-- **`X5 + X4` is 120 times the frame number plus the mark-weighted count of the E8 part**, for
every nine-vector (`120 = 1 + 119`, the sum of the squared marks over all nine nodes). -/
theorem S_eq (v : Fin 9 → ℤ) : S v = 120 * frameOf v + Wt (wOf v) := by
  simp [S, X5, X4, Wt, wOf, frameOf, delta]; ring

/-- **The frame after `k` alternate half-steps** (the five first), without a division:
`120 (n_k - n_0) = 2 k f + Wt (start) - Wt (stand)`. -/
theorem frame_straight (k : ℕ) (v : Fin 9 → ℤ) :
    120 * (frameOf (alt k v) - frameOf v) =
      2 * (k : ℤ) * fday v + Wt (wOf v) - Wt (wOf (alt k v)) := by
  have h := alt_S k v
  rw [S_eq, S_eq] at h
  linarith

/-- **The weighted count of a root lies in `[-119, 119]`** (240 cases), attained by `θ` and `-θ`. -/
theorem Wt_bound : (∀ h ∈ rl, -119 ≤ Wt h ∧ Wt h ≤ 119) ∧ Wt θ = 119 ∧ Wt (-θ) = -119 := by
  decide +kernel

theorem alt_root (k : ℕ) (v : Fin 9 → ℤ) (hv : IsRoot9 v) : IsRoot9 (alt k v) := by
  induction k with
  | zero => simpa [alt] using hv
  | succ k ih =>
    rw [alt_succ]
    by_cases hk : k % 2 = 0
    · rw [if_pos hk]; unfold IsRoot9 at *; rw [form9_halfF]; exact ih
    · rw [if_neg hk]; unfold IsRoot9 at *; rw [form9_halfG]; exact ih

/-- **A straight line with a wobble of less than one frame.** For every stack root `(r, frame 0)`
and every `k`, the frame number after `k` alternate half-steps satisfies
`|120 n_k - 2 k f - Wt r| <= 119`: a line of slope `f / 60` from the offset `Wt r / 120`, and the
wobble depends only on the name (the E8 part) it stands as. -/
theorem wobble (r : V) (hr : r ∈ rl) (k : ℕ) :
    |120 * frameOf (alt k (ofPair r 0)) - 2 * (k : ℤ) * fday (ofPair r 0) - Wt r| ≤ 119 := by
  have hroot : IsRoot9 (ofPair r 0) := by
    rw [IsRoot9, Physics.Stack.Nine.form9_eq, Physics.Stack.Nine.wOf_ofPair]
    exact Physics.Stack.Nine.root_norm_two r (Physics.Particles.Families.mem_rl.mpr hr)
  have h9 := alt_root k (ofPair r 0) hroot
  have hr' : IsRoot E8 (wOf (alt k (ofPair r 0))) :=
    (Physics.Stack.Nine.root9_iff _).mp h9
  have hmem := Physics.Particles.Families.mem_rl.mp hr'
  have hb := (Wt_bound.1 _ hmem)
  have hs := frame_straight k (ofPair r 0)
  rw [Physics.Stack.Nine.frameOf_ofPair, Physics.Stack.Nine.wOf_ofPair] at hs
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]

/-! ## §4 The day -/

/-- **Put in (read from the note).** The day's direction of the five-then-four run: half the marks on
the four's roots, in node coefficients (nodes 1 to 8). -/
def Tday : V := ![1, 0, 0, 3, 0, 2, 0, 1]

/-- **(3)** `Tday` is half the marks on the four's roots (nodes 8, 6, 4, 1: marks 2, 4, 6, 2). -/
theorem Tday_four : (2 : ℤ) • Tday = ![2, 0, 0, 6, 0, 4, 0, 2] := by decide +kernel

/-- **(3)** And minus half the marks on the five's roots, the closing root being `-θ` (as an E8 part):
the E8 parts of the five's nine roots weighted by their marks add up to `-2 Tday`. -/
theorem Tday_five : (![0, 3, 4, 0, 5, 0, 3, 0] : V) - θ = -((2 : ℤ) • Tday) := by decide +kernel

/-- **(3) Each node's root pairs with `Tday` to plus its mark (nodes 1, 4, 6, 8) or minus its mark
(nodes 2, 3, 5, 7); the closing root `-θ` to minus its mark 1; and the square is 30.** -/
theorem T_pairs :
    (∀ j : Fin 8, (j = 0 ∨ j = 3 ∨ j = 5 ∨ j = 7 →
        pairD (Pi.single j 1) Tday = delta j.castSucc) ∧
      (j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 6 → pairD (Pi.single j 1) Tday = -delta j.castSucc)) ∧
    pairD (-θ) Tday = -delta 8 ∧ pairD Tday Tday = 30 := by
  decide +kernel


/-- The E8 part of the five, on E8 vectors (read off `halfF_eq`: every nine-vector `(h, n)` goes to
`(Fe h, n + h_7)`). -/
def Fe (h : V) : V :=
  ![h 0 - 2 * h 7, -h 1 + h 3 - 3 * h 7, h 0 - h 2 + h 3 - 4 * h 7, h 3 - 6 * h 7,
    h 3 - h 4 + h 5 - 5 * h 7, h 5 - 4 * h 7, h 5 - h 6 - 2 * h 7, -h 7]

/-- The E8 part of the four: `(h, n)` goes to `(Ge h, n)`. -/
def Ge (h : V) : V :=
  ![-h 0 + h 2, h 1, h 2, h 1 + h 2 - h 3 + h 4, h 4, h 4 - h 5 + h 6, h 6, h 6 - h 7]

/-- **The five on `(h, n)`: the E8 part `Fe h`, the frame number moves by `h_7`.** -/
theorem halfF_ofPair (h : V) (n : ℤ) : halfF (ofPair h n) = ofPair (Fe h) (n + h 7) := by
  funext k
  fin_cases k <;> simp [halfF_eq, ofPair, Fe] <;> ring

/-- **The four on `(h, n)`: the E8 part `Ge h`, the frame number kept.** -/
theorem halfG_ofPair (h : V) (n : ℤ) : halfG (ofPair h n) = ofPair (Ge h) n := by
  funext k
  fin_cases k <;> simp [halfG_eq, ofPair, Ge] <;> ring

/-- **(3) Both half-steps' E8 parts send `Tday` to its opposite.** -/
theorem T_turned : Fe Tday = -Tday ∧ Ge Tday = -Tday := by decide +kernel

/-- **(3) For every nine-vector `(h, n)` carrying `Tday` the two half-steps turn the E8 part over**
(and the five moves the frame by `Tday_7 = 1`, the four by nothing). -/
theorem T_turned_stack (n : ℤ) :
    halfF (ofPair Tday n) = ofPair (-Tday) (n + 1) ∧ halfG (ofPair Tday n) = ofPair (-Tday) n := by
  rw [halfF_ofPair, halfG_ofPair, T_turned.1, T_turned.2]
  simp [Tday]

/-- **(3) The vector `Tday` is the day of an orientation of the nine mirrors** in `DayClosedForm`'s
sense: `Sv e = 2 Tday` for the signs `e` below (the order of the eight joins 1-3, 3-4, 4-2, 4-5, 5-6,
6-7, 7-8, closing-8). -/
def eFour : Fin 8 → ℤ := ![1, -1, 1, 1, -1, 1, -1, -1]

theorem Tday_orientation : Sv eFour = (2 : ℤ) • Tday := by decide +kernel

/-- It differs from the order out from the hub (`outE`) at exactly three joins: 1-3, 5-6, 7-8. -/
theorem e_vs_outE : ∀ i : Fin 8, eFour i = outE i ↔ ¬ (i = 0 ∨ i = 4 ∨ i = 6) := by decide

/-- The day out from the hub also has square 30 (the same kind of vector, another orientation). -/
theorem pairD_Tvec : pairD Tvec Tvec = 30 := by decide +kernel

/-- **(3) The frame count `f` is the pairing of the E8 part with `Tday`**, for every nine-vector. -/
theorem f_eq_pair (v : Fin 9 → ℤ) : fday v = pairD (wOf v) Tday := by
  simp [fday, X4, X5, delta, wOf, pairD, Tday]; ring

/-! ### Thirty double half-steps -/

/-- The matrix of one double half-step, the five then the four, on nine whole numbers. -/
def ML : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0;
     1, -1, -1, 2, -1, 1, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0;
     0, 0, 0, 1, -1, 1, -1, 1, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0;
     0, 0, 0, 0, 0, 1, -1, 1, -1;
     0, 0, 0, 0, 0, 0, 0, 1, -1]

theorem halfD_eq (v : Fin 9 → ℤ) : halfG (halfF v) = ML *ᵥ v := by
  funext k
  fin_cases k <;> simp [halfF_eq, halfG_eq, ML, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- `f` as nine whole numbers: plus the four's marks, minus the five's marks. -/
def fvec : Fin 9 → ℤ := ![2, -3, -4, 6, -5, 4, -3, 2, -1]

/-- The matrix `1 + delta ⊗ f`. -/
def P30 : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j => (if i = j then (1 : ℤ) else 0) + delta i * fvec j

/-- **(3) Thirty double half-steps are the identity plus `delta ⊗ f`** (a matrix identity on nine
whole numbers, `decide +kernel`). -/
theorem ML_thirty : ML ^ 30 = P30 := by decide +kernel

theorem P30_mulVec (v : Fin 9 → ℤ) : P30 *ᵥ v = v + fday v • delta := by
  funext k
  fin_cases k <;>
    simp [P30, mulVec, dotProduct, Fin.sum_univ_succ, fvec, delta, fday, X4, X5] <;> ring

/-- `k` double half-steps, as iterates of the matrix. -/
def dstep (v : Fin 9 → ℤ) : Fin 9 → ℤ := ML *ᵥ v

theorem alt_double (m : ℕ) (v : Fin 9 → ℤ) : alt (2 * m) v = dstep^[m] v := by
  induction m with
  | zero => simp [alt]
  | succ m ih =>
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m + 1) % 2 ≠ 0 := by omega
    have h3 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [h3, alt_succ, if_neg h2, alt_succ, if_pos h1, ih, Function.iterate_succ_apply', dstep,
      ← halfD_eq]

theorem dstep_pow (m : ℕ) (v : Fin 9 → ℤ) : dstep^[m] v = (ML ^ m) *ᵥ v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, dstep, Matrix.mulVec_mulVec, pow_succ']

/-- **(3) Thirty double half-steps (sixty half-steps, the five first) move every nine-vector by
`f(v)` times `delta`**: the E8 part returns and the frame number moves by
`f(v) = <E8 part, Tday>`. -/
theorem thirty (v : Fin 9 → ℤ) : alt 60 v = v + fday v • delta := by
  have h := alt_double 30 v
  rw [dstep_pow, ML_thirty, P30_mulVec] at h
  exact h

theorem thirty_E8 (v : Fin 9 → ℤ) : wOf (alt 60 v) = wOf v := by
  rw [thirty, Physics.Stack.Nine.wOf_add, Physics.Stack.Nine.wOf_smul,
    Physics.Stack.Nine.wOf_delta, smul_zero, add_zero]

theorem thirty_frame (v : Fin 9 → ℤ) :
    frameOf (alt 60 v) = frameOf v + pairD (wOf v) Tday := by
  rw [thirty, Physics.Stack.Nine.frameOf_add, Physics.Stack.Nine.frameOf_smul,
    Physics.Stack.Nine.frameOf_delta, f_eq_pair]
  ring

/-- **(3) The order is exactly thirty on E8 parts**: the E8 part of `(-θ, 0)` does not come back after
any `k` double half-steps with `0 < k < 30` (29 cases), and it does after thirty (`thirty_E8`). -/
theorem order_thirty :
    ∀ k ∈ List.range 30, k ≠ 0 →
      wOf (dstep^[k] (ofPair (-θ) 0)) ≠ wOf (ofPair (-θ) 0) := by
  decide +kernel

/-! ## §5 The five on members -/

theorem Fe_neg (h : V) : Fe (-h) = -Fe h := by
  funext k
  fin_cases k <;> simp [Fe] <;> ring

/-- **Put in (read from the computation).** The copy the five carries copy `i` to: 1 with 2, 3
with 4. -/
def swapCopy : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- **(4) The five sends each member of copies 1, 2, 3, 4 to a member of copies 2, 1, 4, 3**, and
the frame step `h_7` is `seamStep` = 0, 0, +1, -1 (finite check: 4 x 16 = 64 members). -/
theorem five_members : ∀ i : Fin 4, ∀ v ∈ cp (lab i),
    Fe v ∈ cp (lab (swapCopy i)) ∧ v 7 = seamStep i := by
  decide +kernel

/-- **(4) As stack roots, at every frame `n`.** -/
theorem five_stack : ∀ i : Fin 4, ∀ v ∈ cp (lab i), ∀ n : ℤ,
    halfF (ofPair v n) = ofPair (Fe v) (n + seamStep i) ∧ Fe v ∈ cp (lab (swapCopy i)) := by
  intro i v hv n
  obtain ⟨h1, h2⟩ := five_members i v hv
  refine ⟨?_, h1⟩
  rw [halfF_ofPair, h2]

/-- **(4) Mirror members go the other way in the frame**: the negative of a member at frame `n`
goes to the negative of the partner at frame `n - step`. -/
theorem five_mirror_members : ∀ i : Fin 4, ∀ v ∈ cp (lab i), ∀ n : ℤ,
    halfF (ofPair (-v) n) = ofPair (-(Fe v)) (n - seamStep i) := by
  intro i v hv n
  obtain ⟨_, h2⟩ := five_members i v hv
  rw [halfF_ofPair, Fe_neg]
  simp [h2, sub_eq_add_neg]

/-- **(4) What the five does to the labels, for every E8 vector (algebra).** The weak label (the
pairing with node 2's root) turns over; the colour pair (the pairings with nodes 1 and 3) goes to
`(c1 + c2, -c2)`, the swap of colours 1 and 2 (the first colour, `c2 = 0`, is kept). -/
theorem labels_colour_weak (h : V) :
    (labels (Fe h)).1 = (labels h).1 + (labels h).2.1 ∧
      (labels (Fe h)).2.1 = -(labels h).2.1 ∧
      (labels (Fe h)).2.2.1 = -(labels h).2.2.1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [labels, pairD, Fe, nodeOne, nodeTwo, nodeThree] <;> ring

/-- **(4) Hypercharge and charge on the 64 members** (finite check). With `weak` the weak label,
`hyp` the hypercharge label and `q` three times the charge: a doublet (`weak` not nought) keeps `hyp`
and `q` moves by `-3 weak`; a singlet (`weak` nought) has `q` move by exactly plus or minus 3 and
`hyp` by twice that. -/
theorem members_hyp_charge : ∀ i : Fin 4, ∀ v ∈ cp (lab i),
    ((labels v).2.2.1 ≠ 0 →
      (labels (Fe v)).2.2.2.1 = (labels v).2.2.2.1 ∧
        (labels (Fe v)).2.2.2.2 = (labels v).2.2.2.2 - 3 * (labels v).2.2.1) ∧
    ((labels v).2.2.1 = 0 →
      (labels (Fe v)).2.2.2.1 = (labels v).2.2.2.1 +
          2 * ((labels (Fe v)).2.2.2.2 - (labels v).2.2.2.2) ∧
        ((labels (Fe v)).2.2.2.2 - (labels v).2.2.2.2 = 3 ∨
          (labels (Fe v)).2.2.2.2 - (labels v).2.2.2.2 = -3)) := by
  decide +kernel

/-- **(4) So every member's charge changes by exactly one whole unit** (three in the label). -/
theorem members_charge_unit : ∀ i : Fin 4, ∀ v ∈ cp (lab i),
    (labels (Fe v)).2.2.2.2 - (labels v).2.2.2.2 = 3 ∨
      (labels (Fe v)).2.2.2.2 - (labels v).2.2.2.2 = -3 := by
  decide +kernel

/-! ## §6 Only the five counts frames -/

/-- **(5) The four keeps every frame number** (every nine-vector). -/
theorem G_keeps_frame (v : Fin 9 → ℤ) : frameOf (halfG v) = frameOf v := by
  simp [halfG_eq, frameOf]

/-- **(5) The five moves the frame number by the count on node 8**, every nine-vector. -/
theorem F_moves_frame (v : Fin 9 → ℤ) : frameOf (halfF v) = frameOf v + wOf v 7 := by
  simp [halfF_eq, frameOf, wOf]; ring

/-- **(5) That count is the pairing of the E8 part with the top root `θ`.** -/
theorem F_step_is_top (v : Fin 9 → ℤ) : frameOf (halfF v) = frameOf v + pairD (wOf v) θ := by
  rw [F_moves_frame, ← Physics.Stack.NextCopyNextFrame.roof_pair_eq,
    Physics.Stack.Nine.pair_theta]

/-- **(5) Restated from `FourSeats`**: on the 240 roots the step is nought for 126, plus one for 56,
minus one for 56, plus two for `θ` and minus two for `-θ`; 114 move at each five-half. -/
theorem seam_restated :
    (rl.filter fun h => pairD h θ ≠ 0).length = 114 ∧
    (rl.filter fun h => pairD h θ = 1).length = 56 ∧
    (rl.filter fun h => pairD h θ = -1).length = 56 ∧
    (∀ h ∈ rl, (pairD h θ = 2 ↔ h = θ)) ∧ (∀ h ∈ rl, (pairD h θ = -2 ↔ h = -θ)) ∧
    (∀ h ∈ rl, pairD h θ = -2 ∨ pairD h θ = -1 ∨ pairD h θ = 0 ∨ pairD h θ = 1 ∨
      pairD h θ = 2) :=
  Physics.Particles.FourSeats.seam_counts

/-- **(5) Restated from `LineOfSix`**: one mirror in a node of E8 keeps the frame number; the
closing node's mirror is the top root's mirror and a frame step by the pairing with `θ`. -/
theorem step_is_node_mirrors (j : Fin 8) (h : V) (n : ℤ) :
    Physics.Tick.HopAndDay.mirrorR (ofPair (Pi.single j 1) 0) (ofPair h n) =
        ofPair (Physics.Stack.LineOfSix.mir (Pi.single j 1) h) n ∧
      Physics.Tick.HopAndDay.mirrorR (ofPair (-θ) 1) (ofPair h n) =
        ofPair (Physics.Stack.LineOfSix.mir θ h) (n + pairD h θ) :=
  ⟨Physics.Stack.LineOfSix.node_mirrors_keep_frames j h n,
    Physics.Stack.LineOfSix.closing_frame h n⟩

end Physics.Stack.HalfSteps
