import Physics.Particles.Families
import Physics.Stack.Turn

/-!
# Does the arrow split a copy of the sixteen from its mirror?

**Records:** CRY-058
**Shows:**
- The mirror always moves opposite (`moves_neg`, `mirror_flips`, `frame_shift`).
- The day's shift `beta` of `Physics/Turn` splits NO copy: in each of the eight copies, sixteen values go from negative to positive (`table_dBeta`, `beta_mixed`, `day_splits_no_copy`); the copies' net sums are -24, 24, -8, 8, 8, -8, 24, -24 (`beta_net`), 2 against 2 on the model's four.
- Fundamental directions: `fund k` with `pair v (fund k) = v k` (`pair_fund`: E8's matrix is its own integer inverse's partner). The top root `theta` is `fund 7`, the hub's direction is `fund 3`.
- The verdict tables (`verdicts_*`, sixteen values each in `table_*`) for the day `beta`, the hub direction, the closing direction (`-theta`), the top root, and nodes 6 and 7: forward = all sixteen above nought, back = all below, stay = all nought, weak = one sign with some nought, mixed = both signs.
- Dominant directions (pairing at least nought with every node) carry every copy of positive roots weakly forward and its mirror weakly back (`dominant_splits`): a root whose node-6 coefficient is positive is a positive root (`pos_of_c5`), so a copy of the sixteen is wholly of positive or wholly of negative roots.
**Does not show:**
- `Matter`, `Family` (our reading: forward along the straight is what we call matter, the three carried forward are the families); `arrowDirection`: which direction the arrow shifts along. NOT shown: that the machine's day shifts along such a direction, or which one; the day `beta` does not (item 2).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ArrowSplits

open Matrix Physics.E8.Storeys Physics.E8.Ground Physics.Particles.Families
open Physics.E8.Roof (pair closing)
open Physics.Stack.Nine (E8inv ofPair wOf frameOf shiftBy delta)

/-! ## §0 Directions and what they move -/

/-- A direction `d` (a whole vector of E8) moves the frame count of a root by `pair root d`.
(Plain meaning of the shift by a root in `Nine.shiftBy`.) -/
def moves (d α : Fin 8 → ℤ) : ℤ := pair α d

theorem moves_neg (d α : Fin 8 → ℤ) : moves d (-α) = -moves d α := by
  simp [moves, pair, neg_dotProduct]

theorem pair_add_right (v a b : Fin 8 → ℤ) : pair v (a + b) = pair v a + pair v b := by
  simp [pair, Matrix.mulVec_add, dotProduct_add]

theorem pair_smul_right' (k : ℤ) (v a : Fin 8 → ℤ) : pair v (k • a) = k * pair v a :=
  Physics.Stack.Nine.pair_smul_right k v a

theorem pair_neg_right (v d : Fin 8 → ℤ) : pair v (-d) = -pair v d := by
  simp [pair, Matrix.mulVec_neg, dotProduct_neg]

/-- The frame count after the shift by `d` of the root `alpha` at frame `n`: `n + pair alpha d`. -/
theorem frame_shift (d α : Fin 8 → ℤ) (n : ℤ) :
    frameOf (shiftBy d (ofPair α n)) = n + moves d α := by
  unfold shiftBy moves
  rw [Physics.Stack.Nine.wOf_ofPair]
  simp [frameOf, ofPair, delta]

/-- The listed roots with triple `t` (the certified list of 240, filtered). -/
def copyList (t : Trip) : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun v => decide (trip v = t)

theorem mem_copyList {t : Trip} {v : Fin 8 → ℤ} : v ∈ Copy t ↔ v ∈ copyList t := by
  unfold copyList Copy
  rw [List.mem_filter, ← mem_rl]
  simp

/-- A copy and its mirror move opposite ways, root by root and as wholes. -/
theorem mirror_flips (d : Fin 8 → ℤ) (t : Trip) :
    ((∀ v ∈ Copy t, 0 < moves d v) ↔ (∀ v ∈ Copy (-t), moves d v < 0)) ∧
    ((∀ v ∈ Copy t, moves d v < 0) ↔ (∀ v ∈ Copy (-t), 0 < moves d v)) := by
  rw [copy_neg_eq]
  constructor <;> constructor
  · intro h w ⟨v, hv, hw⟩
    subst hw; have := h v hv; rw [moves_neg]; omega
  · intro h v hv
    have := h (-v) ⟨v, hv, rfl⟩; rw [moves_neg] at this; omega
  · intro h w ⟨v, hv, hw⟩
    subst hw; have := h v hv; rw [moves_neg]; omega
  · intro h v hv
    have := h (-v) ⟨v, hv, rfl⟩; rw [moves_neg] at this; omega

/-! ## §1 The sixteen values, and verdicts -/

/-- The values of the shift along `d` on the roots of a copy, in the order of the certified list. -/
def vals (d : Fin 8 → ℤ) (t : Trip) : List ℤ := (copyList t).map fun v => pair v d

/-- The same values sorted upwards. -/
def sortedVals (d : Fin 8 → ℤ) (t : Trip) : List ℤ := (vals d t).insertionSort (· ≤ ·)

/-- How a direction moves a whole copy. `fwd`: all values above nought; `back`: all below; `stay`:
all nought; `weakFwd`: none below, some nought and some above; `weakBack`: the mirror of that;
`mixed`: values of both signs. -/
inductive Verdict
  | fwd | weakFwd | stay | weakBack | back | mixed
  deriving DecidableEq

/-- The verdict on a list of values. -/
def verdict (l : List ℤ) : Verdict :=
  if l.all (fun x => decide (0 < x)) then Verdict.fwd
  else if l.all (fun x => decide (x = 0)) then Verdict.stay
  else if l.all (fun x => decide (x < 0)) then Verdict.back
  else if l.all (fun x => decide (0 ≤ x)) then Verdict.weakFwd
  else if l.all (fun x => decide (x ≤ 0)) then Verdict.weakBack
  else Verdict.mixed

/-- The day's shift of `Storeys/Turn`. -/
abbrev dBeta : Fin 8 → ℤ := Physics.Stack.Turn.beta

/-- The fundamental direction of node `k + 1`: `E8inv` applied to the unit vector of node `k`. -/
def fund (k : Fin 8) : Fin 8 → ℤ := E8inv *ᵥ Pi.single k 1

theorem E8_mul_inv : E8 * E8inv = 1 := by decide +kernel

/-- Pairing a vector with `fund k` reads off its coefficient on node `k + 1`. -/
theorem pair_fund (k : Fin 8) (v : Fin 8 → ℤ) : pair v (fund k) = v k := by
  unfold pair fund
  rw [Matrix.mulVec_mulVec, E8_mul_inv, Matrix.one_mulVec, dotProduct_single, mul_one]

/-- The hub's own direction: pairs to 1 with node 4 and nought with the other nodes. -/
abbrev dHub : Fin 8 → ℤ := fund 3
/-- The direction of node 6, 7, 8. -/
abbrev d6 : Fin 8 → ℤ := fund 5
abbrev d7 : Fin 8 → ℤ := fund 6
/-- The top root `theta` (it is node 8's direction, `fund_seven`). -/
abbrev dTop : Fin 8 → ℤ := θ
/-- The closing direction: the closing node's root, `-theta`. -/
abbrev dClose : Fin 8 → ℤ := closing

theorem fund_seven : fund 7 = θ := by decide +kernel
theorem fund_five : fund 5 = ![6, 9, 12, 18, 15, 12, 8, 4] := by decide +kernel
theorem fund_six : fund 6 = ![4, 6, 8, 12, 10, 8, 6, 3] := by decide +kernel
theorem fund_three : fund 3 = ![10, 15, 20, 30, 24, 18, 12, 6] := by decide +kernel

theorem table_dBeta :
    eight.map (sortedVals dBeta) =
      [[-6, -5, -4, -4, -3, -3, -2, -2, -1, -1, 0, 0, 1, 1, 2, 3], [-3, -2, -1, -1, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 6], [-5, -4, -3, -3, -2, -2, -1, -1, 0, 0, 1, 1, 2, 2, 3, 4], [-4, -3, -2, -2, -1, -1, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5], [-4, -3, -2, -2, -1, -1, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5], [-5, -4, -3, -3, -2, -2, -1, -1, 0, 0, 1, 1, 2, 2, 3, 4], [-3, -2, -1, -1, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 6], [-6, -5, -4, -4, -3, -3, -2, -2, -1, -1, 0, 0, 1, 1, 2, 3]] := by
  decide +kernel

theorem verdicts_dBeta :
    eight.map (fun t => verdict (vals dBeta t)) =
      [Verdict.mixed, Verdict.mixed, Verdict.mixed, Verdict.mixed, Verdict.mixed, Verdict.mixed, Verdict.mixed, Verdict.mixed] := by
  decide +kernel

theorem table_dHub :
    eight.map (sortedVals dHub) =
      [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3], [-3, -3, -2, -2, -2, -2, -2, -2, -1, -1, -1, -1, -1, -1, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3], [-3, -3, -2, -2, -2, -2, -2, -2, -1, -1, -1, -1, -1, -1, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3], [-3, -3, -2, -2, -2, -2, -2, -2, -1, -1, -1, -1, -1, -1, 0, 0], [-6, -6, -5, -5, -5, -5, -5, -5, -4, -4, -4, -4, -4, -4, -3, -3], [3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6]] := by
  decide +kernel

theorem verdicts_dHub :
    eight.map (fun t => verdict (vals dHub t)) =
      [Verdict.weakFwd, Verdict.weakBack, Verdict.weakFwd, Verdict.weakBack, Verdict.weakFwd, Verdict.weakBack, Verdict.back, Verdict.fwd] := by
  decide +kernel

theorem table_d6 :
    eight.map (sortedVals d6) =
      [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], [-3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]] := by
  decide +kernel

theorem verdicts_d6 :
    eight.map (fun t => verdict (vals d6 t)) =
      [Verdict.fwd, Verdict.back, Verdict.fwd, Verdict.back, Verdict.fwd, Verdict.back, Verdict.back, Verdict.fwd] := by
  decide +kernel

theorem table_d7 :
    eight.map (sortedVals d7) =
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], [-2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]] := by
  decide +kernel

theorem verdicts_d7 :
    eight.map (fun t => verdict (vals d7 t)) =
      [Verdict.stay, Verdict.stay, Verdict.fwd, Verdict.back, Verdict.fwd, Verdict.back, Verdict.back, Verdict.fwd] := by
  decide +kernel

theorem table_dTop :
    eight.map (sortedVals dTop) =
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]] := by
  decide +kernel

theorem verdicts_dTop :
    eight.map (fun t => verdict (vals dTop t)) =
      [Verdict.stay, Verdict.stay, Verdict.stay, Verdict.stay, Verdict.fwd, Verdict.back, Verdict.back, Verdict.fwd] := by
  decide +kernel

theorem table_dClose :
    eight.map (sortedVals dClose) =
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]] := by
  decide +kernel

theorem verdicts_dClose :
    eight.map (fun t => verdict (vals dClose t)) =
      [Verdict.stay, Verdict.stay, Verdict.stay, Verdict.stay, Verdict.back, Verdict.fwd, Verdict.fwd, Verdict.back] := by
  decide +kernel

/-- The day's shift splits no copy: every one of the eight copies has roots moved back and roots
moved forward. -/
theorem beta_mixed : ∀ t ∈ eight, (∃ v ∈ copyList t, pair v dBeta < 0) ∧
    ∃ v ∈ copyList t, 0 < pair v dBeta := by
  decide +kernel

/-- The net of each copy under the day's shift (sum of its sixteen values): (-24, 24, -8, 8, 8, -8,
24, -24) in the order of `eight`; on the tower's four (1,0,0), (1,1,0), (1,1,1), (-3,-2,-1) it is
-24, -8, 8, 24 (two against two). -/
theorem beta_net : eight.map (fun t => (vals dBeta t).sum) = [-24, 24, -8, 8, 8, -8, 24, -24] := by
  decide +kernel

/-- Along the straight, a day (thirty nine-turns) carries part of every copy forward and part of it
back: no copy of the sixteen moves as a whole under the day. -/
theorem day_splits_no_copy : ∀ t ∈ eight, ∀ n : ℤ,
    (∃ v ∈ Copy t, frameOf (Physics.Stack.Turn.step9^[30] (ofPair v n)) < n) ∧
    ∃ v ∈ Copy t, n < frameOf (Physics.Stack.Turn.step9^[30] (ofPair v n)) := by
  intro t ht n
  obtain ⟨⟨a, ha, hneg⟩, ⟨b, hb, hpos⟩⟩ := beta_mixed t ht
  have hneg' : pair a Physics.Stack.Turn.beta < 0 := hneg
  have hpos' : 0 < pair b Physics.Stack.Turn.beta := hpos
  refine ⟨⟨a, mem_copyList.2 ha, ?_⟩, ⟨b, mem_copyList.2 hb, ?_⟩⟩
  · rw [(Physics.Stack.Turn.thirty_on_root a n).2]; omega
  · rw [(Physics.Stack.Turn.thirty_on_root b n).2]; omega

/-! ## §2 The upper three directions are constant on a copy -/

/-- On a root of a copy with triple `t`, the shift along node 6's direction is `t.1`, along node
7's `t.2.1`, along node 8's `t.2.2`. -/
theorem pair_fund_upper {t : Trip} {v : Fin 8 → ℤ} (hv : v ∈ Copy t) :
    pair v (fund 5) = t.1 ∧ pair v (fund 6) = t.2.1 ∧ pair v (fund 7) = t.2.2 := by
  rw [pair_fund, pair_fund, pair_fund]
  have h := hv.2
  simp only [trip, ceiling] at h
  exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩

/-- "A copy of the sixteen with upper triple (a, b, c) moves under the shift along node 6's
direction by `a` for every one of its sixteen roots, and its mirror by `-a`." -/
theorem copy_moves_node6 (t : Trip) :
    (∀ v ∈ Copy t, moves (fund 5) v = t.1) ∧ (∀ v ∈ Copy (-t), moves (fund 5) v = -t.1) := by
  refine ⟨fun v hv => (pair_fund_upper hv).1, fun v hv => ?_⟩
  have := (pair_fund_upper hv).1; simpa [moves] using this

theorem copy_moves_node7 (t : Trip) :
    (∀ v ∈ Copy t, moves (fund 6) v = t.2.1) ∧ (∀ v ∈ Copy (-t), moves (fund 6) v = -t.2.1) := by
  refine ⟨fun v hv => (pair_fund_upper hv).2.1, fun v hv => ?_⟩
  have := (pair_fund_upper hv).2.1; simpa [moves] using this

theorem copy_moves_node8 (t : Trip) :
    (∀ v ∈ Copy t, moves (fund 7) v = t.2.2) ∧ (∀ v ∈ Copy (-t), moves (fund 7) v = -t.2.2) := by
  refine ⟨fun v hv => (pair_fund_upper hv).2.2, fun v hv => ?_⟩
  have := (pair_fund_upper hv).2.2; simpa [moves] using this

/-- The direction `a * fund 5 + b * fund 6 + c * fund 7`. -/
def up (a b c : ℤ) : Fin 8 → ℤ := a • fund 5 + b • fund 6 + c • fund 7

/-- Along `up a b c` every root of the copy with triple `t` moves by `a t1 + b t2 + c t3`. -/
theorem copy_moves_up (a b c : ℤ) {t : Trip} {v : Fin 8 → ℤ} (hv : v ∈ Copy t) :
    moves (up a b c) v = a * t.1 + b * t.2.1 + c * t.2.2 := by
  obtain ⟨h5, h6, h7⟩ := pair_fund_upper hv
  unfold moves up
  rw [pair_add_right, pair_add_right, pair_smul_right', pair_smul_right', pair_smul_right', h5, h6,
    h7]

/-! ## §3 Dominant directions: positive copies go forward, weakly -/

/-- A direction is dominant when it pairs at least nought with every node. -/
def Dominant (d : Fin 8 → ℤ) : Prop := ∀ i, 0 ≤ (E8 *ᵥ d) i

theorem dominant_fund (k : Fin 8) : Dominant (fund k) := by
  intro i
  unfold fund
  rw [Matrix.mulVec_mulVec, E8_mul_inv, Matrix.one_mulVec]
  by_cases h : i = k <;> simp [Pi.single_apply, h]

/-- A root whose node-6 coefficient is above (below) nought has all coefficients above (below)
or equal to nought: it is a positive (negative) root. -/
theorem pos_of_c5 : ∀ v ∈ rootList (k := 8) P8,
    (0 < v 5 → ∀ i, 0 ≤ v i) ∧ (v 5 < 0 → ∀ i, v i ≤ 0) := by
  decide +kernel

theorem pair_eq_sum (v d : Fin 8 → ℤ) : pair v d = ∑ i, v i * (E8 *ᵥ d) i := rfl

/-- For a dominant direction and a root with no negative coefficient, the shift is at least what
the three upper coefficients give. -/
theorem dominant_lower {d v : Fin 8 → ℤ} (hd : Dominant d) (hv : ∀ i, 0 ≤ v i) :
    v 5 * (E8 *ᵥ d) 5 + v 6 * (E8 *ᵥ d) 6 + v 7 * (E8 *ᵥ d) 7 ≤ pair v d := by
  rw [pair_eq_sum, Fin.sum_univ_eight]
  have h0 := mul_nonneg (hv 0) (hd 0)
  have h1 := mul_nonneg (hv 1) (hd 1)
  have h2 := mul_nonneg (hv 2) (hd 2)
  have h3 := mul_nonneg (hv 3) (hd 3)
  have h4 := mul_nonneg (hv 4) (hd 4)
  linarith

theorem dominant_nonneg {d v : Fin 8 → ℤ} (hd : Dominant d) (hv : ∀ i, 0 ≤ v i) : 0 ≤ pair v d := by
  rw [pair_eq_sum]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hd i)

/-- **A dominant direction splits the eight copies into the four of positive roots (carried
forward, weakly) and their four mirrors (carried back, weakly)**; strictly forward where the
three upper coefficients of the direction give a positive value on the triple. -/
theorem dominant_splits {d : Fin 8 → ℤ} (hd : Dominant d) : ∀ t ∈ eight,
    (0 < t.1 → ∀ v ∈ Copy t, 0 ≤ moves d v ∧
      (0 < t.1 * (E8 *ᵥ d) 5 + t.2.1 * (E8 *ᵥ d) 6 + t.2.2 * (E8 *ᵥ d) 7 → 0 < moves d v)) ∧
    (t.1 < 0 → ∀ v ∈ Copy t, moves d v ≤ 0 ∧
      (t.1 * (E8 *ᵥ d) 5 + t.2.1 * (E8 *ᵥ d) 6 + t.2.2 * (E8 *ᵥ d) 7 < 0 → moves d v < 0)) := by
  intro t ht
  constructor
  · intro hp v hv
    have h5 : v 5 = t.1 := congrArg Prod.fst hv.2
    have h6 : v 6 = t.2.1 := congrArg (fun p => p.2.1) hv.2
    have h7 : v 7 = t.2.2 := congrArg (fun p => p.2.2) hv.2
    have hpos := (pos_of_c5 v (mem_rl.1 hv.1)).1 (by omega)
    have h := dominant_lower hd hpos
    rw [h5, h6, h7] at h
    refine ⟨dominant_nonneg hd hpos, fun hh => ?_⟩
    unfold moves; omega
  · intro hn v hv
    have h5 : v 5 = t.1 := congrArg Prod.fst hv.2
    have h6 : v 6 = t.2.1 := congrArg (fun p => p.2.1) hv.2
    have h7 : v 7 = t.2.2 := congrArg (fun p => p.2.2) hv.2
    have hneg := (pos_of_c5 v (mem_rl.1 hv.1)).2 (by omega)
    have hd' : Dominant d := hd
    have hneg' : ∀ i, 0 ≤ (-v) i := fun i => by have := hneg i; simp; omega
    have h := dominant_lower hd' hneg'
    have e : pair (-v) d = -pair v d := by simp [pair, neg_dotProduct]
    have hs : ∀ j : Fin 8, (-v) j = -v j := fun j => rfl
    rw [e, hs, hs, hs, h5, h6, h7] at h
    have hz := dominant_nonneg hd hneg'
    rw [e] at hz
    refine ⟨by unfold moves; omega, fun hh => ?_⟩
    unfold moves; nlinarith

/-! ## §4 Whatever the direction, the tower's four are never all one way -/

/-- The shift along `d` as an additive map, so Families' one-sided-charge theorem applies. -/
def dirHom (d : Fin 8 → ℤ) : (Fin 8 → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun v => pair v d) (by intro a b; simp [pair, add_dotProduct])

/-- No direction carries all four of the tower's copies wholly forward (Families, restated). -/
theorem no_all_forward (d : Fin 8 → ℤ) :
    ¬ ∀ i : Fin 4, ∀ v ∈ Copy (lab i), 0 < moves d v :=
  fun h => no_one_sided_16 (dirHom d) (fun j v hv => h j v hv)

/-- Nor all four wholly back. -/
theorem no_all_backward (d : Fin 8 → ℤ) :
    ¬ ∀ i : Fin 4, ∀ v ∈ Copy (lab i), moves d v < 0 := by
  intro h
  apply no_all_forward (-d)
  intro i v hv
  have := h i v hv
  unfold moves at *
  rw [pair_neg_right]; omega

/-- If three of the four are wholly forward, the fourth has a root going back. -/
theorem three_one_back (d : Fin 8 → ℤ) (i : Fin 4)
    (h : ∀ j : Fin 4, j ≠ i → ∀ v ∈ Copy (lab j), 0 < moves d v) :
    ∃ v ∈ Copy (lab i), moves d v < 0 :=
  three_kept_fourth_below (dirHom d) i (fun j hj v hv => h j hj v hv)

/-- Among the four copies, when each is wholly forward or wholly back, the forward ones are at
least one and at most three. (`s i = true`: copy `i` wholly forward.) -/
theorem forward_count (d : Fin 8 → ℤ) (s : Fin 4 → Bool)
    (h : ∀ i, ∀ v ∈ Copy (lab i), if s i then 0 < moves d v else moves d v < 0) :
    (∃ i, s i = true) ∧ ∃ i, s i = false := by
  constructor
  · by_contra hc
    push_neg at hc
    apply no_all_backward d
    intro i v hv
    have := h i v hv
    have hs : s i = false := by simpa using hc i
    rw [hs] at this; simpa using this
  · by_contra hc
    push_neg at hc
    apply no_all_forward d
    intro i v hv
    have := h i v hv
    have hs : s i = true := by simpa using hc i
    rw [hs] at this; simpa using this

/-- The four values on the lab copies of an upper direction `(a, b, c)`. -/
def xs (a b c : ℤ) : Fin 4 → ℤ := ![a, a + b, a + b + c, -(3 * a + 2 * b + c)]

theorem lab_moves_up (a b c : ℤ) (i : Fin 4) {v : Fin 8 → ℤ} (hv : v ∈ Copy (lab i)) :
    moves (up a b c) v = xs a b c i := by
  rw [copy_moves_up a b c hv]
  fin_cases i <;> simp [lab, xs] <;> ring

theorem xs_sum (a b c : ℤ) : xs a b c 0 + xs a b c 1 + xs a b c 2 + xs a b c 3 = 0 := by
  simp [xs]; ring

/-- Under an upper direction, if three of the four are forward the fourth is wholly back. -/
theorem upper_three_one (a b c : ℤ) (i : Fin 4) (h : ∀ j : Fin 4, j ≠ i → 0 < xs a b c j) :
    xs a b c i < 0 := by
  have hs := xs_sum a b c
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · have := h 1 (by decide); have := h 2 (by decide); have := h 3 (by decide); omega
  · have := h 0 (by decide); have := h 2 (by decide); have := h 3 (by decide); omega
  · have := h 0 (by decide); have := h 1 (by decide); have := h 3 (by decide); omega
  · have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide); omega

/-- **Node 6's direction carries the tower's four as (+1, +1, +1, -3): three wholly forward, one
wholly back.** More generally every `(a, b, c)` with `a > 0`, `a + b > 0`, `a + b + c > 0`. -/
theorem upper_three_one_up (a b c : ℤ) (h0 : 0 < a) (h1 : 0 < a + b) (h2 : 0 < a + b + c) :
    (∀ i : Fin 4, i ≠ 3 → ∀ v ∈ Copy (lab i), 0 < moves (up a b c) v) ∧
    ∀ v ∈ Copy (lab 3), moves (up a b c) v < 0 := by
  have hs := xs_sum a b c
  refine ⟨fun i hi v hv => ?_, fun v hv => ?_⟩
  · rw [lab_moves_up a b c i hv]
    fin_cases i <;> simp [xs] <;> first | omega | exact absurd rfl hi
  · rw [lab_moves_up a b c 3 hv]; simp [xs]; omega

theorem node6_three_one :
    (∀ i : Fin 4, i ≠ 3 → ∀ v ∈ Copy (lab i), moves (fund 5) v = 1) ∧
    ∀ v ∈ Copy (lab 3), moves (fund 5) v = -3 := by
  refine ⟨fun i hi v hv => ?_, fun v hv => ?_⟩
  · rw [moves, (pair_fund_upper hv).1]
    fin_cases i <;> simp [lab] <;> exact absurd rfl hi
  · rw [moves, (pair_fund_upper hv).1]; simp [lab]

/-- Realised sign patterns: any four whole numbers adding to nought are the four values of one
upper direction. -/
theorem upper_realises (x : Fin 4 → ℤ) (hx : x 0 + x 1 + x 2 + x 3 = 0) :
    ∃ a b c : ℤ, xs a b c = x := by
  refine ⟨x 0, x 1 - x 0, x 2 - x 1, ?_⟩
  funext i
  fin_cases i <;> simp [xs] <;> omega

/-- A sign pattern (`true` forward) with at least one of each. -/
def Mixed (s : Fin 4 → Bool) : Prop := (∃ i, s i = true) ∧ ∃ i, s i = false

instance (s : Fin 4 → Bool) : Decidable (Mixed s) := by unfold Mixed; infer_instance

/-- The values realising a pattern: `nF` on each forward place, `-nT` on each back place. -/
def wit (s : Fin 4 → Bool) (i : Fin 4) : ℤ :=
  if s i then ((List.ofFn s).count false : ℤ) else -((List.ofFn s).count true : ℤ)

theorem wit_ok : ∀ s : Fin 4 → Bool, Mixed s →
    wit s 0 + wit s 1 + wit s 2 + wit s 3 = 0 ∧
    ∀ i, if s i then 0 < wit s i else wit s i < 0 := by
  decide +kernel

/-- **Every mixed pattern on the tower's four is carried by an upper direction.** -/
theorem pattern_realised (s : Fin 4 → Bool) (hs : Mixed s) :
    ∃ a b c : ℤ, ∀ i, ∀ v ∈ Copy (lab i),
      if s i then 0 < moves (up a b c) v else moves (up a b c) v < 0 := by
  obtain ⟨hsum, hsig⟩ := wit_ok s hs
  obtain ⟨a, b, c, hx⟩ := upper_realises (wit s) hsum
  refine ⟨a, b, c, fun i v hv => ?_⟩
  rw [lab_moves_up a b c i hv, hx]
  exact hsig i

/-- Of the sixteen sign patterns on the four, 14 are mixed (so realised), 8 of them three against
one (or one against three), 6 two against two; the two that are not mixed are impossible
(`forward_count`). -/
theorem pattern_counts :
    (Finset.univ.filter fun s : Fin 4 → Bool => Mixed s).card = 14 ∧
    (Finset.univ.filter fun s : Fin 4 → Bool =>
      Mixed s ∧ ((List.ofFn s).count true = 3 ∨ (List.ofFn s).count true = 1)).card = 8 ∧
    (Finset.univ.filter fun s : Fin 4 → Bool => Mixed s ∧ (List.ofFn s).count true = 2).card = 6 := by
  decide +kernel

/-- The eight copies are the four labelled ones and their mirrors. -/
theorem eight_eq : eight = [lab 0, -lab 0, lab 1, -lab 1, lab 2, -lab 2, lab 3, -lab 3] := by
  decide

/-! ## Put in: the readings (our words), never theorems -/

/-- PUT IN. Which direction the arrow shifts along. NOT shown for the machine's day; `beta`
(the day of `Storeys/Turn`) does not split copies (`beta_mixed`). Here only a name for a choice. -/
def arrowDirection : Type := Fin 8 → ℤ

/-- PUT IN. Our reading (28 Nov): a copy of the sixteen is on the matter
side of an arrow `d` when the shift along `d` carries every one of its roots forward; its mirror is
then wholly on the other side (`mirror_flips`). Status: our hunch; the word "matter" is a naming. -/
def Matter (d : Fin 8 → ℤ) (t : Trip) : Prop := ∀ v ∈ Copy t, 0 < moves d v

/-- PUT IN. The other side: wholly carried back (the "antimatter"). -/
def Anti (d : Fin 8 → ℤ) (t : Trip) : Prop := ∀ v ∈ Copy t, moves d v < 0

/-- PUT IN. The three of the tower's four that are carried forward are the families. Status: tower reading "three generations", here the three forward copies. -/
def Family (d : Fin 8 → ℤ) (i : Fin 4) : Prop := Matter d (lab i)

/-- **Arrow, hand, antimatter and three families in one statement about roots.** Along node 6's
direction: the three copies `lab 0, lab 1, lab 2` are matter, `lab 3` is anti, and each mirror is on
the other side; and for any direction whatever, the tower's four are never all matter nor all anti. -/
theorem arrow_splits :
    (∀ i : Fin 3, Matter (fund 5) (lab i.castSucc) ∧ Anti (fund 5) (-lab i.castSucc)) ∧
    (Anti (fund 5) (lab 3) ∧ Matter (fund 5) (-lab 3)) ∧
    (∀ d, ¬ ∀ i : Fin 4, Matter d (lab i)) ∧ (∀ d, ¬ ∀ i : Fin 4, Anti d (lab i)) := by
  have hm := node6_three_one
  refine ⟨fun i => ?_, ⟨fun v hv => ?_, ?_⟩, fun d => no_all_forward d, fun d => no_all_backward d⟩
  · have hi : (i.castSucc : Fin 4) ≠ 3 := by fin_cases i <;> decide
    have hM : Matter (fund 5) (lab i.castSucc) := fun v hv => by
      rw [hm.1 _ hi v hv]; omega
    exact ⟨hM, (mirror_flips _ _).1.1 hM⟩
  · rw [hm.2 v hv]; omega
  · exact (mirror_flips _ _).2.1 (fun v hv => by rw [hm.2 v hv]; omega)

end Physics.Particles.ArrowSplits
