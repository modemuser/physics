import Physics.Stack.Nine
import Physics.Tick.HopAndDay
import Physics.Particles.TwoFives
import Physics.Particles.ThreeAndTheFourth
import Physics.Stack.NextCopyNextFrame
import Physics.Tick.StoreyTurns
import Physics.Tick.HubArms
import Physics.Tick.DayOutFromHub
import Mathlib

/-!
# The line of six, the turn of the last three mirrors, the arms as 2, 3, 5

**Records:** CRY-251
**Shows:**
- Shown (finite checks by `decide +kernel`: 5 x 6 wires, the 16 + ... roots; 240 roots x 5 or 6 wires; 4 x 16 copy members; 240 roots; no `sorry`, no new axiom, no `native_decide`).**
- §1 `line_swaps`: for the five mirrors of the line (the mirrors of nodes 5, 6, 7, 8 and of the closing node, as matrices on the eight coordinates, `lineMir`), the mirror `i` swaps the wires `i` and `i + 1` of `six` and fixes the other four, for `i` = 0 to 4: the five swaps are the five neighbours in order.
- §2 `node_mirrors_keep_frames`, `closing_frame`, `closing_moves`, `closing_step_counts`: in the stack (nine-vectors `ofPair h n`, E8 part `h`, frame number `n`), the mirror of each of the eight nodes of E8 keeps the frame number of every `(h, n)`; the mirror of the closing node sends `(h, n)` to `(h - <h, theta> theta,.
- §3 `t3_ofPair`, `t3_order_four`, `turn_carries_copies`, `turn_member_unique`, `copy_cycle`: the turn `t3` (mirror of node 7, then node 8, then the closing node) sends `(h, n)` to `(a3 h, n + b3 h)`; its fourth power is the identity on `(h, n)` for all 240 roots `h` and every `n`, and no smaller positive power is (for.
- §4 `weak_arm_swaps`, `colour_arm_cycles`, `long_arm_cycles`, `arm_orders_ok`, `hub_frame_arms`: the turn of the arm of node 2 (`weakArm`, one mirror, order 2) swaps the forces' wires 3 and 4 (the two weak slots) and fixes the other three, and fixes all six wires; the turn of the arm of nodes 1, 3 (`colourArm`, node 1.
**Does not show:**
- E8 and Bourbaki's node order (`Ground`), the closing node of E9 hung on node 8 (`Nine`, textbook).
- The labels of a root and the four copies `lab 0` to `lab 3` (`NextCopyNextFrame.labels`, `Families.lab`; the model's readings, status "our reading"). A copy is not called a generation.
- The order out from the hub in which the mirrors of a turn are taken, and the closing node: `six` (below), the order of the mirrors of nodes 5, 6, 7, 8 and the closing node, and the turn `t3` (the mirror of node 7 first, then node 8, then the closing node). That the machine takes any such step is NOT shown.
- The six wires `six 0` to `six 5` (times 6, node coefficients): `six 0` is "hypercharge's own direction" (a name; it is a wire because its pairing with every root is hypercharge, `a0_is_hypercharge`), `six 1` to `six 5` are the room's places 0 to 4 "in order of arrival" (a naming of `TwoFives`, put in there).
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Stack.LineOfSix

open Physics.E8.Storeys Matrix Physics.E8.Ground
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.Families (lab)
open Physics.Particles.ThreeAndFamilies (rl cp)
open Physics.Particles.ThreeAndTheFourth (carryTab)
open Physics.Stack.Nine (ofPair wOf frameOf)
open Physics.Tick.HopAndDay (mirrorR)
open Physics.Stack.Turn (smat)
open Physics.Tick.StoreyTurns (rmat rmat_mulVec rmat_node ord_of T3 T4 T5 T6 T7)
open Physics.Stack.NextCopyNextFrame (labels)

/-! ## §1 The line of six -/

/-- **Put in (names; the numbers are checked below).** The six wires of the line, times 6 (node
coefficients): `six 0` is hypercharge's own direction, `six 1` to `six 5` the room's places 0 to 4
in order of arrival. Built as the chain of wires of the five roots node 5, node 6, node 7, node 8
and minus the highest root (`six_steps`). -/
def six : Fin 6 → V :=
  ![![-2, -3, -4, -6, 0, 0, 0, 0], ![-2, -3, -4, -6, -6, 0, 0, 0],
    ![-2, -3, -4, -6, -6, -6, 0, 0], ![-2, -3, -4, -6, -6, -6, -6, 0],
    ![-2, -3, -4, -6, -6, -6, -6, -6], ![10, 15, 20, 30, 24, 18, 12, 6]]

/-- The roots of the five mirrors of the line: nodes 5, 6, 7, 8 and minus the highest root (the
closing node's root, E8 part). -/
def lineRoot : Fin 5 → V :=
  ![Pi.single 4 1, Pi.single 5 1, Pi.single 6 1, Pi.single 7 1, -θ]

/-- The five mirrors of the line as matrices on the eight coordinates: the mirrors of nodes 5, 6,
7, 8 and of the closing node (its E8 part is the mirror in the highest root). -/
def lineMir (i : Fin 5) : Matrix (Fin 8) (Fin 8) ℤ := rmat (lineRoot i)

/-- Swap the places `i` and `i + 1` of six. -/
def swapIdx (i : Fin 5) (k : Fin 6) : Fin 6 :=
  if k = i.castSucc then i.succ else if k = i.succ then i.castSucc else k

/-- The line's mirrors are the node mirrors of `Turn.smat` (nodes 5 to 8) and the mirror in the
highest root. -/
theorem lineMir_nodes : lineMir 0 = smat 4 ∧ lineMir 1 = smat 5 ∧ lineMir 2 = smat 6 ∧
    lineMir 3 = smat 7 ∧ lineMir 4 = rmat θ := by
  decide +kernel

/-- **(1) The line of six: each mirror swaps two neighbouring wires and fixes the other four.** -/
theorem line_swaps : ∀ i : Fin 5, ∀ k : Fin 6, lineMir i *ᵥ six k = six (swapIdx i k) := by
  decide +kernel

/-- **(1) Each wire is the one before less the root of the mirror between them**, in six times. -/
theorem six_steps : ∀ i : Fin 5, six i.castSucc - six i.succ = (6 : ℤ) • lineRoot i := by
  decide +kernel

theorem six_distinct : ∀ i j : Fin 6, six i = six j → i = j := by decide +kernel

theorem six_add : (∑ k : Fin 6, six k) = 0 := by decide +kernel

/-- **(1) The first wire is hypercharge**: its pairing with every root is `TwoFives.hyp6`
(six times hypercharge, `hypAVec`). -/
theorem a0_is_hypercharge (v : V) : pairD v (six 0) = Physics.Particles.TwoFives.hyp6 v := by
  rw [Physics.Particles.TwoFives.hyp6_eq]
  simp [pairD, six]
  ring

/-- **(1) The first wire on the ten wires of `TwoFives`**: it reads -10, -10, -10, 15, 15 on the
forces' five and nought on the room's five (all times 30). -/
theorem a0_on_five :
    Physics.Particles.TwoFives.Fw.map (pairD (six 0)) = [-10, -10, -10, 15, 15] ∧
    Physics.Particles.TwoFives.Rw.map (pairD (six 0)) = [0, 0, 0, 0, 0] := by
  decide +kernel

/-- **(1) The six wires' differences are minus the room's**: `six (i + 1)` is the room's place
`i`. -/
theorem six_vs_room : ∀ i j : Fin 5,
    (5 : ℤ) • (six i.succ - six j.succ) =
      (-6 : ℤ) • (Physics.Particles.TwoFives.Rw.getD i 0 - Physics.Particles.TwoFives.Rw.getD j 0) := by
  decide +kernel

/-- **(1) The twelve carriers between the four copies are the differences of the wires of the
copies** (copy `a + 1` stands at wire `a + 2`). -/
theorem carriers_are_wire_differences : ∀ p ∈ carryTab,
    (6 : ℤ) • p.2.2 = six (p.1.castSucc.castSucc + 2) - six (p.2.1.castSucc.castSucc + 2) := by
  decide +kernel

/-! ## §2 Only the closing mirror moves a frame number -/

/-- The mirror in a root `r` of E8, on E8 vectors (`rmat`, without the matrix): `h - <h, r> r`. -/
def mir (r h : V) : V := h - pairD h r • r

theorem mir_eq_rmat (r h : V) : mir r h = rmat r *ᵥ h := by
  rw [rmat_mulVec, Physics.Stack.NextCopyNextFrame.roof_pair_eq]
  rfl

/-- **(2) The mirror of every node of E8 keeps the frame number** (any `(h, n)`). -/
theorem node_mirrors_keep_frames (j : Fin 8) (h : V) (n : ℤ) :
    mirrorR (ofPair (Pi.single j 1) 0) (ofPair h n) = ofPair (mir (Pi.single j 1) h) n := by
  rw [Physics.Tick.HopAndDay.mirror_ofPair, Physics.Stack.NextCopyNextFrame.roof_pair_eq]
  unfold mir
  simp

/-- **(2) The closing node's mirror** (its root is `(-theta, frame 1)`, the nine-vector
`Pi.single 8 1`) sends `(h, n)` to `(h - <h, theta> theta, n + <h, theta>)`. -/
theorem closing_frame (h : V) (n : ℤ) :
    mirrorR (ofPair (-θ) 1) (ofPair h n) = ofPair (mir θ h) (n + pairD h θ) := by
  rw [Physics.Tick.HopAndDay.mirror_ofPair, Physics.Stack.NextCopyNextFrame.roof_pair_eq,
    Physics.Stack.NextCopyNextFrame.pairD_neg_right]
  unfold mir
  congr 1 <;> simp

theorem closing_root : (Pi.single 8 1 : Fin 9 → ℤ) = ofPair (-θ) 1 := by decide

theorem node_root : ∀ j : Fin 8, (Pi.single (Fin.castSucc j) 1 : Fin 9 → ℤ) = ofPair (Pi.single j 1) 0 := by
  decide

/-- **(2) The closing mirror does move a frame**: some root is moved. -/
theorem closing_moves : ∃ h ∈ rl, pairD h θ ≠ 0 := by decide +kernel

/-- **(2) The step is the pairing with the fourth copy's wire less the third's**, over six. -/
theorem closing_step_wires : ∀ h ∈ rl, 6 * pairD h θ = pairD h (six 5) - pairD h (six 4) := by
  decide +kernel

/-- **(2) The closing step over the 240 roots** (finite check): nought for 126, plus one for 56,
minus one for 56, plus two for one, minus two for one. -/
theorem closing_step_counts :
    (rl.filter fun h => pairD h θ = 0).length = 126 ∧
    (rl.filter fun h => pairD h θ = 1).length = 56 ∧
    (rl.filter fun h => pairD h θ = -1).length = 56 ∧
    (rl.filter fun h => pairD h θ = 2).length = 1 ∧
    (rl.filter fun h => pairD h θ = -2).length = 1 := by
  decide +kernel

/-- The nine-vector mirror of node `i` of E9 (`Nine.mirror9`) is `HopAndDay.mirrorR` in the nine-vector
`Pi.single i 1`. -/
theorem mirror9_is_mirrorR (i : Fin 9) (v : Fin 9 → ℤ) :
    Physics.Stack.Nine.mirror9 i v = mirrorR (Pi.single i 1) v := by
  have hT : Physics.Stack.Nine.C9ᵀ = Physics.Stack.Nine.C9 := by decide +kernel
  have hs : ∀ a b : Fin 9, Physics.Stack.Nine.C9 a b = Physics.Stack.Nine.C9 b a := by
    intro a b
    have := congrFun (congrFun hT a) b
    simpa [Matrix.transpose_apply] using this.symm
  unfold Physics.Stack.Nine.mirror9 mirrorR
  congr 2
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, hs]
  exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)

/-! ## §3 The turn of nodes 7, 8 and the closing node -/

def n7 : V := Pi.single 6 1
def n8 : V := Pi.single 7 1

/-- **Put in.** The turn: the stack mirror of node 7, then of node 8, then of the closing node. -/
def t3 (v : Fin 9 → ℤ) : Fin 9 → ℤ :=
  mirrorR (ofPair (-θ) 1) (mirrorR (ofPair n8 0) (mirrorR (ofPair n7 0) v))

/-- The E8 part after the two node mirrors. -/
def d2 (h : V) : V := mir n8 (mir n7 h)

/-- The E8 part of the turn. -/
def a3 (h : V) : V := mir θ (d2 h)

/-- The frame step of the turn. -/
def b3 (h : V) : ℤ := pairD (d2 h) θ

theorem t3_ofPair (h : V) (n : ℤ) : t3 (ofPair h n) = ofPair (a3 h) (n + b3 h) := by
  have e1 : mirrorR (ofPair n7 0) (ofPair h n) = ofPair (mir n7 h) n := by
    have := node_mirrors_keep_frames 6 h n
    exact this
  have e2 : mirrorR (ofPair n8 0) (ofPair (mir n7 h) n) = ofPair (d2 h) n := by
    have := node_mirrors_keep_frames 7 (mir n7 h) n
    exact this
  unfold t3
  rw [e1, e2, closing_frame]
  rfl

/-- The same turn on a pair (E8 part, frame number). -/
def G (p : V × ℤ) : V × ℤ := (a3 p.1, p.2 + b3 p.1)

theorem t3_G (p : V × ℤ) : t3 (ofPair p.1 p.2) = ofPair (G p).1 (G p).2 := t3_ofPair p.1 p.2

theorem ofPair_inj {a b : V} {n m : ℤ} (h : ofPair a n = ofPair b m) : a = b ∧ n = m := by
  have h1 := congrArg wOf h
  have h2 := congrArg frameOf h
  rw [Physics.Stack.Nine.wOf_ofPair, Physics.Stack.Nine.wOf_ofPair] at h1
  rw [Physics.Stack.Nine.frameOf_ofPair, Physics.Stack.Nine.frameOf_ofPair] at h2
  exact ⟨h1, h2⟩

theorem t3_iter (k : ℕ) (h : V) (n : ℤ) :
    t3^[k] (ofPair h n) = ofPair (G^[k] (h, n)).1 (G^[k] (h, n)).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact t3_G _

theorem G_add (x : V) (s m : ℤ) : G (x, m + s) = ((G (x, s)).1, m + (G (x, s)).2) :=
  Prod.ext rfl (by show m + s + b3 x = m + (s + b3 x); ring)

theorem G_shift (k : ℕ) (h : V) (n : ℤ) :
    G^[k] (h, n) = ((G^[k] (h, 0)).1, n + (G^[k] (h, 0)).2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact G_add _ _ _

/-- Finite check: the fourth power of the E8 part is the identity and the four frame steps add to
nought, for each of the 240 roots. -/
theorem G_four_roots : ∀ h ∈ rl, G (G (G (G (h, 0)))) = (h, 0) := by decide +kernel

/-- For each of the powers 1, 2, 3, some root is moved. -/
theorem G_less_roots :
    (∃ h ∈ rl, G (h, 0) ≠ (h, 0)) ∧ (∃ h ∈ rl, G (G (h, 0)) ≠ (h, 0)) ∧
    (∃ h ∈ rl, G (G (G (h, 0))) ≠ (h, 0)) := by decide +kernel

/-- **(3) The turn of nodes 7, 8 and the closing node has order four in the stack**: its fourth power
is the identity on `(root, frame)` for all 240 roots and every frame number, and none of the
powers 1, 2, 3 is. -/
theorem t3_order_four :
    (∀ h ∈ rl, ∀ n : ℤ, t3^[4] (ofPair h n) = ofPair h n) ∧
    (∀ k ∈ [1, 2, 3], ∃ h ∈ rl, t3^[k] (ofPair h 0) ≠ ofPair h 0) := by
  refine ⟨?_, ?_⟩
  · intro h hh n
    rw [t3_iter, G_shift]
    have := G_four_roots h hh
    have e : G^[4] (h, 0) = (h, 0) := this
    rw [e]
    simp
  · intro k hk
    obtain ⟨⟨h1, hh1, hn1⟩, ⟨h2, hh2, hn2⟩, ⟨h3, hh3, hn3⟩⟩ := G_less_roots
    have key : ∀ (h : V) (m : ℕ), (G^[m] (h, 0) ≠ (h, 0)) → t3^[m] (ofPair h 0) ≠ ofPair h 0 := by
      intro h m hne he
      rw [t3_iter] at he
      obtain ⟨e1, e2⟩ := ofPair_inj he
      apply hne
      exact Prod.ext e1 e2
    simp at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨h1, hh1, key h1 1 (fun e => hn1 e)⟩
    · exact ⟨h2, hh2, key h2 2 (fun e => hn2 e)⟩
    · exact ⟨h3, hh3, key h3 3 (fun e => hn3 e)⟩

/-- **Put in (read from the computation, by copy).** Which copy the turn carries copy `i` to, and
the frame step. Copy 1 = `lab 0`, ..., copy 4 = `lab 3`. -/
def copyNext : Fin 4 → Fin 4 := ![3, 0, 1, 2]

def copyStep : Fin 4 → ℤ := ![1, 0, 0, -1]

/-- Finite check (4 x 16 members): the member goes to the next copy, keeps its five labels, and
the frame step is `copyStep`. -/
theorem turn_finite : ∀ i : Fin 4, ∀ v ∈ cp (lab i),
    a3 v ∈ cp (lab (copyNext i)) ∧ labels (a3 v) = labels v ∧ b3 v = copyStep i := by
  decide +kernel

/-- Finite check (4 x 16 x 16): it is the only member of the next copy with those labels. -/
theorem turn_member_unique : ∀ i : Fin 4, ∀ v ∈ cp (lab i), ∀ w ∈ cp (lab (copyNext i)),
    labels w = labels v → w = a3 v := by
  decide +kernel

/-- **(3) The turn carries the four copies round with all sixteen labels kept**, with frame steps
+1, 0, 0, -1 (copy 1 to copy 4 with +1; copy 2 to copy 1 with 0; copy 3 to copy 2 with 0; copy 4
to copy 3 with -1), at every frame number. -/
theorem turn_carries_copies : ∀ i : Fin 4, ∀ v ∈ cp (lab i), ∀ n : ℤ,
    t3 (ofPair v n) = ofPair (a3 v) (n + copyStep i) ∧ a3 v ∈ cp (lab (copyNext i)) ∧
      labels (a3 v) = labels v ∧ (∀ w ∈ cp (lab (copyNext i)), labels w = labels v → w = a3 v) := by
  intro i v hv n
  obtain ⟨h1, h2, h3⟩ := turn_finite i v hv
  refine ⟨?_, h1, h2, fun w hw hl => turn_member_unique i v hv w hw hl⟩
  rw [t3_ofPair, h3]

/-- **(3) The four copies go round once in four turns**: `copyNext` applied four times is the
identity, it has no smaller power that is, and the steps add to nought. -/
theorem copy_cycle :
    (∀ i : Fin 4, copyNext (copyNext (copyNext (copyNext i))) = i) ∧
    (∀ i : Fin 4, copyNext (copyNext i) ≠ i) ∧
    (∀ i : Fin 4, copyNext i ≠ i) ∧ copyStep 0 + copyStep 1 + copyStep 2 + copyStep 3 = 0 := by
  decide +kernel

/-! ## §4 The arms in the hub's frame -/

/-- The forces' five wires (times 5), as a function on `Fin 5`. -/
def fw (k : Fin 5) : V := Physics.Particles.TwoFives.Fw.getD k 0

/-- **Put in.** The turn of the arm of node 2: its one mirror. -/
def weakArm : Matrix (Fin 8) (Fin 8) ℤ := smat 1

/-- **Put in.** The turn of the arm of nodes 1 and 3: node 1 first, then node 3. -/
def colourArm : Matrix (Fin 8) (Fin 8) ℤ := smat 2 * smat 0

/-- **Put in.** The turn of the arm of nodes 5, 6, 7, 8: node 5 first, then 6, 7, 8. -/
def longArm : Matrix (Fin 8) (Fin 8) ℤ := smat 7 * (smat 6 * (smat 5 * smat 4))

def weakPerm : Fin 5 → Fin 5 := ![0, 1, 2, 4, 3]
def colourPerm : Fin 5 → Fin 5 := ![2, 0, 1, 3, 4]
def longPerm : Fin 6 → Fin 6 := ![4, 0, 1, 2, 3, 5]

/-- **(4) The weak arm swaps the two weak slots** (forces' wires 3 and 4) and fixes the other three
forces' wires and all six wires of the line. -/
theorem weak_arm_swaps :
    (∀ k : Fin 5, weakArm *ᵥ fw k = fw (weakPerm k)) ∧ (∀ k : Fin 6, weakArm *ᵥ six k = six k) := by
  decide +kernel

/-- **(4) The colour arm cycles the three colour slots** (forces' wires 0 -> 2 -> 1 -> 0) and fixes
the weak two and all six wires of the line. -/
theorem colour_arm_cycles :
    (∀ k : Fin 5, colourArm *ᵥ fw k = fw (colourPerm k)) ∧
    (∀ k : Fin 6, colourArm *ᵥ six k = six k) := by
  decide +kernel

/-- **(4) The long arm cycles five of the six wires**: hypercharge's place (`six 0`) goes to `six 4`
(the room's place 3, the third copy), `six 4` to `six 3`, `six 3` to `six 2`, `six 2` to `six 1`
(the room's place 0, storey 5's place), `six 1` to `six 0`; and `six 5` (the fourth copy's
place) stays. -/
theorem long_arm_cycles : ∀ k : Fin 6, longArm *ᵥ six k = six (longPerm k) := by decide +kernel

/-- **(4) The permutation of the long arm is one five-cycle on `six 0, six 4, six 3, six 2, six 1`
and fixes `six 5`; no other wire is fixed.** -/
theorem fixed_wire_is_fourth : ∀ k : Fin 6, longPerm k = k ↔ k = 5 := by decide

theorem longPerm_five_cycle : longPerm (longPerm (longPerm (longPerm (longPerm 0)))) = 0 ∧
    longPerm 0 ≠ 0 ∧ longPerm (longPerm 0) ≠ 0 ∧ longPerm (longPerm (longPerm 0)) ≠ 0 ∧
    longPerm (longPerm (longPerm (longPerm 0))) ≠ 0 := by decide

/-- **(4) The orders of the three arms' turns are exactly 2, 3, 5.** -/
theorem arm_orders_ok : orderOf weakArm = 2 ∧ orderOf colourArm = 3 ∧ orderOf longArm = 5 := by
  refine ⟨ord_of _ 2 (by norm_num) (by decide +kernel) (by decide +kernel),
    ord_of _ 3 (by norm_num) (by decide +kernel) (by decide +kernel),
    ord_of _ 5 (by norm_num) (by decide +kernel) (by decide +kernel)⟩

/-- **(4) In the hub's frame, the moves are the moves of the readings of all 240 roots**: a root's
pairing with the wire to which a wire goes, after the turn, is its pairing with the wire before it. -/
theorem hub_frame_arms :
    (∀ v ∈ rl, ∀ k : Fin 5, pairD (weakArm *ᵥ v) (fw (weakPerm k)) = pairD v (fw k)) ∧
    (∀ v ∈ rl, ∀ k : Fin 5, pairD (colourArm *ᵥ v) (fw (colourPerm k)) = pairD v (fw k)) ∧
    (∀ v ∈ rl, ∀ k : Fin 6, pairD (longArm *ᵥ v) (six (longPerm k)) = pairD v (six k)) := by
  decide +kernel

/-! ## §5 What the storeys' turns leave fixed -/

/-- `v` is, times 6, the difference of two different wires of the line, both at place `c` or later
(place `c` of the six, `c` = 0 is hypercharge's). -/
def above (c : ℕ) (v : V) : Prop :=
  ∃ a b : Fin 6, c ≤ a.val ∧ c ≤ b.val ∧ a ≠ b ∧ (6 : ℤ) • v = six a - six b

instance (c : ℕ) (v : V) : Decidable (above c v) := by unfold above; infer_instance

/-- **(5) Counts**: the turns of storeys 3, 4, 5, 6, 7 leave fixed exactly 30, 20, 12, 6, 2 roots. -/
theorem storey_fixed_counts :
    (rl.filter fun v => T3 *ᵥ v = v).length = 30 ∧
    (rl.filter fun v => T4 *ᵥ v = v).length = 20 ∧
    (rl.filter fun v => T5 *ᵥ v = v).length = 12 ∧
    (rl.filter fun v => T6 *ᵥ v = v).length = 6 ∧
    (rl.filter fun v => T7 *ᵥ v = v).length = 2 := by
  decide +kernel

/-- **(5) The fixed roots are the roots between the wires above the cut**: storey 3 the six wires,
storey 4 `six 1` to `six 5`, storey 5 `six 2` to `six 5`, storey 6 `six 3` to `six 5`, storey 7
`six 4` and `six 5`. -/
theorem storey_fixed_are_wire_differences :
    (∀ v ∈ rl, (T3 *ᵥ v = v ↔ above 0 v)) ∧ (∀ v ∈ rl, (T4 *ᵥ v = v ↔ above 1 v)) ∧
    (∀ v ∈ rl, (T5 *ᵥ v = v ↔ above 2 v)) ∧ (∀ v ∈ rl, (T6 *ᵥ v = v ↔ above 3 v)) ∧
    (∀ v ∈ rl, (T7 *ᵥ v = v ↔ above 4 v)) := by
  decide +kernel

/-- **(5) Every difference of two different wires is six times a root** (30 ordered pairs). -/
theorem wire_differences_are_roots :
    ∀ a b : Fin 6, a ≠ b → ∃ v ∈ rl, (6 : ℤ) • v = six a - six b := by
  decide +kernel

/-- The number of ordered pairs of different wires at place `c` or later is `k (k - 1)` for the
`k = 6 - c` wires: 30, 20, 12, 6, 2 for `c` = 0 to 4. -/
theorem pair_counts :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => 0 ≤ p.1.val ∧ 0 ≤ p.2.val ∧ p.1 ≠ p.2).card = 30 ∧
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => 1 ≤ p.1.val ∧ 1 ≤ p.2.val ∧ p.1 ≠ p.2).card = 20 ∧
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => 2 ≤ p.1.val ∧ 2 ≤ p.2.val ∧ p.1 ≠ p.2).card = 12 ∧
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => 3 ≤ p.1.val ∧ 3 ≤ p.2.val ∧ p.1 ≠ p.2).card = 6 ∧
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => 4 ≤ p.1.val ∧ 4 ≤ p.2.val ∧ p.1 ≠ p.2).card = 2 := by
  decide +kernel

end Physics.Stack.LineOfSix
