import Physics.Stack.Turn
import Physics.Tick.DayIsHub
import Physics.Tick.DayIsHubSixthOn
import Physics.Particles.TwoFives
import Mathlib

/-!
# The day when the nine mirrors are taken out from the hub

**Records:** CRY-244
**Shows:**
- Shown (all proofs; finite checks by `decide +kernel`; sizes: 8 by 8 and 9 by 9 whole matrices, powers by repeated multiplication with the intermediate tables written out, the 240 certified roots, the 16 roots of each copy).**
- `joins_are_links`, `links_are_joins`, `hub_only_branch`, `out_from_hub`: the eight joins of the nine-node diagram (seven links of E8 and the closing link) are listed with the nearer node first, the order `outOrder` has the nearer node first at every join, the distance rises by one along each, and node 4 is the only.
- Thirty turns are a pure shift.** `Mc9_eq`: the product of the nine mirrors in this order is the written-out 9 by 9 matrix `Mc9`; `pow_chain9`: `Mc9^2`, `^3 = ^2 * Mc9`, `^5 = ^3 * ^2`, `^10 = ^5 * ^5`, `^15 = ^10 * ^5`, `^30 = ^15 * ^15`, tables written out; `Mc9_30_eq`: `Mc9^30` is the identity plus `delta` times the.
- The day on the ten wires** (`TwoFives`, wires times 5, the pairing with `betaC`): forces' five `(5, -5, -15, 15, 0)`, that is, unscaled, `(1, -1, -3, 3, 0)`: the three colour wires `1, -1, -3` an even ladder of step two (they are `-3, -1, 1` in another order), the two weak wires `3` and NOUGHT, the nought on slot 4,.
- The charge from the day** (`charge_from_day`, `whole_lowest_iff`, `pair_dirC`, `E8_dirC`).
**Does not show:**
- E8 and the order of its nodes (as in `Ground`), and the closing node of the nine-node diagram hung on node 8 (`Nine`).
- The order of the nine mirrors: "out from the hub".** The diagram has exactly one node with three neighbours, node 4 (the hub; `hub_only_branch`, proved).
- Which of the forces' five wires are colour and which are weak: slots 0, 1, 2 colour, slots 3, 4 weak (a naming, `TwoFives`; the model's reading, status "our reading"). The room's places are numbered by arrival (`TwoFives`, put in).
- The hub's direction `DayIsHub.hVec` (the fourth column of the inverse Cartan matrix).
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Tick.DayOutFromHub

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.Families (trip lab)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.ChargeAbove (elecAVec elecAVec_eq)
open Physics.Particles.Sixteen (q3)
open Physics.Particles.TwoFives (Fw Rw fvec rvec)

/-! ## 0. The order, out from the hub (put in as a name) -/

/-- **Out from the hub (put in as a choice of order, offered by the diagram).** Nodes 4, 2, 3, 5, 1,
6, 7, 8, then the closing node, as indices 3, 1, 2, 4, 0, 5, 6, 7, 8: the first is applied first. -/
def outOrder : List (Fin 9) := [3, 1, 2, 4, 0, 5, 6, 7, 8]

/-- Steps from the hub (node 4, index 3): along the tree. -/
def distHub : Fin 9 → ℕ := ![2, 1, 1, 0, 1, 2, 3, 4, 5]

/-- The eight joins of the nine-node diagram, the node nearer the hub named first. -/
def joins : List (Fin 9 × Fin 9) :=
  [(2, 0), (3, 2), (3, 1), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]

/-- Where a node stands in `outOrder`. -/
def pos (a : Fin 9) : ℕ := outOrder.findIdx fun x => decide (x = a)

/-- The joins are exactly the links of the nine-node Cartan matrix (either way round). -/
theorem joins_are_links : ∀ e ∈ joins, e.1 ≠ e.2 ∧ C9 e.1 e.2 ≠ 0 := by
  decide +kernel

/-- Every link of the nine-node diagram is one of the joins (either way round). -/
theorem links_are_joins : ∀ p : Fin 9 × Fin 9, p.1 ≠ p.2 ∧ C9 p.1 p.2 ≠ 0 →
    (joins.contains p = true ∨ joins.contains (p.2, p.1) = true) := by
  decide +kernel

/-- Seven links of E8 and the closing link: the joins number eight. -/
theorem joins_length : joins.length = 8 := by decide

/-- **The hub is the one branch node:** exactly node 4 has three neighbours or more. -/
theorem hub_only_branch :
    ∀ i : Fin 9, 3 ≤ (Finset.univ.filter fun j : Fin 9 => j ≠ i ∧ C9 i j ≠ 0).card ↔ i = 3 := by
  decide +kernel

/-- **Out from the hub at every join:** the nearer node comes first, and the distance from the hub
rises by exactly one along each join (and is nought at the hub). -/
theorem out_from_hub :
    distHub 3 = 0 ∧ ∀ e ∈ joins, distHub e.1 + 1 = distHub e.2 ∧ pos e.1 < pos e.2 := by
  decide +kernel

/-! ## 1. The nine-turn out from the hub and its thirtieth power -/

/-- The nine-turn out from the hub (`Mc9_eq`). -/
def Mc9 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 1, 0, -1, 1, 0, 0, 0, 0;
     0, 0, 1, -1, 1, 0, 0, 0, 0;
     1, 1, 0, -1, 1, 0, 0, 0, 0;
     0, 1, 1, -1, 1, 0, 0, 0, 0;
     0, 1, 1, -1, 0, 1, 0, 0, 0;
     0, 1, 1, -1, 0, 0, 1, 0, 0;
     0, 1, 1, -1, 0, 0, 0, 1, 0;
     0, 1, 1, -1, 0, 0, 0, 0, 1;
     0, 1, 1, -1, 0, 0, 0, 0, 0]

/-- `Mc9^2`. -/
def Mc9_2 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 0, 1, -1, 0, 1, 0, 0, 0;
     1, 1, 0, -1, 0, 1, 0, 0, 0;
     0, 1, 1, -2, 1, 1, 0, 0, 0;
     1, 1, 1, -2, 1, 1, 0, 0, 0;
     1, 1, 1, -2, 1, 0, 1, 0, 0;
     1, 1, 1, -2, 1, 0, 0, 1, 0;
     1, 1, 1, -2, 1, 0, 0, 0, 1;
     1, 1, 1, -2, 1, 0, 0, 0, 0;
     1, 0, 0, -1, 1, 0, 0, 0, 0]

/-- `Mc9^3`. -/
def Mc9_3 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![1, 1, 0, -1, 0, 0, 1, 0, 0;
     0, 1, 1, -2, 1, 0, 1, 0, 0;
     1, 1, 1, -2, 0, 1, 1, 0, 0;
     1, 2, 1, -3, 1, 1, 1, 0, 0;
     1, 2, 1, -3, 1, 1, 0, 1, 0;
     1, 2, 1, -3, 1, 1, 0, 0, 1;
     1, 2, 1, -3, 1, 1, 0, 0, 0;
     1, 1, 0, -2, 1, 1, 0, 0, 0;
     0, 1, 0, -1, 0, 1, 0, 0, 0]

/-- `Mc9^5`. -/
def Mc9_5 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![1, 1, 1, -2, 0, 1, 0, 0, 1;
     1, 2, 1, -3, 1, 0, 1, 0, 1;
     1, 2, 2, -4, 1, 1, 0, 1, 1;
     2, 3, 2, -5, 1, 1, 1, 1, 1;
     2, 3, 2, -5, 1, 1, 1, 1, 0;
     2, 2, 1, -4, 1, 1, 1, 1, 0;
     1, 2, 1, -3, 0, 1, 1, 1, 0;
     1, 1, 1, -2, 0, 0, 1, 1, 0;
     1, 1, 0, -1, 0, 0, 0, 1, 0]

/-- `Mc9^10`. -/
def Mc9_10 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![2, 2, 1, -4, 1, 1, 0, 1, 1;
     2, 4, 2, -6, 1, 1, 1, 1, 1;
     3, 4, 3, -8, 2, 1, 1, 2, 1;
     4, 6, 4, -11, 2, 2, 2, 2, 2;
     3, 5, 4, -10, 2, 2, 2, 1, 2;
     3, 4, 3, -8, 1, 2, 2, 1, 1;
     2, 3, 2, -6, 1, 1, 2, 1, 1;
     1, 2, 2, -4, 0, 1, 1, 1, 1;
     1, 1, 1, -2, 0, 0, 1, 0, 1]

/-- `Mc9^15`. -/
def Mc9_15 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![3, 3, 2, -6, 1, 1, 1, 1, 1;
     3, 5, 3, -9, 2, 1, 2, 1, 2;
     4, 6, 5, -12, 2, 2, 2, 2, 2;
     6, 9, 6, -17, 3, 3, 3, 3, 3;
     5, 8, 5, -15, 3, 3, 2, 3, 2;
     4, 6, 4, -12, 2, 3, 2, 2, 2;
     3, 5, 3, -9, 1, 2, 2, 2, 1;
     2, 3, 2, -6, 1, 1, 1, 2, 1;
     1, 2, 1, -3, 0, 1, 0, 1, 1]

/-- `Mc9^30`. -/
def Mc9_30 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![5, 6, 4, -12, 2, 2, 2, 2, 2;
     6, 10, 6, -18, 3, 3, 3, 3, 3;
     8, 12, 9, -24, 4, 4, 4, 4, 4;
     12, 18, 12, -35, 6, 6, 6, 6, 6;
     10, 15, 10, -30, 6, 5, 5, 5, 5;
     8, 12, 8, -24, 4, 5, 4, 4, 4;
     6, 9, 6, -18, 3, 3, 4, 3, 3;
     4, 6, 4, -12, 2, 2, 2, 3, 2;
     2, 3, 2, -6, 1, 1, 1, 1, 2]



theorem Mc9_eq :
    Physics.Stack.Turn.smat9 8 * (Physics.Stack.Turn.smat9 7 * (Physics.Stack.Turn.smat9 6 * (Physics.Stack.Turn.smat9 5 * (Physics.Stack.Turn.smat9 0 *
      (Physics.Stack.Turn.smat9 4 * (Physics.Stack.Turn.smat9 2 * (Physics.Stack.Turn.smat9 1 * Physics.Stack.Turn.smat9 3))))))) = Mc9 := by
  decide +kernel

/-- Two other orders of the nine mirrors with the same yes-or-no at every join: the same matrix. -/
theorem same_day_other_orders :
    Physics.Stack.Turn.smat9 8 * (Physics.Stack.Turn.smat9 7 * (Physics.Stack.Turn.smat9 6 * (Physics.Stack.Turn.smat9 0 * (Physics.Stack.Turn.smat9 5 *
      (Physics.Stack.Turn.smat9 2 * (Physics.Stack.Turn.smat9 1 * (Physics.Stack.Turn.smat9 4 * Physics.Stack.Turn.smat9 3))))))) = Mc9 ∧
    Physics.Stack.Turn.smat9 8 * (Physics.Stack.Turn.smat9 7 * (Physics.Stack.Turn.smat9 6 * (Physics.Stack.Turn.smat9 5 * (Physics.Stack.Turn.smat9 4 *
      (Physics.Stack.Turn.smat9 1 * (Physics.Stack.Turn.smat9 0 * (Physics.Stack.Turn.smat9 2 * Physics.Stack.Turn.smat9 3))))))) = Mc9 := by
  constructor <;> decide +kernel

/-- The nine-turn out from the hub: the nine mirrors in the order of `outOrder`. -/
def turn9c (v : Fin 9 → ℤ) : Fin 9 → ℤ :=
  mirror9 8 (mirror9 7 (mirror9 6 (mirror9 5 (mirror9 0 (mirror9 4 (mirror9 2
    (mirror9 1 (mirror9 3 v))))))))

theorem turn9c_eq (v : Fin 9 → ℤ) : turn9c v = Mc9 *ᵥ v := by
  unfold turn9c
  simp only [Physics.Stack.Turn.mirror9_mulVec, Matrix.mulVec_mulVec]
  rw [Mc9_eq]

theorem iter_turn9c (k : ℕ) (v : Fin 9 → ℤ) : turn9c^[k] v = (Mc9 ^ k) *ᵥ v := by
  have h : turn9c = fun w => Mc9 *ᵥ w := funext turn9c_eq
  rw [h]
  exact Physics.Stack.Turn.iterate_mulVec Mc9 k v

theorem pow_chain9 :
    Mc9 * Mc9 = Mc9_2 ∧ Mc9_2 * Mc9 = Mc9_3 ∧ Mc9_3 * Mc9_2 = Mc9_5 ∧ Mc9_5 * Mc9_5 = Mc9_10 ∧
      Mc9_10 * Mc9_5 = Mc9_15 ∧ Mc9_15 * Mc9_15 = Mc9_30 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem Mc9_pow : Mc9 ^ 30 = Mc9_30 := by decide +kernel

/-- The row of the thirtieth power: the identity plus `delta` times this row. -/
def cc9 : Fin 9 → ℤ := ![2, 3, 2, -6, 1, 1, 1, 1, 1]

/-- **The day's shift out from the hub** (in this file's sign; the run's `T` is its negative). -/
def betaC : Fin 8 → ℤ := ![-3, -6, -8, -15, -10, -6, -3, -1]

theorem Mc9_30_eq : Mc9_30 = DayIsHub.Pm cc9 := by decide +kernel

theorem cc9_dot (v : Fin 9 → ℤ) : cc9 ⬝ᵥ v = pair (wOf v) betaC := by
  simp [cc9, betaC, pair, wOf, dotProduct, mulVec, Fin.sum_univ_succ, E8, CartanMatrix.E] <;> ring

/-- **Thirty turns out from the hub are a pure shift.** On every nine-vector. -/
theorem thirty_is_shift_out (v : Fin 9 → ℤ) : turn9c^[30] v = shiftBy betaC v := by
  rw [iter_turn9c, Mc9_pow, Mc9_30_eq, DayIsHub.Pm_mulVec, cc9_dot]
  rfl

theorem thirty_ofPair_out (α : Fin 8 → ℤ) (n : ℤ) :
    turn9c^[30] (ofPair α n) = ofPair α (n + pair α betaC) := by
  rw [thirty_is_shift_out, shiftBy_ofPair]

/-- The E8 part stays and the frame count moves by `pair alpha betaC`. -/
theorem thirty_on_root_out (α : Fin 8 → ℤ) (n : ℤ) :
    wOf (turn9c^[30] (ofPair α n)) = α ∧ frameOf (turn9c^[30] (ofPair α n)) = n + pair α betaC := by
  rw [thirty_ofPair_out, wOf_ofPair, frameOf_ofPair]
  exact ⟨rfl, rfl⟩

/-- **T has square 30.** -/
theorem pair_betaC : pair betaC betaC = 30 := by decide

/-! ## 5 (first). The turn of the eight node mirrors out from the hub -/

/-- The roof's turn out from the hub: the eight node mirrors in the order 4, 2, 3, 5, 1, 6, 7, 8 (`Mc_eq`). -/
def Mc : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, 0, -1, 1, 0, 0, 0;
     0, 0, 1, -1, 1, 0, 0, 0;
     1, 1, 0, -1, 1, 0, 0, 0;
     0, 1, 1, -1, 1, 0, 0, 0;
     0, 1, 1, -1, 0, 1, 0, 0;
     0, 1, 1, -1, 0, 0, 1, 0;
     0, 1, 1, -1, 0, 0, 0, 1;
     0, 1, 1, -1, 0, 0, 0, 0]

/-- `Mc^2`. -/
def Mc2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 1, -1, 0, 1, 0, 0;
     1, 1, 0, -1, 0, 1, 0, 0;
     0, 1, 1, -2, 1, 1, 0, 0;
     1, 1, 1, -2, 1, 1, 0, 0;
     1, 1, 1, -2, 1, 0, 1, 0;
     1, 1, 1, -2, 1, 0, 0, 1;
     1, 1, 1, -2, 1, 0, 0, 0;
     1, 0, 0, -1, 1, 0, 0, 0]

/-- `Mc^3`. -/
def Mc3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 0, -1, 0, 0, 1, 0;
     0, 1, 1, -2, 1, 0, 1, 0;
     1, 1, 1, -2, 0, 1, 1, 0;
     1, 2, 1, -3, 1, 1, 1, 0;
     1, 2, 1, -3, 1, 1, 0, 1;
     1, 2, 1, -3, 1, 1, 0, 0;
     1, 1, 0, -2, 1, 1, 0, 0;
     0, 1, 0, -1, 0, 1, 0, 0]

/-- `Mc^5`. -/
def Mc5 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, -2, 0, 1, 0, 0;
     1, 2, 1, -3, 1, 0, 1, 0;
     1, 2, 2, -4, 1, 1, 0, 1;
     2, 3, 2, -5, 1, 1, 1, 1;
     2, 2, 1, -4, 1, 1, 1, 1;
     1, 2, 1, -3, 0, 1, 1, 1;
     1, 1, 1, -2, 0, 0, 1, 1;
     1, 1, 0, -1, 0, 0, 0, 1]

/-- `Mc^6`. -/
def Mc6 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 0, -2, 1, 0, 1, 0;
     1, 1, 1, -3, 1, 1, 0, 1;
     2, 2, 1, -4, 1, 1, 1, 0;
     2, 3, 2, -6, 2, 1, 1, 1;
     1, 3, 2, -5, 1, 1, 1, 1;
     1, 2, 2, -4, 1, 0, 1, 1;
     1, 2, 1, -3, 1, 0, 0, 1;
     0, 1, 1, -2, 1, 0, 0, 0]

/-- `Mc^10`. -/
def Mc10 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, 1, -2, 0, 1, 0, 0;
     1, 1, 1, -3, 1, 0, 1, 0;
     1, 2, 1, -4, 1, 1, 0, 1;
     2, 3, 2, -6, 1, 1, 1, 1;
     2, 2, 1, -4, 0, 1, 1, 1;
     1, 2, 1, -3, 0, 0, 1, 1;
     1, 1, 1, -2, 0, 0, 0, 1;
     1, 1, 0, -1, 0, 0, 0, 0]


theorem Mc_eq :
    Physics.Stack.Turn.smat 7 * (Physics.Stack.Turn.smat 6 * (Physics.Stack.Turn.smat 5 * (Physics.Stack.Turn.smat 0 * (Physics.Stack.Turn.smat 4 *
      (Physics.Stack.Turn.smat 2 * (Physics.Stack.Turn.smat 1 * Physics.Stack.Turn.smat 3)))))) = Mc := by
  decide +kernel

/-- The turn out from the hub: the eight node mirrors in the order 4, 2, 3, 5, 1, 6, 7, 8. -/
def turnC (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  refl E8 7 (refl E8 6 (refl E8 5 (refl E8 0 (refl E8 4 (refl E8 2 (refl E8 1 (refl E8 3 v)))))))

theorem turnC_eq (v : Fin 8 → ℤ) : turnC v = Mc *ᵥ v := by
  unfold turnC
  simp only [Physics.Stack.Turn.refl_mulVec, Matrix.mulVec_mulVec]
  rw [Mc_eq]

theorem pow_chain8 :
    Mc * Mc = Mc2 ∧ Mc2 * Mc = Mc3 ∧ Mc3 * Mc2 = Mc5 ∧ Mc3 * Mc3 = Mc6 ∧ Mc5 * Mc5 = Mc10 ∧
      Mc10 * Mc5 = -1 ∧ (-1 : Matrix (Fin 8) (Fin 8) ℤ) * -1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem Mc_pow :
    Mc ^ 2 = Mc2 ∧ Mc ^ 3 = Mc3 ∧ Mc ^ 5 = Mc5 ∧ Mc ^ 6 = Mc6 ∧ Mc ^ 10 = Mc10 ∧
      Mc ^ 15 = -1 ∧ Mc ^ 30 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Order exactly 30.** -/
theorem order_thirty_out : orderOf Mc = 30 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨Mc_pow.2.2.2.2.2.2, ?_⟩
  decide +kernel

/-- **The hub's round under the turn out from the hub.** `betaC` is the hub's direction twenty ticks
on; the run's `T = -betaC` is five ticks on. -/
theorem Mc_on_hub :
    Mc ^ 5 *ᵥ DayIsHub.hVec = -betaC ∧
    Mc ^ 10 *ᵥ DayIsHub.hVec = ![-7, -9, -12, -15, -14, -12, -9, -5] ∧
    Mc ^ 15 *ᵥ DayIsHub.hVec = -DayIsHub.hVec ∧
    Mc ^ 20 *ᵥ DayIsHub.hVec = betaC ∧
    Mc ^ 30 *ᵥ DayIsHub.hVec = DayIsHub.hVec := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The hub's level of the shift (its coefficient on node 4) is -15, the same as the tower's. -/
theorem hub_level : betaC 3 = -15 ∧ Physics.Stack.Turn.beta 3 = -15 := by decide

/-- The turn out from the hub also carries the hub's direction to the day by the tower's own count
of ticks: the tower's `Mt^20 h` is `Turn.beta`, this order's `Mc^20 h` is `betaC`. -/
theorem tower_twenty : Physics.Stack.Turn.Mt ^ 20 *ᵥ DayIsHub.hVec = Physics.Stack.Turn.beta := DayIsHubSixthOn.Mt20_h

/-! ## 2. The day on the ten wires -/

/-- **The forces' five and the room's five read the day.** Five scaled pairings each (the wires are
times 5); unscaled, the forces' five read `(1, -1, -3, 3, 0)` and the room's `(-2, -1, 0, 1, 2)`. -/
theorem reading_forces : fvec betaC = [5, -5, -15, 15, 0] := by decide +kernel

theorem reading_room : rvec betaC = [-10, -5, 0, 5, 10] := by decide +kernel

/-- Both fives add to nought. -/
theorem readings_add_to_nought : (fvec betaC).sum = 0 ∧ (rvec betaC).sum = 0 := by
  decide +kernel

/-- The colour wires (slots 0, 1, 2) read an even ladder of step two (unscaled 1, -1, -3), the weak
wires (slots 3, 4) read three and nought, the nought on slot 4. -/
theorem blind_slot : (fvec betaC).getD 4 0 = 0 ∧ (fvec betaC).getD 3 0 = 15 ∧
    (∀ i, i < 3 → (fvec betaC).getD i 0 ≠ 0) := by
  decide +kernel

/-- The tower's order for contrast: the same room reading, the forces' reading with the nought on
slot 3 (unscaled `(-3, -1, 1, 0, 3)`). -/
theorem reading_forces_tower : fvec Physics.Stack.Turn.beta = [-15, -5, 5, 0, 15] := by decide +kernel

theorem reading_room_tower : rvec Physics.Stack.Turn.beta = [-10, -5, 0, 5, 10] := by decide +kernel

/-! ## 3. The charge from the day -/

/-- The forces' wires combined with whole coefficients `a` (times 5, as `Fw`). -/
def combo (a : List ℤ) : V := fun i => ((a.zip Fw).map fun p => p.1 * p.2 i).sum

/-- **The direction of the day's charge, times 5:** colour value `-1` on slots 0, 1, 2, weak value `3`
(the day's own reading) on slot 3, nought on slot 4. -/
def dirC : V := ![-5, 0, -10, -15, 0, 0, 0, 0]

theorem combo_dirC : combo [-1, -1, -1, 3, 0] = dirC := by decide +kernel

/-- The same with colour value `+1` (times 5): the negative. -/
def dirS : V := ![5, 0, 10, 15, 0, 0, 0, 0]

theorem combo_dirS : combo [1, 1, 1, -3, 0] = dirS := by decide +kernel

/-- Each combination adds to nought over the five wires (`1 + 1 + 1 - 3 + 0`, `-1 -1 -1 + 3 + 0`). -/
theorem coefficients_add_to_nought :
    ([-1, -1, -1, 3, 0] : List ℤ).sum = 0 ∧ ([1, 1, 1, -3, 0] : List ℤ).sum = 0 := by decide

theorem pair_dirC (v : V) : pairD dirC v = 5 * (elecAVec ⬝ᵥ v) := by
  simp [pairD, dirC, elecAVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem pair_dirS (v : V) : pairD dirS v = -5 * (elecAVec ⬝ᵥ v) := by
  simp [pairD, dirS, elecAVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- **The identity of vectors.** The direction of the day's charge, as a form on the nodes' coordinates
(the Cartan matrix applied), is five times the put-in charge vector. -/
theorem E8_dirC : E8 *ᵥ dirC = 5 • elecAVec := by decide +kernel

theorem pair_dirC_q3 (v : V) : pairD dirC v = 5 * q3 v := by
  rw [pair_dirC, elecAVec_eq]

/-- The direction with colour value `c / 1`, written as `(c / 5) * S`, its pairing with a vector
`v` (rational `c`). -/
def pairingQ (c : ℚ) (v : V) : ℚ := c / 5 * ((pairD dirS v : ℤ) : ℚ)

theorem pairingQ_eq (c : ℚ) (v : V) : pairingQ c v = -c * (q3 v : ℚ) := by
  unfold pairingQ
  rw [pair_dirS, elecAVec_eq]
  push_cast
  ring

/-- Whole pairings with every root. -/
def Whole (c : ℚ) : Prop := ∀ v ∈ rl, ∃ z : ℤ, pairingQ c v = z

/-- In lowest terms: no whole number above one divides all the pairings with the roots. -/
def Lowest (c : ℚ) : Prop :=
  ¬ ∃ k : ℕ, 1 < k ∧ ∀ v ∈ rl, ∃ z : ℤ, pairingQ c v = (k : ℚ) * z

/-- A root with charge `-1` (the roots of nodes 2 and 4 added), in the certified list. -/
def rootM : V := ![0, 1, 0, 1, 0, 0, 0, 0]

theorem rootM_mem : rootM ∈ rl := by decide +kernel

theorem q3_rootM : q3 rootM = -1 := by decide

theorem pairingQ_rootM (c : ℚ) : pairingQ c rootM = c := by
  rw [pairingQ_eq, q3_rootM]
  push_cast
  ring

theorem whole_of_pm (c : ℚ) (h : c = 1 ∨ c = -1) : Whole c := by
  intro v _
  rw [pairingQ_eq]
  rcases h with rfl | rfl
  · exact ⟨-(q3 v), by push_cast; ring⟩
  · exact ⟨q3 v, by ring⟩

theorem lowest_of_pm (c : ℚ) (h : c = 1 ∨ c = -1) : Lowest c := by
  rintro ⟨k, hk, hall⟩
  obtain ⟨z, hz⟩ := hall rootM rootM_mem
  rw [pairingQ_rootM] at hz
  rcases h with rfl | rfl
  · have h1 : (k : ℤ) * z = 1 := by exact_mod_cast hz.symm
    have := Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg k) h1
    omega
  · have h1 : (k : ℤ) * (-z) = 1 := by
      have : (k : ℤ) * z = -1 := by exact_mod_cast hz.symm
      linarith
    have := Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg k) h1
    omega

/-- **Whole in lowest terms exactly for `c = 1` or `c = -1`.** The direction on the forces' five
with colour value `c` on each of the three colour wires, nought on slot 4 and (so) `-3 c` on slot 3
has whole pairings with every one of the 240 roots, in lowest terms, exactly when `c` is plus or
minus one (finite check on the roots: one root has charge minus one). -/
theorem whole_lowest_iff (c : ℚ) : (Whole c ∧ Lowest c) ↔ (c = 1 ∨ c = -1) := by
  constructor
  · rintro ⟨hw, hl⟩
    obtain ⟨z, hz⟩ := hw rootM rootM_mem
    rw [pairingQ_rootM] at hz
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg z
    · rw [hk] at hz
      by_cases h1 : k = 1
      · left; rw [hz, h1]; norm_num
      · exfalso
        by_cases h0 : k = 0
        · apply hl
          refine ⟨2, by norm_num, fun v _ => ⟨0, ?_⟩⟩
          rw [pairingQ_eq, hz, h0]
          simp
        · apply hl
          refine ⟨k, by omega, fun v _ => ⟨-(q3 v), ?_⟩⟩
          rw [pairingQ_eq, hz]
          push_cast
          ring
    · rw [hk] at hz
      by_cases h1 : k = 1
      · right; rw [hz, h1]; norm_num
      · exfalso
        by_cases h0 : k = 0
        · apply hl
          refine ⟨2, by norm_num, fun v _ => ⟨0, ?_⟩⟩
          rw [pairingQ_eq, hz, h0]
          simp
        · apply hl
          refine ⟨k, by omega, fun v _ => ⟨q3 v, ?_⟩⟩
          rw [pairingQ_eq, hz]
          push_cast
          ring
  · intro h
    exact ⟨whole_of_pm c h, lowest_of_pm c h⟩

/-- **The charge from the day.** For the order out from the hub: the day reads slot 4 as nought and
slot 3 as three (times 5: 15); the directions of the family are whole and in lowest terms only at
plus or minus the put-in charge; the one whose weak value on slot 3 is the day's own is `dirC`, and it
is the put-in charge vector: `E8 dirC = 5 elecAVec` and `pairD dirC v = 5 (3 Q)` for every vector. -/
theorem charge_from_day :
    (fvec betaC).getD 4 0 = 0 ∧ (fvec betaC).getD 3 0 = 5 * 3 ∧
    (∀ c : ℚ, (Whole c ∧ Lowest c) ↔ (c = 1 ∨ c = -1)) ∧
    combo [-1, -1, -1, 3, 0] = dirC ∧ E8 *ᵥ dirC = 5 • elecAVec ∧
    (∀ v : V, pairD dirC v = 5 * q3 v) :=
  ⟨by decide +kernel, by decide +kernel, whole_lowest_iff, combo_dirC, E8_dirC, pair_dirC_q3⟩

/-! ## 4. For contrast: the tower's order reads the mirror image -/

/-- The direction built the same way from the tower's day: colour value `-1`, nought on slot 3, weak
value `+3` (the day's own) on slot 4; times 5. -/
def dirT : V := ![-5, -15, -10, -15, 0, 0, 0, 0]

theorem combo_dirT : combo [-1, -1, -1, 0, 3] = dirT := by decide +kernel

/-- It is the image of the put-in charge's direction under the mirror of node 2. -/
theorem dirT_is_mirror : refl E8 1 dirC = dirT := by decide +kernel

/-- Its pairing with a vector `v` is five times the put-in charge of the mirror of node 2 of `v`. -/
theorem pair_dirT (v : V) : pairD dirT v = 5 * q3 (refl E8 1 v) := by
  have h1 : (E8 *ᵥ v) 1 = 2 * v 1 - v 3 := by
    rw [Physics.Tick.ThreeSixtyFours.E8_eq]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have h2 : refl E8 1 v = v - (2 * v 1 - v 3) • Pi.single 1 1 := by
    rw [Physics.Stack.Nine.refl_def, h1]
  rw [h2]
  simp [pairD, dirT, q3, ceiling]
  ring

/-- **Not a multiple.** No whole-number multiples `q dirT = p dirC` except nought: `dirT` is not a
rational multiple of the put-in charge's direction. -/
theorem dirT_not_multiple : ∀ p q : ℤ, q • dirT = p • dirC → p = 0 ∧ q = 0 := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [dirT, dirC] at h0 h1
  omega

/-- The tower's reading for contrast, in one statement: nought on slot 3, three on slot 4, and the
direction built from it is the mirror image of the put-in charge and not a multiple of it. -/
theorem tower_contrast :
    fvec Physics.Stack.Turn.beta = [-15, -5, 5, 0, 15] ∧ refl E8 1 dirC = dirT ∧
      (∀ p q : ℤ, q • dirT = p • dirC → p = 0 ∧ q = 0) :=
  ⟨reading_forces_tower, dirT_is_mirror, dirT_not_multiple⟩

/-! ## 6. The four copies of one kind -/

/-- The frame shifts `pair alpha betaC` of the 16 roots of one copy (the roots with this triple of
ceilings on nodes 6, 7, 8), in the order of the certified list. -/
def framesOf (t : Physics.Particles.Families.Trip) : List ℤ :=
  (rl.filter fun v => decide (trip v = t)).map fun v => pair v betaC

/-- **The 16 frame shifts of each copy, as multisets** (each a run of ten consecutive whole numbers,
some twice). -/
theorem copies_frames :
    (framesOf (lab 0)).Perm [-6, -5, -4, -4, -3, -3, -2, -2, -1, -1, 0, 0, 1, 1, 2, 3] ∧
    (framesOf (lab 1)).Perm [-5, -4, -3, -3, -2, -2, -1, -1, 0, 0, 1, 1, 2, 2, 3, 4] ∧
    (framesOf (lab 2)).Perm [-4, -3, -2, -2, -1, -1, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5] ∧
    (framesOf (lab 3)).Perm [-3, -2, -1, -1, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 6] := by
  decide +kernel

/-- Each copy's 16 values are a run of ten consecutive frames, copy `k` from `-6 + k`. -/
theorem copies_runs : ∀ k : Fin 4,
    (framesOf (lab k)).length = 16 ∧
    (∀ x ∈ framesOf (lab k), (-6 + (k : ℤ)) ≤ x ∧ x ≤ (-6 + (k : ℤ)) + 9) ∧
    (∀ j : ℕ, j < 10 → ((-6 + (k : ℤ)) + j) ∈ framesOf (lab k)) := by
  decide +kernel

/-- The sums over the 16 are `-24, -8, 8, 24`. -/
theorem copies_sums :
    (framesOf (lab 0)).sum = -24 ∧ (framesOf (lab 1)).sum = -8 ∧
    (framesOf (lab 2)).sum = 8 ∧ (framesOf (lab 3)).sum = 24 := by
  decide +kernel

/-- **The mean frame the day moves a copy by** (sum over 16): minus three halves, minus a half, a
half, three halves, in order of arrival (copy 1 lowest). In the run's sign, the reverse. -/
theorem copies_mean :
    ((framesOf (lab 0)).sum : ℚ) / 16 = -3 / 2 ∧ ((framesOf (lab 1)).sum : ℚ) / 16 = -1 / 2 ∧
    ((framesOf (lab 2)).sum : ℚ) / 16 = 1 / 2 ∧ ((framesOf (lab 3)).sum : ℚ) / 16 = 3 / 2 := by
  obtain ⟨a, b, c, d⟩ := copies_sums
  rw [a, b, c, d]
  norm_num

/-- The sum over copy `k` is 16 times the room's reading of place `k + 1`, less 8. -/
theorem copies_room : ∀ k : Fin 4,
    (framesOf (lab k)).sum = 16 * ((rvec betaC).getD (k.val + 1) 0 / 5) - 8 := by
  decide +kernel

end Physics.Tick.DayOutFromHub
