import Physics.Tick.ThreeSixtyFours
import Physics.Tick.DayIsHub

/-!
# The three-fold turn is a product of node mirrors, and what it does to the fours

**Records:** CRY-120
**Shows:**
- Shown (every proof is a matrix identity on whole numbers, `decide +kernel`, or a finite check over the 240 roots; no `sorry`, no new axiom, no `native_decide`).**
- `prod_wordT`, `word_wordT`: `Tm` IS a product of 54 node mirrors. The word `wordT` (node numbers from 0, the first listed applied last, the order the calculator gave and `Nine.word` uses) is cut into six chunks of nine; each chunk is the product of nine mirror matrices `Turn.smat i` and equals a written-out matrix.
- `four_gram`, `outer_cycle`, `span_first`, `span_second`: for each four, the four simple roots in the order (outer, middle, outer, outer) have the D4 Gram matrix (2 on the diagonal, -1 between the middle and each outer, 0 between outers; for the first four these are nodes 2, 4, 3, 5 of the diagram, for the second four.
- `Tm_not_comm_turn`, `Tm_comm_powers`: `Tm` does NOT commute with E8's own turn `Mt` of `Physics/Turn`; of the 29 powers `Mt^k`, k = 1 to 29, it commutes only with `Mt^15` (which is minus the identity).
- `inversions`, `positive_count`: the number of positive roots (all coefficients at least nought; 120 of them) that `Tm` sends to a negative root is exactly 54.
**Does not show:**
- E8 and the order of its nodes (as `E8Storeys`); `Tm` and `Space.b0` to `b3` as given in `ThreeSixtyFours` and `Space`; the word `wordT` of 54 node mirrors (found with the calculator `model/`, a name for data, checked below); the hub's direction `hVec`, the day's shift `beta` and the relabelling `d70` (70 mirrors) as.
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Tick.ThreeFoldTurn

open Physics.E8.Storeys Matrix Physics.E8.FirstFiveStoreys Physics.Tick.ThreeSixtyFours

/-! ## 1. Tm is a product of 54 node mirrors -/

open Physics.Stack.Turn (smat)

def L1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, -1, 1;
    1, 1, 0, 0, 0, 0, -1, 1;
    1, 0, 0, 1, 0, 0, -2, 2;
    1, 0, 0, 0, 1, 0, -2, 2;
    1, 0, 0, 0, 0, 1, -2, 2;
    0, 0, 0, 0, 0, 1, -1, 1;
    0, 0, 0, 0, 0, 0, 0, 1]

def c1 : List (Fin 8) := [5, 4, 3, 2, 1, 3, 4, 5, 6]

theorem chunk1 : (c1.map smat).prod = L1 := by decide +kernel

def L2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, -1, 1, 0;
    1, 1, 0, 0, 0, -1, 1, 0;
    1, 0, 0, 1, 0, -2, 2, 0;
    1, 0, 0, 0, 1, -2, 2, 0;
    1, 0, 0, 0, 0, -1, 2, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 1, -1]

def c2 : List (Fin 8) := [7, 5, 4, 3, 2, 1, 3, 4, 5]

theorem chunk2 : (c2.map smat).prod = L2 := by decide +kernel

def L3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 1, 0, -1, 0, 1, 0;
    0, 0, 1, 0, -1, 1, 0, 0;
    1, 0, 1, 0, -1, 0, 1, 0;
    0, 0, 2, 0, -1, 0, 1, 0;
    0, 1, 1, 0, -1, 0, 1, 0;
    0, 0, 0, 1, -1, 0, 1, 0;
    0, 0, 0, 1, -1, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 1]

def c3 : List (Fin 8) := [6, 0, 2, 3, 4, 5, 1, 3, 4]

theorem chunk3 : (c3.map smat).prod = L3 := by decide +kernel

def L4 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, 0, 0, 0, 0, -1, 1;
    0, 0, 1, 0, 0, 0, -1, 1;
    0, 0, 0, 1, 0, 0, -2, 2;
    1, 0, 0, 1, 0, 0, -2, 2;
    0, 0, 0, 1, 0, 0, -1, 1;
    0, 0, 0, 0, 1, 0, -1, 1;
    0, 0, 0, 0, 0, 1, -1, 1;
    0, 0, 0, 0, 0, 0, 0, 1]

def c4 : List (Fin 8) := [2, 3, 0, 2, 1, 3, 4, 5, 6]

theorem chunk4 : (c4.map smat).prod = L4 := by decide +kernel

def L5 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 1, 0, -1, 0, 1, 0;
    0, 0, 1, 0, -1, 1, 0, 0;
    1, 0, 1, 0, -1, 0, 1, 0;
    0, 0, 2, 0, -1, 0, 1, 0;
    0, 1, 1, 0, -1, 0, 1, 0;
    0, 0, 0, 1, -1, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 1, -1]

def c5 : List (Fin 8) := [7, 0, 2, 3, 4, 5, 1, 3, 4]

theorem chunk5 : (c5.map smat).prod = L5 := by decide +kernel

def L6 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, 0, 0, 0, 0, -1, 1;
    0, 0, 1, 0, 0, 0, -1, 1;
    0, 0, 0, 1, 0, 0, -2, 2;
    1, 0, 0, 1, 0, 0, -2, 2;
    0, 0, 0, 1, 0, 0, -1, 1;
    0, 0, 0, 0, 1, 0, -1, 1;
    0, 0, 0, 0, 0, 1, -1, 1;
    0, 0, 0, 0, 0, 0, 0, 1]

def c6 : List (Fin 8) := [2, 3, 0, 2, 1, 3, 4, 5, 6]

theorem chunk6 : (c6.map smat).prod = L6 := by decide +kernel

/-- **The word.** Node numbers from 0, the first listed applied last (as `Nine.word`). -/
def wordT : List (Fin 8) := c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6

theorem wordT_length : wordT.length = 54 := by decide

theorem prod_wordT : (wordT.map smat).prod = Tm := by
  simp only [wordT, List.map_append, List.prod_append, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6]
  decide +kernel

/-- A word of node mirrors applied to a vector is the product of their matrices. -/
theorem word_mulVec (l : List (Fin 8)) (v : Fin 8 → ℤ) :
    Physics.Stack.Nine.word l v = (l.map smat).prod *ᵥ v := by
  induction l with
  | nil => simp [Physics.Stack.Nine.word]
  | cons i l ih =>
    have h : Physics.Stack.Nine.word (i :: l) v = refl E8 i (Physics.Stack.Nine.word l v) := rfl
    rw [h, Physics.Stack.Turn.refl_mulVec, ih, Matrix.mulVec_mulVec, List.map_cons, List.prod_cons]

/-- **(1) `Tm` is the product of the 54 node mirrors of `wordT`**, on every vector. -/
theorem word_wordT (v : Fin 8 → ℤ) : Physics.Stack.Nine.word wordT v = Tm *ᵥ v := by
  rw [word_mulVec, prod_wordT]

/-! ## 2. What Tm does to each four -/

/-- The first four's simple roots in the order (outer, middle, outer, outer): nodes 2, 4, 3, 5. -/
def s0 : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 0, 0, 0]
def s1 : Fin 8 → ℤ := ![0, 0, 0, 1, 0, 0, 0, 0]
def s2 : Fin 8 → ℤ := ![0, 0, 1, 0, 0, 0, 0, 0]
def s3 : Fin 8 → ℤ := ![0, 0, 0, 0, 1, 0, 0, 0]

/-- The Gram matrix (E8's form) of four vectors. -/
def gram (a b c d : Fin 8 → ℤ) : List (List ℤ) :=
  [a, b, c, d].map fun x => [a, b, c, d].map fun y => pairD x y

/-- Both fours have the Gram matrix of the D4 diagram with the middle root second. -/
theorem four_gram :
    gram s0 s1 s2 s3 = [[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]] ∧
    gram b0 b1 b2 b3 = [[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]] := by
  constructor <;> decide +kernel

/-- **(2) The turn on the first four's simple roots:** 0 to 3, 3 to 2, 2 to 0, the middle fixed. -/
theorem outer_cycle_first :
    Tm *ᵥ s0 = s3 ∧ Tm *ᵥ s3 = s2 ∧ Tm *ᵥ s2 = s0 ∧ Tm *ᵥ s1 = s1 := by decide +kernel

/-- The same permutation on the second four (`Space.b0` to `b3`). -/
theorem outer_cycle_second :
    Tm *ᵥ b0 = b3 ∧ Tm *ᵥ b3 = b2 ∧ Tm *ᵥ b2 = b0 ∧ Tm *ᵥ b1 = b1 := by decide +kernel

theorem outer_cycle :
    (Tm *ᵥ s0 = s3 ∧ Tm *ᵥ s3 = s2 ∧ Tm *ᵥ s2 = s0 ∧ Tm *ᵥ s1 = s1) ∧
    (Tm *ᵥ b0 = b3 ∧ Tm *ᵥ b3 = b2 ∧ Tm *ᵥ b2 = b0 ∧ Tm *ᵥ b1 = b1) :=
  ⟨outer_cycle_first, outer_cycle_second⟩

theorem span_perm (a0 a1 a2 a3 t0 t1 t2 t3 : Fin 8 → ℤ)
    (h0 : Tm *ᵥ a0 = t0) (h1 : Tm *ᵥ a1 = t1) (h2 : Tm *ᵥ a2 = t2) (h3 : Tm *ᵥ a3 = t3)
    (x0 x1 x2 x3 : ℤ) :
    Tm *ᵥ (x0 • a0 + x1 • a1 + x2 • a2 + x3 • a3) = x0 • t0 + x1 • t1 + x2 • t2 + x3 • t3 := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h0, h1, h2, h3]

/-- On every combination of the first four's simple roots `Tm` is the permutation of the
coefficients: the coefficient on position 0 goes to 3, 3 to 2, 2 to 0, 1 stays. -/
theorem span_first (x0 x1 x2 x3 : ℤ) :
    Tm *ᵥ (x0 • s0 + x1 • s1 + x2 • s2 + x3 • s3) = x0 • s3 + x1 • s1 + x2 • s0 + x3 • s2 := by
  have := span_perm s0 s1 s2 s3 s3 s1 s0 s2 outer_cycle_first.1 outer_cycle_first.2.2.2
    outer_cycle_first.2.2.1 outer_cycle_first.2.1 x0 x1 x2 x3
  rw [this]

theorem span_second (x0 x1 x2 x3 : ℤ) :
    Tm *ᵥ (x0 • b0 + x1 • b1 + x2 • b2 + x3 • b3) = x0 • b3 + x1 • b1 + x2 • b0 + x3 • b2 := by
  have := span_perm b0 b1 b2 b3 b3 b1 b0 b2 outer_cycle_second.1 outer_cycle_second.2.2.2
    outer_cycle_second.2.2.1 outer_cycle_second.2.1 x0 x1 x2 x3
  rw [this]

/-- Re-stated from `ThreeSixtyFours`: no chain of mirrors in roots of the two fours carries the
class 0 representative where `Tm` does; the turn is not inside the fours' own mirror groups. -/
theorem outer_not_inner : ¬ Relation.ReflTransGen Link (repOf 0) (Tm *ᵥ repOf 0) := T_not_in_fours

/-! ## 3. Against E8's own turn, the relabelling, the hub's direction and the shift -/

theorem Tm_not_comm_turn : Tm * Physics.Stack.Turn.Mt ≠ Physics.Stack.Turn.Mt * Tm := by decide +kernel

/-- Of `Mt^1` to `Mt^29`, `Tm` commutes with `Mt^15` only (`Mt^15` is minus the identity). -/
theorem Tm_comm_powers :
    (List.range 30).filter (fun k => decide (0 < k ∧ Tm * Physics.Stack.Turn.Mt ^ k = Physics.Stack.Turn.Mt ^ k * Tm)) = [15] := by
  decide +kernel

/-- It does not commute with the 70-mirror relabelling (witness: the simple root of node 1). -/
theorem Tm_not_comm_relabel :
    Tm *ᵥ Physics.Stack.Nine.word DayIsHub.d70.reverse ![1, 0, 0, 0, 0, 0, 0, 0] ≠
      Physics.Stack.Nine.word DayIsHub.d70.reverse (Tm *ᵥ ![1, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel

theorem Tm_h : Tm *ᵥ DayIsHub.hVec = ![4, 2, 4, 4, 1, -2, 0, 0] := by decide +kernel

theorem Tm_beta : Tm *ᵥ Physics.Stack.Turn.beta = ![-7, -9, -11, -16, -13, -7, -3, -1] := by decide +kernel

theorem Tm_moves_h : Tm *ᵥ DayIsHub.hVec ≠ DayIsHub.hVec ∧ Tm *ᵥ DayIsHub.hVec ≠ -DayIsHub.hVec := by
  decide +kernel

theorem Tm_moves_beta : Tm *ᵥ Physics.Stack.Turn.beta ≠ Physics.Stack.Turn.beta ∧ Tm *ᵥ Physics.Stack.Turn.beta ≠ -Physics.Stack.Turn.beta := by
  decide +kernel

/-- The hub's level (coefficient on node 4) of `Tm v`. -/
theorem level_row (v : Fin 8 → ℤ) : (Tm *ᵥ v) 3 = v 0 + v 3 + 2 * v 5 - 6 * v 6 := by
  simp [Tm, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  ring

theorem levels_not_kept :
    ∃ α : Fin 8 → ℤ, IsRoot E8 α ∧ HubArms.hubLevel (Tm *ᵥ α) ≠ HubArms.hubLevel α := by
  refine ⟨Pi.single 0 1, IsRoot.simple 0, ?_⟩
  rw [HubArms.hubLevel_eq, HubArms.hubLevel_eq, level_row]
  simp

/-- Of the 240 roots exactly 30 keep their hub level under `Tm` and 210 do not. -/
theorem level_counts :
    ((rootList (k := 8) P8).filter fun v => decide ((Tm *ᵥ v) 3 = v 3)).length = 30 ∧
    ((rootList (k := 8) P8).filter fun v => decide ((Tm *ᵥ v) 3 ≠ v 3)).length = 210 := by
  constructor <;> decide +kernel

/-! ## 4. The length of the word -/

/-- The positive roots (all coefficients at least nought): 120. -/
theorem positive_count :
    ((rootList (k := 8) P8).filter fun v => decide (∀ i, 0 ≤ v i)).length = 120 := by decide +kernel

/-- **(4) The positive roots `Tm` sends to negative roots: exactly 54.** -/
theorem inversions :
    ((rootList (k := 8) P8).filter fun v =>
      decide ((∀ i, 0 ≤ v i) ∧ ∃ i, (Tm *ᵥ v) i < 0)).length = 54 := by decide +kernel

end Physics.Tick.ThreeFoldTurn
