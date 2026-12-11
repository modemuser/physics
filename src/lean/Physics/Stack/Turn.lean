import Physics.E8.Ground
import Physics.E8.Roof
import Physics.Stack.Nine

/-!
# The turn: E8's own turn of thirty, and the nine-mirror turn

**Records:** CRY-053, CRY-080, CRY-626
**Shows:**
- Order exactly 30. `turn_eq_mulVec`: the turn is multiplication by one explicit 8 by 8 whole matrix `Mt` (the product of the eight mirror matrices, `decide +kernel`).
- Eight cycles of thirty. `eight_cycles`: eight representatives (`reps`, positive roots of lowest height in their cycles); each is back after 30 turns; the eight lists of 30 turns have 240 entries in all, free of repeats (so disjoint and each free of repeats), and a vector is a root of E8 exactly when it is one of them.
- Storeys and ceilings. `storeys_not_kept`: for each storey 1 to 7 the root of node 1 (negated) lies in it and its turn does not (it is carried to a root that reaches node 8: `turn_neg_node`); storey 8 (the roots) is carried to itself.
- Order of the product. `turnRev_turn`, `turn_turnRev`: the product in the reverse order is the inverse, for every vector, from each mirror being its own inverse (`Nine.refl_refl`); `rev_matrix`: as matrices, `Mt MtRev = 1 = MtRev Mt`, and `MtRev` also has 15th power minus the identity and 30th power the identity.
- The nine-mirror turn. `nine_turn_split`: for every nine-vector, the nine-turn is the E8 turn of its E8 part followed by the closing mirror: the E8 part becomes `u - u_8 theta` and the frame count rises by `u_8`, where `u` is the turned E8 part and `u_8` its roof ceiling.
**Does not show:**
- E8 and the order of its nodes (lattice/textbook as in `Ground`); `turn`, `turnRev`, `turn9` (the plain product of mirrors in the model's order; and "a day renders a frame" are readings: model status our reading). `reps`, `reps9`: chosen representatives (the data is checked, the choice is not a claim).
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Stack.Turn

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine

/-! ## Objects -/

/-- **The turn (put in as a name).** The mirrors of nodes 1 to 8 in the tower's order, node 1
first. -/
def turn (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  refl E8 7 (refl E8 6 (refl E8 5 (refl E8 4 (refl E8 3 (refl E8 2 (refl E8 1 (refl E8 0 v)))))))

/-- The product in the reverse order: node 8's mirror first. -/
def turnRev (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  refl E8 0 (refl E8 1 (refl E8 2 (refl E8 3 (refl E8 4 (refl E8 5 (refl E8 6 (refl E8 7 v)))))))

/-- The mirror of node `i` as a whole matrix: `v - (E8 v)_i e_i`. -/
def smat (i : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun a b => (if a = b then 1 else 0) - (if a = i then E8 i b else 0)

/-- The turn as one whole matrix (the product of the eight mirror matrices, `Mt_eq`). -/
def Mt : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 1;
     -1, -1, 0, 1, 0, 0, 0, 0]

/-- The reverse product as a matrix (`MtRev_eq`). -/
def MtRev : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, 0, 0, 0, 0, 0, -1;
     0, 0, 1, 0, 0, 0, 0, -1;
     1, 1, 0, 0, 0, 0, 0, -1;
     0, 1, 1, 0, 0, 0, 0, -1;
     0, 0, 0, 1, 0, 0, 0, -1;
     0, 0, 0, 0, 1, 0, 0, -1;
     0, 0, 0, 0, 0, 1, 0, -1;
     0, 0, 0, 0, 0, 0, 1, -1]

/-- The intermediate powers, by repeated multiplication (`pow_chain`). -/
def Mt2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0;
     -1, 0, 0, 0, 1, 0, 0, 0;
     0, -1, -1, 1, 1, 0, 0, 0;
     -1, -1, -1, 1, 1, 1, 0, 0;
     -1, -1, -1, 1, 1, 0, 1, 0;
     -1, -1, -1, 1, 1, 0, 0, 1;
     -1, -1, -1, 1, 1, 0, 0, 0;
     0, 0, -1, 0, 1, 0, 0, 0]

def Mt3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, -1, 0, 0, 1, 0, 0, 0;
     0, -1, -1, 1, 0, 1, 0, 0;
     -1, -1, 0, 0, 1, 1, 0, 0;
     -1, -2, -1, 1, 1, 1, 1, 0;
     -1, -2, -1, 1, 1, 1, 0, 1;
     -1, -2, -1, 1, 1, 1, 0, 0;
     0, -1, -1, 0, 1, 1, 0, 0;
     0, -1, 0, 0, 0, 1, 0, 0]

def Mt5 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, -1, -1, 1, 0, 0, 1, 0;
     -1, -1, -1, 1, 0, 1, 0, 1;
     -1, -2, -1, 1, 1, 0, 1, 1;
     -2, -3, -2, 2, 1, 1, 1, 1;
     -1, -2, -2, 1, 1, 1, 1, 1;
     -1, -2, -1, 1, 0, 1, 1, 1;
     -1, -1, -1, 1, 0, 0, 1, 1;
     0, -1, -1, 1, 0, 0, 0, 1]

def Mt6 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, 0, 0, 1, 0, 0, 1;
     -1, -2, -1, 1, 1, 0, 1, 0;
     -2, -2, -1, 1, 1, 1, 0, 1;
     -2, -3, -2, 1, 2, 1, 1, 1;
     -2, -3, -1, 1, 1, 1, 1, 1;
     -2, -2, -1, 1, 1, 0, 1, 1;
     -1, -2, -1, 1, 1, 0, 0, 1;
     -1, -1, 0, 0, 1, 0, 0, 0]

def Mt10 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, -1, 1, 0, 0, 1, 0;
     -1, -2, -1, 1, 0, 1, 0, 1;
     -1, -2, -2, 1, 1, 0, 1, 1;
     -2, -3, -2, 1, 1, 1, 1, 1;
     -1, -2, -2, 1, 0, 1, 1, 1;
     -1, -2, -1, 1, 0, 0, 1, 1;
     -1, -1, -1, 1, 0, 0, 0, 1;
     0, -1, -1, 1, 0, 0, 0, 0]

/-- One turn, as the matrix applied to a vector (computes fast; `turn_eq_mulVec`). -/
def step (v : Fin 8 → ℤ) : Fin 8 → ℤ := Mt *ᵥ v

theorem refl_mulVec (i : Fin 8) (v : Fin 8 → ℤ) : refl E8 i v = smat i *ᵥ v := by
  funext a
  rw [Nine.refl_def]
  by_cases h : a = i
  · subst h
    simp [smat, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  · simp [smat, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, h]

theorem Mt_eq :
    smat 7 * (smat 6 * (smat 5 * (smat 4 * (smat 3 * (smat 2 * (smat 1 * smat 0)))))) = Mt := by
  decide +kernel

theorem MtRev_eq :
    smat 0 * (smat 1 * (smat 2 * (smat 3 * (smat 4 * (smat 5 * (smat 6 * smat 7)))))) = MtRev := by
  decide +kernel

theorem turn_eq_mulVec (v : Fin 8 → ℤ) : turn v = Mt *ᵥ v := by
  unfold turn
  simp only [refl_mulVec, Matrix.mulVec_mulVec]
  rw [Mt_eq]

theorem turnRev_eq_mulVec (v : Fin 8 → ℤ) : turnRev v = MtRev *ᵥ v := by
  unfold turnRev
  simp only [refl_mulVec, Matrix.mulVec_mulVec]
  rw [MtRev_eq]

theorem turn_eq_step : turn = step := funext turn_eq_mulVec

theorem turn_isRoot {v : Fin 8 → ℤ} (h : IsRoot E8 v) : IsRoot E8 (turn v) :=
  IsRoot.refl 7 (IsRoot.refl 6 (IsRoot.refl 5 (IsRoot.refl 4 (IsRoot.refl 3 (IsRoot.refl 2
    (IsRoot.refl 1 (IsRoot.refl 0 h)))))))

theorem iterate_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (v : Fin n → ℤ) :
    (fun w => A *ᵥ w)^[k] v = (A ^ k) *ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Matrix.mulVec_mulVec, pow_succ']

theorem iter_eq (k : ℕ) (v : Fin 8 → ℤ) : step^[k] v = (Mt ^ k) *ᵥ v := iterate_mulVec Mt k v

/-! ## 1. Order exactly 30 -/

/-- The chain of powers by repeated multiplication, each step a small 8 by 8 product. -/
theorem pow_chain :
    Mt * Mt = Mt2 ∧ Mt2 * Mt = Mt3 ∧ Mt3 * Mt2 = Mt5 ∧ Mt3 * Mt3 = Mt6 ∧ Mt5 * Mt5 = Mt10 ∧
      Mt10 * Mt5 = -1 ∧ (-1 : Matrix (Fin 8) (Fin 8) ℤ) * -1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem Mt_pow :
    Mt ^ 2 = Mt2 ∧ Mt ^ 3 = Mt3 ∧ Mt ^ 5 = Mt5 ∧ Mt ^ 6 = Mt6 ∧ Mt ^ 10 = Mt10 ∧
      Mt ^ 15 = -1 ∧ Mt ^ 30 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem not_one : Mt6 ≠ 1 ∧ Mt10 ≠ 1 ∧ (-1 : Matrix (Fin 8) (Fin 8) ℤ) ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **Order exactly 30.** -/
theorem order_thirty : orderOf Mt = 30 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨Mt_pow.2.2.2.2.2.2, ?_⟩
  decide +kernel

/-! ## 2. Eight cycles of thirty -/

/-- Representatives, one root from each of the eight cycles (positive roots of lowest height). -/
def reps : List (Fin 8 → ℤ) :=
  [![0, 0, 0, 0, 0, 0, 0, 1],
   ![0, 0, 1, 0, 0, 0, 0, 0],
   ![0, 1, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 1, 1],
   ![1, 0, 1, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 1, 1, 1],
   ![0, 0, 0, 0, 1, 1, 1, 1],
   ![1, 1, 1, 1, 0, 0, 0, 0]]

/-- The 30 turns of a root: the root, its turn, the turn of that, ... (30 entries). -/
def orbit (r : Fin 8 → ℤ) : List (Fin 8 → ℤ) := List.iterate step r 30

def allOrbits : List (Fin 8 → ℤ) := reps.flatMap orbit

/-- Vectors as lists of whole numbers: cheap to compare in a finite check. -/
def toL (v : Fin 8 → ℤ) : List ℤ := List.ofFn v

theorem toL_inj : Function.Injective toL := List.ofFn_injective

theorem cover_of_toL {l₁ l₂ : List (Fin 8 → ℤ)} (h : ∀ x ∈ l₁.map toL, x ∈ l₂.map toL) :
    ∀ v ∈ l₁, v ∈ l₂ := fun v hv =>
  (List.mem_map_of_injective toL_inj).1 (h _ (List.mem_map.2 ⟨v, hv, rfl⟩))

theorem nodup_of_toL {l : List (Fin 8 → ℤ)} (h : (l.map toL).Nodup) : l.Nodup :=
  List.Nodup.of_map _ h

theorem reps_return : ∀ r ∈ reps, step^[30] r = r := by decide +kernel

theorem allOrbits_nodup : allOrbits.Nodup :=
  nodup_of_toL (by decide +kernel)

theorem allOrbits_length : allOrbits.length = 240 := by decide +kernel

theorem allOrbits_sub : ∀ x ∈ allOrbits, x ∈ rootList (k := 8) P8 :=
  cover_of_toL (by decide +kernel)

theorem allOrbits_cov : ∀ v ∈ rootList (k := 8) P8, v ∈ allOrbits :=
  cover_of_toL (by decide +kernel)

/-- **Eight cycles of thirty.** The eight cycles are disjoint and cover exactly the roots. -/
theorem eight_cycles :
    reps.length = 8 ∧ (∀ r ∈ reps, step^[30] r = r) ∧ (∀ r ∈ reps, (orbit r).length = 30) ∧
      allOrbits.Nodup ∧ allOrbits.length = 240 ∧ (∀ v, IsRoot E8 v ↔ v ∈ allOrbits) := by
  refine ⟨by decide +kernel, reps_return, fun r _ => by simp [orbit], allOrbits_nodup,
    allOrbits_length, ?_⟩
  intro v
  constructor
  · intro h; exact allOrbits_cov v (cert8.mem_rootList.1 h)
  · intro h; exact cert8.mem_rootList.2 (allOrbits_sub v h)

/-- The 6th, 10th and 15th turns fix none of the 240 roots (the 15th is minus the root). -/
theorem moves_on_roots :
    ∀ v ∈ rootList (k := 8) P8, step^[6] v ≠ v ∧ step^[10] v ≠ v ∧ step^[15] v ≠ v := by
  have h : ∀ v ∈ rootList (k := 8) P8, Mt6 *ᵥ v ≠ v ∧ Mt10 *ᵥ v ≠ v ∧
      (-1 : Matrix (Fin 8) (Fin 8) ℤ) *ᵥ v ≠ v := by decide +kernel
  intro v hv
  obtain ⟨a, b, c⟩ := h v hv
  rw [iter_eq, iter_eq, iter_eq, Mt_pow.2.2.2.1, Mt_pow.2.2.2.2.1, Mt_pow.2.2.2.2.2.1]
  exact ⟨a, b, c⟩

/-- **No root is fixed by any power of the turn below 30.** -/
theorem no_root_fixed {v : Fin 8 → ℤ} (hv : IsRoot E8 v) {k : ℕ} (hk0 : 0 < k) (hk : k < 30) :
    step^[k] v ≠ v := by
  intro hfix
  have h30 : step^[30] v = v := by rw [iter_eq, Mt_pow.2.2.2.2.2.2, Matrix.one_mulVec]
  have hP30 : Function.IsPeriodicPt step 30 v := h30
  have hPk : Function.IsPeriodicPt step k v := hfix
  have hd30 := hP30.minimalPeriod_dvd
  have hdk := hPk.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod step v := hP30.minimalPeriod_pos (by norm_num)
  have hle : Function.minimalPeriod step v ≤ k := Nat.le_of_dvd hk0 hdk
  have key : ∀ p < 30, 0 < p → p ∣ 30 → p ∣ 6 ∨ p ∣ 10 ∨ p ∣ 15 := by decide
  have hper : Function.IsPeriodicPt step (Function.minimalPeriod step v) v :=
    Function.isPeriodicPt_minimalPeriod step v
  have hm := moves_on_roots v (cert8.mem_rootList.1 hv)
  rcases key _ (by omega) hpos hd30 with h | h | h
  · exact hm.1 (hper.trans_dvd h)
  · exact hm.2.1 (hper.trans_dvd h)
  · exact hm.2.2 (hper.trans_dvd h)

/-! ## 3. Storeys and ceilings -/

theorem turn_neg_node : turn (-(node 0)) = ![1, 0, 1, 1, 1, 1, 1, 1] := by
  rw [turn_eq_mulVec]; decide +kernel

/-- **No storey below the roof is carried into itself.** For storeys 1 to 7: the root of node 1
(negated) is in the storey and its turn is not (it reaches node 8). The roof, storey 8, is carried
to itself. -/
theorem storeys_not_kept :
    (∀ n : ℕ, 1 ≤ n → n ≤ 7 → ∃ r ∈ Storey n, turn r ∉ Storey n) ∧
      (∀ v ∈ Storey 8, turn v ∈ Storey 8) := by
  refine ⟨fun n h1 h7 => ⟨-(node 0), ⟨(node_isRoot 0).neg cert8.diag, fun j hj => ?_⟩, ?_⟩, ?_⟩
  · have : j ≠ 0 := by
      intro e; subst e; simp at hj; omega
    simp [node, Pi.single_apply, this]
  · rintro ⟨_, h⟩
    have := h 7 (by omega)
    rw [turn_neg_node] at this
    simp at this
  · intro v hv
    exact ⟨turn_isRoot hv.1, fun j _ => by omega⟩

/-- The ceilings of step `n` along the 30 turns of a root. -/
def ceilSeq (n : Fin 8) (r : Fin 8 → ℤ) : List ℤ := (orbit r).map (ceiling n)

/-- **The hub's ceiling and the roof's ceiling along two cycles.** First the cycle of node 8's root
(hub ceiling, then roof ceiling), then the cycle of the top root theta (the representative
`(1, 1, 1, 1, 0, 0, 0, 0)` lies in it). Each is a list of 30 whole numbers, nought in the sum. -/
theorem ceiling_cycles :
    ceilSeq 3 ![0, 0, 0, 0, 0, 0, 0, 1] = [0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, -1, -1, -2, -1, -1, -1, -1, -1] ∧
    ceilSeq 7 ![0, 0, 0, 0, 0, 0, 0, 1] = [1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, -1] ∧
    ceilSeq 3 ![1, 1, 1, 1, 0, 0, 0, 0] = [1, -1, -2, -3, -4, -5, -6, -6, -6, -6, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 6, 6, 6, 6, 5, 4, 3, 2] ∧
    ceilSeq 7 ![1, 1, 1, 1, 0, 0, 0, 0] = [0, -1, -1, -1, -1, -1, -2, -1, -1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0] ∧
    θ ∈ orbit ![1, 1, 1, 1, 0, 0, 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem sum_mulVec_range {m : ℕ} (A : ℕ → Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) :
    (∑ k ∈ Finset.range m, A k) *ᵥ v = ∑ k ∈ Finset.range m, A k *ᵥ v := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Matrix.add_mulVec, ih]

/-- The 30 powers of the turn add to the zero matrix. -/
theorem geom_zero : ∑ k ∈ Finset.range 30, Mt ^ k = 0 := by decide +kernel

/-- **The sum of every ceiling over a cycle is nought.** For every vector, every storey's ceiling. -/
theorem cycle_sum_zero (n : Fin 8) (v : Fin 8 → ℤ) :
    ∑ k ∈ Finset.range 30, ceiling n (step^[k] v) = 0 := by
  have h : (∑ k ∈ Finset.range 30, step^[k] v) = 0 := by
    simp only [iter_eq]
    rw [← sum_mulVec_range, geom_zero, Matrix.zero_mulVec]
  have h2 := congrFun h n
  simpa [Finset.sum_apply, ceiling] using h2

/-! ## 4. The reverse order -/

theorem turnRev_turn (v : Fin 8 → ℤ) : turnRev (turn v) = v := by
  unfold turnRev turn
  simp only [refl_refl]

theorem turn_turnRev (v : Fin 8 → ℤ) : turn (turnRev v) = v := by
  unfold turnRev turn
  simp only [refl_refl]

theorem rev_matrix : Mt * MtRev = 1 ∧ MtRev * Mt = 1 ∧ MtRev ^ 15 = -1 ∧ MtRev ^ 30 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## 5. The nine-mirror turn -/

/-- The product of all nine mirrors of E9: nodes 1 to 8, then the closing node. -/
def turn9 (v : Fin 9 → ℤ) : Fin 9 → ℤ :=
  mirror9 8 (mirror9 7 (mirror9 6 (mirror9 5 (mirror9 4 (mirror9 3 (mirror9 2
    (mirror9 1 (mirror9 0 v))))))))

/-- The mirror of node `i` of E9 as a whole 9 by 9 matrix. -/
def smat9 (i : Fin 9) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun a b => (if a = b then 1 else 0) - (if a = i then C9 i b else 0)

/-- The nine-turn as one whole matrix (`M9_eq`). -/
def M9 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1;
     -1, -1, 0, 1, 0, 0, 0, 0, 0]

/-- Its 30th power, written out: the identity plus `delta` times the row `cc` (`M9_pow_thirty`). -/
def shiftM : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-3, -6, -4, 2, 2, 2, 2, 2, 2;
     -6, -8, -6, 3, 3, 3, 3, 3, 3;
     -8, -12, -7, 4, 4, 4, 4, 4, 4;
     -12, -18, -12, 7, 6, 6, 6, 6, 6;
     -10, -15, -10, 5, 6, 5, 5, 5, 5;
     -8, -12, -8, 4, 4, 5, 4, 4, 4;
     -6, -9, -6, 3, 3, 3, 4, 3, 3;
     -4, -6, -4, 2, 2, 2, 2, 3, 2;
     -2, -3, -2, 1, 1, 1, 1, 1, 2]

/-- The row: `(-2, -3, -2, 1, 1, 1, 1, 1, 1)`; it kills `delta`. -/
def cc : Fin 9 → ℤ := ![-2, -3, -2, 1, 1, 1, 1, 1, 1]

/-- The vector of the shift in the nodes' coordinates: `E8 beta = (-2, -3, -2, 1, 1, 1, 1, 1)`. -/
def beta : Fin 8 → ℤ := ![-7, -9, -12, -15, -10, -6, -3, -1]

/-- One nine-turn, the matrix applied (`turn9_eq`). -/
def step9 (v : Fin 9 → ℤ) : Fin 9 → ℤ := M9 *ᵥ v

theorem mirror9_mulVec (i : Fin 9) (v : Fin 9 → ℤ) : mirror9 i v = smat9 i *ᵥ v := by
  funext a
  unfold mirror9
  by_cases h : a = i
  · subst h
    simp [smat9, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  · simp [smat9, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, h]

theorem M9_eq :
    smat9 8 * (smat9 7 * (smat9 6 * (smat9 5 * (smat9 4 * (smat9 3 * (smat9 2 *
      (smat9 1 * smat9 0))))))) = M9 := by
  decide +kernel

theorem turn9_eq_mulVec (v : Fin 9 → ℤ) : turn9 v = M9 *ᵥ v := by
  unfold turn9
  simp only [mirror9_mulVec, Matrix.mulVec_mulVec]
  rw [M9_eq]

theorem iter9_eq (k : ℕ) (v : Fin 9 → ℤ) : step9^[k] v = (M9 ^ k) *ᵥ v := iterate_mulVec M9 k v

theorem M9_pow_thirty : M9 ^ 30 = shiftM := by decide +kernel

theorem cc_dot (v : Fin 9 → ℤ) : cc ⬝ᵥ v = pair (wOf v) beta := by
  simp [cc, beta, pair, wOf, dotProduct, mulVec, Fin.sum_univ_succ, E8, CartanMatrix.E] <;> ring

theorem shiftM_mulVec (v : Fin 9 → ℤ) : shiftM *ᵥ v = v + (cc ⬝ᵥ v) • delta := by
  funext i
  fin_cases i <;>
    simp [shiftM, cc, delta, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- **Thirty nine-turns are a pure shift.** On every nine-vector: the E8 part stays, the frame count
moves by `<alpha, beta>`. -/
theorem thirty_is_shift (v : Fin 9 → ℤ) : step9^[30] v = shiftBy beta v := by
  rw [iter9_eq, M9_pow_thirty, shiftM_mulVec, cc_dot]
  rfl

theorem thirty_ofPair (α : Fin 8 → ℤ) (n : ℤ) :
    step9^[30] (ofPair α n) = ofPair α (n + pair α beta) := by
  rw [thirty_is_shift, shiftBy_ofPair]

theorem thirty_on_root (α : Fin 8 → ℤ) (n : ℤ) :
    wOf (step9^[30] (ofPair α n)) = α ∧ frameOf (step9^[30] (ofPair α n)) = n + pair α beta := by
  rw [thirty_ofPair, wOf_ofPair, frameOf_ofPair]
  exact ⟨rfl, rfl⟩

/-- `m` times thirty nine-turns move the frame count `m` times as far. -/
theorem thirty_m (α : Fin 8 → ℤ) (m : ℕ) :
    ∀ n : ℤ, step9^[30 * m] (ofPair α n) = ofPair α (n + m * pair α beta) := by
  induction m with
  | zero => intro n; simp
  | succ m ih =>
    intro n
    have e : 30 * (m + 1) = 30 * m + 30 := by ring
    rw [e, Function.iterate_add_apply, thirty_ofPair, ih]
    congr 1
    push_cast
    ring

/-- If the net shift is not nought, the frame never comes back after whole rounds of thirty. -/
theorem never_back (α : Fin 8 → ℤ) (n : ℤ) (h : pair α beta ≠ 0) {m : ℕ} (hm : 0 < m) :
    step9^[30 * m] (ofPair α n) ≠ ofPair α n := by
  intro e
  rw [thirty_m] at e
  have := (ofPair_inj e).2
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have : (m : ℤ) * pair α beta = 0 := by omega
  rcases mul_eq_zero.1 this with h1 | h1
  · exact hm' h1
  · exact h h1

theorem pair_beta_beta : pair beta beta = 30 := by decide

/-- The net shift in 30 turns takes the values -6 to 6 on the 240 roots, with counts
5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5 (they add to 240). -/
theorem shift_counts :
    ((List.range 13).map fun i =>
      ((rootList (k := 8) P8).filter fun α => decide (pair α beta = (i : ℤ) - 6)).length) =
      [5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5] := by
  decide +kernel

theorem shift_range {α : Fin 8 → ℤ} (h : IsRoot E8 α) : -6 ≤ pair α beta ∧ pair α beta ≤ 6 := by
  have key : ∀ w ∈ rootList (k := 8) P8, -6 ≤ pair w beta ∧ pair w beta ≤ 6 := by
    decide +kernel
  exact key α (cert8.mem_rootList.1 h)

/-- **The nine-turn is the E8 turn, then the closing mirror.** The E8 part becomes `u - u_8 theta`
and the frame count rises by `u_8`, where `u` is the turned E8 part and `u_8` its coefficient on node
8 (its roof ceiling). -/
theorem nine_turn_split (v : Fin 9 → ℤ) :
    wOf (turn9 v) = turn (wOf v) - (turn (wOf v)) 7 • θ ∧
      frameOf (turn9 v) = frameOf v + (turn (wOf v)) 7 := by
  have n0 : ∀ u, wOf (mirror9 0 u) = refl E8 0 (wOf u) ∧ frameOf (mirror9 0 u) = frameOf u :=
    fun u => mirror_node 0 u
  have n1 : ∀ u, wOf (mirror9 1 u) = refl E8 1 (wOf u) ∧ frameOf (mirror9 1 u) = frameOf u :=
    fun u => mirror_node 1 u
  have n2 : ∀ u, wOf (mirror9 2 u) = refl E8 2 (wOf u) ∧ frameOf (mirror9 2 u) = frameOf u :=
    fun u => mirror_node 2 u
  have n3 : ∀ u, wOf (mirror9 3 u) = refl E8 3 (wOf u) ∧ frameOf (mirror9 3 u) = frameOf u :=
    fun u => mirror_node 3 u
  have n4 : ∀ u, wOf (mirror9 4 u) = refl E8 4 (wOf u) ∧ frameOf (mirror9 4 u) = frameOf u :=
    fun u => mirror_node 4 u
  have n5 : ∀ u, wOf (mirror9 5 u) = refl E8 5 (wOf u) ∧ frameOf (mirror9 5 u) = frameOf u :=
    fun u => mirror_node 5 u
  have n6 : ∀ u, wOf (mirror9 6 u) = refl E8 6 (wOf u) ∧ frameOf (mirror9 6 u) = frameOf u :=
    fun u => mirror_node 6 u
  have n7 : ∀ u, wOf (mirror9 7 u) = refl E8 7 (wOf u) ∧ frameOf (mirror9 7 u) = frameOf u :=
    fun u => mirror_node 7 u
  have key : wOf (mirror9 7 (mirror9 6 (mirror9 5 (mirror9 4 (mirror9 3 (mirror9 2
      (mirror9 1 (mirror9 0 v)))))))) = turn (wOf v) ∧
      frameOf (mirror9 7 (mirror9 6 (mirror9 5 (mirror9 4 (mirror9 3 (mirror9 2
      (mirror9 1 (mirror9 0 v)))))))) = frameOf v := by
    simp only [(n7 _).1, (n6 _).1, (n5 _).1, (n4 _).1, (n3 _).1, (n2 _).1, (n1 _).1, (n0 _).1,
      (n7 _).2, (n6 _).2, (n5 _).2, (n4 _).2, (n3 _).2, (n2 _).2, (n1 _).2, (n0 _).2, turn] <;>
    first | done | exact ⟨rfl, rfl⟩ | exact ⟨trivial, trivial⟩
  unfold turn9
  rw [(mirror_closing _).1, (mirror_closing _).2, key.1, key.2]
  exact ⟨rfl, rfl⟩

/-- Representatives of the cycles of the nine-turn's action on the E8 part, each with its length. -/
def reps9 : List ((Fin 8 → ℤ) × ℕ) :=
  [(![0, 0, 0, 0, 0, 0, 0, 1], 30),
   (![0, 0, 1, 1, 0, 0, 0, 0], 30),
   (![0, 0, 1, 0, 0, 0, 0, 0], 15),
   (![0, 0, 0, 0, 0, 0, 1, 1], 15),
   (![1, 0, 1, 0, 0, 0, 0, 0], 15),
   (![0, 0, 0, 0, 1, 1, 1, 1], 15),
   (![0, 0, 1, 1, 1, 1, 1, 0], 15),
   (![0, 1, 1, 2, 1, 0, 0, 0], 15),
   (![0, 1, 0, 0, 0, 0, 0, 0], 10),
   (![0, 0, 0, 0, 0, 1, 1, 1], 10),
   (![0, 0, 1, 1, 1, 1, 1, 1], 10),
   (![1, 1, 1, 1, 1, 1, 1, 0], 10),
   (![0, 0, 0, 1, 1, 1, 1, 1], 6),
   (![1, 1, 1, 1, 1, 0, 0, 0], 6),
   (![-2, -3, -4, -5, -4, -3, -2, -1], 5),
   (![0, 0, 1, 1, 1, 0, 0, 0], 5),
   (![1, 1, 1, 1, 0, 0, 0, 0], 5),
   (![0, 1, 1, 2, 2, 1, 0, 0], 5),
   (![1, 1, 2, 3, 3, 2, 1, 0], 5),
   (![1, 2, 3, 4, 4, 3, 2, 1], 5),
   (![0, 1, 1, 2, 1, 1, 1, 0], 3),
   (![1, 2, 2, 4, 3, 2, 2, 1], 3),
   (![1, 1, 2, 3, 2, 2, 1, 1], 2)]

/-- The E8 parts along the `p.2` nine-turns of the root `p.1` (frame count 0): the start, then each
nine-turn of the last (`p.2` entries). -/
def orbit9 (p : (Fin 8 → ℤ) × ℕ) : List (Fin 8 → ℤ) :=
  (List.iterate step9 (ofPair p.1 0) p.2).map wOf

def allOrbits9 : List (Fin 8 → ℤ) := reps9.flatMap orbit9

theorem reps9_return : ∀ p ∈ reps9, wOf (step9^[p.2] (ofPair p.1 0)) = p.1 := by
  decide +kernel

theorem allOrbits9_nodup : allOrbits9.Nodup :=
  nodup_of_toL (by decide +kernel)

theorem allOrbits9_length : allOrbits9.length = 240 := by decide +kernel

theorem allOrbits9_sub : ∀ x ∈ allOrbits9, x ∈ rootList (k := 8) P8 :=
  cover_of_toL (by decide +kernel)

theorem allOrbits9_cov : ∀ v ∈ rootList (k := 8) P8, v ∈ allOrbits9 :=
  cover_of_toL (by decide +kernel)

/-- **The nine-turn on the E8 part: 23 cycles of lengths dividing 30**, not eight of thirty. Disjoint,
and covering exactly the roots. -/
theorem nine_cycles :
    reps9.length = 23 ∧ reps9.map Prod.snd = [30, 30, 15, 15, 15, 15, 15, 15, 10, 10, 10, 10, 6, 6, 5, 5, 5, 5, 5, 5, 3, 3, 2] ∧
      (∀ p ∈ reps9, p.2 ∣ 30) ∧ (∀ p ∈ reps9, wOf (step9^[p.2] (ofPair p.1 0)) = p.1) ∧
      allOrbits9.Nodup ∧ allOrbits9.length = 240 ∧ (∀ v, IsRoot E8 v ↔ v ∈ allOrbits9) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, reps9_return, allOrbits9_nodup,
    allOrbits9_length, ?_⟩
  intro v
  constructor
  · intro h; exact allOrbits9_cov v (cert8.mem_rootList.1 h)
  · intro h; exact cert8.mem_rootList.2 (allOrbits9_sub v h)

/-- The frame count over the 30 nine-turns (31 entries, from frame 0) of a root. -/
def frameSeq (r : Fin 8 → ℤ) : List ℤ :=
  (List.iterate step9 (ofPair r 0) 31).map frameOf

/-- **The frame counts over 30 nine-turns, one root from each of the 23 cycles.** The last entry of
each row is the net shift `<alpha, beta>` (`frame_last`). -/
theorem frame_tables :
    reps9.map (fun p => frameSeq p.1) =
      [[0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 2, 1],
   [0, 1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, -1, -1, 0, -1, 0, -1, -1, -1, 0, -1, -1, -1, -1, -1],
   [0, 0, -1, 0, 0, -1, 0, -1, -1, 0, -1, -1, -1, -1, -1, -1, -1, -2, -1, -1, -2, -1, -2, -2, -1, -2, -2, -2, -2, -2, -2],
   [0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 2, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 1, 2, 3, 2],
   [0, -1, -1, 0, -1, -1, -1, -2, -1, -1, -2, -2, -2, -2, -2, -2, -3, -3, -2, -3, -3, -3, -4, -3, -3, -4, -4, -4, -4, -4, -4],
   [0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 2, 3, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 3, 4, 4, 4, 5, 4],
   [0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2],
   [0, 1, 0, -1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, -1, -1, 0, -1, -2, -1, -1, -1, -1, -2, -2, -1, -1, -2, -2, -2, -2],
   [0, -1, 0, -1, 0, -1, -1, -1, -1, -1, -1, -2, -1, -2, -1, -2, -2, -2, -2, -2, -2, -3, -2, -3, -2, -3, -3, -3, -3, -3, -3],
   [0, 0, 0, 1, 1, 1, 0, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1, 2, 2, 3, 2, 2, 2, 3, 3, 3, 2, 3, 3, 4, 3],
   [0, 1, 0, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3, 2, 3, 3, 3, 3, 3, 3, 4, 3],
   [0, -1, 0, 0, 0, -1, -1, -1, 0, -1, -1, -2, -1, -1, -1, -2, -2, -2, -1, -2, -2, -3, -2, -2, -2, -3, -3, -3, -2, -3, -3],
   [0, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 5, 4, 5, 5, 5, 5, 6, 5],
   [0, -1, 0, -1, -1, -1, -1, -2, -1, -2, -2, -2, -2, -3, -2, -3, -3, -3, -3, -4, -3, -4, -4, -4, -4, -5, -4, -5, -5, -5, -5],
   [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6],
   [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, -1, -1, -1, -1, -1, -2, -2, -2, -2, -2, -3, -3, -3, -3, -3, -4, -4, -4, -4, -4, -5, -5, -5, -5, -5, -6, -6, -6, -6, -6],
   [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0],
   [0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0],
   [0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0],
   [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0],
   [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0],
   [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]] := by
  decide +kernel

theorem frame_last (α : Fin 8 → ℤ) :
    frameOf (step9^[30] (ofPair α 0)) = pair α beta := by
  rw [(thirty_on_root α 0).2]; ring

end Physics.Stack.Turn
