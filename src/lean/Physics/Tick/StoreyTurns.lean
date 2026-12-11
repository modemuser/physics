import Physics.E8.Ground
import Physics.E8.FirstFiveStoreys
import Physics.Tick.HubArms
import Physics.Stack.Turn

/-!
# Each storey's own turn

**Records:** CRY-117
**Shows:**
- Shown (every statement is an identity of whole 8 by 8 or 9 by 9 tables, by `decide +kernel`; a power is checked as `A ^ k` directly, at most 29 powers of one 8 by 8 table; nothing over the 240 roots).**
- `T1_eq` .. `T7_eq`: the written-out tables are the products of node mirrors. `order_T1` .. `order_T7`, `order_T8` (`Turn.order_thirty`): the orders are exactly 2, 2, 6, 5, 8, 12, 18, 30 (the power is the identity and no smaller positive power is). `storey_orders`: the list.
- The two fours. `TF` = mirrors of nodes 2, 3, 4, 5 in that order; `TB` = mirrors in `Space.b0`, `b1`, `b2`, `b3` in that order (`rmat` is the mirror in a root `r`: `v - <v, r> r`, and `rmat_mulVec`, `rmat_node` tie it to the node mirrors). `order_TF`, `order_TB`: order exactly 6.
- The seven mirrors of nodes 1, 2, 3, 4, 5, 7, 8 (node 6 left out): `P24`, `P24_eq`, `order_P24`: order exactly 24. `P24_split`: `P24 = A78 * T5` with `T5` (order 8, nodes 1 to 5) and `A78` (order 3, nodes 7, 8; `order_A78`), and `T5_A78_commute` (they commute).
- With the closing mirror (node 9 of E9, `Turn.smat9 8`): `Lb` lifts `TF * TB2` to nine numbers (`lift_ofPair`: the E8 part is turned, the frame count kept); `Nb = smat9 8 * Lb`; `Nb_pow_six`: `Nb ^ 6` is the identity plus `delta` times the row `ccB`; `six_is_shift`: on every nine-vector `Nb^6` is `Nine.shiftBy betaB`.
**Does not show:**
- E8 and Bourbaki's node order (`Ground`, lattice/textbook); `T n`, `TF`, `TB`, `TB2`, `P24`, `Lb`, `Nb` as the products of mirrors in the stated orders (plain meaning of the words; that the machine takes any of these steps, or that a step is a day, is our picture and is NOT shown); the lift `Lb` (the natural one: E8.
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Tick.StoreyTurns

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
  Physics.Stack.Turn

/-! ## Objects -/

/-- The mirror in a root `r` as a whole matrix: `v - <v, r> r`. -/
def rmat (r : Fin 8 → ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun a b => (if a = b then 1 else 0) - r a * (E8 *ᵥ r) b

theorem rmat_mulVec (r v : Fin 8 → ℤ) : rmat r *ᵥ v = v - pair v r • r := by
  funext a
  have h : (rmat r *ᵥ v) a = v a - r a * ∑ b, (E8 *ᵥ r) b * v b := by
    simp only [rmat, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc,
      ← Finset.mul_sum]
  rw [h]
  simp only [pair, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm]
  congr 2
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem rmat_node : ∀ i : Fin 8, rmat (Pi.single i 1) = smat i := by decide +kernel

/-- The turn of storey 1 as a whole matrix (`T1_eq`). -/
def T1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

/-- The turn of storey 2 as a whole matrix (`T2_eq`). -/
def T2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

/-- The turn of storey 3 as a whole matrix (`T3_eq`). -/
def T3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

/-- The turn of storey 4 as a whole matrix (`T4_eq`). -/
def T4 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

/-- The turn of storey 5 as a whole matrix (`T5_eq`). -/
def T5 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

/-- The turn of storey 6 as a whole matrix (`T6_eq`). -/
def T6 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

/-- The turn of storey 7 as a whole matrix (`T7_eq`). -/
def T7 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 1]

/-- The first four's own turn: mirrors of nodes 2, 3, 4, 5 in that order (`TF_eq`). -/
def TF : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0;
     1, -1, -1, 1, 1, 0, 0, 0;
     1, -1, -1, 1, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

/-- The cube of `TF`, written out (`TF_cube_eq`). -/
def TF3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     1, -1, 0, 0, 0, 1, 0, 0;
     2, 0, -1, 0, 0, 1, 0, 0;
     2, 0, 0, -1, 0, 2, 0, 0;
     1, 0, 0, 0, -1, 2, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

/-- The second four's own turn: mirrors in `b0`, `b1`, `b2`, `b3` in that order (`TB_eq`). -/
def TB : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, -2;
     1, 1, 0, 0, 0, -1, 1, -3;
     1, 0, 1, 0, 0, -1, 1, -4;
     2, 0, 0, 1, 0, -2, 2, -6;
     2, 0, 0, 0, 1, -2, 2, -5;
     2, 0, 0, 0, 0, -1, 2, -4;
     1, 0, 0, 0, 0, 0, 1, -3;
     0, 0, 0, 0, 0, 0, 1, -2]

/-- The second four's turn for the other simple system `(0,..,0,1,0)`, `(0,1,1,2,2,2,1,0)`, `(2,2,3,4,3,2,1,0)`, `(0,..,0,1)`, the one run 1358 took (`TB2_eq`). -/
def TB2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 0, 0, 0, 0, 0, 2;
     -1, 1, 0, 0, 0, -1, 0, 3;
     -2, 0, 1, 0, 0, -1, 0, 4;
     -2, 0, 0, 1, 0, -2, 0, 6;
     -1, 0, 0, 0, 1, -2, 0, 5;
     0, 0, 0, 0, 0, -1, 0, 4;
     0, 0, 0, 0, 0, 0, -1, 3;
     0, 0, 0, 0, 0, 0, -1, 2]

/-- The turn of the last two nodes, 7 then 8, as a whole matrix (`A78_eq`). -/
def A78 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1;
     0, 0, 0, 0, 0, 1, -1, 0]

/-- The product of the seven mirrors of nodes 1, 2, 3, 4, 5, 7, 8 in that order, as a whole matrix (`P24_eq`). -/
def P24 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1;
     0, 0, 0, 0, 0, 1, -1, 0]

/-- The two fours' turn for the second simple system, `TF * TB2`, written out (`lift_ofPair`). -/
def TFB2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 0, 0, 0, 0, 0, 2;
     -1, -1, 0, 1, 0, -1, 0, 3;
     -1, 0, -1, 1, 0, -1, 0, 4;
     -1, -1, -1, 1, 1, -2, 0, 6;
     0, -1, -1, 1, 0, -1, 0, 5;
     0, 0, 0, 0, 0, -1, 0, 4;
     0, 0, 0, 0, 0, 0, -1, 3;
     0, 0, 0, 0, 0, 0, -1, 2]

/-- The lift to nine numbers of the two fours' turn `TF * TB2`: the E8 part is turned by `TF * TB2` and the frame count is kept (`lift_ofPair`). -/
def Lb : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-1, 0, 0, 0, 0, 0, 0, 2, 0;
     -1, -1, 0, 1, 0, -1, 0, 3, 0;
     -1, 0, -1, 1, 0, -1, 0, 4, 0;
     -1, -1, -1, 1, 1, -2, 0, 6, 0;
     0, -1, -1, 1, 0, -1, 0, 5, 0;
     0, 0, 0, 0, 0, -1, 0, 4, 0;
     0, 0, 0, 0, 0, 0, -1, 3, 0;
     0, 0, 0, 0, 0, 0, -1, 2, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- The sixth power of `Nb`, written out: the identity plus `delta` times the row `ccB` (`Nb_pow_six`). -/
def Sb : Matrix (Fin 9) (Fin 9) ℤ :=
  !![1, 0, 0, 0, 0, 0, -6, 6, 6;
     0, 1, 0, 0, 0, 0, -9, 9, 9;
     0, 0, 1, 0, 0, 0, -12, 12, 12;
     0, 0, 0, 1, 0, 0, -18, 18, 18;
     0, 0, 0, 0, 1, 0, -15, 15, 15;
     0, 0, 0, 0, 0, 1, -12, 12, 12;
     0, 0, 0, 0, 0, 0, -8, 9, 9;
     0, 0, 0, 0, 0, 0, -6, 7, 6;
     0, 0, 0, 0, 0, 0, -3, 3, 4]

/-! ## 1. The storeys' turns -/

theorem T1_eq : T1 = smat 0 := by decide +kernel
theorem T2_eq : T2 = smat 1 * smat 0 := by decide +kernel
theorem T3_eq : T3 = smat 2 * (smat 1 * smat 0) := by decide +kernel
theorem T4_eq : T4 = smat 3 * (smat 2 * (smat 1 * smat 0)) := by decide +kernel
theorem T5_eq : T5 = smat 4 * (smat 3 * (smat 2 * (smat 1 * smat 0))) := by decide +kernel
theorem T6_eq : T6 = smat 5 * (smat 4 * (smat 3 * (smat 2 * (smat 1 * smat 0)))) := by
  decide +kernel
theorem T7_eq :
    T7 = smat 6 * (smat 5 * (smat 4 * (smat 3 * (smat 2 * (smat 1 * smat 0))))) := by
  decide +kernel

theorem ord_of (A : Matrix (Fin 8) (Fin 8) ℤ) (k : ℕ) (hk : 0 < k) (h1 : A ^ k = 1)
    (h2 : ∀ m < k, 0 < m → A ^ m ≠ 1) : orderOf A = k := by
  rw [orderOf_eq_iff hk]; exact ⟨h1, h2⟩

theorem order_T1 : orderOf T1 = 2 := ord_of _ 2 (by norm_num) (by decide +kernel) (by decide +kernel)
theorem order_T2 : orderOf T2 = 2 := ord_of _ 2 (by norm_num) (by decide +kernel) (by decide +kernel)
theorem order_T3 : orderOf T3 = 6 := ord_of _ 6 (by norm_num) (by decide +kernel) (by decide +kernel)
theorem order_T4 : orderOf T4 = 5 := ord_of _ 5 (by norm_num) (by decide +kernel) (by decide +kernel)
theorem order_T5 : orderOf T5 = 8 := ord_of _ 8 (by norm_num) (by decide +kernel) (by decide +kernel)
theorem order_T6 : orderOf T6 = 12 :=
  ord_of _ 12 (by norm_num) (by decide +kernel) (by decide +kernel)
theorem order_T7 : orderOf T7 = 18 :=
  ord_of _ 18 (by norm_num) (by decide +kernel) (by decide +kernel)
theorem order_T8 : orderOf Mt = 30 := order_thirty

/-- **The orders of the storeys' turns, 1 to 8: 2, 2, 6, 5, 8, 12, 18, 30.** -/
theorem storey_orders :
    [orderOf T1, orderOf T2, orderOf T3, orderOf T4, orderOf T5, orderOf T6, orderOf T7,
      orderOf Mt] = [2, 2, 6, 5, 8, 12, 18, 30] := by
  rw [order_T1, order_T2, order_T3, order_T4, order_T5, order_T6, order_T7, order_T8]

/-! ## 2. The two fours -/

theorem TF_eq : TF = smat 4 * (smat 3 * (smat 2 * smat 1)) := by decide +kernel

theorem TB_eq : TB = rmat Physics.E8.FirstFiveStoreys.b3 * (rmat Physics.E8.FirstFiveStoreys.b2 *
    (rmat Physics.E8.FirstFiveStoreys.b1 * rmat Physics.E8.FirstFiveStoreys.b0)) := by decide +kernel

theorem TB2_eq : TB2 = rmat ![0, 0, 0, 0, 0, 0, 0, 1] * (rmat ![2, 2, 3, 4, 3, 2, 1, 0] *
    (rmat ![0, 1, 1, 2, 2, 2, 1, 0] * rmat ![0, 0, 0, 0, 0, 0, 1, 0])) := by decide +kernel

theorem order_TF : orderOf TF = 6 := ord_of _ 6 (by norm_num) (by decide +kernel) (by decide +kernel)
theorem order_TB : orderOf TB = 6 := ord_of _ 6 (by norm_num) (by decide +kernel) (by decide +kernel)
theorem order_TB2 : orderOf TB2 = 6 :=
  ord_of _ 6 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem TF_cube_eq : TF ^ 3 = TF3 := by decide +kernel

/-- `TF^3` is minus the identity on every integer vector supported on nodes 2 to 5 (coordinates
0, 5, 6, 7 nought): on the span of the first four's roots. -/
theorem TF_cube_first (v : Fin 8 → ℤ) (h0 : v 0 = 0) (h5 : v 5 = 0) (h6 : v 6 = 0) (h7 : v 7 = 0) :
    (TF ^ 3) *ᵥ v = -v := by
  rw [TF_cube_eq]
  funext i
  fin_cases i <;> simp [TF3, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h0, h5, h6, h7]

/-- `TB^3` is minus the identity on every integer combination of `b0, b1, b2, b3`: on the span of
the second four. -/
theorem TB_cube_span (a0 a1 a2 a3 : ℤ) :
    (TB ^ 3) *ᵥ (a0 • Physics.E8.FirstFiveStoreys.b0 + a1 • Physics.E8.FirstFiveStoreys.b1 +
        a2 • Physics.E8.FirstFiveStoreys.b2 + a3 • Physics.E8.FirstFiveStoreys.b3) =
      -(a0 • Physics.E8.FirstFiveStoreys.b0 + a1 • Physics.E8.FirstFiveStoreys.b1 +
        a2 • Physics.E8.FirstFiveStoreys.b2 + a3 • Physics.E8.FirstFiveStoreys.b3) := by
  have e0 : (TB ^ 3) *ᵥ Physics.E8.FirstFiveStoreys.b0 = -Physics.E8.FirstFiveStoreys.b0 := by decide +kernel
  have e1 : (TB ^ 3) *ᵥ Physics.E8.FirstFiveStoreys.b1 = -Physics.E8.FirstFiveStoreys.b1 := by decide +kernel
  have e2 : (TB ^ 3) *ᵥ Physics.E8.FirstFiveStoreys.b2 = -Physics.E8.FirstFiveStoreys.b2 := by decide +kernel
  have e3 : (TB ^ 3) *ᵥ Physics.E8.FirstFiveStoreys.b3 = -Physics.E8.FirstFiveStoreys.b3 := by decide +kernel
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, e0, e1, e2, e3, smul_neg, neg_add]

theorem TB2_cube_span (a0 a1 a2 a3 : ℤ) :
    (TB2 ^ 3) *ᵥ (a0 • Physics.E8.FirstFiveStoreys.b0 + a1 • Physics.E8.FirstFiveStoreys.b1 +
        a2 • Physics.E8.FirstFiveStoreys.b2 + a3 • Physics.E8.FirstFiveStoreys.b3) =
      -(a0 • Physics.E8.FirstFiveStoreys.b0 + a1 • Physics.E8.FirstFiveStoreys.b1 +
        a2 • Physics.E8.FirstFiveStoreys.b2 + a3 • Physics.E8.FirstFiveStoreys.b3) := by
  have e0 : (TB2 ^ 3) *ᵥ Physics.E8.FirstFiveStoreys.b0 = -Physics.E8.FirstFiveStoreys.b0 := by decide +kernel
  have e1 : (TB2 ^ 3) *ᵥ Physics.E8.FirstFiveStoreys.b1 = -Physics.E8.FirstFiveStoreys.b1 := by decide +kernel
  have e2 : (TB2 ^ 3) *ᵥ Physics.E8.FirstFiveStoreys.b2 = -Physics.E8.FirstFiveStoreys.b2 := by decide +kernel
  have e3 : (TB2 ^ 3) *ᵥ Physics.E8.FirstFiveStoreys.b3 = -Physics.E8.FirstFiveStoreys.b3 := by decide +kernel
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, e0, e1, e2, e3, smul_neg, neg_add]

theorem fours_commute : TF * TB = TB * TF ∧ TF * TB2 = TB2 * TF := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem fours_pow :
    (TF * TB) ^ 3 = -1 ∧ (TF * TB) ^ 6 = 1 ∧ (TF * TB2) ^ 3 = -1 ∧ (TF * TB2) ^ 6 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem order_TFB : orderOf (TF * TB) = 6 :=
  ord_of _ 6 (by norm_num) fours_pow.2.1 (by decide +kernel)

theorem order_TFB2 : orderOf (TF * TB2) = 6 :=
  ord_of _ 6 (by norm_num) fours_pow.2.2.2 (by decide +kernel)

/-- Both fours together: the cube is minus the identity on all eight numbers. -/
theorem fours_cube : (TF * TB) ^ 3 = -1 ∧ (TF * TB2) ^ 3 = -1 := ⟨fours_pow.1, fours_pow.2.2.1⟩

/-! ## 3. Seven mirrors, node 6 left out: order 24 -/

theorem A78_eq : A78 = smat 7 * smat 6 := by decide +kernel

theorem P24_eq : P24 = smat 7 * (smat 6 * (smat 4 * (smat 3 * (smat 2 * (smat 1 * smat 0)))))
    := by decide +kernel

theorem order_A78 : orderOf A78 = 3 := ord_of _ 3 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem order_P24 : orderOf P24 = 24 :=
  ord_of _ 24 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem T5_A78_commute : T5 * A78 = A78 * T5 := by decide +kernel

/-- The seven-node product is the turn of nodes 7, 8 after the turn of nodes 1 to 5; the two commute;
their orders are 3 and 8. -/
theorem P24_split : P24 = A78 * T5 := by decide +kernel

/-! ## 4. The two fours with the closing mirror -/

/-- The row of the shift: `(0, 0, 0, 0, 0, 0, -3, 3, 3)`; it kills `delta`. -/
def ccB : Fin 9 → ℤ := ![0, 0, 0, 0, 0, 0, -3, 3, 3]

/-- The shift vector, in the nodes' coordinates: `-3` times `rootB`. -/
def betaB : Fin 8 → ℤ := ![-6, -9, -12, -18, -15, -12, -9, -3]

/-- A root of E8 (the highest root `theta` with its last coordinate 1 instead of 2). -/
def rootB : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 1]

theorem betaB_eq : betaB = (-3 : ℤ) • rootB := by decide

theorem betaB_norm : pair betaB betaB = 18 := by decide

theorem rootB_root : IsRoot E8 rootB := norm_two_root rootB (by decide)

/-- One turn of the two fours with the closing mirror: the lift, then the closing mirror. -/
def Nb : Matrix (Fin 9) (Fin 9) ℤ := smat9 8 * Lb

theorem lift_ofPair (w : Fin 8 → ℤ) (n : ℤ) :
    Lb *ᵥ ofPair w n = ofPair ((TF * TB2) *ᵥ w) n := by
  have e : TF * TB2 = TFB2 := by decide +kernel
  rw [e]
  funext i
  fin_cases i <;>
    simp [Lb, TFB2, ofPair, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem Nb_pow_six : Nb ^ 6 = Sb := by decide +kernel

theorem Sb_mulVec (v : Fin 9 → ℤ) : Sb *ᵥ v = v + (ccB ⬝ᵥ v) • delta := by
  funext i
  fin_cases i <;>
    simp [Sb, ccB, delta, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem ccB_dot (v : Fin 9 → ℤ) : ccB ⬝ᵥ v = pair (wOf v) betaB := by
  simp [ccB, betaB, pair, wOf, dotProduct, mulVec, Fin.sum_univ_succ, E8, CartanMatrix.E]; ring

/-- **Six turns of both fours with the closing mirror are a pure shift.** On every nine-vector
the E8 part stays and the frame count moves by `<alpha, betaB>`. -/
theorem six_is_shift (v : Fin 9 → ℤ) : (Nb ^ 6) *ᵥ v = shiftBy betaB v := by
  rw [Nb_pow_six, Sb_mulVec, ccB_dot]
  rfl

theorem six_on_pair (α : Fin 8 → ℤ) (n : ℤ) :
    (Nb ^ 6) *ᵥ ofPair α n = ofPair α (n + pair α betaB) := by
  rw [six_is_shift, shiftBy_ofPair]

end Physics.Tick.StoreyTurns
