import Physics.Tick.DayClosedForm
import Physics.Tick.StoreyTurns
import Physics.Tick.ChainSymmetries
import Mathlib

/-!
# Turning one join over (the box of 256 days, the sixteen, the sides' turns)

**Records:** CRY-256
**Shows:**
- no new axiom, no `native_decide`).
- The box. `join_table`: the eight join vectors in node coordinates and their squares 8, 24, 18, 30, 20, 12, 6, 2 (the products of marks). `Day_whole`: `Sv (sg b) = 2 * Day b`, for every one of the 256 patterns (parity, one algebraic step).
- The mean. `sum_sq`, `mean_square`: for EVERY vector `v`, the sum over the 256 days of `pairD v (Day b) ^ 2` is 64 times the sum over the eight joins of `pairD v (Jv j) ^ 2`, i.e.
- The sixteen. `Lm e`: the sign change. `Lm_Jv`: for ANY whole numbers `e`, `Lm e` sends `Jv j` to `360 * e j` times `Jv j` (so it fixes each join direction up to the sign `e j`).
- The sides' turns along the long arm. `storey_side_orders`: the storeys' side of the joins 4-5, 5-6, 6-7, 7-8, closing-8 is nodes 1 to 4, 1 to 5, 1 to 6, 1 to 7, 1 to 8; its product of node mirrors is `T4`, `T5`, `T6`, `T7`, `Mt` of `StoreyTurns`/`Turn`, of orders 5, 8, 12, 18, 30 (re-exported: `StoreyTurns.order_T4`.
**Does not show:**
- E8 and its node order (as `Ground`); the closing node hung on node 8; the nine mirrors of the nine-node diagram; the eight JOINS of the diagram, named by their two nodes: 1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8, closing-8 (`Jv 0` .. `Jv 7`, as in `DayClosedForm`).
- An ORDER of the nine mirrors is eight yes-or-no's, one per join: `sg b`, `b : Fin 8 → Bool`, `true` is plus, `false` is minus (as `DayClosedForm.Signs`). The DAY of the order is the signed half-sum of the join vectors, `Day b = (1/2) * sum (sg b i) (Jv i)` (a whole vector: shown).
- The sign changes of the join vectors as linear maps, `Lm e` (times 360, to stay whole): the map that sends `Jv i` to `e i` times `Jv i`.
- The code `n` (0 to 255) of a sign pattern: bit `i` of `n` set means join `i` is turned over.
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Tick.JoinTurnedOver

open Matrix
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.DayClosedForm (Jv Sv Signs join_orth join_sq join_sq_sum Sv_sq day_sq)
open Physics.Tick.ChainSymmetries (iso s1 s2 sT chainIsos iso_mem chainIsos_gok GOK)

/-! ## 1. The box of 256 days -/

/-- The join vectors in node coordinates and their squares: 8, 24, 18, 30, 20, 12, 6, 2. -/
theorem join_table :
    (List.finRange 8).map (fun i => (List.ofFn (Jv i), pairD (Jv i) (Jv i))) =
      [([2, 0, 0, 0, 0, 0, 0, 0], 8), ([2, 0, 4, 0, 0, 0, 0, 0], 24),
       ([0, -3, 0, 0, 0, 0, 0, 0], 18), ([2, 3, 4, 6, 0, 0, 0, 0], 30),
       ([2, 3, 4, 6, 5, 0, 0, 0], 20), ([2, 3, 4, 6, 5, 4, 0, 0], 12),
       ([2, 3, 4, 6, 5, 4, 3, 0], 6), ([-2, -3, -4, -6, -5, -4, -3, -2], 2)] := by
  decide +kernel

theorem sq_ne_zero : ∀ i : Fin 8, pairD (Jv i) (Jv i) ≠ 0 := by decide +kernel

/-- An order of the nine mirrors as eight yes-or-no's, as signs. -/
def sg (b : Fin 8 → Bool) : Fin 8 → ℤ := fun i => if b i then 1 else -1

theorem sg_signs (b : Fin 8 → Bool) : Signs (sg b) := by
  intro i; unfold sg; split_ifs <;> simp

theorem sg_injective : Function.Injective sg := by
  intro b b' h
  funext i
  have := congrFun h i
  unfold sg at this
  cases hb : b i <;> cases hb' : b' i <;> simp_all

/-- The sum of the eight join vectors is even in every coordinate. -/
theorem sum_Jv_even : ∀ k : Fin 8, (∑ i : Fin 8, Jv i k) % 2 = 0 := by decide +kernel

/-- The day of an order: half the signed sum of the join vectors. -/
def Day (b : Fin 8 → Bool) : V := fun k => Sv (sg b) k / 2

/-- **The half-sum is whole, for every one of the 256 orders.** -/
theorem Day_whole (b : Fin 8 → Bool) : Sv (sg b) = (2 : ℤ) • Day b := by
  funext k
  have h1 : ∀ i, sg b i * Jv i k = Jv i k - 2 * ((if b i then 0 else 1) * Jv i k) := by
    intro i; unfold sg; split_ifs <;> ring
  have h2 : Sv (sg b) k = (∑ i, Jv i k) - 2 * ∑ i, (if b i then 0 else 1) * Jv i k := by
    unfold Sv
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h3 := sum_Jv_even k
  simp only [Day, Pi.smul_apply, smul_eq_mul]
  omega

/-- Turn the join `i` over. -/
def turnOver (b : Fin 8 → Bool) (i : Fin 8) : Fin 8 → Bool := Function.update b i (!b i)

theorem sg_flip (b : Fin 8 → Bool) (i : Fin 8) :
    sg (turnOver b i) = Function.update (sg b) i (-(sg b i)) := by
  funext j
  by_cases h : j = i
  · subst h; unfold turnOver sg; cases b j <;> simp
  · unfold turnOver sg; simp [Function.update_apply, h]

theorem Sv_flip (e : Fin 8 → ℤ) (i : Fin 8) :
    Sv (Function.update e i (-(e i))) = Sv e - (2 * e i) • Jv i := by
  funext k
  fin_cases i <;> simp [Sv, Fin.sum_univ_eight, Function.update_apply] <;> ring

/-- **Turning one join over changes the day by exactly that join's vector** (plus or minus,
as the join was plus or minus): for every pattern and every join. -/
theorem Day_flip (b : Fin 8 → Bool) (i : Fin 8) :
    Day (turnOver b i) = Day b - sg b i • Jv i := by
  have h1 := Day_whole (turnOver b i)
  have h2 := Day_whole b
  rw [sg_flip, Sv_flip] at h1
  funext k
  have h3 := congrFun h1 k
  have h4 := congrFun h2 k
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h3 h4 ⊢
  rw [h4] at h3
  linarith

/-- Pairing with the join `j` reads off the sign `j`: `pairD (Jv j) (Sv e) = e j * square`. -/
theorem pair_Sv (e : Fin 8 → ℤ) (j : Fin 8) :
    pairD (Jv j) (Sv e) = e j * pairD (Jv j) (Jv j) := by
  fin_cases j <;> simp [pairD, Sv, Jv, Fin.sum_univ_eight] <;> ring

theorem Sv_injective {e e' : Fin 8 → ℤ} (h : Sv e = Sv e') : e = e' := by
  funext j
  have h1 := pair_Sv e j
  have h2 := pair_Sv e' j
  rw [h] at h1
  have h3 : (e j - e' j) * pairD (Jv j) (Jv j) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · exact absurd h (sq_ne_zero j)

/-- **The 256 days are pairwise different.** -/
theorem Day_injective : Function.Injective Day := by
  intro b b' h
  apply sg_injective
  apply Sv_injective
  rw [Day_whole, Day_whole, h]

theorem Day_card : (Finset.univ.image Day).card = 256 := by
  rw [Finset.card_image_of_injective _ Day_injective]
  simp

/-- Turning all the signs over turns the day over. -/
def allOver (b : Fin 8 → Bool) : Fin 8 → Bool := fun i => !b i

theorem sg_bnot (b : Fin 8 → Bool) : sg (allOver b) = -sg b := by
  funext i; unfold allOver sg; by_cases h : b i <;> simp [h]

theorem Sv_neg (e : Fin 8 → ℤ) : Sv (-e) = -Sv e := by
  funext k; simp [Sv, Finset.sum_neg_distrib]

/-- **The 256 days add to nought** (no enumeration: all signs over is a bijection of the 256
orders that turns each day over). -/
theorem sum_days (k : Fin 8) : ∑ b : Fin 8 → Bool, Day b k = 0 := by
  have hS : ∑ b : Fin 8 → Bool, Sv (sg b) k = 0 := by
    have e1 : ∑ b : Fin 8 → Bool, Sv (sg b) k = ∑ b : Fin 8 → Bool, Sv (sg (allOver b)) k := by
      refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.boolNot) _ _ ?_).symm
      intro b; rfl
    have e2 : ∑ b : Fin 8 → Bool, Sv (sg (allOver b)) k = -∑ b : Fin 8 → Bool, Sv (sg b) k := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b _
      rw [sg_bnot, Sv_neg]; rfl
    omega
  have h2 : ∑ b : Fin 8 → Bool, Sv (sg b) k = 2 * ∑ b : Fin 8 → Bool, Day b k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have := congrFun (Day_whole b) k
    simpa using this
  omega

/-! ## 2. The mean of the square -/

theorem sg_cross (i j : Fin 8) :
    ∑ b : Fin 8 → Bool, sg b i * sg b j = if i = j then 256 else 0 := by
  by_cases h : i = j
  · subst h
    simp only [if_true]
    have : ∀ b : Fin 8 → Bool, sg b i * sg b i = 1 := by
      intro b; unfold sg; split_ifs <;> simp
    simp [this]
  · simp only [h, if_false]
    have hinv : Function.Involutive (fun b : Fin 8 → Bool => turnOver b i) := by
      intro b; funext m; unfold turnOver; by_cases hm : m = i <;> simp [Function.update_apply, hm]
    have e1 : ∑ b : Fin 8 → Bool, sg b i * sg b j =
        ∑ b : Fin 8 → Bool, sg (turnOver b i) i * sg (turnOver b i) j :=
      (Fintype.sum_equiv (hinv.toPerm _) _ _ (fun b => rfl)).symm
    have e2 : ∀ b : Fin 8 → Bool, sg (turnOver b i) i * sg (turnOver b i) j = -(sg b i * sg b j) := by
      intro b
      rw [sg_flip]
      simp [Function.update_apply, Ne.symm h]
    simp only [e2, Finset.sum_neg_distrib] at e1
    omega

theorem sum_sq (p : Fin 8 → ℤ) :
    ∑ b : Fin 8 → Bool, (∑ j, sg b j * p j) ^ 2 = 256 * ∑ j, p j ^ 2 := by
  have h1 : ∀ b : Fin 8 → Bool,
      (∑ j, sg b j * p j) ^ 2 = ∑ i, ∑ j, (p i * p j) * (sg b i * sg b j) := by
    intro b
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have : ∀ j, ∑ b : Fin 8 → Bool, (p i * p j) * (sg b i * sg b j) =
      (p i * p j) * (if i = j then 256 else 0) := by
    intro j; rw [← Finset.mul_sum, sg_cross]
  rw [Finset.sum_congr rfl (fun j _ => this j)]
  simp [Finset.sum_ite_eq]
  ring

theorem pairD_Sv (v : V) (e : Fin 8 → ℤ) : pairD v (Sv e) = ∑ j, e j * pairD v (Jv j) := by
  simp [pairD, Sv, Jv, Fin.sum_univ_eight]
  ring

theorem pairD_two_smul (v w : V) : pairD v ((2 : ℤ) • w) = 2 * pairD v w := by
  simp [pairD]; ring

/-- **The mean over the 256 orders of the square of a vector's pairing with the day is a quarter
of the sum of its squared pairings with the eight join vectors** (stated as: the sum over the 256
days is 64 times that sum), for every vector. -/
theorem mean_square (v : V) :
    ∑ b : Fin 8 → Bool, pairD v (Day b) ^ 2 = 64 * ∑ j, pairD v (Jv j) ^ 2 := by
  have h1 : ∀ b : Fin 8 → Bool, pairD v (Sv (sg b)) = 2 * pairD v (Day b) := by
    intro b
    have := pairD_two_smul v (Day b)
    rw [← Day_whole b] at this
    exact this
  have h2 := sum_sq (fun j => pairD v (Jv j))
  have h3 : ∀ b : Fin 8 → Bool,
      (∑ j, sg b j * pairD v (Jv j)) ^ 2 = 4 * pairD v (Day b) ^ 2 := by
    intro b
    rw [← pairD_Sv, h1 b]; ring
  rw [Finset.sum_congr rfl (fun b _ => h3 b), ← Finset.mul_sum] at h2
  linarith

theorem mean_along (k : Fin 8) :
    ∑ b : Fin 8 → Bool, pairD (Jv k) (Day b) ^ 2 = 64 * (pairD (Jv k) (Jv k)) ^ 2 := by
  rw [mean_square]
  congr 1
  rw [Finset.sum_eq_single k]
  · intro j _ hj; rw [join_orth k j (Ne.symm hj)]; ring
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **The weights, exactly, in every one of the 256 days**: twice the pairing of the day with the
join `i` is plus or minus the join's square; hence (pairing squared over square) = square over four. -/
theorem weight_exact (b : Fin 8 → Bool) (i : Fin 8) :
    2 * pairD (Jv i) (Day b) = sg b i * pairD (Jv i) (Jv i) := by
  have := pair_Sv (sg b) i
  rw [Day_whole b, pairD_two_smul] at this
  exact this

theorem weight_rat (b : Fin 8 → Bool) (i : Fin 8) :
    ((pairD (Jv i) (Day b) : ℚ)) ^ 2 / (pairD (Jv i) (Jv i) : ℚ) = (pairD (Jv i) (Jv i) : ℚ) / 4 := by
  have h := weight_exact b i
  have hs : ((sg b i : ℤ) : ℚ) ^ 2 = 1 := by
    have := sg_signs b i
    rcases this with h | h <;> simp [h]
  have hne : (pairD (Jv i) (Jv i) : ℚ) ≠ 0 := by exact_mod_cast sq_ne_zero i
  have h' : (2 : ℚ) * (pairD (Jv i) (Day b) : ℚ) = (sg b i : ℚ) * (pairD (Jv i) (Jv i) : ℚ) := by
    exact_mod_cast h
  have : (pairD (Jv i) (Day b) : ℚ) = (sg b i : ℚ) * (pairD (Jv i) (Jv i) : ℚ) / 2 := by linarith
  rw [this]
  field_simp
  rw [hs]; norm_num

/-- The weights in the join order 1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8, closing-8. -/
theorem weights :
    (List.finRange 8).map (fun i => (pairD (Jv i) (Jv i) : ℚ) / 4) =
      [2, 6, 9 / 2, 15 / 2, 5, 3, 3 / 2, 1 / 2] := by
  decide +kernel

theorem weights_sum : ∑ i : Fin 8, (pairD (Jv i) (Jv i) : ℚ) / 4 = 30 := by
  rw [← Finset.sum_div]
  have : (∑ i : Fin 8, (pairD (Jv i) (Jv i) : ℚ)) = 120 := by exact_mod_cast join_sq_sum
  rw [this]; norm_num

/-! ## 3. The sixteen sign changes that carry roots to roots -/

/-- Pattern of the code `n`: bit `i` of `n` set means join `i` is turned over. -/
def pat (n : ℕ) : Fin 8 → ℤ := fun i => if (n / 2 ^ i.val) % 2 = 1 then -1 else 1

/-- 360 divided by the squares 8, 24, 18, 30, 20, 12, 6, 2. -/
def coef : Fin 8 → ℤ := ![45, 15, 20, 12, 18, 30, 60, 180]

theorem coef_mul : ∀ i : Fin 8, coef i * pairD (Jv i) (Jv i) = 360 := by decide +kernel

/-- **The sign change** `e` of the join vectors, as a whole 8 x 8 table times 360: the column `c`
is `360 * sum (e i / square i * pairing (Jv i) (unit c)) * Jv i`. -/
def Lent (e : Fin 8 → ℤ) (a c : Fin 8) : ℤ :=
  ∑ i : Fin 8, e i * coef i * Jv i a * pairD (Jv i) (Pi.single c 1)

def Lm (e : Fin 8 → ℤ) : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of (Lent e)

theorem pairD_expand (u v : V) : pairD u v = ∑ c : Fin 8, pairD u (Pi.single c 1) * v c := by
  simp [pairD, Pi.single_apply, Fin.sum_univ_eight]
  ring

theorem Lm_mulVec (e : Fin 8 → ℤ) (v : V) :
    Lm e *ᵥ v = fun a => ∑ i : Fin 8, (e i * coef i * pairD (Jv i) v) * Jv i a := by
  funext a
  simp only [Matrix.mulVec, dotProduct, Lm, Lent, Matrix.of_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [pairD_expand (Jv i) v, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- **The sign change fixes each join direction up to its sign**: for any whole numbers `e`,
`Lm e` sends `Jv j` to `360 * e j` times `Jv j`. -/
theorem Lm_Jv (e : Fin 8 → ℤ) (j : Fin 8) : Lm e *ᵥ Jv j = (360 * e j) • Jv j := by
  rw [Lm_mulVec]
  funext a
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · have h := coef_mul j
    calc e j * coef j * pairD (Jv j) (Jv j) * Jv j a
        = e j * (coef j * pairD (Jv j) (Jv j)) * Jv j a := by ring
      _ = 360 * e j * Jv j a := by rw [h]; ring
  · intro i _ hi
    rw [join_orth i j hi]; ring
  · intro h; exact absurd (Finset.mem_univ j) h

/-- A sign pattern carries every root to a root (the image of a root `r`, divided by 360,
is a root). -/
def CarriesRoots (e : Fin 8 → ℤ) : Prop := ∀ r ∈ rl, ∃ w ∈ rl, Lm e *ᵥ r = (360 : ℤ) • w

/-- The sixteen codes: join 1-3 (bit 0), join 4-2 (bit 2), join closing-8 (bit 7), any of them
turned over, and the whole pattern turned over once more. -/
def sixteen : List ℕ := [0, 1, 4, 5, 128, 129, 132, 133, 255, 254, 251, 250, 127, 126, 123, 122]

theorem sixteen_card : sixteen.length = 16 ∧ sixteen.Nodup := by decide

/-- The pattern of the chain's `iso d a b c`: join 1-3 over if `a`, join 4-2 over if `b`,
join closing-8 over if `c`, all eight over once more if `d`. -/
def patOf (d a b c : Bool) : Fin 8 → ℤ := fun i =>
  (if d then -1 else 1) *
    (if (i = 0 ∧ a = true) ∨ (i = 2 ∧ b = true) ∨ (i = 7 ∧ c = true) then -1 else 1)

/-- The code of that pattern. -/
def codeOf (d a b c : Bool) : ℕ :=
  if d then 255 - (a.toNat + 4 * b.toNat + 128 * c.toNat) else a.toNat + 4 * b.toNat + 128 * c.toNat

theorem patOf_eq_pat : ∀ d a b c : Bool, patOf d a b c = pat (codeOf d a b c) := by
  decide +kernel

theorem sixteen_eq_chain : ∀ n < 256, n ∈ sixteen ↔ ∃ d a b c : Bool, codeOf d a b c = n := by
  decide +kernel

/-- **The sixteen sign changes are the chain's sixteen** (times 360): 16 comparisons of
8 x 8 tables with the tables of `ChainSymmetries`. -/
theorem chain_sixteen : ∀ d a b c : Bool, Lm (patOf d a b c) = (360 : ℤ) • iso d a b c := by
  decide +kernel

/-- The chain's three mirrors and minus one act on the eight join vectors by the sign patterns:
node 1's mirror turns join 1-3 over (and nothing else), node 2's join 4-2, the top root's
mirror join closing-8. -/
theorem gens_on_joins :
    (∀ j : Fin 8, s1 *ᵥ Jv j = (if j = 0 then (-1 : ℤ) else 1) • Jv j) ∧
    (∀ j : Fin 8, s2 *ᵥ Jv j = (if j = 2 then (-1 : ℤ) else 1) • Jv j) ∧
    (∀ j : Fin 8, sT *ᵥ Jv j = (if j = 7 then (-1 : ℤ) else 1) • Jv j) ∧
    (∀ j : Fin 8, (-1 : Matrix (Fin 8) (Fin 8) ℤ) *ᵥ Jv j = (-1 : ℤ) • Jv j) := by
  decide +kernel

/-- All sixteen act on the join vectors by their sign patterns. -/
theorem iso_on_joins : ∀ d a b c : Bool, ∀ j : Fin 8,
    iso d a b c *ᵥ Jv j = patOf d a b c j • Jv j := by
  decide +kernel

/-- The witnesses: the simple roots of nodes 4, 5, 6, 7. -/
def wit : List (Fin 8) := [3, 4, 5, 6]

/-- The other 240 codes fail: one of the simple roots of nodes 4, 5, 6, 7 is carried to a vector
with an entry not divisible by 360. -/
def witBool (n : ℕ) : Bool :=
  wit.any fun k => (List.finRange 8).any fun a => decide (Lent (pat n) a k % 360 ≠ 0)

theorem witness_check : ∀ n < 256, n ∈ sixteen ∨ witBool n = true := by
  decide +kernel

theorem witness_table (n : ℕ) (hn : n < 256) (h : n ∉ sixteen) :
    ∃ k ∈ wit, ∃ a : Fin 8, Lent (pat n) a k % 360 ≠ 0 := by
  rcases witness_check n hn with h1 | h1
  · exact absurd h1 h
  · simp only [witBool, List.any_eq_true, decide_eq_true_eq] at h1
    obtain ⟨k, hk, a, _, ha⟩ := h1
    exact ⟨k, hk, a, ha⟩

theorem simple_in_rl : ∀ k ∈ wit, (Pi.single k 1 : V) ∈ rl := by
  decide +kernel

theorem carries_of_sixteen (d a b c : Bool) : CarriesRoots (patOf d a b c) := by
  intro r hr
  rw [chain_sixteen]
  refine ⟨iso d a b c *ᵥ r, ?_, by rw [Matrix.smul_mulVec]⟩
  exact (chainIsos_gok _ (iso_mem d a b c)).1 r hr

theorem not_carries (n : ℕ) (hn : n < 256) (h : n ∉ sixteen) : ¬ CarriesRoots (pat n) := by
  intro hc
  obtain ⟨k, hk, a, ha⟩ := witness_table n hn h
  obtain ⟨w, _, hw⟩ := hc _ (simple_in_rl k hk)
  have := congrFun hw a
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Pi.smul_apply, smul_eq_mul] at this
  apply ha
  have e : Lent (pat n) a k = 360 * w a := by
    simpa [Lm, mul_ite, Finset.sum_ite_eq] using this
  rw [e]; exact Int.mul_emod_right _ _

/-- **Of the 256 sign patterns, exactly sixteen carry roots to roots**: those whose code is in
`sixteen`; they are the sixteen of the chain (`chain_sixteen`). -/
theorem carries_iff : ∀ n < 256, CarriesRoots (pat n) ↔ n ∈ sixteen := by
  intro n hn
  constructor
  · intro h
    by_contra hx
    exact not_carries n hn hx h
  · intro h
    obtain ⟨d, a, b, c, hc⟩ := (sixteen_eq_chain n hn).1 h
    have := carries_of_sixteen d a b c
    rw [patOf_eq_pat, hc] at this
    exact this

/-- The 256 codes are 256 different sign patterns. -/
theorem pat_injective : ∀ n < 256, ∀ m < 256, pat n = pat m → n = m := by
  decide +kernel

/-! ## 4. The sides' turns along the long arm -/

open Physics.Tick.StoreyTurns (T4 T5 T6 T7)
open Physics.Stack.Turn (Mt smat smat9)

/-- Orders 5, 8, 12, 18, 30 on the storeys' side of the joins 4-5, 5-6, 6-7, 7-8, closing-8:
the products of the node mirrors of nodes 1 to 4, 1 to 5, 1 to 6, 1 to 7, 1 to 8 (node 1 first),
re-exported from `StoreyTurns` and `Turn`. -/
theorem storey_side_orders :
    orderOf T4 = 5 ∧ orderOf T5 = 8 ∧ orderOf T6 = 12 ∧ orderOf T7 = 18 ∧ orderOf Mt = 30 :=
  ⟨Physics.Tick.StoreyTurns.order_T4, Physics.Tick.StoreyTurns.order_T5,
    Physics.Tick.StoreyTurns.order_T6, Physics.Tick.StoreyTurns.order_T7,
    Physics.Stack.Turn.order_thirty⟩

theorem storey_side_products :
    T4 = smat 3 * (smat 2 * (smat 1 * smat 0)) ∧
    T5 = smat 4 * (smat 3 * (smat 2 * (smat 1 * smat 0))) ∧
    T6 = smat 5 * (smat 4 * (smat 3 * (smat 2 * (smat 1 * smat 0)))) ∧
    T7 = smat 6 * (smat 5 * (smat 4 * (smat 3 * (smat 2 * (smat 1 * smat 0))))) :=
  ⟨Physics.Tick.StoreyTurns.T4_eq, Physics.Tick.StoreyTurns.T5_eq,
    Physics.Tick.StoreyTurns.T6_eq, Physics.Tick.StoreyTurns.T7_eq⟩

/-- The product of the node mirrors on the far side of each join, nodes taken from the hub
outward, as 9 x 9 tables (node `i` is `smat9 (i - 1)`, the closing node is `smat9 8`). -/
def F45 : Matrix (Fin 9) (Fin 9) ℤ := smat9 8 * (smat9 7 * (smat9 6 * (smat9 5 * smat9 4)))
def F56 : Matrix (Fin 9) (Fin 9) ℤ := smat9 8 * (smat9 7 * (smat9 6 * smat9 5))
def F67 : Matrix (Fin 9) (Fin 9) ℤ := smat9 8 * (smat9 7 * smat9 6)
def F78 : Matrix (Fin 9) (Fin 9) ℤ := smat9 8 * smat9 7
def F8c : Matrix (Fin 9) (Fin 9) ℤ := smat9 8

theorem ord9 (A : Matrix (Fin 9) (Fin 9) ℤ) (k : ℕ) (hk : 0 < k) (h1 : A ^ k = 1)
    (h2 : ∀ m < k, 0 < m → A ^ m ≠ 1) : orderOf A = k := by
  rw [orderOf_eq_iff hk]; exact ⟨h1, h2⟩

/-- **The far sides' turns have orders 6, 5, 4, 3, 2.** -/
theorem far_side_orders :
    orderOf F45 = 6 ∧ orderOf F56 = 5 ∧ orderOf F67 = 4 ∧ orderOf F78 = 3 ∧ orderOf F8c = 2 :=
  ⟨ord9 _ 6 (by norm_num) (by decide +kernel) (by decide +kernel),
   ord9 _ 5 (by norm_num) (by decide +kernel) (by decide +kernel),
   ord9 _ 4 (by norm_num) (by decide +kernel) (by decide +kernel),
   ord9 _ 3 (by norm_num) (by decide +kernel) (by decide +kernel),
   ord9 _ 2 (by norm_num) (by decide +kernel) (by decide +kernel)⟩

/-- **Least common multiples:** 360 for 5, 8, 12, 18, 30; 60 for 6, 5, 4, 3, 2; 360 for all ten. -/
theorem lcms :
    [5, 8, 12, 18, 30].foldr Nat.lcm 1 = 360 ∧ [6, 5, 4, 3, 2].foldr Nat.lcm 1 = 60 ∧
    [5, 8, 12, 18, 30, 6, 5, 4, 3, 2].foldr Nat.lcm 1 = 360 := by
  decide

end Physics.Tick.JoinTurnedOver
