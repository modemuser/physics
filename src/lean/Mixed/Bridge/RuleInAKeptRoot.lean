import Mixed.Bridge.PlaceOnTheKeptFrame
import Mixed.Bridge.RoofIsThePlace
import Physics.Tick.FrameHolds
import Physics.Tick.ThreeSixtyFours

/-!
# The place rule taken in a root all sixteen keep: what survives, and what is lost

**Records:** CRY-201
**Shows:**
- (1) *The re-signing, explicitly.* On the kept frame `rho` has wires `epsK = (1,1,1,1,-1,1,1,1)` and node 6's root `e6 = (1,-1,-1,-1,-1,1,1,-1)`.
- (2) *What the earlier formalisation proves about the rule, and which of it is the choice of root.* Statements in (a) hold for the rule taken in ANY root `r` whose wires on the kept frame are all +-1 (hypotheses `he`, `hee`), proved once: (a1) the amounts are a table of whole numbers, four times the form is their dot.
- (3) *What is special about `rho` that node 6's root lacks, and the reverse.* `rho` is a root of the roof (node 8 coefficient 1: `rho_roof`), node 6's root first appears at storey 6 (`alpha6_storey_six`, coefficient of node 8 nought).
**Does not show:**
- Nothing new from bits and ticks. The frame `keptFrame` and the roots `rho` and node 6's root `alpha6` are those of `PlaceOnTheKeptFrame`.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.RuleInAKeptRoot

open Physics.E8.Storeys Mixed.Bridge.EightWires Physics.Tick Physics.E8 Physics.Stack Physics.Particles Mixed.E8 Matrix
open Mixed.Bridge.PlaceOnTheKeptFrame

/-! ## The rule in any root, and amounts -/

theorem pair_sub_left' (a b c : Fin 8 → ℤ) :
    Physics.E8.FirstFiveStoreys.pair (a - b) c = Physics.E8.FirstFiveStoreys.pair a c - Physics.E8.FirstFiveStoreys.pair b c := by
  simp [Physics.E8.FirstFiveStoreys.pair, sub_dotProduct]

theorem pair_sub_right' (a b c : Fin 8 → ℤ) :
    Physics.E8.FirstFiveStoreys.pair a (b - c) = Physics.E8.FirstFiveStoreys.pair a b - Physics.E8.FirstFiveStoreys.pair a c := by
  simp [Physics.E8.FirstFiveStoreys.pair, Matrix.mulVec_sub, dotProduct_sub]

/-- Minus the mirror in `r`: `v ↦ <v, r> r - v`. -/
def ruleAt (r v : Fin 8 → ℤ) : Fin 8 → ℤ := Physics.E8.FirstFiveStoreys.pair v r • r - v

theorem ruleAt_eq (r v : Fin 8 → ℤ) : ruleAt r v = -(mirrorAt r v) := by
  unfold ruleAt mirrorAt; rw [neg_sub]

theorem isRoot_iff (w : Fin 8 → ℤ) : IsRoot E8 w ↔ Physics.E8.FirstFiveStoreys.pair w w = 2 :=
  Nine.root_iff_norm_two w

theorem pair_ruleAt_r {r : Fin 8 → ℤ} (hr : Physics.E8.FirstFiveStoreys.pair r r = 2) (v : Fin 8 → ℤ) :
    Physics.E8.FirstFiveStoreys.pair (ruleAt r v) r = Physics.E8.FirstFiveStoreys.pair v r := by
  unfold ruleAt
  rw [pair_sub_left', Physics.E8.FirstFiveStoreys.pair_smul_left, hr]; ring

/-- **Done twice, the rule in any root gives back what went in.** -/
theorem ruleAt_ruleAt {r : Fin 8 → ℤ} (hr : Physics.E8.FirstFiveStoreys.pair r r = 2) (v : Fin 8 → ℤ) :
    ruleAt r (ruleAt r v) = v := by
  have h := pair_ruleAt_r hr v
  unfold ruleAt at h ⊢
  rw [h]
  exact sub_sub_cancel _ _

/-- **It keeps the form.** -/
theorem ruleAt_pair {r : Fin 8 → ℤ} (hr : Physics.E8.FirstFiveStoreys.pair r r = 2) (u v : Fin 8 → ℤ) :
    Physics.E8.FirstFiveStoreys.pair (ruleAt r u) (ruleAt r v) = Physics.E8.FirstFiveStoreys.pair u v := by
  have h := Physics.E8.FirstFiveStoreys.pair_comm r v
  simp only [ruleAt, pair_sub_left', pair_sub_right', Physics.E8.FirstFiveStoreys.pair_smul_left, Physics.E8.FirstFiveStoreys.pair_smul_right,
    hr, h]
  ring

/-- **It carries the 240 to themselves.** -/
theorem ruleAt_isRoot {r : Fin 8 → ℤ} (hr : IsRoot E8 r) {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    IsRoot E8 (ruleAt r v) := by
  rw [isRoot_iff] at hv ⊢
  rw [ruleAt_pair (Physics.E8.FirstFiveStoreys.pair_self_root hr)]
  exact hv

/-- **What it keeps:** a vector is kept exactly when twice it is its pairing times the root. -/
theorem ruleAt_fixed_iff (r v : Fin 8 → ℤ) :
    ruleAt r v = v ↔ (2 : ℤ) • v = Physics.E8.FirstFiveStoreys.pair v r • r := by
  unfold ruleAt
  rw [sub_eq_iff_eq_add, two_smul]
  exact eq_comm

/-- **What it flips:** a vector is sent to its opposite exactly when it pairs to nought with the root. -/
theorem ruleAt_turned_iff {r : Fin 8 → ℤ} (hr : Physics.E8.FirstFiveStoreys.pair r r = 2) (v : Fin 8 → ℤ) :
    ruleAt r v = -v ↔ Physics.E8.FirstFiveStoreys.pair v r = 0 := by
  constructor
  · intro h
    have h1 : Physics.E8.FirstFiveStoreys.pair v r • r = 0 := by
      have h2 : ruleAt r v + v = 0 := by rw [h]; exact neg_add_cancel v
      unfold ruleAt at h2
      rwa [sub_add_cancel] at h2
    have h3 := congrArg (fun x => Physics.E8.FirstFiveStoreys.pair x r) h1
    simp only [Physics.E8.FirstFiveStoreys.pair_smul_left, hr] at h3
    have h4 : Physics.E8.FirstFiveStoreys.pair (0 : Fin 8 → ℤ) r = 0 := by simp [Physics.E8.FirstFiveStoreys.pair]
    rw [h4] at h3
    omega
  · intro h
    unfold ruleAt
    rw [h, zero_smul, zero_sub]

/-- The amount on link `j` of a vector, in the orientation `e`. -/
def amt (e v : Fin 8 → ℤ) (j : Fin 8) : ℤ := e j * Matrix.vecMul v Bk j

/-- The old rule on eight amounts: twice the sum less eight times the own amount. -/
def S (a : Fin 8 → ℤ) (i : Fin 8) : ℤ := 2 * (∑ j, a j) - 8 * a i

/-- The amounts of a vector as a list (the order of the wires). -/
def al (e v : Fin 8 → ℤ) : List ℤ := List.ofFn (amt e v)

/-- **The old rule on eight amounts, done twice, is 64 times what went in.** (Any amounts.) -/
theorem scatter_sq (a : Fin 8 → ℤ) (i : Fin 8) : S (fun j => S a j) i = 64 * a i := by
  unfold S
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast; ring

theorem amt_add (e a b : Fin 8 → ℤ) (j : Fin 8) : amt e (a + b) j = amt e a j + amt e b j := by
  simp [amt, Matrix.add_vecMul, mul_add]

theorem amt_smul (e : Fin 8 → ℤ) (k : ℤ) (a : Fin 8 → ℤ) (j : Fin 8) :
    amt e (k • a) j = k * amt e a j := by
  simp only [amt, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]; ring

/-- Four times the form is the dot product of the amounts, for any orientation of +-1. -/
theorem amt_pair {e : Fin 8 → ℤ} (hee : ∀ i, e i * e i = 1) (v w : Fin 8 → ℤ) :
    4 * Physics.E8.FirstFiveStoreys.pair v w = ∑ j, amt e v j * amt e w j := by
  rw [← wire_dot_k]
  simp only [dotProduct, amt]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have := hee j
  linear_combination (-(Matrix.vecMul v Bk j * Matrix.vecMul w Bk j)) * this

/-- The root's own amounts are all one. -/
theorem amt_r {r e : Fin 8 → ℤ} (he : Matrix.vecMul r Bk = e) (hee : ∀ i, e i * e i = 1)
    (j : Fin 8) : amt e r j = 1 := by
  unfold amt; rw [he]; exact hee j

theorem Bk_U : Bk * Matrix.of uK = (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide +kernel

/-- The eight wire amounts and the eight node coefficients fix each other (kept frame). -/
theorem four_smul_k (v : Fin 8 → ℤ) : (4 : ℤ) • v = ∑ j, Matrix.vecMul v Bk j • uK j := by
  have h := congrArg (fun M => Matrix.vecMul v M) Bk_U
  simp only [← Matrix.vecMul_vecMul, Matrix.vecMul_smul, Matrix.vecMul_one] at h
  rw [← h]
  funext k
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.of_apply]

/-- **The amounts fix the vector.** -/
theorem amt_inj {e : Fin 8 → ℤ} (hee : ∀ i, e i * e i = 1) {v w : Fin 8 → ℤ}
    (h : ∀ j, amt e v j = amt e w j) : v = w := by
  have hw : ∀ j, Matrix.vecMul v Bk j = Matrix.vecMul w Bk j := by
    intro j
    have h1 := h j
    unfold amt at h1
    have := hee j
    have h3 : (e j * e j) * Matrix.vecMul v Bk j = (e j * e j) * Matrix.vecMul w Bk j := by
      linear_combination (e j) * h1
    rw [this, one_mul, one_mul] at h3
    exact h3
  have h4 : (4 : ℤ) • v = (4 : ℤ) • w := by
    rw [four_smul_k v, four_smul_k w]
    simp only [hw]
  funext i
  have := congrFun h4 i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  omega

/-- **The number the rule keeps is a quarter of the sum of the amounts.** -/
theorem kept_number {r e : Fin 8 → ℤ} (he : Matrix.vecMul r Bk = e) (v : Fin 8 → ℤ) :
    4 * Physics.E8.FirstFiveStoreys.pair v r = ∑ j, amt e v j := by
  rw [four_pair_at he v]
  exact Finset.sum_congr rfl (fun j _ => by unfold amt; ring)

/-- **The rule on amounts is the old rule:** the amount on a link after the rule is the kept number
less the amount before. -/
theorem amt_ruleAt {r e : Fin 8 → ℤ} (he : Matrix.vecMul r Bk = e) (hee : ∀ i, e i * e i = 1)
    (v : Fin 8 → ℤ) (j : Fin 8) : amt e (ruleAt r v) j = Physics.E8.FirstFiveStoreys.pair v r - amt e v j := by
  have h : Matrix.vecMul (ruleAt r v) Bk j = Physics.E8.FirstFiveStoreys.pair v r * e j - Matrix.vecMul v Bk j := by
    simp only [ruleAt, Matrix.sub_vecMul, Matrix.smul_vecMul, he, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
  unfold amt; rw [h]
  have := hee j
  linear_combination (Physics.E8.FirstFiveStoreys.pair v r) * this

/-- The same without division: four times the new amount is the sum less four times the old. -/
theorem amount_rule {r e : Fin 8 → ℤ} (he : Matrix.vecMul r Bk = e) (hee : ∀ i, e i * e i = 1)
    (v : Fin 8 → ℤ) (j : Fin 8) :
    4 * amt e (ruleAt r v) j = ∑ i, amt e v i - 4 * amt e v j := by
  rw [amt_ruleAt he hee, ← kept_number he]; ring

/-- **The old scattering rule on the amounts is eight times the rule's amounts.** -/
theorem S_amt_ruleAt {r e : Fin 8 → ℤ} (he : Matrix.vecMul r Bk = e) (hee : ∀ i, e i * e i = 1)
    (v : Fin 8 → ℤ) (j : Fin 8) : S (amt e v) j = 8 * amt e (ruleAt r v) j := by
  unfold S
  have h := amount_rule he hee v j
  linarith

/-- Every vector whose amounts add to nought is sent to its opposite (the four alike of CRY-052
among them). -/
theorem turned_of_sum_zero {r e : Fin 8 → ℤ} (hr : IsRoot E8 r) (he : Matrix.vecMul r Bk = e)
    (v : Fin 8 → ℤ) (h : ∑ j, amt e v j = 0) : ruleAt r v = -v := by
  rw [ruleAt_turned_iff (Physics.E8.FirstFiveStoreys.pair_self_root hr)]
  have := kept_number he v
  omega

/-- **The two distinguished directions are swapped**, for any root with +-1 wires: any `d`, `d'` with
amounts `(2,2,2,2,0,0,0,0)` and `(0,0,0,0,2,2,2,2)` have length 4, add to twice the root, and the
rule sends each to the other. -/
theorem fours_general {r e : Fin 8 → ℤ} (hr : IsRoot E8 r) (he : Matrix.vecMul r Bk = e)
    (hee : ∀ i, e i * e i = 1) (d d' : Fin 8 → ℤ)
    (hd : ∀ j, amt e d j = ![2, 2, 2, 2, 0, 0, 0, 0] j)
    (hd' : ∀ j, amt e d' j = ![0, 0, 0, 0, 2, 2, 2, 2] j) :
    Physics.E8.FirstFiveStoreys.pair d d = 4 ∧ Physics.E8.FirstFiveStoreys.pair d' d' = 4 ∧ d + d' = (2 : ℤ) • r ∧
      ruleAt r d = d' ∧ ruleAt r d' = d := by
  have hp : Physics.E8.FirstFiveStoreys.pair d r = 2 := by
    have := kept_number he d
    simp [hd, Fin.sum_univ_eight] at this
    omega
  have hp' : Physics.E8.FirstFiveStoreys.pair d' r = 2 := by
    have := kept_number he d'
    simp [hd', Fin.sum_univ_eight] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := amt_pair hee d d
    simp [hd, Fin.sum_univ_eight] at this
    omega
  · have := amt_pair hee d' d'
    simp [hd', Fin.sum_univ_eight] at this
    omega
  · refine amt_inj hee (fun j => ?_)
    rw [amt_add, hd j, hd' j, amt_smul, amt_r he hee]
    fin_cases j <;> simp
  · refine amt_inj hee (fun j => ?_)
    rw [amt_ruleAt he hee, hp, hd j, hd' j]
    fin_cases j <;> simp
  · refine amt_inj hee (fun j => ?_)
    rw [amt_ruleAt he hee, hp', hd j, hd' j]
    fin_cases j <;> simp

/-! ## Amounts of the 240 are the old `WR` -/

/-- Every root with +-1 wires has an odd number of minus signs on the kept frame. -/
theorem pm1_is_odd : ∀ r ∈ rootList (k := 8) P8,
    (∀ i : Fin 8, Matrix.vecMul r Bk i * Matrix.vecMul r Bk i = 1) → patOdd (wl r) = true := by
  decide +kernel

/-- Pattern-level (cheap) check: the amounts of the 240 in node 6's orientation are signed pairs or
even +-1 patterns, 112 and 128 of them, all different. (That they are exactly the old `WR` as a set is
NOT shown here: a membership check against `WR` was too heavy.) -/
theorem amounts_e6_kinds : ∀ v ∈ rootList (k := 8) P8,
    (pairB (al e6 v) || patB (al e6 v)) = true := by decide +kernel

theorem amounts_e6_counts :
    ((rootList (k := 8) P8).filter fun v => pairB (al e6 v)).length = 112 ∧
    ((rootList (k := 8) P8).filter fun v => patB (al e6 v)).length = 128 := by
  constructor <;> decide +kernel

theorem amounts_epsK_kinds : ∀ v ∈ rootList (k := 8) P8,
    (pairB (al epsK v) || patB (al epsK v)) = true := by decide +kernel

/-- The two fours as slots: a root lies in the first four exactly when its amounts on slots 4 to 7
vanish, whatever the orientation. -/
theorem first_four_amounts {e : Fin 8 → ℤ} (hee : ∀ i, e i * e i = 1) {v : Fin 8 → ℤ}
    (hv : IsRoot E8 v) : v ∈ Physics.E8.FirstFiveStoreys.First4 ↔ ∀ i : Fin 8, 4 ≤ (i : ℕ) → amt e v i = 0 := by
  rw [← first_four_is_nodes_2_to_5_k hv]
  unfold FirstWiresK amt
  constructor
  · intro h i hi; rw [h i hi]; ring
  · intro h i hi
    have h1 := h i hi
    have := hee i
    linear_combination (e i) * h1 - (Matrix.vecMul v Bk i) * this

/-! ## (1) The re-signing, explicitly -/

/-- Node 6's orientation against `rho`'s on the kept frame. -/
def delta : Fin 8 → ℤ := ![1, -1, -1, -1, 1, 1, 1, -1]

theorem e6_eq_delta_epsK : ∀ i, e6 i = delta i * epsK i := by decide

/-- The flips: wires 1, 2, 3 (of the first four) and 7 (of the second four); four of them, even. -/
theorem delta_flips : (∀ i : Fin 8, delta i = -1 ↔ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7) ∧
    (List.ofFn delta).count (-1) = 4 := by decide

/-- Against the map's all-plus orientation node 6's has five minus signs, `rho`'s on the kept frame one. -/
theorem e6_odd : (List.ofFn e6).count (-1) = 5 ∧ (List.ofFn epsK).count (-1) = 1 := by decide

theorem Mk_Mk (v : Fin 8 → ℤ) : Mk *ᵥ (Mk *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Mk_sq, Matrix.one_mulVec]

/-- **`rho` on the kept frame:** its amounts are exactly the old map's wires of the image `Mk v`. -/
theorem amt_epsK_map (v : Fin 8 → ℤ) (i : Fin 8) :
    amt epsK v i = Matrix.vecMul (Mk *ᵥ v) B i := by
  have h := wire_transport (Mk *ᵥ v) i
  rw [Mk_Mk] at h
  unfold amt
  rw [h]
  have := epsK_sq i
  linear_combination (Matrix.vecMul (Mk *ᵥ v) B i) * this

/-- **Node 6's root:** its amounts are the old map's wires of `Mk v` with the four signs of `delta`
changed. -/
theorem resign_map (v : Fin 8 → ℤ) (i : Fin 8) :
    amt e6 v i = delta i * Matrix.vecMul (Mk *ᵥ v) B i := by
  have h := amt_epsK_map v i
  unfold amt at h ⊢
  rw [e6_eq_delta_epsK i, mul_assoc, h]

/-! ### An explicit isometry carrying the whole pair -/

/-- The isometry carrying the kept frame in node 6's orientation onto the map's frame, all plus. -/
def Phi6 : Matrix (Fin 8) (Fin 8) ℤ :=
  ChainSymmetries.tbl [[0, 0, 0, 0, 0, 1, -2, 0], [0, 0, 0, 0, -1, 3, -3, 0],
    [0, -1, 0, 0, 0, 3, -4, 0], [0, 0, 0, -1, 0, 5, -6, 0], [0, 0, -1, 0, 0, 4, -5, 0],
    [-1, 0, 0, 0, 0, 3, -4, 0], [0, 0, 0, 0, 0, 2, -3, 0], [0, 0, 0, 0, 0, 1, -2, 1]]

theorem Phi6_form : Phi6ᵀ * E8 * Phi6 = E8 := by decide +kernel

theorem Phi6_alpha6 : Phi6 *ᵥ alpha6 = RoofIsThePlace.rho := by decide +kernel

theorem Phi6_table : Bᵀ * Phi6 = Matrix.diagonal e6 * Bkᵀ := by decide +kernel

/-- **`Phi6` carries wire `i` of the map's frame to the amount `i` of node 6's orientation on the kept
frame, for every vector.** -/
theorem Phi6_amounts (v : Fin 8 → ℤ) (i : Fin 8) :
    Matrix.vecMul (Phi6 *ᵥ v) B i = amt e6 v i := by
  have h1 : Matrix.vecMul (Phi6 *ᵥ v) B = Bᵀ *ᵥ (Phi6 *ᵥ v) := (Matrix.mulVec_transpose B _).symm
  have h2 : Matrix.vecMul v Bk = Bkᵀ *ᵥ v := (Matrix.mulVec_transpose Bk v).symm
  rw [h1, Matrix.mulVec_mulVec, Phi6_table, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, ← h2]
  rfl

/-- `Phi6` carries roots to roots. -/
theorem Phi6_isRoot {v : Fin 8 → ℤ} (hv : IsRoot E8 v) : IsRoot E8 (Phi6 *ᵥ v) := by
  rw [isRoot_iff] at hv ⊢
  rw [pair_iso Phi6_form]
  exact hv

/-- **The rule in node 6's root is the rule in `rho`, read through `Phi6`.** -/
theorem rule_conj (v : Fin 8 → ℤ) :
    Phi6 *ᵥ ruleAt alpha6 v = ruleAt RoofIsThePlace.rho (Phi6 *ᵥ v) := by
  have h : Physics.E8.FirstFiveStoreys.pair (Phi6 *ᵥ v) RoofIsThePlace.rho = Physics.E8.FirstFiveStoreys.pair v alpha6 := by
    rw [← Phi6_alpha6]; exact pair_iso Phi6_form v alpha6
  unfold ruleAt
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Phi6_alpha6, h]

theorem ruleAt_rho_eq_rule (v : Fin 8 → ℤ) : ruleAt RoofIsThePlace.rho v = FrameHolds.rule v := rfl

/-- `Phi6` is not one of the sixteen. -/
theorem Phi6_not_in_chain : ∀ M ∈ ChainSymmetries.chainIsos, M ≠ Phi6 := by decide +kernel

theorem Phi6_not_chain : ¬ ChainSymmetries.IsChainIso Phi6 := fun h =>
  Phi6_not_in_chain Phi6 (ChainSymmetries.chainIso_iff.1 h) rfl

/-- It takes node 6's root from storey 6 to the roof. -/
theorem Phi6_moves_storey : alpha6 ∈ Physics.E8.FirstFiveStoreys.Storey 6 ∧ Phi6 *ᵥ alpha6 ∈ Physics.E8.FirstFiveStoreys.Storey 8 ∧
    Phi6 *ᵥ alpha6 ∉ Physics.E8.FirstFiveStoreys.Storey 7 := by
  rw [Phi6_alpha6]
  refine ⟨?_, RoofIsThePlace.rho_in_storey_eight, RoofIsThePlace.rho_not_in_storey_seven⟩
  refine ⟨alpha6_root, fun j hj => ?_⟩
  have hj5 : j ≠ 5 := by
    intro h; subst h; simp at hj
  exact Pi.single_eq_of_ne hj5 1

/-- The first four, as a set of roots, goes to the first four. -/
theorem Phi6_first_four {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    v ∈ Physics.E8.FirstFiveStoreys.First4 ↔ Phi6 *ᵥ v ∈ Physics.E8.FirstFiveStoreys.First4 := by
  rw [first_four_amounts e6_sq hv, ← RoofIsThePlace.first_four_is_nodes_2_to_5 (Phi6_isRoot hv)]
  unfold RoofIsThePlace.FirstWires
  simp only [Phi6_amounts]

/-! ## (3) What `rho` has and node 6's root lacks -/

theorem rho_roof : RoofIsThePlace.rho ∈ Physics.E8.FirstFiveStoreys.Storey 8 ∧ RoofIsThePlace.rho 7 = 1 :=
  ⟨RoofIsThePlace.rho_in_storey_eight, rfl⟩

/-- Node 6's root first appears at storey 6, and its node 8 coefficient is nought. -/
theorem alpha6_storey_six : alpha6 ∈ Physics.E8.FirstFiveStoreys.Storey 6 ∧ alpha6 ∉ Physics.E8.FirstFiveStoreys.Storey 5 ∧ alpha6 7 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨alpha6_root, fun j hj => ?_⟩
    have hj5 : j ≠ 5 := by
      intro h; subst h; simp at hj
    exact Pi.single_eq_of_ne hj5 1
  · rintro ⟨_, h⟩
    have := h 5 (by norm_num)
    simp [alpha6] at this
  · simp [alpha6]

/-- `rho` is in the second block of 64 between the two fours (CRY-061), node 6's root in the third. -/
theorem rho_in_cls_one : RoofIsThePlace.rho ∈ ThreeSixtyFours.Cls 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem alpha6_in_cls_two : alpha6 ∈ ThreeSixtyFours.Cls 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Both are in neither four. -/
theorem both_in_neither_four :
    RoofIsThePlace.rho ∈ ThreeSixtyFours.Rest ∧ alpha6 ∈ ThreeSixtyFours.Rest :=
  ⟨ThreeSixtyFours.cls_rest rho_in_cls_one, ThreeSixtyFours.cls_rest alpha6_in_cls_two⟩

/-- The sum of the eight wires of the rule's root. -/
theorem wire_sums :
    (∑ j, Matrix.vecMul RoofIsThePlace.rho B j) = 8 ∧
    (∑ j, Matrix.vecMul RoofIsThePlace.rho Bk j) = 6 ∧
    (∑ j, Matrix.vecMul alpha6 Bk j) = -2 ∧
    (∑ j, amt epsK RoofIsThePlace.rho j) = 8 ∧ (∑ j, amt e6 alpha6 j) = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Node 6's root on the map's frame is a signed pair of wires, not +-1. -/
theorem alpha6_wires_map : Matrix.vecMul alpha6 B = ![0, 0, 0, -2, 2, 0, 0, 0] := by
  decide +kernel

theorem E8_alpha6 : E8 *ᵥ alpha6 = ![0, 0, 0, 0, -1, 2, -1, 0] := by decide

/-- **What the rule in node 6's root keeps:** node 6's own label, twice its coefficient less the
coefficients of its two neighbours (nodes 5 and 7). -/
theorem pair_alpha6 (v : Fin 8 → ℤ) : Physics.E8.FirstFiveStoreys.pair v alpha6 = 2 * v 5 - v 4 - v 6 := by
  unfold Physics.E8.FirstFiveStoreys.pair
  rw [E8_alpha6]
  simp [dotProduct, Fin.sum_univ_eight]
  ring

/-- Explicit distinguished directions for node 6's root: they swap under the rule. -/
def dA6 : Fin 8 → ℤ := ![0, -1, -1, -2, -2, 0, 0, 0]
def dB6 : Fin 8 → ℤ := ![0, 1, 1, 2, 2, 2, 0, 0]

theorem dA6_amt : ∀ j, amt e6 dA6 j = ![2, 2, 2, 2, 0, 0, 0, 0] j := by decide +kernel
theorem dB6_amt : ∀ j, amt e6 dB6 j = ![0, 0, 0, 0, 2, 2, 2, 2] j := by decide +kernel

/-- **The rule in node 6's root still swaps two directions of length 4 that add to twice the root.** -/
theorem fours_alpha6 :
    Physics.E8.FirstFiveStoreys.pair dA6 dA6 = 4 ∧ Physics.E8.FirstFiveStoreys.pair dB6 dB6 = 4 ∧ dA6 + dB6 = (2 : ℤ) • alpha6 ∧
      ruleAt alpha6 dA6 = dB6 ∧ ruleAt alpha6 dB6 = dA6 :=
  fours_general alpha6_root alpha6_wires e6_sq dA6 dB6 dA6_amt dB6_amt

/-- ... but not the old ones: `dA6` lies in nodes 2 to 5 as before, `dB6` reaches only node 6. -/
theorem dA6_dB6_places : (dA6 0 = 0 ∧ dA6 5 = 0 ∧ dA6 6 = 0 ∧ dA6 7 = 0) ∧
    dB6 5 = 2 ∧ dB6 6 = 0 ∧ dB6 7 = 0 := by decide

/-- The old pair, with `rho` oriented as on the kept frame. -/
def dArho : Fin 8 → ℤ := ![0, 2, 1, 2, 1, 0, 0, 0]
def dBrho : Fin 8 → ℤ := ![2, 4, 5, 8, 7, 6, 4, 2]

theorem dArho_amt : ∀ j, amt epsK dArho j = ![2, 2, 2, 2, 0, 0, 0, 0] j := by decide +kernel
theorem dBrho_amt : ∀ j, amt epsK dBrho j = ![0, 0, 0, 0, 2, 2, 2, 2] j := by decide +kernel

theorem fours_rho :
    Physics.E8.FirstFiveStoreys.pair dArho dArho = 4 ∧ Physics.E8.FirstFiveStoreys.pair dBrho dBrho = 4 ∧
      dArho + dBrho = (2 : ℤ) • RoofIsThePlace.rho ∧
      ruleAt RoofIsThePlace.rho dArho = dBrho ∧ ruleAt RoofIsThePlace.rho dBrho = dArho :=
  fours_general RoofIsThePlace.rho_root rho_wires_k epsK_sq dArho dBrho dArho_amt dBrho_amt

/-- The old `dB` reaches the roof with coefficient 2. -/
theorem dB_rho_roof : dBrho 7 = 2 := by decide

/-- The counts of the rule on the 240 for `rho` and for node 6's root: 1 kept, 1 flipped, 126 sent
to opposites, 56 and 56 with pairing +1 and -1 (two roots only; for any root by hand, all roots are
alike under E8's mirrors). -/
def tally (r : Fin 8 → ℤ) : List ℕ :=
  let l := (rootList (k := 8) P8).map fun v => Physics.E8.FirstFiveStoreys.pair v r
  [l.count 2, l.count (-2), l.count 0, l.count 1, l.count (-1)]

theorem counts_two_roots :
    tally RoofIsThePlace.rho = [1, 1, 126, 56, 56] ∧ tally alpha6 = [1, 1, 126, 56, 56] := by
  constructor <;> decide +kernel

/-! ## On the map's own frame -/

/-- The wires on the map's frame of a vector, as a list. -/
def wlM (v : Fin 8 → ℤ) : List ℤ := List.ofFn fun i : Fin 8 => Matrix.vecMul v B i

/-- On the map's own frame sixteen roots with all wires +-1 are kept up to sign by all sixteen
(node 1's root among them) ... -/
theorem map_fixed_orient_count :
    ((rootList (k := 8) P8).filter fun v => patB (wlM v) && keptAll v).length = 16 := by
  decide +kernel

/-- ... all below the roof. -/
theorem map_fixed_orient_below_roof :
    ∀ v ∈ rootList (k := 8) P8, (patB (wlM v) && keptAll v) = true → v 7 = 0 := by
  decide +kernel

theorem node_one_is_one_of_them : (patB (wlM (Pi.single 0 1)) && keptAll (Pi.single 0 1)) = true := by
  decide +kernel

#print axioms fours_general
#print axioms Phi6_amounts
#print axioms Phi6_not_chain
#print axioms rule_conj
#print axioms counts_two_roots

end Mixed.Bridge.RuleInAKeptRoot
