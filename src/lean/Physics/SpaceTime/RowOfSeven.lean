import Physics.SpaceTime.FourCopiesAndFourLinks

/-!
# The row of seven in E12

**Records:** CRY-867
**Shows:**
- §0 `bourbakiToFNL`, `G12`, `G12_topLeft_eq_E8`, `pairQ12B_embed8`: Bourbaki E12 pairing extending `FourCopiesAndFourLinks.pairQ8` and transported from `FourNullLinks.pair`.
- §1 `E orthonormal`: `E 0 .. E 6` (`E_1..E_7 = τ_1, τ_2, τ_3, τ_4 - n_1, ..., τ_4 - n_4`) are orthonormal in E12 ⊗ ℚ.
- §2 `simple_root_eq_E_diff`: for Bourbaki nodes 7..12 (`a : Fin 6`), `α_{7+a} = E_{a+1} - E_a`.
- §3 `refl_swaps_E`: the reflection `s_{7+a}` swaps `E_a` and `E_{a+1}` and fixes the other five.
- §4 `nLink_eq_tau4_sub_E`: `n_j = τ_4 - E_{3+j}` for `j : Fin 4`.
**Does not show:**
- Saturation of the E8-orthogonal complement by `n_1..n_4` (proved in `ComplementSpannedByLinks.lean`).
- The reversal `g` carrying `{t_j}` onto `{s_{5-j}}` (proved in `TetrahedronCarried.lean`).
- Any physical identification of `E_0..E_7`, `ν`, or the day vector.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.RowOfSeven

open Matrix
open Physics.E8.Storeys
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.SpaceTime.FourCopiesAndFourLinks (cast8 cast12 pairQ8 pairQ8_eq_D tau u)

/-! ## §0 Bourbaki indexing for E12 from `FourNullLinks.G` -/

/-- Equivalence from Bourbaki E12 indices (`0..7` = E8 Bourbaki nodes 1..8, `8..11` = nodes 9..12)
to `FourNullLinks` indices (`0..10` = chain, `11` = branch node attached to index `2`). -/
def bourbakiToFNLIdx : Fin 12 → Fin 12 := ![0, 11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

def fnlToBourbakiIdx : Fin 12 → Fin 12 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1]

theorem bourbakiToFNL_left_inv : ∀ i : Fin 12, fnlToBourbakiIdx (bourbakiToFNLIdx i) = i := by
  decide

theorem bourbakiToFNL_right_inv : ∀ i : Fin 12, bourbakiToFNLIdx (fnlToBourbakiIdx i) = i := by
  decide

/-- Coordinate equivalence between Bourbaki E12 and `FourNullLinks`. -/
def bourbakiToFNL : Fin 12 ≃ Fin 12 where
  toFun := bourbakiToFNLIdx
  invFun := fnlToBourbakiIdx
  left_inv := bourbakiToFNL_left_inv
  right_inv := bourbakiToFNL_right_inv

/-- Bourbaki E12 Gram matrix, transported from `FourNullLinks.G`. -/
def G12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j => Physics.SpaceTime.FourNullLinks.G (bourbakiToFNL i) (bourbakiToFNL j)

theorem G12_symm : G12ᵀ = G12 := by decide +kernel

/-- The top-left `8 × 8` block of `G12` is `E8Storeys.E8`. -/
theorem G12_topLeft_eq_E8 (i j : Fin 8) :
    G12 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = E8 i j := by
  rw [Physics.Tick.ThreeSixtyFours.E8_eq]
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Integer pairing in Bourbaki E12. -/
def pair12B (x y : Fin 12 → ℤ) : ℤ := x ⬝ᵥ (G12 *ᵥ y)

/-- Rational pairing in Bourbaki E12. -/
def pairQ12B (x y : Fin 12 → ℚ) : ℚ :=
  x ⬝ᵥ (G12.map (Int.castRingHom ℚ) *ᵥ y)

theorem pair12B_eq_fnl (x y : Fin 12 → ℤ) :
    pair12B x y =
      Physics.SpaceTime.FourNullLinks.pair (fun i => x (bourbakiToFNL.symm i))
        (fun i => y (bourbakiToFNL.symm i)) := by
  unfold pair12B Physics.SpaceTime.FourNullLinks.pair G12
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp bourbakiToFNL.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.apply_symm_apply, Matrix.of_apply]
  congr 1
  rw [← Equiv.sum_comp bourbakiToFNL.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

theorem pairQ12B_symm (x y : Fin 12 → ℚ) : pairQ12B x y = pairQ12B y x := by
  unfold pairQ12B
  have hsym : (G12.map (Int.castRingHom ℚ))ᵀ = G12.map (Int.castRingHom ℚ) := by
    rw [← Matrix.transpose_map, G12_symm]
  calc x ⬝ᵥ (G12.map (Int.castRingHom ℚ) *ᵥ y)
      = (G12.map (Int.castRingHom ℚ) *ᵥ y) ⬝ᵥ x := dotProduct_comm _ _
    _ = y ⬝ᵥ ((G12.map (Int.castRingHom ℚ))ᵀ *ᵥ x) := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = y ⬝ᵥ (G12.map (Int.castRingHom ℚ) *ᵥ x) := by rw [hsym]

theorem pairQ12B_add_left (x y z : Fin 12 → ℚ) : pairQ12B (x + y) z = pairQ12B x z + pairQ12B y z := by
  simp only [pairQ12B, add_dotProduct]

theorem pairQ12B_add_right (x y z : Fin 12 → ℚ) : pairQ12B x (y + z) = pairQ12B x y + pairQ12B x z := by
  simp only [pairQ12B, Matrix.mulVec_add, dotProduct_add]

theorem pairQ12B_sub_left (x y z : Fin 12 → ℚ) : pairQ12B (x - y) z = pairQ12B x z - pairQ12B y z := by
  simp only [pairQ12B, sub_dotProduct]

theorem pairQ12B_sub_right (x y z : Fin 12 → ℚ) : pairQ12B x (y - z) = pairQ12B x y - pairQ12B x z := by
  simp only [pairQ12B, Matrix.mulVec_sub, dotProduct_sub]

theorem pairQ12B_smul_left (c : ℚ) (x y : Fin 12 → ℚ) : pairQ12B (c • x) y = c * pairQ12B x y := by
  simp only [pairQ12B, smul_dotProduct, smul_eq_mul]

theorem pairQ12B_smul_right (c : ℚ) (x y : Fin 12 → ℚ) : pairQ12B x (c • y) = c * pairQ12B x y := by
  simp only [pairQ12B, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem pairQ12B_sum_left {ι : Type*} (S : Finset ι) (f : ι → Fin 12 → ℚ) (y : Fin 12 → ℚ) :
    pairQ12B (∑ i ∈ S, f i) y = ∑ i ∈ S, pairQ12B (f i) y := by
  simp only [pairQ12B, sum_dotProduct]

theorem pairQ12B_sum_right {ι : Type*} (S : Finset ι) (x : Fin 12 → ℚ) (f : ι → Fin 12 → ℚ) :
    pairQ12B x (∑ i ∈ S, f i) = ∑ i ∈ S, pairQ12B x (f i) := by
  simp only [pairQ12B, Matrix.mulVec_sum, dotProduct_sum]

/-- Embed an E8 vector `Fin 8 → ℚ` into Bourbaki E12 (`Fin 12 → ℚ`) by the first eight coordinates. -/
def embed8 (x : Fin 8 → ℚ) : Fin 12 → ℚ := fun i =>
  if h : i.val < 8 then x ⟨i.val, h⟩ else 0

theorem embed8_add (x y : Fin 8 → ℚ) : embed8 (x + y) = embed8 x + embed8 y := by
  funext i; by_cases h : i.val < 8 <;> simp [embed8, h]

theorem embed8_sub (x y : Fin 8 → ℚ) : embed8 (x - y) = embed8 x - embed8 y := by
  funext i; by_cases h : i.val < 8 <;> simp [embed8, h]

theorem embed8_smul (c : ℚ) (x : Fin 8 → ℚ) : embed8 (c • x) = c • embed8 x := by
  funext i; by_cases h : i.val < 8 <;> simp [embed8, h]

theorem embed8_sum {ι : Type*} (S : Finset ι) (f : ι → Fin 8 → ℚ) :
    embed8 (∑ i ∈ S, f i) = ∑ i ∈ S, embed8 (f i) := by
  funext i; by_cases h : i.val < 8 <;> simp [embed8, h]

private theorem sum12_embed8 (c : Fin 12 → ℚ) (x : Fin 8 → ℚ) :
    (∑ i : Fin 12, c i * embed8 x i) = ∑ i : Fin 8, c ⟨i.val, by omega⟩ * x i := by
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.val_zero, Fin.val_succ, embed8]
  norm_num

private theorem sum12_embed8_left (x : Fin 8 → ℚ) (c : Fin 12 → ℚ) :
    (∑ i : Fin 12, embed8 x i * c i) = ∑ i : Fin 8, x i * c ⟨i.val, by omega⟩ := by
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.val_zero, Fin.val_succ, embed8]
  norm_num

theorem pairQ12B_embed8 (x y : Fin 8 → ℚ) : pairQ12B (embed8 x) (embed8 y) = pairQ8 x y := by
  unfold pairQ12B FourCopiesAndFourLinks.pairQ8
  simp only [Matrix.mulVec, dotProduct]
  rw [sum12_embed8_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [sum12_embed8]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.map_apply, eq_intCast]
  rw [G12_topLeft_eq_E8 i j]

/-- Simple root `α_{k+1}` of Bourbaki E12 (`k : Fin 12`, so `k = 0..11` for nodes `1..12`). -/
def alpha12 (k : Fin 12) : Fin 12 → ℚ := Pi.single k 1

theorem alpha12_norm (k : Fin 12) : pairQ12B (alpha12 k) (alpha12 k) = 2 := by
  revert k; decide +kernel

/-- The four null links in Bourbaki coordinates (`n_j = -δ_j`, matching `sims/run1788/row.py`
and `FourNullLinks.n j` negated and reindexed). -/
def nLink (j : Fin 4) : Fin 12 → ℤ := fun i => -(Physics.SpaceTime.FourNullLinks.n j (bourbakiToFNL i))

def nLinkQ (j : Fin 4) : Fin 12 → ℚ := cast12 (nLink j)

def wLinkQ : Fin 12 → ℚ := ∑ j : Fin 4, nLinkQ j

theorem nLink_eq_neg_fnl (j : Fin 4) (i : Fin 12) :
    nLink j i = -(Physics.SpaceTime.FourNullLinks.n j (bourbakiToFNL i)) := rfl

theorem nLink_gram (i j : Fin 4) : pair12B (nLink i) (nLink j) = if i = j then 0 else -1 := by
  rw [pair12B_eq_fnl]
  have hneg : ∀ k : Fin 4, (fun m => nLink k (bourbakiToFNL.symm m)) = -Physics.SpaceTime.FourNullLinks.n k := by
    intro k; funext m; simp [nLink]
  rw [hneg i, hneg j]
  unfold Physics.SpaceTime.FourNullLinks.pair
  simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  exact Physics.SpaceTime.FourNullLinks.links_gram i j

theorem nLink_orth_E8 (j : Fin 4) (k : Fin 8) :
    pairQ12B (nLinkQ j) (alpha12 ⟨k.val, by omega⟩) = 0 := by
  revert j k; decide +kernel

theorem pairQ12B_nLinkQ (i j : Fin 4) :
    pairQ12B (nLinkQ i) (nLinkQ j) = if i = j then 0 else -1 := by
  have h : pairQ12B (nLinkQ i) (nLinkQ j) = (pair12B (nLink i) (nLink j) : ℚ) := by
    unfold pairQ12B pair12B nLinkQ cast12
    simp [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  rw [h, nLink_gram]
  split_ifs <;> norm_num

/-! ## §1 The row of seven `E 0 .. E 6` (= `E_1 .. E_7`) -/

/-- The seven vectors `E_1..E_7` (0-indexed `0..6`): `τ_1, τ_2, τ_3, τ_4 - n_1, ..., τ_4 - n_4`. -/
def E (a : Fin 7) : Fin 12 → ℚ :=
  if h : a.val < 3 then embed8 (tau ⟨a.val, by omega⟩)
  else embed8 (tau 3) - nLinkQ ⟨a.val - 3, by omega⟩

theorem E_012 (a : Fin 3) : E ⟨a.val, by omega⟩ = embed8 (tau ⟨a.val, by omega⟩) := by
  have ha : a.val < 3 := a.isLt
  simp [E, ha]

theorem E_3456 (j : Fin 4) : E ⟨3 + j.val, by omega⟩ = embed8 (tau 3) - nLinkQ j := by
  have hj : ¬ (3 + j.val < 3) := by omega
  simp [E, hj]

theorem tau_pair_nLink (a j : Fin 4) : pairQ12B (embed8 (tau a)) (nLinkQ j) = 0 := by
  revert a j
  decide +kernel

/-- **(1) `E 0 .. E 6` (`E_1..E_7`) are orthonormal in E12 ⊗ ℚ.** -/
theorem E_orthonormal (a b : Fin 7) : pairQ12B (E a) (E b) = if a = b then 1 else 0 := by
  rcases Nat.lt_or_ge a.val 3 with ha | ha <;> rcases Nat.lt_or_ge b.val 3 with hb | hb
  · have ha' : E a = embed8 (tau ⟨a.val, by omega⟩) := by simp [E, ha]
    have hb' : E b = embed8 (tau ⟨b.val, by omega⟩) := by simp [E, hb]
    rw [ha', hb', pairQ12B_embed8, FourCopiesAndFourLinks.tau_orthonormal]
    have hfin : (⟨a.val, by omega⟩ : Fin 4) = ⟨b.val, by omega⟩ ↔ a = b := by
      simp [Fin.ext_iff]
    simp [hfin]
  · have ha' : E a = embed8 (tau ⟨a.val, by omega⟩) := by simp [E, ha]
    have hb' : E b = embed8 (tau 3) - nLinkQ ⟨b.val - 3, by omega⟩ := by
      have hnb : ¬ b.val < 3 := by omega
      simp [E, hnb]
    rw [ha', hb', pairQ12B_sub_right, pairQ12B_embed8, FourCopiesAndFourLinks.tau_orthonormal,
      tau_pair_nLink]
    have hne : (⟨a.val, by omega⟩ : Fin 4) ≠ 3 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hab : a ≠ b := by
      intro h; subst h; omega
    simp [hne, hab]
  · have ha' : E a = embed8 (tau 3) - nLinkQ ⟨a.val - 3, by omega⟩ := by
      have hna : ¬ a.val < 3 := by omega
      simp [E, hna]
    have hb' : E b = embed8 (tau ⟨b.val, by omega⟩) := by simp [E, hb]
    rw [ha', hb', pairQ12B_sub_left, pairQ12B_embed8, FourCopiesAndFourLinks.tau_orthonormal,
      pairQ12B_symm (nLinkQ _), tau_pair_nLink]
    have hne : (3 : Fin 4) ≠ ⟨b.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hab : a ≠ b := by
      intro h; subst h; omega
    simp [hne, hab]
  · have ha' : E a = embed8 (tau 3) - nLinkQ ⟨a.val - 3, by omega⟩ := by
      have hna : ¬ a.val < 3 := by omega
      simp [E, hna]
    have hb' : E b = embed8 (tau 3) - nLinkQ ⟨b.val - 3, by omega⟩ := by
      have hnb : ¬ b.val < 3 := by omega
      simp [E, hnb]
    rw [ha', hb', pairQ12B_sub_left, pairQ12B_sub_right, pairQ12B_sub_right,
      pairQ12B_embed8, FourCopiesAndFourLinks.tau_orthonormal,
      tau_pair_nLink, pairQ12B_symm (nLinkQ _), tau_pair_nLink, pairQ12B_nLinkQ]
    have hfin : (⟨a.val - 3, by omega⟩ : Fin 4) = ⟨b.val - 3, by omega⟩ ↔ a = b := by
      simp [Fin.ext_iff]; omega
    simp [hfin]
    split_ifs <;> norm_num

/-! ## §2 Simple roots of nodes 7..12 as differences `E_{a+1} - E_a` -/

/-- **(2) For nodes 7..12 (`a : Fin 6`, simple root `α_{7+a}`), `α_{7+a} = E_{a+1} - E_a`.** -/
theorem simple_root_eq_E_diff (a : Fin 6) :
    alpha12 ⟨6 + a.val, by omega⟩ = E a.succ - E a.castSucc := by
  revert a; decide +kernel

/-! ## §3 Simple reflections of nodes 7..12 swap `E_a` and `E_{a+1}` -/

/-- Simple reflection in node `k` (`k : Fin 12`, Bourbaki node `k+1`). -/
def refl12 (k : Fin 12) (x : Fin 12 → ℚ) : Fin 12 → ℚ :=
  x - pairQ12B x (alpha12 k) • alpha12 k

/-- **(3) The reflection of node `7 + a` (`a : Fin 6`, nodes 7..12) swaps `E_a` and `E_{a+1}`
and fixes the other five `E_b`.** -/
theorem refl_swaps_E (a : Fin 6) (b : Fin 7) :
    refl12 ⟨6 + a.val, by omega⟩ (E b) =
      if b = a.castSucc then E a.succ
      else if b = a.succ then E a.castSucc
      else E b := by
  unfold refl12
  rw [simple_root_eq_E_diff a, pairQ12B_sub_right, E_orthonormal, E_orthonormal]
  fin_cases a <;> fin_cases b <;> simp

/-! ## §4 Links from `τ_4` and `E_{4..7}` -/

/-- **(4) `n_j = τ_4 - E_{3+j}` (`0`-indexed `j : Fin 4`).** -/
theorem nLink_eq_tau4_sub_E (j : Fin 4) :
    nLinkQ j = embed8 (tau 3) - E ⟨3 + j.val, by omega⟩ := by
  rw [E_3456 j]
  abel

/-! ## §5 Extending the row to `E_0 = τ_1 - α_6` and breaking at node 5 -/

/-- `E_0 = τ_1 - α_6`. -/
def E0 : Fin 12 → ℚ := E 0 - alpha12 5

theorem E0_eq_tau1_sub_alpha6 : E0 = embed8 (tau 0) - alpha12 5 := by
  have h : E 0 = embed8 (tau 0) := E_012 0
  simp [E0, h]

theorem E_pair_alpha6 : ∀ a : Fin 7, pairQ12B (E a) (alpha12 5) = if a = 0 then 1 else 0 := by
  decide +kernel

/-- **(5a) `<E_0, E_0> = 1`.** -/
theorem E0_norm : pairQ12B E0 E0 = 1 := by
  rw [E0, pairQ12B_sub_left, pairQ12B_sub_right, pairQ12B_sub_right,
    E_orthonormal 0 0, E_pair_alpha6 0, pairQ12B_symm (alpha12 5), E_pair_alpha6 0, alpha12_norm 5]
  norm_num

/-- **(5b) `E_0` is orthogonal to `E_1..E_7`.** -/
theorem E0_orth_E (a : Fin 7) : pairQ12B E0 (E a) = 0 := by
  rw [E0, pairQ12B_sub_left, E_orthonormal 0 a, pairQ12B_symm (alpha12 5), E_pair_alpha6 a]
  by_cases ha : a = 0
  · subst ha; norm_num
  · have ha' : (0 : Fin 7) ≠ a := fun h => ha h.symm
    simp [ha, ha']

/-- **(5c) `<E_0, α_5> = 1/2`: the orthonormal row breaks at node 5.** -/
theorem E0_pair_alpha5 : pairQ12B E0 (alpha12 4) = 1 / 2 := by
  decide +kernel

/-! ## §6 `ν = w - 3 τ_4`, `u`, and the link formula -/

/-- `ν = w - 3 τ_4`. -/
def nu : Fin 12 → ℚ := wLinkQ - (3 : ℚ) • embed8 (tau 3)

/-- **(6a) `<ν, ν> = -3`.** -/
theorem nu_norm : pairQ12B nu nu = -3 := by
  unfold nu
  have hw : pairQ12B wLinkQ wLinkQ = -12 := by
    unfold wLinkQ
    rw [pairQ12B_sum_left]
    simp_rw [pairQ12B_sum_right, pairQ12B_nLinkQ, Fin.sum_univ_four]
    norm_num
  have hwt : pairQ12B wLinkQ (embed8 (tau 3)) = 0 := by
    unfold wLinkQ
    rw [pairQ12B_sum_left]
    simp [pairQ12B_symm _ (embed8 (tau 3)), tau_pair_nLink]
  have htt : pairQ12B (embed8 (tau 3)) (embed8 (tau 3)) = 1 := by
    rw [pairQ12B_embed8, FourCopiesAndFourLinks.tau_orthonormal]; simp
  rw [pairQ12B_sub_left, pairQ12B_sub_right, pairQ12B_sub_right,
    pairQ12B_smul_left, pairQ12B_smul_right, pairQ12B_smul_right, pairQ12B_smul_left,
    hw, hwt, pairQ12B_symm (embed8 (tau 3)) wLinkQ, hwt, htt]
  norm_num

/-- **(6b) `ν` is orthogonal to `E_0`.** -/
theorem nu_orth_E0 : pairQ12B nu E0 = 0 := by
  decide +kernel

/-- **(6c) `ν` is orthogonal to `E_1..E_7`.** -/
theorem nu_orth_E (a : Fin 7) : pairQ12B nu (E a) = 0 := by
  revert a; decide +kernel

/-- **(6d) `u = (1/2) (∑_{a=1}^7 E_a + ν)`.** -/
theorem u_eq_half_sum_E_add_nu :
    embed8 u = (1 / 2 : ℚ) • ((∑ a : Fin 7, E a) + nu) := by
  funext i; fin_cases i <;> decide +kernel

/-- **(6e) `n_j = (E_4 + E_5 + E_6 + E_7) - E_{3+j} + ν`.** -/
theorem nLink_eq_E4_7_sub_add_nu (j : Fin 4) :
    nLinkQ j = (E 3 + E 4 + E 5 + E 6) - E ⟨3 + j.val, by omega⟩ + nu := by
  revert j; decide +kernel

/-- `τ_4 = E_4 + E_5 + E_6 + E_7 + ν`. -/
theorem tau4_eq_E4_7_add_nu :
    embed8 (tau 3) = (E 3 + E 4 + E 5 + E 6) + nu := by
  funext i; fin_cases i <;> decide +kernel

/-! ## §7 The day `b` on `E_0..E_7` -/

/-- The day vector `b` embedded in Bourbaki E12 (`DayClosedForm.Tvec = -DayOutFromHub.betaC`). -/
def b12 : Fin 12 → ℚ := embed8 (cast8 Physics.Tick.DayClosedForm.Tvec)

/-- **(7a) `<b, E_0> = 2`.** -/
theorem day_on_E0 : pairQ12B b12 E0 = 2 := by
  decide +kernel

/-- **(7b) `<b, E_1..E_7> = (1, 0, -1, -2, -2, -2, -2)`.** -/
theorem day_on_E :
    pairQ12B b12 (E 0) = 1 ∧
    pairQ12B b12 (E 1) = 0 ∧
    pairQ12B b12 (E 2) = -1 ∧
    pairQ12B b12 (E 3) = -2 ∧
    pairQ12B b12 (E 4) = -2 ∧
    pairQ12B b12 (E 5) = -2 ∧
    pairQ12B b12 (E 6) = -2 := by
  decide +kernel

/-- Combined statement: `<b, E_0..E_7> = (2, 1, 0, -1, -2, -2, -2, -2)`. -/
theorem day_on_E0_E7 :
    (pairQ12B b12 E0 :: (List.ofFn fun a : Fin 7 => pairQ12B b12 (E a))) =
      [2, 1, 0, -1, -2, -2, -2, -2] := by
  decide +kernel

end Physics.SpaceTime.RowOfSeven
