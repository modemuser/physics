import Mathlib
import Physics.Tick.BothSquaresCommute
import Physics.Stack.TriangleAndJoint
import Physics.Stack.ProductsAndRemainder
import Physics.Particles.ReadingA
import Physics.Tick.TheGenerationIsTheDaySum
import Physics.Stack.ThreePlusOneFromTheProducts

/-!
# Missing earlier stage Header Theorems and Exact Ranks (`HeadersAndRanks`)

**Records:** CRY-1582
**Shows:**
- §1 `grp16_fvs_rank_6`: `Module.finrank ℚ` of the `ℚ`-span of `{M *ᵥ dayVec | M ∈ grp16}` is exactly `6` (`u1 = (3,2,6,4,0,0,0,0)` and `u2 = (-1,0,-2,0,6,0,0,0)` span the `2`-dimensional orthogonal complement, and `6` explicit images have invertible Gram matrix with adjugate scaling `5328`).
- §2 `prod288_fvs_rank_7`: `Module.finrank ℚ` of the `ℚ`-span of `{(M * N) *ᵥ dayVec | M ∈ we3Mats, N ∈ weylA3List}` is exactly `7` (`uMiss` gives upper bound `≤ 7`, and `7` explicit images have invertible Gram matrix with adjugate scaling `3600`).
- §3 `storey_counts_std`: exact counts on `rl` (`240` roots) of distinct `(p_1..p_n, R_n)` for `n = 1..8` using the true weights `(3, 6, 8, 15, 10, 6, 3, 1)`: `37, 91, 164, 198, 224, 238, 240, 240`.
- §4 `T4_A_fixes_40`: `(rl.filter fun v => decide (T4_A_mat *ᵥ v = v)).length = 40`.
- §5 `weylA3_copy_diff_R5`: for `M ∈ weylA3List`, `R_5 (M *ᵥ v) - R_5 v = daySum (M *ᵥ v) - daySum v`.
**Does not show:**
- `grp16`, `we3Mats`, `weylA3List`, `uMiss`, `dayVec`, `pAt`, `FAt`, `eTurn0..2`, `T3Mat`.
- Editing earlier stage files themselves (read-only); corrected earlier stage header lines are listed in a working note of the archive.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.HeadersAndRanks

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups
  (Vec8 Mat8 mulVec8 mulVec8_eq mulMat8 mulMat8_eq sMat pair8 pair_eq_pair8 E8Tab E8_eq_E8Tab)
open Physics.Stack.TheLatchTurnsInFour (dayVec daySum daySum_eq_pair_dayVec)
open Physics.Tick.TheSquareOfTheCopies (C4 C4_2 C4inv sMatVec)
open Physics.Tick.TheJoint (weylA3List weylA3_fixes_p1_to_p5)
open Physics.Tick.BothSquaresCommute (grp16)
open Physics.Stack.ThreePlusOneFromTheProducts (T3Mat we3Mats we3_card_12)
open Physics.Stack.TriangleAndJoint (uMiss missed_1D_direction)
open Physics.Stack.ProductsAndRemainder (pAt pAt_eq_pair daySum_from_p1_to_p8)
open Physics.Particles.ReadingA (eTurn0 eTurn1 eTurn2)
open Physics.Tick.TheGenerationIsTheDaySum (weylA3_copy_diff_R)

set_option maxHeartbeats 4000000

/-! ## §1 Helper: bilinear pairing over `ℚ` and linear independence via integer Gram adjugate -/

abbrev Vec8Q := Fin 8 → ℚ

def castQ (v : Vec8) : Vec8Q := fun i => (v i : ℚ)

def pairQ (u v : Vec8Q) : ℚ :=
  ∑ i : Fin 8, ∑ j : Fin 8, u i * (E8Tab i j : ℚ) * v j

lemma pairQ_cast (u v : Vec8) : pairQ (castQ u) (castQ v) = (pair8 u v : ℚ) := by
  simp only [pairQ, castQ, pair8, Fin.sum_univ_eight]
  push_cast
  ring

lemma pairQ_add_right (u v₁ v₂ : Vec8Q) : pairQ u (v₁ + v₂) = pairQ u v₁ + pairQ u v₂ := by
  simp only [pairQ, Pi.add_apply]
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma pairQ_smul_right (c : ℚ) (u v : Vec8Q) : pairQ u (c • v) = c * pairQ u v := by
  simp only [pairQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma pairQ_zero_right (u : Vec8Q) : pairQ u 0 = 0 := by
  simp [pairQ]

lemma pairQ_sum_right {m : ℕ} (u : Vec8Q) (c : Fin m → ℚ) (B : Fin m → Vec8Q) :
    pairQ u (∑ k : Fin m, c k • B k) = ∑ k : Fin m, c k * pairQ u (B k) := by
  have hsum : ∀ s : Finset (Fin m),
      pairQ u (∑ k ∈ s, c k • B k) = ∑ k ∈ s, c k * pairQ u (B k) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp [pairQ_zero_right]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, pairQ_add_right, pairQ_smul_right, ih]
  exact hsum Finset.univ

lemma pairQ_add_left (u₁ u₂ v : Vec8Q) : pairQ (u₁ + u₂) v = pairQ u₁ v + pairQ u₂ v := by
  simp only [pairQ, Pi.add_apply]
  simp_rw [add_mul, Finset.sum_add_distrib]

lemma pairQ_smul_left (c : ℚ) (u v : Vec8Q) : pairQ (c • u) v = c * pairQ u v := by
  simp only [pairQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma linearIndependent_of_gram_adj {m : ℕ} (B : Fin m → Vec8)
    (adj : Matrix (Fin m) (Fin m) ℤ) (d : ℤ) (hd : d ≠ 0)
    (hprod : adj * (Matrix.of fun i j : Fin m => pair8 (B i) (B j)) = d • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    LinearIndependent ℚ (fun k : Fin m => castQ (B k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hGc : (Matrix.of fun i j : Fin m => (pair8 (B i) (B j) : ℚ)) *ᵥ c = 0 := by
    ext j
    have hp : pairQ (castQ (B j)) (∑ i : Fin m, c i • castQ (B i)) = 0 := by
      rw [hc, pairQ_zero_right]
    rw [pairQ_sum_right] at hp
    simpa [Matrix.mulVec, dotProduct, pairQ_cast, mul_comm] using hp
  have hprodQ : adj.map (Int.castRingHom ℚ) *
      (Matrix.of fun i j : Fin m => (pair8 (B i) (B j) : ℚ)) =
      (d : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ) := by
    ext i j
    have hij := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hprod i) j)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero,
      smul_eq_mul, Matrix.map_apply, eq_intCast] at hij ⊢
    exact hij
  have hdc : (d : ℚ) • c = 0 := by
    calc (d : ℚ) • c = ((d : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ)) *ᵥ c := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (adj.map (Int.castRingHom ℚ) *
            Matrix.of fun i j : Fin m => (pair8 (B i) (B j) : ℚ)) *ᵥ c := by rw [← hprodQ]
      _ = adj.map (Int.castRingHom ℚ) *ᵥ
            ((Matrix.of fun i j : Fin m => (pair8 (B i) (B j) : ℚ)) *ᵥ c) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hGc, Matrix.mulVec_zero]
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hck := congrFun hdc k
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hck
  exact hck.resolve_left hdQ

/-! ## §2 `grp16` fixed-vector span has exact rank `6` (`B1`) -/

def u16_1 : Vec8 := ![3, 2, 6, 4, 0, 0, 0, 0]
def u16_2 : Vec8 := ![-1, 0, -2, 0, 6, 0, 0, 0]

def grp16Span : Submodule ℚ Vec8Q :=
  Submodule.span ℚ (Set.range fun M : {M // M ∈ grp16} => castQ (mulVec8 M.1 dayVec))

private def b6Mats : Fin 6 → Mat8
  | 0 => 1
  | 1 => C4
  | 2 => C4_2
  | 3 => C4inv
  | 4 => sMat 0
  | 5 => mulMat8 (sMat 0) (sMat 1)

private def b6Vecs (k : Fin 6) : Vec8 := mulVec8 (b6Mats k) dayVec

private def adj6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1350, -351, -18, -351, -666, -36;
     -351,  684, -315,  18,    0,  36;
     -18,  -315,  684, -315,   0,  36;
     -351,   18, -315,  684,   0,  36;
     -666,    0,    0,    0,  962, -296;
     -36,    36,   36,   36, -296,  368]

private lemma grp16_orth_u :
    (grp16.all fun M => decide (pair8 (mulVec8 M dayVec) u16_1 = 0 ∧ pair8 (mulVec8 M dayVec) u16_2 = 0)) = true := by
  decide +kernel

private lemma adj6_prod :
    adj6 * (Matrix.of fun i j : Fin 6 => pair8 (b6Vecs i) (b6Vecs j)) =
      (5328 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  decide +kernel

private lemma b6_in_grp16 (k : Fin 6) : b6Mats k ∈ grp16 := by
  fin_cases k <;> decide

private def L16 : Vec8Q →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![pairQ v (castQ u16_1), pairQ v (castQ u16_2)]
  map_add' x y := by
    ext i; fin_cases i <;> simp [pairQ_add_left]
  map_smul' c x := by
    ext i; fin_cases i <;> simp [pairQ_smul_left]

private lemma L16_surj : Function.Surjective L16 := by
  intro y
  let a3 : Vec8Q := castQ (node 2)
  let a4 : Vec8Q := castQ (node 3)
  let x1 : Vec8Q := (1 / 5 : ℚ) • a3 + (-3 / 20 : ℚ) • a4
  let x2 : Vec8Q := (-1 / 4 : ℚ) • a4
  have h11 : pairQ a3 (castQ u16_1) = 5 := by rw [pairQ_cast]; decide
  have h12 : pairQ a3 (castQ u16_2) = -3 := by rw [pairQ_cast]; decide
  have h21 : pairQ a4 (castQ u16_1) = 0 := by rw [pairQ_cast]; decide
  have h22 : pairQ a4 (castQ u16_2) = -4 := by rw [pairQ_cast]; decide
  use y 0 • x1 + y 1 • x2
  ext i
  fin_cases i
  · simp [L16, x1, x2, pairQ_add_left, pairQ_smul_left, h11, h21]
  · simp [L16, x1, x2, pairQ_add_left, pairQ_smul_left, h12, h22]; ring

theorem grp16_fvs_rank_6 : Module.finrank ℚ grp16Span = 6 := by
  have hle : Module.finrank ℚ grp16Span ≤ 6 := by
    have hsub : grp16Span ≤ LinearMap.ker L16 := by
      unfold grp16Span
      rw [Submodule.span_le]
      rintro _ ⟨M, rfl⟩
      change L16 (castQ (mulVec8 M.1 dayVec)) = 0
      have hM := of_decide_eq_true (List.all_eq_true.mp grp16_orth_u M.1 M.2)
      ext i; fin_cases i <;> simp [L16, pairQ_cast, hM.1, hM.2]
    have hrange : LinearMap.range L16 = ⊤ := LinearMap.range_eq_top.mpr L16_surj
    have hrk := LinearMap.finrank_range_add_finrank_ker L16
    rw [hrange, finrank_top, Module.finrank_fin_fun ℚ, Module.finrank_fin_fun ℚ] at hrk
    have hker : Module.finrank ℚ (LinearMap.ker L16) = 6 := by omega
    exact (Submodule.finrank_mono hsub).trans_eq hker
  have hge : 6 ≤ Module.finrank ℚ grp16Span := by
    have hli : LinearIndependent ℚ (fun k : Fin 6 => castQ (b6Vecs k)) :=
      linearIndependent_of_gram_adj b6Vecs adj6 5328 (by norm_num) adj6_prod
    let f : Fin 6 → grp16Span := fun k =>
      ⟨castQ (b6Vecs k), Submodule.subset_span ⟨⟨b6Mats k, b6_in_grp16 k⟩, rfl⟩⟩
    have hli' : LinearIndependent ℚ f := by
      refine hli.of_comp (Submodule.subtype grp16Span)
    simpa using hli'.fintype_card_le_finrank
  omega

/-! ## §3 `prod288` fixed-vector span has exact rank `7` (`B2`) -/

def prod288Mats : List Mat8 :=
  we3Mats.flatMap fun M => weylA3List.map (mulMat8 M)

def prod288Span : Submodule ℚ Vec8Q :=
  Submodule.span ℚ (Set.range fun M : {M // M ∈ prod288Mats} => castQ (mulVec8 M.1 dayVec))

private def b7Mats : Fin 7 → Mat8
  | 0 => 1
  | 1 => C4
  | 2 => C4_2
  | 3 => C4inv
  | 4 => T3Mat
  | 5 => mulMat8 T3Mat T3Mat
  | 6 => sMat 1

private def b7Vecs (k : Fin 7) : Vec8 := mulVec8 (b7Mats k) dayVec

private def adj7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1092, -291, -66, -291, -188, -188, -332;
     -291,  468, -207,  18,   24,   24,   36;
      -66, -207,  468, -207,  24,   24,   36;
     -291,   18, -207,  468,  24,   24,   36;
     -188,   24,   24,   24, 232,  -68,   48;
     -188,   24,   24,   24, -68,  232,   48;
     -332,   36,   36,   36,  48,   48,  272]

private lemma adj7_prod :
    adj7 * (Matrix.of fun i j : Fin 7 => pair8 (b7Vecs i) (b7Vecs j)) =
      (3600 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
  decide +kernel

private lemma b7_in_prod288 (k : Fin 7) : b7Mats k ∈ prod288Mats := by
  fin_cases k <;> decide +kernel

private def L288 : Vec8Q →ₗ[ℚ] ℚ where
  toFun v := pairQ v (castQ uMiss)
  map_add' x y := pairQ_add_left x y (castQ uMiss)
  map_smul' c x := pairQ_smul_left c x (castQ uMiss)

private lemma L288_surj : Function.Surjective L288 := by
  intro y
  have h10 : pairQ (castQ (node 3)) (castQ uMiss) = 10 := by
    rw [pairQ_cast]; decide
  use (y / 10) • castQ (node 3)
  simp [L288, h10]

theorem prod288_fvs_rank_7 : Module.finrank ℚ prod288Span = 7 := by
  have hle : Module.finrank ℚ prod288Span ≤ 7 := by
    have hsub : prod288Span ≤ LinearMap.ker L288 := by
      unfold prod288Span
      rw [Submodule.span_le]
      rintro _ ⟨⟨M, hM⟩, rfl⟩
      change pairQ (castQ (mulVec8 M dayVec)) (castQ uMiss) = 0
      rw [pairQ_cast]
      have hmiss := missed_1D_direction.2.2.2.1
      rw [prod288Mats, List.mem_flatMap] at hM
      rcases hM with ⟨M0, hM0, hM1⟩
      rw [List.mem_map] at hM1
      rcases hM1 with ⟨N0, hN0, rfl⟩
      have hp0 := of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp hmiss M0 hM0) N0 hN0)
      have hsym : pair8 (mulVec8 (mulMat8 M0 N0) dayVec) uMiss =
          pair8 uMiss (mulVec8 (mulMat8 M0 N0) dayVec) := by
        rw [← pair_eq_pair8, ← pair_eq_pair8, pair]
        have hE8 : E8ᵀ = E8 := CartanMatrix.E_transpose 8
        calc (mulVec8 (mulMat8 M0 N0) dayVec) ⬝ᵥ (E8 *ᵥ uMiss)
            = (E8 *ᵥ uMiss) ⬝ᵥ (mulVec8 (mulMat8 M0 N0) dayVec) := dotProduct_comm _ _
          _ = uMiss ⬝ᵥ (E8ᵀ *ᵥ mulVec8 (mulMat8 M0 N0) dayVec) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          _ = uMiss ⬝ᵥ (E8 *ᵥ mulVec8 (mulMat8 M0 N0) dayVec) := by rw [hE8]
      rw [hsym, hp0]; simp
    have hrange : LinearMap.range L288 = ⊤ := LinearMap.range_eq_top.mpr L288_surj
    have hrk := LinearMap.finrank_range_add_finrank_ker L288
    rw [hrange, finrank_top, Module.finrank_fin_fun ℚ, Module.finrank_self ℚ] at hrk
    have hker : Module.finrank ℚ (LinearMap.ker L288) = 7 := by omega
    exact (Submodule.finrank_mono hsub).trans_eq hker
  have hge : 7 ≤ Module.finrank ℚ prod288Span := by
    have hli : LinearIndependent ℚ (fun k : Fin 7 => castQ (b7Vecs k)) :=
      linearIndependent_of_gram_adj b7Vecs adj7 3600 (by norm_num) adj7_prod
    let f : Fin 7 → prod288Span := fun k =>
      ⟨castQ (b7Vecs k), Submodule.subset_span ⟨⟨b7Mats k, b7_in_prod288 k⟩, rfl⟩⟩
    have hli' : LinearIndependent ℚ f := hli.of_comp (Submodule.subtype prod288Span)
    simpa using hli'.fintype_card_le_finrank
  omega

/-! ## §4 Storey counts `1..8`, `T4_A_fixes_40`, `weylA3_copy_diff_R5`, and `e3_cartan_split` -/

def storeyKey (n : ℕ) (v : Vec8) : List ℤ :=
  let ps := (List.range n).map fun k =>
    if hk : k < 8 then pAt v ⟨k, hk⟩ else 0
  let w : Fin 8 → ℤ := ![3, 6, 8, 15, 10, 6, 3, 1]
  let wsum := ((List.range n).map fun k =>
    if hk : k < 8 then w ⟨k, hk⟩ * pAt v ⟨k, hk⟩ else 0).sum
  let rn := daySum v - wsum
  ps ++ [rn]

def storeyKey8 (n : ℕ) (v : Vec8) : List ℤ :=
  let ps := (List.range n).map fun k =>
    if hk : k < 8 then pAt v ⟨k, hk⟩ else 0
  let w : Fin 8 → ℤ := ![3, 6, 8, 15, 10, 6, 3, 1]
  let wsum := ((List.range n).map fun k =>
    if hk : k < 8 then w ⟨k, hk⟩ * pAt v ⟨k, hk⟩ else 0).sum
  let rn := pair8 v dayVec - wsum
  ps ++ [rn]

private lemma storeyKey_eq (n : ℕ) (v : Vec8) : storeyKey n v = storeyKey8 n v := by
  simp only [storeyKey, storeyKey8, daySum_eq_pair_dayVec, pair_eq_pair8]

theorem storey_counts_std :
    (rl.map (storeyKey 1)).eraseDups.length = 37 ∧
    (rl.map (storeyKey 2)).eraseDups.length = 91 ∧
    (rl.map (storeyKey 3)).eraseDups.length = 164 ∧
    (rl.map (storeyKey 4)).eraseDups.length = 198 ∧
    (rl.map (storeyKey 5)).eraseDups.length = 224 ∧
    (rl.map (storeyKey 6)).eraseDups.length = 238 ∧
    (rl.map (storeyKey 7)).eraseDups.length = 240 ∧
    (rl.map (storeyKey 8)).eraseDups.length = 240 := by
  have hr : ∀ n : ℕ, rl.map (storeyKey n) = rl.map (storeyKey8 n) := fun n =>
    List.map_congr_left fun v _ => storeyKey_eq n v
  rw [hr 1, hr 2, hr 3, hr 4, hr 5, hr 6, hr 7, hr 8]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def T4_A_mat : Mat8 := mulMat8 (mulMat8 (sMatVec eTurn2) (sMatVec eTurn1)) (sMatVec eTurn0)

theorem T4_A_fixes_40 :
    (rl.filter fun v => decide (T4_A_mat *ᵥ v = v)).length = 40 := by
  simp only [mulVec8_eq]
  decide +kernel

theorem weylA3_copy_diff_R5 (M : Mat8) (hM : M ∈ weylA3List) (v : Vec8) :
    let R5 : Vec8 → ℤ := fun u =>
      daySum u - (3 * pair u (node 0) + 6 * pair u (node 1) + 8 * pair u (node 2) +
        15 * pair u (node 3) + 10 * pair u (node 4))
    R5 (M *ᵥ v) - R5 v = daySum (M *ᵥ v) - daySum v := by
  have h := weylA3_copy_diff_R M hM v ![3, 6, 8, 15, 10]
  have hc : ![3, 6, 8, 15, 10] 0 = (3 : ℚ) ∧ ![3, 6, 8, 15, 10] 1 = (6 : ℚ) ∧
      ![3, 6, 8, 15, 10] 2 = (8 : ℚ) ∧ ![3, 6, 8, 15, 10] 3 = (15 : ℚ) ∧
      ![3, 6, 8, 15, 10] 4 = (10 : ℚ) := by decide
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2] at h
  dsimp only
  exact_mod_cast h

theorem e3_cartan_split :
    pair (node 0) (node 2) = -1 ∧
    pair (node 0) (node 1) = 0 ∧
    pair (node 2) (node 1) = 0 :=
  ⟨we3_card_12.2.2.1, we3_card_12.2.2.2.1, we3_card_12.2.2.2.2⟩

end Physics.Tick.HeadersAndRanks
