import Mathlib
import Physics.Particles.Families
import Physics.Particles.FamilyHelix
import Physics.Masses.FamilyStepShares
import Physics.Tick.StoreyTurns
import Physics.Tick.TurnOfTwentyFour

/-!
# Three families and a fourth

**Records:** CRY-809
**Shows:**
- Operator unification (`P_eq_s7_s8`, `P_eq_Q8_and_P24_pow8`, `P_mulVec_eq_turn7`, `P_order_three`):** `FamilyHelix.P = Turn.smat 6 * Turn.smat 7 = StoreyTurns.A78 ^ 2 = StoreyTurns.P24 ^ 8 = TurnOfTwentyFour.Q8`, acts on vectors as `Families.turn7`, has `orderOf P = 3`, preserves `IsRoot E8`, and fixes `Storey 5`, `d5`.
- Exact copy count (`eight_copies_exact`, `slab_distribution`, `eight_copies_chirality_split`):** E8's 240 roots contain **exactly 8** copies of the sixteen (128 roots total): 2 in `Slab 6`, 2 in `Slab 7`, 4 in `Slab 8`, partitioned into 4 disjoint mirror pairs and two disjoint `D5` spinor classes of 4 copies each (`lab.
- Intrinsic `3 + 1` orbit split under `P` (`copy_fixed_iff`, `copy_three_cycle_iff`, `P_fixed_copies_orth_78`, `P_root_orbits_240`):** Over `t ∈ eight`, `P` fixes `Copy t` iff `t = (-3,-2,-1) ∨ t = (3,2,1)` iff `Copy t` is orthogonal to `α₇` and `α₈`; the other 6 copies form two 3-cycles (3 in `d5Set (1,0,0)` and 3 in.
- Honest contrast (`closing_triangle_splits_three_plus_one`):** `Families.turn = s_{e8} s_θ` fixes `Copy (1,0,0)` and `Copy (-1,0,0)` root-by-root and 3-cycles the remaining 3 copies in each chirality.
- `three_families_and_a_fourth`:** collecting theorem uniting (1)–(3) and the explicit cyclic/fixed orbits for `P = s_{e7} s_{e8}`.
**Does not show:**
- That the copies of the sixteen are physical fermion generations (reading only).
- Any derivation of why the E8 construction selects `P = s_{e7} s_{e8}` over `Families.turn = s_{e8} s_θ` other than `P` lying in the finite E8 node-mirror subgroup on `{7, 8}` (`P24 ^ 8`). No external assumptions (unconditional theorems on E8's certified root system and the model's matrices).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ThreeFamiliesCount

open Matrix Physics.E8.Storeys
open Physics.Masses Physics.Tick Physics.Particles Physics.E8 Physics.Stack
open Physics.E8.Ground (Storey Slab ceiling)
open Physics.Particles.Families (Trip trip Copy eight cnt lab d5 d5Set α7 α8 mem_rl)
open Physics.Tick.ThreeSixtyFours (pairD)
open Physics.Particles.ThreeAndFamilies (rl cp mem_cp)
open Physics.Tick.TurnOfTwentyFour (colourOf weakOf hyperOf chargeOf)

/-! ## 1. Unifying the tower's operator `P = s_{e7} s_{e8}` across storey files -/

/-- `FamilyHelix.C` is literally the E8 Cartan matrix `E8Storeys.E8`. -/
theorem C_eq_E8 : FamilyHelix.C = E8 := by
  decide +kernel

/-- Each `FamilyHelix.mirror i` is `Turn.smat i`. -/
theorem mirror_eq_smat (i : Fin 8) : FamilyHelix.mirror i = Turn.smat i := by
  ext a b
  have hC : FamilyHelix.C i b = E8 i b := congrFun (congrFun C_eq_E8 i) b
  simp only [FamilyHelix.mirror, Turn.smat, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, hC]

/-- Multiplying by `Turn.smat i` is `E8Storeys.refl E8 i`. -/
theorem smat_mulVec (i : Fin 8) (v : Fin 8 → ℤ) : Turn.smat i *ᵥ v = Physics.E8.Storeys.refl E8 i v := by
  funext a
  simp only [Turn.smat, Physics.E8.Storeys.refl, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases ha : a = i
  · subst ha; simp [mul_comm]
  · simp [ha]

/-- `FamilyHelix.P = (mirror 7 * mirror 6)^2` equals `s_{e7} s_{e8}` (`Turn.smat 6 * Turn.smat 7`). -/
theorem P_eq_s7_s8 : FamilyHelix.P = Turn.smat 6 * Turn.smat 7 := by
  rw [FamilyHelix.P_eq]
  change TurnOfTwentyFour.Q8 = Turn.smat 6 * Turn.smat 7
  rw [← TurnOfTwentyFour.P24_pow8, TurnOfTwentyFour.A78_sq_is_mirrors]

/-- `FamilyHelix.P` coincides with `Q8`, `P24 ^ 8`, and `StoreyTurns.A78 ^ 2`. -/
theorem P_eq_Q8_and_P24_pow8 :
    FamilyHelix.P = TurnOfTwentyFour.Q8 ∧
    FamilyHelix.P = StoreyTurns.P24 ^ 8 ∧
    FamilyHelix.P = StoreyTurns.A78 ^ 2 := by
  have h1 : FamilyHelix.P = TurnOfTwentyFour.Q8 := by
    rw [FamilyHelix.P_eq]; rfl
  exact ⟨h1, h1.trans TurnOfTwentyFour.P24_pow8.symm,
    h1.trans (TurnOfTwentyFour.P24_pow8.symm.trans TurnOfTwentyFour.Q8_eq_A78_sq)⟩

/-- The tower's `P = s_{e7} s_{e8}` acting on vectors is `Families.turn7` (`= TurnOfTwentyFour.f8`). -/
def opP (v : Fin 8 → ℤ) : Fin 8 → ℤ := FamilyHelix.P *ᵥ v

theorem opP_eq_f8 (v : Fin 8 → ℤ) : opP v = TurnOfTwentyFour.f8 v := by
  have h : FamilyHelix.P = TurnOfTwentyFour.Q8 := P_eq_Q8_and_P24_pow8.1
  simp [opP, TurnOfTwentyFour.f8, h]

theorem P_mulVec_eq_turn7 (v : Fin 8 → ℤ) : opP v = Families.turn7 v := by
  change FamilyHelix.P *ᵥ v = Families.actR [0, 1] v
  rw [P_eq_s7_s8, ← Matrix.mulVec_mulVec, smat_mulVec, smat_mulVec]
  rfl

/-- `P` has exact order `3` (`P^3 = 1` and `P ≠ 1`). -/
theorem P_order_three :
    orderOf FamilyHelix.P = 3 ∧ FamilyHelix.P ^ 3 = 1 ∧ FamilyHelix.P ≠ 1 := by
  have hQ : FamilyHelix.P = StoreyTurns.P24 ^ 8 := P_eq_Q8_and_P24_pow8.2.1
  have hord : orderOf FamilyHelix.P = 3 := by
    rw [hQ]
    exact TurnOfTwentyFour.order_P24_pow8
  refine ⟨hord, ?_, ?_⟩
  · rw [← hord, pow_orderOf_eq_one]
  · intro h1
    rw [h1, orderOf_one] at hord
    omega

theorem opP_cube (v : Fin 8 → ℤ) : opP (opP (opP v)) = v := by
  unfold opP
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, FamilyHelix.P_cube, Matrix.one_mulVec]

/-- `P` preserves `IsRoot E8` (being a product of two E8 simple reflections). -/
theorem P_preserves_isRoot {v : Fin 8 → ℤ} (hv : IsRoot E8 v) : IsRoot E8 (opP v) := by
  rw [opP, P_eq_s7_s8, ← Matrix.mulVec_mulVec, smat_mulVec, smat_mulVec]
  exact IsRoot.refl 6 (IsRoot.refl 7 hv)

/-- `P` fixes coordinates `0..5`. -/
theorem P_fixes_first_six (v : Fin 8 → ℤ) (i : Fin 8) (hi : (i : ℕ) < 6) :
    opP v i = v i := by
  rw [opP_eq_f8, TurnOfTwentyFour.f8, TurnOfTwentyFour.Q8_vec]
  fin_cases i <;> simp_all

/-- `P` fixes every root (in fact every vector) of `Storey 5` (`D5`) pointwise. -/
theorem P_fixes_storey5 {v : Fin 8 → ℤ} (hv : v ∈ Storey 5) : opP v = v := by
  rw [opP_eq_f8, TurnOfTwentyFour.f8, TurnOfTwentyFour.Q8_vec]
  have h5 : v 5 = 0 := hv.2 5 (by decide)
  have h6 : v 6 = 0 := hv.2 6 (by decide)
  have h7 : v 7 = 0 := hv.2 7 (by decide)
  ext i
  fin_cases i <;> simp [h5, h6, h7]

private theorem E8_top_zero :
    ∀ a : Fin 5, ∀ j : Fin 8, 6 ≤ (j : ℕ) → E8 (Fin.castLE (by decide) a) j = 0 := by
  decide +kernel

/-- `P` preserves all five `D5` weights of any vector, hence preserves each `D5` spinor class. -/
theorem P_preserves_d5 (v : Fin 8 → ℤ) : d5 (opP v) = d5 v := by
  have hrow : ∀ a : Fin 5,
      (E8 *ᵥ opP v) (Fin.castLE (by decide) a) = (E8 *ᵥ v) (Fin.castLE (by decide) a) := by
    intro a
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (j : ℕ) < 6
    · rw [P_fixes_first_six v j hj]
    · have hj6 : 6 ≤ (j : ℕ) := by omega
      simp [E8_top_zero a j hj6]
  ext k
  fin_cases k <;> simp only [d5]
  · exact hrow 0
  · exact hrow 1
  · exact hrow 2
  · exact hrow 3
  · exact hrow 4

/-- `P` preserves colour, weak, hypercharge, and electric charge labels on every vector. -/
theorem P_preserves_labels (v : Fin 8 → ℤ) :
    colourOf (opP v) = colourOf v ∧ weakOf (opP v) = weakOf v ∧
    hyperOf (opP v) = hyperOf v ∧ chargeOf (opP v) = chargeOf v := by
  rw [opP_eq_f8]
  exact TurnOfTwentyFour.eighth_keeps_labels v

/-! ## 2. Exact count of copies of the sixteen in E8 -/

/-- The union of all copies of the sixteen is the 128-root set `{v | IsRoot E8 v ∧ trip v ∈ eight}`. -/
def EightUnion : Set (Fin 8 → ℤ) := ⋃ t ∈ eight, Copy t

theorem eightUnion_eq : EightUnion = {v | IsRoot E8 v ∧ trip v ∈ eight} := by
  ext v
  simp only [EightUnion, Set.mem_iUnion, Copy, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨t, ht, hv, htv⟩
    exact ⟨hv, htv ▸ ht⟩
  · rintro ⟨hv, htv⟩
    exact ⟨trip v, htv, hv, rfl⟩

/-- E8 holds **exactly 8** copies of the sixteen, accounting for **128** of the 240 roots. -/
theorem eight_copies_exact :
    (∀ t : Trip, (Copy t).ncard = 16 ↔ t ∈ eight) ∧
    eight.Nodup ∧ eight.length = 8 ∧
    EightUnion.ncard = 128 ∧
    (roots E8).ncard = 240 := by
  refine ⟨fun t => ⟨Families.sixteen_triples t, fun ht => Families.eight_counts t ht⟩,
    by decide, by decide, ?_, ?_⟩
  · rw [eightUnion_eq, cert8.ncard_filter (fun v => trip v ∈ eight)]
    decide +kernel
  · exact E8_roots_card

/-- Exact slab distribution of the 8 copies: 2 in `Slab 6`, 2 in `Slab 7`, 4 in `Slab 8`,
and none in `Storey 5`. -/
theorem slab_distribution :
    (∀ t ∈ eight, (Copy t ⊆ Slab 6 ↔ t = (1, 0, 0) ∨ t = (-1, 0, 0))) ∧
    (∀ t ∈ eight, (Copy t ⊆ Slab 7 ↔ t = (1, 1, 0) ∨ t = (-1, -1, 0))) ∧
    (∀ t ∈ eight, (Copy t ⊆ Slab 8 ↔
      t = (1, 1, 1) ∨ t = (-1, -1, -1) ∨ t = (-3, -2, -1) ∨ t = (3, 2, 1))) ∧
    (∀ t ∈ eight, Disjoint (Copy t) (Storey 5)) := by
  have hne : ∀ t ∈ eight, (Copy t).Nonempty := fun t ht =>
    Set.nonempty_of_ncard_ne_zero (by rw [Families.eight_counts t ht]; norm_num)
  have hsub6 : ∀ t ∈ eight, (t = (1, 0, 0) ∨ t = (-1, 0, 0)) → Copy t ⊆ Slab 6 := by
    intro t _ ht v ⟨hv, htv⟩
    rw [mem_slab 6 (by norm_num) (by norm_num)]
    simp only [trip, ceiling] at htv
    rcases ht with rfl | rfl <;>
    · simp only [Prod.mk.injEq] at htv
      refine ⟨hv, fun j hj => ?_, ?_⟩
      · have : 6 ≤ (j : ℕ) := by simpa using hj
        fin_cases j <;> simp_all
      · change v 5 ≠ 0; omega
  have hsub7 : ∀ t ∈ eight, (t = (1, 1, 0) ∨ t = (-1, -1, 0)) → Copy t ⊆ Slab 7 := by
    intro t _ ht v ⟨hv, htv⟩
    rw [mem_slab 7 (by norm_num) (by norm_num)]
    simp only [trip, ceiling] at htv
    rcases ht with rfl | rfl <;>
    · simp only [Prod.mk.injEq] at htv
      refine ⟨hv, fun j hj => ?_, ?_⟩
      · have : 7 ≤ (j : ℕ) := by simpa using hj
        fin_cases j <;> simp_all
      · change v 6 ≠ 0; omega
  have hsub8 : ∀ t ∈ eight, (t = (1, 1, 1) ∨ t = (-1, -1, -1) ∨ t = (-3, -2, -1) ∨ t = (3, 2, 1)) →
      Copy t ⊆ Slab 8 := by
    intro t _ ht v ⟨hv, htv⟩
    rw [mem_slab 8 (by norm_num) (by norm_num)]
    simp only [trip, ceiling] at htv
    refine ⟨hv, fun j hj => ?_, ?_⟩
    · have h8 : 8 ≤ (j : ℕ) := by simpa using hj
      have hlt := j.isLt
      omega
    · change v 7 ≠ 0
      rcases ht with rfl | rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at htv <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨fun hsub => ?_, hsub6 t ht⟩
    obtain ⟨v, hv⟩ := hne t ht
    have hv6 : v ∈ Slab 6 := hsub hv
    rw [← hv.2]
    exact Families.slab6_triples hv6
  · intro t ht
    refine ⟨fun hsub => ?_, hsub7 t ht⟩
    obtain ⟨v, hv⟩ := hne t ht
    have hv7 : v ∈ Slab 7 := hsub hv
    obtain ⟨_, hs, h6⟩ := (mem_slab 7 (by norm_num) (by norm_num) v).1 hv7
    have h7 : v 7 = 0 := hs 7 (by decide)
    rw [← hv.2]
    have key : ∀ w ∈ rl, trip w ∈ eight → w 7 = 0 → w 6 ≠ 0 →
        trip w = (1, 1, 0) ∨ trip w = (-1, -1, 0) := by decide +kernel
    exact key v (mem_rl.1 hv.1) (hv.2.symm ▸ ht) h7 h6
  · intro t ht
    refine ⟨fun hsub => ?_, hsub8 t ht⟩
    obtain ⟨v, hv⟩ := hne t ht
    have hv8 : v ∈ Slab 8 := hsub hv
    obtain ⟨_, _, h7⟩ := (mem_slab 8 (by norm_num) (by norm_num) v).1 hv8
    rw [← hv.2]
    have key : ∀ w ∈ rl, trip w ∈ eight → w 7 ≠ 0 →
        trip w = (1, 1, 1) ∨ trip w = (-1, -1, -1) ∨ trip w = (-3, -2, -1) ∨ trip w = (3, 2, 1) := by
      decide +kernel
    exact key v (mem_rl.1 hv.1) (hv.2.symm ▸ ht) h7
  · intro t ht
    rw [Set.disjoint_left]
    intro v hv hs
    have h5 : v 5 = 0 := hs.2 5 (by decide)
    have h6 : v 6 = 0 := hs.2 6 (by decide)
    have h7 : v 7 = 0 := hs.2 7 (by decide)
    have htrip : trip v = (0, 0, 0) := by
      simp only [trip, ceiling, h5, h6, h7]
    rw [hv.2] at htrip
    have hne0 : ∀ s ∈ eight, s ≠ (0, 0, 0) := by decide
    exact hne0 t ht htrip

/-- The 8 copies partition into 4 disjoint mirror pairs and two disjoint `D5` spinor classes
of 4 copies each (`lab 0..3` and `-lab 0..-3`). -/
theorem eight_copies_chirality_split :
    (∀ t ∈ eight, -t ∈ eight ∧ -t ≠ t ∧ Disjoint (Copy t) (Copy (-t))) ∧
    (∀ i : Fin 4, lab i ∈ eight ∧ -lab i ∈ eight) ∧
    (∀ t ∈ eight, (∃ i : Fin 4, t = lab i) ∨ (∃ i : Fin 4, t = -lab i)) ∧
    (∀ i : Fin 4, d5Set (lab i) = d5Set (1, 0, 0) ∧ d5Set (-lab i) = d5Set (-1, 0, 0)) ∧
    Disjoint (d5Set (1, 0, 0)) (d5Set (-1, 0, 0)) := by
  refine ⟨?_, ?_, ?_, ?_, Families.spinor_distinct⟩
  · intro t ht
    obtain ⟨h1, h2⟩ := Families.eight_mirror t ht
    have h0 : ∀ s ∈ eight, s ≠ 0 := by decide
    exact ⟨h1, h2, Families.copy_disjoint_neg (h0 t ht)⟩
  · intro i; fin_cases i <;> decide
  · have key : ∀ t ∈ eight, (∃ i : Fin 4, t = lab i) ∨ (∃ i : Fin 4, t = -lab i) := by decide
    exact key
  · intro i; exact ⟨Families.spinor_same i, Families.spinor_conj i⟩

/-! ## 3. Intrinsic `3 + 1` orbit split under `P = s_{e7} s_{e8}` (without labelling) -/

/-- The linear action of `P = s_{e7} s_{e8}` on triples `(c5, c6, c7)`. -/
def tripP (t : Trip) : Trip := (t.1, t.1 - t.2.2, t.2.1 - t.2.2)

theorem trip_opP (v : Fin 8 → ℤ) : trip (opP v) = tripP (trip v) := by
  rw [opP_eq_f8, TurnOfTwentyFour.f8, TurnOfTwentyFour.Q8_vec]
  simp [trip, tripP, ceiling]

theorem tripP_cube (t : Trip) : tripP (tripP (tripP t)) = t := by
  rcases t with ⟨a, b, c⟩
  simp only [tripP, Prod.mk.injEq, true_and]
  constructor <;> ring

theorem opP_maps_copy (t : Trip) : opP '' Copy t = Copy (tripP t) := by
  ext w
  constructor
  · rintro ⟨v, ⟨hv, htv⟩, rfl⟩
    exact ⟨P_preserves_isRoot hv, by rw [trip_opP, htv]⟩
  · rintro ⟨hw, htw⟩
    refine ⟨opP (opP w), ⟨P_preserves_isRoot (P_preserves_isRoot hw), ?_⟩, opP_cube w⟩
    rw [trip_opP, trip_opP, htw, tripP_cube]

/-- **Non-empty copy equality forces triple equality.** -/
theorem copy_eq_iff {s t : Trip} (hs : s ∈ eight) : Copy s = Copy t ↔ s = t := by
  constructor
  · intro h
    have hne : (Copy s).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [Families.eight_counts s hs]; norm_num)
    obtain ⟨v, hv⟩ := hne
    have hv' : v ∈ Copy t := h ▸ hv
    exact hv.2.symm.trans hv'.2
  · rintro rfl; rfl

/-- **Intrinsic characterization of fixed copies under `P = s_{e7} s_{e8}`:**
for any copy `t ∈ eight` (with NO labelling `lab`), `P` fixes `Copy t` as a set **iff** `P` fixes
every root of `Copy t` pointwise **iff** `t = (-3, -2, -1) ∨ t = (3, 2, 1)`. -/
theorem copy_fixed_iff {t : Trip} (ht : t ∈ eight) :
    (opP '' Copy t = Copy t ↔ ∀ v ∈ Copy t, opP v = v) ∧
    (opP '' Copy t = Copy t ↔ t = (-3, -2, -1) ∨ t = (3, 2, 1)) := by
  have himg : opP '' Copy t = Copy (tripP t) := opP_maps_copy t
  have hset : opP '' Copy t = Copy t ↔ tripP t = t := by
    rw [himg, eq_comm, copy_eq_iff ht, eq_comm]
  have htrip_all : ∀ s ∈ eight, (tripP s = s ↔ s = (-3, -2, -1) ∨ s = (3, 2, 1)) := by decide
  have htrip := htrip_all t ht
  have hpt : (∀ v ∈ Copy t, opP v = v) ↔ t = (-3, -2, -1) ∨ t = (3, 2, 1) := by
    constructor
    · intro h
      have hne : (Copy t).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by rw [Families.eight_counts t ht]; norm_num)
      obtain ⟨v, hv⟩ := hne
      have hfv := h v hv
      have hht : tripP t = t := by
        rw [← hv.2, ← trip_opP, hfv]
      exact htrip.1 hht
    · intro h v hv
      rw [opP_eq_f8]
      apply TurnOfTwentyFour.eighth_fixes_sets v (mem_rl.1 hv.1)
      rcases h with rfl | rfl
      · exact Or.inr (Or.inl hv.2)
      · exact Or.inr (Or.inr hv.2)
  exact ⟨hset.trans htrip |>.trans hpt.symm, hset.trans htrip⟩

/-- **Geometric reason why the two fixed copies are fixed:** among all 8 copies, `Copy (-3,-2,-1)`
and `Copy (3,2,1)` are precisely the copies orthogonal to both simple roots `α₇` and `α₈`. -/
theorem P_fixed_copies_orth_78 {t : Trip} (ht : t ∈ eight) :
    (∀ v ∈ Copy t, pairD v α7 = 0 ∧ pairD v α8 = 0) ↔
    t = (-3, -2, -1) ∨ t = (3, 2, 1) := by
  have key : ∀ s ∈ eight, (∀ v ∈ cp s, pairD v α7 = 0 ∧ pairD v α8 = 0) ↔
      s = (-3, -2, -1) ∨ s = (3, 2, 1) := by decide +kernel
  have h := key t ht
  simp only [mem_cp] at h
  exact h

/-- **Intrinsic characterization of the 3-cycled copies under `P = s_{e7} s_{e8}`:**
for any copy `t ∈ eight`, `Copy t` has a strict 3-cycle orbit under `P` **iff** `t` is one of the
six slab-6/7/8 copies `(±1, 0, 0), (±1, ±1, 0), (±1, ±1, ±1)`. -/
theorem copy_three_cycle_iff {t : Trip} (ht : t ∈ eight) :
    (opP '' Copy t ≠ Copy t ∧
     opP '' (opP '' Copy t) ≠ Copy t ∧
     opP '' (opP '' (opP '' Copy t)) = Copy t) ↔
    t ∈ [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-1, 0, 0), (-1, -1, 0), (-1, -1, -1)] := by
  have h1 : opP '' Copy t = Copy (tripP t) := opP_maps_copy t
  have h2 : opP '' (opP '' Copy t) = Copy (tripP (tripP t)) := by
    rw [h1]; exact opP_maps_copy (tripP t)
  have h3 : opP '' (opP '' (opP '' Copy t)) = Copy (tripP (tripP (tripP t))) := by
    rw [h2]; exact opP_maps_copy (tripP (tripP t))
  have heq : ∀ s, (Copy s = Copy t ↔ s = t) := fun s =>
    ⟨fun h => ((copy_eq_iff ht).1 h.symm).symm, fun h => h ▸ rfl⟩
  have hne : ∀ s, (Copy s ≠ Copy t ↔ s ≠ t) := fun s => not_congr (heq s)
  rw [h3, h2, h1, hne (tripP t), hne (tripP (tripP t)), heq (tripP (tripP (tripP t)))]
  have key : ∀ s ∈ eight,
      (tripP s ≠ s ∧ tripP (tripP s) ≠ s ∧ tripP (tripP (tripP s)) = s) ↔
      s ∈ [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-1, 0, 0), (-1, -1, 0), (-1, -1, -1)] := by
    decide
  exact key t ht

/-- **Explicit `3 + 1` orbit in the positive `D5` spinor chirality:**
`Copy (1,0,0) → Copy (1,1,0) → Copy (1,1,1) → Copy (1,0,0)`, while `Copy (-3,-2,-1)` is fixed
root by root. -/
theorem P_orbit_plus_chirality :
    opP '' Copy (1, 0, 0) = Copy (1, 1, 0) ∧
    opP '' Copy (1, 1, 0) = Copy (1, 1, 1) ∧
    opP '' Copy (1, 1, 1) = Copy (1, 0, 0) ∧
    (∀ v ∈ Copy (-3, -2, -1), opP v = v) := by
  have hf8 := TurnOfTwentyFour.eighth_carries
  have hq : ∀ s, opP '' Copy s = TurnOfTwentyFour.f8 '' Copy s := by
    intro s; simp only [opP_eq_f8]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hq]; exact hf8.1
  · rw [hq]; exact hf8.2.1
  · rw [hq]; exact hf8.2.2.1
  · exact ((copy_fixed_iff (by decide)).1).mp ((copy_fixed_iff (by decide)).2.mpr (Or.inl rfl))

/-- **Explicit `3 + 1` orbit in the conjugate `D5` spinor chirality:**
`Copy (-1,0,0) → Copy (-1,-1,0) → Copy (-1,-1,-1) → Copy (-1,0,0)`, while `Copy (3,2,1)` is fixed
root by root. -/
theorem P_orbit_minus_chirality :
    opP '' Copy (-1, 0, 0) = Copy (-1, -1, 0) ∧
    opP '' Copy (-1, -1, 0) = Copy (-1, -1, -1) ∧
    opP '' Copy (-1, -1, -1) = Copy (-1, 0, 0) ∧
    (∀ v ∈ Copy (3, 2, 1), opP v = v) := by
  have hf8 := TurnOfTwentyFour.eighth_carries
  have hq : ∀ s, opP '' Copy s = TurnOfTwentyFour.f8 '' Copy s := by
    intro s; simp only [opP_eq_f8]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hq]; exact hf8.2.2.2.1
  · rw [hq]; exact hf8.2.2.2.2.1
  · rw [hq]; exact hf8.2.2.2.2.2
  · exact ((copy_fixed_iff (by decide)).1).mp ((copy_fixed_iff (by decide)).2.mpr (Or.inr rfl))

/-- **Barycentres under `P` (`FamilyStepShares`):** the four rescaled barycentres `T1, T2, T3, T4`
follow the exact same `3 + 1` orbit under `P`. -/
theorem P_barycentres_three_plus_one :
    opP FamilyStepShares.T1 = FamilyStepShares.T2 ∧
    opP FamilyStepShares.T2 = FamilyStepShares.T3 ∧
    opP FamilyStepShares.T3 = FamilyStepShares.T1 ∧
    opP FamilyStepShares.T4 = FamilyStepShares.T4 :=
  FamilyStepShares.P_cycle_copies

/-- **Root-by-root orbit decomposition of `P` across all 240 roots of E8:**
exactly `72` roots are fixed (`40` in `Storey 5`, `16` in `Copy (-3,-2,-1)`, `16` in `Copy (3,2,1)`),
and the remaining `168` roots are moved in strict 3-cycles (`opP v ≠ v`, `opP (opP (opP v)) = v`),
including all `96` roots of the 6 cycled copies of the sixteen. -/
theorem P_root_orbits_240 :
    (∀ v : Fin 8 → ℤ, IsRoot E8 v →
      (opP v = v ↔ trip v = (0, 0, 0) ∨ trip v = (-3, -2, -1) ∨ trip v = (3, 2, 1))) ∧
    (rl.filter fun v => decide (opP v = v)).length = 72 ∧
    (rl.filter fun v => decide (opP v ≠ v)).length = 168 ∧
    (∀ v : Fin 8 → ℤ, IsRoot E8 v → opP v ≠ v → opP (opP (opP v)) = v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [opP_eq_f8]
    exact TurnOfTwentyFour.eighth_fixed_iff v (mem_rl.1 hv)
  · simp only [opP_eq_f8]
    exact TurnOfTwentyFour.eighth_fixed_card
  · have hm : (rl.filter fun v => decide (opP v ≠ v)).length = 168 := by
      have : ∀ x, opP x = TurnOfTwentyFour.f8 x := opP_eq_f8
      simp only [this, TurnOfTwentyFour.f8, TurnOfTwentyFour.Q8]
      decide +kernel
    exact hm
  · intro v _ _; exact opP_cube v

/-! ## 4. Honest contrast: the closing-node triangle (`Families.turn = s_{e8} s_θ`) -/

/-- **Honest contrast (`Families.lean` §5):** the closing-node triangle `Families.turn = actR [1, 2]`
(`s_{e8} s_θ` from `Families.familyTriangle`) ALSO has order 3 on roots and ALSO produces a `3 + 1`
orbit split, but fixes `Copy (1,0,0)` and `Copy (-1,0,0)` root-by-root (fixing all of `Storey 6`)
while cycling `(1,1,0) → (1,1,1) → (-3,-2,-1) → (1,1,0)` (and mirrors). What selects
`P = s_{e7} s_{e8}` is that it uses only the finite E8 node mirrors `smat 6 * smat 7 = P24 ^ 8`,
without the affine closing root `θ`. -/
theorem closing_triangle_splits_three_plus_one :
    (∀ v : Fin 8 → ℤ, IsRoot E8 v → Families.turn (Families.turn (Families.turn v)) = v) ∧
    (∀ v ∈ Copy (1, 0, 0), Families.turn v = v) ∧
    (∀ v ∈ Copy (-1, 0, 0), Families.turn v = v) ∧
    (Families.turn '' Copy (1, 1, 0) = Copy (1, 1, 1) ∧
     Families.turn '' Copy (1, 1, 1) = Copy (-3, -2, -1) ∧
     Families.turn '' Copy (-3, -2, -1) = Copy (1, 1, 0)) ∧
    (Families.turn '' Copy (-1, -1, 0) = Copy (-1, -1, -1) ∧
     Families.turn '' Copy (-1, -1, -1) = Copy (3, 2, 1) ∧
     Families.turn '' Copy (3, 2, 1) = Copy (-1, -1, 0)) := by
  have hfix6 : ∀ t, (t = (1, 0, 0) ∨ t = (-1, 0, 0)) → ∀ v ∈ Copy t, Families.turn v = v := by
    intro t ht v ⟨hv, htv⟩
    apply Families.turn_fixes_six
    refine ⟨hv, fun j hj => ?_⟩
    simp only [trip, ceiling] at htv
    have hj6 : 6 ≤ (j : ℕ) := by simpa using hj
    fin_cases j <;> rcases ht with rfl | rfl <;> rw [Prod.mk.injEq] at htv <;> simp_all
  have hstep : ∀ a b : Trip, a ∈ eight → b ∈ eight →
      (∀ v ∈ rl, trip v = a → Families.turn v ∈ rl ∧ trip (Families.turn v) = b) →
      (∀ v ∈ rl, trip v = b → Families.turn (Families.turn v) ∈ rl ∧
        trip (Families.turn (Families.turn v)) = a) →
      Families.turn '' Copy a = Copy b := by
    intro a b _ _ hf hg
    apply TurnOfTwentyFour.copy_image (g := fun w => Families.turn (Families.turn w)) hf
    intro v hv htv
    obtain ⟨h1, h2⟩ := hg v hv htv
    exact ⟨h1, h2, Families.turn_cube (mem_rl.2 hv)⟩
  refine ⟨fun v hv => Families.turn_cube hv, hfix6 (1, 0, 0) (Or.inl rfl),
    hfix6 (-1, 0, 0) (Or.inr rfl), ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact hstep _ _ (by decide) (by decide)
      (by unfold Families.turn Families.actR Families.S Families.trip ceiling Physics.E8.Storeys.refl; decide +kernel)
      (by unfold Families.turn Families.actR Families.S Families.trip ceiling Physics.E8.Storeys.refl; decide +kernel)
  · exact hstep _ _ (by decide) (by decide)
      (by unfold Families.turn Families.actR Families.S Families.trip ceiling Physics.E8.Storeys.refl; decide +kernel)
      (by unfold Families.turn Families.actR Families.S Families.trip ceiling Physics.E8.Storeys.refl; decide +kernel)
  · exact hstep _ _ (by decide) (by decide)
      (by unfold Families.turn Families.actR Families.S Families.trip ceiling Physics.E8.Storeys.refl; decide +kernel)
      (by unfold Families.turn Families.actR Families.S Families.trip ceiling Physics.E8.Storeys.refl; decide +kernel)
  · exact hstep _ _ (by decide) (by decide)
      (by unfold Families.turn Families.actR Families.S Families.trip ceiling Physics.E8.Storeys.refl; decide +kernel)
      (by unfold Families.turn Families.actR Families.S Families.trip ceiling Physics.E8.Storeys.refl; decide +kernel)
  · exact hstep _ _ (by decide) (by decide)
      (by unfold Families.turn Families.actR Families.S Families.trip ceiling Physics.E8.Storeys.refl; decide +kernel)
      (by unfold Families.turn Families.actR Families.S Families.trip ceiling Physics.E8.Storeys.refl; decide +kernel)
  · exact hstep _ _ (by decide) (by decide)
      (by unfold Families.turn Families.actR Families.S Families.trip ceiling Physics.E8.Storeys.refl; decide +kernel)
      (by unfold Families.turn Families.actR Families.S Families.trip ceiling Physics.E8.Storeys.refl; decide +kernel)

/-! ## 5. Collecting theorem `three_families_and_a_fourth` -/

/-- **Three families and a fourth (`CRY-358`).**
1. The tower's operator `P = FamilyHelix.P = s_{e7} s_{e8}` (`Turn.smat 6 * Turn.smat 7`) equals
   `StoreyTurns.A78 ^ 2 = StoreyTurns.P24 ^ 8 = TurnOfTwentyFour.Q8`, acts on vectors as
   `Families.turn7`, and has exact order `3`.
2. E8's 240 roots hold **exactly 8** copies of the sixteen (`128` roots total): 4 mirror pairs
   partitioning into two disjoint `D5` spinor classes of 4 copies each (`lab 0..3` and `-lab 0..-3`).
3. **Intrinsic `3 + 1` orbit split under `P` (not from a labelling):** among the 8 copies, a copy
   `Copy t` is fixed by `P` (as a set, equivalently root-by-root, equivalently orthogonal to both
   `α₇` and `α₈`) **iff** `t = (-3, -2, -1) ∨ t = (3, 2, 1)`, while the other 6 copies form strict
   3-cycles (`(3 + 1) + (3 + 1)`).
4. **Explicit cyclic permutation of the three and root-by-root fixing of the fourth:** in both
   `D5` chiralities, `P` cycles the three copies `(±1,0,0) → (±1,±1,0) → (±1,±1,±1) → (±1,0,0)`
   while fixing every root of `(∓3,∓2,∓1)`, preserving `D5` weights and all SM labels. -/
theorem three_families_and_a_fourth :
    (FamilyHelix.P = Turn.smat 6 * Turn.smat 7 ∧
     FamilyHelix.P = StoreyTurns.A78 ^ 2 ∧
     FamilyHelix.P = StoreyTurns.P24 ^ 8 ∧
     FamilyHelix.P = TurnOfTwentyFour.Q8 ∧
     (∀ v : Fin 8 → ℤ, opP v = Families.turn7 v) ∧
     orderOf FamilyHelix.P = 3 ∧
     FamilyHelix.P ^ 3 = 1 ∧ FamilyHelix.P ≠ 1) ∧
    ((∀ t : Trip, (Copy t).ncard = 16 ↔ t ∈ eight) ∧
     eight.Nodup ∧ eight.length = 8 ∧
     EightUnion.ncard = 128 ∧
     (∀ t ∈ eight, -t ∈ eight ∧ -t ≠ t ∧ Disjoint (Copy t) (Copy (-t))) ∧
     (∀ i : Fin 4, d5Set (lab i) = d5Set (1, 0, 0) ∧ d5Set (-lab i) = d5Set (-1, 0, 0)) ∧
     Disjoint (d5Set (1, 0, 0)) (d5Set (-1, 0, 0))) ∧
    ((∀ t ∈ eight, (opP '' Copy t = Copy t ↔ ∀ v ∈ Copy t, opP v = v) ∧
        (opP '' Copy t = Copy t ↔ t = (-3, -2, -1) ∨ t = (3, 2, 1))) ∧
     (∀ t ∈ eight,
        (opP '' Copy t ≠ Copy t ∧ opP '' (opP '' Copy t) ≠ Copy t ∧
         opP '' (opP '' (opP '' Copy t)) = Copy t) ↔
        t ∈ [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-1, 0, 0), (-1, -1, 0), (-1, -1, -1)]) ∧
     (∀ t ∈ eight, (∀ v ∈ Copy t, pairD v α7 = 0 ∧ pairD v α8 = 0) ↔
        t = (-3, -2, -1) ∨ t = (3, 2, 1))) ∧
    ((opP '' Copy (1, 0, 0) = Copy (1, 1, 0) ∧
      opP '' Copy (1, 1, 0) = Copy (1, 1, 1) ∧
      opP '' Copy (1, 1, 1) = Copy (1, 0, 0) ∧
      (∀ v ∈ Copy (-3, -2, -1), opP v = v)) ∧
     (opP '' Copy (-1, 0, 0) = Copy (-1, -1, 0) ∧
      opP '' Copy (-1, -1, 0) = Copy (-1, -1, -1) ∧
      opP '' Copy (-1, -1, -1) = Copy (-1, 0, 0) ∧
      (∀ v ∈ Copy (3, 2, 1), opP v = v)) ∧
     (∀ v : Fin 8 → ℤ, d5 (opP v) = d5 v ∧
        colourOf (opP v) = colourOf v ∧ weakOf (opP v) = weakOf v ∧
        hyperOf (opP v) = hyperOf v ∧ chargeOf (opP v) = chargeOf v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨P_eq_s7_s8, P_eq_Q8_and_P24_pow8.2.2, P_eq_Q8_and_P24_pow8.2.1,
      P_eq_Q8_and_P24_pow8.1, P_mulVec_eq_turn7, P_order_three.1, P_order_three.2.1,
      P_order_three.2.2⟩
  · refine ⟨eight_copies_exact.1, eight_copies_exact.2.1, eight_copies_exact.2.2.1,
      eight_copies_exact.2.2.2.1, eight_copies_chirality_split.1,
      eight_copies_chirality_split.2.2.2.1, eight_copies_chirality_split.2.2.2.2⟩
  · refine ⟨fun t ht => copy_fixed_iff ht, fun t ht => copy_three_cycle_iff ht,
      fun t ht => P_fixed_copies_orth_78 ht⟩
  · refine ⟨P_orbit_plus_chirality, P_orbit_minus_chirality, fun v =>
      ⟨P_preserves_d5 v, P_preserves_labels v⟩⟩

#print axioms three_families_and_a_fourth

end Physics.Particles.ThreeFamiliesCount
