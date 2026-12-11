import Mathlib
import Physics.Particles.StandardModelBase
import Physics.Particles.ThreeGenerations
import Physics.Particles.WeinbergAngle
import Physics.Particles.StrongCP

/-!
# Affine `E_9` `Z_5` / `Z_6` Kac Orbifolds, `Z_6 x Z_6` Doublet-Triplet Splitting, `Z_5` Green-Schwarz Axion Universality, `nu^c_4` Instability vs `E_{10}` `alpha_9`, and lattice `w_0 * CP` Nelson-Barr CP Violation

**Records:** CRY-135, CRY-138, CRY-461
**Shows:**
- Exact affine `E_9` `Z_5` (`s = (0,0,0,0,0,1,0,0;1)`) and `Z_6` (`s = (0,0,0,0,0,1,0,0;2)`) Kac orbifold sector partitions of all `240` `E_8` roots (isolating `copy1..3` in `k = 1`, `192` Yukawa triples in `Z_5` `k = 3`, and vectorlike `copy4 ++ (-copy4)` in `Z_6` `k = 3`), plus `E_{10}`'s order-`5` `D_5`-fixing `A_4`.
- Exact `Z_6 x Z_6` Doublet-Triplet Splitting via `W = (1, 1, 1, 1, 3) mod 6`: `(0, 0)` keeps exact `8` SM gauge roots (`0` `X, Y` leptoquarks, `0` non-SM `slab5`), `k_1 = 1` keeps exact `48` chiral `copy1..3` roots across `k_2`, `k_1 = 3` pairs `copy4 ++ (-copy4)`, and `(4, 0)` holds exact `n_H = 2` (`1 H_u + 1 H_d =.
- Dark matter census: exact `Z_6` (`A_{A2} = 8 != 6`) vs `Z_5` (`A_3 = A_2 = A_1 = A_X / k_X = A_{A2} = 6`, `E/N = 8/3`) Green-Schwarz universality; exact `E_8` `nu^c_4` decay no-go (`9` two-body and `60` three-body `ℤ^8` root-sum channels unforbidden by any Cartan `U(1)` or `Z_N` Kac orbifold); and `E_{10}` `alpha_9`.
- Antimatter and Strong CP: universal `3 x 3` complex skew-symmetric `Tr([A Aᴴ, B Bᴴ]^3) = 0` (`J_CP = 0`) no-go; exact `W(A_2^{(7,8)})` longest-element `w_0 = s_6 ∘ s_7 ∘ s_6` signed permutation `P_w0` conjugation on both `1`-step and `2`-step `E_8` Yukawa matrices; universal `w_0 * CP` lattice Nelson-Barr `(det (Y_u *.
**Does not show:**
- Dynamical vacuum selection of the `Z_5` / `Z_{30}` VEV amplitudes or scales, relic-density computations, or comparisons with experimental numbers.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/Particles/KKProtonStabilitySpin8PeriodicityAndBianchi, Physics/Particles/Z5Z6OrbifoldAndNelsonBarrCP, Reached/Why3Plus1HuygensProtonBaryogenesisAndDarkMatter] is a top-down.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/SpaceTime/E11E12ShiftAndDynamicalOrbifoldLeptogenesis, Physics/Particles/Z5Z6OrbifoldAndNelsonBarrCP, Reached/Why3Plus1HuygensProtonBaryogenesisAndDarkMatter] is a top-down.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP

open Matrix BigOperators
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair Physics.Billiard.WebMotion
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.Stack.RecurrenceAndLadder
open Physics.SpaceTime.Core
open Physics.Particles.StandardModelBase
open Physics.Particles.ThreeGenerations
open Physics.Particles.WeinbergAngle
open Physics.Particles.StrongCP

/-! ## §1 Affine `E_9` `Z_5` / `Z_6` Kac Orbifolds, `E_{10}` `wA4`, and `Z_6 x Z_6` Doublet-Triplet Splitting -/

/-- Canonical `Z_5` Kac grading `r 5 % 5` on `E_8` vectors (from `s = (0,0,0,0,0,1,0,0; 1)`). -/
def z5Grade (r : Fin 8 → ℤ) : ℤ := r 5 % 5

/-- Canonical `Z_6` Kac grading `r 5 % 6` on `E_8` vectors (from `s = (0,0,0,0,0,1,0,0; 2)`). -/
def z6Grade (r : Fin 8 → ℤ) : ℤ := r 5 % 6

/-- Primitive `E_9` Kac vector `s = (0,0,0,0,0,1,0,0; 1)` of order `5`. -/
def kacS5 : Fin 9 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 1]

/-- Primitive `E_9` Kac vector `s = (0,0,0,0,0,1,0,0; 2)` of order `6`. -/
def kacS6 : Fin 9 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 2]

/-- The `36` color-triplet roots inside `tens60`. -/
def coltrip36 : List (Fin 8 → ℤ) :=
  tens60.filter fun r => decide (EdgeAxes.c1 r ≠ 0 ∨ EdgeAxes.c2 r ≠ 0)

/-- The `18` color-triplet roots with `r 5 = 2`. -/
def coltripPos18 : List (Fin 8 → ℤ) :=
  coltrip36.filter fun r => decide (r 5 = 2)

/-- The `18` color-triplet roots with `r 5 = -2`. -/
def coltripNeg18 : List (Fin 8 → ℤ) :=
  coltrip36.filter fun r => decide (r 5 = -2)

/-- The `6` roots of `A_2^{(7,8)}` inside `a3Roots12` (`r 5 = 0`). -/
def a2_78_Roots6 : List (Fin 8 → ℤ) :=
  a3Roots12.filter fun r => decide (r 5 = 0)

/-- The `3` roots of `A_3^{fam}(+4)` (`r 5 = 4`). -/
def a3FamPos4Roots3 : List (Fin 8 → ℤ) :=
  a3Roots12.filter fun r => decide (r 5 = 4)

/-- The `3` roots of `A_3^{fam}(-4)` (`r 5 = -4`). -/
def a3FamNeg4Roots3 : List (Fin 8 → ℤ) :=
  a3Roots12.filter fun r => decide (r 5 = -4)

/-- The `12` `higgs24_TG` roots with `r 5 = 2`. -/
def higgs24Pos : List (Fin 8 → ℤ) :=
  higgs24_TG.filter fun r => decide (r 5 = 2)

/-- The `12` `higgs24_TG` roots with `r 5 = -2`. -/
def higgs24Neg : List (Fin 8 → ℤ) :=
  higgs24_TG.filter fun r => decide (r 5 = -2)

/-- The `12` `X, Y` leptoquark roots inside `d5RootsList` (`|6Y| = 5`). -/
def d5Leptoquark12 : List (Fin 8 → ℤ) :=
  d5RootsList.filter fun r => decide (EdgeAxes.sixY r = 5 ∨ EdgeAxes.sixY r = -5)

/-- The `20` non-SM `slab5` roots inside `d5RootsList` (`|6Y| ∈ {1, 4, 6}`). -/
def d5Slab5_20 : List (Fin 8 → ℤ) :=
  d5RootsList.filter fun r =>
    decide (EdgeAxes.sixY r = 1 ∨ EdgeAxes.sixY r = -1 ∨
      EdgeAxes.sixY r = 4 ∨ EdgeAxes.sixY r = -4 ∨
      EdgeAxes.sixY r = 6 ∨ EdgeAxes.sixY r = -6)

/-- The `8` Standard Model gauge roots (`6` `SU(3)_c` gluons + `2` `SU(2)_L` `W^{+-}`). -/
def smGauge8 : List (Fin 8 → ℤ) := d5GluonRoots6 ++ d5WRoots2

/-- Sector `k` of `e8Roots` under `z5Grade`. -/
def z5Sector (k : ℤ) : List (Fin 8 → ℤ) :=
  e8Roots.filter fun r => decide (z5Grade r = k)

/-- Sector `k` of `e8Roots` under `z6Grade`. -/
def z6Sector (k : ℤ) : List (Fin 8 → ℤ) :=
  e8Roots.filter fun r => decide (z6Grade r = k)

/-- All valid `E_8` Yukawa root triples `(r1, r2, h)` with `r1, r2 ∈ copyList3`, `h ∈ higgs24Neg`,
and `r1 + r2 + h = 0`. -/
def z5YukawaTriples : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  copyList3.flatMap fun r1 =>
    copyList3.filterMap fun r2 =>
      if (-r1 - r2) ∈ higgs24Neg then some (r1, r2, -r1 - r2) else none

private def higgs24NegKeys : List ℤ := higgs24Neg.map rootKey32

private def z5YukawaTriplesFast : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  copyList3.flatMap fun r1 =>
    copyList3.filterMap fun r2 =>
      if rootKey32 (-r1 - r2) ∈ higgs24NegKeys then some (r1, r2, -r1 - r2) else none

private lemma filterMap_congr_mem {α β : Type*} (L : List α) (f g : α → Option β)
    (hfg : ∀ x ∈ L, f x = g x) : L.filterMap f = L.filterMap g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, hfg x (by simp)]
    rw [ih fun y hy => hfg y (by simp [hy])]

private lemma flatMap_congr_mem {α β : Type*} (L : List α) (f g : α → List β)
    (hfg : ∀ x ∈ L, f x = g x) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, hfg x (by simp)]
    rw [ih fun y hy => hfg y (by simp [hy])]

private lemma higgs24Neg_bounds : ∀ h ∈ higgs24Neg, ∀ i : Fin 8, -16 ≤ h i ∧ h i < 16 := by
  decide +kernel

private lemma mem_higgs24Neg_iff_key {v : Fin 8 → ℤ} (hv : ∀ i : Fin 8, -16 ≤ v i ∧ v i < 16) :
    v ∈ higgs24Neg ↔ rootKey32 v ∈ higgs24NegKeys := by
  constructor
  · intro h; exact List.mem_map.2 ⟨v, h, rfl⟩
  · intro h
    rcases List.mem_map.1 h with ⟨r, hr, hkr⟩
    have hrb := higgs24Neg_bounds r hr
    rw [← rootKey32_inj hrb hv hkr]
    exact hr

private lemma copyList3_bounds : ∀ r ∈ copyList3, ∀ i : Fin 8, -6 ≤ r i ∧ r i ≤ 6 := by
  decide +kernel

private lemma z5YukawaTriplesFast_eq : z5YukawaTriplesFast = z5YukawaTriples := by
  unfold z5YukawaTriplesFast z5YukawaTriples
  refine flatMap_congr_mem copyList3 _ _ fun r1 hr1 => ?_
  have hb1 := copyList3_bounds r1 hr1
  refine filterMap_congr_mem copyList3 _ _ fun r2 hr2 => ?_
  have hb2 := copyList3_bounds r2 hr2
  have hbd : ∀ i : Fin 8, -16 ≤ (-r1 - r2) i ∧ (-r1 - r2) i < 16 := fun i => by
    have h1 := hb1 i; have h2 := hb2 i; simp only [Pi.sub_apply, Pi.neg_apply]; omega
  simp only [mem_higgs24Neg_iff_key hbd]

private def allBounded16 (L : List (Fin 8 → ℤ)) : Bool :=
  L.all fun r => (List.finRange 8).all fun i => decide (-16 ≤ r i ∧ r i < 16)

private lemma allBounded16_spec {L : List (Fin 8 → ℤ)} (h : allBounded16 L = true) :
    ∀ r ∈ L, ∀ i : Fin 8, -16 ≤ r i ∧ r i < 16 := by
  intro r hr i
  have h1 := (List.all_eq_true.mp h) r hr
  exact of_decide_eq_true ((List.all_eq_true.mp h1) i (List.mem_finRange i))

private lemma perm_by_keys {A B : List (Fin 8 → ℤ)}
    (hndA : A.Nodup)
    (hbA : allBounded16 A = true)
    (hbB : allBounded16 B = true)
    (hndBk : (B.map rootKey32).Nodup)
    (hAB : (A.map rootKey32).all (fun k => decide (k ∈ B.map rootKey32)) = true)
    (hBA : (B.map rootKey32).all (fun k => decide (k ∈ A.map rootKey32)) = true) :
    List.Perm A B := by
  have hAnd := allBounded16_spec hbA
  have hBnd := allBounded16_spec hbB
  have hndB : B.Nodup := List.Nodup.of_map rootKey32 hndBk
  refine (List.perm_ext_iff_of_nodup hndA hndB).2 fun r => ⟨fun hr => ?_, fun hr => ?_⟩
  · have hk : rootKey32 r ∈ B.map rootKey32 :=
      of_decide_eq_true ((List.all_eq_true.mp hAB) _ (List.mem_map.2 ⟨r, hr, rfl⟩))
    rcases List.mem_map.1 hk with ⟨b, hb, hkb⟩
    rwa [← rootKey32_inj (hBnd b hb) (hAnd r hr) hkb]
  · have hk : rootKey32 r ∈ A.map rootKey32 :=
      of_decide_eq_true ((List.all_eq_true.mp hBA) _ (List.mem_map.2 ⟨r, hr, rfl⟩))
    rcases List.mem_map.1 hk with ⟨a, ha, hka⟩
    rwa [← rootKey32_inj (hAnd a ha) (hBnd r hr) hka]

private lemma kac_E9_chk :
    Ten.C9 *ᵥ Ten.delta9 = 0 ∧
    (∑ i : Fin 9, Ten.delta9 i * kacS5 i) = 5 ∧
    (∑ i : Fin 9, Ten.delta9 i * kacS6 i) = 6 := by
  decide +kernel

private lemma subalgebra_counts_chk :
    coltrip36.length = 36 ∧ coltripPos18.length = 18 ∧ coltripNeg18.length = 18 ∧
    a2_78_Roots6.length = 6 ∧ a3FamPos4Roots3.length = 3 ∧ a3FamNeg4Roots3.length = 3 ∧
    higgs24Pos.length = 12 ∧ higgs24Neg.length = 12 ∧
    d5Leptoquark12.length = 12 ∧ d5Slab5_20.length = 20 ∧ smGauge8.length = 8 := by
  decide +kernel

private lemma d5_rhs_perm_lemma :
    List.Perm d5RootsList (smGauge8 ++ d5Leptoquark12 ++ d5Slab5_20) := by
  refine perm_by_keys ((cert8.nodup_rootList).filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma z5_sectors_len_chk :
    (z5Sector 0).length = 46 ∧ (z5Sector 1).length = 51 ∧ (z5Sector 2).length = 46 ∧
    (z5Sector 3).length = 46 ∧ (z5Sector 4).length = 51 ∧
    z5YukawaTriplesFast.length = 192 := by
  decide +kernel

private lemma z5_sector0_perm : List.Perm (z5Sector 0) (d5RootsList ++ a2_78_Roots6) :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma z5_sector1_perm : List.Perm (z5Sector 1) (copyList3 ++ a3FamNeg4Roots3) :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma z5_sector2_perm : List.Perm (z5Sector 2) (EdgeAxes.copy4 ++ higgs24Pos ++ coltripPos18) :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma z5_sector3_perm :
    List.Perm (z5Sector 3) (EdgeAxes.copy4.map Neg.neg ++ higgs24Neg ++ coltripNeg18) :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma z5_sector4_perm : List.Perm (z5Sector 4) (copyList3.map Neg.neg ++ a3FamPos4Roots3) :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def allBounded15 (L : List (Fin 8 → ℤ)) : Bool :=
  L.all fun r => (List.finRange 8).all fun i => decide (-15 ≤ r i ∧ r i ≤ 15)

private lemma allBounded15_spec {L : List (Fin 8 → ℤ)} (h : allBounded15 L = true) :
    ∀ r ∈ L, ∀ i : Fin 8, -15 ≤ r i ∧ r i ≤ 15 := by
  intro r hr i
  have h1 := (List.all_eq_true.mp h) r hr
  exact of_decide_eq_true ((List.all_eq_true.mp h1) i (List.mem_finRange i))

private lemma z5_sector1_neg_mem_sector4 : ∀ r ∈ z5Sector 1, -r ∈ z5Sector 4 := by
  have h15 : allBounded15 (z5Sector 1) = true := by decide +kernel
  have hb4 : allBounded16 (z5Sector 4) = true := by decide +kernel
  have hkeys : (z5Sector 1).all (fun r => decide (rootKey32 (-r) ∈ (z5Sector 4).map rootKey32)) = true := by
    decide +kernel
  have hBnd1 := allBounded15_spec h15
  have hBnd4 := allBounded16_spec hb4
  intro r hr
  have hbd_neg : ∀ i : Fin 8, -16 ≤ (-r) i ∧ (-r) i < 16 := fun i => by
    have hi := hBnd1 r hr i
    simp only [Pi.neg_apply]
    omega
  have hk : rootKey32 (-r) ∈ (z5Sector 4).map rootKey32 :=
    of_decide_eq_true ((List.all_eq_true.mp hkeys) r hr)
  rcases List.mem_map.1 hk with ⟨b, hb, hkb⟩
  rwa [← rootKey32_inj (hBnd4 b hb) hbd_neg hkb]

private lemma z6_sectors_len_chk :
    (z6Sector 0).length = 46 ∧ (z6Sector 1).length = 48 ∧ (z6Sector 2).length = 33 ∧
    (z6Sector 3).length = 32 ∧ (z6Sector 4).length = 33 ∧ (z6Sector 5).length = 48 := by
  decide +kernel

private lemma z6_sector0_perm : List.Perm (z6Sector 0) (d5RootsList ++ a2_78_Roots6) :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma z6_sector1_perm : List.Perm (z6Sector 1) copyList3 :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma z6_sector3_perm : List.Perm (z6Sector 3) (EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma z6_sector4_perm : List.Perm (z6Sector 4) (higgs24Neg ++ coltripNeg18 ++ a3FamPos4Roots3) :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma z6_sector5_perm : List.Perm (z6Sector 5) (copyList3.map Neg.neg) :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma copyList3_coord5_chk : ∀ r ∈ copyList3, r 5 = 1 := by decide +kernel
private lemma copy4_coord5_chk : ∀ r ∈ EdgeAxes.copy4, r 5 = -3 := by decide +kernel
private lemma copyList4_coord5_chk : ∀ r ∈ copyList4, r 5 = 1 ∨ r 5 = -3 := by decide +kernel

/-- Affine `E_9` `Z_5` (`s = (0,0,0,0,0,1,0,0;1)`) and `Z_6` (`s = (0,0,0,0,0,1,0,0;2)`)
Kac orbifold classification across all `240` `E_8` roots. -/
theorem affine_E9_Z5_Z6_kac_orbifold_classification :
    (Ten.C9 *ᵥ Ten.delta9 = 0 ∧
      (∑ i : Fin 9, Ten.delta9 i * kacS5 i) = 5 ∧
      (∑ i : Fin 9, Ten.delta9 i * kacS6 i) = 6 ∧
      (∀ r : Fin 8 → ℤ, (∑ i : Fin 8, kacS5 i.castSucc * r i) % 5 = z5Grade r) ∧
      (∀ r : Fin 8 → ℤ, (∑ i : Fin 8, kacS6 i.castSucc * r i) % 6 = z6Grade r)) ∧
    ((z5Sector 0).length = 46 ∧ (z5Sector 1).length = 51 ∧ (z5Sector 2).length = 46 ∧
      (z5Sector 3).length = 46 ∧ (z5Sector 4).length = 51 ∧
      List.Perm (z5Sector 0) (d5RootsList ++ a2_78_Roots6) ∧
      List.Perm (z5Sector 1) (copyList3 ++ a3FamNeg4Roots3) ∧
      (∀ r ∈ z5Sector 1, r ∉ EdgeAxes.copy4 ∧ r ∉ copyList4.map Neg.neg) ∧
      List.Perm (z5Sector 2) (EdgeAxes.copy4 ++ higgs24Pos ++ coltripPos18) ∧
      List.Perm (z5Sector 3) (EdgeAxes.copy4.map Neg.neg ++ higgs24Neg ++ coltripNeg18) ∧
      List.Perm (z5Sector 4) (copyList3.map Neg.neg ++ a3FamPos4Roots3) ∧
      (∀ r ∈ z5Sector 1, -r ∈ z5Sector 4) ∧
      z5YukawaTriples.length = 192 ∧
      (∀ t ∈ z5YukawaTriples,
        t.1 ∈ copyList3 ∧ t.2.1 ∈ copyList3 ∧ t.2.2 ∈ higgs24Neg ∧
        t.1 + t.2.1 + t.2.2 = 0)) ∧
    ((z6Sector 0).length = 46 ∧ (z6Sector 1).length = 48 ∧ (z6Sector 2).length = 33 ∧
      (z6Sector 3).length = 32 ∧ (z6Sector 4).length = 33 ∧ (z6Sector 5).length = 48 ∧
      List.Perm (z6Sector 0) (d5RootsList ++ a2_78_Roots6) ∧
      List.Perm (z6Sector 1) copyList3 ∧
      List.Perm (z6Sector 3) (EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) ∧
      List.Perm (z6Sector 4) (higgs24Neg ++ coltripNeg18 ++ a3FamPos4Roots3) ∧
      List.Perm (z6Sector 5) (copyList3.map Neg.neg)) := by
  rcases kac_E9_chk with ⟨hc9, hs5, hs6⟩
  have hgr5 : ∀ r : Fin 8 → ℤ, (∑ i : Fin 8, kacS5 i.castSucc * r i) % 5 = z5Grade r := by
    intro r; simp [kacS5, z5Grade, Fin.sum_univ_eight]
  have hgr6 : ∀ r : Fin 8 → ℤ, (∑ i : Fin 8, kacS6 i.castSucc * r i) % 6 = z6Grade r := by
    intro r; simp [kacS6, z6Grade, Fin.sum_univ_eight]
  rcases z5_sectors_len_chk with ⟨h50, h51, h52, h53, h54, hyuk⟩
  rcases z6_sectors_len_chk with ⟨h60, h61, h62, h63, h64, h65⟩
  have hno51 : ∀ r ∈ z5Sector 1, r ∉ EdgeAxes.copy4 ∧ r ∉ copyList4.map Neg.neg := by
    intro r hr
    unfold z5Sector at hr
    have hr5 : r 5 % 5 = 1 := of_decide_eq_true (List.mem_filter.mp hr).2
    refine ⟨fun hc4 => ?_, fun hnc4 => ?_⟩
    · have h4 := copy4_coord5_chk r hc4
      omega
    · rcases List.mem_map.mp hnc4 with ⟨x, hx, hneg⟩
      have hx5 := copyList4_coord5_chk x hx
      have h5 : r 5 = -x 5 := by rw [← hneg]; simp
      rcases hx5 with h | h <;> omega
  have hyuk_len : z5YukawaTriples.length = 192 := by
    rw [← z5YukawaTriplesFast_eq]; exact hyuk
  have hyuk_mem : ∀ t ∈ z5YukawaTriples,
      t.1 ∈ copyList3 ∧ t.2.1 ∈ copyList3 ∧ t.2.2 ∈ higgs24Neg ∧
      t.1 + t.2.1 + t.2.2 = 0 := by
    intro t ht
    unfold z5YukawaTriples at ht
    rcases List.mem_flatMap.mp ht with ⟨r1, hr1, ht1⟩
    rcases List.mem_filterMap.mp ht1 with ⟨r2, hr2, ht2⟩
    split_ifs at ht2 with hm
    injection ht2 with heq
    subst heq
    refine ⟨hr1, hr2, hm, ?_⟩
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]; ring
  refine ⟨⟨hc9, hs5, hs6, hgr5, hgr6⟩,
    ⟨h50, h51, h52, h53, h54,
     z5_sector0_perm, z5_sector1_perm, hno51,
     z5_sector2_perm, z5_sector3_perm, z5_sector4_perm,
     z5_sector1_neg_mem_sector4, hyuk_len, hyuk_mem⟩,
    ⟨h60, h61, h62, h63, h64, h65,
     z6_sector0_perm, z6_sector1_perm, z6_sector3_perm, z6_sector4_perm, z6_sector5_perm⟩⟩

/-- `E_{10}`'s `D_5`-orthogonal `A_4` Coxeter element `sE 10 6 ∘ sE 10 7 ∘ sE 10 8 ∘ sE 10 9`. -/
def wA4 : (Fin 10 → ℤ) → (Fin 10 → ℤ) :=
  sE 10 6 ∘ sE 10 7 ∘ sE 10 8 ∘ sE 10 9

/-- Explicit `10 x 10` integer matrix of `wA4`. -/
def wA4_mat : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => wA4 (eVec 10 j) i

private lemma wA4_eq_mulVec (v : Fin 10 → ℤ) : wA4 v = wA4_mat *ᵥ v := by
  have hw_lin : ∀ (x y : Fin 10 → ℤ) (c : ℤ), wA4 (x + c • y) = wA4 x + c • wA4 y := by
    intro x y c
    simp only [wA4, Function.comp_apply, sE_linear, sE_smul]
  have hw_zero : wA4 0 = 0 := by
    have hs0 : ∀ k : Fin 10, sE 10 k 0 = 0 := fun k => by ext i; simp [sE, pairE]
    simp only [wA4, Function.comp_apply, hs0]
  have hv : v = ∑ j : Fin 10, v j • eVec 10 j := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eVec, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i
      (fun j _ hj => by simp [Ne.symm hj])
      (fun hi => (hi (Finset.mem_univ i)).elim)]
    simp
  have hsum : ∀ (S : Finset (Fin 10)) (f : Fin 10 → ℤ),
      wA4 (∑ j ∈ S, f j • eVec 10 j) = ∑ j ∈ S, f j • wA4 (eVec 10 j) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp [hw_zero]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (f j • eVec 10 j),
        hw_lin, ih, add_comm]
  conv_lhs => rw [hv]
  rw [hsum Finset.univ v]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    wA4_mat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma wA4_mat_pow_chk :
    wA4_mat ^ 5 = 1 ∧
    wA4_mat ^ 1 ≠ 1 ∧ wA4_mat ^ 2 ≠ 1 ∧ wA4_mat ^ 3 ≠ 1 ∧ wA4_mat ^ 4 ≠ 1 ∧
    (∀ d ∈ d5RootsList, wA4 (embed10 d) = embed10 d) ∧
    (∀ r ∈ EdgeAxes.copy1, ∃ r2 ∈ EdgeAxes.copy2, wA4 (embed10 r) = embed10 r2) ∧
    (∀ r ∈ EdgeAxes.copy1, ∃ r3 ∈ EdgeAxes.copy3, wA4 (wA4 (embed10 r)) = embed10 r3) := by
  decide +kernel

private lemma wA4_preserves_coord5 (v : Fin 10 → ℤ) : (wA4 v) 5 = v 5 := by
  have hs_ne5 : ∀ (k : Fin 10) (hk : k ≠ 5) (u : Fin 10 → ℤ), (sE 10 k u) 5 = u 5 := by
    intro k hk u
    simp only [sE, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eVec, Pi.single_apply]
    have hne : (5 : Fin 10) ≠ k := Ne.symm hk
    simp [hne]
  simp only [wA4, Function.comp_apply]
  rw [hs_ne5 6 (by decide), hs_ne5 7 (by decide), hs_ne5 8 (by decide), hs_ne5 9 (by decide)]

private lemma wA4_iter_coord5 (m : ℕ) (v : Fin 10 → ℤ) : (wA4^[m] v) 5 = v 5 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', wA4_preserves_coord5, ih]

/-- `E_{10}`'s `D_5`-orthogonal `A_4` Coxeter element `wA4` has exact order `5`, fixes all `40`
`D_5` roots pointwise, preserves `pairE 10`, cycles `copy1 -> copy2 -> copy3`, and keeps
`copy1..3` and `copy4` in strictly disjoint `5`-orbits. -/
theorem E10_wA4_order_five_and_disjoint_orbits :
    (∀ v : Fin 10 → ℤ, wA4^[5] v = v) ∧
    (wA4_mat ^ 5 = 1 ∧ wA4_mat ^ 1 ≠ 1 ∧ wA4_mat ^ 2 ≠ 1 ∧ wA4_mat ^ 3 ≠ 1 ∧ wA4_mat ^ 4 ≠ 1) ∧
    (∀ u v : Fin 10 → ℤ, pairE 10 (wA4 u) (wA4 v) = pairE 10 u v) ∧
    (∀ d ∈ d5RootsList, wA4 (embed10 d) = embed10 d) ∧
    (∀ r ∈ EdgeAxes.copy1, ∃ r2 ∈ EdgeAxes.copy2, wA4 (embed10 r) = embed10 r2) ∧
    (∀ r ∈ EdgeAxes.copy1, ∃ r3 ∈ EdgeAxes.copy3, wA4^[2] (embed10 r) = embed10 r3) ∧
    (∀ r ∈ copyList3, ∀ r4 ∈ EdgeAxes.copy4, ∀ k m : ℕ,
      wA4^[k] (embed10 r) ≠ wA4^[m] (embed10 r4)) := by
  rcases wA4_mat_pow_chk with ⟨hp5, hp1, hp2, hp3, hp4, hd5, hc12, hc13⟩
  have hiter : ∀ (m : ℕ) (v : Fin 10 → ℤ), wA4^[m] v = (wA4_mat ^ m) *ᵥ v := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [Function.iterate_succ_apply', wA4_eq_mulVec, ih, Matrix.mulVec_mulVec, pow_succ']
  refine ⟨fun v => by rw [hiter 5 v, hp5, Matrix.one_mulVec],
    ⟨hp5, hp1, hp2, hp3, hp4⟩,
    fun u v => by
      simp only [wA4, Function.comp_apply, sE_preserves_pairE],
    hd5, hc12, fun r hr => hc13 r hr, ?_⟩
  intro r hr r4 hr4 k m heq
  have h5 := congrFun heq 5
  rw [wA4_iter_coord5, wA4_iter_coord5] at h5
  have he1 : (embed10 r) 5 = 1 := by
    simpa [embed10] using copyList3_coord5_chk r hr
  have he4 : (embed10 r4) 5 = -3 := by
    simpa [embed10] using copy4_coord5_chk r4 hr4
  omega

/-- Second `Z_6` Wilson-line grading `W(r) = (r 3 + r 4 + r 5 + r 6 + 3 * r 7) % 6`. -/
def wDTGrade (r : Fin 8 → ℤ) : ℤ := (r 3 + r 4 + r 5 + r 6 + 3 * r 7) % 6

/-- Integral dual coweight generating `W`: `E8lit *ᵥ wDTDual = ![0, 0, 0, 1, 1, 1, 1, 3]`. -/
def wDTDual : Fin 8 → ℤ := ![34, 51, 68, 102, 84, 65, 45, 24]

/-- Sector `(k1, k2)` of `e8Roots` under the `Z_6 x Z_6` orbifold `(z6Grade, wDTGrade)`. -/
def z6x6Sector (k1 k2 : ℤ) : List (Fin 8 → ℤ) :=
  e8Roots.filter fun r => decide (z6Grade r = k1 ∧ wDTGrade r = k2)

/-- Surviving `H_u^0` root in `(k1 = 4, k2 = 0)` (`twoT3 = -1, sixY = 3`, triple `(-2, -2, -1)`). -/
def huDT : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -2, -1]

/-- Surviving `H_d^0` root in `(k1 = 4, k2 = 0)` (`twoT3 = +1, sixY = -3`, triple `(-2, -1, -1)`). -/
def hdDT : Fin 8 → ℤ := ![-1, -1, -2, -3, -3, -2, -1, -1]

private lemma wDTDual_chk : E8lit *ᵥ wDTDual = ![0, 0, 0, 1, 1, 1, 1, 3] := by
  decide +kernel

private lemma z6x6_00_perm : List.Perm (z6x6Sector 0 0) smGauge8 :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma not_mem_00_of_all {L : List (Fin 8 → ℤ)}
    (h : L.all (fun r => decide (z6Grade r ≠ 0 ∨ wDTGrade r ≠ 0)) = true) :
    ∀ r ∈ L, r ∉ z6x6Sector 0 0 := by
  intro r hr hm
  have hg := of_decide_eq_true (List.mem_filter.1 hm).2
  have hc := of_decide_eq_true ((List.all_eq_true.1 h) r hr)
  rcases hc with h1 | h2 <;> [exact h1 hg.1; exact h2 hg.2]

private lemma lq12_not_00_bool :
    d5Leptoquark12.all (fun r => decide (z6Grade r ≠ 0 ∨ wDTGrade r ≠ 0)) = true := by
  decide +kernel

private lemma slab5_not_00_bool :
    d5Slab5_20.all (fun r => decide (z6Grade r ≠ 0 ∨ wDTGrade r ≠ 0)) = true := by
  decide +kernel

private lemma a3_not_00_bool :
    a3Roots12.all (fun r => decide (z6Grade r ≠ 0 ∨ wDTGrade r ≠ 0)) = true := by
  decide +kernel

private lemma z6x6_lengths_chk :
    (z6x6Sector 0 0).length = 8 ∧
    ((List.finRange 6).map fun k2 => (z6x6Sector 1 (k2.val : ℤ)).length).sum = 48 ∧
    ((List.finRange 6).map fun k2 => (z6x6Sector 3 (k2.val : ℤ)).length).sum = 32 ∧
    (z6x6Sector 4 0).length = 5 := by
  decide +kernel

private lemma z6x6_40_higgs_cnt :
    ((z6x6Sector 4 0).filter fun r => decide (r ∈ higgs24_TG)).length = 4 := by
  decide +kernel

private lemma z6x6_40_hu_cnt :
    ((z6x6Sector 4 0).filter fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = 3)).length = 2 := by
  decide +kernel

private lemma z6x6_40_hd_cnt :
    ((z6x6Sector 4 0).filter fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = -3)).length = 2 := by
  decide +kernel

private lemma z6x6_40_coltrip_cnt :
    ((z6x6Sector 4 0).filter fun r => decide (r ∈ coltrip36)).length = 0 := by
  decide +kernel

private lemma z6x6_40_nc4_cnt :
    ((z6x6Sector 4 0).filter fun r => decide (-r ∈ EdgeAxes.copy4)).length = 0 := by
  decide +kernel

private lemma huDT_hdDT_mem_charges_chk :
    huDT ∈ z6x6Sector 4 0 ∧ hdDT ∈ z6x6Sector 4 0 ∧
    EdgeAxes.twoT3 huDT = -1 ∧ EdgeAxes.sixY huDT = 3 ∧
    EdgeAxes.twoT3 hdDT = 1 ∧ EdgeAxes.sixY hdDT = -3 ∧
    hdDT ≠ -huDT ∧
    (hdDT 5, hdDT 6, hdDT 7) ≠ (huDT 5, huDT 6, huDT 7) := by
  decide +kernel

private lemma huDT_yukawa_chk :
    yukawa3 huDT 8 5 = !![0, 0, 0; 0, 0, -1; 0, 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide +kernel

private lemma hdDT_yukawa_chk :
    yukawa3 hdDT 11 7 = !![0, 0, -1; 0, 0, 0; 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide +kernel

/-- Exact `Z_6 x Z_6` Doublet-Triplet Splitting witness (`W = (1, 1, 1, 1, 3) mod 6`). -/
theorem Z6xZ6_doublet_triplet_splitting_and_ckm_misalignment :
    (∀ r : Fin 8 → ℤ, pair8 wDTDual r % 6 = wDTGrade r) ∧
    (coltrip36.length = 36 ∧ d5Leptoquark12.length = 12 ∧ d5Slab5_20.length = 20 ∧
      smGauge8.length = 8 ∧
      List.Perm d5RootsList (smGauge8 ++ d5Leptoquark12 ++ d5Slab5_20)) ∧
    ((z6x6Sector 0 0).length = 8 ∧
      List.Perm (z6x6Sector 0 0) smGauge8 ∧
      (∀ r ∈ d5Leptoquark12, r ∉ z6x6Sector 0 0) ∧
      (∀ r ∈ d5Slab5_20, r ∉ z6x6Sector 0 0) ∧
      (∀ r ∈ a3Roots12, r ∉ z6x6Sector 0 0)) ∧
    ((z6Sector 1).length = 48 ∧ List.Perm (z6Sector 1) copyList3 ∧
      ((List.finRange 6).map fun k2 => (z6x6Sector 1 (k2.val : ℤ)).length).sum = 48 ∧
      (z6Sector 3).length = 32 ∧ List.Perm (z6Sector 3) (EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) ∧
      ((List.finRange 6).map fun k2 => (z6x6Sector 3 (k2.val : ℤ)).length).sum = 32) ∧
    ((z6x6Sector 4 0).length = 5 ∧
      ((z6x6Sector 4 0).filter fun r => decide (r ∈ higgs24_TG)).length = 4 ∧
      ((z6x6Sector 4 0).filter fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = 3)).length = 2 ∧
      ((z6x6Sector 4 0).filter fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = -3)).length = 2 ∧
      ((z6x6Sector 4 0).filter fun r => decide (r ∈ coltrip36)).length = 0 ∧
      ((z6x6Sector 4 0).filter fun r => decide (-r ∈ EdgeAxes.copy4)).length = 0) ∧
    (huDT ∈ z6x6Sector 4 0 ∧ hdDT ∈ z6x6Sector 4 0 ∧
      qT3L huDT = -1 / 2 ∧ qY huDT = 1 / 2 ∧
      qT3L hdDT = 1 / 2 ∧ qY hdDT = -1 / 2 ∧
      hdDT ≠ -huDT ∧
      (hdDT 5, hdDT 6, hdDT 7) ≠ (huDT 5, huDT 6, huDT 7) ∧
      yukawa3 huDT 8 5 *ᵥ ![1, 0, 0] = 0 ∧
      yukawa3 hdDT 11 7 *ᵥ ![1, 0, 0] ≠ 0) := by
  have hpair : ∀ r : Fin 8 → ℤ, pair8 wDTDual r % 6 = wDTGrade r := by
    intro r
    unfold pair8 wDTGrade
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, E8lit_symm, wDTDual_chk]
    simp [dotProduct, Fin.sum_univ_eight]
  rcases subalgebra_counts_chk with ⟨hct36, _, _, _, _, _, _, _, hlq12, hsl20, hsm8⟩
  rcases z6_sectors_len_chk with ⟨_, h61, _, h63, _, _⟩
  rcases z6x6_lengths_chk with ⟨h00len, hk1sum, hk3sum, h40len⟩
  rcases huDT_hdDT_mem_charges_chk with ⟨hum, hdm, hut, huy, hdt, hdy, hne_neg, hne_trip⟩
  have hqhu_t : qT3L huDT = -1 / 2 := by rw [qT3L_eq_EdgeAxes, hut]; norm_num
  have hqhu_y : qY huDT = 1 / 2 := by rw [qY_eq_EdgeAxes, huy]; norm_num
  have hqhd_t : qT3L hdDT = 1 / 2 := by rw [qT3L_eq_EdgeAxes, hdt]; norm_num
  have hqhd_y : qY hdDT = -1 / 2 := by rw [qY_eq_EdgeAxes, hdy]; norm_num
  have hnull_u : yukawa3 huDT 8 5 *ᵥ ![1, 0, 0] = 0 := by
    rw [huDT_yukawa_chk]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hnull_d : yukawa3 hdDT 11 7 *ᵥ ![1, 0, 0] ≠ 0 := by
    rw [hdDT_yukawa_chk]
    intro h0
    have h2 := congrFun h0 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
  refine ⟨hpair,
    ⟨hct36, hlq12, hsl20, hsm8, d5_rhs_perm_lemma⟩,
    ⟨h00len, z6x6_00_perm,
     not_mem_00_of_all lq12_not_00_bool,
     not_mem_00_of_all slab5_not_00_bool,
     not_mem_00_of_all a3_not_00_bool⟩,
    ⟨h61, z6_sector1_perm, hk1sum,
     h63, z6_sector3_perm, hk3sum⟩,
    ⟨h40len, z6x6_40_higgs_cnt, z6x6_40_hu_cnt, z6x6_40_hd_cnt, z6x6_40_coltrip_cnt, z6x6_40_nc4_cnt⟩,
    ⟨hum, hdm, hqhu_t, hqhu_y, hqhd_t, hqhd_y, hne_neg, hne_trip, hnull_u, hnull_d⟩⟩


/-! ## §2 Dark Matter Census: `Z_5` GS Axion Universality & `E_8` `nu^c_4` No-Go vs `E_{10}` `alpha_9` -/

/-- Rational `U(1)_X` charge `pairQ hX (intToRat8 r)` (`= fourX r / 4`). -/
def qX (r : Fin 8 → ℤ) : ℚ := pairQ hX (intToRat8 r)

/-- Rational `A_2^{(7,8)}` diagonal generator `(1/2) * node 6` (`k = 1`). -/
def hT3fam : Fin 8 → ℚ := ![0, 0, 0, 0, 0, 0, 1 / 2, 0]

/-- Rational `A_2^{(7,8)}` charge `pairQ hT3fam (intToRat8 r)` (`= pair8 r (Roof.node 6) / 2`). -/
def qT3fam (r : Fin 8 → ℤ) : ℚ := pairQ hT3fam (intToRat8 r)

/-- Mixed `[G]^2 U(1)_{v5}` anomaly coefficient `∑_{r ∈ S} q(r)^2 * pair8 omega6 r`. -/
def v5Anomaly (q : (Fin 8 → ℤ) → ℚ) (S : List (Fin 8 → ℤ)) : ℚ :=
  (S.map fun r => q r ^ 2 * (pair8 omega6 r : ℚ)).sum

private lemma qX_eq_fourX (r : Fin 8 → ℤ) : qX r = (fourX r : ℚ) / 4 :=
  (pairQ_charges_eq r).2.2.2.2.2.1

private lemma e8lit_node6_chk : E8lit *ᵥ Roof.node 6 = ![0, 0, 0, 0, 0, -1, 2, -1] := by
  decide +kernel

private lemma pair8_node6 (r : Fin 8 → ℤ) :
    pair8 r (Roof.node 6) = -r 5 + 2 * r 6 - r 7 := by
  unfold pair8
  rw [e8lit_node6_chk]
  simp [dotProduct, Fin.sum_univ_eight]
  ring

private lemma qT3fam_eq_node6 (r : Fin 8 → ℤ) :
    qT3fam r = (pair8 r (Roof.node 6) : ℚ) / 2 := by
  have hm : E8lit.map (Int.cast : ℤ → ℚ) *ᵥ hT3fam = ![0, 0, 0, 0, 0, -1 / 2, 1, -1 / 2] := by
    ext i; fin_cases i <;>
      (simp [hT3fam, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; try norm_num)
  unfold qT3fam
  rw [pairQ_mulVec_const hT3fam _ hm, pair8_node6 r]
  simp [Fin.sum_univ_eight]
  ring

private lemma list_sum_sq_mul_v5_div (L : List (Fin 8 → ℤ)) (q : (Fin 8 → ℤ) → ℚ)
    (qZ : (Fin 8 → ℤ) → ℤ) (d : ℚ) (hq : ∀ r : Fin 8 → ℤ, q r = (qZ r : ℚ) / d) :
    v5Anomaly q L = (((L.map fun r => qZ r ^ 2 * r 5).sum : ℤ) : ℚ) / d ^ 2 := by
  unfold v5Anomaly
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, hq x, pair8_omega6_eq]
    push_cast; ring

private lemma kac_levels_chk :
    2 * pairQ hT3c hT3c = 1 ∧
    2 * pairQ hT3L hT3L = 1 ∧
    2 * pairQ hY hY = 5 / 3 ∧
    2 * pairQ hX hX = 5 / 2 ∧
    2 * pairQ hT3fam hT3fam = 1 := by
  obtain ⟨m1, _, _, m4, _, m6, m7, _⟩ := E8_mulVec_cartanVecs
  have hk_c : 2 * pairQ hT3c hT3c = 1 := by
    unfold pairQ; rw [m7]; simp [hT3c, dotProduct, Fin.sum_univ_eight]
  have hk_L : 2 * pairQ hT3L hT3L = 1 := by
    unfold pairQ; rw [m1]; simp [hT3L, dotProduct, Fin.sum_univ_eight]
  have hk_Y : 2 * pairQ hY hY = 5 / 3 := by
    unfold pairQ; rw [m4]; simp [hY, hT3R, hBL2, dotProduct, Fin.sum_univ_eight]; norm_num
  have hk_X : 2 * pairQ hX hX = 5 / 2 := by
    unfold pairQ; rw [m6]; simp [hX, dotProduct, Fin.sum_univ_eight]; norm_num
  have hk_fam : 2 * pairQ hT3fam hT3fam = 1 := by
    unfold pairQ
    have hm : E8lit.map (Int.cast : ℤ → ℚ) *ᵥ hT3fam = ![0, 0, 0, 0, 0, -1 / 2, 1, -1 / 2] := by
      ext i; fin_cases i <;>
        (simp [hT3fam, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; try norm_num)
    rw [hm]; simp [hT3fam, dotProduct, Fin.sum_univ_eight]
  exact ⟨hk_c, hk_L, hk_Y, hk_X, hk_fam⟩

private lemma gs_z6_z5_sums_chk :
    ((z6Sector 1).map fun r => EdgeAxes.c1 r ^ 2 * r 5).sum = 24 ∧
    ((z6Sector 1).map fun r => EdgeAxes.twoT3 r ^ 2 * r 5).sum = 24 ∧
    ((z6Sector 1).map fun r => EdgeAxes.sixY r ^ 2 * r 5).sum = 360 ∧
    ((z6Sector 1).map fun r => fourX r ^ 2 * r 5).sum = 240 ∧
    ((z6Sector 1).map fun r => pair8 r (Roof.node 6) ^ 2 * r 5).sum = 32 ∧
    ((z6Sector 1).map fun r => sixQ r ^ 2 * r 5).sum = 576 ∧
    ((z5Sector 1).map fun r => EdgeAxes.c1 r ^ 2 * r 5).sum = 24 ∧
    ((z5Sector 1).map fun r => EdgeAxes.twoT3 r ^ 2 * r 5).sum = 24 ∧
    ((z5Sector 1).map fun r => EdgeAxes.sixY r ^ 2 * r 5).sum = 360 ∧
    ((z5Sector 1).map fun r => fourX r ^ 2 * r 5).sum = 240 ∧
    ((z5Sector 1).map fun r => pair8 r (Roof.node 6) ^ 2 * r 5).sum = 24 ∧
    ((z5Sector 1).map fun r => sixQ r ^ 2 * r 5).sum = 576 := by
  decide +kernel

/-- Green-Schwarz anomaly universality: in `Z_6` `k = 1`, `A_3 = A_2 = A_1 = A_X / k_X = 6`
and `E / N = 8 / 3` while `A_{A2} = 8 ≠ 6`; in `Z_5` `k = 1`, the `3` `A_3^{fam}(-4)` roots shift
`A_{A2}` to `6`, giving `A_3 = A_2 = A_1 = A_X / k_X = A_{A2} = 6` and `E / N = 8 / 3`. -/
theorem Z5_Z6_green_schwarz_axion_universality :
    (2 * pairQ hT3c hT3c = 1 ∧ 2 * pairQ hT3L hT3L = 1 ∧
      2 * pairQ hY hY = 5 / 3 ∧ 2 * pairQ hX hX = 5 / 2 ∧
      2 * pairQ hT3fam hT3fam = 1) ∧
    (v5Anomaly qT3c (z6Sector 1) = 6 ∧
      v5Anomaly qT3L (z6Sector 1) = 6 ∧
      (3 / 5 : ℚ) * v5Anomaly qY (z6Sector 1) = 6 ∧
      (2 / 5 : ℚ) * v5Anomaly qX (z6Sector 1) = 6 ∧
      v5Anomaly qT3fam (z6Sector 1) = 8 ∧
      v5Anomaly qT3fam (z6Sector 1) ≠ 6 ∧
      v5Anomaly qEM (z6Sector 1) = 16 ∧
      v5Anomaly qEM (z6Sector 1) / v5Anomaly qT3c (z6Sector 1) = 8 / 3) ∧
    (v5Anomaly qT3c (z5Sector 1) = 6 ∧
      v5Anomaly qT3L (z5Sector 1) = 6 ∧
      (3 / 5 : ℚ) * v5Anomaly qY (z5Sector 1) = 6 ∧
      (2 / 5 : ℚ) * v5Anomaly qX (z5Sector 1) = 6 ∧
      v5Anomaly qT3fam (z5Sector 1) = 6 ∧
      v5Anomaly qEM (z5Sector 1) = 16 ∧
      v5Anomaly qEM (z5Sector 1) / v5Anomaly qT3c (z5Sector 1) = 8 / 3) := by
  rcases gs_z6_z5_sums_chk with
    ⟨z6c, z6L, z6Y, z6X, z6fam, z6Q, z5c, z5L, z5Y, z5X, z5fam, z5Q⟩
  have ha_c : ∀ S, v5Anomaly qT3c S = (((S.map fun r => EdgeAxes.c1 r ^ 2 * r 5).sum : ℤ) : ℚ) / 4 :=
    fun S => by simpa only [show (2 : ℚ) ^ 2 = 4 by norm_num] using
      list_sum_sq_mul_v5_div S qT3c EdgeAxes.c1 2 qT3c_eq_EdgeAxes
  have ha_L : ∀ S, v5Anomaly qT3L S = (((S.map fun r => EdgeAxes.twoT3 r ^ 2 * r 5).sum : ℤ) : ℚ) / 4 :=
    fun S => by simpa only [show (2 : ℚ) ^ 2 = 4 by norm_num] using
      list_sum_sq_mul_v5_div S qT3L EdgeAxes.twoT3 2 qT3L_eq_EdgeAxes
  have ha_Y : ∀ S, v5Anomaly qY S = (((S.map fun r => EdgeAxes.sixY r ^ 2 * r 5).sum : ℤ) : ℚ) / 36 :=
    fun S => by simpa only [show (6 : ℚ) ^ 2 = 36 by norm_num] using
      list_sum_sq_mul_v5_div S qY EdgeAxes.sixY 6 qY_eq_EdgeAxes
  have ha_X : ∀ S, v5Anomaly qX S = (((S.map fun r => fourX r ^ 2 * r 5).sum : ℤ) : ℚ) / 16 :=
    fun S => by simpa only [show (4 : ℚ) ^ 2 = 16 by norm_num] using
      list_sum_sq_mul_v5_div S qX fourX 4 qX_eq_fourX
  have ha_fam : ∀ S, v5Anomaly qT3fam S = (((S.map fun r => pair8 r (Roof.node 6) ^ 2 * r 5).sum : ℤ) : ℚ) / 4 :=
    fun S => by simpa only [show (2 : ℚ) ^ 2 = 4 by norm_num] using
      list_sum_sq_mul_v5_div S qT3fam (fun r => pair8 r (Roof.node 6)) 2 qT3fam_eq_node6
  have ha_Q : ∀ S, v5Anomaly qEM S = (((S.map fun r => sixQ r ^ 2 * r 5).sum : ℤ) : ℚ) / 36 :=
    fun S => by simpa only [show (6 : ℚ) ^ 2 = 36 by norm_num] using
      list_sum_sq_mul_v5_div S qEM sixQ 6 qEM_eq_sixQ
  refine ⟨kac_levels_chk,
    ⟨by rw [ha_c, z6c]; norm_num, by rw [ha_L, z6L]; norm_num,
     by rw [ha_Y, z6Y]; norm_num, by rw [ha_X, z6X]; norm_num,
     by rw [ha_fam, z6fam]; norm_num, by rw [ha_fam, z6fam]; norm_num,
     by rw [ha_Q, z6Q]; norm_num, by rw [ha_Q, z6Q, ha_c, z6c]; norm_num⟩,
    ⟨by rw [ha_c, z5c]; norm_num, by rw [ha_L, z5L]; norm_num,
     by rw [ha_Y, z5Y]; norm_num, by rw [ha_X, z5X]; norm_num,
     by rw [ha_fam, z5fam]; norm_num,
     by rw [ha_Q, z5Q]; norm_num, by rw [ha_Q, z5Q, ha_c, z5c]; norm_num⟩⟩

/-- The `6` two-body root-sum decay channels `r_nu4 = a + b` into `-copy1..3 + higgs24Neg`. -/
def nu4TwoBodyHChannels : List ((Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  (copyList3.map Neg.neg).flatMap fun a =>
    higgs24Neg.filterMap fun b => if a + b = r_nu4 then some (a, b) else none

/-- The `3` two-body root-sum decay channels `r_nu4 = a + b` into `copy1..3 + a3FamNeg4Roots3`. -/
def nu4TwoBodyA3Channels : List ((Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  copyList3.flatMap fun a =>
    a3FamNeg4Roots3.filterMap fun b => if a + b = r_nu4 then some (a, b) else none

/-- The `60` three-body root-sum decay channels `r_nu4 = a + b + c` into `-copy1 + -copy2 + -copy3`. -/
def nu4ThreeBodyChannels : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  (EdgeAxes.copy1.map Neg.neg).flatMap fun a =>
    (EdgeAxes.copy2.map Neg.neg).flatMap fun b =>
      if (r_nu4 - a - b) ∈ EdgeAxes.copy3.map Neg.neg then [(a, b, r_nu4 - a - b)] else []

private lemma nu4_channels_chk :
    nu4TwoBodyHChannels.length = 6 ∧
    nu4TwoBodyA3Channels.length = 3 ∧
    nu4ThreeBodyChannels.length = 60 := by
  decide +kernel

/-- Exact `E_8` `nu^c_4` decay no-go: `9` tree-level `2`-body root-sum channels (`6` into
`-copy1..3 + higgs24(-)` and `3` into `copy1..3 + A_3(-4)`) and `60` three-body root-sum channels
`r_nu4 = a + b + c` (`a ∈ -copy1, b ∈ -copy2, c ∈ -copy3`), with explicit additive homomorphism
conservation `∀ φ : (Fin 8 → ℤ) →+ A` stated on the `60` three-body channels (and holding
identically on the `9` two-body sums as well), so no `E_8` Cartan `U(1)` or `Z_N` Kac orbifold
selection rule can forbid `nu^c_4` decay assuming `nu^c_4` and `copy1..3` are present. -/
theorem E8_nuc4_decay_nogo :
    nu4TwoBodyHChannels.length = 6 ∧
    nu4TwoBodyA3Channels.length = 3 ∧
    nu4TwoBodyHChannels.length + nu4TwoBodyA3Channels.length = 9 ∧
    (∀ p ∈ nu4TwoBodyHChannels,
      p.1 ∈ copyList3.map Neg.neg ∧ p.2 ∈ higgs24Neg ∧ p.1 + p.2 = r_nu4) ∧
    (∀ p ∈ nu4TwoBodyA3Channels,
      p.1 ∈ copyList3 ∧ p.2 ∈ a3FamNeg4Roots3 ∧ p.1 + p.2 = r_nu4) ∧
    nu4ThreeBodyChannels.length = 60 ∧
    (∀ t ∈ nu4ThreeBodyChannels,
      t.1 ∈ EdgeAxes.copy1.map Neg.neg ∧ t.2.1 ∈ EdgeAxes.copy2.map Neg.neg ∧
      t.2.2 ∈ EdgeAxes.copy3.map Neg.neg ∧ t.1 + t.2.1 + t.2.2 = r_nu4) ∧
    (∀ {A : Type*} [AddCommMonoid A] (φ : (Fin 8 → ℤ) →+ A),
      ∀ t ∈ nu4ThreeBodyChannels, φ r_nu4 = φ t.1 + φ t.2.1 + φ t.2.2) := by
  rcases nu4_channels_chk with ⟨h2h, h2a, h3⟩
  have hp2h : ∀ p ∈ nu4TwoBodyHChannels,
      p.1 ∈ copyList3.map Neg.neg ∧ p.2 ∈ higgs24Neg ∧ p.1 + p.2 = r_nu4 := by
    intro p hp
    unfold nu4TwoBodyHChannels at hp
    rcases List.mem_flatMap.mp hp with ⟨a, ha, hp1⟩
    rcases List.mem_filterMap.mp hp1 with ⟨b, hb, hp2⟩
    split_ifs at hp2 with heq
    injection hp2 with h_eq
    subst h_eq; exact ⟨ha, hb, heq⟩
  have hp2a : ∀ p ∈ nu4TwoBodyA3Channels,
      p.1 ∈ copyList3 ∧ p.2 ∈ a3FamNeg4Roots3 ∧ p.1 + p.2 = r_nu4 := by
    intro p hp
    unfold nu4TwoBodyA3Channels at hp
    rcases List.mem_flatMap.mp hp with ⟨a, ha, hp1⟩
    rcases List.mem_filterMap.mp hp1 with ⟨b, hb, hp2⟩
    split_ifs at hp2 with heq
    injection hp2 with h_eq
    subst h_eq; exact ⟨ha, hb, heq⟩
  have hp3 : ∀ t ∈ nu4ThreeBodyChannels,
      t.1 ∈ EdgeAxes.copy1.map Neg.neg ∧ t.2.1 ∈ EdgeAxes.copy2.map Neg.neg ∧
      t.2.2 ∈ EdgeAxes.copy3.map Neg.neg ∧ t.1 + t.2.1 + t.2.2 = r_nu4 := by
    intro t ht
    unfold nu4ThreeBodyChannels at ht
    rcases List.mem_flatMap.mp ht with ⟨a, ha, ht1⟩
    rcases List.mem_flatMap.mp ht1 with ⟨b, hb, ht2⟩
    split_ifs at ht2 with hm
    · simp only [List.mem_singleton] at ht2
      subst ht2
      refine ⟨ha, hb, hm, ?_⟩
      ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    · simp at ht2
  refine ⟨h2h, h2a, by rw [h2h, h2a], hp2h, hp2a, h3, hp3, ?_⟩
  intro A _ φ t ht
  have hsum := (hp3 t ht).2.2.2
  rw [← hsum, map_add, map_add]

/-- The `E_{10}` level-`1` simple root `alpha_9 = eVec 10 9`. -/
def alpha9_10 : Fin 10 → ℤ := eVec 10 9

private lemma alpha9_10_chk :
    nrmE 10 alpha9_10 = 2 ∧
    alpha9_10 9 = 1 := by
  decide +kernel

private lemma cartanE10_row9_lt8 :
    ∀ j : Fin 10, j.val < 8 → cartanE 10 9 j = 0 := by
  decide +kernel

/-- Stability of `E_{10}`'s level-`1` SM-singlet `alpha9_10`: `nrmE 10 = 2`, `IsRoot (cartanE 10)`,
orthogonal to all `E_8` roots, and unreachable by any `ℤ`-linear combination of `L = 0` (`E_8`/`E_9`)
vectors by exact `L`-conservation (`v 9`) and `ZMod 2` parity. -/
theorem E10_alpha9_singlet_stability :
    nrmE 10 alpha9_10 = 2 ∧
    IsRoot (cartanE 10) alpha9_10 ∧
    alpha9_10 9 = 1 ∧
    (∀ r : Fin 8 → ℤ, pairE 10 alpha9_10 (embed10 r) = 0) ∧
    (∀ r ∈ e8Roots, pairE 10 alpha9_10 (embed10 r) = 0) ∧
    (∀ {ι : Type*} (S : Finset ι) (c : ι → ℤ) (v : ι → (Fin 10 → ℤ)),
      (∀ i ∈ S, (v i) 9 = 0) →
      (∑ i ∈ S, c i • v i) 9 = 0 ∧
      ∑ i ∈ S, c i • v i ≠ alpha9_10 ∧
      ((∑ i ∈ S, c i • v i) 9 : ZMod 2) ≠ (alpha9_10 9 : ZMod 2)) := by
  rcases alpha9_10_chk with ⟨hnrm, h9⟩
  have his : IsRoot (cartanE 10) alpha9_10 := IsRoot.simple 9
  have hall : ∀ r : Fin 8 → ℤ, pairE 10 alpha9_10 (embed10 r) = 0 := by
    intro r
    rw [pairE_symm, alpha9_10, pairE_eVec_right]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.val < 8
    · rw [cartanE10_row9_lt8 j hj, zero_mul]
    · have h0 : embed10 r j = 0 := by unfold embed10; split_ifs; rfl
      rw [h0, mul_zero]
  refine ⟨hnrm, his, h9, hall, fun r _ => hall r, ?_⟩
  intro ι S c v hv
  have hsum9 : (∑ i ∈ S, c i • v i) 9 = 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hv i hi, mul_zero]
  refine ⟨hsum9, ?_, ?_⟩
  · intro heq
    have hc := congrFun heq 9
    rw [hsum9, h9] at hc
    omega
  · rw [hsum9, h9]
    decide


/-! ## §3 Antimatter & Strong CP: `1`-Step Skew `J_CP = 0` No-Go, `W(A_2^{(7,8)})` `w_0 * CP`, and Crystal Nelson-Barr CP Witnesses -/

/-- Axial vector `![A 1 2, -A 0 2, A 0 1]` of a `3 x 3` matrix. -/
def skew3Axial {R : Type*} [Neg R] (A : Matrix (Fin 3) (Fin 3) R) : Fin 3 → R :=
  ![A 1 2, -A 0 2, A 0 1]

/-- Outer product `(outer3 u v) i j = u i * v j` on `Fin 3`. -/
def outer3 {R : Type*} [Mul R] (u v : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => u i * v j

/-- Jarlskog commutator `[A Aᴴ, B Bᴴ]` on `3 x 3` complex Yukawa matrices. -/
def jarlskogComm (A B : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (A * Aᴴ) * (B * Bᴴ) - (B * Bᴴ) * (A * Aᴴ)

/-- Complex Jarlskog trace invariant `Tr([A Aᴴ, B Bᴴ]^3)`. -/
def jarlskogTr (A B : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  Matrix.trace (jarlskogComm A B ^ 3)

/-- Jarlskog CP-odd invariant `J_CP = Im Tr([A Aᴴ, B Bᴴ]^3)`. -/
def jarlskogJ (A B : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  (jarlskogTr A B).im

private lemma skew3_mul_eq {R : Type*} [CommRing R] (A C : Matrix (Fin 3) (Fin 3) R)
    (hAd : ∀ i : Fin 3, A i i = 0) (hAs : Aᵀ = -A)
    (hCd : ∀ i : Fin 3, C i i = 0) (hCs : Cᵀ = -C) :
    A * C = outer3 (skew3Axial C) (skew3Axial A) - (skew3Axial A ⬝ᵥ skew3Axial C) • 1 := by
  have has : ∀ p q : Fin 3, A q p = -A p q := fun p q => congrFun (congrFun hAs p) q
  have hcs : ∀ p q : Fin 3, C q p = -C p q := fun p q => congrFun (congrFun hCs p) q
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, outer3, skew3Axial, dotProduct, Fin.sum_univ_three,
      hAd 0, hAd 1, hAd 2, hCd 0, hCd 1, hCd 2,
      has 0 1, has 0 2, has 1 2, hcs 0 1, hcs 0 2, hcs 1 2] <;> ring

private lemma outer3_mul {R : Type*} [CommRing R] (u v w z : Fin 3 → R) :
    outer3 u v * outer3 w z = (v ⬝ᵥ w) • outer3 u z := by
  ext i j
  simp only [Matrix.mul_apply, outer3, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma outer3_trace {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    Matrix.trace (outer3 u v) = u ⬝ᵥ v := by
  simp [Matrix.trace, Matrix.diag, outer3, dotProduct]

private lemma comm_sub_scalar {R : Type*} [CommRing R] (P Q : Matrix (Fin 3) (Fin 3) R) (c d : R) :
    (P - c • 1) * (Q - d • 1) - (Q - d • 1) * (P - c • 1) = P * Q - Q * P := by
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_smul, mul_comm c d]
  abel

/-- Universal commutative-ring identity: for ANY four `3 x 3` skew-symmetric matrices `A, B, C, D`
with zero diagonal, `Tr(([A * C, B * D])^3) = 0` identically. -/
theorem skew3_comm_cube_trace_zero {R : Type*} [CommRing R]
    (A B C D : Matrix (Fin 3) (Fin 3) R)
    (hAd : ∀ i : Fin 3, A i i = 0) (hAs : Aᵀ = -A)
    (hBd : ∀ i : Fin 3, B i i = 0) (hBs : Bᵀ = -B)
    (hCd : ∀ i : Fin 3, C i i = 0) (hCs : Cᵀ = -C)
    (hDd : ∀ i : Fin 3, D i i = 0) (hDs : Dᵀ = -D) :
    Matrix.trace (((A * C) * (B * D) - (B * D) * (A * C)) ^ 3) = 0 := by
  let u := skew3Axial A
  let v := skew3Axial C
  let w := skew3Axial B
  let z := skew3Axial D
  have hAC : A * C = outer3 v u - (u ⬝ᵥ v) • 1 := skew3_mul_eq A C hAd hAs hCd hCs
  have hBD : B * D = outer3 z w - (w ⬝ᵥ z) • 1 := skew3_mul_eq B D hBd hBs hDd hDs
  rw [hAC, hBD, comm_sub_scalar]
  have hcomm : outer3 v u * outer3 z w - outer3 z w * outer3 v u =
      (u ⬝ᵥ z) • outer3 v w - (w ⬝ᵥ v) • outer3 z u := by
    rw [outer3_mul, outer3_mul]
  rw [hcomm]
  set α : R := u ⬝ᵥ z
  set β : R := w ⬝ᵥ v
  set γ : R := w ⬝ᵥ z
  set δ : R := v ⬝ᵥ u
  set X : Matrix (Fin 3) (Fin 3) R := outer3 v w
  set Y : Matrix (Fin 3) (Fin 3) R := outer3 z u
  have hXX : X * X = β • X := by dsimp [X, β]; rw [outer3_mul]
  have hYY : Y * Y = α • Y := by dsimp [Y, α]; rw [outer3_mul]
  have hXY : X * Y = γ • outer3 v u := by
    dsimp [X, Y, γ]; rw [outer3_mul]
  have hYX : Y * X = δ • outer3 z w := by
    dsimp [X, Y, δ]; rw [outer3_mul, dotProduct_comm]
  have hX_vu : X * outer3 v u = β • outer3 v u := by
    dsimp [X, β]; rw [outer3_mul]
  have hX_zw : X * outer3 z w = γ • X := by
    dsimp [X, γ]; rw [outer3_mul]
  have hY_vu : Y * outer3 v u = δ • Y := by
    dsimp [Y, δ]; rw [outer3_mul, dotProduct_comm]
  have hY_zw : Y * outer3 z w = α • outer3 z w := by
    dsimp [Y, α]; rw [outer3_mul]
  have hsq : (α • X - β • Y) * (α • X - β • Y) =
      (α * α * β) • X + (β * β * α) • Y - (α * β * γ) • outer3 v u - (α * β * δ) • outer3 z w := by
    calc (α • X - β • Y) * (α • X - β • Y)
        = (α • X) * (α • X) - (β • Y) * (α • X) - ((α • X) * (β • Y) - (β • Y) * (β • Y)) := by
            simp only [sub_mul, mul_sub]
      _ = (α * (α * β)) • X - (α * (β * δ)) • outer3 z w - ((β * (α * γ)) • outer3 v u - (β * (β * α)) • Y) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, hXX, hYY, hXY, hYX, smul_smul]
      _ = (α * α * β) • X + (β * β * α) • Y - (α * β * γ) • outer3 v u - (α * β * δ) • outer3 z w := by
            rw [show α * (α * β) = α * α * β by ring, show α * (β * δ) = α * β * δ by ring,
                show β * (α * γ) = α * β * γ by ring, show β * (β * α) = β * β * α by ring]
            abel
  have hcube : (α • X - β • Y) ^ 3 = (α • X - β • Y) * ((α • X - β • Y) * (α • X - β • Y)) :=
    pow_three _
  rw [hcube, hsq]
  simp only [mul_sub, mul_add, sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    hXX, hYY, hXY, hYX, hX_vu, hX_zw, hY_vu, hY_zw, smul_smul]
  dsimp only [X, Y]
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, outer3_trace]
  have htX : v ⬝ᵥ w = β := dotProduct_comm v w
  have htY : z ⬝ᵥ u = α := dotProduct_comm z u
  have ht_vu : v ⬝ᵥ u = δ := rfl
  have ht_zw : z ⬝ᵥ w = γ := dotProduct_comm z w
  rw [htX, htY, ht_vu, ht_zw]
  ring

/-- Universal `1`-step skew-symmetric `J_CP = 0` no-go over `ℂ`: for ANY two `3 x 3` complex
skew-symmetric matrices `A, B` (`Aᵀ = -A, Bᵀ = -B`), `A.det = 0`, `B.det = 0`,
`Tr([A Aᴴ, B Bᴴ]^3) = 0`, and `J_CP = 0` identically. -/
theorem skew3_jarlskog_vanishes_identically (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    A.det = 0 ∧ B.det = 0 ∧ jarlskogTr A B = 0 ∧ jarlskogJ A B = 0 := by
  have hdiag_of_skew : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, Mᵀ = -M → ∀ i : Fin 3, M i i = 0 := by
    intro M hM i
    have hi := congrFun (congrFun hM i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hi
    have h2 : (2 : ℂ) * M i i = 0 := by linear_combination hi
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hconjT_skew : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, Mᵀ = -M → (Mᴴ)ᵀ = -Mᴴ := by
    intro M hM
    ext i j
    have hij := congrFun (congrFun hM j) i
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.neg_apply] at hij ⊢
    rw [← star_neg, ← hij]
  have hdet_zero : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, Mᵀ = -M → M.det = 0 := by
    intro M hM
    have hd := hdiag_of_skew M hM
    have hs : ∀ p q : Fin 3, M q p = -M p q := fun p q => congrFun (congrFun hM p) q
    rw [Matrix.det_fin_three]
    simp only [hd 0, hd 1, hd 2, hs 0 1, hs 0 2, hs 1 2]
    ring
  have hAd := hdiag_of_skew A hA
  have hBd := hdiag_of_skew B hB
  have hAsH := hconjT_skew A hA
  have hBsH := hconjT_skew B hB
  have hAdH := hdiag_of_skew Aᴴ hAsH
  have hBdH := hdiag_of_skew Bᴴ hBsH
  have htr : jarlskogTr A B = 0 :=
    skew3_comm_cube_trace_zero A B Aᴴ Bᴴ hAd hA hBd hB hAdH hAsH hBdH hBsH
  exact ⟨hdet_zero A hA, hdet_zero B hB, htr, by simp [jarlskogJ, htr]⟩

/-- Longest Weyl element `w_0 = s_6 ∘ s_7 ∘ s_6` of `W(A_2^{(7,8)})` on `E_8`. -/
def w0_A2 (r : Fin 8 → ℤ) : Fin 8 → ℤ :=
  TitsShift.s8 6 (TitsShift.s8 7 (TitsShift.s8 6 r))

/-- Exact signed permutation matrix `P_w0 = !![0, 0, 1; 0, -1, 0; 1, 0, 0]` induced on `copy1..3`. -/
def P_w0 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 0, 1;
     0, -1, 0;
     1, 0, 0]

/-- Complex cast of `P_w0`. -/
def P_w0_C : Matrix (Fin 3) (Fin 3) ℂ :=
  P_w0.map (Int.cast : ℤ → ℂ)

/-- Canonical `3` neutral `H_u^0` roots in `Z_5` `k_H = 3` (`Z_6` `k_H = 4`). -/
def hU_z5 : Fin 3 → (Fin 8 → ℤ) :=
  ![ ![-1, -2, -2, -3, -2, -2, -1,  0],
     ![-1, -2, -2, -3, -2, -2, -2, -1],
     ![-1, -2, -2, -3, -2, -2, -1, -1] ]

/-- Canonical `3` neutral `H_d^0` roots in `Z_5` `k_H = 3` (`Z_6` `k_H = 4`). -/
def hD_z5 : Fin 3 → (Fin 8 → ℤ) :=
  ![ ![-1, -1, -2, -3, -3, -2, -1,  0],
     ![-1, -1, -2, -3, -3, -2, -2, -1],
     ![-1, -1, -2, -3, -3, -2, -1, -1] ]

/-- `2`-step `E_8` Yukawa matrix summed over `a ∈ A_2^{(7,8)}` (`k_Phi = 0`). -/
def twoStepA2Mat (h : Fin 8 → ℤ) (cL cR : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    (((copyAt i.castSucc).filter (isSpecies cL)).map fun r1 =>
      (((copyAt j.castSucc).filter (isSpecies cR)).map fun r2 =>
        (a2_78_Roots6.map fun a =>
          twoStepCoeffRoot h a r1 r2 + twoStepCoeffRoot a h r1 r2).sum).sum).sum

private def twoStepKey (h2 h1 r1 r2 : Fin 8 → ℤ) : ℤ :=
  if h2 + (h1 + r1) = -r2 then
    if rootKey32 (h1 + r1) ∈ rootKeys240 then
      epsTits h1 r1 * epsTits h2 (h1 + r1) * cRoot8 r2
    else 0
  else 0

private def twoStepA2Mat_fast (h : Fin 8 → ℤ) (cL cR : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    (((copyAt i.castSucc).filter (isSpecies cL)).map fun r1 =>
      (((copyAt j.castSucc).filter (isSpecies cR)).map fun r2 =>
        (a2_78_Roots6.map fun a =>
          twoStepKey h a r1 r2 + twoStepKey a h r1 r2).sum).sum).sum

private lemma twoStepKey_eq_root {h2 h1 r1 r2 : Fin 8 → ℤ}
    (hh1 : h1 ∈ rootList (k := 8) P8) (hr1 : r1 ∈ rootList (k := 8) P8) :
    twoStepKey h2 h1 r1 r2 = twoStepCoeffRoot h2 h1 r1 r2 := by
  have hb1 := rootList_bounds h1 hh1
  have hbr1 := rootList_bounds r1 hr1
  have hbd : ∀ m : Fin 8, -16 ≤ (h1 + r1) m ∧ (h1 + r1) m < 16 := fun m => by
    have h1m := hb1 m; have h2m := hbr1 m; simp; omega
  simp only [twoStepKey, twoStepCoeffRoot, mem_rootList_iff_key hbd]

private lemma copyAt_mem_e8 (i : Fin 4) {r : Fin 8 → ℤ} (hr : r ∈ copyAt i) :
    r ∈ rootList (k := 8) P8 := by
  fin_cases i <;>
    · dsimp [copyAt, EdgeAxes.copy1, EdgeAxes.copy2, EdgeAxes.copy3, EdgeAxes.copy4, EdgeAxes.copyRoots] at hr
      exact (List.mem_filter.mp hr).1

private lemma a2_78_Roots6_mem_e8 {a : Fin 8 → ℤ} (ha : a ∈ a2_78_Roots6) :
    a ∈ rootList (k := 8) P8 := by
  dsimp [a2_78_Roots6, a3Roots12] at ha
  exact (List.mem_filter.mp (List.mem_filter.mp ha).1).1

private lemma twoStepA2Mat_eq_fast {h : Fin 8 → ℤ} (hh : h ∈ rootList (k := 8) P8) (cL cR : ℕ) :
    twoStepA2Mat_fast h cL cR = twoStepA2Mat h cL cR := by
  ext i j
  simp only [twoStepA2Mat_fast, twoStepA2Mat, Matrix.of_apply]
  congr 1; refine List.map_congr_left fun r1 hr1 => ?_
  have hr1_mem := copyAt_mem_e8 i.castSucc (List.mem_filter.mp hr1).1
  congr 1; refine List.map_congr_left fun r2 _ => ?_
  congr 1; refine List.map_congr_left fun a ha => ?_
  have ha_mem := a2_78_Roots6_mem_e8 ha
  rw [twoStepKey_eq_root ha_mem hr1_mem, twoStepKey_eq_root hh hr1_mem]

/-- `1`-step up-type `E_8` Yukawa basis matrices on `copy1..3` (`cL = 8, cR = 5`). -/
def Y1_uBasis (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ := yukawa3 (hU_z5 k) 8 5

/-- `1`-step down-type `E_8` Yukawa basis matrices on `copy1..3` (`cL = 11, cR = 7`). -/
def Y1_dBasis (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ := yukawa3 (hD_z5 k) 11 7

/-- `2`-step up-type `E_8` Yukawa basis matrices (`A_2^{(7,8)}`-dressed) on `copy1..3`. -/
def Y2_uBasis (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ := twoStepA2Mat (hU_z5 k) 8 5

/-- `2`-step down-type `E_8` Yukawa basis matrices (`A_2^{(7,8)}`-dressed) on `copy1..3`. -/
def Y2_dBasis (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ := twoStepA2Mat (hD_z5 k) 11 7

private lemma w0_A2_roots_chk :
    (∀ d ∈ d5RootsList, w0_A2 d = d) ∧
    (∀ r ∈ EdgeAxes.copy1, w0_A2 r ∈ EdgeAxes.copy3) ∧
    (∀ r ∈ EdgeAxes.copy2, w0_A2 r ∈ EdgeAxes.copy2) ∧
    (∀ r ∈ EdgeAxes.copy3, w0_A2 r ∈ EdgeAxes.copy1) ∧
    (∀ r ∈ EdgeAxes.copy4, w0_A2 r ∈ EdgeAxes.copy4) ∧
    (∀ k : Fin 3, hU_z5 k ∈ higgsNeutralU6_TG ∧ hU_z5 k ∈ higgs24Neg ∧ hU_z5 k ∈ e8Roots) ∧
    (∀ k : Fin 3, hD_z5 k ∈ higgsNeutralD6_TG ∧ hD_z5 k ∈ higgs24Neg ∧ hD_z5 k ∈ e8Roots) ∧
    (w0_A2 (hU_z5 0) = hU_z5 1 ∧ w0_A2 (hU_z5 1) = hU_z5 0 ∧ w0_A2 (hU_z5 2) = hU_z5 2) ∧
    (w0_A2 (hD_z5 0) = hD_z5 1 ∧ w0_A2 (hD_z5 1) = hD_z5 0 ∧ w0_A2 (hD_z5 2) = hD_z5 2) := by
  decide +kernel

private lemma P_w0_props_chk :
    P_w0 * P_w0 = 1 ∧ P_w0ᵀ = P_w0 ∧ P_w0.det = 1 := by
  decide +kernel

private lemma Y1_basis_explicit_chk :
    Y1_uBasis 0 = !![0, 1, 0; -1, 0, 0; 0, 0, 0] ∧
    Y1_uBasis 1 = !![0, 0, 0; 0, 0, -1; 0, 1, 0] ∧
    Y1_uBasis 2 = !![0, 0, 1; 0, 0, 0; -1, 0, 0] ∧
    (∀ k : Fin 3, Y1_dBasis k = -Y1_uBasis k) ∧
    (P_w0 * (Y1_uBasis 0)ᵀ * P_w0 = Y1_uBasis 1 ∧
     P_w0 * (Y1_uBasis 1)ᵀ * P_w0 = Y1_uBasis 0 ∧
     P_w0 * (Y1_uBasis 2)ᵀ * P_w0 = Y1_uBasis 2) ∧
    (P_w0 * (Y1_dBasis 0)ᵀ * P_w0 = Y1_dBasis 1 ∧
     P_w0 * (Y1_dBasis 1)ᵀ * P_w0 = Y1_dBasis 0 ∧
     P_w0 * (Y1_dBasis 2)ᵀ * P_w0 = Y1_dBasis 2) := by
  decide +kernel

private lemma Y2_basis_fast_chk :
    twoStepA2Mat_fast (hU_z5 0) 8 5 = !![-2, 0, -1; 0, 2, -1; -1, -1, 0] ∧
    twoStepA2Mat_fast (hU_z5 1) 8 5 = !![0, 1, -1; 1, 2, 0; -1, 0, -2] ∧
    twoStepA2Mat_fast (hU_z5 2) 8 5 = !![2, 1, 0; 1, 0, -1; 0, -1, 2] ∧
    twoStepA2Mat_fast (hD_z5 0) 11 7 = -!![-2, 0, -1; 0, 2, -1; -1, -1, 0] ∧
    twoStepA2Mat_fast (hD_z5 1) 11 7 = -!![0, 1, -1; 1, 2, 0; -1, 0, -2] ∧
    twoStepA2Mat_fast (hD_z5 2) 11 7 = -!![2, 1, 0; 1, 0, -1; 0, -1, 2] := by
  decide +kernel

private lemma Y2_basis_explicit_chk :
    Y2_uBasis 0 = !![-2, 0, -1; 0, 2, -1; -1, -1, 0] ∧
    Y2_uBasis 1 = !![0, 1, -1; 1, 2, 0; -1, 0, -2] ∧
    Y2_uBasis 2 = !![2, 1, 0; 1, 0, -1; 0, -1, 2] ∧
    (∀ k : Fin 3, Y2_dBasis k = -Y2_uBasis k) ∧
    (P_w0 * (Y2_uBasis 0)ᵀ * P_w0 = Y2_uBasis 1 ∧
     P_w0 * (Y2_uBasis 1)ᵀ * P_w0 = Y2_uBasis 0 ∧
     P_w0 * (Y2_uBasis 2)ᵀ * P_w0 = Y2_uBasis 2) ∧
    (P_w0 * (Y2_dBasis 0)ᵀ * P_w0 = Y2_dBasis 1 ∧
     P_w0 * (Y2_dBasis 1)ᵀ * P_w0 = Y2_dBasis 0 ∧
     P_w0 * (Y2_dBasis 2)ᵀ * P_w0 = Y2_dBasis 2) := by
  rcases w0_A2_roots_chk with ⟨_, _, _, _, _, hU_mem, hD_mem, _, _⟩
  rcases Y2_basis_fast_chk with ⟨hu0f, hu1f, hu2f, hd0f, hd1f, hd2f⟩
  have hu0 : Y2_uBasis 0 = !![-2, 0, -1; 0, 2, -1; -1, -1, 0] := by
    rw [Y2_uBasis, ← twoStepA2Mat_eq_fast (hU_mem 0).2.2, hu0f]
  have hu1 : Y2_uBasis 1 = !![0, 1, -1; 1, 2, 0; -1, 0, -2] := by
    rw [Y2_uBasis, ← twoStepA2Mat_eq_fast (hU_mem 1).2.2, hu1f]
  have hu2 : Y2_uBasis 2 = !![2, 1, 0; 1, 0, -1; 0, -1, 2] := by
    rw [Y2_uBasis, ← twoStepA2Mat_eq_fast (hU_mem 2).2.2, hu2f]
  have hd0 : Y2_dBasis 0 = -Y2_uBasis 0 := by
    rw [Y2_dBasis, ← twoStepA2Mat_eq_fast (hD_mem 0).2.2, hd0f, hu0]
  have hd1 : Y2_dBasis 1 = -Y2_uBasis 1 := by
    rw [Y2_dBasis, ← twoStepA2Mat_eq_fast (hD_mem 1).2.2, hd1f, hu1]
  have hd2 : Y2_dBasis 2 = -Y2_uBasis 2 := by
    rw [Y2_dBasis, ← twoStepA2Mat_eq_fast (hD_mem 2).2.2, hd2f, hu2]
  have hdk : ∀ k : Fin 3, Y2_dBasis k = -Y2_uBasis k := fun k => by
    fin_cases k <;> [exact hd0; exact hd1; exact hd2]
  have hP0 : P_w0 * (!![-2, 0, -1; 0, 2, -1; -1, -1, 0])ᵀ * P_w0 =
      !![0, 1, -1; 1, 2, 0; -1, 0, -2] := by decide
  have hP1 : P_w0 * (!![0, 1, -1; 1, 2, 0; -1, 0, -2])ᵀ * P_w0 =
      !![-2, 0, -1; 0, 2, -1; -1, -1, 0] := by decide
  have hP2 : P_w0 * (!![2, 1, 0; 1, 0, -1; 0, -1, 2])ᵀ * P_w0 =
      !![2, 1, 0; 1, 0, -1; 0, -1, 2] := by decide
  have hPu0 : P_w0 * (Y2_uBasis 0)ᵀ * P_w0 = Y2_uBasis 1 := by rw [hu0, hu1, hP0]
  have hPu1 : P_w0 * (Y2_uBasis 1)ᵀ * P_w0 = Y2_uBasis 0 := by rw [hu0, hu1, hP1]
  have hPu2 : P_w0 * (Y2_uBasis 2)ᵀ * P_w0 = Y2_uBasis 2 := by rw [hu2, hP2]
  have hPd0 : P_w0 * (Y2_dBasis 0)ᵀ * P_w0 = Y2_dBasis 1 := by
    rw [hd0, hd1, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, hPu0]
  have hPd1 : P_w0 * (Y2_dBasis 1)ᵀ * P_w0 = Y2_dBasis 0 := by
    rw [hd0, hd1, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, hPu1]
  have hPd2 : P_w0 * (Y2_dBasis 2)ᵀ * P_w0 = Y2_dBasis 2 := by
    rw [hd2, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, hPu2]
  exact ⟨hu0, hu1, hu2, hdk, ⟨hPu0, hPu1, hPu2⟩, ⟨hPd0, hPd1, hPd2⟩⟩

/-- Exact `W(A_2^{(7,8)})` longest-element `w_0 = s_6 ∘ s_7 ∘ s_6` action and `P_w0`
conjugation on both `1`-step and `2`-step `E_8` Yukawa basis matrices. -/
theorem W_A2_78_w0_conjugation_on_E8_yukawas :
    ((∀ d ∈ d5RootsList, w0_A2 d = d) ∧
      (∀ r ∈ EdgeAxes.copy1, w0_A2 r ∈ EdgeAxes.copy3) ∧
      (∀ r ∈ EdgeAxes.copy2, w0_A2 r ∈ EdgeAxes.copy2) ∧
      (∀ r ∈ EdgeAxes.copy3, w0_A2 r ∈ EdgeAxes.copy1) ∧
      (∀ r ∈ EdgeAxes.copy4, w0_A2 r ∈ EdgeAxes.copy4) ∧
      (w0_A2 (hU_z5 0) = hU_z5 1 ∧ w0_A2 (hU_z5 1) = hU_z5 0 ∧ w0_A2 (hU_z5 2) = hU_z5 2) ∧
      (w0_A2 (hD_z5 0) = hD_z5 1 ∧ w0_A2 (hD_z5 1) = hD_z5 0 ∧ w0_A2 (hD_z5 2) = hD_z5 2)) ∧
    (P_w0 * P_w0 = 1 ∧ P_w0ᵀ = P_w0 ∧ P_w0.det = 1) ∧
    ((P_w0 * (Y1_uBasis 0)ᵀ * P_w0 = Y1_uBasis 1 ∧
      P_w0 * (Y1_uBasis 1)ᵀ * P_w0 = Y1_uBasis 0 ∧
      P_w0 * (Y1_uBasis 2)ᵀ * P_w0 = Y1_uBasis 2) ∧
     (P_w0 * (Y1_dBasis 0)ᵀ * P_w0 = Y1_dBasis 1 ∧
      P_w0 * (Y1_dBasis 1)ᵀ * P_w0 = Y1_dBasis 0 ∧
      P_w0 * (Y1_dBasis 2)ᵀ * P_w0 = Y1_dBasis 2)) ∧
    ((P_w0 * (Y2_uBasis 0)ᵀ * P_w0 = Y2_uBasis 1 ∧
      P_w0 * (Y2_uBasis 1)ᵀ * P_w0 = Y2_uBasis 0 ∧
      P_w0 * (Y2_uBasis 2)ᵀ * P_w0 = Y2_uBasis 2) ∧
     (P_w0 * (Y2_dBasis 0)ᵀ * P_w0 = Y2_dBasis 1 ∧
      P_w0 * (Y2_dBasis 1)ᵀ * P_w0 = Y2_dBasis 0 ∧
      P_w0 * (Y2_dBasis 2)ᵀ * P_w0 = Y2_dBasis 2)) := by
  rcases w0_A2_roots_chk with ⟨hd5, hc1, hc2, hc3, hc4, _, _, hUw, hDw⟩
  rcases P_w0_props_chk with ⟨hP2, hPt, hPdet⟩
  rcases Y1_basis_explicit_chk with ⟨_, _, _, _, hP1u, hP1d⟩
  rcases Y2_basis_explicit_chk with ⟨_, _, _, _, hP2u, hP2d⟩
  exact ⟨⟨hd5, hc1, hc2, hc3, hc4, hUw, hDw⟩, ⟨hP2, hPt, hPdet⟩, ⟨hP1u, hP1d⟩, ⟨hP2u, hP2d⟩⟩

/-- General `1+2`-step complex up-type Yukawa matrix on `copy1..3` from `E_8` basis matrices. -/
def yukawaUpC (c1 c2 : ℝ) (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ k : Fin 3, v k • ((c1 : ℂ) • (Y1_uBasis k).map (Int.cast : ℤ → ℂ) +
    (c2 : ℂ) • (Y2_uBasis k).map (Int.cast : ℤ → ℂ))

/-- General `1+2`-step complex down-type Yukawa matrix on `copy1..3` from `E_8` basis matrices. -/
def yukawaDownC (c1 c2 : ℝ) (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ k : Fin 3, v k • ((c1 : ℂ) • (Y1_dBasis k).map (Int.cast : ℤ → ℂ) +
    (c2 : ℂ) • (Y2_dBasis k).map (Int.cast : ℤ → ℂ))

/-- Crystal Nelson-Barr Theorem: for any real coefficients `c1, c2 : ℝ`, any real up-type VEV
`v_u` (`(v_u k).im = 0`), and any `w_0 * CP`-invariant down-type VEV `v_d` (`v_d 1 = star (v_d 0)`
and `(v_d 2).im = 0`), `P_w0_C * (Y_d)ᵀ * P_w0_C = Y_d.map (starRingEnd ℂ)` and
`P_w0_C * (Y_d)ᴴ * P_w0_C = Y_d`, forcing `(Y_d).det.im = 0` and `(Y_u * Y_d).det.im = 0`
(`theta_QCD = 0` identically). -/
theorem crystal_nelson_barr_real_det_theorem (c1 c2 : ℝ) (v_u v_d : Fin 3 → ℂ)
    (hu_real : ∀ k : Fin 3, (v_u k).im = 0)
    (hd_sym : v_d 1 = star (v_d 0)) (hd_real2 : (v_d 2).im = 0) :
    let Yu := yukawaUpC c1 c2 v_u
    let Yd := yukawaDownC c1 c2 v_d
    P_w0_C * Ydᵀ * P_w0_C = Yd.map (starRingEnd ℂ) ∧
    P_w0_C * Ydᴴ * P_w0_C = Yd ∧
    Yu.det.im = 0 ∧
    Yd.det.im = 0 ∧
    (Yu * Yd).det.im = 0 := by
  intro Yu Yd
  have hcast_P : ∀ (M N : Matrix (Fin 3) (Fin 3) ℤ),
      P_w0 * Mᵀ * P_w0 = N →
      P_w0_C * (M.map (Int.cast : ℤ → ℂ))ᵀ * P_w0_C = N.map (Int.cast : ℤ → ℂ) := by
    intro M N hEq
    unfold P_w0_C
    rw [← intCast_matrix_trans_gen (R := ℂ) M, ← intCast_matrix_mul_gen (R := ℂ),
      ← intCast_matrix_mul_gen (R := ℂ), hEq]
  rcases Y1_basis_explicit_chk with ⟨_, _, _, _, _, hP1d⟩
  rcases Y2_basis_explicit_chk with ⟨_, _, _, _, _, hP2d⟩
  let Md : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun k =>
    (c1 : ℂ) • (Y1_dBasis k).map (Int.cast : ℤ → ℂ) +
    (c2 : ℂ) • (Y2_dBasis k).map (Int.cast : ℤ → ℂ)
  have hMd_conj : ∀ k : Fin 3, (Md k).map (starRingEnd ℂ) = Md k := by
    intro k
    ext i j
    simp only [Md, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul, Complex.conj_ofReal, map_intCast]
  have hP_Md0 : P_w0_C * (Md 0)ᵀ * P_w0_C = Md 1 := by
    simp only [Md, Matrix.transpose_add, Matrix.transpose_smul, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [hcast_P _ _ hP1d.1, hcast_P _ _ hP2d.1]
  have hP_Md1 : P_w0_C * (Md 1)ᵀ * P_w0_C = Md 0 := by
    simp only [Md, Matrix.transpose_add, Matrix.transpose_smul, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [hcast_P _ _ hP1d.2.1, hcast_P _ _ hP2d.2.1]
  have hP_Md2 : P_w0_C * (Md 2)ᵀ * P_w0_C = Md 2 := by
    simp only [Md, Matrix.transpose_add, Matrix.transpose_smul, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [hcast_P _ _ hP1d.2.2, hcast_P _ _ hP2d.2.2]
  have hd2_star : starRingEnd ℂ (v_d 2) = v_d 2 :=
    Complex.conj_eq_iff_im.mpr hd_real2
  have hd0_star : starRingEnd ℂ (v_d 0) = v_d 1 := hd_sym.symm
  have hd1_star : starRingEnd ℂ (v_d 1) = v_d 0 := by
    rw [hd_sym]; exact star_star (v_d 0)
  have hPYdT : P_w0_C * Ydᵀ * P_w0_C = Yd.map (starRingEnd ℂ) := by
    have hYd_eq : Yd = v_d 0 • Md 0 + v_d 1 • Md 1 + v_d 2 • Md 2 := by
      dsimp only [Yd, yukawaDownC, Md]
      rw [Fin.sum_univ_three]
    have hLHS : P_w0_C * Ydᵀ * P_w0_C =
        v_d 0 • Md 1 + v_d 1 • Md 0 + v_d 2 • Md 2 := by
      rw [hYd_eq]
      simp only [Matrix.transpose_add, Matrix.transpose_smul, mul_add, add_mul,
        Matrix.mul_smul, Matrix.smul_mul, hP_Md0, hP_Md1, hP_Md2]
    have hRHS : Yd.map (starRingEnd ℂ) =
        v_d 1 • Md 0 + v_d 0 • Md 1 + v_d 2 • Md 2 := by
      rw [hYd_eq]
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        map_add, map_mul, hd0_star, hd1_star, hd2_star]
      have hm0 := congrFun (congrFun (hMd_conj 0) i) j
      have hm1 := congrFun (congrFun (hMd_conj 1) i) j
      have hm2 := congrFun (congrFun (hMd_conj 2) i) j
      simp only [Matrix.map_apply] at hm0 hm1 hm2
      rw [hm0, hm1, hm2]
    rw [hLHS, hRHS]
    abel
  have hPYdH : P_w0_C * Ydᴴ * P_w0_C = Yd := by
    have hmap : (P_w0_C * Ydᵀ * P_w0_C).map (starRingEnd ℂ) =
        (Yd.map (starRingEnd ℂ)).map (starRingEnd ℂ) := congrArg (·.map (starRingEnd ℂ)) hPYdT
    have hLHS : (P_w0_C * Ydᵀ * P_w0_C).map (starRingEnd ℂ) = P_w0_C * Ydᴴ * P_w0_C := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.transpose_apply, P_w0_C, map_sum, map_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_intCast]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_intCast]
      rfl
    have hRHS : (Yd.map (starRingEnd ℂ)).map (starRingEnd ℂ) = Yd := by
      ext i j; simp
    rw [hLHS, hRHS] at hmap
    exact hmap
  have hPdet : P_w0_C.det = 1 := by
    unfold P_w0_C
    change ((Int.castRingHom ℂ).mapMatrix P_w0).det = 1
    rw [← RingHom.map_det (Int.castRingHom ℂ) P_w0, P_w0_props_chk.2.2, map_one]
  have hYd_det_conj : starRingEnd ℂ Yd.det = Yd.det := by
    have hdet := congrArg Matrix.det hPYdT
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hPdet, one_mul, mul_one] at hdet
    change Yd.det = ((starRingEnd ℂ).mapMatrix Yd).det at hdet
    rw [← RingHom.map_det (starRingEnd ℂ) Yd] at hdet
    exact hdet.symm
  have hYd_im : Yd.det.im = 0 := Complex.conj_eq_iff_im.mp hYd_det_conj
  have hYu_im : Yu.det.im = 0 := by
    have hYu_conj : Yu.map (starRingEnd ℂ) = Yu := by
      ext i j
      simp only [Yu, yukawaUpC, Matrix.map_apply, Matrix.sum_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, map_sum, map_add, map_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : starRingEnd ℂ (v_u k) = v_u k := Complex.conj_eq_iff_im.mpr (hu_real k)
      rw [hk, Complex.conj_ofReal, Complex.conj_ofReal, map_intCast, map_intCast]
    have hdet := congrArg Matrix.det hYu_conj
    change ((starRingEnd ℂ).mapMatrix Yu).det = Yu.det at hdet
    rw [← RingHom.map_det (starRingEnd ℂ) Yu] at hdet
    exact Complex.conj_eq_iff_im.mp hdet
  have hprod_im : (Yu * Yd).det.im = 0 := by
    rw [Matrix.det_mul, Complex.mul_im, hYu_im, hYd_im]
    ring
  exact ⟨hPYdT, hPYdH, hYu_im, hYd_im, hprod_im⟩

/-- Primitive `Z_5` root of unity `exp(2 pi i / 5)`. -/
noncomputable def z5Root : ℂ := Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)

/-- Primitive `Z_{30}` root of unity `exp(2 pi i / 30)`. -/
noncomputable def z30Root : ℂ := Complex.exp (((2 * Real.pi / 30 : ℝ) : ℂ) * Complex.I)

/-- Concrete up-type real VEV witness `v_u = ![1, 1, 2]`. -/
def v_u_witness : Fin 3 → ℂ := ![1, 1, 2]

/-- Concrete Gaussian `w_0 * CP`-invariant down-type VEV `![1 + 2 i, 1 - 2 i, 3]`. -/
def v_d_gauss : Fin 3 → ℂ := ![1 + 2 * Complex.I, 1 - 2 * Complex.I, 3]

/-- Concrete `Z_5` cyclotomic `w_0 * CP`-invariant down-type VEV `![z5Root, star z5Root, 1]`. -/
noncomputable def v_d_z5 : Fin 3 → ℂ := ![z5Root, star z5Root, 1]

/-- Concrete `Z_{30}` cyclotomic `w_0 * CP`-invariant down-type VEV `![-z30Root, -star z30Root, -1]`. -/
noncomputable def v_d_z30 : Fin 3 → ℂ := ![-z30Root, -star z30Root, -1]

private def mkCMat (A B : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => ⟨A i j, B i j⟩

private lemma mkCMat_conjTranspose (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (mkCMat A B)ᴴ = mkCMat Aᵀ (-Bᵀ) := by
  ext i j
  apply Complex.ext <;>
    simp [mkCMat, Matrix.conjTranspose_apply, Complex.conj_re, Complex.conj_im]

private lemma mkCMat_mul (A B C D : Matrix (Fin 3) (Fin 3) ℝ) :
    mkCMat A B * mkCMat C D = mkCMat (A * C - B * D) (A * D + B * C) := by
  ext i j
  apply Complex.ext
  · simp [mkCMat, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [mkCMat, Matrix.mul_apply, Fin.sum_univ_three]; ring

private lemma mkCMat_sub (A B C D : Matrix (Fin 3) (Fin 3) ℝ) :
    mkCMat A B - mkCMat C D = mkCMat (A - C) (B - D) := by
  ext i j
  apply Complex.ext <;> simp [mkCMat]

private lemma real_smul_mkCMat (r : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (r : ℂ) • mkCMat A B = mkCMat (r • A) (r • B) := by
  ext i j
  apply Complex.ext <;> simp [mkCMat, Matrix.smul_apply, smul_eq_mul]

private lemma intCast_eq_mkCMat (M : Matrix (Fin 3) (Fin 3) ℤ) :
    M.map (Int.cast : ℤ → ℂ) = mkCMat (M.map (Int.cast : ℤ → ℝ)) 0 := by
  ext i j
  apply Complex.ext <;> simp [mkCMat]

private lemma mkCMat_cube_trace_im (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.trace ((mkCMat A B) ^ 3)).im =
      Matrix.trace (A * (A * B + B * A) + B * (A * A - B * B)) := by
  rw [pow_three, mkCMat_mul, mkCMat_mul]
  simp [mkCMat, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply]

private def Yu2_int : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, 5, 2;
     1, 4, -5;
     -6, -1, 2]

private def Hu4_int : Matrix (Fin 3) (Fin 3) ℤ :=
  !![33, 12, -13;
     12, 42, -20;
     -13, -20, 41]

private lemma Yu2_int_props_chk :
    Yu2_int * Yu2_intᵀ = Hu4_int ∧ Yu2_int.det = 192 := by
  decide

private lemma yukawaUpC_eq_half_Yu2 :
    yukawaUpC 1 (1 / 2) v_u_witness = ((2⁻¹ : ℝ) : ℂ) • mkCMat (Yu2_int.map (Int.cast : ℤ → ℝ)) 0 := by
  rcases Y1_basis_explicit_chk with ⟨h10, h11, h12, _, _, _⟩
  rcases Y2_basis_explicit_chk with ⟨h20, h21, h22, _, _, _⟩
  have h2Yu : (2 : ℂ) • yukawaUpC 1 (1 / 2) v_u_witness =
      Yu2_int.map (Int.cast : ℤ → ℂ) := by
    unfold yukawaUpC v_u_witness
    rw [Fin.sum_univ_three, h10, h11, h12, h20, h21, h22]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [Yu2_int]; try norm_num)
  rw [← intCast_eq_mkCMat Yu2_int, ← h2Yu, smul_smul,
    show ((2⁻¹ : ℝ) : ℂ) * (2 : ℂ) = 1 by push_cast; norm_num, one_smul]

private lemma yukawaUpC_witness_det :
    (yukawaUpC 1 (1 / 2) v_u_witness).det = 24 := by
  rw [yukawaUpC_eq_half_Yu2, ← intCast_eq_mkCMat Yu2_int, Matrix.det_smul, Fintype.card_fin]
  have hdet : (Yu2_int.map (Int.cast : ℤ → ℂ)).det = 192 := by
    change ((Int.castRingHom ℂ).mapMatrix Yu2_int).det = 192
    rw [← RingHom.map_det (Int.castRingHom ℂ) Yu2_int, Yu2_int_props_chk.2]
    norm_num
  rw [hdet]
  push_cast
  norm_num

private lemma yukawaUpC_witness_Hu :
    yukawaUpC 1 (1 / 2) v_u_witness * (yukawaUpC 1 (1 / 2) v_u_witness)ᴴ =
      ((4⁻¹ : ℝ) : ℂ) • mkCMat (Hu4_int.map (Int.cast : ℤ → ℝ)) 0 := by
  rw [yukawaUpC_eq_half_Yu2, Matrix.conjTranspose_smul, mkCMat_conjTranspose, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.transpose_zero, neg_zero]
  have hstar : star ((2⁻¹ : ℝ) : ℂ) * ((2⁻¹ : ℝ) : ℂ) = ((4⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
    push_cast; norm_num
  rw [mul_comm ((2⁻¹ : ℝ) : ℂ) (star ((2⁻¹ : ℝ) : ℂ)), hstar, mkCMat_mul, mul_zero,
    Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero]
  have hHu4 : Yu2_int.map (Int.cast : ℤ → ℝ) * (Yu2_int.map (Int.cast : ℤ → ℝ))ᵀ =
      Hu4_int.map (Int.cast : ℤ → ℝ) := by
    rw [← intCast_matrix_trans_gen (R := ℝ) Yu2_int,
      ← intCast_matrix_mul_gen (R := ℝ) Yu2_int Yu2_intᵀ, Yu2_int_props_chk.1]
  rw [hHu4]

private def Yd2_re (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-2 + 2 * c, -1 - 3 * c, -2 + 2 * c;
     -1 + c,     -4 * c,      1 + 3 * c;
      2 + 2 * c,  1 - c,     -2 + 2 * c]

private def Yd2_im (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * s, -s,     0;
     3 * s,  0,    -s;
     0,      3 * s, -2 * s]

private def Hd4_re (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![14 - 10 * c + 12 * c ^ 2,   6 - 4 * c + 14 * c ^ 2,  -4 - 10 * c + 14 * c ^ 2;
      6 - 4 * c + 14 * c ^ 2,   12 + 4 * c + 16 * c ^ 2,  -2 - 8 * c + 10 * c ^ 2;
     -4 - 10 * c + 14 * c ^ 2,  -2 - 8 * c + 10 * c ^ 2,  22 - 2 * c - 4 * c ^ 2]

private def Hd4_im (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,                  2 * s + 2 * c * s,    2 * s + 18 * c * s;
    -2 * s - 2 * c * s,  0,                   10 * s + 22 * c * s;
    -2 * s - 18 * c * s, -10 * s - 22 * c * s, 0]

private def C16_re (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -132 + 108 * c + 72 * c ^ 2, 24 - 200 * c + 496 * c ^ 2;
     132 - 108 * c - 72 * c ^ 2, 0, -172 - 60 * c + 760 * c ^ 2;
    -24 + 200 * c - 496 * c ^ 2, 172 + 60 * c - 760 * c ^ 2, 0]

private def C16_im (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4 * s + 420 * c * s,    152 * s + 628 * c * s,   144 * s + 160 * c * s;
     152 * s + 628 * c * s,  448 * s + 928 * c * s,   8 * s + 212 * c * s;
     144 * s + 160 * c * s,  8 * s + 212 * c * s,    -452 * s - 1348 * c * s]

private lemma yukawaDownC_unit_eq_half_mkCMat (c s : ℝ) :
    yukawaDownC 1 (1 / 2) ![(c : ℂ) + (s : ℂ) * Complex.I, (c : ℂ) - (s : ℂ) * Complex.I, 1] =
      ((2⁻¹ : ℝ) : ℂ) • mkCMat (Yd2_re c) (Yd2_im s) := by
  rcases Y1_basis_explicit_chk with ⟨h10, h11, h12, h1d, _, _⟩
  rcases Y2_basis_explicit_chk with ⟨h20, h21, h22, h2d, _, _⟩
  have h2Yd : (2 : ℂ) • yukawaDownC 1 (1 / 2)
      ![(c : ℂ) + (s : ℂ) * Complex.I, (c : ℂ) - (s : ℂ) * Complex.I, 1] =
      mkCMat (Yd2_re c) (Yd2_im s) := by
    unfold yukawaDownC
    rw [Fin.sum_univ_three, h1d 0, h1d 1, h1d 2, h2d 0, h2d 1, h2d 2,
      h10, h11, h12, h20, h21, h22]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      (simp [mkCMat, Yd2_re, Yd2_im]; try ring)
  rw [← h2Yd, smul_smul,
    show ((2⁻¹ : ℝ) : ℂ) * (2 : ℂ) = 1 by push_cast; norm_num, one_smul]

private lemma unit_circle_Yd2_det (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (mkCMat (Yd2_re c) (Yd2_im s)).det = ((40 - 56 * c - 48 * c ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_three]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [mkCMat, Yd2_re, Yd2_im]
    linear_combination (36 - 8 * c) * hcs
  · rw [Complex.ofReal_im]
    simp [mkCMat, Yd2_re, Yd2_im]
    ring

private lemma unit_circle_Hd4_eq (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    Yd2_re c * (Yd2_re c)ᵀ + Yd2_im s * (Yd2_im s)ᵀ = Hd4_re c ∧
    Yd2_im s * (Yd2_re c)ᵀ - Yd2_re c * (Yd2_im s)ᵀ = Hd4_im c s := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three];
       simp [Yd2_re, Yd2_im, Hd4_re];
       first
       | linear_combination 5 * hcs
       | linear_combination 6 * hcs
       | linear_combination -3 * hcs
       | linear_combination 10 * hcs
       | linear_combination 2 * hcs
       | linear_combination 13 * hcs)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three];
       simp [Yd2_re, Yd2_im, Hd4_im]; ring)

private lemma unit_circle_C16_eq (c s : ℝ) :
    Hu4_int.map (Int.cast : ℤ → ℝ) * Hd4_re c - Hd4_re c * Hu4_int.map (Int.cast : ℤ → ℝ) = C16_re c ∧
    Hu4_int.map (Int.cast : ℤ → ℝ) * Hd4_im c s - Hd4_im c s * Hu4_int.map (Int.cast : ℤ → ℝ) = C16_im c s := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three];
       simp [Hu4_int, Hd4_re, C16_re]; ring)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three];
       simp [Hu4_int, Hd4_im, C16_im]; ring)

private lemma unit_circle_C16_cube_trace_im (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    Matrix.trace (C16_re c * (C16_re c * C16_im c s + C16_im c s * C16_re c) +
      C16_im c s * (C16_re c * C16_re c - C16_im c s * C16_im c s)) =
      4096 * (-255 - 807 * c + 894 * c ^ 2 + 1512 * c ^ 3 - 600 * c ^ 4 - 720 * c ^ 5) * s := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, C16_re, C16_im]
  linear_combination (-2079744 * s + 1548288 * c * s + 14330880 * c ^ 2 * s -
    18610176 * c ^ 3 * s) * hcs

private lemma unit_circle_det_and_jarlskog (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    let Yu := yukawaUpC 1 (1 / 2) v_u_witness
    let Yd := yukawaDownC 1 (1 / 2) ![(c : ℂ) + (s : ℂ) * Complex.I, (c : ℂ) - (s : ℂ) * Complex.I, 1]
    (Yu * Yd).det = ((120 - 168 * c - 144 * c ^ 2 : ℝ) : ℂ) ∧
    jarlskogJ Yu Yd = (-255 - 807 * c + 894 * c ^ 2 + 1512 * c ^ 3 - 600 * c ^ 4 - 720 * c ^ 5) * s := by
  intro Yu Yd
  have hdet : (Yu * Yd).det = ((120 - 168 * c - 144 * c ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_mul, yukawaUpC_witness_det]
    rw [show Yd = ((2⁻¹ : ℝ) : ℂ) • mkCMat (Yd2_re c) (Yd2_im s) from yukawaDownC_unit_eq_half_mkCMat c s]
    rw [Matrix.det_smul, Fintype.card_fin, unit_circle_Yd2_det c s hcs]
    push_cast; ring
  have hHd : Yd * Ydᴴ = ((4⁻¹ : ℝ) : ℂ) • mkCMat (Hd4_re c) (Hd4_im c s) := by
    rw [show Yd = ((2⁻¹ : ℝ) : ℂ) • mkCMat (Yd2_re c) (Yd2_im s) from yukawaDownC_unit_eq_half_mkCMat c s]
    rw [Matrix.conjTranspose_smul, mkCMat_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hstar : star ((2⁻¹ : ℝ) : ℂ) * ((2⁻¹ : ℝ) : ℂ) = ((4⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]; push_cast; norm_num
    rw [mul_comm ((2⁻¹ : ℝ) : ℂ) (star ((2⁻¹ : ℝ) : ℂ)), hstar, mkCMat_mul]
    rcases unit_circle_Hd4_eq c s hcs with ⟨hre, him⟩
    rw [Matrix.mul_neg, sub_neg_eq_add, hre, Matrix.mul_neg, neg_add_eq_sub, him]
  have hC : jarlskogComm Yu Yd = ((16⁻¹ : ℝ) : ℂ) • mkCMat (C16_re c) (C16_im c s) := by
    unfold jarlskogComm
    rw [yukawaUpC_witness_Hu, hHd, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, mul_comm ((4⁻¹ : ℝ) : ℂ) ((4⁻¹ : ℝ) : ℂ), ← smul_sub, mkCMat_mul, mkCMat_mul]
    simp only [mul_zero, Matrix.zero_mul, sub_zero, zero_add, add_zero, mkCMat_sub]
    rcases unit_circle_C16_eq c s with ⟨hc_re, hc_im⟩
    rw [hc_re, hc_im, show ((4⁻¹ : ℝ) : ℂ) * ((4⁻¹ : ℝ) : ℂ) = ((16⁻¹ : ℝ) : ℂ) by push_cast; norm_num]
  have hJ : jarlskogJ Yu Yd =
      (-255 - 807 * c + 894 * c ^ 2 + 1512 * c ^ 3 - 600 * c ^ 4 - 720 * c ^ 5) * s := by
    unfold jarlskogJ jarlskogTr
    rw [hC, smul_pow, Matrix.trace_smul, smul_eq_mul,
      show (((16⁻¹ : ℝ) : ℂ) ^ 3) = ((4096⁻¹ : ℝ) : ℂ) by push_cast; norm_num,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      mkCMat_cube_trace_im, unit_circle_C16_cube_trace_im c s hcs]
    ring
  exact ⟨hdet, hJ⟩

private lemma z5_trig_algebra :
    let c5 := Real.cos (2 * Real.pi / 5)
    let s5 := Real.sin (2 * Real.pi / 5)
    z5Root = (c5 : ℂ) + (s5 : ℂ) * Complex.I ∧
    c5 ^ 2 + s5 ^ 2 = 1 ∧
    4 * c5 ^ 2 + 2 * c5 - 1 = 0 ∧
    0 < c5 ∧ c5 < 1 / 2 ∧ 0 < s5 := by
  intro c5 s5
  have hpi : 0 < Real.pi := Real.pi_pos
  have hz : z5Root = (c5 : ℂ) + (s5 : ℂ) * Complex.I := by
    unfold z5Root
    rw [Complex.exp_ofReal_mul_I]
  have hcs : c5 ^ 2 + s5 ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * Real.pi / 5)
  have hc5_pos : 0 < c5 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs5_pos : 0 < s5 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc5_lt1 : c5 < 1 := by
    simpa [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have hz5_ne1 : z5Root ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    rw [hz] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, Complex.one_re] at hre
    linarith
  have hz5_pow5 : z5Root ^ 5 = 1 := by
    unfold z5Root
    rw [← Complex.exp_nat_mul]
    have hexp : ((5 : ℕ) : ℂ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) =
        ((1 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
  have hz5_poly : z5Root ^ 4 + z5Root ^ 3 + z5Root ^ 2 + z5Root + 1 = 0 := by
    have hfac : (z5Root - 1) * (z5Root ^ 4 + z5Root ^ 3 + z5Root ^ 2 + z5Root + 1) =
        z5Root ^ 5 - 1 := by ring
    rw [hz5_pow5, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz5_ne1)
  have hz_inv : z5Root * ((c5 : ℂ) - (s5 : ℂ) * Complex.I) = 1 := by
    rw [hz]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.mul_im,
        Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re]
      linear_combination hcs
    · simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.mul_re,
        Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_im]
      ring
  let w : ℂ := (c5 : ℂ) - (s5 : ℂ) * Complex.I
  have hmul_w2 := congrArg (· * w ^ 2) hz5_poly
  simp only [zero_mul] at hmul_w2
  have hw_eq : (z5Root ^ 4 + z5Root ^ 3 + z5Root ^ 2 + z5Root + 1) * w ^ 2 =
      ((4 * c5 ^ 2 + 2 * c5 - 1 : ℝ) : ℂ) := by
    have h1 : z5Root * w = 1 := hz_inv
    calc (z5Root ^ 4 + z5Root ^ 3 + z5Root ^ 2 + z5Root + 1) * w ^ 2
        = z5Root ^ 2 * (z5Root * w) ^ 2 + z5Root * (z5Root * w) ^ 2 + (z5Root * w) ^ 2 +
            (z5Root * w) * w + w ^ 2 := by ring
      _ = z5Root ^ 2 + z5Root + 1 + w + w ^ 2 := by rw [h1]; ring
      _ = ((4 * c5 ^ 2 + 2 * c5 - 1 : ℝ) : ℂ) := by
          rw [hz, pow_two, pow_two]
          apply Complex.ext
          · simp only [w, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
              Complex.add_im, Complex.sub_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
            linear_combination -2 * hcs
          · simp only [w, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
              Complex.add_re, Complex.sub_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
            ring
  rw [hw_eq] at hmul_w2
  have hquad : 4 * c5 ^ 2 + 2 * c5 - 1 = 0 := Complex.ofReal_eq_zero.mp hmul_w2
  have hc5_lt_half : c5 < 1 / 2 := by nlinarith
  exact ⟨hz, hcs, hquad, hc5_pos, hc5_lt_half, hs5_pos⟩

private lemma z30_trig_bounds :
    let c30 := Real.cos (2 * Real.pi / 30)
    let s30 := Real.sin (2 * Real.pi / 30)
    z30Root = (c30 : ℂ) + (s30 : ℂ) * Complex.I ∧
    c30 ^ 2 + s30 ^ 2 = 1 ∧
    24 / 25 < c30 ∧ c30 ≤ 1 ∧ 0 < s30 := by
  intro c30 s30
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 7 / 2 := by have := Real.pi_lt_d2; linarith
  have hz : z30Root = (c30 : ℂ) + (s30 : ℂ) * Complex.I := by
    unfold z30Root
    rw [Complex.exp_ofReal_mul_I]
  have hcs : c30 ^ 2 + s30 ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * Real.pi / 30)
  have hs30_pos : 0 < s30 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc30_le1 : c30 ≤ 1 := Real.cos_le_one _
  have hsin_half : Real.sin (Real.pi / 30) < 7 / 60 := by
    have hlt := Real.sin_lt (show (0 : ℝ) < Real.pi / 30 by linarith)
    linarith
  have hsin_half_nonneg : 0 ≤ Real.sin (Real.pi / 30) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hcos_dbl : c30 = 1 - 2 * Real.sin (Real.pi / 30) ^ 2 := by
    have h2 : c30 = Real.cos (2 * (Real.pi / 30)) := by
      dsimp only [c30]; congr 1; ring
    rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 30)]
  have hc30_gt : 24 / 25 < c30 := by nlinarith
  exact ⟨hz, hcs, hc30_gt, hc30_le1, hs30_pos⟩

private def YdG_re : Matrix (Fin 3) (Fin 3) ℤ := !![-2, -3, -2; -1, -2, 3; 4, 1, -2]
private def YdG_im : Matrix (Fin 3) (Fin 3) ℤ := !![2, -1, 0; 3, 0, -1; 0, 3, -2]
private def HdG_re : Matrix (Fin 3) (Fin 3) ℤ := !![22, 8, -10; 8, 24, -10; -10, -10, 34]
private def HdG_im : Matrix (Fin 3) (Fin 3) ℤ := !![0, 4, 12; -4, 0, 26; -12, -26, 0]
private def C4G_re : Matrix (Fin 3) (Fin 3) ℤ := !![0, -118, -36; 118, 0, -226; 36, 226, 0]
private def C4G_im : Matrix (Fin 3) (Fin 3) ℤ := !![216, 542, 296; 542, 1136, 118; 296, 118, -1352]

private lemma gaussian_int_mats_chk :
    (YdG_re * YdG_reᵀ + YdG_im * YdG_imᵀ = HdG_re ∧
     YdG_im * YdG_reᵀ - YdG_re * YdG_imᵀ = HdG_im) ∧
    (Hu4_int * HdG_re - HdG_re * Hu4_int = C4G_re ∧
     Hu4_int * HdG_im - HdG_im * Hu4_int = C4G_im) ∧
    Matrix.trace (C4G_re * (C4G_re * C4G_im + C4G_im * C4G_re) +
      C4G_im * (C4G_re * C4G_re - C4G_im * C4G_im)) = -3294720 := by
  decide

private lemma gaussian_CP_witness :
    let Yu := yukawaUpC 1 (1 / 2) v_u_witness
    let YdG := yukawaDownC 1 (1 / 2) v_d_gauss
    (Yu * YdG).det = 96 ∧ (Yu * YdG).det.im = 0 ∧ 0 < (Yu * YdG).det.re ∧
    jarlskogJ Yu YdG = -51480 ∧ jarlskogJ Yu YdG ≠ 0 := by
  intro Yu YdG
  rcases Y1_basis_explicit_chk with ⟨h10, h11, h12, h1d, _, _⟩
  rcases Y2_basis_explicit_chk with ⟨h20, h21, h22, h2d, _, _⟩
  have hYdG : YdG = mkCMat (YdG_re.map (Int.cast : ℤ → ℝ)) (YdG_im.map (Int.cast : ℤ → ℝ)) := by
    have h2 : (2 : ℂ) • YdG =
        (2 : ℂ) • mkCMat (YdG_re.map (Int.cast : ℤ → ℝ)) (YdG_im.map (Int.cast : ℤ → ℝ)) := by
      dsimp only [YdG, yukawaDownC, v_d_gauss]
      rw [Fin.sum_univ_three, h1d 0, h1d 1, h1d 2, h2d 0, h2d 1, h2d 2,
        h10, h11, h12, h20, h21, h22]
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        (simp [mkCMat, YdG_re, YdG_im]; try norm_num)
    have heq := congrArg (((2⁻¹ : ℝ) : ℂ) • ·) h2
    simpa [smul_smul, show ((2⁻¹ : ℝ) : ℂ) * (2 : ℂ) = 1 by push_cast; norm_num] using heq
  have hdetYdG : YdG.det = 4 := by
    rw [hYdG, Matrix.det_fin_three]
    apply Complex.ext <;> (simp [mkCMat, YdG_re, YdG_im]; norm_num)
  have hdetG : (Yu * YdG).det = 96 := by
    rw [Matrix.det_mul, yukawaUpC_witness_det, hdetYdG]
    norm_num
  have hHdG : YdG * YdGᴴ = mkCMat (HdG_re.map (Int.cast : ℤ → ℝ)) (HdG_im.map (Int.cast : ℤ → ℝ)) := by
    rw [hYdG, mkCMat_conjTranspose, mkCMat_mul, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_neg, neg_add_eq_sub]
    have h1 : YdG_re.map (Int.cast : ℤ → ℝ) * (YdG_re.map (Int.cast : ℤ → ℝ))ᵀ +
        YdG_im.map (Int.cast : ℤ → ℝ) * (YdG_im.map (Int.cast : ℤ → ℝ))ᵀ =
        HdG_re.map (Int.cast : ℤ → ℝ) := by
      simp only [← intCast_matrix_trans_gen (R := ℝ), ← intCast_matrix_mul_gen (R := ℝ)]
      ext i j
      have h := congrFun (congrFun gaussian_int_mats_chk.1.1 i) j
      simp [Matrix.add_apply] at h ⊢
      exact_mod_cast h
    have h2 : YdG_im.map (Int.cast : ℤ → ℝ) * (YdG_re.map (Int.cast : ℤ → ℝ))ᵀ -
        YdG_re.map (Int.cast : ℤ → ℝ) * (YdG_im.map (Int.cast : ℤ → ℝ))ᵀ =
        HdG_im.map (Int.cast : ℤ → ℝ) := by
      simp only [← intCast_matrix_trans_gen (R := ℝ), ← intCast_matrix_mul_gen (R := ℝ)]
      ext i j
      have h := congrFun (congrFun gaussian_int_mats_chk.1.2 i) j
      simp [Matrix.sub_apply] at h ⊢
      exact_mod_cast h
    rw [h1, h2]
  have hCG : jarlskogComm Yu YdG =
      ((4⁻¹ : ℝ) : ℂ) • mkCMat (C4G_re.map (Int.cast : ℤ → ℝ)) (C4G_im.map (Int.cast : ℤ → ℝ)) := by
    unfold jarlskogComm
    rw [yukawaUpC_witness_Hu, hHdG, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
      mkCMat_mul, mkCMat_mul]
    simp only [mul_zero, Matrix.zero_mul, sub_zero, zero_add, add_zero, mkCMat_sub]
    have h1 : Hu4_int.map (Int.cast : ℤ → ℝ) * HdG_re.map (Int.cast : ℤ → ℝ) -
        HdG_re.map (Int.cast : ℤ → ℝ) * Hu4_int.map (Int.cast : ℤ → ℝ) =
        C4G_re.map (Int.cast : ℤ → ℝ) := by
      simp only [← intCast_matrix_mul_gen (R := ℝ)]
      ext i j
      have h := congrFun (congrFun gaussian_int_mats_chk.2.1.1 i) j
      simp [Matrix.sub_apply] at h ⊢
      exact_mod_cast h
    have h2 : Hu4_int.map (Int.cast : ℤ → ℝ) * HdG_im.map (Int.cast : ℤ → ℝ) -
        HdG_im.map (Int.cast : ℤ → ℝ) * Hu4_int.map (Int.cast : ℤ → ℝ) =
        C4G_im.map (Int.cast : ℤ → ℝ) := by
      simp only [← intCast_matrix_mul_gen (R := ℝ)]
      ext i j
      have h := congrFun (congrFun gaussian_int_mats_chk.2.1.2 i) j
      simp [Matrix.sub_apply] at h ⊢
      exact_mod_cast h
    rw [h1, h2]
  have hJG : jarlskogJ Yu YdG = -51480 := by
    unfold jarlskogJ jarlskogTr
    rw [hCG, smul_pow, Matrix.trace_smul, smul_eq_mul,
      show (((4⁻¹ : ℝ) : ℂ) ^ 3) = ((64⁻¹ : ℝ) : ℂ) by push_cast; norm_num,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mkCMat_cube_trace_im]
    have htr : Matrix.trace (C4G_re.map (Int.cast : ℤ → ℝ) *
        (C4G_re.map (Int.cast : ℤ → ℝ) * C4G_im.map (Int.cast : ℤ → ℝ) +
          C4G_im.map (Int.cast : ℤ → ℝ) * C4G_re.map (Int.cast : ℤ → ℝ)) +
        C4G_im.map (Int.cast : ℤ → ℝ) *
        (C4G_re.map (Int.cast : ℤ → ℝ) * C4G_re.map (Int.cast : ℤ → ℝ) -
          C4G_im.map (Int.cast : ℤ → ℝ) * C4G_im.map (Int.cast : ℤ → ℝ))) = (-3294720 : ℝ) := by
      have hint := gaussian_int_mats_chk.2.2
      have hmap : ∀ i j : Fin 3, ((Int.cast : ℤ → ℝ) (
          (C4G_re * (C4G_re * C4G_im + C4G_im * C4G_re) +
            C4G_im * (C4G_re * C4G_re - C4G_im * C4G_im)) i j)) =
          (C4G_re.map (Int.cast : ℤ → ℝ) *
            (C4G_re.map (Int.cast : ℤ → ℝ) * C4G_im.map (Int.cast : ℤ → ℝ) +
              C4G_im.map (Int.cast : ℤ → ℝ) * C4G_re.map (Int.cast : ℤ → ℝ)) +
            C4G_im.map (Int.cast : ℤ → ℝ) *
            (C4G_re.map (Int.cast : ℤ → ℝ) * C4G_re.map (Int.cast : ℤ → ℝ) -
              C4G_im.map (Int.cast : ℤ → ℝ) * C4G_im.map (Int.cast : ℤ → ℝ))) i j := by
        intro i j
        simp [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at hint ⊢
      rw [← hmap 0 0, ← hmap 1 1, ← hmap 2 2]
      exact_mod_cast hint
    rw [htr]
    norm_num
  exact ⟨hdetG, by rw [hdetG]; simp, by rw [hdetG]; norm_num, hJG, by rw [hJG]; norm_num⟩

private lemma z5_CP_witness :
    let Yu := yukawaUpC 1 (1 / 2) v_u_witness
    let Yd5 := yukawaDownC 1 (1 / 2) v_d_z5
    (Yu * Yd5).det.im = 0 ∧ 0 < (Yu * Yd5).det.re ∧ jarlskogJ Yu Yd5 < 0 ∧ jarlskogJ Yu Yd5 ≠ 0 := by
  intro Yu Yd5
  rcases z5_trig_algebra with ⟨hz5, hcs5, hquad5, hc5_pos, hc5_lt, hs5_pos⟩
  have hstar5 : star z5Root =
      (Real.cos (2 * Real.pi / 5) : ℂ) - (Real.sin (2 * Real.pi / 5) : ℂ) * Complex.I := by
    rw [hz5, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hYd5_eq : Yd5 = yukawaDownC 1 (1 / 2)
      ![(Real.cos (2 * Real.pi / 5) : ℂ) + (Real.sin (2 * Real.pi / 5) : ℂ) * Complex.I,
        (Real.cos (2 * Real.pi / 5) : ℂ) - (Real.sin (2 * Real.pi / 5) : ℂ) * Complex.I, 1] := by
    dsimp only [Yd5, v_d_z5]
    congr 1
    ext k; fin_cases k
    · exact hz5
    · exact hstar5
    · rfl
  rcases unit_circle_det_and_jarlskog (Real.cos (2 * Real.pi / 5)) (Real.sin (2 * Real.pi / 5)) hcs5 with
    ⟨hdet5_raw, hJ5_raw⟩
  rw [← hYd5_eq] at hdet5_raw hJ5_raw
  have hdet5_simp : (Yu * Yd5).det = ((84 - 96 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := by
    rw [hdet5_raw]
    congr 1
    linear_combination -36 * hquad5
  have hJ5_simp : jarlskogJ Yu Yd5 = -(228 + 498 * Real.cos (2 * Real.pi / 5)) * Real.sin (2 * Real.pi / 5) := by
    rw [hJ5_raw]
    set c5 := Real.cos (2 * Real.pi / 5)
    set s5 := Real.sin (2 * Real.pi / 5)
    linear_combination (-180 * c5 ^ 3 - 60 * c5 ^ 2 + 363 * c5 + 27) * s5 * hquad5
  have hJ5_neg : jarlskogJ Yu Yd5 < 0 := by
    rw [hJ5_simp]
    nlinarith
  exact ⟨by rw [hdet5_simp]; exact Complex.ofReal_im _,
    by rw [hdet5_simp, Complex.ofReal_re]; linarith,
    hJ5_neg, hJ5_neg.ne⟩

private lemma yukawaDownC_neg (c1 c2 : ℝ) (v : Fin 3 → ℂ) :
    yukawaDownC c1 c2 (-v) = -yukawaDownC c1 c2 v := by
  unfold yukawaDownC
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [neg_smul]
  abel

private lemma z30_J_poly_pos (c : ℝ) (hc1 : 24 / 25 < c) (hc2 : c ≤ 1) :
    0 < -255 - 807 * c + 894 * c ^ 2 + 1512 * c ^ 3 - 600 * c ^ 4 - 720 * c ^ 5 := by
  set t := 1 - c
  have ht0 : 0 ≤ t := by linarith
  have ht_le : t ≤ 1 / 25 := by linarith
  have hpoly : -255 - 807 * c + 894 * c ^ 2 + 1512 * c ^ 3 - 600 * c ^ 4 - 720 * c ^ 5 =
      24 + t * (483 - 5370 * t) + t ^ 3 * (8088 - 4200 * t) + 720 * t ^ 5 := by
    dsimp only [t]; ring
  rw [hpoly]
  have h1 : 0 ≤ t * (483 - 5370 * t) := mul_nonneg ht0 (by linarith)
  have h2 : 0 ≤ t ^ 3 * (8088 - 4200 * t) := mul_nonneg (pow_nonneg ht0 3) (by linarith)
  have h3 : 0 ≤ 720 * t ^ 5 := mul_nonneg (by norm_num) (pow_nonneg ht0 5)
  linarith

private lemma z30_CP_witness :
    let Yu := yukawaUpC 1 (1 / 2) v_u_witness
    let Yd30 := yukawaDownC 1 (1 / 2) v_d_z30
    (Yu * Yd30).det.im = 0 ∧ 0 < (Yu * Yd30).det.re ∧ 0 < jarlskogJ Yu Yd30 ∧ jarlskogJ Yu Yd30 ≠ 0 := by
  intro Yu Yd30
  rcases z30_trig_bounds with ⟨hz30, hcs30, hc30_gt, hc30_le1, hs30_pos⟩
  have hstar30 : star z30Root =
      (Real.cos (2 * Real.pi / 30) : ℂ) - (Real.sin (2 * Real.pi / 30) : ℂ) * Complex.I := by
    rw [hz30, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hYd30_eq : Yd30 = -yukawaDownC 1 (1 / 2)
      ![(Real.cos (2 * Real.pi / 30) : ℂ) + (Real.sin (2 * Real.pi / 30) : ℂ) * Complex.I,
        (Real.cos (2 * Real.pi / 30) : ℂ) - (Real.sin (2 * Real.pi / 30) : ℂ) * Complex.I, 1] := by
    have hv30 : v_d_z30 =
        -![(Real.cos (2 * Real.pi / 30) : ℂ) + (Real.sin (2 * Real.pi / 30) : ℂ) * Complex.I,
          (Real.cos (2 * Real.pi / 30) : ℂ) - (Real.sin (2 * Real.pi / 30) : ℂ) * Complex.I, 1] := by
      ext k; fin_cases k
      · dsimp [v_d_z30]; exact congrArg Neg.neg hz30
      · dsimp [v_d_z30]; exact congrArg Neg.neg hstar30
      · rfl
    dsimp only [Yd30]
    rw [hv30, yukawaDownC_neg]
  rcases unit_circle_det_and_jarlskog (Real.cos (2 * Real.pi / 30)) (Real.sin (2 * Real.pi / 30)) hcs30 with
    ⟨hdet30_pos, hJ30_pos⟩
  have hdet30 : (Yu * Yd30).det =
      ((-120 + 168 * Real.cos (2 * Real.pi / 30) + 144 * Real.cos (2 * Real.pi / 30) ^ 2 : ℝ) : ℂ) := by
    rw [hYd30_eq, Matrix.mul_neg, Matrix.det_neg, Fintype.card_fin]
    have hpow : (-1 : ℂ) ^ 3 = -1 := by norm_num
    rw [hpow, neg_one_mul, hdet30_pos]
    push_cast; ring
  have hJ30 : jarlskogJ Yu Yd30 =
      (-255 - 807 * Real.cos (2 * Real.pi / 30) + 894 * Real.cos (2 * Real.pi / 30) ^ 2 +
        1512 * Real.cos (2 * Real.pi / 30) ^ 3 - 600 * Real.cos (2 * Real.pi / 30) ^ 4 -
        720 * Real.cos (2 * Real.pi / 30) ^ 5) * Real.sin (2 * Real.pi / 30) := by
    have hcomm_neg : jarlskogComm Yu Yd30 = jarlskogComm Yu
        (yukawaDownC 1 (1 / 2) ![(Real.cos (2 * Real.pi / 30) : ℂ) + (Real.sin (2 * Real.pi / 30) : ℂ) * Complex.I,
          (Real.cos (2 * Real.pi / 30) : ℂ) - (Real.sin (2 * Real.pi / 30) : ℂ) * Complex.I, 1]) := by
      unfold jarlskogComm
      simp only [hYd30_eq, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    simp only [jarlskogJ, jarlskogTr, hcomm_neg]
    exact hJ30_pos
  have hdet30_re : 0 < (Yu * Yd30).det.re := by
    rw [hdet30, Complex.ofReal_re]
    nlinarith
  have hJ30_gt : 0 < jarlskogJ Yu Yd30 := by
    rw [hJ30]
    exact mul_pos (z30_J_poly_pos _ hc30_gt hc30_le1) hs30_pos
  exact ⟨by rw [hdet30]; exact Complex.ofReal_im _, hdet30_re, hJ30_gt, hJ30_gt.ne'⟩

/-- Explicit Gaussian, `Z_5` cyclotomic, and `Z_{30}` cyclotomic Crystal Nelson-Barr CP witnesses:
each satisfies `(det (Y_u * Y_d)).im = 0`, `0 < (det (Y_u * Y_d)).re`, and `jarlskogJ Y_u Y_d ≠ 0`
simultaneously on the `Z_5` `k_H = 3` / `Z_6` `k_H = 4` Higgs triplet (note: the second `Z_6 x Z_6`
Wilson-line grading `wDTGrade` breaks `w0_A2` on `114/240` `E_8` roots and projects out
`hD_z5 0, 1`, so `w_0 * CP` operates on the `Z_5`/`Z_6` Higgs triplet before `W`-projection). -/
theorem crystal_nelson_barr_CP_witnesses :
    let Yu := yukawaUpC 1 (1 / 2) v_u_witness
    let YdG := yukawaDownC 1 (1 / 2) v_d_gauss
    let Yd5 := yukawaDownC 1 (1 / 2) v_d_z5
    let Yd30 := yukawaDownC 1 (1 / 2) v_d_z30
    ((Yu * YdG).det = 96 ∧ (Yu * YdG).det.im = 0 ∧ 0 < (Yu * YdG).det.re ∧
      jarlskogJ Yu YdG = -51480 ∧ jarlskogJ Yu YdG ≠ 0) ∧
    ((Yu * Yd5).det.im = 0 ∧ 0 < (Yu * Yd5).det.re ∧ jarlskogJ Yu Yd5 < 0 ∧ jarlskogJ Yu Yd5 ≠ 0) ∧
    ((Yu * Yd30).det.im = 0 ∧ 0 < (Yu * Yd30).det.re ∧ 0 < jarlskogJ Yu Yd30 ∧ jarlskogJ Yu Yd30 ≠ 0) :=
  ⟨gaussian_CP_witness, z5_CP_witness, z30_CP_witness⟩


/-! ## §4 Headline Bundled Theorem & Axiom Verification -/

/-- **Headline Theorem (`Z5Z6Orbifold_DoubletTriplet_GSAxion_And_CrystalNelsonBarrCP`, `shape, not a result`):**
1. Affine `E_9` `Z_5` (`s = (0,0,0,0,0,1,0,0; 1)`) and `Z_6` (`s = (0,0,0,0,0,1,0,0; 2)`) Kac
   orbifold sector classification (`Ten.C9 *ᵥ Ten.delta9 = 0`, Kac orders `5` and `6`, `Z_5`
   sectors `0..4` of sizes `(46, 51, 46, 46, 51)` with `z5Sector 1` permutation-equal to
   `copyList3 ++ a3FamNeg4Roots3`, disjoint from `copy4` and `copyList4.map Neg.neg`, and `192`
   valid `E_8` Yukawa triples in `z5YukawaTriples`; `Z_6` sectors `0..5` of sizes
   `(46, 48, 33, 32, 33, 48)` with `z6Sector 1` permutation-equal to `copyList3` and `z6Sector 3`
   permutation-equal to `copy4 ++ copy4.map Neg.neg`), plus `E_{10}`'s order-`5` `D_5`-fixing
   `A_4` Coxeter element `wA4` cycling `copy1 -> copy2 -> copy3` and keeping `copyList3` and
   `copy4` in disjoint `5`-orbits.
2. Exact `Z_6 x Z_6` Doublet-Triplet Splitting witness (`W = (1, 1, 1, 1, 3) mod 6` from
   `wDTDual`): `d5RootsList` permutation-partitioned as `smGauge8 ++ d5Leptoquark12 ++ d5Slab5_20`
   (`8 + 12 + 20`), `(0, 0)` permutation-equal to `smGauge8` (`8` roots, `0` `d5Leptoquark12`,
   `0` `d5Slab5_20`, `0` `a3Roots12`), `k_1 = 1` summing to `48` `copyList3` roots across `k_2`,
   `k_1 = 3` summing to `32` `copy4 ++ copy4.map Neg.neg` roots across `k_2` (note `(1, 0)` holds
   `6` of the `48` chiral roots, so keeping all `48` light relies on twisted-sector / Wilson-line
   zero-mode shifts rather than `W = 0 mod 6`), `(4, 0)` holding `5` roots with `4` `higgs24_TG`
   (`2` `sixY = 3`, `2` `sixY = -3`), `1` SM-singlet root `theta = (2,3,4,6,5,4,3,2)` in
   `a3FamPos4Roots3`, `0` `coltrip36`, and `0` `-copy4`, and misaligned `huDT`, `hdDT` in `(4, 0)`
   (`hdDT ≠ -huDT`, distinct triples, `yukawa3 huDT 8 5 *ᵥ ![1, 0, 0] = 0`,
   `yukawa3 hdDT 11 7 *ᵥ ![1, 0, 0] ≠ 0`).
3. Dark matter census: Kac-Moody levels `(1, 1, 5/3, 5/2, 1)`, `Z_6` `k = 1` having
   `A_3 = A_2 = A_1 = A_X / k_X = 6`, `E / N = 8 / 3`, `A_{A2} = 8 ≠ 6`, while `Z_5` `k = 1` achieves
   universal `A_3 = A_2 = A_1 = A_X / k_X = A_{A2} = 6` and `E / N = 8 / 3` (via `a3FamNeg4Roots3`
   with `r 5 = -4 ≡ 1 mod 5`); exact `E_8` `nu^c_4` instability (`6 + 3 = 9` two-body and `60`
   three-body `ℤ^8` root-sum channels, with additive homomorphism conservation stated explicitly on
   the `60` three-body channels); and `E_{10}` `alpha9_10` (`nrmE 10 = 2`,
   `IsRoot (cartanE 10)`, `alpha9_10 9 = 1`, orthogonal to all `E_8` roots and unreachable by any
   `ℤ`-linear combination of `L = 0` vectors).
4. Antimatter and Strong CP: universal `1`-step skew-symmetric `A.det = 0`, `B.det = 0`,
   `jarlskogTr A B = 0`, and `jarlskogJ A B = 0` no-go over `ℂ`; `W(A_2^{(7,8)})` longest-element
   `w0_A2` action and `P_w0` conjugation on both `1`-step and `2`-step `E_8` Yukawa basis matrices;
   universal Crystal Nelson-Barr `P_w0_C * Y_dᵀ * P_w0_C = Y_d.map (starRingEnd ℂ)`,
   `P_w0_C * Y_dᴴ * P_w0_C = Y_d`, and `(Y_u * Y_d).det.im = 0` theorem; and explicit Gaussian
   (`v_d_gauss`), `Z_5` (`v_d_z5`), and `Z_{30}` (`v_d_z30`) witnesses with `(det (Y_u * Y_d)).im = 0`,
   `0 < (det (Y_u * Y_d)).re`, and `jarlskogJ Y_u Y_d ≠ 0`. -/
theorem Z5Z6Orbifold_DoubletTriplet_GSAxion_And_CrystalNelsonBarrCP :
    ((Ten.C9 *ᵥ Ten.delta9 = 0 ∧
        (∑ i : Fin 9, Ten.delta9 i * kacS5 i) = 5 ∧
        (∑ i : Fin 9, Ten.delta9 i * kacS6 i) = 6 ∧
        (∀ r : Fin 8 → ℤ, (∑ i : Fin 8, kacS5 i.castSucc * r i) % 5 = z5Grade r) ∧
        (∀ r : Fin 8 → ℤ, (∑ i : Fin 8, kacS6 i.castSucc * r i) % 6 = z6Grade r)) ∧
      ((z5Sector 0).length = 46 ∧ (z5Sector 1).length = 51 ∧ (z5Sector 2).length = 46 ∧
        (z5Sector 3).length = 46 ∧ (z5Sector 4).length = 51 ∧
        List.Perm (z5Sector 0) (d5RootsList ++ a2_78_Roots6) ∧
        List.Perm (z5Sector 1) (copyList3 ++ a3FamNeg4Roots3) ∧
        (∀ r ∈ z5Sector 1, r ∉ EdgeAxes.copy4 ∧ r ∉ copyList4.map Neg.neg) ∧
        List.Perm (z5Sector 2) (EdgeAxes.copy4 ++ higgs24Pos ++ coltripPos18) ∧
        List.Perm (z5Sector 3) (EdgeAxes.copy4.map Neg.neg ++ higgs24Neg ++ coltripNeg18) ∧
        List.Perm (z5Sector 4) (copyList3.map Neg.neg ++ a3FamPos4Roots3) ∧
        (∀ r ∈ z5Sector 1, -r ∈ z5Sector 4) ∧
        z5YukawaTriples.length = 192 ∧
        (∀ t ∈ z5YukawaTriples,
          t.1 ∈ copyList3 ∧ t.2.1 ∈ copyList3 ∧ t.2.2 ∈ higgs24Neg ∧
          t.1 + t.2.1 + t.2.2 = 0)) ∧
      ((z6Sector 0).length = 46 ∧ (z6Sector 1).length = 48 ∧ (z6Sector 2).length = 33 ∧
        (z6Sector 3).length = 32 ∧ (z6Sector 4).length = 33 ∧ (z6Sector 5).length = 48 ∧
        List.Perm (z6Sector 0) (d5RootsList ++ a2_78_Roots6) ∧
        List.Perm (z6Sector 1) copyList3 ∧
        List.Perm (z6Sector 3) (EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) ∧
        List.Perm (z6Sector 4) (higgs24Neg ++ coltripNeg18 ++ a3FamPos4Roots3) ∧
        List.Perm (z6Sector 5) (copyList3.map Neg.neg)) ∧
      ((∀ v : Fin 10 → ℤ, wA4^[5] v = v) ∧
        (wA4_mat ^ 5 = 1 ∧ wA4_mat ^ 1 ≠ 1 ∧ wA4_mat ^ 2 ≠ 1 ∧ wA4_mat ^ 3 ≠ 1 ∧ wA4_mat ^ 4 ≠ 1) ∧
        (∀ u v : Fin 10 → ℤ, pairE 10 (wA4 u) (wA4 v) = pairE 10 u v) ∧
        (∀ d ∈ d5RootsList, wA4 (embed10 d) = embed10 d) ∧
        (∀ r ∈ EdgeAxes.copy1, ∃ r2 ∈ EdgeAxes.copy2, wA4 (embed10 r) = embed10 r2) ∧
        (∀ r ∈ EdgeAxes.copy1, ∃ r3 ∈ EdgeAxes.copy3, wA4^[2] (embed10 r) = embed10 r3) ∧
        (∀ r ∈ copyList3, ∀ r4 ∈ EdgeAxes.copy4, ∀ k m : ℕ,
          wA4^[k] (embed10 r) ≠ wA4^[m] (embed10 r4)))) ∧
    ((∀ r : Fin 8 → ℤ, pair8 wDTDual r % 6 = wDTGrade r) ∧
      (coltrip36.length = 36 ∧ d5Leptoquark12.length = 12 ∧ d5Slab5_20.length = 20 ∧
        smGauge8.length = 8 ∧
        List.Perm d5RootsList (smGauge8 ++ d5Leptoquark12 ++ d5Slab5_20)) ∧
      ((z6x6Sector 0 0).length = 8 ∧
        List.Perm (z6x6Sector 0 0) smGauge8 ∧
        (∀ r ∈ d5Leptoquark12, r ∉ z6x6Sector 0 0) ∧
        (∀ r ∈ d5Slab5_20, r ∉ z6x6Sector 0 0) ∧
        (∀ r ∈ a3Roots12, r ∉ z6x6Sector 0 0)) ∧
      ((z6Sector 1).length = 48 ∧ List.Perm (z6Sector 1) copyList3 ∧
        ((List.finRange 6).map fun k2 => (z6x6Sector 1 (k2.val : ℤ)).length).sum = 48 ∧
        (z6Sector 3).length = 32 ∧ List.Perm (z6Sector 3) (EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) ∧
        ((List.finRange 6).map fun k2 => (z6x6Sector 3 (k2.val : ℤ)).length).sum = 32) ∧
      ((z6x6Sector 4 0).length = 5 ∧
        ((z6x6Sector 4 0).filter fun r => decide (r ∈ higgs24_TG)).length = 4 ∧
        ((z6x6Sector 4 0).filter fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = 3)).length = 2 ∧
        ((z6x6Sector 4 0).filter fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = -3)).length = 2 ∧
        ((z6x6Sector 4 0).filter fun r => decide (r ∈ coltrip36)).length = 0 ∧
        ((z6x6Sector 4 0).filter fun r => decide (-r ∈ EdgeAxes.copy4)).length = 0) ∧
      (huDT ∈ z6x6Sector 4 0 ∧ hdDT ∈ z6x6Sector 4 0 ∧
        qT3L huDT = -1 / 2 ∧ qY huDT = 1 / 2 ∧
        qT3L hdDT = 1 / 2 ∧ qY hdDT = -1 / 2 ∧
        hdDT ≠ -huDT ∧
        (hdDT 5, hdDT 6, hdDT 7) ≠ (huDT 5, huDT 6, huDT 7) ∧
        yukawa3 huDT 8 5 *ᵥ ![1, 0, 0] = 0 ∧
        yukawa3 hdDT 11 7 *ᵥ ![1, 0, 0] ≠ 0)) ∧
    (((2 * pairQ hT3c hT3c = 1 ∧ 2 * pairQ hT3L hT3L = 1 ∧
        2 * pairQ hY hY = 5 / 3 ∧ 2 * pairQ hX hX = 5 / 2 ∧
        2 * pairQ hT3fam hT3fam = 1) ∧
      (v5Anomaly qT3c (z6Sector 1) = 6 ∧
        v5Anomaly qT3L (z6Sector 1) = 6 ∧
        (3 / 5 : ℚ) * v5Anomaly qY (z6Sector 1) = 6 ∧
        (2 / 5 : ℚ) * v5Anomaly qX (z6Sector 1) = 6 ∧
        v5Anomaly qT3fam (z6Sector 1) = 8 ∧
        v5Anomaly qT3fam (z6Sector 1) ≠ 6 ∧
        v5Anomaly qEM (z6Sector 1) = 16 ∧
        v5Anomaly qEM (z6Sector 1) / v5Anomaly qT3c (z6Sector 1) = 8 / 3) ∧
      (v5Anomaly qT3c (z5Sector 1) = 6 ∧
        v5Anomaly qT3L (z5Sector 1) = 6 ∧
        (3 / 5 : ℚ) * v5Anomaly qY (z5Sector 1) = 6 ∧
        (2 / 5 : ℚ) * v5Anomaly qX (z5Sector 1) = 6 ∧
        v5Anomaly qT3fam (z5Sector 1) = 6 ∧
        v5Anomaly qEM (z5Sector 1) = 16 ∧
        v5Anomaly qEM (z5Sector 1) / v5Anomaly qT3c (z5Sector 1) = 8 / 3)) ∧
      (nu4TwoBodyHChannels.length = 6 ∧
        nu4TwoBodyA3Channels.length = 3 ∧
        nu4TwoBodyHChannels.length + nu4TwoBodyA3Channels.length = 9 ∧
        (∀ p ∈ nu4TwoBodyHChannels,
          p.1 ∈ copyList3.map Neg.neg ∧ p.2 ∈ higgs24Neg ∧ p.1 + p.2 = r_nu4) ∧
        (∀ p ∈ nu4TwoBodyA3Channels,
          p.1 ∈ copyList3 ∧ p.2 ∈ a3FamNeg4Roots3 ∧ p.1 + p.2 = r_nu4) ∧
        nu4ThreeBodyChannels.length = 60 ∧
        (∀ t ∈ nu4ThreeBodyChannels,
          t.1 ∈ EdgeAxes.copy1.map Neg.neg ∧ t.2.1 ∈ EdgeAxes.copy2.map Neg.neg ∧
          t.2.2 ∈ EdgeAxes.copy3.map Neg.neg ∧ t.1 + t.2.1 + t.2.2 = r_nu4) ∧
        (∀ {A : Type*} [AddCommMonoid A] (φ : (Fin 8 → ℤ) →+ A),
          ∀ t ∈ nu4ThreeBodyChannels, φ r_nu4 = φ t.1 + φ t.2.1 + φ t.2.2)) ∧
      (nrmE 10 alpha9_10 = 2 ∧
        IsRoot (cartanE 10) alpha9_10 ∧
        alpha9_10 9 = 1 ∧
        (∀ r : Fin 8 → ℤ, pairE 10 alpha9_10 (embed10 r) = 0) ∧
        (∀ r ∈ e8Roots, pairE 10 alpha9_10 (embed10 r) = 0) ∧
        (∀ {ι : Type*} (S : Finset ι) (c : ι → ℤ) (v : ι → (Fin 10 → ℤ)),
          (∀ i ∈ S, (v i) 9 = 0) →
          (∑ i ∈ S, c i • v i) 9 = 0 ∧
          ∑ i ∈ S, c i • v i ≠ alpha9_10 ∧
          ((∑ i ∈ S, c i • v i) 9 : ZMod 2) ≠ (alpha9_10 9 : ZMod 2)))) ∧
    ((∀ A B : Matrix (Fin 3) (Fin 3) ℂ, Aᵀ = -A → Bᵀ = -B →
        A.det = 0 ∧ B.det = 0 ∧ jarlskogTr A B = 0 ∧ jarlskogJ A B = 0) ∧
      ((∀ d ∈ d5RootsList, w0_A2 d = d) ∧
        (∀ r ∈ EdgeAxes.copy1, w0_A2 r ∈ EdgeAxes.copy3) ∧
        (∀ r ∈ EdgeAxes.copy2, w0_A2 r ∈ EdgeAxes.copy2) ∧
        (∀ r ∈ EdgeAxes.copy3, w0_A2 r ∈ EdgeAxes.copy1) ∧
        (∀ r ∈ EdgeAxes.copy4, w0_A2 r ∈ EdgeAxes.copy4) ∧
        (w0_A2 (hU_z5 0) = hU_z5 1 ∧ w0_A2 (hU_z5 1) = hU_z5 0 ∧ w0_A2 (hU_z5 2) = hU_z5 2) ∧
        (w0_A2 (hD_z5 0) = hD_z5 1 ∧ w0_A2 (hD_z5 1) = hD_z5 0 ∧ w0_A2 (hD_z5 2) = hD_z5 2)) ∧
      (P_w0 * P_w0 = 1 ∧ P_w0ᵀ = P_w0 ∧ P_w0.det = 1) ∧
      ((P_w0 * (Y1_uBasis 0)ᵀ * P_w0 = Y1_uBasis 1 ∧
        P_w0 * (Y1_uBasis 1)ᵀ * P_w0 = Y1_uBasis 0 ∧
        P_w0 * (Y1_uBasis 2)ᵀ * P_w0 = Y1_uBasis 2) ∧
       (P_w0 * (Y1_dBasis 0)ᵀ * P_w0 = Y1_dBasis 1 ∧
        P_w0 * (Y1_dBasis 1)ᵀ * P_w0 = Y1_dBasis 0 ∧
        P_w0 * (Y1_dBasis 2)ᵀ * P_w0 = Y1_dBasis 2)) ∧
      ((P_w0 * (Y2_uBasis 0)ᵀ * P_w0 = Y2_uBasis 1 ∧
        P_w0 * (Y2_uBasis 1)ᵀ * P_w0 = Y2_uBasis 0 ∧
        P_w0 * (Y2_uBasis 2)ᵀ * P_w0 = Y2_uBasis 2) ∧
       (P_w0 * (Y2_dBasis 0)ᵀ * P_w0 = Y2_dBasis 1 ∧
        P_w0 * (Y2_dBasis 1)ᵀ * P_w0 = Y2_dBasis 0 ∧
        P_w0 * (Y2_dBasis 2)ᵀ * P_w0 = Y2_dBasis 2)) ∧
      (∀ (c1 c2 : ℝ) (v_u v_d : Fin 3 → ℂ),
        (∀ k : Fin 3, (v_u k).im = 0) →
        v_d 1 = star (v_d 0) → (v_d 2).im = 0 →
        let Yu := yukawaUpC c1 c2 v_u
        let Yd := yukawaDownC c1 c2 v_d
        P_w0_C * Ydᵀ * P_w0_C = Yd.map (starRingEnd ℂ) ∧
        P_w0_C * Ydᴴ * P_w0_C = Yd ∧
        Yu.det.im = 0 ∧ Yd.det.im = 0 ∧ (Yu * Yd).det.im = 0) ∧
      (let Yu := yukawaUpC 1 (1 / 2) v_u_witness
       let YdG := yukawaDownC 1 (1 / 2) v_d_gauss
       let Yd5 := yukawaDownC 1 (1 / 2) v_d_z5
       let Yd30 := yukawaDownC 1 (1 / 2) v_d_z30
       ((Yu * YdG).det = 96 ∧ (Yu * YdG).det.im = 0 ∧ 0 < (Yu * YdG).det.re ∧
         jarlskogJ Yu YdG = -51480 ∧ jarlskogJ Yu YdG ≠ 0) ∧
       ((Yu * Yd5).det.im = 0 ∧ 0 < (Yu * Yd5).det.re ∧ jarlskogJ Yu Yd5 < 0 ∧ jarlskogJ Yu Yd5 ≠ 0) ∧
       ((Yu * Yd30).det.im = 0 ∧ 0 < (Yu * Yd30).det.re ∧ 0 < jarlskogJ Yu Yd30 ∧ jarlskogJ Yu Yd30 ≠ 0))) := by
  rcases affine_E9_Z5_Z6_kac_orbifold_classification with ⟨hkac, hz5, hz6⟩
  rcases W_A2_78_w0_conjugation_on_E8_yukawas with ⟨hw0, hPw0, hY1, hY2⟩
  exact ⟨⟨hkac, hz5, hz6, E10_wA4_order_five_and_disjoint_orbits⟩,
    Z6xZ6_doublet_triplet_splitting_and_ckm_misalignment,
    ⟨Z5_Z6_green_schwarz_axion_universality, E8_nuc4_decay_nogo, E10_alpha9_singlet_stability⟩,
    ⟨skew3_jarlskog_vanishes_identically, hw0, hPw0, hY1, hY2,
     crystal_nelson_barr_real_det_theorem, crystal_nelson_barr_CP_witnesses⟩⟩

/-! ## Axiom verification -/

#print axioms Z5Z6Orbifold_DoubletTriplet_GSAxion_And_CrystalNelsonBarrCP

end Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP
