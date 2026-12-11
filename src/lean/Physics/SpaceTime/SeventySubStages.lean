import Mathlib
import Physics.SpaceTime.SpaceTimeNullLinks
import Physics.SpaceTime.NullLinksAllStoreys

/-!
# Seventy quaternion sub-stages inside `E_{16}`

**Records:** CRY-901
**Shows:**
- §1 `e16Links`, `e16Links_orth_E8`, `e16Links_null`, `e16Links_gram`, `e16Links_det`: the eight null links `nLink 7 : Fin 8 → Fin 16 → ℤ` are `cartanE 16`-orthogonal to all 8 `E8` simple roots, each pairs to `0` with itself, and they have Gram matrix `1 - J_8` with determinant `-7`.
- §2 `allKinds`, `allKinds_card_70`, `subsetGram`, `subsetGram_eq_N`, `det_subsetGram`, `det_four_link_substage`: there are `70` four-element subsets `S ⊆ Fin 8`; every `4`-subset (indexed via subtype `Matrix S S ℤ`) has Gram matrix `1 - J_4` and determinant `-3`.
- §3 `overlapClass`, `overlap_counts`, `other_overlap_counts`: against `ours = {0, 1, 2, 3}`, the 70 kinds split by `(ours ∩ S).card` as `(4 ↦ 1, 3 ↦ 16, 2 ↦ 36, 1 ↦ 16, 0 ↦ 1)` (other 69 kinds: `16, 36, 16, 1`).
- §4 `linkVec`, `recoverLinkCoeff`, `linkVec_injective`, `inter_sublattice_exact`, `inter_sublattice_in_M7`, `subsetFormReal_eq_N`, `inter_signature_k3`, `inter_signature_k2`, `inter_null_k1`, `inter_point_k0`: `e16Links` is `ℤ`-linearly independent in `Fin 16 → ℤ` (`linkVec` injective via explicit left inverse.
- §5 `copyOfPlace`, `place_in_unique_copy_per_kind`, `copies_intersect_iff`, `bridge_parallel_copy_iff`, `parallel_bridge_counts_link5`: every place `p : Fin 8 → ℤ` lies in `70` copies (`1` per kind); two copies intersect iff they agree outside `S₁ ∪ S₂`; a kind `S` has a copy meeting two parallel copies of `ours`.
**Does not show:**
- The `E_{16}` Cartan matrix `cartanE 16` in Bourbaki order and the choice of all `C(8, 4) = 70` four-link subsets as sub-stages, with `ours = {0, 1, 2, 3}` (1-based `{1, 2, 3, 4}`).
- Saturation of `e16Links` in `E_8^⊥` (`E_8^⊥ = span_ℤ(e16Links)`, explicitly noted as unproved for `d ≠ 3` in `SpaceTimeNullLinks`).
- Dynamics, walks, or gravity counts across the 70 kinds (exploratory Part A2–A7).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.SeventySubStages

open Matrix Finset
open Physics.SpaceTime.SpaceTimeNullLinks (nLink nLink_orth_E8 nLink_pair nLink_null linkGramD
  linkGramD_eq det_linkGramD e8Root)
open Physics.Particles.E10126AndE11E12GravityLine (cartanE pairE)
open Physics.SpaceTime.NullLinksAllStoreys (N det_N space_pos time_neg interval_formula w)

/-! ## §1 The eight null links of `E_{16}` orthogonal to `E_8` -/

/-- The eight forward null links of `E_{16}` orthogonal to `E_8`. -/
def e16Links : Fin 8 → Fin 16 → ℤ := nLink 7

theorem e16Links_orth_E8 (j : Fin 8) (k : Fin 8) :
    pairE 16 (e16Links j) (e8Root 7 k) = 0 :=
  nLink_orth_E8 7 j k

theorem e16Links_null (j : Fin 8) :
    pairE 16 (e16Links j) (e16Links j) = 0 :=
  nLink_null 7 j

theorem e16Links_gram : linkGramD 7 = N ℤ :=
  linkGramD_eq 7

theorem e16Links_det : (linkGramD 7).det = -7 :=
  det_linkGramD 7

/-! ## §2 All `C(8, 4) = 70` four-link sub-stages, each with Gram `1 - J_4` and `det = -3` -/

/-- The finite set of all four-element subsets of `Fin 8`. -/
def allKinds : Finset (Finset (Fin 8)) := Finset.powersetCard 4 Finset.univ

theorem allKinds_card_70 : allKinds.card = 70 := by decide

/-- Our sub-stage `{0, 1, 2, 3}` (1-based `{1, 2, 3, 4}`). -/
def ours : Finset (Fin 8) := {0, 1, 2, 3}

theorem ours_mem_allKinds : ours ∈ allKinds := by decide

/-- Gram matrix on any finite subset `S : Finset (Fin 8)` indexed by `↥S`. -/
def subsetGram (S : Finset (Fin 8)) : Matrix S S ℤ :=
  Matrix.of fun i j => pairE 16 (e16Links i.1) (e16Links j.1)

theorem subsetGram_eq_N (S : Finset (Fin 8)) :
    subsetGram S = (N ℤ : Matrix S S ℤ) := by
  ext i j
  simp only [subsetGram, Matrix.of_apply, e16Links, N,
    Physics.SpaceTime.NullLinksAllStoreys.J, Matrix.sub_apply, Matrix.one_apply]
  have hp : pairE (9 + 7) (nLink 7 i.1) (nLink 7 j.1) = if i.1 = j.1 then 0 else -1 :=
    nLink_pair 7 i.1 j.1
  change pairE (9 + 7) (nLink 7 i.1) (nLink 7 j.1) = (if i = j then 1 else 0) - 1
  rw [hp]
  by_cases h : i = j
  · subst h; simp
  · have hval : i.1 ≠ j.1 := fun heq => h (Subtype.ext heq)
    simp [h, hval]

theorem det_subsetGram (S : Finset (Fin 8)) :
    (subsetGram S).det = 1 - (S.card : ℤ) := by
  rw [subsetGram_eq_N, det_N]
  simp

theorem det_four_link_substage (S : Finset (Fin 8)) (hS : S ∈ allKinds) :
    (subsetGram S).det = -3 := by
  have hc : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
  rw [det_subsetGram, hc]
  norm_num

/-! ## §3 Overlap classes `(1, 16, 36, 16, 1)` against `ours` -/

/-- The subset of `allKinds` sharing exactly `k` links with `ours`. -/
def overlapClass (k : ℕ) : Finset (Finset (Fin 8)) :=
  allKinds.filter fun S => (ours ∩ S).card = k

theorem overlap_counts :
    (overlapClass 4).card = 1 ∧
    (overlapClass 3).card = 16 ∧
    (overlapClass 2).card = 36 ∧
    (overlapClass 1).card = 16 ∧
    (overlapClass 0).card = 1 := by
  decide

theorem other_overlap_counts :
    (allKinds.erase ours).card = 69 ∧
    ((allKinds.erase ours).filter fun S => (ours ∩ S).card = 3).card = 16 ∧
    ((allKinds.erase ours).filter fun S => (ours ∩ S).card = 2).card = 36 ∧
    ((allKinds.erase ours).filter fun S => (ours ∩ S).card = 1).card = 16 ∧
    ((allKinds.erase ours).filter fun S => (ours ∩ S).card = 0).card = 1 := by
  decide

/-! ## §4 Intersection sub-lattices, Gram forms, and signatures -/

/-- Coordinate embedding of link coefficients `a : Fin 8 → ℤ` into `M_7 ⊂ E_{16}`. -/
def linkVec (a : Fin 8 → ℤ) : Fin 16 → ℤ :=
  ∑ j : Fin 8, a j • e16Links j

/-- `a` is supported on `S : Finset (Fin 8)`. -/
def SupportedOn (S : Finset (Fin 8)) (a : Fin 8 → ℤ) : Prop :=
  ∀ i : Fin 8, i ∉ S → a i = 0

/-- Left inverse recovering link coefficients `a : Fin 8 → ℤ` from `linkVec a : Fin 16 → ℤ`
on tail coordinates `8..15`. -/
def recoverLinkCoeff (v : Fin 16 → ℤ) (j : Fin 8) : ℤ :=
  if h : j.val < 7 then v ⟨8 + j.val, by omega⟩ - v ⟨9 + j.val, by omega⟩
  else v 15

theorem recover_linkVec (a : Fin 8 → ℤ) (j : Fin 8) :
    recoverLinkCoeff (linkVec a) j = a j := by
  fin_cases j <;>
    simp [recoverLinkCoeff, linkVec, Fin.sum_univ_eight, e16Links, nLink]

theorem linkVec_injective : Function.Injective linkVec := by
  intro a₁ a₂ h
  funext j
  rw [← recover_linkVec a₁ j, ← recover_linkVec a₂ j, h]

/-- Exact intersection of two link-coordinate sub-lattices equals support on `S₁ ∩ S₂`. -/
theorem inter_sublattice_exact (S₁ S₂ : Finset (Fin 8)) (a : Fin 8 → ℤ) :
    (SupportedOn S₁ a ∧ SupportedOn S₂ a) ↔ SupportedOn (S₁ ∩ S₂) a := by
  constructor
  · rintro ⟨h1, h2⟩ i hi
    rw [Finset.mem_inter, not_and_or] at hi
    rcases hi with hi1 | hi2
    · exact h1 i hi1
    · exact h2 i hi2
  · intro h12
    refine ⟨fun i hi => h12 i ?_, fun i hi => h12 i ?_⟩
    · exact fun hmem => hi (Finset.mem_inter.mp hmem).1
    · exact fun hmem => hi (Finset.mem_inter.mp hmem).2

/-- Exact `ℤ`-sublattice intersection inside `Fin 16 → ℤ`: a vector lies in both
`span_ℤ(S₁)` and `span_ℤ(S₂)` in `M_7 ⊂ E_{16}` iff it lies in `span_ℤ(S₁ ∩ S₂)`. -/
theorem inter_sublattice_in_M7 (S₁ S₂ : Finset (Fin 8)) (v : Fin 16 → ℤ) :
    ((∃ a₁ : Fin 8 → ℤ, SupportedOn S₁ a₁ ∧ linkVec a₁ = v) ∧
     (∃ a₂ : Fin 8 → ℤ, SupportedOn S₂ a₂ ∧ linkVec a₂ = v)) ↔
      (∃ a : Fin 8 → ℤ, SupportedOn (S₁ ∩ S₂) a ∧ linkVec a = v) := by
  constructor
  · rintro ⟨⟨a₁, h1, hv1⟩, ⟨a₂, h2, hv2⟩⟩
    have ha : a₁ = a₂ := linkVec_injective (hv1.trans hv2.symm)
    subst ha
    exact ⟨a₁, (inter_sublattice_exact S₁ S₂ a₁).mp ⟨h1, h2⟩, hv1⟩
  · rintro ⟨a, h12, hv⟩
    have ⟨h1, h2⟩ := (inter_sublattice_exact S₁ S₂ a).mpr h12
    exact ⟨⟨a, h1, hv⟩, ⟨a, h2, hv⟩⟩

/-- Real quadratic form on `S : Finset (Fin 8)` induced by `cartanE 16` on `e16Links`. -/
noncomputable def subsetFormReal (S : Finset (Fin 8)) (a : S → ℝ) : ℝ :=
  a ⬝ᵥ ((subsetGram S).map (Int.castRingHom ℝ) *ᵥ a)

theorem subsetFormReal_eq_N (S : Finset (Fin 8)) (a : S → ℝ) :
    subsetFormReal S a = a ⬝ᵥ ((N ℝ : Matrix S S ℝ) *ᵥ a) := by
  unfold subsetFormReal
  rw [subsetGram_eq_N]
  have hmap : (N ℤ : Matrix S S ℤ).map (Int.castRingHom ℝ) = (N ℝ : Matrix S S ℝ) := by
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, N, Physics.SpaceTime.NullLinksAllStoreys.J,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    split_ifs <;> norm_num
  rw [hmap]

/-- For `k = 3` (`2 + 1` signature): positive definite on the 2D zero-sum space, negative on `w`. -/
theorem inter_signature_k3 (S : Finset (Fin 8)) (hS : S.card = 3) :
    (subsetGram S).det = -2 ∧
    (∀ a : S → ℝ, ∑ i, a i = 0 → a ≠ 0 → 0 < subsetFormReal S a) ∧
    subsetFormReal S (w ℝ) < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [det_subsetGram, hS]; norm_num
  · intro a ha hne
    rw [subsetFormReal_eq_N]
    have ⟨hge, hzero⟩ := space_pos a ha
    exact lt_of_le_of_ne hge (fun heq => hne (hzero.mp heq.symm))
  · rw [subsetFormReal_eq_N]
    refine time_neg ?_
    simp [hS]

/-- For `k = 2` (`1 + 1` signature): positive on the 1D zero-sum line, negative on `w`. -/
theorem inter_signature_k2 (S : Finset (Fin 8)) (hS : S.card = 2) :
    (subsetGram S).det = -1 ∧
    (∀ a : S → ℝ, ∑ i, a i = 0 → a ≠ 0 → 0 < subsetFormReal S a) ∧
    subsetFormReal S (w ℝ) < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [det_subsetGram, hS]; norm_num
  · intro a ha hne
    rw [subsetFormReal_eq_N]
    have ⟨hge, hzero⟩ := space_pos a ha
    exact lt_of_le_of_ne hge (fun heq => hne (hzero.mp heq.symm))
  · rw [subsetFormReal_eq_N]
    refine time_neg ?_
    simp [hS]

/-- For `k = 1` (one null line): determinant `0` and form identically `0`. -/
theorem inter_null_k1 (S : Finset (Fin 8)) (hS : S.card = 1) :
    (subsetGram S).det = 0 ∧ ∀ a : S → ℝ, subsetFormReal S a = 0 := by
  refine ⟨?_, ?_⟩
  · rw [det_subsetGram, hS]; norm_num
  · intro a
    rw [subsetFormReal_eq_N, interval_formula]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hS
    have hcard : Fintype.card S = 1 := by simp [hx]
    have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have huniq : Unique S := ⟨⟨⟨x, by simp [hx]⟩⟩, fun y => Subsingleton.elim y _⟩
    simp [Finset.univ_unique]

/-- For `k = 0` (a single point): trivial 0-dimensional lattice (`det = 1` empty product, zero vectors). -/
theorem inter_point_k0 (S : Finset (Fin 8)) (hS : S.card = 0) :
    (subsetGram S).det = 1 ∧ ∀ a : S → ℝ, a = 0 := by
  refine ⟨?_, ?_⟩
  · rw [det_subsetGram, hS]; norm_num
  · intro a
    ext ⟨i, hi⟩
    simp [Finset.card_eq_zero.mp hS] at hi

/-! ## §5 Place incidence and bridging across all 70 kinds -/

/-- A copy of kind `S` is a coset determined by its transverse coordinates on `Sᶜ`. -/
def Copy (S : Finset (Fin 8)) := {i : Fin 8 // i ∉ S} → ℤ

/-- The unique copy of kind `S` containing place `p : Fin 8 → ℤ`. -/
def copyOfPlace (S : Finset (Fin 8)) (p : Fin 8 → ℤ) : Copy S :=
  fun i => p i.1

/-- Place `p` belongs to copy `c : Copy S`. -/
def InCopy (S : Finset (Fin 8)) (p : Fin 8 → ℤ) (c : Copy S) : Prop :=
  ∀ i : {i : Fin 8 // i ∉ S}, p i.1 = c i

theorem place_in_unique_copy_per_kind (S : Finset (Fin 8)) (p : Fin 8 → ℤ) :
    ∃! c : Copy S, InCopy S p c := by
  refine ⟨copyOfPlace S p, fun _ => rfl, ?_⟩
  intro c hc
  funext i
  exact (hc i).symm

/-- Two copies `c₁ : Copy S₁` and `c₂ : Copy S₂` share a place iff they agree outside `S₁ ∪ S₂`. -/
theorem copies_intersect_iff (S₁ S₂ : Finset (Fin 8)) (c₁ : Copy S₁) (c₂ : Copy S₂) :
    (∃ p : Fin 8 → ℤ, InCopy S₁ p c₁ ∧ InCopy S₂ p c₂) ↔
      (∀ (i : Fin 8) (h1 : i ∉ S₁) (h2 : i ∉ S₂), c₁ ⟨i, h1⟩ = c₂ ⟨i, h2⟩) := by
  constructor
  · rintro ⟨p, hp1, hp2⟩ i h1 h2
    rw [← hp1 ⟨i, h1⟩, ← hp2 ⟨i, h2⟩]
  · intro hagree
    let p : Fin 8 → ℤ := fun i =>
      if h1 : i ∉ S₁ then c₁ ⟨i, h1⟩
      else if h2 : i ∉ S₂ then c₂ ⟨i, h2⟩
      else 0
    refine ⟨p, ?_, ?_⟩
    · rintro ⟨i, hi1⟩
      simp [p, hi1]
    · rintro ⟨i, hi2⟩
      by_cases hi1 : i ∉ S₁
      · simp only [p, hi1]
        exact hagree i hi1 hi2
      · simp [p, hi1, hi2]

/-- Two parallel copies of `ours` displaced by `Δ ≠ 0` only along link `4` can both be met
by a single copy of kind `S` iff `4 ∈ S`. -/
theorem bridge_parallel_copy_iff (S : Finset (Fin 8)) (c₀ c₁ : Copy ours)
    (hc_ne : c₀ ⟨4, by decide⟩ ≠ c₁ ⟨4, by decide⟩)
    (hc_eq : ∀ (i : Fin 8) (hi : i ∉ ours), i ≠ 4 → c₀ ⟨i, hi⟩ = c₁ ⟨i, hi⟩) :
    (∃ c : Copy S,
      (∃ p₀ : Fin 8 → ℤ, InCopy ours p₀ c₀ ∧ InCopy S p₀ c) ∧
      (∃ p₁ : Fin 8 → ℤ, InCopy ours p₁ c₁ ∧ InCopy S p₁ c)) ↔ (4 : Fin 8) ∈ S := by
  constructor
  · rintro ⟨c, hp₀, hp₁⟩
    by_contra h4
    have e0 := (copies_intersect_iff ours S c₀ c).mp hp₀ 4 (by decide) h4
    have e1 := (copies_intersect_iff ours S c₁ c).mp hp₁ 4 (by decide) h4
    exact hc_ne (e0.trans e1.symm)
  · intro h4
    let c : Copy S := fun i =>
      if ho : i.1 ∉ ours then c₀ ⟨i.1, ho⟩ else 0
    refine ⟨c, ?_, ?_⟩
    · refine (copies_intersect_iff ours S c₀ c).mpr fun i hi1 hi2 => ?_
      simp [c, hi1]
    · refine (copies_intersect_iff ours S c₁ c).mpr fun i hi1 hi2 => ?_
      have hne4 : i ≠ 4 := fun heq => hi2 (heq ▸ h4)
      simp only [c, hi1]
      exact (hc_eq i hi1 hne4).symm

/-- Bridging two parallel copies of `ours` displaced along link `4` (1-based `5`):
`35` kinds total (`4` with `k=3`, `18` with `k=2`, `12` with `k=1`, `1` with `k=0`). -/
theorem parallel_bridge_counts_link5 :
    (allKinds.filter fun S => (4 : Fin 8) ∈ S).card = 35 ∧
    (allKinds.filter fun S => (4 : Fin 8) ∈ S ∧ (ours ∩ S).card = 3).card = 4 ∧
    (allKinds.filter fun S => (4 : Fin 8) ∈ S ∧ (ours ∩ S).card = 2).card = 18 ∧
    (allKinds.filter fun S => (4 : Fin 8) ∈ S ∧ (ours ∩ S).card = 1).card = 12 ∧
    (allKinds.filter fun S => (4 : Fin 8) ∈ S ∧ (ours ∩ S).card = 0).card = 1 := by
  decide

end Physics.SpaceTime.SeventySubStages
