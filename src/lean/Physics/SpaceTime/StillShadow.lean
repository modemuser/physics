import Mathlib
import Physics.SpaceTime.SeventySubStages

/-!
# Still shadows across 16 kinds of `E_{16}`

**Records:** CRY-920
**Shows:**
- §1 `ip8`, `ip8_eq`, `ip8_on_e16Links`, `ip8_wKind_self`: the `1 - J_8` form on `Fin 8 → ℚ` matches `cartanE 16` on `e16Links`, and every four-link rest vector `wKind B` has `ip8 (wKind B) (wKind B) = -12`.
- §2 `ourSpace`, `ourSpace_spacelike`, `still_kinds_card_le_15`: any subspace `V` meeting `ourSpace` only in `0` holds `wKind B - wOurs` for at most `15` other kinds `B ∈ allKinds.erase ours`.
- §3 `pairingV`, `pairingV_disjoint_ourSpace`, `pairingV_spacelike`, `pairingKinds`, `mem_pairingKinds_iff_atRest`, `pairingKinds_card_16`, `pairingKinds_other_card_15`, `pairingKinds_overlap_split`: every one of the `24` pairings `σ : Equiv.Perm (Fin 4)` is space-like, meets `ourSpace` only in `0`, and reaches the.
- §4 `spatialDistSq`, `spatialDistSq_formula`, `cutOffset`, `cutOffset_supportedOn`, `cutOffset_on_object`, `spatialDistSq_cutOffset_eq`: for every event `p` in our copy, every pairing `σ`, every `B ∈ pairingKinds σ`, and every line parameter `t : ℚ`, the offset `b = cutOffset σ B p t` from `p` to the object's line in.
**Does not show:**
- The eight null links `e16Links` orthogonal to `E_8` with Gram matrix `1 - J_8` (`N ℚ`), the `70` four-link sub-stages `allKinds`, and `ours = {0, 1, 2, 3}`.
- The world-volume ansatz `(ℚ ∙ wOurs) ⊔ V` for an object at rest in kind `B` (`wKind B - wOurs ∈ V`) and localised in our space (`V ⊓ ourSpace = ⊥`).
- That such objects form dynamically or that counts are read across kinds.
- The discrete copy displacements `m ∈ ℤ^4` (explored in earlier stage B2 `DisplacedCopies`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.StillShadow

open Matrix Finset
open Physics.SpaceTime.SeventySubStages (e16Links allKinds ours subsetGram overlapClass)
open Physics.SpaceTime.SpaceTimeNullLinks (nLink_pair)
open Physics.Particles.E10126AndE11E12GravityLine (pairE)
open Physics.SpaceTime.NullLinksAllStoreys (N)

/-! ## §1 The `1 - J_8` bilinear form and kind rest vectors -/

/-- Exact rational bilinear form `1 - J_8` on eight link coordinates. -/
def ip8 (u v : Fin 8 → ℚ) : ℚ :=
  u ⬝ᵥ ((N ℚ : Matrix (Fin 8) (Fin 8) ℚ) *ᵥ v)

theorem ip8_eq (u v : Fin 8 → ℚ) :
    ip8 u v = (∑ i : Fin 8, u i * v i) - (∑ i : Fin 8, u i) * (∑ j : Fin 8, v j) := by
  simp only [ip8, dotProduct, mulVec, N, Physics.SpaceTime.NullLinksAllStoreys.J,
    Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
  have hrow : ∀ i : Fin 8,
      (∑ j : Fin 8, ((if i = j then (1 : ℚ) else 0) - 1) * v j) =
        v i - ∑ j : Fin 8, v j := by
    intro i
    simp [sub_mul, Finset.sum_sub_distrib]
  simp_rw [hrow, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]

theorem ip8_symm (u v : Fin 8 → ℚ) : ip8 u v = ip8 v u := by
  rw [ip8_eq, ip8_eq]
  simp_rw [mul_comm (u _) (v _)]
  ring

theorem ip8_add_left (u₁ u₂ v : Fin 8 → ℚ) : ip8 (u₁ + u₂) v = ip8 u₁ v + ip8 u₂ v := by
  simp only [ip8_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem ip8_add_right (u v₁ v₂ : Fin 8 → ℚ) : ip8 u (v₁ + v₂) = ip8 u v₁ + ip8 u v₂ := by
  rw [ip8_symm, ip8_add_left, ip8_symm v₁ u, ip8_symm v₂ u]

theorem ip8_smul_left (c : ℚ) (u v : Fin 8 → ℚ) : ip8 (c • u) v = c * ip8 u v := by
  simp only [ip8_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem ip8_smul_right (c : ℚ) (u v : Fin 8 → ℚ) : ip8 u (c • v) = c * ip8 u v := by
  rw [ip8_symm, ip8_smul_left, ip8_symm]

/-- `ip8` matches the `E_{16}` Cartan pairing on `e16Links`. -/
theorem ip8_on_e16Links (i j : Fin 8) :
    ip8 (Pi.single i 1) (Pi.single j 1) = (pairE 16 (e16Links i) (e16Links j) : ℚ) := by
  have hp : pairE (9 + 7) (e16Links i) (e16Links j) = if i = j then 0 else -1 :=
    nLink_pair 7 i j
  change ip8 (Pi.single i 1) (Pi.single j 1) = ((pairE (9 + 7) (e16Links i) (e16Links j) : ℤ) : ℚ)
  rw [hp, ip8_eq]
  simp only [Pi.single_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- Rest direction `w_B` of a four-link kind `B ⊆ Fin 8`: indicator of `B`. -/
def wKind (B : Finset (Fin 8)) : Fin 8 → ℚ :=
  fun i => if i ∈ B then 1 else 0

/-- Our own kind's rest direction `w_A`. -/
abbrev wOurs : Fin 8 → ℚ := wKind ours

theorem sum_wKind (B : Finset (Fin 8)) : (∑ i : Fin 8, wKind B i) = (B.card : ℚ) := by
  simp [wKind]

theorem ip8_wKind_self (B : Finset (Fin 8)) (hB : B ∈ allKinds) :
    ip8 (wKind B) (wKind B) = -12 := by
  have hcard : B.card = 4 := (Finset.mem_powersetCard.mp hB).2
  rw [ip8_eq]
  have h1 : (∑ i : Fin 8, wKind B i * wKind B i) = (B.card : ℚ) := by
    simp [wKind]
  rw [h1, sum_wKind, hcard]
  norm_num

/-! ## §2 Our spatial subspace and the upper bound of `15` other kinds -/

/-- Vectors supported on `ours` with zero coordinate sum: our 3D spatial subspace. -/
def ourSpace : Submodule ℚ (Fin 8 → ℚ) where
  carrier := {v | (∀ i, i ∉ ours → v i = 0) ∧ (∑ i : Fin 8, v i) = 0}
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  add_mem' := by
    rintro a b ⟨ha0, has⟩ ⟨hb0, hbs⟩
    refine ⟨fun i hi => by simp [ha0 i hi, hb0 i hi], ?_⟩
    simp [Finset.sum_add_distrib, has, hbs]
  smul_mem' := by
    rintro c a ⟨ha0, has⟩
    refine ⟨fun i hi => by simp [ha0 i hi], ?_⟩
    simp [← Finset.mul_sum, has]

theorem mem_ourSpace_iff {v : Fin 8 → ℚ} :
    v ∈ ourSpace ↔ (∀ i, i ∉ ours → v i = 0) ∧ (∑ i : Fin 8, v i) = 0 := Iff.rfl

theorem ourSpace_spacelike {v : Fin 8 → ℚ} (hv : v ∈ ourSpace) (hne : v ≠ 0) :
    0 < ip8 v v := by
  rw [ip8_eq, hv.2, mul_zero, sub_zero]
  have hex : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hge : ∀ i : Fin 8, 0 ≤ v i * v i := fun i => mul_self_nonneg (v i)
  have hpos : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun i _ => hge i) (Finset.mem_univ i₀))

/-- Outside links `{4, 5, 6, 7}`. -/
def outsideLinks : Finset (Fin 8) := {4, 5, 6, 7}

/-- All `15` non-empty subsets of outside links. -/
def nonEmptyOutsideSubsets : Finset (Finset (Fin 8)) :=
  outsideLinks.powerset.erase ∅

theorem nonEmptyOutsideSubsets_card : nonEmptyOutsideSubsets.card = 15 := by decide

/-- Any subspace `V` meeting `ourSpace` only in `0` contains `w_B - w_A` for at most `15` other kinds. -/
theorem still_kinds_card_le_15 (V : Submodule ℚ (Fin 8 → ℚ))
    (hdisj : V ⊓ ourSpace = ⊥)
    [DecidablePred (fun B => wKind B - wOurs ∈ V)] :
    ((allKinds.erase ours).filter (fun B => wKind B - wOurs ∈ V)).card ≤ 15 := by
  have hmap : ∀ B ∈ (allKinds.erase ours).filter (fun B => wKind B - wOurs ∈ V),
      B \ ours ∈ nonEmptyOutsideSubsets := by
    intro B hB
    have hB' := (Finset.mem_filter.mp hB).1
    have hne : B ≠ ours := (Finset.mem_erase.mp hB').1
    have hBall : B ∈ allKinds := (Finset.mem_erase.mp hB').2
    have hBcard : B.card = 4 := (Finset.mem_powersetCard.mp hBall).2
    have hsub : B \ ours ⊆ outsideLinks := by
      intro i hi
      have ⟨_, hnot⟩ := Finset.mem_sdiff.mp hi
      fin_cases i <;> simp_all [ours, outsideLinks]
    have hnonempty : B \ ours ≠ ∅ := by
      intro hemp
      have hBsub : B ⊆ ours := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hBeq : B = ours := Finset.eq_of_subset_of_card_le hBsub (by rw [hBcard]; decide)
      exact hne hBeq
    exact Finset.mem_erase.mpr ⟨hnonempty, Finset.mem_powerset.mpr hsub⟩
  have hinj : Set.InjOn (fun B => B \ ours)
      (((allKinds.erase ours).filter (fun B => wKind B - wOurs ∈ V)) : Set (Finset (Fin 8))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    dsimp at heq
    have hV₁ : wKind B₁ - wOurs ∈ V := (Finset.mem_filter.mp hB₁).2
    have hV₂ : wKind B₂ - wOurs ∈ V := (Finset.mem_filter.mp hB₂).2
    have hBa₁ : B₁ ∈ allKinds := (Finset.mem_erase.mp (Finset.mem_filter.mp hB₁).1).2
    have hBa₂ : B₂ ∈ allKinds := (Finset.mem_erase.mp (Finset.mem_filter.mp hB₂).1).2
    have hdiffV : wKind B₁ - wKind B₂ ∈ V := by
      have hsubeq : wKind B₁ - wKind B₂ = (wKind B₁ - wOurs) - (wKind B₂ - wOurs) := by abel
      rw [hsubeq]
      exact V.sub_mem hV₁ hV₂
    have hdiffSpace : wKind B₁ - wKind B₂ ∈ ourSpace := by
      rw [mem_ourSpace_iff]
      refine ⟨?_, ?_⟩
      · intro i hi
        have hmem_iff : i ∈ B₁ ↔ i ∈ B₂ := by
          have h1 : i ∈ B₁ ↔ i ∈ B₁ \ ours := by simp [hi]
          have h2 : i ∈ B₂ ↔ i ∈ B₂ \ ours := by simp [hi]
          rw [h1, heq, ← h2]
        simp [wKind, hmem_iff]
      · simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_wKind]
        have hc₁ : B₁.card = 4 := (Finset.mem_powersetCard.mp hBa₁).2
        have hc₂ : B₂.card = 4 := (Finset.mem_powersetCard.mp hBa₂).2
        rw [hc₁, hc₂, sub_self]
    have hzero : wKind B₁ - wKind B₂ = 0 := by
      have hm : wKind B₁ - wKind B₂ ∈ V ⊓ ourSpace := ⟨hdiffV, hdiffSpace⟩
      rw [hdisj] at hm
      exact hm
    have hw : wKind B₁ = wKind B₂ := sub_eq_zero.mp hzero
    ext i
    have hwi := congr_fun hw i
    by_cases h1 : i ∈ B₁ <;> by_cases h2 : i ∈ B₂ <;> simp [wKind, h1, h2] at hwi ⊢
  exact (Finset.card_le_card_of_injOn (fun B => B \ ours) hmap hinj).trans_eq
    nonEmptyOutsideSubsets_card

/-! ## §3 The `24` pairings reach `15` other kinds (`(4, 6, 4, 1)` split) -/

/-- Index `j : Fin 4` embedded as our link `0..3`. -/
def in4 (j : Fin 4) : Fin 8 := ⟨j.val, by omega⟩

/-- Index `j : Fin 4` embedded as outside link `4..7`. -/
def out4 (j : Fin 4) : Fin 8 := ⟨j.val + 4, by omega⟩

private lemma in4_inj : Function.Injective in4 := by
  intro i j h
  exact Fin.ext (by simpa [in4] using congr_arg Fin.val h)

private lemma out4_inj : Function.Injective out4 := by
  intro i j h
  have hv := congr_arg Fin.val h
  simp [out4] at hv
  exact Fin.ext hv

private lemma in4_ne_out4 (i j : Fin 4) : in4 i ≠ out4 j := by
  intro h
  have hv := congr_arg Fin.val h
  simp [in4, out4] at hv
  omega

private lemma fin8_split (a : Fin 8) :
    (∃ j : Fin 4, a = in4 j) ∨ (∃ j : Fin 4, a = out4 j) := by
  fin_cases a
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inl ⟨3, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inr ⟨3, rfl⟩

private lemma in4_mem_ours (j : Fin 4) : in4 j ∈ ours := by
  fin_cases j <;> decide

private lemma out4_not_mem_ours (j : Fin 4) : out4 j ∉ ours := by
  fin_cases j <;> decide

/-- The `i`-th pairing basis vector `n_{σ(i)} - n_{i+4}` for `σ : Equiv.Perm (Fin 4)`. -/
def pairVec' (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : Fin 8 → ℚ :=
  Pi.single (in4 (σ i)) 1 - Pi.single (out4 i) 1

theorem pairVec'_apply_in4 (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pairVec' σ i (in4 j) = if σ i = j then 1 else 0 := by
  have hne : in4 j ≠ out4 i := in4_ne_out4 j i
  simp only [pairVec', Pi.sub_apply, Pi.single_apply, hne, ↓reduceIte, sub_zero]
  by_cases h : σ i = j
  · subst h; simp
  · have hne2 : in4 j ≠ in4 (σ i) := fun heq => h (in4_inj heq).symm
    simp [h, hne2]

theorem pairVec'_apply_out4 (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pairVec' σ i (out4 j) = if i = j then -1 else 0 := by
  have hne : out4 j ≠ in4 (σ i) := (in4_ne_out4 (σ i) j).symm
  simp only [pairVec', Pi.sub_apply, Pi.single_apply, hne, ↓reduceIte, zero_sub]
  by_cases h : i = j
  · subst h; simp
  · have hne2 : out4 j ≠ out4 i := fun heq => h (out4_inj heq.symm)
    simp [h, hne2]

theorem sum_pairVec' (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (∑ a : Fin 8, pairVec' σ i a) = 0 := by
  simp [pairVec', Finset.sum_sub_distrib]

/-- The 4D pairing subspace `V_σ = span(n_{σ(i)} - n_{i+4})`. -/
def pairingV (σ : Equiv.Perm (Fin 4)) : Submodule ℚ (Fin 8 → ℚ) :=
  Submodule.span ℚ (Set.range (pairVec' σ))

theorem mem_pairingV_iff (σ : Equiv.Perm (Fin 4)) (v : Fin 8 → ℚ) :
    v ∈ pairingV σ ↔ ∃ c : Fin 4 → ℚ, v = ∑ i : Fin 4, c i • pairVec' σ i := by
  rw [pairingV, Submodule.mem_span_range_iff_exists_fun]
  constructor <;> rintro ⟨c, rfl⟩ <;> exact ⟨c, rfl⟩

theorem pairingV_disjoint_ourSpace (σ : Equiv.Perm (Fin 4)) :
    pairingV σ ⊓ ourSpace = ⊥ := by
  rw [eq_bot_iff]
  intro v ⟨hvP, hvO⟩
  obtain ⟨c, rfl⟩ := (mem_pairingV_iff σ v).mp hvP
  have hc0 : ∀ j : Fin 4, c j = 0 := by
    intro j
    have hvj : (∑ i : Fin 4, c i • pairVec' σ i) (out4 j) = 0 :=
      hvO.1 _ (out4_not_mem_ours j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pairVec'_apply_out4] at hvj
    have hsingle : (∑ i : Fin 4, c i * (if i = j then (-1 : ℚ) else 0)) = -c j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsingle, neg_eq_zero] at hvj
    exact hvj
  simp [hc0]

theorem ip8_pairVec'_orth (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    ip8 (pairVec' σ i) (pairVec' σ j) = if i = j then 2 else 0 := by
  rw [ip8_eq, sum_pairVec' σ i, sum_pairVec' σ j, mul_zero, sub_zero]
  have hsplit : ∀ f : Fin 8 → ℚ, (∑ a : Fin 8, f a) =
      (∑ k : Fin 4, f (in4 k)) + (∑ k : Fin 4, f (out4 k)) := by
    intro f
    rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
    change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 =
      (f 0 + f 1 + f 2 + f 3) + (f 4 + f 5 + f 6 + f 7)
    ring
  rw [hsplit]
  simp only [pairVec'_apply_in4, pairVec'_apply_out4]
  have h1 : (∑ k : Fin 4, (if σ i = k then (1 : ℚ) else 0) * (if σ j = k then 1 else 0)) =
      if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single (σ i)]
    · by_cases h : i = j
      · subst h; simp
      · have hσ : σ j ≠ σ i := fun heq => h (σ.injective heq).symm
        simp [h, hσ]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : (∑ k : Fin 4, (if i = k then (-1 : ℚ) else 0) * (if j = k then -1 else 0)) =
      if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h1, h2]
  split_ifs <;> norm_num

theorem pairingV_spacelike (σ : Equiv.Perm (Fin 4)) {v : Fin 8 → ℚ}
    (hv : v ∈ pairingV σ) (hne : v ≠ 0) : 0 < ip8 v v := by
  obtain ⟨c, rfl⟩ := (mem_pairingV_iff σ v).mp hv
  have hsum0 : (∑ a : Fin 8, (∑ i : Fin 4, c i • pairVec' σ i) a) = 0 := by
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_pairVec', mul_zero, Finset.sum_const_zero]
  rw [ip8_eq, hsum0, mul_zero, sub_zero]
  have hex : ∃ a : Fin 8, (∑ i : Fin 4, c i • pairVec' σ i) a ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨a₀, ha₀⟩ := hex
  have hge : ∀ a : Fin 8, 0 ≤ ((∑ i : Fin 4, c i • pairVec' σ i) a) *
      ((∑ i : Fin 4, c i • pairVec' σ i) a) := fun a => mul_self_nonneg _
  have hpos : 0 < ((∑ i : Fin 4, c i • pairVec' σ i) a₀) *
      ((∑ i : Fin 4, c i • pairVec' σ i) a₀) := mul_self_pos.mpr ha₀
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun a _ => hge a) (Finset.mem_univ a₀))

/-- The `16` kinds of a pairing `σ`: choosing one link from each pair `{σ(i), i+4}`. -/
def pairingKinds (σ : Equiv.Perm (Fin 4)) : Finset (Finset (Fin 8)) :=
  allKinds.filter (fun B => ∀ i : Fin 4, (in4 (σ i) ∈ B) ≠ (out4 i ∈ B))

theorem ours_mem_pairingKinds (σ : Equiv.Perm (Fin 4)) : ours ∈ pairingKinds σ := by
  rw [pairingKinds, Finset.mem_filter]
  refine ⟨by decide, fun i => ?_⟩
  simp [in4_mem_ours (σ i), out4_not_mem_ours i]

theorem mem_pairingKinds_iff_atRest (σ : Equiv.Perm (Fin 4)) (B : Finset (Fin 8))
    (hB : B ∈ allKinds) :
    B ∈ pairingKinds σ ↔ wKind B - wOurs ∈ pairingV σ := by
  rw [pairingKinds, Finset.mem_filter, mem_pairingV_iff]
  constructor
  · rintro ⟨_, hpair⟩
    let c : Fin 4 → ℚ := fun i => if out4 i ∈ B then -1 else 0
    refine ⟨c, ?_⟩
    ext a
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := fin8_split a
    · subst hj
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        pairVec'_apply_in4]
      have hsum : (∑ i : Fin 4, c i * (if σ i = j then (1 : ℚ) else 0)) = c (σ.symm j) := by
        rw [Finset.sum_eq_single (σ.symm j)]
        · simp
        · intro i _ hi
          have hne : σ i ≠ j := fun heq => hi (σ.eq_symm_apply.mpr heq)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum]
      have hj_ours : in4 j ∈ ours := in4_mem_ours j
      have hp := hpair (σ.symm j)
      simp only [Equiv.apply_symm_apply] at hp
      by_cases hb1 : in4 j ∈ B <;> by_cases hb2 : out4 (σ.symm j) ∈ B <;>
        simp [wKind, wOurs, c, hb1, hb2, hj_ours] at hp ⊢
    · subst hj
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        pairVec'_apply_out4]
      have hsum : (∑ i : Fin 4, c i * (if i = j then (-1 : ℚ) else 0)) = -c j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [hi]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum]
      have hj_ours : out4 j ∉ ours := out4_not_mem_ours j
      by_cases hb : out4 j ∈ B <;> simp [wKind, wOurs, c, hb, hj_ours]
  · rintro ⟨c, hc⟩
    refine ⟨hB, fun i => ?_⟩
    have h1 := congr_fun hc (in4 (σ i))
    have h2 := congr_fun hc (out4 i)
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      pairVec'_apply_in4, pairVec'_apply_out4] at h1 h2
    have hs1 : (∑ k : Fin 4, c k * (if σ k = σ i then (1 : ℚ) else 0)) = c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; have : σ k ≠ σ i := fun heq => hk (σ.injective heq); simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hs2 : (∑ k : Fin 4, c k * (if k = i then (-1 : ℚ) else 0)) = -c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hs1] at h1
    rw [hs2] at h2
    have h_ours1 : in4 (σ i) ∈ ours := in4_mem_ours (σ i)
    have h_ours2 : out4 i ∉ ours := out4_not_mem_ours i
    have hsum_zero : wKind B (in4 (σ i)) - wOurs (in4 (σ i)) +
        (wKind B (out4 i) - wOurs (out4 i)) = 0 := by
      rw [h1, h2]; ring
    by_cases ha : in4 (σ i) ∈ B <;> by_cases hb : out4 i ∈ B <;>
      simp only [wKind, wOurs, ha, hb, h_ours1, h_ours2, ↓reduceIte] at hsum_zero ⊢
    · norm_num at hsum_zero
    · simp
    · simp
    · norm_num at hsum_zero

theorem pairingKinds_card_16 (σ : Equiv.Perm (Fin 4)) :
    (pairingKinds σ).card = 16 := by
  revert σ
  decide +kernel

theorem pairingKinds_other_card_15 (σ : Equiv.Perm (Fin 4))
    [DecidablePred (fun B => wKind B - wOurs ∈ pairingV σ)] :
    ((allKinds.erase ours).filter (fun B => wKind B - wOurs ∈ pairingV σ)).card = 15 := by
  have heq : (allKinds.erase ours).filter (fun B => wKind B - wOurs ∈ pairingV σ) =
      (pairingKinds σ).erase ours := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_erase, pairingKinds]
    constructor
    · rintro ⟨⟨hne, hBall⟩, hV⟩
      exact ⟨hne, hBall, (Finset.mem_filter.mp ((mem_pairingKinds_iff_atRest σ B hBall).mpr hV)).2⟩
    · rintro ⟨hne, hBall, hP⟩
      refine ⟨⟨hne, hBall⟩, (mem_pairingKinds_iff_atRest σ B hBall).mp ?_⟩
      exact Finset.mem_filter.mpr ⟨hBall, hP⟩
  rw [heq, Finset.card_erase_of_mem (ours_mem_pairingKinds σ), pairingKinds_card_16]

theorem pairingKinds_overlap_split (σ : Equiv.Perm (Fin 4)) :
    ((pairingKinds σ).filter (fun B => (ours ∩ B).card = 3)).card = 4 ∧
    ((pairingKinds σ).filter (fun B => (ours ∩ B).card = 2)).card = 6 ∧
    ((pairingKinds σ).filter (fun B => (ours ∩ B).card = 1)).card = 4 ∧
    ((pairingKinds σ).filter (fun B => (ours ∩ B).card = 0)).card = 1 := by
  revert σ
  decide +kernel

/-! ## §4 Equal spatial distance across all 16 kinds of a pairing -/

/-- Squared spatial distance in kind `B`'s own space (orthogonal to `wKind B` under `ip8`). -/
def spatialDistSq (B : Finset (Fin 8)) (v : Fin 8 → ℚ) : ℚ :=
  ip8 v v - (ip8 v (wKind B)) ^ 2 / ip8 (wKind B) (wKind B)

private lemma sum_univ_eq_sum_subset {B : Finset (Fin 8)} {f : Fin 8 → ℚ}
    (hf : ∀ a, a ∉ B → f a = 0) :
    (∑ a : Fin 8, f a) = ∑ a ∈ B, f a := by
  symm
  refine Finset.sum_subset (Finset.subset_univ B) ?_
  intro a _ ha
  exact hf a ha

theorem ip8_supported_wKind {B : Finset (Fin 8)} (hB : B ∈ allKinds) {v : Fin 8 → ℚ}
    (hv : ∀ a, a ∉ B → v a = 0) :
    ip8 v (wKind B) = -3 * ∑ a ∈ B, v a := by
  rw [ip8_eq]
  have h1 : (∑ a : Fin 8, v a * wKind B a) = ∑ a ∈ B, v a := by
    rw [sum_univ_eq_sum_subset (fun a ha => by simp [hv a ha])]
    refine Finset.sum_congr rfl fun a ha => by simp [wKind, ha]
  have h2 : (∑ a : Fin 8, v a) = ∑ a ∈ B, v a :=
    sum_univ_eq_sum_subset hv
  have hcard : B.card = 4 := (Finset.mem_powersetCard.mp hB).2
  rw [h1, h2, sum_wKind, hcard]
  ring

theorem spatialDistSq_formula {B : Finset (Fin 8)} (hB : B ∈ allKinds) {v : Fin 8 → ℚ}
    (hv : ∀ a, a ∉ B → v a = 0) :
    spatialDistSq B v = (∑ a ∈ B, v a * v a) - (1 / 4 : ℚ) * (∑ a ∈ B, v a) ^ 2 := by
  rw [spatialDistSq, ip8_wKind_self B hB, ip8_supported_wKind hB hv, ip8_eq]
  have hsq : (∑ a : Fin 8, v a * v a) = ∑ a ∈ B, v a * v a :=
    sum_univ_eq_sum_subset (fun a ha => by simp [hv a ha])
  have hlin : (∑ a : Fin 8, v a) = ∑ a ∈ B, v a :=
    sum_univ_eq_sum_subset hv
  rw [hsq, hlin]
  ring

/-- The unique offset `b` supported on `B ∈ pairingKinds σ` connecting event `p` (supported on `ours`)
to the point on `(ℚ ∙ wOurs) ⊔ pairingV σ` along the object's line in the copy of `B` through `p`. -/
def cutOffset (σ : Equiv.Perm (Fin 4)) (B : Finset (Fin 8)) (p : Fin 8 → ℚ) (t : ℚ) : Fin 8 → ℚ :=
  fun a =>
    if a ∈ B then
      if hk4 : a.val < 4 then t - p (in4 ⟨a.val, hk4⟩)
      else t - p (in4 (σ ⟨a.val - 4, by omega⟩))
    else 0

theorem cutOffset_supportedOn (σ : Equiv.Perm (Fin 4)) (B : Finset (Fin 8))
    (p : Fin 8 → ℚ) (t : ℚ) :
    ∀ a, a ∉ B → cutOffset σ B p t a = 0 := by
  intro a ha
  simp [cutOffset, ha]

theorem cutOffset_in4 (σ : Equiv.Perm (Fin 4)) (B : Finset (Fin 8))
    (p : Fin 8 → ℚ) (t : ℚ) (j : Fin 4) :
    cutOffset σ B p t (in4 j) = if in4 j ∈ B then t - p (in4 j) else 0 := by
  have hlt : (in4 j).val < 4 := j.isLt
  simp only [cutOffset, hlt, ↓reduceDIte]
  rfl

theorem cutOffset_out4 (σ : Equiv.Perm (Fin 4)) (B : Finset (Fin 8))
    (p : Fin 8 → ℚ) (t : ℚ) (j : Fin 4) :
    cutOffset σ B p t (out4 j) = if out4 j ∈ B then t - p (in4 (σ j)) else 0 := by
  have hnot : ¬ (out4 j).val < 4 := by simp [out4]
  have hidx : (⟨(out4 j).val - 4, by omega⟩ : Fin 4) = j := Fin.ext (by simp [out4])
  simp only [cutOffset, hnot, ↓reduceDIte, hidx]

theorem cutOffset_on_object (σ : Equiv.Perm (Fin 4)) (B : Finset (Fin 8))
    (hB : B ∈ pairingKinds σ) (p : Fin 8 → ℚ) (hp : ∀ a, a ∉ ours → p a = 0) (t : ℚ) :
    p + cutOffset σ B p t =
      t • wOurs + ∑ i : Fin 4,
        (if in4 (σ i) ∈ B then (0 : ℚ) else p (in4 (σ i)) - t) • pairVec' σ i := by
  have hpair := (Finset.mem_filter.mp hB).2
  ext a
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ := fin8_split a
  · subst hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      pairVec'_apply_in4]
    have hsum : (∑ i : Fin 4,
        (if in4 (σ i) ∈ B then (0 : ℚ) else p (in4 (σ i)) - t) *
          (if σ i = j then (1 : ℚ) else 0)) =
        (if in4 j ∈ B then (0 : ℚ) else p (in4 j) - t) := by
      rw [Finset.sum_eq_single (σ.symm j)]
      · simp
      · intro i _ hi
        have hne : σ i ≠ j := fun heq => hi (σ.eq_symm_apply.mpr heq)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum, cutOffset_in4]
    have hj_ours : in4 j ∈ ours := in4_mem_ours j
    by_cases hjb : in4 j ∈ B <;> simp [wKind, wOurs, hj_ours, hjb]
  · subst hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      pairVec'_apply_out4]
    have hsum : (∑ i : Fin 4,
        (if in4 (σ i) ∈ B then (0 : ℚ) else p (in4 (σ i)) - t) *
          (if i = j then (-1 : ℚ) else 0)) =
        -(if in4 (σ j) ∈ B then (0 : ℚ) else p (in4 (σ j)) - t) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum, cutOffset_out4]
    have hj_ours : out4 j ∉ ours := out4_not_mem_ours j
    have hp0 : p (out4 j) = 0 := hp _ hj_ours
    rw [hp0]
    have hne := hpair j
    by_cases hb1 : in4 (σ j) ∈ B <;> by_cases hb2 : out4 j ∈ B <;>
      simp [wKind, wOurs, hj_ours, hb1, hb2] at hne ⊢

/-- The squared spatial distance in `B`'s space from `p` to the object's line in the copy of `B` through `p`
equals our own squared distance from our centre line, for every pairing `σ`, every `B ∈ pairingKinds σ`,
every event `p` in our copy, and every `t : ℚ`. -/
theorem spatialDistSq_cutOffset_eq (σ : Equiv.Perm (Fin 4)) (B : Finset (Fin 8))
    (hB : B ∈ pairingKinds σ) (p : Fin 8 → ℚ) (hp : ∀ a, a ∉ ours → p a = 0) (t : ℚ) :
    spatialDistSq B (cutOffset σ B p t) = spatialDistSq ours p := by
  have hBall : B ∈ allKinds := (Finset.mem_filter.mp hB).1
  have hpair := (Finset.mem_filter.mp hB).2
  rw [spatialDistSq_formula hBall (cutOffset_supportedOn σ B p t),
      spatialDistSq_formula (by decide : ours ∈ allKinds) hp]
  let f : Fin 4 → Fin 8 := fun i =>
    if in4 (σ i) ∈ B then in4 (σ i) else out4 i
  have hf_mem : ∀ i : Fin 4, f i ∈ B := by
    intro i
    have hi := hpair i
    by_cases h1 : in4 (σ i) ∈ B
    · simp [f, h1]
    · have h2 : out4 i ∈ B := by tauto
      simp [f, h1, h2]
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hi : in4 (σ i) ∈ B <;> by_cases hj : in4 (σ j) ∈ B
    · simp only [f, hi, hj, ↓reduceIte] at hij
      exact σ.injective (in4_inj hij)
    · simp only [f, hi, hj, ↓reduceIte] at hij
      exact absurd hij (in4_ne_out4 (σ i) j)
    · simp only [f, hi, hj, ↓reduceIte] at hij
      exact absurd hij.symm (in4_ne_out4 (σ j) i)
    · simp only [f, hi, hj, ↓reduceIte] at hij
      exact out4_inj hij
  have hB_eq : B = Finset.univ.image f := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hf_mem i
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      exact ((Finset.mem_powersetCard.mp hBall).2).le
  have hval : ∀ i : Fin 4, cutOffset σ B p t (f i) = t - p (in4 (σ i)) := by
    intro i
    by_cases h1 : in4 (σ i) ∈ B
    · simp [f, h1, cutOffset_in4]
    · have h2 : out4 i ∈ B := by have hi := hpair i; tauto
      simp [f, h1, h2, cutOffset_out4]
  have hsumB1 : (∑ a ∈ B, cutOffset σ B p t a * cutOffset σ B p t a) =
      ∑ i : Fin 4, (t - p (in4 (σ i))) * (t - p (in4 (σ i))) := by
    rw [Finset.sum_congr hB_eq (fun _ _ => rfl), Finset.sum_image (fun i _ j _ hij => hf_inj hij)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hval i]
  have hsumB2 : (∑ a ∈ B, cutOffset σ B p t a) =
      ∑ i : Fin 4, (t - p (in4 (σ i))) := by
    rw [Finset.sum_congr hB_eq (fun _ _ => rfl), Finset.sum_image (fun i _ j _ hij => hf_inj hij)]
    refine Finset.sum_congr rfl fun i _ => hval i
  have hinj_ours : Function.Injective (fun i : Fin 4 => in4 (σ i)) :=
    fun i j hij => σ.injective (in4_inj hij)
  have hours_eq : ours = Finset.univ.image (fun i : Fin 4 => in4 (σ i)) := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact in4_mem_ours (σ i)
    · rw [Finset.card_image_of_injective _ hinj_ours, Finset.card_univ, Fintype.card_fin]
      decide
  have hsumO1 : (∑ a ∈ ours, p a * p a) =
      ∑ i : Fin 4, p (in4 (σ i)) * p (in4 (σ i)) := by
    rw [Finset.sum_congr hours_eq (fun _ _ => rfl)]
    exact Finset.sum_image (fun i _ j _ hij => hinj_ours hij)
  have hsumO2 : (∑ a ∈ ours, p a) = ∑ i : Fin 4, p (in4 (σ i)) := by
    rw [Finset.sum_congr hours_eq (fun _ _ => rfl)]
    exact Finset.sum_image (fun i _ j _ hij => hinj_ours hij)
  rw [hsumB1, hsumB2, hsumO1, hsumO2]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have htsum : (∑ x : Fin 4, t * p (in4 (σ x))) = t * ∑ x : Fin 4, p (in4 (σ x)) :=
    (Finset.mul_sum Finset.univ (fun x => p (in4 (σ x))) t).symm
  have htsum2 : (∑ x : Fin 4, p (in4 (σ x)) * t) = (∑ x : Fin 4, p (in4 (σ x))) * t :=
    (Finset.sum_mul Finset.univ (fun x => p (in4 (σ x))) t).symm
  rw [htsum, htsum2]
  ring

#print axioms still_kinds_card_le_15
#print axioms pairingV_spacelike
#print axioms pairingV_disjoint_ourSpace
#print axioms pairingKinds_other_card_15
#print axioms pairingKinds_overlap_split
#print axioms cutOffset_on_object
#print axioms spatialDistSq_cutOffset_eq

end Physics.SpaceTime.StillShadow
