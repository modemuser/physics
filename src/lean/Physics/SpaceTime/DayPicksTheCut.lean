import Mathlib
import Physics.SpaceTime.RowOfSeven
import Physics.SpaceTime.TetrahedronCarried
import Physics.SpaceTime.SeatsAndRho
import Physics.SpaceTime.CutsAreConjugate

/-!
# The day picks the cut

**Records:** CRY-986
**Shows:**
- `day_on_nu` and `day_on_nLinkQ`: `⟨b, ρ⟩ = 6` and `⟨b, n_j⟩ = 0` for all `j : Fin 4`, alongside `RowOfSeven.day_on_E`: `⟨b, E_a⟩ = (1, 0, -1, -2, -2, -2, -2)`.
- `day_constant_on_links_iff`: for any `4`-subset `S ⊆ Fin 7`, `⟨b, linkVec S a⟩` is constant over `a ∈ S` iff `S = {3, 4, 5, 6}` (our cut `{4, 5, 6, 7}`).
- `perm_fixes_day_iff` and `word_fixes_b12_iff`: a permutation `σ : Equiv.Perm (Fin 7)` preserves the day readings `⟨b, E (σ a)⟩ = ⟨b, E a⟩` iff `σ` fixes seats `0, 1, 2` (`1, 2, 3`), and a `W(A6)` word `ws` fixes `b12` iff `permOfWord ws` fixes `0, 1, 2` (`S_4` on `{4..7}`).
**Does not show:**
- E12 Cartan matrix and Bourbaki node order (`RowOfSeven.G12`).
- The outward tick / day vector `RowOfSeven.b12` (`DayClosedForm.Tvec`).
- Link-reading classification of the 12, 18, 4 cuts keeping 2, 1, 0 of our generations (run 1810).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.DayPicksTheCut

open Matrix
open Physics.SpaceTime.RowOfSeven
open Physics.SpaceTime.TetrahedronCarried
  (Smat wordMat matQ wordMat_preserves_G12 matQ_preserves_pairQ12B)
open Physics.SpaceTime.SeatsAndRho
open Physics.SpaceTime.CutsAreConjugate

/-- `⟨b, ρ⟩ = 6`. -/
theorem day_on_nu : pairQ12B b12 nu = 6 := by
  decide +kernel

/-- `⟨b, n_j⟩ = 0` for all `j : Fin 4`. -/
theorem day_on_nLinkQ (j : Fin 4) : pairQ12B b12 (nLinkQ j) = 0 := by
  revert j; decide +kernel

/-- Formula for the day pairing on any cut link `linkVec S a = (∑ x ∈ S, E x) + nu - E a`. -/
theorem day_on_linkVec (S : Finset (Fin 7)) (a : Fin 7) :
    pairQ12B b12 (linkVec S a) =
      (∑ x ∈ S, pairQ12B b12 (E x)) + 6 - pairQ12B b12 (E a) := by
  unfold linkVec
  rw [pairQ12B_sub_right, pairQ12B_add_right, pairQ12B_sum_right, day_on_nu]

theorem day_on_E_eval (a : Fin 7) :
    pairQ12B b12 (E a) =
      if a = 0 then 1 else if a = 1 then 0 else if a = 2 then -1 else -2 := by
  rcases day_on_E with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  fin_cases a <;> simp [h0, h1, h2, h3, h4, h5, h6]

/-- For a `4`-element subset `S ⊆ Fin 7`, `⟨b, n_{S,a}⟩` is equal for all `a ∈ S`
if and only if `S = {3, 4, 5, 6}` (seats `4, 5, 6, 7`). -/
theorem day_constant_on_links_iff (S : Finset (Fin 7)) (hS : S.card = 4) :
    (∀ a ∈ S, ∀ c ∈ S, pairQ12B b12 (linkVec S a) = pairQ12B b12 (linkVec S c)) ↔
      S = stdSet := by
  constructor
  · intro hconst
    -- Since S.card = 4 and {0, 1, 2}.card = 3, there exists c0 ∈ S with c0 ∈ stdSet.
    have hnot_sub : ¬ S ⊆ ({0, 1, 2} : Finset (Fin 7)) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      have h3 : ({0, 1, 2} : Finset (Fin 7)).card = 3 := by decide
      omega
    rcases Finset.not_subset.mp hnot_sub with ⟨c0, hc0S, hc0_not⟩
    have hc0_val : pairQ12B b12 (E c0) = -2 := by
      have hge3 : c0 ≠ 0 ∧ c0 ≠ 1 ∧ c0 ≠ 2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc0_not
        exact hc0_not
      rw [day_on_E_eval c0]
      simp [hge3.1, hge3.2.1, hge3.2.2]
    have hS_sub : S ⊆ stdSet := by
      intro a haS
      have heq := hconst a haS c0 hc0S
      rw [day_on_linkVec, day_on_linkVec] at heq
      have hEa : pairQ12B b12 (E a) = -2 := by linarith
      rw [day_on_E_eval a] at hEa
      simp only [stdSet, Finset.mem_insert, Finset.mem_singleton]
      fin_cases a <;> simp at hEa ⊢; norm_num at hEa
    exact Finset.eq_of_subset_of_card_le hS_sub (by rw [hS]; decide)
  · rintro rfl a ha c hc
    rw [day_on_linkVec, day_on_linkVec]
    have ha2 : pairQ12B b12 (E a) = -2 := by
      simp only [stdSet, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> decide +kernel
    have hc2 : pairQ12B b12 (E c) = -2 := by
      simp only [stdSet, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> decide +kernel
    rw [ha2, hc2]

/-- A permutation `σ` of the `7` seats preserves the day readings `⟨b, E (σ a)⟩ = ⟨b, E a⟩`
iff `σ` fixes seats `0, 1, 2` (`1, 2, 3`). -/
theorem perm_fixes_day_iff (σ : Equiv.Perm (Fin 7)) :
    (∀ a : Fin 7, pairQ12B b12 (E (σ a)) = pairQ12B b12 (E a)) ↔
      (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rw [day_on_E_eval 0] at h0; rw [day_on_E_eval 1] at h1; rw [day_on_E_eval 2] at h2
    simp only [↓reduceIte] at h0 h1 h2
    rw [day_on_E_eval (σ 0)] at h0
    rw [day_on_E_eval (σ 1)] at h1
    rw [day_on_E_eval (σ 2)] at h2
    have hs0 : σ 0 = 0 := by
      match hq : σ 0 with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => simp [hq] at h0; try norm_num at h0
    have hs1 : σ 1 = 1 := by
      match hq : σ 1 with
      | ⟨1, _⟩ => rfl
      | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => simp [hq] at h1; try norm_num at h1
    have hs2 : σ 2 = 2 := by
      match hq : σ 2 with
      | ⟨2, _⟩ => rfl
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => simp [hq] at h2; try norm_num at h2
    exact ⟨hs0, hs1, hs2⟩
  · rintro ⟨hs0, hs1, hs2⟩ a
    by_cases ha0 : a = 0
    · rw [ha0, hs0]
    · by_cases ha1 : a = 1
      · rw [ha1, hs1]
      · by_cases ha2 : a = 2
        · rw [ha2, hs2]
        · have hne0 : σ a ≠ 0 := fun hq => ha0 (σ.injective (hq.trans hs0.symm))
          have hne1 : σ a ≠ 1 := fun hq => ha1 (σ.injective (hq.trans hs1.symm))
          have hne2 : σ a ≠ 2 := fun hq => ha2 (σ.injective (hq.trans hs2.symm))
          rw [day_on_E_eval (σ a), day_on_E_eval a]
          simp [ha0, ha1, ha2, hne0, hne1, hne2]

/-- Part of `b12` along `E_0..E_6`: `bRow := E_0 - E_2 - 2 (E_3 + E_4 + E_5 + E_6)`. -/
def bRow : Fin 12 → ℚ := E 0 - E 2 - (2 : ℚ) • (E 3 + E 4 + E 5 + E 6)

/-- Orthogonal remainder `bPerp := b12 - bRow` is annihilated by every `E_a` (`a : Fin 7`) and
fixed pointwise by all `s_7..s_12`. -/
theorem Smat_A6_fixes_bPerp (k : Fin 12) (hk : 6 ≤ k.val) :
    matQ (Smat k) *ᵥ (b12 - bRow) = b12 - bRow := by
  fin_cases k <;> simp at hk <;> decide +kernel

theorem wordMat_A6_fixes_bPerp (ws : List (Fin 12)) (hws : ∀ k ∈ ws, 6 ≤ k.val) :
    matQ (wordMat ws) *ᵥ (b12 - bRow) = b12 - bRow := by
  induction ws with
  | nil => simp [wordMat, matQ]
  | cons k ks ih =>
    have hk : 6 ≤ k.val := hws k (by simp)
    have hks : ∀ m ∈ ks, 6 ≤ m.val := fun m hm => hws m (by simp [hm])
    have hmul : matQ (wordMat (k :: ks)) = matQ (Smat k) * matQ (wordMat ks) := by
      unfold matQ; rw [wordMat, Matrix.map_mul]
    rw [hmul, ← Matrix.mulVec_mulVec, ih hks, Smat_A6_fixes_bPerp k hk]

/-- A `W(A6)` word fixes `b12` itself iff `permOfWord ws` fixes seats `0, 1, 2` (`1, 2, 3`). -/
theorem word_fixes_b12_iff (ws : List (Fin 6)) :
    matQ (wordMat (liftWord ws)) *ᵥ b12 = b12 ↔
      (permOfWord ws 0 = 0 ∧ permOfWord ws 1 = 1 ∧ permOfWord ws 2 = 2) := by
  have hdec : b12 = (b12 - bRow) + bRow := by abel
  constructor
  · intro hfix
    have hpair : ∀ a : Fin 7, pairQ12B b12 (E ((permOfWord ws).symm a)) = pairQ12B b12 (E a) := by
      intro a
      calc pairQ12B b12 (E ((permOfWord ws).symm a))
          = pairQ12B (matQ (wordMat (liftWord ws)) *ᵥ b12)
              (matQ (wordMat (liftWord ws)) *ᵥ E ((permOfWord ws).symm a)) :=
            (matQ_preserves_pairQ12B (wordMat_preserves_G12 (liftWord ws)) _ _).symm
        _ = pairQ12B b12 (E (permOfWord ws ((permOfWord ws).symm a))) := by
            rw [hfix, wordMat_on_E ws]
        _ = pairQ12B b12 (E a) := by simp
    have hsym : (permOfWord ws).symm 0 = 0 ∧ (permOfWord ws).symm 1 = 1 ∧
        (permOfWord ws).symm 2 = 2 :=
      (perm_fixes_day_iff (permOfWord ws).symm).mp hpair
    refine ⟨?_, ?_, ?_⟩
    · exact ((permOfWord ws).eq_symm_apply).mp hsym.1.symm
    · exact ((permOfWord ws).eq_symm_apply).mp hsym.2.1.symm
    · exact ((permOfWord ws).eq_symm_apply).mp hsym.2.2.symm
  · rintro ⟨hs0, hs1, hs2⟩
    have hsum : E 3 + E 4 + E 5 + E 6 = ∑ b ∈ stdSet, E b := by decide +kernel
    have him : Finset.image (permOfWord ws) stdSet = stdSet := by
      ext x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_contra hnot
        have hpx3 : (permOfWord ws y).val < 3 := by
          simp only [stdSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hnot; omega
        have hy_ge : 3 ≤ y.val := by
          simp only [stdSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hy; omega
        have hq : permOfWord ws y = 0 ∨ permOfWord ws y = 1 ∨ permOfWord ws y = 2 := by
          match hqm : (permOfWord ws y).val with
          | 0 => left; exact Fin.ext hqm
          | 1 => right; left; exact Fin.ext hqm
          | 2 => right; right; exact Fin.ext hqm
          | _ + 3 => omega
        rcases hq with h0 | h1 | h2
        · have := (permOfWord ws).injective (h0.trans hs0.symm); omega
        · have := (permOfWord ws).injective (h1.trans hs1.symm); omega
        · have := (permOfWord ws).injective (h2.trans hs2.symm); omega
      · intro hx
        refine ⟨(permOfWord ws).symm x, ?_, (permOfWord ws).apply_symm_apply x⟩
        by_contra hnot
        have hx3 : ¬ x.val < 3 := by
          simp only [stdSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx; omega
        have hpy3 : ((permOfWord ws).symm x).val < 3 := by
          simp only [stdSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hnot; omega
        have hy012 : (permOfWord ws).symm x = 0 ∨ (permOfWord ws).symm x = 1 ∨
            (permOfWord ws).symm x = 2 := by
          generalize (permOfWord ws).symm x = q at hpy3
          fin_cases q <;> simp at hpy3 ⊢
        rcases hy012 with h0 | h1 | h2
        · have := congrArg (permOfWord ws) h0; simp [hs0] at this; omega
        · have := congrArg (permOfWord ws) h1; simp [hs1] at this; omega
        · have := congrArg (permOfWord ws) h2; simp [hs2] at this; omega
    have hbRow_fix : matQ (wordMat (liftWord ws)) *ᵥ bRow = bRow := by
      unfold bRow
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, wordMat_on_E ws 0,
        wordMat_on_E ws 2, hs0, hs2, hsum, Matrix.mulVec_sum]
      have hcongr : ∑ b ∈ stdSet, matQ (wordMat (liftWord ws)) *ᵥ E b = ∑ b ∈ stdSet, E b := by
        calc ∑ b ∈ stdSet, matQ (wordMat (liftWord ws)) *ᵥ E b
            = ∑ b ∈ stdSet, E (permOfWord ws b) := Finset.sum_congr rfl fun b _ => wordMat_on_E ws b
          _ = ∑ b ∈ Finset.image (permOfWord ws) stdSet, E b := by
              rw [Finset.sum_image]; intro x _ y _ hxy; exact (permOfWord ws).injective hxy
          _ = ∑ b ∈ stdSet, E b := by rw [him]
      rw [hcongr]
    conv_lhs => rw [hdec]
    rw [Matrix.mulVec_add, wordMat_A6_fixes_bPerp (liftWord ws) (liftWord_ge6 ws), hbRow_fix, ← hdec]

#print axioms day_constant_on_links_iff
#print axioms perm_fixes_day_iff
#print axioms word_fixes_b12_iff

end Physics.SpaceTime.DayPicksTheCut
