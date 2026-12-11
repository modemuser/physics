import Mathlib
import Physics.Particles.TheFiveChi
import Physics.Particles.TheFiveAreUnique
import Physics.Particles.TheTickTurnsTheFive
import Physics.Particles.InAllOrders
import Physics.Particles.EachChiTakesAStorey

/-!
# Only Five Is Kept by the Tick (`OnlyFiveIsKept`)

**Records:** CRY-1685
**Shows:**
- Proves the main results (W_fixed_eq_smul_bDay, W_inj, mut_pos1_inj_any, pair_smul_bDay, k_mul_eq_30_sq, only_five_is_kept, only_five_is_kept_all_orders) on the module's objects.
**Does not show:**
- None beyond what `InAllOrders` and `EachChiTakesAStorey` state. No `sorry`, no `axiom`, no `native_decide`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.OnlyFiveIsKept

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks
  (W b W_pow_30 W_fixes_b W_fixed_iff)
open Physics.Tick.NoFamilySafeTickFrame (WOfOrd entries256)
open Physics.Tick.CountsOfARoot (Vec8 Mat8)
open Physics.Tick.LabelFreeInAllOrders (evalFix label_free_in_all_orders)
open Physics.SpaceTime.ATowerAtEveryPixel (rl_iff_pair_two)
open Physics.Particles.TheFiveChi (bDay chiFive the_five_chi)
open Physics.Particles.TheFiveAreUnique (the_five_are_unique)
open Physics.Particles.TheTickTurnsTheFive (the_tick_turns_the_five)
open Physics.Particles.EachChiTakesAStorey (no_more_than_eight sum_sq_eq)

/-- Every integer vector fixed by `W` is an integer multiple of `bDay`. -/
theorem W_fixed_eq_smul_bDay (s : Vec8) (hs : W *ᵥ s = s) : s = (s 7) • bDay := by
  let sQ : Fin 8 → ℚ := fun i => (s i : ℚ)
  have hsQ : (W.map (Int.cast : ℤ → ℚ)) *ᵥ sQ = sQ := by
    ext i
    have hi := congrFun hs i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, sQ] at hi ⊢
    exact_mod_cast hi
  obtain ⟨c, hc⟩ := (W_fixed_iff sQ).mp hsQ
  have hb7 : b 7 = -1 := by decide
  have hc7 : (s 7 : ℚ) = c * (b 7 : ℚ) := congrFun hc 7
  rw [hb7] at hc7
  have hce : c = -(s 7 : ℚ) := by push_cast at hc7; linarith
  ext i
  have hci : (s i : ℚ) = c * (b i : ℚ) := congrFun hc i
  rw [hce] at hci
  have hbd : bDay i = -b i := rfl
  simp only [Pi.smul_apply, smul_eq_mul, hbd]
  have hq : ((s i : ℤ) : ℚ) = ((-(s 7 * b i) : ℤ) : ℚ) := by
    push_cast; rw [hci]; ring
  have hci' : s i = -(s 7 * b i) := Int.cast_injective hq
  linarith

private lemma W_inj : Function.Injective (fun v : Vec8 => W *ᵥ v) := by
  intro u v h
  have hpow : (W ^ 30) *ᵥ u = (W ^ 30) *ᵥ v := by
    have hstep : ∀ m : ℕ, (W ^ (m + 1)) *ᵥ u = (W ^ (m + 1)) *ᵥ v := by
      intro m
      induction m with
      | zero => simpa using h
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih]
    exact hstep 29
  simpa [W_pow_30] using hpow

private lemma mut_pos1_inj_any {k : ℕ} (r : Fin k → Vec8)
    (hr : ∀ i, r i ∈ rl) (hmut : ∀ i j, i ≠ j → pair (r i) (r j) = 1) :
    Function.Injective r := by
  intro i j hij
  by_contra hne
  have h1 : pair (r i) (r j) = 1 := hmut i j hne
  have h2 : pair (r i) (r i) = 2 := (rl_iff_pair_two (r i)).mp (hr i)
  rw [hij] at h1 h2
  linarith

private lemma pair_smul_bDay (m : ℤ) : pair (m • bDay) (m • bDay) = 30 * m ^ 2 := by
  have h30 : pair bDay bDay = 30 := the_five_chi.2.2.2.2.2.2.1
  unfold pair
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  change m * (m * pair bDay bDay) = 30 * m ^ 2
  rw [h30]
  ring

private lemma k_mul_eq_30_sq {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) {m : ℤ}
    (heq : (k : ℤ) * ((k : ℤ) + 1) = 30 * m ^ 2) :
    k = 5 ∧ (m = 1 ∨ m = -1) := by
  have hm_bound : m ^ 2 ≤ 2 := by nlinarith
  have hm_cases : m = -1 ∨ m = 0 ∨ m = 1 := by
    have : m ≤ 1 ∧ -1 ≤ m := ⟨by nlinarith, by nlinarith⟩
    omega
  rcases hm_cases with rfl | rfl | rfl
  · have : k = 5 := by nlinarith
    exact ⟨this, Or.inr rfl⟩
  · exfalso; nlinarith
  · have : k = 5 := by nlinarith
    exact ⟨this, Or.inl rfl⟩

/-- **Main theorem (`F10`, `CRY-1675`, standard order):**
    For any `k ≥ 1` and any mutually-`+1` `k`-tuple `r : Fin k → Vec8` in `rl`,
    `W` maps `{r i}` into itself iff `W *ᵥ (∑ i, r i) = ∑ i, r i` iff `k = 5` and
    `{r i}` is `{chiFive 0..4}` or `{-chiFive 0..4}`. -/
theorem only_five_is_kept (k : ℕ) (hk : 1 ≤ k) (r : Fin k → Vec8)
    (hr : ∀ i, r i ∈ rl) (hmut : ∀ i j, i ≠ j → pair (r i) (r j) = 1) :
    ((∀ i : Fin k, ∃ j : Fin k, W *ᵥ r i = r j) ↔ W *ᵥ (∑ i, r i) = ∑ i, r i) ∧
    (W *ᵥ (∑ i, r i) = ∑ i, r i ↔
      k = 5 ∧ (Finset.image r Finset.univ = Finset.image chiFive Finset.univ ∨
               Finset.image r Finset.univ = Finset.image (fun j => -chiFive j) Finset.univ)) := by
  have hinj : Function.Injective r := mut_pos1_inj_any r hr hmut
  have hsum_img : ∑ i : Fin k, r i = ∑ x ∈ Finset.image r Finset.univ, x :=
    (Finset.sum_image (f := id) (fun a _ b _ h => hinj h)).symm
  have h1 : (∀ i : Fin k, ∃ j : Fin k, W *ᵥ r i = r j) → W *ᵥ (∑ i, r i) = ∑ i, r i := by
    intro hkeep
    let S := Finset.image r Finset.univ
    have hsub : Finset.image (fun x => W *ᵥ x) S ⊆ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases hkeep i with ⟨j, hj⟩
      rw [hj]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have himg_eq : Finset.image (fun x => W *ᵥ x) S = S :=
      Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injective S W_inj).ge
    calc W *ᵥ (∑ i : Fin k, r i)
        = W *ᵥ (∑ x ∈ S, x) := by rw [hsum_img]
      _ = ∑ x ∈ S, W *ᵥ x := Matrix.mulVec_sum _ _ _
      _ = ∑ y ∈ Finset.image (fun x => W *ᵥ x) S, y :=
            (Finset.sum_image (f := id) (fun a _ b _ h => W_inj h)).symm
      _ = ∑ y ∈ S, y := by rw [himg_eq]
      _ = ∑ i : Fin k, r i := hsum_img.symm
  have h2 : W *ᵥ (∑ i, r i) = ∑ i, r i →
      k = 5 ∧ (Finset.image r Finset.univ = Finset.image chiFive Finset.univ ∨
               Finset.image r Finset.univ = Finset.image (fun j => -chiFive j) Finset.univ) := by
    intro hfix
    have hs := W_fixed_eq_smul_bDay (∑ i, r i) hfix
    have hk8 : k ≤ 8 := no_more_than_eight k r hr hmut
    have hnorm := sum_sq_eq k r hr hmut
    rw [hs, pair_smul_bDay] at hnorm
    obtain ⟨rfl, hm⟩ := k_mul_eq_30_sq hk hk8 hnorm.symm
    refine ⟨rfl, ?_⟩
    rcases hm with hm1 | hm1
    · right
      have hsum_eq : ∑ i : Fin 5, r i = bDay := by rw [hs, hm1]; simp
      exact the_five_are_unique.2.1 r hr hmut hsum_eq
    · left
      have hsum_eq : ∑ i : Fin 5, r i = -bDay := by rw [hs, hm1]; simp
      exact the_five_are_unique.1 r hr hmut hsum_eq
  have h3 : k = 5 ∧ (Finset.image r Finset.univ = Finset.image chiFive Finset.univ ∨
               Finset.image r Finset.univ = Finset.image (fun j => -chiFive j) Finset.univ) →
      ∀ i : Fin k, ∃ j : Fin k, W *ᵥ r i = r j := by
    rintro ⟨rfl, himg | himg⟩ i
    · have hi : r i ∈ Finset.image chiFive Finset.univ := by
        rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rcases Finset.mem_image.mp hi with ⟨a, _, ha⟩
      have hnext : W *ᵥ r i = chiFive (a + 1) := by rw [← ha, the_tick_turns_the_five.1]
      have hmem : chiFive (a + 1) ∈ Finset.image r Finset.univ := by
        rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (a + 1))
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      exact ⟨j, by rw [hnext, hj]⟩
    · have hi : r i ∈ Finset.image (fun j => -chiFive j) Finset.univ := by
        rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rcases Finset.mem_image.mp hi with ⟨a, _, ha⟩
      have hnext : W *ᵥ r i = -chiFive (a + 1) := by
        rw [← ha, Matrix.mulVec_neg, the_tick_turns_the_five.1]
      have hmem : -chiFive (a + 1) ∈ Finset.image r Finset.univ := by
        rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (a + 1))
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      exact ⟨j, by rw [hnext, hj]⟩
  exact ⟨⟨h1, fun hfix => h3 (h2 hfix)⟩, ⟨h2, fun hc => h1 (h3 hc)⟩⟩

/-- **All `256` orders (`F10`, `CRY-1675`, `CRY-1560`):**
    For every `e ∈ entries256`, the only mutually-`+1` root sets kept by `WOfOrd e.1` (equivalently
    whose sum is fixed by `WOfOrd e.1`) are the `5`-sets `{chiOrd e}` and `{-chiOrd e}`. -/
theorem only_five_is_kept_all_orders :
    ∀ e ∈ entries256,
      ∃ chiOrd : Fin 5 → Vec8,
        (∀ k : Fin 5, chiOrd k ∈ rl) ∧
        (∀ j k : Fin 5, pair (chiOrd j) (chiOrd k) = if j = k then 2 else 1) ∧
        (∀ (k : ℕ), 1 ≤ k → ∀ r : Fin k → Vec8,
          (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
          (((∀ i : Fin k, ∃ j : Fin k, WOfOrd e.1 *ᵥ r i = r j) ↔
            WOfOrd e.1 *ᵥ (∑ i, r i) = ∑ i, r i) ∧
           (WOfOrd e.1 *ᵥ (∑ i, r i) = ∑ i, r i ↔
            k = 5 ∧ (Finset.image r Finset.univ = Finset.image chiOrd Finset.univ ∨
                     Finset.image r Finset.univ = Finset.image (fun j => -chiOrd j) Finset.univ)))) := by
  intro e he
  obtain ⟨w, hGE, hinv1, hinv2, _, hconj, _⟩ := label_free_in_all_orders e he
  let G := evalFix w
  let Ginv := evalFix w.reverse
  have hGinvE : Ginvᵀ * E8 * Ginv = E8 := by
    calc Ginvᵀ * E8 * Ginv = Ginvᵀ * (Gᵀ * E8 * G) * Ginv := by rw [hGE]
      _ = (G * Ginv)ᵀ * E8 * (G * Ginv) := by simp only [Matrix.mul_assoc, Matrix.transpose_mul]
      _ = E8 := by rw [hinv2]; simp
  have hpres : ∀ (M : Mat8), Mᵀ * E8 * M = E8 → ∀ u v, pair (M *ᵥ u) (M *ᵥ v) = pair u v := by
    intro M hM u v; unfold pair
    calc (M *ᵥ u) ⬝ᵥ (E8 *ᵥ (M *ᵥ v))
        = (u ᵥ* Mᵀ) ⬝ᵥ (E8 *ᵥ (M *ᵥ v)) := by rw [Matrix.vecMul_transpose]
      _ = u ⬝ᵥ (Mᵀ *ᵥ (E8 *ᵥ (M *ᵥ v))) := by rw [← Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ ((Mᵀ * E8 * M) *ᵥ v) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = u ⬝ᵥ (E8 *ᵥ v) := by rw [hM]
  have hmrl : ∀ (M : Mat8), Mᵀ * E8 * M = E8 → ∀ {x : Vec8}, x ∈ rl → M *ᵥ x ∈ rl := by
    intro M hM x hx; rw [rl_iff_pair_two] at hx ⊢; rw [hpres M hM]; exact hx
  have hGGinv : ∀ v : Vec8, G *ᵥ (Ginv *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, hinv2, Matrix.one_mulVec]
  have hGinvG : ∀ v : Vec8, Ginv *ᵥ (G *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, hinv1, Matrix.one_mulVec]
  have hconj2 : Ginv * WOfOrd e.1 = W * Ginv := by
    calc Ginv * WOfOrd e.1 = (Ginv * WOfOrd e.1) * (G * Ginv) := by rw [hinv2, Matrix.mul_one]
      _ = (Ginv * WOfOrd e.1 * G) * Ginv := by simp only [Matrix.mul_assoc]
      _ = W * Ginv := by rw [hconj]
  have hconj3 : WOfOrd e.1 = G * W * Ginv := by
    calc WOfOrd e.1 = (G * Ginv) * WOfOrd e.1 := by rw [hinv2, Matrix.one_mul]
      _ = G * (Ginv * WOfOrd e.1) := by simp only [Matrix.mul_assoc]
      _ = G * (W * Ginv) := by rw [hconj2]
      _ = G * W * Ginv := by simp only [Matrix.mul_assoc]
  refine ⟨fun k => G *ᵥ chiFive k, fun k => hmrl G hGE (the_five_chi.1 k).1,
    fun j k => (hpres G hGE _ _).trans (the_five_chi.2.2.2.2.1 j k), ?_⟩
  intro k hk r hr hmut
  let r' : Fin k → Vec8 := fun i => Ginv *ᵥ r i
  have hr' : ∀ i, r' i ∈ rl := fun i => hmrl Ginv hGinvE (hr i)
  have hmut' : ∀ i j, i ≠ j → pair (r' i) (r' j) = 1 :=
    fun i j hij => (hpres Ginv hGinvE _ _).trans (hmut i j hij)
  have hmain := only_five_is_kept k hk r' hr' hmut'
  have hkeep_iff : (∀ i : Fin k, ∃ j : Fin k, WOfOrd e.1 *ᵥ r i = r j) ↔
      (∀ i : Fin k, ∃ j : Fin k, W *ᵥ r' i = r' j) := by
    constructor <;> intro h i <;> obtain ⟨j, hj⟩ := h i <;> refine ⟨j, ?_⟩
    · have := congrArg (fun v => Ginv *ᵥ v) hj
      simpa only [r', Matrix.mulVec_mulVec, hconj2] using this
    · have h1 : G *ᵥ (W *ᵥ (Ginv *ᵥ r i)) = G *ᵥ (Ginv *ᵥ r j) := congrArg (fun v => G *ᵥ v) hj
      rw [hGGinv] at h1
      calc WOfOrd e.1 *ᵥ r i
          = (G * W * Ginv) *ᵥ r i := by rw [hconj3]
        _ = (G * W) *ᵥ (Ginv *ᵥ r i) := by rw [← Matrix.mulVec_mulVec]
        _ = G *ᵥ (W *ᵥ (Ginv *ᵥ r i)) := by rw [← Matrix.mulVec_mulVec]
        _ = r j := h1
  have hfix_iff : WOfOrd e.1 *ᵥ (∑ i, r i) = ∑ i, r i ↔ W *ᵥ (∑ i, r' i) = ∑ i, r' i := by
    have hsum' : ∑ i, r' i = Ginv *ᵥ (∑ i, r i) := by simp [r', Matrix.mulVec_sum]
    rw [hsum']
    constructor <;> intro h
    · rw [Matrix.mulVec_mulVec, ← hconj2, ← Matrix.mulVec_mulVec, h]
    · have h1 := congrArg (fun v => G *ᵥ v) h
      rw [hGGinv] at h1
      calc WOfOrd e.1 *ᵥ (∑ i, r i)
          = (G * W * Ginv) *ᵥ (∑ i, r i) := by rw [hconj3]
        _ = (G * W) *ᵥ (Ginv *ᵥ (∑ i, r i)) := by rw [← Matrix.mulVec_mulVec]
        _ = G *ᵥ (W *ᵥ (Ginv *ᵥ (∑ i, r i))) := by rw [← Matrix.mulVec_mulVec]
        _ = ∑ i, r i := h1
  have himg_iff :
      (Finset.image r Finset.univ = Finset.image (fun j => G *ᵥ chiFive j) Finset.univ ∨
       Finset.image r Finset.univ = Finset.image (fun j => -(G *ᵥ chiFive j)) Finset.univ) ↔
      (Finset.image r' Finset.univ = Finset.image chiFive Finset.univ ∨
       Finset.image r' Finset.univ = Finset.image (fun j => -chiFive j) Finset.univ) := by
    have hG_img : ∀ (A B : Finset Vec8),
        Finset.image (fun v => Ginv *ᵥ v) A = B ↔ A = Finset.image (fun v => G *ᵥ v) B := by
      intro A B
      constructor <;> intro h
      · subst h; simp only [Finset.image_image, Function.comp_def, hGGinv, Finset.image_id']
      · subst h; simp only [Finset.image_image, Function.comp_def, hGinvG, Finset.image_id']
    have h1 : Finset.image r' Finset.univ = Finset.image (fun v => Ginv *ᵥ v) (Finset.image r Finset.univ) := by
      simp [r', Finset.image_image, Function.comp_def]
    have h2 : Finset.image (fun j => G *ᵥ chiFive j) Finset.univ =
        Finset.image (fun v => G *ᵥ v) (Finset.image chiFive Finset.univ) := by
      simp [Finset.image_image, Function.comp_def]
    have h3 : Finset.image (fun j => -(G *ᵥ chiFive j)) Finset.univ =
        Finset.image (fun v => G *ᵥ v) (Finset.image (fun j => -chiFive j) Finset.univ) := by
      simp [Finset.image_image, Function.comp_def, Matrix.mulVec_neg]
    rw [h1, h2, h3, ← hG_img, ← hG_img]
  rw [hkeep_iff, hfix_iff, himg_iff]
  exact hmain

end Physics.Particles.OnlyFiveIsKept
