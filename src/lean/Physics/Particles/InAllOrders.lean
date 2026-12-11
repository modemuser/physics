import Mathlib
import Physics.Particles.TheFiveChi
import Physics.Particles.TheFiveAreUnique
import Physics.Particles.TheTickTurnsTheFive
import Physics.Particles.AKindIsHowManyItMeets
import Physics.Tick.LabelFreeInAllOrders
import Physics.SpaceTime.ATowerAtEveryPixel

/-!
# The Five χ in All 256 Orders (`InAllOrders`)

**Records:** CRY-1683
**Shows:**
- Proves the main results (mat_preserves_pair, inv_preserves_E8, mat_preserves_rl, sum_thetaDualV8_eq, sum_bits_eq_daySum, five_in_all_orders) on the module's objects.
**Does not show:**
- Does not assign tick's-frame particle names (`tickKind`) in non-standard orders (`CRY-979`). No `sorry`, no `axiom`, no `native_decide`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.InAllOrders

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W theta)
open Physics.Tick.NoFamilySafeTickFrame (WOfOrd entries256)
open Physics.Tick.CountsOfARoot
  (Vec8 Mat8 toV8 dotV8 thetaDualV8 bDualV8 bDualV8_eq bit_eq_dotV8
   bit bitsOf emptyCount carryCount daySum)
open Physics.Tick.LabelFreeInAllOrders
  (evalFix label_free_in_all_orders)
open Physics.SpaceTime.ATowerAtEveryPixel (rl_iff_pair_two)
open Physics.Particles.TheFiveChi (bDay chiFive the_five_chi)
open Physics.Particles.TheFiveAreUnique (the_five_are_unique)
open Physics.Particles.TheTickTurnsTheFive (the_tick_turns_the_five)
open Physics.Particles.AKindIsHowManyItMeets
  (FivePattern patternOf HasFivePattern a_kind_is_how_many_it_meets)

private lemma mat_preserves_pair (M : Mat8) (hM : Mᵀ * E8 * M = E8) (u v : Vec8) :
    pair (M *ᵥ u) (M *ᵥ v) = pair u v := by
  unfold pair
  calc (M *ᵥ u) ⬝ᵥ (E8 *ᵥ (M *ᵥ v))
      = (u ᵥ* Mᵀ) ⬝ᵥ (E8 *ᵥ (M *ᵥ v)) := by rw [Matrix.vecMul_transpose]
    _ = u ⬝ᵥ (Mᵀ *ᵥ (E8 *ᵥ (M *ᵥ v))) := by rw [← Matrix.dotProduct_mulVec]
    _ = u ⬝ᵥ ((Mᵀ * E8 * M) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = u ⬝ᵥ (E8 *ᵥ v) := by rw [hM]

private lemma inv_preserves_E8 (G Ginv : Mat8) (hGE : Gᵀ * E8 * G = E8) (hinv : G * Ginv = 1) :
    Ginvᵀ * E8 * Ginv = E8 := by
  calc Ginvᵀ * E8 * Ginv
      = Ginvᵀ * (Gᵀ * E8 * G) * Ginv := by rw [hGE]
    _ = (Ginvᵀ * Gᵀ) * E8 * (G * Ginv) := by simp only [Matrix.mul_assoc]
    _ = (G * Ginv)ᵀ * E8 * (G * Ginv) := by rw [← Matrix.transpose_mul]
    _ = 1ᵀ * E8 * 1 := by rw [hinv]
    _ = E8 := by simp

private lemma mat_preserves_rl (M : Mat8) (hM : Mᵀ * E8 * M = E8) {r : Vec8} (hr : r ∈ rl) :
    M *ᵥ r ∈ rl := by
  rw [rl_iff_pair_two] at hr ⊢
  rw [mat_preserves_pair M hM r r]
  exact hr

/-- Label-free `30`-tick bits in orientation `e`. -/
def bitOrd (M : Mat8) (r : Vec8) (t : Fin 30) : ℤ := pair ((M ^ (t : ℕ)) *ᵥ r) theta

def emptyOrd (M : Mat8) (r : Vec8) : ℕ :=
  ((List.finRange 30).map (bitOrd M r)).countP (fun x => decide (x = 0))

def carryOrd (M : Mat8) (r : Vec8) : ℕ :=
  ((List.finRange 30).map (bitOrd M r)).countP (fun x => decide (x ≠ 0))

def daySumOrd (M : Mat8) (r : Vec8) : ℤ :=
  ∑ t : Fin 30, bitOrd M r t

private lemma sum_thetaDualV8_eq :
    (∑ t : Fin 30, (thetaDualV8 t).x0) = bDualV8.x0 ∧
    (∑ t : Fin 30, (thetaDualV8 t).x1) = bDualV8.x1 ∧
    (∑ t : Fin 30, (thetaDualV8 t).x2) = bDualV8.x2 ∧
    (∑ t : Fin 30, (thetaDualV8 t).x3) = bDualV8.x3 ∧
    (∑ t : Fin 30, (thetaDualV8 t).x4) = bDualV8.x4 ∧
    (∑ t : Fin 30, (thetaDualV8 t).x5) = bDualV8.x5 ∧
    (∑ t : Fin 30, (thetaDualV8 t).x6) = bDualV8.x6 ∧
    (∑ t : Fin 30, (thetaDualV8 t).x7) = bDualV8.x7 := by
  decide +kernel

private lemma sum_bits_eq_daySum (α : Vec8) :
    (∑ t : Fin 30, bit α t) = daySum α := by
  simp_rw [bit_eq_dotV8]
  rw [← bDualV8_eq]
  rcases sum_thetaDualV8_eq with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  simp only [dotV8, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private def classMatchesPatternOrd (E Q : ℕ) (p : FivePattern) : Bool :=
  match p with
  | .zero => decide ((E = 0 ∧ Q = 30) ∨ (E = 10 ∧ Q = 20))
  | .one => decide (E = 14 ∧ Q = 16)
  | .two => decide (E = 16 ∧ Q = 14)
  | .three => decide (E = 15 ∧ Q = 15)
  | .four => decide (E = 18 ∧ Q = 12)
  | .five => decide (E = 15 ∧ Q = 15)
  | .isChi => decide (E = 24 ∧ Q = 6)
  | .mover => decide (E = 18 ∧ Q = 12)

/-- **Main theorem (`F8`, `CRY-1624`, `CRY-1625`, `CRY-1560`, all `256` orders):**
    For every orientation `e ∈ entries256`, there exist `chiOrd : Fin 5 → Vec8` in `rl` and
    `bOrd : Vec8` such that:
    1. `chiOrd` are `5` distinct roots in `rl` with mutual products `+1`;
    2. `bOrd = -(∑ k, chiOrd k)`, `pair bOrd bOrd = 30`, `WOfOrd e.1 *ᵥ bOrd = bOrd`, and
       `WOfOrd e.1 *ᵥ chiOrd k = chiOrd (k + 1)`;
    3. For every `α : Vec8`, `daySumOrd (WOfOrd e.1) α = pair α bOrd = -∑ k, pair α (chiOrd k)`;
    4. Uniqueness: among mutually-`+1` five-root tuples in `rl`, only `{chiOrd k}` and `{-chiOrd k}`
       sum to `∓bOrd`;
    5. Label-free `F4`: for every `r ∈ rl`, there is a `p : FivePattern` matching `(emptyOrd, carryOrd)`
       whose witness on `Ginv *ᵥ r` is `AKindIsHowManyItMeets.HasFivePattern (Ginv *ᵥ r) p`. -/
theorem five_in_all_orders :
    ∀ e ∈ entries256,
      ∃ (chiOrd : Fin 5 → Vec8) (bOrd : Vec8) (Ginv : Mat8),
        (∀ k : Fin 5, chiOrd k ∈ rl) ∧
        Function.Injective chiOrd ∧
        (∀ j k : Fin 5, pair (chiOrd j) (chiOrd k) = if j = k then 2 else 1) ∧
        bOrd = -(∑ k : Fin 5, chiOrd k) ∧
        pair bOrd bOrd = 30 ∧
        WOfOrd e.1 *ᵥ bOrd = bOrd ∧
        (∀ k : Fin 5, WOfOrd e.1 *ᵥ chiOrd k = chiOrd (k + 1)) ∧
        (∀ α : Vec8, daySumOrd (WOfOrd e.1) α = pair α bOrd ∧
          daySumOrd (WOfOrd e.1) α = -∑ k : Fin 5, pair α (chiOrd k)) ∧
        (∀ r : Fin 5 → Vec8, (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
          ∑ i, r i = -bOrd → Finset.image r Finset.univ = Finset.image chiOrd Finset.univ) ∧
        (∀ r : Fin 5 → Vec8, (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
          ∑ i, r i = bOrd →
          Finset.image r Finset.univ = Finset.image (fun k => -chiOrd k) Finset.univ) ∧
        (∀ r ∈ rl, Ginv *ᵥ r ∈ rl ∧
          HasFivePattern (Ginv *ᵥ r) (patternOf (Ginv *ᵥ r)) ∧
          classMatchesPatternOrd (emptyOrd (WOfOrd e.1) r) (carryOrd (WOfOrd e.1) r)
            (patternOf (Ginv *ᵥ r)) = true) := by
  intro e he
  obtain ⟨w, hGE, hinv1, hinv2, _, hconj, hbit⟩ := label_free_in_all_orders e he
  let G := evalFix w
  let Ginv := evalFix w.reverse
  have hGinvE : Ginvᵀ * E8 * Ginv = E8 := inv_preserves_E8 G Ginv hGE hinv2
  let chiOrd : Fin 5 → Vec8 := fun k => G *ᵥ chiFive k
  let bOrd : Vec8 := G *ᵥ bDay
  have hGGinv : ∀ v : Vec8, G *ᵥ (Ginv *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, hinv2, Matrix.one_mulVec]
  have hGinvG : ∀ v : Vec8, Ginv *ᵥ (G *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, hinv1, Matrix.one_mulVec]
  have hWG : WOfOrd e.1 * G = G * W := by
    calc WOfOrd e.1 * G
        = (G * Ginv) * (WOfOrd e.1 * G) := by rw [hinv2, Matrix.one_mul]
      _ = G * (Ginv * WOfOrd e.1 * G) := by simp only [Matrix.mul_assoc]
      _ = G * W := by rw [hconj]
  have hW_bDay : W *ᵥ bDay = bDay := by
    have h := Physics.Tick.TickIsThreeClocks.W_fixes_b
    unfold bDay
    rw [Matrix.mulVec_neg, h]
  refine ⟨chiOrd, bOrd, Ginv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; exact mat_preserves_rl G hGE (the_five_chi.1 k).1
  · intro j k h
    apply the_five_chi.2.2.1
    have h1 := congrArg (fun v => Ginv *ᵥ v) h
    simpa only [chiOrd, hGinvG] using h1
  · intro j k
    exact (mat_preserves_pair G hGE (chiFive j) (chiFive k)).trans (the_five_chi.2.2.2.2.1 j k)
  · simp only [bOrd, chiOrd, ← Matrix.mulVec_sum, ← Matrix.mulVec_neg]
    rw [the_five_chi.2.2.2.2.2.1]
  · exact (mat_preserves_pair G hGE bDay bDay).trans the_five_chi.2.2.2.2.2.2.1
  · calc WOfOrd e.1 *ᵥ bOrd
        = (WOfOrd e.1 * G) *ᵥ bDay := by simp only [bOrd, Matrix.mulVec_mulVec]
      _ = (G * W) *ᵥ bDay := by rw [hWG]
      _ = G *ᵥ (W *ᵥ bDay) := by simp only [Matrix.mulVec_mulVec]
      _ = bOrd := by rw [hW_bDay]
  · intro k
    calc WOfOrd e.1 *ᵥ chiOrd k
        = (WOfOrd e.1 * G) *ᵥ chiFive k := by simp only [chiOrd, Matrix.mulVec_mulVec]
      _ = (G * W) *ᵥ chiFive k := by rw [hWG]
      _ = G *ᵥ (W *ᵥ chiFive k) := by simp only [Matrix.mulVec_mulVec]
      _ = chiOrd (k + 1) := by rw [the_tick_turns_the_five.1 k]
  · intro α
    have hday_eq : daySumOrd (WOfOrd e.1) α = daySum (Ginv *ᵥ α) := by
      unfold daySumOrd bitOrd
      have hcongr : (∑ t : Fin 30, pair ((WOfOrd e.1 ^ (t : ℕ)) *ᵥ α) theta) =
          ∑ t : Fin 30, bit (Ginv *ᵥ α) t :=
        Finset.sum_congr rfl fun t _ => hbit α t
      rw [hcongr, sum_bits_eq_daySum]
    have hp_b : pair α bOrd = pair (Ginv *ᵥ α) bDay := by
      calc pair α (G *ᵥ bDay)
          = pair (G *ᵥ (Ginv *ᵥ α)) (G *ᵥ bDay) := by rw [hGGinv]
        _ = pair (Ginv *ᵥ α) bDay := mat_preserves_pair G hGE (Ginv *ᵥ α) bDay
    have hp_chi : ∀ k : Fin 5, pair α (chiOrd k) = pair (Ginv *ᵥ α) (chiFive k) := by
      intro k
      calc pair α (G *ᵥ chiFive k)
          = pair (G *ᵥ (Ginv *ᵥ α)) (G *ᵥ chiFive k) := by rw [hGGinv]
        _ = pair (Ginv *ᵥ α) (chiFive k) := mat_preserves_pair G hGE (Ginv *ᵥ α) (chiFive k)
    rw [hday_eq, hp_b]
    simp_rw [hp_chi]
    exact the_five_chi.2.2.2.2.2.2.2 (Ginv *ᵥ α)
  · intro r hr hmut hsum
    let r' : Fin 5 → Vec8 := fun i => Ginv *ᵥ r i
    have hr' : ∀ i, r' i ∈ rl := fun i => mat_preserves_rl Ginv hGinvE (hr i)
    have hmut' : ∀ i j, i ≠ j → pair (r' i) (r' j) = 1 := fun i j hij =>
      (mat_preserves_pair Ginv hGinvE (r i) (r j)).trans (hmut i j hij)
    have hsum' : ∑ i, r' i = -bDay := by
      simp only [r', ← Matrix.mulVec_sum, hsum, Matrix.mulVec_neg, bOrd, hGinvG]
    have himg := the_five_are_unique.1 r' hr' hmut' hsum'
    have hmap := congrArg (Finset.image (fun v : Vec8 => G *ᵥ v)) himg
    simp only [Finset.image_image, Function.comp_def, r', hGGinv] at hmap
    exact hmap
  · intro r hr hmut hsum
    let r' : Fin 5 → Vec8 := fun i => Ginv *ᵥ r i
    have hr' : ∀ i, r' i ∈ rl := fun i => mat_preserves_rl Ginv hGinvE (hr i)
    have hmut' : ∀ i j, i ≠ j → pair (r' i) (r' j) = 1 := fun i j hij =>
      (mat_preserves_pair Ginv hGinvE (r i) (r j)).trans (hmut i j hij)
    have hsum' : ∑ i, r' i = bDay := by
      simp only [r', ← Matrix.mulVec_sum, hsum, bOrd, hGinvG]
    have himg := the_five_are_unique.2.1 r' hr' hmut' hsum'
    have hmap := congrArg (Finset.image (fun v : Vec8 => G *ᵥ v)) himg
    simp only [Finset.image_image, Function.comp_def, r', hGGinv, Matrix.mulVec_neg] at hmap
    exact hmap
  · intro r hr
    have hr' : Ginv *ᵥ r ∈ rl := mat_preserves_rl Ginv hGinvE hr
    have hbits : (List.finRange 30).map (bitOrd (WOfOrd e.1) r) = bitsOf (Ginv *ᵥ r) := by
      unfold bitsOf bitOrd bit
      exact List.map_congr_left fun t _ => hbit r t
    have hE : emptyOrd (WOfOrd e.1) r = emptyCount (Ginv *ᵥ r) := by
      unfold emptyOrd emptyCount; rw [hbits]
    have hQ : carryOrd (WOfOrd e.1) r = carryCount (Ginv *ᵥ r) := by
      unfold carryOrd carryCount; rw [hbits]
    have hcls := a_kind_is_how_many_it_meets.2.2.2 (Ginv *ᵥ r) hr'
    refine ⟨hr', a_kind_is_how_many_it_meets.1 (Ginv *ᵥ r) hr', ?_⟩
    rw [hE, hQ]
    cases hpat : patternOf (Ginv *ᵥ r) <;> rw [hpat] at hcls <;> exact hcls

end Physics.Particles.InAllOrders
