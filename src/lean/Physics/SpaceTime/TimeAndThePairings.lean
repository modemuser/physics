import Mathlib
import Physics.SpaceTime.SpaceTimeNullLinks

/-!
# Time and the Three Pairings (`TimeAndThePairings`)

**Records:** CRY-1692
**Shows:**
- Proves the main results (wVec_eq_timeVec, pairE12_symm, pairE12_add_left, pairE12_add_right, pairE12_smul_left, pairE12_smul_right, pairE12_sum_left, pairE12_sum_right) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TimeAndThePairings

open Physics.Particles.E10126AndE11E12GravityLine (pairE)
open Physics.SpaceTime.SpaceTimeNullLinks
  (nLink timeVec e8Root nLink_null nLink_pair_ne nLink_orth_E8)

/-- `w = n_0 + n_1 + n_2 + n_3` (the time vector in `E_{12}`). -/
def wVec : Fin 12 → ℤ := nLink 3 0 + nLink 3 1 + nLink 3 2 + nLink 3 3

/-- The three balanced `(+, +, -, -)` pairings of the four null links. -/
def xVec : Fin 12 → ℤ := nLink 3 0 + nLink 3 1 - nLink 3 2 - nLink 3 3
def yVec : Fin 12 → ℤ := nLink 3 0 - nLink 3 1 + nLink 3 2 - nLink 3 3
def zVec : Fin 12 → ℤ := nLink 3 0 - nLink 3 1 - nLink 3 2 + nLink 3 3

/-- Integer linear combination `∑ i, a i • n_i` on the four links. -/
def linkComb (a : Fin 4 → ℤ) : Fin 12 → ℤ := ∑ i : Fin 4, a i • nLink 3 i

lemma wVec_eq_timeVec : wVec = timeVec 3 := by
  ext j
  rw [timeVec, Finset.sum_apply, Fin.sum_univ_four]
  simp only [wVec, Pi.add_apply]

private lemma pairE12_symm (u v : Fin 12 → ℤ) : pairE 12 u v = pairE 12 v u := by
  have hc : Matrix.transpose (Physics.Particles.E10126AndE11E12GravityLine.cartanE 12) =
      Physics.Particles.E10126AndE11E12GravityLine.cartanE 12 := by
    decide
  unfold pairE
  calc u ⬝ᵥ Matrix.mulVec (Physics.Particles.E10126AndE11E12GravityLine.cartanE 12) v
      = Matrix.vecMul u (Physics.Particles.E10126AndE11E12GravityLine.cartanE 12) ⬝ᵥ v := by
          rw [Matrix.dotProduct_mulVec]
    _ = Matrix.vecMul u (Matrix.transpose (Physics.Particles.E10126AndE11E12GravityLine.cartanE 12)) ⬝ᵥ v := by
          rw [hc]
    _ = Matrix.mulVec (Physics.Particles.E10126AndE11E12GravityLine.cartanE 12) u ⬝ᵥ v := by
          rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ Matrix.mulVec (Physics.Particles.E10126AndE11E12GravityLine.cartanE 12) u := by
          rw [dotProduct_comm]

private lemma pairE12_add_left (u v w : Fin 12 → ℤ) :
    pairE 12 (u + v) w = pairE 12 u w + pairE 12 v w := by
  unfold pairE; rw [add_dotProduct]

private lemma pairE12_add_right (u v w : Fin 12 → ℤ) :
    pairE 12 u (v + w) = pairE 12 u v + pairE 12 u w := by
  unfold pairE; rw [Matrix.mulVec_add, dotProduct_add]

private lemma pairE12_smul_left (c : ℤ) (u v : Fin 12 → ℤ) :
    pairE 12 (c • u) v = c * pairE 12 u v := by
  unfold pairE; exact smul_dotProduct c u _

private lemma pairE12_smul_right (c : ℤ) (u v : Fin 12 → ℤ) :
    pairE 12 u (c • v) = c * pairE 12 u v := by
  unfold pairE; rw [Matrix.mulVec_smul, dotProduct_smul]; rfl

private lemma pairE12_sum_left (f : Fin 4 → Fin 12 → ℤ) (v : Fin 12 → ℤ) :
    pairE 12 (∑ i : Fin 4, f i) v = ∑ i : Fin 4, pairE 12 (f i) v := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [pairE12_add_left, add_assoc]

private lemma pairE12_sum_right (u : Fin 12 → ℤ) (g : Fin 4 → Fin 12 → ℤ) :
    pairE 12 u (∑ j : Fin 4, g j) = ∑ j : Fin 4, pairE 12 u (g j) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [pairE12_add_right, add_assoc]

/-- Exact `E_{12}` inner product of any two integer link vectors `linkComb a` and `linkComb b`:
    `∑ a_i b_i - (∑ a_i)(∑ b_j)`. -/
theorem pairE_linkComb (a b : Fin 4 → ℤ) :
    pairE 12 (linkComb a) (linkComb b) =
      (∑ i : Fin 4, a i * b i) - (∑ i : Fin 4, a i) * (∑ j : Fin 4, b j) := by
  unfold linkComb
  rw [pairE12_sum_left]
  have hterm : ∀ i : Fin 4,
      pairE 12 (a i • nLink 3 i) (∑ j : Fin 4, b j • nLink 3 j) =
      a i * b i - a i * (∑ j : Fin 4, b j) := by
    intro i
    rw [pairE12_smul_left, pairE12_sum_right]
    have hj : ∀ j : Fin 4, pairE 12 (nLink 3 i) (b j • nLink 3 j) =
        (if i = j then 0 else -b j) := by
      intro j
      rw [pairE12_smul_right]
      by_cases hij : i = j
      · subst hij
        have h0 : pairE 12 (nLink 3 i) (nLink 3 i) = 0 := nLink_null 3 i
        simp [h0]
      · have h1 : pairE 12 (nLink 3 i) (nLink 3 j) = -1 := nLink_pair_ne 3 hij
        simp [hij, h1]
    simp_rw [hj]
    fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
  simp_rw [hterm, Fin.sum_univ_four]
  ring

lemma wVec_eq_comb : wVec = linkComb ![1, 1, 1, 1] := by
  ext j; simp [wVec, linkComb, Fin.sum_univ_four]
lemma xVec_eq_comb : xVec = linkComb ![1, 1, -1, -1] := by
  ext j; simp [xVec, linkComb, Fin.sum_univ_four]; ring
lemma yVec_eq_comb : yVec = linkComb ![1, -1, 1, -1] := by
  ext j; simp [yVec, linkComb, Fin.sum_univ_four]; ring
lemma zVec_eq_comb : zVec = linkComb ![1, -1, -1, 1] := by
  ext j; simp [zVec, linkComb, Fin.sum_univ_four]; ring

/-- **Norms and mutual orthogonality of `w, x, y, z` and orthogonality to `E_8` (`CRY-1620`):** -/
theorem time_and_pairings_norms_orth :
    pairE 12 wVec wVec = -12 ∧
    pairE 12 xVec xVec = 4 ∧
    pairE 12 yVec yVec = 4 ∧
    pairE 12 zVec zVec = 4 ∧
    pairE 12 wVec xVec = 0 ∧
    pairE 12 wVec yVec = 0 ∧
    pairE 12 wVec zVec = 0 ∧
    pairE 12 xVec yVec = 0 ∧
    pairE 12 xVec zVec = 0 ∧
    pairE 12 yVec zVec = 0 ∧
    (∀ k : Fin 8,
      pairE 12 wVec (e8Root 3 k) = 0 ∧
      pairE 12 xVec (e8Root 3 k) = 0 ∧
      pairE 12 yVec (e8Root 3 k) = 0 ∧
      pairE 12 zVec (e8Root 3 k) = 0) := by
  rw [wVec_eq_comb, xVec_eq_comb, yVec_eq_comb, zVec_eq_comb]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k => ?_⟩
  · rw [pairE_linkComb]; norm_num [Fin.sum_univ_four]
  · rw [pairE_linkComb]; norm_num [Fin.sum_univ_four]
  · rw [pairE_linkComb]; norm_num [Fin.sum_univ_four]
  · rw [pairE_linkComb]; norm_num [Fin.sum_univ_four]
  · rw [pairE_linkComb]; norm_num [Fin.sum_univ_four]
  · rw [pairE_linkComb]; norm_num [Fin.sum_univ_four]
  · rw [pairE_linkComb]; norm_num [Fin.sum_univ_four]
  · rw [pairE_linkComb]; norm_num [Fin.sum_univ_four]
  · rw [pairE_linkComb]; norm_num [Fin.sum_univ_four]
  · rw [pairE_linkComb]; norm_num [Fin.sum_univ_four]
  · have hnk : ∀ i : Fin 4, pairE 12 (nLink 3 i) (e8Root 3 k) = 0 := fun i =>
      nLink_orth_E8 3 i k
    have hc : ∀ a : Fin 4 → ℤ, pairE 12 (linkComb a) (e8Root 3 k) = 0 := fun a => by
      unfold linkComb; rw [pairE12_sum_left]
      exact Finset.sum_eq_zero fun i _ => by rw [pairE12_smul_left, hnk i, mul_zero]
    exact ⟨hc _, hc _, hc _, hc _⟩

theorem linkComb_inj : Function.Injective linkComb := by
  intro a b hab
  ext i
  have hi : pairE 12 (linkComb a) (nLink 3 i) = pairE 12 (linkComb b) (nLink 3 i) := by rw [hab]
  have hj : ∀ c : Fin 4 → ℤ, 3 * c i = 3 * pairE 12 (linkComb c) (nLink 3 i) -
      ∑ j : Fin 4, pairE 12 (linkComb c) (nLink 3 j) := by
    intro c
    have hni : ∀ k : Fin 4, nLink 3 k = linkComb (fun l => if l = k then 1 else 0) := by
      intro k; simp [linkComb]
    simp_rw [hni, pairE_linkComb]
    fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
  have hsum := congrArg (fun x => ∑ j : Fin 4, pairE 12 x (nLink 3 j)) hab
  linarith [hj a, hj b]

/-- **Sign-combination uniqueness (`CRY-1620`):**
    Among all `16` `±1` combinations `linkComb s` (`s i ∈ {1, -1}`):
    - `pairE 12 (linkComb s) (linkComb s) = -12 ↔ linkComb s = wVec ∨ linkComb s = -wVec`;
    - `pairE 12 (linkComb s) wVec = 0 ↔ pairE 12 (linkComb s) (linkComb s) = 4 ↔
        linkComb s ∈ ({xVec, -xVec, yVec, -yVec, zVec, -zVec} : Set (Fin 12 → ℤ))`. -/
theorem sign_combinations_unique (s : Fin 4 → ℤ) (hs : ∀ i : Fin 4, s i = 1 ∨ s i = -1) :
    (pairE 12 (linkComb s) (linkComb s) = -12 ↔ linkComb s = wVec ∨ linkComb s = -wVec) ∧
    (pairE 12 (linkComb s) wVec = 0 ↔ pairE 12 (linkComb s) (linkComb s) = 4) ∧
    (pairE 12 (linkComb s) (linkComb s) = 4 ↔
      linkComb s = xVec ∨ linkComb s = -xVec ∨
      linkComb s = yVec ∨ linkComb s = -yVec ∨
      linkComb s = zVec ∨ linkComb s = -zVec) := by
  have hn : pairE 12 (linkComb s) (linkComb s) = 4 - (s 0 + s 1 + s 2 + s 3) ^ 2 := by
    rw [pairE_linkComb, Fin.sum_univ_four, Fin.sum_univ_four]
    have hsq : ∀ i : Fin 4, s i * s i = 1 := fun i => by rcases hs i with h | h <;> rw [h] <;> norm_num
    rw [hsq 0, hsq 1, hsq 2, hsq 3]; ring
  have hw : pairE 12 (linkComb s) wVec = -3 * (s 0 + s 1 + s 2 + s 3) := by
    rw [wVec_eq_comb, pairE_linkComb]
    simp [Fin.sum_univ_four]; ring
  have hneg : ∀ a : Fin 4 → ℤ, -linkComb a = linkComb (fun i => -a i) := by
    intro a; ext j; simp [linkComb, Fin.sum_univ_four]
  have hwP : linkComb ![1, 1, 1, 1] = wVec := wVec_eq_comb.symm
  have hwN : linkComb ![-1, -1, -1, -1] = -wVec := by
    rw [wVec_eq_comb, hneg]; congr 1; ext i; fin_cases i <;> rfl
  have hxP : linkComb ![1, 1, -1, -1] = xVec := xVec_eq_comb.symm
  have hxN : linkComb ![-1, -1, 1, 1] = -xVec := by
    rw [xVec_eq_comb, hneg]; congr 1; ext i; fin_cases i <;> rfl
  have hyP : linkComb ![1, -1, 1, -1] = yVec := yVec_eq_comb.symm
  have hyN : linkComb ![-1, 1, -1, 1] = -yVec := by
    rw [yVec_eq_comb, hneg]; congr 1; ext i; fin_cases i <;> rfl
  have hzP : linkComb ![1, -1, -1, 1] = zVec := zVec_eq_comb.symm
  have hzN : linkComb ![-1, 1, 1, -1] = -zVec := by
    rw [zVec_eq_comb, hneg]; congr 1; ext i; fin_cases i <;> rfl
  have hs_eq : s = ![s 0, s 1, s 2, s 3] := by ext i; fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      rw [hn] at h
      rw [hs_eq]
      rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;>
        rcases hs 2 with h2 | h2 <;> rcases hs 3 with h3 | h3 <;>
        (simp only [h0, h1, h2, h3] at h ⊢;
         first | (norm_num at h; done)
               | (left; ext j; simp [wVec, linkComb, Fin.sum_univ_four]; done)
               | (right; ext j; simp [wVec, linkComb, Fin.sum_univ_four]; ring))
    · intro h
      have nt := time_and_pairings_norms_orth
      rcases h with h | h <;> rw [h]
      · exact nt.1
      · unfold pairE; rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]; exact nt.1
  · rw [hn, hw]
    constructor <;> intro h
    · have : s 0 + s 1 + s 2 + s 3 = 0 := by omega
      rw [this]; ring
    · have : s 0 + s 1 + s 2 + s 3 = 0 := by nlinarith
      rw [this]; ring
  · constructor
    · intro h
      rw [hn] at h
      have hz : s 0 + s 1 + s 2 + s 3 = 0 := by nlinarith
      rw [hs_eq]
      rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;>
        rcases hs 2 with h2 | h2 <;> rcases hs 3 with h3 | h3 <;>
        (simp only [h0, h1, h2, h3] at hz ⊢;
         first | omega | simp only [hxP, hxN, hyP, hyN, hzP, hzN, true_or, or_true])
    · intro h
      have nt := time_and_pairings_norms_orth
      have hneg_n : ∀ v : Fin 12 → ℤ, pairE 12 (-v) (-v) = pairE 12 v v := fun v => by
        unfold pairE; rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      rcases h with h | h | h | h | h | h <;> rw [h]
      · exact nt.2.1
      · rw [hneg_n]; exact nt.2.1
      · exact nt.2.2.1
      · rw [hneg_n]; exact nt.2.2.1
      · exact nt.2.2.2.1
      · rw [hneg_n]; exact nt.2.2.2.1

/-- **Stronger integer uniqueness:** across ALL integer combinations `a : Fin 4 → ℤ`,
    `pairE 12 (linkComb a) wVec = 0` iff `∑ i, a i = 0`, in which case
    `pairE 12 (linkComb a) (linkComb a) = ∑ i, (a i) ^ 2`.
    Hence `pairE 12 (linkComb a) wVec = 0 ∧ pairE 12 (linkComb a) (linkComb a) = 4` STILL selects
    exclusively `{±xVec, ±yVec, ±zVec}` (`CRY-1620`). -/
theorem integer_pairings_unique (a : Fin 4 → ℤ) :
    (pairE 12 (linkComb a) wVec = 0 ↔ ∑ i : Fin 4, a i = 0) ∧
    (pairE 12 (linkComb a) wVec = 0 →
      pairE 12 (linkComb a) (linkComb a) = ∑ i : Fin 4, a i ^ 2) ∧
    (pairE 12 (linkComb a) wVec = 0 ∧ pairE 12 (linkComb a) (linkComb a) = 4 ↔
      linkComb a = xVec ∨ linkComb a = -xVec ∨
      linkComb a = yVec ∨ linkComb a = -yVec ∨
      linkComb a = zVec ∨ linkComb a = -zVec) := by
  have hw : pairE 12 (linkComb a) wVec = -3 * (∑ i : Fin 4, a i) := by
    rw [wVec_eq_comb, pairE_linkComb]
    simp [Fin.sum_univ_four]; ring
  have hzero : pairE 12 (linkComb a) wVec = 0 ↔ ∑ i : Fin 4, a i = 0 := by
    rw [hw]; omega
  refine ⟨hzero, ?_, ?_⟩
  · intro h
    have hs : ∑ i : Fin 4, a i = 0 := hzero.mp h
    rw [pairE_linkComb, hs, mul_zero, sub_zero]
    refine Finset.sum_congr rfl fun i _ => by ring
  · constructor
    · rintro ⟨hw0, h4⟩
      have hs0 : a 0 + a 1 + a 2 + a 3 = 0 := by
        simpa [Fin.sum_univ_four] using hzero.mp hw0
      have hn4 : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = 4 := by
        have h1 := pairE_linkComb a a
        have hs' : ∑ i : Fin 4, a i = 0 := hzero.mp hw0
        rw [h4, hs', mul_zero, sub_zero, Fin.sum_univ_four] at h1
        linarith
      -- Since sum of 4 squares = 4 and sum = 0: no |a i| ≥ 2 (else one square ≥ 4 -> others 0 -> sum ±2 ≠ 0)
      have hbd : ∀ i : Fin 4, a i = 1 ∨ a i = -1 := by
        have hle : a 0 ^ 2 ≤ 4 ∧ a 1 ^ 2 ≤ 4 ∧ a 2 ^ 2 ≤ 4 ∧ a 3 ^ 2 ≤ 4 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
        have hne2 : ∀ i : Fin 4, a i ^ 2 ≠ 4 := by
          intro i hi
          fin_cases i <;> dsimp at hi
          · have : a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = 0 := by linarith
            have h0 : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 := ⟨by nlinarith, by nlinarith, by nlinarith⟩
            have ha : a 0 = 0 := by omega
            rw [ha] at hi; norm_num at hi
          · have : a 0 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = 0 := by linarith
            have h0 : a 0 = 0 ∧ a 2 = 0 ∧ a 3 = 0 := ⟨by nlinarith, by nlinarith, by nlinarith⟩
            have ha : a 1 = 0 := by omega
            rw [ha] at hi; norm_num at hi
          · have : a 0 ^ 2 + a 1 ^ 2 + a 3 ^ 2 = 0 := by linarith
            have h0 : a 0 = 0 ∧ a 1 = 0 ∧ a 3 = 0 := ⟨by nlinarith, by nlinarith, by nlinarith⟩
            have ha : a 2 = 0 := by omega
            rw [ha] at hi; norm_num at hi
          · have : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 0 := by linarith
            have h0 : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 := ⟨by nlinarith, by nlinarith, by nlinarith⟩
            have ha : a 3 = 0 := by omega
            rw [ha] at hi; norm_num at hi
        have hne0 : a 0 ≠ 0 ∧ a 1 ≠ 0 ∧ a 2 ≠ 0 ∧ a 3 ≠ 0 := by
          -- If one a_i = 0, remaining 3 squares sum to 4 with max square < 4 => impossible (max sum ≤ 3)!
          have hlt4 : a 0 ^ 2 < 4 ∧ a 1 ^ 2 < 4 ∧ a 2 ^ 2 < 4 ∧ a 3 ^ 2 < 4 :=
            ⟨lt_of_le_of_ne hle.1 (hne2 0), lt_of_le_of_ne hle.2.1 (hne2 1),
             lt_of_le_of_ne hle.2.2.1 (hne2 2), lt_of_le_of_ne hle.2.2.2 (hne2 3)⟩
          have hle1 : a 0 ^ 2 ≤ 1 ∧ a 1 ^ 2 ≤ 1 ∧ a 2 ^ 2 ≤ 1 ∧ a 3 ^ 2 ≤ 1 := by
            have hd : ∀ x : ℤ, x ^ 2 < 4 → x ^ 2 ≤ 1 := fun x hx => by
              have hlow : ¬ x ≤ -2 := fun h => by nlinarith
              have hhigh : ¬ 2 ≤ x := fun h => by nlinarith
              have : -1 ≤ x ∧ x ≤ 1 := by omega
              nlinarith
            exact ⟨hd _ hlt4.1, hd _ hlt4.2.1, hd _ hlt4.2.2.1, hd _ hlt4.2.2.2⟩
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hz <;> (rw [hz] at hn4; linarith [hle1.1, hle1.2.1, hle1.2.2.1, hle1.2.2.2])
        have hlt4 : a 0 ^ 2 < 4 ∧ a 1 ^ 2 < 4 ∧ a 2 ^ 2 < 4 ∧ a 3 ^ 2 < 4 :=
          ⟨lt_of_le_of_ne hle.1 (hne2 0), lt_of_le_of_ne hle.2.1 (hne2 1),
           lt_of_le_of_ne hle.2.2.1 (hne2 2), lt_of_le_of_ne hle.2.2.2 (hne2 3)⟩
        have h1 : ∀ x : ℤ, x ^ 2 < 4 → x ≠ 0 → x = 1 ∨ x = -1 := fun x hx hxz => by
          have hlow : ¬ x ≤ -2 := fun h => by nlinarith
          have hhigh : ¬ 2 ≤ x := fun h => by nlinarith
          omega
        intro i; fin_cases i
        · exact h1 _ hlt4.1 hne0.1
        · exact h1 _ hlt4.2.1 hne0.2.1
        · exact h1 _ hlt4.2.2.1 hne0.2.2.1
        · exact h1 _ hlt4.2.2.2 hne0.2.2.2
      exact (sign_combinations_unique a hbd).2.2.mp h4
    · intro hmem
      have nt := time_and_pairings_norms_orth
      have hneg_w : ∀ v, pairE 12 (-v) wVec = -pairE 12 v wVec := fun v => by
        unfold pairE; rw [neg_dotProduct]
      have hneg_n : ∀ v, pairE 12 (-v) (-v) = pairE 12 v v := fun v => by
        unfold pairE; rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      rcases hmem with h | h | h | h | h | h <;> rw [h]
      · exact ⟨by rw [pairE12_symm]; exact nt.2.2.2.2.1, nt.2.1⟩
      · exact ⟨by rw [hneg_w, pairE12_symm, nt.2.2.2.2.1]; ring, by rw [hneg_n, nt.2.1]⟩
      · exact ⟨by rw [pairE12_symm]; exact nt.2.2.2.2.2.1, nt.2.2.1⟩
      · exact ⟨by rw [hneg_w, pairE12_symm, nt.2.2.2.2.2.1]; ring, by rw [hneg_n, nt.2.2.1]⟩
      · exact ⟨by rw [pairE12_symm]; exact nt.2.2.2.2.2.2.1, nt.2.2.2.1⟩
      · exact ⟨by rw [hneg_w, pairE12_symm, nt.2.2.2.2.2.2.1]; ring, by rw [hneg_n, nt.2.2.2.1]⟩

end Physics.SpaceTime.TimeAndThePairings
