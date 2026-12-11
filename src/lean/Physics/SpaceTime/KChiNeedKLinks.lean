import Mathlib
import Physics.Particles.E10126AndE11E12GravityLine
import Physics.Particles.ThreeAndFamilies
import Physics.SpaceTime.SpaceTimeNullLinks
import Physics.SpaceTime.FourMeetOnFourLinks
import Physics.SpaceTime.TwelveFromFourPerpendicular

/-!
# `k` χ with perpendicular `E₈` parts of norm `2` need `k` links (`KChiNeedKLinks`)

**Records:** CRY-1853
**Shows:**
- Proves the main results (orth8_in_rl_and_orth, pairE_symm, pairE_add_left, pairE_add_right, sum sq norm formula, cartanE_top_left', k_chi_need_k_links, pad8_add_mulVec_lt8) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.KChiNeedKLinks

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Particles.E10126AndE11E12GravityLine (cartanE pairE)
open Physics.SpaceTime.SpaceTimeNullLinks (nLink nLink_null nLink_pair_ne nLink_orth_E8 nLink_mulVec_E8)
open Physics.Tick.CountsOfARoot (Vec8)
open Physics.SpaceTime.FourMeetOnFourLinks (e8_pos_semidef)
open Physics.SpaceTime.TwelveFromFourPerpendicular
  (E8inv E8inv_mul_E8lit pad8 piE8 wPart cartanE_symm wPart_orth_top8 pairE_split_E8 pairE_pad8_pad8)
open Physics.Billiard.Ten (E8lit)

/-- `8` explicit mutually orthogonal E8 roots in `rl` (verified directly on `ThreeAndFamilies.rl`). -/
def orth8 : Fin 8 → Vec8
  | 0 => ![1, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![-2, -3, -4, -6, -5, -4, -3, -2]
  | 2 => ![-1, -2, -2, -4, -3, -2, -1, 0]
  | 3 => ![-1, -1, -2, -2, -2, -2, -1, 0]
  | 4 => ![-1, -1, -2, -2, -1, 0, 0, 0]
  | 5 => ![0, -1, 0, 0, 0, 0, 0, 0]
  | 6 => ![0, 0, 0, 0, -1, 0, 0, 0]
  | 7 => ![0, 0, 0, 0, 0, 0, -1, 0]

theorem orth8_in_rl_and_orth :
    (∀ i : Fin 8, orth8 i ∈ rl) ∧
    (∀ i j : Fin 8, pairE 8 (orth8 i) (orth8 j) = if i = j then 2 else 0) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · fin_cases i <;> decide +kernel
  · fin_cases i <;> fin_cases j <;> decide

private lemma pairE_symm (n : ℕ) (u v : Fin n → ℤ) : pairE n u v = pairE n v u := by
  have hs := cartanE_symm n
  dsimp [pairE, dotProduct, Matrix.mulVec]
  calc ∑ i : Fin n, u i * ∑ j : Fin n, cartanE n i j * v j
      = ∑ i : Fin n, ∑ j : Fin n, u i * (cartanE n i j * v j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ j : Fin n, ∑ i : Fin n, v j * (cartanE n j i * u i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hij : cartanE n i j = cartanE n j i :=
            (congrFun (congrFun hs i) j).symm
          rw [hij]; ring
    _ = ∑ j : Fin n, v j * ∑ i : Fin n, cartanE n j i * u i := by
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

private lemma pairE_add_left (n : ℕ) (a b c : Fin n → ℤ) :
    pairE n (a + b) c = pairE n a c + pairE n b c := by
  dsimp [pairE]; simp [add_dotProduct]

private lemma pairE_add_right (n : ℕ) (a b c : Fin n → ℤ) :
    pairE n a (b + c) = pairE n a b + pairE n a c := by
  dsimp [pairE]; simp [Matrix.mulVec_add, dotProduct_add]

/-- **Sum squared norm `k (3 - k)`:** for any `k` vectors of squared length `2` with all mutual
products `-1`, the sum `∑ i, v i` has squared length `k * (3 - k)`. -/
theorem sum_sq_norm_formula (k n : ℕ) (v : Fin k → (Fin n → ℤ))
    (hd : ∀ i : Fin k, pairE n (v i) (v i) = 2)
    (ho : ∀ i j : Fin k, i ≠ j → pairE n (v i) (v j) = -1) :
    pairE n (∑ i : Fin k, v i) (∑ i : Fin k, v i) = (k : ℤ) * (3 - (k : ℤ)) := by
  have hsum_left : ∀ f : Fin k → (Fin n → ℤ), ∀ b : Fin n → ℤ,
      pairE n (∑ i : Fin k, f i) b = ∑ i : Fin k, pairE n (f i) b := by
    intro f b
    simp only [pairE, dotProduct, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hsum_right : ∀ a : Fin n → ℤ, ∀ f : Fin k → (Fin n → ℤ),
      pairE n a (∑ j : Fin k, f j) = ∑ j : Fin k, pairE n a (f j) := by
    intro a f
    rw [pairE_symm, hsum_left]
    refine Finset.sum_congr rfl fun j _ => pairE_symm _ _ _
  rw [hsum_left]
  simp_rw [hsum_right]
  have hrow : ∀ i : Fin k, (∑ j : Fin k, pairE n (v i) (v j)) = 3 - (k : ℤ) := by
    intro i
    have hval : ∀ j : Fin k, pairE n (v i) (v j) = (if j = i then 3 else 0) - 1 := by
      intro j
      by_cases hij : j = i
      · subst hij; simp [hd j]
      · simp [hij, ho i j (Ne.symm hij)]
    simp [hval, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma cartanE_top_left' (n : ℕ) (hn : 8 ≤ n) (i j : Fin 8) :
    cartanE n ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = E8lit i j := by
  simp [cartanE, Matrix.of_apply, i.2, j.2]

/-- **Universal lower bound (`k ≥ 2`):** `k` vectors of norm `2` with all mutual products `-1`
whose `E₈` parts have norm `2` and are mutually perpendicular need at least `k` null links (`8 + k ≤ n`). -/
theorem k_chi_need_k_links (k n : ℕ) (hk : 2 ≤ k) (hn : 8 ≤ n)
    (v : Fin k → (Fin n → ℤ))
    (hd : ∀ i : Fin k, pairE n (v i) (v i) = 2)
    (ho : ∀ i j : Fin k, i ≠ j → pairE n (v i) (v j) = -1)
    (hroot : ∀ i : Fin k, pairE 8 (piE8 n hn (v i)) (piE8 n hn (v i)) = 2)
    (horth : ∀ i j : Fin k, i ≠ j → pairE 8 (piE8 n hn (v i)) (piE8 n hn (v j)) = 0) :
    8 + k ≤ n := by
  by_contra hlt
  have hnk : n - 8 < k := by omega
  let qCast : ℤ →+* ℚ := Int.castRingHom ℚ
  let C_Q : Matrix (Fin n) (Fin n) ℚ := (cartanE n).map qCast
  let E8_Q : Matrix (Fin 8) (Fin 8) ℚ := E8lit.map qCast
  let E8inv_Q : Matrix (Fin 8) (Fin 8) ℚ := E8inv.map qCast
  have hinvQ : E8inv_Q * E8_Q = 1 := by
    rw [← Matrix.map_mul, E8inv_mul_E8lit]
    ext i j; by_cases h : i = j <;> simp [h, qCast, Matrix.one_apply]
  let wQ : Fin k → (Fin n → ℚ) := fun j i => (wPart n hn (v j) i : ℚ)
  let botQ : (Fin n → ℚ) →ₗ[ℚ] (Fin (n - 8) → ℚ) :=
    { toFun := fun y x => y ⟨8 + x.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T : (Fin k → ℚ) →ₗ[ℚ] (Fin (n - 8) → ℚ) :=
    Fintype.linearCombination ℚ (fun j => botQ (wQ j))
  have hrank : Module.finrank ℚ (LinearMap.ker T) > 0 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker T
    have hle : Module.finrank ℚ (LinearMap.range T) ≤ Module.finrank ℚ (Fin (n - 8) → ℚ) :=
      Submodule.finrank_le _
    have hcod : Module.finrank ℚ (Fin (n - 8) → ℚ) = n - 8 := Module.finrank_fin_fun ℚ
    have hdom : Module.finrank ℚ (Fin k → ℚ) = k := Module.finrank_fin_fun ℚ
    omega
  have hne_bot : LinearMap.ker T ≠ ⊥ := fun h => by rw [h, finrank_bot] at hrank; omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rw [LinearMap.mem_ker] at hc_mem
  let y : Fin n → ℚ := ∑ j : Fin k, c j • wQ j
  have hy_bot : ∀ x : Fin (n - 8), y ⟨8 + x.1, by omega⟩ = 0 := by
    intro x
    have h0 := congrFun hc_mem x
    simpa [T, Fintype.linearCombination_apply, y, botQ] using h0
  have hy_top_mul : ∀ t : Fin 8, (E8_Q *ᵥ (fun j : Fin 8 => y ⟨j.1, by omega⟩)) t = 0 := by
    intro t
    have hCy : (C_Q *ᵥ y) ⟨t.1, by omega⟩ = 0 := by
      simp only [y, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hwt : (cartanE n *ᵥ wPart n hn (v j)) ⟨t.1, by omega⟩ = 0 :=
        wPart_orth_top8 n hn (v j) t
      have hwtQ : (C_Q *ᵥ wQ j) ⟨t.1, by omega⟩ = 0 := by
        simp only [C_Q, Matrix.mulVec, dotProduct, Matrix.map_apply, wQ, qCast, eq_intCast]
        exact_mod_cast hwt
      rw [hwtQ, smul_zero]
    rw [← hCy]
    simp only [Matrix.mulVec, dotProduct]
    have hs : ∀ f : Fin n → ℚ,
        (∑ i : Fin n, f i) = (∑ l : Fin 8, f ⟨l.1, by omega⟩) +
          ∑ x : Fin (n - 8), f ⟨8 + x.1, by omega⟩ := by
      intro f
      have h1 : ∑ i : Fin n, f i = ∑ i : Fin (8 + (n - 8)), f ⟨i.1, by omega⟩ := by
        refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun l _ => ⟨⟨l.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [h1, Fin.sum_univ_add]
      refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun l _ => ?_ <;> congr 1
    rw [hs]
    have hbot0 : ∑ x : Fin (n - 8), C_Q ⟨t.1, by omega⟩ ⟨8 + x.1, by omega⟩ * y ⟨8 + x.1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hy_bot x, mul_zero]
    rw [hbot0, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [E8_Q, C_Q, cartanE_top_left' n hn t l]
  have hy_top : ∀ t : Fin 8, y ⟨t.1, by omega⟩ = 0 := by
    have hmul0 : E8_Q *ᵥ (fun j : Fin 8 => y ⟨j.1, by omega⟩) = 0 := funext hy_top_mul
    have hres := congrArg (fun u => E8inv_Q *ᵥ u) hmul0
    rw [Matrix.mulVec_mulVec, hinvQ, Matrix.one_mulVec, Matrix.mulVec_zero] at hres
    exact congrFun hres
  have hy_zero : y = 0 := by
    ext i
    by_cases hi : i.1 < 8
    · exact hy_top ⟨i.1, hi⟩
    · have hi' : i.1 - 8 < n - 8 := by omega
      have : i = ⟨8 + (i.1 - 8), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]; exact hy_bot ⟨i.1 - 8, hi'⟩
  -- Since ⟨w_i, w_j⟩ = (if i = j then 0 else -1), `∑ j, ⟨w_i, w_j⟩ c_j = 0` gives `c_i = ∑ j, c_j`.
  have hgram : ∀ i j : Fin k, pairE n (wPart n hn (v i)) (wPart n hn (v j)) =
      if i = j then 0 else -1 := by
    intro i j
    have hsp := pairE_split_E8 n hn (v i) (v j)
    by_cases hij : i = j
    · subst hij
      rw [hd i, hroot i] at hsp
      simp only [↓reduceIte]; omega
    · rw [ho i j hij, horth i j hij] at hsp
      simp only [hij, ↓reduceIte]; omega
  have hceq : ∀ i : Fin k, c i - ∑ j : Fin k, c j = 0 := by
    intro i
    have hdot : (wQ i) ⬝ᵥ (C_Q *ᵥ y) = 0 := by rw [hy_zero, Matrix.mulVec_zero, dotProduct_zero]
    have hsum : (wQ i) ⬝ᵥ (C_Q *ᵥ y) = ∑ j : Fin k, (pairE n (wPart n hn (v i)) (wPart n hn (v j)) : ℚ) * c j := by
      simp only [y, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpQ : (pairE n (wPart n hn (v i)) (wPart n hn (v j)) : ℚ) = wQ i ⬝ᵥ (C_Q *ᵥ wQ j) := by
        unfold pairE
        simp only [dotProduct, Matrix.mulVec, C_Q, Matrix.map_apply, wQ, qCast, eq_intCast]
        push_cast; rfl
      rw [hpQ]; ring
    rw [hsum] at hdot
    have hsimp : ∑ j : Fin k, (pairE n (wPart n hn (v i)) (wPart n hn (v j)) : ℚ) * c j =
        c i - ∑ j : Fin k, c j := by
      have hterm : ∀ j : Fin k, (pairE n (wPart n hn (v i)) (wPart n hn (v j)) : ℚ) * c j =
          (if j = i then c i else 0) - c j := by
        intro j
        rw [hgram i j]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Ne.symm hji]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    linarith
  have hc_sum : ∑ i : Fin k, (c i - ∑ j : Fin k, c j) = (1 - (k : ℚ)) * ∑ j : Fin k, c j := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hz_all : ∑ i : Fin k, (c i - ∑ j : Fin k, c j) = 0 :=
    Finset.sum_eq_zero fun i _ => hceq i
  rw [hz_all] at hc_sum
  have h1k : (1 - (k : ℚ)) ≠ 0 := by
    have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  have hsum0 : ∑ j : Fin k, c j = 0 := by
    rcases mul_eq_zero.mp hc_sum.symm with h | h
    · exact absurd h h1k
    · exact h
  have hc0 : c = 0 := by
    ext i
    have := hceq i
    rw [hsum0, sub_zero] at this
    exact this
  exact hc_ne hc0

/-- `k = d + 1` explicit vectors (`1 ≤ d + 1 ≤ 8`, i.e., `d ≤ 7`) in `E_{9 + d}` (`8 + k` nodes):
each places the mutually perpendicular E8 root `orth8 i` on link `nLink d i`. -/
def dChi (d : ℕ) (hd : d ≤ 7) (i : Fin (d + 1)) : Fin (9 + d) → ℤ :=
  pad8 (9 + d) (by omega) (orth8 ⟨i.1, by omega⟩) + nLink d i

private lemma pad8_add_mulVec_lt8 (d : ℕ) (u : Vec8) (k : Fin 8) :
    (cartanE (9 + d) *ᵥ pad8 (9 + d) (by omega) u) ⟨k.1, by omega⟩ = (E8lit *ᵥ u) k := by
  simp only [Matrix.mulVec, dotProduct]
  have hsplit : ∀ f : Fin (9 + d) → ℤ,
      (∑ i : Fin (9 + d), f i) =
        (∑ l : Fin 8, f ⟨l.1, by omega⟩) + ∑ x : Fin (d + 1), f ⟨8 + x.1, by omega⟩ := by
    intro f
    have h1 : (∑ i : Fin (9 + d), f i) = ∑ i : Fin (8 + (d + 1)), f ⟨i.1, by omega⟩ := by
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun l _ => ⟨⟨l.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [h1, Fin.sum_univ_add]
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun l _ => ?_ <;> congr 1
  rw [hsplit]
  have hbot0 : (∑ x : Fin (d + 1),
      cartanE (9 + d) ⟨k.1, by omega⟩ ⟨8 + x.1, by omega⟩ *
      pad8 (9 + d) (by omega) u ⟨8 + x.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun x _ => by
      have hz : pad8 (9 + d) (by omega) u ⟨8 + x.1, by omega⟩ = 0 := by
        unfold pad8; rw [dite_eq_right (by dsimp; omega)]
      rw [hz, mul_zero]
  rw [hbot0, add_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hpad : pad8 (9 + d) (by omega) u ⟨l.1, by omega⟩ = u l := by
    unfold pad8; exact dite_eq_left (l.2)
  rw [cartanE_top_left' (9 + d) (by omega) k l, hpad]

private lemma piE8_dChi (d : ℕ) (hd : d ≤ 7) (i : Fin (d + 1)) :
    piE8 (9 + d) (by omega) (dChi d hd i) = orth8 ⟨i.1, by omega⟩ := by
  dsimp [piE8, dChi]
  have htop : (fun k : Fin 8 =>
      (cartanE (9 + d) *ᵥ (pad8 (9 + d) (by omega) (orth8 ⟨i.1, by omega⟩) + nLink d i))
        ⟨k.1, by omega⟩) = E8lit *ᵥ orth8 ⟨i.1, by omega⟩ := by
    ext k
    rw [Matrix.mulVec_add, Pi.add_apply, nLink_mulVec_E8, add_zero, pad8_add_mulVec_lt8]
  rw [htop, Matrix.mulVec_mulVec, E8inv_mul_E8lit, Matrix.one_mulVec]

private lemma pairE_pad8_nLink (d : ℕ) (u : Vec8) (j : Fin (d + 1)) :
    pairE (9 + d) (pad8 (9 + d) (by omega) u) (nLink d j) = 0 := by
  dsimp [pairE, dotProduct]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t.1 < 8
  · have ht_eq : t = ⟨(⟨t.1, ht⟩ : Fin 8).1, by omega⟩ := Fin.ext rfl
    rw [ht_eq, nLink_mulVec_E8, mul_zero]
  · have hz : pad8 (9 + d) (by omega) u t = 0 := by
      unfold pad8; rw [dite_eq_right ht]
    rw [hz, zero_mul]

/-- **Existence with `k = d + 1` null links (`1 ≤ d + 1 ≤ 8`):**
`dChi d hd` realizes `k = d + 1` norm-`2` vectors with all mutual products `-1` in `E_{9 + d}`
(`8 + (d + 1)` nodes), with `E₈` projections `orth8` (`pairE 8 = 2`) and sum squared norm `(d + 1)(3 - (d + 1))`. -/
theorem k_chi_exist_with_k_links (d : ℕ) (hd : d ≤ 7) :
    let v := dChi d hd
    (∀ i : Fin (d + 1), pairE (9 + d) (v i) (v i) = 2) ∧
    (∀ i j : Fin (d + 1), i ≠ j → pairE (9 + d) (v i) (v j) = -1) ∧
    (∀ i : Fin (d + 1), piE8 (9 + d) (by omega) (v i) = orth8 ⟨i.1, by omega⟩) ∧
    pairE (9 + d) (∑ i : Fin (d + 1), v i) (∑ i : Fin (d + 1), v i) =
      ((d + 1 : ℕ) : ℤ) * (3 - ((d + 1 : ℕ) : ℤ)) := by
  intro v
  have hd_pair : ∀ i j : Fin (d + 1),
      pairE (9 + d) (v i) (v j) = if i = j then 2 else -1 := by
    intro i j
    dsimp [v, dChi]
    rw [pairE_add_left, pairE_add_right, pairE_add_right,
        pairE_pad8_pad8 (9 + d) (by omega),
        pairE_pad8_nLink, pairE_symm (9 + d) (nLink d i), pairE_pad8_nLink]
    by_cases hij : i = j
    · subst hij
      have hnl : pairE (9 + d) (nLink d i) (nLink d i) = 0 := nLink_null d i
      have horth := orth8_in_rl_and_orth.2 ⟨i.1, by omega⟩ ⟨i.1, by omega⟩
      simp only [↓reduceIte] at horth ⊢
      rw [horth, hnl]; ring
    · have hne : (⟨i.1, by omega⟩ : Fin 8) ≠ ⟨j.1, by omega⟩ := fun h =>
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      have horth := orth8_in_rl_and_orth.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      simp only [hne, ↓reduceIte] at horth
      have hnl : pairE (9 + d) (nLink d i) (nLink d j) = -1 := nLink_pair_ne d hij
      simp only [hij, ↓reduceIte]
      rw [horth, hnl]; ring
  refine ⟨fun i => by simpa using hd_pair i i,
    fun i j hij => by simpa [hij] using hd_pair i j,
    piE8_dChi d hd,
    sum_sq_norm_formula (d + 1) (9 + d) v
      (fun i => by simpa using hd_pair i i)
      (fun i j hij => by simpa [hij] using hd_pair i j)⟩

/-- **Upper boundary (`k ≤ 8`):** No `k ≥ 9` mutually perpendicular norm-`2` vectors exist in `E₈`
(positive definiteness of `E₈` in dimension `8`). -/
theorem no_nine_orth_E8 (k : ℕ) (u : Fin k → Vec8)
    (hnorm : ∀ i : Fin k, pairE 8 (u i) (u i) = 2)
    (horth : ∀ i j : Fin k, i ≠ j → pairE 8 (u i) (u j) = 0) :
    k ≤ 8 := by
  let uQ : Fin k → (Fin 8 → ℚ) := fun i c => (u i c : ℚ)
  let T : (Fin k → ℚ) →ₗ[ℚ] (Fin 8 → ℚ) := Fintype.linearCombination ℚ uQ
  have hinj : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    ext i
    have hsum : (∑ j : Fin k, c j • uQ j) = 0 := by
      simpa [T, Fintype.linearCombination_apply] using hc
    let E8_Q : Matrix (Fin 8) (Fin 8) ℚ := (cartanE 8).map (Int.castRingHom ℚ)
    have hdot : uQ i ⬝ᵥ (E8_Q *ᵥ ∑ j : Fin k, c j • uQ j) = 0 := by
      rw [hsum, Matrix.mulVec_zero, dotProduct_zero]
    rw [Matrix.mulVec_sum, dotProduct_sum] at hdot
    have hterm : ∀ j : Fin k, uQ i ⬝ᵥ (E8_Q *ᵥ (c j • uQ j)) =
        if j = i then 2 * c i else 0 := by
      intro j
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hp : uQ i ⬝ᵥ (E8_Q *ᵥ uQ j) = (pairE 8 (u i) (u j) : ℚ) := by
        dsimp [pairE, E8_Q, uQ, dotProduct, Matrix.mulVec]; push_cast; rfl
      rw [hp]
      by_cases hji : j = i
      · subst hji; rw [hnorm j]; simp; ring
      · rw [horth i j (Ne.symm hji)]; simp [hji]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ] at hdot
    simp only [ite_true] at hdot
    simp only [Pi.zero_apply]
    linarith [hdot]
  have hsum := LinearMap.finrank_range_add_finrank_ker T
  rw [hinj, finrank_bot, add_zero] at hsum
  have hle : Module.finrank ℚ (LinearMap.range T) ≤ Module.finrank ℚ (Fin 8 → ℚ) :=
    Submodule.finrank_le _
  have hdom : Module.finrank ℚ (Fin k → ℚ) = k := Module.finrank_fin_fun ℚ
  have hcod : Module.finrank ℚ (Fin 8 → ℚ) = 8 := Module.finrank_fin_fun ℚ
  omega

/-- Explicit non-vacuity witness for `C1`:
- `k = 3` (`d = 2` links in `E₁₁`): null sum `3 * (3 - 3) = 0`, exists with `3` links and impossible with `< 3` links;
- `k = 5` (`d = 4` links in `E₁₃`): timelike sum `5 * (3 - 5) = -10`, exists with `5` links (`T1`'s mod-2 check cannot see odd `k = 5`). -/
theorem witness_k_chi_links :
    (∀ (n : ℕ) (hn : 8 ≤ n) (v : Fin 3 → (Fin n → ℤ)),
      (∀ i, pairE n (v i) (v i) = 2) → (∀ i j, i ≠ j → pairE n (v i) (v j) = -1) →
      (∀ i, pairE 8 (piE8 n hn (v i)) (piE8 n hn (v i)) = 2) →
      (∀ i j, i ≠ j → pairE 8 (piE8 n hn (v i)) (piE8 n hn (v j)) = 0) → 11 ≤ n) ∧
    (pairE 11 (∑ i : Fin 3, dChi 2 (by decide) i) (∑ i : Fin 3, dChi 2 (by decide) i) = 0) ∧
    (pairE 13 (∑ i : Fin 5, dChi 4 (by decide) i) (∑ i : Fin 5, dChi 4 (by decide) i) = -10) ∧
    orth8 0 ∈ rl := by
  refine ⟨fun n hn v hd ho hr ho8 => k_chi_need_k_links 3 n (by decide) hn v hd ho hr ho8, ?_, ?_, ?_⟩
  · simpa using (k_chi_exist_with_k_links 2 (by decide)).2.2.2
  · simpa using (k_chi_exist_with_k_links 4 (by decide)).2.2.2
  · exact orth8_in_rl_and_orth.1 0

#print axioms orth8_in_rl_and_orth
#print axioms sum_sq_norm_formula
#print axioms k_chi_need_k_links
#print axioms k_chi_exist_with_k_links
#print axioms no_nine_orth_E8
#print axioms witness_k_chi_links

end Physics.SpaceTime.KChiNeedKLinks