import Mathlib
import Physics.Counts.EmptyTicksOfARing
import Physics.Counts.TheHalfOfTheTickOnTheHinge

/-!
# The `χ`-Gap on the 23 `W`-Rings

**Records:** CRY-1385
**Shows:**
- Proves the main results (zeta_ne_zero, zeta_pow_L, zeta_conj, zeta_pow_lt_ne_one, sum_zeta_pow, zeta_ortho_int, dft_conj_symm, dft_zero_eq) on the module's objects.
**Does not show:**
- `seeds23`, `ringOf`, `emptyCountFast`, `gFast` from `EmptyTicksOfARing`. Multi-ring coupled dynamical evolution.
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.ChiOfARing

open Complex Real Polynomial
open Physics.Counts.EmptyTicksOfARing (Vec8 seeds23 ringOf emptyCountFast gFast)

set_option maxHeartbeats 4000000

noncomputable def zeta (L : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / L)

noncomputable def dft {L : ℕ} (b : Fin L → ℝ) (k : ℕ) : ℂ :=
  (1 / (L : ℂ)) * ∑ t : Fin L, (b t : ℂ) * zeta L ^ (-(k * t.1 : ℤ))

noncomputable def omegaSeq {L : ℕ} (b : Fin L → ℝ) : ℝ := (∑ t : Fin L, b t) / L
noncomputable def detRaw {L : ℕ} (b : Fin L → ℝ) : ℝ := (1 - omegaSeq b) * omegaSeq b - ‖dft b 1‖ ^ 2
noncomputable def detAnalytic {L : ℕ} (b : Fin L → ℝ) : ℝ := (1 - omegaSeq b) * omegaSeq b - 2 * ‖dft b 1‖ ^ 2

private lemma zeta_ne_zero (L : ℕ) : zeta L ≠ 0 := Complex.exp_ne_zero _

private lemma zeta_pow_L {L : ℕ} (hL : 0 < L) : zeta L ^ L = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have hne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [show (L : ℂ) * (2 * Real.pi * Complex.I / L) = 2 * Real.pi * Complex.I by field_simp [hne]]
  exact Complex.exp_two_pi_mul_I

private lemma zeta_conj {L : ℕ} : starRingEnd ℂ (zeta L) = (zeta L)⁻¹ := by
  unfold zeta
  have harg : (2 * Real.pi * Complex.I / L : ℂ) = ((2 * Real.pi / L : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.exp_neg]

private lemma zeta_pow_lt_ne_one {L : ℕ} (hL : 0 < L) {m : ℕ} (hm0 : 0 < m) (hmL : m < L) :
    zeta L ^ m ≠ 1 := by
  intro h1
  have hex : (zeta L ^ m) = Complex.exp ((2 * Real.pi * m / L : ℝ) * Complex.I) := by
    unfold zeta; rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  rw [hex, Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨k, hk⟩
  have hre : (2 * Real.pi * m / L : ℝ) = k * (2 * Real.pi) := by
    have hi := congrArg Complex.im hk
    simpa using hi
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hk_eq : (m : ℝ) = k * (L : ℝ) := by
    field_simp [hpi, hL0] at hre ⊢
    linarith
  have hk_int : (m : ℤ) = k * L := by exact_mod_cast hk_eq
  have hdiv : (L : ℤ) ∣ m := ⟨k, by linarith⟩
  have hle := Int.le_of_dvd (by exact_mod_cast hm0) hdiv
  omega

private lemma sum_zeta_pow {L : ℕ} (hL : 0 < L) {m : ℕ} (hm0 : 0 < m) (hmL : m < L) :
    ∑ k : Fin L, zeta L ^ (m * k.1) = 0 := by
  have hz : zeta L ^ m ≠ 1 := zeta_pow_lt_ne_one hL hm0 hmL
  have hgeom : (∑ k ∈ Finset.range L, (zeta L ^ m) ^ k) * (zeta L ^ m - 1) = (zeta L ^ m) ^ L - 1 :=
    geom_sum_mul (zeta L ^ m) L
  have hL1 : (zeta L ^ m) ^ L = 1 := by
    rw [← pow_mul, mul_comm m L, pow_mul, zeta_pow_L hL, one_pow]
  rw [hL1, sub_self, ← Fin.sum_univ_eq_sum_range] at hgeom
  rcases mul_eq_zero.mp hgeom with hsum | hsub
  · simpa only [← pow_mul] using hsum
  · exact absurd (sub_eq_zero.mp hsub) hz

private lemma zeta_ortho_int {L : ℕ} (hL : 0 < L) (a b : Fin L) :
    ∑ k : Fin L, zeta L ^ (((b.1 : ℤ) - (a.1 : ℤ)) * k.1) = if a = b then (L : ℂ) else 0 := by
  split_ifs with hab
  · subst hab
    simp [sub_self]
  · by_cases hlt : a.1 < b.1
    · have hm0 : 0 < b.1 - a.1 := Nat.sub_pos_of_lt hlt
      have hmL : b.1 - a.1 < L := by omega
      have heq : ∀ k : Fin L, zeta L ^ (((b.1 : ℤ) - (a.1 : ℤ)) * k.1) = zeta L ^ ((b.1 - a.1) * k.1) := by
        intro k; have hba : ((b.1 : ℤ) - (a.1 : ℤ)) = ((b.1 - a.1 : ℕ) : ℤ) := by omega
        rw [hba, ← Nat.cast_mul, zpow_natCast]
      simp_rw [heq]
      exact sum_zeta_pow hL hm0 hmL
    · have hgt : b.1 < a.1 := by omega
      have hm0 : 0 < L - (a.1 - b.1) := by omega
      have hmL : L - (a.1 - b.1) < L := by omega
      have hcongr : ∀ k : Fin L, zeta L ^ (((b.1 : ℤ) - (a.1 : ℤ)) * k.1) = zeta L ^ ((L - (a.1 - b.1)) * k.1) := by
        intro k
        have hba_le : b.1 ≤ a.1 := Nat.le_of_lt hgt
        have hsub_le : a.1 - b.1 ≤ L := by omega
        have hd : ((L - (a.1 - b.1) : ℕ) : ℤ) * (k.1 : ℤ) =
            ((b.1 : ℤ) - (a.1 : ℤ)) * (k.1 : ℤ) + (L : ℤ) * (k.1 : ℤ) := by
          zify [hsub_le, hba_le]; ring
        have hzLk : zeta L ^ ((L : ℤ) * (k.1 : ℤ)) = 1 := by
          rw [zpow_mul, zpow_natCast (zeta L) L, zeta_pow_L hL, one_zpow]
        rw [← zpow_natCast, Nat.cast_mul, hd, zpow_add₀ (zeta_ne_zero L), hzLk, mul_one]
      simp_rw [hcongr]
      exact sum_zeta_pow hL hm0 hmL

private lemma dft_conj_symm {L : ℕ} (hL : 1 ≤ L) (b : Fin L → ℝ) :
    ‖dft b (L - 1)‖ = ‖dft b 1‖ := by
  unfold dft
  have h1 : ∀ t : Fin L,
      (b t : ℂ) * zeta L ^ (-(((L - 1) * t.1 : ℕ) : ℤ)) =
      starRingEnd ℂ ((b t : ℂ) * zeta L ^ (-(t.1 : ℤ))) := by
    intro t
    have hinvL : zeta L ^ (-(((L - 1) * t.1 : ℕ) : ℤ)) = zeta L ^ t.1 := by
      have hmul1 : (L - 1) * t.1 + t.1 = L * t.1 := by
        rw [Nat.sub_mul, one_mul]
        exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left t.1 hL)
      have hmul_eq1 : zeta L ^ ((L - 1) * t.1) * zeta L ^ t.1 = 1 := by
        rw [← pow_add, hmul1, pow_mul, zeta_pow_L (by omega), one_pow]
      have h_inv : zeta L ^ ((L - 1) * t.1) = (zeta L ^ t.1)⁻¹ := eq_inv_of_mul_eq_one_left hmul_eq1
      rw [zpow_neg, zpow_natCast, h_inv, inv_inv]
    simp only [map_mul, Complex.conj_ofReal, hinvL]
    rw [zpow_neg, zpow_natCast, map_inv₀, map_pow, zeta_conj, inv_pow, inv_inv]
  have hsum : (∑ t : Fin L, (b t : ℂ) * zeta L ^ (-(((L - 1) * t.1 : ℕ) : ℤ))) =
      starRingEnd ℂ (∑ t : Fin L, (b t : ℂ) * zeta L ^ (-(t.1 : ℤ))) := by
    rw [map_sum]; apply Finset.sum_congr rfl; intro t _; exact h1 t
  simp only [Nat.cast_mul, Nat.cast_one, one_mul] at hsum ⊢
  rw [hsum, Complex.norm_mul, Complex.norm_mul, Complex.norm_conj]

private lemma dft_zero_eq {L : ℕ} (b : Fin L → ℝ) :
    dft b 0 = (omegaSeq b : ℂ) := by
  unfold dft omegaSeq
  simp only [Nat.cast_zero, zero_mul, neg_zero, zpow_zero, mul_one]
  push_cast; ring

theorem parseval_zeroOne {L : ℕ} (hL : 1 ≤ L) (b : Fin L → ℝ)
    (hb : ∀ t, b t = 0 ∨ b t = 1) :
    (1 - omegaSeq b) * omegaSeq b = ∑ k ∈ Finset.range (L - 1), ‖dft b (k + 1)‖ ^ 2 := by
  have hL0 : 0 < L := by omega
  have hL0r : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
  have hL0c : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
  have hsq : ∀ t : Fin L, b t * b t = b t := fun t => by
    rcases hb t with h | h <;> simp [h]
  -- Step 1: ∑_{k : Fin L} ‖dft b k‖^2 = omegaSeq b (via complex normSq identity)
  have hfull_c : (∑ k : Fin L, (‖dft b k‖ ^ 2 : ℂ)) = (omegaSeq b : ℂ) := by
    have hns : ∀ k : Fin L, (‖dft b k‖ ^ 2 : ℂ) = dft b k * starRingEnd ℂ (dft b k) := fun k => by
      rw [Complex.mul_conj']
    simp_rw [hns, dft]
    have hconj : ∀ k : Fin L,
        starRingEnd ℂ ((1 / (L : ℂ)) * ∑ s : Fin L, (b s : ℂ) * zeta L ^ (-(k.1 * s.1 : ℤ))) =
        (1 / (L : ℂ)) * ∑ s : Fin L, (b s : ℂ) * zeta L ^ ((s.1 : ℤ) * k.1) := by
      intro k
      rw [map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
      congr 1
      apply Finset.sum_congr rfl; intro s _
      rw [map_mul, Complex.conj_ofReal, zpow_neg, map_inv₀, map_zpow₀, zeta_conj, inv_zpow, inv_inv]
      congr 1; rw [mul_comm (k.1 : ℤ)]
    simp_rw [hconj]
    have hswap : (∑ k : Fin L, ((1 / (L : ℂ)) * ∑ t : Fin L, (b t : ℂ) * zeta L ^ (-(k.1 * t.1 : ℤ))) *
        ((1 / (L : ℂ)) * ∑ s : Fin L, (b s : ℂ) * zeta L ^ ((s.1 : ℤ) * k.1))) =
        (1 / ((L : ℂ) * L)) * ∑ t : Fin L, ∑ s : Fin L, (b t : ℂ) * (b s : ℂ) *
          ∑ k : Fin L, zeta L ^ (((s.1 : ℤ) - (t.1 : ℤ)) * k.1) := by
      have hpull : ∀ k : Fin L,
          ((1 / (L : ℂ)) * ∑ t : Fin L, (b t : ℂ) * zeta L ^ (-(k.1 * t.1 : ℤ))) *
            ((1 / (L : ℂ)) * ∑ s : Fin L, (b s : ℂ) * zeta L ^ ((s.1 : ℤ) * k.1)) =
          (1 / ((L : ℂ) * L)) * ∑ t : Fin L, ∑ s : Fin L,
            (b t : ℂ) * (b s : ℂ) * zeta L ^ (((s.1 : ℤ) - (t.1 : ℤ)) * k.1) := by
        intro k
        have hprod : (∑ t : Fin L, (b t : ℂ) * zeta L ^ (-(k.1 * t.1 : ℤ))) *
            (∑ s : Fin L, (b s : ℂ) * zeta L ^ ((s.1 : ℤ) * k.1)) =
            ∑ t : Fin L, ∑ s : Fin L,
              (b t : ℂ) * (b s : ℂ) * zeta L ^ (((s.1 : ℤ) - (t.1 : ℤ)) * k.1) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
          rw [show (((s.1 : ℤ) - (t.1 : ℤ)) * k.1) = -((k.1 : ℤ) * t.1) + (s.1 : ℤ) * k.1 by ring,
            ← Nat.cast_mul k.1 t.1, zpow_add₀ (zeta_ne_zero L)]
          ring
        rw [← hprod]; ring
      simp_rw [hpull, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum]
    rw [hswap]
    have hortho : ∀ t : Fin L, ∑ s : Fin L, (b t : ℂ) * (b s : ℂ) *
        ∑ k : Fin L, zeta L ^ (((s.1 : ℤ) - (t.1 : ℤ)) * k.1) =
        (b t : ℂ) * (b t : ℂ) * (L : ℂ) := by
      intro t
      have hi : ∀ s : Fin L, (b t : ℂ) * (b s : ℂ) *
          ∑ k : Fin L, zeta L ^ (((s.1 : ℤ) - (t.1 : ℤ)) * k.1) =
          if t = s then (b t : ℂ) * (b s : ℂ) * (L : ℂ) else 0 := by
        intro s; rw [zeta_ortho_int hL0 t s]; split_ifs <;> simp
      simp_rw [hi]; simp
    simp_rw [hortho, ← Finset.sum_mul]
    have hbb : ∑ t : Fin L, (b t : ℂ) * (b t : ℂ) = ∑ t : Fin L, (b t : ℂ) := by
      apply Finset.sum_congr rfl; intro t _; exact_mod_cast hsq t
    rw [hbb]
    unfold omegaSeq
    push_cast
    field_simp [hL0c]
  have hfull : ∑ k : Fin L, ‖dft b k‖ ^ 2 = omegaSeq b := by
    exact_mod_cast hfull_c
  -- Step 2: peel off k = 0 using dft b 0 = omegaSeq b
  have hsplit : ∑ k : Fin L, ‖dft b k‖ ^ 2 = ‖dft b 0‖ ^ 2 + ∑ k ∈ Finset.range (L - 1), ‖dft b (k + 1)‖ ^ 2 := by
    have hLs : L = (L - 1) + 1 := by omega
    have hran : ∑ k : Fin L, ‖dft b k‖ ^ 2 = ∑ k ∈ Finset.range ((L - 1) + 1), ‖dft b k‖ ^ 2 := by
      rw [← hLs]; exact Fin.sum_univ_eq_sum_range (fun k : ℕ => ‖dft b k‖ ^ 2) L
    rw [hran, Finset.sum_range_succ', add_comm]
  rw [hsplit, dft_zero_eq] at hfull
  have hnorm0 : ‖(omegaSeq b : ℂ)‖ ^ 2 = omegaSeq b ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm0] at hfull
  linarith

theorem detRaw_ge_half_aw {L : ℕ} (hL : 3 ≤ L) (b : Fin L → ℝ)
    (hb : ∀ t, b t = 0 ∨ b t = 1) :
    (1 - omegaSeq b) * omegaSeq b / 2 ≤ detRaw b := by
  have hp := parseval_zeroOne (by omega) b hb
  -- 0 ∈ range (L-1) and L-2 ∈ range (L-1) are distinct since L ≥ 3!
  have hmem1 : 0 ∈ Finset.range (L - 1) := Finset.mem_range.mpr (by omega)
  have hmem2 : L - 2 ∈ Finset.range (L - 1) := Finset.mem_range.mpr (by omega)
  have hne : L - 2 ≠ 0 := by omega
  have hmem2' : L - 2 ∈ (Finset.range (L - 1)).erase 0 := Finset.mem_erase.mpr ⟨hne, hmem2⟩
  have hs1 := Finset.add_sum_erase (Finset.range (L - 1)) (fun k => ‖dft b (k + 1)‖ ^ 2) hmem1
  have hs2 := Finset.add_sum_erase ((Finset.range (L - 1)).erase 0) (fun k => ‖dft b (k + 1)‖ ^ 2) hmem2'
  have hrest_nonneg : 0 ≤ ∑ x ∈ ((Finset.range (L - 1)).erase 0).erase (L - 2), ‖dft b (x + 1)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcsym : ‖dft b ((L - 2) + 1)‖ = ‖dft b 1‖ := by
    rw [show (L - 2) + 1 = L - 1 by omega]
    exact dft_conj_symm (by omega) b
  rw [← hs1, ← hs2, show (0 : ℕ) + 1 = 1 by rfl, hcsym] at hp
  unfold detRaw
  linarith

theorem detAnalytic_eq_zero_of_three (b : Fin 3 → ℝ) (hb : ∀ t, b t = 0 ∨ b t = 1) :
    detAnalytic b = 0 := by
  have hp := parseval_zeroOne (by omega) b hb
  rw [show 3 - 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one] at hp
  have hcsym : ‖dft b (1 + 1)‖ = ‖dft b 1‖ := dft_conj_symm (by omega) b
  rw [show (0 : ℕ) + 1 = 1 by rfl, hcsym] at hp
  unfold detAnalytic
  linarith

/-! ## §2 `5 ≤ L` (`20` interior rings): degree-2 root bound proves `0 < detAnalytic b` -/

private lemma dft_inversion {L : ℕ} (hL : 0 < L) (b : Fin L → ℝ) (t : Fin L) :
    (b t : ℂ) = ∑ k : Fin L, dft b k * zeta L ^ (k.1 * t.1) := by
  simp_rw [dft, Finset.mul_sum, Finset.sum_mul]
  have hpull : ∀ k : Fin L, (∑ s : Fin L, (1 / (L : ℂ)) * ((b s : ℂ) * zeta L ^ (-(k.1 * s.1 : ℤ))) * zeta L ^ (k.1 * t.1)) =
      (1 / (L : ℂ)) * ∑ s : Fin L, (b s : ℂ) * zeta L ^ (((t.1 : ℤ) - (s.1 : ℤ)) * k.1) := by
    intro k
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
    rw [← zpow_natCast (zeta L) (k.1 * t.1), Nat.cast_mul,
      show (((t.1 : ℤ) - (s.1 : ℤ)) * (k.1 : ℤ)) = -((k.1 : ℤ) * (s.1 : ℤ)) + ((k.1 : ℤ) * (t.1 : ℤ)) by ring,
      zpow_add₀ (zeta_ne_zero L)]
    ring
  simp_rw [hpull, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hortho : ∀ s : Fin L, ∑ k : Fin L, (b s : ℂ) * zeta L ^ (((t.1 : ℤ) - (s.1 : ℤ)) * k.1) =
      if s = t then (b s : ℂ) * (L : ℂ) else 0 := by
    intro s
    rw [← Finset.mul_sum, zeta_ortho_int hL s t]
    split_ifs with h <;> simp [h]
  simp_rw [hortho]; simp
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  field_simp [hLc]

theorem detAnalytic_pos_of_five_ge {L : ℕ} (hL : 5 ≤ L) (b : Fin L → ℝ)
    (hb : ∀ t, b t = 0 ∨ b t = 1) (h0 : 0 < omegaSeq b) (h1 : omegaSeq b < 1) :
    0 < detAnalytic b := by
  have hL0 : 0 < L := by omega
  have hp := parseval_zeroOne (by omega) b hb
  have hmem1 : 0 ∈ Finset.range (L - 1) := Finset.mem_range.mpr (by omega)
  have hmem2 : L - 2 ∈ Finset.range (L - 1) := Finset.mem_range.mpr (by omega)
  have hmem2' : L - 2 ∈ (Finset.range (L - 1)).erase 0 := Finset.mem_erase.mpr ⟨by omega, hmem2⟩
  have hs1 := Finset.add_sum_erase (Finset.range (L - 1)) (fun k => ‖dft b (k + 1)‖ ^ 2) hmem1
  have hs2 := Finset.add_sum_erase ((Finset.range (L - 1)).erase 0) (fun k => ‖dft b (k + 1)‖ ^ 2) hmem2'
  have hcsym : ‖dft b ((L - 2) + 1)‖ = ‖dft b 1‖ := by
    rw [show (L - 2) + 1 = L - 1 by omega]; exact dft_conj_symm (by omega) b
  rw [← hs1, ← hs2, show (0 : ℕ) + 1 = 1 by rfl, hcsym] at hp
  have hdet_eq : detAnalytic b = ∑ k ∈ ((Finset.range (L - 1)).erase 0).erase (L - 2), ‖dft b (k + 1)‖ ^ 2 := by
    unfold detAnalytic; linarith
  have hnonneg : 0 ≤ detAnalytic b := by
    rw [hdet_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_contra hle
  push Not at hle
  have hzero : detAnalytic b = 0 := le_antisymm hle hnonneg
  rw [hdet_eq] at hzero
  have hk_zero : ∀ k ∈ ((Finset.range (L - 1)).erase 0).erase (L - 2), dft b (k + 1) = 0 := by
    intro k hk
    have hsq0 : ‖dft b (k + 1)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hzero k hk
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hc1_ne : dft b 1 ≠ 0 := by
    intro hc0
    have haw : 0 < (1 - omegaSeq b) * omegaSeq b := mul_pos (by linarith) h0
    have hdet0 : detAnalytic b = (1 - omegaSeq b) * omegaSeq b := by
      unfold detAnalytic; rw [hc0]; simp
    linarith
  -- All Fourier modes outside {0, 1, L-1} vanish!
  have hk_all_mid : ∀ k : Fin L, k.1 ≠ 0 → k.1 ≠ 1 → k.1 ≠ L - 1 → dft b k = 0 := by
    intro k hk0 hk1 hkL
    have hk_ge : 1 ≤ k.1 := by omega
    have hmem : k.1 - 1 ∈ ((Finset.range (L - 1)).erase 0).erase (L - 2) := by
      simp only [Finset.mem_erase, Finset.mem_range]
      refine ⟨by omega, by omega, by omega⟩
    simpa [Nat.sub_add_cancel hk_ge] using hk_zero (k.1 - 1) hmem
  -- Hence for every t : Fin L, z_t = zeta L ^ t.1 is a root of P0 or P1 (two quadratics with leading coeff dft b 1 != 0)
  let c0 := dft b 0
  let c1 := dft b 1
  let cL := dft b (L - 1)
  let P0 : Polynomial ℂ := Polynomial.C c1 * Polynomial.X ^ 2 + Polynomial.C c0 * Polynomial.X + Polynomial.C cL
  let P1 : Polynomial ℂ := Polynomial.C c1 * Polynomial.X ^ 2 + Polynomial.C (c0 - 1) * Polynomial.X + Polynomial.C cL
  have hP0_ne : P0 ≠ 0 := by
    intro h
    have h2 : P0.coeff 2 = 0 := by rw [h]; simp
    have h2' : P0.coeff 2 = c1 := by
      simp [P0, coeff_add, coeff_C_mul, coeff_X_pow]
    exact hc1_ne (h2'.symm.trans h2)
  have hP1_ne : P1 ≠ 0 := by
    intro h
    have h2 : P1.coeff 2 = 0 := by rw [h]; simp
    have h2' : P1.coeff 2 = c1 := by
      simp [P1, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one]
    exact hc1_ne (h2'.symm.trans h2)
  have hdeg0 : P0.natDegree ≤ 2 := by
    dsimp [P0]; compute_degree!
  have hdeg1 : P1.natDegree ≤ 2 := by
    dsimp [P1]; compute_degree!
  have hroot_all : ∀ t : Fin L, (zeta L ^ t.1) ∈ P0.roots.toFinset ∪ P1.roots.toFinset := by
    intro t
    have hinv := dft_inversion hL0 b t
    -- Split sum over k : Fin L into {0, 1, L-1}
    let k0 : Fin L := ⟨0, by omega⟩
    let k1 : Fin L := ⟨1, by omega⟩
    let kL : Fin L := ⟨L - 1, by omega⟩
    have h01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; norm_num [k0, k1] at this
    have h0L : k0 ≠ kL := fun h => by have := congrArg Fin.val h; dsimp [k0, kL] at this; omega
    have h1L : k1 ≠ kL := fun h => by have := congrArg Fin.val h; dsimp [k1, kL] at this; omega
    have hsum3 : (∑ k : Fin L, dft b k * zeta L ^ (k.1 * t.1)) =
        c0 + c1 * zeta L ^ t.1 + cL * zeta L ^ ((L - 1) * t.1) := by
      have hs := Finset.add_sum_erase Finset.univ (fun k : Fin L => dft b k * zeta L ^ (k.1 * t.1)) (Finset.mem_univ k0)
      have hm1 : k1 ∈ Finset.univ.erase k0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ k1⟩
      have hs' := Finset.add_sum_erase (Finset.univ.erase k0) (fun k : Fin L => dft b k * zeta L ^ (k.1 * t.1)) hm1
      have hmL : kL ∈ (Finset.univ.erase k0).erase k1 := Finset.mem_erase.mpr ⟨h1L.symm, Finset.mem_erase.mpr ⟨h0L.symm, Finset.mem_univ kL⟩⟩
      have hs'' := Finset.add_sum_erase ((Finset.univ.erase k0).erase k1) (fun k : Fin L => dft b k * zeta L ^ (k.1 * t.1)) hmL
      have hrest0 : ∑ k ∈ ((Finset.univ.erase k0).erase k1).erase kL, dft b k * zeta L ^ (k.1 * t.1) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        simp only [Finset.mem_erase] at hk
        have hka : k.1 ≠ 0 := fun e => hk.2.2.1 (Fin.ext e)
        have hkb : k.1 ≠ 1 := fun e => hk.2.1 (Fin.ext e)
        have hkc : k.1 ≠ L - 1 := fun e => hk.1 (Fin.ext e)
        rw [hk_all_mid k hka hkb hkc, zero_mul]
      rw [← hs, ← hs', ← hs'', hrest0, add_zero]
      simp [c0, c1, cL, k0, k1, kL]; ring
    rw [hsum3] at hinv
    have hzL : zeta L ^ ((L - 1) * t.1) * zeta L ^ t.1 = 1 := by
      rw [← pow_add, show (L - 1) * t.1 + t.1 = L * t.1 by zify [show 1 ≤ L by omega]; ring,
        pow_mul, zeta_pow_L hL0, one_pow]
    have hmulz : (b t : ℂ) * zeta L ^ t.1 = c1 * (zeta L ^ t.1) ^ 2 + c0 * zeta L ^ t.1 + cL := by
      have hm := congrArg (· * zeta L ^ t.1) hinv
      calc (b t : ℂ) * zeta L ^ t.1
          = (c0 + c1 * zeta L ^ t.1 + cL * zeta L ^ ((L - 1) * t.1)) * zeta L ^ t.1 := hm
        _ = c1 * (zeta L ^ t.1) ^ 2 + c0 * zeta L ^ t.1 + cL * (zeta L ^ ((L - 1) * t.1) * zeta L ^ t.1) := by ring
        _ = c1 * (zeta L ^ t.1) ^ 2 + c0 * zeta L ^ t.1 + cL := by rw [hzL, mul_one]
    simp only [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hP0_ne,
      Polynomial.mem_roots hP1_ne, Polynomial.IsRoot.def]
    rcases hb t with ht0 | ht1
    · left; simp only [P0, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      rw [ht0] at hmulz; simp only [Complex.ofReal_zero, zero_mul] at hmulz; exact hmulz.symm
    · right; simp only [P1, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      rw [ht1] at hmulz; simp only [Complex.ofReal_one, one_mul] at hmulz
      calc c1 * (zeta L ^ t.1) ^ 2 + (c0 - 1) * zeta L ^ t.1 + cL
          = (c1 * (zeta L ^ t.1) ^ 2 + c0 * zeta L ^ t.1 + cL) - zeta L ^ t.1 := by ring
        _ = 0 := by rw [← hmulz, sub_self]
  have hinj : Function.Injective (fun t : Fin L => zeta L ^ t.1) := by
    intro t s hts
    dsimp only at hts
    by_contra hne
    have hlt_or : t.1 < s.1 ∨ s.1 < t.1 := Nat.lt_or_gt_of_ne (fun e => hne (Fin.ext e))
    rcases hlt_or with hlt | hgt
    · have heq1 : zeta L ^ (s.1 - t.1) = 1 := by
        have hm := congrArg (· * (zeta L ^ t.1)⁻¹) hts
        rw [mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero L))] at hm
        rw [show s.1 = (s.1 - t.1) + t.1 by omega, pow_add, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero L)), mul_one] at hm
        exact hm.symm
      exact zeta_pow_lt_ne_one hL0 (by omega) (by omega) heq1
    · have heq1 : zeta L ^ (t.1 - s.1) = 1 := by
        have hm := congrArg (· * (zeta L ^ s.1)⁻¹) hts
        rw [mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero L))] at hm
        rw [show t.1 = (t.1 - s.1) + s.1 by omega, pow_add, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero L)), mul_one] at hm
        exact hm
      exact zeta_pow_lt_ne_one hL0 (by omega) (by omega) heq1
  have hcard : L ≤ (P0.roots.toFinset ∪ P1.roots.toFinset).card := by
    calc L = (Finset.univ : Finset (Fin L)).card := (Finset.card_fin L).symm
      _ = ((Finset.univ : Finset (Fin L)).image (fun t => zeta L ^ t.1)).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (P0.roots.toFinset ∪ P1.roots.toFinset).card := by
        apply Finset.card_le_card; intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
        exact hroot_all t
  have hle4 : (P0.roots.toFinset ∪ P1.roots.toFinset).card ≤ 4 := by
    calc (P0.roots.toFinset ∪ P1.roots.toFinset).card
        ≤ P0.roots.toFinset.card + P1.roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ P0.roots.card + P1.roots.card := add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
      _ ≤ P0.natDegree + P1.natDegree := add_le_add P0.card_roots' P1.card_roots'
      _ ≤ 2 + 2 := add_le_add hdeg0 hdeg1
  omega

/-! ## §3 Exact summary across all `23` `W`-rings (`seeds23`) -/

private lemma sum_fin_indicator_eq_filter_len (P : Vec8 → Bool) :
    ∀ L : List Vec8,
      (∑ t : Fin L.length, (if P (L.get t) then (1 : ℝ) else 0)) = ((L.filter P).length : ℝ)
  | [] => by simp
  | x :: xs => by
    change (∑ t : Fin (xs.length + 1), (if P ((x :: xs).get t) then (1 : ℝ) else 0)) = _
    rw [Fin.sum_univ_succ]
    have ih := sum_fin_indicator_eq_filter_len P xs
    simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.filter_cons]
    have htail : (∑ i : Fin xs.length, (if P ((x :: xs)[i.1 + 1]) then (1 : ℝ) else 0)) =
        ((xs.filter P).length : ℝ) := by
      simpa [List.get_eq_getElem] using ih
    rw [htail]
    cases hx : P x
    · simp [hx]
    · simp [hx]; ring

private lemma filter_add_filter_not (P : Vec8 → Bool) :
    ∀ L : List Vec8, (L.filter P).length + (L.filter (fun a => !P a)).length = L.length
  | [] => by simp
  | x :: xs => by
    have ih := filter_add_filter_not P xs
    cases hx : P x
    · simp [hx]; omega
    · simp [hx]; omega

def ringBit (p : Vec8 × ℕ) (t : Fin p.2) : ℝ :=
  if decide (gFast ((ringOf p).get ⟨t.1, by simp [ringOf, t.isLt]⟩) ≠ 0) then 1 else 0

theorem seeds23_length_partition :
    seeds23.length = 23 ∧
    (seeds23.filter fun p => decide (p.2 = 2)).length = 1 ∧
    (seeds23.tail.filter fun p => decide (p.2 = 3)).length = 2 ∧
    (seeds23.tail.filter fun p => decide (5 ≤ p.2)).length = 20 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

theorem seeds23_chiGap_on_interior (p : Vec8 × ℕ) (hp : p ∈ seeds23.tail) :
    (0 < (1 - omegaSeq (ringBit p)) * omegaSeq (ringBit p) / 2 ∧
     (1 - omegaSeq (ringBit p)) * omegaSeq (ringBit p) / 2 ≤ detRaw (ringBit p)) ∧
    (p.2 = 3 → ∀ b : Fin 3 → ℝ, (∀ t, b t = 0 ∨ b t = 1) → detAnalytic b = 0) ∧
    (5 ≤ p.2 → 0 < detAnalytic (ringBit p)) := by
  have hb : ∀ t, ringBit p t = 0 ∨ ringBit p t = 1 := fun t => by
    unfold ringBit; split_ifs <;> simp
  have hchk : (seeds23.tail.all fun q =>
      decide (3 ≤ q.2 ∧ 0 < emptyCountFast (ringOf q) ∧
              emptyCountFast (ringOf q) < q.2)) = true := by decide +kernel
  have hq := decide_eq_true_iff.mp (List.all_eq_true.mp hchk p hp)
  have hL3 : 3 ≤ p.2 := hq.1
  have hr_len : (ringOf p).length = p.2 := by simp [ringOf]
  have hsum_eq : ∑ t : Fin p.2, ringBit p t =
      ((p.2 - emptyCountFast (ringOf p) : ℕ) : ℝ) := by
    let P : Vec8 → Bool := fun a => decide (gFast a ≠ 0)
    have hind := sum_fin_indicator_eq_filter_len P (ringOf p)
    have hfin : (∑ t : Fin p.2, ringBit p t) =
        ∑ t : Fin (ringOf p).length, (if P ((ringOf p).get t) then (1 : ℝ) else 0) := by
      refine Finset.sum_bij (fun t _ => ⟨t.1, by simp [ringOf, t.isLt]⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun u _ => ⟨⟨u.1, by rw [← hr_len]; exact u.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun t _ => by simp only [ringBit, P, ne_eq])
    rw [hfin, hind]
    have hsplit := filter_add_filter_not (fun a => decide (gFast a = 0)) (ringOf p)
    have hnot : (fun a => !decide (gFast a = 0)) = P := by
      funext a; simp [P]
    have hemp : emptyCountFast (ringOf p) = ((ringOf p).filter (fun a => decide (gFast a = 0))).length := rfl
    rw [hnot, ← hemp, add_comm, hr_len] at hsplit
    have hplen : ((ringOf p).filter P).length = p.2 - emptyCountFast (ringOf p) := by omega
    rw [hplen]
  have hom_pos : 0 < omegaSeq (ringBit p) := by
    unfold omegaSeq; rw [hsum_eq]
    have hpos1 : (0 : ℝ) < (p.2 - emptyCountFast (ringOf p) : ℕ) := Nat.cast_pos.mpr (by omega)
    have hpos2 : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos hpos1 hpos2
  have hom_lt : omegaSeq (ringBit p) < 1 := by
    unfold omegaSeq; rw [hsum_eq]
    have hpos2 : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_one hpos2]
    exact_mod_cast (show p.2 - emptyCountFast (ringOf p) < p.2 by omega)
  refine ⟨⟨?_, detRaw_ge_half_aw hL3 (ringBit p) hb⟩, ?_, ?_⟩
  · have : 0 < (1 - omegaSeq (ringBit p)) * omegaSeq (ringBit p) := mul_pos (by linarith) hom_pos
    linarith
  · intro _; exact detAnalytic_eq_zero_of_three
  · intro hL5; exact detAnalytic_pos_of_five_ge hL5 (ringBit p) hb hom_pos hom_lt

end Physics.Counts.ChiOfARing

#print axioms Physics.Counts.ChiOfARing.parseval_zeroOne
#print axioms Physics.Counts.ChiOfARing.detRaw_ge_half_aw
#print axioms Physics.Counts.ChiOfARing.detAnalytic_eq_zero_of_three
#print axioms Physics.Counts.ChiOfARing.detAnalytic_pos_of_five_ge
#print axioms Physics.Counts.ChiOfARing.seeds23_chiGap_on_interior
