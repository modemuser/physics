import Mathlib
import Physics.Counts.ArmsObjectIsTwoNinths
import Physics.Particles.E10126AndE11E12GravityLine
import Physics.SpaceTime.SpaceTimeNullLinks
import Physics.Tick.HubLessTurn

/-!
# The Observer's Angle `2/9` and `ε_5 - θ = (w_n - ω_4)/(n - 3)` (`TwoNinths`)

**Records:** CRY-1603
**Shows:**
- Proves the main results (obsTime_sub_omega4_check_9, obsTime_sub_omega4_check_10, obsTime_sub_omega4_check_11, obsTime_sub_omega4_check_12, obsTime_sub_omega4_check_13, obsTime_sub_omega4_check_14, obsTime_sub_omega4_check_15, obsTime_sub_omega4_check_16) on the module's objects.
**Does not show:**
- Why `n = 12` rather than `n = 11` (`3/8`) or `n = 13` (`1/10`), or that Koide's angle is `(w - ω_4)/9`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TwoNinths

open Matrix Physics.E8.Storeys
open Physics.Counts.ArmsObjectIsTwoNinths
  (cartanMat pairZ pairQ eps5ScaledZ eps5Q thetaN thetaQ diff5Z
   eps5_sub_theta_values eps5_sub_theta_norm_all norm_formula_decomp)
open Physics.SpaceTime.SpaceTimeNullLinks (nLink timeVec)
open Physics.Tick.HubLessTurn (omega4)

/-- Hub weight `ω_4` (`![10, 15, 20, 30, 24, 18, 12, 6]`) padded with zeros in `E_n`. -/
def omega4Z (n : ℕ) (i : Fin n) : ℤ :=
  if h : i.val < 8 then omega4 ⟨i.val, h⟩ else 0

/-- Observer's time `w_n = - timeVec (n - 9)` in `core/spacetime.py` convention. -/
def obsTimeZ (n : ℕ) (i : Fin n) : ℤ :=
  if h : 9 ≤ n then -(timeVec (n - 9) ⟨i.val, by omega⟩) else 0

def omega4Q (n : ℕ) (i : Fin n) : ℚ := (omega4Z n i : ℚ)
def obsTimeQ (n : ℕ) (i : Fin n) : ℚ := (obsTimeZ n i : ℚ)

/-- Simple root reflection `s_k` (`0 ≤ k < n`) over `ℚ` on `Fin n → ℚ`. -/
def reflQ (n : ℕ) (k : Fin n) (v : Fin n → ℚ) : Fin n → ℚ :=
  let ek : Fin n → ℚ := Pi.single k 1
  v - pairQ (cartanMat n) v ek • ek

private lemma obsTime_sub_omega4_check_9 : diff5Z 9 = obsTimeZ 9 - omega4Z 9 := by decide +kernel
private lemma obsTime_sub_omega4_check_10 : diff5Z 10 = obsTimeZ 10 - omega4Z 10 := by decide +kernel
private lemma obsTime_sub_omega4_check_11 : diff5Z 11 = obsTimeZ 11 - omega4Z 11 := by decide +kernel
private lemma obsTime_sub_omega4_check_12 : diff5Z 12 = obsTimeZ 12 - omega4Z 12 := by decide +kernel
private lemma obsTime_sub_omega4_check_13 : diff5Z 13 = obsTimeZ 13 - omega4Z 13 := by decide +kernel
private lemma obsTime_sub_omega4_check_14 : diff5Z 14 = obsTimeZ 14 - omega4Z 14 := by decide +kernel
private lemma obsTime_sub_omega4_check_15 : diff5Z 15 = obsTimeZ 15 - omega4Z 15 := by decide +kernel
private lemma obsTime_sub_omega4_check_16 : diff5Z 16 = obsTimeZ 16 - omega4Z 16 := by decide +kernel

private lemma eps5_sub_theta_eq_of_diff {n : ℕ} (hn : 9 ≤ n)
    (hd : diff5Z n = obsTimeZ n - omega4Z n) :
    ∀ i : Fin n, eps5Q n i - thetaQ n i = (obsTimeQ n i - omega4Q n i) / ((n : ℚ) - 3) := by
  intro i
  have hi := congrFun hd i
  simp only [diff5Z, Pi.sub_apply] at hi
  have hcast : (eps5ScaledZ n i : ℚ) - ((n : ℚ) - 3) * (thetaN n i : ℚ) =
      (obsTimeQ n i - omega4Q n i) := by
    have h1 : ((eps5ScaledZ n i - ((n : ℤ) - 3) * thetaN n i : ℤ) : ℚ) =
        ((obsTimeZ n i - omega4Z n i : ℤ) : ℚ) := congrArg Int.cast hi
    push_cast at h1
    exact h1
  simp only [eps5Q, thetaQ]
  rw [← hcast]
  have hn3 : (n : ℚ) - 3 ≠ 0 := by
    have : (9 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  field_simp [hn3]

private lemma diff5_12_orth_6 : pairZ (cartanMat 12) (diff5Z 12) (Pi.single 6 1) = 0 := by
  decide +kernel

private lemma diff5_12_orth_7 : pairZ (cartanMat 12) (diff5Z 12) (Pi.single 7 1) = 0 := by
  decide +kernel

/-- **Observer's angle `2/9` and formula `(w_n - ω_4)/(n - 3)` (`n = 9..16`)**:
    proves `eps5Q n - thetaQ n = (w_n - ω_4)/(n - 3)` with squared norm
    `(30 - (n - 8)(n - 9))/(n - 3)² = (14 - n)/(n - 3)` (`2/9` at `n = 12`). -/
theorem two_ninths_identity_all :
    (∀ i : Fin 9, eps5Q 9 i - thetaQ 9 i = (obsTimeQ 9 i - omega4Q 9 i) / (9 - 3)) ∧
    (∀ i : Fin 10, eps5Q 10 i - thetaQ 10 i = (obsTimeQ 10 i - omega4Q 10 i) / (10 - 3)) ∧
    (∀ i : Fin 11, eps5Q 11 i - thetaQ 11 i = (obsTimeQ 11 i - omega4Q 11 i) / (11 - 3)) ∧
    (∀ i : Fin 12, eps5Q 12 i - thetaQ 12 i = (obsTimeQ 12 i - omega4Q 12 i) / (12 - 3)) ∧
    (∀ i : Fin 13, eps5Q 13 i - thetaQ 13 i = (obsTimeQ 13 i - omega4Q 13 i) / (13 - 3)) ∧
    (∀ i : Fin 14, eps5Q 14 i - thetaQ 14 i = (obsTimeQ 14 i - omega4Q 14 i) / (14 - 3)) ∧
    (∀ i : Fin 15, eps5Q 15 i - thetaQ 15 i = (obsTimeQ 15 i - omega4Q 15 i) / (15 - 3)) ∧
    (∀ i : Fin 16, eps5Q 16 i - thetaQ 16 i = (obsTimeQ 16 i - omega4Q 16 i) / (16 - 3)) ∧
    (pairQ (cartanMat 12) (eps5Q 12 - thetaQ 12) (eps5Q 12 - thetaQ 12) = 2 / 9) ∧
    (∀ n : ℚ, (30 - (n - 8) * (n - 9)) / (n - 3) ^ 2 =
      if n = 3 then 0 else (14 - n) / (n - 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, eps5_sub_theta_values.2.2.2.1, ?_⟩
  · simpa using eps5_sub_theta_eq_of_diff (by omega) obsTime_sub_omega4_check_9
  · simpa using eps5_sub_theta_eq_of_diff (by omega) obsTime_sub_omega4_check_10
  · simpa using eps5_sub_theta_eq_of_diff (by omega) obsTime_sub_omega4_check_11
  · simpa using eps5_sub_theta_eq_of_diff (by omega) obsTime_sub_omega4_check_12
  · simpa using eps5_sub_theta_eq_of_diff (by omega) obsTime_sub_omega4_check_13
  · simpa using eps5_sub_theta_eq_of_diff (by omega) obsTime_sub_omega4_check_14
  · simpa using eps5_sub_theta_eq_of_diff (by omega) obsTime_sub_omega4_check_15
  · simpa using eps5_sub_theta_eq_of_diff (by omega) obsTime_sub_omega4_check_16
  · intro n
    by_cases h : n = 3
    · subst h; norm_num
    · have h0 : n - 3 ≠ 0 := sub_ne_zero.mpr h
      simp only [h, ↓reduceIte]
      field_simp [h0]
      ring

/-- At `n = 12`, `eps5Q 12 - thetaQ 12` is orthogonal to the plane `span_ℚ(α_7, α_8)` of
    the turn of three (`s_7 s_8`), and is fixed by `s_7`, `s_8`, and `s_7 ∘ s_8`. -/
theorem two_ninths_fixed_and_orth :
    let v12 := eps5Q 12 - thetaQ 12
    (∀ a b : ℚ, pairQ (cartanMat 12) v12 (a • (Pi.single 6 1) + b • (Pi.single 7 1)) = 0) ∧
    reflQ 12 6 v12 = v12 ∧
    reflQ 12 7 v12 = v12 ∧
    reflQ 12 6 (reflQ 12 7 v12) = v12 := by
  intro v12
  have hv12_eq : ∀ i : Fin 12, v12 i = (diff5Z 12 i : ℚ) / 9 := fun i => by
    simp only [v12, Pi.sub_apply, eps5Q, thetaQ, diff5Z]
    norm_num
    ring
  have hpi : ∀ (k j : Fin 12), ((Pi.single k (1 : ℚ) : Fin 12 → ℚ) j) =
      (((Pi.single k (1 : ℤ) : Fin 12 → ℤ) j) : ℚ) := by
    intro k j
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  have hpair_scale : ∀ k : Fin 12, pairQ (cartanMat 12) v12 (Pi.single k 1) =
      (pairZ (cartanMat 12) (diff5Z 12) (Pi.single k 1) : ℚ) / 9 := fun k => by
    unfold pairQ pairZ
    have hterm : ∀ i j : Fin 12,
        v12 i * (cartanMat 12 i j : ℚ) * (Pi.single k (1 : ℚ) : Fin 12 → ℚ) j =
        ((diff5Z 12 i : ℚ) * (cartanMat 12 i j : ℚ) *
          (((Pi.single k (1 : ℤ) : Fin 12 → ℤ) j) : ℚ)) / 9 := by
      intro i j
      rw [hv12_eq i, hpi k j]
      ring
    simp_rw [hterm, ← Finset.sum_div]
    push_cast
    rfl
  have hp6 : pairQ (cartanMat 12) v12 (Pi.single 6 1) = 0 := by
    rw [hpair_scale 6, diff5_12_orth_6]; norm_num
  have hp7 : pairQ (cartanMat 12) v12 (Pi.single 7 1) = 0 := by
    rw [hpair_scale 7, diff5_12_orth_7]; norm_num
  have hs6 : reflQ 12 6 v12 = v12 := by
    simp only [reflQ, hp6, zero_smul, sub_zero]
  have hs7 : reflQ 12 7 v12 = v12 := by
    simp only [reflQ, hp7, zero_smul, sub_zero]
  refine ⟨?_, hs6, hs7, by rw [hs7, hs6]⟩
  intro a b
  have h1 : ∀ i j : Fin 12,
      v12 i * (cartanMat 12 i j : ℚ) *
        ((a • (Pi.single 6 (1 : ℚ) : Fin 12 → ℚ) + b • (Pi.single 7 (1 : ℚ) : Fin 12 → ℚ)) j) =
      a * (v12 i * (cartanMat 12 i j : ℚ) * (Pi.single 6 (1 : ℚ) : Fin 12 → ℚ) j) +
      b * (v12 i * (cartanMat 12 i j : ℚ) * (Pi.single 7 (1 : ℚ) : Fin 12 → ℚ) j) := fun i j => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold pairQ
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp6' : ∑ i : Fin 12, ∑ j : Fin 12,
      v12 i * (cartanMat 12 i j : ℚ) * (Pi.single 6 (1 : ℚ) : Fin 12 → ℚ) j = 0 := hp6
  have hp7' : ∑ i : Fin 12, ∑ j : Fin 12,
      v12 i * (cartanMat 12 i j : ℚ) * (Pi.single 7 (1 : ℚ) : Fin 12 → ℚ) j = 0 := hp7
  rw [hp6', hp7']
  ring

end Physics.SpaceTime.TwoNinths
