import Mathlib
import Physics.Tick.TickIsThreeClocks

/-!
# Symmetry of the links permutes the four ticks

**Records:** CRY-1059
**Shows:**
- `sLink_sq`, `sLink_on_links`, `sLink_fixes_E8`: `s_10, s_11, s_12` are involutions acting as the adjacent transpositions `(0 1), (1 2), (2 3)` on `nVec 0..3` and fixing E8 pointwise.
- `sLink_conj_T`: all `12` generator conjugation identities `sLink k * T j * sLink k = T (swap k j)` (`k = 0..2`, `j = 0..3`).
- `word_conj_T`, `s4_all_24_perms_conj_T`: by induction on words in `{0, 1, 2}` plus an explicit list `s4Words` of `24` reduced words hitting all `24` elements of `Equiv.Perm (Fin 4)`, every permutation `σ ∈ S_4` is realised by a pure link-permutation matrix `M` fixing E8, permuting `nVec j ↦ nVec (σ j)`, and satisfying.
- `K_on_links`, `Kinv_on_links`: `K = s_12 s_11 s_10` acts as `n_j ↦ n_{(j-1) mod 4}` (fixing E8), and `Kinv = s_10 s_11 s_12` acts as `n_j ↦ n_{(j+1) mod 4}` (fixing E8).
- `twelve_turn_pow_4`, `twelve_turn_inv_pow_4`: `(K * T 0)^4 = T 3 * T 2 * T 1 * T 0` (the twelve-turn of `CRY-1022`: `T 0` applied first, then `T 1, T 2, T 3`), and `(Kinv * T 0)^4 = T 1 * T 2 * T 3 * T 0`.
**Does not show:**
- `E8Storeys.E8`, `TickIsThreeClocks` (`c8`, `theta`), and the outward split-basis ticks `T j` (`j = 0..3`, representing `T_1..T_4`) copied standalone from `FourTicksOnTheRoots`.
- Outward reflection order `DayOutFromHub.outOrder` only; the other `255` orientations are not proved here.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.LinksSymmetryPermutesTicks

set_option maxHeartbeats 1000000

open Matrix Physics.E8.Storeys
open Physics.Tick.TickIsThreeClocks (theta c8)

def G12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then E8 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if j.1 < 8 then 0 else if i = j then 0 else -1

def embedE8 (v : Fin 8 → ℤ) : Fin 12 → ℤ :=
  fun i => if hi : i.1 < 8 then v ⟨i.1, hi⟩ else 0

def nVec (j : Fin 4) : Fin 12 → ℤ :=
  fun i => if i.1 = 8 + j.1 then 1 else 0

def theta12 : Fin 12 → ℤ := embedE8 theta
def beta (j : Fin 4) : Fin 12 → ℤ := -nVec j - theta12

def refl12 (r : Fin 12 → ℤ) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - r i * (G12 *ᵥ r) j

def c8_12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then c8 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if i = j then 1 else 0

def T (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := refl12 (beta j) * c8_12

/-- Link reflections `s_10, s_11, s_12` (`k = 0, 1, 2`), reflecting in `n_{k+1} - n_{k+2}`. -/
def sLink (k : Fin 3) : Matrix (Fin 12) (Fin 12) ℤ :=
  refl12 (nVec ⟨k.1, by omega⟩ - nVec ⟨k.1 + 1, by omega⟩)

/-- Adjacent transposition `(k, k+1)` in `Equiv.Perm (Fin 4)`. -/
def adjSwap (k : Fin 3) : Equiv.Perm (Fin 4) :=
  Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩

theorem sLink_sq : ∀ k : Fin 3, sLink k * sLink k = 1 := by
  intro k; fin_cases k <;> decide +kernel

theorem sLink_on_links : ∀ (k : Fin 3) (j : Fin 4),
    sLink k *ᵥ nVec j = nVec (adjSwap k j) := by
  intro k j
  fin_cases k <;> fin_cases j <;> decide +kernel

theorem sLink_fixes_E8 : ∀ (k : Fin 3) (a : Fin 8),
    sLink k *ᵥ embedE8 (fun i => if i = a then 1 else 0) =
      embedE8 (fun i => if i = a then 1 else 0) := by
  intro k a
  fin_cases k <;> fin_cases a <;> decide +kernel

theorem sLink_conj_T : ∀ (k : Fin 3) (j : Fin 4),
    sLink k * T j * sLink k = T (adjSwap k j) := by
  intro k j
  fin_cases k <;> fin_cases j <;> decide +kernel

/-- Matrix product of a word in `{0, 1, 2}` (rightmost applied first). -/
def wordMat : List (Fin 3) → Matrix (Fin 12) (Fin 12) ℤ
  | [] => 1
  | k :: ws => sLink k * wordMat ws

/-- Permutation in `S_4` of a word in `{0, 1, 2}` (rightmost applied first). -/
def wordPerm : List (Fin 3) → Equiv.Perm (Fin 4)
  | [] => 1
  | k :: ws => adjSwap k * wordPerm ws

private lemma wordMat_append (w₁ w₂ : List (Fin 3)) :
    wordMat (w₁ ++ w₂) = wordMat w₁ * wordMat w₂ := by
  induction w₁ with
  | nil => simp [wordMat]
  | cons k ws ih => simp [wordMat, ih, Matrix.mul_assoc]

private lemma wordMat_mul_rev (w : List (Fin 3)) :
    wordMat w * wordMat w.reverse = 1 ∧ wordMat w.reverse * wordMat w = 1 := by
  induction w with
  | nil => simp [wordMat]
  | cons k ws ih =>
    have hc : wordMat [k] = sLink k := by simp [wordMat]
    constructor
    · rw [List.reverse_cons, show (k :: ws) = [k] ++ ws from rfl, wordMat_append, wordMat_append, hc]
      calc sLink k * wordMat ws * (wordMat ws.reverse * sLink k)
          = sLink k * (wordMat ws * wordMat ws.reverse) * sLink k := by simp only [Matrix.mul_assoc]
        _ = sLink k * 1 * sLink k := by rw [ih.1]
        _ = sLink k * sLink k := by rw [Matrix.mul_one]
        _ = 1 := sLink_sq k
    · rw [List.reverse_cons, show (k :: ws) = [k] ++ ws from rfl, wordMat_append, wordMat_append, hc]
      calc wordMat ws.reverse * sLink k * (sLink k * wordMat ws)
          = wordMat ws.reverse * (sLink k * sLink k) * wordMat ws := by simp only [Matrix.mul_assoc]
        _ = wordMat ws.reverse * 1 * wordMat ws := by rw [sLink_sq k]
        _ = wordMat ws.reverse * wordMat ws := by rw [Matrix.mul_one]
        _ = 1 := ih.2

theorem word_on_links (w : List (Fin 3)) (j : Fin 4) :
    wordMat w *ᵥ nVec j = nVec (wordPerm w j) := by
  induction w with
  | nil => simp [wordMat, wordPerm]
  | cons k ws ih =>
    simp only [wordMat, wordPerm, Equiv.Perm.mul_apply]
    rw [← Matrix.mulVec_mulVec, ih, sLink_on_links]

theorem word_fixes_E8 (w : List (Fin 3)) (a : Fin 8) :
    wordMat w *ᵥ embedE8 (fun i => if i = a then 1 else 0) =
      embedE8 (fun i => if i = a then 1 else 0) := by
  induction w with
  | nil => simp [wordMat]
  | cons k ws ih =>
    simp only [wordMat]
    rw [← Matrix.mulVec_mulVec, ih, sLink_fixes_E8]

theorem word_conj_T (w : List (Fin 3)) (j : Fin 4) :
    wordMat w * T j * wordMat w.reverse = T (wordPerm w j) := by
  induction w with
  | nil => simp [wordMat, wordPerm]
  | cons k ws ih =>
    have hL : wordMat (k :: ws) = sLink k * wordMat ws := rfl
    have hc : wordMat [k] = sLink k := by simp [wordMat]
    have hR : wordMat (k :: ws).reverse = wordMat ws.reverse * sLink k := by
      rw [List.reverse_cons, wordMat_append, hc]
    have hP : wordPerm (k :: ws) j = adjSwap k (wordPerm ws j) := rfl
    rw [hL, hR, hP]
    calc (sLink k * wordMat ws) * T j * (wordMat ws.reverse * sLink k)
        = sLink k * (wordMat ws * T j * wordMat ws.reverse) * sLink k := by simp only [Matrix.mul_assoc]
      _ = sLink k * T (wordPerm ws j) * sLink k := by rw [ih]
      _ = T (adjSwap k (wordPerm ws j)) := sLink_conj_T k (wordPerm ws j)

/-- Explicit reduced words in `{s_10, s_11, s_12}` for all `24` elements of `S_4`. -/
def s4Words : List (List (Fin 3)) :=
  [ [], [0], [1], [2],
    [0, 1], [1, 0], [0, 2], [1, 2], [2, 1],
    [0, 1, 0], [0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 1], [2, 1, 0],
    [0, 1, 0, 2], [0, 1, 2, 1], [0, 2, 1, 0], [1, 0, 2, 1], [1, 2, 1, 0],
    [0, 1, 0, 2, 1], [0, 1, 2, 1, 0], [1, 0, 2, 1, 0],
    [0, 1, 0, 2, 1, 0] ]

theorem s4_all_24_perms_conj_T (σ : Equiv.Perm (Fin 4)) :
    ∃ M M_inv : Matrix (Fin 12) (Fin 12) ℤ,
      M * M_inv = 1 ∧ M_inv * M = 1 ∧
      (∀ j : Fin 4, M *ᵥ nVec j = nVec (σ j)) ∧
      (∀ a : Fin 8, M *ᵥ embedE8 (fun i => if i = a then 1 else 0) =
        embedE8 (fun i => if i = a then 1 else 0)) ∧
      (∀ j : Fin 4, M * T j * M_inv = T (σ j)) := by
  have hcard : (s4Words.map wordPerm).toFinset.card = Fintype.card (Equiv.Perm (Fin 4)) := by
    decide +kernel
  have huniv : (s4Words.map wordPerm).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hmem : σ ∈ (s4Words.map wordPerm).toFinset := huniv ▸ Finset.mem_univ σ
  rw [List.mem_toFinset, List.mem_map] at hmem
  rcases hmem with ⟨w, _, hσ⟩
  refine ⟨wordMat w, wordMat w.reverse, (wordMat_mul_rev w).1, (wordMat_mul_rev w).2,
    fun j => by rw [word_on_links, hσ], word_fixes_E8 w, fun j => by rw [word_conj_T, hσ]⟩

/-- The 4-cycle `K = s_12 s_11 s_10` (`s_10` applied first). -/
def K : Matrix (Fin 12) (Fin 12) ℤ := sLink 2 * sLink 1 * sLink 0

/-- Inverse 4-cycle `Kinv = s_10 s_11 s_12` (`s_12` applied first). -/
def Kinv : Matrix (Fin 12) (Fin 12) ℤ := sLink 0 * sLink 1 * sLink 2

theorem K_on_links :
    K *ᵥ nVec 0 = nVec 3 ∧
    K *ᵥ nVec 1 = nVec 0 ∧
    K *ᵥ nVec 2 = nVec 1 ∧
    K *ᵥ nVec 3 = nVec 2 ∧
    (∀ a : Fin 8, K *ᵥ embedE8 (fun i => if i = a then 1 else 0) =
      embedE8 (fun i => if i = a then 1 else 0)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun a => by fin_cases a <;> decide +kernel⟩

theorem Kinv_on_links :
    Kinv *ᵥ nVec 0 = nVec 1 ∧
    Kinv *ᵥ nVec 1 = nVec 2 ∧
    Kinv *ᵥ nVec 2 = nVec 3 ∧
    Kinv *ᵥ nVec 3 = nVec 0 ∧
    (∀ a : Fin 8, Kinv *ᵥ embedE8 (fun i => if i = a then 1 else 0) =
      embedE8 (fun i => if i = a then 1 else 0)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun a => by fin_cases a <;> decide +kernel⟩

private def KT : Matrix (Fin 12) (Fin 12) ℤ := K * T 0
private def KT2 : Matrix (Fin 12) (Fin 12) ℤ := KT * KT
private def T32 : Matrix (Fin 12) (Fin 12) ℤ := T 3 * T 2
private def T10 : Matrix (Fin 12) (Fin 12) ℤ := T 1 * T 0

theorem twelve_turn_pow_4 : (K * T 0) ^ 4 = T 3 * T 2 * T 1 * T 0 := by
  change KT ^ 4 = T 3 * T 2 * T 1 * T 0
  have h4 : KT ^ 4 = KT2 * KT2 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]; rfl
  have hr : T 3 * T 2 * T 1 * T 0 = T32 * T10 := by
    simp only [T32, T10, Matrix.mul_assoc]
  rw [h4, hr]
  decide +kernel

private def KiT : Matrix (Fin 12) (Fin 12) ℤ := Kinv * T 0
private def KiT2 : Matrix (Fin 12) (Fin 12) ℤ := KiT * KiT
private def T12 : Matrix (Fin 12) (Fin 12) ℤ := T 1 * T 2
private def T30 : Matrix (Fin 12) (Fin 12) ℤ := T 3 * T 0

theorem twelve_turn_inv_pow_4 : (Kinv * T 0) ^ 4 = T 1 * T 2 * T 3 * T 0 := by
  change KiT ^ 4 = T 1 * T 2 * T 3 * T 0
  have h4 : KiT ^ 4 = KiT2 * KiT2 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]; rfl
  have hr : T 1 * T 2 * T 3 * T 0 = T12 * T30 := by
    simp only [T12, T30, Matrix.mul_assoc]
  rw [h4, hr]
  decide +kernel

#print axioms sLink_sq
#print axioms sLink_on_links
#print axioms sLink_fixes_E8
#print axioms sLink_conj_T
#print axioms word_on_links
#print axioms word_fixes_E8
#print axioms word_conj_T
#print axioms s4_all_24_perms_conj_T
#print axioms K_on_links
#print axioms Kinv_on_links
#print axioms twelve_turn_pow_4
#print axioms twelve_turn_inv_pow_4

end Physics.SpaceTime.LinksSymmetryPermutesTicks
