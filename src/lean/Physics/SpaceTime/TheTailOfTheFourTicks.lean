import Mathlib
import Physics.Tick.TickIsThreeClocks

/-!
# The tail A4 of the four ticks and the A5 rotation group

**Records:** CRY-1060
**Shows:**
- `beta_eq_tail_sum`, `beta_gram_I_plus_J`, `tail_cartan_A4`: `β_j = ∑_{r ≤ j} α_{9+r}`, `⟨β_i, β_j⟩ = 2` (`i = j`) or `1` (`i ≠ j`), and `aTail` has the `A_4` Cartan matrix.
- `tail norm sum sq`, `tail_20_roots_iff`, `tail_20_roots_match`: for ALL `c : Fin 4 → ℤ`, `⟨tailVec c, tailVec c⟩ = c 0 ^ 2 + (c 1 - c 0)^2 + (c 2 - c 1)^2 + (c 3 - c 2)^2 + c 3 ^ 2`, forcing `|c_i| ≤ 1` for every norm-`2` vector; hence `⟨tailVec c, tailVec c⟩ = 2` iff `c` is in the explicit `20`-element list.
- `T_mul_Tinv`, `Ti_Tj_inv_eq_sbeta`, `sbeta_pair_order_3`: `T j` is invertible (`T j * Tinv j = 1`), `T i * Tinv j = sBeta i * sBeta j` (`12` pairs `i ≠ j`), and each satisfies `(sBeta i * sBeta j)^3 = 1` and `(sBeta i * sBeta j)^2 ≠ 1` (exact order `3`).
- `sbeta_on_e5`, `wordMat_eq_iff_perm`, `A5_order_60`: the `6` generators `sBeta i * sBeta j` (`i < j`) permute the `5` scaled dual objects `e5 0..4` as even permutations (`3`-cycles in `alternatingGroup (Fin 5)`), fix `e_0..e_6` and `u_4 = 3 θ + 2 N`, act faithfully via `wordMat ↔ wordPerm` (proved using `5 θ = -(u_4 +.
- `prod_four_beta_order_5`, `prod_four_beta_fixes_126`: `P5 = sBeta 0 * sBeta 1 * sBeta 2 * sBeta 3` satisfies `P5 ^ 5 = 1`, `P5 ≠ 1`, and for all `α ∈ rl`, `P5 *ᵥ embedE8 α = embedE8 α ↔ pair α theta = 0` (exactly `126` roots).
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl` (`240` E8 roots), and `TickIsThreeClocks` (`c8`, `theta`).
- Outward split-basis ticks `T j` (`j = 0..3`) and explicit inverse `c8_inv` of `c8`.
- Outward order `DayOutFromHub.outOrder` only for `T_i` (`T_i T_j^{-1} = s_{β_i} s_{β_j}` cancels `c_8`); however, the tail `A_4` and `A_5` statements themselves depend only on `β_j`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TheTailOfTheFourTicks

set_option maxHeartbeats 1000000

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (theta c8)

def G12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then E8 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if j.1 < 8 then 0 else if i = j then 0 else -1

def pair12 (u v : Fin 12 → ℤ) : ℤ := u ⬝ᵥ (G12 *ᵥ v)

def embedE8 (v : Fin 8 → ℤ) : Fin 12 → ℤ :=
  fun i => if hi : i.1 < 8 then v ⟨i.1, hi⟩ else 0

def nVec (j : Fin 4) : Fin 12 → ℤ :=
  fun i => if i.1 = 8 + j.1 then 1 else 0

def N12 : Fin 12 → ℤ := fun i => if i.1 < 8 then 0 else 1
def theta12 : Fin 12 → ℤ := embedE8 theta
def beta (j : Fin 4) : Fin 12 → ℤ := -nVec j - theta12

def refl12 (r : Fin 12 → ℤ) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - r i * (G12 *ᵥ r) j

def sBeta (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := refl12 (beta j)

def c8_12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then c8 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if i = j then 1 else 0

def sSimple8 (k : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then 1 else 0) * E8 k j

private def ci1 : Matrix (Fin 8) (Fin 8) ℤ := sSimple8 3 * sSimple8 1
private def ci2 : Matrix (Fin 8) (Fin 8) ℤ := sSimple8 2 * sSimple8 4
private def ci3 : Matrix (Fin 8) (Fin 8) ℤ := sSimple8 0 * sSimple8 5
private def ci4 : Matrix (Fin 8) (Fin 8) ℤ := sSimple8 6 * sSimple8 7
def c8_inv : Matrix (Fin 8) (Fin 8) ℤ := (ci1 * ci2) * (ci3 * ci4)

def c8_12_inv : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then c8_inv ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if i = j then 1 else 0

def T (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := sBeta j * c8_12
def Tinv (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := c8_12_inv * sBeta j

/-- Simple roots `α_9..α_12` of the tail `A_4` in split coordinates (`α_9 = β_0`,
`α_{9+j} = β_j - β_{j-1} = n_j - n_{j+1}`). -/
def aTail (r : Fin 4) : Fin 12 → ℤ :=
  match r with
  | 0 => beta 0
  | 1 => beta 1 - beta 0
  | 2 => beta 2 - beta 1
  | 3 => beta 3 - beta 2

theorem beta_eq_tail_sum (j : Fin 4) :
    beta j = ∑ r : Fin 4, if r.1 ≤ j.1 then aTail r else 0 := by
  fin_cases j <;> decide +kernel

theorem beta_gram_I_plus_J : ∀ i j : Fin 4,
    pair12 (beta i) (beta j) = if i = j then 2 else 1 := by
  intro i j; fin_cases i <;> fin_cases j <;> decide +kernel

theorem tail_cartan_A4 : ∀ i j : Fin 4,
    pair12 (aTail i) (aTail j) =
      if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> decide +kernel

/-- Integer combination `c_0 α_9 + c_1 α_10 + c_2 α_11 + c_3 α_12` in `E12`. -/
def tailVec (c : Fin 4 → ℤ) : Fin 12 → ℤ :=
  c 0 • aTail 0 + c 1 • aTail 1 + c 2 • aTail 2 + c 3 • aTail 3

private lemma pair12_add_l (a b c : Fin 12 → ℤ) :
    pair12 (a + b) c = pair12 a c + pair12 b c := by
  unfold pair12; simp

private lemma pair12_add_r (a b c : Fin 12 → ℤ) :
    pair12 a (b + c) = pair12 a b + pair12 a c := by
  unfold pair12; simp [Matrix.mulVec_add]

private lemma pair12_smul_l (s : ℤ) (a b : Fin 12 → ℤ) :
    pair12 (s • a) b = s * pair12 a b := by
  simp [pair12, dotProduct, Finset.mul_sum, mul_assoc]

private lemma pair12_smul_r (s : ℤ) (a b : Fin 12 → ℤ) :
    pair12 a (s • b) = s * pair12 a b := by
  simp only [pair12, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem tail_norm_sum_sq (c : Fin 4 → ℤ) :
    pair12 (tailVec c) (tailVec c) =
      c 0 ^ 2 + (c 1 - c 0) ^ 2 + (c 2 - c 1) ^ 2 + (c 3 - c 2) ^ 2 + c 3 ^ 2 := by
  unfold tailVec
  simp only [pair12_add_l, pair12_add_r, pair12_smul_l, pair12_smul_r]
  have h00 : pair12 (aTail 0) (aTail 0) = 2 := by decide
  have h11 : pair12 (aTail 1) (aTail 1) = 2 := by decide
  have h22 : pair12 (aTail 2) (aTail 2) = 2 := by decide
  have h33 : pair12 (aTail 3) (aTail 3) = 2 := by decide
  have h01 : pair12 (aTail 0) (aTail 1) = -1 := by decide
  have h10 : pair12 (aTail 1) (aTail 0) = -1 := by decide
  have h12 : pair12 (aTail 1) (aTail 2) = -1 := by decide
  have h21 : pair12 (aTail 2) (aTail 1) = -1 := by decide
  have h23 : pair12 (aTail 2) (aTail 3) = -1 := by decide
  have h32 : pair12 (aTail 3) (aTail 2) = -1 := by decide
  have h02 : pair12 (aTail 0) (aTail 2) = 0 := by decide
  have h20 : pair12 (aTail 2) (aTail 0) = 0 := by decide
  have h03 : pair12 (aTail 0) (aTail 3) = 0 := by decide
  have h30 : pair12 (aTail 3) (aTail 0) = 0 := by decide
  have h13 : pair12 (aTail 1) (aTail 3) = 0 := by decide
  have h31 : pair12 (aTail 3) (aTail 1) = 0 := by decide
  rw [h00, h11, h22, h33, h01, h10, h12, h21, h23, h32, h02, h20, h03, h30, h13, h31]
  ring

/-- The `20` coefficient tuples `(c_0, c_1, c_2, c_3)` of the `A_4` roots:
`±β_j` (`8` tuples) and `n_i - n_j` (`12` tuples). -/
def tailRootCoeffs : List (ℤ × ℤ × ℤ × ℤ) :=
  [ (1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0), (1, 1, 1, 1),
    (-1, 0, 0, 0), (-1, -1, 0, 0), (-1, -1, -1, 0), (-1, -1, -1, -1),
    (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (0, 1, 1, 0), (0, 0, 1, 1), (0, 1, 1, 1),
    (0, -1, 0, 0), (0, 0, -1, 0), (0, 0, 0, -1), (0, -1, -1, 0), (0, 0, -1, -1), (0, -1, -1, -1) ]

private lemma sq_le_two (x : ℤ) (hx : x ^ 2 ≤ 2) : -1 ≤ x ∧ x ≤ 1 := by
  by_contra h
  rcases (by omega : x ≤ -2 ∨ 2 ≤ x) with h1 | h2
  · have := sq_nonneg (x + 2); linarith
  · have := sq_nonneg (x - 2); linarith

theorem tail_20_roots_iff (c : Fin 4 → ℤ) :
    (tailRootCoeffs.length = 20 ∧ tailRootCoeffs.Nodup) ∧
    (pair12 (tailVec c) (tailVec c) = 2 ↔
      (c 0, c 1, c 2, c 3) ∈ tailRootCoeffs) := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  rw [tail_norm_sum_sq]
  constructor
  · intro h
    have h0 : -1 ≤ c 0 ∧ c 0 ≤ 1 := sq_le_two (c 0) (by nlinarith [sq_nonneg (c 1 - c 0), sq_nonneg (c 2 - c 1), sq_nonneg (c 3 - c 2), sq_nonneg (c 3)])
    have h3 : -1 ≤ c 3 ∧ c 3 ≤ 1 := sq_le_two (c 3) (by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1 - c 0), sq_nonneg (c 2 - c 1), sq_nonneg (c 3 - c 2)])
    have h10 : -1 ≤ c 1 - c 0 ∧ c 1 - c 0 ≤ 1 := sq_le_two (c 1 - c 0) (by nlinarith [sq_nonneg (c 0), sq_nonneg (c 2 - c 1), sq_nonneg (c 3 - c 2), sq_nonneg (c 3)])
    have h21 : -1 ≤ c 2 - c 1 ∧ c 2 - c 1 ≤ 1 := sq_le_two (c 2 - c 1) (by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1 - c 0), sq_nonneg (c 3 - c 2), sq_nonneg (c 3)])
    have h32 : -1 ≤ c 3 - c 2 ∧ c 3 - c 2 ≤ 1 := sq_le_two (c 3 - c 2) (by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1 - c 0), sq_nonneg (c 2 - c 1), sq_nonneg (c 3)])
    have hc1 : -2 ≤ c 1 ∧ c 1 ≤ 2 := by omega
    have hc2 : -2 ≤ c 2 ∧ c 2 ≤ 2 := by omega
    rcases (by omega : c 0 = -1 ∨ c 0 = 0 ∨ c 0 = 1) with hc0 | hc0 | hc0 <;>
    rcases (by omega : c 3 = -1 ∨ c 3 = 0 ∨ c 3 = 1) with hc3 | hc3 | hc3 <;>
    rcases (by omega : c 1 = -2 ∨ c 1 = -1 ∨ c 1 = 0 ∨ c 1 = 1 ∨ c 1 = 2) with h1 | h1 | h1 | h1 | h1 <;>
    rcases (by omega : c 2 = -2 ∨ c 2 = -1 ∨ c 2 = 0 ∨ c 2 = 1 ∨ c 2 = 2) with h2 | h2 | h2 | h2 | h2 <;>
    simp only [hc0, hc3, h1, h2] at h ⊢ <;> norm_num at h <;> decide
  · intro h
    rcases (by simpa [tailRootCoeffs] using h :
      (c 0, c 1, c 2, c 3) = (1, 0, 0, 0) ∨ (c 0, c 1, c 2, c 3) = (1, 1, 0, 0) ∨
      (c 0, c 1, c 2, c 3) = (1, 1, 1, 0) ∨ (c 0, c 1, c 2, c 3) = (1, 1, 1, 1) ∨
      (c 0, c 1, c 2, c 3) = (-1, 0, 0, 0) ∨ (c 0, c 1, c 2, c 3) = (-1, -1, 0, 0) ∨
      (c 0, c 1, c 2, c 3) = (-1, -1, -1, 0) ∨ (c 0, c 1, c 2, c 3) = (-1, -1, -1, -1) ∨
      (c 0, c 1, c 2, c 3) = (0, 1, 0, 0) ∨ (c 0, c 1, c 2, c 3) = (0, 0, 1, 0) ∨
      (c 0, c 1, c 2, c 3) = (0, 0, 0, 1) ∨ (c 0, c 1, c 2, c 3) = (0, 1, 1, 0) ∨
      (c 0, c 1, c 2, c 3) = (0, 0, 1, 1) ∨ (c 0, c 1, c 2, c 3) = (0, 1, 1, 1) ∨
      (c 0, c 1, c 2, c 3) = (0, -1, 0, 0) ∨ (c 0, c 1, c 2, c 3) = (0, 0, -1, 0) ∨
      (c 0, c 1, c 2, c 3) = (0, 0, 0, -1) ∨ (c 0, c 1, c 2, c 3) = (0, -1, -1, 0) ∨
      (c 0, c 1, c 2, c 3) = (0, 0, -1, -1) ∨ (c 0, c 1, c 2, c 3) = (0, -1, -1, -1)) with
      hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;>
    · have h0' := congrArg Prod.fst hc
      have h1' := congrArg (fun x => x.2.1) hc
      have h2' := congrArg (fun x => x.2.2.1) hc
      have h3' := congrArg (fun x => x.2.2.2) hc
      dsimp at h0' h1' h2' h3'
      rw [h0', h1', h2', h3']
      norm_num

theorem tail_20_roots_match :
    (∀ j : Fin 4, tailVec (fun r => if r.1 ≤ j.1 then 1 else 0) = beta j) ∧
    (∀ i j : Fin 4, i ≠ j →
      ∃ c ∈ tailRootCoeffs, tailVec ![c.1, c.2.1, c.2.2.1, c.2.2.2] = nVec i - nVec j) := by
  refine ⟨fun j => by fin_cases j <;> decide +kernel, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;> decide +kernel

theorem T_mul_Tinv : ∀ j : Fin 4, T j * Tinv j = 1 ∧ Tinv j * T j = 1 := by
  intro j; fin_cases j <;> refine ⟨by decide +kernel, by decide +kernel⟩

theorem Ti_Tj_inv_eq_sbeta : ∀ i j : Fin 4, i ≠ j →
    T i * Tinv j = sBeta i * sBeta j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;> decide +kernel

theorem sbeta_pair_order_3 : ∀ i j : Fin 4, i ≠ j →
    (sBeta i * sBeta j) ^ 3 = 1 ∧ (sBeta i * sBeta j) ^ 2 ≠ 1 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    refine ⟨by rw [pow_three]; decide +kernel, by rw [pow_two]; decide +kernel⟩

/-- Five scaled dual objects `5 e_0 = N + 4 θ`, `5 e_{j+1} = 5 e_0 + 5 β_j`. -/
def e5 (k : Fin 5) : Fin 12 → ℤ :=
  match k with
  | 0 => N12 + (4 : ℤ) • theta12
  | ⟨m + 1, hm⟩ => (N12 + (4 : ℤ) • theta12) + (5 : ℤ) • beta ⟨m, by omega⟩

def sBetaPerm (j : Fin 4) : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 ⟨j.1 + 1, by omega⟩

def eSimple (a : Fin 8) : Fin 12 → ℤ :=
  embedE8 (fun i => if i = a then 1 else 0)

def u4 : Fin 12 → ℤ := (3 : ℤ) • theta12 + (2 : ℤ) • N12

theorem sbeta_on_e5 : ∀ (j : Fin 4) (k : Fin 5),
    sBeta j *ᵥ e5 k = e5 (sBetaPerm j k) := by
  intro j k
  fin_cases j <;> fin_cases k <;> decide +kernel

private lemma sbeta_fixes_e06 (j : Fin 4) (a : Fin 7) :
    sBeta j *ᵥ eSimple ⟨a.1, by omega⟩ = eSimple ⟨a.1, by omega⟩ := by
  fin_cases j <;> fin_cases a <;> decide +kernel

private lemma sbeta_fixes_u4 (j : Fin 4) : sBeta j *ᵥ u4 = u4 := by
  fin_cases j <;> decide +kernel

def genMat (p : Fin 4 × Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := sBeta p.1 * sBeta p.2
def genPerm (p : Fin 4 × Fin 4) : Equiv.Perm (Fin 5) := sBetaPerm p.1 * sBetaPerm p.2

def wordMat : List (Fin 4 × Fin 4) → Matrix (Fin 12) (Fin 12) ℤ
  | [] => 1
  | p :: ws => genMat p * wordMat ws

def wordPerm : List (Fin 4 × Fin 4) → Equiv.Perm (Fin 5)
  | [] => 1
  | p :: ws => genPerm p * wordPerm ws

private lemma word_on_e5 (w : List (Fin 4 × Fin 4)) (k : Fin 5) :
    wordMat w *ᵥ e5 k = e5 (wordPerm w k) := by
  induction w with
  | nil => simp [wordMat, wordPerm]
  | cons p ws ih =>
    simp only [wordMat, wordPerm, Equiv.Perm.mul_apply, genMat, genPerm]
    rw [← Matrix.mulVec_mulVec, ih, ← Matrix.mulVec_mulVec, sbeta_on_e5, sbeta_on_e5]

private lemma word_fixes_e06 (w : List (Fin 4 × Fin 4)) (a : Fin 7) :
    wordMat w *ᵥ eSimple ⟨a.1, by omega⟩ = eSimple ⟨a.1, by omega⟩ := by
  induction w with
  | nil => simp [wordMat]
  | cons p ws ih =>
    simp only [wordMat, genMat]
    rw [← Matrix.mulVec_mulVec, ih, ← Matrix.mulVec_mulVec, sbeta_fixes_e06, sbeta_fixes_e06]

private lemma word_fixes_u4 (w : List (Fin 4 × Fin 4)) :
    wordMat w *ᵥ u4 = u4 := by
  induction w with
  | nil => simp [wordMat]
  | cons p ws ih =>
    simp only [wordMat, genMat]
    rw [← Matrix.mulVec_mulVec, ih, ← Matrix.mulVec_mulVec, sbeta_fixes_u4, sbeta_fixes_u4]

private lemma wordPerm_even (w : List (Fin 4 × Fin 4)) :
    wordPerm w ∈ alternatingGroup (Fin 5) := by
  induction w with
  | nil => simp [wordPerm]
  | cons p ws ih =>
    simp only [wordPerm]
    refine Subgroup.mul_mem (alternatingGroup (Fin 5)) ?_ ih
    rw [Equiv.Perm.mem_alternatingGroup]
    simp only [genPerm, map_mul, sBetaPerm]
    have h1 : (0 : Fin 5) ≠ ⟨p.1.1 + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h2 : (0 : Fin 5) ≠ ⟨p.2.1 + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2]
    decide

theorem wordMat_eq_iff_perm (w₁ w₂ : List (Fin 4 × Fin 4)) :
    wordMat w₁ = wordMat w₂ ↔ wordPerm w₁ = wordPerm w₂ := by
  constructor
  · intro hM
    ext k
    have he := congrArg (fun M => M *ᵥ e5 k) hM
    rw [word_on_e5, word_on_e5] at he
    have hinj : ∀ a b : Fin 5, e5 a = e5 b → a = b := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
    exact congrArg Fin.val (hinj _ _ he)
  · intro hσ
    have he5 : ∀ k : Fin 5, wordMat w₁ *ᵥ e5 k = wordMat w₂ *ᵥ e5 k := by
      intro k; rw [word_on_e5, word_on_e5, hσ]
    have hbeta : ∀ j : Fin 4, wordMat w₁ *ᵥ beta j = wordMat w₂ *ᵥ beta j := by
      intro j
      have hsub : (5 : ℤ) • beta j = e5 ⟨j.1 + 1, by omega⟩ - e5 0 := by
        fin_cases j <;> decide
      have h5 : (5 : ℤ) • (wordMat w₁ *ᵥ beta j) = (5 : ℤ) • (wordMat w₂ *ᵥ beta j) := by
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, hsub, Matrix.mulVec_sub, Matrix.mulVec_sub,
          he5 ⟨j.1 + 1, by omega⟩, he5 0]
      ext i
      have hi := congrArg (fun v => v i) h5
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      omega
    have htheta_eq : (5 : ℤ) • theta12 = -(u4 + (2 : ℤ) • (beta 0 + beta 1 + beta 2 + beta 3)) := by
      decide
    have htheta : wordMat w₁ *ᵥ theta12 = wordMat w₂ *ᵥ theta12 := by
      have h5t : (5 : ℤ) • (wordMat w₁ *ᵥ theta12) = (5 : ℤ) • (wordMat w₂ *ᵥ theta12) := by
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, htheta_eq]
        simp only [Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_smul, word_fixes_u4, hbeta]
      ext i
      have hi := congrArg (fun v => v i) h5t
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      omega
    have hn : ∀ j : Fin 4, wordMat w₁ *ᵥ nVec j = wordMat w₂ *ᵥ nVec j := by
      intro j
      have hnj : nVec j = -beta j - theta12 := by fin_cases j <;> decide
      rw [hnj]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_neg, hbeta, htheta]
    have he7_eq : (2 : ℤ) • eSimple 7 = theta12 - ((2 : ℤ) • eSimple 0 + (3 : ℤ) • eSimple 1 +
        (4 : ℤ) • eSimple 2 + (6 : ℤ) • eSimple 3 + (5 : ℤ) • eSimple 4 +
        (4 : ℤ) • eSimple 5 + (3 : ℤ) • eSimple 6) := by
      decide
    have hw_e : ∀ (w : List (Fin 4 × Fin 4)) (a : Fin 7),
        wordMat w *ᵥ eSimple ⟨a.1, by omega⟩ = eSimple ⟨a.1, by omega⟩ := word_fixes_e06
    have he7 : wordMat w₁ *ᵥ eSimple 7 = wordMat w₂ *ᵥ eSimple 7 := by
      have h2 : (2 : ℤ) • (wordMat w₁ *ᵥ eSimple 7) = (2 : ℤ) • (wordMat w₂ *ᵥ eSimple 7) := by
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, he7_eq]
        simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, htheta]
        have f01 := hw_e w₁ 0; have f02 := hw_e w₂ 0
        have f11 := hw_e w₁ 1; have f12 := hw_e w₂ 1
        have f21 := hw_e w₁ 2; have f22 := hw_e w₂ 2
        have f31 := hw_e w₁ 3; have f32 := hw_e w₂ 3
        have f41 := hw_e w₁ 4; have f42 := hw_e w₂ 4
        have f51 := hw_e w₁ 5; have f52 := hw_e w₂ 5
        have f61 := hw_e w₁ 6; have f62 := hw_e w₂ 6
        dsimp at f01 f02 f11 f12 f21 f22 f31 f32 f41 f42 f51 f52 f61 f62
        rw [f01, f02, f11, f12, f21, f22, f31, f32, f41, f42, f51, f52, f61, f62]
      ext i
      have hi := congrArg (fun v => v i) h2
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      omega
    have hbasis : ∀ b_idx : Fin 12,
        wordMat w₁ *ᵥ (fun i => if i = b_idx then 1 else 0) =
        wordMat w₂ *ᵥ (fun i => if i = b_idx then 1 else 0) := by
      intro b_idx
      fin_cases b_idx
      · exact word_fixes_e06 w₁ 0 |>.trans (word_fixes_e06 w₂ 0).symm
      · exact word_fixes_e06 w₁ 1 |>.trans (word_fixes_e06 w₂ 1).symm
      · exact word_fixes_e06 w₁ 2 |>.trans (word_fixes_e06 w₂ 2).symm
      · exact word_fixes_e06 w₁ 3 |>.trans (word_fixes_e06 w₂ 3).symm
      · exact word_fixes_e06 w₁ 4 |>.trans (word_fixes_e06 w₂ 4).symm
      · exact word_fixes_e06 w₁ 5 |>.trans (word_fixes_e06 w₂ 5).symm
      · exact word_fixes_e06 w₁ 6 |>.trans (word_fixes_e06 w₂ 6).symm
      · exact he7
      · exact hn 0
      · exact hn 1
      · exact hn 2
      · exact hn 3
    ext i j
    have hij := congrArg (fun v => v i) (hbasis j)
    simpa [Matrix.mulVec, dotProduct] using hij

def a5Words : List (List (Fin 4 × Fin 4)) :=
  [ [], [(1, 3), (1, 2), (1, 2)], [(2, 3), (1, 2)], [(1, 3), (2, 3), (0, 1)],
    [(0, 2), (0, 1), (0, 1)], [(0, 3), (0, 1), (0, 1)], [(1, 2), (0, 1)],
    [(0, 3), (0, 2), (0, 2)], [(1, 3), (0, 2), (0, 1)], [(1, 3), (0, 1)],
    [(2, 3), (0, 2)], [(1, 2), (0, 3), (0, 1)], [(0, 3), (2, 3)], [(0, 2), (1, 2)],
    [(0, 3), (1, 3)], [(0, 1), (0, 1)], [(2, 3), (2, 3), (0, 1), (0, 1)],
    [(2, 3), (0, 1), (0, 1)], [(1, 3), (0, 2), (0, 2)], [(0, 2), (0, 2)],
    [(0, 3), (1, 2), (0, 3)], [(0, 1), (2, 3), (0, 1)], [(0, 3), (0, 3)],
    [(0, 2), (1, 3), (0, 2)], [(0, 1)], [(0, 3), (1, 2), (1, 2)],
    [(2, 3), (0, 2), (0, 1)], [(1, 3), (2, 3)], [(1, 2), (1, 2)], [(1, 3), (1, 3)],
    [(0, 2), (0, 1)], [(2, 3), (2, 3), (0, 1)], [(0, 3), (0, 2), (0, 1)],
    [(0, 3), (0, 1)], [(2, 3), (0, 1)], [(0, 2), (0, 3), (0, 1)],
    [(1, 3), (0, 1), (0, 2)], [(0, 2)], [(0, 3), (1, 2)], [(1, 2)],
    [(2, 3), (2, 3)], [(1, 3), (1, 2)], [(0, 3), (0, 1), (0, 2)], [(0, 1), (0, 2)],
    [(1, 3), (1, 3), (0, 2)], [(1, 3), (0, 2)], [(1, 2), (1, 3), (0, 1)],
    [(0, 3), (0, 2)], [(0, 1), (2, 3)], [(0, 3)], [(0, 2), (1, 3)], [(1, 3)],
    [(2, 3)], [(1, 2), (1, 3)], [(1, 3), (2, 3), (0, 2)], [(0, 1), (0, 3)],
    [(1, 2), (1, 2), (0, 3)], [(1, 2), (0, 3)], [(1, 3), (1, 2), (0, 1)], [(0, 2), (0, 3)] ]

theorem A5_order_60 :
    a5Words.length = 60 ∧
    (∀ w ∈ a5Words, ∀ p ∈ w, p.1 < p.2) ∧
    (a5Words.map wordPerm).Nodup ∧
    (∀ w : List (Fin 4 × Fin 4), ∃ w₀ ∈ a5Words, wordMat w = wordMat w₀) ∧
    (∀ w₁ ∈ a5Words, ∀ w₂ ∈ a5Words, wordMat w₁ = wordMat w₂ → w₁ = w₂) := by
  have hlen : a5Words.length = 60 := by decide
  have hlt : (a5Words.all fun w => w.all fun p => decide (p.1 < p.2)) = true := by decide
  have hnodup : (a5Words.map wordPerm).Nodup := by decide +kernel
  have hcard : (a5Words.map fun w =>
      (⟨wordPerm w, wordPerm_even w⟩ : alternatingGroup (Fin 5))).toFinset.card =
      Fintype.card (alternatingGroup (Fin 5)) := by
    decide +kernel
  have huniv : (a5Words.map fun w =>
      (⟨wordPerm w, wordPerm_even w⟩ : alternatingGroup (Fin 5))).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  refine ⟨hlen, ?_, hnodup, ?_, ?_⟩
  · intro w hw p hp
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hlt w hw) p hp)
  · intro w
    have hmem : (⟨wordPerm w, wordPerm_even w⟩ : alternatingGroup (Fin 5)) ∈
        (a5Words.map fun w' => (⟨wordPerm w', wordPerm_even w'⟩ : alternatingGroup (Fin 5))).toFinset :=
      huniv ▸ Finset.mem_univ _
    rw [List.mem_toFinset, List.mem_map] at hmem
    rcases hmem with ⟨w₀, hw₀, hperm⟩
    have hpeq : wordPerm w₀ = wordPerm w := congrArg Subtype.val hperm
    exact ⟨w₀, hw₀, (wordMat_eq_iff_perm w w₀).mpr hpeq.symm⟩
  · intro w₁ hw₁ w₂ hw₂ hMeq
    have hpeq := (wordMat_eq_iff_perm w₁ w₂).mp hMeq
    have hinj : ∀ a ∈ a5Words, ∀ b ∈ a5Words, wordPerm a = wordPerm b → a = b := by
      decide +kernel
    exact hinj w₁ hw₁ w₂ hw₂ hpeq

private def P5_12 : Matrix (Fin 12) (Fin 12) ℤ := sBeta 0 * sBeta 1
private def P5_34 : Matrix (Fin 12) (Fin 12) ℤ := sBeta 2 * sBeta 3
def P5 : Matrix (Fin 12) (Fin 12) ℤ := P5_12 * P5_34

private def P5_2 : Matrix (Fin 12) (Fin 12) ℤ := P5 * P5
private def P5_4 : Matrix (Fin 12) (Fin 12) ℤ := P5_2 * P5_2

theorem prod_four_beta_order_5 :
    P5 = sBeta 0 * sBeta 1 * sBeta 2 * sBeta 3 ∧
    P5 ^ 5 = 1 ∧ P5 ≠ 1 := by
  refine ⟨by simp only [P5, P5_12, P5_34, Matrix.mul_assoc], ?_, ?_⟩
  · have h5 : P5 ^ 5 = P5_4 * P5 := by
      rw [show (5 : ℕ) = 4 + 1 from rfl, pow_add, pow_one,
        show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]; rfl
    rw [h5]
    decide +kernel
  · decide +kernel

theorem prod_four_beta_fixes_126 :
    (∀ α ∈ rl, P5 *ᵥ embedE8 α = embedE8 α ↔ pair α theta = 0) ∧
    (rl.countP fun α => decide (P5 *ᵥ embedE8 α = embedE8 α)) = 126 := by
  have hall : (rl.all fun α =>
      decide (P5 *ᵥ embedE8 α = embedE8 α ↔ pair α theta = 0)) = true := by
    decide +kernel
  refine ⟨fun α hα => of_decide_eq_true (List.all_eq_true.mp hall α hα), by decide +kernel⟩

#print axioms beta_eq_tail_sum
#print axioms beta_gram_I_plus_J
#print axioms tail_cartan_A4
#print axioms tail_norm_sum_sq
#print axioms tail_20_roots_iff
#print axioms tail_20_roots_match
#print axioms T_mul_Tinv
#print axioms Ti_Tj_inv_eq_sbeta
#print axioms sbeta_pair_order_3
#print axioms sbeta_on_e5
#print axioms wordMat_eq_iff_perm
#print axioms A5_order_60
#print axioms prod_four_beta_order_5
#print axioms prod_four_beta_fixes_126

end Physics.SpaceTime.TheTailOfTheFourTicks
