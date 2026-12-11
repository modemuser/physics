import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.HubLessTurn

/-!
# Eight ticks with the closing root

**Records:** CRY-1121
**Shows:**
- `Tp_isometry`: for all `j : Fin 8`, `(Tp j)ᵀ * G16 * Tp j = G16`.
- `Tp_on_roots_and_hist`: for all `alpha ∈ rl` and `j : Fin 8`, `Tp j *ᵥ (alpha, 0) = (W *ᵥ alpha, -(pair alpha gamma) • e_j)`, and `count (-2, -1, 0, 1, 2)` of `-pair alpha gamma` over `rl` is `(1, 56, 126, 56, 1)`.
- `Tp_ratio_eq_shears`: `∀ i j : Fin 8, Tp j = reflU gamma j * reflU gamma i * Tp i ∧ reflU gamma i * reflU gamma i = 1`.
- `phi_gamma_equivariant`: `E7_gamma` (`126` roots) has `E7` Cartan matrix, `phi2` preserves pairings `4 * pair_E8 = pair_L8s` on `7 × 7` and `126 × 126`, maps `E7_gamma` bijectively onto `E7_S` (`56 + 70`), and satisfies `phi2 (W *ᵥ alpha) = applySigma (phi2 alpha)` on all `126` roots.
- `reading B conjugate`: `diag(gMat, I_8) * Tp j = TpB j * diag(gMat, I_8)` for all `j : Fin 8`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `TickIsThreeClocks.W`, `HubLessTurn.H`.
- Transcribed `eightE` (from `earlier stage/TheTicksEightObjects`), `e7GammaRoots`, `e7Simple`, `e7Coeffs`, and `wordG` from `computation script`.
- That `T'_j` is the `E16` analogue of earlier stage's four ticks (these use `gamma` where earlier stage used `theta`; that `-n_j - gamma` closes an affine diagram is not shown).
- Outward reflection order only (`W`); `H` is earlier stage/10's fixed hub-less turn.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.EightTicksWithTheClosingRoot

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W)
open Physics.Tick.HubLessTurn (H)

set_option maxHeartbeats 4000000

def gamma : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -1, -1]
def eightE : Fin 8 → Fin 8 → ℤ :=
  ![![6, 12, 16, 22, 20, 12, 6, 2],
    ![-2, -4, -8, -10, -12, -12, -10, -6],
    ![-2, -4, 0, -2, -4, -4, -2, 2],
    ![-2, 4, 0, 6, 4, 4, 6, 2],
    ![6, 4, 8, 14, 12, 12, 6, 2],
    ![6, 4, 8, 6, 4, 4, 6, 2],
    ![-10, -12, -16, -26, -20, -12, -10, -6],
    ![-2, -4, -8, -10, -4, -4, -2, 2]]
def sGamma : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - gamma i * (E8 *ᵥ gamma) j

-- 16x16 split basis: Fin 8 ⊕ Fin 8 represented on Fin 16 (0..7 = E8, 8..15 = L8)
def G16 : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j =>
    if h1 : i.1 < 8 then
      if h2 : j.1 < 8 then E8 ⟨i.1, h1⟩ ⟨j.1, h2⟩ else 0
    else
      if _h2 : j.1 < 8 then 0 else (if i.1 = j.1 then 0 else -1)

-- Shear/reflection S(r, e_j) on (x, y) in E8 (+) L8: reflection in root u_j = (r, e_j) (<u_j, u_j> = 2)
def reflU (r : Fin 8 → ℤ) (j : Fin 8) : Matrix (Fin 16) (Fin 16) ℤ :=
  let u : Fin 16 → ℤ := fun k => if hk : k.1 < 8 then r ⟨k.1, hk⟩ else (if k.1 - 8 = j.1 then 1 else 0)
  let gu := G16 *ᵥ u
  Matrix.of fun a b => (if a = b then 1 else 0) - u a * gu b

def diagStep (r : Fin 8 → ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 16) (Fin 16) ℤ :=
  let sr : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => (if i = j then 1 else 0) - r i * (E8 *ᵥ r) j
  let A := sr * M
  Matrix.of fun a b =>
    if ha : a.1 < 8 then (if hb : b.1 < 8 then A ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0)
    else (if b.1 < 8 then 0 else if a = b then 1 else 0)

def Tp (j : Fin 8) : Matrix (Fin 16) (Fin 16) ℤ := reflU gamma j * diagStep gamma W
def reflSimple (k : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then E8 k j else 0)
def wordMat : List (Fin 8) → Matrix (Fin 8) (Fin 8) ℤ
  | [] => 1 | k :: ks => reflSimple k * wordMat ks
def wordG : List (Fin 8) := [3, 4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7, 4, 3, 2, 1, 3, 4, 5, 6, 2, 3, 4, 5, 3, 4, 3, 0, 2, 1, 0]
def gMat : Matrix (Fin 8) (Fin 8) ℤ := wordMat wordG
def diagG : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun a b =>
    if ha : a.1 < 8 then (if hb : b.1 < 8 then gMat ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0)
    else (if b.1 < 8 then 0 else if a = b then 1 else 0)
def gamB : Fin 8 → ℤ := gMat *ᵥ gamma
def TpB (j : Fin 8) : Matrix (Fin 16) (Fin 16) ℤ := reflU gamB j * diagStep gamB H

theorem Tp_isometry (j : Fin 8) : (Tp j)ᵀ * G16 * Tp j = G16 := by
  fin_cases j <;> decide +kernel

def embedRoot (r : Fin 8 → ℤ) : Fin 16 → ℤ := fun k => if hk : k.1 < 8 then r ⟨k.1, hk⟩ else 0
def embedGain (r : Fin 8 → ℤ) (j : Fin 8) : Fin 16 → ℤ :=
  let wr := W *ᵥ r
  let g := -pair r gamma
  fun k => if hk : k.1 < 8 then wr ⟨k.1, hk⟩ else (if k.1 - 8 = j.1 then g else 0)

private def stdE8 (k : Fin 8) : Fin 8 → ℤ := fun i => if i = k then 1 else 0

private lemma vec_eq_sum_stdE8 (r : Fin 8 → ℤ) : r = ∑ k : Fin 8, r k • stdE8 k := by
  ext i; simp [stdE8]

private lemma embedRoot_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin 8 → ℤ)) :
    embedRoot (∑ k ∈ s, f k) = ∑ k ∈ s, embedRoot (f k) := by
  ext a; simp only [embedRoot, Finset.sum_apply]; split_ifs <;> simp

private lemma embedRoot_smul (c : ℤ) (r : Fin 8 → ℤ) :
    embedRoot (c • r) = c • embedRoot r := by
  ext a; simp only [embedRoot, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma pair_sum_left {ι : Type*} (s : Finset ι) (f : ι → (Fin 8 → ℤ)) (v : Fin 8 → ℤ) :
    pair (∑ k ∈ s, f k) v = ∑ k ∈ s, pair (f k) v := by
  simp only [pair, dotProduct, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma pair_smul_left (c : ℤ) (u v : Fin 8 → ℤ) :
    pair (c • u) v = c * pair u v := by
  simp only [pair, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma embedGain_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin 8 → ℤ)) (j : Fin 8) :
    embedGain (∑ k ∈ s, f k) j = ∑ k ∈ s, embedGain (f k) j := by
  ext a
  simp only [embedGain, Finset.sum_apply]
  have hw : W *ᵥ (∑ k ∈ s, f k) = ∑ k ∈ s, W *ᵥ (f k) := by
    ext i; simp only [mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  have hp : -pair (∑ k ∈ s, f k) gamma = ∑ k ∈ s, -pair (f k) gamma := by
    rw [pair_sum_left, Finset.sum_neg_distrib]
  split_ifs with ha hj
  · rw [hw, Finset.sum_apply]
  · rw [hp]
  · simp

private lemma embedGain_smul (c : ℤ) (r : Fin 8 → ℤ) (j : Fin 8) :
    embedGain (c • r) j = c • embedGain r j := by
  ext a
  simp only [embedGain, Pi.smul_apply, smul_eq_mul]
  have hw : W *ᵥ (c • r) = c • (W *ᵥ r) := Matrix.mulVec_smul W c r
  have hp : -pair (c • r) gamma = c * (-pair r gamma) := by rw [pair_smul_left]; ring
  split_ifs with ha hj
  · rw [hw, Pi.smul_apply, smul_eq_mul]
  · rw [hp]
  · simp

private lemma Tp_basis (j k : Fin 8) : Tp j *ᵥ embedRoot (stdE8 k) = embedGain (stdE8 k) j := by
  fin_cases j <;> fin_cases k <;> decide +kernel

private lemma Tp_mul_embedRoot_all (j : Fin 8) (r : Fin 8 → ℤ) :
    Tp j *ᵥ embedRoot r = embedGain r j := by
  conv_lhs => rw [vec_eq_sum_stdE8 r]
  rw [embedRoot_sum, Matrix.mulVec_sum]
  have h1 : ∀ k ∈ Finset.univ, Tp j *ᵥ embedRoot (r k • stdE8 k) = embedGain (r k • stdE8 k) j := by
    intro k _
    rw [embedRoot_smul, embedGain_smul, Matrix.mulVec_smul, Tp_basis j k]
  rw [Finset.sum_congr rfl h1, ← embedGain_sum, ← vec_eq_sum_stdE8]

theorem Tp_on_roots_and_hist :
    (∀ j : Fin 8, ∀ r ∈ rl, Tp j *ᵥ embedRoot r = embedGain r j) ∧
    (rl.countP (fun r => -pair r gamma == -2) = 1) ∧
    (rl.countP (fun r => -pair r gamma == -1) = 56) ∧
    (rl.countP (fun r => -pair r gamma == 0) = 126) ∧
    (rl.countP (fun r => -pair r gamma == 1) = 56) ∧
    (rl.countP (fun r => -pair r gamma == 2) = 1) := by
  refine ⟨fun j r _ => Tp_mul_embedRoot_all j r, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma reflU_sq (i : Fin 8) : reflU gamma i * reflU gamma i = 1 := by
  fin_cases i <;> decide +kernel

theorem Tp_ratio_eq_shears (i j : Fin 8) :
    Tp j = reflU gamma j * reflU gamma i * Tp i ∧ reflU gamma i * reflU gamma i = 1 := by
  refine ⟨?_, reflU_sq i⟩
  rw [Tp, Tp, ← Matrix.mul_assoc, Matrix.mul_assoc (reflU gamma j), reflU_sq i, Matrix.mul_one]

def e7GammaRoots : List (Fin 8 → ℤ) := [
  ![-1, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 0, 0],
  ![-1, 0, -1, -1, 0, 0, 0, 0],
  ![0, 0, -1, -1, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 1, 1, 0, 0, 0, 0],
  ![1, 0, 1, 1, 0, 0, 0, 0],
  ![-1, -1, -2, -2, -1, 0, 0, 0],
  ![-1, -1, -1, -2, -1, 0, 0, 0],
  ![-1, -1, -1, -1, -1, 0, 0, 0],
  ![0, -1, -1, -2, -1, 0, 0, 0],
  ![0, -1, -1, -1, -1, 0, 0, 0],
  ![0, -1, 0, -1, -1, 0, 0, 0],
  ![0, 1, 0, 1, 1, 0, 0, 0],
  ![0, 1, 1, 1, 1, 0, 0, 0],
  ![0, 1, 1, 2, 1, 0, 0, 0],
  ![1, 1, 1, 1, 1, 0, 0, 0],
  ![1, 1, 1, 2, 1, 0, 0, 0],
  ![1, 1, 2, 2, 1, 0, 0, 0],
  ![-1, -1, -2, -3, -2, -1, 0, 0],
  ![-1, -1, -2, -2, -2, -1, 0, 0],
  ![-1, -1, -1, -2, -2, -1, 0, 0],
  ![-1, 0, -1, -1, -1, -1, 0, 0],
  ![0, -1, -1, -2, -2, -1, 0, 0],
  ![0, 0, -1, -1, -1, -1, 0, 0],
  ![0, 0, 0, -1, -1, -1, 0, 0],
  ![0, 0, 0, 0, -1, -1, 0, 0],
  ![0, 0, 0, 0, 1, 1, 0, 0],
  ![0, 0, 0, 1, 1, 1, 0, 0],
  ![0, 0, 1, 1, 1, 1, 0, 0],
  ![0, 1, 1, 2, 2, 1, 0, 0],
  ![1, 0, 1, 1, 1, 1, 0, 0],
  ![1, 1, 1, 2, 2, 1, 0, 0],
  ![1, 1, 2, 2, 2, 1, 0, 0],
  ![1, 1, 2, 3, 2, 1, 0, 0],
  ![-2, -2, -3, -4, -3, -2, -1, 0],
  ![-1, -2, -3, -4, -3, -2, -1, 0],
  ![-1, -2, -2, -4, -3, -2, -1, 0],
  ![-1, -2, -2, -3, -3, -2, -1, 0],
  ![-1, -2, -2, -3, -2, -1, -1, 0],
  ![-1, -1, -2, -3, -2, -2, -1, 0],
  ![-1, -1, -2, -2, -2, -2, -1, 0],
  ![-1, -1, -2, -2, -1, -1, -1, 0],
  ![-1, -1, -1, -2, -2, -2, -1, 0],
  ![-1, -1, -1, -2, -1, -1, -1, 0],
  ![-1, -1, -1, -1, -1, -1, -1, 0],
  ![0, -1, -1, -2, -2, -2, -1, 0],
  ![0, -1, -1, -2, -1, -1, -1, 0],
  ![0, -1, -1, -1, -1, -1, -1, 0],
  ![0, -1, 0, -1, -1, -1, -1, 0],
  ![0, 0, 0, 0, 0, -1, -1, 0],
  ![0, 0, 0, 0, 0, 1, 1, 0],
  ![0, 1, 0, 1, 1, 1, 1, 0],
  ![0, 1, 1, 1, 1, 1, 1, 0],
  ![0, 1, 1, 2, 1, 1, 1, 0],
  ![0, 1, 1, 2, 2, 2, 1, 0],
  ![1, 1, 1, 1, 1, 1, 1, 0],
  ![1, 1, 1, 2, 1, 1, 1, 0],
  ![1, 1, 1, 2, 2, 2, 1, 0],
  ![1, 1, 2, 2, 1, 1, 1, 0],
  ![1, 1, 2, 2, 2, 2, 1, 0],
  ![1, 1, 2, 3, 2, 2, 1, 0],
  ![1, 2, 2, 3, 2, 1, 1, 0],
  ![1, 2, 2, 3, 3, 2, 1, 0],
  ![1, 2, 2, 4, 3, 2, 1, 0],
  ![1, 2, 3, 4, 3, 2, 1, 0],
  ![2, 2, 3, 4, 3, 2, 1, 0],
  ![-2, -3, -4, -6, -5, -4, -3, -1],
  ![-2, -3, -4, -6, -5, -3, -2, -1],
  ![-2, -2, -4, -5, -4, -3, -2, -1],
  ![-2, -2, -3, -5, -4, -3, -2, -1],
  ![-2, -2, -3, -4, -4, -3, -2, -1],
  ![-2, -2, -3, -4, -3, -2, -2, -1],
  ![-1, -2, -3, -5, -4, -3, -2, -1],
  ![-1, -2, -3, -4, -4, -3, -2, -1],
  ![-1, -2, -3, -4, -3, -2, -2, -1],
  ![-1, -2, -2, -4, -4, -3, -2, -1],
  ![-1, -2, -2, -4, -3, -2, -2, -1],
  ![-1, -2, -2, -3, -3, -2, -2, -1],
  ![-1, -1, -2, -3, -3, -3, -2, -1],
  ![-1, -1, -2, -3, -3, -2, -1, -1],
  ![-1, -1, -2, -3, -2, -2, -2, -1],
  ![-1, -1, -2, -3, -2, -1, -1, -1],
  ![-1, -1, -2, -2, -2, -2, -2, -1],
  ![-1, -1, -2, -2, -2, -1, -1, -1],
  ![-1, -1, -1, -2, -2, -2, -2, -1],
  ![-1, -1, -1, -2, -2, -1, -1, -1],
  ![-1, 0, -1, -1, -1, -1, -1, -1],
  ![0, -1, -1, -2, -2, -2, -2, -1],
  ![0, -1, -1, -2, -2, -1, -1, -1],
  ![0, 0, -1, -1, -1, -1, -1, -1],
  ![0, 0, 0, -1, -1, -1, -1, -1],
  ![0, 0, 0, 0, -1, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, -1, -1],
  ![0, 0, 0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 1, 1, 1, 1],
  ![0, 0, 0, 1, 1, 1, 1, 1],
  ![0, 0, 1, 1, 1, 1, 1, 1],
  ![0, 1, 1, 2, 2, 1, 1, 1],
  ![0, 1, 1, 2, 2, 2, 2, 1],
  ![1, 0, 1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 2, 2, 1, 1, 1],
  ![1, 1, 1, 2, 2, 2, 2, 1],
  ![1, 1, 2, 2, 2, 1, 1, 1],
  ![1, 1, 2, 2, 2, 2, 2, 1],
  ![1, 1, 2, 3, 2, 1, 1, 1],
  ![1, 1, 2, 3, 2, 2, 2, 1],
  ![1, 1, 2, 3, 3, 2, 1, 1],
  ![1, 1, 2, 3, 3, 3, 2, 1],
  ![1, 2, 2, 3, 3, 2, 2, 1],
  ![1, 2, 2, 4, 3, 2, 2, 1],
  ![1, 2, 2, 4, 4, 3, 2, 1],
  ![1, 2, 3, 4, 3, 2, 2, 1],
  ![1, 2, 3, 4, 4, 3, 2, 1],
  ![1, 2, 3, 5, 4, 3, 2, 1],
  ![2, 2, 3, 4, 3, 2, 2, 1],
  ![2, 2, 3, 4, 4, 3, 2, 1],
  ![2, 2, 3, 5, 4, 3, 2, 1],
  ![2, 2, 4, 5, 4, 3, 2, 1],
  ![2, 3, 4, 6, 5, 3, 2, 1],
  ![2, 3, 4, 6, 5, 4, 3, 1]
]
def e7Simple : Fin 7 → (Fin 8 → ℤ) :=
  ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 1, 0, 1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1]]
def e7Coeffs : List (Fin 7 → ℤ) := [
  ![-1, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0],
  ![-1, -1, 0, 0, 0, 0, 0],
  ![0, -1, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0],
  ![1, 1, 0, 0, 0, 0, 0],
  ![-1, -1, -1, 0, 0, 0, 0],
  ![0, -1, -1, 0, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0],
  ![0, 1, 1, 0, 0, 0, 0],
  ![1, 1, 1, 0, 0, 0, 0],
  ![-1, -2, -1, -1, 0, 0, 0],
  ![-1, -1, -1, -1, 0, 0, 0],
  ![-1, -1, 0, -1, 0, 0, 0],
  ![0, -1, -1, -1, 0, 0, 0],
  ![0, -1, 0, -1, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0],
  ![0, 1, 1, 1, 0, 0, 0],
  ![1, 1, 0, 1, 0, 0, 0],
  ![1, 1, 1, 1, 0, 0, 0],
  ![1, 2, 1, 1, 0, 0, 0],
  ![-1, -2, -2, -1, -1, 0, 0],
  ![-1, -2, -1, -1, -1, 0, 0],
  ![-1, -1, -1, -1, -1, 0, 0],
  ![-1, -1, -1, 0, -1, 0, 0],
  ![0, -1, -1, -1, -1, 0, 0],
  ![0, -1, -1, 0, -1, 0, 0],
  ![0, 0, -1, 0, -1, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 1, 0, 1, 0, 0],
  ![0, 1, 1, 0, 1, 0, 0],
  ![0, 1, 1, 1, 1, 0, 0],
  ![1, 1, 1, 0, 1, 0, 0],
  ![1, 1, 1, 1, 1, 0, 0],
  ![1, 2, 1, 1, 1, 0, 0],
  ![1, 2, 2, 1, 1, 0, 0],
  ![-2, -3, -2, -2, -1, -1, 0],
  ![-1, -3, -2, -2, -1, -1, 0],
  ![-1, -2, -2, -2, -1, -1, 0],
  ![-1, -2, -1, -2, -1, -1, 0],
  ![-1, -2, -1, -2, 0, -1, 0],
  ![-1, -2, -2, -1, -1, -1, 0],
  ![-1, -2, -1, -1, -1, -1, 0],
  ![-1, -2, -1, -1, 0, -1, 0],
  ![-1, -1, -1, -1, -1, -1, 0],
  ![-1, -1, -1, -1, 0, -1, 0],
  ![-1, -1, 0, -1, 0, -1, 0],
  ![0, -1, -1, -1, -1, -1, 0],
  ![0, -1, -1, -1, 0, -1, 0],
  ![0, -1, 0, -1, 0, -1, 0],
  ![0, 0, 0, -1, 0, -1, 0],
  ![0, 0, 0, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 1, 0, 1, 0],
  ![0, 1, 0, 1, 0, 1, 0],
  ![0, 1, 1, 1, 0, 1, 0],
  ![0, 1, 1, 1, 1, 1, 0],
  ![1, 1, 0, 1, 0, 1, 0],
  ![1, 1, 1, 1, 0, 1, 0],
  ![1, 1, 1, 1, 1, 1, 0],
  ![1, 2, 1, 1, 0, 1, 0],
  ![1, 2, 1, 1, 1, 1, 0],
  ![1, 2, 2, 1, 1, 1, 0],
  ![1, 2, 1, 2, 0, 1, 0],
  ![1, 2, 1, 2, 1, 1, 0],
  ![1, 2, 2, 2, 1, 1, 0],
  ![1, 3, 2, 2, 1, 1, 0],
  ![2, 3, 2, 2, 1, 1, 0],
  ![-2, -4, -3, -3, -2, -2, -1],
  ![-2, -4, -3, -3, -2, -1, -1],
  ![-2, -4, -3, -2, -2, -1, -1],
  ![-2, -3, -3, -2, -2, -1, -1],
  ![-2, -3, -2, -2, -2, -1, -1],
  ![-2, -3, -2, -2, -1, -1, -1],
  ![-1, -3, -3, -2, -2, -1, -1],
  ![-1, -3, -2, -2, -2, -1, -1],
  ![-1, -3, -2, -2, -1, -1, -1],
  ![-1, -2, -2, -2, -2, -1, -1],
  ![-1, -2, -2, -2, -1, -1, -1],
  ![-1, -2, -1, -2, -1, -1, -1],
  ![-1, -2, -2, -1, -2, -1, -1],
  ![-1, -2, -2, -1, -2, 0, -1],
  ![-1, -2, -2, -1, -1, -1, -1],
  ![-1, -2, -2, -1, -1, 0, -1],
  ![-1, -2, -1, -1, -1, -1, -1],
  ![-1, -2, -1, -1, -1, 0, -1],
  ![-1, -1, -1, -1, -1, -1, -1],
  ![-1, -1, -1, -1, -1, 0, -1],
  ![-1, -1, -1, 0, -1, 0, -1],
  ![0, -1, -1, -1, -1, -1, -1],
  ![0, -1, -1, -1, -1, 0, -1],
  ![0, -1, -1, 0, -1, 0, -1],
  ![0, 0, -1, 0, -1, 0, -1],
  ![0, 0, 0, 0, -1, 0, -1],
  ![0, 0, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 1, 0, 1],
  ![0, 0, 1, 0, 1, 0, 1],
  ![0, 1, 1, 0, 1, 0, 1],
  ![0, 1, 1, 1, 1, 0, 1],
  ![0, 1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 0, 1, 0, 1],
  ![1, 1, 1, 1, 1, 0, 1],
  ![1, 1, 1, 1, 1, 1, 1],
  ![1, 2, 1, 1, 1, 0, 1],
  ![1, 2, 1, 1, 1, 1, 1],
  ![1, 2, 2, 1, 1, 0, 1],
  ![1, 2, 2, 1, 1, 1, 1],
  ![1, 2, 2, 1, 2, 0, 1],
  ![1, 2, 2, 1, 2, 1, 1],
  ![1, 2, 1, 2, 1, 1, 1],
  ![1, 2, 2, 2, 1, 1, 1],
  ![1, 2, 2, 2, 2, 1, 1],
  ![1, 3, 2, 2, 1, 1, 1],
  ![1, 3, 2, 2, 2, 1, 1],
  ![1, 3, 3, 2, 2, 1, 1],
  ![2, 3, 2, 2, 1, 1, 1],
  ![2, 3, 2, 2, 2, 1, 1],
  ![2, 3, 3, 2, 2, 1, 1],
  ![2, 4, 3, 2, 2, 1, 1],
  ![2, 4, 3, 3, 2, 1, 1],
  ![2, 4, 3, 3, 2, 2, 1]
]
def e7SCartan : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![2, -1, 0, 0, 0, 0, 0], ![-1, 2, -1, -1, 0, 0, 0], ![0, -1, 2, 0, -1, 0, 0],
    ![0, -1, 0, 2, 0, -1, 0], ![0, 0, -1, 0, 2, 0, -1], ![0, 0, 0, -1, 0, 2, 0], ![0, 0, 0, 0, -1, 0, 2]]

def e7SList : List (Fin 8 → ℤ) := [
  ![2, -2, 0, 0, 0, 0, 0, 0],
  ![2, 0, -2, 0, 0, 0, 0, 0],
  ![2, 0, 0, -2, 0, 0, 0, 0],
  ![2, 0, 0, 0, -2, 0, 0, 0],
  ![2, 0, 0, 0, 0, -2, 0, 0],
  ![2, 0, 0, 0, 0, 0, -2, 0],
  ![2, 0, 0, 0, 0, 0, 0, -2],
  ![-2, 2, 0, 0, 0, 0, 0, 0],
  ![0, 2, -2, 0, 0, 0, 0, 0],
  ![0, 2, 0, -2, 0, 0, 0, 0],
  ![0, 2, 0, 0, -2, 0, 0, 0],
  ![0, 2, 0, 0, 0, -2, 0, 0],
  ![0, 2, 0, 0, 0, 0, -2, 0],
  ![0, 2, 0, 0, 0, 0, 0, -2],
  ![-2, 0, 2, 0, 0, 0, 0, 0],
  ![0, -2, 2, 0, 0, 0, 0, 0],
  ![0, 0, 2, -2, 0, 0, 0, 0],
  ![0, 0, 2, 0, -2, 0, 0, 0],
  ![0, 0, 2, 0, 0, -2, 0, 0],
  ![0, 0, 2, 0, 0, 0, -2, 0],
  ![0, 0, 2, 0, 0, 0, 0, -2],
  ![-2, 0, 0, 2, 0, 0, 0, 0],
  ![0, -2, 0, 2, 0, 0, 0, 0],
  ![0, 0, -2, 2, 0, 0, 0, 0],
  ![0, 0, 0, 2, -2, 0, 0, 0],
  ![0, 0, 0, 2, 0, -2, 0, 0],
  ![0, 0, 0, 2, 0, 0, -2, 0],
  ![0, 0, 0, 2, 0, 0, 0, -2],
  ![-2, 0, 0, 0, 2, 0, 0, 0],
  ![0, -2, 0, 0, 2, 0, 0, 0],
  ![0, 0, -2, 0, 2, 0, 0, 0],
  ![0, 0, 0, -2, 2, 0, 0, 0],
  ![0, 0, 0, 0, 2, -2, 0, 0],
  ![0, 0, 0, 0, 2, 0, -2, 0],
  ![0, 0, 0, 0, 2, 0, 0, -2],
  ![-2, 0, 0, 0, 0, 2, 0, 0],
  ![0, -2, 0, 0, 0, 2, 0, 0],
  ![0, 0, -2, 0, 0, 2, 0, 0],
  ![0, 0, 0, -2, 0, 2, 0, 0],
  ![0, 0, 0, 0, -2, 2, 0, 0],
  ![0, 0, 0, 0, 0, 2, -2, 0],
  ![0, 0, 0, 0, 0, 2, 0, -2],
  ![-2, 0, 0, 0, 0, 0, 2, 0],
  ![0, -2, 0, 0, 0, 0, 2, 0],
  ![0, 0, -2, 0, 0, 0, 2, 0],
  ![0, 0, 0, -2, 0, 0, 2, 0],
  ![0, 0, 0, 0, -2, 0, 2, 0],
  ![0, 0, 0, 0, 0, -2, 2, 0],
  ![0, 0, 0, 0, 0, 0, 2, -2],
  ![-2, 0, 0, 0, 0, 0, 0, 2],
  ![0, -2, 0, 0, 0, 0, 0, 2],
  ![0, 0, -2, 0, 0, 0, 0, 2],
  ![0, 0, 0, -2, 0, 0, 0, 2],
  ![0, 0, 0, 0, -2, 0, 0, 2],
  ![0, 0, 0, 0, 0, -2, 0, 2],
  ![0, 0, 0, 0, 0, 0, -2, 2],
  ![1, 1, 1, 1, -1, -1, -1, -1],
  ![1, 1, 1, -1, 1, -1, -1, -1],
  ![1, 1, 1, -1, -1, 1, -1, -1],
  ![1, 1, 1, -1, -1, -1, 1, -1],
  ![1, 1, 1, -1, -1, -1, -1, 1],
  ![1, 1, -1, 1, 1, -1, -1, -1],
  ![1, 1, -1, 1, -1, 1, -1, -1],
  ![1, 1, -1, 1, -1, -1, 1, -1],
  ![1, 1, -1, 1, -1, -1, -1, 1],
  ![1, 1, -1, -1, 1, 1, -1, -1],
  ![1, 1, -1, -1, 1, -1, 1, -1],
  ![1, 1, -1, -1, 1, -1, -1, 1],
  ![1, 1, -1, -1, -1, 1, 1, -1],
  ![1, 1, -1, -1, -1, 1, -1, 1],
  ![1, 1, -1, -1, -1, -1, 1, 1],
  ![1, -1, 1, 1, 1, -1, -1, -1],
  ![1, -1, 1, 1, -1, 1, -1, -1],
  ![1, -1, 1, 1, -1, -1, 1, -1],
  ![1, -1, 1, 1, -1, -1, -1, 1],
  ![1, -1, 1, -1, 1, 1, -1, -1],
  ![1, -1, 1, -1, 1, -1, 1, -1],
  ![1, -1, 1, -1, 1, -1, -1, 1],
  ![1, -1, 1, -1, -1, 1, 1, -1],
  ![1, -1, 1, -1, -1, 1, -1, 1],
  ![1, -1, 1, -1, -1, -1, 1, 1],
  ![1, -1, -1, 1, 1, 1, -1, -1],
  ![1, -1, -1, 1, 1, -1, 1, -1],
  ![1, -1, -1, 1, 1, -1, -1, 1],
  ![1, -1, -1, 1, -1, 1, 1, -1],
  ![1, -1, -1, 1, -1, 1, -1, 1],
  ![1, -1, -1, 1, -1, -1, 1, 1],
  ![1, -1, -1, -1, 1, 1, 1, -1],
  ![1, -1, -1, -1, 1, 1, -1, 1],
  ![1, -1, -1, -1, 1, -1, 1, 1],
  ![1, -1, -1, -1, -1, 1, 1, 1],
  ![-1, 1, 1, 1, 1, -1, -1, -1],
  ![-1, 1, 1, 1, -1, 1, -1, -1],
  ![-1, 1, 1, 1, -1, -1, 1, -1],
  ![-1, 1, 1, 1, -1, -1, -1, 1],
  ![-1, 1, 1, -1, 1, 1, -1, -1],
  ![-1, 1, 1, -1, 1, -1, 1, -1],
  ![-1, 1, 1, -1, 1, -1, -1, 1],
  ![-1, 1, 1, -1, -1, 1, 1, -1],
  ![-1, 1, 1, -1, -1, 1, -1, 1],
  ![-1, 1, 1, -1, -1, -1, 1, 1],
  ![-1, 1, -1, 1, 1, 1, -1, -1],
  ![-1, 1, -1, 1, 1, -1, 1, -1],
  ![-1, 1, -1, 1, 1, -1, -1, 1],
  ![-1, 1, -1, 1, -1, 1, 1, -1],
  ![-1, 1, -1, 1, -1, 1, -1, 1],
  ![-1, 1, -1, 1, -1, -1, 1, 1],
  ![-1, 1, -1, -1, 1, 1, 1, -1],
  ![-1, 1, -1, -1, 1, 1, -1, 1],
  ![-1, 1, -1, -1, 1, -1, 1, 1],
  ![-1, 1, -1, -1, -1, 1, 1, 1],
  ![-1, -1, 1, 1, 1, 1, -1, -1],
  ![-1, -1, 1, 1, 1, -1, 1, -1],
  ![-1, -1, 1, 1, 1, -1, -1, 1],
  ![-1, -1, 1, 1, -1, 1, 1, -1],
  ![-1, -1, 1, 1, -1, 1, -1, 1],
  ![-1, -1, 1, 1, -1, -1, 1, 1],
  ![-1, -1, 1, -1, 1, 1, 1, -1],
  ![-1, -1, 1, -1, 1, 1, -1, 1],
  ![-1, -1, 1, -1, 1, -1, 1, 1],
  ![-1, -1, 1, -1, -1, 1, 1, 1],
  ![-1, -1, -1, 1, 1, 1, 1, -1],
  ![-1, -1, -1, 1, 1, 1, -1, 1],
  ![-1, -1, -1, 1, 1, -1, 1, 1],
  ![-1, -1, -1, 1, -1, 1, 1, 1],
  ![-1, -1, -1, -1, 1, 1, 1, 1]
]
def pairL8 (u v : Fin 8 → ℤ) : ℤ := (∑ i : Fin 8, u i * v i) - (∑ i : Fin 8, u i) * (∑ j : Fin 8, v j)
def phi2 (r : Fin 8 → ℤ) : Fin 8 → ℤ := fun i => pair r (eightE i) / 4
def invSigma : Fin 8 → Fin 8 := ![4, 0, 1, 2, 3, 7, 5, 6]
def applySigma (v : Fin 8 → ℤ) : Fin 8 → ℤ := fun i => v (invSigma i)

def phi4 (r : Fin 8 → ℤ) : Fin 8 → ℤ := fun i => pair r (eightE i)

private lemma e7_len : e7GammaRoots.length = 126 := by decide +kernel
private lemma e7_c_len : e7Coeffs.length = 126 := by decide +kernel

private lemma e7_coeffs_expand : ∀ idx : Fin 126,
    e7GammaRoots.get (idx.cast e7_len.symm) =
      ∑ k : Fin 7, (e7Coeffs.get (idx.cast e7_c_len.symm) k) • e7Simple k := by
  decide +kernel

private lemma e7_mod4 : (e7GammaRoots.all fun r => (List.finRange 8).all fun i => decide (pair r (eightE i) % 4 = 0)) = true := by
  decide +kernel

private lemma pairL8_phi4_simple : ∀ i j : Fin 7,
    pairL8 (phi4 (e7Simple i)) (phi4 (e7Simple j)) = 64 * pair (e7Simple i) (e7Simple j) := by
  decide +kernel

private lemma pair_sum_right {ι : Type*} (s : Finset ι) (u : Fin 8 → ℤ) (f : ι → (Fin 8 → ℤ)) :
    pair u (∑ k ∈ s, f k) = ∑ k ∈ s, pair u (f k) := by
  simp only [pair, Matrix.mulVec_sum, dotProduct, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]

private lemma pair_smul_right (c : ℤ) (u v : Fin 8 → ℤ) : pair u (c • v) = c * pair u v := by
  simp only [pair, Matrix.mulVec_smul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma phi4_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin 8 → ℤ)) :
    phi4 (∑ k ∈ s, f k) = ∑ k ∈ s, phi4 (f k) := by
  ext i; simp only [phi4, Finset.sum_apply, pair_sum_left]

private lemma phi4_smul (c : ℤ) (r : Fin 8 → ℤ) : phi4 (c • r) = c • phi4 r := by
  ext i; simp only [phi4, Pi.smul_apply, smul_eq_mul, pair_smul_left]

private lemma pairL8_sum_left {ι : Type*} (s : Finset ι) (f : ι → (Fin 8 → ℤ)) (v : Fin 8 → ℤ) :
    pairL8 (∑ k ∈ s, f k) v = ∑ k ∈ s, pairL8 (f k) v := by
  simp only [pairL8, Finset.sum_apply, Finset.sum_mul, Finset.sum_sub_distrib]
  congr 1 <;> rw [Finset.sum_comm]

private lemma pairL8_sum_right {ι : Type*} (s : Finset ι) (u : Fin 8 → ℤ) (f : ι → (Fin 8 → ℤ)) :
    pairL8 u (∑ k ∈ s, f k) = ∑ k ∈ s, pairL8 u (f k) := by
  simp only [pairL8, Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1 <;> rw [Finset.sum_comm]

private lemma pairL8_smul_left (c : ℤ) (u v : Fin 8 → ℤ) : pairL8 (c • u) v = c * pairL8 u v := by
  simp only [pairL8, Pi.smul_apply, smul_eq_mul, mul_sub]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  · rw [← Finset.mul_sum]; ring

private lemma pairL8_smul_right (c : ℤ) (u v : Fin 8 → ℤ) : pairL8 u (c • v) = c * pairL8 u v := by
  simp only [pairL8, Pi.smul_apply, smul_eq_mul, mul_sub]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  · have h : ∑ j : Fin 8, c * v j = c * ∑ j : Fin 8, v j := by rw [Finset.mul_sum]
    rw [h]; ring

private lemma phi2_isometry_all (a b : Fin 8 → ℤ) (ha : a ∈ e7GammaRoots) (hb : b ∈ e7GammaRoots) :
    pairL8 (phi2 a) (phi2 b) = 4 * pair a b := by
  have hmod : ∀ r ∈ e7GammaRoots, ∀ i : Fin 8, pair r (eightE i) % 4 = 0 := by
    have h := e7_mod4
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    intro r hr i
    exact h r hr i (List.mem_finRange i)
  have h4a : (4 : ℤ) • phi2 a = phi4 a := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, phi2, phi4]
    exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (hmod a ha i))
  have h4b : (4 : ℤ) • phi2 b = phi4 b := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, phi2, phi4]
    exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (hmod b hb i))
  have h16 : 16 * pairL8 (phi2 a) (phi2 b) = pairL8 (phi4 a) (phi4 b) := by
    rw [← h4a, ← h4b, pairL8_smul_left, pairL8_smul_right]; ring
  rcases List.mem_iff_get.mp ha with ⟨ia, rfl⟩
  rcases List.mem_iff_get.mp hb with ⟨ib, rfl⟩
  have hae := e7_coeffs_expand (ia.cast e7_len)
  have hbe := e7_coeffs_expand (ib.cast e7_len)
  simp only [List.get_eq_getElem, Fin.val_cast] at hae hbe h16 ⊢
  have hexp : ∀ r : Fin 8 → ℤ, ∀ c : Fin 7 → ℤ, r = ∑ k : Fin 7, c k • e7Simple k →
      ∀ s : Fin 8 → ℤ, ∀ d : Fin 7 → ℤ, s = ∑ l : Fin 7, d l • e7Simple l →
      pairL8 (phi4 r) (phi4 s) = 64 * pair r s := by
    intro r c hr s d hs
    rw [hr, hs, phi4_sum, phi4_sum, pairL8_sum_left, pair_sum_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [phi4_smul, pairL8_smul_left, pair_smul_left, pairL8_sum_right, pair_sum_right]
    simp_rw [phi4_smul, pairL8_smul_right, pair_smul_right, pairL8_phi4_simple]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  have h64 := hexp _ _ hae _ _ hbe
  omega

theorem phi_gamma_equivariant :
    e7GammaRoots.length = 126 ∧ e7GammaRoots.Nodup ∧
    (∀ r ∈ e7GammaRoots, r ∈ rl) ∧
    (∀ r ∈ rl, pair r gamma = 0 ↔ r ∈ e7GammaRoots) ∧
    (∀ i : Fin 7, e7Simple i ∈ e7GammaRoots) ∧
    (Matrix.of fun i j => pair (e7Simple i) (e7Simple j)) = e7SCartan ∧
    (∀ i j : Fin 7, pairL8 (phi2 (e7Simple i)) (phi2 (e7Simple j)) = 4 * pair (e7Simple i) (e7Simple j)) ∧
    (e7GammaRoots.all fun r => decide (pair (eightE 0) r % 4 = 0)) = true ∧
    (e7GammaRoots.all fun a => e7GammaRoots.all fun b =>
      decide (pairL8 (phi2 a) (phi2 b) = 4 * pair a b)) = true ∧
    (∀ r ∈ e7GammaRoots, phi2 r ∈ e7SList) ∧
    (e7SList.all fun s => e7GammaRoots.any fun r => decide (phi2 r = s)) = true ∧
    (e7GammaRoots.all fun r => decide (phi2 (W *ᵥ r) = applySigma (phi2 r))) = true := by
  refine ⟨e7_len, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide,
          by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact fun a ha b hb => phi2_isometry_all a b ha hb

theorem readingB_conjugate (j : Fin 8) : diagG * Tp j = TpB j * diagG := by
  fin_cases j <;> decide +kernel

#print axioms Tp_isometry
#print axioms Tp_on_roots_and_hist
#print axioms Tp_ratio_eq_shears
#print axioms phi_gamma_equivariant
#print axioms readingB_conjugate

end Physics.SpaceTime.EightTicksWithTheClosingRoot
