import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# The phi map between the two E7s

**Records:** CRY-1094
**Shows:**
- `phiQ_linear_and_images`: `φ : (Fin 8 → ℚ) →ₗ[ℚ] (Fin 8 → ℚ)` is linear, sends `e_i - e_j` to `n_i - n_j`, and sends `e_S` (`|S| = 4`) to `h_S = N_S - N_8/2`.
- `phiQ_isometry_algebraic`: for any `u, v` with `∑ i, ⟨u, e_i⟩ = 0`, `⟨φ u, φ v⟩_{L8} = ∑ i, ⟨u, e_i⟩ ⟨v, e_i⟩`; and for all `7 × 7` pairs of simple roots of `E7_L` (hence on all `span_ℚ(E7_L)`), `∑ i, ⟨α, e_i⟩ ⟨β, e_i⟩ = ⟨α, β⟩_{E8}`.
- `phi2_isometry_126`: finite check on all `126 × 126` pairs `(α, β)` in `E7_L` that `⟨φ α, φ β⟩_{L8} = ⟨α, β⟩_{E8}`.
- `phi2_bijection_126`: `φ` maps the `126` roots of `E7_L` bijectively onto the `126` vectors of `E7_S`.
- `phi_not_in_L8_witness`: `φ(e_{0,1,2,3}) = h_{0,1,2,3} ∉ L_8` (so `φ(E7_L) ⊄ L_8`).
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `TickIsThreeClocks.theta`, eight null links `L_8` (`G8 = 1 - J_8`).
- Transcribed `std_A7_chain` objects `stdEightE` (`8 • e_i`) and `E7_L` simple system/roots/coeffs from `sims/run1849/results.json` (via `computation script`); Lean checks all identities directly.
- Neutral (`E8` and `L_8` only; no particle labels, `θ` in place of `γ`).
- That no element of `W(E16)` realises `φ` (`CRY-1047 (4)`), and equivariance under the tick (`B6`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.ThePhiMapOfTheTwoE7s

set_option maxHeartbeats 4000000

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (theta)

def stdEightE : Fin 8 → Fin 8 → ℤ
  | 0 => ![-8, -14, -16, -24, -18, -12, -6, 0]
  | 1 => ![8, 2, 8, 8, 6, 4, 2, 0]
  | 2 => ![0, 2, 8, 8, 6, 4, 2, 0]
  | 3 => ![0, 2, 0, 8, 6, 4, 2, 0]
  | 4 => ![0, 2, 0, 0, 6, 4, 2, 0]
  | 5 => ![0, 2, 0, 0, -2, 4, 2, 0]
  | 6 => ![0, 2, 0, 0, -2, -4, 2, 0]
  | 7 => ![0, 2, 0, 0, -2, -4, -6, 0]

def E8Q : Matrix (Fin 8) (Fin 8) ℚ := E8.map (Int.castRingHom ℚ)
def G8 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => if i = j then 0 else -1
def G8Q : Matrix (Fin 8) (Fin 8) ℚ := G8.map (Int.castRingHom ℚ)
def pair8Q (u v : Fin 8 → ℚ) : ℚ := u ⬝ᵥ (E8Q *ᵥ v)
def pairL8Q (u v : Fin 8 → ℚ) : ℚ := u ⬝ᵥ (G8Q *ᵥ v)
def eObjQ (i : Fin 8) : Fin 8 → ℚ := fun k => (stdEightE i k : ℚ) / 8

def phiQ : (Fin 8 → ℚ) →ₗ[ℚ] (Fin 8 → ℚ) where
  toFun x i := pair8Q x (eObjQ i)
  map_add' x y := by ext i; simp [pair8Q, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext i; simp [pair8Q, dotProduct, smul_eq_mul, mul_assoc, Finset.mul_sum]

def nLinkQ (i : Fin 8) : Fin 8 → ℚ := fun k => if k = i then 1 else 0

private lemma stdEightE_gram (i j : Fin 8) : pair (stdEightE i) (stdEightE j) = if i = j then 56 else -8 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private lemma stdEightE_sum_zero : (∑ i : Fin 8, stdEightE i) = 0 := by
  ext k; fin_cases k <;> decide +kernel

theorem phiQ_linear_and_images :
    (∀ i j : Fin 8, phiQ (eObjQ i - eObjQ j) = nLinkQ i - nLinkQ j) ∧
    (∀ S : Finset (Fin 8), S.card = 4 →
      phiQ (∑ i ∈ S, eObjQ i) = (∑ i ∈ S, nLinkQ i) - (1 / 2 : ℚ) • (∑ i : Fin 8, nLinkQ i)) := by
  have hgram : ∀ i k : Fin 8, pair8Q (eObjQ i) (eObjQ k) = (if i = k then 1 else 0) - 1 / 8 := by
    intro i k
    have hp : pair8Q (eObjQ i) (eObjQ k) = ((pair (stdEightE i) (stdEightE k) : ℤ) : ℚ) / 64 := by
      unfold pair8Q eObjQ E8Q pair
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, eq_intCast]
      push_cast
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      ring_nf
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hp, stdEightE_gram i k]
    split_ifs <;> norm_num
  constructor
  · intro i j; ext k
    simp only [phiQ, LinearMap.coe_mk, AddHom.coe_mk, map_sub, Pi.sub_apply, hgram, nLinkQ]
    by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2, eq_comm] <;> norm_num
  · intro S hS; ext k
    simp only [phiQ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply, hgram, nLinkQ,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ i ∈ S, ((if i = k then (1 : ℚ) else 0) - 1 / 8) =
        (∑ i ∈ S, if i = k then (1 : ℚ) else 0) - (S.card : ℚ) / 8 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hsumN : ∑ i : Fin 8, (if k = i then (1 : ℚ) else 0) = 1 := by
      rw [Finset.sum_eq_single k (fun i _ hi => ite_eq_right_iff.mpr fun h => (hi h.symm).elim)
        (fun hk => (hk (Finset.mem_univ k)).elim)]
      simp
    have hsumS : ∑ i ∈ S, (if k = i then (1 : ℚ) else 0) = ∑ i ∈ S, (if i = k then (1 : ℚ) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i = k
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hsum, hsumS, hsumN, hS]; norm_num

def E7LSimple : List (Fin 8 → ℤ) :=
  [![1, 0, 0, 0, 0, 0, 0, 0],
   ![0, 1, 0, 0, 0, 0, 0, 0],
   ![0, 0, 1, 0, 0, 0, 0, 0],
   ![0, 0, 0, 1, 0, 0, 0, 0],
   ![0, 0, 0, 0, 1, 0, 0, 0],
   ![0, 0, 0, 0, 0, 1, 0, 0],
   ![0, 0, 0, 0, 0, 0, 1, 0]]
def E7LRoots : List (Fin 8 → ℤ) :=
  [![-1, 0, 0, 0, 0, 0, 0, 0],
   ![1, 0, 0, 0, 0, 0, 0, 0],
   ![0, -1, 0, 0, 0, 0, 0, 0],
   ![0, 1, 0, 0, 0, 0, 0, 0],
   ![-1, 0, -1, 0, 0, 0, 0, 0],
   ![0, 0, -1, 0, 0, 0, 0, 0],
   ![0, 0, 1, 0, 0, 0, 0, 0],
   ![1, 0, 1, 0, 0, 0, 0, 0],
   ![-1, -1, -1, -1, 0, 0, 0, 0],
   ![-1, 0, -1, -1, 0, 0, 0, 0],
   ![0, -1, -1, -1, 0, 0, 0, 0],
   ![0, -1, 0, -1, 0, 0, 0, 0],
   ![0, 0, -1, -1, 0, 0, 0, 0],
   ![0, 0, 0, -1, 0, 0, 0, 0],
   ![0, 0, 0, 1, 0, 0, 0, 0],
   ![0, 0, 1, 1, 0, 0, 0, 0],
   ![0, 1, 0, 1, 0, 0, 0, 0],
   ![0, 1, 1, 1, 0, 0, 0, 0],
   ![1, 0, 1, 1, 0, 0, 0, 0],
   ![1, 1, 1, 1, 0, 0, 0, 0],
   ![-1, -1, -2, -2, -1, 0, 0, 0],
   ![-1, -1, -1, -2, -1, 0, 0, 0],
   ![-1, -1, -1, -1, -1, 0, 0, 0],
   ![-1, 0, -1, -1, -1, 0, 0, 0],
   ![0, -1, -1, -2, -1, 0, 0, 0],
   ![0, -1, -1, -1, -1, 0, 0, 0],
   ![0, -1, 0, -1, -1, 0, 0, 0],
   ![0, 0, -1, -1, -1, 0, 0, 0],
   ![0, 0, 0, -1, -1, 0, 0, 0],
   ![0, 0, 0, 0, -1, 0, 0, 0],
   ![0, 0, 0, 0, 1, 0, 0, 0],
   ![0, 0, 0, 1, 1, 0, 0, 0],
   ![0, 0, 1, 1, 1, 0, 0, 0],
   ![0, 1, 0, 1, 1, 0, 0, 0],
   ![0, 1, 1, 1, 1, 0, 0, 0],
   ![0, 1, 1, 2, 1, 0, 0, 0],
   ![1, 0, 1, 1, 1, 0, 0, 0],
   ![1, 1, 1, 1, 1, 0, 0, 0],
   ![1, 1, 1, 2, 1, 0, 0, 0],
   ![1, 1, 2, 2, 1, 0, 0, 0],
   ![-1, -2, -2, -3, -2, -1, 0, 0],
   ![-1, -1, -2, -3, -2, -1, 0, 0],
   ![-1, -1, -2, -2, -2, -1, 0, 0],
   ![-1, -1, -2, -2, -1, -1, 0, 0],
   ![-1, -1, -1, -2, -2, -1, 0, 0],
   ![-1, -1, -1, -2, -1, -1, 0, 0],
   ![-1, -1, -1, -1, -1, -1, 0, 0],
   ![-1, 0, -1, -1, -1, -1, 0, 0],
   ![0, -1, -1, -2, -2, -1, 0, 0],
   ![0, -1, -1, -2, -1, -1, 0, 0],
   ![0, -1, -1, -1, -1, -1, 0, 0],
   ![0, -1, 0, -1, -1, -1, 0, 0],
   ![0, 0, -1, -1, -1, -1, 0, 0],
   ![0, 0, 0, -1, -1, -1, 0, 0],
   ![0, 0, 0, 0, -1, -1, 0, 0],
   ![0, 0, 0, 0, 0, -1, 0, 0],
   ![0, 0, 0, 0, 0, 1, 0, 0],
   ![0, 0, 0, 0, 1, 1, 0, 0],
   ![0, 0, 0, 1, 1, 1, 0, 0],
   ![0, 0, 1, 1, 1, 1, 0, 0],
   ![0, 1, 0, 1, 1, 1, 0, 0],
   ![0, 1, 1, 1, 1, 1, 0, 0],
   ![0, 1, 1, 2, 1, 1, 0, 0],
   ![0, 1, 1, 2, 2, 1, 0, 0],
   ![1, 0, 1, 1, 1, 1, 0, 0],
   ![1, 1, 1, 1, 1, 1, 0, 0],
   ![1, 1, 1, 2, 1, 1, 0, 0],
   ![1, 1, 1, 2, 2, 1, 0, 0],
   ![1, 1, 2, 2, 1, 1, 0, 0],
   ![1, 1, 2, 2, 2, 1, 0, 0],
   ![1, 1, 2, 3, 2, 1, 0, 0],
   ![1, 2, 2, 3, 2, 1, 0, 0],
   ![-2, -2, -3, -4, -3, -2, -1, 0],
   ![-1, -2, -3, -4, -3, -2, -1, 0],
   ![-1, -2, -2, -4, -3, -2, -1, 0],
   ![-1, -2, -2, -3, -3, -2, -1, 0],
   ![-1, -2, -2, -3, -2, -2, -1, 0],
   ![-1, -2, -2, -3, -2, -1, -1, 0],
   ![-1, -1, -2, -3, -3, -2, -1, 0],
   ![-1, -1, -2, -3, -2, -2, -1, 0],
   ![-1, -1, -2, -3, -2, -1, -1, 0],
   ![-1, -1, -2, -2, -2, -2, -1, 0],
   ![-1, -1, -2, -2, -2, -1, -1, 0],
   ![-1, -1, -2, -2, -1, -1, -1, 0],
   ![-1, -1, -1, -2, -2, -2, -1, 0],
   ![-1, -1, -1, -2, -2, -1, -1, 0],
   ![-1, -1, -1, -2, -1, -1, -1, 0],
   ![-1, -1, -1, -1, -1, -1, -1, 0],
   ![-1, 0, -1, -1, -1, -1, -1, 0],
   ![0, -1, -1, -2, -2, -2, -1, 0],
   ![0, -1, -1, -2, -2, -1, -1, 0],
   ![0, -1, -1, -2, -1, -1, -1, 0],
   ![0, -1, -1, -1, -1, -1, -1, 0],
   ![0, -1, 0, -1, -1, -1, -1, 0],
   ![0, 0, -1, -1, -1, -1, -1, 0],
   ![0, 0, 0, -1, -1, -1, -1, 0],
   ![0, 0, 0, 0, -1, -1, -1, 0],
   ![0, 0, 0, 0, 0, -1, -1, 0],
   ![0, 0, 0, 0, 0, 0, -1, 0],
   ![0, 0, 0, 0, 0, 0, 1, 0],
   ![0, 0, 0, 0, 0, 1, 1, 0],
   ![0, 0, 0, 0, 1, 1, 1, 0],
   ![0, 0, 0, 1, 1, 1, 1, 0],
   ![0, 0, 1, 1, 1, 1, 1, 0],
   ![0, 1, 0, 1, 1, 1, 1, 0],
   ![0, 1, 1, 1, 1, 1, 1, 0],
   ![0, 1, 1, 2, 1, 1, 1, 0],
   ![0, 1, 1, 2, 2, 1, 1, 0],
   ![0, 1, 1, 2, 2, 2, 1, 0],
   ![1, 0, 1, 1, 1, 1, 1, 0],
   ![1, 1, 1, 1, 1, 1, 1, 0],
   ![1, 1, 1, 2, 1, 1, 1, 0],
   ![1, 1, 1, 2, 2, 1, 1, 0],
   ![1, 1, 1, 2, 2, 2, 1, 0],
   ![1, 1, 2, 2, 1, 1, 1, 0],
   ![1, 1, 2, 2, 2, 1, 1, 0],
   ![1, 1, 2, 2, 2, 2, 1, 0],
   ![1, 1, 2, 3, 2, 1, 1, 0],
   ![1, 1, 2, 3, 2, 2, 1, 0],
   ![1, 1, 2, 3, 3, 2, 1, 0],
   ![1, 2, 2, 3, 2, 1, 1, 0],
   ![1, 2, 2, 3, 2, 2, 1, 0],
   ![1, 2, 2, 3, 3, 2, 1, 0],
   ![1, 2, 2, 4, 3, 2, 1, 0],
   ![1, 2, 3, 4, 3, 2, 1, 0],
   ![2, 2, 3, 4, 3, 2, 1, 0]]
def E7LCoeffs : List (List ℤ) :=
  [[-1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [-1, 0, -1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0], [-1, 0, -1, -1, 0, 0, 0], [0, -1, -1, -1, 0, 0, 0], [0, -1, 0, -1, 0, 0, 0], [0, 0, -1, -1, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0], [-1, -1, -2, -2, -1, 0, 0], [-1, -1, -1, -2, -1, 0, 0], [-1, -1, -1, -1, -1, 0, 0], [-1, 0, -1, -1, -1, 0, 0], [0, -1, -1, -2, -1, 0, 0], [0, -1, -1, -1, -1, 0, 0], [0, -1, 0, -1, -1, 0, 0], [0, 0, -1, -1, -1, 0, 0], [0, 0, 0, -1, -1, 0, 0], [0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 1, 0, 0], [0, 0, 1, 1, 1, 0, 0], [0, 1, 0, 1, 1, 0, 0], [0, 1, 1, 1, 1, 0, 0], [0, 1, 1, 2, 1, 0, 0], [1, 0, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 0, 0], [1, 1, 1, 2, 1, 0, 0], [1, 1, 2, 2, 1, 0, 0], [-1, -2, -2, -3, -2, -1, 0], [-1, -1, -2, -3, -2, -1, 0], [-1, -1, -2, -2, -2, -1, 0], [-1, -1, -2, -2, -1, -1, 0], [-1, -1, -1, -2, -2, -1, 0], [-1, -1, -1, -2, -1, -1, 0], [-1, -1, -1, -1, -1, -1, 0], [-1, 0, -1, -1, -1, -1, 0], [0, -1, -1, -2, -2, -1, 0], [0, -1, -1, -2, -1, -1, 0], [0, -1, -1, -1, -1, -1, 0], [0, -1, 0, -1, -1, -1, 0], [0, 0, -1, -1, -1, -1, 0], [0, 0, 0, -1, -1, -1, 0], [0, 0, 0, 0, -1, -1, 0], [0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 1, 0], [0, 0, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 1, 0], [0, 1, 1, 1, 1, 1, 0], [0, 1, 1, 2, 1, 1, 0], [0, 1, 1, 2, 2, 1, 0], [1, 0, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 1, 1, 0], [1, 1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1, 0], [1, 1, 2, 2, 2, 1, 0], [1, 1, 2, 3, 2, 1, 0], [1, 2, 2, 3, 2, 1, 0], [-2, -2, -3, -4, -3, -2, -1], [-1, -2, -3, -4, -3, -2, -1], [-1, -2, -2, -4, -3, -2, -1], [-1, -2, -2, -3, -3, -2, -1], [-1, -2, -2, -3, -2, -2, -1], [-1, -2, -2, -3, -2, -1, -1], [-1, -1, -2, -3, -3, -2, -1], [-1, -1, -2, -3, -2, -2, -1], [-1, -1, -2, -3, -2, -1, -1], [-1, -1, -2, -2, -2, -2, -1], [-1, -1, -2, -2, -2, -1, -1], [-1, -1, -2, -2, -1, -1, -1], [-1, -1, -1, -2, -2, -2, -1], [-1, -1, -1, -2, -2, -1, -1], [-1, -1, -1, -2, -1, -1, -1], [-1, -1, -1, -1, -1, -1, -1], [-1, 0, -1, -1, -1, -1, -1], [0, -1, -1, -2, -2, -2, -1], [0, -1, -1, -2, -2, -1, -1], [0, -1, -1, -2, -1, -1, -1], [0, -1, -1, -1, -1, -1, -1], [0, -1, 0, -1, -1, -1, -1], [0, 0, -1, -1, -1, -1, -1], [0, 0, 0, -1, -1, -1, -1], [0, 0, 0, 0, -1, -1, -1], [0, 0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 1, 1, 1], [0, 1, 0, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1], [0, 1, 1, 2, 1, 1, 1], [0, 1, 1, 2, 2, 1, 1], [0, 1, 1, 2, 2, 2, 1], [1, 0, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 2, 1, 1, 1], [1, 1, 1, 2, 2, 1, 1], [1, 1, 1, 2, 2, 2, 1], [1, 1, 2, 2, 1, 1, 1], [1, 1, 2, 2, 2, 1, 1], [1, 1, 2, 2, 2, 2, 1], [1, 1, 2, 3, 2, 1, 1], [1, 1, 2, 3, 2, 2, 1], [1, 1, 2, 3, 3, 2, 1], [1, 2, 2, 3, 2, 1, 1], [1, 2, 2, 3, 2, 2, 1], [1, 2, 2, 3, 3, 2, 1], [1, 2, 2, 4, 3, 2, 1], [1, 2, 3, 4, 3, 2, 1], [2, 2, 3, 4, 3, 2, 1]]

theorem phiQ_isometry_algebraic :
    (∀ u : Fin 8 → ℚ, (∑ i : Fin 8, phiQ u i) = 0) ∧
    (∀ u v : Fin 8 → ℚ, pairL8Q (phiQ u) (phiQ v) = ∑ i : Fin 8, phiQ u i * phiQ v i) ∧
    ((E7LSimple.all fun a => E7LSimple.all fun b =>
      decide ((∑ i : Fin 8, pair a (stdEightE i) * pair b (stdEightE i)) = 64 * pair a b)) = true) := by
  have hzero : ∀ u : Fin 8 → ℚ, (∑ i : Fin 8, phiQ u i) = 0 := by
    intro u
    have hs : (∑ i : Fin 8, eObjQ i) = 0 := by
      ext k; fin_cases k <;> (simp [eObjQ, stdEightE, Fin.sum_univ_eight]; try norm_num)
    calc ∑ i : Fin 8, phiQ u i = ∑ i : Fin 8, u ⬝ᵥ (E8Q *ᵥ eObjQ i) := rfl
      _ = u ⬝ᵥ (E8Q *ᵥ ∑ i : Fin 8, eObjQ i) := by
        simp only [dotProduct, Matrix.mulVec, Finset.sum_apply]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
      _ = 0 := by rw [hs, Matrix.mulVec_zero, dotProduct_zero]
  refine ⟨hzero, ?_, by decide +kernel⟩
  intro u v
  have hu := hzero u; have hv := hzero v
  have hG : ∀ x y : Fin 8 → ℚ, pairL8Q x y = (∑ i : Fin 8, x i * y i) - (∑ i : Fin 8, x i) * (∑ j : Fin 8, y j) := by
    intro x y; unfold pairL8Q G8Q G8
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_eight]; ring
  rw [hG, hu, hv, zero_mul, sub_zero]

-- Scaled map `phi2 α = 2 φ(α)` into `E7_S` (`2 L_8`)
def phi2 (r : Fin 8 → ℤ) : Fin 8 → ℤ := fun i => pair r (stdEightE i) / 4
def pair8s (u v : Fin 8 → ℤ) : ℤ := u ⬝ᵥ (G8 *ᵥ v)

private def fastPairL8 (u v : Fin 8 → ℤ) : ℤ :=
  (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5 + u 6 * v 6 + u 7 * v 7) -
  (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7) * (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7)

private lemma pair8s_eq_fast (u v : Fin 8 → ℤ) : pair8s u v = fastPairL8 u v := by
  unfold pair8s G8 fastPairL8
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  ring

private def e8Entry : ℕ → ℕ → ℤ
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => 2
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 | 2, 3 | 3, 2 | 3, 4 | 4, 3
  | 4, 5 | 5, 4 | 5, 6 | 6, 5 | 6, 7 | 7, 6 => -1
  | _, _ => 0

private lemma E8_entry_eq (i j : Fin 8) : E8 i j = e8Entry i.1 j.1 := by
  fin_cases i <;> fin_cases j <;> decide

private def e8MulVecFast (v : Fin 8 → ℤ) (i : Fin 8) : ℤ :=
  match i.1 with
  | 0 => 2 * v 0 - v 2
  | 1 => 2 * v 1 - v 3
  | 2 => -v 0 + 2 * v 2 - v 3
  | 3 => -v 1 - v 2 + 2 * v 3 - v 4
  | 4 => -v 3 + 2 * v 4 - v 5
  | 5 => -v 4 + 2 * v 5 - v 6
  | 6 => -v 5 + 2 * v 6 - v 7
  | _ => -v 6 + 2 * v 7

private lemma pair_eq_dot_fast (a b : Fin 8 → ℤ) : pair a b = (e8MulVecFast a) ⬝ᵥ b := by
  simp only [pair, dotProduct, Matrix.mulVec, Fin.sum_univ_eight, E8_entry_eq]
  norm_num [e8MulVecFast, e8Entry]
  ring

def stepPairs : List (Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun i => ((List.finRange 8).filter fun j => j != i).map fun j => (i, j)
def step2 (i j : Fin 8) : Fin 8 → ℤ := fun k => (if k = i then 2 else 0) - (if k = j then 2 else 0)
def fourSets : List (List (Fin 8)) :=
  (List.finRange 8).flatMap fun a => (List.finRange 8).flatMap fun b =>
    (List.finRange 8).flatMap fun c => (List.finRange 8).filterMap fun d =>
      if a < b ∧ b < c ∧ c < d then some [a, b, c, d] else none
def four2 (S : List (Fin 8)) : Fin 8 → ℤ := fun k => if S.contains k then 1 else -1
def e7s126 : List (Fin 8 → ℤ) := (stepPairs.map fun (i, j) => step2 i j) ++ (fourSets.map four2)

theorem phi2_isometry_126 :
    (E7LRoots.all fun r => (List.finRange 8).all fun i => pair r (stdEightE i) % 4 == 0) = true ∧
    (∀ a ∈ E7LRoots, ∀ b ∈ E7LRoots, pair8s (phi2 a) (phi2 b) = 4 * pair a b) := by
  have hdiv : (E7LRoots.all fun r => (List.finRange 8).all fun i => pair r (stdEightE i) % 4 == 0) = true := by
    decide +kernel
  refine ⟨hdiv, ?_⟩
  have hiso : (let pts := E7LRoots.map fun r => (phi2 r, e8MulVecFast r, r)
      pts.all fun p => pts.all fun q => decide (fastPairL8 p.1 q.1 = 4 * (p.2.1 ⬝ᵥ q.2.2))) = true := by
    decide +kernel
  intro a ha b hb
  rw [pair8s_eq_fast, pair_eq_dot_fast]
  have h1 := List.all_eq_true.mp hiso (phi2 a, e8MulVecFast a, a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have h2 := List.all_eq_true.mp h1 (phi2 b, e8MulVecFast b, b) (List.mem_map.mpr ⟨b, hb, rfl⟩)
  exact of_decide_eq_true h2

private def isRoot2Find (v : Fin 8 → ℤ) : Bool :=
  match (List.finRange 8).find? (fun i => v i == 2) with
  | some i =>
    match (List.finRange 8).find? (fun j => v j == -2) with
    | some j => (i != j) && (List.finRange 8).all fun k =>
        if k == i then v k == 2 else if k == j then v k == -2 else v k == 0
    | none => false
  | none =>
    let S := (List.finRange 8).filter fun k => v k == 1
    (S.length == 4) && (List.finRange 8).all fun k => (v k == 1) || (v k == -1)

private lemma mem_stepPairs_all (i j : Fin 8) (hij : i ≠ j) : (i, j) ∈ stepPairs := by
  fin_cases i <;> fin_cases j <;> simp_all [stepPairs]

private lemma mem_fourSets_all (a b c d : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    [a, b, c, d] ∈ fourSets := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [fourSets]

private lemma mem_e7s126_of_isRoot2Find (v : Fin 8 → ℤ) (hv : isRoot2Find v = true) :
    v ∈ e7s126 := by
  unfold isRoot2Find at hv
  cases h2 : (List.finRange 8).find? (fun i => v i == 2) with
  | some i =>
    rw [h2] at hv
    cases hm2 : (List.finRange 8).find? (fun j => v j == -2) with
    | some j =>
      rw [hm2] at hv
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hv
      rcases hv with ⟨hij, hall⟩
      have hv_eq : v = step2 i j := by
        ext k
        have hk := hall k (List.mem_finRange k)
        by_cases hki : k = i
        · subst hki; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hk
          simp [step2, hk, hij]
        · by_cases hkj : k = j
          · subst hkj; simp only [beq_iff_eq, hki, ↓reduceIte, beq_self_eq_true] at hk
            simp [step2, hk, hki]
          · simp only [beq_iff_eq, hki, hkj, ↓reduceIte] at hk
            simp [step2, hk, hki, hkj]
      rw [hv_eq]
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(i, j), mem_stepPairs_all i j hij, rfl⟩))
    | none => rw [hm2] at hv; exact (Bool.false_ne_true hv).elim
  | none =>
    rw [h2] at hv
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hv
    rcases hv with ⟨hlen, hall⟩
    let S := (List.finRange 8).filter fun k => v k == 1
    have hp : S.Pairwise (· < ·) :=
      (List.Pairwise.filter _ (by decide : (List.finRange 8).Pairwise (· < ·)))
    have hex : ∃ a b c d, S = [a, b, c, d] := by
      change ∃ a b c d, (List.finRange 8).filter (fun k => v k == 1) = [a, b, c, d]
      generalize (List.finRange 8).filter (fun k => v k == 1) = L at hlen
      rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩ <;> simp at hlen
      exact ⟨a, b, c, d, rfl⟩
    rcases hex with ⟨a, b, c, d, hS⟩
    rw [hS] at hp
    have hab : a < b := List.rel_of_pairwise_cons hp (by simp)
    have hbc : b < c := List.rel_of_pairwise_cons (List.pairwise_cons.mp hp).2 (by simp)
    have hcd : c < d := List.rel_of_pairwise_cons (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2 (by simp)
    have hS_in : [a, b, c, d] ∈ fourSets := mem_fourSets_all a b c d hab hbc hcd
    have hv_eq : v = four2 [a, b, c, d] := by
      ext k
      have hk_in : k ∈ [a, b, c, d] ↔ v k = 1 := by
        rw [← hS]; simp [S]
      unfold four2
      by_cases hc : [a, b, c, d].contains k
      · simp only [hc, ↓reduceIte]
        exact hk_in.mp (List.contains_iff_mem.mp hc)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hne1 : v k ≠ 1 := fun h1 => hc (List.contains_iff_mem.mpr (hk_in.mpr h1))
        rcases hall k (List.mem_finRange k) with h1 | hm1
        · exact (hne1 h1).elim
        · exact hm1
    rw [hv_eq]
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨[a, b, c, d], hS_in, rfl⟩))

theorem phi2_bijection_126 :
    E7LRoots.length = 126 ∧ E7LRoots.Nodup ∧
    (rl.filter fun r => pair r theta == 0).length = 126 ∧
    (E7LRoots.all fun r => rl.contains r && (pair r theta == 0)) = true ∧
    (E7LRoots.map phi2).Nodup ∧
    (∀ v ∈ E7LRoots.map phi2, v ∈ e7s126) ∧
    (∀ v ∈ e7s126, v ∈ E7LRoots.map phi2) := by
  have hlenL : E7LRoots.length = 126 := by decide +kernel
  have hnodL : E7LRoots.Nodup := by decide +kernel
  have hrl : (rl.filter fun r => pair r theta == 0).length = 126 := by decide +kernel
  have hsubL : (E7LRoots.all fun r => rl.contains r && (pair r theta == 0)) = true := by decide +kernel
  have himg_nod : (E7LRoots.map phi2).Nodup := by decide +kernel
  have hfind : ((E7LRoots.map phi2).all isRoot2Find) = true := by decide +kernel
  have hsub : ∀ v ∈ E7LRoots.map phi2, v ∈ e7s126 := by
    intro v hv
    exact mem_e7s126_of_isRoot2Find v (List.all_eq_true.mp hfind v hv)
  have hlenS : e7s126.length = 126 := by decide +kernel
  have heq : (E7LRoots.map phi2).toFinset = e7s126.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv; exact List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv))
    · rw [List.toFinset_card_of_nodup himg_nod, List.length_map, hlenL]
      exact le_trans (List.toFinset_card_le e7s126) (by omega)
  refine ⟨hlenL, hnodL, hrl, hsubL, himg_nod, hsub, ?_⟩
  intro v hv
  exact List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr hv)

theorem phi_not_in_L8_witness :
    let r0 : Fin 8 → ℤ := fun k => (stdEightE 0 k + stdEightE 1 k + stdEightE 2 k + stdEightE 3 k) / 8
    r0 ∈ E7LRoots ∧ (phi2 r0 0 = 1) := by
  refine ⟨by decide +kernel, by decide +kernel⟩

#print axioms phiQ_linear_and_images
#print axioms phiQ_isometry_algebraic
#print axioms phi2_isometry_126
#print axioms phi2_bijection_126
#print axioms phi_not_in_L8_witness

end Physics.SpaceTime.ThePhiMapOfTheTwoE7s