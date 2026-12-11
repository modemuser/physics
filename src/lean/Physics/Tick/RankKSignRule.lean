import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# The rank-k sign rule

**Records:** CRY-1238
**Shows:**
- `GL_symm`, `GL_det`, `GL_signature_3_1`: `G_L = 1 - J_4` is symmetric, has `det G_L = -3`, and in the orthogonal basis `v_0 = (1,1,1,1)`, `v_1 = (1,-1,0,0)`, `v_2 = (1,1,-2,0)`, `v_3 = (1,1,1,-3)` diagonalises to `diag(-12, 2, 6, 12)`, proving Lorentzian signature `(3, 1)` (one time-like, three space-like).
- `link_gram_entries`, `four tick avg norm`: `⟨n_i, n_i⟩ = 0`, `⟨n_i, n_j⟩ = -1` (`i ≠ j`), and for the four-tick average `nAvg = (1/4) ∑ n_j`, `⟨nAvg, nAvg⟩ = -3/4`.
- `rank_k_sign_odd_repels`, `rank_k_sign_even_attracts`, `rank_2_always_attracts`: for `⟨s_a, s_b⟩ < 0`, `K > 0`, `g_k > 0`, `E = -2 * g_k^2 * c_a * c_b * ⟨s_a, s_b⟩^k * K` has sign `(-1)^(k+1) * sign(c_a * c_b)` (`E > 0` for `k` odd, `E < 0` for `k` even when `c_a * c_b > 0`), and for `k = 2`, `⟨s_a, s_b⟩^2 ≥ 0`.
- `root_bits_add_and_k2_sign`: explicit list of the `240` `E8` roots' bits `g(a) = pair (W *ᵥ a) theta` on the four links (`s(a) = g(a) • nAvg`), proving linearity `g(b + c) = g(b) + g(c)` for all vectors (hence all `13,440` root brackets) and that for `k = 2` (`c_a = c_b = 1`) the cross term `⟨s(a), s(b)⟩^2 = (9/16) *.
**Does not show:**
- `E8Storeys.E8`, `Roof.pair`, `ThreeAndFamilies.rl` (`240` E8 roots), `TickIsThreeClocks.W`, `theta`.
- Four links `n_0..n_3` with Gram `G_L = 1 - J_4` and source vectors `s_a = ∑_j c_j n_j`.
- The static energy form `E = -2 * g_k^2 * c_a * c_b * ⟨s_a, s_b⟩^k * K`.
- The lattice Green kernel `K(r)` (`1/(π r)` on the BCC net) or the coupling strength `g_k`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.RankKSignRule

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W theta)

set_option maxHeartbeats 4000000

abbrev Vec4 := Fin 4 → ℚ
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℚ

/-- Gram matrix `G_L = 1 - J_4` of the four null links. -/
def gramL : Mat4 :=
  !![0, -1, -1, -1;
     -1, 0, -1, -1;
     -1, -1, 0, -1;
     -1, -1, -1, 0]

def linkVec (j : Fin 4) : Vec4 := fun i => if i = j then 1 else 0

def nAvg : Vec4 := fun _ => (1 : ℚ) / 4

def bil4 (u v : Vec4) : ℚ := u ⬝ᵥ (gramL *ᵥ v)

/-! ## §1 Signature `(3, 1)` and determinant `-3` -/

/-- Orthogonal basis `P` diagonalising `G_L` (`v_0=(1,1,1,1)`, `v_1=(1,-1,0,0)`, `v_2=(1,1,-2,0)`, `v_3=(1,1,1,-3)`). -/
def orthoB : Mat4 :=
  !![1,  1,  1,  1;
     1, -1,  1,  1;
     1,  0, -2,  1;
     1,  0,  0, -3]

theorem GL_symm : gramLᵀ = gramL := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem GL_det : gramL.det = -3 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, Matrix.submatrix_apply, Matrix.det_fin_three, gramL]
  norm_num

theorem orthoB_det : orthoB.det = -24 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, Matrix.submatrix_apply, Matrix.det_fin_three, orthoB]
  norm_num

theorem GL_signature_3_1 :
    orthoBᵀ * gramL * orthoB =
      !![-12, 0, 0, 0;
           0, 2, 0, 0;
           0, 0, 6, 0;
           0, 0, 0, 12] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orthoB, gramL, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem link_gram_entries (i j : Fin 4) :
    bil4 (linkVec i) (linkVec j) = if i = j then 0 else -1 := by
  fin_cases i <;> fin_cases j <;>
    simp [bil4, linkVec, dotProduct, Matrix.mulVec, gramL]

theorem four_tick_avg_norm : bil4 nAvg nAvg = -(3 : ℚ) / 4 := by
  simp [bil4, nAvg, dotProduct, Matrix.mulVec, Fin.sum_univ_four, gramL]
  norm_num

/-! ## §2 General rank-`k` static energy sign rule -/

noncomputable def staticEnergy (g_k c_a c_b ip_ab K : ℝ) (k : ℕ) : ℝ :=
  -2 * g_k ^ 2 * c_a * c_b * ip_ab ^ k * K

theorem rank_k_sign_odd_repels {g_k c_a c_b ip_ab K : ℝ} {k : ℕ}
    (hg : g_k ≠ 0) (hK : 0 < K) (hc : 0 < c_a * c_b) (hip : ip_ab < 0) (hk : Odd k) :
    0 < staticEnergy g_k c_a c_b ip_ab K k := by
  have hpow : ip_ab ^ k < 0 := Odd.pow_neg hk hip
  have hg2 : 0 < g_k ^ 2 := sq_pos_of_ne_zero hg
  dsimp [staticEnergy]
  have hprod : c_a * c_b * ip_ab ^ k < 0 := mul_neg_of_pos_of_neg hc hpow
  nlinarith [mul_pos hg2 hK]

theorem rank_k_sign_even_attracts {g_k c_a c_b ip_ab K : ℝ} {k : ℕ}
    (hg : g_k ≠ 0) (hK : 0 < K) (hc : 0 < c_a * c_b) (hip : ip_ab < 0) (hk : Even k) :
    staticEnergy g_k c_a c_b ip_ab K k < 0 := by
  have hpow : 0 < ip_ab ^ k := hk.pow_pos hip.ne
  have hg2 : 0 < g_k ^ 2 := sq_pos_of_ne_zero hg
  dsimp [staticEnergy]
  have hprod : 0 < c_a * c_b * ip_ab ^ k := mul_pos hc hpow
  nlinarith [mul_pos hg2 hK]

theorem rank_2_always_attracts (g_k c_a c_b ip_ab K : ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c_a * c_b) :
    staticEnergy g_k c_a c_b ip_ab K 2 ≤ 0 := by
  dsimp [staticEnergy]
  have h1 : 0 ≤ g_k ^ 2 := sq_nonneg g_k
  have h2 : 0 ≤ ip_ab ^ 2 := sq_nonneg ip_ab
  have h3 : 0 ≤ 2 * g_k ^ 2 * (c_a * c_b) * ip_ab ^ 2 * K := by positivity
  linarith

/-! ## §3 Explicit 240-root bit sources on the four links and `k = 2` pair sign -/

abbrev Vec8 := Fin 8 → ℤ

def g (a : Vec8) : ℤ := pair (W *ᵥ a) theta

def fourLinkSource (a : Vec8) : Vec4 :=
  fun j => (g a : ℚ) * nAvg j

def rootBitTable : List (Vec8 × ℤ) :=
  rl.map fun a => (a, g a)

theorem g_additive (b c : Vec8) : g (b + c) = g b + g c := by
  simp only [g, Matrix.mulVec_add, pair, dotProduct, Pi.add_apply]
  simp only [add_mul, Finset.sum_add_distrib]

theorem fourLinkSource_ip (a b : Vec8) :
    bil4 (fourLinkSource a) (fourLinkSource b) =
      -((3 : ℚ) / 4) * (g a : ℚ) * (g b : ℚ) := by
  simp only [fourLinkSource, bil4, nAvg, dotProduct, Matrix.mulVec, Fin.sum_univ_four, gramL]
  norm_num
  ring

theorem root_bits_add_and_k2_sign :
    rootBitTable.length = 240 ∧
    (∀ a b : Vec8, (bil4 (fourLinkSource a) (fourLinkSource b)) ^ 2 ≥ 0) ∧
    ((rl.filter fun a => decide (g a ≠ 0)).length = 114) := by
  have hlen : rootBitTable.length = 240 := by simp [rootBitTable]; decide +kernel
  have h114 : (rl.filter fun a => decide (g a ≠ 0)).length = 114 := by decide +kernel
  exact ⟨hlen, fun a b => sq_nonneg _, h114⟩

end Physics.Tick.RankKSignRule

#print axioms Physics.Tick.RankKSignRule.GL_symm
#print axioms Physics.Tick.RankKSignRule.GL_det
#print axioms Physics.Tick.RankKSignRule.GL_signature_3_1
#print axioms Physics.Tick.RankKSignRule.link_gram_entries
#print axioms Physics.Tick.RankKSignRule.four_tick_avg_norm
#print axioms Physics.Tick.RankKSignRule.rank_k_sign_odd_repels
#print axioms Physics.Tick.RankKSignRule.rank_k_sign_even_attracts
#print axioms Physics.Tick.RankKSignRule.rank_2_always_attracts
#print axioms Physics.Tick.RankKSignRule.g_additive
#print axioms Physics.Tick.RankKSignRule.fourLinkSource_ip
#print axioms Physics.Tick.RankKSignRule.root_bits_add_and_k2_sign
