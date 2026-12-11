import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# The centraliser of the turn

**Records:** CRY-1119
**Shows:**
- `sixty_centraliser_elements`: the `60` matrices `± W^k` (`k : Fin 30`) are pairwise distinct, commute with `W`, preserve `E8`, and `W ^ 15 = sGamma` (reflection in `gamma`).
- `W_charpoly_and_projectors`: `30 • Q1, 30 • Qm1, 30 • Q3, 30 • Q5` sum to `30 • 1`, are mutually orthogonal idempotents (scaled by `30`), commute with `W`, have traces `30 * (1, 1, 2, 4)`, and are annihilated by `W - 1`, `W + 1`, `W^2 + W + 1`, `W^4 + W^3 + W^2 + W + 1`.
- `commutant_is_poly_in_W`: for any `M : Matrix (Fin 8) (Fin 8) ℚ`, `M * WQ = WQ * M → ∃ c : Fin 8 → ℚ, M = ∑ k : Fin 8, c k • WQ ^ k.1`.
- `candidates_240_exact_60`: all `240` rational root-of-unity candidates commute with `W` and preserve `E8` over `ℚ`; a candidate is integral (`30 ∣ entry` on `30 • M`) iff it is one of the `60` matrices `{±W^k}`, and all `60` occur.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `TickIsThreeClocks.W`, `W15` (outward order only).
- Transcribed `W_pows`, projectors `Q1_30..Q5_30`, and unimodular cyclic matrix `V_cyc` from `sims/earlier stage/DataDump/dump_A5_A11.py`; Lean checks every algebraic identity directly.
- Outward reflection order only (`TickIsThreeClocks.W`).
- The algebraic-number-theory step (Kronecker's theorem: an element of a cyclotomic field `ℚ(ζ_d)` preserving a positive-definite quadratic form on a lattice has finite order and is therefore one of the `2, 2, 6, 10` roots of unity in `ℚ, ℚ, ℚ(ω), ℚ(ζ_5)`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheCentraliserOfTheTurn

open Matrix Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W W15)

set_option maxHeartbeats 4000000

abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ
def gamma : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -1, -1]
def sGamma : Mat8 := Matrix.of fun i j => (if i = j then 1 else 0) - gamma i * (E8 *ᵥ gamma) j

def unpackRow8 (w : Nat) (j : Fin 8) : ℤ :=
  let s : Nat := match j with | 0 => 1 | 1 => 16 | 2 => 256 | 3 => 4096 | 4 => 65536 | 5 => 1048576 | 6 => 16777216 | 7 => 268435456
  Int.ofNat ((w / s) % 16) - 8

def wPowRows : List Nat := [
  0x88888889, 0x88888898, 0x88888988, 0x88889888, 0x88898888, 0x88988888, 0x89888888, 0x98888888,
  0x88899678, 0x8889a658, 0x8889b459, 0x8889d338, 0x8898c448, 0x8988b558, 0x9888a668, 0x88889778,
  0x88969986, 0x8895a896, 0x8895a994, 0x8893c993, 0x8984b994, 0x9885a995, 0x88869996, 0x88878997,
  0x89689879, 0x89599968, 0x8958a959, 0x8939b949, 0x9849a959, 0x88599969, 0x88698979, 0x88798879,
  0x96898798, 0x95989699, 0x958995a9, 0x9399a4a9, 0x849995a9, 0x859986a9, 0x86998699, 0x87988798,
  0x68988977, 0x59898976, 0x58998a65, 0x39999a54, 0x49998a65, 0x59998966, 0x69988976, 0x79888977,
  0x89879789, 0x9896a779, 0x8995b67a, 0x9994d56a, 0x9995c56a, 0x9995b679, 0x9986a779, 0x98879789,
  0x98799777, 0x8969a677, 0x995aa676, 0x994ac565, 0x9959b675, 0x9959a776, 0x98699787, 0x88798887,
  0x87969987, 0x96969a86, 0x95a5aa76, 0x94a4bb75, 0x9595ab76, 0x95969a87, 0x86978a87, 0x87978988,
  0x79698889, 0x6969977a, 0x5a59978a, 0x4a4aa67b, 0x595a968b, 0x596a878a, 0x6979878a, 0x79798789,
  0x96998788, 0x96998797, 0xa59a8787, 0xa4aa9686, 0x95aa8786, 0x96a98787, 0x97998787, 0x97988887,
  0x69979877, 0x6997a857, 0x59a6b757, 0x4aa5d736, 0x5aa5c747, 0x6a96b757, 0x7996a867, 0x79879878,
  0x99779888, 0x9976a798, 0x9a66a897, 0xaa55c797, 0xaa56b797, 0xa966a897, 0x99679898, 0x98788898,
  0x97799778, 0x976a9867, 0xa66aa758, 0xa55bb747, 0xa56aa857, 0x966a9868, 0x967a8878, 0x87898878,
  0x77978997, 0x76a69898, 0x66a698a7, 0x55b5a8a7, 0x56a698a8, 0x66a788a8, 0x67a78898, 0x78978898,
  0x79798879, 0x6a6a8878, 0x6a6a8968, 0x5b5b9858, 0x6a6b8868, 0x6a7a8868, 0x7a798878, 0x89798878,
  0x97989688, 0xa6a7a678, 0xa6a7b479, 0xb5b6d368, 0xa6b6c468, 0xa7a6b578, 0xa797a678, 0x97979788,
  0x79879976, 0x6a77a876, 0x6a77a974, 0x5b66c963, 0x6b66b974, 0x7a67a975, 0x79779986, 0x79788987,
  0x98779889, 0xa7779988, 0xa776a979, 0xb666b979, 0xb667a979, 0xa6779989, 0x97788989, 0x97888889,
  0x877a8788, 0x777a9679, 0x776b9589, 0x666ca479, 0x667b9589, 0x677b8689, 0x778a8689, 0x78898788,
  0x77a78987, 0x77a78996, 0x76b78a85, 0x66c69a84, 0x67b78a85, 0x77b78986, 0x78a78986, 0x88978987,
  0x7a789779, 0x7a78a759, 0x6b77b65a, 0x6c67d53a, 0x7b77c54a, 0x7b77b659, 0x8a77a769, 0x89789779,
  0xa7889787, 0xa787a697, 0xb778a696, 0xc677c595, 0xb777b695, 0xb777a796, 0xa7789797, 0x97888897,
  0x78879977, 0x78789a66, 0x7787aa56, 0x6777bb45, 0x7777ab56, 0x77789a67, 0x77888a77, 0x78888978,
  0x88788899, 0x8787979a, 0x787797aa, 0x7777a6ab, 0x777896ab, 0x778887aa, 0x7888879a, 0x88888799,
  0x878a8778, 0x787b8777, 0x877c8767, 0x777d9656, 0x778c8766, 0x788b8767, 0x888a8777, 0x88898877,
  0x78a69887, 0x87b5a877, 0x77c4b777, 0x77d2d766, 0x78c3c767, 0x88b4b777, 0x88a5a877, 0x88969888,
  0x8a689878, 0x7b58a778, 0x7c48a877, 0x7d28c767, 0x8c38b777, 0x8b48a877, 0x8a589888, 0x89698888,
  0xa6889788, 0xb5889887, 0xc488a778, 0xd288b777, 0xc388a877, 0xb4889888, 0xa5898888, 0x96988888,
  0x68888987, 0x58889878, 0x48889887, 0x2888a877, 0x38889888, 0x48898888, 0x58988888, 0x69888888
]
def Wpows (k : Fin 30) : Mat8 :=
  Matrix.of fun r c => unpackRow8 (wPowRows.getD (k.1 * 8 + r.1) 0) c

def cent60 (i : Fin 60) : Mat8 :=
  let k : Fin 30 := ⟨i.1 % 30, Nat.mod_lt _ (by decide)⟩
  if i.1 < 30 then Wpows k else -Wpows k

private lemma W_iso_base : Wᵀ * E8 * W = E8 := by decide
private lemma Wpows_zero : Wpows 0 = 1 := by decide
private lemma Wpows_succ (k : Fin 29) : Wpows ⟨k.1 + 1, by omega⟩ = W * Wpows ⟨k.1, by omega⟩ := by
  revert k; decide +kernel

private lemma Wpows_eq_pow (k : Fin 30) : Wpows k = W ^ k.1 := by
  rcases k with ⟨n, hn⟩
  induction n with
  | zero => exact Wpows_zero
  | succ m ih =>
    have hm : m < 29 := by omega
    have h1 := Wpows_succ ⟨m, hm⟩
    have h2 := ih (by omega)
    rw [h1, h2, pow_succ']

private lemma pow_comm_W (n : ℕ) : W ^ n * W = W * W ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    calc W ^ (m + 1) * W = (W ^ m * W) * W := by rw [pow_succ]
      _ = (W * W ^ m) * W := by rw [ih]
      _ = W * (W ^ m * W) := Matrix.mul_assoc _ _ _
      _ = W * W ^ (m + 1) := by rw [← pow_succ]

private lemma pow_iso_E8 (n : ℕ) : (W ^ n)ᵀ * E8 * (W ^ n) = E8 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.transpose_mul]
    calc (W ^ m)ᵀ * Wᵀ * E8 * (W * W ^ m)
        = (W ^ m)ᵀ * (Wᵀ * E8 * W) * W ^ m := by simp only [Matrix.mul_assoc]
      _ = (W ^ m)ᵀ * E8 * W ^ m := by rw [W_iso_base]
      _ = E8 := ih

def u60Key : Fin 8 → ℤ := ![-95, -285, 445, -488, 339, -474, -415, 221]
def v60Key : Fin 8 → ℤ := ![-457, -424, 328, 391, -80, -303, 162, 167]
def key60 (i : Fin 60) : ℤ := u60Key ⬝ᵥ (cent60 i *ᵥ v60Key)
def perm60Arr : List Nat := [17, 11, 27, 21, 7, 23, 34, 1, 2, 3, 54, 26, 12, 13, 5, 44, 6, 22, 8, 49, 15, 16, 18, 40, 39, 25, 28, 30, 20, 59, 29, 50, 0, 58, 55, 9, 10, 48, 46, 45, 19, 38, 52, 36, 14, 35, 43, 42, 56, 24, 33, 32, 31, 4, 53, 37, 51, 57, 41, 47]
def invPerm60Arr : List Nat := [32, 7, 8, 9, 53, 14, 16, 4, 18, 35, 36, 1, 12, 13, 44, 20, 21, 0, 22, 40, 28, 3, 17, 5, 49, 25, 11, 2, 26, 30, 27, 52, 51, 50, 6, 45, 43, 55, 41, 24, 23, 58, 47, 46, 15, 39, 38, 59, 37, 19, 31, 56, 42, 54, 10, 34, 48, 57, 33, 29]
def perm60 (i : Fin 60) : Fin 60 := ⟨(perm60Arr.getD i.1 0) % 60, Nat.mod_lt _ (by decide)⟩
def invPerm60 (i : Fin 60) : Fin 60 := ⟨(invPerm60Arr.getD i.1 0) % 60, Nat.mod_lt _ (by decide)⟩
private lemma perm60_surj (i : Fin 60) : perm60 (invPerm60 i) = i := by revert i; decide +kernel
private lemma key60_strict : ∀ k : Fin 59, key60 (perm60 k.castSucc) < key60 (perm60 k.succ) := by decide +kernel

theorem sixty_centraliser_elements :
    (∀ i j : Fin 60, i ≠ j → cent60 i ≠ cent60 j) ∧
    (∀ i : Fin 60, cent60 i * W = W * cent60 i ∧ (cent60 i)ᵀ * E8 * cent60 i = E8) ∧
    W15 = sGamma := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · intro i j hij hmat
    have hm : StrictMono (fun k : Fin 60 => key60 (perm60 k)) := Fin.strictMono_iff_lt_succ.mpr key60_strict
    have hi := perm60_surj i; have hj := perm60_surj j
    have hab : invPerm60 i ≠ invPerm60 j := fun h => hij (by rw [← hi, ← hj, h])
    exact hab (hm.injective (by simp [key60, hi, hj, hmat]))
  · intro i
    let k : Fin 30 := ⟨i.1 % 30, Nat.mod_lt _ (by decide)⟩
    have hk : Wpows k = W ^ k.1 := Wpows_eq_pow k
    by_cases h : i.1 < 30
    · have hc : cent60 i = W ^ k.1 := by simp [cent60, h, hk, k]
      rw [hc]; exact ⟨pow_comm_W k.1, pow_iso_E8 k.1⟩
    · have hc : cent60 i = -W ^ k.1 := by simp [cent60, h, hk, k]
      rw [hc]
      exact ⟨by rw [Matrix.neg_mul, Matrix.mul_neg, pow_comm_W k.1],
             by simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, pow_iso_E8 k.1]⟩

def Q1_30 : Mat8 :=
  ![![-6, -9, -6, 18, -3, -3, -3, -3],
    ![-12, -18, -12, 36, -6, -6, -6, -6],
    ![-16, -24, -16, 48, -8, -8, -8, -8],
    ![-30, -45, -30, 90, -15, -15, -15, -15],
    ![-20, -30, -20, 60, -10, -10, -10, -10],
    ![-12, -18, -12, 36, -6, -6, -6, -6],
    ![-6, -9, -6, 18, -3, -3, -3, -3],
    ![-2, -3, -2, 6, -1, -1, -1, -1]]
def Qm1_30 : Mat8 :=
  ![![0, 15, 0, 0, -15, 15, -15, 15],
    ![0, 30, 0, 0, -30, 30, -30, 30],
    ![0, 30, 0, 0, -30, 30, -30, 30],
    ![0, 45, 0, 0, -45, 45, -45, 45],
    ![0, 30, 0, 0, -30, 30, -30, 30],
    ![0, 30, 0, 0, -30, 30, -30, 30],
    ![0, 15, 0, 0, -15, 15, -15, 15],
    ![0, 15, 0, 0, -15, 15, -15, 15]]
def Q3_30 : Mat8 :=
  ![![30, 0, 0, 0, 0, -30, 30, 0],
    ![30, 0, 0, 0, 0, -30, 30, 0],
    ![40, 0, 10, 0, -10, -40, 50, -10],
    ![60, 0, 0, 0, 0, -60, 60, 0],
    ![50, 0, -10, 0, 10, -50, 40, 10],
    ![30, 0, 0, 0, 0, -30, 30, 0],
    ![30, 0, 0, 0, 0, -30, 30, 0],
    ![20, 0, -10, 0, 10, -20, 10, 10]]
def Q5_30 : Mat8 :=
  ![![6, -6, 6, -18, 18, 18, -12, -12],
    ![-18, 18, 12, -36, 36, 6, 6, -24],
    ![-24, -6, 36, -48, 48, 18, -12, -12],
    ![-30, 0, 30, -60, 60, 30, 0, -30],
    ![-30, 0, 30, -60, 60, 30, 0, -30],
    ![-18, -12, 12, -36, 36, 36, 6, -24],
    ![-24, -6, 6, -18, 18, 18, 18, -12],
    ![-18, -12, 12, -6, 6, 6, 6, 6]]

def W2_mat : Mat8 := Wpows 2
def W3_mat : Mat8 := Wpows 3
def W4_mat : Mat8 := Wpows 4

theorem W_charpoly_and_projectors :
    Q1_30 + Qm1_30 + Q3_30 + Q5_30 = (30 : ℤ) • 1 ∧
    Q1_30 * Q1_30 = (30 : ℤ) • Q1_30 ∧ Qm1_30 * Qm1_30 = (30 : ℤ) • Qm1_30 ∧
    Q3_30 * Q3_30 = (30 : ℤ) • Q3_30 ∧ Q5_30 * Q5_30 = (30 : ℤ) • Q5_30 ∧
    Q1_30 * Qm1_30 = 0 ∧ Q1_30 * Q3_30 = 0 ∧ Q1_30 * Q5_30 = 0 ∧
    Qm1_30 * Q3_30 = 0 ∧ Qm1_30 * Q5_30 = 0 ∧ Q3_30 * Q5_30 = 0 ∧
    (W - 1) * Q1_30 = 0 ∧ (W + 1) * Qm1_30 = 0 ∧
    (W * W + W + 1) * Q3_30 = 0 ∧ (W ^ 4 + W ^ 3 + W ^ 2 + W + 1) * Q5_30 = 0 ∧
    Q1_30.trace = 30 ∧ Qm1_30.trace = 30 ∧ Q3_30.trace = 60 ∧ Q5_30.trace = 120 := by
  have h2 : W ^ 2 = W2_mat := (Wpows_eq_pow 2).symm
  have h3 : W ^ 3 = W3_mat := (Wpows_eq_pow 3).symm
  have h4 : W ^ 4 = W4_mat := (Wpows_eq_pow 4).symm
  rw [h4, h3, h2]
  decide +kernel

-- Cyclic vector e7 proof for commutant_is_poly_in_W
def WQ : Matrix (Fin 8) (Fin 8) ℚ := W.map (Int.castRingHom ℚ)
def e7Vec : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1]
def e7Q : Fin 8 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 1]
def Vcyc : Mat8 :=
  ![![0, 0, 0, 0, 1, -2, 0, 1],
    ![0, 0, 0, 0, 1, -3, 1, 0],
    ![0, 0, 0, 0, 1, -3, 0, 1],
    ![0, 0, 0, 0, 1, -5, 1, 1],
    ![0, 0, 0, 1, 0, -4, 1, 1],
    ![0, 0, 1, 0, 0, -3, 1, 1],
    ![0, 1, 0, 0, 0, -2, 1, 1],
    ![1, 0, 0, 0, 0, -1, 1, 0]]
def VcycInv : Mat8 :=
  ![![-1, 0, 2, -1, 0, 0, 0, 1],
    ![-2, 1, 3, -2, 0, 0, 1, 0],
    ![-1, 1, 2, -2, 0, 1, 0, 0],
    ![0, 1, 1, -2, 1, 0, 0, 0],
    ![1, 1, 0, -1, 0, 0, 0, 0],
    ![1, 0, -1, 0, 0, 0, 0, 0],
    ![2, 0, -3, 1, 0, 0, 0, 0],
    ![2, -1, -2, 1, 0, 0, 0, 0]]
def VcycQ : Matrix (Fin 8) (Fin 8) ℚ := Vcyc.map (Int.castRingHom ℚ)
def VcycInvQ : Matrix (Fin 8) (Fin 8) ℚ := VcycInv.map (Int.castRingHom ℚ)

private lemma Vcyc_inv_check : Vcyc * VcycInv = 1 := by decide
private lemma Vcyc_cols : ∀ k : Fin 8, (fun r => Vcyc r k) = (Wpows ⟨k.1, by omega⟩) *ᵥ e7Vec := by decide

private lemma WQ_pow_map (n : ℕ) : WQ ^ n = (W ^ n).map (Int.castRingHom ℚ) := by
  induction n with
  | zero =>
    ext i j
    simp [WQ, Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    ext i j
    simp only [WQ, Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom]
    push_cast
    rfl

theorem commutant_is_poly_in_W (M : Matrix (Fin 8) (Fin 8) ℚ) (hcomm : M * WQ = WQ * M) :
    ∃ c : Fin 8 → ℚ, M = ∑ k : Fin 8, c k • WQ ^ k.1 := by
  let c : Fin 8 → ℚ := VcycInvQ *ᵥ (M *ᵥ e7Q)
  refine ⟨c, ?_⟩
  let P : Matrix (Fin 8) (Fin 8) ℚ := ∑ k : Fin 8, c k • WQ ^ k.1
  let R := M - P
  have hVinv : VcycQ * VcycInvQ = 1 := by
    ext i j
    have h := congrFun (congrFun Vcyc_inv_check i) j
    simp only [VcycQ, VcycInvQ, Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.one_apply] at h ⊢
    exact_mod_cast h
  have hVcol : ∀ k : Fin 8, (fun r => VcycQ r k) = (WQ ^ k.1) *ᵥ e7Q := by
    intro k; ext r
    have hk := congrFun (Vcyc_cols k) r
    have he7 : ∀ x : Fin 8, e7Q x = (e7Vec x : ℚ) := by intro x; fin_cases x <;> rfl
    have hwk := congrArg (fun M : Mat8 => (M *ᵥ e7Vec) r) (Wpows_eq_pow ⟨k.1, by omega⟩)
    rw [← hk] at hwk
    simp only [VcycQ, WQ_pow_map, Matrix.map_apply, Int.coe_castRingHom, mulVec, dotProduct, he7] at hwk ⊢
    exact_mod_cast hwk
  have hPe7 : P *ᵥ e7Q = VcycQ *ᵥ c := by
    ext r
    simp only [P, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := congrFun (hVcol k) r
    simp only [mulVec, dotProduct] at hk
    simp_rw [mul_assoc, ← Finset.mul_sum, ← hk]
    ring
  have hRe7 : R *ᵥ e7Q = 0 := by
    simp only [R, Matrix.sub_mulVec, hPe7, c, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hVinv, Matrix.one_mul, sub_self]
  have hWQ_pow : ∀ n : ℕ, WQ ^ n * WQ = WQ * WQ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      calc WQ ^ (m + 1) * WQ = (WQ ^ m * WQ) * WQ := by rw [pow_succ]
        _ = (WQ * WQ ^ m) * WQ := by rw [ih]
        _ = WQ * (WQ ^ m * WQ) := Matrix.mul_assoc _ _ _
        _ = WQ * WQ ^ (m + 1) := by rw [← pow_succ]
  have hcomm_pow : ∀ n : ℕ, R * WQ ^ n = WQ ^ n * R := by
    intro n
    have hRcomm : R * WQ = WQ * R := by
      have hPcomm : P * WQ = WQ * P := by
        simp only [P, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
        refine Finset.sum_congr rfl fun k _ => by rw [hWQ_pow k.1]
      simp only [R, sub_mul, mul_sub, hcomm, hPcomm]
    induction n with
    | zero => simp
    | succ m ih => calc R * WQ ^ (m + 1) = R * (WQ ^ m * WQ) := by rw [pow_succ]
      _ = (R * WQ ^ m) * WQ := by rw [Matrix.mul_assoc]
      _ = (WQ ^ m * R) * WQ := by rw [ih]
      _ = WQ ^ m * (R * WQ) := by rw [Matrix.mul_assoc]
      _ = WQ ^ m * (WQ * R) := by rw [hRcomm]
      _ = WQ ^ (m + 1) * R := by rw [← Matrix.mul_assoc, ← pow_succ]
  have hRV : R * VcycQ = 0 := by
    ext r k
    have hcol : (R * VcycQ) r k = (R *ᵥ (fun x => VcycQ x k)) r := rfl
    rw [hcol, hVcol k, Matrix.mulVec_mulVec, hcomm_pow k.1, ← Matrix.mulVec_mulVec, hRe7, Matrix.mulVec_zero]
    rfl
  have hR0 : R = 0 := calc R = R * 1 := (Matrix.mul_one R).symm
    _ = R * (VcycQ * VcycInvQ) := by rw [hVinv]
    _ = (R * VcycQ) * VcycInvQ := (Matrix.mul_assoc _ _ _).symm
    _ = 0 := by rw [hRV, Matrix.zero_mul]
  exact sub_eq_zero.mp hR0

-- 240 candidates check (with precomputed Q3_rot, Q5_rot)
def Q3_rotList : List Mat8 := [
  ![![30, 0, 0, 0, 0, -30, 30, 0],
    ![30, 0, 0, 0, 0, -30, 30, 0],
    ![40, 0, 10, 0, -10, -40, 50, -10],
    ![60, 0, 0, 0, 0, -60, 60, 0],
    ![50, 0, -10, 0, 10, -50, 40, 10],
    ![30, 0, 0, 0, 0, -30, 30, 0],
    ![30, 0, 0, 0, 0, -30, 30, 0],
    ![20, 0, -10, 0, 10, -20, 10, 10]],
  ![![0, 0, -30, 0, 30, 0, -30, 30],
    ![0, 0, -30, 0, 30, 0, -30, 30],
    ![10, 0, -50, 0, 50, -10, -40, 50],
    ![0, 0, -60, 0, 60, 0, -60, 60],
    ![-10, 0, -40, 0, 40, 10, -50, 40],
    ![0, 0, -30, 0, 30, 0, -30, 30],
    ![0, 0, -30, 0, 30, 0, -30, 30],
    ![-10, 0, -10, 0, 10, 10, -20, 10]],
  ![![-30, 0, 30, 0, -30, 30, 0, -30],
    ![-30, 0, 30, 0, -30, 30, 0, -30],
    ![-50, 0, 40, 0, -40, 50, -10, -40],
    ![-60, 0, 60, 0, -60, 60, 0, -60],
    ![-40, 0, 50, 0, -50, 40, 10, -50],
    ![-30, 0, 30, 0, -30, 30, 0, -30],
    ![-30, 0, 30, 0, -30, 30, 0, -30],
    ![-10, 0, 20, 0, -20, 10, 10, -20]]
]
def Q5_rotList : List Mat8 := [
  ![![6, -6, 6, -18, 18, 18, -12, -12],
    ![-18, 18, 12, -36, 36, 6, 6, -24],
    ![-24, -6, 36, -48, 48, 18, -12, -12],
    ![-30, 0, 30, -60, 60, 30, 0, -30],
    ![-30, 0, 30, -60, 60, 30, 0, -30],
    ![-18, -12, 12, -36, 36, 36, 6, -24],
    ![-24, -6, 6, -18, 18, 18, 18, -12],
    ![-18, -12, 12, -6, 6, 6, 6, 6]],
  ![![6, -6, -24, 12, -12, 18, 18, -12],
    ![12, -42, -18, 24, -24, 36, 6, 6],
    ![36, -36, -54, 42, -42, 48, 18, -12],
    ![30, -60, -60, 60, -60, 60, 30, 0],
    ![30, -60, -60, 60, -60, 60, 30, 0],
    ![12, -42, -48, 54, -54, 36, 36, 6],
    ![6, -36, -24, 42, -42, 18, 18, 18],
    ![12, -12, -18, 24, -24, 6, 6, 6]],
  ![![-24, -6, 6, 12, -12, -12, 18, 18],
    ![-18, 18, -18, 24, -24, -24, 36, 6],
    ![-54, 24, 6, 12, -12, -42, 48, 18],
    ![-60, 30, 0, 30, -30, -60, 60, 30],
    ![-60, 30, 0, 30, -30, -60, 60, 30],
    ![-48, 18, 12, 24, -24, -54, 36, 36],
    ![-24, 24, 6, 12, -12, -42, 18, 18],
    ![-18, 18, 12, -6, 6, -24, 6, 6]],
  ![![6, -6, 6, 12, -12, -12, -12, 18],
    ![-18, -12, 42, -6, 6, -24, -24, 36],
    ![6, -36, 36, 12, -12, -12, -42, 48],
    ![0, -30, 60, 0, 0, -30, -60, 60],
    ![0, -30, 60, 0, 0, -30, -60, 60],
    ![12, -12, 42, -6, 6, -24, -54, 36],
    ![6, -6, 36, -18, 18, -12, -42, 18],
    ![12, -12, 12, -6, 6, 6, -24, 6]],
  ![![6, 24, 6, -18, 18, -12, -12, -12],
    ![42, 18, -18, -6, 6, 6, -24, -24],
    ![36, 54, -24, -18, 18, -12, -12, -42],
    ![60, 60, -30, -30, 30, 0, -30, -60],
    ![60, 60, -30, -30, 30, 0, -30, -60],
    ![42, 48, -18, -36, 36, 6, -24, -54],
    ![36, 24, -24, -18, 18, 18, -12, -42],
    ![12, 18, -18, -6, 6, 6, 6, -24]]
]
def Q3_rot (j : Fin 3) : Mat8 := Q3_rotList.get (j.cast (by decide))
def Q5_rot (k : Fin 5) : Mat8 := Q5_rotList.get (k.cast (by decide))
private lemma Q3_rot_eq (j : Fin 3) : Q3_rot j = Wpows ⟨j.1, by omega⟩ * Q3_30 := by revert j; decide +kernel
private lemma Q5_rot_eq (k : Fin 5) : Q5_rot k = Wpows ⟨k.1, by omega⟩ * Q5_30 := by revert k; decide +kernel

def candSpec (i : Fin 240) : ℤ × ℤ × ℤ × Fin 3 × ℤ × Fin 5 :=
  let s1 : ℤ := if i.1 / 120 = 0 then 1 else -1
  let s2 : ℤ := if (i.1 / 60) % 2 = 0 then 1 else -1
  let s3 : ℤ := if (i.1 / 30) % 2 = 0 then 1 else -1
  let j3 : Fin 3 := ⟨(i.1 / 10) % 3, Nat.mod_lt _ (by decide)⟩
  let s5 : ℤ := if (i.1 / 5) % 2 = 0 then 1 else -1
  let k5 : Fin 5 := ⟨i.1 % 5, Nat.mod_lt _ (by decide)⟩
  (s1, s2, s3, j3, s5, k5)

def cand30 (i : Fin 240) : Mat8 :=
  let (s1, s2, s3, j3, s5, k5) := candSpec i
  s1 • Q1_30 + s2 • Qm1_30 + s3 • (Wpows ⟨j3.1, by omega⟩ * Q3_30) + s5 • (Wpows ⟨k5.1, by omega⟩ * Q5_30)

def cand30Fast (i : Fin 240) : Mat8 :=
  let (s1, s2, s3, j3, s5, k5) := candSpec i
  s1 • Q1_30 + s2 • Qm1_30 + s3 • Q3_rot j3 + s5 • Q5_rot k5

private lemma cand30_eq_fast (i : Fin 240) : cand30 i = cand30Fast i := by
  simp only [cand30, cand30Fast, Q3_rot_eq, Q5_rot_eq]

def isInt30 (M : Mat8) : Bool := (List.finRange 8).all fun r => (List.finRange 8).all fun c => decide (M r c % 30 = 0)
def int60Indices : List (Fin 240) := [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 60, 61, 62, 63, 64, 70, 71, 72, 73, 74, 80, 81, 82, 83, 84, 155, 156, 157, 158, 159, 165, 166, 167, 168, 169, 175, 176, 177, 178, 179, 215, 216, 217, 218, 219, 225, 226, 227, 228, 229, 235, 236, 237, 238, 239]

private lemma cand_chunk0 (k : Fin 20) :
    let i : Fin 240 := ⟨0 + k.1, by omega⟩
    cand30Fast i * W = W * cand30Fast i ∧ (cand30Fast i)ᵀ * E8 * cand30Fast i = (900 : ℤ) • E8 ∧
    (isInt30 (cand30Fast i) = decide (i ∈ int60Indices)) := by
  revert k; decide +kernel

private lemma cand_chunk1 (k : Fin 20) :
    let i : Fin 240 := ⟨20 + k.1, by omega⟩
    cand30Fast i * W = W * cand30Fast i ∧ (cand30Fast i)ᵀ * E8 * cand30Fast i = (900 : ℤ) • E8 ∧
    (isInt30 (cand30Fast i) = decide (i ∈ int60Indices)) := by
  revert k; decide +kernel

private lemma cand_chunk2 (k : Fin 20) :
    let i : Fin 240 := ⟨40 + k.1, by omega⟩
    cand30Fast i * W = W * cand30Fast i ∧ (cand30Fast i)ᵀ * E8 * cand30Fast i = (900 : ℤ) • E8 ∧
    (isInt30 (cand30Fast i) = decide (i ∈ int60Indices)) := by
  revert k; decide +kernel

private lemma cand_chunk3 (k : Fin 20) :
    let i : Fin 240 := ⟨60 + k.1, by omega⟩
    cand30Fast i * W = W * cand30Fast i ∧ (cand30Fast i)ᵀ * E8 * cand30Fast i = (900 : ℤ) • E8 ∧
    (isInt30 (cand30Fast i) = decide (i ∈ int60Indices)) := by
  revert k; decide +kernel

private lemma cand_chunk4 (k : Fin 20) :
    let i : Fin 240 := ⟨80 + k.1, by omega⟩
    cand30Fast i * W = W * cand30Fast i ∧ (cand30Fast i)ᵀ * E8 * cand30Fast i = (900 : ℤ) • E8 ∧
    (isInt30 (cand30Fast i) = decide (i ∈ int60Indices)) := by
  revert k; decide +kernel

private lemma cand_chunk5 (k : Fin 20) :
    let i : Fin 240 := ⟨100 + k.1, by omega⟩
    cand30Fast i * W = W * cand30Fast i ∧ (cand30Fast i)ᵀ * E8 * cand30Fast i = (900 : ℤ) • E8 ∧
    (isInt30 (cand30Fast i) = decide (i ∈ int60Indices)) := by
  revert k; decide +kernel

private lemma cand_chunk6 (k : Fin 20) :
    let i : Fin 240 := ⟨120 + k.1, by omega⟩
    cand30Fast i * W = W * cand30Fast i ∧ (cand30Fast i)ᵀ * E8 * cand30Fast i = (900 : ℤ) • E8 ∧
    (isInt30 (cand30Fast i) = decide (i ∈ int60Indices)) := by
  revert k; decide +kernel

private lemma cand_chunk7 (k : Fin 20) :
    let i : Fin 240 := ⟨140 + k.1, by omega⟩
    cand30Fast i * W = W * cand30Fast i ∧ (cand30Fast i)ᵀ * E8 * cand30Fast i = (900 : ℤ) • E8 ∧
    (isInt30 (cand30Fast i) = decide (i ∈ int60Indices)) := by
  revert k; decide +kernel

private lemma cand_chunk8 (k : Fin 20) :
    let i : Fin 240 := ⟨160 + k.1, by omega⟩
    cand30Fast i * W = W * cand30Fast i ∧ (cand30Fast i)ᵀ * E8 * cand30Fast i = (900 : ℤ) • E8 ∧
    (isInt30 (cand30Fast i) = decide (i ∈ int60Indices)) := by
  revert k; decide +kernel

private lemma cand_chunk9 (k : Fin 20) :
    let i : Fin 240 := ⟨180 + k.1, by omega⟩
    cand30Fast i * W = W * cand30Fast i ∧ (cand30Fast i)ᵀ * E8 * cand30Fast i = (900 : ℤ) • E8 ∧
    (isInt30 (cand30Fast i) = decide (i ∈ int60Indices)) := by
  revert k; decide +kernel

private lemma cand_chunk10 (k : Fin 20) :
    let i : Fin 240 := ⟨200 + k.1, by omega⟩
    cand30Fast i * W = W * cand30Fast i ∧ (cand30Fast i)ᵀ * E8 * cand30Fast i = (900 : ℤ) • E8 ∧
    (isInt30 (cand30Fast i) = decide (i ∈ int60Indices)) := by
  revert k; decide +kernel

private lemma cand_chunk11 (k : Fin 20) :
    let i : Fin 240 := ⟨220 + k.1, by omega⟩
    cand30Fast i * W = W * cand30Fast i ∧ (cand30Fast i)ᵀ * E8 * cand30Fast i = (900 : ℤ) • E8 ∧
    (isInt30 (cand30Fast i) = decide (i ∈ int60Indices)) := by
  revert k; decide +kernel

private lemma cand_all (c : Fin 12) (k : Fin 20) :
    let i : Fin 240 := ⟨20 * c.1 + k.1, by omega⟩
    cand30Fast i * W = W * cand30Fast i ∧ (cand30Fast i)ᵀ * E8 * cand30Fast i = (900 : ℤ) • E8 ∧
    (isInt30 (cand30Fast i) = decide (i ∈ int60Indices)) := by
  match c with
  | ⟨0, _⟩ => exact cand_chunk0 k
  | ⟨1, _⟩ => exact cand_chunk1 k
  | ⟨2, _⟩ => exact cand_chunk2 k
  | ⟨3, _⟩ => exact cand_chunk3 k
  | ⟨4, _⟩ => exact cand_chunk4 k
  | ⟨5, _⟩ => exact cand_chunk5 k
  | ⟨6, _⟩ => exact cand_chunk6 k
  | ⟨7, _⟩ => exact cand_chunk7 k
  | ⟨8, _⟩ => exact cand_chunk8 k
  | ⟨9, _⟩ => exact cand_chunk9 k
  | ⟨10, _⟩ => exact cand_chunk10 k
  | ⟨11, _⟩ => exact cand_chunk11 k

theorem candidates_240_exact_60 :
    int60Indices.length = 60 ∧ int60Indices.Nodup ∧
    (∀ i : Fin 240, cand30 i * W = W * cand30 i ∧ (cand30 i)ᵀ * E8 * cand30 i = (900 : ℤ) • E8 ∧
      (isInt30 (cand30 i) = decide (i ∈ int60Indices))) ∧
    (∀ j : Fin 60, ∃ i ∈ int60Indices, cand30 i = (30 : ℤ) • cent60 j) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i
    rw [cand30_eq_fast i]
    have hi : (⟨20 * (i.1 / 20) + i.1 % 20, by omega⟩ : Fin 240) = i := Fin.ext (Nat.div_add_mod i.1 20)
    rw [← hi]
    exact cand_all ⟨i.1 / 20, by omega⟩ ⟨i.1 % 20, Nat.mod_lt i.1 (by decide)⟩
  · simp_rw [cand30_eq_fast]
    decide +kernel

#print axioms sixty_centraliser_elements
#print axioms W_charpoly_and_projectors
#print axioms commutant_is_poly_in_W
#print axioms candidates_240_exact_60

end Physics.Tick.TheCentraliserOfTheTurn
