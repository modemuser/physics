import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# The half in the tick

**Records:** CRY-1234
**Shows:**
- `g_multiplicities`, `g_sq_sum`, `g_sq_mean`: `g(a) = pair (W *ᵥ a) theta` takes `-2, -1, 0, 1, 2` on `1, 56, 126, 56, 1` of the `240` roots in `rl`, `∑ g^2 = 120`, and the mean of `g^2` is `1/2`.
- `two_design_of_gram_eq`: for any symmetric `r × r` matrix `C` and root list `Φ` whose outer-product sum `(C a)(C a)^T` equals `(2 * h) • C`, `∑_{a ∈ Φ} ⟨a, v⟩^2 = 2 * h * ⟨v, v⟩` holds for ALL integer vectors `v : Fin r → ℤ`.
- `two_design_A`, `two_design_D`, `two_design_E6`, `two_design_E7`, `two_design_E8`: the universal identity `∑_{a ∈ Φ} ⟨a, v⟩^2 = 2 * h * ⟨v, v⟩` and `|Φ| = rank * h` hold on all `16` explicit systems `A_1..A_8`, `D_4..D_8`, `E_6`, `E_7`, `E_8`, giving mean `4 / rank` when `⟨v, v⟩ = 2`, and `mean_eq_half_iff_rank8`: `(4.
- `clock_sums_S`, `plane_eq`, `plane_witnesses`: `S_2 = 3`, `S_3 = -2`, `S_5 = -8` (sum of `ω(a) - 1/2` over roots feeling each clock), the plane equivalence `a * S_2 + b * S_3 + c * S_5 = 0 ↔ 3 * a - 2 * b - 8 * c = 0`, and `(2, 3, 0)`, `(8, 0, 3)` on it.
**Does not show:**
- `E8Storeys.E8`, `Roof.pair`, `ThreeAndFamilies.rl` (`240` E8 roots).
- `TickIsThreeClocks.W`, `theta`, `P2_30`, `P3_30`, `P5_30` (outward reflection order).
- Explicit Cartan matrices and root generators for `A_1..A_8`, `D_4..D_8`, `E_6`, `E_7`.
- The per-ring formula with the pieces over `ℚ(√5)` (`A2 EmptyTicksOfARing` treats the rational total `P_5`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.HalfInTheTick

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W theta P2_30 P3_30 P5_30)

set_option maxHeartbeats 4000000

abbrev Vec8 := Fin 8 → ℤ
abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ

def mulVec8 (M : Mat8) (v : Vec8) : Vec8
  | r => M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2 + M r 3 * v 3 +
         M r 4 * v 4 + M r 5 * v 5 + M r 6 * v 6 + M r 7 * v 7

private lemma mulVec8_eq (M : Mat8) (v : Vec8) : M *ᵥ v = mulVec8 M v := by
  ext r; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mulVec8]; ring

def pair8 (u v : Vec8) : ℤ :=
  ∑ i : Fin 8, u i * (E8 i 0 * v 0 + E8 i 1 * v 1 + E8 i 2 * v 2 + E8 i 3 * v 3 +
                      E8 i 4 * v 4 + E8 i 5 * v 5 + E8 i 6 * v 6 + E8 i 7 * v 7)

private lemma pair_eq_pair8 (u v : Vec8) : pair u v = pair8 u v := by
  simp only [pair, pair8]
  apply Finset.sum_congr rfl; intro i _
  congr 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

/-- The tick's bit `g(a) = ⟨W a, θ⟩`. -/
def g (a : Vec8) : ℤ := pair (W *ᵥ a) theta
def gFast (a : Vec8) : ℤ := pair8 (mulVec8 W a) theta

private lemma g_eq_gFast (a : Vec8) : g a = gFast a := by
  simp only [g, gFast, mulVec8_eq, pair_eq_pair8]

/-! ## §1 Multiplicities, sum of squares, and mean `1/2` on E8 -/

theorem g_multiplicities :
    rl.length = 240 ∧
    (rl.filter fun a => g a == -2).length = 1 ∧
    (rl.filter fun a => g a == -1).length = 56 ∧
    (rl.filter fun a => g a == 0).length = 126 ∧
    (rl.filter fun a => g a == 1).length = 56 ∧
    (rl.filter fun a => g a == 2).length = 1 := by
  have h240 : rl.length = 240 := by decide +kernel
  have hm2 : (rl.filter fun a => gFast a == -2).length = 1 := by decide +kernel
  have hm1 : (rl.filter fun a => gFast a == -1).length = 56 := by decide +kernel
  have h0  : (rl.filter fun a => gFast a == 0).length = 126 := by decide +kernel
  have hp1 : (rl.filter fun a => gFast a == 1).length = 56 := by decide +kernel
  have hp2 : (rl.filter fun a => gFast a == 2).length = 1 := by decide +kernel
  have hf : ∀ v : ℤ, (rl.filter fun a => g a == v) = (rl.filter fun a => gFast a == v) := by
    intro v
    exact List.filter_congr fun a _ => by rw [g_eq_gFast]
  refine ⟨h240, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf (-2)]; exact hm2
  · rw [hf (-1)]; exact hm1
  · rw [hf 0]; exact h0
  · rw [hf 1]; exact hp1
  · rw [hf 2]; exact hp2

theorem g_sq_sum : (rl.map fun a => (g a) ^ 2).sum = 120 := by
  have h : (rl.map fun a => (gFast a) ^ 2).sum = 120 := by decide +kernel
  have hc : (rl.map fun a => (g a) ^ 2) = (rl.map fun a => (gFast a) ^ 2) :=
    List.map_congr_left fun a _ => by rw [g_eq_gFast]
  rw [hc]; exact h

theorem g_sq_mean :
    ((rl.map fun a => ((g a : ℚ) ^ 2)).sum) / (rl.length : ℚ) = 1 / 2 := by
  have hs : (rl.map fun a => ((g a : ℚ) ^ 2)).sum = (120 : ℚ) := by
    have hz := congrArg (Int.cast : ℤ → ℚ) g_sq_sum
    rw [Int.cast_list_sum, List.map_map] at hz
    convert hz using 2
    ext a; rfl
  have hl : (rl.length : ℚ) = 240 := by
    have : rl.length = 240 := by decide +kernel
    exact_mod_cast this
  rw [hs, hl]
  norm_num

/-! ## §2 Universal 2-design lemma `∑ ⟨a, v⟩² = 2 h ⟨v, v⟩` -/

def bil {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (u v : Fin r → ℤ) : ℤ :=
  u ⬝ᵥ (C *ᵥ v)

def outerSum {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (Φ : List (Fin r → ℤ)) :
    Matrix (Fin r) (Fin r) ℤ :=
  Φ.foldl (fun M a => M + Matrix.of fun i j => (C *ᵥ a) i * (C *ᵥ a) j) 0

private lemma outerSum_quad {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ)
    (hC : Cᵀ = C) (Φ : List (Fin r → ℤ)) (v : Fin r → ℤ) :
    v ⬝ᵥ ((outerSum C Φ) *ᵥ v) = (Φ.map fun a => (bil C a v) ^ 2).sum := by
  have step : ∀ (M : Matrix (Fin r) (Fin r) ℤ) (L : List (Fin r → ℤ)),
      v ⬝ᵥ ((L.foldl (fun acc a => acc + Matrix.of fun i j => (C *ᵥ a) i * (C *ᵥ a) j) M) *ᵥ v) =
        v ⬝ᵥ (M *ᵥ v) + (L.map fun a => (bil C a v) ^ 2).sum := by
    intro M L
    induction L generalizing M with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      have hterm : v ⬝ᵥ ((M + Matrix.of fun i j => (C *ᵥ a) i * (C *ᵥ a) j) *ᵥ v) =
          v ⬝ᵥ (M *ᵥ v) + (bil C a v) ^ 2 := by
        have hb : bil C a v = v ⬝ᵥ (C *ᵥ a) := by
          simp only [bil, dotProduct, Matrix.mulVec]
          conv_lhs =>
            arg 2; ext i
            rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          have hij : C i j = C j i := by
            have := congrArg (fun X => X j i) hC
            simpa using this
          rw [hij]; ring
        rw [hb, Matrix.add_mulVec, dotProduct_add]
        congr 1
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq]
        calc
          ∑ i : Fin r, v i * ∑ j : Fin r, (C *ᵥ a) i * (C *ᵥ a) j * v j
              = ∑ i : Fin r, (v i * (C *ᵥ a) i) * ∑ j : Fin r, v j * (C *ᵥ a) j := by
                apply Finset.sum_congr rfl; intro i _
                rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _; ring
          _ = (∑ i : Fin r, v i * (C *ᵥ a) i) * ∑ j : Fin r, v j * (C *ᵥ a) j := by
                rw [← Finset.sum_mul]
      rw [hterm]; ring
  have h0 := step 0 Φ
  simpa [outerSum] using h0

theorem two_design_of_gram_eq {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ)
    (hC : Cᵀ = C) (h : ℤ) (Φ : List (Fin r → ℤ))
    (hGram : outerSum C Φ = (2 * h) • C) (v : Fin r → ℤ) :
    (Φ.map fun a => (bil C a v) ^ 2).sum = 2 * h * bil C v v := by
  rw [← outerSum_quad C hC Φ v, hGram, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, bil]

theorem two_design_mean_on_root {r : ℕ} (hr : r ≠ 0) (C : Matrix (Fin r) (Fin r) ℤ)
    (hC : Cᵀ = C) (h : ℤ) (hh : h ≠ 0) (Φ : List (Fin r → ℤ))
    (hCard : Φ.length = r * h.natAbs)
    (hNonneg : 0 < h)
    (hGram : outerSum C Φ = (2 * h) • C)
    (v : Fin r → ℤ) (hv : bil C v v = 2) :
    ((Φ.map fun a => ((bil C a v : ℚ) ^ 2)).sum) / (Φ.length : ℚ) = 4 / (r : ℚ) := by
  have hsum_z : (Φ.map fun a => (bil C a v) ^ 2).sum = 4 * h := by
    rw [two_design_of_gram_eq C hC h Φ hGram v, hv]; ring
  have hsum_q : (Φ.map fun a => ((bil C a v : ℚ) ^ 2)).sum = 4 * (h : ℚ) := by
    have hz := congrArg (Int.cast : ℤ → ℚ) hsum_z
    rw [Int.cast_list_sum, List.map_map] at hz
    convert hz using 2
    · ext a; push_cast; rfl
    · push_cast; rfl
  have hlen_q : (Φ.length : ℚ) = (r : ℚ) * (h : ℚ) := by
    rw [hCard]
    have hnat : (h.natAbs : ℤ) = h := Int.natAbs_of_nonneg (le_of_lt hNonneg)
    push_cast
    have : ((h.natAbs : ℤ) : ℚ) = (h : ℚ) := congrArg Int.cast hnat
    simpa using congrArg (fun x => (r : ℚ) * x) this
  have hrq : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hhq : (h : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hh
  rw [hsum_q, hlen_q]
  field_simp

theorem mean_eq_half_iff_rank8 (r : ℚ) (hr : r ≠ 0) :
    (4 : ℚ) / r = 1 / 2 ↔ r = 8 := by
  constructor
  · intro h; field_simp at h; linarith
  · intro h; rw [h]; norm_num

/-! ## §3 Explicit simply-laced root systems `A_1..A_8`, `D_4..D_8`, `E_6`, `E_7`, `E_8` -/

def cartanA (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if (i.val + 1 = j.val ∨ j.val + 1 = i.val) then -1
    else 0

def rootsA (n : ℕ) : List (Fin n → ℤ) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => i.val ≤ j.val).flatMap fun j =>
      let v : Fin n → ℤ := fun k => if i.val ≤ k.val ∧ k.val ≤ j.val then 1 else 0
      [v, fun k => -v k]

private lemma cartanA_symm (n : ℕ) : (cartanA n)ᵀ = cartanA n := by
  ext i j; simp only [Matrix.transpose_apply, cartanA, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

def cartanD (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if (i.val + 1 = j.val ∧ j.val ≤ n - 2) ∨ (j.val + 1 = i.val ∧ i.val ≤ n - 2) then -1
    else if (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n) then -1
    else 0

private lemma cartanD_symm (n : ℕ) : (cartanD n)ᵀ = cartanD n := by
  ext i j; simp only [Matrix.transpose_apply, cartanD, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

def posRootsD (n : ℕ) : List (Fin n → ℤ) :=
  let t1 : List (Fin n → ℤ) :=
    (List.finRange (n - 1)).flatMap fun i =>
      ((List.finRange (n - 1)).filter fun j => i.val ≤ j.val).map fun j =>
        fun k : Fin n => if i.val ≤ k.val ∧ k.val ≤ j.val then 1 else 0
  let t2 : List (Fin n → ℤ) :=
    (List.finRange (n - 1)).map fun i =>
      fun k : Fin n =>
        if (i.val ≤ k.val ∧ k.val + 2 < n) ∨ k.val + 1 = n then 1 else 0
  let t3 : List (Fin n → ℤ) :=
    (List.finRange (n - 2)).map fun i =>
      fun k : Fin n => if i.val ≤ k.val then 1 else 0
  let t4 : List (Fin n → ℤ) :=
    (List.finRange (n - 2)).flatMap fun i =>
      ((List.finRange (n - 2)).filter fun j => i.val < j.val).map fun j =>
        fun k : Fin n =>
          if i.val ≤ k.val ∧ k.val < j.val then 1
          else if j.val ≤ k.val ∧ k.val + 2 < n then 2
          else if k.val + 2 = n ∨ k.val + 1 = n then 1
          else 0
  t1 ++ t2 ++ t3 ++ t4

def rootsD (n : ℕ) : List (Fin n → ℤ) :=
  (posRootsD n).flatMap fun v => [v, fun k => -v k]

def cartanE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => E8 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

def cartanE7 : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j => E8 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

def rootsE6 : List (Fin 6 → ℤ) :=
  (rl.filter fun r => r 6 == 0 && r 7 == 0).map fun r i => r ⟨i.val, by omega⟩

def rootsE7 : List (Fin 7 → ℤ) :=
  (rl.filter fun r => r 7 == 0).map fun r i => r ⟨i.val, by omega⟩

private lemma E8_symm : E8ᵀ = E8 := by decide +kernel
private lemma E6_symm : cartanE6ᵀ = cartanE6 := by decide +kernel
private lemma E7_symm : cartanE7ᵀ = cartanE7 := by decide +kernel

private theorem gram_A1 : outerSum (cartanA 1) (rootsA 1) = (2 * 2 : ℤ) • cartanA 1 := by decide +kernel
private theorem gram_A2 : outerSum (cartanA 2) (rootsA 2) = (2 * 3 : ℤ) • cartanA 2 := by decide +kernel
private theorem gram_A3 : outerSum (cartanA 3) (rootsA 3) = (2 * 4 : ℤ) • cartanA 3 := by decide +kernel
private theorem gram_A4 : outerSum (cartanA 4) (rootsA 4) = (2 * 5 : ℤ) • cartanA 4 := by decide +kernel
private theorem gram_A5 : outerSum (cartanA 5) (rootsA 5) = (2 * 6 : ℤ) • cartanA 5 := by decide +kernel
private theorem gram_A6 : outerSum (cartanA 6) (rootsA 6) = (2 * 7 : ℤ) • cartanA 6 := by decide +kernel
private theorem gram_A7 : outerSum (cartanA 7) (rootsA 7) = (2 * 8 : ℤ) • cartanA 7 := by decide +kernel
private theorem gram_A8 : outerSum (cartanA 8) (rootsA 8) = (2 * 9 : ℤ) • cartanA 8 := by decide +kernel

private theorem gram_D4 : outerSum (cartanD 4) (rootsD 4) = (2 * 6 : ℤ) • cartanD 4 := by decide +kernel
private theorem gram_D5 : outerSum (cartanD 5) (rootsD 5) = (2 * 8 : ℤ) • cartanD 5 := by decide +kernel
private theorem gram_D6 : outerSum (cartanD 6) (rootsD 6) = (2 * 10 : ℤ) • cartanD 6 := by decide +kernel
private theorem gram_D7 : outerSum (cartanD 7) (rootsD 7) = (2 * 12 : ℤ) • cartanD 7 := by decide +kernel
private theorem gram_D8 : outerSum (cartanD 8) (rootsD 8) = (2 * 14 : ℤ) • cartanD 8 := by decide +kernel

private theorem gram_E6 : outerSum cartanE6 rootsE6 = (2 * 12 : ℤ) • cartanE6 := by decide +kernel
private theorem gram_E7 : outerSum cartanE7 rootsE7 = (2 * 18 : ℤ) • cartanE7 := by decide +kernel
private theorem gram_E8 : outerSum E8 rl = (2 * 30 : ℤ) • E8 := by decide +kernel

theorem counts_AD :
    (rootsA 1).length = 2 ∧ (rootsA 2).length = 6 ∧ (rootsA 3).length = 12 ∧
    (rootsA 4).length = 20 ∧ (rootsA 5).length = 30 ∧ (rootsA 6).length = 42 ∧
    (rootsA 7).length = 56 ∧ (rootsA 8).length = 72 ∧
    (rootsD 4).length = 24 ∧ (rootsD 5).length = 40 ∧ (rootsD 6).length = 60 ∧
    (rootsD 7).length = 84 ∧ (rootsD 8).length = 112 ∧
    rootsE6.length = 72 ∧ rootsE7.length = 126 ∧ rl.length = 240 := by
  decide +kernel

theorem two_design_A :
    (∀ v : Fin 1 → ℤ, ((rootsA 1).map fun a => (bil (cartanA 1) a v) ^ 2).sum = 2 * 2 * bil (cartanA 1) v v) ∧
    (∀ v : Fin 2 → ℤ, ((rootsA 2).map fun a => (bil (cartanA 2) a v) ^ 2).sum = 2 * 3 * bil (cartanA 2) v v) ∧
    (∀ v : Fin 3 → ℤ, ((rootsA 3).map fun a => (bil (cartanA 3) a v) ^ 2).sum = 2 * 4 * bil (cartanA 3) v v) ∧
    (∀ v : Fin 4 → ℤ, ((rootsA 4).map fun a => (bil (cartanA 4) a v) ^ 2).sum = 2 * 5 * bil (cartanA 4) v v) ∧
    (∀ v : Fin 5 → ℤ, ((rootsA 5).map fun a => (bil (cartanA 5) a v) ^ 2).sum = 2 * 6 * bil (cartanA 5) v v) ∧
    (∀ v : Fin 6 → ℤ, ((rootsA 6).map fun a => (bil (cartanA 6) a v) ^ 2).sum = 2 * 7 * bil (cartanA 6) v v) ∧
    (∀ v : Fin 7 → ℤ, ((rootsA 7).map fun a => (bil (cartanA 7) a v) ^ 2).sum = 2 * 8 * bil (cartanA 7) v v) ∧
    (∀ v : Fin 8 → ℤ, ((rootsA 8).map fun a => (bil (cartanA 8) a v) ^ 2).sum = 2 * 9 * bil (cartanA 8) v v) :=
  ⟨two_design_of_gram_eq (cartanA 1) (cartanA_symm 1) 2 (rootsA 1) gram_A1,
   two_design_of_gram_eq (cartanA 2) (cartanA_symm 2) 3 (rootsA 2) gram_A2,
   two_design_of_gram_eq (cartanA 3) (cartanA_symm 3) 4 (rootsA 3) gram_A3,
   two_design_of_gram_eq (cartanA 4) (cartanA_symm 4) 5 (rootsA 4) gram_A4,
   two_design_of_gram_eq (cartanA 5) (cartanA_symm 5) 6 (rootsA 5) gram_A5,
   two_design_of_gram_eq (cartanA 6) (cartanA_symm 6) 7 (rootsA 6) gram_A6,
   two_design_of_gram_eq (cartanA 7) (cartanA_symm 7) 8 (rootsA 7) gram_A7,
   two_design_of_gram_eq (cartanA 8) (cartanA_symm 8) 9 (rootsA 8) gram_A8⟩

theorem two_design_D :
    (∀ v : Fin 4 → ℤ, ((rootsD 4).map fun a => (bil (cartanD 4) a v) ^ 2).sum = 2 * 6 * bil (cartanD 4) v v) ∧
    (∀ v : Fin 5 → ℤ, ((rootsD 5).map fun a => (bil (cartanD 5) a v) ^ 2).sum = 2 * 8 * bil (cartanD 5) v v) ∧
    (∀ v : Fin 6 → ℤ, ((rootsD 6).map fun a => (bil (cartanD 6) a v) ^ 2).sum = 2 * 10 * bil (cartanD 6) v v) ∧
    (∀ v : Fin 7 → ℤ, ((rootsD 7).map fun a => (bil (cartanD 7) a v) ^ 2).sum = 2 * 12 * bil (cartanD 7) v v) ∧
    (∀ v : Fin 8 → ℤ, ((rootsD 8).map fun a => (bil (cartanD 8) a v) ^ 2).sum = 2 * 14 * bil (cartanD 8) v v) :=
  ⟨two_design_of_gram_eq (cartanD 4) (cartanD_symm 4) 6 (rootsD 4) gram_D4,
   two_design_of_gram_eq (cartanD 5) (cartanD_symm 5) 8 (rootsD 5) gram_D5,
   two_design_of_gram_eq (cartanD 6) (cartanD_symm 6) 10 (rootsD 6) gram_D6,
   two_design_of_gram_eq (cartanD 7) (cartanD_symm 7) 12 (rootsD 7) gram_D7,
   two_design_of_gram_eq (cartanD 8) (cartanD_symm 8) 14 (rootsD 8) gram_D8⟩

theorem two_design_E6 (v : Fin 6 → ℤ) :
    (rootsE6.map fun a => (bil cartanE6 a v) ^ 2).sum = 2 * 12 * bil cartanE6 v v :=
  two_design_of_gram_eq cartanE6 E6_symm 12 rootsE6 gram_E6 v

theorem two_design_E7 (v : Fin 7 → ℤ) :
    (rootsE7.map fun a => (bil cartanE7 a v) ^ 2).sum = 2 * 18 * bil cartanE7 v v :=
  two_design_of_gram_eq cartanE7 E7_symm 18 rootsE7 gram_E7 v

theorem two_design_E8 (v : Fin 8 → ℤ) :
    (rl.map fun a => (bil E8 a v) ^ 2).sum = 2 * 30 * bil E8 v v :=
  two_design_of_gram_eq E8 E8_symm 30 rl gram_E8 v

/-! ## §4 Clock sums `S_2 = 3`, `S_3 = -2`, `S_5 = -8` and the plane `3a - 2b - 8c = 0` -/

def feelsClock (P : Mat8) (a : Vec8) : Bool :=
  decide (mulVec8 P a ≠ 0)

def clockSum (P : Mat8) : ℚ :=
  ((rl.filter fun a => feelsClock P a).map fun a =>
    (if gFast a != 0 then (1 : ℚ) else 0) - 1 / 2).sum

theorem clock_sums_S :
    clockSum P2_30 = 3 ∧ clockSum P3_30 = -2 ∧ clockSum P5_30 = -8 := by
  have h2 : ((rl.filter fun a => feelsClock P2_30 a).map fun a =>
      if gFast a != 0 then (1 : ℤ) else -1).sum = 6 := by decide +kernel
  have h3 : ((rl.filter fun a => feelsClock P3_30 a).map fun a =>
      if gFast a != 0 then (1 : ℤ) else -1).sum = -4 := by decide +kernel
  have h5 : ((rl.filter fun a => feelsClock P5_30 a).map fun a =>
      if gFast a != 0 then (1 : ℤ) else -1).sum = -16 := by decide +kernel
  have conv : ∀ (P : Mat8) (k : ℤ),
      ((rl.filter fun a => feelsClock P a).map fun a =>
        if gFast a != 0 then (1 : ℤ) else -1).sum = k →
      clockSum P = (k : ℚ) / 2 := by
    intro P k hk
    have hq : ((rl.filter fun a => feelsClock P a).map fun a =>
        (if gFast a != 0 then (1 : ℚ) else -1)).sum = (k : ℚ) := by
      have hz := congrArg (Int.cast : ℤ → ℚ) hk
      rw [Int.cast_list_sum, List.map_map] at hz
      convert hz using 2
      ext a
      by_cases h : gFast a != 0 <;> simp
    simp only [clockSum]
    have hhalf : ∀ a : Vec8, (if gFast a != 0 then (1 : ℚ) else 0) - 1 / 2 =
        (if gFast a != 0 then (1 : ℚ) else -1) / 2 := by
      intro a; by_cases h : gFast a = 0 <;> simp [h] <;> norm_num
    simp_rw [hhalf]
    have hdiv : ∀ (L : List Vec8) (f : Vec8 → ℚ),
        (L.map fun a => f a / 2).sum = (L.map f).sum / 2 := by
      intro L f; induction L with
      | nil => simp
      | cons x xs ih => simp [ih]; ring
    rw [hdiv, hq]
  refine ⟨?_, ?_, ?_⟩
  · rw [conv P2_30 6 h2]; norm_num
  · rw [conv P3_30 (-4) h3]; norm_num
  · rw [conv P5_30 (-16) h5]; norm_num

theorem plane_eq (a b c : ℚ) :
    a * clockSum P2_30 + b * clockSum P3_30 + c * clockSum P5_30 = 0 ↔
      3 * a - 2 * b - 8 * c = 0 := by
  rcases clock_sums_S with ⟨h2, h3, h5⟩
  rw [h2, h3, h5]
  constructor <;> intro h <;> linarith

theorem plane_witnesses :
    (2 : ℚ) * clockSum P2_30 + 3 * clockSum P3_30 + 0 * clockSum P5_30 = 0 ∧
    (8 : ℚ) * clockSum P2_30 + 0 * clockSum P3_30 + 3 * clockSum P5_30 = 0 := by
  simp only [plane_eq]; norm_num

end Physics.Counts.HalfInTheTick

#print axioms Physics.Counts.HalfInTheTick.g_multiplicities
#print axioms Physics.Counts.HalfInTheTick.g_sq_sum
#print axioms Physics.Counts.HalfInTheTick.g_sq_mean
#print axioms Physics.Counts.HalfInTheTick.two_design_of_gram_eq
#print axioms Physics.Counts.HalfInTheTick.two_design_mean_on_root
#print axioms Physics.Counts.HalfInTheTick.mean_eq_half_iff_rank8
#print axioms Physics.Counts.HalfInTheTick.counts_AD
#print axioms Physics.Counts.HalfInTheTick.two_design_A
#print axioms Physics.Counts.HalfInTheTick.two_design_D
#print axioms Physics.Counts.HalfInTheTick.two_design_E6
#print axioms Physics.Counts.HalfInTheTick.two_design_E7
#print axioms Physics.Counts.HalfInTheTick.two_design_E8
#print axioms Physics.Counts.HalfInTheTick.clock_sums_S
#print axioms Physics.Counts.HalfInTheTick.plane_eq
#print axioms Physics.Counts.HalfInTheTick.plane_witnesses
