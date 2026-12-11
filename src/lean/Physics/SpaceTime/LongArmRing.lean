import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.HubLessTurn

/-!
# The arm's ring at E12 and E13

**Records:** CRY-1209
**Shows:**
- `C12_symm`, `C13_symm`, `links12_gram`, `links13_gram`: `C12`, `C13` are symmetric and the null links `n_k` are orthogonal to `α_1..α_8` with Gram `δ_ab - 1` (`1 - J`).
- `eps12_gram`, `eps13_gram`: over `ℚ`, `⟨eps_a, eps_b⟩ = (if a = b then 1 else 0) - 1/(n - 3)` for `n = 12` (`9` objects) and `n = 13` (`10` objects).
- `eps12_e8_diff_roots`, `eps13_e8_diff_roots`: consecutive objects `eps_(a+1) - eps_a` (`a < 4`) equal the simple roots `α_(5+a)` of `E8` (so `eps_1..eps_5` differ by `E8` roots).
- `eps12_displaced_eq`, `eps13_displaced_eq`: `eps_(5+k) = (eps_5 - θ) - n_k` for `k = 1..4` (`E12`) and `k = 1..5` (`E13`).
- `H12_eq_product`, `H12_order_18`, `H12_shifts_eps`: `H12 = s_2 (s_3 s_1) (s_12 ... s_5)` has exact order `18` and acts on `eps12` as `H12 *ᵥ eps_a = eps_(a-1 mod 9)`.
**Does not show:**
- `E8Storeys.E8`, `TickIsThreeClocks.W`, `TickIsThreeClocks.theta`, `HubLessTurn.H` (`H_8`).
- Explicit Cartan matrices `C12`, `C13`, hub-less turns `H12`, `H13`, scaled arm vectors `eps12Z`, `eps13Z` (`eps_a = (1/(n-3)) • epsZ_a`), and conjugator `g8` (`run 1829` / `lib_batch9` `RB['g8']`) with tick's turning `A_4` objects `cTurn` (`lib_batch9` `RA['c_turn']`).
- That the five `E8` objects `eps_0..4` are the five the tick turns in `E8` is `run 1877`'s computation; here `g8_turn_A4_eq_arm_A4` proves that `g8` carries the tick's turning `A_4` root system onto the arm's `A_4` root system.
- Other storeys `n ∉ {12, 13}` and reflection orders other than the outward/arm product.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.LongArmRing

open Matrix
open Physics.Tick.TickIsThreeClocks (W theta)
open Physics.Tick.HubLessTurn (H)

set_option maxHeartbeats 8000000

/-! ## §1 Cartan matrices `C12`, `C13` and null links -/

def cartanMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    let a := i.1 + 1
    let b := j.1 + 1
    if a = b then 2
    else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨
            (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
            (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
            (4 ≤ a ∧ a + 1 = b) ∨ (4 ≤ b ∧ b + 1 = a) then -1
    else 0

abbrev C12 : Matrix (Fin 12) (Fin 12) ℤ := cartanMat 12
abbrev C13 : Matrix (Fin 13) (Fin 13) ℤ := cartanMat 13

theorem C12_symm : C12ᵀ = C12 := by decide +kernel
theorem C13_symm : C13ᵀ = C13 := by decide +kernel

def pairZ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, u i * C i j * v j

def pairQ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, u i * (C i j : ℚ) * v j

def thetaN (n : ℕ) (i : Fin n) : ℤ :=
  if h : i.1 < 8 then theta ⟨i.1, h⟩ else 0

def nullLinkZ (n : ℕ) (k : Fin (n - 8)) (i : Fin n) : ℤ :=
  if i.1 < 8 then -thetaN n i
  else if i.1 < 8 + (k.1 + 1) then -1 else 0

def simpleRootZ (n : ℕ) (a : Fin n) (i : Fin n) : ℤ :=
  if i = a then 1 else 0

theorem links12_gram :
    (∀ k : Fin 4, ∀ a : Fin 12, a.1 < 8 → pairZ C12 (simpleRootZ 12 a) (nullLinkZ 12 k) = 0) ∧
    (∀ j k : Fin 4, pairZ C12 (nullLinkZ 12 j) (nullLinkZ 12 k) = if j = k then 0 else -1) := by
  decide +kernel

theorem links13_gram :
    (∀ k : Fin 5, ∀ a : Fin 13, a.1 < 8 → pairZ C13 (simpleRootZ 13 a) (nullLinkZ 13 k) = 0) ∧
    (∀ j k : Fin 5, pairZ C13 (nullLinkZ 13 j) (nullLinkZ 13 k) = if j = k then 0 else -1) := by
  decide +kernel

/-! ## §2 The arm's objects `eps12`, `eps13` -/

/-- Scaled integer vectors `(n - 3) • eps_a` (`a : Fin (n - 3)`) in `ℤ^n`. -/
def epsScaledZ (n : ℕ) (a : Fin (n - 3)) (i : Fin n) : ℤ :=
  if i.1 < 4 then 0
  else if i.1 < 4 + a.1 then (i.1 - 3 : ℤ)
  else (i.1 - 3 : ℤ) - (n - 3 : ℤ)

def epsQ (n : ℕ) (a : Fin (n - 3)) (i : Fin n) : ℚ :=
  (epsScaledZ n a i : ℚ) / (n - 3 : ℚ)

private lemma pairQ_eps_eq {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hn : (n - 3 : ℚ) ≠ 0)
    (a b : Fin (n - 3)) :
    pairQ C (epsQ n a) (epsQ n b) =
      (pairZ C (epsScaledZ n a) (epsScaledZ n b) : ℚ) / ((n - 3 : ℚ) * (n - 3 : ℚ)) := by
  unfold pairQ pairZ epsQ
  have hterm : ∀ i j : Fin n,
      ((epsScaledZ n a i : ℚ) / ((n : ℚ) - 3)) * (C i j : ℚ) *
        ((epsScaledZ n b j : ℚ) / ((n : ℚ) - 3)) =
      ((epsScaledZ n a i : ℚ) * (C i j : ℚ) * (epsScaledZ n b j : ℚ)) /
        (((n : ℚ) - 3) * ((n : ℚ) - 3)) := fun i j => by field_simp
  simp_rw [hterm, ← Finset.sum_div]
  push_cast
  rfl

private lemma eps12_pairZ_ok :
    ∀ a b : Fin 9, pairZ C12 (epsScaledZ 12 a) (epsScaledZ 12 b) =
      if a = b then 72 else -9 := by
  decide +kernel

private lemma eps13_pairZ_ok :
    ∀ a b : Fin 10, pairZ C13 (epsScaledZ 13 a) (epsScaledZ 13 b) =
      if a = b then 90 else -10 := by
  decide +kernel

theorem eps12_gram :
    ∀ a b : Fin 9, pairQ C12 (epsQ 12 a) (epsQ 12 b) =
      (if a = b then (1 : ℚ) else 0) - 1 / 9 := by
  intro a b
  have h0 : (12 - 3 : ℚ) ≠ 0 := by norm_num
  have h1 := pairQ_eps_eq C12 h0 a b
  have h2 := eps12_pairZ_ok a b
  rw [h1, h2]
  by_cases hab : a = b <;> simp [hab] <;> norm_num

theorem eps13_gram :
    ∀ a b : Fin 10, pairQ C13 (epsQ 13 a) (epsQ 13 b) =
      (if a = b then (1 : ℚ) else 0) - 1 / 10 := by
  intro a b
  have h0 : (13 - 3 : ℚ) ≠ 0 := by norm_num
  have h1 := pairQ_eps_eq C13 h0 a b
  have h2 := eps13_pairZ_ok a b
  rw [h1, h2]
  by_cases hab : a = b <;> simp [hab] <;> norm_num

private lemma eps12_stepZ_ok :
    ∀ a : Fin 8, ∀ i : Fin 12,
      epsScaledZ 12 ⟨a.1 + 1, by omega⟩ i - epsScaledZ 12 ⟨a.1, by omega⟩ i =
        9 * simpleRootZ 12 ⟨a.1 + 4, by omega⟩ i := by
  decide +kernel

private lemma eps13_stepZ_ok :
    ∀ a : Fin 9, ∀ i : Fin 13,
      epsScaledZ 13 ⟨a.1 + 1, by omega⟩ i - epsScaledZ 13 ⟨a.1, by omega⟩ i =
        10 * simpleRootZ 13 ⟨a.1 + 4, by omega⟩ i := by
  decide +kernel

theorem eps12_e8_diff_roots (a : Fin 4) (i : Fin 12) :
    epsQ 12 ⟨a.1 + 1, by omega⟩ i - epsQ 12 ⟨a.1, by omega⟩ i =
      (simpleRootZ 12 ⟨a.1 + 4, by omega⟩ i : ℚ) := by
  have h := eps12_stepZ_ok ⟨a.1, by omega⟩ i
  unfold epsQ
  have hd : (epsScaledZ 12 ⟨a.1 + 1, by omega⟩ i : ℚ) -
      (epsScaledZ 12 ⟨a.1, by omega⟩ i : ℚ) =
      9 * (simpleRootZ 12 ⟨a.1 + 4, by omega⟩ i : ℚ) := by exact_mod_cast h
  rw [← sub_div, hd]
  norm_num

theorem eps13_e8_diff_roots (a : Fin 4) (i : Fin 13) :
    epsQ 13 ⟨a.1 + 1, by omega⟩ i - epsQ 13 ⟨a.1, by omega⟩ i =
      (simpleRootZ 13 ⟨a.1 + 4, by omega⟩ i : ℚ) := by
  have h := eps13_stepZ_ok ⟨a.1, by omega⟩ i
  unfold epsQ
  have hd : (epsScaledZ 13 ⟨a.1 + 1, by omega⟩ i : ℚ) -
      (epsScaledZ 13 ⟨a.1, by omega⟩ i : ℚ) =
      10 * (simpleRootZ 13 ⟨a.1 + 4, by omega⟩ i : ℚ) := by exact_mod_cast h
  rw [← sub_div, hd]
  norm_num

private lemma eps12_dispZ_ok :
    ∀ k : Fin 4, ∀ i : Fin 12,
      epsScaledZ 12 ⟨5 + k.1, by omega⟩ i =
        epsScaledZ 12 ⟨4, by omega⟩ i - 9 * thetaN 12 i - 9 * nullLinkZ 12 k i := by
  decide +kernel

private lemma eps13_dispZ_ok :
    ∀ k : Fin 5, ∀ i : Fin 13,
      epsScaledZ 13 ⟨5 + k.1, by omega⟩ i =
        epsScaledZ 13 ⟨4, by omega⟩ i - 10 * thetaN 13 i - 10 * nullLinkZ 13 k i := by
  decide +kernel

theorem eps12_displaced_eq (k : Fin 4) (i : Fin 12) :
    epsQ 12 ⟨5 + k.1, by omega⟩ i =
      (epsQ 12 ⟨4, by omega⟩ i - (thetaN 12 i : ℚ)) - (nullLinkZ 12 k i : ℚ) := by
  have h := eps12_dispZ_ok k i
  unfold epsQ
  have hq : (epsScaledZ 12 ⟨5 + k.1, by omega⟩ i : ℚ) =
      (epsScaledZ 12 ⟨4, by omega⟩ i : ℚ) - 9 * (thetaN 12 i : ℚ) -
        9 * (nullLinkZ 12 k i : ℚ) := by exact_mod_cast h
  rw [hq]
  norm_num
  ring

theorem eps13_displaced_eq (k : Fin 5) (i : Fin 13) :
    epsQ 13 ⟨5 + k.1, by omega⟩ i =
      (epsQ 13 ⟨4, by omega⟩ i - (thetaN 13 i : ℚ)) - (nullLinkZ 13 k i : ℚ) := by
  have h := eps13_dispZ_ok k i
  unfold epsQ
  have hq : (epsScaledZ 13 ⟨5 + k.1, by omega⟩ i : ℚ) =
      (epsScaledZ 13 ⟨4, by omega⟩ i : ℚ) - 10 * (thetaN 13 i : ℚ) -
        10 * (nullLinkZ 13 k i : ℚ) := by exact_mod_cast h
  rw [hq]
  norm_num
  ring

/-! ## §3 Hub-less turns `H12` and `H13` -/

def reflSimpleN {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then C k j else 0)

def wordMat {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : List (Fin n) → Matrix (Fin n) (Fin n) ℤ
  | [] => 1
  | k :: rest => wordMat C rest * reflSimpleN C k

/-- Hub-less turn `H_12 = c({2}) * c({1,3}) * c({5..12})`. -/
def H12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0]

/-- Hub-less turn `H_13 = c({2}) * c({1,3}) * c({5..13})`. -/
def H13 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0]

def applyReflMat {n : ℕ} (C M : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = k then M i j - ∑ t : Fin n, C k t * M t j else M i j

private lemma reflSimpleN_mul_eq {n : ℕ} (C M : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    reflSimpleN C k * M = applyReflMat C M k := by
  ext i j
  simp only [reflSimpleN, applyReflMat, Matrix.mul_apply, Matrix.of_apply, sub_mul]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ x : Fin n, (if i = x then (1 : ℤ) else 0) * M x j = M i j := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi; simp [Ne.symm hxi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

private def p12_45 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def p12_67 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def p12_89 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def p12_1011 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]

private def arm12L : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def arm12R : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0]

private def arm12All : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0]

private def front12A : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def front12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private lemma wordMat_append {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (xs ys : List (Fin n)) :
    wordMat C (xs ++ ys) = wordMat C ys * wordMat C xs := by
  induction xs generalizing ys with
  | nil => simp [wordMat]
  | cons x xs ih =>
    simp only [List.cons_append, wordMat, ih, mul_assoc]

private lemma p12_45_eq : wordMat C12 [4, 5] = p12_45 := by
  simp only [wordMat]; rw [one_mul, reflSimpleN_mul_eq]; decide +kernel
private lemma p12_67_eq : wordMat C12 [6, 7] = p12_67 := by
  simp only [wordMat]; rw [one_mul, reflSimpleN_mul_eq]; decide +kernel
private lemma p12_89_eq : wordMat C12 [8, 9] = p12_89 := by
  simp only [wordMat]; rw [one_mul, reflSimpleN_mul_eq]; decide +kernel
private lemma p12_1011_eq : wordMat C12 [10, 11] = p12_1011 := by
  simp only [wordMat]; rw [one_mul, reflSimpleN_mul_eq]; decide +kernel
private lemma arm12L_eq : p12_67 * p12_45 = arm12L := by decide +kernel
private lemma arm12R_eq : p12_1011 * p12_89 = arm12R := by decide +kernel
private lemma arm12All_eq : arm12R * arm12L = arm12All := by decide +kernel
private lemma front12A_eq : reflSimpleN C12 0 * reflSimpleN C12 2 = front12A := by
  rw [reflSimpleN_mul_eq]; decide +kernel
private lemma front12_eq : reflSimpleN C12 1 * front12A = front12 := by
  rw [reflSimpleN_mul_eq]; decide +kernel

theorem H12_eq_product :
    H12 = reflSimpleN C12 1 * (reflSimpleN C12 0 * reflSimpleN C12 2) *
          wordMat C12 [4, 5, 6, 7, 8, 9, 10, 11] := by
  have h1 : wordMat C12 [4, 5, 6, 7, 8, 9, 10, 11] = arm12All := by
    rw [show ([4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12)) = ([4, 5] ++ [6, 7]) ++ ([8, 9] ++ [10, 11]) from rfl,
        wordMat_append, wordMat_append, wordMat_append,
        p12_45_eq, p12_67_eq, p12_89_eq, p12_1011_eq, arm12L_eq, arm12R_eq, arm12All_eq]
  rw [h1, front12A_eq, front12_eq]
  decide +kernel

private def p13_45 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def p13_67 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def p13_89 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def p13_1011 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def p13_8_11 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def arm13L : Matrix (Fin 13) (Fin 13) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def arm13R : Matrix (Fin 13) (Fin 13) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]

private def arm13All : Matrix (Fin 13) (Fin 13) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0]

private def front13A : Matrix (Fin 13) (Fin 13) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def front13 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private lemma p13_45_eq : wordMat C13 [4, 5] = p13_45 := by
  simp only [wordMat]; rw [one_mul, reflSimpleN_mul_eq]; decide +kernel
private lemma p13_67_eq : wordMat C13 [6, 7] = p13_67 := by
  simp only [wordMat]; rw [one_mul, reflSimpleN_mul_eq]; decide +kernel
private lemma p13_89_eq : wordMat C13 [8, 9] = p13_89 := by
  simp only [wordMat]; rw [one_mul, reflSimpleN_mul_eq]; decide +kernel
private lemma p13_1011_eq : wordMat C13 [10, 11] = p13_1011 := by
  simp only [wordMat]; rw [one_mul, reflSimpleN_mul_eq]; decide +kernel
private lemma p13_8_11_eq : p13_1011 * p13_89 = p13_8_11 := by decide +kernel
private lemma arm13L_eq : p13_67 * p13_45 = arm13L := by decide +kernel
private lemma arm13R_eq : reflSimpleN C13 12 * p13_8_11 = arm13R := by
  rw [reflSimpleN_mul_eq]; decide +kernel
private lemma arm13All_eq : arm13R * arm13L = arm13All := by decide +kernel
private lemma front13A_eq : reflSimpleN C13 0 * reflSimpleN C13 2 = front13A := by
  rw [reflSimpleN_mul_eq]; decide +kernel
private lemma front13_eq : reflSimpleN C13 1 * front13A = front13 := by
  rw [reflSimpleN_mul_eq]; decide +kernel

theorem H13_eq_product :
    H13 = reflSimpleN C13 1 * (reflSimpleN C13 0 * reflSimpleN C13 2) *
          wordMat C13 [4, 5, 6, 7, 8, 9, 10, 11, 12] := by
  have h1 : wordMat C13 [4, 5, 6, 7, 8, 9, 10, 11, 12] = arm13All := by
    rw [show ([4, 5, 6, 7, 8, 9, 10, 11, 12] : List (Fin 13)) =
          ([4, 5] ++ [6, 7]) ++ (([8, 9] ++ [10, 11]) ++ [12]) from rfl,
        wordMat_append, wordMat_append, wordMat_append, wordMat_append,
        p13_45_eq, p13_67_eq, p13_89_eq, p13_1011_eq,
        show wordMat C13 [12] = reflSimpleN C13 12 from by simp [wordMat],
        p13_8_11_eq, arm13L_eq, arm13R_eq, arm13All_eq]
  rw [h1, front13A_eq, front13_eq]
  decide +kernel

def H12_2 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]

def H12_3 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, -1, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0;
     0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 1;
     0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0]

def H12_6 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 1;
     0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]

def H12_9 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def H13_2 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0]

def H13_3 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, -1, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]

def H13_5 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 1;
     0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]

def H13_6 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 1;
     0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0]

def H13_10 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def H13_15 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 1;
     0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]

private lemma H12_pow_2 : H12 ^ 2 = H12_2 := by
  rw [pow_two]; decide +kernel
private lemma H12_pow_3 : H12 ^ 3 = H12_3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, H12_pow_2]; decide +kernel
private lemma H12_pow_6 : H12 ^ 6 = H12_6 := by
  rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, H12_pow_3]; decide +kernel
private lemma H12_pow_9 : H12 ^ 9 = H12_9 := by
  rw [show (9 : ℕ) = 6 + 3 from rfl, pow_add, H12_pow_6, H12_pow_3]; decide +kernel

private lemma H13_pow_2 : H13 ^ 2 = H13_2 := by
  rw [pow_two]; decide +kernel
private lemma H13_pow_3 : H13 ^ 3 = H13_3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, H13_pow_2]; decide +kernel
private lemma H13_pow_5 : H13 ^ 5 = H13_5 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, H13_pow_3, H13_pow_2]; decide +kernel
private lemma H13_pow_6 : H13 ^ 6 = H13_6 := by
  rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, H13_pow_3]; decide +kernel
private lemma H13_pow_10 : H13 ^ 10 = H13_10 := by
  rw [show (10 : ℕ) = 5 + 5 from rfl, pow_add, H13_pow_5]; decide +kernel
private lemma H13_pow_15 : H13 ^ 15 = H13_15 := by
  rw [show (15 : ℕ) = 10 + 5 from rfl, pow_add, H13_pow_10, H13_pow_5]; decide +kernel

private lemma H12_pow18 : H12 ^ 18 = 1 := by
  rw [show (18 : ℕ) = 9 + 9 from rfl, pow_add, H12_pow_9]; decide +kernel

private lemma H13_pow30 : H13 ^ 30 = 1 := by
  rw [show (30 : ℕ) = 15 + 15 from rfl, pow_add, H13_pow_15]; decide +kernel

theorem H12_order_18 :
    H12 ^ 18 = 1 ∧ (∀ k : ℕ, 1 ≤ k → k < 18 → H12 ^ k ≠ 1) := by
  refine ⟨H12_pow18, ?_⟩
  have hord : orderOf H12 = 18 := by
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one H12_pow18)
    by_contra hnot
    have hdvd : orderOf H12 ∣ 18 := orderOf_dvd_of_pow_eq_one H12_pow18
    have hle : orderOf H12 ≤ 18 := Nat.le_of_dvd (by decide) hdvd
    have hne : orderOf H12 ≠ 18 := fun heq => hnot (by rw [heq])
    have hlem : ∀ x : ℕ, x ≤ 18 → x ∣ 18 → x ≠ 18 → x ∣ 6 ∨ x ∣ 9 := by decide
    rcases hlem (orderOf H12) hle hdvd hne with h | h
    · have : H12 ^ 6 = 1 := orderOf_dvd_iff_pow_eq_one.mp h
      rw [H12_pow_6] at this; exact absurd this (by decide +kernel)
    · have : H12 ^ 9 = 1 := orderOf_dvd_iff_pow_eq_one.mp h
      rw [H12_pow_9] at this; exact absurd this (by decide +kernel)
  intro k hk1 hk18 hpow
  have hd : 18 ∣ k := hord ▸ orderOf_dvd_of_pow_eq_one hpow
  exact absurd (Nat.le_of_dvd hk1 hd) (by omega)

theorem H13_order_30 :
    H13 ^ 30 = 1 ∧ (∀ k : ℕ, 1 ≤ k → k < 30 → H13 ^ k ≠ 1) := by
  refine ⟨H13_pow30, ?_⟩
  have hord : orderOf H13 = 30 := by
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one H13_pow30)
    by_contra hnot
    have hdvd : orderOf H13 ∣ 30 := orderOf_dvd_of_pow_eq_one H13_pow30
    have hle : orderOf H13 ≤ 30 := Nat.le_of_dvd (by decide) hdvd
    have hne : orderOf H13 ≠ 30 := fun heq => hnot (by rw [heq])
    have hlem : ∀ x : ℕ, x ≤ 30 → x ∣ 30 → x ≠ 30 → x ∣ 15 ∨ x ∣ 10 ∨ x ∣ 6 := by decide
    rcases hlem (orderOf H13) hle hdvd hne with h | h | h
    · have : H13 ^ 15 = 1 := orderOf_dvd_iff_pow_eq_one.mp h
      rw [H13_pow_15] at this; exact absurd this (by decide +kernel)
    · have : H13 ^ 10 = 1 := orderOf_dvd_iff_pow_eq_one.mp h
      rw [H13_pow_10] at this; exact absurd this (by decide +kernel)
    · have : H13 ^ 6 = 1 := orderOf_dvd_iff_pow_eq_one.mp h
      rw [H13_pow_6] at this; exact absurd this (by decide +kernel)
  intro k hk1 hk30 hpow
  have hd : 30 ∣ k := hord ▸ orderOf_dvd_of_pow_eq_one hpow
  exact absurd (Nat.le_of_dvd hk1 hd) (by omega)

private lemma H12_shifts_epsZ :
    ∀ a : Fin 9, H12 *ᵥ epsScaledZ 12 a =
      epsScaledZ 12 ⟨(a.1 + 8) % 9, Nat.mod_lt _ (by omega)⟩ := by
  decide +kernel

private lemma H13_shifts_epsZ :
    ∀ a : Fin 10, H13 *ᵥ epsScaledZ 13 a =
      epsScaledZ 13 ⟨(a.1 + 9) % 10, Nat.mod_lt _ (by omega)⟩ := by
  decide +kernel

private lemma H13_pow5_swapsZ :
    ∀ a : Fin 10, H13_5 *ᵥ epsScaledZ 13 a =
      epsScaledZ 13 ⟨(a.1 + 5) % 10, Nat.mod_lt _ (by omega)⟩ := by
  decide +kernel

private lemma mulVec_epsQ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (a b : Fin (n - 3))
    (h : M *ᵥ epsScaledZ n a = epsScaledZ n b) :
    (M.map (Int.cast : ℤ → ℚ)) *ᵥ epsQ n a = epsQ n b := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, epsQ]
  have hi : ∑ j : Fin n, (M i j : ℚ) * ((epsScaledZ n a j : ℚ) / (n - 3 : ℚ)) =
      ((M *ᵥ epsScaledZ n a) i : ℚ) / (n - 3 : ℚ) := by
    simp only [Matrix.mulVec, dotProduct]
    push_cast
    simp only [mul_div_assoc', ← Finset.sum_div]
  rw [hi, h]

theorem H12_shifts_eps (a : Fin 9) :
    (H12.map (Int.cast : ℤ → ℚ)) *ᵥ epsQ 12 a =
      epsQ 12 ⟨(a.1 + 8) % 9, Nat.mod_lt _ (by omega)⟩ :=
  mulVec_epsQ H12 a _ (H12_shifts_epsZ a)

theorem H13_shifts_eps (a : Fin 10) :
    (H13.map (Int.cast : ℤ → ℚ)) *ᵥ epsQ 13 a =
      epsQ 13 ⟨(a.1 + 9) % 10, Nat.mod_lt _ (by omega)⟩ :=
  mulVec_epsQ H13 a _ (H13_shifts_epsZ a)

theorem H13_pow5_swaps_fives (a : Fin 10) :
    ((H13 ^ 5).map (Int.cast : ℤ → ℚ)) *ᵥ epsQ 13 a =
      epsQ 13 ⟨(a.1 + 5) % 10, Nat.mod_lt _ (by omega)⟩ := by
  have hpow : (H13 ^ 5).map (Int.cast : ℤ → ℚ) = H13_5.map (Int.cast : ℤ → ℚ) := by
    rw [H13_pow_5]
  rw [hpow]
  exact mulVec_epsQ H13_5 a ⟨(a.1 + 5) % 10, Nat.mod_lt _ (by omega)⟩ (H13_pow5_swapsZ a)

/-! ## §4 Conjugator `g8` from the tick's turning `A_4` to the arm's `A_4` -/

/-- Conjugator `g8` (`run 1829` / `lib_batch9` `RB['g8']`) sending `W` to `H`. -/
def g8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 0, -1, -1, 2,  0, -1,  0,  0;
     -1, -1, -1, 3, -1,  0, -1,  0;
     -1, -2, -1, 4, -1, -1,  0, -1;
     -2, -3, -2, 6, -1, -1, -1, -1;
     -2, -2, -1, 4,  0, -1, -1, -1;
     -1, -2, -1, 3,  0,  0, -1, -1;
     -1, -1, -1, 2,  0,  0,  0, -1;
     -1, -1,  0, 1,  0,  0,  0,  0]

def g8Inv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, -2, 0, 1, 0, 0;
     1, 2, 1, -3, 1, 0, 1, 0;
     1, 2, 2, -4, 1, 1, 0, 1;
     2, 3, 2, -5, 1, 1, 1, 1;
     2, 2, 1, -4, 1, 1, 1, 1;
     1, 2, 1, -3, 0, 1, 1, 1;
     1, 1, 1, -2, 0, 0, 1, 1;
     1, 1, 0, -1, 0, 0, 0, 1]

theorem g8_conjugates_W_to_H :
    g8 * g8Inv = 1 ∧ g8Inv * g8 = 1 ∧ g8 * W = H * g8 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The `4` consecutive differences of the tick's turning `A_4` objects `c_turn` (`RA['c_turn']`). -/
def cTurnDiffs : List (Fin 8 → ℤ) :=
  [ ![-1,  0, -1, -1, -1, -1, 0, 0],
    ![ 0, -1, -1, -1, -1,  0, 0, 0],
    ![ 1,  2,  3,  4,  4,  3, 2, 1],
    ![ 0,  0, -1, -1, -1, -1, -1, -1] ]

/-- The `5` objects `c_turn` in `ℚ^8` (`RA['c_turn']`). -/
def cTurnQ : Fin 5 → Fin 8 → ℚ
  | 0 => ![ 2/5, -1/5,  2/5,  0,  0, -1/5, -3/5, -1/5]
  | 1 => ![-3/5, -1/5, -3/5, -1, -1, -6/5, -3/5, -1/5]
  | 2 => ![-3/5, -6/5, -8/5, -2, -2, -6/5, -3/5, -1/5]
  | 3 => ![ 2/5,  4/5,  7/5,  2,  2,  9/5,  7/5,  4/5]
  | 4 => ![ 2/5,  4/5,  2/5,  1,  1,  4/5,  2/5, -1/5]

def turnRootList : List (Fin 8 → ℤ) :=
  let v0 : Fin 8 → ℤ := ![-1,  0, -1, -1, -1, -1, 0, 0]
  let v1 : Fin 8 → ℤ := ![ 0, -1, -1, -1, -1,  0, 0, 0]
  let v2 : Fin 8 → ℤ := ![ 1,  2,  3,  4,  4,  3, 2, 1]
  let v3 : Fin 8 → ℤ := ![ 0,  0, -1, -1, -1, -1, -1, -1]
  let pos := [v0, v1, v2, v3,
              v0 + v1, v1 + v2, v2 + v3,
              v0 + v1 + v2, v1 + v2 + v3,
              v0 + v1 + v2 + v3]
  pos ++ pos.map (fun v => -v)

def armRootList : List (Fin 8 → ℤ) :=
  let a5 : Fin 8 → ℤ := ![0, 0, 0, 0, 1, 0, 0, 0]
  let a6 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0]
  let a7 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 1, 0]
  let a8 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1]
  let pos := [a5, a6, a7, a8,
              a5 + a6, a6 + a7, a7 + a8,
              a5 + a6 + a7, a6 + a7 + a8,
              a5 + a6 + a7 + a8]
  pos ++ pos.map (fun v => -v)

theorem g8_turn_A4_eq_arm_A4 :
    turnRootList.length = 20 ∧ armRootList.length = 20 ∧
    turnRootList.Nodup ∧ armRootList.Nodup ∧
    (∀ r ∈ turnRootList, g8 *ᵥ r ∈ armRootList) ∧
    (∀ r ∈ armRootList, g8Inv *ᵥ r ∈ turnRootList) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem cTurnQ_diffs_eq_cTurnDiffs :
    (∀ i : Fin 8, cTurnQ 1 i - cTurnQ 0 i = (cTurnDiffs[0]! i : ℚ)) ∧
    (∀ i : Fin 8, cTurnQ 2 i - cTurnQ 1 i = (cTurnDiffs[1]! i : ℚ)) ∧
    (∀ i : Fin 8, cTurnQ 3 i - cTurnQ 2 i = (cTurnDiffs[2]! i : ℚ)) ∧
    (∀ i : Fin 8, cTurnQ 4 i - cTurnQ 3 i = (cTurnDiffs[3]! i : ℚ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> simp [cTurnQ, cTurnDiffs] <;> norm_num

#print axioms C12_symm
#print axioms C13_symm
#print axioms links12_gram
#print axioms links13_gram
#print axioms eps12_gram
#print axioms eps13_gram
#print axioms eps12_e8_diff_roots
#print axioms eps13_e8_diff_roots
#print axioms eps12_displaced_eq
#print axioms eps13_displaced_eq
#print axioms H12_eq_product
#print axioms H13_eq_product
#print axioms H12_order_18
#print axioms H13_order_30
#print axioms H12_shifts_eps
#print axioms H13_shifts_eps
#print axioms H13_pow5_swaps_fives
#print axioms g8_conjugates_W_to_H
#print axioms g8_turn_A4_eq_arm_A4
#print axioms cTurnQ_diffs_eq_cTurnDiffs

end Physics.SpaceTime.LongArmRing
