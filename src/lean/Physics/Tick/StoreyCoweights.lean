import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# Storey coweights

**Records:** CRY-1079
**Shows:**
- `cVec_dual`: `⟨c_n, α_m⟩ = δ_{nm}` for `m ≤ n` and `c_n m = 0` for `m > n`.
- `cVec_orth`, `c Vec norms`, `cVec_gram`: `⟨c_n, c_m⟩ = 0` for `n ≠ m`, `⟨c_n, c_n⟩ = 1/2, 1/2, 2/3, 6/5, 5/4, 4/3, 3/2, 2`, and their Gram matrix is diagonal.
- `c8_eq_theta`: `c_8 = theta = (2, 3, 4, 6, 5, 4, 3, 2)`.
- `c_storey_histograms`: exact counts of `⟨α, c_n⟩` on the roots of `E_n` (`ch_E_n` of `run 1850`).
- `c_W_periods`: minimal positive `k` with `W^k *ᵥ c_n = c_n` is `(15, 10, 15, 30, 30, 30, 30, 30)` (outward reflection order only).
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl` (`240` roots), `TickIsThreeClocks` (`W`, `theta`).
- Transcribed numerator vectors `cScaled n` and denominators `cDenom n` from `sims/run1850/results.json["storeys"]`; Lean verifies the defining duality directly.
- Outward reflection order only (`TickIsThreeClocks.W`) for `c_W_periods`; items (1)–(4) are neutral.
- Storeys above E8 (`E9` to `E16`, computed in `run 1850`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.StoreyCoweights

set_option maxHeartbeats 2000000

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W theta)

def cDenom : Fin 8 → ℤ := ![2, 2, 3, 5, 4, 3, 2, 1]

def cScaled : Fin 8 → Fin 8 → ℤ
  | 0 => ![1, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![0, 1, 0, 0, 0, 0, 0, 0]
  | 2 => ![1, 0, 2, 0, 0, 0, 0, 0]
  | 3 => ![2, 3, 4, 6, 0, 0, 0, 0]
  | 4 => ![2, 3, 4, 6, 5, 0, 0, 0]
  | 5 => ![2, 3, 4, 6, 5, 4, 0, 0]
  | 6 => ![2, 3, 4, 6, 5, 4, 3, 0]
  | 7 => ![2, 3, 4, 6, 5, 4, 3, 2]

def cVec (n : Fin 8) : Fin 8 → ℚ := fun k => (cScaled n k : ℚ) / (cDenom n : ℚ)
def E8Q : Matrix (Fin 8) (Fin 8) ℚ := E8.map (Int.castRingHom ℚ)
def pairQ (u v : Fin 8 → ℚ) : ℚ := u ⬝ᵥ (E8Q *ᵥ v)
def basisVec (m : Fin 8) : Fin 8 → ℚ := fun k => if k = m then 1 else 0
def targetNorms : Fin 8 → ℚ := ![1/2, 1/2, 2/3, 6/5, 5/4, 4/3, 3/2, 2]

def basisVecZ (m : Fin 8) : Fin 8 → ℤ := fun k => if k = m then 1 else 0

private lemma cScaled_dual_int :
    ((List.finRange 8).all fun n => (List.finRange 8).all fun m =>
      decide (m ≤ n → pair (cScaled n) (basisVecZ m) = if m = n then cDenom n else 0) &&
      decide (n < m → cScaled n m = 0)) = true := by
  decide +kernel

private lemma pairQ_toQ (u v : Fin 8 → ℤ) (du dv : ℚ) :
    pairQ (fun k => (u k : ℚ) / du) (fun k => (v k : ℚ) / dv) =
      (pair u v : ℚ) / (du * dv) := by
  simp only [pairQ, pair, E8Q, dotProduct, Matrix.mulVec, Matrix.map_apply, eq_intCast]
  push_cast
  have h1 : ∀ x : Fin 8, ((u x : ℚ) * ∑ j : Fin 8, (E8 x j : ℚ) * (v j : ℚ)) / (du * dv) =
      ((u x : ℚ) / du) * ∑ j : Fin 8, (E8 x j : ℚ) * ((v j : ℚ) / dv) := by
    intro x
    have h2 : ∑ j : Fin 8, (E8 x j : ℚ) * ((v j : ℚ) / dv) =
        (∑ j : Fin 8, (E8 x j : ℚ) * (v j : ℚ)) / dv := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h2]; ring
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => (h1 x).symm

theorem cVec_dual (n m : Fin 8) :
    (m ≤ n → pairQ (cVec n) (basisVec m) = if m = n then 1 else 0) ∧
    (n < m → cVec n m = 0) := by
  have hall := List.all_eq_true.mp (List.all_eq_true.mp cScaled_dual_int n (List.mem_finRange n)) m (List.mem_finRange m)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  have hden : (cDenom n : ℚ) ≠ 0 := by fin_cases n <;> decide
  constructor
  · intro hmn
    have hi := hall.1 hmn
    have hbv : basisVec m = fun k => (basisVecZ m k : ℚ) / (1 : ℚ) := by
      ext k; simp [basisVec, basisVecZ]
    unfold cVec
    rw [hbv, pairQ_toQ, hi, mul_one]
    split_ifs <;> simp [hden]
  · intro hnm
    have hz := hall.2 hnm
    simp [cVec, hz]

private lemma cScaled_orth_int :
    ((List.finRange 8).all fun n => (List.finRange 8).all fun m =>
      decide (n ≠ m → pair (cScaled n) (cScaled m) = 0)) = true := by
  decide +kernel

theorem cVec_orth (n m : Fin 8) (h : n ≠ m) : pairQ (cVec n) (cVec m) = 0 := by
  have hall := List.all_eq_true.mp (List.all_eq_true.mp cScaled_orth_int n (List.mem_finRange n)) m (List.mem_finRange m)
  rw [decide_eq_true_eq] at hall
  unfold cVec
  rw [pairQ_toQ, hall h]
  simp

theorem cVec_norms (n : Fin 8) : pairQ (cVec n) (cVec n) = targetNorms n := by
  fin_cases n <;> decide +kernel

theorem cVec_gram :
    Matrix.of (fun n m : Fin 8 => pairQ (cVec n) (cVec m)) = Matrix.diagonal targetNorms := by
  ext n m
  by_cases h : n = m
  · subst h; simp [cVec_norms]
  · simp [h, cVec_orth n m h]

theorem c8_eq_theta : cScaled 7 = theta ∧ cVec 7 = fun k => (theta k : ℚ) := by
  refine ⟨by decide, by ext k; simp [cVec, show cScaled 7 = theta from by decide, show cDenom 7 = 1 from by decide]⟩

def inStorey (n : Fin 8) (r : Fin 8 → ℤ) : Bool :=
  (List.finRange 8).all fun m => decide (n < m → r m = 0)

def chargeCount (n : Fin 8) (val : ℤ) : Nat :=
  (rl.filter fun r => inStorey n r && (pair r (cScaled n) == val)).length

-- Note: ⟨r, c_n⟩ = pair r (cScaled n) / cDenom n; so scaled values are cDenom n * val.
theorem c_storey_histograms :
    chargeCount 0 (-2) = 1 ∧
    chargeCount 0 (2) = 1 ∧
    chargeCount 1 (-2) = 1 ∧
    chargeCount 1 (0) = 2 ∧
    chargeCount 1 (2) = 1 ∧
    chargeCount 2 (-3) = 2 ∧
    chargeCount 2 (0) = 4 ∧
    chargeCount 2 (3) = 2 ∧
    chargeCount 3 (-5) = 6 ∧
    chargeCount 3 (0) = 8 ∧
    chargeCount 3 (5) = 6 ∧
    chargeCount 4 (-4) = 10 ∧
    chargeCount 4 (0) = 20 ∧
    chargeCount 4 (4) = 10 ∧
    chargeCount 5 (-3) = 16 ∧
    chargeCount 5 (0) = 40 ∧
    chargeCount 5 (3) = 16 ∧
    chargeCount 6 (-2) = 27 ∧
    chargeCount 6 (0) = 72 ∧
    chargeCount 6 (2) = 27 ∧
    chargeCount 7 (-2) = 1 ∧
    chargeCount 7 (-1) = 56 ∧
    chargeCount 7 (0) = 126 ∧
    chargeCount 7 (1) = 56 ∧
    chargeCount 7 (2) = 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def Wpow : Nat → Matrix (Fin 8) (Fin 8) ℤ
  | 0 => 1
  | k + 1 => W * Wpow k

def targetPeriod : Fin 8 → Nat := ![15, 10, 15, 30, 30, 30, 30, 30]

private lemma c_W_periods_bool :
    ((List.finRange 8).all fun n =>
      decide (Wpow (targetPeriod n) *ᵥ cScaled n = cScaled n) &&
      ((List.range (targetPeriod n)).all fun k =>
        decide (1 ≤ k → Wpow k *ᵥ cScaled n ≠ cScaled n))) = true := by
  decide +kernel

theorem c_W_periods (n : Fin 8) :
    Wpow (targetPeriod n) *ᵥ cScaled n = cScaled n ∧
    (∀ k : ℕ, 1 ≤ k → k < targetPeriod n → Wpow k *ᵥ cScaled n ≠ cScaled n) := by
  have hall := List.all_eq_true.mp c_W_periods_bool n (List.mem_finRange n)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hall
  exact ⟨hall.1, fun k hk1 hkt => hall.2 k hkt hk1⟩

#print axioms cVec_dual
#print axioms cVec_orth
#print axioms cVec_norms
#print axioms cVec_gram
#print axioms c8_eq_theta
#print axioms c_storey_histograms
#print axioms c_W_periods

end Physics.Tick.StoreyCoweights