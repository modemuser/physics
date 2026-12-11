import Mathlib
import Physics.E8.Storeys
import Physics.E8.RootsAsPieces
import Physics.Particles.EdgeAxes
import Physics.Billiard.WebMotion
import Physics.SpaceTime.TitsShift
import Physics.Stack.Weil16
import Physics.Billiard.WeilMatterO8C
import Physics.Billiard.Spinor32AndEuler
import Physics.Stack.RecurrenceAndLadder
import Physics.Billiard.ChiralCliffordAndKasner
import Physics.E8.Hamming8ToE8
import Physics.E8.BooleanH8AndObstruction
import Physics.Gravity.DwellFlipAndStub
import Physics.Particles.GaugeAnomaliesAndChirality
import Physics.SpaceTime.Core
import Physics.Gravity.E10KasnerBilliard

/-!
# Clean-lattice Walks, Dwell-Flip Stub, Equivalence & Tidal Algebra, and Why `3D` vs `8D`

**Records:** CRY-381, CRY-387, CRY-391, CRY-393, CRY-396, CRY-397, CRY-399, CRY-400, CRY-401, CRY-530
**Shows:**
- `CRY380_Trial1_E9HalfSteps_LoopGaugeN30_SpeedOneFifth_And_CausalCone`: `E_9` loop-gauge half-steps `M_F`, `M_G9`, `M_dayStep^30 = shiftBy Tday`, algebraic proof of `|pair8 r Tday| ≤ 6` (`|f_30| / 30 ≤ 1/5` exact front speed) and `|r 7| ≤ 2` (`|df_1| ≤ 2` outer causal bound) across all `240` `E_8` roots via the `4`.
- `CRY381_Trial2_E10HalfSteps_IndividualNrmInvariance_And_32DOrders`: Individual `Ten.nrm` and Cartan `C10` isometry of BOTH `E_{10}` half-steps `M_F` and `M_G10` (from `Ten.mirror_form` without brute force), `10D` light-cone invariant `M^2 = 2 L f - q8 x`, `M10` Lehmer polynomial, and `32D` half-step/day orders.
- `CRY382_Trial3_8DCausalBound_And_3DA3_4DA4DiracCones`: Exact palindromic Strang Clifford walk collapse in `3D` and `4D` (`W3^2 - 2 c3 W3 + 1 = 0` and `W4^2 - 2 c4 W4 + 1 = 0`), normalized `A_3` `6`-root Clifford operators `(Γ_a)^2 = 1`, exact `3D A_3` and `4D A_4` Dirac cone quadratic dispersion and isotropic speed vs.
- `CRY384_Trial4_E9ChiralReadingBit_SoleMixerU6_And_OrbitSpeedBound`: `PF16` sole-mixer algebra (`[PF16, hatT k] = 0` for `k ≠ 5`, `{PF16, hatT 5} = 0`), `s8 5` as the unique `128 / 112` matter-mixing wall (`j ≠ 5` and `sTheta` preserve `isMatterSide`; `56 + 56` `s_5`-crossings), `UW9` order `30` with `[PF16, UW9^15] =.
- `CRY387_Trial7_BareD10RigidO91Isometry_ZeroTidal_And_DeWittLehmer`: Exact rigid `O(9, 1)` `MD10` isometry (`0` tidal focusing), `efVec ↦ eLVec`, `DeWitt` metric conjugacy, `MD10` Lehmer polynomial (`λ ∈ (1, 2)`), `D = 11` null Kasner `∑ p = ∑ p^2 = 1`, and exact Loschmidt involution (`F10Mat * MD10^n * F10Mat * MD10^n.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra

open Matrix BigOperators Filter Topology Set
open scoped Kronecker
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack Physics.Gravity Physics.Billiard.Ten Physics.Billiard.WebMotion
  Physics.SpaceTime.TitsShift Physics.Particles.EdgeAxes Physics.Stack.Weil16
  Physics.Tick.HalfDayWeakpair Physics.Billiard.WeilMatterO8C
  Physics.Billiard.PocketLadder Physics.Billiard.Spinor32AndEuler
  Physics.Stack.RecurrenceAndLadder Physics.Billiard.ChiralCliffordAndKasner
  Physics.E8.Hamming8ToE8 Physics.E8.BooleanH8AndObstruction
  Physics.Gravity.DwellFlipAndStub Physics.Particles.GaugeAnomaliesAndChirality
  Physics.SpaceTime.Core Physics.Gravity.E10KasnerBilliard

/-! ## §0 Private Small Finite-Index & Matrix Algebra Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma eq_neg_of_neg {G : Type*} [InvolutiveNeg G] {a b : G} (h : a = -b) : b = -a := by
  rw [h, neg_neg]

private lemma int_cast_mat_mul {R : Type*} [CommRing R] {l m n : Type*} [Fintype m]
    (A : Matrix l m ℤ) (B : Matrix m n ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) := by
  ext i j
  simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

private lemma int_cast_mat_one {R : Type*} [CommRing R] {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℤ).map (Int.cast : ℤ → R) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

private lemma int_cast_mat_neg {R : Type*} [CommRing R] {m n : Type*}
    (A : Matrix m n ℤ) :
    (-A).map (Int.cast : ℤ → R) = -(A.map (Int.cast : ℤ → R)) := by
  ext i j
  simp

private lemma trace_eq_zero_of_anticomm_sq_pm_one {n : ℕ}
    (A X : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hA2 : A * A = s • 1) (hanti : A * X = -(X * A)) :
    X.trace = 0 := by
  have hsq : A * (s • A) = 1 := by
    rw [Matrix.mul_smul, hA2, smul_smul]
    rcases hs with rfl | rfl <;> simp
  have hcomm : (A * (s • A * X)).trace = (s • A * X * A).trace :=
    Matrix.trace_mul_comm A (s • A * X)
  have hlhs : A * (s • A * X) = X := by
    rw [← Matrix.mul_assoc, hsq, Matrix.one_mul]
  have hrhs : s • A * X * A = -X := by
    calc s • A * X * A
        = (s • A) * (X * A) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (s • A) * (-(A * X)) := by rw [eq_neg_of_neg hanti]
      _ = -((s • A) * A * X) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -((s • (A * A)) * X) := by simp only [Matrix.smul_mul]
      _ = -(1 * X) := by
            rw [hA2, smul_smul]
            rcases hs with rfl | rfl <;> simp
      _ = -X := by rw [Matrix.one_mul]
  rw [hlhs, hrhs, Matrix.trace_neg] at hcomm
  linarith

/-! ## §1 Private Helpers for `CRY-380`, `CRY-381`, `CRY-382`, `CRY-384` -/

private lemma toWire2_Tday :
    toWire2 Tday = ![1, -7, 5, -5, 3, -3, 1, 1] := by
  ext i
  fin_cases i <;> decide

private lemma intCast_pair8 (x y : Fin 8 → ℤ) :
    (pair8 x y : ℝ) = pair8R (fun i => (x i : ℝ)) y := by
  simp only [pair8, pair8R, E8lit, e8Entry, dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  norm_num
  ring

private lemma wireVec2_dot_Tday (i j : Fin 8) (hij : i ≠ j) (s1 s2 : ℤ) :
    ∑ k : Fin 8, wireVec2 i j s1 s2 k * (![1, -7, 5, -5, 3, -3, 1, 1] : Fin 8 → ℤ) k =
      s1 * (![1, -7, 5, -5, 3, -3, 1, 1] : Fin 8 → ℤ) i +
      s2 * (![1, -7, 5, -5, 3, -3, 1, 1] : Fin 8 → ℤ) j := by
  let w : Fin 8 → ℤ := ![1, -7, 5, -5, 3, -3, 1, 1]
  have hi : i ∈ (Finset.univ : Finset (Fin 8)) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
  have hrest : ∑ x ∈ (Finset.univ.erase i).erase j, wireVec2 i j s1 s2 x * w x = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
      have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [wireVec2, hxi, hxj]
  rw [hrest, add_zero]
  simp [wireVec2, hij.symm]

private lemma abs_dot_wire_Tday_int (u : Fin 8 → ℤ) (hu : u ∈ famMInt ∨ u ∈ famPInt) :
    Int.natAbs (∑ k : Fin 8, u k * toWire2 Tday k) ≤ 24 := by
  let w : Fin 8 → ℤ := ![1, -7, 5, -5, 3, -3, 1, 1]
  have hpM : ∀ p ∈ ([(0,4),(0,5),(0,6),(0,7),(1,4),(1,5),(1,6),(1,7),
      (2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7)] : List (Fin 8 × Fin 8)),
      p.1 ≠ p.2 ∧ Int.natAbs (w p.1) + Int.natAbs (w p.2) ≤ 12 := by decide
  have hpP : ∀ p ∈ ([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)] :
      List (Fin 8 × Fin 8)),
      p.1 ≠ p.2 ∧ Int.natAbs (w p.1) + Int.natAbs (w p.2) ≤ 12 := by decide
  have hbound : ∀ (i j : Fin 8) (s1 s2 : ℤ),
      i ≠ j → Int.natAbs (w i) + Int.natAbs (w j) ≤ 12 →
      (s1 = 2 ∨ s1 = -2) → (s2 = 2 ∨ s2 = -2) →
      Int.natAbs (∑ k : Fin 8, wireVec2 i j s1 s2 k * w k) ≤ 24 := by
    intro i j s1 s2 hij hw hs1 hs2
    dsimp only [w] at hw
    rw [wireVec2_dot_Tday i j hij s1 s2]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
  rw [toWire2_Tday]
  rcases hu with hm | hp
  · simp only [famMInt, List.mem_flatMap, List.mem_map] at hm
    rcases hm with ⟨p, hp, s, hs, rfl⟩
    have hpi := hpM p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    have hs1 : s.1 = 2 ∨ s.1 = -2 := by rcases hs with rfl | rfl | rfl | rfl <;> simp
    have hs2 : s.2 = 2 ∨ s.2 = -2 := by rcases hs with rfl | rfl | rfl | rfl <;> simp
    exact hbound p.1 p.2 s.1 s.2 hpi.1 hpi.2 hs1 hs2
  · simp only [famPInt, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨p, hpp, s, hs, rfl⟩
    have hpi := hpP p hpp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    have hs1 : s.1 = 2 ∨ s.1 = -2 := by rcases hs with rfl | rfl | rfl | rfl <;> simp
    have hs2 : s.2 = 2 ∨ s.2 = -2 := by rcases hs with rfl | rfl | rfl | rfl <;> simp
    exact hbound p.1 p.2 s.1 s.2 hpi.1 hpi.2 hs1 hs2

private lemma half_sign_abs_dot_Tday (s0 s1 s2 s3 s4 s5 s6 s7 : ℤ)
    (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1)
    (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (hs4 : s4 = 1 ∨ s4 = -1) (hs5 : s5 = 1 ∨ s5 = -1)
    (hs6 : s6 = 1 ∨ s6 = -1) (hs7 : s7 = 1 ∨ s7 = -1)
    (hprod : s0 * s1 * s2 * s3 * s4 * s5 * s6 * s7 = 1) :
    Int.natAbs (s0 * 1 + s1 * (-7) + s2 * 5 + s3 * (-5) + s4 * 3 + s5 * (-3) + s6 * 1 + s7 * 1) ≤ 24 := by
  rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;>
  rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;>
  rcases hs4 with rfl | rfl <;> rcases hs5 with rfl | rfl <;>
  rcases hs6 with rfl | rfl <;> rcases hs7 with rfl | rfl <;>
  omega

private lemma abs_dot_wire_Tday_half (u : Fin 8 → ℤ) (hu : u ∈ famEvenHalf ∨ u ∈ famOddHalf) :
    Int.natAbs (∑ k : Fin 8, u k * toWire2 Tday k) ≤ 24 := by
  have heven : ∀ p ∈ evenSigns4, (p.1 = 1 ∨ p.1 = -1) ∧ (p.2.1 = 1 ∨ p.2.1 = -1) ∧
      (p.2.2.1 = 1 ∨ p.2.2.1 = -1) ∧ (p.2.2.2 = 1 ∨ p.2.2.2 = -1) ∧
      p.1 * p.2.1 * p.2.2.1 * p.2.2.2 = 1 := by
    decide
  have hodd : ∀ p ∈ oddSigns4, (p.1 = 1 ∨ p.1 = -1) ∧ (p.2.1 = 1 ∨ p.2.1 = -1) ∧
      (p.2.2.1 = 1 ∨ p.2.2.1 = -1) ∧ (p.2.2.2 = 1 ∨ p.2.2.2 = -1) ∧
      p.1 * p.2.1 * p.2.2.1 * p.2.2.2 = -1 := by
    decide
  rw [toWire2_Tday, Fin.sum_univ_eight]
  rcases hu with he | ho
  · simp only [famEvenHalf, List.mem_flatMap, List.mem_map] at he
    rcases he with ⟨p, hp, q, hq, rfl⟩
    obtain ⟨hp1, hp2, hp3, hp4, hpprod⟩ := heven p hp
    obtain ⟨hq1, hq2, hq3, hq4, hqprod⟩ := heven q hq
    have hmul : p.1 * p.2.1 * p.2.2.1 * p.2.2.2 * q.1 * q.2.1 * q.2.2.1 * q.2.2.2 = 1 := by
      calc p.1 * p.2.1 * p.2.2.1 * p.2.2.2 * q.1 * q.2.1 * q.2.2.1 * q.2.2.2
          = (p.1 * p.2.1 * p.2.2.1 * p.2.2.2) * (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) := by ring
        _ = 1 * 1 := by rw [hpprod, hqprod]
        _ = 1 := rfl
    simpa [pairHalfVec] using half_sign_abs_dot_Tday p.1 p.2.1 p.2.2.1 p.2.2.2
      q.1 q.2.1 q.2.2.1 q.2.2.2 hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4 hmul
  · simp only [famOddHalf, List.mem_flatMap, List.mem_map] at ho
    rcases ho with ⟨p, hp, q, hq, rfl⟩
    obtain ⟨hp1, hp2, hp3, hp4, hpprod⟩ := hodd p hp
    obtain ⟨hq1, hq2, hq3, hq4, hqprod⟩ := hodd q hq
    have hmul : p.1 * p.2.1 * p.2.2.1 * p.2.2.2 * q.1 * q.2.1 * q.2.2.1 * q.2.2.2 = 1 := by
      calc p.1 * p.2.1 * p.2.2.1 * p.2.2.2 * q.1 * q.2.1 * q.2.2.1 * q.2.2.2
          = (p.1 * p.2.1 * p.2.2.1 * p.2.2.2) * (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) := by ring
        _ = (-1) * (-1) := by rw [hpprod, hqprod]
        _ = 1 := by ring
    simpa [pairHalfVec] using half_sign_abs_dot_Tday p.1 p.2.1 p.2.2.1 p.2.2.2
      q.1 q.2.1 q.2.2.1 q.2.2.2 hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4 hmul

private lemma coord7_bound_of_wire (r : Fin 8 → ℤ)
    (hu : toWire2 r ∈ famMInt ∨ toWire2 r ∈ famPInt ∨
          toWire2 r ∈ famEvenHalf ∨ toWire2 r ∈ famOddHalf) :
    Int.natAbs (r 7) ≤ 2 := by
  have h2r7 : 2 * r 7 = toWire2 r 6 + toWire2 r 7 := by
    simp [toWire2]
  have hwire2_67 : ∀ (i j : Fin 8) (s1 s2 : ℤ),
      (s1 = 2 ∨ s1 = -2) → (s2 = 2 ∨ s2 = -2) →
      Int.natAbs (wireVec2 i j s1 s2 6 + wireVec2 i j s1 s2 7) ≤ 4 := by
    intro i j s1 s2 hs1 hs2
    dsimp only [wireVec2]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> split_ifs <;> omega
  have heven67 : ∀ p ∈ evenSigns4, p.2.2.1 = 1 ∨ p.2.2.1 = -1 := by decide
  have heven77 : ∀ p ∈ evenSigns4, p.2.2.2 = 1 ∨ p.2.2.2 = -1 := by decide
  have hodd67 : ∀ p ∈ oddSigns4, p.2.2.1 = 1 ∨ p.2.2.1 = -1 := by decide
  have hodd77 : ∀ p ∈ oddSigns4, p.2.2.2 = 1 ∨ p.2.2.2 = -1 := by decide
  have hbnd : Int.natAbs (toWire2 r 6 + toWire2 r 7) ≤ 4 := by
    rcases hu with h | h | h | h
    · simp only [famMInt, List.mem_flatMap, List.mem_map] at h
      rcases h with ⟨p, _, s, hs, heq⟩
      rw [← heq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      have hs1 : s.1 = 2 ∨ s.1 = -2 := by rcases hs with rfl | rfl | rfl | rfl <;> simp
      have hs2 : s.2 = 2 ∨ s.2 = -2 := by rcases hs with rfl | rfl | rfl | rfl <;> simp
      exact hwire2_67 p.1 p.2 s.1 s.2 hs1 hs2
    · simp only [famPInt, List.mem_flatMap, List.mem_map] at h
      rcases h with ⟨p, _, s, hs, heq⟩
      rw [← heq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      have hs1 : s.1 = 2 ∨ s.1 = -2 := by rcases hs with rfl | rfl | rfl | rfl <;> simp
      have hs2 : s.2 = 2 ∨ s.2 = -2 := by rcases hs with rfl | rfl | rfl | rfl <;> simp
      exact hwire2_67 p.1 p.2 s.1 s.2 hs1 hs2
    · simp only [famEvenHalf, List.mem_flatMap, List.mem_map] at h
      rcases h with ⟨p, _, q, hq, heq⟩
      rw [← heq]
      have h6 := heven67 q hq
      have h7 := heven77 q hq
      have h67 : pairHalfVec p q 6 = q.2.2.1 ∧ pairHalfVec p q 7 = q.2.2.2 := ⟨rfl, rfl⟩
      rw [h67.1, h67.2]
      rcases h6 with h6 | h6 <;> rcases h7 with h7 | h7 <;> omega
    · simp only [famOddHalf, List.mem_flatMap, List.mem_map] at h
      rcases h with ⟨p, _, q, hq, heq⟩
      rw [← heq]
      have h6 := hodd67 q hq
      have h7 := hodd77 q hq
      have h67 : pairHalfVec p q 6 = q.2.2.1 ∧ pairHalfVec p q 7 = q.2.2.2 := ⟨rfl, rfl⟩
      rw [h67.1, h67.2]
      rcases h6 with h6 | h6 <;> rcases h7 with h7 | h7 <;> omega
  omega

private lemma root_in_four_wire_families (r : Fin 8 → ℤ) (hr : r ∈ rootList (k := 8) P8) :
    toWire2 r ∈ famMInt ∨ toWire2 r ∈ famPInt ∨
    toWire2 r ∈ famEvenHalf ∨ toWire2 r ∈ famOddHalf := by
  by_cases h5 : r 5 % 2 ≠ 0
  · have hm : r ∈ pfMinusRoots := List.mem_filter.mpr ⟨hr, by simp [h5]⟩
    have hw : toWire2 r ∈ famMInt ++ famEvenHalf :=
      perm_pfMinus_wire.mem_iff.mp (List.mem_map.mpr ⟨r, hm, rfl⟩)
    rcases List.mem_append.mp hw with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · have hp : r ∈ pfPlusRoots := List.mem_filter.mpr ⟨hr, by simpa using h5⟩
    have hw : toWire2 r ∈ famPInt ++ famOddHalf :=
      perm_pfPlus_wire.mem_iff.mp (List.mem_map.mpr ⟨r, hp, rfl⟩)
    rcases List.mem_append.mp hw with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

private lemma rootList_Tday_and_coord7_bounds (r : Fin 8 → ℤ) (hr : r ∈ rootList (k := 8) P8) :
    Int.natAbs (pair8 r Tday) ≤ 6 ∧ Int.natAbs (r 7) ≤ 2 := by
  have hfour := root_in_four_wire_families r hr
  have h4p : (4 : ℝ) * (pair8 r Tday : ℝ) =
      ∑ k : Fin 8, (toWire2 r k : ℝ) * (toWire2 Tday k : ℝ) := by
    have hwire := four_mul_pair8R_eq_wire (fun i => (Tday i : ℝ)) r
    have heq : pair8R (fun i => (Tday i : ℝ)) r = (pair8 Tday r : ℝ) :=
      (intCast_pair8 Tday r).symm
    rw [heq, pair8_symm Tday r] at hwire
    rw [hwire]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hT : toWire2R (fun i => (Tday i : ℝ)) k = (toWire2 Tday k : ℝ) := by
      fin_cases k <;> simp [toWire2R, toWire2]
    rw [hT, mul_comm]
  have h4z : 4 * pair8 r Tday = ∑ k : Fin 8, toWire2 r k * toWire2 Tday k := by
    have h4R : (4 * pair8 r Tday : ℝ) = ((∑ k : Fin 8, toWire2 r k * toWire2 Tday k : ℤ) : ℝ) := by
      push_cast; exact h4p
    exact_mod_cast h4R
  have hdot : Int.natAbs (∑ k : Fin 8, toWire2 r k * toWire2 Tday k) ≤ 24 := by
    rcases hfour with h | h | h | h
    · exact abs_dot_wire_Tday_int _ (Or.inl h)
    · exact abs_dot_wire_Tday_int _ (Or.inr h)
    · exact abs_dot_wire_Tday_half _ (Or.inl h)
    · exact abs_dot_wire_Tday_half _ (Or.inr h)
  have hc7 := coord7_bound_of_wire r hfour
  omega

private lemma day1_frame_shift_ofWeb (r : Fin 8 → ℤ) (f : ℤ) :
    Ten.frame (M_dayStep *ᵥ ofWeb r 0 f) - f = r 7 := by
  simp [Ten.frame, ofWeb, M_dayStep, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private lemma M_F_form_inv (v w : Fin 10 → ℤ) :
    Ten.form (M_F *ᵥ v) (M_F *ᵥ w) = Ten.form v w := by
  rw [M_F_mulVec_eq, M_F_mulVec_eq]
  rw [Ten.mirror_form, Ten.mirror_form, Ten.mirror_form, Ten.mirror_form, Ten.mirror_form]

private lemma M_G9_form_inv (v w : Fin 10 → ℤ) :
    Ten.form (M_G9 *ᵥ v) (M_G9 *ᵥ w) = Ten.form v w := by
  rw [M_G9_mulVec_eq, M_G9_mulVec_eq]
  rw [Ten.mirror_form, Ten.mirror_form, Ten.mirror_form, Ten.mirror_form]

private lemma M_G10_form_inv (v w : Fin 10 → ℤ) :
    Ten.form (M_G10 *ᵥ v) (M_G10 *ᵥ w) = Ten.form v w := by
  rw [M_G10_mulVec_eq, M_G10_mulVec_eq]
  rw [Ten.mirror_form, Ten.mirror_form, Ten.mirror_form, Ten.mirror_form, Ten.mirror_form]

private lemma cartan_isom_of_form_inv (M : Cm 10)
    (hinv : ∀ v w : Fin 10 → ℤ, Ten.form (M *ᵥ v) (M *ᵥ w) = Ten.form v w) :
    Mᵀ * C10 * M = C10 := by
  ext i j
  have h := hinv (Pi.single i 1) (Pi.single j 1)
  have h1 : ∀ x y : Fin 10 → ℤ, Ten.form (M *ᵥ x) (M *ᵥ y) = x ⬝ᵥ ((Mᵀ * C10 * M) *ᵥ y) := by
    intro x y
    dsimp [Ten.form]
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1] at h
  simpa [Ten.form, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, ite_mul,
    mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] using h

private lemma strang_step_wrap {n : ℕ} (t : ℝ) (c0 : ℂ)
    (G X : Matrix (Fin n) (Fin n) ℂ)
    (hG2 : G * G = 1) (hGX : G * X = -(X * G)) :
    let S : Matrix (Fin n) (Fin n) ℂ :=
      (Real.cos (t / 2) : ℂ) • 1 - (Complex.I * Real.sin (t / 2)) • G
    S * (c0 • 1 + X) * S =
      (c0 * (Real.cos t : ℂ)) • 1 + (-(Complex.I * c0 * (Real.sin t : ℂ)) • G + X) := by
  intro S
  set c : ℂ := (Real.cos (t / 2) : ℂ)
  set s : ℂ := (Real.sin (t / 2) : ℂ)
  have hcc : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]; exact_mod_cast Real.cos_sq_add_sin_sq (t / 2)
  have hC : (Real.cos t : ℂ) = c ^ 2 - s ^ 2 := by
    have hr : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h1
      linarith [Real.cos_sq_add_sin_sq (t / 2)]
    dsimp only [c, s]; exact_mod_cast hr
  have hS : (Real.sin t : ℂ) = 2 * s * c := by
    have hr := Real.sin_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hr
    dsimp only [c, s]; exact_mod_cast hr
  have hXG : X * G = -(G * X) := by rw [hGX, neg_neg]
  have hXS : X * S = (c • 1 + (Complex.I * s) • G) * X := by
    dsimp only [S, c, s]
    simp only [mul_sub, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hXG,
      smul_neg, sub_neg_eq_add]
  have hSS1 : S * S = ((Real.cos t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (Complex.I * (Real.sin t : ℂ)) • G) := by
    dsimp only [S, c, s]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hG2]
    rw [hC, hS]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h1 : c * c + Complex.I * s * (Complex.I * s) = c ^ 2 - s ^ 2 := by
      calc c * c + Complex.I * s * (Complex.I * s)
          = c ^ 2 + (Complex.I * Complex.I) * s ^ 2 := by ring
        _ = c ^ 2 + (-1) * s ^ 2 := by rw [hI2]
        _ = c ^ 2 - s ^ 2 := by ring
    have h2 : c * (Complex.I * s) + Complex.I * s * c = Complex.I * (2 * s * c) := by ring
    calc c • (c • 1 - (Complex.I * s) • G) - (Complex.I * s) • (c • G - (Complex.I * s) • 1)
        = (c * c + Complex.I * s * (Complex.I * s)) • 1 -
          (c * (Complex.I * s) + Complex.I * s * c) • G := by
            simp only [smul_sub, smul_smul]; module
      _ = (c ^ 2 - s ^ 2) • 1 - (Complex.I * (2 * s * c)) • G := by rw [h1, h2]
  have hSconj : S * (c • 1 + (Complex.I * s) • G) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    change (c • (1 : Matrix (Fin n) (Fin n) ℂ) - (Complex.I * s) • G) * (c • 1 + (Complex.I * s) • G) = 1
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hG2]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h1 : c * c - Complex.I * s * (Complex.I * s) = 1 := by
      calc c * c - Complex.I * s * (Complex.I * s)
          = c ^ 2 - (Complex.I * Complex.I) * s ^ 2 := by ring
        _ = c ^ 2 - (-1) * s ^ 2 := by rw [hI2]
        _ = c ^ 2 + s ^ 2 := by ring
        _ = 1 := hcc
    calc c • (c • (1 : Matrix (Fin n) (Fin n) ℂ) - (Complex.I * s) • G) +
          (Complex.I * s) • (c • G - (Complex.I * s) • 1)
        = (c * c - Complex.I * s * (Complex.I * s)) • 1 := by
            simp only [smul_sub, smul_smul, show Complex.I * s * c = c * (Complex.I * s) by ring]
            module
      _ = 1 := by rw [h1, one_smul]
  calc S * (c0 • 1 + X) * S
      = c0 • (S * S) + (S * (X * S)) := by
          simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            Matrix.mul_assoc]
    _ = c0 • ((Real.cos t : ℂ) • 1 - (Complex.I * (Real.sin t : ℂ)) • G) +
          (S * (c • 1 + (Complex.I * s) • G)) * X := by
          rw [hSS1, hXS, ← Matrix.mul_assoc]
    _ = (c0 * (Real.cos t : ℂ)) • 1 + (-(Complex.I * c0 * (Real.sin t : ℂ)) • G + X) := by
          rw [hSconj, Matrix.one_mul, smul_sub, smul_smul, smul_smul]
          have hcsc : c0 * (Complex.I * (Real.sin t : ℂ)) = Complex.I * c0 * (Real.sin t : ℂ) := by
            ring
          rw [hcsc]
          module

private lemma clifford_linear_comb_sq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {d n : ℕ} (c : Fin d → K)
    (G : Fin d → Matrix (Fin n) (Fin n) K)
    (hsq : ∀ i, G i * G i = 1)
    (hanti : ∀ i j, i ≠ j → G i * G j = -(G j * G i)) :
    (∑ i : Fin d, c i • G i) * (∑ j : Fin d, c j • G j) =
      (∑ i : Fin d, c i ^ 2) • (1 : Matrix (Fin n) (Fin n) K) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  have hdiag : ∑ i : Fin d, ∑ j : Fin d, (c j * c i) • (G j * G i) =
      ∑ i : Fin d, ((c i ^ 2) • (1 : Matrix (Fin n) (Fin n) K) +
        ∑ j ∈ Finset.univ.erase i, (c j * c i) • (G j * G i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hsq i, sq]
  have hoff : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (c j * c i) • (G j * G i) = 0 := by
    have hneg : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (c j * c i) • (G j * G i) =
        -(∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (c j * c i) • (G j * G i)) := by
      have hswap : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (c j * c i) • (G j * G i)) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2),
            (c p.2 * c p.1) • (G p.2 * G p.1) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp [ne_comm]
      have hswap2 : (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2),
            (c p.2 * c p.1) • (G p.2 * G p.1)) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2),
            -((c p.1 * c p.2) • (G p.1 * G p.2)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_filter] at hp
        rw [hanti p.2 p.1 (Ne.symm hp.2), smul_neg, mul_comm (c p.2) (c p.1)]
      have hinv : (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2),
            (c p.1 * c p.2) • (G p.1 * G p.2)) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2),
            (c p.2 * c p.1) • (G p.2 * G p.1) := by
        refine Finset.sum_equiv (Equiv.prodComm (Fin d) (Fin d)) ?_ ?_
        · intro p; simp [ne_comm]
        · intro p _; rfl
      conv_lhs => rw [hswap, hswap2, Finset.sum_neg_distrib, hinv, ← hswap]
    have h2z : (2 : K) • (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (c j * c i) • (G j * G i)) = 0 := by
      rw [two_smul]
      nth_rw 2 [hneg]
      simp
    exact (smul_eq_zero.mp h2z).resolve_left h2
  calc (∑ i : Fin d, ∑ j : Fin d, (c j * c i) • (G j * G i))
      = ∑ i : Fin d, ((c i ^ 2) • (1 : Matrix (Fin n) (Fin n) K) +
          ∑ j ∈ Finset.univ.erase i, (c j * c i) • (G j * G i)) := hdiag
    _ = (∑ i : Fin d, (c i ^ 2) • (1 : Matrix (Fin n) (Fin n) K)) +
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (c j * c i) • (G j * G i)) :=
          Finset.sum_add_distrib
    _ = (∑ i : Fin d, c i ^ 2) • (1 : Matrix (Fin n) (Fin n) K) + 0 := by
          rw [hoff, Finset.sum_smul]
    _ = (∑ i : Fin d, c i ^ 2) • (1 : Matrix (Fin n) (Fin n) K) := add_zero _

private lemma day9_frame_orbit_step_mul (L : ℕ) (hL : 0 < L) (hdiv : L ∣ 30) (F : ℤ) :
    |(F : ℚ)| / (L : ℚ) ≤ 1 / 5 ↔ Int.natAbs ((30 / L : ℕ) * F) ≤ 6 := by
  rcases hdiv with ⟨q, hq⟩
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by simp [hq0] at hq
  have h30 : 30 / L = q := by rw [hq, Nat.mul_div_cancel_left q hL]
  rw [h30]
  have hL_pos : (0 : ℚ) < L := by exact_mod_cast hL
  have hqQ : (q : ℚ) * (L : ℚ) = 30 := by
    have hqL : q * L = 30 := by rw [mul_comm, ← hq]
    exact_mod_cast hqL
  constructor
  · intro h
    have hmul : (q : ℚ) * (L : ℚ) * (|(F : ℚ)| / (L : ℚ)) ≤ 30 * (1 / 5 : ℚ) := by
      rw [hqQ]; linarith
    have hcancel : (q : ℚ) * (L : ℚ) * (|(F : ℚ)| / (L : ℚ)) = (q : ℚ) * |(F : ℚ)| := by
      field_simp [hL_pos.ne']
    rw [hcancel] at hmul
    have hq_nonneg : (0 : ℚ) ≤ q := by positivity
    have habs : |(q : ℚ) * (F : ℚ)| ≤ 6 := by
      rw [abs_mul, abs_of_nonneg hq_nonneg]; linarith
    have hz : |((q : ℤ) * F)| ≤ 6 := by exact_mod_cast habs
    rcases abs_le.mp hz with ⟨hlo, hhi⟩
    omega
  · intro h
    have hz : |((q : ℤ) * F)| ≤ 6 := abs_le.mpr ⟨by omega, by omega⟩
    have h6 : |(q : ℚ) * (F : ℚ)| ≤ 6 := by exact_mod_cast hz
    have hq_nonneg : (0 : ℚ) ≤ q := by positivity
    rw [abs_mul, abs_of_nonneg hq_nonneg] at h6
    rw [div_le_iff₀ hL_pos]
    nlinarith

/-! ## §2 Private Helpers for `CRY-388`, `CRY-396`, `CRY-399`, `CRY-400`, `CRY-401` -/

private lemma peterson_L2_trunc_coeffs :
    let deg6 : ℕ → ℤ := fun k =>
      match k with
      | 0 => 1 | 1 => 8 | 2 => 44 | 3 => 192 | 4 => 727 | _ => 0
    let mul6 : (ℕ → ℤ) → (ℕ → ℤ) → ℕ → ℤ := fun a b n =>
      ∑ i ∈ Finset.range (n + 1), a i * b (n - i)
    let pow6 : (ℕ → ℤ) → ℕ → ℕ → ℤ := fun a m =>
      Nat.rec (fun n => if n = 0 then 1 else 0) (fun _ acc => mul6 a acc) m
    let phi1 : ℕ → ℤ := fun n =>
      match n with
      | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 0 | 4 => 0 | 5 => 1 | _ => 0
    let phi2 : ℕ → ℤ := fun n =>
      match n with
      | 0 => 1 | 2 => -1 | 4 => -1 | _ => 0
    let phi4 : ℕ → ℤ := fun n =>
      match n with
      | 0 => 1 | 4 => -1 | _ => 0
    let q2F : ℕ → ℤ := fun n => if 2 ≤ n then deg6 (n - 2) else 0
    ∀ n < 7, mul6 (mul6 q2F (pow6 phi1 8)) phi4 n = phi4 n - phi2 n := by
  intro deg6 mul6 pow6 phi1 phi2 phi4 q2F
  have hmul_congr : ∀ (a b1 b2 : ℕ → ℤ) (N : ℕ),
      (∀ k ≤ N, b1 k = b2 k) → ∀ n ≤ N, mul6 a b1 n = mul6 a b2 n := by
    intro a b1 b2 N hb n hn
    dsimp only [mul6]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : n - i ≤ N := by omega
    rw [hb (n - i) hi_le]
  let p0 : ℕ → ℤ := fun n => if n = 0 then 1 else 0
  let p1 : ℕ → ℤ := fun n => match n with | 0 => 1 | 1 => -1 | 2 => -1 | 5 => 1 | _ => 0
  let p2 : ℕ → ℤ := fun n => match n with
    | 0 => 1 | 1 => -2 | 2 => -1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => -2 | _ => 0
  let p3 : ℕ → ℤ := fun n => match n with
    | 0 => 1 | 1 => -3 | 2 => 0 | 3 => 5 | 4 => 0 | 5 => 0 | 6 => -7 | _ => 0
  let p4 : ℕ → ℤ := fun n => match n with
    | 0 => 1 | 1 => -4 | 2 => 2 | 3 => 8 | 4 => -5 | 5 => -4 | 6 => -10 | _ => 0
  let p5 : ℕ → ℤ := fun n => match n with
    | 0 => 1 | 1 => -5 | 2 => 5 | 3 => 10 | 4 => -15 | 5 => -6 | 6 => -5 | _ => 0
  let p6 : ℕ → ℤ := fun n => match n with
    | 0 => 1 | 1 => -6 | 2 => 9 | 3 => 10 | 4 => -30 | 5 => 0 | 6 => 11 | _ => 0
  let p7 : ℕ → ℤ := fun n => match n with
    | 0 => 1 | 1 => -7 | 2 => 14 | 3 => 7 | 4 => -49 | 5 => 21 | 6 => 35 | _ => 0
  let p8 : ℕ → ℤ := fun n => match n with
    | 0 => 1 | 1 => -8 | 2 => 20 | 3 => 0 | 4 => -70 | 5 => 64 | 6 => 56 | _ => 0
  have hp0 : ∀ n ≤ 6, pow6 phi1 0 n = p0 n := fun _ _ => rfl
  have hp1 : ∀ n ≤ 6, pow6 phi1 1 n = p1 n := by
    have hs : ∀ n ≤ 6, mul6 phi1 p0 n = p1 n := by decide
    intro n hn; change mul6 phi1 (pow6 phi1 0) n = p1 n
    rw [hmul_congr phi1 (pow6 phi1 0) p0 6 hp0 n hn, hs n hn]
  have hp2 : ∀ n ≤ 6, pow6 phi1 2 n = p2 n := by
    have hs : ∀ n ≤ 6, mul6 phi1 p1 n = p2 n := by decide
    intro n hn; change mul6 phi1 (pow6 phi1 1) n = p2 n
    rw [hmul_congr phi1 (pow6 phi1 1) p1 6 hp1 n hn, hs n hn]
  have hp3 : ∀ n ≤ 6, pow6 phi1 3 n = p3 n := by
    have hs : ∀ n ≤ 6, mul6 phi1 p2 n = p3 n := by decide
    intro n hn; change mul6 phi1 (pow6 phi1 2) n = p3 n
    rw [hmul_congr phi1 (pow6 phi1 2) p2 6 hp2 n hn, hs n hn]
  have hp4 : ∀ n ≤ 6, pow6 phi1 4 n = p4 n := by
    have hs : ∀ n ≤ 6, mul6 phi1 p3 n = p4 n := by decide
    intro n hn; change mul6 phi1 (pow6 phi1 3) n = p4 n
    rw [hmul_congr phi1 (pow6 phi1 3) p3 6 hp3 n hn, hs n hn]
  have hp5 : ∀ n ≤ 6, pow6 phi1 5 n = p5 n := by
    have hs : ∀ n ≤ 6, mul6 phi1 p4 n = p5 n := by decide
    intro n hn; change mul6 phi1 (pow6 phi1 4) n = p5 n
    rw [hmul_congr phi1 (pow6 phi1 4) p4 6 hp4 n hn, hs n hn]
  have hp6 : ∀ n ≤ 6, pow6 phi1 6 n = p6 n := by
    have hs : ∀ n ≤ 6, mul6 phi1 p5 n = p6 n := by decide
    intro n hn; change mul6 phi1 (pow6 phi1 5) n = p6 n
    rw [hmul_congr phi1 (pow6 phi1 5) p5 6 hp5 n hn, hs n hn]
  have hp7 : ∀ n ≤ 6, pow6 phi1 7 n = p7 n := by
    have hs : ∀ n ≤ 6, mul6 phi1 p6 n = p7 n := by decide
    intro n hn; change mul6 phi1 (pow6 phi1 6) n = p7 n
    rw [hmul_congr phi1 (pow6 phi1 6) p6 6 hp6 n hn, hs n hn]
  have hp8 : ∀ n ≤ 6, pow6 phi1 8 n = p8 n := by
    have hs : ∀ n ≤ 6, mul6 phi1 p7 n = p8 n := by decide
    intro n hn; change mul6 phi1 (pow6 phi1 7) n = p8 n
    rw [hmul_congr phi1 (pow6 phi1 7) p7 6 hp7 n hn, hs n hn]
  let t1 : ℕ → ℤ := fun n => match n with | 2 => 1 | 6 => 1 | _ => 0
  have ht1 : ∀ n ≤ 6, mul6 q2F (pow6 phi1 8) n = t1 n := by
    have hs : ∀ n ≤ 6, mul6 q2F p8 n = t1 n := by decide
    intro n hn; rw [hmul_congr q2F (pow6 phi1 8) p8 6 hp8 n hn, hs n hn]
  have hmul_congr_left : ∀ (a1 a2 b : ℕ → ℤ) (N : ℕ),
      (∀ k ≤ N, a1 k = a2 k) → ∀ n ≤ N, mul6 a1 b n = mul6 a2 b n := by
    intro a1 a2 b N ha n hn
    dsimp only [mul6]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ N := by
      have hi_lt : i < n + 1 := Finset.mem_range.mp hi
      omega
    rw [ha i hi_le]
  have hfin : ∀ n ≤ 6, mul6 t1 phi4 n = phi4 n - phi2 n := by decide
  intro n hn
  have hn6 : n ≤ 6 := by omega
  rw [hmul_congr_left (mul6 q2F (pow6 phi1 8)) t1 phi4 6 ht1 n hn6, hfin n hn6]

private lemma cot_pi_div_three :
    Real.cos (Real.pi / 3) / Real.sin (Real.pi / 3) = 1 / Real.sqrt 3 := by
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [h3.ne']

private lemma pf16_3plus5_matrix_poly {R : Type*} [Ring R] [Algebra ℝ R]
    (s_par_sq s_perp_sq m : ℝ) (S_par S_perp PF : R)
    (hSpar2 : S_par * S_par = s_par_sq • (1 : R))
    (hSperp2 : S_perp * S_perp = s_perp_sq • (1 : R))
    (hPF2 : PF * PF = 1)
    (hpar_perp : S_par * S_perp = -(S_perp * S_par))
    (hpar_PF : PF * S_par = -(S_par * PF))
    (hperp_PF : PF * S_perp = S_perp * PF)
    (hsperp_nn : 0 ≤ s_perp_sq) :
    let H : R := S_par + S_perp + m • PF
    let r : ℝ := Real.sqrt s_perp_sq
    (H * H - (s_par_sq + (r + m) ^ 2) • (1 : R)) *
      (H * H - (s_par_sq + (r - m) ^ 2) • (1 : R)) = 0 := by
  intro H r
  have hr2 : r ^ 2 = s_perp_sq := Real.sq_sqrt hsperp_nn
  have hSpar_PF : S_par * PF = -(PF * S_par) := by rw [hpar_PF, neg_neg]
  have hH2 : H * H = (s_par_sq + s_perp_sq + m ^ 2) • (1 : R) + (2 * m) • (S_perp * PF) := by
    dsimp only [H]
    calc (S_par + S_perp + m • PF) * (S_par + S_perp + m • PF)
        = S_par * S_par + (S_par * S_perp + S_perp * S_par) +
            m • (S_par * PF + PF * S_par) + S_perp * S_perp +
            m • (S_perp * PF + PF * S_perp) + (m * m) • (PF * PF) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
            module
      _ = s_par_sq • (1 : R) + 0 + m • (0 : R) + s_perp_sq • 1 +
            m • (S_perp * PF + S_perp * PF) + m ^ 2 • 1 := by
            rw [hSpar2, hpar_perp, neg_add_cancel, hSpar_PF, neg_add_cancel, hSperp2,
              hperp_PF, hPF2, sq]
      _ = (s_par_sq + s_perp_sq + m ^ 2) • (1 : R) + (2 * m) • (S_perp * PF) := by
            simp only [add_zero, smul_zero]
            module
  have hQ2 : (S_perp * PF) * (S_perp * PF) = s_perp_sq • (1 : R) := by
    calc (S_perp * PF) * (S_perp * PF)
        = S_perp * (PF * S_perp) * PF := by simp only [mul_assoc]
      _ = S_perp * (S_perp * PF) * PF := by rw [hperp_PF]
      _ = (S_perp * S_perp) * (PF * PF) := by simp only [mul_assoc]
      _ = (s_perp_sq • (1 : R)) * 1 := by rw [hSperp2, hPF2]
      _ = s_perp_sq • (1 : R) := by rw [mul_one]
  set A : R := (2 * m) • (S_perp * PF)
  have hA2 : A * A = (4 * m ^ 2 * s_perp_sq) • (1 : R) := by
    dsimp only [A]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hQ2, smul_smul]
    congr 1; ring
  have hF1 : H * H - (s_par_sq + (r + m) ^ 2) • (1 : R) = A - (2 * m * r) • (1 : R) := by
    rw [hH2, ← hr2]
    have hs1 : (s_par_sq + r ^ 2 + m ^ 2) - (s_par_sq + (r + m) ^ 2) = -(2 * m * r) := by ring
    calc (s_par_sq + r ^ 2 + m ^ 2) • (1 : R) + A - (s_par_sq + (r + m) ^ 2) • 1
        = A + ((s_par_sq + r ^ 2 + m ^ 2) - (s_par_sq + (r + m) ^ 2)) • (1 : R) := by module
      _ = A + (-(2 * m * r)) • (1 : R) := by rw [hs1]
      _ = A - (2 * m * r) • (1 : R) := by module
  have hF2 : H * H - (s_par_sq + (r - m) ^ 2) • (1 : R) = A + (2 * m * r) • (1 : R) := by
    rw [hH2, ← hr2]
    have hs2 : (s_par_sq + r ^ 2 + m ^ 2) - (s_par_sq + (r - m) ^ 2) = 2 * m * r := by ring
    calc (s_par_sq + r ^ 2 + m ^ 2) • (1 : R) + A - (s_par_sq + (r - m) ^ 2) • 1
        = A + ((s_par_sq + r ^ 2 + m ^ 2) - (s_par_sq + (r - m) ^ 2)) • (1 : R) := by module
      _ = A + (2 * m * r) • (1 : R) := by rw [hs2]
  rw [hF1, hF2]
  calc (A - (2 * m * r) • (1 : R)) * (A + (2 * m * r) • (1 : R))
      = A * A - ((2 * m * r) * (2 * m * r)) • (1 : R) := by
          simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          module
    _ = (4 * m ^ 2 * s_perp_sq) • (1 : R) - (4 * m ^ 2 * r ^ 2) • (1 : R) := by
          rw [hA2]
          congr 2; ring
    _ = 0 := by rw [hr2, sub_self]

private lemma tan_div_self_gt_one (E : ℝ) (h0 : 0 < E) (hpi : E < Real.pi / 2) :
    1 < Real.tan E / E := by
  let g : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * Real.sin t) t := by
    intro t
    have hs := Real.hasDerivAt_sin t
    have hm := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    refine (hs.sub hm).congr_deriv ?_
    simp only [id]; ring
  have hpos : ∀ t ∈ Set.Ioo 0 E, 0 < t * Real.sin t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have htpi : t < Real.pi := by linarith [ht.2, Real.pi_pos]
    exact mul_pos ht0 (Real.sin_pos_of_pos_of_lt_pi ht0 htpi)
  have hmono : StrictMonoOn g (Set.Icc 0 E) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => t * Real.sin t) (convex_Icc 0 E)
    · intro t _; exact (hg_deriv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg_deriv t).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact hpos t ht
  have hgE : 0 < g E := by
    have hg0 : g 0 = 0 := by simp [g]
    rw [← hg0]
    exact hmono ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0
  have hcos : 0 < Real.cos E := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  have hsin_gt : E * Real.cos E < Real.sin E := by
    dsimp [g] at hgE; linarith
  have htan_gt : E < Real.tan E := by
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos]
    exact hsin_gt
  rwa [lt_div_iff₀ h0, one_mul]

private lemma d8_universal_cl8_two_channel_impossible
    (K : Fin 8 → Matrix (Fin 32) (Fin 32) ℝ)
    (M Gs Gm P : Matrix (Fin 32) (Fin 32) ℝ)
    (hK_sq : ∀ a, K a * K a = 1)
    (hK_ac : ∀ a b, a ≠ b → K a * K b = -(K b * K a))
    (hM2 : M * M = 1)
    (hGs2 : Gs * Gs = -1)
    (hGm2 : Gm * Gm = -1)
    (hP2 : P * P = 1)
    (hMK : ∀ a, M * K a = -(K a * M))
    (hGsK : ∀ a, Gs * K a = -(K a * Gs))
    (hGmK : ∀ a, Gm * K a = K a * Gm)
    (hPK : ∀ a, P * K a = K a * P)
    (hGsM : Gs * M = M * Gs)
    (hGmM : Gm * M = -(M * Gm))
    (hGsGm : Gs * Gm = Gm * Gs)
    (hPM : P * M = M * P)
    (hPGs : P * Gs = -(Gs * P))
    (hPGm : P * Gm = -(Gm * P)) :
    False := by
  let prodL : List (Fin 8) → (Fin 8 → Bool) → Matrix (Fin 32) (Fin 32) ℝ := fun l S =>
    l.foldr (fun a acc => if S a then K a * acc else acc) 1
  let prod8 : (Fin 8 → Bool) → Matrix (Fin 32) (Fin 32) ℝ := prodL (List.finRange 8)
  have hK_comm_prodL : ∀ (l : List (Fin 8)) (S : Fin 8 → Bool) (a : Fin 8),
      (a ∉ l) →
      K a * prodL l S = ((-1 : ℝ) ^ (l.countP S)) • (prodL l S * K a) := by
    intro l S a ha
    induction l with
    | nil => simp [prodL]
    | cons b bs ih =>
        rw [List.mem_cons, not_or] at ha
        have ih' := ih ha.2
        dsimp only [prodL] at ih' ⊢
        simp only [List.foldr_cons, List.countP_cons]
        by_cases hSb : S b = true
        · simp only [hSb, ↓reduceIte, pow_succ]
          have hab : a ≠ b := ha.1
          calc K a * (K b * prodL bs S)
              = (K a * K b) * prodL bs S := (Matrix.mul_assoc _ _ _).symm
            _ = -(K b * (K a * prodL bs S)) := by rw [hK_ac a b hab, Matrix.neg_mul, Matrix.mul_assoc]
            _ = -(K b * (((-1 : ℝ) ^ (bs.countP S)) • (prodL bs S * K a))) := by rw [ih']
            _ = ((-1 : ℝ) ^ (bs.countP S) * (-1)) • ((K b * prodL bs S) * K a) := by
                  rw [Matrix.mul_smul, ← neg_smul, ← mul_neg_one, Matrix.mul_assoc]
        · have hSbf : S b = false := Bool.eq_false_iff.mpr hSb
          simp only [hSbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih'
  have hK_comm_prodL_in : ∀ (l : List (Fin 8)) (hl : l.Nodup) (S : Fin 8 → Bool) (a : Fin 8),
      a ∈ l → S a = true →
      K a * prodL l S = ((-1 : ℝ) ^ (l.countP S - 1)) • (prodL l S * K a) := by
    intro l hl S a ha hSa
    induction l with
    | nil => simp at ha
    | cons b bs ih =>
        rw [List.nodup_cons] at hl
        rw [List.mem_cons] at ha
        by_cases hab : a = b
        · subst hab
          have hco := hK_comm_prodL bs S a hl.1
          have hfold : prodL (a :: bs) S = K a * prodL bs S := by
            simp only [prodL, List.foldr_cons, hSa, ↓reduceIte]
          have hcnt : (a :: bs).countP S = bs.countP S + 1 := by
            simp only [List.countP_cons, hSa, ↓reduceIte]
          rw [hfold, hcnt, Nat.add_sub_cancel]
          calc K a * (K a * prodL bs S)
              = prodL bs S := by rw [← Matrix.mul_assoc, hK_sq a, Matrix.one_mul]
            _ = ((-1 : ℝ) ^ bs.countP S) •
                  (((-1 : ℝ) ^ bs.countP S) • prodL bs S) := by
                  rw [smul_smul, ← mul_pow, show (-1 : ℝ) * (-1) = 1 by ring, one_pow, one_smul]
            _ = ((-1 : ℝ) ^ bs.countP S) • (K a * prodL bs S * K a) := by
                  have hk : K a * prodL bs S * K a = ((-1 : ℝ) ^ bs.countP S) • prodL bs S := by
                    rw [hco, Matrix.smul_mul, Matrix.mul_assoc, hK_sq a, Matrix.mul_one]
                  rw [hk]
        · have hbs : a ∈ bs := ha.resolve_left hab
          have ih' := ih hl.2 hbs
          have hpos : 1 ≤ bs.countP S :=
            Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨a, hbs, hSa⟩)
          by_cases hSb : S b = true
          · have hfold : prodL (b :: bs) S = K b * prodL bs S := by
              simp only [prodL, List.foldr_cons, hSb, ↓reduceIte]
            have hcnt : (b :: bs).countP S = bs.countP S + 1 := by
              simp only [List.countP_cons, hSb, ↓reduceIte]
            rw [hfold, hcnt, show bs.countP S + 1 - 1 = (bs.countP S - 1) + 1 by omega, pow_succ]
            calc K a * (K b * prodL bs S)
                = (K a * K b) * prodL bs S := (Matrix.mul_assoc _ _ _).symm
              _ = (-1 : ℝ) • (K b * (K a * prodL bs S)) := by
                    rw [hK_ac a b hab, neg_one_smul, Matrix.neg_mul, Matrix.mul_assoc]
              _ = (-1 : ℝ) • (K b * (((-1 : ℝ) ^ (bs.countP S - 1)) • (prodL bs S * K a))) := by
                    rw [ih']
              _ = ((-1 : ℝ) ^ (bs.countP S - 1) * (-1)) • ((K b * prodL bs S) * K a) := by
                    rw [Matrix.mul_smul, smul_smul, mul_comm, Matrix.mul_assoc]
          · have hSbf : S b = false := Bool.eq_false_iff.mpr hSb
            have hfold : prodL (b :: bs) S = prodL bs S := by
              simp only [prodL, List.foldr_cons, hSbf, Bool.false_eq_true, ↓reduceIte]
            have hcnt : (b :: bs).countP S = bs.countP S := by
              simp only [List.countP_cons, hSbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [hfold, hcnt]
            exact ih'
  have hprodL_mul : ∀ (l : List (Fin 8)) (hl : l.Nodup) (S T : Fin 8 → Bool),
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        prodL l S * prodL l T = ε • prodL l (fun a => xor (S a) (T a)) := by
    intro l hl S T
    induction l with
    | nil => exact ⟨1, Or.inl rfl, by simp [prodL]⟩
    | cons a as ih =>
        rw [List.nodup_cons] at hl
        obtain ⟨ε, hε, hih⟩ := ih hl.2
        have hstep : ∀ U : Fin 8 → Bool,
            prodL (a :: as) U = if U a = true then K a * prodL as U else prodL as U :=
          fun U => by simp only [prodL, List.foldr_cons]
        rw [hstep S, hstep T, hstep (fun x => xor (S x) (T x))]
        have haS : K a * prodL as S = ((-1 : ℝ) ^ (as.countP S)) • (prodL as S * K a) :=
          hK_comm_prodL as S a hl.1
        have hSaKa : prodL as S * K a = ((-1 : ℝ) ^ (as.countP S)) • (K a * prodL as S) := by
          rw [haS, smul_smul, ← mul_pow, show (-1 : ℝ) * (-1) = 1 by ring, one_pow, one_smul]
        by_cases hSa : S a = true <;> by_cases hTa : T a = true
        · have hxor : xor (S a) (T a) = false := by rw [hSa, hTa]; rfl
          refine ⟨ε * (-1 : ℝ) ^ (as.countP S), ?_, ?_⟩
          · rcases hε with rfl | rfl <;>
              cases Nat.even_or_odd (as.countP S) with
              | inl he => rw [he.neg_one_pow]; simp
              | inr ho => rw [ho.neg_one_pow]; simp
          · rw [hxor]
            simp only [hSa, hTa, Bool.false_eq_true, ↓reduceIte]
            calc (K a * prodL as S) * (K a * prodL as T)
                = K a * ((prodL as S * K a) * prodL as T) := by simp only [Matrix.mul_assoc]
              _ = K a * ((((-1 : ℝ) ^ (as.countP S)) • (K a * prodL as S)) * prodL as T) := by
                    rw [hSaKa]
              _ = ((-1 : ℝ) ^ (as.countP S)) • ((K a * K a) * (prodL as S * prodL as T)) := by
                    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
              _ = ((-1 : ℝ) ^ (as.countP S)) • (ε • prodL as (fun x => xor (S x) (T x))) := by
                    rw [hK_sq a, Matrix.one_mul, hih]
              _ = (ε * (-1 : ℝ) ^ (as.countP S)) • prodL as (fun x => xor (S x) (T x)) := by
                    rw [smul_smul, mul_comm]
        · have hTaf : T a = false := Bool.eq_false_iff.mpr hTa
          have hxor : xor (S a) (T a) = true := by rw [hSa, hTaf]; rfl
          refine ⟨ε, hε, ?_⟩
          rw [hxor]
          simp only [hSa, hTaf, Bool.false_eq_true, ↓reduceIte]
          rw [Matrix.mul_assoc, hih, Matrix.mul_smul]
        · have hSaf : S a = false := Bool.eq_false_iff.mpr hSa
          have hxor : xor (S a) (T a) = true := by rw [hSaf, hTa]; rfl
          refine ⟨ε * (-1 : ℝ) ^ (as.countP S), ?_, ?_⟩
          · rcases hε with rfl | rfl <;>
              cases Nat.even_or_odd (as.countP S) with
              | inl he => rw [he.neg_one_pow]; simp
              | inr ho => rw [ho.neg_one_pow]; simp
          · rw [hxor]
            simp only [hSaf, hTa, Bool.false_eq_true, ↓reduceIte]
            calc prodL as S * (K a * prodL as T)
                = (prodL as S * K a) * prodL as T := (Matrix.mul_assoc _ _ _).symm
              _ = (((-1 : ℝ) ^ (as.countP S)) • (K a * prodL as S)) * prodL as T := by rw [hSaKa]
              _ = ((-1 : ℝ) ^ (as.countP S)) • (K a * (prodL as S * prodL as T)) := by
                    simp only [Matrix.smul_mul, Matrix.mul_assoc]
              _ = ((-1 : ℝ) ^ (as.countP S)) • (K a * (ε • prodL as (fun x => xor (S x) (T x)))) := by
                    rw [hih]
              _ = (ε * (-1 : ℝ) ^ (as.countP S)) • (K a * prodL as (fun x => xor (S x) (T x))) := by
                    rw [Matrix.mul_smul, smul_smul, mul_comm]
        · have hSaf : S a = false := Bool.eq_false_iff.mpr hSa
          have hTaf : T a = false := Bool.eq_false_iff.mpr hTa
          have hxor : xor (S a) (T a) = false := by rw [hSaf, hTaf]; rfl
          exact ⟨ε, hε, by simpa [hSaf, hTaf, hxor] using hih⟩
  have hX_comm_prodL : ∀ (X : Matrix (Fin 32) (Fin 32) ℝ) (ε : ℝ) (l : List (Fin 8)) (S : Fin 8 → Bool),
      (∀ a ∈ l, X * K a = ε • (K a * X)) →
      X * prodL l S = (ε ^ (l.countP S)) • (prodL l S * X) := by
    intro X ε l S hX
    induction l with
    | nil => simp [prodL]
    | cons a as ih =>
        have hX' := fun b hb => hX b (List.mem_cons_of_mem a hb)
        have ih' := ih hX'
        dsimp only [prodL] at ih' ⊢
        simp only [List.foldr_cons, List.countP_cons]
        by_cases hSa : S a = true
        · simp only [hSa, ↓reduceIte, pow_succ]
          calc X * (K a * prodL as S)
              = (X * K a) * prodL as S := (Matrix.mul_assoc _ _ _).symm
            _ = (ε • (K a * X)) * prodL as S := by rw [hX a (List.mem_cons_self)]
            _ = ε • (K a * (X * prodL as S)) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
            _ = ε • (K a * ((ε ^ (as.countP S)) • (prodL as S * X))) := by rw [ih']
            _ = (ε ^ (as.countP S) * ε) • ((K a * prodL as S) * X) := by
                  rw [Matrix.mul_smul, smul_smul, mul_comm ε _, Matrix.mul_assoc]
        · have hSaf : S a = false := Bool.eq_false_iff.mpr hSa
          simp only [hSaf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih'
  let omega : Matrix (Fin 32) (Fin 32) ℝ := prod8 (fun _ => true)
  have homega2 : omega * omega = 1 := by
    have hsq_len : ∀ (l : List (Fin 8)), l.Nodup →
        prodL l (fun _ => true) * prodL l (fun _ => true) =
          ((-1 : ℝ) ^ (l.length * (l.length - 1) / 2)) • 1 := by
      intro l hl
      induction l with
      | nil => simp [prodL]
      | cons a as ih =>
          rw [List.nodup_cons] at hl
          have ih' := ih hl.2
          have hcomm_a := hK_comm_prodL as (fun _ => true) a hl.1
          have hcnt : as.countP (fun _ => true) = as.length := by simp
          rw [hcnt] at hcomm_a
          dsimp only [prodL] at ih' hcomm_a ⊢
          simp only [List.foldr_cons, ↓reduceIte, List.length_cons]
          have hexp : (as.length + 1) * (as.length + 1 - 1) / 2 =
              as.length + as.length * (as.length - 1) / 2 := by
            cases hl_eq : as.length with
            | zero => simp
            | succ m =>
                have h2 : (m + 2) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
                rw [Nat.add_sub_cancel, h2, Nat.mul_add_div (by omega)]
                rw [Nat.add_sub_cancel]
          rw [hexp, pow_add]
          calc (K a * prodL as (fun _ => true)) * (K a * prodL as (fun _ => true))
              = K a * ((prodL as (fun _ => true) * K a) * prodL as (fun _ => true)) := by
                  simp only [Matrix.mul_assoc]
            _ = K a * ((((-1 : ℝ) ^ as.length) • (K a * prodL as (fun _ => true))) *
                  prodL as (fun _ => true)) := by
                  have hs := congrArg (((-1 : ℝ) ^ as.length) • ·) hcomm_a
                  rw [smul_smul, ← mul_pow, show (-1 : ℝ) * (-1) = 1 by ring, one_pow, one_smul] at hs
                  rw [← hs]
            _ = ((-1 : ℝ) ^ as.length) • ((K a * K a) *
                  (prodL as (fun _ => true) * prodL as (fun _ => true))) := by
                  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
            _ = ((-1 : ℝ) ^ as.length * (-1 : ℝ) ^ (as.length * (as.length - 1) / 2)) • 1 := by
                  rw [hK_sq a, Matrix.one_mul, ih', smul_smul]
    have h8 := hsq_len (List.finRange 8) (List.nodup_finRange 8)
    rw [List.length_finRange] at h8
    norm_num at h8
    exact h8
  have homegaK : ∀ a : Fin 8, omega * K a = -(K a * omega) := by
    intro a
    have h8 := hK_comm_prodL_in (List.finRange 8) (List.nodup_finRange 8)
      (fun _ => true) a (List.mem_finRange a) rfl
    rw [List.countP_true, List.length_finRange] at h8
    norm_num at h8
    exact eq_neg_of_neg h8
  have homegaM : omega * M = M * omega := by
    have h1 := hX_comm_prodL M (-1) (List.finRange 8) (fun _ => true) (fun a _ => by simp [hMK a])
    rw [List.countP_true, List.length_finRange] at h1
    norm_num at h1
    exact h1.symm
  have homegaGs : omega * Gs = Gs * omega := by
    have h1 := hX_comm_prodL Gs (-1) (List.finRange 8) (fun _ => true) (fun a _ => by simp [hGsK a])
    rw [List.countP_true, List.length_finRange] at h1
    norm_num at h1
    exact h1.symm
  have homegaGm : omega * Gm = Gm * omega := by
    have h1 := hX_comm_prodL Gm 1 (List.finRange 8) (fun _ => true) (fun a _ => by simp [hGmK a])
    simp only [one_pow, one_smul] at h1
    exact h1.symm
  have homegaP : omega * P = P * omega := by
    have h1 := hX_comm_prodL P 1 (List.finRange 8) (fun _ => true) (fun a _ => by simp [hPK a])
    simp only [one_pow, one_smul] at h1
    exact h1.symm
  let J := Gm
  let T := omega * P * M
  let Gst := omega * Gs
  have hT2 : T * T = 1 := by
    calc (omega * P * M) * (omega * P * M)
        = (omega * P) * (M * omega) * (P * M) := by simp only [Matrix.mul_assoc]
      _ = (omega * P) * (omega * M) * (P * M) := by rw [← homegaM]
      _ = omega * (P * omega) * M * P * M := by simp only [Matrix.mul_assoc]
      _ = omega * (omega * P) * M * P * M := by rw [← homegaP]
      _ = (omega * omega) * (P * M) * (P * M) := by simp only [Matrix.mul_assoc]
      _ = (P * M) * (P * M) := by rw [homega2, Matrix.one_mul]
      _ = P * (M * P) * M := by simp only [Matrix.mul_assoc]
      _ = P * (P * M) * M := by rw [← hPM]
      _ = (P * P) * (M * M) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP2, hM2, Matrix.one_mul]
  have hGst2 : Gst * Gst = -1 := by
    calc (omega * Gs) * (omega * Gs)
        = omega * (Gs * omega) * Gs := by simp only [Matrix.mul_assoc]
      _ = omega * (omega * Gs) * Gs := by rw [← homegaGs]
      _ = (omega * omega) * (Gs * Gs) := by simp only [Matrix.mul_assoc]
      _ = -1 := by rw [homega2, Matrix.one_mul, hGs2]
  have hTK : ∀ a : Fin 8, T * K a = K a * T := by
    intro a
    calc (omega * P * M) * K a
        = omega * P * (-(K a * M)) := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hMK a, ← Matrix.mul_assoc]
      _ = -(omega * (P * K a) * M) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -((omega * K a) * P * M) := by rw [hPK a]; simp only [Matrix.mul_assoc]
      _ = -((-(K a * omega)) * P * M) := by rw [homegaK a]
      _ = K a * (omega * P * M) := by simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hTP : T * P = P * T := by
    calc (omega * P * M) * P
        = omega * P * (P * M) := by rw [Matrix.mul_assoc, ← hPM, ← Matrix.mul_assoc]
      _ = (omega * P) * P * M := by simp only [Matrix.mul_assoc]
      _ = (P * omega) * P * M := by rw [homegaP]
      _ = P * (omega * P * M) := by simp only [Matrix.mul_assoc]
  have hTJ : T * J = J * T := by
    calc (omega * P * M) * Gm
        = omega * P * (-(Gm * M)) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, eq_neg_of_neg hGmM, ← Matrix.mul_assoc]
      _ = -(omega * (P * Gm) * M) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(omega * (-(Gm * P)) * M) := by rw [hPGm]
      _ = (omega * Gm) * P * M := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = Gm * (omega * P * M) := by rw [homegaGm]; simp only [Matrix.mul_assoc]
  have hGstP : Gst * P = -(P * Gst) := by
    calc (omega * Gs) * P
        = omega * (-(P * Gs)) := by rw [Matrix.mul_assoc, eq_neg_of_neg hPGs]
      _ = -((omega * P) * Gs) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(P * (omega * Gs)) := by rw [homegaP, Matrix.mul_assoc]
  have hGstJ : Gst * J = J * Gst := by
    calc (omega * Gs) * Gm
        = omega * (Gm * Gs) := by rw [Matrix.mul_assoc, hGsGm]
      _ = (omega * Gm) * Gs := (Matrix.mul_assoc _ _ _).symm
      _ = Gm * (omega * Gs) := by rw [homegaGm, Matrix.mul_assoc]
  have hGstT : Gst * T = -(T * Gst) := by
    calc (omega * Gs) * (omega * P * M)
        = (omega * (Gs * omega)) * P * M := by simp only [Matrix.mul_assoc]
      _ = (omega * (omega * Gs)) * P * M := by rw [← homegaGs]
      _ = (omega * omega) * (Gs * P) * M := by simp only [Matrix.mul_assoc]
      _ = -(P * Gs) * M := by rw [homega2, Matrix.one_mul, eq_neg_of_neg hPGs]
      _ = -(P * (Gs * M)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(P * (M * Gs)) := by rw [hGsM]
      _ = -(P * M * Gs) := by rw [Matrix.mul_assoc]
      _ = -((omega * omega) * P * M * Gs) := by rw [homega2, Matrix.one_mul]
      _ = -((omega * (omega * P)) * M * Gs) := by simp only [Matrix.mul_assoc]
      _ = -((omega * (P * omega)) * M * Gs) := by rw [homegaP]
      _ = -(omega * P * (omega * M) * Gs) := by simp only [Matrix.mul_assoc]
      _ = -((omega * P * M) * (omega * Gs)) := by rw [homegaM]; simp only [Matrix.mul_assoc]
  have homega_all : ∀ a, omega * K a = -(K a * omega) := homegaK
  let powMat : Matrix (Fin 32) (Fin 32) ℝ → Fin 2 → Matrix (Fin 32) (Fin 32) ℝ :=
    fun A i => if i = 0 then 1 else A
  let Cmat : Fin 2 × Fin 2 × Fin 2 → Matrix (Fin 32) (Fin 32) ℝ :=
    fun c => powMat T c.1 * powMat P c.2.1 * powMat J c.2.2
  let W : (Fin 2 × Fin 2 × Fin 2 × (Fin 8 → Bool)) → Matrix (Fin 32) (Fin 32) ℝ :=
    fun idx => Cmat (idx.1, idx.2.1, idx.2.2.1) * prod8 idx.2.2.2
  have hcomm_C : ∀ (X : Matrix (Fin 32) (Fin 32) ℝ),
      (∀ a, X * K a = K a * X) → ∀ S, X * prod8 S = prod8 S * X := by
    intro X hX S
    have h1 := hX_comm_prodL X 1 (List.finRange 8) S (fun a _ => by simp [hX a])
    simp only [one_pow, one_smul] at h1
    exact h1
  have hpowK : ∀ (X : Matrix (Fin 32) (Fin 32) ℝ),
      (∀ a, X * K a = K a * X) → ∀ (i : Fin 2) (a : Fin 8),
      powMat X i * K a = K a * powMat X i := by
    intro X hX i a
    rcases fin2_cases i with rfl | rfl
    · simp [powMat]
    · simp [powMat, hX a]
  have hC_prod : ∀ c S, Cmat c * prod8 S = prod8 S * Cmat c := by
    intro c S
    apply hcomm_C _ (fun a => ?_) S
    dsimp only [Cmat]
    calc powMat T c.1 * powMat P c.2.1 * powMat J c.2.2 * K a
        = powMat T c.1 * powMat P c.2.1 * (powMat J c.2.2 * K a) := Matrix.mul_assoc _ _ _
      _ = powMat T c.1 * (powMat P c.2.1 * K a) * powMat J c.2.2 := by
            rw [hpowK J hGmK c.2.2 a]; simp only [Matrix.mul_assoc]
      _ = (powMat T c.1 * K a) * powMat P c.2.1 * powMat J c.2.2 := by
            rw [hpowK P hPK c.2.1 a]; simp only [Matrix.mul_assoc]
      _ = K a * (powMat T c.1 * powMat P c.2.1 * powMat J c.2.2) := by
            rw [hpowK T hTK c.1 a]; simp only [Matrix.mul_assoc]
  have hprodL_false : ∀ l : List (Fin 8), prodL l (fun _ => false) = 1 := by
    intro l; induction l with | nil => simp [prodL] | cons x xs ih => simp [prodL]
  have hP2_s : P * P = (1 : ℝ) • (1 : Matrix (Fin 32) (Fin 32) ℝ) := by
    rw [one_smul]; exact hP2
  have hGm2_s : J * J = (-1 : ℝ) • (1 : Matrix (Fin 32) (Fin 32) ℝ) := by
    rw [neg_one_smul]; exact hGm2
  have hGst2_s : Gst * Gst = (-1 : ℝ) • (1 : Matrix (Fin 32) (Fin 32) ℝ) := by
    rw [neg_one_smul]; exact hGst2
  have hP_011 : P * (P * J) = -((P * J) * P) := by
    have hJP : J * P = -(P * J) := eq_neg_of_neg hPGm
    calc P * (P * J) = (P * P) * J := (Matrix.mul_assoc _ _ _).symm
      _ = J := by rw [hP2, Matrix.one_mul]
      _ = (P * P) * J := by rw [hP2, Matrix.one_mul]
      _ = P * (P * J) := Matrix.mul_assoc _ _ _
      _ = -(P * (J * P)) := by rw [hJP]; simp only [Matrix.mul_neg, neg_neg]
      _ = -((P * J) * P) := by rw [Matrix.mul_assoc]
  have hP_101 : P * (T * J) = -((T * J) * P) := by
    calc P * (T * J) = (P * T) * J := (Matrix.mul_assoc _ _ _).symm
      _ = (T * P) * J := by rw [← hTP]
      _ = T * (P * J) := Matrix.mul_assoc _ _ _
      _ = T * (-(J * P)) := by rw [hPGm]
      _ = -((T * J) * P) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
  have hJ_110 : J * (T * P) = -((T * P) * J) := by
    have hJP : J * P = -(P * J) := eq_neg_of_neg hPGm
    calc J * (T * P) = (J * T) * P := (Matrix.mul_assoc _ _ _).symm
      _ = (T * J) * P := by rw [← hTJ]
      _ = T * (J * P) := Matrix.mul_assoc _ _ _
      _ = T * (-(P * J)) := by rw [hJP]
      _ = -((T * P) * J) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
  have hP_111 : P * (T * P * J) = -((T * P * J) * P) := by
    calc P * (T * P * J) = (P * T) * (P * J) := by simp only [Matrix.mul_assoc]
      _ = (T * P) * (-(J * P)) := by rw [← hTP, hPGm]
      _ = -((T * P * J) * P) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
  have htrace_zero : ∀ idx, idx ≠ (0, 0, 0, fun _ => false) → (W idx).trace = 0 := by
    intro ⟨t, p, j, S⟩ hne
    by_cases hS : S = fun _ => false
    · subst hS
      have hfalse : prod8 (fun _ => false) = 1 := hprodL_false (List.finRange 8)
      have hcne : (t, p, j) ≠ (0, 0, 0) := fun h => hne (by
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨ht, hp, hj⟩; subst ht hp hj; rfl)
      dsimp only [W]
      rw [hfalse, Matrix.mul_one]
      rcases fin2_cases t with rfl | rfl <;> rcases fin2_cases p with rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl
      · exact absurd rfl hcne
      · have hC : Cmat (0, 0, 1) = J := by simp [Cmat, powMat]
        rw [hC]; exact trace_eq_zero_of_anticomm_sq_pm_one P J 1 (Or.inl rfl) hP2_s hPGm
      · have hC : Cmat (0, 1, 0) = P := by simp [Cmat, powMat]
        rw [hC]; exact trace_eq_zero_of_anticomm_sq_pm_one J P (-1) (Or.inr rfl) hGm2_s (eq_neg_of_neg hPGm)
      · have hC : Cmat (0, 1, 1) = P * J := by simp [Cmat, powMat]
        rw [hC]; exact trace_eq_zero_of_anticomm_sq_pm_one P (P * J) 1 (Or.inl rfl) hP2_s hP_011
      · have hC : Cmat (1, 0, 0) = T := by simp [Cmat, powMat]
        rw [hC]; exact trace_eq_zero_of_anticomm_sq_pm_one Gst T (-1) (Or.inr rfl) hGst2_s hGstT
      · have hC : Cmat (1, 0, 1) = T * J := by simp [Cmat, powMat]
        rw [hC]; exact trace_eq_zero_of_anticomm_sq_pm_one P (T * J) 1 (Or.inl rfl) hP2_s hP_101
      · have hC : Cmat (1, 1, 0) = T * P := by simp [Cmat, powMat]
        rw [hC]; exact trace_eq_zero_of_anticomm_sq_pm_one J (T * P) (-1) (Or.inr rfl) hGm2_s hJ_110
      · have hC : Cmat (1, 1, 1) = T * P * J := by simp [Cmat, powMat]
        rw [hC]; exact trace_eq_zero_of_anticomm_sq_pm_one P (T * P * J) 1 (Or.inl rfl) hP2_s hP_111
    · have hex : ∃ a : Fin 8, S a = true := by
        by_contra hnone
        apply hS; ext a
        cases hsa : S a
        · rfl
        · exact absurd ⟨a, hsa⟩ hnone
      obtain ⟨a, ha⟩ := hex
      have hCK : K a * Cmat (t, p, j) = Cmat (t, p, j) * K a := by
        have h1 : Cmat (t, p, j) * K a = K a * Cmat (t, p, j) := by
          dsimp only [Cmat]
          calc powMat T t * powMat P p * powMat J j * K a
              = powMat T t * powMat P p * (powMat J j * K a) := Matrix.mul_assoc _ _ _
            _ = powMat T t * (powMat P p * K a) * powMat J j := by
                  rw [hpowK J hGmK j a]; simp only [Matrix.mul_assoc]
            _ = (powMat T t * K a) * powMat P p * powMat J j := by
                  rw [hpowK P hPK p a]; simp only [Matrix.mul_assoc]
            _ = K a * (powMat T t * powMat P p * powMat J j) := by
                  rw [hpowK T hTK t a]; simp only [Matrix.mul_assoc]
        exact h1.symm
      cases Nat.even_or_odd ((List.finRange 8).countP S) with
      | inl heven =>
          have hpos : 1 ≤ (List.finRange 8).countP S :=
            Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨a, List.mem_finRange a, ha⟩)
          have hantiP : K a * prod8 S = -(prod8 S * K a) := by
            have h1 := hK_comm_prodL_in (List.finRange 8) (List.nodup_finRange 8) S a
              (List.mem_finRange a) ha
            rcases heven with ⟨m, hm⟩
            have hodd : Odd ((List.finRange 8).countP S - 1) := ⟨m - 1, by omega⟩
            rw [hodd.neg_one_pow, neg_one_smul] at h1
            exact h1
          have hKa_s : K a * K a = (1 : ℝ) • (1 : Matrix (Fin 32) (Fin 32) ℝ) := by
            rw [one_smul]; exact hK_sq a
          apply trace_eq_zero_of_anticomm_sq_pm_one (K a) _ 1 (Or.inl rfl) hKa_s
          dsimp only [W]
          calc K a * (Cmat (t, p, j) * prod8 S)
              = (K a * Cmat (t, p, j)) * prod8 S := (Matrix.mul_assoc _ _ _).symm
            _ = Cmat (t, p, j) * (K a * prod8 S) := by rw [hCK, Matrix.mul_assoc]
            _ = -(Cmat (t, p, j) * prod8 S * K a) := by
                  rw [hantiP, Matrix.mul_neg]
                  exact congrArg Neg.neg (Matrix.mul_assoc (Cmat (t, p, j)) (prod8 S) (K a)).symm
      | inr hodd =>
          have hantiO : omega * prod8 S = -(prod8 S * omega) := by
            have h1 := hX_comm_prodL omega (-1) (List.finRange 8) S (fun b _ => by simp [homegaK b])
            rw [hodd.neg_one_pow, neg_one_smul] at h1
            exact h1
          have hOmT : omega * T = T * omega := by
            calc omega * (omega * P * M) = (omega * omega) * P * M := by simp only [Matrix.mul_assoc]
              _ = P * M := by rw [homega2, Matrix.one_mul]
              _ = (omega * omega) * P * M := by rw [homega2, Matrix.one_mul]
              _ = omega * (P * omega) * M := by rw [← homegaP]; simp only [Matrix.mul_assoc]
              _ = omega * P * (omega * M) := by simp only [Matrix.mul_assoc]
              _ = (omega * P * M) * omega := by rw [homegaM]; simp only [Matrix.mul_assoc]
          have hpowOm : ∀ (X : Matrix (Fin 32) (Fin 32) ℝ), omega * X = X * omega →
              ∀ (i : Fin 2), omega * powMat X i = powMat X i * omega := by
            intro X hX i
            rcases fin2_cases i with rfl | rfl
            · simp [powMat]
            · simp [powMat, hX]
          have homegaC : omega * Cmat (t, p, j) = Cmat (t, p, j) * omega := by
            dsimp only [Cmat]
            calc omega * (powMat T t * powMat P p * powMat J j)
                = (omega * powMat T t) * powMat P p * powMat J j := by simp only [Matrix.mul_assoc]
              _ = powMat T t * (omega * powMat P p) * powMat J j := by
                    rw [hpowOm T hOmT t]; simp only [Matrix.mul_assoc]
              _ = powMat T t * powMat P p * (omega * powMat J j) := by
                    rw [hpowOm P homegaP p]; simp only [Matrix.mul_assoc]
              _ = powMat T t * powMat P p * powMat J j * omega := by
                    rw [hpowOm J homegaGm j]; simp only [Matrix.mul_assoc]
          have homega2_s : omega * omega = (1 : ℝ) • (1 : Matrix (Fin 32) (Fin 32) ℝ) := by
            rw [one_smul]; exact homega2
          apply trace_eq_zero_of_anticomm_sq_pm_one omega _ 1 (Or.inl rfl) homega2_s
          dsimp only [W]
          calc omega * (Cmat (t, p, j) * prod8 S)
              = (omega * Cmat (t, p, j)) * prod8 S := (Matrix.mul_assoc _ _ _).symm
            _ = Cmat (t, p, j) * (omega * prod8 S) := by rw [homegaC, Matrix.mul_assoc]
            _ = -(Cmat (t, p, j) * prod8 S * omega) := by
                  rw [hantiO, Matrix.mul_neg]
                  exact congrArg Neg.neg (Matrix.mul_assoc (Cmat (t, p, j)) (prod8 S) omega).symm
  -- Now prove W is LinearIndependent over ℝ using trace orthogonality!
  have hW_lin : LinearIndependent ℝ W := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx0
    rcases idx0 with ⟨t0, p0, j0, S0⟩
    let C0_adj := powMat J j0 * powMat P p0 * powMat T t0
    let W0_adj := prod8 S0 * C0_adj
    have hmul_adj : ∀ idx, ∃ (ε : ℝ) (idx' : Fin 2 × Fin 2 × Fin 2 × (Fin 8 → Bool)),
        (ε = 1 ∨ ε = -1) ∧ W0_adj * W idx = ε • W idx' ∧
        (idx' = (0, 0, 0, fun _ => false) ↔ idx = (t0, p0, j0, S0)) := by
      intro ⟨t, p, j, S⟩
      have hC_step : ∀ (x0 x : Fin 2) (A : Matrix (Fin 32) (Fin 32) ℝ) (s : ℝ),
          A * A = s • 1 → (s = 1 ∨ s = -1) →
          ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ powMat A x0 * powMat A x =
            e • powMat A (if x0 = x then 0 else 1) := by
        intro x0 x A s hA2 hs
        rcases fin2_cases x0 with rfl | rfl <;> rcases fin2_cases x with rfl | rfl
        · exact ⟨1, Or.inl rfl, by simp [powMat]⟩
        · exact ⟨1, Or.inl rfl, by simp [powMat]⟩
        · exact ⟨1, Or.inl rfl, by simp [powMat]⟩
        · refine ⟨s, hs, ?_⟩
          simp [powMat, hA2]
      obtain ⟨eT, heT, hmT⟩ := hC_step t0 t T 1 (by rw [one_smul]; exact hT2) (Or.inl rfl)
      -- Simplify C0_adj * Cmat (t, p, j)
      have hCC : ∃ (eC : ℝ) (t' p' j' : Fin 2), (eC = 1 ∨ eC = -1) ∧
          C0_adj * Cmat (t, p, j) = eC • Cmat (t', p', j') ∧
          ((t', p', j') = (0, 0, 0) ↔ (t, p, j) = (t0, p0, j0)) := by
        have hPT : ∀ (a b : Fin 2), powMat P a * powMat T b = powMat T b * powMat P a := fun a b => by
          rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
          · simp [powMat]
          · simp [powMat]
          · simp [powMat]
          · simp [powMat, hTP]
        have hJT : ∀ (a b : Fin 2), powMat J a * powMat T b = powMat T b * powMat J a := fun a b => by
          rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
          · simp [powMat]
          · simp [powMat]
          · simp [powMat]
          · simp [powMat, hTJ]
        have hJP : ∀ (a b : Fin 2), ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
            powMat J a * powMat P b = e • (powMat P b * powMat J a) := fun a b => by
          have hJP1 : J * P = -(P * J) := eq_neg_of_neg hPGm
          rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
          · exact ⟨1, Or.inl rfl, by simp [powMat]⟩
          · exact ⟨1, Or.inl rfl, by simp [powMat]⟩
          · exact ⟨1, Or.inl rfl, by simp [powMat]⟩
          · exact ⟨-1, Or.inr rfl, by simp [powMat, hJP1]⟩
        obtain ⟨eP, heP, hmP⟩ := hC_step p0 p P 1 (by rw [one_smul]; exact hP2) (Or.inl rfl)
        obtain ⟨eJ, heJ, hmJ⟩ := hC_step j0 j J (-1) hGm2_s (Or.inr rfl)
        let t' := if t0 = t then (0 : Fin 2) else 1
        let p' := if p0 = p then (0 : Fin 2) else 1
        let j' := if j0 = j then (0 : Fin 2) else 1
        obtain ⟨e1, he1, hJP1⟩ := hJP j0 p'
        have hord : powMat J j0 * powMat P p0 * powMat T t0 * (powMat T t * powMat P p * powMat J j) =
            (eT * eP * e1 * eJ) • (powMat T t' * powMat P p' * powMat J j') := by
          have h1 : powMat T t0 * (powMat T t * powMat P p * powMat J j) =
              eT • (powMat T t' * powMat P p * powMat J j) := by
            calc powMat T t0 * (powMat T t * powMat P p * powMat J j)
                = (powMat T t0 * powMat T t) * powMat P p * powMat J j := by
                    simp only [Matrix.mul_assoc]
              _ = (eT • powMat T t') * powMat P p * powMat J j := by rw [hmT]
              _ = eT • (powMat T t' * powMat P p * powMat J j) := by
                    simp only [Matrix.smul_mul]
          have h2 : powMat P p0 * (powMat T t' * powMat P p * powMat J j) =
              eP • (powMat T t' * powMat P p' * powMat J j) := by
            calc powMat P p0 * (powMat T t' * powMat P p * powMat J j)
                = (powMat P p0 * powMat T t') * powMat P p * powMat J j := by
                    simp only [Matrix.mul_assoc]
              _ = (powMat T t' * powMat P p0) * powMat P p * powMat J j := by rw [hPT p0 t']
              _ = powMat T t' * (powMat P p0 * powMat P p) * powMat J j := by
                    simp only [Matrix.mul_assoc]
              _ = powMat T t' * (eP • powMat P p') * powMat J j := by rw [hmP]
              _ = eP • (powMat T t' * powMat P p' * powMat J j) := by
                    simp only [Matrix.mul_smul, Matrix.smul_mul]
          have h3 : powMat J j0 * (powMat T t' * powMat P p' * powMat J j) =
              (e1 * eJ) • (powMat T t' * powMat P p' * powMat J j') := by
            calc powMat J j0 * (powMat T t' * powMat P p' * powMat J j)
                = (powMat J j0 * powMat T t') * powMat P p' * powMat J j := by
                    simp only [Matrix.mul_assoc]
              _ = (powMat T t' * powMat J j0) * powMat P p' * powMat J j := by rw [hJT j0 t']
              _ = powMat T t' * (powMat J j0 * powMat P p') * powMat J j := by
                    simp only [Matrix.mul_assoc]
              _ = powMat T t' * (e1 • (powMat P p' * powMat J j0)) * powMat J j := by rw [hJP1]
              _ = e1 • (powMat T t' * powMat P p' * (powMat J j0 * powMat J j)) := by
                    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
              _ = e1 • (powMat T t' * powMat P p' * (eJ • powMat J j')) := by rw [hmJ]
              _ = (e1 * eJ) • (powMat T t' * powMat P p' * powMat J j') := by
                    simp only [Matrix.mul_smul, smul_smul]
          calc C0_adj * Cmat (t, p, j)
              = powMat J j0 * (powMat P p0 * (powMat T t0 * (powMat T t * powMat P p * powMat J j))) := by
                  dsimp only [C0_adj, Cmat]; simp only [Matrix.mul_assoc]
            _ = powMat J j0 * (powMat P p0 * (eT • (powMat T t' * powMat P p * powMat J j))) := by rw [h1]
            _ = eT • (powMat J j0 * (powMat P p0 * (powMat T t' * powMat P p * powMat J j))) := by
                  simp only [Matrix.mul_smul]
            _ = eT • (powMat J j0 * (eP • (powMat T t' * powMat P p' * powMat J j))) := by rw [h2]
            _ = (eT * eP) • (powMat J j0 * (powMat T t' * powMat P p' * powMat J j)) := by
                  simp only [Matrix.mul_smul, smul_smul]
            _ = (eT * eP) • ((e1 * eJ) • (powMat T t' * powMat P p' * powMat J j')) := by rw [h3]
            _ = (eT * eP * e1 * eJ) • (powMat T t' * powMat P p' * powMat J j') := by
                  rw [smul_smul]; congr 1; ring
        refine ⟨eT * eP * e1 * eJ, t', p', j', ?_, hord, ?_⟩
        · rcases heT with rfl | rfl <;> rcases heP with rfl | rfl <;>
            rcases he1 with rfl | rfl <;> rcases heJ with rfl | rfl <;> norm_num
        · constructor
          · intro h0s
            simp only [Prod.mk.injEq] at h0s
            rcases h0s with ⟨ht', hp', hj'⟩
            have ht0 : t = t0 := by
              by_contra hne; simp [t', Ne.symm hne] at ht'
            have hp0 : p = p0 := by
              by_contra hne; simp [p', Ne.symm hne] at hp'
            have hj0 : j = j0 := by
              by_contra hne; simp [j', Ne.symm hne] at hj'
            subst ht0 hp0 hj0; rfl
          · intro heq
            rcases heq with ⟨rfl, rfl, rfl⟩
            simp [t', p', j']
      obtain ⟨eC, t', p', j', heC, hC_eq, hC_iff⟩ := hCC
      obtain ⟨eS, heS, hS_eq⟩ := hprodL_mul (List.finRange 8) (List.nodup_finRange 8) S0 S
      refine ⟨eC * eS, (t', p', j', fun a => xor (S0 a) (S a)), ?_, ?_, ?_⟩
      · rcases heC with rfl | rfl <;> rcases heS with rfl | rfl <;> norm_num
      · calc W0_adj * W (t, p, j, S)
            = prod8 S0 * (C0_adj * Cmat (t, p, j)) * prod8 S := by
                dsimp only [W0_adj, W]; simp only [Matrix.mul_assoc]
          _ = prod8 S0 * (eC • Cmat (t', p', j')) * prod8 S := by rw [hC_eq]
          _ = eC • ((prod8 S0 * Cmat (t', p', j')) * prod8 S) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul]
          _ = eC • ((Cmat (t', p', j') * prod8 S0) * prod8 S) := by rw [hC_prod]
          _ = eC • (Cmat (t', p', j') * (prod8 S0 * prod8 S)) := by simp only [Matrix.mul_assoc]
          _ = eC • (Cmat (t', p', j') * (eS • prod8 (fun a => xor (S0 a) (S a)))) := by rw [hS_eq]
          _ = (eC * eS) • W (t', p', j', fun a => xor (S0 a) (S a)) := by
                rw [Matrix.mul_smul, smul_smul]
      · constructor
        · intro h0s
          simp only [Prod.mk.injEq] at h0s
          rcases h0s with ⟨ht', hp', hj', hS'⟩
          have hc_eq := hC_iff.mp (Prod.ext ht' (Prod.ext hp' hj'))
          have hS_eq' : S = S0 := by
            ext a
            have ha := congrFun hS' a
            by_cases hSa : S a = true <;> by_cases hS0a : S0 a = true
            · rw [hSa, hS0a]
            · have hS0f := Bool.eq_false_iff.mpr hS0a; simp [hSa, hS0f] at ha
            · have hSf := Bool.eq_false_iff.mpr hSa; simp [hSf, hS0a] at ha
            · have hSf := Bool.eq_false_iff.mpr hSa
              have hS0f := Bool.eq_false_iff.mpr hS0a
              rw [hSf, hS0f]
          rcases hc_eq with ⟨rfl, rfl, rfl⟩; subst hS_eq'; rfl
        · intro heq
          rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          have hc_eq := hC_iff.mpr rfl
          simp only [Prod.mk.injEq] at hc_eq
          rcases hc_eq with ⟨ht', hp', hj'⟩
          rw [ht', hp', hj']
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
          ext a; simp
    have hsum0 : (W0_adj * ∑ idx, c idx • W idx).trace = 0 := by
      rw [hc, Matrix.mul_zero, Matrix.trace_zero]
    rw [Matrix.mul_sum] at hsum0
    simp_rw [Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul] at hsum0
    have hsplit : ∑ idx, c idx * (W0_adj * W idx).trace =
        c (t0, p0, j0, S0) * (W0_adj * W (t0, p0, j0, S0)).trace := by
      refine Finset.sum_eq_single (t0, p0, j0, S0) ?_ ?_
      · intro idx _ hne
        obtain ⟨ε, idx', _, hmul, hiff⟩ := hmul_adj idx
        have hne' : idx' ≠ (0, 0, 0, fun _ => false) := fun h => hne (hiff.mp h)
        rw [hmul, Matrix.trace_smul, smul_eq_mul, htrace_zero idx' hne', mul_zero, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsplit] at hsum0
    obtain ⟨ε, idx', hε, hmul, hiff⟩ := hmul_adj (t0, p0, j0, S0)
    have h0' : idx' = (0, 0, 0, fun _ => false) := hiff.mpr rfl
    rw [h0'] at hmul
    have hW0 : W (0, 0, 0, fun _ => false) = 1 := by
      have hfalse : prod8 (fun _ => false) = 1 := hprodL_false (List.finRange 8)
      simp [W, Cmat, powMat, hfalse]
    rw [hmul, hW0, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at hsum0
    have h32ε : ε * (32 : ℝ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    exact (mul_eq_zero.mp hsum0).resolve_right (by simpa [smul_eq_mul] using h32ε)
  have hcard := hW_lin.fintype_card_le_finrank
  have hcard_idx : Fintype.card (Fin 2 × Fin 2 × Fin 2 × (Fin 8 → Bool)) = 2048 := by
    simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
  have hdim_mat : Module.finrank ℝ (Matrix (Fin 32) (Fin 32) ℝ) = 1024 := by
    rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]
  omega

private lemma evenSigns4_pow_sums (x0 x1 x2 x3 : ℝ) :
    let eval : (ℤ × ℤ × ℤ × ℤ) → ℝ := fun p => x0 * p.1 + x1 * p.2.1 + x2 * p.2.2.1 + x3 * p.2.2.2
    (evenSigns4.map fun p => eval p).sum = 0 ∧
    (evenSigns4.map fun p => eval p ^ 2).sum = 8 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ∧
    (evenSigns4.map fun p => eval p ^ 3).sum = 0 ∧
    (evenSigns4.map fun p => eval p ^ 4).sum =
      8 * (x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4) +
      48 * (x0 ^ 2 * x1 ^ 2 + x0 ^ 2 * x2 ^ 2 + x0 ^ 2 * x3 ^ 2 +
            x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2) +
      192 * (x0 * x1 * x2 * x3) ∧
    (evenSigns4.map fun p => eval p ^ 5).sum = 0 ∧
    (evenSigns4.map fun p => eval p ^ 6).sum =
      8 * (x0 ^ 6 + x1 ^ 6 + x2 ^ 6 + x3 ^ 6) +
      120 * (x0 ^ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) + x1 ^ 4 * (x0 ^ 2 + x2 ^ 2 + x3 ^ 2) +
             x2 ^ 4 * (x0 ^ 2 + x1 ^ 2 + x3 ^ 2) + x3 ^ 4 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2)) +
      720 * (x0 ^ 2 * x1 ^ 2 * x2 ^ 2 + x0 ^ 2 * x1 ^ 2 * x3 ^ 2 +
             x0 ^ 2 * x2 ^ 2 * x3 ^ 2 + x1 ^ 2 * x2 ^ 2 * x3 ^ 2) +
      960 * (x0 * x1 * x2 * x3 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [evenSigns4]; ring)

private lemma oddSigns4_pow_sums (x0 x1 x2 x3 : ℝ) :
    let eval : (ℤ × ℤ × ℤ × ℤ) → ℝ := fun p => x0 * p.1 + x1 * p.2.1 + x2 * p.2.2.1 + x3 * p.2.2.2
    (oddSigns4.map fun p => eval p).sum = 0 ∧
    (oddSigns4.map fun p => eval p ^ 2).sum = 8 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ∧
    (oddSigns4.map fun p => eval p ^ 3).sum = 0 ∧
    (oddSigns4.map fun p => eval p ^ 4).sum =
      8 * (x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4) +
      48 * (x0 ^ 2 * x1 ^ 2 + x0 ^ 2 * x2 ^ 2 + x0 ^ 2 * x3 ^ 2 +
            x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2) -
      192 * (x0 * x1 * x2 * x3) ∧
    (oddSigns4.map fun p => eval p ^ 5).sum = 0 ∧
    (oddSigns4.map fun p => eval p ^ 6).sum =
      8 * (x0 ^ 6 + x1 ^ 6 + x2 ^ 6 + x3 ^ 6) +
      120 * (x0 ^ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) + x1 ^ 4 * (x0 ^ 2 + x2 ^ 2 + x3 ^ 2) +
             x2 ^ 4 * (x0 ^ 2 + x1 ^ 2 + x3 ^ 2) + x3 ^ 4 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2)) +
      720 * (x0 ^ 2 * x1 ^ 2 * x2 ^ 2 + x0 ^ 2 * x1 ^ 2 * x3 ^ 2 +
             x0 ^ 2 * x2 ^ 2 * x3 ^ 2 + x1 ^ 2 * x2 ^ 2 * x3 ^ 2) -
      960 * (x0 * x1 * x2 * x3 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [oddSigns4]; ring)

private lemma list_sum_map_const_mul {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map fun x => c * f x).sum = c * (L.map f).sum := by
  induction L with | nil => simp | cons x xs ih => simp [ih]; ring

private lemma list_sum_map_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with | nil => simp | cons x xs ih => simp [ih]; ring

private lemma sum_half_pow6_product (S : List (ℤ × ℤ × ℤ × ℤ)) (a : Fin 8 → ℝ)
    (hlen : S.length = 8) :
    let L : (ℤ × ℤ × ℤ × ℤ) → ℝ := fun p => a 0 * p.1 + a 1 * p.2.1 + a 2 * p.2.2.1 + a 3 * p.2.2.2
    let R : (ℤ × ℤ × ℤ × ℤ) → ℝ := fun q => a 4 * q.1 + a 5 * q.2.1 + a 6 * q.2.2.1 + a 7 * q.2.2.2
    ((S.flatMap fun p => S.map fun q => pairHalfVec p q).map fun u => (dotW a u) ^ 6).sum =
      8 * (S.map fun p => L p ^ 6).sum +
      6 * (S.map fun p => L p ^ 5).sum * (S.map fun q => R q).sum +
      15 * (S.map fun p => L p ^ 4).sum * (S.map fun q => R q ^ 2).sum +
      20 * (S.map fun p => L p ^ 3).sum * (S.map fun q => R q ^ 3).sum +
      15 * (S.map fun p => L p ^ 2).sum * (S.map fun q => R q ^ 4).sum +
      6 * (S.map fun p => L p).sum * (S.map fun q => R q ^ 5).sum +
      8 * (S.map fun q => R q ^ 6).sum := by
  intro L R
  have hdot : ∀ p q : ℤ × ℤ × ℤ × ℤ, dotW a (pairHalfVec p q) = L p + R q := by
    intro p q
    simp only [dotW, Fin.sum_univ_eight, pairHalfVec, L, R, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hS1 : (S.map fun _ => (1 : ℝ)).sum = 8 := by
    have hs : ∀ {α : Type} (l : List α), (l.map fun _ => (1 : ℝ)).sum = (l.length : ℝ) := by
      intro α l
      induction l with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add,
            Nat.cast_one]
          ring
    rw [hs S, hlen]; norm_num
  have hexp : ∀ p : ℤ × ℤ × ℤ × ℤ,
      ((S.map fun q => pairHalfVec p q).map fun u => (dotW a u) ^ 6).sum =
        (L p ^ 6) * 8 +
        (6 * L p ^ 5) * (S.map fun q => R q).sum +
        (15 * L p ^ 4) * (S.map fun q => R q ^ 2).sum +
        (20 * L p ^ 3) * (S.map fun q => R q ^ 3).sum +
        (15 * L p ^ 2) * (S.map fun q => R q ^ 4).sum +
        (6 * L p) * (S.map fun q => R q ^ 5).sum +
        (S.map fun q => R q ^ 6).sum := by
    intro p
    have hf : (fun q => (dotW a (pairHalfVec p q)) ^ 6) =
        fun q => L p ^ 6 * 1 + (6 * L p ^ 5) * R q + (15 * L p ^ 4) * R q ^ 2 +
                 (20 * L p ^ 3) * R q ^ 3 + (15 * L p ^ 2) * R q ^ 4 +
                 (6 * L p) * R q ^ 5 + R q ^ 6 := by
      ext q; rw [hdot p q]; ring
    simp only [List.map_map, Function.comp_def, hf]
    rw [list_sum_map_add, list_sum_map_add, list_sum_map_add, list_sum_map_add,
      list_sum_map_add, list_sum_map_add]
    simp only [list_sum_map_const_mul, hS1]
  rw [List.map_flatMap]
  have hflat : ∀ (l : List (ℤ × ℤ × ℤ × ℤ)) (f : (ℤ × ℤ × ℤ × ℤ) → List ℝ),
      (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
    intro l f; induction l with | nil => simp | cons x xs ih => simp [ih]
  rw [hflat]
  have hf2 : (fun p : ℤ × ℤ × ℤ × ℤ => ((S.map fun q => pairHalfVec p q).map fun u => dotW a u ^ 6).sum) =
      fun p => (L p ^ 6) * 8 + (6 * L p ^ 5) * (S.map fun q => R q).sum +
               (15 * L p ^ 4) * (S.map fun q => R q ^ 2).sum +
               (20 * L p ^ 3) * (S.map fun q => R q ^ 3).sum +
               (15 * L p ^ 2) * (S.map fun q => R q ^ 4).sum +
               (6 * L p) * (S.map fun q => R q ^ 5).sum +
               (S.map fun q => R q ^ 6).sum := by
    ext p; rw [hexp p]
  rw [hf2]
  rw [list_sum_map_add, list_sum_map_add, list_sum_map_add, list_sum_map_add,
    list_sum_map_add, list_sum_map_add]
  have hm1 : ∀ (l : List (ℤ × ℤ × ℤ × ℤ)) (f : (ℤ × ℤ × ℤ × ℤ) → ℝ) (c : ℝ),
      (l.map fun p => f p * c).sum = c * (l.map f).sum := by
    intro l f c
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hconst : ∀ c : ℝ, (S.map fun _ : ℤ × ℤ × ℤ × ℤ => c).sum = 8 * c := by
    intro c
    have hmc : (S.map fun _ : ℤ × ℤ × ℤ × ℤ => c) = S.map fun _ => c * (1 : ℝ) := by
      simp only [mul_one]
    rw [hmc, list_sum_map_const_mul, hS1]; ring
  rw [hm1 S _ 8, hm1 S _ (S.map fun q => R q).sum, hm1 S _ (S.map fun q => R q ^ 2).sum,
    hm1 S _ (S.map fun q => R q ^ 3).sum, hm1 S _ (S.map fun q => R q ^ 4).sum,
    hm1 S _ (S.map fun q => R q ^ 5).sum, hconst]
  simp only [list_sum_map_const_mul]
  ring

private lemma posRoots120_hexic_isotropic (v : Fin 8 → ℝ) :
    (posRootsList8.map fun r => (pair8R v r) ^ 6).sum = 15 * (q8R v) ^ 3 := by
  set a : Fin 8 → ℝ := toWire2R v
  have h240_split : ((rootList (k := 8) P8).map fun r => (dotW a (toWire2 r)) ^ 6).sum =
      2 * (posRootsList8.map fun r => (dotW a (toWire2 r)) ^ 6).sum := by
    change ((P8.map (toFun (k := 8)) ++ P8.map fun l => -(toFun (k := 8) l)).map
      fun r => (dotW a (toWire2 r)) ^ 6).sum = _
    rw [List.map_append, List.sum_append, List.map_map]
    have hneg : (P8.map fun l => (dotW a (toWire2 (-(toFun (k := 8) l)))) ^ 6) =
        P8.map fun l => (dotW a (toWire2 (toFun (k := 8) l))) ^ 6 := by
      refine List.map_congr_left fun l _ => ?_
      have hw : toWire2 (-(toFun (k := 8) l)) = -toWire2 (toFun (k := 8) l) := by
        ext i; fin_cases i <;> simp [toWire2] <;> ring
      rw [hw]
      have hd : dotW a (-toWire2 (toFun (k := 8) l)) = -dotW a (toWire2 (toFun (k := 8) l)) := by
        simp [dotW, Finset.sum_neg_distrib]
      rw [hd]; ring
    change (posRootsList8.map fun r => (dotW a (toWire2 r)) ^ 6).sum +
        (P8.map fun l => (dotW a (toWire2 (-(toFun (k := 8) l)))) ^ 6).sum = _
    rw [hneg]
    change (posRootsList8.map fun r => (dotW a (toWire2 r)) ^ 6).sum +
        (posRootsList8.map fun r => (dotW a (toWire2 r)) ^ 6).sum = _
    ring
  have hperm_part : ∀ {α : Type} (p : α → Bool) (l : List α),
      l.Perm (l.filter p ++ l.filter fun x => !p x) := by
    intro α p l
    induction l with
    | nil => exact .nil
    | cons x xs ih =>
        cases hx : p x
        · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          exact (ih.cons x).trans List.perm_middle.symm
        · simp only [List.filter_cons, hx, ↓reduceIte, Bool.not_true, List.cons_append]
          exact ih.cons x
  have hp : List.Perm (rootList (k := 8) P8) (pfMinusRoots ++ pfPlusRoots) := by
    have h := hperm_part (fun r : Fin 8 → ℤ => decide (r 5 % 2 ≠ 0)) (rootList (k := 8) P8)
    have hpred : (fun r : Fin 8 → ℤ => !decide (r 5 % 2 ≠ 0)) =
        (fun r : Fin 8 → ℤ => decide (r 5 % 2 = 0)) := funext fun r => by
      by_cases hr : r 5 % 2 = 0 <;> simp [hr]
    have hcompl : (rootList (k := 8) P8).filter (fun r => !decide (r 5 % 2 ≠ 0)) = pfPlusRoots := by
      rw [hpred]; rfl
    rwa [hcompl] at h
  set s2L : ℝ := a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2
  set s4L : ℝ := a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4
  set s6L : ℝ := a 0 ^ 6 + a 1 ^ 6 + a 2 ^ 6 + a 3 ^ 6
  set s2R : ℝ := a 4 ^ 2 + a 5 ^ 2 + a 6 ^ 2 + a 7 ^ 2
  set s4R : ℝ := a 4 ^ 4 + a 5 ^ 4 + a 6 ^ 4 + a 7 ^ 4
  set s6R : ℝ := a 4 ^ 6 + a 5 ^ 6 + a 6 ^ 6 + a 7 ^ 6
  have h4add : ∀ x0 x1 x2 x3 : ℝ,
      (evenSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
          (x0 * p.1 + x1 * p.2.1 + x2 * p.2.2.1 + x3 * p.2.2.2) ^ 4).sum +
      (oddSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
          (x0 * p.1 + x1 * p.2.1 + x2 * p.2.2.1 + x3 * p.2.2.2) ^ 4).sum =
        2 * (24 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ^ 2 -
             16 * (x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4)) := by
    intro x0 x1 x2 x3
    rw [(evenSigns4_pow_sums x0 x1 x2 x3).2.2.2.1,
      (oddSigns4_pow_sums x0 x1 x2 x3).2.2.2.1]
    ring
  have h6add : ∀ x0 x1 x2 x3 : ℝ,
      (evenSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
          (x0 * p.1 + x1 * p.2.1 + x2 * p.2.2.1 + x3 * p.2.2.2) ^ 6).sum +
      (oddSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
          (x0 * p.1 + x1 * p.2.1 + x2 * p.2.2.1 + x3 * p.2.2.2) ^ 6).sum =
        2 * (120 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ^ 3 -
             240 * (x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4) *
                   (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) +
             128 * (x0 ^ 6 + x1 ^ 6 + x2 ^ 6 + x3 ^ 6)) := by
    intro x0 x1 x2 x3
    rw [(evenSigns4_pow_sums x0 x1 x2 x3).2.2.2.2.2,
      (oddSigns4_pow_sums x0 x1 x2 x3).2.2.2.2.2]
    ring
  have hhalf : ((famEvenHalf ++ famOddHalf).map fun u => (dotW a u) ^ 6).sum =
      16 * ((120 * s2L ^ 3 - 240 * s4L * s2L + 128 * s6L) +
            (120 * s2R ^ 3 - 240 * s4R * s2R + 128 * s6R)) +
      240 * ((24 * s2L ^ 2 - 16 * s4L) * s2R + s2L * (24 * s2R ^ 2 - 16 * s4R)) := by
    rw [List.map_append, List.sum_append]
    have he := sum_half_pow6_product evenSigns4 a (by decide)
    have ho := sum_half_pow6_product oddSigns4 a (by decide)
    have heL := evenSigns4_pow_sums (a 0) (a 1) (a 2) (a 3)
    have heR := evenSigns4_pow_sums (a 4) (a 5) (a 6) (a 7)
    have hoL := oddSigns4_pow_sums (a 0) (a 1) (a 2) (a 3)
    have hoR := oddSigns4_pow_sums (a 4) (a 5) (a 6) (a 7)
    change ((famEvenHalf.map fun u => dotW a u ^ 6).sum +
        (famOddHalf.map fun u => dotW a u ^ 6).sum) = _
    dsimp only [famEvenHalf, famOddHalf]
    rw [he, ho]
    rw [heL.1, heL.2.1, heL.2.2.1, heL.2.2.2.2.1]
    rw [heR.1, heR.2.1, heR.2.2.1, heR.2.2.2.2.1]
    rw [hoL.1, hoL.2.1, hoL.2.2.1, hoL.2.2.2.2.1]
    rw [hoR.1, hoR.2.1, hoR.2.2.1, hoR.2.2.2.2.1]
    have h6L :
        (evenSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
            (a 0 * p.1 + a 1 * p.2.1 + a 2 * p.2.2.1 + a 3 * p.2.2.2) ^ 6).sum +
        (oddSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
            (a 0 * p.1 + a 1 * p.2.1 + a 2 * p.2.2.1 + a 3 * p.2.2.2) ^ 6).sum =
          2 * (120 * s2L ^ 3 - 240 * s4L * s2L + 128 * s6L) :=
      h6add (a 0) (a 1) (a 2) (a 3)
    have h6R :
        (evenSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
            (a 4 * p.1 + a 5 * p.2.1 + a 6 * p.2.2.1 + a 7 * p.2.2.2) ^ 6).sum +
        (oddSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
            (a 4 * p.1 + a 5 * p.2.1 + a 6 * p.2.2.1 + a 7 * p.2.2.2) ^ 6).sum =
          2 * (120 * s2R ^ 3 - 240 * s4R * s2R + 128 * s6R) :=
      h6add (a 4) (a 5) (a 6) (a 7)
    have h4L :
        (evenSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
            (a 0 * p.1 + a 1 * p.2.1 + a 2 * p.2.2.1 + a 3 * p.2.2.2) ^ 4).sum +
        (oddSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
            (a 0 * p.1 + a 1 * p.2.1 + a 2 * p.2.2.1 + a 3 * p.2.2.2) ^ 4).sum =
          2 * (24 * s2L ^ 2 - 16 * s4L) :=
      h4add (a 0) (a 1) (a 2) (a 3)
    have h4R :
        (evenSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
            (a 4 * p.1 + a 5 * p.2.1 + a 6 * p.2.2.1 + a 7 * p.2.2.2) ^ 4).sum +
        (oddSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
            (a 4 * p.1 + a 5 * p.2.1 + a 6 * p.2.2.1 + a 7 * p.2.2.2) ^ 4).sum =
          2 * (24 * s2R ^ 2 - 16 * s4R) :=
      h4add (a 4) (a 5) (a 6) (a 7)
    change _ = 16 * ((120 * s2L ^ 3 - 240 * s4L * s2L + 128 * s6L) +
        (120 * s2R ^ 3 - 240 * s4R * s2R + 128 * s6R)) +
        240 * ((24 * s2L ^ 2 - 16 * s4L) * s2R + s2L * (24 * s2R ^ 2 - 16 * s4R))
    calc _
        = 8 * ((((evenSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
                    (a 0 * p.1 + a 1 * p.2.1 + a 2 * p.2.2.1 + a 3 * p.2.2.2) ^ 6).sum) +
                ((oddSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
                    (a 0 * p.1 + a 1 * p.2.1 + a 2 * p.2.2.1 + a 3 * p.2.2.2) ^ 6).sum)) +
               (((evenSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
                    (a 4 * p.1 + a 5 * p.2.1 + a 6 * p.2.2.1 + a 7 * p.2.2.2) ^ 6).sum) +
                ((oddSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
                    (a 4 * p.1 + a 5 * p.2.1 + a 6 * p.2.2.1 + a 7 * p.2.2.2) ^ 6).sum))) +
          120 * ((((evenSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
                      (a 0 * p.1 + a 1 * p.2.1 + a 2 * p.2.2.1 + a 3 * p.2.2.2) ^ 4).sum) +
                  ((oddSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
                      (a 0 * p.1 + a 1 * p.2.1 + a 2 * p.2.2.1 + a 3 * p.2.2.2) ^ 4).sum)) * s2R +
                 s2L * (((evenSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
                           (a 4 * p.1 + a 5 * p.2.1 + a 6 * p.2.2.1 + a 7 * p.2.2.2) ^ 4).sum) +
                        ((oddSigns4.map fun p : ℤ × ℤ × ℤ × ℤ =>
                           (a 4 * p.1 + a 5 * p.2.1 + a 6 * p.2.2.1 + a 7 * p.2.2.2) ^ 4).sum))) := by
            ring
      _ = 16 * ((120 * s2L ^ 3 - 240 * s4L * s2L + 128 * s6L) +
                (120 * s2R ^ 3 - 240 * s4R * s2R + 128 * s6R)) +
          240 * ((24 * s2L ^ 2 - 16 * s4L) * s2R + s2L * (24 * s2R ^ 2 - 16 * s4R)) := by
            rw [h6L, h6R, h4L, h4R]; ring
  have hint_pair : ∀ (i j : Fin 8), i ≠ j →
      (dotW a (wireVec2 i j 2 2)) ^ 6 + (dotW a (wireVec2 i j 2 (-2))) ^ 6 +
      (dotW a (wireVec2 i j (-2) 2)) ^ 6 + (dotW a (wireVec2 i j (-2) (-2))) ^ 6 =
      256 * (a i ^ 6 + 15 * a i ^ 4 * a j ^ 2 + 15 * a i ^ 2 * a j ^ 4 + a j ^ 6) := by
    intro i j hij
    have hdw : ∀ s1 s2 : ℤ, dotW a (wireVec2 i j s1 s2) = a i * (s1 : ℝ) + a j * (s2 : ℝ) := by
      intro s1 s2
      dsimp only [dotW, wireVec2]
      have hi : i ∈ (Finset.univ : Finset (Fin 8)) := Finset.mem_univ i
      have hj : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
      have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
          a x * ((if x = i then s1 else if x = j then s2 else 0 : ℤ) : ℝ) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
          have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hxi, hxj]
      rw [hrest, add_zero]
      simp [hij.symm]
    rw [hdw 2 2, hdw 2 (-2), hdw (-2) 2, hdw (-2) (-2)]
    push_cast; ring
  have hint_sum : ((famMInt ++ famPInt).map fun u => (dotW a u) ^ 6).sum =
      256 * (15 * (s4L * s2L + s4R * s2R + s4L * s2R + s2L * s4R) - 8 * (s6L + s6R)) := by
    have hsplit : ∀ (pairs : List (Fin 8 × Fin 8)), (∀ p ∈ pairs, p.1 ≠ p.2) →
        ((pairs.flatMap fun p => [(2, (2 : ℤ)), (2, -2), (-2, 2), (-2, -2)].map fun s =>
          wireVec2 p.1 p.2 s.1 s.2).map fun u => (dotW a u) ^ 6).sum =
        (pairs.map fun p =>
          256 * (a p.1 ^ 6 + 15 * a p.1 ^ 4 * a p.2 ^ 2 +
            15 * a p.1 ^ 2 * a p.2 ^ 4 + a p.2 ^ 6)).sum := by
      intro pairs hne
      induction pairs with
      | nil => simp
      | cons p ps ih =>
          have h1 : p.1 ≠ p.2 := hne p (List.mem_cons_self)
          have ih' := ih fun q hq => hne q (List.mem_cons_of_mem p hq)
          rw [List.flatMap_cons, List.map_append, List.sum_append, ih']
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hp6 := hint_pair p.1 p.2 h1
          linarith
    have h6pairs : ∀ x0 x1 x2 x3 : ℝ,
        256 * (x0 ^ 6 + 15 * x0 ^ 4 * x1 ^ 2 + 15 * x0 ^ 2 * x1 ^ 4 + x1 ^ 6) +
        (256 * (x0 ^ 6 + 15 * x0 ^ 4 * x2 ^ 2 + 15 * x0 ^ 2 * x2 ^ 4 + x2 ^ 6) +
        (256 * (x0 ^ 6 + 15 * x0 ^ 4 * x3 ^ 2 + 15 * x0 ^ 2 * x3 ^ 4 + x3 ^ 6) +
        (256 * (x1 ^ 6 + 15 * x1 ^ 4 * x2 ^ 2 + 15 * x1 ^ 2 * x2 ^ 4 + x2 ^ 6) +
        (256 * (x1 ^ 6 + 15 * x1 ^ 4 * x3 ^ 2 + 15 * x1 ^ 2 * x3 ^ 4 + x3 ^ 6) +
         256 * (x2 ^ 6 + 15 * x2 ^ 4 * x3 ^ 2 + 15 * x2 ^ 2 * x3 ^ 4 + x3 ^ 6))))) =
        256 * (15 * (x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) -
          12 * (x0 ^ 6 + x1 ^ 6 + x2 ^ 6 + x3 ^ 6)) := by
      intro x0 x1 x2 x3; ring
    have h4cross : ∀ xi y0 y1 y2 y3 : ℝ,
        256 * (xi ^ 6 + 15 * xi ^ 4 * y0 ^ 2 + 15 * xi ^ 2 * y0 ^ 4 + y0 ^ 6) +
        (256 * (xi ^ 6 + 15 * xi ^ 4 * y1 ^ 2 + 15 * xi ^ 2 * y1 ^ 4 + y1 ^ 6) +
        (256 * (xi ^ 6 + 15 * xi ^ 4 * y2 ^ 2 + 15 * xi ^ 2 * y2 ^ 4 + y2 ^ 6) +
         256 * (xi ^ 6 + 15 * xi ^ 4 * y3 ^ 2 + 15 * xi ^ 2 * y3 ^ 4 + y3 ^ 6))) =
        256 * (4 * xi ^ 6 +
          15 * xi ^ 4 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) +
          15 * xi ^ 2 * (y0 ^ 4 + y1 ^ 4 + y2 ^ 4 + y3 ^ 4) +
          (y0 ^ 6 + y1 ^ 6 + y2 ^ 6 + y3 ^ 6)) := by
      intro xi y0 y1 y2 y3; ring
    have hM_sum : (famMInt.map fun u => (dotW a u) ^ 6).sum =
        256 * (4 * (s6L + s6R) + 15 * (s4L * s2R + s2L * s4R)) := by
      dsimp only [famMInt]
      rw [hsplit _ (by decide)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hre : ∀ t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : ℝ,
          t0 + (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + (t11 + (t12 + (t13 + (t14 + t15)))))))))))))) =
          (t0 + (t1 + (t2 + t3))) + (t4 + (t5 + (t6 + t7))) +
          (t8 + (t9 + (t10 + t11))) + (t12 + (t13 + (t14 + t15))) := by
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; ring
      rw [hre, h4cross (a 0), h4cross (a 1), h4cross (a 2), h4cross (a 3)]
      change _ = 256 * (4 * (s6L + s6R) + 15 * (s4L * s2R + s2L * s4R))
      dsimp only [s2L, s4L, s6L, s2R, s4R, s6R]
      ring
    have hP_sum : (famPInt.map fun u => (dotW a u) ^ 6).sum =
        256 * (15 * (s4L * s2L + s4R * s2R) - 12 * (s6L + s6R)) := by
      dsimp only [famPInt]
      rw [hsplit _ (by decide)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hre : ∀ t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 : ℝ,
          t0 + (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + t11)))))))))) =
          (t0 + (t1 + (t2 + (t3 + (t4 + t5))))) + (t6 + (t7 + (t8 + (t9 + (t10 + t11))))) := by
        intro _ _ _ _ _ _ _ _ _ _ _ _; ring
      rw [hre, h6pairs (a 0) (a 1) (a 2) (a 3), h6pairs (a 4) (a 5) (a 6) (a 7)]
      change _ = 256 * (15 * (s4L * s2L + s4R * s2R) - 12 * (s6L + s6R))
      dsimp only [s2L, s4L, s6L, s2R, s4R, s6R]
      ring
    rw [List.map_append, List.sum_append, hM_sum, hP_sum]
    ring
  have h240_wire : ((rootList (k := 8) P8).map fun r => (dotW a (toWire2 r)) ^ 6).sum =
      1920 * (∑ k : Fin 8, a k ^ 2) ^ 3 := by
    have hp_sum := (hp.map (fun r => (dotW a (toWire2 r)) ^ 6)).sum_eq
    rw [hp_sum, List.map_append, List.sum_append]
    have hm := (perm_pfMinus_wire.map (fun u => (dotW a u) ^ 6)).sum_eq
    have hpl := (perm_pfPlus_wire.map (fun u => (dotW a u) ^ 6)).sum_eq
    simp only [List.map_map, Function.comp_def] at hm hpl
    rw [hm, hpl, List.map_append, List.sum_append, List.map_append, List.sum_append]
    have hrearr :
        ((famMInt.map fun u => (dotW a u) ^ 6).sum + (famEvenHalf.map fun u => (dotW a u) ^ 6).sum) +
        ((famPInt.map fun u => (dotW a u) ^ 6).sum + (famOddHalf.map fun u => (dotW a u) ^ 6).sum) =
        ((famMInt ++ famPInt).map fun u => (dotW a u) ^ 6).sum +
        ((famEvenHalf ++ famOddHalf).map fun u => (dotW a u) ^ 6).sum := by
      simp only [List.map_append, List.sum_append]; ring
    have hsum8 : (∑ k : Fin 8, a k ^ 2) = s2L + s2R := by
      rw [Fin.sum_univ_eight]; dsimp only [s2L, s2R]; ring
    rw [hrearr, hint_sum, hhalf, hsum8]
    ring
  have h4096 : (4096 : ℝ) * (posRootsList8.map fun r => (pair8R v r) ^ 6).sum =
      (posRootsList8.map fun r => (dotW a (toWire2 r)) ^ 6).sum := by
    induction posRootsList8 with
    | nil => simp
    | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih]
        congr 1
        have h6 : (4096 : ℝ) * (pair8R v r) ^ 6 = (4 * pair8R v r) ^ 6 := by ring
        rw [h6, four_mul_pair8R_eq_wire]; rfl
  rw [← mul_left_cancel_iff_of_pos (by norm_num : (0 : ℝ) < 4096)]
  rw [h4096]
  have h120 : (posRootsList8.map fun r => (dotW a (toWire2 r)) ^ 6).sum =
      960 * (∑ k : Fin 8, a k ^ 2) ^ 3 := by
    linarith [h240_split, h240_wire]
  rw [h120, ← four_mul_q8R_eq_wire v]
  ring

private lemma a3_gram6_lit :
    (Matrix.of (fun e f : Fin 6 => (a3PosRoots e ⬝ᵥ a3PosRoots f) ^ 2)) =
      !![4, 0, 1, 1, 1, 1;
         0, 4, 1, 1, 1, 1;
         1, 1, 4, 0, 1, 1;
         1, 1, 0, 4, 1, 1;
         1, 1, 1, 1, 4, 0;
         1, 1, 1, 1, 0, 4] := by
  ext e f
  fin_cases e <;> fin_cases f <;> decide

private lemma a3_gram6_eq_M6_diag :
    (Matrix.of (fun e f : Fin 6 => (a3PosRoots e ⬝ᵥ a3PosRoots f) ^ 2)) =
      M6_A3Pos * Matrix.diagonal ![1, 1, 1, 2, 2, 2] * M6_A3Posᵀ := by
  rw [a3_gram6_lit]
  ext e f
  fin_cases e <;> fin_cases f <;> decide

private lemma a3_gram6_props :
    let G6 : Matrix (Fin 6) (Fin 6) ℤ :=
      Matrix.of (fun e f => (a3PosRoots e ⬝ᵥ a3PosRoots f) ^ 2)
    G6.trace = 24 ∧
    (G6 - (8 : ℤ) • 1) * (G6 - (4 : ℤ) • 1) * (G6 - (2 : ℤ) • 1) = 0 ∧
    G6.det = 2048 := by
  intro G6
  have htr : G6.trace = 24 := by
    change (Matrix.of (fun e f : Fin 6 => (a3PosRoots e ⬝ᵥ a3PosRoots f) ^ 2)).trace = 24
    rw [a3_gram6_lit]
    decide
  have hmin : (G6 - (8 : ℤ) • 1) * (G6 - (4 : ℤ) • 1) * (G6 - (2 : ℤ) • 1) = 0 := by
    change (Matrix.of (fun e f : Fin 6 => (a3PosRoots e ⬝ᵥ a3PosRoots f) ^ 2) - (8 : ℤ) • 1) *
        (Matrix.of (fun e f : Fin 6 => (a3PosRoots e ⬝ᵥ a3PosRoots f) ^ 2) - (4 : ℤ) • 1) *
        (Matrix.of (fun e f : Fin 6 => (a3PosRoots e ⬝ᵥ a3PosRoots f) ^ 2) - (2 : ℤ) • 1) = 0
    rw [a3_gram6_lit]
    ext e f
    fin_cases e <;> fin_cases f <;> decide
  refine ⟨htr, hmin, ?_⟩
  have hMdet : M6_A3Pos.det = -16 :=
    A3_pos_outer_product_Sym2_bijection_and_zero_quadrupole.1
  change (Matrix.of (fun e f : Fin 6 => (a3PosRoots e ⬝ᵥ a3PosRoots f) ^ 2)).det = 2048
  rw [a3_gram6_eq_M6_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, hMdet]
  simp [Fin.prod_univ_succ]

private lemma s1_tt_dispersion_second_deriv (k : ℝ) :
    let f : ℝ → ℝ := fun q => 1 - (k + (1 - k) * (1 / 3 + (2 / 3) * Real.cos q))
    let f' : ℝ → ℝ := fun q => (2 / 3) * (1 - k) * Real.sin q
    let f'' : ℝ → ℝ := fun q => (2 / 3) * (1 - k) * Real.cos q
    f 0 = 0 ∧ f' 0 = 0 ∧
    HasDerivAt f (f' 0) 0 ∧ HasDerivAt f' (f'' 0) 0 ∧
    f'' 0 = 2 * (1 - k) / 3 := by
  intro f f' f''
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [f]; ring
  · simp [f']
  · have hcos := Real.hasDerivAt_cos (0 : ℝ)
    have h1 := ((hasDerivAt_const (0 : ℝ) (1 / 3 : ℝ)).add (hcos.const_mul (2 / 3 : ℝ)))
    have h2 := ((hasDerivAt_const (0 : ℝ) k).add (h1.const_mul (1 - k)))
    have h3 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2
    refine h3.congr_deriv ?_
    simp [f']
  · have hsin := Real.hasDerivAt_sin (0 : ℝ)
    have h1 := hsin.const_mul ((2 / 3 : ℝ) * (1 - k))
    refine h1.congr_deriv ?_
    simp [f'']
  · simp [f'']; ring

/-! ## §3 Private Helpers for `CRY-399`, `CRY-400`, `CRY-401` (`kron16x2`, `SP32`, and Bond Weights) -/

private def fin16x2Equiv : (Fin 16 × Fin 2) ≃ Fin 32 where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv p := by ext <;> simp <;> omega
  right_inv k := by ext; simp; omega

private lemma kron16x2_mul (A C : Matrix (Fin 16) (Fin 16) ℤ) (B D : Matrix (Fin 2) (Fin 2) ℤ) :
    kron16x2 A B * kron16x2 C D = kron16x2 (A * C) (B * D) := by
  ext a b
  have hdiv : ∀ (i : Fin 16) (j : Fin 2),
      (2 * i.val + j.val) / 2 = i.val ∧ (2 * i.val + j.val) % 2 = j.val := fun i j => by omega
  simp only [Matrix.mul_apply, kron16x2, Matrix.of_apply]
  rw [← Equiv.sum_comp fin16x2Equiv, Fintype.sum_prod_type]
  simp only [fin16x2Equiv, Equiv.coe_fn_mk, (hdiv _ _).1, (hdiv _ _).2]
  have hre : ∑ i : Fin 16, ∑ j : Fin 2, (A ⟨a.val / 2, by omega⟩ i * B ⟨a.val % 2, by omega⟩ j) *
      (C i ⟨b.val / 2, by omega⟩ * D j ⟨b.val % 2, by omega⟩) =
      (∑ i : Fin 16, A ⟨a.val / 2, by omega⟩ i * C i ⟨b.val / 2, by omega⟩) *
      (∑ j : Fin 2, B ⟨a.val % 2, by omega⟩ j * D j ⟨b.val % 2, by omega⟩) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  exact hre

private lemma kron16x2_transpose (A : Matrix (Fin 16) (Fin 16) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    (kron16x2 A B)ᵀ = kron16x2 Aᵀ Bᵀ := by
  ext a b
  simp [kron16x2]

private lemma kron16x2_one :
    kron16x2 (1 : Matrix (Fin 16) (Fin 16) ℤ) (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  ext a b
  simp only [kron16x2, Matrix.of_apply, Matrix.one_apply]
  by_cases ha : a = b
  · subst ha; simp
  · have hpair : ¬ (a.val / 2 = b.val / 2 ∧ a.val % 2 = b.val % 2) := by
      intro ⟨hd, hm⟩
      apply ha; ext; omega
    split_ifs <;> simp_all

private lemma kron16x2_neg_left (A : Matrix (Fin 16) (Fin 16) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    kron16x2 (-A) B = -(kron16x2 A B) := by
  ext a b; simp [kron16x2]

private lemma kron16x2_neg_right (A : Matrix (Fin 16) (Fin 16) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    kron16x2 A (-B) = -(kron16x2 A B) := by
  ext a b; simp [kron16x2]

private lemma matI2_eq_one :
    matI2 = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private def spEqBool32 (a b : SP32) : Bool :=
  (List.finRange 32).all fun r => a.perm r == b.perm r && a.sgn r == b.sgn r

private def spNegBool32 (a b : SP32) : Bool :=
  (List.finRange 32).all fun r => a.perm r == b.perm r && a.sgn r == -b.sgn r

private lemma spToMat32_eq_of_bool {a b : SP32} (h : spEqBool32 a b = true) :
    spToMat32 a = spToMat32 b := by
  ext r c
  unfold spEqBool32 at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hp, hs⟩ := h r
  simp [spToMat32, hp, hs]

private lemma spToMat32_neg_of_bool {a b : SP32} (h : spNegBool32 a b = true) :
    spToMat32 a = -(spToMat32 b) := by
  ext r c
  unfold spNegBool32 at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hp, hs⟩ := h r
  simp [spToMat32, hp, hs]
  split_ifs <;> simp

private lemma gamma8_tr (a : Fin 8) : (gamma8 a)ᵀ = gamma8 a :=
  gamma8_symm_clifford_and_PF16.1 a

private lemma gamma8_sq (a : Fin 8) : gamma8 a * gamma8 a = 1 := by
  have h := gamma8_symm_clifford_and_PF16.2.1 a a
  simp only [↓reduceIte] at h
  have h2 : (2 : ℤ) • (gamma8 a * gamma8 a) = (2 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by
    rw [two_smul, ← h]
  ext i j
  have hij := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

private lemma gamma8_ac {a b : Fin 8} (hab : a ≠ b) :
    gamma8 a * gamma8 b = -(gamma8 b * gamma8 a) := by
  have h := gamma8_symm_clifford_and_PF16.2.1 a b
  simp only [hab, ↓reduceIte, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma gamma32_ac {a b : Fin 8} (hab : a ≠ b) :
    gamma32 a * gamma32 b = -(gamma32 b * gamma32 a) := by
  have h := dwell32_E10_all8_spatial_algebra.2.1 a b
  simp only [hab, ↓reduceIte, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma gamma32_sq (a : Fin 8) : gamma32 a * gamma32 a = 1 := by
  have h := dwell32_E10_all8_spatial_algebra.2.1 a a
  simp only [↓reduceIte] at h
  have h2 : (2 : ℤ) • (gamma32 a * gamma32 a) = (2 : ℤ) • (1 : Matrix (Fin 32) (Fin 32) ℤ) := by
    rw [two_smul, ← h]
  ext i j
  have hij := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

private lemma d7_omega7_props :
    let w7 := gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5 * gamma8 6
    w7ᵀ = -w7 ∧ w7 * w7 = -1 ∧
    (∀ a : Fin 7, w7 * gamma8 ⟨a.val, by omega⟩ = gamma8 ⟨a.val, by omega⟩ * w7) ∧
    w7 * gamma8 7 = -(gamma8 7 * w7) := by
  intro w7
  have hw7 : ([0, 1, 2, 3, 4, 5, 6] : List (Fin 8)).foldr (fun x acc => gamma8 x * acc) 1 = w7 := by
    dsimp only [w7]
    simp only [List.foldr_cons, List.foldr_nil, Matrix.mul_one, Matrix.mul_assoc]
  have htr : w7ᵀ = -w7 := by
    dsimp only [w7]
    simp only [Matrix.transpose_mul, gamma8_tr]
    have h65 : gamma8 6 * gamma8 5 = -(gamma8 5 * gamma8 6) := gamma8_ac (by decide)
    have h64 : gamma8 6 * gamma8 4 = -(gamma8 4 * gamma8 6) := gamma8_ac (by decide)
    have h63 : gamma8 6 * gamma8 3 = -(gamma8 3 * gamma8 6) := gamma8_ac (by decide)
    have h62 : gamma8 6 * gamma8 2 = -(gamma8 2 * gamma8 6) := gamma8_ac (by decide)
    have h61 : gamma8 6 * gamma8 1 = -(gamma8 1 * gamma8 6) := gamma8_ac (by decide)
    have h60 : gamma8 6 * gamma8 0 = -(gamma8 0 * gamma8 6) := gamma8_ac (by decide)
    have h54 : gamma8 5 * gamma8 4 = -(gamma8 4 * gamma8 5) := gamma8_ac (by decide)
    have h53 : gamma8 5 * gamma8 3 = -(gamma8 3 * gamma8 5) := gamma8_ac (by decide)
    have h52 : gamma8 5 * gamma8 2 = -(gamma8 2 * gamma8 5) := gamma8_ac (by decide)
    have h51 : gamma8 5 * gamma8 1 = -(gamma8 1 * gamma8 5) := gamma8_ac (by decide)
    have h50 : gamma8 5 * gamma8 0 = -(gamma8 0 * gamma8 5) := gamma8_ac (by decide)
    have h43 : gamma8 4 * gamma8 3 = -(gamma8 3 * gamma8 4) := gamma8_ac (by decide)
    have h42 : gamma8 4 * gamma8 2 = -(gamma8 2 * gamma8 4) := gamma8_ac (by decide)
    have h41 : gamma8 4 * gamma8 1 = -(gamma8 1 * gamma8 4) := gamma8_ac (by decide)
    have h40 : gamma8 4 * gamma8 0 = -(gamma8 0 * gamma8 4) := gamma8_ac (by decide)
    have h32 : gamma8 3 * gamma8 2 = -(gamma8 2 * gamma8 3) := gamma8_ac (by decide)
    have h31 : gamma8 3 * gamma8 1 = -(gamma8 1 * gamma8 3) := gamma8_ac (by decide)
    have h30 : gamma8 3 * gamma8 0 = -(gamma8 0 * gamma8 3) := gamma8_ac (by decide)
    have h21 : gamma8 2 * gamma8 1 = -(gamma8 1 * gamma8 2) := gamma8_ac (by decide)
    have h20 : gamma8 2 * gamma8 0 = -(gamma8 0 * gamma8 2) := gamma8_ac (by decide)
    have h10 : gamma8 1 * gamma8 0 = -(gamma8 0 * gamma8 1) := gamma8_ac (by decide)
    have hmv : ∀ (a b c d e f g : Matrix (Fin 16) (Fin 16) ℤ),
        a * g = -(g * a) → b * g = -(g * b) → c * g = -(g * c) →
        d * g = -(g * d) → e * g = -(g * e) → f * g = -(g * f) →
        a * b * c * d * e * f * g = g * (a * b * c * d * e * f) := by
      intro a b c d e f g ha hb hc hd he hf
      calc a * b * c * d * e * f * g
          = a * b * c * d * e * -(g * f) := by rw [Matrix.mul_assoc, hf]
        _ = -(a * b * c * d * (e * g) * f) := by
              simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = a * b * c * d * (g * e) * f := by rw [he]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        _ = a * b * c * (d * g) * e * f := by simp only [Matrix.mul_assoc]
        _ = -(a * b * c * (g * d) * e * f) := by rw [hd]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(a * b * (c * g) * d * e * f) := by simp only [Matrix.mul_assoc]
        _ = a * b * (g * c) * d * e * f := by rw [hc]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        _ = a * (b * g) * c * d * e * f := by simp only [Matrix.mul_assoc]
        _ = -(a * (g * b) * c * d * e * f) := by rw [hb]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -((a * g) * b * c * d * e * f) := by simp only [Matrix.mul_assoc]
        _ = g * (a * b * c * d * e * f) := by rw [ha]; simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    calc gamma8 6 * (gamma8 5 * (gamma8 4 * (gamma8 3 * (gamma8 2 * (gamma8 1 * gamma8 0)))))
        = gamma8 6 * gamma8 5 * gamma8 4 * gamma8 3 * gamma8 2 * (gamma8 1 * gamma8 0) := by
            simp only [Matrix.mul_assoc]
      _ = gamma8 6 * gamma8 5 * gamma8 4 * gamma8 3 * gamma8 2 * -(gamma8 0 * gamma8 1) := by rw [h10]
      _ = -(gamma8 6 * gamma8 5 * gamma8 4 * gamma8 3 * ((gamma8 2 * gamma8 0) * gamma8 1)) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(gamma8 6 * gamma8 5 * gamma8 4 * gamma8 3 * (-(gamma8 0 * gamma8 2) * gamma8 1)) := by rw [h20]
      _ = gamma8 6 * gamma8 5 * gamma8 4 * gamma8 3 * (gamma8 0 * (gamma8 2 * gamma8 1)) := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = -(gamma8 6 * gamma8 5 * gamma8 4 * gamma8 3 * (gamma8 0 * gamma8 1 * gamma8 2)) := by
            rw [h21]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(gamma8 6 * gamma8 5 * gamma8 4 * ((gamma8 3 * gamma8 0) * gamma8 1 * gamma8 2)) := by
            simp only [Matrix.mul_assoc]
      _ = gamma8 6 * gamma8 5 * gamma8 4 * (gamma8 0 * (gamma8 3 * gamma8 1) * gamma8 2) := by
            rw [h30]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = -(gamma8 6 * gamma8 5 * gamma8 4 * (gamma8 0 * gamma8 1 * (gamma8 3 * gamma8 2))) := by
            rw [h31]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = gamma8 6 * gamma8 5 * gamma8 4 * (gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3) := by
            rw [h32]; simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = gamma8 6 * gamma8 5 * ((gamma8 4 * gamma8 0) * gamma8 1 * gamma8 2 * gamma8 3) := by
            simp only [Matrix.mul_assoc]
      _ = -(gamma8 6 * gamma8 5 * (gamma8 0 * (gamma8 4 * gamma8 1) * gamma8 2 * gamma8 3)) := by
            rw [h40]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = gamma8 6 * gamma8 5 * (gamma8 0 * gamma8 1 * (gamma8 4 * gamma8 2) * gamma8 3) := by
            rw [h41]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = -(gamma8 6 * gamma8 5 * (gamma8 0 * gamma8 1 * gamma8 2 * (gamma8 4 * gamma8 3))) := by
            rw [h42]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = gamma8 6 * gamma8 5 * (gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4) := by
            rw [h43]; simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = gamma8 6 * ((gamma8 5 * gamma8 0) * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4) := by
            simp only [Matrix.mul_assoc]
      _ = -(gamma8 6 * (gamma8 0 * (gamma8 5 * gamma8 1) * gamma8 2 * gamma8 3 * gamma8 4)) := by
            rw [h50]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = gamma8 6 * (gamma8 0 * gamma8 1 * (gamma8 5 * gamma8 2) * gamma8 3 * gamma8 4) := by
            rw [h51]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = -(gamma8 6 * (gamma8 0 * gamma8 1 * gamma8 2 * (gamma8 5 * gamma8 3) * gamma8 4)) := by
            rw [h52]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = gamma8 6 * (gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * (gamma8 5 * gamma8 4)) := by
            rw [h53]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = -(gamma8 6 * (gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5)) := by
            rw [h54]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -((gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5) * gamma8 6) := by
            rw [← hmv (gamma8 0) (gamma8 1) (gamma8 2) (gamma8 3) (gamma8 4) (gamma8 5) (gamma8 6)
              (eq_neg_of_neg h60) (eq_neg_of_neg h61) (eq_neg_of_neg h62)
              (eq_neg_of_neg h63) (eq_neg_of_neg h64) (eq_neg_of_neg h65)]
  have hsq : w7 * w7 = -1 := by
    have hprod_tr : ∀ (l : List (Fin 8)),
        (l.foldr (fun a acc => gamma8 a * acc) 1) * (l.foldr (fun a acc => gamma8 a * acc) 1)ᵀ = 1 := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
          simp only [List.foldr_cons, Matrix.transpose_mul, gamma8_tr]
          calc (gamma8 x * xs.foldr (fun a acc => gamma8 a * acc) 1) *
                ((xs.foldr (fun a acc => gamma8 a * acc) 1)ᵀ * gamma8 x)
              = gamma8 x * (xs.foldr (fun a acc => gamma8 a * acc) 1 *
                  (xs.foldr (fun a acc => gamma8 a * acc) 1)ᵀ) * gamma8 x := by
                  simp only [Matrix.mul_assoc]
            _ = gamma8 x * 1 * gamma8 x := by rw [ih]
            _ = 1 := by rw [Matrix.mul_one, gamma8_sq x]
    have h1 := hprod_tr [0, 1, 2, 3, 4, 5, 6]
    rw [hw7] at h1
    rw [htr, Matrix.mul_neg] at h1
    calc w7 * w7 = -(-(w7 * w7)) := (neg_neg _).symm
      _ = -1 := by rw [h1]
  have hcomm7 : ∀ a : Fin 7, w7 * gamma8 ⟨a.val, by omega⟩ = gamma8 ⟨a.val, by omega⟩ * w7 := by
    have hcomm_fin : ∀ (i : Fin 8), i.val < 7 → w7 * gamma8 i = gamma8 i * w7 := by
      intro i hi
      have hlist : ∀ (l : List (Fin 8)), l.Nodup → i ∈ l →
          (l.foldr (fun x acc => gamma8 x * acc) 1) * gamma8 i =
            ((-1 : ℤ) ^ (l.length - 1)) • (gamma8 i * l.foldr (fun x acc => gamma8 x * acc) 1) := by
        intro l hl hil
        induction l with
        | nil => simp at hil
        | cons b bs ih =>
            rw [List.nodup_cons] at hl
            rw [List.mem_cons] at hil
            have hnot_comm : ∀ (y : Fin 8) (m : List (Fin 8)), y ∉ m →
                gamma8 y * m.foldr (fun x acc => gamma8 x * acc) 1 =
                  ((-1 : ℤ) ^ m.length) • (m.foldr (fun x acc => gamma8 x * acc) 1 * gamma8 y) := by
              intro y m hym
              induction m with
              | nil => simp
              | cons c cs ihc =>
                  rw [List.mem_cons, not_or] at hym
                  have ihc' := ihc hym.2
                  simp only [List.foldr_cons, List.length_cons, pow_succ]
                  calc gamma8 y * (gamma8 c * cs.foldr (fun x acc => gamma8 x * acc) 1)
                      = (gamma8 y * gamma8 c) * cs.foldr (fun x acc => gamma8 x * acc) 1 :=
                          (Matrix.mul_assoc _ _ _).symm
                    _ = -(gamma8 c * (gamma8 y * cs.foldr (fun x acc => gamma8 x * acc) 1)) := by
                          rw [gamma8_ac hym.1, Matrix.neg_mul, Matrix.mul_assoc]
                    _ = -(gamma8 c * (((-1 : ℤ) ^ cs.length) •
                          (cs.foldr (fun x acc => gamma8 x * acc) 1 * gamma8 y))) := by rw [ihc']
                    _ = ((-1 : ℤ) ^ cs.length * (-1)) •
                          ((gamma8 c * cs.foldr (fun x acc => gamma8 x * acc) 1) * gamma8 y) := by
                          rw [Matrix.mul_smul, ← neg_smul, ← mul_neg_one, Matrix.mul_assoc]
            by_cases hib : i = b
            · subst hib
              have h1 := hnot_comm i bs hl.1
              simp only [List.foldr_cons, List.length_cons, Nat.add_sub_cancel]
              have h2 : bs.foldr (fun x acc => gamma8 x * acc) 1 * gamma8 i =
                  ((-1 : ℤ) ^ bs.length) • (gamma8 i * bs.foldr (fun x acc => gamma8 x * acc) 1) := by
                have h1s := congrArg (((-1 : ℤ) ^ bs.length) • ·) h1
                rw [smul_smul, ← mul_pow, show (-1 : ℤ) * (-1) = 1 by ring, one_pow, one_smul] at h1s
                exact h1s.symm
              calc (gamma8 i * bs.foldr (fun x acc => gamma8 x * acc) 1) * gamma8 i
                  = gamma8 i * (bs.foldr (fun x acc => gamma8 x * acc) 1 * gamma8 i) := Matrix.mul_assoc _ _ _
                _ = gamma8 i * (((-1 : ℤ) ^ bs.length) • (gamma8 i * bs.foldr (fun x acc => gamma8 x * acc) 1)) := by
                      rw [h2]
                _ = ((-1 : ℤ) ^ bs.length) • ((gamma8 i * gamma8 i) * bs.foldr (fun x acc => gamma8 x * acc) 1) := by
                      rw [Matrix.mul_smul, Matrix.mul_assoc]
                _ = ((-1 : ℤ) ^ bs.length) • (gamma8 i * (gamma8 i * bs.foldr (fun x acc => gamma8 x * acc) 1)) := by
                      rw [gamma8_sq i, Matrix.one_mul, ← Matrix.mul_assoc, gamma8_sq i, Matrix.one_mul]
            · have hbs : i ∈ bs := hil.resolve_left hib
              have ih' := ih hl.2 hbs
              have hlen : 1 ≤ bs.length := List.length_pos_of_mem hbs
              simp only [List.foldr_cons, List.length_cons]
              rw [show bs.length + 1 - 1 = (bs.length - 1) + 1 by omega, pow_succ]
              calc (gamma8 b * bs.foldr (fun x acc => gamma8 x * acc) 1) * gamma8 i
                  = gamma8 b * (bs.foldr (fun x acc => gamma8 x * acc) 1 * gamma8 i) := Matrix.mul_assoc _ _ _
                _ = gamma8 b * (((-1 : ℤ) ^ (bs.length - 1)) • (gamma8 i * bs.foldr (fun x acc => gamma8 x * acc) 1)) := by
                      rw [ih']
                _ = ((-1 : ℤ) ^ (bs.length - 1)) • ((gamma8 b * gamma8 i) * bs.foldr (fun x acc => gamma8 x * acc) 1) := by
                      rw [Matrix.mul_smul, Matrix.mul_assoc]
                _ = ((-1 : ℤ) ^ (bs.length - 1) * (-1)) • (gamma8 i * (gamma8 b * bs.foldr (fun x acc => gamma8 x * acc) 1)) := by
                      have hbi : gamma8 b * gamma8 i = (-1 : ℤ) • (gamma8 i * gamma8 b) := by
                        rw [gamma8_ac (Ne.symm hib), neg_one_smul]
                      rw [hbi, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      have hmem : i ∈ ([0, 1, 2, 3, 4, 5, 6] : List (Fin 8)) := by fin_cases i <;> simp_all
      have h7 := hlist [0, 1, 2, 3, 4, 5, 6] (by decide) hmem
      rw [hw7] at h7
      simp only [List.length_cons, List.length_nil] at h7
      norm_num [one_smul] at h7
      exact h7
    intro a; exact hcomm_fin ⟨a.val, by omega⟩ a.isLt
  have hanti7 : w7 * gamma8 7 = -(gamma8 7 * w7) := by
    have hmv : ∀ (a b c d e f g x : Matrix (Fin 16) (Fin 16) ℤ),
        a * x = -(x * a) → b * x = -(x * b) → c * x = -(x * c) →
        d * x = -(x * d) → e * x = -(x * e) → f * x = -(x * f) → g * x = -(x * g) →
        a * b * c * d * e * f * g * x = -(x * (a * b * c * d * e * f * g)) := by
      intro a b c d e f g x ha hb hc hd he hf hg
      calc a * b * c * d * e * f * g * x
          = a * b * c * d * e * f * -(x * g) := by rw [Matrix.mul_assoc, hg]
        _ = -(a * b * c * d * e * (f * x) * g) := by
              simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = a * b * c * d * e * (x * f) * g := by
              rw [hf]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        _ = a * b * c * d * (e * x) * f * g := by simp only [Matrix.mul_assoc]
        _ = -(a * b * c * d * (x * e) * f * g) := by
              rw [he]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(a * b * c * (d * x) * e * f * g) := by simp only [Matrix.mul_assoc]
        _ = a * b * c * (x * d) * e * f * g := by
              rw [hd]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        _ = a * b * (c * x) * d * e * f * g := by simp only [Matrix.mul_assoc]
        _ = -(a * b * (x * c) * d * e * f * g) := by
              rw [hc]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(a * (b * x) * c * d * e * f * g) := by simp only [Matrix.mul_assoc]
        _ = a * (x * b) * c * d * e * f * g := by
              rw [hb]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        _ = -(x * (a * b * c * d * e * f * g)) := by
              rw [← Matrix.mul_assoc a x b, ha]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
    exact hmv (gamma8 0) (gamma8 1) (gamma8 2) (gamma8 3) (gamma8 4) (gamma8 5) (gamma8 6) (gamma8 7)
      (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
      (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
  exact ⟨htr, hsq, hcomm7, hanti7⟩

/-! ## §4 The `14` Public Headline Theorems (`CRY-380..401`) & Master Synthesis -/

/-- **Headline Theorem 1 (`CRY-380`, Trial #1, `shape, not a result`):**
Exact `E_9` loop-gauge half-steps `M_F, M_G9`, `30`-tick day `shiftBy Tday` (`q8 Tday = 30`),
pure algebraic proof of `|pair8 r Tday| ≤ 6` (`c_front ≤ 1/5`) and `|r 7| ≤ 2` (`|df_1| ≤ 2`)
over all `240` `E_8` roots via `toWire2` (`HalfDayWeakpair`), plus `TitsShift` braid/loop-gauge
and `Weil16` (`order 30`, `UF9^8 = 1`, `UG9^4 = 1`) identities. -/
theorem CRY380_Trial1_E9HalfSteps_LoopGaugeN30_SpeedOneFifth_And_CausalCone :
    (M_F * M_F = 1 ∧ M_G9 * M_G9 = 1 ∧ M_G9 * M_F = M_dayStep ∧
      (∀ v : Fin 10 → ℤ, (M_dayStep ^ 30) *ᵥ v = shiftBy Tday v) ∧
      Ten.q8 Tday = 30) ∧
    (∀ r ∈ rootList (k := 8) P8,
      Int.natAbs (pair8 r Tday) ≤ 6 ∧
      Int.natAbs (r 7) ≤ 2 ∧
      (∀ f : ℤ, Int.natAbs (Ten.frame (M_dayStep *ᵥ ofWeb r 0 f) - f) ≤ 2) ∧
      (|(pair8 r Tday : ℚ)| / 30 ≤ 1 / 5)) ∧
    ((∀ i j : Fin 10, C10 i j = -1 → ∀ st : TitsState, n10 i (n10 j (n10 i st)) = n10 j (n10 i (n10 j st))) ∧
      (∀ (i : Fin 8) (x : Fin 8 → ℤ) (L f : ℤ) (e : ZMod 2),
        loopGauge (n10 (Fin.castLE (by norm_num) i) (loopGauge (ofWeb x L f, e))) =
          (ofWeb (s8 i x) L f, (n8 i (x, e)).2))) ∧
    ((weilWord wordUF9) ^ 4 = -1 ∧ (weilWord wordUF9) ^ 8 = 1 ∧
      (weilWord wordUG9) ^ 4 = 1 ∧ (weilWord wordUG9) ^ 2 ≠ 1 ∧
      (weilWord wordUW9) ^ 30 = 1 ∧ (weilWord wordUW9) ^ 15 ≠ 1) := by
  refine ⟨⟨halfSteps_sq.1, halfSteps_sq.2.1, halfSteps_sq.2.2.2.1, day9_eq_shiftBy, q8_Tday⟩,
    ?_, ⟨n10_braid_edge, n10_in_loopGauge⟩, ?_⟩
  · intro r hr
    obtain ⟨hp6, hc2⟩ := rootList_Tday_and_coord7_bounds r hr
    refine ⟨hp6, hc2, ?_, ?_⟩
    · intro f
      rw [day1_frame_shift_ofWeb]
      exact hc2
    · have hpq : |(pair8 r Tday : ℚ)| ≤ 6 := by
        have hz : |pair8 r Tday| ≤ 6 := by
          by_cases h0 : 0 ≤ pair8 r Tday
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_neg (not_le.mp h0)]; omega
        exact_mod_cast hz
      linarith
  · exact ⟨UF9_order_8_and_UG9_order_4.1, UF9_order_8_and_UG9_order_4.2.1,
      UF9_order_8_and_UG9_order_4.2.2.1, UF9_order_8_and_UG9_order_4.2.2.2.1,
      UW9_exact_order_30_and_halfday.1, UW9_exact_order_30_and_halfday.2.1⟩

/-- **Headline Theorem 2 (`CRY-381`, Trial #2, `shape, not a result`):**
Individual Cartan `C10` and `Ten.nrm` invariance of BOTH `E_{10}` half-steps `M_F` and `M_G10`
(via `Ten.mirror_form`), `10D` light-cone identity `M2 v = 2 L f - q8 x`, `M10` Lehmer polynomial,
and `32D` half-step/day orders (`UF10^4 = UG10^4 = -1`, `UD10^31 = 1`, `trace = 1`,
`H10` counts `(496, 528)`, `MW10` order `31`). -/
theorem CRY381_Trial2_E10HalfSteps_IndividualNrmInvariance_And_32DOrders :
    (M_Fᵀ * C10 * M_F = C10 ∧ M_G10ᵀ * C10 * M_G10 = C10 ∧
      (∀ v : Fin 10 → ℤ, Ten.nrm (M_F *ᵥ v) = Ten.nrm v ∧ Ten.nrm (M_G10 *ᵥ v) = Ten.nrm v) ∧
      M_F * M_F = 1 ∧ M_G10 * M_G10 = 1 ∧ M_G10 * M_F = M10) ∧
    (∀ v : Fin 10 → ℤ,
      M2 v = 2 * Ten.level v * Ten.frame v - Ten.q8 (Ten.xpart v) ∧ 0 ≤ Ten.q8 (Ten.xpart v)) ∧
    M10 ^ 10 + M10 ^ 9 - M10 ^ 7 - M10 ^ 6 - M10 ^ 5 - M10 ^ 4 - M10 ^ 3 + M10 + 1 = 0 ∧
    (UF10_R ^ 4 = -1 ∧ UG10_R ^ 4 = -1 ∧ UD10_R ^ 31 = 1 ∧
      UD10_R ≠ 1 ∧ orderOf UD10_R = 31 ∧ UD10_R.trace = 1) ∧
    (((List.finRange 1024).filter fun x => q10 x.val).length = 496 ∧
      ((List.finRange 1024).filter fun x => !q10 x.val).length = 528 ∧
      (∀ x : Fin 1024, MW10^[31] x.val = x.val) ∧ MW10 1 ≠ 1) := by
  refine ⟨⟨cartan_isom_of_form_inv M_F M_F_form_inv,
      cartan_isom_of_form_inv M_G10 M_G10_form_inv,
      fun v => ⟨M_F_form_inv v v, M_G10_form_inv v v⟩,
      halfSteps_sq.1, halfSteps_sq.2.2.1, halfSteps_sq.2.2.2.2⟩,
    fun v => ⟨by linarith [newton_form v], Ten.q8_nonneg _⟩,
    M10_lehmer, UF10_UG10_UD10_halfsteps_exact_orders,
    ⟨H10_F2_quad_496_528_and_MW10_order_31.1, H10_F2_quad_496_528_and_MW10_order_31.2.1,
      H10_F2_quad_496_528_and_MW10_order_31.2.2.2.1, H10_F2_quad_496_528_and_MW10_order_31.2.2.2.2⟩⟩

/-- **Headline Theorem 3 (`CRY-382`, Trial #3, `shape, not a result`):**
Contrast between `8D` bare root step bounds (`|r 7| ≤ 2`, `|pair8 r Tday| ≤ 6`) and put-in `3D A_3` /
`4D A_4` Dirac walks:
1. Palindromic Strang Clifford walk collapse in `3D` (`S_2 S_1 S_0 S_1 S_2 = cos E • 1 + Y`,
   `cos E = cos θ_0 cos θ_1 cos θ_2`, `W^2 - (2 cos E) W + 1 = 0`) and `4D` (`∏_{a<4} cos θ_a`).
2. Exact normalized `A_3` `6`-root Clifford generators `Γ_a = (1/√2) ∑ r_{a,i} γ_i` obeying
   `(Γ_a)^2 = 1` for all `6` FCC bonds.
3. Exact `3D A_3` FCC Dirac cone `(∑ c_i γ_i)^2 = 4 ((sin k_0 cos k_1)^2 + (sin k_1 cos k_2)^2 +
   (sin k_2 cos k_0)^2) • 1` and `4D A_4` isotropic Dirac cone `(∑_{a<4} c_a γ_a)^2 = (∑ c_a^2) • 1`. -/
theorem CRY382_Trial3_8DCausalBound_And_3DA3_4DA4DiracCones :
    (∀ r ∈ rootList (k := 8) P8, Int.natAbs (pair8 r Tday) ≤ 6 ∧ Int.natAbs (r 7) ≤ 2) ∧
    (∀ {n : ℕ} (θ : Fin 3 → ℝ) (G : Fin 3 → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, G i * G i = 1) → (∀ i j, i ≠ j → G i * G j = -(G j * G i)) →
      let S : Fin 3 → ℝ → Matrix (Fin n) (Fin n) ℂ := fun i t =>
        (Real.cos t : ℂ) • 1 - (Complex.I * Real.sin t) • G i
      let W3 := S 2 (θ 2 / 2) * S 1 (θ 1 / 2) * S 0 (θ 0) * S 1 (θ 1 / 2) * S 2 (θ 2 / 2)
      let c3 := Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)
      W3 * W3 - (2 * c3 : ℂ) • W3 + 1 = 0) ∧
    (∀ {n : ℕ} (θ : Fin 4 → ℝ) (G : Fin 4 → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, G i * G i = 1) → (∀ i j, i ≠ j → G i * G j = -(G j * G i)) →
      let S : Fin 4 → ℝ → Matrix (Fin n) (Fin n) ℂ := fun i t =>
        (Real.cos t : ℂ) • 1 - (Complex.I * Real.sin t) • G i
      let W4 := S 3 (θ 3 / 2) * S 2 (θ 2 / 2) * S 1 (θ 1 / 2) * S 0 (θ 0) *
        S 1 (θ 1 / 2) * S 2 (θ 2 / 2) * S 3 (θ 3 / 2)
      let c4 := Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2) * Real.cos (θ 3)
      W4 * W4 - (2 * c4 : ℂ) • W4 + 1 = 0) ∧
    (∀ {n : ℕ} (γ : Fin 3 → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, γ i * γ i = 1) → (∀ i j, i ≠ j → γ i * γ j = -(γ j * γ i)) →
      (∀ a : Fin 6,
        let Γa : Matrix (Fin n) (Fin n) ℂ :=
          ((1 / Real.sqrt 2 : ℝ) : ℂ) • ∑ i : Fin 3, (a3PosRoots a i : ℂ) • γ i
        Γa * Γa = 1) ∧
      (∀ k : Fin 3 → ℝ,
        let c : Fin 3 → ℂ := ![2 * Real.sin (k 0) * Real.cos (k 1),
          2 * Real.sin (k 1) * Real.cos (k 2), 2 * Real.sin (k 2) * Real.cos (k 0)]
        (∑ i : Fin 3, c i • γ i) * (∑ j : Fin 3, c j • γ j) =
          ((4 * ((Real.sin (k 0) * Real.cos (k 1)) ^ 2 + (Real.sin (k 1) * Real.cos (k 2)) ^ 2 +
            (Real.sin (k 2) * Real.cos (k 0)) ^ 2) : ℝ) : ℂ) • 1)) ∧
    (∀ {n : ℕ} (c : Fin 4 → ℂ) (γ : Fin 4 → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, γ i * γ i = 1) → (∀ i j, i ≠ j → γ i * γ j = -(γ j * γ i)) →
      (∑ i : Fin 4, c i • γ i) * (∑ j : Fin 4, c j • γ j) = (∑ i : Fin 4, c i ^ 2) • 1) := by
  refine ⟨rootList_Tday_and_coord7_bounds, ?_, ?_, ?_, ?_⟩
  · intro n θ G hsq hanti S W3 c3
    have hX1 : G 1 * (-(Complex.I * (Real.sin (θ 0) : ℂ)) • G 0) =
        -((-(Complex.I * (Real.sin (θ 0) : ℂ)) • G 0) * G 1) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, hanti 1 0 (by decide), smul_neg]
    have h0 := strang_step_wrap (θ 1) (Real.cos (θ 0) : ℂ) (G 1)
      (-(Complex.I * (Real.sin (θ 0) : ℂ)) • G 0) (hsq 1) hX1
    set X1 : Matrix (Fin n) (Fin n) ℂ :=
      -(Complex.I * (Real.cos (θ 0) : ℂ) * (Real.sin (θ 1) : ℂ)) • G 1 +
      -(Complex.I * (Real.sin (θ 0) : ℂ)) • G 0
    have hX2 : G 2 * X1 = -(X1 * G 2) := by
      dsimp only [X1]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hanti 2 1 (by decide), hanti 2 0 (by decide), smul_neg]
      module
    have h1 := strang_step_wrap (θ 2) ((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) (G 2) X1
      (hsq 2) hX2
    set X2 := -(Complex.I * ((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) * (Real.sin (θ 2) : ℂ)) •
      G 2 + X1
    have hS0 : (Real.cos (θ 0) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        -(Complex.I * (Real.sin (θ 0) : ℂ)) • G 0 = S 0 (θ 0) := by
      dsimp only [S]; ext i j; simp; ring
    have hS1 : S 1 (θ 1 / 2) =
        (Real.cos (θ 1 / 2) : ℂ) • 1 - (Complex.I * Real.sin (θ 1 / 2)) • G 1 := rfl
    have hS2 : S 2 (θ 2 / 2) =
        (Real.cos (θ 2 / 2) : ℂ) • 1 - (Complex.I * Real.sin (θ 2 / 2)) • G 2 := rfl
    have hW3_eq : W3 = (c3 : ℂ) • 1 + X2 := by
      calc W3
          = S 2 (θ 2 / 2) * (S 1 (θ 1 / 2) * S 0 (θ 0) * S 1 (θ 1 / 2)) * S 2 (θ 2 / 2) := by
              dsimp only [W3]; simp only [Matrix.mul_assoc]
        _ = S 2 (θ 2 / 2) * (((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) • 1 + X1) * S 2 (θ 2 / 2) := by
              rw [← hS0, hS1, h0]
        _ = (c3 : ℂ) • 1 + X2 := by
              rw [hS2, h1]
              dsimp only [c3, X2]
              push_cast
              rfl
    have hX2_sq : X2 * X2 = (-(1 - c3 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      set v : Fin 3 → ℂ := ![-(Complex.I * (Real.sin (θ 0) : ℂ)),
        -(Complex.I * (Real.cos (θ 0) : ℂ) * (Real.sin (θ 1) : ℂ)),
        -(Complex.I * ((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) * (Real.sin (θ 2) : ℂ))]
      have hsum : X2 = ∑ i : Fin 3, v i • G i := by
        simp only [X2, X1, v, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        module
      rw [hsum, clifford_linear_comb_sq (by norm_num : (2 : ℂ) ≠ 0) v G hsq hanti]
      congr 1
      simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, c3]
      have hsc0 : (Real.cos (θ 0) : ℂ) ^ 2 + (Real.sin (θ 0) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (θ 0)
      have hsc1 : (Real.cos (θ 1) : ℂ) ^ 2 + (Real.sin (θ 1) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (θ 1)
      have hsc2 : (Real.cos (θ 2) : ℂ) ^ 2 + (Real.sin (θ 2) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (θ 2)
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (-(Complex.I * (Real.sin (θ 0) : ℂ))) ^ 2 +
            (-(Complex.I * (Real.cos (θ 0) : ℂ) * (Real.sin (θ 1) : ℂ))) ^ 2 +
            (-(Complex.I * ((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) * (Real.sin (θ 2) : ℂ))) ^ 2
          = (Complex.I * Complex.I) * ((Real.sin (θ 0) : ℂ) ^ 2 +
              (Real.cos (θ 0) : ℂ) ^ 2 * (Real.sin (θ 1) : ℂ) ^ 2 +
              (Real.cos (θ 0) : ℂ) ^ 2 * (Real.cos (θ 1) : ℂ) ^ 2 * (Real.sin (θ 2) : ℂ) ^ 2) := by
              ring
        _ = -((1 - (Real.cos (θ 0) : ℂ) ^ 2) +
              (Real.cos (θ 0) : ℂ) ^ 2 * (1 - (Real.cos (θ 1) : ℂ) ^ 2) +
              (Real.cos (θ 0) : ℂ) ^ 2 * (Real.cos (θ 1) : ℂ) ^ 2 * (1 - (Real.cos (θ 2) : ℂ) ^ 2)) := by
              rw [hI2, show (Real.sin (θ 0) : ℂ) ^ 2 = 1 - (Real.cos (θ 0) : ℂ) ^ 2 by linear_combination hsc0,
                show (Real.sin (θ 1) : ℂ) ^ 2 = 1 - (Real.cos (θ 1) : ℂ) ^ 2 by linear_combination hsc1,
                show (Real.sin (θ 2) : ℂ) ^ 2 = 1 - (Real.cos (θ 2) : ℂ) ^ 2 by linear_combination hsc2]
              ring
        _ = (-(1 - c3 ^ 2 : ℝ) : ℂ) := by dsimp only [c3]; push_cast; ring
    rw [hW3_eq]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      hX2_sq]
    push_cast; module
  · intro n θ G hsq hanti S W4 c4
    have hX1 : G 1 * (-(Complex.I * (Real.sin (θ 0) : ℂ)) • G 0) =
        -((-(Complex.I * (Real.sin (θ 0) : ℂ)) • G 0) * G 1) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, hanti 1 0 (by decide), smul_neg]
    have h0 := strang_step_wrap (θ 1) (Real.cos (θ 0) : ℂ) (G 1)
      (-(Complex.I * (Real.sin (θ 0) : ℂ)) • G 0) (hsq 1) hX1
    set X1 : Matrix (Fin n) (Fin n) ℂ :=
      -(Complex.I * (Real.cos (θ 0) : ℂ) * (Real.sin (θ 1) : ℂ)) • G 1 +
      -(Complex.I * (Real.sin (θ 0) : ℂ)) • G 0
    have hX2 : G 2 * X1 = -(X1 * G 2) := by
      dsimp only [X1]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hanti 2 1 (by decide), hanti 2 0 (by decide), smul_neg]
      module
    have h1 := strang_step_wrap (θ 2) ((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) (G 2) X1
      (hsq 2) hX2
    set X2 := -(Complex.I * ((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) * (Real.sin (θ 2) : ℂ)) •
      G 2 + X1
    have hX3 : G 3 * X2 = -(X2 * G 3) := by
      dsimp only [X2, X1]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hanti 3 2 (by decide), hanti 3 1 (by decide), hanti 3 0 (by decide), smul_neg]
      module
    have h2 := strang_step_wrap (θ 3)
      (((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) * (Real.cos (θ 2) : ℂ)) (G 3) X2
      (hsq 3) hX3
    set X3 := -(Complex.I * (((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) *
      (Real.cos (θ 2) : ℂ)) * (Real.sin (θ 3) : ℂ)) • G 3 + X2
    have hS0 : (Real.cos (θ 0) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        -(Complex.I * (Real.sin (θ 0) : ℂ)) • G 0 = S 0 (θ 0) := by
      dsimp only [S]; ext i j; simp; ring
    have hS1 : S 1 (θ 1 / 2) =
        (Real.cos (θ 1 / 2) : ℂ) • 1 - (Complex.I * Real.sin (θ 1 / 2)) • G 1 := rfl
    have hS2 : S 2 (θ 2 / 2) =
        (Real.cos (θ 2 / 2) : ℂ) • 1 - (Complex.I * Real.sin (θ 2 / 2)) • G 2 := rfl
    have hS3 : S 3 (θ 3 / 2) =
        (Real.cos (θ 3 / 2) : ℂ) • 1 - (Complex.I * Real.sin (θ 3 / 2)) • G 3 := rfl
    have hW4_eq : W4 = (c4 : ℂ) • 1 + X3 := by
      calc W4
          = S 3 (θ 3 / 2) * (S 2 (θ 2 / 2) * (S 1 (θ 1 / 2) * S 0 (θ 0) * S 1 (θ 1 / 2)) *
              S 2 (θ 2 / 2)) * S 3 (θ 3 / 2) := by dsimp only [W4]; simp only [Matrix.mul_assoc]
        _ = S 3 (θ 3 / 2) * (S 2 (θ 2 / 2) *
              (((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) • 1 + X1) * S 2 (θ 2 / 2)) *
              S 3 (θ 3 / 2) := by rw [← hS0, hS1, h0]
        _ = S 3 (θ 3 / 2) * ((((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) * (Real.cos (θ 2) : ℂ)) • 1 +
              X2) * S 3 (θ 3 / 2) := by
              rw [hS2, h1]
        _ = (c4 : ℂ) • 1 + X3 := by
              rw [hS3, h2]
              dsimp only [c4, X3]
              push_cast
              rfl
    have hX3_sq : X3 * X3 = (-(1 - c4 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      set v : Fin 4 → ℂ := ![-(Complex.I * (Real.sin (θ 0) : ℂ)),
        -(Complex.I * (Real.cos (θ 0) : ℂ) * (Real.sin (θ 1) : ℂ)),
        -(Complex.I * ((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) * (Real.sin (θ 2) : ℂ)),
        -(Complex.I * (((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) *
          (Real.cos (θ 2) : ℂ)) * (Real.sin (θ 3) : ℂ))]
      have hsum : X3 = ∑ i : Fin 4, v i • G i := by
        simp only [X3, X2, X1, v, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        module
      rw [hsum, clifford_linear_comb_sq (by norm_num : (2 : ℂ) ≠ 0) v G hsq hanti]
      congr 1
      simp only [Fin.sum_univ_four, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, c4]
      have hsc0 : (Real.cos (θ 0) : ℂ) ^ 2 + (Real.sin (θ 0) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (θ 0)
      have hsc1 : (Real.cos (θ 1) : ℂ) ^ 2 + (Real.sin (θ 1) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (θ 1)
      have hsc2 : (Real.cos (θ 2) : ℂ) ^ 2 + (Real.sin (θ 2) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (θ 2)
      have hsc3 : (Real.cos (θ 3) : ℂ) ^ 2 + (Real.sin (θ 3) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (θ 3)
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (-(Complex.I * (Real.sin (θ 0) : ℂ))) ^ 2 +
            (-(Complex.I * (Real.cos (θ 0) : ℂ) * (Real.sin (θ 1) : ℂ))) ^ 2 +
            (-(Complex.I * ((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) * (Real.sin (θ 2) : ℂ))) ^ 2 +
            (-(Complex.I * (((Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ)) *
              (Real.cos (θ 2) : ℂ)) * (Real.sin (θ 3) : ℂ))) ^ 2
          = (Complex.I * Complex.I) * ((Real.sin (θ 0) : ℂ) ^ 2 +
              (Real.cos (θ 0) : ℂ) ^ 2 * (Real.sin (θ 1) : ℂ) ^ 2 +
              (Real.cos (θ 0) : ℂ) ^ 2 * (Real.cos (θ 1) : ℂ) ^ 2 * (Real.sin (θ 2) : ℂ) ^ 2 +
              (Real.cos (θ 0) : ℂ) ^ 2 * (Real.cos (θ 1) : ℂ) ^ 2 *
                (Real.cos (θ 2) : ℂ) ^ 2 * (Real.sin (θ 3) : ℂ) ^ 2) := by ring
        _ = -((1 - (Real.cos (θ 0) : ℂ) ^ 2) +
              (Real.cos (θ 0) : ℂ) ^ 2 * (1 - (Real.cos (θ 1) : ℂ) ^ 2) +
              (Real.cos (θ 0) : ℂ) ^ 2 * (Real.cos (θ 1) : ℂ) ^ 2 * (1 - (Real.cos (θ 2) : ℂ) ^ 2) +
              (Real.cos (θ 0) : ℂ) ^ 2 * (Real.cos (θ 1) : ℂ) ^ 2 *
                (Real.cos (θ 2) : ℂ) ^ 2 * (1 - (Real.cos (θ 3) : ℂ) ^ 2)) := by
              rw [hI2, show (Real.sin (θ 0) : ℂ) ^ 2 = 1 - (Real.cos (θ 0) : ℂ) ^ 2 by linear_combination hsc0,
                show (Real.sin (θ 1) : ℂ) ^ 2 = 1 - (Real.cos (θ 1) : ℂ) ^ 2 by linear_combination hsc1,
                show (Real.sin (θ 2) : ℂ) ^ 2 = 1 - (Real.cos (θ 2) : ℂ) ^ 2 by linear_combination hsc2,
                show (Real.sin (θ 3) : ℂ) ^ 2 = 1 - (Real.cos (θ 3) : ℂ) ^ 2 by linear_combination hsc3]
              ring
        _ = (-(1 - c4 ^ 2 : ℝ) : ℂ) := by dsimp only [c4]; push_cast; ring
    rw [hW4_eq]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      hX3_sq]
    push_cast; module
  · intro n γ hsq hanti
    refine ⟨?_, ?_⟩
    · intro a
      let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
      change (s • ∑ i : Fin 3, (a3PosRoots a i : ℂ) • γ i) *
          (s • ∑ j : Fin 3, (a3PosRoots a j : ℂ) • γ j) = 1
      rw [smul_mul_assoc, mul_smul_comm, smul_smul,
        clifford_linear_comb_sq (by norm_num : (2 : ℂ) ≠ 0) (fun i => (a3PosRoots a i : ℂ)) γ hsq hanti,
        smul_smul]
      have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2 : s * s = (1 / 2 : ℂ) := by
        dsimp only [s]; push_cast
        have hr : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsq2
        calc (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))
            = 1 / (Real.sqrt 2 : ℂ) ^ 2 := by ring
          _ = 1 / 2 := by rw [hr]
      have hnorm : ∑ i : Fin 3, (a3PosRoots a i : ℂ) ^ 2 = 2 := by
        fin_cases a <;> simp [a3PosRoots, Fin.sum_univ_three] <;> norm_num
      rw [hs2, hnorm, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    · intro k c
      rw [clifford_linear_comb_sq (by norm_num : (2 : ℂ) ≠ 0) c γ hsq hanti]
      congr 1
      simp only [Fin.sum_univ_three, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
  · intro n c γ hsq hanti
    exact clifford_linear_comb_sq (by norm_num : (2 : ℂ) ≠ 0) c γ hsq hanti

/-- **Headline Theorem 4 (`CRY-384`, Trial #4, `shape, not a result`):**
`E_9` reading-bit `P_F`-chiral walk: `PF16` commutes with `hatT k` for `k ≠ 5` and anticommutes solely
at `hatT 5` (`U_6` / `weilU 5`), `s8 5` is the unique `128 / 112` matter-mixing wall (`j ≠ 5` and
`sTheta` preserve `isMatterSide`; `56 + 56` crossings), `UW9` has exact order `30` with
`[PF16, UW9^15] = 0`, `UD10_R.trace = 1`, and conditional orbit-speed bound `|F| / L ≤ 1/5` whenever
`0 < L`, `L ∣ 30`, and `(30 / L) * F = pair8 r Tday` for some `r ∈ E_8`. -/
theorem CRY384_Trial4_E9ChiralReadingBit_SoleMixerU6_And_OrbitSpeedBound :
    (PF16 * PF16 = 1 ∧ (∀ k : Fin 9, k ≠ 5 → PF16 * hatT k = hatT k * PF16) ∧
      PF16 * hatT 5 = -(hatT 5 * PF16)) ∧
    ((∀ i : Fin 10, i ≠ 5 → ∀ st : TitsState, n10 i (PF st) = PF (n10 i st)) ∧
      (∀ st : TitsState, n10 5 (PF st) = n10 5 (n10 5 (PF (n10 5 st))))) ∧
    ((rootList (k := 8) P8).length = 240 ∧
      ((rootList (k := 8) P8).filter isMatterSide).length = 128 ∧
      ((rootList (k := 8) P8).filter (fun r => !isMatterSide r)).length = 112 ∧
      (∀ j : Fin 8, j ≠ 5 → ∀ x : Fin 8 → ℤ, isMatterSide (s8 j x) = isMatterSide x) ∧
      (∀ x : Fin 8 → ℤ, isMatterSide (sTheta x) = isMatterSide x) ∧
      ((rootList (k := 8) P8).filter (fun r => isMatterSide r && !isMatterSide (s8 5 r))).length = 56 ∧
      ((rootList (k := 8) P8).filter (fun r => !isMatterSide r && isMatterSide (s8 5 r))).length = 56) ∧
    ((weilWord wordUW9) ^ 30 = 1 ∧
      intToR PF16 * (weilWord wordUW9) ^ 15 = (weilWord wordUW9) ^ 15 * intToR PF16 ∧
      UD10_R.trace = 1) ∧
    (∀ (L : ℕ) (F : ℤ), 0 < L → L ∣ 30 →
      (∃ r ∈ rootList (k := 8) P8, (30 / L : ℕ) * F = pair8 r Tday) →
      |(F : ℚ)| / (L : ℚ) ≤ 1 / 5) := by
  refine ⟨PF16_comm_and_sole_mixer, ⟨PF_commutes_except_node6, PF_node6_twist⟩,
    matter_split_and_s6_unique,
    ⟨UW9_exact_order_30_and_halfday.1, UW9_exact_order_30_and_halfday.2.2.2.2.2,
      UF10_UG10_UD10_halfsteps_exact_orders.2.2.2.2.2⟩, ?_⟩
  intro L F hL hdiv ⟨r, hr, hF⟩
  have hb := (rootList_Tday_and_coord7_bounds r hr).1
  rw [day9_frame_orbit_step_mul L hL hdiv F]
  rw [hF]
  exact hb

/-- **Headline Theorem 5 (`CRY-387`, Trial #7, `shape, not a result`):**
Bare `D_{10}` / `E_{10}` is a rigid `O(9, 1)` isometry (`0` tidal focusing), maps `efVec ↦ eLVec`,
conjugates into the `D = 11` DeWitt metric `GDeWitt`, obeys the `MD10` Lehmer polynomial (`λ ∈ (1, 2)`),
satisfies exact algebraic `D = 11` Kasner (`∑ p_i = ∑ p_i^2 = 1`), and exact Loschmidt involution
(`F10Mat * MD10^n * F10Mat * MD10^n = 1`). -/
theorem CRY387_Trial7_BareD10RigidO91Isometry_ZeroTidal_And_DeWittLehmer :
    (MD10ᵀ * cartanCN 10 * MD10 = cartanCN 10 ∧
      (∀ (t : ℕ) (v1 v2 : Fin 10 → ℚ),
        dotProduct ((MD10.map (Int.cast : ℤ → ℚ) ^ t) *ᵥ v1)
          ((cartanCN 10).map (Int.cast : ℤ → ℚ) *ᵥ ((MD10.map (Int.cast : ℤ → ℚ) ^ t) *ᵥ v2)) =
        dotProduct v1 ((cartanCN 10).map (Int.cast : ℤ → ℚ) *ᵥ v2)) ∧
      MD10 *ᵥ efVec = eLVec) ∧
    (PhiDW_Qᵀ * GDeWitt.map (Int.cast : ℤ → ℚ) * PhiDW_Q = (cartanCN 10).map (Int.cast : ℤ → ℚ) ∧
      MD10 ^ 10 + MD10 ^ 9 - MD10 ^ 7 - MD10 ^ 6 - MD10 ^ 5 - MD10 ^ 4 - MD10 ^ 3 + MD10 + 1 = 0) ∧
    (∀ {K : Type*} [Field K] (v : Fin 10 → K),
      v ⬝ᵥ (GDeWitt.map (Int.cast : ℤ → K) *ᵥ v) = 0 → (∑ i : Fin 10, v i) ≠ 0 →
      let s := ∑ i : Fin 10, v i
      (∑ i : Fin 10, v i / s) = 1 ∧ (∑ i : Fin 10, (v i / s) ^ 2) = 1) ∧
    (∀ n : ℕ, F10Mat * MD10 ^ n * F10Mat * MD10 ^ n = 1) ∧
    (∃ lam : ℝ, 1 < lam ∧ lam < 2 ∧ P_Lehmer lam = 0 ∧
      (∀ n : ℕ, (MD10.map (Int.cast : ℤ → ℝ) ^ n) *ᵥ vLehmer lam = (lam ^ n) • vLehmer lam)) := by
  refine ⟨MD10_exact_isometry_no_tidal_and_ef_eq_eL,
    ⟨E10_DeWitt_Kasner_isometry_and_lehmer_poly.2.1, E10_DeWitt_Kasner_isometry_and_lehmer_poly.2.2⟩,
    fun {K} [Field K] v hn hs => dewitt_null_kasner_constraints v hn hs,
    fun n => (RecurrenceAndLoschmidt_E8E9E10_Dichotomy.2.2.2.2.2.2.2.1 n).2, ?_⟩
  obtain ⟨lam, h1, h2, hp, _, _, _, heig, _, _⟩ :=
    RecurrenceAndLoschmidt_E8E9E10_Dichotomy.2.2.2.2.2.2.2.2.2
  exact ⟨lam, h1, h2, hp, heig⟩

/-- **Headline Theorem 6 (`CRY-388`, Trial #9, `shape, not a result`):**
Bare `E_{10}` `L = 2` Peterson generating function truncation `[1, 8, 44, 192, 727]` satisfying
`q^2 * F_{L2} * φ(q)^8 * φ(q^4) ≡ φ(q^4) - φ(q^2) mod q^7` (strict growth `1 < 8 < 44 < 192 < 727`),
level-proportional `TitsShift.heisenberg_commutator`, exact `cot(π/3) = 1 / √3` crossover, and
coin-repels `Dp * U0` dispersion (`cos E = cos θ cos E0`, `DwellFlipAndStub`). -/
theorem CRY388_Trial9_BareE10NoBackReaction_And_CotThetaCrossover :
    ((1 : ℤ) < 8 ∧ (8 : ℤ) < 44 ∧ (44 : ℤ) < 192 ∧ (192 : ℤ) < 727 ∧
      let deg6 : ℕ → ℤ := fun k =>
        match k with | 0 => 1 | 1 => 8 | 2 => 44 | 3 => 192 | 4 => 727 | _ => 0
      let mul6 : (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → ℤ) := fun a b n =>
        ∑ i ∈ Finset.range (n + 1), a i * b (n - i)
      let pow6 : (ℕ → ℤ) → ℕ → (ℕ → ℤ) := fun a m =>
        Nat.rec (fun n => if n = 0 then 1 else 0) (fun _ acc => mul6 a acc) m
      let phi1 : ℕ → ℤ := fun n =>
        match n with | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 0 | 4 => 0 | 5 => 1 | _ => 0
      let phi2 : ℕ → ℤ := fun n =>
        match n with | 0 => 1 | 2 => -1 | 4 => -1 | _ => 0
      let phi4 : ℕ → ℤ := fun n =>
        match n with | 0 => 1 | 4 => -1 | _ => 0
      let q2F : ℕ → ℤ := fun n => if 2 ≤ n then deg6 (n - 2) else 0
      ∀ n < 7, mul6 (mul6 q2F (pow6 phi1 8)) phi4 n = phi4 n - phi2 n) ∧
    (∀ (α : ZMod 2) (u w : Fin 8 → ℤ) (Tu Tw : TitsState → TitsState),
      isHeisenbergShift α u Tu → isHeisenbergShift α w Tw →
      ∀ (v : Fin 10 → ℤ) (e : ZMod 2),
        (Tu (Tw (v, e))).1 = (Tw (Tu (v, e))).1 ∧
        (Tu (Tw (v, e))).2 - (Tw (Tu (v, e))).2 = ((Ten.level v * pair8 u w : ℤ) : ZMod 2)) ∧
    Real.cos (Real.pi / 3) / Real.sin (Real.pi / 3) = 1 / Real.sqrt 3 ∧
    (∀ {n : ℕ} (θ E0 E : ℝ) (X G P : Matrix (Fin n) (Fin n) ℂ),
      X * X = (-(Real.sin E0 ^ 2 : ℝ) : ℂ) • 1 → G * G = -1 → P * P = 1 →
      G * X = -(X * G) → P * X = X * P → P * G = -(G * P) →
      let U0 := (Real.cos E0 : ℂ) • 1 + X
      let Dp := (Real.cos θ : ℂ) • 1 + (Real.sin θ : ℂ) • G
      ∀ v : Fin n → ℂ, v ≠ 0 →
        (Dp * U0) *ᵥ v = Complex.exp (-(E : ℂ) * Complex.I) • v →
        Real.cos E = Real.cos θ * Real.cos E0) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, peterson_L2_trunc_coeffs⟩,
    heisenberg_commutator, cot_pi_div_three, ?_⟩
  intro n θ E0 E X G P hX2 hG2 hP2 hGX hPX hPG U0 Dp v hv heig
  exact (universal_dwell_eigenvalue_dispersion_and_source θ E0 E X G P hX2 hG2 hP2 hGX hPX hPG).1 v hv heig

/-- **Headline Theorem 7 (`CRY-390`, Trial #8, `shape, not a result`):**
Half-line sole-mixer sign gauge (`sole_mixer_halfline_sign_gauge` and `Hamming8ToE8` on `U_{D9}`),
and put-in `c_loc = 1 - Φ` chiral walk slow-down with strictly positive Shapiro transit delay
`1/((1 - Φ) v_0) - 1/v_0 = Φ / ((1 - Φ) v_0) > 0`. -/
theorem CRY390_Trial8_HalfLineSignGauge_GaplessE10_And_CLocDispersion :
    (∀ {R : Type*} [Ring R] {S : Type*} [CommRing S] [Algebra S R] {ι : Type*}
      (c : S) (T : ι → R) (P : R) (m : ι) (Gleft Gright F : List ι),
      P * P = 1 → T m * T m = -1 → P * T m = -(T m * P) →
      (∀ k ∈ Gleft, T m * T k = T k * T m) →
      (∀ k ∈ Gleft, P * T k = T k * P) →
      (∀ k ∈ Gright, P * T k = T k * P) →
      (∀ k ∈ F, P * T k = T k * P) →
      let U : ι → R := fun k => c • (1 + T k)
      let UG : R := (Gleft.map U).prod * U m * (Gright.map U).prod
      let UF : R := (F.map U).prod
      T m * (UG * UF) = (-P) * (UG * UF) * P) ∧
    (let U9 : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ := fun j =>
        ((1 : ℝ) / Real.sqrt 2) • (1 + intToR (hatT j))
     let UD9 : Matrix (Fin 16) (Fin 16) ℝ :=
        (U9 0 * U9 3 * U9 5 * U9 7) * (U9 1 * U9 2 * U9 4 * U9 6 * U9 8)
     intToR (hatT 5) * UD9 = (-intToR PF16) * UD9 * intToR PF16) ∧
    (∀ Φ v0 : ℝ, 0 < Φ → Φ < 1 → 0 < v0 →
      let c_loc := 1 - Φ
      c_loc * v0 < v0 ∧
      1 / (c_loc * v0) - 1 / v0 = Φ / (c_loc * v0) ∧
      0 < 1 / (c_loc * v0) - 1 / v0) := by
  refine ⟨fun c T P m Gl Gr F hP2 hTm2 hanti hGlT hGlP hGrP hFP =>
      sole_mixer_halfline_sign_gauge c T P m Gl Gr F hP2 hTm2 hanti hGlT hGlP hGrP hFP,
    chiral_halfline_sign_gauge_E9_E10.1, ?_⟩
  intro Φ v0 hΦ0 hΦ1 hv0
  have hcloc : 0 < 1 - Φ := by linarith
  refine ⟨by nlinarith, ?_, ?_⟩
  · field_simp [hcloc.ne', hv0.ne']
    ring
  · rw [show 1 / ((1 - Φ) * v0) - 1 / v0 = Φ / ((1 - Φ) * v0) by
      field_simp [hcloc.ne', hv0.ne']; ring]
    positivity

/-- **Headline Theorem 8 (`CRY-391`, Trial #11, `shape, not a result`):**
Spinor commutator irreducibility (`comm_E8_16D_eq_scalar`, `comm_E9_32D_eq_span_I_Z32`),
`7,560` `D_5 × A_3` splittings (`696729600 / 92160 = 7560`), `EdgeAxes` Bourbaki squared-norm split
`25` (`D_5`) vs `5` (`A_3`) with spectral interleaving (`u_0^2 = 2 < u_5^2 = 3`), exact `(3+1)D`
Lorentzian `E_6^perp` (`Hamming8ToE8`), algebraic `d = 1, 3` roots of `(d - 1)(d - 3)/4 = 0`, and
Ehrenfest inverse-square stability. -/
theorem CRY391_Trial11_WeylIrreducibility_E6Perp3Plus1_EdgeAxes_And_UniqueD3 :
    (∀ {K : Type*} [Field K], (2 : K) ≠ 0 →
      (∀ X : Matrix (Fin 16) (Fin 16) K,
        (∀ k : Fin 8, X * hatTCast ⟨k.val, by omega⟩ = hatTCast ⟨k.val, by omega⟩ * X) →
        X = (X 0 0) • (1 : Matrix (Fin 16) (Fin 16) K)) ∧
      (∀ X : Matrix (Fin 32) (Fin 32) K,
        (∀ k : Fin 9, X * T32Cast ⟨k.val, by omega⟩ = T32Cast ⟨k.val, by omega⟩ * X) →
        X = (((X 0 0 + X 1 1) / 2) • (1 : Matrix (Fin 32) (Fin 32) K) +
             ((X 0 0 - X 1 1) / 2) • Z32Cast))) ∧
    ((696729600 : ℕ) / 92160 = 7560 ∧
      (∀ a b : Fin 8, pair8 (twoU a) (twoU b) = if a = b then twoUdiag a else 0) ∧
      twoUdiag 0 + twoUdiag 1 + twoUdiag 2 + twoUdiag 3 + twoUdiag 4 = 100 ∧
      twoUdiag 5 + twoUdiag 6 + twoUdiag 7 = 20 ∧
      twoUdiag 0 < twoUdiag 5) ∧
    ((∀ a : Fin 4, ∀ k : Fin 6, (basisE6Perp * cartanCN 10) a ⟨k.val, by omega⟩ = 0) ∧
      (∀ i j : Fin 3, gramE6Perp ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = cartanAm 3 i j) ∧
      gramE6Perp.det = -3 ∧
      0 < D_E6Perp 0 ∧ 0 < D_E6Perp 1 ∧ 0 < D_E6Perp 2 ∧ D_E6Perp 3 < 0) ∧
    (∀ (d : ℕ), 0 < d → (((d : ℝ) - 1) * ((d : ℝ) - 3) / 4 = 0 ↔ d = 1 ∨ d = 3)) ∧
    (∀ k L : ℝ, 0 < k → 0 < L →
      (let r3 := L ^ 2 / k
       0 < r3 ∧ HasDerivAt (fun s => -k / s + L ^ 2 / (2 * s ^ 2)) 0 r3 ∧
       HasDerivAt (fun s => k / s ^ 2 - L ^ 2 / s ^ 3) (k ^ 4 / L ^ 6) r3 ∧
       0 < k ^ 4 / L ^ 6)) := by
  obtain ⟨hE6_1, hE6_2, hE6_3, _, hE6_5⟩ := E10_E6perp_lorentzian_3plus1
  refine ⟨fun {K} [Field K] h2 => ⟨fun X hc => comm_E8_16D_eq_scalar h2 X hc,
      fun X hc => comm_E9_32D_eq_span_I_Z32 h2 X hc⟩,
    ⟨by decide, twoU_gram, by decide, by decide, by decide⟩,
    ⟨hE6_1, hE6_2, hE6_3, hE6_5⟩, ?_, ?_⟩
  · intro d _hd
    constructor
    · intro h0
      have hm : ((d : ℝ) - 1) * ((d : ℝ) - 3) = 0 := by linarith
      rcases mul_eq_zero.mp hm with h1 | h3
      · left; exact_mod_cast (show (d : ℝ) = 1 by linarith)
      · right; exact_mod_cast (show (d : ℝ) = 3 by linarith)
    · rintro (rfl | rfl) <;> norm_num
  · intro k L hk hL
    set r3 : ℝ := L ^ 2 / k
    have hr3 : 0 < r3 := div_pos (sq_pos_of_pos hL) hk
    have hr3_ne : r3 ≠ 0 := ne_of_gt hr3
    have hdiv : ∀ (c : ℝ) (n : ℕ),
        HasDerivAt (fun s : ℝ => c / s ^ n) (-(n : ℝ) * c / r3 ^ (n + 1)) r3 := by
      intro c n
      have hp : HasDerivAt (fun s : ℝ => s ^ n) ((n : ℝ) * r3 ^ (n - 1)) r3 := hasDerivAt_pow n r3
      have hc : HasDerivAt (fun _ : ℝ => c) 0 r3 := hasDerivAt_const r3 c
      refine (hc.div hp (pow_ne_zero n hr3_ne)).congr_deriv ?_
      cases n with
      | zero => simp
      | succ m =>
          simp only [Nat.add_sub_cancel]
          field_simp [hr3_ne]; ring
    have h1 : HasDerivAt (fun s : ℝ => -k / s) (k / r3 ^ 2) r3 := by
      have h0 : HasDerivAt (fun s : ℝ => -k / s) (-(1 : ℕ) * (-k) / r3 ^ (1 + 1)) r3 := by
        simpa only [pow_one] using hdiv (-k) 1
      exact h0.congr_deriv (by field_simp [hr3_ne]; ring)
    have h2 : HasDerivAt (fun s : ℝ => L ^ 2 / (2 * s ^ 2)) (-L ^ 2 / r3 ^ 3) r3 := by
      have heq : (fun s : ℝ => L ^ 2 / 2 / s ^ 2) = fun s => L ^ 2 / (2 * s ^ 2) := by
        ext s; rw [div_div]
      have h0 : HasDerivAt (fun s : ℝ => L ^ 2 / (2 * s ^ 2))
          (-(2 : ℕ) * (L ^ 2 / 2) / r3 ^ (2 + 1)) r3 := by
        have ht := hdiv (L ^ 2 / 2) 2
        rwa [heq] at ht
      exact h0.congr_deriv (by field_simp [hr3_ne]; ring)
    have hv1 : HasDerivAt (fun s : ℝ => -k / s + L ^ 2 / (2 * s ^ 2)) 0 r3 := by
      refine (h1.add h2).congr_deriv ?_
      dsimp only [r3]; field_simp [ne_of_gt hk, ne_of_gt hL]; ring
    have h3 : HasDerivAt (fun s : ℝ => k / s ^ 2) (-2 * k / r3 ^ 3) r3 := by
      exact (hdiv k 2).congr_deriv (by field_simp [hr3_ne]; ring)
    have h4 : HasDerivAt (fun s : ℝ => L ^ 2 / s ^ 3) (-3 * L ^ 2 / r3 ^ 4) r3 := by
      exact (hdiv (L ^ 2) 3).congr_deriv (by field_simp [hr3_ne]; ring)
    have hv2 : HasDerivAt (fun s : ℝ => k / s ^ 2 - L ^ 2 / s ^ 3) (k ^ 4 / L ^ 6) r3 := by
      refine (h3.sub h4).congr_deriv ?_
      dsimp only [r3]; field_simp [ne_of_gt hk, ne_of_gt hL]; ring
    exact ⟨hr3, hv1, hv2, div_pos (pow_pos hk 4) (pow_pos hL 6)⟩

/-- **Headline Theorem 9 (`CRY-393`, Trial #12, `shape, not a result`):**
Unified dissolution of `exp(-i m Φ)` and FFT Poisson via crystal-native `16D` complex & `100%` real
orthogonal dwell, `32D E_{10}` `8`-spatial dwell, `universal_dwell_eigenvalue_dispersion_and_source`,
`(S1)` local Householder energy conservation and wave recurrence, driven integrated-potential
telescoping, `abelian_lattice_field_momentum_telescoping` (`DwellFlipAndStub`), and static radial
Green power-laws (`3D` `1/r` vs `8D` `1/r^6`). -/
theorem CRY393_Trial12_Dwell16D32D_HouseholderStub_And_MomentumTelescoping :
    (G_dwell16ᵀ = -G_dwell16 ∧ G_dwell16 * G_dwell16 = -1 ∧ M16 * M16 = 1 ∧ P16 * P16 = 1 ∧
      M16_realᵀ = -M16_real ∧ M16_real * M16_real = -1 ∧
      G_dwell16_realᵀ = -G_dwell16_real ∧ G_dwell16_real * G_dwell16_real = -1) ∧
    ((∀ a : Fin 8, (gamma32 a)ᵀ = gamma32 a) ∧
      G_dwell32 * G_dwell32 = -1 ∧ M32 * M32 = 1 ∧ P32 * P32 = 1 ∧
      G_dwell32 = T32 1 * T32 4 * T32 9 ∧ P32 = T32 9 * Z32 ∧ M32 = G_dwell32 * Z32) ∧
    (∀ {n : ℕ} (θ E0 E : ℝ) (X G P : Matrix (Fin n) (Fin n) ℂ),
      X * X = (-(Real.sin E0 ^ 2 : ℝ) : ℂ) • 1 →
      G * G = -1 → P * P = 1 →
      G * X = -(X * G) → P * X = X * P → P * G = -(G * P) →
      let U0 : Matrix (Fin n) (Fin n) ℂ := (Real.cos E0 : ℂ) • 1 + X
      let Dp : Matrix (Fin n) (Fin n) ℂ := (Real.cos θ : ℂ) • 1 + (Real.sin θ : ℂ) • G
      let Dm : Matrix (Fin n) (Fin n) ℂ := (Real.cos θ : ℂ) • 1 - (Real.sin θ : ℂ) • G
      let W_naive := Dp * U0
      let W_single := P * Dp * U0
      let W_split := Dm * U0 * Dp * U0
      let W_prime := P * U0 * Dp
      (∀ v : Fin n → ℂ, v ≠ 0 →
        W_naive *ᵥ v = Complex.exp (-(E : ℂ) * Complex.I) • v →
        Real.cos E = Real.cos θ * Real.cos E0) ∧
      (∀ v : Fin n → ℂ, v ≠ 0 →
        W_single *ᵥ v = Complex.exp (-(E : ℂ) * Complex.I) • v →
        Real.sin E ^ 2 = (Real.cos θ * Real.sin E0) ^ 2) ∧
      (∀ v : Fin n → ℂ, v ≠ 0 →
        W_split *ᵥ v = Complex.exp (-(E : ℂ) * Complex.I) • v →
        Real.cos E = 1 - 2 * (Real.cos θ * Real.sin E0) ^ 2 ∧
        Real.sin (E / 2) ^ 2 = (Real.cos θ * Real.sin E0) ^ 2) ∧
      (Xᴴ = -X → Gᴴ = -G → Pᴴ = P →
        ∀ φ : Fin n → ℂ,
        W_prime *ᵥ φ = Complex.exp (-(E : ℂ) * Complex.I) • φ →
        ((Real.cos θ * Real.cos E : ℝ) : ℂ) * (star φ ⬝ᵥ ((-Complex.I) • (G *ᵥ φ))) =
          ((Real.sin θ * Real.sin E : ℝ) : ℂ) * (star φ ⬝ᵥ φ)) ∧
      (Xᴴ = -X → Gᴴ = -G → Pᴴ = P →
        Real.sin θ ≠ 0 → Real.cos E ≠ 0 →
        ∀ φ : Fin n → ℂ, star φ ⬝ᵥ φ = 1 →
        W_prime *ᵥ φ = Complex.exp (-(E : ℂ) * Complex.I) • φ →
        ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * (star φ ⬝ᵥ ((-Complex.I) • (G *ᵥ φ))) =
          (Real.tan E : ℂ))) ∧
    (∀ {V : Type*} [Fintype V] {z : ℕ} (G : SymRegGraph V z), 0 < z → ∀ (k : ℝ)
      (b0 : V × Fin z → ℝ) (h0 : V → ℝ),
      (k ≠ 1 → ∀ t : ℕ, let st := trajS1 G k b0 h0 t; energyS1 k st.1 st.2 = energyS1 k b0 h0) ∧
      (∀ (t : ℕ) (x : V), trajRS1 G k b0 h0 (t + 2) x + trajRS1 G k b0 h0 t x =
        2 * (1 - k) * avgNbr G (trajRS1 G k b0 h0 (t + 1)) x + 2 * k * trajRS1 G k b0 h0 (t + 1) x)) ∧
    (∀ {V : Type*} {z : ℕ} (G : SymRegGraph V z), 0 < z → ∀ (k : ℝ) (δ : ℕ → V → ℝ) (t : ℕ) (x : V),
      drivenU G k δ (t + 2) x + drivenU G k δ t x -
        2 * k * drivenU G k δ (t + 1) x -
        2 * (1 - k) * avgNbr G (drivenU G k δ (t + 1)) x = k * δ (t + 1) x) ∧
    (∀ {G : Type*} [AddCommGroup G] [Fintype G] {z : ℕ}
      (step : Fin z → G) (opp : Fin z → Fin z)
      (hopp : Function.Involutive opp) (hstep : ∀ e : Fin z, step (opp e) = -step e)
      (a : G) (k g : ℝ),
      (∀ f h : G → ℝ, ∑ x : G, f x * centeredDiff a h x = -∑ x : G, h x * centeredDiff a f x) ∧
      (∀ f : G → ℝ, ∑ x : G, f x * centeredDiff a f x = 0) ∧
      (∀ f : G → ℝ, ∑ x : G, cayleyAvg step f x * centeredDiff a f x = 0) ∧
      (∀ (U src : ℕ → G → ℝ) (t : ℕ),
        (∀ x : G, U (t + 2) x + U t x - 2 * k * U (t + 1) x -
            2 * (1 - k) * cayleyAvg step (U (t + 1)) x = g * src (t + 1) x) →
        fieldMom a U (t + 1) - fieldMom a U t =
          -g * ∑ x : G, src (t + 1) x * centeredDiff a (U (t + 1)) x) ∧
      (0 < z → k ≠ 0 → g ≠ 0 → ∀ (src : ℕ → G → ℝ) (t : ℕ),
        let Γ := cayleyGraph step opp hopp hstep
        let U := drivenU Γ k (fun m x => (g / k) * src m x)
        (1 / g) * fieldMom a U (t + 1) - (1 / g) * fieldMom a U t =
          -∑ x : G, src (t + 1) x * centeredDiff a (U (t + 1)) x)) ∧
    (∀ k r : ℝ, 0 < r →
      (HasDerivAt (fun s => -k / s) (k / r ^ 2) r ∧
       HasDerivAt (fun s => k / s ^ 2) (-2 * k / r ^ 3) r ∧
       -2 * k / r ^ 3 + (2 / r) * (k / r ^ 2) = 0) ∧
      (HasDerivAt (fun s => -k / s ^ 6) (6 * k / r ^ 7) r ∧
       HasDerivAt (fun s => 6 * k / s ^ 7) (-42 * k / r ^ 8) r ∧
       -42 * k / r ^ 8 + (7 / r) * (6 * k / r ^ 7) = 0)) := by
  obtain ⟨hc1, hc2, hc3, hc4, _, hc6, _, _⟩ := dwell16_complex_algebra
  obtain ⟨hr1, hr2, hr3, hr4, _, hr6, _⟩ := dwell16_real_triplet_algebra
  obtain ⟨h32_1, _, _, h32_4, _, h32_6, _, h32_8, _, _, _, _, _, _, _, h32_16, h32_17, h32_18, _⟩ :=
    dwell32_E10_all8_spatial_algebra
  refine ⟨⟨hc1, hc2, hc4, hc6, hr1, hr2, hr3, hr4⟩,
    ⟨h32_1, h32_4, h32_6, h32_8, h32_16, h32_17, h32_18⟩,
    fun θ E0 E X G P hX2 hG2 hP2 hGX hPX hPG =>
      universal_dwell_eigenvalue_dispersion_and_source θ E0 E X G P hX2 hG2 hP2 hGX hPX hPG,
    fun G hz k b0 h0 => ⟨(graph_stub_S1_energy_and_wave_recurrence G hz k b0 h0).2.1,
      (graph_stub_S1_energy_and_wave_recurrence G hz k b0 h0).2.2⟩,
    fun G hz k δ => (driven_stub_integrated_wave_telescoping G hz k δ).2.2,
    fun step opp hopp hstep a k g =>
      abelian_lattice_field_momentum_telescoping step opp hopp hstep a k g, ?_⟩
  intro k r hr
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hdiv : ∀ (c : ℝ) (n : ℕ),
      HasDerivAt (fun s : ℝ => c / s ^ n) (-(n : ℝ) * c / r ^ (n + 1)) r := by
    intro c n
    have hp : HasDerivAt (fun s : ℝ => s ^ n) ((n : ℝ) * r ^ (n - 1)) r := hasDerivAt_pow n r
    have hc : HasDerivAt (fun _ : ℝ => c) 0 r := hasDerivAt_const r c
    refine (hc.div hp (pow_ne_zero n hr_ne)).congr_deriv ?_
    cases n with
    | zero => simp
    | succ m =>
        simp only [Nat.add_sub_cancel]
        field_simp [hr_ne]; ring
  have h1 : HasDerivAt (fun s : ℝ => -k / s) (k / r ^ 2) r := by
    have h0 : HasDerivAt (fun s : ℝ => -k / s) (-(1 : ℕ) * (-k) / r ^ (1 + 1)) r := by
      simpa only [pow_one] using hdiv (-k) 1
    exact h0.congr_deriv (by field_simp [hr_ne]; ring)
  have h2 : HasDerivAt (fun s : ℝ => k / s ^ 2) (-2 * k / r ^ 3) r :=
    (hdiv k 2).congr_deriv (by field_simp [hr_ne]; ring)
  have h6 : HasDerivAt (fun s : ℝ => -k / s ^ 6) (6 * k / r ^ 7) r :=
    (hdiv (-k) 6).congr_deriv (by field_simp [hr_ne]; ring)
  have h7 : HasDerivAt (fun s : ℝ => 6 * k / s ^ 7) (-42 * k / r ^ 8) r :=
    (hdiv (6 * k) 7).congr_deriv (by field_simp [hr_ne]; ring)
  exact ⟨⟨h1, h2, by field_simp [hr_ne]; ring⟩, ⟨h6, h7, by field_simp [hr_ne]; ring⟩⟩

/-- **Headline Theorem 10 (`CRY-396`, Trial #15, `shape, not a result`):**
Zero `Cl(3, 1)` inside `Comm(E_6)` (`30` `Cl(4)` cliques), unique `Z32` product of `4`-factor
`Cl(0,4)` & `Cl(4,0)`, complete census of `64` `A_3`-commuting `(3,5)` bases (unique `(3,0)`
`hatT_5` basis `[([114, 160, 242], [17, 20, 21, 25, 27])]`), and exact `(3+5)` `PF16`-graded matrix
minimal polynomial `(H^2 - (|s_par|^2 + (|s_perp| + m)^2)) * (H^2 - (|s_par|^2 + (|s_perp| - m)^2)) = 0`
showing `3D` mass gap (`|s_perp| = 0 ⇒ λ^2 = |s_par|^2 + m^2`) vs gapless `5D` Fermi ring (`|s_perp| = |m|`). -/
theorem CRY396_Trial15_NoCl31InCommE6_Z32Cl04Cl40_And_64A3Cl8Bases :
    (let cliques := (Finset.univ : Finset (Fin 16 × Fin 16 × Fin 16 × Fin 16)).filter
        fun t => isCl4Clique t.1 t.2.1 t.2.2.1 t.2.2.2
     cliques.card = 30 ∧
     (cliques.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 3).card = 0 ∧
     (cliques.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 0 ∧
       (e6PerpMask t.1 ^^^ e6PerpMask t.2.1 ^^^ e6PerpMask t.2.2.1 ^^^ e6PerpMask t.2.2.2 = 338)).card = 1 ∧
     (cliques.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 4 ∧
       (e6PerpMask t.1 ^^^ e6PerpMask t.2.1 ^^^ e6PerpMask t.2.2.1 ^^^ e6PerpMask t.2.2.2 = 338)).card = 1) ∧
    (bases35A3.length = 64 ∧ bases35A3.all isValidPF16Basis35A3 = true ∧
      (bases35A3.filter fun b => hatT5Split b == (3, 0)).length = 1 ∧
      bases35A3.filter (fun b => hatT5Split b == (3, 0)) = [([114, 160, 242], [17, 20, 21, 25, 27])]) ∧
    (∀ (s_par : Fin 3 → ℝ) (s_perp : Fin 5 → ℝ) (m : ℝ),
      let clR : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ := fun a => (cl35Basis a).map Int.cast
      let PFR : Matrix (Fin 16) (Fin 16) ℝ := PF16.map Int.cast
      let S_par := ∑ a : Fin 3, s_par a • clR ⟨a.val, by omega⟩
      let S_perp := ∑ b : Fin 5, s_perp b • clR ⟨3 + b.val, by omega⟩
      let H := S_par + S_perp + m • PFR
      let sp2 := ∑ a : Fin 3, s_par a ^ 2
      let sq2 := ∑ b : Fin 5, s_perp b ^ 2
      (H * H - (sp2 + (Real.sqrt sq2 + m) ^ 2) • 1) *
        (H * H - (sp2 + (Real.sqrt sq2 - m) ^ 2) • 1) = 0) := by
  have hE10 := E10_CommE6_no_Cl31_and_Z32_prod_Cl04_Cl40.2.2.2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, h64, hval, _, _, _, _, _, h30len, h30list⟩ :=
    PF16_3plus5_Cl8_A3_comm_hatT5_census
  refine ⟨⟨hE10.1, hE10.2.2.1, hE10.2.2.2.2.2.1, hE10.2.2.2.2.2.2.1⟩, ⟨h64, hval, h30len, h30list⟩, ?_⟩
  intro s_par s_perp m clR PFR S_par S_perp H sp2 sq2
  have hcl_anti : ∀ a b : Fin 8, a ≠ b → clR a * clR b = -(clR b * clR a) := by
    intro a b hab
    have hz := PF16_eq_hatT6_hatT8_and_3plus5_Cl8.2.2.1 a b
    simp [hab] at hz
    have hcz : cl35Basis a * cl35Basis b = -(cl35Basis b * cl35Basis a) :=
      eq_neg_of_add_eq_zero_left hz
    ext i j
    have hij := congrFun (congrFun hcz i) j
    simp only [clR, Matrix.mul_apply, Matrix.map_apply, Matrix.neg_apply, ← Int.cast_mul,
      ← Int.cast_sum, ← Int.cast_neg]
    exact_mod_cast hij
  have hcl_sq : ∀ a : Fin 8, clR a * clR a = 1 := by
    intro a
    have hz := PF16_eq_hatT6_hatT8_and_3plus5_Cl8.2.2.1 a a
    simp only [↓reduceIte] at hz
    have h2 : (2 : ℤ) • (cl35Basis a * cl35Basis a) = (2 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by
      rw [two_smul, ← hz]
    have h1 : cl35Basis a * cl35Basis a = 1 := by
      ext i j
      have hij := congrFun (congrFun h2 i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      omega
    rw [← int_cast_mat_mul, h1, int_cast_mat_one]
  have hPF_sq : PFR * PFR = 1 := by
    rw [← int_cast_mat_mul, PF16_comm_and_sole_mixer.1, int_cast_mat_one]
  have hPF_cl : ∀ a : Fin 8, PFR * clR a =
      if a.val < 3 then -(clR a * PFR) else clR a * PFR := by
    intro a
    have hz := PF16_eq_hatT6_hatT8_and_3plus5_Cl8.2.2.2.1 a
    by_cases ha : a.val < 3
    · simp only [ha, ↓reduceIte] at hz ⊢
      calc PFR * clR a = (PF16 * cl35Basis a).map Int.cast := (int_cast_mat_mul _ _).symm
        _ = (-(cl35Basis a * PF16)).map Int.cast := by rw [hz]
        _ = -(clR a * PFR) := by rw [← int_cast_mat_mul]; ext i j; simp
    · simp only [ha, ↓reduceIte] at hz ⊢
      calc PFR * clR a = (PF16 * cl35Basis a).map Int.cast := (int_cast_mat_mul _ _).symm
        _ = (cl35Basis a * PF16).map Int.cast := by rw [hz]
        _ = clR a * PFR := int_cast_mat_mul _ _
  have hSpar2 : S_par * S_par = sp2 • 1 :=
    clifford_linear_comb_sq (by norm_num : (2 : ℝ) ≠ 0) s_par (fun a => clR ⟨a.val, by omega⟩)
      (fun i => hcl_sq ⟨i.val, by omega⟩)
      (fun i j hij => hcl_anti ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        (fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))))
  have hSperp2 : S_perp * S_perp = sq2 • 1 :=
    clifford_linear_comb_sq (by norm_num : (2 : ℝ) ≠ 0) s_perp (fun b => clR ⟨3 + b.val, by omega⟩)
      (fun i => hcl_sq ⟨3 + i.val, by omega⟩)
      (fun i j hij => hcl_anti ⟨3 + i.val, by omega⟩ ⟨3 + j.val, by omega⟩
        (fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))))
  have hpar_perp : S_par * S_perp = -(S_perp * S_par) := by
    dsimp only [S_par, S_perp]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hab : (⟨a.val, by omega⟩ : Fin 8) ≠ ⟨3 + b.val, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcl_anti _ _ hab, smul_neg, mul_comm]
  have hpar_PF : PFR * S_par = -(S_par * PFR) := by
    dsimp only [S_par]
    rw [Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha3 : (⟨a.val, by omega⟩ : Fin 8).val < 3 := a.isLt
    have hp := hPF_cl ⟨a.val, by omega⟩
    simp only [ha3, ↓reduceIte] at hp
    simp only [Matrix.mul_smul, Matrix.smul_mul, hp, smul_neg]
  have hperp_PF : PFR * S_perp = S_perp * PFR := by
    dsimp only [S_perp]
    rw [Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb3 : ¬ ((⟨3 + b.val, by omega⟩ : Fin 8).val < 3) := by simp
    have hp := hPF_cl ⟨3 + b.val, by omega⟩
    simp only [hb3, ↓reduceIte] at hp
    simp only [Matrix.mul_smul, Matrix.smul_mul, hp]
  have hsq2_nn : 0 ≤ sq2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  exact pf16_3plus5_matrix_poly sp2 sq2 m S_par S_perp PFR hSpar2 hSperp2 hPF_sq
    hpar_perp hpar_PF hperp_PF hsq2_nn

/-- **Headline Theorem 11 (`CRY-397`, Trial #14, `shape, not a result`):**
Exact `U = 1` palindromic horizon freeze vs non-palindromic failure, lattice turning-point threshold
`U_turn = 1 - sin E_0`, discrete nonlinear bond-Poisson divergence telescoping, `(S2b)` energy
conservation vs `(S2a)` counterexample, `A_3^+ ↔ Sym^2` zero-quadrupole identity, and `0` spin-2 TT
modes in any scalar isotropic stub. -/
theorem CRY397_Trial14_PalindromicFreeze_NonlinearStub_And_ZeroTTInScalarStub :
    ((∀ {R : Type*} [Ring R] (G : R) (L : List Rˣ),
      G * G = -1 → (∀ X ∈ L, G * (X : R) * (-G) = ((X⁻¹ : Rˣ) : R)) →
      (-G) * (L.map Units.val).prod * G * (L.reverse.map Units.val).prod = 1) ∧
     (let G2 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, -1], ![1, 0]]
      let X0 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![1, 2]]
      let X1 : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 1], ![1, 1]]
      (-G2) * (X0 * X1) * G2 * (X1 * X0) = 1 ∧ (-G2) * (X0 * X1) * G2 * (X0 * X1) ≠ 1)) ∧
    (∀ U E0 : ℝ, (U = 1 - Real.sin E0 ↔ 1 - U = Real.sin E0)) ∧
    (∀ {K V : Type*} [Field K] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (U : V → K) (alpha : K) (x : V),
      (∑ y ∈ G.neighborFinset x, (1 - (alpha / 2) * (U x + U y)) * (U y - U x)) =
        ∑ y ∈ G.neighborFinset x, ((U y - (alpha / 2) * (U y) ^ 2) - (U x - (alpha / 2) * (U x) ^ 2))) ∧
    (∀ {V : Type*} [Fintype V] {z : ℕ} (G : SymRegGraph V z), 0 < z → ∀ (k : ℝ), k ≠ 1 →
      ∀ (b : V × Fin z → ℝ) (h g : V → ℝ),
      (let st := stepS2b G k b h g; energyS2 k st.1 st.2.1 st.2.2 = energyS2 k b h g) ∧
      ∃ (G0 : SymRegGraph Unit 1) (k0 : ℝ) (b0 : Unit × Fin 1 → ℝ) (h0 g0 : Unit → ℝ),
        k0 ≠ 1 ∧ 0 < k0 ∧ k0 < 1 ∧
        let st0 := stepS2a G0 k0 b0 h0 g0
        energyS2 k0 b0 h0 g0 = 1 ∧ energyS2 k0 st0.1 st0.2.1 st0.2.2 = 3 ∧
        energyS2 k0 st0.1 st0.2.1 st0.2.2 ≠ energyS2 k0 b0 h0 g0) ∧
    ((∑ r : Fin 6, ((a3PosRoots r 0) ^ 2 - (a3PosRoots r 1) ^ 2)) = 0 ∧
      (∀ d : ℕ, 0 < d → ∀ u : ℝ,
        (u • (1 : Matrix (Fin d) (Fin d) ℝ)) -
          ((Matrix.trace (u • (1 : Matrix (Fin d) (Fin d) ℝ))) / (d : ℝ)) • 1 = 0)) := by
  refine ⟨⟨palindromic_strong_field_horizon_identity.1,
      palindromic_strong_field_horizon_identity.{0}.2.2.2⟩,
    fun U E0 => ⟨fun h => by linarith, fun h => by linarith⟩,
    discrete_nonlinear_bond_poisson_identity.{0, 0, _, _}.2,
    graph_stub_S2b_conservation_and_S2a_counterexample,
    ⟨A3_pos_outer_product_Sym2_bijection_and_zero_quadrupole.2.2.1, ?_⟩⟩
  intro d hd u
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    mul_div_cancel_right₀ u hd0, sub_self]

/-- **Headline Theorem 12 (`CRY-399`, Trial #18, `shape, not a result`):**
1. Central dwell-chirality operator `C_3 = G_0 * M * G_dwell`: `C3_16^2 = 1` in `16D` complex,
   `C3_real^2 = -1` in `16D` real orthogonal, `C3_32^2 = 1` in `32D E_{10}`, anticommutation
   `{PF16, C3_16} = 0` & `{PF32, C3_32} = 0` (`<C_3> = 0`), and commuting internal `D_5` charges
   `Q_1 = gamma8 4 * gamma8 5`, `Q_2 = prod_{k<7} gamma8 k` (`Q_i^2 = -1`, `[Q_1, Q_2] = 0`).
2. Exact algebraic WEP acceleration identity (for let-bound rational expressions `d2E`, `dEdU`) &
   `< 1` mass-universality departure when `0 < sin^2 μ` and `(cos θ_0 (1 - U))^2 < 1`.
3. Strict active-to-inertial excess `1 < tan E / E` for all `E ∈ (0, π / 2)` (`HasDerivAt`).
4. Traceless vacuum tidal tensor ratios `-(d - 1)` (`-2` in `3D`, `-7` in `8D`, `Tr = 0`) vs `+1`
   in any uniform interior ball (`Tr = d * κ`). -/
theorem CRY399_Trial18_ChargeBlindness_TanEOverE_WEP_And_TidalMinus2Minus7 :
    (let C3_16 := gamma8 0 * M16 * G_dwell16
     let Q1_16 := gamma8 4 * gamma8 5
     let Q2_16 := gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5 * gamma8 6
     let C3_real := gamma8 0 * M16_real * G_dwell16_real
     let C3_32 := gamma32 0 * M32 * G_dwell32
     let PF32_mat := kron16x2 PF16 matI2
     C3_16 * C3_16 = 1 ∧
     C3_real * C3_real = -1 ∧
     C3_32 * C3_32 = 1 ∧
     PF16 * gamma8 0 = -(gamma8 0 * PF16) ∧
     PF16 * C3_16 = -(C3_16 * PF16) ∧
     PF32_mat * gamma32 0 = -(gamma32 0 * PF32_mat) ∧
     PF32_mat * C3_32 = -(C3_32 * PF32_mat) ∧
     Q1_16 * Q1_16 = -1 ∧ Q2_16 * Q2_16 = -1 ∧ Q1_16 * Q2_16 = Q2_16 * Q1_16 ∧
     Q1_16 * C3_16 = C3_16 * Q1_16 ∧ Q2_16 * C3_16 = C3_16 * Q2_16) ∧
    (∀ c0 μ U : ℝ,
      let cth := c0 * (1 - U)
      0 < 1 - cth ^ 2 * Real.sin μ ^ 2 → Real.sin μ ≠ 0 →
      (let cE2 := Real.sqrt (1 - cth ^ 2 * Real.sin μ ^ 2)
       let d2E := 2 * cth * Real.cos μ ^ 2 / (Real.sin μ * cE2)
       let dEdU := -2 * c0 * Real.sin μ / cE2
       (-d2E) * dEdU = 4 * cth * c0 * Real.cos μ ^ 2 / (1 - cth ^ 2 * Real.sin μ ^ 2)) ∧
      (0 ≤ U → U < 1 → cth ^ 2 < 1 → 0 < Real.sin μ ^ 2 →
        (1 - U) * Real.cos μ ^ 2 / (1 - cth ^ 2 * Real.sin μ ^ 2) < 1)) ∧
    (∀ E ∈ Set.Ioo 0 (Real.pi / 2), 1 < Real.tan E / E) ∧
    (∀ (d : ℕ) (c r κ : ℝ), 3 ≤ d → 0 < r →
      (let lLong := -((d : ℝ) - 1) * ((d : ℝ) - 2) * c / r ^ d
       let lTr := ((d : ℝ) - 2) * c / r ^ d
       lLong + ((d : ℝ) - 1) * lTr = 0 ∧
       (c ≠ 0 → lLong / lTr = -((d : ℝ) - 1))) ∧
      (let lLong3 := -(2 : ℝ) * c / r ^ 3
       let lTr3 := c / r ^ 3
       let lLong8 := -(42 : ℝ) * c / r ^ 8
       let lTr8 := (6 : ℝ) * c / r ^ 8
       (c ≠ 0 → lLong3 / lTr3 = -2 ∧ lLong8 / lTr8 = -7)) ∧
      (HasDerivAt (fun s : ℝ => (κ / 2) * s ^ 2) (κ * r) r ∧
        HasDerivAt (fun s : ℝ => κ * s) κ r ∧
        (κ * r) / r = κ ∧ (κ ≠ 0 → κ / κ = 1) ∧ κ + ((d : ℝ) - 1) * κ = (d : ℝ) * κ)) := by
  refine ⟨?_, ?_, fun E hE => tan_div_self_gt_one E hE.1 hE.2, ?_⟩
  · dsimp only
    obtain ⟨_, hc2, _, hc4, _, _, hcM, hcG, hcGM, _, _, _, _⟩ := dwell16_complex_algebra
    obtain ⟨_, hr2, _, hr4, _, _, hrGM, hrM, hrG, _, _, _, _⟩ := dwell16_real_triplet_algebra
    obtain ⟨_, _, _, h32_4, _, h32_6, _, _, h32_GM, h32_G, h32_M, _, _, _, _, _, _, _, _⟩ :=
      dwell32_E10_all8_spatial_algebra
    have hw7 := d7_omega7_props
    have hPF_all : ∀ a : Fin 8, PF16 * gamma8 a = -(gamma8 a * PF16) :=
      fun a => eq_neg_of_neg (gamma8_symm_clifford_and_PF16.2.2.2 a)
    have hc3_16 : (gamma8 0 * M16 * G_dwell16) * (gamma8 0 * M16 * G_dwell16) = 1 := by
      have hm0 : M16 * gamma8 0 = -(gamma8 0 * M16) := hcM 0
      have hg0 : G_dwell16 * gamma8 0 = -(gamma8 0 * G_dwell16) := hcG 0
      calc (gamma8 0 * M16 * G_dwell16) * (gamma8 0 * M16 * G_dwell16)
          = gamma8 0 * M16 * (G_dwell16 * gamma8 0) * M16 * G_dwell16 := by simp only [Matrix.mul_assoc]
        _ = -(gamma8 0 * M16 * gamma8 0 * (G_dwell16 * M16) * G_dwell16) := by
              rw [hg0]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = gamma8 0 * M16 * gamma8 0 * M16 * (G_dwell16 * G_dwell16) := by
              rw [hcGM]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        _ = -(gamma8 0 * (M16 * gamma8 0) * M16) := by
              rw [hc2, Matrix.mul_neg, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (gamma8 0 * gamma8 0) * (M16 * M16) := by
              rw [hm0]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        _ = 1 := by rw [gamma8_sq 0, hc4, Matrix.mul_one]
    have hc3_real : (gamma8 0 * M16_real * G_dwell16_real) * (gamma8 0 * M16_real * G_dwell16_real) = -1 := by
      have hm0 : M16_real * gamma8 0 = -(gamma8 0 * M16_real) := hrM 0
      have hg0 : G_dwell16_real * gamma8 0 = -(gamma8 0 * G_dwell16_real) := hrG 0
      calc (gamma8 0 * M16_real * G_dwell16_real) * (gamma8 0 * M16_real * G_dwell16_real)
          = gamma8 0 * M16_real * (G_dwell16_real * gamma8 0) * M16_real * G_dwell16_real := by
              simp only [Matrix.mul_assoc]
        _ = -(gamma8 0 * M16_real * gamma8 0 * (G_dwell16_real * M16_real) * G_dwell16_real) := by
              rw [hg0]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = gamma8 0 * M16_real * gamma8 0 * M16_real * (G_dwell16_real * G_dwell16_real) := by
              rw [eq_neg_of_neg hrGM]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        _ = -(gamma8 0 * (M16_real * gamma8 0) * M16_real) := by
              rw [hr4, Matrix.mul_neg, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (gamma8 0 * gamma8 0) * (M16_real * M16_real) := by
              rw [hm0]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        _ = -1 := by rw [gamma8_sq 0, Matrix.one_mul, hr2]
    have hc3_32 : (gamma32 0 * M32 * G_dwell32) * (gamma32 0 * M32 * G_dwell32) = 1 := by
      have hm0 := h32_M 0
      have hg0 := h32_G 0
      calc (gamma32 0 * M32 * G_dwell32) * (gamma32 0 * M32 * G_dwell32)
          = gamma32 0 * M32 * (G_dwell32 * gamma32 0) * M32 * G_dwell32 := by
              simp only [Matrix.mul_assoc]
        _ = -(gamma32 0 * M32 * gamma32 0 * (G_dwell32 * M32) * G_dwell32) := by
              rw [hg0]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = gamma32 0 * M32 * gamma32 0 * M32 * (G_dwell32 * G_dwell32) := by
              rw [h32_GM]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        _ = -(gamma32 0 * (M32 * gamma32 0) * M32) := by
              rw [h32_4, Matrix.mul_neg, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (gamma32 0 * gamma32 0) * (M32 * M32) := by
              rw [hm0]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        _ = 1 := by rw [gamma32_sq 0, h32_6, Matrix.mul_one]
    have hPF16_C3 : PF16 * (gamma8 0 * M16 * G_dwell16) = -((gamma8 0 * M16 * G_dwell16) * PF16) := by
      have h0 := hPF_all 0
      have hm : PF16 * M16 = -(M16 * PF16) := by dsimp [M16]; exact hPF_all 3
      have hg : PF16 * G_dwell16 = -(G_dwell16 * PF16) := by
        dsimp [G_dwell16]
        calc PF16 * (gamma8 4 * gamma8 5 * gamma8 6)
            = (PF16 * gamma8 4) * gamma8 5 * gamma8 6 := by simp only [Matrix.mul_assoc]
          _ = -(gamma8 4 * (PF16 * gamma8 5) * gamma8 6) := by
                rw [hPF_all 4]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
          _ = gamma8 4 * gamma8 5 * (PF16 * gamma8 6) := by
                rw [hPF_all 5]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
          _ = -(gamma8 4 * gamma8 5 * gamma8 6 * PF16) := by
                rw [hPF_all 6]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
      calc PF16 * (gamma8 0 * M16 * G_dwell16)
          = (PF16 * gamma8 0) * M16 * G_dwell16 := by simp only [Matrix.mul_assoc]
        _ = -(gamma8 0 * (PF16 * M16) * G_dwell16) := by rw [h0]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = gamma8 0 * M16 * (PF16 * G_dwell16) := by
              rw [hm]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = -(gamma8 0 * M16 * G_dwell16 * PF16) := by rw [hg]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
    have hPF32_g0 : kron16x2 PF16 matI2 * gamma32 0 = -(gamma32 0 * kron16x2 PF16 matI2) := by
      dsimp only [gamma32]
      rw [kron16x2_mul, kron16x2_mul, hPF_all 0, matI2_eq_one, Matrix.mul_one, kron16x2_neg_left]
    have hPF32_M : kron16x2 PF16 matI2 * M32 = M32 * kron16x2 PF16 matI2 := by
      dsimp only [M32]
      rw [kron16x2_mul, kron16x2_mul, matI2_eq_one, Matrix.mul_one, Matrix.one_mul]
    have hPF32_G : kron16x2 PF16 matI2 * G_dwell32 = G_dwell32 * kron16x2 PF16 matI2 := by
      dsimp only [G_dwell32]
      rw [kron16x2_mul, kron16x2_mul, matI2_eq_one, Matrix.mul_one, Matrix.one_mul]
    have hPF32_C3 : kron16x2 PF16 matI2 * (gamma32 0 * M32 * G_dwell32) =
        -((gamma32 0 * M32 * G_dwell32) * kron16x2 PF16 matI2) := by
      calc kron16x2 PF16 matI2 * (gamma32 0 * M32 * G_dwell32)
          = (kron16x2 PF16 matI2 * gamma32 0) * M32 * G_dwell32 := by simp only [Matrix.mul_assoc]
        _ = -(gamma32 0 * (kron16x2 PF16 matI2 * M32) * G_dwell32) := by
              rw [hPF32_g0]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(gamma32 0 * M32 * (kron16x2 PF16 matI2 * G_dwell32)) := by
              rw [hPF32_M]; simp only [Matrix.mul_assoc]
        _ = -(gamma32 0 * M32 * G_dwell32 * kron16x2 PF16 matI2) := by
              rw [hPF32_G]; simp only [Matrix.mul_assoc]
    have hQ1_sq : (gamma8 4 * gamma8 5) * (gamma8 4 * gamma8 5) = -1 := by
      calc (gamma8 4 * gamma8 5) * (gamma8 4 * gamma8 5)
          = gamma8 4 * (gamma8 5 * gamma8 4) * gamma8 5 := by simp only [Matrix.mul_assoc]
        _ = -((gamma8 4 * gamma8 4) * (gamma8 5 * gamma8 5)) := by
              rw [gamma8_ac (by decide : (5 : Fin 8) ≠ 4)]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = -1 := by rw [gamma8_sq 4, gamma8_sq 5, Matrix.mul_one]
    have hQ1_Q2 : (gamma8 4 * gamma8 5) * (gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5 * gamma8 6) =
        (gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5 * gamma8 6) * (gamma8 4 * gamma8 5) := by
      let w7 := gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5 * gamma8 6
      have c4 : gamma8 4 * w7 = w7 * gamma8 4 := (hw7.2.2.1 ⟨4, by decide⟩).symm
      have c5 : gamma8 5 * w7 = w7 * gamma8 5 := (hw7.2.2.1 ⟨5, by decide⟩).symm
      change (gamma8 4 * gamma8 5) * w7 = w7 * (gamma8 4 * gamma8 5)
      calc (gamma8 4 * gamma8 5) * w7
          = gamma8 4 * (gamma8 5 * w7) := Matrix.mul_assoc _ _ _
        _ = (gamma8 4 * w7) * gamma8 5 := by
              rw [c5]; exact (Matrix.mul_assoc (gamma8 4) w7 (gamma8 5)).symm
        _ = w7 * (gamma8 4 * gamma8 5) := by
              rw [c4]; exact Matrix.mul_assoc w7 (gamma8 4) (gamma8 5)
    have hQ1_C3 : (gamma8 4 * gamma8 5) * (gamma8 0 * M16 * G_dwell16) =
        (gamma8 0 * M16 * G_dwell16) * (gamma8 4 * gamma8 5) := by
      have hcomm1 : ∀ a : Fin 4, (gamma8 4 * gamma8 5) * gamma8 ⟨a.val, by omega⟩ =
          gamma8 ⟨a.val, by omega⟩ * (gamma8 4 * gamma8 5) := fun a => by
        have h4a : gamma8 4 * gamma8 ⟨a.val, by omega⟩ = -(gamma8 ⟨a.val, by omega⟩ * gamma8 4) :=
          gamma8_ac (by fin_cases a <;> decide)
        have h5a : gamma8 5 * gamma8 ⟨a.val, by omega⟩ = -(gamma8 ⟨a.val, by omega⟩ * gamma8 5) :=
          gamma8_ac (by fin_cases a <;> decide)
        calc (gamma8 4 * gamma8 5) * gamma8 ⟨a.val, by omega⟩
            = gamma8 4 * (gamma8 5 * gamma8 ⟨a.val, by omega⟩) := Matrix.mul_assoc _ _ _
          _ = -(gamma8 4 * gamma8 ⟨a.val, by omega⟩ * gamma8 5) := by rw [h5a]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
          _ = gamma8 ⟨a.val, by omega⟩ * (gamma8 4 * gamma8 5) := by rw [h4a]; simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      have h0c : (gamma8 4 * gamma8 5) * gamma8 0 = gamma8 0 * (gamma8 4 * gamma8 5) := hcomm1 ⟨0, by decide⟩
      have h3c : (gamma8 4 * gamma8 5) * gamma8 3 = gamma8 3 * (gamma8 4 * gamma8 5) := hcomm1 ⟨3, by decide⟩
      have hgdw : (gamma8 4 * gamma8 5) * G_dwell16 = G_dwell16 * (gamma8 4 * gamma8 5) := by
        have h65 : gamma8 6 * gamma8 5 = -(gamma8 5 * gamma8 6) := gamma8_ac (by decide)
        have h64 : gamma8 6 * gamma8 4 = -(gamma8 4 * gamma8 6) := gamma8_ac (by decide)
        have h45_6 : (gamma8 4 * gamma8 5) * gamma8 6 = gamma8 6 * (gamma8 4 * gamma8 5) := by
          calc (gamma8 4 * gamma8 5) * gamma8 6
              = gamma8 4 * (gamma8 5 * gamma8 6) := Matrix.mul_assoc _ _ _
            _ = -(gamma8 4 * gamma8 6 * gamma8 5) := by
                  rw [eq_neg_of_neg h65]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
            _ = gamma8 6 * (gamma8 4 * gamma8 5) := by
                  rw [eq_neg_of_neg h64]; simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        dsimp [G_dwell16]
        calc (gamma8 4 * gamma8 5) * (gamma8 4 * gamma8 5 * gamma8 6)
            = (gamma8 4 * gamma8 5) * ((gamma8 4 * gamma8 5) * gamma8 6) := by simp only [Matrix.mul_assoc]
          _ = (gamma8 4 * gamma8 5) * (gamma8 6 * (gamma8 4 * gamma8 5)) := by rw [h45_6]
          _ = gamma8 4 * gamma8 5 * gamma8 6 * (gamma8 4 * gamma8 5) := by simp only [Matrix.mul_assoc]
      calc (gamma8 4 * gamma8 5) * (gamma8 0 * M16 * G_dwell16)
          = ((gamma8 4 * gamma8 5) * gamma8 0) * M16 * G_dwell16 := by simp only [Matrix.mul_assoc]
        _ = gamma8 0 * ((gamma8 4 * gamma8 5) * M16) * G_dwell16 := by rw [h0c]; simp only [Matrix.mul_assoc]
        _ = gamma8 0 * M16 * ((gamma8 4 * gamma8 5) * G_dwell16) := by
              dsimp [M16]; rw [h3c]; simp only [Matrix.mul_assoc]
        _ = gamma8 0 * M16 * G_dwell16 * (gamma8 4 * gamma8 5) := by rw [hgdw]; simp only [Matrix.mul_assoc]
    have hQ2_C3 : (gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5 * gamma8 6) *
          (gamma8 0 * M16 * G_dwell16) =
        (gamma8 0 * M16 * G_dwell16) *
          (gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5 * gamma8 6) := by
      let w7 := gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5 * gamma8 6
      have c0 : w7 * gamma8 0 = gamma8 0 * w7 := hw7.2.2.1 ⟨0, by decide⟩
      have c3 : w7 * gamma8 3 = gamma8 3 * w7 := hw7.2.2.1 ⟨3, by decide⟩
      have c4 : w7 * gamma8 4 = gamma8 4 * w7 := hw7.2.2.1 ⟨4, by decide⟩
      have c5 : w7 * gamma8 5 = gamma8 5 * w7 := hw7.2.2.1 ⟨5, by decide⟩
      have c6 : w7 * gamma8 6 = gamma8 6 * w7 := hw7.2.2.1 ⟨6, by decide⟩
      change w7 * (gamma8 0 * M16 * G_dwell16) = (gamma8 0 * M16 * G_dwell16) * w7
      dsimp only [M16, G_dwell16]
      calc w7 * (gamma8 0 * gamma8 3 * (gamma8 4 * gamma8 5 * gamma8 6))
          = (w7 * gamma8 0) * gamma8 3 * gamma8 4 * gamma8 5 * gamma8 6 := by simp only [Matrix.mul_assoc]
        _ = gamma8 0 * (w7 * gamma8 3) * gamma8 4 * gamma8 5 * gamma8 6 := by rw [c0]; simp only [Matrix.mul_assoc]
        _ = gamma8 0 * gamma8 3 * (w7 * gamma8 4) * gamma8 5 * gamma8 6 := by rw [c3]; simp only [Matrix.mul_assoc]
        _ = gamma8 0 * gamma8 3 * gamma8 4 * (w7 * gamma8 5) * gamma8 6 := by rw [c4]; simp only [Matrix.mul_assoc]
        _ = gamma8 0 * gamma8 3 * gamma8 4 * gamma8 5 * (w7 * gamma8 6) := by rw [c5]; simp only [Matrix.mul_assoc]
        _ = gamma8 0 * gamma8 3 * (gamma8 4 * gamma8 5 * gamma8 6) * w7 := by rw [c6]; simp only [Matrix.mul_assoc]
    exact ⟨hc3_16, hc3_real, hc3_32, hPF_all 0, hPF16_C3, hPF32_g0, hPF32_C3,
      hQ1_sq, hw7.2.1, hQ1_Q2, hQ1_C3, hQ2_C3⟩
  · intro c0 μ U cth hpos hsin
    refine ⟨?_, ?_⟩
    · intro cE2 d2E dEdU
      have hcE2_sq : cE2 ^ 2 = 1 - cth ^ 2 * Real.sin μ ^ 2 := Real.sq_sqrt hpos.le
      have hcE2_ne : cE2 ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      dsimp only [d2E, dEdU]
      calc -(2 * cth * Real.cos μ ^ 2 / (Real.sin μ * cE2)) * (-2 * c0 * Real.sin μ / cE2)
          = 4 * cth * c0 * Real.cos μ ^ 2 / (cE2 ^ 2) := by
              field_simp [hsin, hcE2_ne]; ring
        _ = 4 * cth * c0 * Real.cos μ ^ 2 / (1 - cth ^ 2 * Real.sin μ ^ 2) := by rw [hcE2_sq]
    · intro hU0 hU1 hcth_lt hsin2
      have hden_pos : 0 < 1 - cth ^ 2 * Real.sin μ ^ 2 := hpos
      rw [div_lt_one hden_pos]
      have hsc : Real.cos μ ^ 2 = 1 - Real.sin μ ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq μ]
      rw [hsc]
      have hmul_le : (1 - U) * (1 - Real.sin μ ^ 2) ≤ 1 - Real.sin μ ^ 2 :=
        mul_le_of_le_one_left (by rw [← hsc]; exact sq_nonneg _) (by linarith)
      have hstrict : 1 - Real.sin μ ^ 2 < 1 - cth ^ 2 * Real.sin μ ^ 2 := by nlinarith
      linarith
  · intro d c r κ hd hr
    have hr_ne : r ≠ 0 := hr.ne'
    have hrd_ne : r ^ d ≠ 0 := pow_ne_zero d hr_ne
    have hr3_ne : r ^ 3 ≠ 0 := pow_ne_zero 3 hr_ne
    have hr8_ne : r ^ 8 ≠ 0 := pow_ne_zero 8 hr_ne
    have hd2 : (d : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    refine ⟨?_, ?_, ?_⟩
    · intro lLong lTr
      refine ⟨?_, ?_⟩
      · dsimp only [lLong, lTr]; field_simp [hrd_ne]; ring
      · intro hc
        dsimp only [lLong, lTr]
        have hnum : ((d : ℝ) - 2) * c ≠ 0 := mul_ne_zero hd2 hc
        field_simp [hrd_ne, hnum]
    · intro lLong3 lTr3 lLong8 lTr8 hc
      dsimp only [lLong3, lTr3, lLong8, lTr8]
      refine ⟨?_, ?_⟩
      · field_simp [hr3_ne, hc]
      · field_simp [hr8_ne, hc]; norm_num
    · have hid := hasDerivAt_id r
      have hd1 : HasDerivAt (fun s : ℝ => (κ / 2) * s ^ 2) (κ * r) r := by
        have h := (hid.fun_pow 2).const_mul (κ / 2)
        refine h.congr_deriv ?_
        simp only [id]; norm_num; ring
      have hd2' : HasDerivAt (fun s : ℝ => κ * s) κ r := by
        simpa using hid.const_mul κ
      refine ⟨hd1, hd2', ?_, fun hk => div_self hk, by ring⟩
      field_simp [hr_ne]

/-- **Headline Theorem 13 (`CRY-400`, Trial #13, `shape, not a result`):**
1. Canonical `32D E_{10}` `2`-channel dwell tuple `(M32c, Gs32c, Gm32c, P32c)` inside `<T32_0..9>`
   (`P32c = Z32`, `[Gs, M] = 0`, `{Gm, M} = 0`, `[Gs, Gm] = 0`, `[P, M] = 0`, `{P, Gs} = {P, Gm} = 0`),
   verified via `32`-entry `SP32`.
2. Explicit `d = 7` `2`-channel spatial Clifford algebra witness in `Matrix (Fin 32) (Fin 32) ℝ`
   via `kron16x2` (`gamma8 0..6`, `M_7 = γ_7 ⊗ I_2`, `Gs_7 = γ_7 ⊗ J_2`, `Gm_7 = ω_7 ⊗ σ_z`, `P_7 = I_{16} ⊗ σ_x`).
3. **Universal `d = 8` impossibility theorem in `M_{32}(ℝ)`**: no `8` pairwise anticommuting symmetric
   involutions `K_0..K_7` together with `(M, Gs, Gm, P)` can exist in `Matrix (Fin 32) (Fin 32) ℝ`
   (proved by `2,048 ≤ 1,024` trace orthogonality).
4. Continuous `r_split = θ_s / θ_m` non-forcing by `E_{10}` (`∀ θ_s θ_m : ℝ` form an unconstrained
   commuting 2-parameter family), and even-period FCC parity constraint (`2 ∣ (hx + hy + hz)`). -/
theorem CRY400_Trial13_32DE10_2ChannelD7_D8Rank12NoGo_And_RSplitNotForced :
    (let M32c := spToMat32 (word32_sp [0, 0, 0, 4, 6, 8])
     let Gs32c := spToMat32 (word32_sp [0, 0, 0, 3, 9])
     let Gm32c := spToMat32 (word32_sp [9])
     let P32c := spToMat32 (word32_sp [1, 4, 6, 8])
     P32c = Z32 ∧
     M32c * M32c = 1 ∧ Gs32c * Gs32c = -1 ∧ Gm32c * Gm32c = -1 ∧ P32c * P32c = 1 ∧
     Gs32c * M32c = M32c * Gs32c ∧ Gm32c * M32c = -(M32c * Gm32c) ∧ Gs32c * Gm32c = Gm32c * Gs32c ∧
     P32c * M32c = M32c * P32c ∧ P32c * Gs32c = -(Gs32c * P32c) ∧ P32c * Gm32c = -(Gm32c * P32c)) ∧
    (let w7 := gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5 * gamma8 6
     let K7 : Fin 7 → Matrix (Fin 32) (Fin 32) ℝ := fun a => (gamma32 ⟨a.val, by omega⟩).map Int.cast
     let M7 : Matrix (Fin 32) (Fin 32) ℝ := (kron16x2 (gamma8 7) matI2).map Int.cast
     let Gs7 : Matrix (Fin 32) (Fin 32) ℝ := (kron16x2 (gamma8 7) matJ2).map Int.cast
     let Gm7 : Matrix (Fin 32) (Fin 32) ℝ := (kron16x2 w7 matSZ).map Int.cast
     let P7 : Matrix (Fin 32) (Fin 32) ℝ := P32.map Int.cast
     (∀ a : Fin 7, K7 a * K7 a = 1) ∧
     (∀ a b : Fin 7, a ≠ b → K7 a * K7 b = -(K7 b * K7 a)) ∧
     M7 * M7 = 1 ∧ Gs7 * Gs7 = -1 ∧ Gm7 * Gm7 = -1 ∧ P7 * P7 = 1 ∧
     (∀ a : Fin 7, M7 * K7 a = -(K7 a * M7)) ∧ (∀ a : Fin 7, Gs7 * K7 a = -(K7 a * Gs7)) ∧
     (∀ a : Fin 7, Gm7 * K7 a = K7 a * Gm7) ∧ (∀ a : Fin 7, P7 * K7 a = K7 a * P7) ∧
     Gs7 * M7 = M7 * Gs7 ∧ Gm7 * M7 = -(M7 * Gm7) ∧ Gs7 * Gm7 = Gm7 * Gs7 ∧
     P7 * M7 = M7 * P7 ∧ P7 * Gs7 = -(Gs7 * P7) ∧ P7 * Gm7 = -(Gm7 * P7)) ∧
    (¬ ∃ (K : Fin 8 → Matrix (Fin 32) (Fin 32) ℝ) (M Gs Gm P : Matrix (Fin 32) (Fin 32) ℝ),
      (∀ a, K a * K a = 1) ∧ (∀ a b, a ≠ b → K a * K b = -(K b * K a)) ∧
      M * M = 1 ∧ Gs * Gs = -1 ∧ Gm * Gm = -1 ∧ P * P = 1 ∧
      (∀ a, M * K a = -(K a * M)) ∧ (∀ a, Gs * K a = -(K a * Gs)) ∧
      (∀ a, Gm * K a = K a * Gm) ∧ (∀ a, P * K a = K a * P) ∧
      Gs * M = M * Gs ∧ Gm * M = -(M * Gm) ∧ Gs * Gm = Gm * Gs ∧
      P * M = M * P ∧ P * Gs = -(Gs * P) ∧ P * Gm = -(Gm * P)) ∧
    (∀ (θs θm : ℝ) {n : ℕ} (Gs Gm : Matrix (Fin n) (Fin n) ℝ),
      Gs * Gs = -1 → Gm * Gm = -1 → Gs * Gm = Gm * Gs →
      let Ds : Matrix (Fin n) (Fin n) ℝ := Real.cos θs • 1 + Real.sin θs • Gs
      let Dm : Matrix (Fin n) (Fin n) ℝ := Real.cos θm • 1 + Real.sin θm • Gm
      Ds * Dm = Dm * Ds ∧
      Ds * (Real.cos θs • 1 - Real.sin θs • Gs) = 1 ∧
      Dm * (Real.cos θm • 1 - Real.sin θm • Gm) = 1) ∧
    (∀ (ix iy iz hx hy hz : ℤ), 2 ∣ (ix + iy + iz) →
      (2 ∣ ((ix + hx) + (iy + hy) + (iz + hz)) ↔ 2 ∣ (hx + hy + hz))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    have hP_eq : spToMat32 (word32_sp [1, 4, 6, 8]) = Z32 := by
      have hb : ((List.finRange 32).all fun r =>
          (word32_sp [1, 4, 6, 8]).perm r == r &&
          (word32_sp [1, 4, 6, 8]).sgn r == (if r.val % 2 = 0 then 1 else -1)) = true := by decide
      ext r c
      rw [List.all_eq_true] at hb
      have hr := hb r (List.mem_finRange r)
      simp only [Bool.and_eq_true, beq_iff_eq] at hr
      obtain ⟨hp, hs⟩ := hr
      simp only [spToMat32, Matrix.of_apply, hp, hs, Z32]
      by_cases hcr : r = c
      · subst hcr; simp
      · have hne : ¬ (c = r) := fun h => hcr h.symm
        simp [hcr, hne]
    have hM2 : spToMat32 (spComp32 (word32_sp [0, 0, 0, 4, 6, 8]) (word32_sp [0, 0, 0, 4, 6, 8])) =
        spToMat32 spId32 := spToMat32_eq_of_bool (by decide)
    have hGs2 : spToMat32 (spComp32 (word32_sp [0, 0, 0, 3, 9]) (word32_sp [0, 0, 0, 3, 9])) =
        -(spToMat32 spId32) := spToMat32_neg_of_bool (by decide)
    have hGm2 : spToMat32 (spComp32 (word32_sp [9]) (word32_sp [9])) =
        -(spToMat32 spId32) := spToMat32_neg_of_bool (by decide)
    have hP2 : spToMat32 (spComp32 (word32_sp [1, 4, 6, 8]) (word32_sp [1, 4, 6, 8])) =
        spToMat32 spId32 := spToMat32_eq_of_bool (by decide)
    have hGsM : spToMat32 (spComp32 (word32_sp [0, 0, 0, 3, 9]) (word32_sp [0, 0, 0, 4, 6, 8])) =
        spToMat32 (spComp32 (word32_sp [0, 0, 0, 4, 6, 8]) (word32_sp [0, 0, 0, 3, 9])) :=
      spToMat32_eq_of_bool (by decide)
    have hGmM : spToMat32 (spComp32 (word32_sp [9]) (word32_sp [0, 0, 0, 4, 6, 8])) =
        -(spToMat32 (spComp32 (word32_sp [0, 0, 0, 4, 6, 8]) (word32_sp [9]))) :=
      spToMat32_neg_of_bool (by decide)
    have hGsGm : spToMat32 (spComp32 (word32_sp [0, 0, 0, 3, 9]) (word32_sp [9])) =
        spToMat32 (spComp32 (word32_sp [9]) (word32_sp [0, 0, 0, 3, 9])) :=
      spToMat32_eq_of_bool (by decide)
    have hPM : spToMat32 (spComp32 (word32_sp [1, 4, 6, 8]) (word32_sp [0, 0, 0, 4, 6, 8])) =
        spToMat32 (spComp32 (word32_sp [0, 0, 0, 4, 6, 8]) (word32_sp [1, 4, 6, 8])) :=
      spToMat32_eq_of_bool (by decide)
    have hPGs : spToMat32 (spComp32 (word32_sp [1, 4, 6, 8]) (word32_sp [0, 0, 0, 3, 9])) =
        -(spToMat32 (spComp32 (word32_sp [0, 0, 0, 3, 9]) (word32_sp [1, 4, 6, 8]))) :=
      spToMat32_neg_of_bool (by decide)
    have hPGm : spToMat32 (spComp32 (word32_sp [1, 4, 6, 8]) (word32_sp [9])) =
        -(spToMat32 (spComp32 (word32_sp [9]) (word32_sp [1, 4, 6, 8]))) :=
      spToMat32_neg_of_bool (by decide)
    simp only [spToMat32_comp, spToMat32_id] at hM2 hGs2 hGm2 hP2 hGsM hGmM hGsGm hPM hPGs hPGm
    exact ⟨hP_eq, hM2, hGs2, hGm2, hP2, hGsM, hGmM, hGsGm, hPM, hPGs, hPGm⟩
  · dsimp only
    have hw7 := d7_omega7_props
    have h2_I2sq : matI2 * matI2 = 1 := by decide
    have h2_J2sq : matJ2 * matJ2 = -1 := by decide
    have h2_SZsq : matSZ * matSZ = 1 := by decide
    have h2_SXsq : matSX * matSX = 1 := by decide
    have h2_SZ_J2 : matSZ * matJ2 = -(matJ2 * matSZ) := by decide
    have h2_SX_J2 : matSX * matJ2 = -(matJ2 * matSX) := by decide
    have h2_SX_SZ : matSX * matSZ = -(matSZ * matSX) := by decide
    have lift_eq : ∀ (A B : Matrix (Fin 32) (Fin 32) ℤ), A = B →
        (A.map (Int.cast : ℤ → ℝ)) = B.map Int.cast := fun A B h => by rw [h]
    have lift_neg : ∀ (A B : Matrix (Fin 32) (Fin 32) ℤ), A = -B →
        (A.map (Int.cast : ℤ → ℝ)) = -(B.map Int.cast) := fun A B h => by
      rw [h]; ext i j; simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a; rw [← int_cast_mat_mul, gamma32_sq ⟨a.val, by omega⟩, int_cast_mat_one]
    · intro a b hab
      rw [← int_cast_mat_mul, gamma32_ac (fun h => hab (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)))]
      rw [← int_cast_mat_mul]; ext i j; simp
    · rw [← int_cast_mat_mul, kron16x2_mul, gamma8_sq 7, h2_I2sq, kron16x2_one, int_cast_mat_one]
    · rw [← int_cast_mat_mul, kron16x2_mul, gamma8_sq 7, h2_J2sq, kron16x2_neg_right,
        kron16x2_one, int_cast_mat_neg, int_cast_mat_one]
    · rw [← int_cast_mat_mul, kron16x2_mul, hw7.2.1, h2_SZsq, kron16x2_neg_left,
        kron16x2_one, int_cast_mat_neg, int_cast_mat_one]
    · rw [← int_cast_mat_mul, dwell32_E10_all8_spatial_algebra.2.2.2.2.2.2.2.1, int_cast_mat_one]
    · intro a
      rw [← int_cast_mat_mul, ← int_cast_mat_mul]
      apply lift_neg
      dsimp only [gamma32]
      have ha7 : (7 : Fin 8) ≠ ⟨a.val, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h
        have hlt := a.isLt
        simp at hv
        omega
      rw [kron16x2_mul, kron16x2_mul, gamma8_ac ha7, matI2_eq_one, Matrix.mul_one,
        kron16x2_neg_left]
    · intro a
      rw [← int_cast_mat_mul, ← int_cast_mat_mul]
      apply lift_neg
      dsimp only [gamma32]
      have ha7 : (7 : Fin 8) ≠ ⟨a.val, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h
        have hlt := a.isLt
        simp at hv
        omega
      rw [kron16x2_mul, kron16x2_mul, gamma8_ac ha7, matI2_eq_one, Matrix.mul_one,
        Matrix.one_mul, kron16x2_neg_left]
    · intro a
      rw [← int_cast_mat_mul, ← int_cast_mat_mul]
      apply lift_eq
      dsimp only [gamma32]
      rw [kron16x2_mul, kron16x2_mul, hw7.2.2.1 a, matI2_eq_one, Matrix.mul_one, Matrix.one_mul]
    · intro a
      rw [← int_cast_mat_mul, ← int_cast_mat_mul]
      apply lift_eq
      exact dwell32_E10_all8_spatial_algebra.2.2.2.2.2.2.2.2.2.2.2.1 ⟨a.val, by omega⟩
    · rw [← int_cast_mat_mul, ← int_cast_mat_mul]
      apply lift_eq
      rw [kron16x2_mul, kron16x2_mul, matI2_eq_one, Matrix.mul_one, Matrix.one_mul]
    · rw [← int_cast_mat_mul, ← int_cast_mat_mul]
      apply lift_neg
      rw [kron16x2_mul, kron16x2_mul, hw7.2.2.2, matI2_eq_one, Matrix.mul_one, Matrix.one_mul, kron16x2_neg_left]
    · rw [← int_cast_mat_mul, ← int_cast_mat_mul]
      apply lift_eq
      rw [kron16x2_mul, kron16x2_mul, hw7.2.2.2, h2_SZ_J2, kron16x2_neg_left, kron16x2_neg_right, neg_neg]
    · rw [← int_cast_mat_mul, ← int_cast_mat_mul]
      apply lift_eq
      dsimp only [P32]
      rw [kron16x2_mul, kron16x2_mul]
      simp only [matI2_eq_one, Matrix.one_mul, Matrix.mul_one]
    · rw [← int_cast_mat_mul, ← int_cast_mat_mul]
      apply lift_neg
      dsimp only [P32]
      rw [kron16x2_mul, kron16x2_mul, Matrix.one_mul, Matrix.mul_one, h2_SX_J2, kron16x2_neg_right]
    · rw [← int_cast_mat_mul, ← int_cast_mat_mul]
      apply lift_neg
      dsimp only [P32]
      rw [kron16x2_mul, kron16x2_mul, Matrix.one_mul, Matrix.mul_one, h2_SX_SZ, kron16x2_neg_right]
  · intro ⟨K, M, Gs, Gm, P, hK2, hKac, hM2, hGs2, hGm2, hP2, hMK, hGsK, hGmK, hPK,
        hGsM, hGmM, hGsGm, hPM, hPGs, hPGm⟩
    exact d8_universal_cl8_two_channel_impossible K M Gs Gm P hK2 hKac hM2 hGs2 hGm2 hP2
      hMK hGsK hGmK hPK hGsM hGmM hGsGm hPM hPGs hPGm
  · intro θs θm n Gs Gm hGs2 hGm2 hc Ds Dm
    have hcs := Real.cos_sq_add_sin_sq θs
    have hcm := Real.cos_sq_add_sin_sq θm
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Ds, Dm]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hc]
      module
    · dsimp only [Ds]
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        one_mul, mul_one, hGs2, smul_neg]
      have hsc : Real.cos θs * Real.cos θs + Real.sin θs * Real.sin θs = 1 := by linear_combination hcs
      rw [show Real.sin θs * Real.cos θs = Real.cos θs * Real.sin θs from mul_comm _ _]
      conv_rhs => rw [← one_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ), ← hsc]
      module
    · dsimp only [Dm]
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        one_mul, mul_one, hGm2, smul_neg]
      have hsc : Real.cos θm * Real.cos θm + Real.sin θm * Real.sin θm = 1 := by linear_combination hcm
      rw [show Real.sin θm * Real.cos θm = Real.cos θm * Real.sin θm from mul_comm _ _]
      conv_rhs => rw [← one_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ), ← hsc]
      module
  · intro ix iy iz hx hy hz hpar
    omega

/-- **Headline Theorem 14 (`CRY-401`, Trial #17, `shape, not a result`):**
1. Exact `A_3^+ ↔ Sym^2(ℝ^3)` Voigt bijection (`det B = -16`), `6 × 6` Frobenius Gram `G_6`
   (`G_6.trace = 24`, minpoly `(G_6 - 8I)(G_6 - 4I)(G_6 - 2I) = 0`, `G_6.det = 2048`), exact
   `I_3`, `h_+`, `h_×` bond weights (`1/4` isotropic; `(0,0,1/2,1/2,-1/2,-1/2)` and `(1/2,-1/2,0,0,0,0)`
   traceless and `z`-transverse), and `2` spatial TT modes in `3D`.
2. `8D Q(E_8)` `120 → 36` Frobenius frame (`T36_int.det = 60 * 12^35`,
   quartic `4`-design `18 q8R^2`, `27` spatial TT modes in `8D`) **AND** exact degree-6 spherical
   **`7`-design** isotropy `(posRootsList8.map fun r => (pair8R v r) ^ 6).sum = 15 * (q8R v) ^ 3`
   for all `v : Fin 8 → ℝ`.
3. Exact `(S1)` tensor spin-2 TT dispersion `c_TT^2 = 2 (1 - k) / 3` (`HasDerivAt` second derivative
   at `q = 0`), and exact arithmetic shear ratio `(1 + 1/16) / (1 - 1/16) = 17/15`. -/
theorem CRY401_Trial17_A3Sym2Det16_QE8_7Design_TTWaveSpeed_And_17Over15 :
    (M6_A3Pos.det = -16 ∧
      (let G6 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of (fun e f => (a3PosRoots e ⬝ᵥ a3PosRoots f) ^ 2)
       G6.trace = 24 ∧
       (G6 - (8 : ℤ) • 1) * (G6 - (4 : ℤ) • 1) * (G6 - (2 : ℤ) • 1) = 0 ∧
       G6.det = 2048) ∧
      (let wI : Fin 6 → ℚ := ![1/4, 1/4, 1/4, 1/4, 1/4, 1/4]
       let wP : Fin 6 → ℚ := ![0, 0, 1/2, 1/2, -1/2, -1/2]
       let wX : Fin 6 → ℚ := ![1/2, -1/2, 0, 0, 0, 0]
       (∑ e : Fin 6, wI e • ((Matrix.of fun i j : Fin 3 => (a3PosRoots e i * a3PosRoots e j : ℚ))) = 1) ∧
       (∑ e : Fin 6, wP e • ((Matrix.of fun i j : Fin 3 => (a3PosRoots e i * a3PosRoots e j : ℚ))) =
         ![![1, 0, 0], ![0, -1, 0], ![0, 0, 0]]) ∧
       (∑ e : Fin 6, wX e • ((Matrix.of fun i j : Fin 3 => (a3PosRoots e i * a3PosRoots e j : ℚ))) =
         ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]])) ∧
      (∀ k : Fin 3 → ℚ, k ≠ 0 → Module.finrank ℚ (LinearMap.ker (ttMap 3 k)) = 2)) ∧
    (posRootsList8.length = 120 ∧
      B_Frob120 * B_Frob120ᵀ = T36_mat ∧
      B_Frob120ᵀ * B_Frob120 = G120_mat ∧
      T36_int.det = 60 * 12 ^ 35 ∧
      (∀ v : Fin 8 → ℝ, (posRootsList8.map fun r => (pair8R v r) ^ 4).sum = 18 * (q8R v) ^ 2) ∧
      (∀ v : Fin 8 → ℝ, (posRootsList8.map fun r => (pair8R v r) ^ 6).sum = 15 * (q8R v) ^ 3) ∧
      (∀ k : Fin 8 → ℚ, k ≠ 0 → Module.finrank ℚ (LinearMap.ker (ttMap 8 k)) = 27)) ∧
    (∀ k : ℝ,
      let f : ℝ → ℝ := fun q => 1 - (k + (1 - k) * (1 / 3 + (2 / 3) * Real.cos q))
      let f' : ℝ → ℝ := fun q => (2 / 3) * (1 - k) * Real.sin q
      f 0 = 0 ∧ f' 0 = 0 ∧
      HasDerivAt f (f' 0) 0 ∧ HasDerivAt f' (2 * (1 - k) / 3) 0) ∧
    ((1 + (1 / 4 : ℚ) * (1 / 4)) / (1 - (1 / 4 : ℚ) * (1 / 4)) = 17 / 15) := by
  obtain ⟨h120, hBBt, hBtB, _, _, _, hTdet, _, _, _, _, h4des, h27tt⟩ :=
    Q_E8_120_To_36_Spherical_7Design_Frame
  refine ⟨⟨A3_pos_outer_product_Sym2_bijection_and_zero_quadrupole.1, a3_gram6_props, ?_, ?_⟩,
    ⟨h120, hBBt, hBtB, hTdet, h4des, posRoots120_hexic_isotropic, h27tt⟩, ?_, by norm_num⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.sum_apply, Matrix.of_apply, Fin.sum_univ_six,
          a3PosRoots, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          smul_eq_mul] <;> norm_num)
  · intro k hk
    have hdim := spatial_tt_dim_universal (d := 3) (by omega) (by norm_num : (2 : ℚ) ≠ 0) k hk
    have hcard3 : Fintype.card {p : Fin 3 × Fin 3 // p.1 < p.2} = 3 := by decide
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, hcard3] at hdim
    omega
  · intro k f f'
    have h := s1_tt_dispersion_second_deriv k
    exact ⟨h.1, h.2.1, h.2.2.1, by rw [← h.2.2.2.2]; exact h.2.2.2.1⟩

/-- **Master Synthesis Theorem (`CrystalWalksDwellStubAndWhy3DAlgebra_master`, `shape, not a result`):**
Bundles `30` headline conjuncts (`5` grouped tuples) across all `14` clean-crystal theorems
`CRY-380, 381, 382, 384, 387, 388, 390, 391, 393, 396, 397, 399, 400, 401` into one unified
verified clean-crystal record. -/
theorem CrystalWalksDwellStubAndWhy3DAlgebra_master :
    (M_F * M_F = 1 ∧ M_G9 * M_G9 = 1 ∧ M_G10 * M_G10 = 1 ∧
      M_Fᵀ * C10 * M_F = C10 ∧ M_G10ᵀ * C10 * M_G10 = C10 ∧
      (∀ r ∈ rootList (k := 8) P8, Int.natAbs (pair8 r Tday) ≤ 6 ∧ Int.natAbs (r 7) ≤ 2)) ∧
    ((weilWord wordUW9) ^ 30 = 1 ∧ UD10_R ^ 31 = 1 ∧ UD10_R.trace = 1 ∧
      MD10ᵀ * cartanCN 10 * MD10 = cartanCN 10 ∧
      Real.cos (Real.pi / 3) / Real.sin (Real.pi / 3) = 1 / Real.sqrt 3) ∧
    (twoUdiag 0 + twoUdiag 1 + twoUdiag 2 + twoUdiag 3 + twoUdiag 4 = 100 ∧
      twoUdiag 5 + twoUdiag 6 + twoUdiag 7 = 20 ∧
      twoUdiag 0 < twoUdiag 5 ∧
      (696729600 : ℕ) / 92160 = 7560 ∧
      bases35A3.length = 64 ∧ (bases35A3.filter fun b => hatT5Split b == (3, 0)).length = 1) ∧
    (G_dwell16 * G_dwell16 = -1 ∧ M16_real * M16_real = -1 ∧
      G_dwell32 * G_dwell32 = -1 ∧ (gamma8 0 * M16 * G_dwell16) ^ 2 = 1 ∧
      (gamma8 0 * M16_real * G_dwell16_real) ^ 2 = -1 ∧
      (∀ E ∈ Set.Ioo 0 (Real.pi / 2), 1 < Real.tan E / E) ∧
      (∀ Φ v0 : ℝ, 0 < Φ → Φ < 1 → 0 < v0 → 0 < 1 / ((1 - Φ) * v0) - 1 / v0) ∧
      ((∑ r : Fin 6, ((a3PosRoots r 0) ^ 2 - (a3PosRoots r 1) ^ 2)) = 0)) ∧
    ((¬ ∃ (K : Fin 8 → Matrix (Fin 32) (Fin 32) ℝ) (M Gs Gm P : Matrix (Fin 32) (Fin 32) ℝ),
        (∀ a, K a * K a = 1) ∧ (∀ a b, a ≠ b → K a * K b = -(K b * K a)) ∧
        M * M = 1 ∧ Gs * Gs = -1 ∧ Gm * Gm = -1 ∧ P * P = 1 ∧
        (∀ a, M * K a = -(K a * M)) ∧ (∀ a, Gs * K a = -(K a * Gs)) ∧
        (∀ a, Gm * K a = K a * Gm) ∧ (∀ a, P * K a = K a * P) ∧
        Gs * M = M * Gs ∧ Gm * M = -(M * Gm) ∧ Gs * Gm = Gm * Gs ∧
        P * M = M * P ∧ P * Gs = -(Gs * P) ∧ P * Gm = -(Gm * P)) ∧
      M6_A3Pos.det = -16 ∧ T36_int.det = 60 * 12 ^ 35 ∧
      (∀ v : Fin 8 → ℝ, (posRootsList8.map fun r => (pair8R v r) ^ 6).sum = 15 * (q8R v) ^ 3) ∧
      ((1 + (1 / 4 : ℚ) * (1 / 4)) / (1 - (1 / 4 : ℚ) * (1 / 4)) = 17 / 15)) := by
  have t380 := CRY380_Trial1_E9HalfSteps_LoopGaugeN30_SpeedOneFifth_And_CausalCone
  have t381 := CRY381_Trial2_E10HalfSteps_IndividualNrmInvariance_And_32DOrders
  have t382 := CRY382_Trial3_8DCausalBound_And_3DA3_4DA4DiracCones
  have t384 := CRY384_Trial4_E9ChiralReadingBit_SoleMixerU6_And_OrbitSpeedBound
  have t387 := CRY387_Trial7_BareD10RigidO91Isometry_ZeroTidal_And_DeWittLehmer.{0}
  have t388 := CRY388_Trial9_BareE10NoBackReaction_And_CotThetaCrossover
  have t390 := CRY390_Trial8_HalfLineSignGauge_GaplessE10_And_CLocDispersion.{0, 0, 0}
  have t391 := CRY391_Trial11_WeylIrreducibility_E6Perp3Plus1_EdgeAxes_And_UniqueD3.{0}
  have t393 := CRY393_Trial12_Dwell16D32D_HouseholderStub_And_MomentumTelescoping.{0, 0, 0}
  have t396 := CRY396_Trial15_NoCl31InCommE6_Z32Cl04Cl40_And_64A3Cl8Bases
  have t397 := CRY397_Trial14_PalindromicFreeze_NonlinearStub_And_ZeroTTInScalarStub.{0, 0, 0, 0}
  have t399 := CRY399_Trial18_ChargeBlindness_TanEOverE_WEP_And_TidalMinus2Minus7
  have t400 := CRY400_Trial13_32DE10_2ChannelD7_D8Rank12NoGo_And_RSplitNotForced
  have t401 := CRY401_Trial17_A3Sym2Det16_QE8_7Design_TTWaveSpeed_And_17Over15
  exact ⟨⟨t380.1.1, t380.1.2.1, t381.1.2.2.2.2.1, t381.1.1, t381.1.2.1, t382.1⟩,
    ⟨t384.2.2.2.1.1, t381.2.2.2.1.2.2.1, t384.2.2.2.1.2.2, t387.1.1, t388.2.2.1⟩,
    ⟨t391.2.1.2.2.1, t391.2.1.2.2.2.1, t391.2.1.2.2.2.2, t391.2.1.1,
      t396.2.1.1, t396.2.1.2.2.1⟩,
    ⟨t393.1.2.1, t393.1.2.2.2.2.2.1, t393.2.1.2.1,
      by rw [sq]; exact t399.1.1, by rw [sq]; exact t399.1.2.1, t399.2.2.1,
      fun Φ v0 h0 h1 hv => (t390.2.2 Φ v0 h0 h1 hv).2.2, t397.2.2.2.2.1⟩,
    ⟨t400.2.2.1, t401.1.1, t401.2.1.2.2.2.1, t401.2.1.2.2.2.2.2.1, t401.2.2.2⟩⟩

end Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra

#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CRY380_Trial1_E9HalfSteps_LoopGaugeN30_SpeedOneFifth_And_CausalCone
#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CRY381_Trial2_E10HalfSteps_IndividualNrmInvariance_And_32DOrders
#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CRY382_Trial3_8DCausalBound_And_3DA3_4DA4DiracCones
#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CRY384_Trial4_E9ChiralReadingBit_SoleMixerU6_And_OrbitSpeedBound
#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CRY387_Trial7_BareD10RigidO91Isometry_ZeroTidal_And_DeWittLehmer
#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CRY388_Trial9_BareE10NoBackReaction_And_CotThetaCrossover
#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CRY390_Trial8_HalfLineSignGauge_GaplessE10_And_CLocDispersion
#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CRY391_Trial11_WeylIrreducibility_E6Perp3Plus1_EdgeAxes_And_UniqueD3
#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CRY393_Trial12_Dwell16D32D_HouseholderStub_And_MomentumTelescoping
#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CRY396_Trial15_NoCl31InCommE6_Z32Cl04Cl40_And_64A3Cl8Bases
#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CRY397_Trial14_PalindromicFreeze_NonlinearStub_And_ZeroTTInScalarStub
#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CRY399_Trial18_ChargeBlindness_TanEOverE_WEP_And_TidalMinus2Minus7
#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CRY400_Trial13_32DE10_2ChannelD7_D8Rank12NoGo_And_RSplitNotForced
#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CRY401_Trial17_A3Sym2Det16_QE8_7Design_TTWaveSpeed_And_17Over15
#print axioms Physics.SpaceTime.CrystalWalksDwellStubAndWhy3DAlgebra.CrystalWalksDwellStubAndWhy3DAlgebra_master
