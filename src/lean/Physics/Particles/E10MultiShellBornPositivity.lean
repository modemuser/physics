import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.StandardModelBase
import Physics.Particles.E8DiscreteGleasonBornRule
import Physics.Gravity.E10KasnerBilliard

/-!
# `E_{10}` Multi-Shell Born Positivity, Canonical `ℂ^4` Lift `|⟨φ|ψ⟩|^2`, and `N`-Trial Frequency Concentration

**Records:** CRY-096, CRY-464
**Shows:**
- Exact `E_8` Covering Radius `R_cov = 1` & `E_{10}` Multi-Shell Real Roots Forcing `M >= 0` PSD (`§1`):**
- Formalizes `IsE8Lattice` in standard wire coordinates (`D_8` even integer coset union `S_+` shifted half-integer coset) and proves its exact equivalence with Bourbaki node coordinates `y = (1 / 2) • intToReal (nodeToTwoWire *ᵥ x)` (`q8 x = 2 * halfQ8 x`).
- Proves the exact covering radius theorem `R_cov(E_8) = 1`: every `y : Fin 8 -> R` lies within squared distance `<= 1` of an `E_8` lattice vector, and the deep hole `e_0` sits at squared distance `>= 1` from every `E_8` vector (`E8_covering_radius_eq_one`).
- Constructs the explicit `E_{10}` lift `e10Lift x := embed10 x + (halfQ8 x) • deltaV + Pi.single 9 1` and proves constructively by nested Weyl-descent induction that EVERY `x : Fin 8 -> Z` lifts to a genuine `E_{10}` real root (`IsRoot (cartanE 10) (e10Lift x)`, `nrmE 10 (e10Lift x) = 2`, `xpart (e10Lift x) = x`,.
- Proves `E10_multishell_forces_PSD`: any matrix `M` nonnegative on all `E_{10}` real-root wire projections `e10WireProj r` is universally positive semidefinite on ALL of `R^8` (`0 <= u . (M *v u)`), satisfies `M.PosSemidef` when symmetric, and when `Tr(M) = 1` satisfies `0 <= u . (M *v u) <= u .
**Does not show:**
- Single-click outcome actualization across branches (`CRY-181`, *"how one definite bit is selected in a single trial"*) is NOT derived from Born weights and remains honestly open.
- Zero comparisons with measured physical constants appear anywhere in this file.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.E10MultiShellBornPositivity

open Matrix BigOperators Filter Topology
open scoped ComplexOrder
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.Billiard.Ten
open Physics.Billiard.WebMotion
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.Core
open Physics.Particles.StandardModelBase
open Physics.Particles.E8DiscreteGleasonBornRule

/-! ## §1 `E_8` Covering Radius `R_cov = 1`, `E_{10}` Real-Root Lift, and Exact `M >= 0` PSD -/

/-! ### §1.1 `E_8` Lattice in Wire Coordinates vs Bourbaki Node Coordinates -/

/-- The `E_8` root lattice in orthonormal wire coordinates `ℝ^8` (`D_8 ∪ (D_8 + (1/2,...,1/2))`):
either all coordinates are integers with even sum, or all coordinates are half-integers
`z_i + 1/2` with `∑ z_i` even. -/
def IsE8Lattice (y : Fin 8 → ℝ) : Prop :=
  (∃ z : Fin 8 → ℤ, (∀ i : Fin 8, y i = (z i : ℝ)) ∧ (∑ i : Fin 8, z i) % 2 = 0) ∨
  (∃ z : Fin 8 → ℤ, (∀ i : Fin 8, y i = (z i : ℝ) + 1 / 2) ∧ (∑ i : Fin 8, z i) % 2 = 0)

/-- Doubled wire characterization of `2 • E_8 ⊆ ℤ^8`: all entries share the same parity
and the coordinate sum is divisible by `4`. -/
def IsDoubledE8Wire (w : Fin 8 → ℤ) : Prop :=
  ((∀ i : Fin 8, w i % 2 = 0) ∨ (∀ i : Fin 8, w i % 2 = 1)) ∧ (∑ i : Fin 8, w i) % 4 = 0

private lemma twoWireToNode_div4 (w : Fin 8 → ℤ) (hw : IsDoubledE8Wire w) :
    ∀ i : Fin 8, (twoWireToNode *ᵥ w) i % 4 = 0 := by
  rcases hw with ⟨hpar, hsum⟩
  rw [Fin.sum_univ_eight] at hsum
  intro i
  rcases hpar with heven | hodd
  · have h0 := heven 0; have h1 := heven 1; have h2 := heven 2; have h3 := heven 3
    have h4 := heven 4; have h5 := heven 5; have h6 := heven 6; have h7 := heven 7
    fin_cases i <;>
      simp [twoWireToNode, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;>
      omega
  · have h0 := hodd 0; have h1 := hodd 1; have h2 := hodd 2; have h3 := hodd 3
    have h4 := hodd 4; have h5 := hodd 5; have h6 := hodd 6; have h7 := hodd 7
    fin_cases i <;>
      simp [twoWireToNode, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;>
      omega

private lemma nodeToTwoWire_props (x : Fin 8 → ℤ) :
    (∀ i : Fin 8, (nodeToTwoWire *ᵥ x) i % 2 = x 0 % 2) ∧
    (∑ i : Fin 8, (nodeToTwoWire *ᵥ x) i = 4 * (x 1 - x 0)) := by
  constructor
  · intro i
    fin_cases i <;>
      simp [nodeToTwoWire, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  · simp [nodeToTwoWire, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    ring

private lemma nodeToTwoWire_isDoubledE8Wire (x : Fin 8 → ℤ) :
    IsDoubledE8Wire (nodeToTwoWire *ᵥ x) := by
  obtain ⟨hpar, hsum⟩ := nodeToTwoWire_props x
  refine ⟨?_, by rw [hsum]; omega⟩
  rcases Int.emod_two_eq_zero_or_one (x 0) with hx0 | hx1
  · left; intro i; rw [hpar i, hx0]
  · right; intro i; rw [hpar i, hx1]

/-- Exact bijection between the wire-coordinate `E_8` lattice `IsE8Lattice` and Bourbaki
node coordinates `(1 / 2) • intToReal (nodeToTwoWire *ᵥ x)`. -/
theorem isE8Lattice_iff_nodeToTwoWire (y : Fin 8 → ℝ) :
    IsE8Lattice y ↔ ∃ x : Fin 8 → ℤ, y = (1 / 2 : ℝ) • intToReal (nodeToTwoWire *ᵥ x) := by
  constructor
  · rintro (⟨z, hy, hsum⟩ | ⟨z, hy, hsum⟩)
    · let w : Fin 8 → ℤ := fun i => 2 * z i
      have hw : IsDoubledE8Wire w := by
        refine ⟨Or.inl (fun i => by dsimp [w]; omega), ?_⟩
        have hws : ∑ i : Fin 8, w i = 2 * ∑ i : Fin 8, z i := by
          dsimp [w]; rw [← Finset.mul_sum]
        rw [hws]
        omega
      have hdiv := twoWireToNode_div4 w hw
      let x : Fin 8 → ℤ := fun i => (twoWireToNode *ᵥ w) i / 4
      have hx4 : (4 : ℤ) • x = twoWireToNode *ᵥ w := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, x]; have hi := hdiv i; omega
      have hnx : (4 : ℤ) • (nodeToTwoWire *ᵥ x) = (4 : ℤ) • w := by
        calc (4 : ℤ) • (nodeToTwoWire *ᵥ x)
            = nodeToTwoWire *ᵥ ((4 : ℤ) • x) := (Matrix.mulVec_smul nodeToTwoWire 4 x).symm
          _ = nodeToTwoWire *ᵥ (twoWireToNode *ᵥ w) := by rw [hx4]
          _ = (nodeToTwoWire * twoWireToNode) *ᵥ w := Matrix.mulVec_mulVec _ _ _
          _ = ((4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) *ᵥ w := by rw [nodeToTwoWire_mul_twoWireToNode]
          _ = (4 : ℤ) • w := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      have hnw : nodeToTwoWire *ᵥ x = w := by
        ext i
        have hi := congrFun hnx i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        omega
      refine ⟨x, ?_⟩
      ext i
      rw [hnw, hy i]
      simp [intToReal, w]
    · let w : Fin 8 → ℤ := fun i => 2 * z i + 1
      have hw : IsDoubledE8Wire w := by
        refine ⟨Or.inr (fun i => by dsimp [w]; omega), ?_⟩
        have hws : ∑ i : Fin 8, w i = 2 * (∑ i : Fin 8, z i) + 8 := by
          dsimp [w]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
        rw [hws]
        omega
      have hdiv := twoWireToNode_div4 w hw
      let x : Fin 8 → ℤ := fun i => (twoWireToNode *ᵥ w) i / 4
      have hx4 : (4 : ℤ) • x = twoWireToNode *ᵥ w := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, x]; have hi := hdiv i; omega
      have hnx : (4 : ℤ) • (nodeToTwoWire *ᵥ x) = (4 : ℤ) • w := by
        calc (4 : ℤ) • (nodeToTwoWire *ᵥ x)
            = nodeToTwoWire *ᵥ ((4 : ℤ) • x) := (Matrix.mulVec_smul nodeToTwoWire 4 x).symm
          _ = nodeToTwoWire *ᵥ (twoWireToNode *ᵥ w) := by rw [hx4]
          _ = (nodeToTwoWire * twoWireToNode) *ᵥ w := Matrix.mulVec_mulVec _ _ _
          _ = ((4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) *ᵥ w := by rw [nodeToTwoWire_mul_twoWireToNode]
          _ = (4 : ℤ) • w := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      have hnw : nodeToTwoWire *ᵥ x = w := by
        ext i
        have hi := congrFun hnx i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        omega
      refine ⟨x, ?_⟩
      ext i
      rw [hnw, hy i]
      simp [intToReal, w]
      ring
  · rintro ⟨x, rfl⟩
    obtain ⟨hpar, hsum⟩ := nodeToTwoWire_isDoubledE8Wire x
    rcases hpar with heven | hodd
    · left
      refine ⟨fun i => (nodeToTwoWire *ᵥ x) i / 2, fun i => ?_, ?_⟩
      · have hi := heven i
        have h2 : ((nodeToTwoWire *ᵥ x) i : ℝ) = 2 * (((nodeToTwoWire *ᵥ x) i / 2 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : (nodeToTwoWire *ᵥ x) i = 2 * ((nodeToTwoWire *ᵥ x) i / 2))
        simp only [Pi.smul_apply, smul_eq_mul, intToReal]
        rw [h2]
        ring
      · have hs : 2 * ∑ i : Fin 8, (nodeToTwoWire *ᵥ x) i / 2 = ∑ i : Fin 8, (nodeToTwoWire *ᵥ x) i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi := heven i
          omega
        let S : ℤ := ∑ i : Fin 8, (nodeToTwoWire *ᵥ x) i / 2
        have hS4 : (2 * S) % 4 = 0 := by
          change (2 * ∑ i : Fin 8, (nodeToTwoWire *ᵥ x) i / 2) % 4 = 0
          rw [hs]
          exact hsum
        change S % 2 = 0
        omega
    · right
      refine ⟨fun i => ((nodeToTwoWire *ᵥ x) i - 1) / 2, fun i => ?_, ?_⟩
      · have hi := hodd i
        have h2 : ((nodeToTwoWire *ᵥ x) i : ℝ) =
            2 * ((((nodeToTwoWire *ᵥ x) i - 1) / 2 : ℤ) : ℝ) + 1 := by
          exact_mod_cast (by omega : (nodeToTwoWire *ᵥ x) i = 2 * (((nodeToTwoWire *ᵥ x) i - 1) / 2) + 1)
        simp only [Pi.smul_apply, smul_eq_mul, intToReal]
        rw [h2]
        ring
      · have hs : 2 * (∑ i : Fin 8, ((nodeToTwoWire *ᵥ x) i - 1) / 2) + 8 =
            ∑ i : Fin 8, (nodeToTwoWire *ᵥ x) i := by
          rw [Finset.mul_sum]
          have h8 : (8 : ℤ) = ∑ _i : Fin 8, (1 : ℤ) := by simp
          rw [h8, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi := hodd i
          omega
        let S : ℤ := ∑ i : Fin 8, ((nodeToTwoWire *ᵥ x) i - 1) / 2
        have hS4 : (2 * S + 8) % 4 = 0 := by
          change (2 * (∑ i : Fin 8, ((nodeToTwoWire *ᵥ x) i - 1) / 2) + 8) % 4 = 0
          rw [hs]
          exact hsum
        change S % 2 = 0
        omega

/-- `2 • ℤ^8` is a sublattice of `E_8`. -/
theorem two_int_mem_isE8Lattice (z : Fin 8 → ℤ) :
    IsE8Lattice (fun i => (2 : ℝ) * (z i : ℝ)) := by
  left
  refine ⟨fun i => 2 * z i, fun i => by push_cast; ring, ?_⟩
  rw [← Finset.mul_sum]
  omega

/-- Exact squared norm identity: `‖nodeToTwoWire *ᵥ x‖^2 = 4 * q8 x` over `ℤ`. -/
theorem wire_norm_eq_four_q8 (x : Fin 8 → ℤ) :
    (nodeToTwoWire *ᵥ x) ⬝ᵥ (nodeToTwoWire *ᵥ x) = 4 * q8 x := by
  calc (nodeToTwoWire *ᵥ x) ⬝ᵥ (nodeToTwoWire *ᵥ x)
      = (x ᵥ* nodeToTwoWireᵀ) ⬝ᵥ (nodeToTwoWire *ᵥ x) := by rw [Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (nodeToTwoWireᵀ *ᵥ (nodeToTwoWire *ᵥ x)) := by rw [← Matrix.dotProduct_mulVec]
    _ = x ⬝ᵥ ((nodeToTwoWireᵀ * nodeToTwoWire) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ (((4 : ℤ) • E8lit) *ᵥ x) := by rw [nodeToTwoWire_isometry]
    _ = 4 * q8 x := by simp only [q8, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Exact squared norm in standard wire scale: `‖(1/2) • nodeToTwoWire x‖^2 = q8 x`. -/
theorem wire_real_norm_eq_q8 (x : Fin 8 → ℤ) :
    ((1 / 2 : ℝ) • intToReal (nodeToTwoWire *ᵥ x)) ⬝ᵥ
      ((1 / 2 : ℝ) • intToReal (nodeToTwoWire *ᵥ x)) = (q8 x : ℝ) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hdot : intToReal (nodeToTwoWire *ᵥ x) ⬝ᵥ intToReal (nodeToTwoWire *ᵥ x) =
      (((nodeToTwoWire *ᵥ x) ⬝ᵥ (nodeToTwoWire *ᵥ x) : ℤ) : ℝ) := by
    simp [intToReal, dotProduct, Int.cast_sum, Int.cast_mul]
  rw [hdot, wire_norm_eq_four_q8]
  push_cast
  ring

/-! ### §1.2 Exact `E_8` Covering Radius Theorem (`R_cov = 1`) & `S^7` Ray Density -/

private lemma covering_case_even {u : Fin 8 → ℝ}
    (h0 : ∀ i, 0 ≤ u i) (h12 : ∀ i, u i ≤ 1 / 2) (hsum : ∑ i : Fin 8, u i ≤ 2) :
    ∑ i : Fin 8, u i ^ 2 ≤ 1 := by
  have hterm : ∀ i : Fin 8, u i ^ 2 ≤ (1 / 2 : ℝ) * u i := fun i => by
    have hi0 := h0 i
    have hi1 := h12 i
    nlinarith
  have hle : ∑ i : Fin 8, u i ^ 2 ≤ ∑ i : Fin 8, (1 / 2 : ℝ) * u i :=
    Finset.sum_le_sum fun i _ => hterm i
  rw [← Finset.mul_sum] at hle
  linarith

private lemma covering_case_odd {u : Fin 8 → ℝ} {i₀ : Fin 8}
    (h0 : ∀ i, 0 ≤ u i) (hmax : ∀ i, u i ≤ u i₀) (hsum : ∑ i : Fin 8, u i ≤ 2) :
    (∑ i : Fin 8, u i ^ 2) + (1 - 2 * u i₀) ≤ 1 := by
  have hterm : ∀ i : Fin 8, u i ^ 2 ≤ u i₀ * u i := fun i => by
    have hi0 := h0 i
    have him := hmax i
    nlinarith
  have hle : ∑ i : Fin 8, u i ^ 2 ≤ ∑ i : Fin 8, u i₀ * u i :=
    Finset.sum_le_sum fun i _ => hterm i
  rw [← Finset.mul_sum] at hle
  have h0i : 0 ≤ u i₀ := h0 i₀
  have h2 : u i₀ * (∑ i : Fin 8, u i) ≤ u i₀ * 2 := mul_le_mul_of_nonneg_left hsum h0i
  linarith

/-- **Exact `E_8` Covering Radius Upper Bound (`R_cov(E_8) ≤ 1`):**
for EVERY `y : Fin 8 → ℝ`, there exists an `E_8` lattice vector `v` (`IsE8Lattice v`)
with squared Euclidean distance `∑ i, (y i - v i)^2 ≤ 1`. -/
theorem E8_covering_radius_le_one (y : Fin 8 → ℝ) :
    ∃ v : Fin 8 → ℝ, IsE8Lattice v ∧ ∑ i : Fin 8, (y i - v i) ^ 2 ≤ 1 := by
  let k : Fin 8 → ℤ := fun i => ⌊y i⌋
  let f : Fin 8 → ℝ := fun i => y i - (k i : ℝ)
  have hf0 : ∀ i, 0 ≤ f i := fun i => sub_nonneg.mpr (Int.floor_le (y i))
  have hf1 : ∀ i, f i < 1 := fun i => sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (y i))
  let a : Fin 8 → ℤ := fun i => if f i ≤ 1 / 2 then k i else k i + 1
  let d : Fin 8 → ℝ := fun i => if f i ≤ 1 / 2 then f i else 1 - f i
  let x : Fin 8 → ℝ := fun i => 1 / 2 - d i
  have hd0 : ∀ i, 0 ≤ d i := fun i => by
    dsimp [d]; split_ifs with h
    · exact hf0 i
    · linarith [hf1 i]
  have hd12 : ∀ i, d i ≤ 1 / 2 := fun i => by
    dsimp [d]; split_ifs with h
    · exact h
    · linarith
  have hx0 : ∀ i, 0 ≤ x i := fun i => by dsimp [x]; linarith [hd12 i]
  have hx12 : ∀ i, x i ≤ 1 / 2 := fun i => by dsimp [x]; linarith [hd0 i]
  have ha_dist : ∀ i, (y i - (a i : ℝ)) ^ 2 = d i ^ 2 := fun i => by
    dsimp [a, d, f]
    split_ifs with h
    · ring
    · push_cast; ring
  have hx_dist : ∀ i, (y i - ((k i : ℝ) + 1 / 2)) ^ 2 = x i ^ 2 := fun i => by
    dsimp [x, d, f]
    split_ifs with h
    · ring
    · ring
  have hdx_sum : (∑ i : Fin 8, d i) + (∑ i : Fin 8, x i) = 4 := by
    rw [← Finset.sum_add_distrib]
    have hconst : ∀ i : Fin 8, d i + x i = (1 / 2 : ℝ) := fun i => by dsimp [x]; ring
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rcases le_or_gt (∑ i : Fin 8, d i) 2 with hsum_d | hsum_d_gt
  · by_cases hpar : (∑ i : Fin 8, a i) % 2 = 0
    · refine ⟨fun i => (a i : ℝ), Or.inl ⟨a, fun _ => rfl, hpar⟩, ?_⟩
      simp_rw [ha_dist]
      exact covering_case_even hd0 hd12 hsum_d
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
      let a' : Fin 8 → ℤ := fun i =>
        if i = i₀ then (if f i₀ ≤ 1 / 2 then k i₀ + 1 else k i₀) else a i
      have ha'_sum : (∑ i : Fin 8, a' i) % 2 = 0 := by
        have hdiff : ∑ i : Fin 8, a' i = (∑ i : Fin 8, a i) + (a' i₀ - a i₀) := by
          rw [← Finset.add_sum_erase Finset.univ a' (Finset.mem_univ i₀),
            ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, a' i = ∑ i ∈ Finset.univ.erase i₀, a i :=
            Finset.sum_congr rfl fun i hi => by
              dsimp [a']; exact ite_eq_right (Finset.mem_erase.mp hi).1
          rw [hrest]
          ring
        have hstep : a' i₀ - a i₀ = 1 ∨ a' i₀ - a i₀ = -1 := by
          dsimp [a', a]
          rw [ite_eq_left rfl]
          split_ifs
          · left; ring
          · right; ring
        rw [hdiff]
        rcases hstep with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> omega
      have ha'_i0 : (y i₀ - (a' i₀ : ℝ)) ^ 2 = d i₀ ^ 2 + (1 - 2 * d i₀) := by
        dsimp [a', d, f]
        rw [ite_eq_left rfl]
        split_ifs with h
        · push_cast; ring
        · ring
      have ha'_sq : ∑ i : Fin 8, (y i - (a' i : ℝ)) ^ 2 = (∑ i : Fin 8, d i ^ 2) + (1 - 2 * d i₀) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase Finset.univ (fun i => d i ^ 2) (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, (y i - (a' i : ℝ)) ^ 2 =
            ∑ i ∈ Finset.univ.erase i₀, d i ^ 2 :=
          Finset.sum_congr rfl fun i hi => by
            have hne := (Finset.mem_erase.mp hi).1
            dsimp [a']
            rw [ite_eq_right hne, ha_dist]
        rw [hrest, ha'_i0]
        ring
      refine ⟨fun i => (a' i : ℝ), Or.inl ⟨a', fun _ => rfl, ha'_sum⟩, ?_⟩
      rw [ha'_sq]
      exact covering_case_odd hd0 (fun i => hi₀ i (Finset.mem_univ i)) hsum_d
  · have hsum_x : ∑ i : Fin 8, x i ≤ 2 := by linarith
    by_cases hpar : (∑ i : Fin 8, k i) % 2 = 0
    · refine ⟨fun i => (k i : ℝ) + 1 / 2, Or.inr ⟨k, fun _ => rfl, hpar⟩, ?_⟩
      simp_rw [hx_dist]
      exact covering_case_even hx0 hx12 hsum_x
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
      let b' : Fin 8 → ℤ := fun i =>
        if i = j₀ then (if f j₀ ≤ 1 / 2 then k j₀ - 1 else k j₀ + 1) else k i
      have hb'_sum : (∑ i : Fin 8, b' i) % 2 = 0 := by
        have hdiff : ∑ i : Fin 8, b' i = (∑ i : Fin 8, k i) + (b' j₀ - k j₀) := by
          rw [← Finset.add_sum_erase Finset.univ b' (Finset.mem_univ j₀),
            ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ j₀)]
          have hrest : ∑ i ∈ Finset.univ.erase j₀, b' i = ∑ i ∈ Finset.univ.erase j₀, k i :=
            Finset.sum_congr rfl fun i hi => by
              dsimp [b']; exact ite_eq_right (Finset.mem_erase.mp hi).1
          rw [hrest]
          ring
        have hstep : b' j₀ - k j₀ = -1 ∨ b' j₀ - k j₀ = 1 := by
          dsimp [b']
          rw [ite_eq_left rfl]
          split_ifs
          · left; ring
          · right; ring
        rw [hdiff]
        rcases hstep with hm1 | h1 <;> [rw [hm1]; rw [h1]] <;> omega
      have hb'_j0 : (y j₀ - ((b' j₀ : ℝ) + 1 / 2)) ^ 2 = x j₀ ^ 2 + (1 - 2 * x j₀) := by
        dsimp [b', x, d, f]
        rw [ite_eq_left rfl]
        split_ifs with h
        · push_cast; ring
        · push_cast; ring
      have hb'_sq : ∑ i : Fin 8, (y i - ((b' i : ℝ) + 1 / 2)) ^ 2 =
          (∑ i : Fin 8, x i ^ 2) + (1 - 2 * x j₀) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase Finset.univ (fun i => x i ^ 2) (Finset.mem_univ j₀)]
        have hrest : ∑ i ∈ Finset.univ.erase j₀, (y i - ((b' i : ℝ) + 1 / 2)) ^ 2 =
            ∑ i ∈ Finset.univ.erase j₀, x i ^ 2 :=
          Finset.sum_congr rfl fun i hi => by
            have hne := (Finset.mem_erase.mp hi).1
            dsimp [b']
            rw [ite_eq_right hne, hx_dist]
        rw [hrest, hb'_j0]
        ring
      refine ⟨fun i => (b' i : ℝ) + 1 / 2, Or.inr ⟨b', fun _ => rfl, hb'_sum⟩, ?_⟩
      rw [hb'_sq]
      exact covering_case_odd hx0 (fun i => hj₀ i (Finset.mem_univ i)) hsum_x

/-- **Tightness at Deep Hole `e_0` (`R_cov(E_8) ≥ 1`):**
every `E_8` lattice vector lies at squared Euclidean distance `≥ 1` from `e_0`. -/
theorem E8_covering_radius_tight :
    ∀ v : Fin 8 → ℝ, IsE8Lattice v →
      1 ≤ ∑ i : Fin 8, ((Pi.single 0 (1 : ℝ) : Fin 8 → ℝ) i - v i) ^ 2 := by
  intro v hv
  rcases hv with ⟨z, hvz, hsum⟩ | ⟨z, hvz, _⟩
  · let e : Fin 8 → ℤ := fun i => if i = 0 then 1 - z 0 else -z i
    have he_sum : ∑ i : Fin 8, e i = 1 - ∑ i : Fin 8, z i := by
      dsimp [e]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 8)),
        ← Finset.add_sum_erase Finset.univ z (Finset.mem_univ (0 : Fin 8))]
      have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin 8), (if i = 0 then 1 - z 0 else -z i) =
          - ∑ i ∈ Finset.univ.erase (0 : Fin 8), z i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_erase.mp hi).1]
      rw [hrest, ite_eq_left rfl]
      ring
    have he_ne0 : ∃ i₀ : Fin 8, e i₀ ≠ 0 := by
      by_contra h
      push Not at h
      have hz0 : ∑ i : Fin 8, e i = 0 := Finset.sum_eq_zero fun i _ => h i
      rw [he_sum] at hz0
      omega
    obtain ⟨i₀, hi₀⟩ := he_ne0
    have hi₀_sq : (1 : ℝ) ≤ (e i₀ : ℝ) ^ 2 := by
      have hz1 : (1 : ℤ) ≤ e i₀ ^ 2 := by
        rcases (by omega : 1 ≤ e i₀ ∨ e i₀ ≤ -1) with h | h <;> nlinarith
      exact_mod_cast hz1
    have hterm : ∀ i : Fin 8, ((Pi.single 0 (1 : ℝ) : Fin 8 → ℝ) i - v i) ^ 2 = (e i : ℝ) ^ 2 := by
      intro i
      rw [hvz i]
      dsimp [e]
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    simp_rw [hterm]
    exact hi₀_sq.trans (Finset.single_le_sum (fun i _ => sq_nonneg (e i : ℝ)) (Finset.mem_univ i₀))
  · have hterm : ∀ i : Fin 8, (1 / 4 : ℝ) ≤ ((Pi.single 0 (1 : ℝ) : Fin 8 → ℝ) i - v i) ^ 2 := by
      intro i
      rw [hvz i]
      let m : ℤ := (if i = 0 then 1 else 0) - z i
      have hm : (Pi.single 0 (1 : ℝ) : Fin 8 → ℝ) i - ((z i : ℝ) + 1 / 2) = (m : ℝ) - 1 / 2 := by
        dsimp [m]
        by_cases hi : i = 0
        · subst hi; simp; ring
        · simp [hi]; ring
      rw [hm]
      have hodd : (1 : ℤ) ≤ (2 * m - 1) ^ 2 := by
        rcases (by omega : 1 ≤ 2 * m - 1 ∨ 2 * m - 1 ≤ -1) with h | h <;> nlinarith
      have hoddR : (1 : ℝ) ≤ (2 * (m : ℝ) - 1) ^ 2 := by exact_mod_cast hodd
      nlinarith
    have hsum_le : ∑ _i : Fin 8, (1 / 4 : ℝ) ≤
        ∑ i : Fin 8, ((Pi.single 0 (1 : ℝ) : Fin 8 → ℝ) i - v i) ^ 2 :=
      Finset.sum_le_sum fun i _ => hterm i
    have h2 : ∑ _i : Fin 8, (1 / 4 : ℝ) = 2 := by simp; norm_num
    linarith

/-- **Exact `E_8` Covering Radius Theorem (`R_cov(E_8) = 1`):**
both `R_cov ≤ 1` everywhere and `R_cov ≥ 1` at the deep hole `e_0`. -/
theorem E8_covering_radius_eq_one :
    (∀ y : Fin 8 → ℝ, ∃ v : Fin 8 → ℝ, IsE8Lattice v ∧ ∑ i : Fin 8, (y i - v i) ^ 2 ≤ 1) ∧
    (∀ v : Fin 8 → ℝ, IsE8Lattice v →
      1 ≤ ∑ i : Fin 8, ((Pi.single 0 (1 : ℝ) : Fin 8 → ℝ) i - v i) ^ 2) :=
  ⟨E8_covering_radius_le_one, E8_covering_radius_tight⟩

/-! ### §1.3 Exact `E_{10}` Multi-Shell Real-Root Lift (`IsRoot (cartanE 10)` & `nrmE 10 = 2`) -/

/-- Exact integer half-norm of `q8` (`q8 x = 2 * halfQ8 x` for all `x : Fin 8 → ℤ`). -/
def halfQ8 (x : Fin 8 → ℤ) : ℤ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 -
    x 0 * x 2 - x 2 * x 3 - x 3 * x 1 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 6 * x 7

theorem q8_eq_two_halfQ8 (x : Fin 8 → ℤ) : q8 x = 2 * halfQ8 x := by
  simp [q8, halfQ8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  ring

/-- Canonical embedding `Fin 8 → ℤ` into the first `8` simple-root coordinates of `Fin 10 → ℤ`. -/
def embed10 (x : Fin 8 → ℤ) : Fin 10 → ℤ :=
  fun i => if hi : i.1 < 8 then x ⟨i.1, hi⟩ else 0

/-- Exact `E_{10}` level-`1` real-root lift of ANY `E_8` vector `x : Fin 8 → ℤ`:
`embed10 x + (halfQ8 x) • deltaV + Pi.single 9 1`.
Satisfies `xpart = x`, `level = 1`, `frame = halfQ8 x - 1`, `nrmE 10 = 2`, and `IsRoot (cartanE 10)`. -/
def e10Lift (x : Fin 8 → ℤ) : Fin 10 → ℤ :=
  embed10 x + (halfQ8 x) • deltaV + Pi.single 9 1

/-- Wire-coordinate `E_8` projection `(1 / 2) • intToReal (nodeToTwoWire *ᵥ xpart r)` of `r : Fin 10 → ℤ`. -/
noncomputable def e10WireProj (r : Fin 10 → ℤ) : Fin 8 → ℝ :=
  (1 / 2 : ℝ) • intToReal (nodeToTwoWire *ᵥ xpart r)

private lemma C10_eq_cartanE10 : Ten.C10 = cartanE 10 :=
  C10lit_eq_Ten.symm.trans C10lit_eq_cartanE10

private lemma nrm_eq_nrmE10 (r : Fin 10 → ℤ) : Ten.nrm r = nrmE 10 r := by
  simp [Ten.nrm, Ten.form, nrmE, pairE, C10_eq_cartanE10]

private lemma deltaV_lt8 : ∀ j : Fin 8, deltaV ⟨j.1, by omega⟩ = θ j := by decide

theorem e10Lift_coords (x : Fin 8 → ℤ) :
    xpart (e10Lift x) = x ∧
    Ten.level (e10Lift x) = 1 ∧
    Ten.frame (e10Lift x) = halfQ8 x - 1 ∧
    Ten.nrm (e10Lift x) = 2 ∧
    nrmE 10 (e10Lift x) = 2 := by
  have hemb8 : embed10 x 8 = 0 := by simp [embed10]
  have hemb9 : embed10 x 9 = 0 := by simp [embed10]
  have hd8 : deltaV 8 = 1 := by decide
  have hd9 : deltaV 9 = 0 := by decide
  have hx : xpart (e10Lift x) = x := by
    ext i
    rw [Ten.xpart_apply]
    have hemb_i : embed10 x (Fin.castLE (by norm_num) i) = x i := by
      dsimp [embed10]
      simp [i.isLt]
    have hd_i : deltaV (Fin.castLE (by norm_num) i) = θ i := by
      fin_cases i <;> decide
    have hne1 : (Fin.castLE (by norm_num : 8 ≤ 10) i : Fin 10) ≠ 9 := by
      simp [Fin.ext_iff]; omega
    have hne2 : (8 : Fin 10) ≠ 9 := by decide
    simp only [e10Lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      hemb_i, hemb8, hd_i, hd8, hne1, hne2, ite_false, add_zero, mul_one]
    ring
  have hl : Ten.level (e10Lift x) = 1 := by
    simp [Ten.level, e10Lift, hemb9, hd9]
  have hf : Ten.frame (e10Lift x) = halfQ8 x - 1 := by
    simp [Ten.frame, e10Lift, hemb8, hemb9, hd8, hd9]
  have hn : Ten.nrm (e10Lift x) = 2 := by
    rw [Ten.form_eq, hx, hl, hf, q8_eq_two_halfQ8]
    ring
  exact ⟨hx, hl, hf, hn, (nrm_eq_nrmE10 _).symm.trans hn⟩

private lemma E8lit_mulVec_theta : E8lit *ᵥ θ = Pi.single 7 1 := by decide

private lemma E8lit_symm : E8litᵀ = E8lit := by decide

private lemma theta_ge_two : ∀ i : Fin 8, 2 ≤ θ i := by decide

private def w620 : Fin 8 → ℤ := ![46, 68, 91, 135, 110, 84, 57, 29]

private lemma E8lit_mulVec_w620 : E8lit *ᵥ w620 = ![1, 1, 1, 1, 1, 1, 1, 1] := by decide

private lemma q8_w620 : q8 w620 = 620 := by decide

private lemma pair8_w620 (y : Fin 8 → ℤ) : pair8 y w620 = ∑ i : Fin 8, y i := by
  unfold pair8
  rw [E8lit_mulVec_w620]
  simp [dotProduct, Fin.sum_univ_eight]

private lemma sum_e8_sq_le_620_q8 (y : Fin 8 → ℤ) :
    (∑ i : Fin 8, y i) ^ 2 ≤ 620 * q8 y := by
  have hnn : 0 ≤ q8 ((620 : ℤ) • y - (∑ i : Fin 8, y i) • w620) := q8_nonneg _
  rw [q8_sub_smul, pair8_w620, q8_w620] at hnn
  linarith

private lemma C10_mulVec_e10Lift_low (x : Fin 8 → ℤ) (i : Fin 8) :
    (Ten.C10 *ᵥ e10Lift x) ⟨i.1, by omega⟩ = (E8lit *ᵥ x) i := by
  have hlin : Ten.C10 *ᵥ e10Lift x =
      Ten.C10 *ᵥ embed10 x + (halfQ8 x) • (Ten.C10 *ᵥ deltaV) + Ten.C10 *ᵥ (Pi.single 9 1) := by
    unfold e10Lift
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul]
  have h1 : (Ten.C10 *ᵥ deltaV) ⟨i.1, by omega⟩ = 0 := by
    rw [C10_delta]; simp [Pi.single_apply, Fin.ext_iff]; omega
  have h2 : (Ten.C10 *ᵥ (Pi.single 9 (1 : ℤ))) ⟨i.1, by omega⟩ = 0 := by
    have hrow := C10_tenth_row ⟨i.1, by omega⟩
    have hsym := C10_symm
    have he : (Ten.C10 *ᵥ (Pi.single 9 (1 : ℤ))) ⟨i.1, by omega⟩ = Ten.C10 ⟨i.1, by omega⟩ 9 := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [he]
    have h9 : Ten.C10 ⟨i.1, by omega⟩ 9 = Ten.C10 9 ⟨i.1, by omega⟩ :=
      congrFun (congrFun hsym 9) ⟨i.1, by omega⟩
    rw [h9, hrow]
    have hne8 : (⟨i.1, by omega⟩ : Fin 10) ≠ 8 := by simp [Fin.ext_iff]; omega
    have hne9 : (⟨i.1, by omega⟩ : Fin 10) ≠ 9 := by simp [Fin.ext_iff]; omega
    simp [hne8, hne9]
  have h0 : (Ten.C10 *ᵥ embed10 x) ⟨i.1, by omega⟩ = (E8lit *ᵥ x) i := by
    fin_cases i <;>
      simp [embed10, Ten.C10, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hval := congrFun hlin ⟨i.1, by omega⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, mul_zero, add_zero, h2] at hval
  rw [hval, h0]

private lemma e10Lift_mirror_low (i : Fin 8) (x : Fin 8 → ℤ) :
    mirror ⟨i.1, by omega⟩ (e10Lift x) = e10Lift (Physics.E8.Storeys.refl E8lit i x) := by
  have hq : q8 (Physics.E8.Storeys.refl E8lit i x) = q8 x :=
    Ten.refl_form E8lit E8lit_symm (by decide) i x x
  have hhq : halfQ8 (Physics.E8.Storeys.refl E8lit i x) = halfQ8 x := by
    have h1 := q8_eq_two_halfQ8 (Physics.E8.Storeys.refl E8lit i x)
    have h2 := q8_eq_two_halfQ8 x
    omega
  ext j
  rw [mirror, Physics.E8.Storeys.refl]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, C10_mulVec_e10Lift_low]
  simp only [e10Lift, hhq]
  simp only [Physics.E8.Storeys.refl]
  by_cases hj8 : j.1 < 8
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      embed10, hj8, dite_true]
    by_cases hij : ⟨j.1, hj8⟩ = i
    · have hij' : j = ⟨i.1, by omega⟩ := Fin.ext (by simp [← hij])
      simp [hij']
      ring
    · have hij' : j ≠ ⟨i.1, by omega⟩ := fun h => hij (Fin.ext (by simp [h]))
      simp [hij, hij']
  · have hne : j ≠ ⟨i.1, by omega⟩ := fun h => hj8 (by rw [h]; exact i.isLt)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      hne, ite_false, mul_zero, sub_zero, embed10, hj8, dite_false]

private lemma e10Lift_mirror_eight (x : Fin 8 → ℤ) :
    mirror 8 (e10Lift x) = e10Lift (x - (x 7 + 1) • θ) := by
  have hhq : halfQ8 (x - (x 7 + 1) • θ) = halfQ8 x + x 7 + 1 := by
    simp [halfQ8, θ]
    ring
  have hrow8 : (Ten.C10 *ᵥ e10Lift x) 8 = -(x 7 + 1) := by
    rw [row_eight]
    simp only [e10Lift, embed10, deltaV, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    norm_num
    ring
  ext j
  rw [mirror, Physics.E8.Storeys.refl, hrow8]
  simp only [e10Lift, hhq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj8 : j.1 < 8
  · have hemb1 : embed10 x j = x ⟨j.1, hj8⟩ := by simp [embed10, hj8]
    have hemb2 : embed10 (x - (x 7 + 1) • θ) j = x ⟨j.1, hj8⟩ - (x 7 + 1) * θ ⟨j.1, hj8⟩ := by
      simp [embed10, hj8]
    have hne8 : j ≠ 8 := fun h => by have := congrArg Fin.val h; omega
    have hdj : deltaV j = θ ⟨j.1, hj8⟩ := deltaV_lt8 ⟨j.1, hj8⟩
    rw [hemb1, hemb2, hdj, Pi.single_eq_of_ne hne8]
    ring
  · have h89 : j.1 = 8 ∨ j.1 = 9 := by omega
    have hemb1 : embed10 x j = 0 := by simp [embed10, hj8]
    have hemb2 : embed10 (x - (x 7 + 1) • θ) j = 0 := by simp [embed10, hj8]
    rw [hemb1, hemb2]
    rcases h89 with h8 | h9
    · have hj_eq : j = 8 := Fin.ext h8
      subst hj_eq
      have hd8 : deltaV 8 = 1 := by decide
      rw [hd8, Pi.single_eq_same]
      ring
    · have hj_eq : j = 9 := Fin.ext h9
      subst hj_eq
      have hd9 : deltaV 9 = 0 := by decide
      have h98 : (9 : Fin 10) ≠ 8 := by decide
      rw [hd9, Pi.single_eq_of_ne h98]
      ring

private lemma halfQ8_mirror_eight (x : Fin 8 → ℤ) :
    halfQ8 (x - (x 7 + 1) • θ) = halfQ8 x + x 7 + 1 := by
  simp [halfQ8, θ]
  ring

private lemma theta_dot_neg_E8lit (y : Fin 8 → ℤ) :
    θ ⬝ᵥ (-(E8lit *ᵥ y)) = -y 7 := by
  calc θ ⬝ᵥ (-(E8lit *ᵥ y))
      = -(θ ⬝ᵥ (E8lit *ᵥ y)) := dotProduct_neg _ _
    _ = -(y ⬝ᵥ (E8lit *ᵥ θ)) := by
        rw [dotProduct_mulVec, ← vecMul_transpose, E8lit_symm, dotProduct_comm]
    _ = -(y ⬝ᵥ (Pi.single 7 (1 : ℤ))) := by rw [E8lit_mulVec_theta]
    _ = -y 7 := by simp [dotProduct, Pi.single_apply]

private lemma neg_seven_le_neg_two_of_antidom (y : Fin 8 → ℤ) (hy : y ≠ 0)
    (hle : ∀ i : Fin 8, (E8lit *ᵥ y) i ≤ 0) : y 7 ≤ -2 := by
  have hqpos : 0 < q8 y := lt_of_le_of_ne (q8_nonneg y) (fun h => hy (q8_eq_zero h.symm))
  have hex : ∃ i₀ : Fin 8, (E8lit *ᵥ y) i₀ < 0 := by
    by_contra h
    push Not at h
    have hz : E8lit *ᵥ y = 0 := by
      ext i
      exact le_antisymm (hle i) (h i)
    have hq0 : q8 y = 0 := by simp [q8, hz]
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hge : 2 ≤ θ ⬝ᵥ (-(E8lit *ᵥ y)) := by
    unfold dotProduct
    have hterm : ∀ i : Fin 8, 0 ≤ θ i * (-(E8lit *ᵥ y) i) := fun i =>
      mul_nonneg (by linarith [theta_ge_two i]) (by linarith [hle i])
    have hi0_term : 2 ≤ θ i₀ * (-(E8lit *ᵥ y) i₀) := by
      have hth := theta_ge_two i₀
      nlinarith
    exact hi0_term.trans (Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ i₀))
  rw [theta_dot_neg_E8lit] at hge
  omega

private lemma e10Lift_isRoot_C10_aux :
    ∀ (m : ℕ) (H : ℕ) (x : Fin 8 → ℤ),
      halfQ8 x = (m : ℤ) →
      (∑ i : Fin 8, x i + 620 * q8 x + 1).toNat ≤ H →
      IsRoot Ten.C10 (e10Lift x) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ihm =>
      intro H
      induction H with
      | zero =>
          intro x _ hH
          have hbd := sum_e8_sq_le_620_q8 x
          have hq0 : 0 ≤ q8 x := q8_nonneg x
          have hge1 : 1 ≤ ∑ i : Fin 8, x i + 620 * q8 x + 1 := by nlinarith
          omega
      | succ H ihH =>
          intro x hxm hH
          by_cases hm0 : m = 0
          · subst hm0
            have hq0 : q8 x = 0 := by rw [q8_eq_two_halfQ8, hxm]; ring
            have hx0 : x = 0 := q8_eq_zero hq0
            subst hx0
            have h0 : e10Lift (0 : Fin 8 → ℤ) = Pi.single 9 1 := by
              ext j; simp [e10Lift, embed10, halfQ8, deltaV]
            rw [h0]
            exact IsRoot.simple 9
          · by_cases hpos : ∃ i : Fin 8, 0 < (E8lit *ᵥ x) i
            · obtain ⟨i, hi⟩ := hpos
              let x' := Physics.E8.Storeys.refl E8lit i x
              have hq' : q8 x' = q8 x :=
                Ten.refl_form E8lit E8lit_symm (by decide) i x x
              have hxm' : halfQ8 x' = (m : ℤ) := by
                have h1 := q8_eq_two_halfQ8 x'
                have h2 := q8_eq_two_halfQ8 x
                omega
              have hsum' : ∑ j : Fin 8, x' j = (∑ j : Fin 8, x j) - (E8lit *ᵥ x) i := by
                dsimp [x', Physics.E8.Storeys.refl]
                simp [Finset.sum_sub_distrib, Pi.single_apply]
              have hbd := sum_e8_sq_le_620_q8 x
              have hq0 : 0 ≤ q8 x := q8_nonneg x
              have hge1 : 1 ≤ ∑ j : Fin 8, x j + 620 * q8 x + 1 := by nlinarith
              have hbd' := sum_e8_sq_le_620_q8 x'
              have hq0' : 0 ≤ q8 x' := q8_nonneg x'
              have hge1' : 1 ≤ ∑ j : Fin 8, x' j + 620 * q8 x' + 1 := by nlinarith
              have hH' : (∑ j : Fin 8, x' j + 620 * q8 x' + 1).toNat ≤ H := by omega
              have hroot' : IsRoot Ten.C10 (e10Lift x') := ihH x' hxm' hH'
              have hmir : mirror ⟨i.1, by omega⟩ (e10Lift x') = e10Lift x := by
                rw [e10Lift_mirror_low]
                congr 1
                exact Ten.refl_refl E8lit (by decide) i x
              rw [← hmir]
              exact IsRoot.refl ⟨i.1, by omega⟩ hroot'
            · push Not at hpos
              have hxne : x ≠ 0 := by
                intro h0; subst h0
                simp [halfQ8] at hxm
                omega
              have hx7 : x 7 ≤ -2 := neg_seven_le_neg_two_of_antidom x hxne hpos
              let x'' := x - (x 7 + 1) • θ
              have hhq'' : halfQ8 x'' = halfQ8 x + x 7 + 1 := halfQ8_mirror_eight x
              have hq0'' : 0 ≤ q8 x'' := q8_nonneg x''
              have hhq_nn : 0 ≤ halfQ8 x'' := by rw [q8_eq_two_halfQ8] at hq0''; omega
              let m'' : ℕ := (halfQ8 x'').toNat
              have hm''_eq : (m'' : ℤ) = halfQ8 x'' := Int.toNat_of_nonneg hhq_nn
              have hm''_lt : m'' < m := by omega
              let H'' : ℕ := (∑ j : Fin 8, x'' j + 620 * q8 x'' + 1).toNat
              have hroot'' : IsRoot Ten.C10 (e10Lift x'') :=
                ihm m'' hm''_lt H'' x'' hm''_eq.symm le_rfl
              have hmir : mirror 8 (e10Lift x'') = e10Lift x := by
                have he8 : mirror 8 (e10Lift x) = e10Lift x'' := e10Lift_mirror_eight x
                rw [← he8, mirror_mirror]
              rw [← hmir]
              exact IsRoot.refl 8 hroot''

/-- **Universal Constructive `E_{10}` Real-Root Lift:**
for EVERY `E_8` vector `x : Fin 8 → ℤ`, `e10Lift x` lies in `IsRoot (cartanE 10)` (and `IsRoot Ten.C10`),
has `nrmE 10 (e10Lift x) = 2`, and projects to `xpart (e10Lift x) = x`. -/
theorem e10Lift_isRoot (x : Fin 8 → ℤ) :
    IsRoot (cartanE 10) (e10Lift x) ∧ IsRoot Ten.C10 (e10Lift x) ∧
    nrmE 10 (e10Lift x) = 2 ∧ xpart (e10Lift x) = x := by
  have hq0 : 0 ≤ q8 x := q8_nonneg x
  have hhq_nn : 0 ≤ halfQ8 x := by rw [q8_eq_two_halfQ8] at hq0; omega
  have hc10 : IsRoot Ten.C10 (e10Lift x) :=
    e10Lift_isRoot_C10_aux (halfQ8 x).toNat (∑ i : Fin 8, x i + 620 * q8 x + 1).toNat x
      (Int.toNat_of_nonneg hhq_nn).symm le_rfl
  have hce : IsRoot (cartanE 10) (e10Lift x) := by rwa [← C10_eq_cartanE10]
  have hc := e10Lift_coords x
  exact ⟨hce, hc10, hc.2.2.2.2, hc.1⟩

/-- Every nonzero `E_8` lattice vector `v` in wire coordinates is the `E_8` projection `e10WireProj r`
of a genuine `E_{10}` real root `r` with `q8 (xpart r) = 2 * halfQ8 (xpart r) ≥ 2`. -/
theorem isE8Lattice_eq_e10WireProj (v : Fin 8 → ℝ) (hv : IsE8Lattice v) :
    ∃ r : Fin 10 → ℤ, IsRoot (cartanE 10) r ∧ nrmE 10 r = 2 ∧ e10WireProj r = v ∧
      (v ≠ 0 → 1 ≤ halfQ8 (xpart r)) := by
  obtain ⟨x, rfl⟩ := (isE8Lattice_iff_nodeToTwoWire v).mp hv
  obtain ⟨hroot, _, hnrm, hxp⟩ := e10Lift_isRoot x
  refine ⟨e10Lift x, hroot, hnrm, ?_, ?_⟩
  · simp [e10WireProj, hxp]
  · intro hvne
    have hq0 : 0 ≤ q8 x := q8_nonneg x
    have hhq0 : 0 ≤ halfQ8 x := by rw [q8_eq_two_halfQ8] at hq0; omega
    have hqne : halfQ8 x ≠ 0 := by
      intro h0
      have hqzero : q8 x = 0 := by rw [q8_eq_two_halfQ8, h0]; ring
      have hx0 : x = 0 := q8_eq_zero hqzero
      apply hvne
      rw [hx0]
      ext k
      simp [intToReal]
    rw [hxp]
    omega

/-- Shell-1 link: every `E_8` root line `eLine L` aligns with `e10WireProj (e10Lift (posRoot120 L)) = √2 • eLine L`. -/
theorem e10WireProj_posRoot120 (L : Fin 120) :
    e10WireProj (e10Lift (posRoot120 L)) = Real.sqrt 2 • eLine L := by
  have hxp := (e10Lift_coords (posRoot120 L)).1
  rw [e10WireProj, hxp, ← wireRoot120_eq L]
  unfold eLine
  rw [smul_smul]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hs8]
  congr 1
  field_simp [hs2.ne']

/-! ### §1.4 Ray Density on `S^7`, Universal `E_{10}` PSD Theorem, Householder Bound, and Shell-2 Elimination -/

/-- **Ray Density of `E_{10}` Real-Root Projections on `S^7` (`R_cov = 1`):**
for every nonzero `u : Fin 8 → ℝ` and every `ε > 0`, there exist a scale `R > 0` and a
nonzero `E_{10}` real root `r` (`IsRoot (cartanE 10) r`, `nrmE 10 r = 2`, `1 ≤ halfQ8 (xpart r)`)
whose scaled wire projection `(1 / R) • e10WireProj r` lies within squared distance `< ε` of `u`. -/
theorem E8_lattice_ray_dense_on_sphere (u : Fin 8 → ℝ) (hu : u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℝ) (r : Fin 10 → ℤ),
      0 < R ∧ IsRoot (cartanE 10) r ∧ nrmE 10 r = 2 ∧ 1 ≤ halfQ8 (xpart r) ∧
      ∑ i : Fin 8, ((1 / R) * e10WireProj r i - u i) ^ 2 < ε := by
  have hu_pos : 0 < u ⬝ᵥ u := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
    have hsq : 0 < u i₀ ^ 2 := sq_pos_of_ne_zero hi₀
    have hle : u i₀ ^ 2 ≤ u ⬝ᵥ u := by
      have : u i₀ ^ 2 = u i₀ * u i₀ := sq _
      rw [this]
      exact Finset.single_le_sum (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ i₀)
    linarith
  obtain ⟨R, hR1, hR_eps, hR_u⟩ : ∃ R : ℝ, 1 ≤ R ∧ 1 / R ^ 2 < ε ∧ 1 < R ^ 2 * (u ⬝ᵥ u) := by
    let R := max 1 (max (Real.sqrt (2 / ε) + 1) (Real.sqrt (2 / (u ⬝ᵥ u)) + 1))
    have hR1 : 1 ≤ R := le_max_left _ _
    have hRa : Real.sqrt (2 / ε) < R :=
      lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hRb : Real.sqrt (2 / (u ⬝ᵥ u)) < R :=
      lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hRpos : 0 < R := by linarith
    have h2e : 2 / ε < R ^ 2 := by
      have hs0 : 0 ≤ Real.sqrt (2 / ε) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (2 / ε) ^ 2 = 2 / ε := Real.sq_sqrt (by positivity)
      nlinarith
    have h2u : 2 / (u ⬝ᵥ u) < R ^ 2 := by
      have hs0 : 0 ≤ Real.sqrt (2 / (u ⬝ᵥ u)) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (2 / (u ⬝ᵥ u)) ^ 2 = 2 / (u ⬝ᵥ u) := Real.sq_sqrt (by positivity)
      nlinarith
    have he1 : 1 / R ^ 2 < ε := by
      have h1 : 2 < R ^ 2 * ε := (div_lt_iff₀ hε).mp h2e
      have hR2 : 0 < R ^ 2 := sq_pos_of_pos hRpos
      rw [div_lt_iff₀ hR2]
      linarith [h1, show ε * R ^ 2 = R ^ 2 * ε by ring]
    have hu1 : 1 < R ^ 2 * (u ⬝ᵥ u) := by
      have h1 : 2 < R ^ 2 * (u ⬝ᵥ u) := (div_lt_iff₀ hu_pos).mp h2u
      linarith
    exact ⟨R, hR1, he1, hu1⟩
  have hRpos : 0 < R := by linarith
  obtain ⟨v, hv_lat, hv_dist⟩ := E8_covering_radius_le_one (R • u)
  have hv_ne0 : v ≠ 0 := by
    intro hv0; subst hv0
    have hRu : ∑ i : Fin 8, (R * u i - 0) ^ 2 = R ^ 2 * (u ⬝ᵥ u) := by
      simp only [sub_zero, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv_dist
    rw [hRu] at hv_dist
    linarith
  obtain ⟨r, hroot, hnrm, hproj, hshell⟩ := isE8Lattice_eq_e10WireProj v hv_lat
  refine ⟨R, r, hRpos, hroot, hnrm, hshell hv_ne0, ?_⟩
  rw [hproj]
  have hscale : ∑ i : Fin 8, ((1 / R) * v i - u i) ^ 2 =
      (1 / R ^ 2) * ∑ i : Fin 8, (R * u i - v i) ^ 2 := by
    have hterm : ∀ i : Fin 8, ((1 / R) * v i - u i) ^ 2 = (1 / R ^ 2) * (R * u i - v i) ^ 2 := by
      intro i; field_simp [hRpos.ne']; ring
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hscale]
  have hle : (1 / R ^ 2) * ∑ i : Fin 8, (R * u i - v i) ^ 2 ≤ (1 / R ^ 2) * 1 :=
    mul_le_mul_of_nonneg_left (by simpa [Pi.smul_apply, smul_eq_mul] using hv_dist) (by positivity)
  linarith

private lemma householder_trace_bound (M : Matrix (Fin 8) (Fin 8) ℝ)
    (hpsd : ∀ v : Fin 8 → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v)) (u : Fin 8 → ℝ) :
    u ⬝ᵥ (M *ᵥ u) ≤ Matrix.trace M * (u ⬝ᵥ u) := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  have hu_pos : 0 < u ⬝ᵥ u := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
    have hsq : 0 < u i₀ ^ 2 := sq_pos_of_ne_zero hi₀
    have hle : u i₀ ^ 2 ≤ u ⬝ᵥ u := by
      have : u i₀ ^ 2 = u i₀ * u i₀ := sq _
      rw [this]
      exact Finset.single_le_sum (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ i₀)
    linarith
  let nrm : ℝ := Real.sqrt (u ⬝ᵥ u)
  have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hu_pos
  have hnrm_sq : nrm ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu_pos.le
  let s : ℝ := if 0 ≤ u 0 then 1 else -1
  let v : Fin 8 → ℝ := (s / nrm) • u
  have hv_unit : v ⬝ᵥ v = 1 := by
    dsimp [v]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hnrm_sq]
    have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    field_simp [hnrm_pos.ne']
    rw [hs2]
  have hv0_nonneg : 0 ≤ v 0 := by
    dsimp [v, s]
    split_ifs with h
    · exact mul_nonneg (div_nonneg zero_le_one hnrm_pos.le) h
    · have hlt : u 0 < 0 := lt_of_not_ge h
      exact mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hnrm_pos.le) hlt.le
  let e0 : Fin 8 → ℝ := Pi.single 0 (1 : ℝ)
  let w : Fin 8 → ℝ := v + e0
  have hw_dot : w ⬝ᵥ w = 2 * (1 + v 0) := by
    have he00 : e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Fin.sum_univ_eight]
    have hve0 : v ⬝ᵥ e0 = v 0 := by simp [e0, dotProduct, Fin.sum_univ_eight]
    have he0v : e0 ⬝ᵥ v = v 0 := by simp [e0, dotProduct, Fin.sum_univ_eight]
    calc (v + e0) ⬝ᵥ (v + e0) = v ⬝ᵥ v + v ⬝ᵥ e0 + e0 ⬝ᵥ v + e0 ⬝ᵥ e0 := by
          simp only [add_dotProduct, dotProduct_add]; ring
      _ = 1 + v 0 + v 0 + 1 := by rw [hv_unit, hve0, he0v, he00]
      _ = 2 * (1 + v 0) := by ring
  have hw_pos : 0 < w ⬝ᵥ w := by rw [hw_dot]; linarith
  let H : Matrix (Fin 8) (Fin 8) ℝ :=
    Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - 2 * w i * w j / (w ⬝ᵥ w)
  have hHT : Hᵀ = H := by
    ext i j; simp only [Matrix.transpose_apply, H, Matrix.of_apply, eq_comm]; ring
  have hHH : H * H = 1 := by
    ext i j
    simp only [Matrix.mul_apply, H, Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ k : Fin 8,
        ((if i = k then (1 : ℝ) else 0) - 2 * w i * w k / (w ⬝ᵥ w)) *
          ((if k = j then (1 : ℝ) else 0) - 2 * w k * w j / (w ⬝ᵥ w)) =
        (if k = i then (if k = j then (1 : ℝ) else 0) else 0) -
        (if k = i then 2 * w k * w j / (w ⬝ᵥ w) else 0) -
        (if k = j then 2 * w i * w k / (w ⬝ᵥ w) else 0) +
        (4 * w i * w j / (w ⬝ᵥ w) ^ 2) * (w k * w k) := fun k => by
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki; subst hkj; simp; ring
      · subst hki; simp [hkj]; ring
      · subst hkj; simp [hki, Ne.symm hki]; ring
      · simp [hki, hkj, Ne.symm hki]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ← Finset.mul_sum]
    change (if i = j then (1 : ℝ) else 0) - 2 * w i * w j / (w ⬝ᵥ w) -
      2 * w i * w j / (w ⬝ᵥ w) + 4 * w i * w j / (w ⬝ᵥ w) ^ 2 * (w ⬝ᵥ w) =
      if i = j then 1 else 0
    field_simp [hw_pos.ne']
    ring
  have hHe0 : H *ᵥ e0 = -v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, H, Matrix.of_apply, e0, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.neg_apply]
    have hw0 : w 0 = v 0 + 1 := by simp [w, e0]
    have hv0_ne : (1 + v 0 : ℝ) ≠ 0 := by linarith
    rw [show (∑ j : Fin 8, w j * w j) = w ⬝ᵥ w from rfl, hw_dot, hw0]
    field_simp [hv0_ne]
    by_cases hi : i = 0
    · subst hi; simp [w, e0]; ring
    · simp [hi, w, e0]; ring
  have htr : Matrix.trace (Hᵀ * M * H) = Matrix.trace M := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hHT, hHH, Matrix.one_mul]
  have htr_sum : Matrix.trace (Hᵀ * M * H) =
      ∑ k : Fin 8, (H *ᵥ (Pi.single k (1 : ℝ) : Fin 8 → ℝ)) ⬝ᵥ
        (M *ᵥ (H *ᵥ (Pi.single k (1 : ℝ) : Fin 8 → ℝ))) := by
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiag : (Hᵀ * M * H) k k =
        (Pi.single k (1 : ℝ) : Fin 8 → ℝ) ⬝ᵥ ((Hᵀ * M * H) *ᵥ (Pi.single k (1 : ℝ) : Fin 8 → ℝ)) := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [Matrix.diag_apply, hdiag, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  have h0_le : (H *ᵥ e0) ⬝ᵥ (M *ᵥ (H *ᵥ e0)) ≤ Matrix.trace (Hᵀ * M * H) := by
    rw [htr_sum]
    exact Finset.single_le_sum
      (f := fun k : Fin 8 =>
        (H *ᵥ (Pi.single k (1 : ℝ) : Fin 8 → ℝ)) ⬝ᵥ
          (M *ᵥ (H *ᵥ (Pi.single k (1 : ℝ) : Fin 8 → ℝ))))
      (fun k _ => hpsd _) (Finset.mem_univ (0 : Fin 8))
  rw [htr, hHe0, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg] at h0_le
  have hv_quad : v ⬝ᵥ (M *ᵥ v) = (u ⬝ᵥ (M *ᵥ u)) / (u ⬝ᵥ u) := by
    dsimp [v]
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hnrm_sq]
    have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    field_simp [hnrm_pos.ne']
    simp [hs2]
  rw [hv_quad] at h0_le
  exact (div_le_iff₀ hu_pos).mp h0_le

/-- **THE KILLER THEOREM (`E10_multishell_forces_PSD`, Closing Audit CF Blocker #1):**
if `M : Matrix (Fin 8) (Fin 8) ℝ` has nonnegative quadratic weight `e10WireProj r ⬝ᵥ (M *ᵥ e10WireProj r) ≥ 0`
for EVERY `E_{10}` real root `r` (`IsRoot (cartanE 10) r`, `nrmE 10 r = 2`), then:
1. `0 ≤ u ⬝ᵥ (M *ᵥ u)` universally for ALL `u : Fin 8 → ℝ`;
2. If `Mᵀ = M`, then `M.PosSemidef` (`Matrix.PosSemidef M`);
3. If `Matrix.trace M = 1`, then `0 ≤ u ⬝ᵥ (M *ᵥ u) ≤ u ⬝ᵥ u` for ALL `u : Fin 8 → ℝ`
   (from which `0 ≤ bornWeight M L ≤ 1` on all `120` `E_8` root lines follows by `eLine_unit`). -/
theorem E10_multishell_forces_PSD (M : Matrix (Fin 8) (Fin 8) ℝ)
    (hpos : ∀ r : Fin 10 → ℤ, IsRoot (cartanE 10) r → nrmE 10 r = 2 →
      0 ≤ e10WireProj r ⬝ᵥ (M *ᵥ e10WireProj r)) :
    (∀ u : Fin 8 → ℝ, 0 ≤ u ⬝ᵥ (M *ᵥ u)) ∧
    (Mᵀ = M → M.PosSemidef) ∧
    (Matrix.trace M = 1 → ∀ u : Fin 8 → ℝ, 0 ≤ u ⬝ᵥ (M *ᵥ u) ∧ u ⬝ᵥ (M *ᵥ u) ≤ u ⬝ᵥ u) := by
  have hpsd : ∀ u : Fin 8 → ℝ, 0 ≤ u ⬝ᵥ (M *ᵥ u) := by
    intro u
    by_cases hu0 : u = 0
    · subst hu0; simp
    by_contra hneg
    push Not at hneg
    set C : ℝ := ∑ i : Fin 8, ∑ j : Fin 8, |M i j| * (|u j| + 1 + |u i|)
    have hC0 : 0 ≤ C :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (abs_nonneg _) (by positivity)
    let R0 : ℝ := max 1 (2 * C / (-(u ⬝ᵥ (M *ᵥ u))))
    have hR0_pos : 0 < R0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR0_C : C ≤ R0 * (-(u ⬝ᵥ (M *ᵥ u))) / 2 := by
      have hge : 2 * C / (-(u ⬝ᵥ (M *ᵥ u))) ≤ R0 := le_max_right _ _
      have hpos_neg : 0 < -(u ⬝ᵥ (M *ᵥ u)) := by linarith
      have h1 := (div_le_iff₀ hpos_neg).mp hge
      linarith
    obtain ⟨v, hv_lat, hv_dist⟩ := E8_covering_radius_le_one (R0 • u)
    obtain ⟨r0, hroot0, hnrm0, hproj0, _⟩ := isE8Lattice_eq_e10WireProj v hv_lat
    let w : Fin 8 → ℝ := (1 / R0) • e10WireProj r0
    have hw_nonneg : 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
      dsimp [w]
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hpos r0 hroot0 hnrm0))
    have hcoord : ∀ i : Fin 8, |w i - u i| ≤ 1 / R0 := by
      intro i
      have hsq_le : (w i - u i) ^ 2 ≤ 1 / R0 ^ 2 := by
        have h1 : (R0 * u i - v i) ^ 2 ≤ ∑ j : Fin 8, (R0 * u j - v j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (R0 * u j - v j)) (Finset.mem_univ i)
        have h2 : (R0 * u i - v i) ^ 2 ≤ 1 :=
          h1.trans (by simpa [Pi.smul_apply, smul_eq_mul] using hv_dist)
        have hwi : w i - u i = -(R0 * u i - v i) / R0 := by
          dsimp [w]; rw [hproj0]
          field_simp [hR0_pos.ne']; ring
        rw [hwi, div_pow, neg_sq]
        exact div_le_div_of_nonneg_right h2 (sq_nonneg R0)
      have h1R : (1 / R0) ^ 2 = 1 / R0 ^ 2 := by ring
      rw [← h1R] at hsq_le
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by positivity))
    have hwu_bound : ∀ i : Fin 8, |w i| ≤ |u i| + 1 := by
      intro i
      have h1R : 1 / R0 ≤ 1 := div_le_one_of_le₀ (le_max_left _ _) hR0_pos.le
      calc |w i| = |(w i - u i) + u i| := by ring_nf
        _ ≤ |w i - u i| + |u i| := abs_add_le _ _
        _ ≤ 1 / R0 + |u i| := add_le_add (hcoord i) le_rfl
        _ ≤ 1 + |u i| := add_le_add h1R le_rfl
        _ = |u i| + 1 := by ring
    have hdiff_eq : w ⬝ᵥ (M *ᵥ w) - u ⬝ᵥ (M *ᵥ u) =
        ∑ i : Fin 8, ∑ j : Fin 8, M i j * ((w i - u i) * w j + u i * (w j - u j)) := by
      have h1 : w ⬝ᵥ (M *ᵥ w) = ∑ i : Fin 8, ∑ j : Fin 8, M i j * (w i * w j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : u ⬝ᵥ (M *ᵥ u) = ∑ i : Fin 8, ∑ j : Fin 8, M i j * (u i * u j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hdiff_abs : |w ⬝ᵥ (M *ᵥ w) - u ⬝ᵥ (M *ᵥ u)| ≤ C / R0 := by
      rw [hdiff_eq]
      calc |∑ i : Fin 8, ∑ j : Fin 8, M i j * ((w i - u i) * w j + u i * (w j - u j))|
          ≤ ∑ i : Fin 8, |∑ j : Fin 8, M i j * ((w i - u i) * w j + u i * (w j - u j))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 8, ∑ j : Fin 8, |M i j * ((w i - u i) * w j + u i * (w j - u j))| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 8, ∑ j : Fin 8, (1 / R0) * (|M i j| * (|u j| + 1 + |u i|)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have hinner : |(w i - u i) * w j + u i * (w j - u j)| ≤ (1 / R0) * (|u j| + 1 + |u i|) := by
              calc |(w i - u i) * w j + u i * (w j - u j)|
                  ≤ |(w i - u i) * w j| + |u i * (w j - u j)| := abs_add_le _ _
                _ = |w i - u i| * |w j| + |u i| * |w j - u j| := by rw [abs_mul, abs_mul]
                _ ≤ (1 / R0) * (|u j| + 1) + |u i| * (1 / R0) :=
                    add_le_add (mul_le_mul (hcoord i) (hwu_bound j) (abs_nonneg _) (by positivity))
                      (mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _))
                _ = (1 / R0) * (|u j| + 1 + |u i|) := by ring
            calc |M i j| * |(w i - u i) * w j + u i * (w j - u j)|
                ≤ |M i j| * ((1 / R0) * (|u j| + 1 + |u i|)) :=
                  mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
              _ = (1 / R0) * (|M i j| * (|u j| + 1 + |u i|)) := by ring
        _ = C / R0 := by
            simp_rw [← Finset.mul_sum]
            dsimp [C]
            ring
    have hCR0 : C / R0 ≤ -(u ⬝ᵥ (M *ᵥ u)) / 2 := by
      rw [div_le_iff₀ hR0_pos]
      linarith [hR0_C, show -(u ⬝ᵥ (M *ᵥ u)) / 2 * R0 = R0 * (-(u ⬝ᵥ (M *ᵥ u))) / 2 by ring]
    have hle_diff := (abs_le.mp hdiff_abs).2
    linarith
  refine ⟨hpsd, fun hMs => ?_, fun hTr u => ⟨hpsd u, ?_⟩⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
    · simpa [Matrix.IsHermitian] using hMs
    · simpa using hpsd u
  · have hb := householder_trace_bound M hpsd u
    rw [hTr, one_mul] at hb
    exact hb

/-- **Full Closure of Blocker 1 (`E8_gleason_E10_forces_PSD`):**
`E8_discrete_gleason` on the `85` discrete `E_8` frames uniquely determines a symmetric trace-`1`
matrix `M` with `f L = bornWeight M L`; positivity of that `M` on all `E_{10}` real-root
projections then forces `M.PosSemidef` and `0 ≤ u ⬝ᵥ (M *ᵥ u) ≤ u ⬝ᵥ u` on all `u ∈ ℝ^8`. -/
theorem E8_gleason_E10_forces_PSD (f : Fin 120 → ℝ)
    (hframes : ∀ r : Fin 85, ∑ k : Fin 8, f (gleasonFrames85 r k) = 1) :
    ∃! M : Matrix (Fin 8) (Fin 8) ℝ,
      Mᵀ = M ∧ Matrix.trace M = 1 ∧ (∀ L : Fin 120, f L = bornWeight M L) ∧
      ((∀ r : Fin 10 → ℤ, IsRoot (cartanE 10) r → nrmE 10 r = 2 →
          0 ≤ e10WireProj r ⬝ᵥ (M *ᵥ e10WireProj r)) →
        M.PosSemidef ∧ ∀ u : Fin 8 → ℝ, 0 ≤ u ⬝ᵥ (M *ᵥ u) ∧ u ⬝ᵥ (M *ᵥ u) ≤ u ⬝ᵥ u) := by
  obtain ⟨M, ⟨hMs, hMtr, hMf⟩, huniq⟩ := (E8_discrete_gleason f).mp hframes
  refine ⟨M, ⟨hMs, hMtr, hMf, fun hpos => ?_⟩, ?_⟩
  · obtain ⟨_, hpsd, htrb⟩ := E10_multishell_forces_PSD M hpos
    exact ⟨hpsd hMs, htrb hMtr⟩
  · rintro M' ⟨hM's, hM'tr, hM'f, _⟩
    exact huniq M' ⟨hM's, hM'tr, hM'f⟩

/-- Explicit Shell-2 node vector eliminating `M_sharp` (`q8 = 4`, wire `[1,1,1,1,1,-1,1,3]`). -/
def x_shell2_sharp : Fin 8 → ℤ := ![3, 5, 6, 9, 7, 5, 3, 2]

/-- Explicit Shell-2 `E_{10}` real root eliminating `M_sharp`. -/
def r_shell2_sharp : Fin 10 → ℤ := e10Lift x_shell2_sharp

/-- Explicit Shell-2 node vector eliminating `M_indef` (`q8 = 4`, wire `[4,0,0,0,0,0,0,0]`). -/
def x_shell2_indef : Fin 8 → ℤ := ![0, 1, -1, 0, 0, 0, 0, 0]

/-- Explicit Shell-2 `E_{10}` real root eliminating `M_indef`. -/
def r_shell2_indef : Fin 10 → ℤ := e10Lift x_shell2_indef

private lemma x_shell2_sharp_q8 : q8 x_shell2_sharp = 4 := by decide
private lemma x_shell2_sharp_wire :
    nodeToTwoWire *ᵥ x_shell2_sharp = ![1, 1, 1, 1, 1, -1, 1, 3] := by decide
private lemma x_shell2_indef_q8 : q8 x_shell2_indef = 4 := by decide
private lemma x_shell2_indef_wire :
    nodeToTwoWire *ᵥ x_shell2_indef = ![4, 0, 0, 0, 0, 0, 0, 0] := by decide

/-- **Explicit Shell-2 Elimination of Both Indefinite `E_8`-Polytope Witnesses (`M_sharp` and `M_indef`):**
Shell 2 (`q8 = 4`, `norm^2 = 4`) of `E_{10}` real roots already rules out BOTH `M_sharp`
(giving `-1 / 2 < 0` on `e10WireProj r_shell2_sharp`) AND `M_indef` (giving `-2 / 3 < 0` on
`e10WireProj r_shell2_indef`). -/
theorem E10_shell2_eliminates_M_sharp_and_M_indef :
    (IsRoot (cartanE 10) r_shell2_sharp ∧ nrmE 10 r_shell2_sharp = 2 ∧
      q8 (xpart r_shell2_sharp) = 4 ∧
      e10WireProj r_shell2_sharp ⬝ᵥ e10WireProj r_shell2_sharp = 4 ∧
      e10WireProj r_shell2_sharp ⬝ᵥ (M_sharp *ᵥ e10WireProj r_shell2_sharp) = -1 / 2 ∧
      e10WireProj r_shell2_sharp ⬝ᵥ (M_sharp *ᵥ e10WireProj r_shell2_sharp) < 0) ∧
    (IsRoot (cartanE 10) r_shell2_indef ∧ nrmE 10 r_shell2_indef = 2 ∧
      q8 (xpart r_shell2_indef) = 4 ∧
      e10WireProj r_shell2_indef ⬝ᵥ e10WireProj r_shell2_indef = 4 ∧
      e10WireProj r_shell2_indef ⬝ᵥ (M_indef *ᵥ e10WireProj r_shell2_indef) = -2 / 3 ∧
      e10WireProj r_shell2_indef ⬝ᵥ (M_indef *ᵥ e10WireProj r_shell2_indef) < 0) := by
  obtain ⟨hs_root, _, hs_nrm, hs_xp⟩ := e10Lift_isRoot x_shell2_sharp
  obtain ⟨hi_root, _, hi_nrm, hi_xp⟩ := e10Lift_isRoot x_shell2_indef
  have hs_q : q8 (xpart r_shell2_sharp) = 4 := by rw [r_shell2_sharp, hs_xp, x_shell2_sharp_q8]
  have hi_q : q8 (xpart r_shell2_indef) = 4 := by rw [r_shell2_indef, hi_xp, x_shell2_indef_q8]
  have hs_nrmR : e10WireProj r_shell2_sharp ⬝ᵥ e10WireProj r_shell2_sharp = 4 := by
    rw [e10WireProj, r_shell2_sharp, hs_xp, wire_real_norm_eq_q8, x_shell2_sharp_q8]
    norm_num
  have hi_nrmR : e10WireProj r_shell2_indef ⬝ᵥ e10WireProj r_shell2_indef = 4 := by
    rw [e10WireProj, r_shell2_indef, hi_xp, wire_real_norm_eq_q8, x_shell2_indef_q8]
    norm_num
  have hs_val : e10WireProj r_shell2_sharp ⬝ᵥ (M_sharp *ᵥ e10WireProj r_shell2_sharp) = -1 / 2 := by
    rw [e10WireProj, r_shell2_sharp, hs_xp, x_shell2_sharp_wire]
    simp [M_sharp, intToReal, dotProduct, Matrix.mulVec, Fin.sum_univ_eight,
      Pi.smul_apply, smul_eq_mul]
    norm_num
  have hi_val : e10WireProj r_shell2_indef ⬝ᵥ (M_indef *ᵥ e10WireProj r_shell2_indef) = -2 / 3 := by
    rw [e10WireProj, r_shell2_indef, hi_xp, x_shell2_indef_wire]
    simp [M_indef, intToReal, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_eight,
      Pi.smul_apply, smul_eq_mul]
    norm_num
  exact ⟨⟨hs_root, hs_nrm, hs_q, hs_nrmR, hs_val, by linarith⟩,
    ⟨hi_root, hi_nrm, hi_q, hi_nrmR, hi_val, by linarith⟩⟩

/-! ## §2 Canonical Complex Structure `J8`, `ℂ^4` Hermitian PSD Density Lift, and `|⟨φ|ψ⟩|^2` -/

/-- Even wire index `2 * k` (`k : Fin 4`) corresponding to the real part of coordinate `k : Fin 4`. -/
def evenIdx (k : Fin 4) : Fin 8 := ⟨2 * k.1, by omega⟩

/-- Odd wire index `2 * k + 1` (`k : Fin 4`) corresponding to the imaginary part of coordinate `k : Fin 4`. -/
def oddIdx (k : Fin 4) : Fin 8 := ⟨2 * k.1 + 1, by omega⟩

private lemma fin8_eq_pair (i : Fin 8) :
    (∃ k : Fin 4, i = evenIdx k) ∨ (∃ k : Fin 4, i = oddIdx k) := by
  rcases Nat.mod_two_eq_zero_or_one i.1 with h | h
  · left; exact ⟨⟨i.1 / 2, by omega⟩, Fin.ext (by dsimp [evenIdx]; omega)⟩
  · right; exact ⟨⟨i.1 / 2, by omega⟩, Fin.ext (by dsimp [oddIdx]; omega)⟩

private lemma sum_univ_eight_pairs {α : Type*} [AddCommMonoid α] (f : Fin 8 → α) :
    ∑ i : Fin 8, f i = ∑ k : Fin 4, (f (evenIdx k) + f (oddIdx k)) := by
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four, evenIdx, oddIdx]
  abel

/-- Canonical complex structure `J8 : Matrix (Fin 8) (Fin 8) ℝ` on `ℝ^8`
mapping `(x_{2k}, x_{2k+1}) ↦ (-x_{2k+1}, x_{2k})`. -/
def J8 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    if i.1 / 2 = j.1 / 2 then
      if i.1 % 2 = 0 ∧ j.1 % 2 = 1 then -1
      else if i.1 % 2 = 1 ∧ j.1 % 2 = 0 then 1
      else 0
    else 0

private lemma J8_entries (k l : Fin 4) :
    J8 (evenIdx k) (evenIdx l) = 0 ∧
    J8 (evenIdx k) (oddIdx l) = (if k = l then -1 else 0) ∧
    J8 (oddIdx k) (evenIdx l) = (if k = l then 1 else 0) ∧
    J8 (oddIdx k) (oddIdx l) = 0 := by
  have he : ∀ m : Fin 4, (evenIdx m).1 / 2 = m.1 ∧ (evenIdx m).1 % 2 = 0 :=
    fun m => ⟨by dsimp [evenIdx]; omega, by simp [evenIdx]⟩
  have ho : ∀ m : Fin 4, (oddIdx m).1 / 2 = m.1 ∧ (oddIdx m).1 % 2 = 1 :=
    fun m => ⟨by dsimp [oddIdx]; omega, by simp [oddIdx]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [J8, (he k).1, (he l).1, (he k).2, (he l).2]
  · by_cases h : k = l
    · subst h; simp [J8, (he k).1, (ho k).1, (he k).2, (ho k).2]
    · have hne : k.1 ≠ l.1 := fun h1 => h (Fin.ext h1)
      simp [J8, (he k).1, (ho l).1, h, hne]
  · by_cases h : k = l
    · subst h; simp [J8, (ho k).1, (he k).1, (ho k).2, (he k).2]
    · have hne : k.1 ≠ l.1 := fun h1 => h (Fin.ext h1)
      simp [J8, (ho k).1, (he l).1, h, hne]
  · simp [J8, (ho k).1, (ho l).1, (ho k).2, (ho l).2]

theorem J8_transpose : J8ᵀ = -J8 := by
  ext i j
  rcases fin8_eq_pair i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases fin8_eq_pair j with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · simp [(J8_entries k l).1, (J8_entries l k).1]
  · simp only [Matrix.transpose_apply, Matrix.neg_apply, (J8_entries k l).2.1, (J8_entries l k).2.2.1]
    by_cases hkl : k = l <;> simp [hkl, eq_comm]
  · simp only [Matrix.transpose_apply, Matrix.neg_apply, (J8_entries k l).2.2.1, (J8_entries l k).2.1]
    by_cases hkl : k = l <;> simp [hkl, eq_comm]
  · simp [(J8_entries k l).2.2.2, (J8_entries l k).2.2.2]

theorem J8_sq : J8 * J8 = -1 := by
  ext i j
  simp only [Matrix.mul_apply, sum_univ_eight_pairs, Matrix.neg_apply, Matrix.one_apply]
  rcases fin8_eq_pair i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases fin8_eq_pair j with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · have hsum : ∀ m : Fin 4,
        J8 (evenIdx k) (evenIdx m) * J8 (evenIdx m) (evenIdx l) +
          J8 (evenIdx k) (oddIdx m) * J8 (oddIdx m) (evenIdx l) =
          if m = k then (if k = l then -1 else 0) else 0 := fun m => by
      simp only [(J8_entries k m).1, (J8_entries m l).1, (J8_entries k m).2.1, (J8_entries m l).2.2.1]
      by_cases hkm : k = m
      · subst hkm
        by_cases hkl : k = l
        · subst hkl; simp
        · simp [hkl]
      · have hmk : m ≠ k := Ne.symm hkm
        simp [hkm, hmk]
    simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : k = l
    · simp [h]
    · have hne : evenIdx k ≠ evenIdx l := fun h1 => h (Fin.ext (by
        have := congrArg Fin.val h1; simp [evenIdx] at this; omega))
      simp [h, hne]
  · have hsum : ∀ m : Fin 4,
        J8 (evenIdx k) (evenIdx m) * J8 (evenIdx m) (oddIdx l) +
          J8 (evenIdx k) (oddIdx m) * J8 (oddIdx m) (oddIdx l) = 0 := fun m => by
      simp [(J8_entries k m).1, (J8_entries m l).2.2.2]
    have hne : evenIdx k ≠ oddIdx l := by simp [evenIdx, oddIdx, Fin.ext_iff]; omega
    simp [hsum, hne]
  · have hsum : ∀ m : Fin 4,
        J8 (oddIdx k) (evenIdx m) * J8 (evenIdx m) (evenIdx l) +
          J8 (oddIdx k) (oddIdx m) * J8 (oddIdx m) (evenIdx l) = 0 := fun m => by
      simp [(J8_entries m l).1, (J8_entries k m).2.2.2]
    have hne : oddIdx k ≠ evenIdx l := by simp [evenIdx, oddIdx, Fin.ext_iff]; omega
    simp [hsum, hne]
  · have hsum : ∀ m : Fin 4,
        J8 (oddIdx k) (evenIdx m) * J8 (evenIdx m) (oddIdx l) +
          J8 (oddIdx k) (oddIdx m) * J8 (oddIdx m) (oddIdx l) =
          if m = k then (if k = l then -1 else 0) else 0 := fun m => by
      simp only [(J8_entries k m).2.2.1, (J8_entries m l).2.1, (J8_entries k m).2.2.2,
        (J8_entries m l).2.2.2]
      by_cases hkm : k = m
      · subst hkm
        by_cases hkl : k = l
        · subst hkl; simp
        · simp [hkl]
      · have hmk : m ≠ k := Ne.symm hkm
        simp [hkm, hmk]
    simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : k = l
    · simp [h]
    · have hne : oddIdx k ≠ oddIdx l := fun h1 => h (Fin.ext (by
        have := congrArg Fin.val h1; simp [oddIdx] at this; omega))
      simp [h, hne]

private lemma J8_mulVec_even (x : Fin 8 → ℝ) (k : Fin 4) :
    (J8 *ᵥ x) (evenIdx k) = -x (oddIdx k) := by
  simp only [Matrix.mulVec, dotProduct, sum_univ_eight_pairs]
  have hterm : ∀ m : Fin 4,
      J8 (evenIdx k) (evenIdx m) * x (evenIdx m) + J8 (evenIdx k) (oddIdx m) * x (oddIdx m) =
        if m = k then -x (oddIdx m) else 0 := fun m => by
    simp only [(J8_entries k m).1, (J8_entries k m).2.1]
    by_cases h : k = m <;> simp [h, eq_comm]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma J8_mulVec_odd (x : Fin 8 → ℝ) (k : Fin 4) :
    (J8 *ᵥ x) (oddIdx k) = x (evenIdx k) := by
  simp only [Matrix.mulVec, dotProduct, sum_univ_eight_pairs]
  have hterm : ∀ m : Fin 4,
      J8 (oddIdx k) (evenIdx m) * x (evenIdx m) + J8 (oddIdx k) (oddIdx m) * x (oddIdx m) =
        if m = k then x (evenIdx m) else 0 := fun m => by
    simp only [(J8_entries k m).2.2.1, (J8_entries k m).2.2.2]
    by_cases h : k = m <;> simp [h, eq_comm]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Canonical `ℝ`-linear isomorphism `(Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℂ)` given by
`z_k = x_{2k} + i x_{2k+1}`. -/
noncomputable def real8ToComplex4 : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℂ) where
  toFun x k := (x (evenIdx k) : ℂ) + Complex.I * (x (oddIdx k) : ℂ)
  map_add' x y := by ext k; simp; ring
  map_smul' c x := by ext k; simp; ring
  invFun z i :=
    if i.1 % 2 = 0 then (z ⟨i.1 / 2, by omega⟩).re
    else (z ⟨i.1 / 2, by omega⟩).im
  left_inv x := by
    ext i
    rcases fin8_eq_pair i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h0 : (evenIdx k).1 % 2 = 0 := by simp [evenIdx]
      have hd : (evenIdx k).1 / 2 = k.1 := by dsimp [evenIdx]; omega
      simp [h0, hd]
    · have h1 : (oddIdx k).1 % 2 ≠ 0 := by simp [oddIdx]
      have hd : (oddIdx k).1 / 2 = k.1 := by dsimp [oddIdx]; omega
      simp [h1, hd]
  right_inv z := by
    ext k
    have h0 : (evenIdx k).1 % 2 = 0 := by simp [evenIdx]
    have h1 : (oddIdx k).1 % 2 ≠ 0 := by simp [oddIdx]
    have hd0 : (evenIdx k).1 / 2 = k.1 := by dsimp [evenIdx]; omega
    have hd1 : (oddIdx k).1 / 2 = k.1 := by dsimp [oddIdx]; omega
    apply Complex.ext <;> simp [h0, h1, hd0, hd1]

@[simp]
private lemma real8ToComplex4_apply (x : Fin 8 → ℝ) (k : Fin 4) :
    real8ToComplex4 x k = (x (evenIdx k) : ℂ) + Complex.I * (x (oddIdx k) : ℂ) := rfl

lemma real8ToComplex4_symm_even (z : Fin 4 → ℂ) (k : Fin 4) :
    real8ToComplex4.symm z (evenIdx k) = (z k).re := by
  have h0 : (evenIdx k).1 % 2 = 0 := by simp [evenIdx]
  have hd : (evenIdx k).1 / 2 = k.1 := by dsimp [evenIdx]; omega
  simp [real8ToComplex4, h0, hd]

lemma real8ToComplex4_symm_odd (z : Fin 4 → ℂ) (k : Fin 4) :
    real8ToComplex4.symm z (oddIdx k) = (z k).im := by
  have h1 : (oddIdx k).1 % 2 ≠ 0 := by simp [oddIdx]
  have hd : (oddIdx k).1 / 2 = k.1 := by dsimp [oddIdx]; omega
  simp [real8ToComplex4, h1, hd]

lemma real8ToComplex4_J8 (x : Fin 8 → ℝ) :
    real8ToComplex4 (J8 *ᵥ x) = Complex.I • real8ToComplex4 x := by
  ext k
  apply Complex.ext <;> simp [real8ToComplex4, J8_mulVec_even, J8_mulVec_odd]

lemma J8_complex4ToReal8 (z : Fin 4 → ℂ) :
    J8 *ᵥ real8ToComplex4.symm z = real8ToComplex4.symm (Complex.I • z) := by
  apply real8ToComplex4.injective
  rw [real8ToComplex4_J8, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Exact complex inner product correspondence between `ℂ^4` and `(ℝ^8, J8)`:
`star z ⬝ᵥ w = (x ⬝ᵥ y) - i * (x ⬝ᵥ J8 y)`. -/
theorem cInner_real8ToComplex4 (x y : Fin 8 → ℝ) :
    star (real8ToComplex4 x) ⬝ᵥ real8ToComplex4 y =
      ((x ⬝ᵥ y : ℝ) : ℂ) - Complex.I * ((x ⬝ᵥ (J8 *ᵥ y) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, real8ToComplex4_apply,
    sum_univ_eight_pairs, J8_mulVec_even, J8_mulVec_odd]
  apply Complex.ext
  · simp [Complex.re_sum, Complex.im_sum]
  · simp only [Complex.im_sum, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_sub, zero_mul, one_mul, zero_add]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
    ring

theorem cNormSq_real8ToComplex4 (x : Fin 8 → ℝ) :
    cNormSq (real8ToComplex4 x) = x ⬝ᵥ x := by
  have h := congrArg Complex.re (cInner_real8ToComplex4 x x)
  have hc : (star (real8ToComplex4 x) ⬝ᵥ real8ToComplex4 x).re = cNormSq (real8ToComplex4 x) := by
    have hci : star (real8ToComplex4 x) ⬝ᵥ real8ToComplex4 x =
        cInner (real8ToComplex4 x) (real8ToComplex4 x) := rfl
    rw [hci, cInner_self_eq, Complex.ofReal_re]
  rw [hc] at h
  simpa using h

/-- Unnormalized `ℂ^4` linear operator induced by a real `8 x 8` matrix `M`
(`Tr_C = (1/2) Tr_R` when `M * J8 = J8 * M` and `Mᵀ = M`). -/
def cplxOpOfM (M : Matrix (Fin 8) (Fin 8) ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun k l =>
    (M (evenIdx k) (evenIdx l) : ℂ) + Complex.I * (M (oddIdx k) (evenIdx l) : ℂ)

/-- Normalized `4 x 4` complex density matrix `rhoOfM M := 2 • cplxOpOfM M`
so that `Matrix.trace M = 1` lifts to `Matrix.trace (rhoOfM M) = 1`
when `M * J8 = J8 * M` and `Mᵀ = M`. -/
def rhoOfM (M : Matrix (Fin 8) (Fin 8) ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 : ℂ) • cplxOpOfM M

/-- Inverse real block representation `realMatOfCplx A` of `A : Matrix (Fin 4) (Fin 4) ℂ` on `ℝ^8`. -/
def realMatOfCplx (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    let k : Fin 4 := ⟨i.1 / 2, by omega⟩
    let l : Fin 4 := ⟨j.1 / 2, by omega⟩
    if i.1 % 2 = 0 then
      if j.1 % 2 = 0 then (A k l).re else -(A k l).im
    else
      if j.1 % 2 = 0 then (A k l).im else (A k l).re

/-- Exact `ℝ^8` density matrix lift of a `ℂ^4` density matrix `ρ` (`Tr_R = Tr_C = 1`). -/
noncomputable def realDensityOfRho (ρ : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 8) (Fin 8) ℝ :=
  realMatOfCplx ((1 / 2 : ℂ) • ρ)

private lemma J8_comm_iff (M : Matrix (Fin 8) (Fin 8) ℝ) :
    M * J8 = J8 * M ↔
      ∀ k l : Fin 4,
        M (evenIdx k) (evenIdx l) = M (oddIdx k) (oddIdx l) ∧
        M (evenIdx k) (oddIdx l) = -M (oddIdx k) (evenIdx l) := by
  have hmul : ∀ i j : Fin 8,
      (M * J8) i j =
        (if j.1 % 2 = 0 then M i (oddIdx ⟨j.1 / 2, by omega⟩)
         else -M i (evenIdx ⟨j.1 / 2, by omega⟩)) ∧
      (J8 * M) i j =
        (if i.1 % 2 = 0 then -M (oddIdx ⟨i.1 / 2, by omega⟩) j
         else M (evenIdx ⟨i.1 / 2, by omega⟩) j) := by
    intro i j
    constructor
    · simp only [Matrix.mul_apply, sum_univ_eight_pairs]
      rcases fin8_eq_pair j with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · have h0 : (evenIdx l).1 % 2 = 0 := by simp [evenIdx]
        have hd : (evenIdx l).1 / 2 = l.1 := by dsimp [evenIdx]; omega
        rw [ite_eq_left h0]
        have hterm : ∀ m : Fin 4,
            M i (evenIdx m) * J8 (evenIdx m) (evenIdx l) + M i (oddIdx m) * J8 (oddIdx m) (evenIdx l) =
              if m = l then M i (oddIdx m) else 0 := fun m => by
          simp only [(J8_entries m l).1, (J8_entries m l).2.2.1]
          by_cases hm : m = l <;> simp [hm]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp [hd]
      · have h1 : (oddIdx l).1 % 2 ≠ 0 := by simp [oddIdx]
        have hd : (oddIdx l).1 / 2 = l.1 := by dsimp [oddIdx]; omega
        rw [ite_eq_right h1]
        have hterm : ∀ m : Fin 4,
            M i (evenIdx m) * J8 (evenIdx m) (oddIdx l) + M i (oddIdx m) * J8 (oddIdx m) (oddIdx l) =
              if m = l then -M i (evenIdx m) else 0 := fun m => by
          simp only [(J8_entries m l).2.1, (J8_entries m l).2.2.2]
          by_cases hm : m = l <;> simp [hm]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp [hd]
    · simp only [Matrix.mul_apply, sum_univ_eight_pairs]
      rcases fin8_eq_pair i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h0 : (evenIdx k).1 % 2 = 0 := by simp [evenIdx]
        have hd : (evenIdx k).1 / 2 = k.1 := by dsimp [evenIdx]; omega
        rw [ite_eq_left h0]
        have hterm : ∀ m : Fin 4,
            J8 (evenIdx k) (evenIdx m) * M (evenIdx m) j + J8 (evenIdx k) (oddIdx m) * M (oddIdx m) j =
              if m = k then -M (oddIdx m) j else 0 := fun m => by
          simp only [(J8_entries k m).1, (J8_entries k m).2.1]
          by_cases hm : k = m <;> simp [hm, eq_comm]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp [hd]
      · have h1 : (oddIdx k).1 % 2 ≠ 0 := by simp [oddIdx]
        have hd : (oddIdx k).1 / 2 = k.1 := by dsimp [oddIdx]; omega
        rw [ite_eq_right h1]
        have hterm : ∀ m : Fin 4,
            J8 (oddIdx k) (evenIdx m) * M (evenIdx m) j + J8 (oddIdx k) (oddIdx m) * M (oddIdx m) j =
              if m = k then M (evenIdx m) j else 0 := fun m => by
          simp only [(J8_entries k m).2.2.1, (J8_entries k m).2.2.2]
          by_cases hm : k = m <;> simp [hm, eq_comm]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp [hd]
  constructor
  · intro hcomm k l
    have h_eo := congrFun (congrFun hcomm (evenIdx k)) (oddIdx l)
    have h_ee := congrFun (congrFun hcomm (evenIdx k)) (evenIdx l)
    have h0k : (evenIdx k).1 % 2 = 0 := by simp [evenIdx]
    have h0l : (evenIdx l).1 % 2 = 0 := by simp [evenIdx]
    have h1l : (oddIdx l).1 % 2 ≠ 0 := by simp [oddIdx]
    have hdk : (evenIdx k).1 / 2 = k.1 := by dsimp [evenIdx]; omega
    have hdl0 : (evenIdx l).1 / 2 = l.1 := by dsimp [evenIdx]; omega
    have hdl1 : (oddIdx l).1 / 2 = l.1 := by dsimp [oddIdx]; omega
    rw [(hmul _ _).1, (hmul _ _).2] at h_eo h_ee
    simp only [h0k, h1l, h0l, ite_true, ite_false, hdk, hdl1, hdl0, Fin.eta] at h_eo h_ee
    constructor <;> linarith
  · intro hpair
    ext i j
    rw [(hmul i j).1, (hmul i j).2]
    rcases fin8_eq_pair i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      rcases fin8_eq_pair j with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · have h0k : (evenIdx k).1 % 2 = 0 := by simp [evenIdx]
      have h0l : (evenIdx l).1 % 2 = 0 := by simp [evenIdx]
      have hdk : (evenIdx k).1 / 2 = k.1 := by dsimp [evenIdx]; omega
      have hdl : (evenIdx l).1 / 2 = l.1 := by dsimp [evenIdx]; omega
      simp only [h0k, h0l, ite_true, hdk, hdl, Fin.eta]
      exact (hpair k l).2
    · have h0k : (evenIdx k).1 % 2 = 0 := by simp [evenIdx]
      have h1l : (oddIdx l).1 % 2 ≠ 0 := by simp [oddIdx]
      have hdk : (evenIdx k).1 / 2 = k.1 := by dsimp [evenIdx]; omega
      have hdl : (oddIdx l).1 / 2 = l.1 := by dsimp [oddIdx]; omega
      simp only [h0k, h1l, ite_true, ite_false, hdk, hdl, Fin.eta]
      have h1 := (hpair k l).1
      linarith
    · have h1k : (oddIdx k).1 % 2 ≠ 0 := by simp [oddIdx]
      have h0l : (evenIdx l).1 % 2 = 0 := by simp [evenIdx]
      have hdk : (oddIdx k).1 / 2 = k.1 := by dsimp [oddIdx]; omega
      have hdl : (evenIdx l).1 / 2 = l.1 := by dsimp [evenIdx]; omega
      simp only [h1k, h0l, ite_true, ite_false, hdk, hdl, Fin.eta]
      exact (hpair k l).1.symm
    · have h1k : (oddIdx k).1 % 2 ≠ 0 := by simp [oddIdx]
      have h1l : (oddIdx l).1 % 2 ≠ 0 := by simp [oddIdx]
      have hdk : (oddIdx k).1 / 2 = k.1 := by dsimp [oddIdx]; omega
      have hdl : (oddIdx l).1 / 2 = l.1 := by dsimp [oddIdx]; omega
      simp only [h1k, h1l, ite_false, hdk, hdl, Fin.eta]
      have h2 := (hpair k l).2
      linarith

lemma cplxOpOfM_mulVec {M : Matrix (Fin 8) (Fin 8) ℝ} (hJ : M * J8 = J8 * M) (x : Fin 8 → ℝ) :
    cplxOpOfM M *ᵥ real8ToComplex4 x = real8ToComplex4 (M *ᵥ x) := by
  have hp := (J8_comm_iff M).mp hJ
  ext k
  simp only [Matrix.mulVec, dotProduct, cplxOpOfM, Matrix.of_apply, real8ToComplex4_apply,
    sum_univ_eight_pairs]
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hp k l).2]
    ring
  · simp only [Complex.im_sum, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re,
      mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hp k l).1]
    ring

private lemma realMatOfCplx_entries (A : Matrix (Fin 4) (Fin 4) ℂ) (k l : Fin 4) :
    realMatOfCplx A (evenIdx k) (evenIdx l) = (A k l).re ∧
    realMatOfCplx A (evenIdx k) (oddIdx l) = -(A k l).im ∧
    realMatOfCplx A (oddIdx k) (evenIdx l) = (A k l).im ∧
    realMatOfCplx A (oddIdx k) (oddIdx l) = (A k l).re := by
  have hk0 : (evenIdx k).1 % 2 = 0 := by simp [evenIdx]
  have hk1 : (oddIdx k).1 % 2 ≠ 0 := by simp [oddIdx]
  have hl0 : (evenIdx l).1 % 2 = 0 := by simp [evenIdx]
  have hl1 : (oddIdx l).1 % 2 ≠ 0 := by simp [oddIdx]
  have hdk0 : (evenIdx k).1 / 2 = k.1 := by dsimp [evenIdx]; omega
  have hdk1 : (oddIdx k).1 / 2 = k.1 := by dsimp [oddIdx]; omega
  have hdl0 : (evenIdx l).1 / 2 = l.1 := by dsimp [evenIdx]; omega
  have hdl1 : (oddIdx l).1 / 2 = l.1 := by dsimp [oddIdx]; omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [realMatOfCplx, hk0, hk1, hl0, hl1, hdk0, hdk1, hdl0, hdl1, Fin.eta]

lemma realMatOfCplx_props (A : Matrix (Fin 4) (Fin 4) ℂ) :
    realMatOfCplx A * J8 = J8 * realMatOfCplx A ∧
    cplxOpOfM (realMatOfCplx A) = A ∧
    (Aᴴ = A → (realMatOfCplx A)ᵀ = realMatOfCplx A) ∧
    Matrix.trace (realMatOfCplx A) = 2 * (Matrix.trace A).re := by
  have hJ : realMatOfCplx A * J8 = J8 * realMatOfCplx A := by
    rw [J8_comm_iff]
    intro k l
    have e := realMatOfCplx_entries A k l
    exact ⟨e.1.trans e.2.2.2.symm, by linarith [e.2.1, e.2.2.1]⟩
  have hinv : cplxOpOfM (realMatOfCplx A) = A := by
    ext k l
    have e := realMatOfCplx_entries A k l
    apply Complex.ext <;> simp [cplxOpOfM, e.1, e.2.2.1]
  have htr : Matrix.trace (realMatOfCplx A) = 2 * (Matrix.trace A).re := by
    simp only [Matrix.trace, Matrix.diag_apply, sum_univ_eight_pairs, Complex.re_sum]
    have hterm : ∀ k : Fin 4,
        realMatOfCplx A (evenIdx k) (evenIdx k) + realMatOfCplx A (oddIdx k) (oddIdx k) =
          2 * (A k k).re := fun k => by
      have e := realMatOfCplx_entries A k k
      rw [e.1, e.2.2.2]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
  refine ⟨hJ, hinv, fun hAh => ?_, htr⟩
  ext i j
  rcases fin8_eq_pair i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases fin8_eq_pair j with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · have e1 := (realMatOfCplx_entries A k l).1
    have e2 := (realMatOfCplx_entries A l k).1
    have hij := congrArg Complex.re (congrFun (congrFun hAh k) l)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re] at hij
    simp only [Matrix.transpose_apply, e1, e2, hij]
  · have e1 := (realMatOfCplx_entries A k l).2.1
    have e2 := (realMatOfCplx_entries A l k).2.2.1
    have hij := congrArg Complex.im (congrFun (congrFun hAh k) l)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hij
    simp only [Matrix.transpose_apply, e1, e2]
    linarith
  · have e1 := (realMatOfCplx_entries A k l).2.2.1
    have e2 := (realMatOfCplx_entries A l k).2.1
    have hij := congrArg Complex.im (congrFun (congrFun hAh k) l)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hij
    simp only [Matrix.transpose_apply, e1, e2]
    linarith
  · have e1 := (realMatOfCplx_entries A k l).2.2.2
    have e2 := (realMatOfCplx_entries A l k).2.2.2
    have hij := congrArg Complex.re (congrFun (congrFun hAh k) l)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re] at hij
    simp only [Matrix.transpose_apply, e1, e2, hij]

private lemma complex4_householder_trace_bound (ρ : Matrix (Fin 4) (Fin 4) ℂ)
    (_hH : ρᴴ = ρ) (hpsd : ∀ z : Fin 4 → ℂ, 0 ≤ (star z ⬝ᵥ (ρ *ᵥ z)).re)
    (z : Fin 4 → ℂ) :
    (star z ⬝ᵥ (ρ *ᵥ z)).re ≤ (Matrix.trace ρ).re * cNormSq z := by
  by_cases hz0 : z = 0
  · subst hz0; simp [cNormSq]
  have hz_pos : 0 < cNormSq z := cNormSq_pos_of_ne_zero hz0
  let nrm : ℝ := Real.sqrt (cNormSq z)
  have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hz_pos
  have hnrm_sq : nrm ^ 2 = cNormSq z := Real.sq_sqrt hz_pos.le
  let v : Fin 4 → ℂ := ((1 / nrm : ℝ) : ℂ) • z
  have hv_def : v = ((1 / nrm : ℝ) : ℂ) • z := rfl
  have hv_unit : cNormSq v = 1 := by
    rw [hv_def, cNormSq_smul_real, ← hnrm_sq]; field_simp [hnrm_pos.ne']
  have hv_self : star v ⬝ᵥ v = 1 := by
    change cInner v v = 1; rw [cInner_self_eq, hv_unit]; norm_num
  let α : ℂ := if v 0 = 0 then 1 else -v 0 / (‖v 0‖ : ℂ)
  have hα_norm : star α * α = 1 := by
    by_cases h0 : v 0 = 0
    · have hα1 : α = 1 := by simp [α, h0]
      rw [hα1]; simp
    · have hn0 : (‖v 0‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr h0
      have hsq : star (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      have hα_neg : α = -v 0 / (‖v 0‖ : ℂ) := by simp [α, h0]
      rw [hα_neg, Complex.star_def, map_div₀, map_neg, Complex.conj_ofReal, ← Complex.star_def]
      calc (-star (v 0) / (‖v 0‖ : ℂ)) * (-v 0 / (‖v 0‖ : ℂ))
          = (star (v 0) * v 0) / ((‖v 0‖ : ℂ) ^ 2) := by ring
        _ = ((‖v 0‖ ^ 2 : ℝ) : ℂ) / ((‖v 0‖ : ℂ) ^ 2) := by rw [hsq]
        _ = 1 := by push_cast; field_simp [hn0]
  have hα_v0 : star α * v 0 = -((‖v 0‖ : ℝ) : ℂ) := by
    by_cases h0 : v 0 = 0
    · simp [h0]
    · have hn0 : (‖v 0‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr h0
      have hsq : star (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      have hα_neg : α = -v 0 / (‖v 0‖ : ℂ) := by simp [α, h0]
      rw [hα_neg, Complex.star_def, map_div₀, map_neg, Complex.conj_ofReal, ← Complex.star_def]
      calc (-star (v 0) / (‖v 0‖ : ℂ)) * v 0
          = -(star (v 0) * v 0) / (‖v 0‖ : ℂ) := by ring
        _ = -((‖v 0‖ ^ 2 : ℝ) : ℂ) / (‖v 0‖ : ℂ) := by rw [hsq]
        _ = -((‖v 0‖ : ℝ) : ℂ) := by push_cast; field_simp [hn0]
  let e0 : Fin 4 → ℂ := Pi.single 0 1
  let w : Fin 4 → ℂ := v - α • e0
  have hw_sq : star w ⬝ᵥ w = ((2 * (1 + ‖v 0‖) : ℝ) : ℂ) := by
    have he0_self : star e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Fin.sum_univ_four]
    have hve0 : star v ⬝ᵥ e0 = star (v 0) := by simp [e0, dotProduct, Fin.sum_univ_four]
    have he0v : star e0 ⬝ᵥ v = v 0 := by simp [e0, dotProduct, Fin.sum_univ_four]
    have hv0α : star (v 0) * α = -((‖v 0‖ : ℝ) : ℂ) := by
      have hc := congrArg star hα_v0
      rw [star_mul, star_star, star_neg, Complex.star_def, Complex.conj_ofReal,
        ← Complex.star_def] at hc
      exact hc
    calc star (v - α • e0) ⬝ᵥ (v - α • e0)
        = star v ⬝ᵥ v - α * (star v ⬝ᵥ e0) - star α * (star e0 ⬝ᵥ v) +
            (star α * α) * (star e0 ⬝ᵥ e0) := by
          simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
            dotProduct_smul, smul_eq_mul]
          ring
      _ = 1 - (star (v 0) * α) - (star α * v 0) + 1 := by
          rw [hv_self, hve0, he0v, hα_norm, he0_self]; ring
      _ = 1 - (-((‖v 0‖ : ℝ) : ℂ)) - (-((‖v 0‖ : ℝ) : ℂ)) + 1 := by rw [hv0α, hα_v0]
      _ = ((2 * (1 + ‖v 0‖) : ℝ) : ℂ) := by push_cast; ring
  have hw_pos : 0 < 2 * (1 + ‖v 0‖) := by positivity
  let c : ℂ := ((2 / (2 * (1 + ‖v 0‖)) : ℝ) : ℂ)
  let U : Matrix (Fin 4) (Fin 4) ℂ := 1 - c • outerC w w
  have hUH : Uᴴ = U := by
    have hc_star : star c = c := by dsimp [c]; exact Complex.conj_ofReal _
    have ho_herm : (outerC w w)ᴴ = outerC w w := by
      ext i j; simp [outerC, Matrix.conjTranspose_apply, star_mul', mul_comm]
    dsimp [U]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      hc_star, ho_herm]
  have hUU : U * U = 1 := by
    have hc_mul : c * (star w ⬝ᵥ w) = 2 := by
      rw [hw_sq]; dsimp [c]; push_cast; field_simp [hw_pos.ne']
    ext i j
    simp only [U, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have houter : (outerC w w * outerC w w) i j = (star w ⬝ᵥ w) * (outerC w w i j) := by
      simp only [Matrix.mul_apply, outerC, Matrix.of_apply, dotProduct, Pi.star_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [houter]
    calc (if i = j then (1 : ℂ) else 0) - c * outerC w w i j -
          c * (outerC w w i j - c * ((star w ⬝ᵥ w) * outerC w w i j))
        = (if i = j then (1 : ℂ) else 0) - 2 * c * outerC w w i j +
            c * (c * (star w ⬝ᵥ w)) * outerC w w i j := by ring
      _ = (if i = j then (1 : ℂ) else 0) - 2 * c * outerC w w i j + c * 2 * outerC w w i j := by
          rw [hc_mul]
      _ = if i = j then 1 else 0 := by ring
  have hUv : U *ᵥ v = α • e0 := by
    have hwv : star w ⬝ᵥ v = ((1 + ‖v 0‖ : ℝ) : ℂ) := by
      have he0v : star e0 ⬝ᵥ v = v 0 := by simp [e0, dotProduct, Fin.sum_univ_four]
      calc star (v - α • e0) ⬝ᵥ v = star v ⬝ᵥ v - star α * (star e0 ⬝ᵥ v) := by
            simp [star_sub, star_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
        _ = 1 - (-((‖v 0‖ : ℝ) : ℂ)) := by rw [hv_self, he0v, hα_v0]
        _ = ((1 + ‖v 0‖ : ℝ) : ℂ) := by push_cast; ring
    have hc_wv : c * (star w ⬝ᵥ v) = 1 := by
      rw [hwv]; dsimp [c]; push_cast; field_simp [hw_pos.ne']
    ext i
    have hmv : (outerC w w *ᵥ v) i = w i * (star w ⬝ᵥ v) := by
      simp only [Matrix.mulVec, dotProduct, outerC, Matrix.of_apply, Pi.star_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp only [U, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hmv]
    calc v i - c * (w i * (star w ⬝ᵥ v)) = v i - (c * (star w ⬝ᵥ v)) * w i := by ring
      _ = v i - 1 * (v i - α * e0 i) := by rw [hc_wv]; simp [w]
      _ = α * e0 i := by ring
  have hUe0 : U *ᵥ (α • e0) = v := by
    rw [← hUv, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have htr : Matrix.trace (Uᴴ * ρ * U) = Matrix.trace ρ := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUH, hUU, Matrix.one_mul]
  have htr_sum : (Matrix.trace (Uᴴ * ρ * U)).re =
      ∑ k : Fin 4, (star (U *ᵥ (Pi.single k 1 : Fin 4 → ℂ)) ⬝ᵥ
        (ρ *ᵥ (U *ᵥ (Pi.single k 1 : Fin 4 → ℂ)))).re := by
    unfold Matrix.trace
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiag : (Uᴴ * ρ * U) k k =
        star (Pi.single k (1 : ℂ) : Fin 4 → ℂ) ⬝ᵥ
          ((Uᴴ * ρ * U) *ᵥ (Pi.single k (1 : ℂ) : Fin 4 → ℂ)) := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [Matrix.diag_apply, hdiag, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, ← Matrix.mulVec_mulVec]
  have h0_le : (star (U *ᵥ e0) ⬝ᵥ (ρ *ᵥ (U *ᵥ e0))).re ≤ (Matrix.trace ρ).re := by
    rw [← htr, htr_sum]
    exact Finset.single_le_sum
      (f := fun k : Fin 4 =>
        (star (U *ᵥ (Pi.single k (1 : ℂ) : Fin 4 → ℂ)) ⬝ᵥ
          (ρ *ᵥ (U *ᵥ (Pi.single k (1 : ℂ) : Fin 4 → ℂ)))).re)
      (fun k _ => hpsd _) (Finset.mem_univ (0 : Fin 4))
  have hv_eq_e0 : (star v ⬝ᵥ (ρ *ᵥ v)).re = (star (U *ᵥ e0) ⬝ᵥ (ρ *ᵥ (U *ᵥ e0))).re := by
    have h1 : v = α • (U *ᵥ e0) := by rw [← Matrix.mulVec_smul, hUe0]
    rw [h1, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, hα_norm, one_mul]
  rw [← hv_eq_e0] at h0_le
  have hv_z : (star v ⬝ᵥ (ρ *ᵥ v)).re = (star z ⬝ᵥ (ρ *ᵥ z)).re / cNormSq z := by
    rw [hv_def, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    have hscale : (((1 / nrm : ℝ) : ℂ) * (((1 / nrm : ℝ) : ℂ) * (star z ⬝ᵥ (ρ *ᵥ z)))) =
        (((1 / nrm ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ (ρ *ᵥ z))) := by
      push_cast; ring
    rw [hscale, Complex.re_ofReal_mul, hnrm_sq]
    ring
  rw [hv_z] at h0_le
  exact (div_le_iff₀ hz_pos).mp h0_le

/-- **Canonical `ℝ^8 → ℂ^4` Gleason Density Matrix Lift (Closing Audit CF Blocker #2):**
every `J8`-commuting real symmetric PSD trace-`1` matrix `M` (`Mᵀ = M`, `M * J8 = J8 * M`,
`∀ u, 0 ≤ u ⬝ᵥ (M *ᵥ u)`, `Matrix.trace M = 1`) induces:
- `cplxOpOfM M` (Hermitian, PSD, `Tr = 1 / 2`, quadratic form `= x ⬝ᵥ M x`);
- `rhoOfM M = 2 • cplxOpOfM M` (Hermitian `(rhoOfM M)ᴴ = rhoOfM M`, complex PSD
  `(rhoOfM M).PosSemidef` with `0 ≤ (star z ⬝ᵥ (rhoOfM M *ᵥ z)).re ≤ cNormSq z` and `.im = 0`,
  unit trace `Matrix.trace (rhoOfM M) = 1`, and `(star z ⬝ᵥ (rhoOfM M *ᵥ z)).re = 2 * (x ⬝ᵥ M x)`). -/
theorem real_to_complex_gleason_density_lift (M : Matrix (Fin 8) (Fin 8) ℝ)
    (hMs : Mᵀ = M) (hMJ : M * J8 = J8 * M)
    (hMpsd : ∀ u : Fin 8 → ℝ, 0 ≤ u ⬝ᵥ (M *ᵥ u)) (hMtr : Matrix.trace M = 1) :
    (cplxOpOfM M)ᴴ = cplxOpOfM M ∧
    Matrix.trace (cplxOpOfM M) = (1 / 2 : ℂ) ∧
    (cplxOpOfM M).PosSemidef ∧
    (rhoOfM M)ᴴ = rhoOfM M ∧
    Matrix.trace (rhoOfM M) = 1 ∧
    (rhoOfM M).PosSemidef ∧
    (∀ z : Fin 4 → ℂ,
      0 ≤ (star z ⬝ᵥ (rhoOfM M *ᵥ z)).re ∧
      (star z ⬝ᵥ (rhoOfM M *ᵥ z)).im = 0 ∧
      (star z ⬝ᵥ (rhoOfM M *ᵥ z)).re ≤ cNormSq z ∧
      (star z ⬝ᵥ (rhoOfM M *ᵥ z)).re =
        2 * (real8ToComplex4.symm z ⬝ᵥ (M *ᵥ real8ToComplex4.symm z))) ∧
    (∀ L : Fin 120,
      bornWeight M L = (1 / 2 : ℝ) * (star (real8ToComplex4 (eLine L)) ⬝ᵥ
        (rhoOfM M *ᵥ real8ToComplex4 (eLine L))).re ∧
      bornWeight M L ≤ 1 / 2) := by
  have hp := (J8_comm_iff M).mp hMJ
  have hMs_entry : ∀ a b : Fin 8, M a b = M b a := fun a b =>
    (congrFun (congrFun hMs a) b).symm
  have hodd_diag0 : ∀ k : Fin 4, M (oddIdx k) (evenIdx k) = 0 := fun k => by
    have h1 := (hp k k).2
    have h2 := hMs_entry (evenIdx k) (oddIdx k)
    linarith
  have hc_herm : (cplxOpOfM M)ᴴ = cplxOpOfM M := by
    ext k l
    simp only [Matrix.conjTranspose_apply, cplxOpOfM, Matrix.of_apply, Complex.star_def,
      map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    apply Complex.ext
    · simp; exact hMs_entry (evenIdx l) (evenIdx k)
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.neg_re,
        Complex.I_re, Complex.neg_im, Complex.I_im, Complex.ofReal_re, zero_mul,
        neg_zero, zero_add]
      have h1 := hMs_entry (oddIdx l) (evenIdx k)
      have h2 := (hp k l).2
      linarith
  have htr_sum : ∑ k : Fin 4, M (evenIdx k) (evenIdx k) = 1 / 2 := by
    have htr8 : Matrix.trace M = ∑ k : Fin 4, (M (evenIdx k) (evenIdx k) + M (oddIdx k) (oddIdx k)) := by
      simp only [Matrix.trace, Matrix.diag_apply, sum_univ_eight_pairs]
    have hsame : ∀ k : Fin 4, M (evenIdx k) (evenIdx k) + M (oddIdx k) (oddIdx k) =
        2 * M (evenIdx k) (evenIdx k) := fun k => by
      rw [← (hp k k).1]; ring
    simp_rw [hsame, ← Finset.mul_sum] at htr8
    linarith
  have hc_tr : Matrix.trace (cplxOpOfM M) = (1 / 2 : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, cplxOpOfM, Matrix.of_apply, hodd_diag0,
      Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_sum, htr_sum]
    push_cast; norm_num
  have hc_quad : ∀ z : Fin 4 → ℂ,
      star z ⬝ᵥ (cplxOpOfM M *ᵥ z) =
        ((real8ToComplex4.symm z ⬝ᵥ (M *ᵥ real8ToComplex4.symm z) : ℝ) : ℂ) := by
    intro z
    let x := real8ToComplex4.symm z
    have hzx : real8ToComplex4 x = z := LinearEquiv.apply_symm_apply real8ToComplex4 z
    have hc_mv : cplxOpOfM M *ᵥ z = real8ToComplex4 (M *ᵥ x) := by
      rw [← hzx, cplxOpOfM_mulVec hMJ x]
    have him_skew : x ⬝ᵥ (J8 *ᵥ (M *ᵥ x)) = 0 := by
      have hskew : (J8 * M)ᵀ = -(J8 * M) := by
        rw [Matrix.transpose_mul, hMs, J8_transpose, Matrix.mul_neg, hMJ]
      have h1 : x ⬝ᵥ (J8 *ᵥ (M *ᵥ x)) = (x ᵥ* (J8 * M)ᵀ) ⬝ᵥ x := by
        rw [Matrix.mulVec_mulVec, dotProduct_comm, Matrix.vecMul_transpose]
      have h2 : x ⬝ᵥ (J8 *ᵥ (M *ᵥ x)) = -(x ⬝ᵥ (J8 *ᵥ (M *ᵥ x))) := by
        calc x ⬝ᵥ (J8 *ᵥ (M *ᵥ x))
            = (x ᵥ* (-(J8 * M))) ⬝ᵥ x := by rw [h1, hskew]
          _ = -((x ᵥ* (J8 * M)) ⬝ᵥ x) := by rw [Matrix.vecMul_neg, neg_dotProduct]
          _ = -(x ⬝ᵥ ((J8 * M) *ᵥ x)) := by rw [← Matrix.dotProduct_mulVec]
          _ = -(x ⬝ᵥ (J8 *ᵥ (M *ᵥ x))) := by rw [← Matrix.mulVec_mulVec]
      linarith
    rw [hc_mv, ← hzx, cInner_real8ToComplex4, him_skew]
    simp
  have hc_psd : (cplxOpOfM M).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hc_herm fun z => ?_
    rw [hc_quad z, RCLike.nonneg_iff]
    exact ⟨by simpa using hMpsd (real8ToComplex4.symm z), by simp⟩
  have hr_herm : (rhoOfM M)ᴴ = rhoOfM M := by
    simp [rhoOfM, Matrix.conjTranspose_smul, hc_herm]
  have hr_tr : Matrix.trace (rhoOfM M) = 1 := by
    rw [rhoOfM, Matrix.trace_smul, hc_tr, smul_eq_mul]
    norm_num
  have hr_quad : ∀ z : Fin 4 → ℂ,
      star z ⬝ᵥ (rhoOfM M *ᵥ z) =
        ((2 * (real8ToComplex4.symm z ⬝ᵥ (M *ᵥ real8ToComplex4.symm z)) : ℝ) : ℂ) := by
    intro z
    rw [rhoOfM, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hc_quad z]
    push_cast; ring
  have hr_psd_re : ∀ z : Fin 4 → ℂ, 0 ≤ (star z ⬝ᵥ (rhoOfM M *ᵥ z)).re := fun z => by
    rw [hr_quad z, Complex.ofReal_re]
    exact mul_nonneg (by norm_num) (hMpsd (real8ToComplex4.symm z))
  have hr_psd : (rhoOfM M).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hr_herm fun z => ?_
    rw [hr_quad z, RCLike.nonneg_iff]
    exact ⟨by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hMpsd (real8ToComplex4.symm z)),
      by simp⟩
  have hr_ub : ∀ z : Fin 4 → ℂ, (star z ⬝ᵥ (rhoOfM M *ᵥ z)).re ≤ cNormSq z := fun z => by
    have hb := complex4_householder_trace_bound (rhoOfM M) hr_herm hr_psd_re z
    rw [hr_tr, Complex.one_re, one_mul] at hb
    exact hb
  have hlines : ∀ L : Fin 120,
      bornWeight M L = (1 / 2 : ℝ) * (star (real8ToComplex4 (eLine L)) ⬝ᵥ
        (rhoOfM M *ᵥ real8ToComplex4 (eLine L))).re ∧
      bornWeight M L ≤ 1 / 2 := by
    intro L
    have hline_unit : cNormSq (real8ToComplex4 (eLine L)) = 1 := by
      rw [cNormSq_real8ToComplex4, eLine_unit]
    have hre : (star (real8ToComplex4 (eLine L)) ⬝ᵥ
        (rhoOfM M *ᵥ real8ToComplex4 (eLine L))).re = 2 * bornWeight M L := by
      rw [hr_quad, Complex.ofReal_re, LinearEquiv.symm_apply_apply, bornWeight]
    have hle := hr_ub (real8ToComplex4 (eLine L))
    rw [hline_unit, hre] at hle
    exact ⟨by linarith, by linarith⟩
  refine ⟨hc_herm, hc_tr, hc_psd, hr_herm, hr_tr, hr_psd, fun z => ?_, hlines⟩
  refine ⟨hr_psd_re z, ?_, hr_ub z, ?_⟩ <;> rw [hr_quad z] <;> simp

/-- Rank-1 complex pure-state density matrix `outerC ψ ψ = |ψ⟩⟨ψ|` on `ℂ^4`. -/
def pureStateDensity (ψ : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  outerC ψ ψ

/-- Exact Cauchy-Schwarz inequality on `Fin 4 → ℂ`: `‖star φ ⬝ᵥ ψ‖ ^ 2 ≤ cNormSq φ * cNormSq ψ`. -/
theorem cauchy_schwarz_fin4 (φ ψ : Fin 4 → ℂ) :
    ‖star φ ⬝ᵥ ψ‖ ^ 2 ≤ cNormSq φ * cNormSq ψ := by
  by_cases hψ : ψ = 0
  · subst hψ; simp [cNormSq]
  have hψ_pos : 0 < cNormSq ψ := cNormSq_pos_of_ne_zero hψ
  let ip : ℂ := cInner ψ φ
  have hip_conj : star ip = cInner φ ψ := (cInner_conj_symm ψ φ).symm
  let a : ℂ := ((cNormSq ψ : ℝ) : ℂ)
  let w : Fin 4 → ℂ := a • φ - ip • ψ
  have hw_expand : ((cNormSq w : ℝ) : ℂ) =
      ((cNormSq ψ * (cNormSq ψ * cNormSq φ - ‖star φ ⬝ᵥ ψ‖ ^ 2) : ℝ) : ℂ) := by
    rw [← cInner_self_eq]
    have h1 : cInner w w = a ^ 2 * cInner φ φ - a * ip * cInner φ ψ -
        star ip * a * cInner ψ φ + (star ip * ip) * cInner ψ ψ := by
      have ha_star : star a = a := Complex.conj_ofReal _
      dsimp [w]
      simp only [cInner_sub_left, cInner_sub_right, cInner_smul_left, cInner_smul_right, ha_star]
      simp only [Complex.star_def]
      ring
    have h2 : cInner φ φ = ((cNormSq φ : ℝ) : ℂ) := cInner_self_eq φ
    have h3 : cInner ψ ψ = a := cInner_self_eq ψ
    have h4 : cInner ψ φ = ip := rfl
    have h5 : cInner φ ψ = star ip := hip_conj.symm
    have h6 : star ip * ip = ((‖star φ ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ) := by
      have hfp : cInner φ ψ = star φ ⬝ᵥ ψ := rfl
      calc star ip * ip = star (star ip) * star ip := by rw [star_star, mul_comm]
        _ = ((Complex.normSq (star ip) : ℝ) : ℂ) := by
            rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
        _ = ((‖star φ ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ) := by
            rw [hip_conj, hfp, Complex.normSq_eq_norm_sq]
    rw [h1, h2, h3, h4, h5]
    calc a ^ 2 * ((cNormSq φ : ℝ) : ℂ) - a * ip * star ip - star ip * a * ip +
          star ip * ip * a
        = a * (a * ((cNormSq φ : ℝ) : ℂ) - star ip * ip) := by ring
      _ = ((cNormSq ψ * (cNormSq ψ * cNormSq φ - ‖star φ ⬝ᵥ ψ‖ ^ 2) : ℝ) : ℂ) := by
          rw [h6]; dsimp [a]; push_cast; ring
  have hre : cNormSq w = cNormSq ψ * (cNormSq ψ * cNormSq φ - ‖star φ ⬝ᵥ ψ‖ ^ 2) :=
    Complex.ofReal_injective hw_expand
  have hnn : 0 ≤ cNormSq ψ * (cNormSq ψ * cNormSq φ - ‖star φ ⬝ᵥ ψ‖ ^ 2) := by
    rw [← hre]; exact cNormSq_nonneg w
  have hdiff : 0 ≤ cNormSq ψ * cNormSq φ - ‖star φ ⬝ᵥ ψ‖ ^ 2 :=
    (mul_nonneg_iff_of_pos_left hψ_pos).mp hnn
  linarith

/-- Any `ℂ`-orthonormal `4`-frame `B : Fin 4 → (Fin 4 → ℂ)` lifts to an `ℝ`-orthonormal `8`-frame
`realFrameOfCplxFrame B` in `ℝ^8` (`{B_0, I B_0, ..., B_3, I B_3}`). -/
noncomputable def realFrameOfCplxFrame (B : Fin 4 → (Fin 4 → ℂ)) : Fin 8 → (Fin 8 → ℝ) :=
  fun i =>
    if i.1 % 2 = 0 then real8ToComplex4.symm (B ⟨i.1 / 2, by omega⟩)
    else real8ToComplex4.symm (Complex.I • B ⟨i.1 / 2, by omega⟩)

/-- Every `ℂ`-orthonormal `4`-frame lifts to an `ℝ`-orthonormal `8`-frame and normalizes every
Hermitian trace-`1` complex density matrix `ρ` (`∑ a, (star (B a) ⬝ᵥ (ρ *ᵥ B a)).re = 1`). -/
theorem cplx_frame_properties (B : Fin 4 → (Fin 4 → ℂ))
    (hB : ∀ a b : Fin 4, star (B a) ⬝ᵥ B b = if a = b then 1 else 0) :
    (∀ i j : Fin 8, realFrameOfCplxFrame B i ⬝ᵥ realFrameOfCplxFrame B j = if i = j then 1 else 0) ∧
    (∀ ρ : Matrix (Fin 4) (Fin 4) ℂ, ρᴴ = ρ → Matrix.trace ρ = 1 →
      ∑ a : Fin 4, (star (B a) ⬝ᵥ (ρ *ᵥ B a)).re = 1) := by
  have hortho : ∀ i j : Fin 8,
      realFrameOfCplxFrame B i ⬝ᵥ realFrameOfCplxFrame B j = if i = j then 1 else 0 := by
    have hdot : ∀ x y : Fin 8 → ℝ, x ⬝ᵥ y = (star (real8ToComplex4 x) ⬝ᵥ real8ToComplex4 y).re := by
      intro x y
      have h := congrArg Complex.re (cInner_real8ToComplex4 x y)
      simpa using h.symm
    have hrf_even : ∀ a : Fin 4, real8ToComplex4 (realFrameOfCplxFrame B (evenIdx a)) = B a := by
      intro a
      have h0 : (evenIdx a).1 % 2 = 0 := by simp [evenIdx]
      have hd : (evenIdx a).1 / 2 = a.1 := by dsimp [evenIdx]; omega
      simp [realFrameOfCplxFrame, h0, hd]
    have hrf_odd : ∀ a : Fin 4,
        real8ToComplex4 (realFrameOfCplxFrame B (oddIdx a)) = Complex.I • B a := by
      intro a
      have h1 : (oddIdx a).1 % 2 ≠ 0 := by simp [oddIdx]
      have hd : (oddIdx a).1 / 2 = a.1 := by dsimp [oddIdx]; omega
      simp [realFrameOfCplxFrame, h1, hd]
    intro i j
    rw [hdot]
    rcases fin8_eq_pair i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases fin8_eq_pair j with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [hrf_even a, hrf_even b, hB a b]
      by_cases h : a = b
      · simp [h]
      · have hne : evenIdx a ≠ evenIdx b := fun h1 => h (Fin.ext (by
          have := congrArg Fin.val h1; simp [evenIdx] at this; omega))
        simp [h, hne]
    · rw [hrf_even a, hrf_odd b, dotProduct_smul, smul_eq_mul, hB a b]
      have hne : evenIdx a ≠ oddIdx b := by simp [evenIdx, oddIdx, Fin.ext_iff]; omega
      rw [ite_eq_right hne]
      by_cases h : a = b <;> simp [h]
    · rw [hrf_odd a, hrf_even b, star_smul, smul_dotProduct, smul_eq_mul, hB a b,
        Complex.star_def, Complex.conj_I]
      have hne : oddIdx a ≠ evenIdx b := by simp [evenIdx, oddIdx, Fin.ext_iff]; omega
      rw [ite_eq_right hne]
      by_cases h : a = b <;> simp [h]
    · rw [hrf_odd a, hrf_odd b, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, hB a b, Complex.star_def, Complex.conj_I]
      have hI : (-Complex.I) * (Complex.I * (if a = b then (1 : ℂ) else 0)) =
          if a = b then 1 else 0 := by
        by_cases h : a = b <;> simp [h, Complex.I_mul_I]
      rw [hI]
      by_cases h : a = b
      · simp [h]
      · have hne : oddIdx a ≠ oddIdx b := fun h1 => h (Fin.ext (by
          have := congrArg Fin.val h1; simp [oddIdx] at this; omega))
        simp [h, hne]
  refine ⟨hortho, fun ρ _ htr => ?_⟩
  let U : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i a => B a i
  have hUU : Uᴴ * U = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
    exact hB a b
  have hUUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
  have htrU : Matrix.trace (Uᴴ * ρ * U) = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUr, Matrix.one_mul, htr]
  have hdiag : ∀ a : Fin 4, (Uᴴ * ρ * U) a a = star (B a) ⬝ᵥ (ρ *ᵥ B a) := fun a => by
    have hBa : U *ᵥ (Pi.single a (1 : ℂ) : Fin 4 → ℂ) = B a := by
      ext i; simp [U, Matrix.mulVec, dotProduct, Pi.single_apply]
    have h1 : (Uᴴ * ρ * U) a a =
        star (Pi.single a (1 : ℂ) : Fin 4 → ℂ) ⬝ᵥ
          ((Uᴴ * ρ * U) *ᵥ (Pi.single a (1 : ℂ) : Fin 4 → ℂ)) := by
      rw [dotProduct]
      simp_rw [Pi.star_apply, Pi.single_apply]
      rw [Finset.sum_eq_single a]
      · simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      · intro b _ hba; simp [hba]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec, ← Matrix.mulVec_mulVec, hBa]
  have hsum : (∑ a : Fin 4, star (B a) ⬝ᵥ (ρ *ᵥ B a)) = 1 := by
    rw [← htrU]
    unfold Matrix.trace
    exact Finset.sum_congr rfl fun a _ => (hdiag a).symm
  have hre := congrArg Complex.re hsum
  simpa [Complex.re_sum] using hre

/-- **Pure-State Complex Born Rule `|⟨φ|ψ⟩|^2` and Real `E_8` Gleason Lift:**
for ANY unit vector `ψ : Fin 4 → ℂ` (`cNormSq ψ = 1`):
1. `pureStateDensity ψ := outerC ψ ψ` is Hermitian, complex PSD, and trace-`1`;
2. For EVERY `φ : Fin 4 → ℂ`, `(star φ ⬝ᵥ (pureStateDensity ψ *ᵥ φ)).re = ‖star φ ⬝ᵥ ψ‖ ^ 2`
   and `.im = 0`, satisfying `0 ≤ ‖star φ ⬝ᵥ ψ‖ ^ 2 ≤ cNormSq φ` (`≤ 1` on unit `φ`);
3. `M_ψ := realDensityOfRho (pureStateDensity ψ)` is `J8`-commuting, real symmetric, PSD, trace-`1`,
   lifts back to `rhoOfM M_ψ = pureStateDensity ψ`, gives exact Gleason weights on ALL `120` `E_8`
   lines (`2 * bornWeight M_ψ L = ‖star (real8ToComplex4 (eLine L)) ⬝ᵥ ψ‖ ^ 2`), and is the
   UNIQUE matrix representing `f_ψ := bornWeight M_ψ` via `E8_discrete_gleason_allFrames`. -/
theorem pureState_born_rule_and_E8_lift (ψ : Fin 4 → ℂ) (hψ : cNormSq ψ = 1) :
    (pureStateDensity ψ)ᴴ = pureStateDensity ψ ∧
    Matrix.trace (pureStateDensity ψ) = 1 ∧
    (pureStateDensity ψ).PosSemidef ∧
    (∀ φ : Fin 4 → ℂ,
      star φ ⬝ᵥ (pureStateDensity ψ *ᵥ φ) = ((‖star φ ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ) ∧
      (star φ ⬝ᵥ (pureStateDensity ψ *ᵥ φ)).re = ‖star φ ⬝ᵥ ψ‖ ^ 2 ∧
      (star φ ⬝ᵥ (pureStateDensity ψ *ᵥ φ)).im = 0 ∧
      0 ≤ ‖star φ ⬝ᵥ ψ‖ ^ 2 ∧ ‖star φ ⬝ᵥ ψ‖ ^ 2 ≤ cNormSq φ) ∧
    (let M_ψ := realDensityOfRho (pureStateDensity ψ)
     M_ψᵀ = M_ψ ∧ M_ψ * J8 = J8 * M_ψ ∧ Matrix.trace M_ψ = 1 ∧ M_ψ.PosSemidef ∧
     rhoOfM M_ψ = pureStateDensity ψ ∧
     (∀ u : Fin 8 → ℝ, 0 ≤ u ⬝ᵥ (M_ψ *ᵥ u) ∧ u ⬝ᵥ (M_ψ *ᵥ u) ≤ u ⬝ᵥ u) ∧
     (∀ L : Fin 120,
       2 * bornWeight M_ψ L = ‖star (real8ToComplex4 (eLine L)) ⬝ᵥ ψ‖ ^ 2) ∧
     (∀ F : Fin 8 → Fin 120, IsE8OrthoFrame F → ∑ k : Fin 8, bornWeight M_ψ (F k) = 1) ∧
     (∃! M' : Matrix (Fin 8) (Fin 8) ℝ,
       M'ᵀ = M' ∧ Matrix.trace M' = 1 ∧ ∀ L : Fin 120, bornWeight M_ψ L = bornWeight M' L)) := by
  have hH : (pureStateDensity ψ)ᴴ = pureStateDensity ψ := by
    ext i j
    simp [pureStateDensity, outerC, Matrix.conjTranspose_apply, star_mul', mul_comm]
  have hTr : Matrix.trace (pureStateDensity ψ) = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, pureStateDensity, outerC, Matrix.of_apply]
    have hs : ∑ k : Fin 4, ψ k * star (ψ k) = cInner ψ ψ := by
      unfold cInner
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hs, cInner_self_eq, hψ]
    norm_num
  have hBorn : ∀ φ : Fin 4 → ℂ,
      star φ ⬝ᵥ (pureStateDensity ψ *ᵥ φ) = ((‖star φ ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ) := by
    intro φ
    have hmv : ∀ i : Fin 4, (pureStateDensity ψ *ᵥ φ) i = ψ i * (star ψ ⬝ᵥ φ) := fun i => by
      simp only [Matrix.mulVec, dotProduct, pureStateDensity, outerC, Matrix.of_apply, Pi.star_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hmul : star φ ⬝ᵥ (pureStateDensity ψ *ᵥ φ) = (star φ ⬝ᵥ ψ) * (star ψ ⬝ᵥ φ) := by
      simp only [dotProduct, Pi.star_apply, hmv]
      calc ∑ i : Fin 4, star (φ i) * (ψ i * ∑ x : Fin 4, star (ψ x) * φ x)
          = ∑ i : Fin 4, (star (φ i) * ψ i) * ∑ x : Fin 4, star (ψ x) * φ x := by
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin 4, star (φ i) * ψ i) * ∑ x : Fin 4, star (ψ x) * φ x :=
            (Finset.sum_mul _ _ _).symm
    have hconj : star (star φ ⬝ᵥ ψ) = star ψ ⬝ᵥ φ := by
      change star (cInner φ ψ) = cInner ψ φ
      exact (cInner_conj_symm φ ψ).symm
    rw [hmul, ← hconj, mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  have hPSD : (pureStateDensity ψ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun φ => ?_
    rw [hBorn φ, RCLike.nonneg_iff]
    refine ⟨?_, ?_⟩
    · change 0 ≤ ((‖star φ ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]
      exact sq_nonneg _
    · change ((‖star φ ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ).im = 0
      rw [Complex.ofReal_im]
  have hCS : ∀ φ : Fin 4 → ℂ, 0 ≤ ‖star φ ⬝ᵥ ψ‖ ^ 2 ∧ ‖star φ ⬝ᵥ ψ‖ ^ 2 ≤ cNormSq φ := fun φ => by
    refine ⟨sq_nonneg _, ?_⟩
    have h := cauchy_schwarz_fin4 φ ψ
    rwa [hψ, mul_one] at h
  let M_ψ : Matrix (Fin 8) (Fin 8) ℝ := realDensityOfRho (pureStateDensity ψ)
  have hp := realMatOfCplx_props ((1 / 2 : ℂ) • pureStateDensity ψ)
  have hMJ : M_ψ * J8 = J8 * M_ψ := hp.1
  have hMs : M_ψᵀ = M_ψ := hp.2.2.1 (by simp [Matrix.conjTranspose_smul, hH])
  have hMtr : Matrix.trace M_ψ = 1 := by
    dsimp [M_ψ, realDensityOfRho]
    rw [hp.2.2.2, Matrix.trace_smul, hTr, smul_eq_mul, mul_one,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    norm_num
  have hMrho : rhoOfM M_ψ = pureStateDensity ψ := by
    dsimp [M_ψ, realDensityOfRho, rhoOfM]
    rw [hp.2.1, smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul]
  have hMquad : ∀ u : Fin 8 → ℝ,
      u ⬝ᵥ (M_ψ *ᵥ u) = (1 / 2 : ℝ) * ‖star (real8ToComplex4 u) ⬝ᵥ ψ‖ ^ 2 := by
    intro u
    have hc : star (real8ToComplex4 u) ⬝ᵥ (cplxOpOfM M_ψ *ᵥ real8ToComplex4 u) =
        ((u ⬝ᵥ (M_ψ *ᵥ u) : ℝ) : ℂ) := by
      rw [cplxOpOfM_mulVec hMJ u, cInner_real8ToComplex4]
      have hskew : (J8 * M_ψ)ᵀ = -(J8 * M_ψ) := by
        rw [Matrix.transpose_mul, hMs, J8_transpose, Matrix.mul_neg, hMJ]
      have him : u ⬝ᵥ (J8 *ᵥ (M_ψ *ᵥ u)) = 0 := by
        have h1 : u ⬝ᵥ (J8 *ᵥ (M_ψ *ᵥ u)) = (u ᵥ* (J8 * M_ψ)ᵀ) ⬝ᵥ u := by
          rw [Matrix.mulVec_mulVec, dotProduct_comm, Matrix.vecMul_transpose]
        have h2 : u ⬝ᵥ (J8 *ᵥ (M_ψ *ᵥ u)) = -(u ⬝ᵥ (J8 *ᵥ (M_ψ *ᵥ u))) := by
          calc u ⬝ᵥ (J8 *ᵥ (M_ψ *ᵥ u))
              = (u ᵥ* (-(J8 * M_ψ))) ⬝ᵥ u := by rw [h1, hskew]
            _ = -((u ᵥ* (J8 * M_ψ)) ⬝ᵥ u) := by rw [Matrix.vecMul_neg, neg_dotProduct]
            _ = -(u ⬝ᵥ ((J8 * M_ψ) *ᵥ u)) := by rw [← Matrix.dotProduct_mulVec]
            _ = -(u ⬝ᵥ (J8 *ᵥ (M_ψ *ᵥ u))) := by rw [← Matrix.mulVec_mulVec]
        linarith
      rw [him]; simp
    have hre := congrArg Complex.re hc
    have hcp : cplxOpOfM M_ψ = (1 / 2 : ℂ) • pureStateDensity ψ := hp.2.1
    rw [hcp, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hBorn] at hre
    simp only [Complex.ofReal_re] at hre
    have hcast : (1 / 2 : ℂ) * ((‖star (real8ToComplex4 u) ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ) =
        (((1 / 2 : ℝ) * ‖star (real8ToComplex4 u) ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re] at hre
    exact hre.symm
  have hMquad_b : ∀ u : Fin 8 → ℝ, 0 ≤ u ⬝ᵥ (M_ψ *ᵥ u) ∧ u ⬝ᵥ (M_ψ *ᵥ u) ≤ u ⬝ᵥ u := by
    intro u
    rw [hMquad u]
    obtain ⟨h0, hle⟩ := hCS (real8ToComplex4 u)
    rw [cNormSq_real8ToComplex4 u] at hle
    have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    exact ⟨by positivity, by nlinarith⟩
  have hMpsd : M_ψ.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by simpa [Matrix.IsHermitian] using hMs) fun u => ?_
    simpa using (hMquad_b u).1
  have hlines : ∀ L : Fin 120,
      2 * bornWeight M_ψ L = ‖star (real8ToComplex4 (eLine L)) ⬝ᵥ ψ‖ ^ 2 := fun L => by
    unfold bornWeight
    rw [hMquad (eLine L)]
    ring
  have hframes : ∀ F : Fin 8 → Fin 120, IsE8OrthoFrame F → ∑ k : Fin 8, bornWeight M_ψ (F k) = 1 :=
    fun F hF => by rw [bornWeight_frame_sum M_ψ F hF, hMtr]
  have huniq : ∃! M' : Matrix (Fin 8) (Fin 8) ℝ,
      M'ᵀ = M' ∧ Matrix.trace M' = 1 ∧ ∀ L : Fin 120, bornWeight M_ψ L = bornWeight M' L :=
    (E8_discrete_gleason_allFrames (bornWeight M_ψ)).mp hframes
  refine ⟨hH, hTr, hPSD, fun φ => ⟨hBorn φ, ?_, ?_, hCS φ⟩, ?_⟩
  · rw [hBorn φ, Complex.ofReal_re]
  · rw [hBorn φ, Complex.ofReal_im]
  · exact ⟨hMs, hMJ, hMtr, hMpsd, hMrho, hMquad_b, hlines, hframes, huniq⟩

/-- The four positive Coxeter exponents `{1, 7, 11, 13}` of `E_8` (`MtWire` eigenfrequencies mod `30`). -/
def coxeterMode4 : Fin 4 → ℤ := ![1, 7, 11, 13]

/-- Lifting `z : Fin 4 → ℂ` onto the `4` Coxeter modes `coxeterMode4` inside the `30`-tick coil. -/
noncomputable def coilLift (z : Fin 4 → ℂ) (t : Fin 30) : ℂ :=
  ∑ k : Fin 4, z k * coilMode (coxeterMode4 k) t

private lemma coxeterMode4_diff_ndvd :
    ∀ a b : Fin 4, a ≠ b → ¬ (30 ∣ (coxeterMode4 b - coxeterMode4 a)) := by
  decide

private lemma coilMode_sum_zero_loc {m : ℤ} (hm : ¬ (30 ∣ m)) :
    ∑ t : Fin 30, coilMode m t = 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / 30)
  have hmode : ∀ t : Fin 30, coilMode m t = z ^ t.1 := fun t => by
    dsimp [coilMode, z]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hmode]
  have hz30 : z ^ 30 = 1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    refine Complex.exp_eq_one_iff.mpr ⟨m, ?_⟩
    push_cast; ring
  have hzne : z ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have hmul : (m : ℂ) * (2 * Real.pi * Complex.I) =
        ((30 * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; linear_combination 30 * hn
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    exact hm ⟨n, Int.cast_injective (mul_right_cancel₀ hpi hmul)⟩
  have hgeom : ∀ (n : ℕ), (z - 1) * ∑ k ∈ Finset.range n, z ^ k = z ^ n - 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have h30 : (z - 1) * ∑ t : Fin 30, z ^ t.1 = 0 := by
    rw [Fin.sum_univ_eq_sum_range, hgeom 30, hz30, sub_self]
  exact (mul_eq_zero.mp h30).resolve_left (sub_ne_zero.mpr hzne)

/-- **Coil-to-`ℂ^4`-to-`ℝ^8` Parseval Bridge:** `coilAvg 2 (coilLift z) = cNormSq z`, proving
Parseval's `L^2` identity on the `4` orthogonal `Fin 30` modes `{1, 7, 11, 13}` (note that
`real8ToComplex4` uses the coordinate-pair complex structure `J8`, not the `MtWire` eigenplane
basis, since `MtWire * J8 != J8 * MtWire`). -/
theorem coilLift_coilAvg_two (z : Fin 4 → ℂ) :
    coilAvg 2 (coilLift z) = cNormSq z ∧
    (∀ x : Fin 8 → ℝ, coilAvg 2 (coilLift (real8ToComplex4 x)) = x ⬝ᵥ x) ∧
    (∀ L : Fin 120, coilAvg 2 (coilLift (real8ToComplex4 (eLine L))) = 1) := by
  have hortho : ∀ a b : Fin 4,
      ∑ t : Fin 30, star (coilMode (coxeterMode4 a) t) * coilMode (coxeterMode4 b) t =
        if a = b then (30 : ℂ) else 0 := by
    have hstar : ∀ m t, star (coilMode m t) = coilMode (-m) t := fun m t => by
      unfold coilMode
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, map_natCast]
      push_cast; ring
    have hmul : ∀ m₁ m₂ t, coilMode m₁ t * coilMode m₂ t = coilMode (m₁ + m₂) t := fun m₁ m₂ t => by
      unfold coilMode; rw [← Complex.exp_add]; congr 1; push_cast; ring
    intro a b
    have hterm : ∀ t : Fin 30,
        star (coilMode (coxeterMode4 a) t) * coilMode (coxeterMode4 b) t =
          coilMode (coxeterMode4 b - coxeterMode4 a) t := fun t => by
      rw [hstar, hmul]; congr 1; ring
    simp_rw [hterm]
    by_cases hab : a = b
    · subst hab
      simp [coilMode]
    · rw [ite_eq_right hab]
      exact coilMode_sum_zero_loc (coxeterMode4_diff_ndvd a b hab)
  have hmain : ∀ w : Fin 4 → ℂ, coilAvg 2 (coilLift w) = cNormSq w := by
    intro w
    unfold coilAvg
    have hrpow : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x => by simp
    simp_rw [hrpow]
    have hsumC : ((∑ t : Fin 30, ‖coilLift w t‖ ^ 2 : ℝ) : ℂ) =
        (30 : ℂ) * ((cNormSq w : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum]
      have hsq : ∀ t : Fin 30, ((‖coilLift w t‖ ^ 2 : ℝ) : ℂ) =
          star (coilLift w t) * coilLift w t := fun t => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
      simp_rw [hsq, coilLift, star_sum, star_mul']
      calc ∑ t : Fin 30, (∑ a : Fin 4, star (w a) * star (coilMode (coxeterMode4 a) t)) *
            (∑ b : Fin 4, w b * coilMode (coxeterMode4 b) t)
          = ∑ t : Fin 30, ∑ a : Fin 4, ∑ b : Fin 4,
              (star (w a) * w b) * (star (coilMode (coxeterMode4 a) t) * coilMode (coxeterMode4 b) t) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a : Fin 4, ∑ b : Fin 4, (star (w a) * w b) *
              (∑ t : Fin 30, star (coilMode (coxeterMode4 a) t) * coilMode (coxeterMode4 b) t) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ a : Fin 4, ∑ b : Fin 4, (star (w a) * w b) * (if a = b then (30 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hortho a b]
        _ = (30 : ℂ) * cInner w w := by
            simp only [cInner, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single a]
            · simp; ring
            · intro b _ hba; simp [Ne.symm hba]
            · intro ha; exact (ha (Finset.mem_univ a)).elim
        _ = (30 : ℂ) * ((cNormSq w : ℝ) : ℂ) := by rw [cInner_self_eq]
    have hre := congrArg Complex.re hsumC
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have h30 : ((30 : ℂ).re) = 30 := by norm_num
    rw [h30] at hre
    rw [hre]
    ring
  refine ⟨hmain z, fun x => by rw [hmain, cNormSq_real8ToComplex4], fun L => ?_⟩
  rw [hmain, cNormSq_real8ToComplex4, eLine_unit]

/-! ## §3 Operational `N`-Trial Relative-Frequency Concentration (Multinomial `L^2` Typicality) -/

/-- Exact `N`-trial Born branch weight `∏ t, p (ω t)` on outcome sequences `ω : Fin N → Fin m`. -/
def branchWeight {m N : ℕ} (p : Fin m → ℝ) (ω : Fin N → Fin m) : ℝ :=
  ∏ t : Fin N, p (ω t)

/-- Empirical occurrence count of outcome `k : Fin m` in `N`-trial sequence `ω : Fin N → Fin m`. -/
def empCount {m N : ℕ} (ω : Fin N → Fin m) (k : Fin m) : ℕ :=
  (Finset.univ.filter fun t : Fin N => ω t = k).card

/-- Empirical relative frequency `empCount ω k / N` of outcome `k` in `N` trials. -/
noncomputable def empFreq {m N : ℕ} (ω : Fin N → Fin m) (k : Fin m) : ℝ :=
  (empCount ω k : ℝ) / (N : ℝ)

private lemma piFin_prod_sum {m : ℕ} :
    ∀ (N : ℕ) (g : Fin N → Fin m → ℝ),
      ∑ ω : Fin N → Fin m, ∏ t : Fin N, g t (ω t) =
        ∏ t : Fin N, ∑ a : Fin m, g t a
  | 0, g => by simp
  | N + 1, g => by
      have hce : ∀ a (ω : Fin N → Fin m),
          Fin.consEquiv (fun _ : Fin (N + 1) => Fin m) (a, ω) = Fin.cons a ω :=
        fun _ _ => rfl
      rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Fin m)).sum_comp,
        Fintype.sum_prod_type]
      simp_rw [hce, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
      rw [piFin_prod_sum N (fun t => g t.succ), ← Finset.sum_mul]

private lemma coord_diag_expectation {m N : ℕ} (p : Fin m → ℝ) (hp1 : ∑ a : Fin m, p a = 1)
    (t₀ : Fin N) (h : Fin m → ℝ) :
    ∑ ω : Fin N → Fin m, branchWeight p ω * h (ω t₀) = ∑ a : Fin m, p a * h a := by
  let g : Fin N → Fin m → ℝ := fun t a => if t = t₀ then p a * h a else p a
  have hlhs : ∀ ω : Fin N → Fin m, branchWeight p ω * h (ω t₀) = ∏ t : Fin N, g t (ω t) := by
    intro ω
    unfold branchWeight
    rw [← Finset.mul_prod_erase Finset.univ (fun t => p (ω t)) (Finset.mem_univ t₀),
      ← Finset.mul_prod_erase Finset.univ (fun t => g t (ω t)) (Finset.mem_univ t₀)]
    have hrest : ∏ t ∈ Finset.univ.erase t₀, g t (ω t) =
        ∏ t ∈ Finset.univ.erase t₀, p (ω t) :=
      Finset.prod_congr rfl fun t ht => by
        dsimp [g]; exact ite_eq_right (Finset.mem_erase.mp ht).1
    rw [hrest]
    dsimp [g]
    rw [ite_eq_left rfl]
    ring
  have hrhs : ∏ t : Fin N, ∑ a : Fin m, g t a = ∑ a : Fin m, p a * h a := by
    rw [← Finset.mul_prod_erase Finset.univ (fun t => ∑ a : Fin m, g t a) (Finset.mem_univ t₀)]
    have hrest : ∏ t ∈ Finset.univ.erase t₀, ∑ a : Fin m, g t a = 1 :=
      Finset.prod_eq_one fun t ht => by
        have hne := (Finset.mem_erase.mp ht).1
        have heq : ∑ a : Fin m, g t a = ∑ a : Fin m, p a :=
          Finset.sum_congr rfl fun a _ => by dsimp [g]; exact ite_eq_right hne
        rw [heq, hp1]
    rw [hrest, mul_one]
    exact Finset.sum_congr rfl fun a _ => by dsimp [g]; exact ite_eq_left rfl
  simp_rw [hlhs]
  rw [piFin_prod_sum N g, hrhs]

private lemma coord_offdiag_expectation {m N : ℕ} (p : Fin m → ℝ) (_hp1 : ∑ a : Fin m, p a = 1)
    {t₁ t₂ : Fin N} (h12 : t₁ ≠ t₂) (d : Fin m → ℝ) (hd0 : ∑ a : Fin m, p a * d a = 0) :
    ∑ ω : Fin N → Fin m, branchWeight p ω * (d (ω t₁) * d (ω t₂)) = 0 := by
  let g : Fin N → Fin m → ℝ := fun t a => if t = t₁ ∨ t = t₂ then p a * d a else p a
  have hlhs : ∀ ω : Fin N → Fin m,
      branchWeight p ω * (d (ω t₁) * d (ω t₂)) = ∏ t : Fin N, g t (ω t) := by
    intro ω
    unfold branchWeight
    have ht2 : t₂ ∈ Finset.univ.erase t₁ := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ t₂⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun t => p (ω t)) (Finset.mem_univ t₁),
      ← Finset.mul_prod_erase (Finset.univ.erase t₁) (fun t => p (ω t)) ht2,
      ← Finset.mul_prod_erase Finset.univ (fun t => g t (ω t)) (Finset.mem_univ t₁),
      ← Finset.mul_prod_erase (Finset.univ.erase t₁) (fun t => g t (ω t)) ht2]
    have hrest : ∏ t ∈ (Finset.univ.erase t₁).erase t₂, g t (ω t) =
        ∏ t ∈ (Finset.univ.erase t₁).erase t₂, p (ω t) :=
      Finset.prod_congr rfl fun t ht => by
        have ht2' := (Finset.mem_erase.mp ht).1
        have ht1' := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        dsimp [g]
        exact ite_eq_right (not_or.mpr ⟨ht1', ht2'⟩)
    rw [hrest]
    dsimp [g]
    rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
    ring
  have hrhs : ∏ t : Fin N, ∑ a : Fin m, g t a = 0 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun t => ∑ a : Fin m, g t a) (Finset.mem_univ t₁)]
    have hg1 : ∑ a : Fin m, g t₁ a = 0 := by
      have heq : ∑ a : Fin m, g t₁ a = ∑ a : Fin m, p a * d a :=
        Finset.sum_congr rfl fun a _ => by dsimp [g]; exact ite_eq_left (Or.inl rfl)
      rw [heq, hd0]
    rw [hg1, zero_mul]
  simp_rw [hlhs]
  rw [piFin_prod_sum N g, hrhs]

/-- **Multinomial `L^2` Typicality & Chebyshev Concentration Theorem:**
for ANY finite outcome distribution `p : Fin m → ℝ` (`∀ k, 0 ≤ p k`, `∑ k, p k = 1`),
every `N ≥ 1`, every outcome `k : Fin m`, and every `ε > 0`:
1. `0 ≤ branchWeight p ω` and `∑ ω, branchWeight p ω = 1`;
2. Exact 1st moment: `∑ ω, branchWeight p ω * empFreq ω k = p k`;
3. Exact `L^2` variance: `∑ ω, branchWeight p ω * (empFreq ω k - p k) ^ 2 = p k * (1 - p k) / N`;
4. Total `L^2` variance: `∑ ω, branchWeight p ω * (∑ k, (empFreq ω k - p k) ^ 2) = (1 - ∑ k, p k ^ 2) / N`;
5. Exact Chebyshev concentration: the total Born branch weight with `|empFreq ω k - p k| ≥ ε`
   is bounded by `≤ p k * (1 - p k) / (N * ε^2) ≤ 1 / (4 * N * ε^2)`, and both converge to `0` as `N → ∞`. -/
theorem multinomial_frequency_concentration {m : ℕ} (p : Fin m → ℝ)
    (hp0 : ∀ k : Fin m, 0 ≤ p k) (hp1 : ∑ k : Fin m, p k = 1) :
    (∀ (N : ℕ) (ω : Fin N → Fin m), 0 ≤ branchWeight p ω) ∧
    (∀ (N : ℕ), ∑ ω : Fin N → Fin m, branchWeight p ω = 1) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ k : Fin m,
      ∑ ω : Fin N → Fin m, branchWeight p ω * empFreq ω k = p k) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ k : Fin m,
      ∑ ω : Fin N → Fin m, branchWeight p ω * (empFreq ω k - p k) ^ 2 =
        p k * (1 - p k) / (N : ℝ)) ∧
    (∀ (N : ℕ), 1 ≤ N →
      ∑ ω : Fin N → Fin m, branchWeight p ω * (∑ k : Fin m, (empFreq ω k - p k) ^ 2) =
        (1 - ∑ k : Fin m, p k ^ 2) / (N : ℝ)) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ k : Fin m, ∀ ε : ℝ, 0 < ε →
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Fin m => ε ≤ |empFreq ω k - p k|),
        branchWeight p ω ≤ p k * (1 - p k) / ((N : ℝ) * ε ^ 2) ∧
      p k * (1 - p k) / ((N : ℝ) * ε ^ 2) ≤ 1 / (4 * (N : ℝ) * ε ^ 2)) ∧
    (∀ (k : Fin m) (ε : ℝ), 0 < ε →
      Tendsto (fun N : ℕ => p k * (1 - p k) / ((N : ℝ) * ε ^ 2)) atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => 1 / (4 * (N : ℝ) * ε ^ 2)) atTop (nhds 0)) := by
  have hnn : ∀ (N : ℕ) (ω : Fin N → Fin m), 0 ≤ branchWeight p ω := fun N ω =>
    Finset.prod_nonneg fun t _ => hp0 (ω t)
  have hsum1 : ∀ N : ℕ, ∑ ω : Fin N → Fin m, branchWeight p ω = 1 := fun N => by
    unfold branchWeight
    rw [piFin_prod_sum N (fun _ => p), Finset.prod_eq_one (fun _ _ => hp1)]
  have hcnt : ∀ (N : ℕ) (ω : Fin N → Fin m) (k : Fin m),
      (empCount ω k : ℝ) = ∑ t : Fin N, (if ω t = k then (1 : ℝ) else 0) := fun N ω k => by
    unfold empCount
    rw [Finset.card_filter, Nat.cast_sum]
    simp
  have hind_sum : ∀ k : Fin m,
      ∑ a : Fin m, p a * (if a = k then (1 : ℝ) else 0) = p k := fun k => by
    rw [Finset.sum_eq_single k]
    · simp
    · intro a _ hak; simp [hak]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hmean : ∀ (N : ℕ), 1 ≤ N → ∀ k : Fin m,
      ∑ ω : Fin N → Fin m, branchWeight p ω * empFreq ω k = p k := by
    intro N hN k
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnum : ∑ ω : Fin N → Fin m, branchWeight p ω * (empCount ω k : ℝ) = (N : ℝ) * p k := by
      simp_rw [hcnt N _ k, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ t : Fin N, ∑ ω : Fin N → Fin m, branchWeight p ω *
          (if ω t = k then (1 : ℝ) else 0) = p k := fun t => by
        rw [coord_diag_expectation p hp1 t (fun a => if a = k then (1 : ℝ) else 0), hind_sum k]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [empFreq, mul_div_assoc', ← Finset.sum_div, hnum]
    field_simp [hN0]
  have hvar : ∀ (N : ℕ), 1 ≤ N → ∀ k : Fin m,
      ∑ ω : Fin N → Fin m, branchWeight p ω * (empFreq ω k - p k) ^ 2 =
        p k * (1 - p k) / (N : ℝ) := by
    intro N hN k
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let d : Fin m → ℝ := fun a => (if a = k then (1 : ℝ) else 0) - p k
    have hd0 : ∑ a : Fin m, p a * d a = 0 := by
      simp only [d, mul_sub, Finset.sum_sub_distrib, hind_sum k, ← Finset.sum_mul, hp1, one_mul,
        sub_self]
    have hd2 : ∑ a : Fin m, p a * d a ^ 2 = p k * (1 - p k) := by
      have hexp : ∀ a : Fin m, p a * d a ^ 2 =
          p a * (if a = k then (1 : ℝ) else 0) - 2 * p k * (p a * (if a = k then (1 : ℝ) else 0)) +
            p k ^ 2 * p a := fun a => by
        dsimp [d]; by_cases ha : a = k <;> simp [ha] <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hind_sum k, hp1]
      ring
    have hdiff_cnt : ∀ ω : Fin N → Fin m,
        (empCount ω k : ℝ) - (N : ℝ) * p k = ∑ t : Fin N, d (ω t) := fun ω => by
      rw [hcnt N ω k]
      have hNp : (N : ℝ) * p k = ∑ _t : Fin N, p k := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hNp, ← Finset.sum_sub_distrib]
    have hnum : ∑ ω : Fin N → Fin m, branchWeight p ω * ((empCount ω k : ℝ) - (N : ℝ) * p k) ^ 2 =
        (N : ℝ) * (p k * (1 - p k)) := by
      have hsq : ∀ ω : Fin N → Fin m,
          branchWeight p ω * ((empCount ω k : ℝ) - (N : ℝ) * p k) ^ 2 =
            ∑ t₁ : Fin N, ∑ t₂ : Fin N, branchWeight p ω * (d (ω t₁) * d (ω t₂)) := fun ω => by
        rw [hdiff_cnt ω, sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      calc ∑ t₁ : Fin N, ∑ ω : Fin N → Fin m, ∑ t₂ : Fin N,
            branchWeight p ω * (d (ω t₁) * d (ω t₂))
          = ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ ω : Fin N → Fin m,
              branchWeight p ω * (d (ω t₁) * d (ω t₂)) := by
            refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm
        _ = ∑ t₁ : Fin N, (p k * (1 - p k)) := by
            refine Finset.sum_congr rfl fun t₁ _ => ?_
            rw [Finset.sum_eq_single t₁]
            · simp_rw [← sq]
              rw [coord_diag_expectation p hp1 t₁ (fun a => d a ^ 2), hd2]
            · intro t₂ _ h21
              exact coord_offdiag_expectation p hp1 h21.symm d hd0
            · intro h1; exact (h1 (Finset.mem_univ t₁)).elim
        _ = (N : ℝ) * (p k * (1 - p k)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hscale : ∀ ω : Fin N → Fin m,
        branchWeight p ω * (empFreq ω k - p k) ^ 2 =
          (branchWeight p ω * ((empCount ω k : ℝ) - (N : ℝ) * p k) ^ 2) / (N : ℝ) ^ 2 := fun ω => by
      unfold empFreq
      field_simp [hN0]
    simp_rw [hscale, ← Finset.sum_div, hnum]
    field_simp [hN0]
  have htot : ∀ (N : ℕ), 1 ≤ N →
      ∑ ω : Fin N → Fin m, branchWeight p ω * (∑ k : Fin m, (empFreq ω k - p k) ^ 2) =
        (1 - ∑ k : Fin m, p k ^ 2) / (N : ℝ) := by
    intro N hN
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hvar N hN, ← Finset.sum_div]
    congr 1
    have hsub : ∀ k : Fin m, p k * (1 - p k) = p k - p k ^ 2 := fun k => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, hp1]
  have hcheb : ∀ (N : ℕ), 1 ≤ N → ∀ k : Fin m, ∀ ε : ℝ, 0 < ε →
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Fin m => ε ≤ |empFreq ω k - p k|),
        branchWeight p ω ≤ p k * (1 - p k) / ((N : ℝ) * ε ^ 2) ∧
      p k * (1 - p k) / ((N : ℝ) * ε ^ 2) ≤ 1 / (4 * (N : ℝ) * ε ^ 2) := by
    intro N hN k ε hε
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    let Bad := Finset.univ.filter (fun ω : Fin N → Fin m => ε ≤ |empFreq ω k - p k|)
    have h1 : ε ^ 2 * ∑ ω ∈ Bad, branchWeight p ω ≤
        ∑ ω ∈ Bad, branchWeight p ω * (empFreq ω k - p k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      have hge : ε ≤ |empFreq ω k - p k| := (Finset.mem_filter.mp hω).2
      have hsq : ε ^ 2 ≤ (empFreq ω k - p k) ^ 2 := by
        have h := mul_self_le_mul_self hε.le hge
        simpa only [← sq, sq_abs] using h
      calc ε ^ 2 * branchWeight p ω = branchWeight p ω * ε ^ 2 := by ring
        _ ≤ branchWeight p ω * (empFreq ω k - p k) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (hnn N ω)
    have h2 : ∑ ω ∈ Bad, branchWeight p ω * (empFreq ω k - p k) ^ 2 ≤
        ∑ ω : Fin N → Fin m, branchWeight p ω * (empFreq ω k - p k) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hnn N ω) (sq_nonneg _)
    rw [hvar N hN k] at h2
    have h3 : ε ^ 2 * ∑ ω ∈ Bad, branchWeight p ω ≤ p k * (1 - p k) / (N : ℝ) := h1.trans h2
    have hbound1 : ∑ ω ∈ Bad, branchWeight p ω ≤ p k * (1 - p k) / ((N : ℝ) * ε ^ 2) := by
      rw [le_div_iff₀ (mul_pos hNpos hε2)]
      have h4 := (le_div_iff₀ hNpos).mp h3
      calc (∑ ω ∈ Bad, branchWeight p ω) * ((N : ℝ) * ε ^ 2)
          = (ε ^ 2 * ∑ ω ∈ Bad, branchWeight p ω) * (N : ℝ) := by ring
        _ ≤ p k * (1 - p k) := h4
    have hquarter : p k * (1 - p k) ≤ 1 / 4 := by nlinarith [sq_nonneg (p k - 1 / 2)]
    have hbound2 : p k * (1 - p k) / ((N : ℝ) * ε ^ 2) ≤ 1 / (4 * (N : ℝ) * ε ^ 2) := by
      rw [show (1 : ℝ) / (4 * (N : ℝ) * ε ^ 2) = (1 / 4 : ℝ) / ((N : ℝ) * ε ^ 2) by ring]
      exact div_le_div_of_nonneg_right hquarter (mul_pos hNpos hε2).le
    exact ⟨hbound1, hbound2⟩
  have htend : ∀ (k : Fin m) (ε : ℝ), 0 < ε →
      Tendsto (fun N : ℕ => p k * (1 - p k) / ((N : ℝ) * ε ^ 2)) atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => 1 / (4 * (N : ℝ) * ε ^ 2)) atTop (nhds 0) := by
    intro k ε hε
    have htend_c : ∀ {c : ℝ}, 0 ≤ c →
        Tendsto (fun N : ℕ => c / ((N : ℝ) * ε ^ 2)) atTop (nhds 0) := by
      intro c hc
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (c / (δ * ε ^ 2))
      refine ⟨max N₀ 1, fun N hN => ?_⟩
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right N₀ 1) hN
      have hNN0 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left N₀ 1) hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      have hval_nn : 0 ≤ c / ((N : ℝ) * ε ^ 2) := div_nonneg hc (mul_pos hNpos hε2).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn, div_lt_iff₀ (mul_pos hNpos hε2)]
      have hlt : c / (δ * ε ^ 2) < (N : ℝ) := lt_of_lt_of_le hN₀ hNN0
      have hlt' := (div_lt_iff₀ (mul_pos hδ hε2)).mp hlt
      rw [show δ * ((N : ℝ) * ε ^ 2) = (N : ℝ) * (δ * ε ^ 2) by ring]
      exact hlt'
    have hpk1 : p k ≤ 1 := by
      have hle : p k ≤ ∑ j : Fin m, p j :=
        Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ k)
      linarith
    have hpk_nn : 0 ≤ p k * (1 - p k) := mul_nonneg (hp0 k) (by linarith)
    refine ⟨htend_c hpk_nn, ?_⟩
    have hrewrite : (fun N : ℕ => 1 / (4 * (N : ℝ) * ε ^ 2)) =
        (fun N : ℕ => (1 / 4 : ℝ) / ((N : ℝ) * ε ^ 2)) := by
      funext N; ring
    rw [hrewrite]
    exact htend_c (by norm_num)
  exact ⟨hnn, hsum1, hmean, hvar, htot, hcheb, htend⟩

/-- **Instantiation on `E_8` Orthonormal `8`-Frames & `E_{10}`-PSD Born Weights (`W4-4`):**
for ANY trace-`1` matrix `M` nonnegative on all `E_{10}` real-root projections (symmetry not required)
and ANY `E_8` orthonormal `8`-frame `F : Fin 8 → Fin 120`, the Born weights `p k := bornWeight M (F k)`
form a valid probability distribution on `Fin 8` satisfying exact `N`-trial expectation, `L^2`
variance, and Chebyshev concentration `→ 0`. -/
theorem E8_gleason_frame_frequency_concentration
    (M : Matrix (Fin 8) (Fin 8) ℝ) (hTr : Matrix.trace M = 1)
    (hpos : ∀ r : Fin 10 → ℤ, IsRoot (cartanE 10) r → nrmE 10 r = 2 →
      0 ≤ e10WireProj r ⬝ᵥ (M *ᵥ e10WireProj r))
    (F : Fin 8 → Fin 120) (hF : IsE8OrthoFrame F) :
    let p : Fin 8 → ℝ := fun k => bornWeight M (F k)
    (∀ k : Fin 8, 0 ≤ p k ∧ p k ≤ 1) ∧
    ∑ k : Fin 8, p k = 1 ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ k : Fin 8,
      ∑ ω : Fin N → Fin 8, branchWeight p ω * empFreq ω k = p k ∧
      ∑ ω : Fin N → Fin 8, branchWeight p ω * (empFreq ω k - p k) ^ 2 = p k * (1 - p k) / (N : ℝ)) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ k : Fin 8, ∀ ε : ℝ, 0 < ε →
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Fin 8 => ε ≤ |empFreq ω k - p k|),
        branchWeight p ω ≤ p k * (1 - p k) / ((N : ℝ) * ε ^ 2) ∧
      p k * (1 - p k) / ((N : ℝ) * ε ^ 2) ≤ 1 / (4 * (N : ℝ) * ε ^ 2)) ∧
    (∀ (k : Fin 8) (ε : ℝ), 0 < ε →
      Tendsto (fun N : ℕ => p k * (1 - p k) / ((N : ℝ) * ε ^ 2)) atTop (nhds 0)) := by
  intro p
  obtain ⟨_, _, htrb⟩ := E10_multishell_forces_PSD M hpos
  have hp_b : ∀ k : Fin 8, 0 ≤ p k ∧ p k ≤ 1 := fun k => by
    have hb := htrb hTr (eLine (F k))
    rw [eLine_unit] at hb
    exact hb
  have hp_sum : ∑ k : Fin 8, p k = 1 := by
    dsimp [p]; rw [bornWeight_frame_sum M F hF, hTr]
  obtain ⟨_, _, hmean, hvar, _, hcheb, htend⟩ :=
    multinomial_frequency_concentration p (fun k => (hp_b k).1) hp_sum
  exact ⟨hp_b, hp_sum, fun N hN k => ⟨hmean N hN k, hvar N hN k⟩, hcheb,
    fun k ε hε => (htend k ε hε).1⟩

/-- **Instantiation on Complex `ℂ^4` Orthonormal `4`-Frames & Pure-State Born Weights `|⟨B a | ψ⟩|^2`:**
every `ℂ`-orthonormal `4`-frame `B` and unit state `ψ` yields `q a := ‖star (B a) ⬝ᵥ ψ‖ ^ 2`
satisfying exact `N`-trial relative-frequency concentration `→ 0`. -/
theorem cplx_pureState_frequency_concentration
    (B : Fin 4 → (Fin 4 → ℂ)) (hB : ∀ a b : Fin 4, star (B a) ⬝ᵥ B b = if a = b then 1 else 0)
    (ψ : Fin 4 → ℂ) (hψ : cNormSq ψ = 1) :
    let q : Fin 4 → ℝ := fun a => ‖star (B a) ⬝ᵥ ψ‖ ^ 2
    (∀ a : Fin 4, 0 ≤ q a ∧ q a ≤ 1) ∧
    ∑ a : Fin 4, q a = 1 ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ a : Fin 4,
      ∑ ω : Fin N → Fin 4, branchWeight q ω * empFreq ω a = q a ∧
      ∑ ω : Fin N → Fin 4, branchWeight q ω * (empFreq ω a - q a) ^ 2 = q a * (1 - q a) / (N : ℝ)) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ a : Fin 4, ∀ ε : ℝ, 0 < ε →
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Fin 4 => ε ≤ |empFreq ω a - q a|),
        branchWeight q ω ≤ 1 / (4 * (N : ℝ) * ε ^ 2)) := by
  intro q
  obtain ⟨hH, hTr, _, hBorn, _⟩ := pureState_born_rule_and_E8_lift ψ hψ
  have hq_b : ∀ a : Fin 4, 0 ≤ q a ∧ q a ≤ 1 := fun a => by
    have ha_unit : cNormSq (B a) = 1 := by
      apply Complex.ofReal_injective
      rw [← cInner_self_eq]
      change star (B a) ⬝ᵥ B a = 1
      rw [hB a a]
      simp
    have hb := (hBorn (B a)).2.2.2
    rw [ha_unit] at hb
    exact hb
  have hq_sum : ∑ a : Fin 4, q a = 1 := by
    have hf := (cplx_frame_properties B hB).2 (pureStateDensity ψ) hH hTr
    have heq : ∀ a : Fin 4, (star (B a) ⬝ᵥ (pureStateDensity ψ *ᵥ B a)).re = q a :=
      fun a => (hBorn (B a)).2.1
    simp_rw [heq] at hf
    exact hf
  obtain ⟨_, _, hmean, hvar, _, hcheb, _⟩ :=
    multinomial_frequency_concentration q (fun a => (hq_b a).1) hq_sum
  exact ⟨hq_b, hq_sum, fun N hN a => ⟨hmean N hN a, hvar N hN a⟩,
    fun N hN a ε hε => (hcheb N hN a ε hε).1.trans (hcheb N hN a ε hε).2⟩

/-! ## §4 Unified Headline Theorem (`CRY-096`) -/

/-- **Headline Theorem (`E10MultiShell_BornPositivity_ComplexLift_And_FrequencyConcentration`, `CRY-096`, `shape, not a result`):**
1. **`E_8` Lattice & Covering Radius `R_cov = 1`:** `IsE8Lattice y` matches Bourbaki node
   coordinates `(1/2) • intToReal (nodeToTwoWire *ᵥ x)` identically, and `E_8` has exact covering
   radius `R_cov = 1` (`≤ 1` everywhere, `≥ 1` at `e_0`).
2. **Constructive `E_{10}` Real-Root Lift & Exact `M >= 0` PSD Positivity (Closing Blocker #1):**
   every `x : Fin 8 → ℤ` lifts constructively via `e10Lift x` to `IsRoot (cartanE 10)` with
   `nrmE 10 = 2` and `xpart = x`; positivity on all `E_{10}` real-root projections forces
   `0 ≤ u ⬝ᵥ (M *ᵥ u)` universally on `ℝ^8` (`M.PosSemidef` when symmetric, `0 ≤ u ⬝ᵥ (M *ᵥ u) ≤ u ⬝ᵥ u`
   when `Tr M = 1`), closing the `E_8` Gleason positivity gap and eliminating both `M_sharp`
   (`-1/2 < 0`) and `M_indef` (`-2/3 < 0`) already at Shell 2 (`q8 = 4`).
3. **Canonical Complex Lift `J8` & `|⟨φ|ψ⟩|^2` Born Law (Closing Blocker #2):**
   `real8ToComplex4` (`J8 *ᵥ x ↔ I • z`, `J8ᵀ = -J8`, `J8^2 = -1`) lifts every `J8`-commuting
   real symmetric PSD trace-`1` `M` to Hermitian PSD unit-trace `rhoOfM M`, proves the exact
   complex Born rule `(star φ ⬝ᵥ (pureStateDensity ψ *ᵥ φ)).re = ‖star φ ⬝ᵥ ψ‖ ^ 2` with unique
   `E_8` Gleason representation `M_ψ`, and bridges to `coilAvg 2 (coilLift z) = cNormSq z`
   (while standalone `cplx_frame_properties` in §2 normalizes every `ℂ`-orthonormal `4`-frame).
4. **Operational `N`-Trial Frequency Concentration (Closing Blocker #3, Leaving `CRY-181` Open):**
   proves exact multinomial normalization, 1st moment `p k`, `L^2` variance `p k * (1 - p k) / N`,
   and Chebyshev concentration `≤ 1 / (4 * N * ε^2) → 0` generically and for `E_{10}`-PSD `E_8`
   `8`-frame Born weights (while standalone `cplx_pureState_frequency_concentration` in §3 covers
   `ℂ^4` `4`-frame Born weights, and single-click actualization `CRY-181` stays honestly open). -/
theorem E10MultiShell_BornPositivity_ComplexLift_And_FrequencyConcentration :
    ((∀ y : Fin 8 → ℝ, IsE8Lattice y ↔ ∃ x : Fin 8 → ℤ, y = (1 / 2 : ℝ) • intToReal (nodeToTwoWire *ᵥ x)) ∧
      (∀ y : Fin 8 → ℝ, ∃ v : Fin 8 → ℝ, IsE8Lattice v ∧ ∑ i : Fin 8, (y i - v i) ^ 2 ≤ 1) ∧
      (∀ v : Fin 8 → ℝ, IsE8Lattice v →
        1 ≤ ∑ i : Fin 8, ((Pi.single 0 (1 : ℝ) : Fin 8 → ℝ) i - v i) ^ 2)) ∧
    ((∀ x : Fin 8 → ℤ,
        IsRoot (cartanE 10) (e10Lift x) ∧ nrmE 10 (e10Lift x) = 2 ∧ xpart (e10Lift x) = x) ∧
      (∀ M : Matrix (Fin 8) (Fin 8) ℝ,
        (∀ r : Fin 10 → ℤ, IsRoot (cartanE 10) r → nrmE 10 r = 2 →
          0 ≤ e10WireProj r ⬝ᵥ (M *ᵥ e10WireProj r)) →
        (∀ u : Fin 8 → ℝ, 0 ≤ u ⬝ᵥ (M *ᵥ u)) ∧
        (Mᵀ = M → M.PosSemidef) ∧
        (Matrix.trace M = 1 → ∀ u : Fin 8 → ℝ, 0 ≤ u ⬝ᵥ (M *ᵥ u) ∧ u ⬝ᵥ (M *ᵥ u) ≤ u ⬝ᵥ u)) ∧
      (IsRoot (cartanE 10) r_shell2_sharp ∧ nrmE 10 r_shell2_sharp = 2 ∧
        e10WireProj r_shell2_sharp ⬝ᵥ (M_sharp *ᵥ e10WireProj r_shell2_sharp) = -1 / 2) ∧
      (IsRoot (cartanE 10) r_shell2_indef ∧ nrmE 10 r_shell2_indef = 2 ∧
        e10WireProj r_shell2_indef ⬝ᵥ (M_indef *ᵥ e10WireProj r_shell2_indef) = -2 / 3)) ∧
    ((J8ᵀ = -J8 ∧ J8 * J8 = -1 ∧ ∀ x : Fin 8 → ℝ, real8ToComplex4 (J8 *ᵥ x) = Complex.I • real8ToComplex4 x) ∧
      (∀ M : Matrix (Fin 8) (Fin 8) ℝ, Mᵀ = M → M * J8 = J8 * M →
        (∀ u : Fin 8 → ℝ, 0 ≤ u ⬝ᵥ (M *ᵥ u)) → Matrix.trace M = 1 →
        (rhoOfM M)ᴴ = rhoOfM M ∧ Matrix.trace (rhoOfM M) = 1 ∧ (rhoOfM M).PosSemidef ∧
        ∀ z : Fin 4 → ℂ, 0 ≤ (star z ⬝ᵥ (rhoOfM M *ᵥ z)).re ∧
          (star z ⬝ᵥ (rhoOfM M *ᵥ z)).im = 0 ∧ (star z ⬝ᵥ (rhoOfM M *ᵥ z)).re ≤ cNormSq z) ∧
      (∀ ψ : Fin 4 → ℂ, cNormSq ψ = 1 →
        (pureStateDensity ψ)ᴴ = pureStateDensity ψ ∧ Matrix.trace (pureStateDensity ψ) = 1 ∧
        (pureStateDensity ψ).PosSemidef ∧
        (∀ φ : Fin 4 → ℂ,
          (star φ ⬝ᵥ (pureStateDensity ψ *ᵥ φ)).re = ‖star φ ⬝ᵥ ψ‖ ^ 2 ∧
          (star φ ⬝ᵥ (pureStateDensity ψ *ᵥ φ)).im = 0 ∧
          0 ≤ ‖star φ ⬝ᵥ ψ‖ ^ 2 ∧ ‖star φ ⬝ᵥ ψ‖ ^ 2 ≤ cNormSq φ) ∧
        (∀ F : Fin 8 → Fin 120, IsE8OrthoFrame F →
          ∑ k : Fin 8, bornWeight (realDensityOfRho (pureStateDensity ψ)) (F k) = 1)) ∧
      (∀ z : Fin 4 → ℂ, coilAvg 2 (coilLift z) = cNormSq z)) ∧
    ((∀ {m : ℕ} (p : Fin m → ℝ), (∀ k, 0 ≤ p k) → ∑ k, p k = 1 →
        (∀ N, ∑ ω : Fin N → Fin m, branchWeight p ω = 1) ∧
        (∀ N, 1 ≤ N → ∀ k,
          ∑ ω : Fin N → Fin m, branchWeight p ω * empFreq ω k = p k ∧
          ∑ ω : Fin N → Fin m, branchWeight p ω * (empFreq ω k - p k) ^ 2 =
            p k * (1 - p k) / (N : ℝ)) ∧
        (∀ N, 1 ≤ N → ∀ k, ∀ ε > 0,
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Fin m => ε ≤ |empFreq ω k - p k|),
            branchWeight p ω ≤ p k * (1 - p k) / ((N : ℝ) * ε ^ 2) ∧
          p k * (1 - p k) / ((N : ℝ) * ε ^ 2) ≤ 1 / (4 * (N : ℝ) * ε ^ 2)) ∧
        (∀ (_k : Fin m), ∀ ε > 0,
          Tendsto (fun N : ℕ => 1 / (4 * (N : ℝ) * ε ^ 2)) atTop (nhds 0))) ∧
      (∀ (M : Matrix (Fin 8) (Fin 8) ℝ), Matrix.trace M = 1 →
        (∀ r : Fin 10 → ℤ, IsRoot (cartanE 10) r → nrmE 10 r = 2 →
          0 ≤ e10WireProj r ⬝ᵥ (M *ᵥ e10WireProj r)) →
        ∀ (F : Fin 8 → Fin 120), IsE8OrthoFrame F →
        ∀ (N : ℕ), 1 ≤ N → ∀ k : Fin 8, ∀ ε > 0,
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Fin 8 => ε ≤ |empFreq ω k - bornWeight M (F k)|),
            branchWeight (fun j => bornWeight M (F j)) ω ≤ 1 / (4 * (N : ℝ) * ε ^ 2))) := by
  obtain ⟨⟨hs_r, hs_n, _, _, hs_v, _⟩, ⟨hi_r, hi_n, _, _, hi_v, _⟩⟩ :=
    E10_shell2_eliminates_M_sharp_and_M_indef
  refine ⟨⟨isE8Lattice_iff_nodeToTwoWire, E8_covering_radius_eq_one.1, E8_covering_radius_eq_one.2⟩,
    ⟨fun x => by
        obtain ⟨hr10, _, hnrm, hxp⟩ := e10Lift_isRoot x
        exact ⟨hr10, hnrm, hxp⟩,
      E10_multishell_forces_PSD,
      ⟨hs_r, hs_n, hs_v⟩,
      ⟨hi_r, hi_n, hi_v⟩⟩,
    ⟨⟨J8_transpose, J8_sq, real8ToComplex4_J8⟩,
      fun M hMs hMJ hMpsd hMtr => by
        obtain ⟨_, _, _, hrH, hrTr, hrPsd, hrZ, _⟩ :=
          real_to_complex_gleason_density_lift M hMs hMJ hMpsd hMtr
        refine ⟨hrH, hrTr, hrPsd, fun z => ?_⟩
        obtain ⟨h0, him, hub, _⟩ := hrZ z
        exact ⟨h0, him, hub⟩,
      fun ψ hψ => by
        obtain ⟨hH, hTr, hPsd, hPhi, hM⟩ := pureState_born_rule_and_E8_lift ψ hψ
        dsimp only at hM
        obtain ⟨_, _, _, _, _, _, _, hFr, _⟩ := hM
        refine ⟨hH, hTr, hPsd, fun φ => ?_, hFr⟩
        obtain ⟨_, hre, him, hcs0, hcsle⟩ := hPhi φ
        exact ⟨hre, him, hcs0, hcsle⟩,
      fun z => (coilLift_coilAvg_two z).1⟩,
    ⟨fun {m} p hp0 hp1 => by
        obtain ⟨_, hsum, hmean, hvar, _, hcheb, htend⟩ :=
          multinomial_frequency_concentration p hp0 hp1
        exact ⟨hsum, fun N hN k => ⟨hmean N hN k, hvar N hN k⟩, hcheb,
          fun k ε hε => (htend k ε hε).2⟩,
      fun M hTr hpos F hF N hN k ε hε => by
        obtain ⟨_, _, _, hcheb, _⟩ := E8_gleason_frame_frequency_concentration M hTr hpos F hF
        exact (hcheb N hN k ε hε).1.trans (hcheb N hN k ε hε).2⟩⟩

#print axioms E10MultiShell_BornPositivity_ComplexLift_And_FrequencyConcentration

end Physics.Particles.E10MultiShellBornPositivity
