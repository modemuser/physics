import Mathlib
import Physics.E8.Storeys
import Physics.Tick.TickIsThreeClocks

/-!
# Shears about a null link

**Records:** CRY-1085
**Shows:**
- `eichlerInt_zero`, `eichlerInt_comp`, `eichlerInt_inv`, `eichlerInt_preserves`, `eichlerInt_sq_sub`, `eichlerInt_cube_sub`: the `1/2`-free Eichler shear laws over any `CommRing R`.
- `eichler_zero`, `eichler_comp`, `eichler_inv`, `eichler_preserves`, `eichler_sq_sub`, `eichler_cube_sub`: the general Eichler shear laws over any `CommRing R` with `2 * inv2 = 1`.
- `L_perp_decomp`, `L_perp_A2_gram`: for every `j : Fin 4`, `n_j⊥` in `ℤ^4` is spanned over `ℤ` by `n_j` and two vectors of `A2` Gram `!![2, -1; -1, 2]`.
- `eichler12_comp_b_b`, `eichler12_comp_b_theta`: `12 × 12` composition instances on `E12` about `nVec 0`.
**Does not show:**
- `E8Storeys.E8`, `TickIsThreeClocks` (`b`, `theta`, `W`).
- Four-link Gram `G4 = 1 - J_4` and `E12 = E8 ⊕ L_4`.
- Neutral lattice statement (no particle labels; `vDay` uses outward-order `TickIsThreeClocks.b`).
- That shears generate the whole integral Lorentz group or finite-index congruence claims (`CRY-1052 (2)`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.ShearsAboutALink

set_option maxHeartbeats 2000000

section GeneralRing

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable (b : M →ₗ[R] M →ₗ[R] R)

/-- `1/2`-free Eichler shear `E_int(n, v, hv2)(x) = x + b x n • v - b x v • n - (hv2 * b x n) • n`. -/
def eichlerInt (n v : M) (hv2 : R) : M →ₗ[R] M where
  toFun x := x + b x n • v - b x v • n - (hv2 * b x n) • n
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, add_smul, mul_add]
    module
  map_smul' r x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    module

theorem eichlerInt_zero (n : M) : eichlerInt b n 0 0 = LinearMap.id := by
  ext x
  simp [eichlerInt]

theorem eichlerInt_comp (hb : ∀ x y : M, b x y = b y x) (n v w : M) (hv2 hw2 hvw2 : R)
    (hnn : b n n = 0) (hvn : b v n = 0) (hwn : b w n = 0)
    (hadd : hv2 + hw2 + b v w = hvw2) :
    (eichlerInt b n v hv2).comp (eichlerInt b n w hw2) = eichlerInt b n (v + w) hvw2 := by
  ext x
  simp only [LinearMap.comp_apply, eichlerInt, LinearMap.coe_mk, AddHom.coe_mk]
  have hnv : b n v = 0 := by rw [hb]; exact hvn
  have hnw : b n w = 0 := by rw [hb]; exact hwn
  have hbwv : b w v = b v w := hb w v
  have h1 : b (x + b x n • w - b x w • n - (hw2 * b x n) • n) n = b x n := by
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hwn, hnn, mul_zero, sub_zero, add_zero]
  have h2 : b (x + b x n • w - b x w • n - (hw2 * b x n) • n) v = b x v + b x n * b w v := by
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hnv, mul_zero, sub_zero]
  rw [h1, h2, hbwv]
  subst hadd
  simp only [map_add]
  module

theorem eichlerInt_inv (hb : ∀ x y : M, b x y = b y x) (n v : M) (hv2 : R)
    (hnn : b n n = 0) (hvn : b v n = 0) (h2v : 2 * hv2 = b v v) :
    (eichlerInt b n v hv2).comp (eichlerInt b n (-v) hv2) = LinearMap.id ∧
    (eichlerInt b n (-v) hv2).comp (eichlerInt b n v hv2) = LinearMap.id := by
  have hnv : b (-v) n = 0 := by simp [hvn]
  have hadd1 : hv2 + hv2 + b v (-v) = 0 := by
    have : b v (-v) = -b v v := by simp
    rw [this, ← h2v]; ring
  have hadd2 : hv2 + hv2 + b (-v) v = 0 := by
    have : b (-v) v = -b v v := by simp
    rw [this, ← h2v]; ring
  refine ⟨?_, ?_⟩
  · simpa [eichlerInt_zero] using eichlerInt_comp b hb n v (-v) hv2 hv2 0 hnn hvn hnv hadd1
  · simpa [eichlerInt_zero] using eichlerInt_comp b hb n (-v) v hv2 hv2 0 hnn hnv hvn hadd2

theorem eichlerInt_preserves (hb : ∀ x y : M, b x y = b y x) (n v : M) (hv2 : R)
    (hnn : b n n = 0) (hvn : b v n = 0) (h2v : 2 * hv2 = b v v) (x y : M) :
    b (eichlerInt b n v hv2 x) (eichlerInt b n v hv2 y) = b x y := by
  simp only [eichlerInt, LinearMap.coe_mk, AddHom.coe_mk,
    map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  have hnv : b n v = 0 := by rw [hb]; exact hvn
  have hyn : b y n = b n y := hb y n
  have hyv : b y v = b v y := hb y v
  rw [hnn, hvn, hnv]
  simp only [mul_zero, sub_zero, add_zero]
  rw [hyn, hyv, ← h2v]
  ring

theorem eichlerInt_sq_sub (hb : ∀ x y : M, b x y = b y x) (n v : M) (hv2 : R)
    (hnn : b n n = 0) (hvn : b v n = 0) (x : M) :
    let T := eichlerInt b n v hv2 - LinearMap.id
    T (T x) = -(b x n * b v v) • n := by
  intro T
  have hnv : b n v = 0 := by rw [hb]; exact hvn
  have hT : ∀ z : M, T z = b z n • v - b z v • n - (hv2 * b z n) • n := fun z => by
    simp [T, eichlerInt]; module
  rw [hT, hT]
  have hb1 : b (b x n • v - b x v • n - (hv2 * b x n) • n) n = 0 := by
    simp [hvn, hnn]
  have hb2 : b (b x n • v - b x v • n - (hv2 * b x n) • n) v = b x n * b v v := by
    simp [hnv]
  rw [hb1, hb2]
  simp only [zero_smul, mul_zero, zero_sub, sub_zero, neg_smul]

theorem eichlerInt_cube_sub (hb : ∀ x y : M, b x y = b y x) (n v : M) (hv2 : R)
    (hnn : b n n = 0) (hvn : b v n = 0) :
    (eichlerInt b n v hv2 - LinearMap.id) ^ 3 = 0 := by
  let T : M →ₗ[R] M := eichlerInt b n v hv2 - LinearMap.id
  have hT2 : ∀ z : M, (T.comp T) z = -(b z n * b v v) • n := fun z =>
    eichlerInt_sq_sub b hb n v hv2 hnn hvn z
  have hT3 : T.comp (T.comp T) = 0 := by
    ext x
    rw [LinearMap.comp_apply, hT2 x, LinearMap.zero_apply]
    have hnv : b n v = 0 := by rw [hb]; exact hvn
    simp [T, eichlerInt, hnn, hnv]
  show T ^ 3 = 0
  rw [pow_succ, pow_two]
  exact hT3

/-- General Eichler shear `E(n, v)` using `inv2` with `2 * inv2 = 1`. -/
def eichler (inv2 : R) (n v : M) : M →ₗ[R] M :=
  eichlerInt b n v (inv2 * b v v)

theorem eichler_zero (inv2 : R) (n : M) : eichler b inv2 n 0 = LinearMap.id := by
  simp [eichler, eichlerInt_zero]

theorem eichler_comp (inv2 : R) (h2 : 2 * inv2 = 1) (hb : ∀ x y : M, b x y = b y x)
    (n v w : M) (hnn : b n n = 0) (hvn : b v n = 0) (hwn : b w n = 0) :
    (eichler b inv2 n v).comp (eichler b inv2 n w) = eichler b inv2 n (v + w) := by
  apply eichlerInt_comp b hb n v w _ _ _ hnn hvn hwn
  have hwv : b w v = b v w := hb w v
  have hlin : b (v + w) (v + w) = b v v + b w w + 2 * b v w := by
    simp only [map_add, LinearMap.add_apply, hwv]; ring
  rw [hlin]
  calc inv2 * b v v + inv2 * b w w + b v w
      = inv2 * b v v + inv2 * b w w + (2 * inv2) * b v w := by rw [h2, one_mul]
    _ = inv2 * (b v v + b w w + 2 * b v w) := by ring

theorem eichler_inv (inv2 : R) (h2 : 2 * inv2 = 1) (hb : ∀ x y : M, b x y = b y x)
    (n v : M) (hnn : b n n = 0) (hvn : b v n = 0) :
    (eichler b inv2 n v).comp (eichler b inv2 n (-v)) = LinearMap.id ∧
    (eichler b inv2 n (-v)).comp (eichler b inv2 n v) = LinearMap.id := by
  have hneg : b (-v) (-v) = b v v := by simp
  simp only [eichler, hneg]
  refine eichlerInt_inv b hb n v (inv2 * b v v) hnn hvn ?_
  calc 2 * (inv2 * b v v) = (2 * inv2) * b v v := by ring
    _ = b v v := by rw [h2, one_mul]

theorem eichler_preserves (inv2 : R) (h2 : 2 * inv2 = 1) (hb : ∀ x y : M, b x y = b y x)
    (n v : M) (hnn : b n n = 0) (hvn : b v n = 0) (x y : M) :
    b (eichler b inv2 n v x) (eichler b inv2 n v y) = b x y := by
  apply eichlerInt_preserves b hb n v (inv2 * b v v) hnn hvn _ x y
  calc 2 * (inv2 * b v v) = (2 * inv2) * b v v := by ring
    _ = b v v := by rw [h2, one_mul]

theorem eichler_sq_sub (inv2 : R) (hb : ∀ x y : M, b x y = b y x)
    (n v : M) (hnn : b n n = 0) (hvn : b v n = 0) (x : M) :
    let T := eichler b inv2 n v - LinearMap.id
    T (T x) = -(b x n * b v v) • n :=
  eichlerInt_sq_sub b hb n v (inv2 * b v v) hnn hvn x

theorem eichler_cube_sub (inv2 : R) (hb : ∀ x y : M, b x y = b y x)
    (n v : M) (hnn : b n n = 0) (hvn : b v n = 0) :
    (eichler b inv2 n v - LinearMap.id) ^ 3 = 0 :=
  eichlerInt_cube_sub b hb n v (inv2 * b v v) hnn hvn

end GeneralRing

section FiniteL4

open Matrix

def G4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => if i = j then 0 else -1
def pair4 (u v : Fin 4 → ℤ) : ℤ := u ⬝ᵥ (G4 *ᵥ v)
def link4 (j : Fin 4) : Fin 4 → ℤ := fun i => if i = j then 1 else 0

private def next3 : Fin 4 → Fin 4 × Fin 4 × Fin 4
  | 0 => (1, 2, 3)
  | 1 => (0, 2, 3)
  | 2 => (0, 1, 3)
  | 3 => (0, 1, 2)

def a2Basis (j : Fin 4) : (Fin 4 → ℤ) × (Fin 4 → ℤ) :=
  let (a, b, c) := next3 j
  (link4 a - link4 b, link4 b - link4 c)

private lemma pair4_link4_0 (x : Fin 4 → ℤ) : pair4 x (link4 0) = -(x 1 + x 2 + x 3) := by
  have hv : G4 *ᵥ link4 0 = ![0, -1, -1, -1] := by decide
  rw [pair4, hv, dotProduct, Fin.sum_univ_four]
  simp [Fin.isValue]; ring

private lemma pair4_link4_1 (x : Fin 4 → ℤ) : pair4 x (link4 1) = -(x 0 + x 2 + x 3) := by
  have hv : G4 *ᵥ link4 1 = ![-1, 0, -1, -1] := by decide
  rw [pair4, hv, dotProduct, Fin.sum_univ_four]
  simp [Fin.isValue]; ring

private lemma pair4_link4_2 (x : Fin 4 → ℤ) : pair4 x (link4 2) = -(x 0 + x 1 + x 3) := by
  have hv : G4 *ᵥ link4 2 = ![-1, -1, 0, -1] := by decide
  rw [pair4, hv, dotProduct, Fin.sum_univ_four]
  simp [Fin.isValue]; ring

private lemma pair4_link4_3 (x : Fin 4 → ℤ) : pair4 x (link4 3) = -(x 0 + x 1 + x 2) := by
  have hv : G4 *ᵥ link4 3 = ![-1, -1, -1, 0] := by decide
  rw [pair4, hv, dotProduct, Fin.sum_univ_four]
  simp [Fin.isValue]; ring

theorem L_perp_decomp (j : Fin 4) (x : Fin 4 → ℤ) :
    pair4 x (link4 j) = 0 ↔
      ∃ c1 c2 c3 : ℤ, x = c1 • link4 j + c2 • (a2Basis j).1 + c3 • (a2Basis j).2 := by
  fin_cases j
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, pair4_link4_0]
    constructor
    · intro hx
      refine ⟨x 0, x 1, -x 3, ?_⟩
      ext i; fin_cases i <;> simp [link4, a2Basis, next3, Fin.isValue] <;> omega
    · rintro ⟨c1, c2, c3, rfl⟩
      simp [link4, a2Basis, next3, Fin.isValue]
  · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, pair4_link4_1]
    constructor
    · intro hx
      refine ⟨x 1, x 0, -x 3, ?_⟩
      ext i; fin_cases i <;> simp [link4, a2Basis, next3, Fin.isValue] <;> omega
    · rintro ⟨c1, c2, c3, rfl⟩
      simp [link4, a2Basis, next3, Fin.isValue]
  · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, pair4_link4_2]
    constructor
    · intro hx
      refine ⟨x 2, x 0, -x 3, ?_⟩
      ext i; fin_cases i <;> simp [link4, a2Basis, next3, Fin.isValue] <;> omega
    · rintro ⟨c1, c2, c3, rfl⟩
      simp [link4, a2Basis, next3, Fin.isValue]
  · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, pair4_link4_3]
    constructor
    · intro hx
      refine ⟨x 3, x 0, -x 2, ?_⟩
      ext i; fin_cases i <;> simp [link4, a2Basis, next3, Fin.isValue] <;> omega
    · rintro ⟨c1, c2, c3, rfl⟩
      simp [link4, a2Basis, next3, Fin.isValue]

theorem L_perp_A2_gram (j : Fin 4) :
    let u := (a2Basis j).1
    let w := (a2Basis j).2
    !![pair4 u u, pair4 u w; pair4 w u, pair4 w w] = !![2, -1; -1, 2] := by
  fin_cases j <;> decide

end FiniteL4

section InstanceE12

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Tick.TickIsThreeClocks (b theta W)

def G12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then E8 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if j.1 < 8 then 0 else if i = j then 0 else -1

def pair12 (u v : Fin 12 → ℤ) : ℤ := u ⬝ᵥ (G12 *ᵥ v)
def embedE8 (v : Fin 8 → ℤ) : Fin 12 → ℤ := fun i => if hi : i.1 < 8 then v ⟨i.1, hi⟩ else 0
def nVec (j : Fin 4) : Fin 12 → ℤ := fun i => if i.1 = 8 + j.1 then 1 else 0

def eichler12 (n v : Fin 12 → ℤ) (hv2 : ℤ) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) + v i * (G12 *ᵥ n) j - n i * (G12 *ᵥ v) j - hv2 * n i * (G12 *ᵥ n) j

def vB : Fin 12 → ℤ := embedE8 b
def vTheta : Fin 12 → ℤ := embedE8 theta

theorem eichler12_comp_b_b :
    W *ᵥ b = b ∧
    pair12 vB vB = 30 ∧
    eichler12 (nVec 0) (-vB) 15 * eichler12 (nVec 0) (-vB) 15 =
      eichler12 (nVec 0) (-(vB + vB)) 60 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem eichler12_comp_b_theta :
    pair12 vTheta vTheta = 2 ∧
    pair12 (vB + vTheta) (vB + vTheta) = 30 ∧
    eichler12 (nVec 0) (-vB) 15 * eichler12 (nVec 0) (-vTheta) 1 =
      eichler12 (nVec 0) (-(vB + vTheta)) 15 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end InstanceE12

#print axioms eichlerInt_zero
#print axioms eichlerInt_comp
#print axioms eichlerInt_inv
#print axioms eichlerInt_preserves
#print axioms eichlerInt_sq_sub
#print axioms eichlerInt_cube_sub
#print axioms eichler_zero
#print axioms eichler_comp
#print axioms eichler_inv
#print axioms eichler_preserves
#print axioms eichler_sq_sub
#print axioms eichler_cube_sub
#print axioms L_perp_decomp
#print axioms L_perp_A2_gram
#print axioms eichler12_comp_b_b
#print axioms eichler12_comp_b_theta

end Physics.SpaceTime.ShearsAboutALink
