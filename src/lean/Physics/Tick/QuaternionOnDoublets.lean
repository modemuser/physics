import Mathlib
import Physics.E8.Basic

/-!
# Quaternions and split quaternions on doublets

**Records:** CRY-1036
**Shows:**
- `quat2_relations`: `I2^2 = -1`, `J2^2 = -1`, `K2^2 = -1`, `I2 * J2 = K2`, `J2 * K2 = I2`, `K2 * I2 = J2`, `J2 * I2 = -K2`, `K2 * J2 = -I2`, `I2 * K2 = -J2` over `ℤ[i]`.
- `quat4_relations`, `rot2_sq`: `4 × 4` integer matrices `I4, J4, K4` obey the exact same quaternion relations, and the `2 × 2` real plane rotation `rot2 q = [[0, -q], [q, 0]]` obeys `rot2 q ^ 2 = -(q^2) • 1`.
- `split_quat_relations`: `X1^2 = -1`, `X2^2 = 1`, `X3^2 = 1`, `X1 * X2 = X3`, `X2 * X1 = -X3`, `X1 * X3 = -X2`, `X3 * X1 = X2`, `X2 * X3 = -X1`, `X3 * X2 = X1` over `ℤ`.
- `particle_antiparticle_sq`: for every `z : ZI`, `unit Mat z * unit Mat z = (-(z.norm Sq : ZI)) • 1`.
**Does not show:**
- Standard `sl₂` Chevalley generators `e, f, h` (`2 × 2` matrices) and Gaussian integers `ℤ[i]`.
- Embedding of `I, J, K` into the `248 × 248` adjoint matrices of `e₈` on the `112` odd states (computed in `runs 1838–1840`).
- Identification of the `112` odd states with `28` quaternions (`run 1840`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.QuaternionOnDoublets

open Matrix

/-- Explicit Gaussian integers `ℤ[i]`. -/
@[ext]
structure ZI where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace ZI

def zero : ZI := ⟨0, 0⟩
def one : ZI := ⟨1, 0⟩
def iUnit : ZI := ⟨0, 1⟩
def add (a b : ZI) : ZI := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : ZI) : ZI := ⟨-a.re, -a.im⟩
def mul (a b : ZI) : ZI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : ZI) : ZI := ⟨a.re, -a.im⟩
def normSq (a : ZI) : ℤ := a.re * a.re + a.im * a.im
def ofInt (n : ℤ) : ZI := ⟨n, 0⟩

instance : Zero ZI := ⟨zero⟩
instance : One ZI := ⟨one⟩
instance : Add ZI := ⟨add⟩
instance : Neg ZI := ⟨neg⟩
instance : Mul ZI := ⟨mul⟩
instance : IntCast ZI := ⟨ofInt⟩
instance : NatCast ZI := ⟨fun n => ofInt (n : ℤ)⟩

@[simp] lemma zero_re : (0 : ZI).re = 0 := rfl
@[simp] lemma zero_im : (0 : ZI).im = 0 := rfl
@[simp] lemma one_re : (1 : ZI).re = 1 := rfl
@[simp] lemma one_im : (1 : ZI).im = 0 := rfl
@[simp] lemma neg_re (a : ZI) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : ZI) : (-a).im = -a.im := rfl
@[simp] lemma add_re (a b : ZI) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : ZI) : (a + b).im = a.im + b.im := rfl
@[simp] lemma mul_re (a b : ZI) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] lemma mul_im (a b : ZI) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] lemma ofInt_re (n : ℤ) : (ofInt n).re = n := rfl
@[simp] lemma ofInt_im (n : ℤ) : (ofInt n).im = 0 := rfl
@[simp] lemma iUnit_re : iUnit.re = 0 := rfl
@[simp] lemma iUnit_im : iUnit.im = 1 := rfl
@[simp] lemma conj_re (a : ZI) : a.conj.re = a.re := rfl
@[simp] lemma conj_im (a : ZI) : a.conj.im = -a.im := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : ZI).re = (n : ℤ) := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : ZI).im = 0 := rfl

instance : CommRing ZI where
  add := add
  add_assoc a b c := by ext <;> simp <;> ring
  zero := zero
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := neg
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> dsimp [ZI.neg] <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := mul
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := one
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  intCast := ofInt
  intCast_ofNat n := by ext <;> rfl
  intCast_negSucc n := by
    ext
    · change (ofInt (Int.negSucc n)).re = -((ofInt ((n + 1 : ℕ) : ℤ)).re)
      simp [Int.negSucc_eq]
    · change (ofInt (Int.negSucc n)).im = -((ofInt ((n + 1 : ℕ) : ℤ)).im)
      simp
  natCast n := ofInt (n : ℤ)
  natCast_zero := by ext <;> rfl
  natCast_succ n := by ext <;> simp

end ZI

open ZI

/-! ## (a) Complex `2 × 2` matrices over `ℤ[i]` -/

def I2 : Matrix (Fin 2) (Fin 2) ZI := !![0, 1; -1, 0]
def J2 : Matrix (Fin 2) (Fin 2) ZI := !![0, iUnit; iUnit, 0]
def K2 : Matrix (Fin 2) (Fin 2) ZI := !![iUnit, 0; 0, -iUnit]

private lemma zi_i_sq : iUnit * iUnit = (-1 : ZI) := by decide

theorem quat2_relations :
    I2 * I2 = -1 ∧ J2 * J2 = -1 ∧ K2 * K2 = -1 ∧
    I2 * J2 = K2 ∧ J2 * K2 = I2 ∧ K2 * I2 = J2 ∧
    J2 * I2 = -K2 ∧ K2 * J2 = -I2 ∧ I2 * K2 = -J2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-! ## (b) Real `4 × 4` integer matrices on `ℝ⁴` -/

def I4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 0,  0,  1,  0;
      0,  0,  0,  1;
     -1,  0,  0,  0;
      0, -1,  0,  0]

def J4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,  0,  0, -1;
     0,  0,  1,  0;
     0, -1,  0,  0;
     1,  0,  0,  0]

def K4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, -1,  0,  0;
     1,  0,  0,  0;
     0,  0,  0,  1;
     0,  0, -1,  0]

theorem quat4_relations :
    I4 * I4 = -1 ∧ J4 * J4 = -1 ∧ K4 * K4 = -1 ∧
    I4 * J4 = K4 ∧ J4 * K4 = I4 ∧ K4 * I4 = J4 ∧
    J4 * I4 = -K4 ∧ K4 * J4 = -I4 ∧ I4 * K4 = -J4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- Real `2 × 2` rotation generator `[[0, -q], [q, 0]]` of rate `q = α(h)` on a root plane. -/
def rot2 (q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, -q; q, 0]

theorem rot2_sq (q : ℤ) : rot2 q * rot2 q = (-(q * q)) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [rot2, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## (c) Split quaternions (`2 × 2` integer matrices) -/

def X1 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]
def X2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
def X3 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

theorem split_quat_relations :
    X1 * X1 = -1 ∧ X2 * X2 = 1 ∧ X3 * X3 = 1 ∧
    X1 * X2 = X3 ∧ X2 * X1 = -X3 ∧
    X1 * X3 = -X2 ∧ X3 * X1 = X2 ∧
    X2 * X3 = -X1 ∧ X3 * X2 = X1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-! ## (d) Particle and antiparticle as one complex number `z e - conj(z) f` -/

def unitMat (z : ZI) : Matrix (Fin 2) (Fin 2) ZI := !![0, z; -z.conj, 0]

theorem particle_antiparticle_sq (z : ZI) :
    unitMat z * unitMat z = (ofInt (-z.normSq)) • (1 : Matrix (Fin 2) (Fin 2) ZI) := by
  ext r c
  · fin_cases r <;> fin_cases c <;> simp [unitMat, Matrix.mul_apply, Fin.sum_univ_two, ZI.normSq]
  · fin_cases r <;> fin_cases c <;> simp [unitMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

#print axioms quat2_relations
#print axioms quat4_relations
#print axioms rot2_sq
#print axioms split_quat_relations
#print axioms particle_antiparticle_sq

end Physics.Tick.QuaternionOnDoublets
