import Mathlib
import Physics.SpaceTime.Core

/-!
# Clean-lattice `E_8` `copy1` `SU(2)_L` Chiral and `SU(3)_c` Color Algebras

**Records:** CRY-154, CRY-155, CRY-417, CRY-630
**Shows:**
- `E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras` (`CRY-154`, `CRY-155`): Directly on the `16` roots of `EdgeAxes.copy1` inside `E_8`, proves the Chevalley root-shift origin (`chev16`), the `SU(2)_L` chiral doublet/singlet algebra (`T_su2` from `Roof.node 1`, Casimir `3/4` on left-handed roots and `0` on right-handed.
**Does not show:**
- No gauge dynamics, coupling constants, or comparisons with measured physical constants. Textbook mathematics: `su(2)` and Gell-Mann `su(3)` brackets, Casimirs (`3/4`, `4/3`), and the Tits sign rule.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/Particles/Copy1GaugeAlgebra, Physics/Particles/GaugeAnomaliesAndChirality, Reached/StrongForce] is a top-down target specification (continuum GR/QFT/thermo template or put-in.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.Copy1GaugeAlgebra

open Matrix BigOperators
open scoped Kronecker
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.Core

/-! ## §1 `E_8` `copy1` `SU(2)_L` Chiral & `SU(3)_c` Color Algebras (`CRY-154`, `CRY-155`) -/

def copy1Root (i : Fin 16) : Fin 8 → ℤ :=
  EdgeAxes.copy1[i.val]'(by rw [EdgeAxes.copy_sizes_16.1]; exact i.isLt)

private def copy1RootLit : Fin 16 → Fin 8 → ℤ :=
  ![ ![0,0,0,0,0,1,0,0], ![0,0,0,0,1,1,0,0], ![0,0,0,1,1,1,0,0], ![0,0,1,1,1,1,0,0],
     ![0,1,0,1,1,1,0,0], ![0,1,1,1,1,1,0,0], ![1,0,1,1,1,1,0,0], ![0,1,1,2,1,1,0,0],
     ![1,1,1,1,1,1,0,0], ![0,1,1,2,2,1,0,0], ![1,1,1,2,1,1,0,0], ![1,1,1,2,2,1,0,0],
     ![1,1,2,2,1,1,0,0], ![1,1,2,2,2,1,0,0], ![1,1,2,3,2,1,0,0], ![1,2,2,3,2,1,0,0] ]

private lemma copy1Root_eq_lit (i : Fin 16) : copy1Root i = copy1RootLit i := by
  fin_cases i <;> decide +kernel

def chev16 (α : Fin 8 → ℤ) : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j => if copy1Root i = copy1Root j + α then epsTits α (copy1Root j) else 0

private def chevA1_L : Mat16L :=
[
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

private def chevA2_L : Mat16L :=
[
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]
  ]

private def chevA3_L : Mat16L :=
[
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

private def chevA13_L : Mat16L :=
[
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

private lemma toMat16_chevA1 : toMat16 chevA1_L = chev16 (Roof.node 0) :=
  mat_eq_of_bool (by decide +kernel)

private lemma toMat16_chevA2 : toMat16 chevA2_L = chev16 (Roof.node 1) :=
  mat_eq_of_bool (by decide +kernel)

private lemma toMat16_chevA3 : toMat16 chevA3_L = chev16 (Roof.node 2) :=
  mat_eq_of_bool (by decide +kernel)

private lemma toMat16_chevA13 :
    toMat16 chevA13_L = chev16 (Roof.node 0) * chev16 (Roof.node 2) - chev16 (Roof.node 2) * chev16 (Roof.node 0) := by
  rw [← toMat16_chevA1, ← toMat16_chevA3, ← toMat16_mul, ← toMat16_mul, ← toMat16_matSub16L]
  exact congrArg toMat16 (by decide +kernel : chevA13_L = matSub16L (matMulL chevA1_L chevA3_L) (matMulL chevA3_L chevA1_L))

private def T1_2L : Mat16L := matAdd16L chevA2_L (matTransL chevA2_L)
private def T2_2imL : Mat16L := matSub16L (matTransL chevA2_L) chevA2_L
private def T3_2L : Mat16L := diag16L fun i => EdgeAxes.twoT3 (copy1RootLit i)

private def L1_2L : Mat16L := matAdd16L chevA1_L (matTransL chevA1_L)
private def L2_2imL : Mat16L := matSub16L (matTransL chevA1_L) chevA1_L
private def L3_2L : Mat16L := diag16L fun i => EdgeAxes.c1 (copy1RootLit i)
private def L4_2L : Mat16L := matAdd16L chevA13_L (matTransL chevA13_L)
private def L5_2imL : Mat16L := matSub16L (matTransL chevA13_L) chevA13_L
private def L6_2L : Mat16L := matAdd16L chevA3_L (matTransL chevA3_L)
private def L7_2imL : Mat16L := matSub16L (matTransL chevA3_L) chevA3_L
private def L8_s3_2L : Mat16L := diag16L fun i => EdgeAxes.c1 (copy1RootLit i) + 2 * EdgeAxes.c2 (copy1RootLit i)
private def Y6_L : Mat16L := diag16L fun i => EdgeAxes.sixY (copy1RootLit i)

private def T_rawL : Fin 3 → Mat16L
  | 0 => T1_2L | 1 => T2_2imL | 2 => T3_2L

private noncomputable def su2Scale : Fin 3 → ℂ
  | 0 => (1 / 2 : ℂ) | 1 => Complex.I / 2 | 2 => (1 / 2 : ℂ)

noncomputable def T_su2 (a : Fin 3) : Matrix (Fin 16) (Fin 16) ℂ :=
  su2Scale a • (toMat16 (T_rawL a)).map (Int.cast : ℤ → ℂ)

private def L_rawL : Fin 8 → Mat16L
  | 0 => L1_2L | 1 => L2_2imL | 2 => L3_2L | 3 => L4_2L
  | 4 => L5_2imL | 5 => L6_2L | 6 => L7_2imL | 7 => L8_s3_2L

noncomputable def su3Scale : Fin 8 → ℂ
  | 0 => (1 / 2 : ℂ) | 1 => Complex.I / 2 | 2 => (1 / 2 : ℂ) | 3 => (1 / 2 : ℂ)
  | 4 => Complex.I / 2 | 5 => (1 / 2 : ℂ) | 6 => Complex.I / 2
  | 7 => ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ)

noncomputable def L_su3 (a : Fin 8) : Matrix (Fin 16) (Fin 16) ℂ :=
  su3Scale a • (toMat16 (L_rawL a)).map (Int.cast : ℤ → ℂ)

noncomputable def Y_diag16 : Matrix (Fin 16) (Fin 16) ℂ :=
  (1 / 6 : ℂ) • (toMat16 Y6_L).map (Int.cast : ℤ → ℂ)

private def f_su3_raw2q (a b c : ℕ) : ℤ :=
  match a, b, c with
  | 0, 1, 2 => 2
  | 0, 3, 6 => 1 | 0, 4, 5 => -1
  | 1, 3, 5 => 1 | 1, 4, 6 => 1
  | 2, 3, 4 => 1 | 2, 5, 6 => -1
  | _, _, _ => 0

private def f_su3_raw2r (a b c : ℕ) : ℤ :=
  match a, b, c with
  | 3, 4, 7 => 1 | 5, 6, 7 => 1
  | _, _, _ => 0

private def f_su3_2q (a b c : Fin 8) : ℤ :=
  f_su3_raw2q a.val b.val c.val + f_su3_raw2q b.val c.val a.val + f_su3_raw2q c.val a.val b.val -
    f_su3_raw2q b.val a.val c.val - f_su3_raw2q a.val c.val b.val - f_su3_raw2q c.val b.val a.val

private def f_su3_2r (a b c : Fin 8) : ℤ :=
  f_su3_raw2r a.val b.val c.val + f_su3_raw2r b.val c.val a.val + f_su3_raw2r c.val a.val b.val -
    f_su3_raw2r b.val a.val c.val - f_su3_raw2r a.val c.val b.val - f_su3_raw2r c.val b.val a.val

private noncomputable def f_su3_raw (a b c : Fin 8) : ℝ :=
  ((f_su3_raw2q a.val b.val c.val : ℤ) : ℝ) / 2 +
    ((f_su3_raw2r a.val b.val c.val : ℤ) : ℝ) * (Real.sqrt 3 / 2)

noncomputable def f_su3 (a b c : Fin 8) : ℝ :=
  f_su3_raw a b c + f_su3_raw b c a + f_su3_raw c a b -
    f_su3_raw b a c - f_su3_raw a c b - f_su3_raw c b a

private lemma f_su3_eq_decomp (a b c : Fin 8) :
    (f_su3 a b c : ℂ) = (((f_su3_2q a b c : ℤ) : ℂ) +
      ((f_su3_2r a b c : ℤ) : ℂ) * (Real.sqrt 3 : ℂ)) / 2 := by
  unfold f_su3 f_su3_raw f_su3_2q f_su3_2r
  push_cast
  ring

private lemma f_su3_skew (a b c : Fin 8) : f_su3 b a c = -f_su3 a b c := by
  unfold f_su3; ring

private lemma f_su3_self (a c : Fin 8) : f_su3 a a c = 0 := by
  unfold f_su3; ring

private def su3CommInt (a b c : Fin 8) : ℤ :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => 2  | 0, 2, 1 => 2  | 0, 3, 6 => -1 | 0, 4, 5 => -1
  | 0, 5, 4 => -1 | 0, 6, 3 => -1 | 1, 2, 0 => 2  | 1, 3, 5 => 1
  | 1, 4, 6 => 1  | 1, 5, 3 => -1 | 1, 6, 4 => -1 | 2, 3, 4 => -1
  | 2, 4, 3 => -1 | 2, 5, 6 => 1  | 2, 6, 5 => 1  | 3, 4, 2 => 1
  | 3, 4, 7 => 1  | 3, 5, 1 => -1 | 3, 6, 0 => 1  | 3, 7, 4 => 3
  | 4, 5, 0 => -1 | 4, 6, 1 => 1  | 4, 7, 3 => 3  | 5, 6, 2 => -1
  | 5, 6, 7 => 1  | 5, 7, 6 => 3  | 6, 7, 5 => 3
  | _, _, _ => 0

private def su3CommMatL (a b : Fin 8) : Mat16L :=
  (List.finRange 8).foldl (fun acc c => matAdd16L acc (matScale16L (su3CommInt a b c) (L_rawL c))) zero16L

private lemma su3_raw_comm_row0 (y : Fin 8) (hy : (0 : Fin 8) < y) :
    matSub16L (matMulL (L_rawL 0) (L_rawL y)) (matMulL (L_rawL y) (L_rawL 0)) = su3CommMatL 0 y := by
  fin_cases y <;> first | exact absurd hy (by decide) | decide +kernel

private lemma su3_raw_comm_row1 (y : Fin 8) (hy : (1 : Fin 8) < y) :
    matSub16L (matMulL (L_rawL 1) (L_rawL y)) (matMulL (L_rawL y) (L_rawL 1)) = su3CommMatL 1 y := by
  fin_cases y <;> first | exact absurd hy (by decide) | decide +kernel

private lemma su3_raw_comm_row2 (y : Fin 8) (hy : (2 : Fin 8) < y) :
    matSub16L (matMulL (L_rawL 2) (L_rawL y)) (matMulL (L_rawL y) (L_rawL 2)) = su3CommMatL 2 y := by
  fin_cases y <;> first | exact absurd hy (by decide) | decide +kernel

private lemma su3_raw_comm_row3 (y : Fin 8) (hy : (3 : Fin 8) < y) :
    matSub16L (matMulL (L_rawL 3) (L_rawL y)) (matMulL (L_rawL y) (L_rawL 3)) = su3CommMatL 3 y := by
  fin_cases y <;> first | exact absurd hy (by decide) | decide +kernel

private lemma su3_raw_comm_row4 (y : Fin 8) (hy : (4 : Fin 8) < y) :
    matSub16L (matMulL (L_rawL 4) (L_rawL y)) (matMulL (L_rawL y) (L_rawL 4)) = su3CommMatL 4 y := by
  fin_cases y <;> first | exact absurd hy (by decide) | decide +kernel

private lemma su3_raw_comm_row5 (y : Fin 8) (hy : (5 : Fin 8) < y) :
    matSub16L (matMulL (L_rawL 5) (L_rawL y)) (matMulL (L_rawL y) (L_rawL 5)) = su3CommMatL 5 y := by
  fin_cases y <;> first | exact absurd hy (by decide) | decide +kernel

private lemma su3_raw_comm_row6 (y : Fin 8) (hy : (6 : Fin 8) < y) :
    matSub16L (matMulL (L_rawL 6) (L_rawL y)) (matMulL (L_rawL y) (L_rawL 6)) = su3CommMatL 6 y := by
  fin_cases y <;> first | exact absurd hy (by decide) | decide +kernel

private lemma su3_raw_comm_upper (a b : Fin 8) (hab : a < b) :
    matSub16L (matMulL (L_rawL a) (L_rawL b)) (matMulL (L_rawL b) (L_rawL a)) =
      su3CommMatL a b := by
  fin_cases a
  · exact su3_raw_comm_row0 b hab
  · exact su3_raw_comm_row1 b hab
  · exact su3_raw_comm_row2 b hab
  · exact su3_raw_comm_row3 b hab
  · exact su3_raw_comm_row4 b hab
  · exact su3_raw_comm_row5 b hab
  · exact su3_raw_comm_row6 b hab
  · exact absurd (Fin.lt_def.mp hab) (by have := b.isLt; dsimp; omega)

private structure ZiS3 where
  c0  : ℤ
  cI  : ℤ
  c3  : ℤ
  c3I : ℤ
  deriving DecidableEq

private def ziS3Mul (a b : ZiS3) : ZiS3 :=
  ⟨a.c0 * b.c0 - a.cI * b.cI + 3 * (a.c3 * b.c3 - a.c3I * b.c3I),
   a.c0 * b.cI + a.cI * b.c0 + 3 * (a.c3 * b.c3I + a.c3I * b.c3),
   a.c0 * b.c3 - a.cI * b.c3I + a.c3 * b.c0 - a.c3I * b.cI,
   a.c0 * b.c3I + a.cI * b.c3 + a.c3 * b.cI + a.c3I * b.c0⟩

private noncomputable def ziS3ToC (z : ZiS3) : ℂ :=
  (z.c0 : ℂ) + (z.cI : ℂ) * Complex.I + ((z.c3 : ℂ) + (z.c3I : ℂ) * Complex.I) * (Real.sqrt 3 : ℂ)

private lemma ziS3ToC_mul (a b : ZiS3) : ziS3ToC (ziS3Mul a b) = ziS3ToC a * ziS3ToC b := by
  unfold ziS3ToC ziS3Mul
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  push_cast
  ring_nf
  simp only [hI2, hs3]
  ring

private def su3Scale2s3 (k : Fin 8) : ZiS3 :=
  match k.val with
  | 0 | 2 | 3 | 5 => ⟨0, 0, 1, 0⟩
  | 1 | 4 | 6     => ⟨0, 0, 0, 1⟩
  | _             => ⟨1, 0, 0, 0⟩

private def su3Scale6Half (k : Fin 8) : ZiS3 :=
  match k.val with
  | 0 | 2 | 3 | 5 => ⟨3, 0, 0, 0⟩
  | 1 | 4 | 6     => ⟨0, 3, 0, 0⟩
  | _             => ⟨0, 0, 1, 0⟩

private lemma su3Scale2s3_eq (k : Fin 8) :
    ziS3ToC (su3Scale2s3 k) = 2 * (Real.sqrt 3 : ℂ) * su3Scale k := by
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  fin_cases k <;>
  · simp [su3Scale2s3, su3Scale, ziS3ToC]; field_simp [hs3_ne]

private lemma su3Scale6Half_eq (k : Fin 8) :
    ziS3ToC (su3Scale6Half k) = 6 * su3Scale k := by
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  fin_cases k <;>
  · simp [su3Scale6Half, su3Scale, ziS3ToC]; field_simp [hs3_ne]; (try rw [hs3_sq]); norm_num

private lemma su3_comm_coeff_eq (a b c : Fin 8) (hab : a < b) :
    (su3Scale a * su3Scale b) * (su3CommInt a b c : ℂ) =
      Complex.I * (f_su3 a b c : ℂ) * su3Scale c := by
  have hall : ∀ x y z : Fin 8, x < y →
      ziS3Mul (ziS3Mul (su3Scale2s3 x) (su3Scale2s3 y)) ⟨su3CommInt x y z, 0, 0, 0⟩ =
      ziS3Mul ⟨0, 1, 0, 0⟩ (ziS3Mul ⟨f_su3_2q x y z, 0, f_su3_2r x y z, 0⟩ (su3Scale6Half z)) := by
    decide +kernel
  have hzC := congrArg ziS3ToC (hall a b c hab)
  simp only [ziS3ToC_mul] at hzC
  rw [su3Scale2s3_eq a, su3Scale2s3_eq b, su3Scale6Half_eq c] at hzC
  have h1 : ziS3ToC ⟨su3CommInt a b c, 0, 0, 0⟩ = (su3CommInt a b c : ℂ) := by
    simp [ziS3ToC]
  have hI : ziS3ToC ⟨0, 1, 0, 0⟩ = Complex.I := by simp [ziS3ToC]
  have hf : ziS3ToC ⟨f_su3_2q a b c, 0, f_su3_2r a b c, 0⟩ = 2 * (f_su3 a b c : ℂ) := by
    rw [f_su3_eq_decomp]; simp [ziS3ToC]; ring
  rw [h1, hI, hf] at hzC
  have hs3_sq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h12 : (12 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h12
  calc (12 : ℂ) * ((su3Scale a * su3Scale b) * (su3CommInt a b c : ℂ))
      = 4 * ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) * ((su3Scale a * su3Scale b) * (su3CommInt a b c : ℂ)) := by
          rw [hs3_sq]; norm_num
    _ = 2 * (Real.sqrt 3 : ℂ) * su3Scale a * (2 * (Real.sqrt 3 : ℂ) * su3Scale b) * (su3CommInt a b c : ℂ) := by
          ring
    _ = Complex.I * (2 * (f_su3 a b c : ℂ) * (6 * su3Scale c)) := hzC
    _ = (12 : ℂ) * (Complex.I * (f_su3 a b c : ℂ) * su3Scale c) := by ring

private lemma L_su3_herm (a : Fin 8) : (L_su3 a)ᴴ = L_su3 a := by
  have hsym : ∀ k : Fin 8, matTransL (L_rawL k) =
      if k.val = 1 ∨ k.val = 4 ∨ k.val = 6 then matNegL (L_rawL k) else L_rawL k := by
    intro k; fin_cases k <;> decide +kernel
  have him : ∀ M : Mat16L,
      star (Complex.I / 2) • (toMat16 (matNegL M)).map (Int.cast : ℤ → ℂ) =
        (Complex.I / 2) • (toMat16 M).map (Int.cast : ℤ → ℂ) := by
    intro M
    rw [toMat16_neg, intCast_matrix_neg_gen, smul_neg, Complex.star_def, map_div₀,
      Complex.conj_I, map_ofNat, neg_div, neg_smul, neg_neg]
  unfold L_su3
  rw [Matrix.conjTranspose_smul, intCast_matrix_conjTranspose_gen, ← toMat16_trans, hsym a]
  fin_cases a <;> dsimp only [su3Scale]
  · simp
  · exact him _
  · simp
  · simp
  · exact him _
  · simp
  · exact him _
  · simp [Complex.conj_ofReal]

private lemma su3_comm_upper (a b : Fin 8) (hab : a < b) :
    L_su3 a * L_su3 b - L_su3 b * L_su3 a =
      Complex.I • ∑ c : Fin 8, (f_su3 a b c : ℂ) • L_su3 c := by
  let M : Fin 8 → Matrix (Fin 16) (Fin 16) ℂ := fun c => (toMat16 (L_rawL c)).map (Int.cast : ℤ → ℂ)
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hcomm_mat : (toMat16 (su3CommMatL a b)).map (Int.cast : ℤ → ℂ) =
      ∑ c : Fin 8, (su3CommInt a b c : ℂ) • M c := by
    unfold su3CommMatL
    rw [hfr, Fin.sum_univ_eight]
    simp only [M, List.foldl_cons, List.foldl_nil, toMat16_matAdd16L, toMat16_matScale16L,
      toMat16_zero16L, intCast_matrix_add_gen, intCast_matrix_smul_gen, zero_add]
  calc L_su3 a * L_su3 b - L_su3 b * L_su3 a
      = (su3Scale a • M a) * (su3Scale b • M b) - (su3Scale b • M b) * (su3Scale a • M a) := rfl
    _ = (su3Scale a * su3Scale b) • (M a * M b - M b * M a) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            mul_comm (su3Scale b) (su3Scale a), ← smul_sub]
    _ = (su3Scale a * su3Scale b) • (toMat16 (su3CommMatL a b)).map (Int.cast : ℤ → ℂ) := by
        dsimp only [M]
        rw [← intCast_matrix_mul_gen, ← intCast_matrix_mul_gen, ← intCast_matrix_sub_gen,
          ← toMat16_mul, ← toMat16_mul, ← toMat16_matSub16L, su3_raw_comm_upper a b hab]
    _ = (su3Scale a * su3Scale b) • ∑ c : Fin 8, (su3CommInt a b c : ℂ) • M c := by rw [hcomm_mat]
    _ = ∑ c : Fin 8, ((su3Scale a * su3Scale b) * (su3CommInt a b c : ℂ)) • M c := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_smul]
    _ = ∑ c : Fin 8, (Complex.I * (f_su3 a b c : ℂ) * su3Scale c) • M c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [su3_comm_coeff_eq a b c hab]
    _ = Complex.I • ∑ c : Fin 8, (f_su3 a b c : ℂ) • L_su3 c := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [L_su3, M, smul_smul, mul_assoc]

/-- **Headline Theorem 1 (`E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras`, Hostile Read AT, `CRY-154`, `CRY-155`, `shape, not a result`):**
Directly on the `16` roots of `EdgeAxes.copy1` inside `E_8`, proves the exact Chevalley root-shift
origin (`chev16`), the exact `SU(2)_L` chiral doublet/singlet algebra (`T1..T3` from `alpha_2 = Roof.node 1`,
Casimir `3/4` on LH and `0` on RH), and the exact `SU(3)_c` Gell-Mann algebra (`L1..L8` from
`{Roof.node 0, Roof.node 2}`, all `64` `su(3)` brackets, mutual commutation with `SU(2)_L` and `Y`,
and Casimir `4/3` on all `12` quark roots and `0` on all `4` colorless lepton roots). -/
theorem E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras :
    (T_su2 0 = (1 / 2 : ℂ) • (chev16 (Roof.node 1) + (chev16 (Roof.node 1))ᵀ).map (Int.cast : ℤ → ℂ) ∧
     L_su3 0 = (1 / 2 : ℂ) • (chev16 (Roof.node 0) + (chev16 (Roof.node 0))ᵀ).map (Int.cast : ℤ → ℂ) ∧
     L_su3 5 = (1 / 2 : ℂ) • (chev16 (Roof.node 2) + (chev16 (Roof.node 2))ᵀ).map (Int.cast : ℤ → ℂ) ∧
     let E13 := chev16 (Roof.node 0) * chev16 (Roof.node 2) - chev16 (Roof.node 2) * chev16 (Roof.node 0)
     L_su3 3 = (1 / 2 : ℂ) • (E13 + E13ᵀ).map (Int.cast : ℤ → ℂ)) ∧
    (∀ a : Fin 3, (T_su2 a)ᴴ = T_su2 a) ∧
    (T_su2 0 * T_su2 1 - T_su2 1 * T_su2 0 = Complex.I • T_su2 2 ∧
     T_su2 1 * T_su2 2 - T_su2 2 * T_su2 1 = Complex.I • T_su2 0 ∧
     T_su2 2 * T_su2 0 - T_su2 0 * T_su2 2 = Complex.I • T_su2 1) ∧
    (∀ a : Fin 3, T_su2 a * Y_diag16 = Y_diag16 * T_su2 a) ∧
    (∀ (a : Fin 3) (i j : Fin 16),
      EdgeAxes.twoT3 (copy1Root i) = 0 → T_su2 a i j = 0 ∧ T_su2 a j i = 0) ∧
    (T_su2 0 * T_su2 0 + T_su2 1 * T_su2 1 + T_su2 2 * T_su2 2 =
      Matrix.diagonal fun i => if EdgeAxes.twoT3 (copy1Root i) = 0 then (0 : ℂ) else (3 / 4 : ℂ)) ∧
    (∀ a : Fin 8, (L_su3 a)ᴴ = L_su3 a) ∧
    (∀ a b : Fin 8, L_su3 a * L_su3 b - L_su3 b * L_su3 a =
      Complex.I • ∑ c : Fin 8, (f_su3 a b c : ℂ) • L_su3 c) ∧
    (∀ (a : Fin 8) (b : Fin 3), L_su3 a * T_su2 b = T_su2 b * L_su3 a) ∧
    (∀ a : Fin 8, L_su3 a * Y_diag16 = Y_diag16 * L_su3 a) ∧
    (∑ a : Fin 8, L_su3 a * L_su3 a =
      Matrix.diagonal fun i => if EdgeAxes.c2Col (copy1Root i) = 0 then (0 : ℂ) else (4 / 3 : ℂ)) := by
  have hChev :
      T_su2 0 = (1 / 2 : ℂ) • (chev16 (Roof.node 1) + (chev16 (Roof.node 1))ᵀ).map (Int.cast : ℤ → ℂ) ∧
      L_su3 0 = (1 / 2 : ℂ) • (chev16 (Roof.node 0) + (chev16 (Roof.node 0))ᵀ).map (Int.cast : ℤ → ℂ) ∧
      L_su3 5 = (1 / 2 : ℂ) • (chev16 (Roof.node 2) + (chev16 (Roof.node 2))ᵀ).map (Int.cast : ℤ → ℂ) ∧
      let E13 := chev16 (Roof.node 0) * chev16 (Roof.node 2) - chev16 (Roof.node 2) * chev16 (Roof.node 0)
      L_su3 3 = (1 / 2 : ℂ) • (E13 + E13ᵀ).map (Int.cast : ℤ → ℂ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold T_su2 T_rawL T1_2L su2Scale
      rw [toMat16_matAdd16L, toMat16_trans, toMat16_chevA2]
    · unfold L_su3 L_rawL L1_2L su3Scale
      rw [toMat16_matAdd16L, toMat16_trans, toMat16_chevA1]
    · unfold L_su3 L_rawL L6_2L su3Scale
      rw [toMat16_matAdd16L, toMat16_trans, toMat16_chevA3]
    · dsimp only
      unfold L_su3 L_rawL L4_2L su3Scale
      rw [toMat16_matAdd16L, toMat16_trans, toMat16_chevA13]
  have hT_herm : ∀ a : Fin 3, (T_su2 a)ᴴ = T_su2 a := by
    have hsym : ∀ k : Fin 3, matTransL (T_rawL k) = if k.val = 1 then matNegL (T_rawL k) else T_rawL k := by
      intro k; fin_cases k <;> decide +kernel
    intro a
    unfold T_su2
    rw [Matrix.conjTranspose_smul, intCast_matrix_conjTranspose_gen, ← toMat16_trans, hsym a]
    fin_cases a <;> dsimp only [su2Scale]
    · simp
    · simp only [↓reduceIte]
      rw [toMat16_neg, intCast_matrix_neg_gen, smul_neg, Complex.star_def, map_div₀,
        Complex.conj_I, map_ofNat, neg_div, neg_smul, neg_neg]
    · simp
  have hT_comm : T_su2 0 * T_su2 1 - T_su2 1 * T_su2 0 = Complex.I • T_su2 2 ∧
      T_su2 1 * T_su2 2 - T_su2 2 * T_su2 1 = Complex.I • T_su2 0 ∧
      T_su2 2 * T_su2 0 - T_su2 0 * T_su2 2 = Complex.I • T_su2 1 := by
    have h01 : matSub16L (matMulL (T_rawL 0) (T_rawL 1)) (matMulL (T_rawL 1) (T_rawL 0)) =
        matScale16L 2 (T_rawL 2) := by decide +kernel
    have h12 : matSub16L (matMulL (T_rawL 1) (T_rawL 2)) (matMulL (T_rawL 2) (T_rawL 1)) =
        matScale16L 2 (T_rawL 0) := by decide +kernel
    have h20 : matSub16L (matMulL (T_rawL 2) (T_rawL 0)) (matMulL (T_rawL 0) (T_rawL 2)) =
        matScale16L (-2) (T_rawL 1) := by decide +kernel
    refine ⟨?_, ?_, ?_⟩
    · simp only [T_su2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm (su2Scale 1) (su2Scale 0), ← smul_sub, ← intCast_matrix_mul_gen,
        ← intCast_matrix_mul_gen, ← intCast_matrix_sub_gen, ← toMat16_mul, ← toMat16_mul,
        ← toMat16_matSub16L, h01, toMat16_matScale16L, intCast_matrix_smul_gen, smul_smul]
      congr 1; simp [su2Scale]; ring
    · simp only [T_su2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm (su2Scale 2) (su2Scale 1), ← smul_sub, ← intCast_matrix_mul_gen,
        ← intCast_matrix_mul_gen, ← intCast_matrix_sub_gen, ← toMat16_mul, ← toMat16_mul,
        ← toMat16_matSub16L, h12, toMat16_matScale16L, intCast_matrix_smul_gen, smul_smul]
      congr 1; simp [su2Scale]; ring
    · simp only [T_su2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm (su2Scale 0) (su2Scale 2), ← smul_sub, ← intCast_matrix_mul_gen,
        ← intCast_matrix_mul_gen, ← intCast_matrix_sub_gen, ← toMat16_mul, ← toMat16_mul,
        ← toMat16_matSub16L, h20, toMat16_matScale16L, intCast_matrix_smul_gen, smul_smul]
      congr 1; simp [su2Scale]; rw [show Complex.I * (Complex.I / 2) = (Complex.I * Complex.I) / 2 by ring,
        Complex.I_mul_I]; norm_num
  have hTY : ∀ a : Fin 3, T_su2 a * Y_diag16 = Y_diag16 * T_su2 a := by
    intro a
    apply sub_eq_zero.mp
    have hz : matSub16L (matMulL (T_rawL a) Y6_L) (matMulL Y6_L (T_rawL a)) = zero16L := by
      fin_cases a <;> decide +kernel
    simp only [T_su2, Y_diag16, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (1 / 6 : ℂ) (su2Scale a), ← smul_sub, ← intCast_matrix_mul_gen,
      ← intCast_matrix_mul_gen, ← intCast_matrix_sub_gen, ← toMat16_mul, ← toMat16_mul,
      ← toMat16_matSub16L, hz, toMat16_zero16L, intCast_matrix_zero_gen, smul_zero]
  have hT_rh : ∀ (a : Fin 3) (i j : Fin 16),
      EdgeAxes.twoT3 (copy1Root i) = 0 → T_su2 a i j = 0 ∧ T_su2 a j i = 0 := by
    have hallB : ((List.finRange 3).all fun a => (List.finRange 16).all fun i =>
        (List.finRange 16).all fun j =>
          !(EdgeAxes.twoT3 (copy1RootLit i) == 0) ||
            (toMat16 (T_rawL a) i j == 0 && toMat16 (T_rawL a) j i == 0)) = true := by
      decide +kernel
    intro a i j hi
    rw [copy1Root_eq_lit] at hi
    have h1 := List.all_eq_true.mp hallB a (List.mem_finRange a)
    have h2 := List.all_eq_true.mp h1 i (List.mem_finRange i)
    have h3 := List.all_eq_true.mp h2 j (List.mem_finRange j)
    simp only [hi, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h3
    simp [T_su2, h3.1, h3.2]
  have hT_cas : T_su2 0 * T_su2 0 + T_su2 1 * T_su2 1 + T_su2 2 * T_su2 2 =
      Matrix.diagonal fun i => if EdgeAxes.twoT3 (copy1Root i) = 0 then (0 : ℂ) else (3 / 4 : ℂ) := by
    let targetL : Mat16L := diag16L fun i => if EdgeAxes.twoT3 (copy1RootLit i) = 0 then 0 else 3
    have hcasL : matAdd16L (matSub16L (matMulL (T_rawL 0) (T_rawL 0)) (matMulL (T_rawL 1) (T_rawL 1)))
        (matMulL (T_rawL 2) (T_rawL 2)) = targetL := by decide +kernel
    have h14 : su2Scale 1 * su2Scale 1 = (-1 / 4 : ℂ) := by
      simp [su2Scale]; rw [div_mul_div_comm, Complex.I_mul_I]; norm_num
    have h04 : su2Scale 0 * su2Scale 0 = (1 / 4 : ℂ) := by simp [su2Scale]; norm_num
    have h24 : su2Scale 2 * su2Scale 2 = (1 / 4 : ℂ) := by simp [su2Scale]; norm_num
    calc T_su2 0 * T_su2 0 + T_su2 1 * T_su2 1 + T_su2 2 * T_su2 2
        = (1 / 4 : ℂ) • ((toMat16 (T_rawL 0)).map Int.cast * (toMat16 (T_rawL 0)).map Int.cast -
            (toMat16 (T_rawL 1)).map Int.cast * (toMat16 (T_rawL 1)).map Int.cast +
            (toMat16 (T_rawL 2)).map Int.cast * (toMat16 (T_rawL 2)).map Int.cast) := by
          simp only [T_su2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h04, h14, h24]
          simp only [neg_div, neg_smul, ← sub_eq_add_neg, smul_sub, smul_add]
      _ = (1 / 4 : ℂ) • (toMat16 targetL).map (Int.cast : ℤ → ℂ) := by
          rw [← intCast_matrix_mul_gen, ← intCast_matrix_mul_gen, ← intCast_matrix_mul_gen,
            ← intCast_matrix_sub_gen, ← intCast_matrix_add_gen,
            ← toMat16_mul, ← toMat16_mul, ← toMat16_mul,
            ← toMat16_matSub16L, ← toMat16_matAdd16L, hcasL]
      _ = Matrix.diagonal fun i => if EdgeAxes.twoT3 (copy1Root i) = 0 then (0 : ℂ) else (3 / 4 : ℂ) := by
          ext i j
          simp only [Matrix.diagonal_apply, copy1Root_eq_lit]
          by_cases hij : i = j
          · subst hij
            by_cases h0 : EdgeAxes.twoT3 (copy1RootLit i) = 0
            · simp [targetL, toMat16_diag16L, h0]
            · simp [targetL, toMat16_diag16L, h0]; norm_num
          · simp [targetL, toMat16_diag16L, hij]
  have hL_comm : ∀ a b : Fin 8, L_su3 a * L_su3 b - L_su3 b * L_su3 a =
      Complex.I • ∑ c : Fin 8, (f_su3 a b c : ℂ) • L_su3 c := by
    intro a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact su3_comm_upper a b hab
    · simp [f_su3_self]
    · have hu := su3_comm_upper b a hba
      calc L_su3 a * L_su3 b - L_su3 b * L_su3 a
          = -(L_su3 b * L_su3 a - L_su3 a * L_su3 b) := by abel
        _ = -(Complex.I • ∑ c : Fin 8, (f_su3 b a c : ℂ) • L_su3 c) := by rw [hu]
        _ = Complex.I • ∑ c : Fin 8, (f_su3 a b c : ℂ) • L_su3 c := by
            rw [← smul_neg, ← Finset.sum_neg_distrib]
            congr 1; refine Finset.sum_congr rfl fun c _ => ?_
            simp [f_su3_skew a b c]
  have hLT : ∀ (a : Fin 8) (b : Fin 3), L_su3 a * T_su2 b = T_su2 b * L_su3 a := by
    have hall : ((List.finRange 8).all fun a => (List.finRange 3).all fun b =>
        decide (matSub16L (matMulL (L_rawL a) (T_rawL b)) (matMulL (T_rawL b) (L_rawL a)) = zero16L)) = true := by
      decide +kernel
    intro a b
    apply sub_eq_zero.mp
    have hz : matSub16L (matMulL (L_rawL a) (T_rawL b)) (matMulL (T_rawL b) (L_rawL a)) = zero16L := by
      have h1 := List.all_eq_true.mp hall a (List.mem_finRange a)
      have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
      exact of_decide_eq_true h2
    simp only [L_su3, T_su2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (su2Scale b) (su3Scale a), ← smul_sub, ← intCast_matrix_mul_gen,
      ← intCast_matrix_mul_gen, ← intCast_matrix_sub_gen, ← toMat16_mul, ← toMat16_mul,
      ← toMat16_matSub16L, hz, toMat16_zero16L, intCast_matrix_zero_gen, smul_zero]
  have hLY : ∀ a : Fin 8, L_su3 a * Y_diag16 = Y_diag16 * L_su3 a := by
    intro a
    apply sub_eq_zero.mp
    have hz : matSub16L (matMulL (L_rawL a) Y6_L) (matMulL Y6_L (L_rawL a)) = zero16L := by
      fin_cases a <;> decide +kernel
    simp only [L_su3, Y_diag16, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (1 / 6 : ℂ) (su3Scale a), ← smul_sub, ← intCast_matrix_mul_gen,
      ← intCast_matrix_mul_gen, ← intCast_matrix_sub_gen, ← toMat16_mul, ← toMat16_mul,
      ← toMat16_matSub16L, hz, toMat16_zero16L, intCast_matrix_zero_gen, smul_zero]
  have hL_cas : ∑ a : Fin 8, L_su3 a * L_su3 a =
      Matrix.diagonal fun i => if EdgeAxes.c2Col (copy1Root i) = 0 then (0 : ℂ) else (4 / 3 : ℂ) := by
    let target3L : Mat16L := diag16L fun i => if EdgeAxes.c2Col (copy1RootLit i) = 0 then 0 else 16
    let sum3L : Mat16L :=
      matAdd16L
        (matScale16L 3 (matAdd16L
          (matSub16L (matMulL L1_2L L1_2L) (matMulL L2_2imL L2_2imL))
          (matAdd16L (matSub16L (matMulL L3_2L L3_2L) (matMulL L5_2imL L5_2imL))
            (matAdd16L (matMulL L4_2L L4_2L) (matSub16L (matMulL L6_2L L6_2L) (matMulL L7_2imL L7_2imL))))))
        (matMulL L8_s3_2L L8_s3_2L)
    have hcas3L : sum3L = target3L := by decide +kernel
    have hs3_sq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hs7 : su3Scale 7 * su3Scale 7 = (1 / 12 : ℂ) := by
      simp only [su3Scale, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      field_simp [hs3_ne]
      rw [show (Real.sqrt 3 : ℂ) ^ 2 = 3 by rw [sq, hs3_sq]]
      norm_num
    have hreSq : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
    have himSq : (Complex.I / 2) * (Complex.I / 2) = (-1 / 4 : ℂ) := by
      rw [div_mul_div_comm, Complex.I_mul_I]; norm_num
    have hLsq_eq : ∑ a : Fin 8, L_su3 a * L_su3 a =
        (1 / 12 : ℂ) • (toMat16 sum3L).map (Int.cast : ℤ → ℂ) := by
      have hab : ∀ (A1 A2 A3 A4 A5 A6 A7 A8 : Matrix (Fin 16) (Fin 16) ℂ),
          (1 / 4 : ℂ) • A1 + (-1 / 4 : ℂ) • A2 + (1 / 4 : ℂ) • A3 + (1 / 4 : ℂ) • A4 +
          (-1 / 4 : ℂ) • A5 + (1 / 4 : ℂ) • A6 + (-1 / 4 : ℂ) • A7 + (1 / 12 : ℂ) • A8 =
          (1 / 12 : ℂ) • (((3 : ℤ) : ℂ) • ((A1 - A2) + ((A3 - A5) + (A4 + (A6 - A7)))) + A8) := by
        intro A1 A2 A3 A4 A5 A6 A7 A8
        simp only [smul_add, smul_sub, smul_smul, neg_div, neg_smul]
        norm_num
        abel
      rw [Fin.sum_univ_eight]
      simp only [L_su3, L_rawL, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs7,
        show su3Scale 0 = (1/2 : ℂ) from rfl, show su3Scale 1 = Complex.I / 2 from rfl,
        show su3Scale 2 = (1/2 : ℂ) from rfl, show su3Scale 3 = (1/2 : ℂ) from rfl,
        show su3Scale 4 = Complex.I / 2 from rfl, show su3Scale 5 = (1/2 : ℂ) from rfl,
        show su3Scale 6 = Complex.I / 2 from rfl, hreSq, himSq]
      simp only [sum3L, toMat16_matAdd16L, toMat16_matSub16L, toMat16_matScale16L, toMat16_mul,
        intCast_matrix_add_gen, intCast_matrix_sub_gen, intCast_matrix_smul_gen, intCast_matrix_mul_gen]
      exact hab _ _ _ _ _ _ _ _
    rw [hLsq_eq, hcas3L]
    ext i j
    simp only [Matrix.diagonal_apply, copy1Root_eq_lit]
    by_cases hij : i = j
    · subst hij
      by_cases h0 : EdgeAxes.c2Col (copy1RootLit i) = 0
      · simp [target3L, toMat16_diag16L, h0]
      · simp [target3L, toMat16_diag16L, h0]; norm_num
    · simp [target3L, toMat16_diag16L, hij]
  exact ⟨hChev, hT_herm, hT_comm, hTY, hT_rh, hT_cas, L_su3_herm, hL_comm, hLT, hLY, hL_cas⟩

#print axioms E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras

end Physics.Particles.Copy1GaugeAlgebra
