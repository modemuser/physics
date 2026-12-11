import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.StandardModelBase
import Physics.Particles.ThreeGenerations
import Physics.Particles.WeinbergAngle
import Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP
import Reached.HiggsAndPhoton
import Reached.E10Symmetric126YukawaAndPetersonSupertrace
import Reached.HorizonThermodynamics
import Reached.QuaternionicE1GravityAndHorizonWalk

/-!
# `Z_5` `SU(5)_{vis} x SU(5)_{hid}` `5bar`-Anarchy & Seesaw Escape, `V_YM = 0` D-Flat `45 + 15` Dimopoulos-Wilczek Escape & Steinberg `W(E_8)` No-Go, and Bloch Zero-Sum UV Horizon / Two-Sided Wormhole / `T_H^2` Evaporation (`W7-1`, `W7-2`, `W7-3`)

**Records:** CRY-157, CRY-176, CRY-180, CRY-460, CRY-470
**Shows:**
- **§1 `Z_5` `SU(5)_{vis} x SU(5)_{hid}` `5bar`-Anarchy & Breaking the Abelian Seesaw No-Go (`W7-1`):**
- Exact `Z_5` grading `r 4 % 5` partitioning all `240` `E_8` roots into `40` (`(24, 1) + (1, 24)`), `50` (`(10, 5)`), `50` (`(5bar, 10)`), and conjugate `50 + 50` sectors.
- Exact Cartan `W = ![0, 0, 0, 0, -1, 1, 0, 0]` (dual to `hWHid = r_nu4`): splits `(10, 5)` into `(-1, 0, 0, 0, +1)` (so `I = {0, 1, 4}` is hierarchical `(-1, 0, +1)`), splits `(5bar, 10)` into `4` strictly degenerate `q = 0` copies (`{1,2}, {1,3}, {2,3}, {0,4}`), `3` at `q = -1`, and `3` at `q = +1`, and vanishes.
- Exact `E_{10}` `(L, f) = (1, 1)` real roots `H_{5, 00}^+`, `H_{5, 00}^0`, `H_{5, 44}^0` (`nrmE 10 = 2`, explicit Weyl descents to `node 10`, matching `W_hid` charges `+2` and `-2` and diagonal `(10, 5) + (10, 5)` pairings forbidden inside `E_8`), plus `E_8` `H_{5bar, 01}^0` (with internal `(1, 24)` `W_hid` charge.
- Exact Froggatt-Nielsen Yukawa & Type-I seesaw algebra (`Y_u ~ (eps^4, eps^2, 1)`, `Y_d, Y_e ~ (eps^2, eps, 1)`, completely unsuppressed `O(eps^0)` `M_nu`), explicit unitary `3 x 3` Takagi-diagonalizing witness `U_PMNS_wit` (`|U_ij| >= 1/3` in all `9` entries, `J = 16/225 != 0`) with non-vanishing `jarlskogJ (Y_e_FN 1.
**Does not show:**
- Dynamical moduli stabilization of `O(1)` VEVs in `(1, 24)`, dynamical generation of `P_F` in `Z_5` or `3`-family selection over `W_*`, numerical lattice/random-trial simulations (`100` draws / `N=76` time-stepping), or comparisons with measured physical constants.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/DarkEnergyHiggsGenerationsAndQuantumDarwinism, Reached/E10Symmetric126YukawaAndPetersonSupertrace, Reached/NonDegenerateDTFlavorNoGoAndUnitaryPageCurve,.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/CasiniBekensteinSecondLawAndHolography, Reached/QuaternionicE1GravityAndHorizonWalk, Reached/Z5AnarchyDW45EscapeAndBlochHorizonNoGo] is a top-down target specification.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/Horizon Inversion And Lattice Turnaround, Reached/QuaternionicE1GravityAndHorizonWalk, Reached/SingularitiesFCC12LichnerowiczAndDynamical4DEinstein,.
**Rests on:** none (mathematics only)
-/

namespace Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo

open Matrix BigOperators Filter Topology MeasureTheory Set
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Billiard.WebMotion Physics.SpaceTime.TitsShift
open Physics.Particles.EdgeAxes Physics.Tick.HalfDayWeakpair
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.Core
open Physics.Particles.StandardModelBase
open Physics.Particles.ThreeGenerations
open Physics.Particles.WeinbergAngle
open Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP
open Reached.HiggsAndPhoton
open Reached.E10Symmetric126YukawaAndPetersonSupertrace
open Reached.HorizonThermodynamics
open Reached.SchwarzschildAndEinstein
open Reached.QuaternionicE1GravityAndHorizonWalk

/-! ## §0 Common Fast Helpers (`Fin`, `8 x 8` Integer Linear Maps, & `E_{10}` Descent) -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp

private lemma fin8_cases (i : Fin 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  fin_cases i <;> simp

private def allBounded16 (L : List (Fin 8 → ℤ)) : Bool :=
  L.all fun r => (List.finRange 8).all fun i => decide (-16 ≤ r i ∧ r i < 16)

private lemma allBounded16_spec {L : List (Fin 8 → ℤ)} (h : allBounded16 L = true) :
    ∀ r ∈ L, ∀ i : Fin 8, -16 ≤ r i ∧ r i < 16 := by
  intro r hr i
  have h1 := (List.all_eq_true.mp h) r hr
  exact of_decide_eq_true ((List.all_eq_true.mp h1) i (List.mem_finRange i))

private lemma perm_by_keys {A B : List (Fin 8 → ℤ)}
    (hndA : A.Nodup)
    (hbA : allBounded16 A = true)
    (hbB : allBounded16 B = true)
    (hndBk : (B.map rootKey32).Nodup)
    (hAB : (A.map rootKey32).all (fun k => decide (k ∈ B.map rootKey32)) = true)
    (hBA : (B.map rootKey32).all (fun k => decide (k ∈ A.map rootKey32)) = true) :
    List.Perm A B := by
  have hAnd := allBounded16_spec hbA
  have hBnd := allBounded16_spec hbB
  have hndB : B.Nodup := List.Nodup.of_map rootKey32 hndBk
  refine (List.perm_ext_iff_of_nodup hndA hndB).2 fun r => ⟨fun hr => ?_, fun hr => ?_⟩
  · have hk : rootKey32 r ∈ B.map rootKey32 :=
      of_decide_eq_true ((List.all_eq_true.mp hAB) _ (List.mem_map.2 ⟨r, hr, rfl⟩))
    rcases List.mem_map.1 hk with ⟨b, hb, hkb⟩
    rwa [← rootKey32_inj (hBnd b hb) (hAnd r hr) hkb]
  · have hk : rootKey32 r ∈ A.map rootKey32 :=
      of_decide_eq_true ((List.all_eq_true.mp hBA) _ (List.mem_map.2 ⟨r, hr, rfl⟩))
    rcases List.mem_map.1 hk with ⟨a, ha, hka⟩
    rwa [← rootKey32_inj (hAnd a ha) (hBnd r hr) hka]

private lemma foldl_sE_toFun_loc (n : ℕ) :
    ∀ (steps : List (Fin n)) (l : List ℤ),
      steps.foldl (fun u k => sE n k u) (toFun (k := n) l) =
        toFun (k := n) (steps.foldl (fun acc k => reflL (cartanE n) k acc) l)
  | [], _ => rfl
  | k :: ks, l => by
      simp only [List.foldl_cons]
      rw [sE_eq_refl, ← toFun_reflL (cartanE n) k l]
      exact foldl_sE_toFun_loc n ks (reflL (cartanE n) k l)

private lemma isRoot_of_foldl_refl_loc (n : ℕ) :
    ∀ (steps : List (Fin n)) (v : Fin n → ℤ) (t : Fin n),
      steps.foldl (fun u k => Physics.E8.Storeys.refl (cartanE n) k u) v = Pi.single t 1 →
      IsRoot (cartanE n) v
  | [], v, t, h => by
      simp only [List.foldl_nil] at h
      rw [h]
      exact IsRoot.simple t
  | k :: ks, v, t, h => by
      simp only [List.foldl_cons] at h
      have ih := isRoot_of_foldl_refl_loc n ks (Physics.E8.Storeys.refl (cartanE n) k v) t h
      have hrefl := IsRoot.refl (M := cartanE n) k ih
      rwa [Ten.refl_refl (cartanE n) (cartanE_diag n) k v] at hrefl

private theorem isRoot_of_reflL_descent_loc (n : ℕ) (v : Fin n → ℤ) (vl : List ℤ)
    (hvl : toFun (k := n) vl = v) (steps : List (Fin n)) (t : Fin n)
    (hdesc : steps.foldl (fun l k => reflL (cartanE n) k l) vl = unitL n t) :
    IsRoot (cartanE n) v ∧ steps.foldl (fun u k => sE n k u) v = eVec n t := by
  have hfold : steps.foldl (fun u k => sE n k u) v = eVec n t := by
    rw [← hvl, foldl_sE_toFun_loc, hdesc, toFun_unitL]
    rfl
  have hfold_refl : steps.foldl (fun u k => Physics.E8.Storeys.refl (cartanE n) k u) v = Pi.single t 1 := by
    have hfun : (fun u k => sE n k u) = (fun u k => Physics.E8.Storeys.refl (cartanE n) k u) := by
      funext u k; exact sE_eq_refl n k u
    rwa [← hfun]
  exact ⟨isRoot_of_foldl_refl_loc n steps v t hfold_refl, hfold⟩

/-- Fast explicit `8 x 8` integer matrix-vector application avoiding `Finset.univ` overhead. -/
def applyMat8 (M : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) : Fin 8 → ℤ := fun i =>
  M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 + M i 3 * v 3 +
  M i 4 * v 4 + M i 5 * v 5 + M i 6 * v 6 + M i 7 * v 7

/-- Fast explicit `8 x 8` integer matrix multiplication. -/
def mulMat8 (A B : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j +
    A i 4 * B 4 j + A i 5 * B 5 j + A i 6 * B 6 j + A i 7 * B 7 j

lemma applyMat8_eq_mulVec (M : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) :
    applyMat8 M v = M *ᵥ v := by
  ext i
  simp [applyMat8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

lemma mulMat8_eq_mul (A B : Matrix (Fin 8) (Fin 8) ℤ) :
    mulMat8 A B = A * B := by
  ext i j
  simp [mulMat8, Matrix.mul_apply, Fin.sum_univ_eight]

private lemma giC_smul_int_zero_aux {m : ℕ} (c : ℤ) :
    giC (c • (1 : Matrix (Fin m) (Fin m) ℤ)) 0 = (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  unfold giC
  rw [intCast_matrix_smul_gen, intCast_matrix_one_gen, intCast_matrix_zero_gen, smul_zero, add_zero]

private lemma pair8_reflRoot8_invariant (r x y : Fin 8 → ℤ) (hr : pair8 r r = 2) :
    pair8 (reflRoot8 r x) (reflRoot8 r y) = pair8 x y := by
  unfold reflRoot8
  rw [pair8_sub_left, pair8_smul_left, pair8_sub_right, pair8_sub_right,
    pair8_smul_right, pair8_smul_right, hr, pair8_symm r y, pair8_symm r x]
  ring

private lemma E8lit_symm : E8litᵀ = E8lit := by decide

private lemma e8Coeff_zero_loc (r : Fin 8 → ℤ) : e8Coeff e8Zero r = 0 := by
  simp [e8Coeff, e8Zero]


/-! ## §1 `Z_5` `SU(5)_{vis} x SU(5)_{hid}` `5bar`-Anarchy & Breaking the Abelian Seesaw No-Go (`W7-1`) -/

/-! ### §1.1 `Z_5` `SU(5)_{vis} x SU(5)_{hid}` Grading & Asymmetric `W_{hid}` Charges -/

/-- `E_9` Kac vector `s = (0, 0, 0, 0, 1, 0, 0, 0; 0)` of order `5` (`kac_5 = 5`). -/
def kacS5_SU5 : Fin 9 → ℤ := ![0, 0, 0, 0, 1, 0, 0, 0, 0]

/-- `Z_5` `SU(5)_{vis} x SU(5)_{hid}` grading `r 4 % 5` on `E_8` vectors. -/
def z5SU5Grade (r : Fin 8 → ℤ) : ℤ := r 4 % 5

/-- Sector `k` of `e8Roots` under `z5SU5Grade`. -/
def z5SU5Sector (k : ℤ) : List (Fin 8 → ℤ) :=
  e8Roots.filter fun r => decide (z5SU5Grade r = k)

/-- `(24, 1)` `SU(5)_{vis}` adjoint roots (`20` roots = `a4RootsList`). -/
def su5Vis24_Roots20 : List (Fin 8 → ℤ) := a4RootsList

/-- `(1, 24)` `SU(5)_{hid}` adjoint roots (`20` roots in `k_1 = 0` orthogonal to `SU(5)_{vis}`). -/
def su5Hid24_Roots20 : List (Fin 8 → ℤ) :=
  (z5SU5Sector 0).filter fun r =>
    decide (pair8 r (Roof.node 0) = 0 ∧ pair8 r (Roof.node 1) = 0 ∧
      pair8 r (Roof.node 2) = 0 ∧ pair8 r (Roof.node 3) = 0)

/-- The `5` `4`-tail signatures `(r 4, r 5, r 6, r 7)` labeling the `5` copies of `10` in `(10, 5)`. -/
def tenTail5 : Fin 5 → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 0)
  | 1 => (1, 1, 0, 0)
  | 2 => (1, 1, 1, 0)
  | 3 => (1, 1, 1, 1)
  | 4 => (-4, -3, -2, -1)

/-- Copy `a : Fin 5` of `10_a` (`10` roots each) inside `(10, 5) = z5SU5Sector 1`. -/
def tenSU5 (a : Fin 5) : List (Fin 8 → ℤ) :=
  (z5SU5Sector 1).filter fun r => decide ((r 4, r 5, r 6, r 7) = tenTail5 a)

/-- `4`-tail signature of `5bar_{ab}` inside `(5bar, 10) = z5SU5Sector 2`. -/
def fivebarTail (a b : Fin 5) : ℤ × ℤ × ℤ × ℤ :=
  let ta := tenTail5 a
  let tb := tenTail5 b
  (ta.1 + tb.1, ta.2.1 + tb.2.1, ta.2.2.1 + tb.2.2.1, ta.2.2.2 + tb.2.2.2)

/-- Copy `5bar_{ab}` (`5` roots each) inside `(5bar, 10) = z5SU5Sector 2`. -/
def fivebarSU5 (a b : Fin 5) : List (Fin 8 → ℤ) :=
  (z5SU5Sector 2).filter fun r => decide ((r 4, r 5, r 6, r 7) = fivebarTail a b)

/-- Minimal `SU(5)_{hid}` linear functional `W = ![0, 0, 0, 0, -1, 1, 0, 0]` (`-r 4 + r 5`,
corresponding to diagonal `5`-charges `q = (-1, 0, 0, 0, +1)`). -/
def wHidFunctional (r : Fin 8 → ℤ) : ℤ := -r 4 + r 5

/-- Exact `E_8` Cartan dual vector `hWHid` for `W = ![0, 0, 0, 0, -1, 1, 0, 0]`
(coinciding identically with `r_nu4 = ![-2, -3, -4, -6, -5, -3, -2, -1]`). -/
def hWHid : Fin 8 → ℤ := r_nu4

private lemma kacS5_SU5_chk :
    (∑ i : Fin 9, Ten.delta9 i * kacS5_SU5 i) = 5 := by
  decide +kernel

private lemma e8lit_hWHid_chk :
    E8lit *ᵥ hWHid = ![0, 0, 0, 0, -1, 1, 0, 0] := by
  decide +kernel

lemma pair8_hWHid_eq (r : Fin 8 → ℤ) : pair8 hWHid r = wHidFunctional r := by
  unfold pair8 wHidFunctional
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, E8lit_symm, e8lit_hWHid_chk]
  simp [dotProduct, Fin.sum_univ_eight]

private lemma z5SU5_counts_chk :
    (z5SU5Sector 0).length = 40 ∧
    (z5SU5Sector 1).length = 50 ∧
    (z5SU5Sector 2).length = 50 ∧
    (z5SU5Sector 3).length = 50 ∧
    (z5SU5Sector 4).length = 50 ∧
    su5Vis24_Roots20.length = 20 ∧
    su5Hid24_Roots20.length = 20 ∧
    (∀ a : Fin 5, (tenSU5 a).length = 10) ∧
    (∀ a b : Fin 5, a < b → (fivebarSU5 a b).length = 5) := by
  decide +kernel

private lemma z5SU5_sector0_perm :
    List.Perm (z5SU5Sector 0) (su5Vis24_Roots20 ++ su5Hid24_Roots20) :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma z5SU5_sector3_perm :
    List.Perm (z5SU5Sector 3) ((z5SU5Sector 2).map Neg.neg) :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma z5SU5_sector4_perm :
    List.Perm (z5SU5Sector 4) ((z5SU5Sector 1).map Neg.neg) :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma wHid_charges_chk :
    (∀ r ∈ su5Vis24_Roots20, wHidFunctional r = 0) ∧
    (∀ r ∈ tenSU5 0, wHidFunctional r = -1) ∧
    (∀ r ∈ tenSU5 1, wHidFunctional r = 0) ∧
    (∀ r ∈ tenSU5 2, wHidFunctional r = 0) ∧
    (∀ r ∈ tenSU5 3, wHidFunctional r = 0) ∧
    (∀ r ∈ tenSU5 4, wHidFunctional r = 1) ∧
    (∀ r ∈ fivebarSU5 1 2 ++ fivebarSU5 1 3 ++ fivebarSU5 2 3 ++ fivebarSU5 0 4,
      wHidFunctional r = 0) ∧
    (∀ r ∈ fivebarSU5 0 1 ++ fivebarSU5 0 2 ++ fivebarSU5 0 3,
      wHidFunctional r = -1) ∧
    (∀ r ∈ fivebarSU5 1 4 ++ fivebarSU5 2 4 ++ fivebarSU5 3 4,
      wHidFunctional r = 1) ∧
    ((su5Hid24_Roots20.filter fun r => decide (wHidFunctional r = -1)).length = 6 ∧
     (su5Hid24_Roots20.filter fun r => decide (wHidFunctional r = 1)).length = 6 ∧
     (su5Hid24_Roots20.filter fun r => decide (wHidFunctional r = 0)).length = 6 ∧
     (su5Hid24_Roots20.filter fun r => decide (wHidFunctional r = 2)).length = 1 ∧
     (su5Hid24_Roots20.filter fun r => decide (wHidFunctional r = -2)).length = 1) := by
  decide +kernel

/-! ### §1.2 Exact `E_{10}` `(1, 1)` Diagonal `H_{5, aa}` Real Roots & `E_8` `H_{5bar, 01}` -/

/-- `E_8` weight of `H_{5, 00}^+` (`-(Q_{dn, 0} + u^c_0)`), carrying `W_hid = +2`. -/
def w8_H5_00_plus : Fin 8 → ℤ := ![-1, -1, -2, -3, -2, 0, 0, 0]

/-- `E_8` weight of `H_{5, 00}^0` (`-(Q_{up, 0} + u^c_0)`), carrying `W_hid = +2`. -/
def w8_H5_00_zero : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, 0, 0, 0]

/-- `E_8` weight of `H_{5, 44}^0` (`-(Q_{up, 4} + u^c_4)`), carrying `W_hid = -2`. -/
def w8_H5_44_zero : Fin 8 → ℤ := ![3, 4, 6, 9, 8, 6, 4, 2]

/-- `E_{10}` `(L, f) = (1, 1)` `(5, 15bar)` real root `H_{5, 00}^+ = (3, 5, 6, 9, 8, 8, 6, 4, 2, 1)`. -/
def v10_H5_00_plus : Fin 10 → ℤ := makeV10 w8_H5_00_plus 1 1

/-- `E_{10}` `(L, f) = (1, 1)` `(5, 15bar)` real root `H_{5, 00}^0 = (3, 4, 6, 9, 8, 8, 6, 4, 2, 1)`. -/
def v10_H5_00_zero : Fin 10 → ℤ := makeV10 w8_H5_00_zero 1 1

/-- `E_{10}` `(L, f) = (1, 1)` `(5, 15bar)` real root `H_{5, 44}^0 = (7, 10, 14, 21, 18, 14, 10, 6, 2, 1)`. -/
def v10_H5_44_zero : Fin 10 → ℤ := makeV10 w8_H5_44_zero 1 1

/-- Neutral `E_8` Higgs root `H_{5bar, {0,1}}^0 = ![1, 2, 2, 3, 2, 1, 0, 0]` (`W_hid = -1`). -/
def r_H5bar_01 : Fin 8 → ℤ := ![1, 2, 2, 3, 2, 1, 0, 0]

private def steps_H5_00_plus : List (Fin 10) :=
  [1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 7, 6, 5, 4, 3, 1, 2, 0, 3,
   2, 4, 3, 1, 5, 4, 3, 2, 0, 8, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8]

private def steps_H5_44_zero : List (Fin 10) :=
  [4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1,
   5, 4, 3, 2, 0, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6,
   5, 4, 3, 1, 2, 3, 4, 5, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3,
   2, 0, 8, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8]

private lemma steps_H5_00_plus_chk :
    steps_H5_00_plus.length = 47 ∧
    steps_H5_00_plus.foldl (fun l k => reflL (cartanE 10) k l)
      [3, 5, 6, 9, 8, 8, 6, 4, 2, 1] = unitL 10 9 := by
  decide +kernel

private lemma steps_H5_44_zero_chk :
    steps_H5_44_zero.length = 88 ∧
    steps_H5_44_zero.foldl (fun l k => reflL (cartanE 10) k l)
      [7, 10, 14, 21, 18, 14, 10, 6, 2, 1] = unitL 10 9 := by
  decide +kernel

private lemma h5_diag_props_chk :
    v10_H5_00_plus = ![3, 5, 6, 9, 8, 8, 6, 4, 2, 1] ∧
    v10_H5_00_zero = ![3, 4, 6, 9, 8, 8, 6, 4, 2, 1] ∧
    v10_H5_00_zero = sE 10 1 v10_H5_00_plus ∧
    v10_H5_44_zero = ![7, 10, 14, 21, 18, 14, 10, 6, 2, 1] ∧
    nrmE 10 v10_H5_00_plus = 2 ∧
    nrmE 10 v10_H5_00_zero = 2 ∧
    nrmE 10 v10_H5_44_zero = 2 ∧
    v10_H5_00_plus 9 = 1 ∧ v10_H5_00_plus 8 - v10_H5_00_plus 9 = 1 ∧
    v10_H5_44_zero 9 = 1 ∧ v10_H5_44_zero 8 - v10_H5_44_zero 9 = 1 ∧
    pairE 10 v10_H5_00_plus (embed10 hWHid) = 2 ∧
    pairE 10 v10_H5_00_zero (embed10 hWHid) = 2 ∧
    pairE 10 v10_H5_44_zero (embed10 hWHid) = -2 ∧
    d5Labels10 v10_H5_00_plus = ![0, 1, 0, -1, -1] ∧
    d5Labels10 v10_H5_00_zero = ![0, -1, 0, 0, -1] ∧
    d5Labels10 v10_H5_44_zero = ![0, -1, 0, 0, 1] ∧
    r_H5bar_01 ∈ fivebarSU5 0 1 ∧
    r_H5bar_01 ∈ z5SU5Sector 2 ∧
    EdgeAxes.twoT3 r_H5bar_01 = 1 ∧
    EdgeAxes.sixY r_H5bar_01 = -3 ∧
    wHidFunctional r_H5bar_01 = -1 := by
  decide +kernel

private lemma e8_10_10_h5_antisym_chk :
    let h5NeutralE8 := (z5SU5Sector 3).filter fun r =>
      decide (EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0 ∧ EdgeAxes.twoT3 r = -1 ∧ EdgeAxes.sixY r = 3)
    h5NeutralE8.length = 10 ∧
    (∀ a : Fin 5, ∀ r1 ∈ tenSU5 a, ∀ r2 ∈ tenSU5 a, -r1 - r2 ∉ h5NeutralE8) ∧
    (![-1, -2, -3, -5, -4, -3, -2, -1] : Fin 8 → ℤ) ∈ tenSU5 4 ∧
    (![-2, -2, -3, -4, -4, -3, -2, -1] : Fin 8 → ℤ) ∈ tenSU5 4 ∧
    -(![-1, -2, -3, -5, -4, -3, -2, -1] + ![-2, -2, -3, -4, -4, -3, -2, -1]) = w8_H5_44_zero ∧
    (![-2, -3, -4, -6, -4, -3, -2, -1] : Fin 8 → ℤ) ∈ tenSU5 4 ∧
    (![1, 1, 2, 3, 2, 2, 2, 1] : Fin 8 → ℤ) ∈ fivebarSU5 2 3 ∧
    (![-2, -3, -4, -6, -4, -3, -2, -1] : Fin 8 → ℤ) + ![1, 1, 2, 3, 2, 2, 2, 1] + r_H5bar_01 = 0 := by
  decide +kernel

/-! ### §1.3 Froggatt-Nielsen Yukawa Scaling, Type-I Seesaw `O(1)` `M_nu`, & Exact Unitary `U_PMNS` Witness -/

/-- Froggatt-Nielsen up-type `3 x 3` Yukawa matrix (`q_10 = (-1, 0, +1)` with flavon `q = -1` and
`H_{5, 44}` at `q = -2`): `(Y_u)_{ij} = c_{ij} eps^{4 - i - j}` (`diag ~ (eps^4, eps^2, 1)`). -/
def Y_u_FN (c_u : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => c_u i j * ((ε ^ (4 - i.val - j.val) : ℝ) : ℂ)

/-- Froggatt-Nielsen down-type `3 x 3` Yukawa matrix (`q_10 = (-1, 0, +1)`, `q_5bar = (0, 0, 0)`,
`H_{5bar, 01}` at `q = -1`): `(Y_d)_{ij} = c_{ij} eps^{2 - i}` (left-hierarchical `~ (eps^2, eps, 1)`). -/
def Y_d_FN (c_d : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => c_d i j * ((ε ^ (2 - i.val) : ℝ) : ℂ)

/-- `SU(5)`-locked charged-lepton Yukawa `Y_e = Y_dᵀ` (right-hierarchical in `10`, anarchic in `5bar`). -/
def Y_e_FN (c_d : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Y_d_FN c_d ε)ᵀ

/-- Type-I seesaw light-neutrino mass matrix `-(Y_nu * M_R_inv * Y_nuᵀ)` (`5bar`-`5bar`). -/
def seesawMnu (Y_nu M_R_inv : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  -(Y_nu * M_R_inv * Y_nuᵀ)

/-- Real integer numerator of `U_PMNS_wit = (1 / 15) * (U_Re + I U_Im)`. -/
def U_PMNS_wit_Re : Matrix (Fin 3) (Fin 3) ℤ :=
  !![10, -6, 3;
     10,  3, -6;
      5,  6, 6]

/-- Imaginary integer numerator of `U_PMNS_wit = (1 / 15) * (U_Re + I U_Im)`. -/
def U_PMNS_wit_Im : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0,  4, -8;
     0, -8,  4;
     0,  8,  8]

/-- Exact unitary `3 x 3` PMNS witness `U = O1 * R23` with simultaneous `O(1)` mixing in all `9`
entries (`|U_ij| >= 1/3`) and `J_PMNS = 16 / 225 != 0`. -/
noncomputable def U_PMNS_wit : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 15 : ℂ) • giC U_PMNS_wit_Re U_PMNS_wit_Im

/-- Diagonal heavy Majorana inverse `(1, 2, 3)` (`M_R = diag(1, 1/2, 1/3)`). -/
noncomputable def M_R_inv_wit : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, 2, 3]

/-- Seesaw light-neutrino matrix `M_nu_wit = -U_PMNS_wit * diag(1, 2, 3) * U_PMNS_witᵀ`. -/
noncomputable def M_nu_wit : Matrix (Fin 3) (Fin 3) ℂ :=
  seesawMnu U_PMNS_wit M_R_inv_wit

/-- Explicit `Z[i]` Dirac neutrino matrix `Y_nu_all9` producing `M_nu_all9 = -(Y_nu_all9 * 1 * Y_nu_all9ᵀ)`
with ALL `9` entries nonzero `O(1)` (`M1a` `5bar`-anarchy witness). -/
def Y_nu_all9 : Matrix (Fin 3) (Fin 3) ℂ :=
  giC !![1, 1, 1; 1, 1, 0; 1, 0, 1] !![0, 0, 0; 0, 0, 1; 0, 0, 0]

/-- Unsuppressed `O(eps^0)` symmetric `M_nu` with all `9` entries nonzero. -/
def M_nu_all9 : Matrix (Fin 3) (Fin 3) ℂ :=
  seesawMnu Y_nu_all9 1

private lemma det_Y_u_FN (c_u : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℝ) :
    (Y_u_FN c_u ε).det = ((ε ^ 6 : ℝ) : ℂ) * c_u.det := by
  simp only [Matrix.det_fin_three, Y_u_FN, Matrix.of_apply, Complex.ofReal_pow]
  have e00 : (ε : ℂ) ^ (4 - (0 : Fin 3).val - (0 : Fin 3).val) = (ε : ℂ) ^ 4 := rfl
  have e01 : (ε : ℂ) ^ (4 - (0 : Fin 3).val - (1 : Fin 3).val) = (ε : ℂ) ^ 3 := rfl
  have e02 : (ε : ℂ) ^ (4 - (0 : Fin 3).val - (2 : Fin 3).val) = (ε : ℂ) ^ 2 := rfl
  have e10 : (ε : ℂ) ^ (4 - (1 : Fin 3).val - (0 : Fin 3).val) = (ε : ℂ) ^ 3 := rfl
  have e11 : (ε : ℂ) ^ (4 - (1 : Fin 3).val - (1 : Fin 3).val) = (ε : ℂ) ^ 2 := rfl
  have e12 : (ε : ℂ) ^ (4 - (1 : Fin 3).val - (2 : Fin 3).val) = (ε : ℂ) ^ 1 := rfl
  have e20 : (ε : ℂ) ^ (4 - (2 : Fin 3).val - (0 : Fin 3).val) = (ε : ℂ) ^ 2 := rfl
  have e21 : (ε : ℂ) ^ (4 - (2 : Fin 3).val - (1 : Fin 3).val) = (ε : ℂ) ^ 1 := rfl
  have e22 : (ε : ℂ) ^ (4 - (2 : Fin 3).val - (2 : Fin 3).val) = (ε : ℂ) ^ 0 := rfl
  rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
  ring

private lemma det_Y_d_FN (c_d : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℝ) :
    (Y_d_FN c_d ε).det = ((ε ^ 3 : ℝ) : ℂ) * c_d.det := by
  simp only [Matrix.det_fin_three, Y_d_FN, Matrix.of_apply, Complex.ofReal_pow]
  have e0 : (ε : ℂ) ^ (2 - (0 : Fin 3).val) = (ε : ℂ) ^ 2 := rfl
  have e1 : (ε : ℂ) ^ (2 - (1 : Fin 3).val) = (ε : ℂ) ^ 1 := rfl
  have e2 : (ε : ℂ) ^ (2 - (2 : Fin 3).val) = (ε : ℂ) ^ 0 := rfl
  rw [e0, e1, e2]
  ring

private lemma seesawMnu_symm (Y_nu M_R_inv : Matrix (Fin 3) (Fin 3) ℂ) (hsym : M_R_invᵀ = M_R_inv) :
    (seesawMnu Y_nu M_R_inv)ᵀ = seesawMnu Y_nu M_R_inv := by
  unfold seesawMnu
  rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hsym, Matrix.mul_assoc]

private lemma U_PMNS_wit_unitary_chk :
    matEqBool (U_PMNS_wit_Re * U_PMNS_wit_Reᵀ - U_PMNS_wit_Im * (-U_PMNS_wit_Imᵀ))
      ((225 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) = true ∧
    matEqBool (U_PMNS_wit_Re * (-U_PMNS_wit_Imᵀ) + U_PMNS_wit_Im * U_PMNS_wit_Reᵀ) 0 = true ∧
    matEqBool (U_PMNS_wit_Reᵀ * U_PMNS_wit_Re - (-U_PMNS_wit_Imᵀ) * U_PMNS_wit_Im)
      ((225 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) = true ∧
    matEqBool (U_PMNS_wit_Reᵀ * U_PMNS_wit_Im + (-U_PMNS_wit_Imᵀ) * U_PMNS_wit_Re) 0 = true := by
  decide +kernel

private lemma U_PMNS_wit_unitary :
    U_PMNS_wit * U_PMNS_witᴴ = 1 ∧ U_PMNS_witᴴ * U_PMNS_wit = 1 := by
  rcases U_PMNS_wit_unitary_chk with ⟨h1, h2, h3, h4⟩
  have h1' := mat_eq_of_bool h1
  have h2' := mat_eq_of_bool h2
  have h3' := mat_eq_of_bool h3
  have h4' := mat_eq_of_bool h4
  have hs15 : star (1 / 15 : ℂ) = (1 / 15 : ℂ) := by norm_num
  constructor
  · unfold U_PMNS_wit
    rw [Matrix.conjTranspose_smul, hs15, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      giC_dag, giC_mul, h1', h2', giC_smul_int_zero_aux, smul_smul]
    norm_num
  · unfold U_PMNS_wit
    rw [Matrix.conjTranspose_smul, hs15, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      giC_dag, giC_mul, h3', h4', giC_smul_int_zero_aux, smul_smul]
    norm_num

private lemma U_PMNS_wit_entries_and_J :
    (∀ i j : Fin 3, (1 / 9 : ℝ) ≤ ‖U_PMNS_wit i j‖ ^ 2) ∧
    (U_PMNS_wit 0 1 * U_PMNS_wit 1 2 * star (U_PMNS_wit 0 2) * star (U_PMNS_wit 1 1)).im = 16 / 225 := by
  have hent : ∀ i j : Fin 3,
      U_PMNS_wit i j = ((U_PMNS_wit_Re i j : ℂ) + Complex.I * (U_PMNS_wit_Im i j : ℂ)) / 15 := by
    intro i j
    simp [U_PMNS_wit, giC, div_eq_inv_mul]
  have hnorm_ge : ∀ a b : ℤ, 25 ≤ a ^ 2 + b ^ 2 →
      (1 / 9 : ℝ) ≤ ‖((a : ℂ) + Complex.I * (b : ℂ)) / 15‖ ^ 2 := by
    intro a b hab
    rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.intCast_im, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul,
      zero_add]
    have hnorm15 : ‖(15 : ℂ)‖ ^ 2 = 225 := by norm_num
    rw [hnorm15]
    have habR : (25 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by exact_mod_cast hab
    linarith
  have hsq25 : ∀ i j : Fin 3, 25 ≤ U_PMNS_wit_Re i j ^ 2 + U_PMNS_wit_Im i j ^ 2 := by
    decide +kernel
  refine ⟨fun i j => by rw [hent]; exact hnorm_ge _ _ (hsq25 i j), ?_⟩
  rw [hent 0 1, hent 1 2, hent 0 2, hent 1 1]
  simp [U_PMNS_wit_Re, U_PMNS_wit_Im, Complex.mul_re, Complex.mul_im]
  norm_num

private lemma jarlskogTr_diag_herm_im (d : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : Hᴴ = H) :
    (Matrix.trace ((Matrix.diagonal (fun i => (d i : ℂ)) * H -
      H * Matrix.diagonal (fun i => (d i : ℂ))) ^ 3)).im =
      6 * (d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0) * (H 0 1 * H 1 2 * H 2 0).im := by
  have h10 : H 1 0 = star (H 0 1) := by
    have := congrFun (congrFun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have h21 : H 2 1 = star (H 1 2) := by
    have := congrFun (congrFun hH 2) 1
    simpa [Matrix.conjTranspose_apply] using this.symm
  have h02 : H 0 2 = star (H 2 0) := by
    have := congrFun (congrFun hH 0) 2
    simpa [Matrix.conjTranspose_apply] using this.symm
  set C : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.diagonal (fun i => (d i : ℂ)) * H - H * Matrix.diagonal (fun i => (d i : ℂ))
  have hC : ∀ i j : Fin 3, C i j = ((d i - d j : ℝ) : ℂ) * H i j := by
    intro i j
    simp [C, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have htr : Matrix.trace (C ^ 3) =
      C 0 1 * C 1 2 * C 2 0 + C 0 1 * C 1 2 * C 2 0 + C 0 1 * C 1 2 * C 2 0 +
      C 0 2 * C 2 1 * C 1 0 + C 0 2 * C 2 1 * C 1 0 + C 0 2 * C 2 1 * C 1 0 := by
    have hpow3 : C ^ 3 = C * (C * C) := by rw [pow_succ, pow_two, mul_assoc]
    rw [hpow3, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
    have h00 : C 0 0 = 0 := by rw [hC 0 0]; simp
    have h11 : C 1 1 = 0 := by rw [hC 1 1]; simp
    have h22 : C 2 2 = 0 := by rw [hC 2 2]; simp
    rw [h00, h11, h22]
    ring
  have h120 : C 0 1 * C 1 2 * C 2 0 =
      (((d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0) : ℝ) : ℂ) * (H 0 1 * H 1 2 * H 2 0) := by
    rw [hC 0 1, hC 1 2, hC 2 0]
    push_cast
    ring
  have h021 : C 0 2 * C 2 1 * C 1 0 =
      -(((d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0) : ℝ) : ℂ) * star (H 0 1 * H 1 2 * H 2 0) := by
    rw [hC 0 2, hC 2 1, hC 1 0, h02, h21, h10]
    simp only [star_mul', Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  rw [htr, h120, h021]
  have hexp :
      ∀ (r : ℝ) (z : ℂ),
        (((r : ℂ) * z + (r : ℂ) * z + (r : ℂ) * z +
          -(r : ℂ) * star z + -(r : ℂ) * star z + -(r : ℂ) * star z)).im =
          6 * r * z.im := by
    intro r z
    have hcomb : (r : ℂ) * z + (r : ℂ) * z + (r : ℂ) * z +
        -(r : ℂ) * star z + -(r : ℂ) * star z + -(r : ℂ) * star z =
        ((3 : ℝ) : ℂ) * (r : ℂ) * (z - star z) := by
      push_cast; ring
    rw [hcomb]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  simpa only [mul_assoc] using hexp ((d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0)) (H 0 1 * H 1 2 * H 2 0)

private lemma jarlskogJ_diag_M_nu_wit (ε : ℝ) :
    jarlskogJ (Y_e_FN 1 ε) M_nu_wit =
      (256 / 5 : ℝ) * (ε ^ 4 - ε ^ 2) * (ε ^ 2 - 1) * (1 - ε ^ 4) := by
  have hHe : Y_e_FN 1 ε * (Y_e_FN 1 ε)ᴴ =
      Matrix.diagonal (fun i : Fin 3 => ((![ε ^ 4, ε ^ 2, 1] i : ℝ) : ℂ)) := by
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [Y_e_FN, Y_d_FN, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] <;>
      ring
  have hMnu_eq : M_nu_wit =
      (1 / 45 : ℂ) • giC
        !![5, -34, -32; -34, -10, -2; -32, -2, 23]
        !![48, -60, 24; -60, 48, 24; 24, 24, -96] := by
    have hZ : matEqBool (-(U_PMNS_wit_Re * !![1,0,0;0,2,0;0,0,3] * U_PMNS_wit_Reᵀ -
        U_PMNS_wit_Im * !![1,0,0;0,2,0;0,0,3] * U_PMNS_wit_Imᵀ))
        ((5 : ℤ) • !![5, -34, -32; -34, -10, -2; -32, -2, 23]) = true ∧
      matEqBool (-(U_PMNS_wit_Re * !![1,0,0;0,2,0;0,0,3] * U_PMNS_wit_Imᵀ +
        U_PMNS_wit_Im * !![1,0,0;0,2,0;0,0,3] * U_PMNS_wit_Reᵀ))
        ((5 : ℤ) • !![48, -60, 24; -60, 48, 24; 24, 24, -96]) = true := by
      decide +kernel
    have hD : M_R_inv_wit = giC !![1, 0, 0; 0, 2, 0; 0, 0, 3] 0 := by
      ext i j
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [M_R_inv_wit, giC]
    unfold M_nu_wit seesawMnu U_PMNS_wit
    rw [hD, Matrix.transpose_smul, giC_trans, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← smul_neg, giC_mul, giC_mul, giC_neg]
    have hre := mat_eq_of_bool hZ.1
    have him := mat_eq_of_bool hZ.2
    simp only [mul_zero, sub_zero, zero_add]
    rw [hre, him]
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [giC] <;> ring
  have hHnu_eq : M_nu_wit * M_nu_witᴴ =
      (1 / 45 : ℂ) • giC
        !![193, -110, -76; -110, 172, -34; -76, -34, 265]
        !![0, 36, -72; -36, 0, 72; 72, -72, 0] := by
    have hZ : matEqBool (!![5, -34, -32; -34, -10, -2; -32, -2, 23] *
          !![5, -34, -32; -34, -10, -2; -32, -2, 23]ᵀ -
        !![48, -60, 24; -60, 48, 24; 24, 24, -96] *
          (-!![48, -60, 24; -60, 48, 24; 24, 24, -96]ᵀ))
        ((45 : ℤ) • !![193, -110, -76; -110, 172, -34; -76, -34, 265]) = true ∧
      matEqBool (!![5, -34, -32; -34, -10, -2; -32, -2, 23] *
          (-!![48, -60, 24; -60, 48, 24; 24, 24, -96]ᵀ) +
        !![48, -60, 24; -60, 48, 24; 24, 24, -96] *
          !![5, -34, -32; -34, -10, -2; -32, -2, 23]ᵀ)
        ((45 : ℤ) • !![0, 36, -72; -36, 0, 72; 72, -72, 0]) = true := by
      decide +kernel
    have hs45 : star (1 / 45 : ℂ) = (1 / 45 : ℂ) := by norm_num
    rw [hMnu_eq, Matrix.conjTranspose_smul, hs45, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      giC_dag, giC_mul, mat_eq_of_bool hZ.1, mat_eq_of_bool hZ.2]
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [giC] <;> ring
  have hHnu_herm : (M_nu_wit * M_nu_witᴴ)ᴴ = M_nu_wit * M_nu_witᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hcyc : ((M_nu_wit * M_nu_witᴴ) 0 1 * (M_nu_wit * M_nu_witᴴ) 1 2 *
      (M_nu_wit * M_nu_witᴴ) 2 0).im = 128 / 15 := by
    rw [hHnu_eq]
    simp [giC, Complex.mul_re, Complex.mul_im]
    norm_num
  unfold jarlskogJ jarlskogTr jarlskogComm
  rw [hHe, jarlskogTr_diag_herm_im ![ε ^ 4, ε ^ 2, 1] _ hHnu_herm, hcyc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

private lemma jarlskogJ_diag_M_nu_all9 (ε : ℝ) :
    (∀ i j : Fin 3, M_nu_all9 i j ≠ 0) ∧
    (M_nu_all9)ᵀ = M_nu_all9 ∧
    jarlskogJ (Y_e_FN 1 ε) M_nu_all9 =
      648 * (ε ^ 4 - ε ^ 2) * (ε ^ 2 - 1) * (1 - ε ^ 4) := by
  have hM : M_nu_all9 = giC !![-3, -2, -2; -2, -1, -1; -2, -1, -2]
      !![0, -1, 0; -1, 0, -1; 0, -1, 0] := by
    have hZ : matEqBool (-(!![1, 1, 1; 1, 1, 0; 1, 0, 1] * !![1, 1, 1; 1, 1, 0; 1, 0, 1]ᵀ -
        !![0, 0, 0; 0, 0, 1; 0, 0, 0] * !![0, 0, 0; 0, 0, 1; 0, 0, 0]ᵀ))
        !![-3, -2, -2; -2, -1, -1; -2, -1, -2] = true ∧
      matEqBool (-(!![1, 1, 1; 1, 1, 0; 1, 0, 1] * !![0, 0, 0; 0, 0, 1; 0, 0, 0]ᵀ +
        !![0, 0, 0; 0, 0, 1; 0, 0, 0] * !![1, 1, 1; 1, 1, 0; 1, 0, 1]ᵀ))
        !![0, -1, 0; -1, 0, -1; 0, -1, 0] = true := by
      decide +kernel
    unfold M_nu_all9 seesawMnu Y_nu_all9
    rw [mul_one, giC_trans, giC_mul, giC_neg, mat_eq_of_bool hZ.1, mat_eq_of_bool hZ.2]
  have hnz : ∀ i j : Fin 3, M_nu_all9 i j ≠ 0 := by
    intro i j h0
    rw [hM] at h0
    have hre := congrArg Complex.re h0
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [giC] at hre
  have hsym : M_nu_all9ᵀ = M_nu_all9 := seesawMnu_symm Y_nu_all9 1 Matrix.transpose_one
  have hHe : Y_e_FN 1 ε * (Y_e_FN 1 ε)ᴴ =
      Matrix.diagonal (fun i : Fin 3 => ((![ε ^ 4, ε ^ 2, 1] i : ℝ) : ℂ)) := by
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [Y_e_FN, Y_d_FN, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] <;>
      ring
  have hHnu : M_nu_all9 * M_nu_all9ᴴ =
      giC !![18, 10, 13; 10, 8, 7; 13, 7, 10] !![0, -4, -1; 4, 0, 3; 1, -3, 0] := by
    have hZ : matEqBool (!![-3, -2, -2; -2, -1, -1; -2, -1, -2] *
          !![-3, -2, -2; -2, -1, -1; -2, -1, -2]ᵀ -
        !![0, -1, 0; -1, 0, -1; 0, -1, 0] *
          (-!![0, -1, 0; -1, 0, -1; 0, -1, 0]ᵀ))
        !![18, 10, 13; 10, 8, 7; 13, 7, 10] = true ∧
      matEqBool (!![-3, -2, -2; -2, -1, -1; -2, -1, -2] *
          (-!![0, -1, 0; -1, 0, -1; 0, -1, 0]ᵀ) +
        !![0, -1, 0; -1, 0, -1; 0, -1, 0] *
          !![-3, -2, -2; -2, -1, -1; -2, -1, -2]ᵀ)
        !![0, -4, -1; 4, 0, 3; 1, -3, 0] = true := by
      decide +kernel
    rw [hM, giC_dag, giC_mul, mat_eq_of_bool hZ.1, mat_eq_of_bool hZ.2]
  have hHnu_herm : (M_nu_all9 * M_nu_all9ᴴ)ᴴ = M_nu_all9 * M_nu_all9ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hcyc : ((M_nu_all9 * M_nu_all9ᴴ) 0 1 * (M_nu_all9 * M_nu_all9ᴴ) 1 2 *
      (M_nu_all9 * M_nu_all9ᴴ) 2 0).im = 108 := by
    rw [hHnu]
    simp [giC, Complex.mul_re, Complex.mul_im]
    norm_num
  refine ⟨hnz, hsym, ?_⟩
  unfold jarlskogJ jarlskogTr jarlskogComm
  rw [hHe, jarlskogTr_diag_herm_im ![ε ^ 4, ε ^ 2, 1] _ hHnu_herm, hcyc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-! ### §1.4 Honest `Z_5` Trade-Offs (`5bar`/`H_{5bar}` Overlap, `Z_5 x Z_M` Sum Law, & Mechanism B No-Go) -/

private lemma z5_5bar_H5bar_overlap_chk :
    (∀ a b : Fin 5, a < b → ∀ r ∈ fivebarSU5 a b, r ∈ z5SU5Sector 2) ∧
    r_H5bar_01 ∈ z5SU5Sector 2 ∧
    (∀ r1 ∈ tenSU5 4, ∀ r2 ∈ fivebarSU5 2 3, ∀ r3 ∈ fivebarSU5 1 2,
      (z5SU5Grade r1 + z5SU5Grade r2 + z5SU5Grade r3) % 5 = 0) ∧
    (∀ r1 ∈ tenSU5 0, ∀ r2 ∈ tenSU5 1, ∀ r3 ∈ tenSU5 4, ∀ r4 ∈ fivebarSU5 1 2,
      (z5SU5Grade r1 + z5SU5Grade r2 + z5SU5Grade r3 + z5SU5Grade r4) % 5 = 0) := by
  decide +kernel

private lemma z5_ten_fivebar_tail_sum_chk :
    (∑ a : Fin 5, (tenTail5 a).1) = 0 ∧
    (∑ a : Fin 5, (tenTail5 a).2.1) = 0 ∧
    (∑ a : Fin 5, (tenTail5 a).2.2.1) = 0 ∧
    (∑ a : Fin 5, (tenTail5 a).2.2.2) = 0 ∧
    (∀ a : Fin 5, ∀ r ∈ tenSU5 a,
      (r 4, r 5, r 6, r 7) = tenTail5 a) ∧
    (∀ a b : Fin 5, a < b → ∀ r ∈ fivebarSU5 a b,
      (r 4, r 5, r 6, r 7) = fivebarTail a b) := by
  decide +kernel

/-- Universal `Z_5 x Z_M` sum obstruction (`W7-1` §2.2): for ANY `SU(5)_{vis}`-preserving additive
charge `k_2(r) = c4 * r 4 + c5 * r 5 + c6 * r 6 + c7 * r 7` mod `M`, the `5` copies of `10` sum to
`0 mod M` and `k_2(5bar_{ab}) = k_2(10_a) + k_2(10_b) mod M`; hence if any `3` distinct `10`s sit at
`k_2 ≡ 0 (mod M)`, at least `4` (not `3`) `5bar_{ab}` copies MUST also sit at `k_2 ≡ 0 (mod M)`. -/
theorem z5xZM_sum_obstruction {M : ℤ} (kTen : Fin 5 → ℤ)
    (hsum : (∑ a : Fin 5, kTen a) % M = 0)
    (i0 i1 i2 : Fin 5) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (hz0 : kTen i0 % M = 0) (hz1 : kTen i1 % M = 0) (hz2 : kTen i2 % M = 0) :
    ∃ (p1 p2 p3 p4 : Fin 5 × Fin 5),
      p1.1 < p1.2 ∧ p2.1 < p2.2 ∧ p3.1 < p3.2 ∧ p4.1 < p4.2 ∧
      [p1, p2, p3, p4].Nodup ∧
      (kTen p1.1 + kTen p1.2) % M = 0 ∧
      (kTen p2.1 + kTen p2.2) % M = 0 ∧
      (kTen p3.1 + kTen p3.2) % M = 0 ∧
      (kTen p4.1 + kTen p4.2) % M = 0 := by
  let S3 : Finset (Fin 5) := {i0, i1, i2}
  have hcard3 : S3.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]
  have hcomp_card : (Finset.univ \ S3).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard3]
  obtain ⟨j0, j1, hjne, hjset⟩ := Finset.card_eq_two.mp hcomp_card
  have hmem_compl : ∀ x : Fin 5, x ∈ Finset.univ \ S3 ↔ x ≠ i0 ∧ x ≠ i1 ∧ x ≠ i2 := by
    intro x; simp [S3]
  have hj0_ne : j0 ≠ i0 ∧ j0 ≠ i1 ∧ j0 ≠ i2 :=
    (hmem_compl j0).mp (hjset ▸ Finset.mem_insert_self j0 {j1})
  have hj1_ne : j1 ≠ i0 ∧ j1 ≠ i1 ∧ j1 ≠ i2 :=
    (hmem_compl j1).mp (hjset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j1))
  have hsum5 : ∑ a : Fin 5, kTen a = kTen i0 + kTen i1 + kTen i2 + kTen j0 + kTen j1 := by
    have huniv : (Finset.univ : Finset (Fin 5)) = S3 ∪ (Finset.univ \ S3) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ S3)).symm
    have hdisj : Disjoint S3 (Finset.univ \ S3) := disjoint_sdiff_self_right
    rw [huniv, Finset.sum_union hdisj, hjset]
    simp only [S3]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton, Finset.sum_pair hjne]
    ring
  have hd0 : M ∣ kTen i0 := Int.dvd_of_emod_eq_zero hz0
  have hd1 : M ∣ kTen i1 := Int.dvd_of_emod_eq_zero hz1
  have hd2 : M ∣ kTen i2 := Int.dvd_of_emod_eq_zero hz2
  have hcomp_zero : (kTen j0 + kTen j1) % M = 0 := by
    rw [hsum5] at hsum
    have hdsum : M ∣ kTen i0 + kTen i1 + kTen i2 + kTen j0 + kTen j1 := Int.dvd_of_emod_eq_zero hsum
    have hdrem : M ∣ kTen j0 + kTen j1 := by
      have : kTen j0 + kTen j1 = (kTen i0 + kTen i1 + kTen i2 + kTen j0 + kTen j1) -
          (kTen i0 + kTen i1 + kTen i2) := by ring
      rw [this]
      exact Int.dvd_sub hdsum (Int.dvd_add (Int.dvd_add hd0 hd1) hd2)
    exact Int.emod_eq_zero_of_dvd hdrem
  let ordPair : Fin 5 → Fin 5 → Fin 5 × Fin 5 := fun a b => if a < b then (a, b) else (b, a)
  have hord_lt : ∀ {a b : Fin 5}, a ≠ b → (ordPair a b).1 < (ordPair a b).2 := by
    intro a b hab
    rcases lt_trichotomy a b with h | rfl | h
    · simp [ordPair, h]
    · exact absurd rfl hab
    · simp [ordPair, not_lt.mpr h.le, h]
  have hord_sum : ∀ a b : Fin 5, kTen (ordPair a b).1 + kTen (ordPair a b).2 = kTen a + kTen b := by
    intro a b
    by_cases h : a < b <;> simp [ordPair, h, add_comm]
  have hord_eq : ∀ {a b c d : Fin 5}, a ≠ b → c ≠ d →
      ordPair a b = ordPair c d → ({a, b} : Finset (Fin 5)) = {c, d} := by
    intro a b c d hab hcd heq
    by_cases h1 : a < b <;> by_cases h2 : c < d
    · simp [ordPair, h1, h2] at heq; rw [heq.1, heq.2]
    · simp [ordPair, h1, h2] at heq; rw [heq.1, heq.2, Finset.pair_comm]
    · simp [ordPair, h1, h2] at heq; rw [← heq.1, ← heq.2, Finset.pair_comm]
    · simp [ordPair, h1, h2] at heq; rw [heq.1, heq.2]
  have hz01 : (kTen i0 + kTen i1) % M = 0 := Int.emod_eq_zero_of_dvd (Int.dvd_add hd0 hd1)
  have hz02 : (kTen i0 + kTen i2) % M = 0 := Int.emod_eq_zero_of_dvd (Int.dvd_add hd0 hd2)
  have hz12 : (kTen i1 + kTen i2) % M = 0 := Int.emod_eq_zero_of_dvd (Int.dvd_add hd1 hd2)
  refine ⟨ordPair i0 i1, ordPair i0 i2, ordPair i1 i2, ordPair j0 j1,
    hord_lt h01, hord_lt h02, hord_lt h12, hord_lt hjne, ?_,
    by rw [hord_sum]; exact hz01, by rw [hord_sum]; exact hz02,
    by rw [hord_sum]; exact hz12, by rw [hord_sum]; exact hcomp_zero⟩
  have hset_ne : ∀ (a b c d : Fin 5), ({a, b} : Finset (Fin 5)) = {c, d} →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d h
    have ha : a ∈ ({c, d} : Finset (Fin 5)) := h ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset (Fin 5)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hc : c ∈ ({a, b} : Finset (Fin 5)) := h.symm ▸ Finset.mem_insert_self c {d}
    have hd : d ∈ ({a, b} : Finset (Fin 5)) := h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases hc with hca | hcb <;> rcases hd with hda | hdb <;>
      omega
  have hord_ne : ∀ {a b c d : Fin 5}, a ≠ b → c ≠ d →
      (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d) → ordPair a b ≠ ordPair c d := by
    intro a b c d hab hcd hdisj heq
    rcases hset_ne a b c d (hord_eq hab hcd heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hdisj with ⟨h, _⟩ | ⟨_, h⟩ <;> exact h rfl
    · rcases hdisj with ⟨_, h⟩ | ⟨h, _⟩ <;> exact h rfl
  have h_12 : ordPair i0 i1 ≠ ordPair i0 i2 := hord_ne h01 h02 (Or.inr ⟨h01.symm, h12⟩)
  have h_13 : ordPair i0 i1 ≠ ordPair i1 i2 := hord_ne h01 h12 (Or.inl ⟨h01, h02⟩)
  have h_14 : ordPair i0 i1 ≠ ordPair j0 j1 := hord_ne h01 hjne (Or.inl ⟨hj0_ne.1.symm, hj1_ne.1.symm⟩)
  have h_23 : ordPair i0 i2 ≠ ordPair i1 i2 := hord_ne h02 h12 (Or.inl ⟨h01, h02⟩)
  have h_24 : ordPair i0 i2 ≠ ordPair j0 j1 := hord_ne h02 hjne (Or.inl ⟨hj0_ne.1.symm, hj1_ne.1.symm⟩)
  have h_34 : ordPair i1 i2 ≠ ordPair j0 j1 := hord_ne h12 hjne (Or.inl ⟨hj0_ne.2.1.symm, hj1_ne.2.1.symm⟩)
  simp [List.nodup_cons, h_12, h_13, h_14, h_23, h_24, h_34]

/-- Mechanism B `copy4`-mixing obstruction (`W7-1` §2.3): the `3` `A_3^{fam}(+4)` carrier roots
`![2, 3, 4, 6, 5, 4, 2, 1]`, `![2, 3, 4, 6, 5, 4, 3, 1]`, `![2, 3, 4, 6, 5, 4, 3, 2]` translate
`EdgeAxes.copy4` identically onto `copy1`, `copy2`, `copy3` preserving every SM charge
`(c1, c2, twoT3, sixY)`; hence ANY additive abelian charge `phi : (Fin 8 -> Z) ->+ A` assigns the
EXACT SAME value `phi f_i + phi (-f_4) = phi c_i` across all `16` SM states in `copyAt i`. -/
def mechBCarrier : Fin 3 → (Fin 8 → ℤ)
  | 0 => ![2, 3, 4, 6, 5, 4, 2, 1]
  | 1 => ![2, 3, 4, 6, 5, 4, 3, 1]
  | 2 => ![2, 3, 4, 6, 5, 4, 3, 2]

private lemma mechB_carrier_chk :
    (∀ i : Fin 3, mechBCarrier i ∈ a3FamPos4Roots3) ∧
    (∀ i : Fin 3, ∀ f4 ∈ EdgeAxes.copy4,
      f4 + mechBCarrier i ∈ copyAt ⟨i.val, by omega⟩ ∧
      EdgeAxes.c1 (f4 + mechBCarrier i) = EdgeAxes.c1 f4 ∧
      EdgeAxes.c2 (f4 + mechBCarrier i) = EdgeAxes.c2 f4 ∧
      EdgeAxes.twoT3 (f4 + mechBCarrier i) = EdgeAxes.twoT3 f4 ∧
      EdgeAxes.sixY (f4 + mechBCarrier i) = EdgeAxes.sixY f4) ∧
    (∀ i : Fin 3, ∀ fi ∈ copyAt ⟨i.val, by omega⟩, ∀ f4 ∈ EdgeAxes.copy4,
      (EdgeAxes.c1 fi = EdgeAxes.c1 f4 ∧ EdgeAxes.c2 fi = EdgeAxes.c2 f4 ∧
       EdgeAxes.twoT3 fi = EdgeAxes.twoT3 f4 ∧ EdgeAxes.sixY fi = EdgeAxes.sixY f4) →
      fi = f4 + mechBCarrier i) := by
  decide +kernel

/-- **Section 1 Theorem (`Z5_SU5Anarchy_E10H5_PMNS_And_Tradeoffs`, `W7-1`, `shape, not a result`):** -/
theorem Z5_SU5Anarchy_E10H5_PMNS_And_Tradeoffs :
    ((∑ i : Fin 9, Ten.delta9 i * kacS5_SU5 i) = 5 ∧
      (z5SU5Sector 0).length = 40 ∧ (z5SU5Sector 1).length = 50 ∧
      (z5SU5Sector 2).length = 50 ∧ (z5SU5Sector 3).length = 50 ∧ (z5SU5Sector 4).length = 50 ∧
      List.Perm (z5SU5Sector 0) (su5Vis24_Roots20 ++ su5Hid24_Roots20) ∧
      List.Perm (z5SU5Sector 3) ((z5SU5Sector 2).map Neg.neg) ∧
      List.Perm (z5SU5Sector 4) ((z5SU5Sector 1).map Neg.neg) ∧
      (∀ a : Fin 5, (tenSU5 a).length = 10) ∧
      (∀ a b : Fin 5, a < b → (fivebarSU5 a b).length = 5)) ∧
    ((∀ r : Fin 8 → ℤ, pair8 hWHid r = wHidFunctional r) ∧
      (∀ r ∈ su5Vis24_Roots20, wHidFunctional r = 0) ∧
      (∀ r ∈ tenSU5 0, wHidFunctional r = -1) ∧
      (∀ r ∈ tenSU5 1 ++ tenSU5 2 ++ tenSU5 3, wHidFunctional r = 0) ∧
      (∀ r ∈ tenSU5 4, wHidFunctional r = 1) ∧
      (∀ r ∈ fivebarSU5 1 2 ++ fivebarSU5 1 3 ++ fivebarSU5 2 3 ++ fivebarSU5 0 4,
        wHidFunctional r = 0) ∧
      (∀ r ∈ fivebarSU5 0 1 ++ fivebarSU5 0 2 ++ fivebarSU5 0 3, wHidFunctional r = -1) ∧
      (∀ r ∈ fivebarSU5 1 4 ++ fivebarSU5 2 4 ++ fivebarSU5 3 4, wHidFunctional r = 1)) ∧
    (IsRoot (cartanE 10) v10_H5_00_plus ∧ nrmE 10 v10_H5_00_plus = 2 ∧
      pairE 10 v10_H5_00_plus (embed10 hWHid) = 2 ∧
      IsRoot (cartanE 10) v10_H5_00_zero ∧ nrmE 10 v10_H5_00_zero = 2 ∧
      IsRoot (cartanE 10) v10_H5_44_zero ∧ nrmE 10 v10_H5_44_zero = 2 ∧
      pairE 10 v10_H5_44_zero (embed10 hWHid) = -2 ∧
      r_H5bar_01 ∈ fivebarSU5 0 1 ∧ wHidFunctional r_H5bar_01 = -1 ∧
      (∀ a : Fin 5, ∀ r1 ∈ tenSU5 a, ∀ r2 ∈ tenSU5 a,
        -r1 - r2 ∉ (z5SU5Sector 3).filter fun r =>
          decide (EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0 ∧
            EdgeAxes.twoT3 r = -1 ∧ EdgeAxes.sixY r = 3))) ∧
    ((∀ c_u : Matrix (Fin 3) (Fin 3) ℂ, ∀ ε : ℝ, (Y_u_FN c_u ε).det = ((ε ^ 6 : ℝ) : ℂ) * c_u.det) ∧
      (∀ c_d : Matrix (Fin 3) (Fin 3) ℂ, ∀ ε : ℝ, (Y_d_FN c_d ε).det = ((ε ^ 3 : ℝ) : ℂ) * c_d.det) ∧
      (∀ c_d : Matrix (Fin 3) (Fin 3) ℂ, ∀ ε : ℝ, Y_e_FN c_d ε = (Y_d_FN c_d ε)ᵀ) ∧
      (∀ Y_nu M_R_inv : Matrix (Fin 3) (Fin 3) ℂ, M_R_invᵀ = M_R_inv →
        (seesawMnu Y_nu M_R_inv)ᵀ = seesawMnu Y_nu M_R_inv) ∧
      (U_PMNS_wit * U_PMNS_witᴴ = 1 ∧ U_PMNS_witᴴ * U_PMNS_wit = 1) ∧
      (∀ i j : Fin 3, (1 / 9 : ℝ) ≤ ‖U_PMNS_wit i j‖ ^ 2) ∧
      (U_PMNS_wit 0 1 * U_PMNS_wit 1 2 * star (U_PMNS_wit 0 2) * star (U_PMNS_wit 1 1)).im = 16 / 225 ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        jarlskogJ (Y_e_FN 1 ε) M_nu_wit ≠ 0 ∧ jarlskogJ (Y_e_FN 1 ε) M_nu_all9 ≠ 0) ∧
      (∀ i j : Fin 3, M_nu_all9 i j ≠ 0)) ∧
    ((∀ a b : Fin 5, a < b → ∀ r ∈ fivebarSU5 a b, r ∈ z5SU5Sector 2) ∧
      r_H5bar_01 ∈ z5SU5Sector 2 ∧
      (∀ (M : ℤ) (kTen : Fin 5 → ℤ), (∑ a : Fin 5, kTen a) % M = 0 →
        ∀ i0 i1 i2 : Fin 5, i0 ≠ i1 → i0 ≠ i2 → i1 ≠ i2 →
        kTen i0 % M = 0 → kTen i1 % M = 0 → kTen i2 % M = 0 →
        ∃ p1 p2 p3 p4 : Fin 5 × Fin 5,
          p1.1 < p1.2 ∧ p2.1 < p2.2 ∧ p3.1 < p3.2 ∧ p4.1 < p4.2 ∧
          [p1, p2, p3, p4].Nodup ∧
          (kTen p1.1 + kTen p1.2) % M = 0 ∧ (kTen p2.1 + kTen p2.2) % M = 0 ∧
          (kTen p3.1 + kTen p3.2) % M = 0 ∧ (kTen p4.1 + kTen p4.2) % M = 0) ∧
      (∀ {A : Type} [AddCommGroup A] (φ : (Fin 8 → ℤ) →+ A) (i : Fin 3),
        ∀ fi ∈ copyAt ⟨i.val, by omega⟩, ∀ f4 ∈ EdgeAxes.copy4,
        (EdgeAxes.c1 fi = EdgeAxes.c1 f4 ∧ EdgeAxes.c2 fi = EdgeAxes.c2 f4 ∧
         EdgeAxes.twoT3 fi = EdgeAxes.twoT3 f4 ∧ EdgeAxes.sixY fi = EdgeAxes.sixY f4) →
        φ fi + φ (-f4) = φ (mechBCarrier i))) := by
  rcases z5SU5_counts_chk with ⟨h0l, h1l, h2l, h3l, h4l, _, _, htenl, hfbl⟩
  rcases wHid_charges_chk with ⟨hvis, ht0, ht1, ht2, ht3, ht4, hfb0, hfbn1, hfbp1, _⟩
  rcases h5_diag_props_chk with ⟨hv00p, hv00z, hv00s, hv44z, hn00p, hn00z, hn44z,
    _, _, _, _, hw00p, _, hw44z, _, _, _, h5b_mem, _, _, _, h5b_wh⟩
  rcases e8_10_10_h5_antisym_chk with ⟨_, h_anti, _⟩
  have hr00p : IsRoot (cartanE 10) v10_H5_00_plus :=
    (isRoot_of_reflL_descent_loc 10 v10_H5_00_plus [3, 5, 6, 9, 8, 8, 6, 4, 2, 1]
      (by rw [hv00p]; decide) steps_H5_00_plus 9 steps_H5_00_plus_chk.2).1
  have hr00z : IsRoot (cartanE 10) v10_H5_00_zero := by
    rw [hv00z]
    rw [hv00z] at hv00s
    rw [hv00s, sE_eq_refl]
    exact IsRoot.refl 1 hr00p
  have hr44z : IsRoot (cartanE 10) v10_H5_44_zero :=
    (isRoot_of_reflL_descent_loc 10 v10_H5_44_zero [7, 10, 14, 21, 18, 14, 10, 6, 2, 1]
      (by rw [hv44z]; decide) steps_H5_44_zero 9 steps_H5_44_zero_chk.2).1
  have h123 : ∀ r ∈ tenSU5 1 ++ tenSU5 2 ++ tenSU5 3, wHidFunctional r = 0 := by
    intro r hr
    simp only [List.mem_append] at hr
    rcases hr with (h1 | h2) | h3
    · exact ht1 r h1
    · exact ht2 r h2
    · exact ht3 r h3
  have hjar : ∀ ε : ℝ, 0 < ε → ε < 1 →
      jarlskogJ (Y_e_FN 1 ε) M_nu_wit ≠ 0 ∧ jarlskogJ (Y_e_FN 1 ε) M_nu_all9 ≠ 0 := by
    intro ε h0 h1
    have h2 : ε ^ 2 < 1 := by nlinarith
    have h4 : ε ^ 4 < ε ^ 2 := by
      have : 0 < ε ^ 2 := sq_pos_of_pos h0
      nlinarith
    have h4_1 : ε ^ 4 < 1 := by linarith
    have hprod_pos : 0 < (ε ^ 4 - ε ^ 2) * (ε ^ 2 - 1) * (1 - ε ^ 4) := by
      have ha : ε ^ 4 - ε ^ 2 < 0 := sub_neg.mpr h4
      have hb : ε ^ 2 - 1 < 0 := sub_neg.mpr h2
      have hc : 0 < 1 - ε ^ 4 := sub_pos.mpr h4_1
      exact mul_pos (mul_pos_of_neg_of_neg ha hb) hc
    rw [jarlskogJ_diag_M_nu_wit, (jarlskogJ_diag_M_nu_all9 ε).2.2]
    have hp1 : 0 < (256 / 5 : ℝ) * (ε ^ 4 - ε ^ 2) * (ε ^ 2 - 1) * (1 - ε ^ 4) := by
      rw [mul_assoc, mul_assoc, ← mul_assoc (ε ^ 4 - ε ^ 2)]
      exact mul_pos (by norm_num) hprod_pos
    have hp2 : 0 < (648 : ℝ) * (ε ^ 4 - ε ^ 2) * (ε ^ 2 - 1) * (1 - ε ^ 4) := by
      rw [mul_assoc, mul_assoc, ← mul_assoc (ε ^ 4 - ε ^ 2)]
      exact mul_pos (by norm_num) hprod_pos
    exact ⟨hp1.ne', hp2.ne'⟩
  refine ⟨⟨kacS5_SU5_chk, h0l, h1l, h2l, h3l, h4l,
      z5SU5_sector0_perm, z5SU5_sector3_perm, z5SU5_sector4_perm, htenl, hfbl⟩,
    ⟨pair8_hWHid_eq, hvis, ht0, h123, ht4, hfb0, hfbn1, hfbp1⟩,
    ⟨hr00p, hn00p, hw00p, hr00z, hn00z, hr44z, hn44z, hw44z, h5b_mem, h5b_wh, h_anti⟩,
    ⟨det_Y_u_FN, det_Y_d_FN, fun _ _ => rfl, seesawMnu_symm, U_PMNS_wit_unitary,
      U_PMNS_wit_entries_and_J.1, U_PMNS_wit_entries_and_J.2, hjar,
      (jarlskogJ_diag_M_nu_all9 1).1⟩,
    ⟨z5_5bar_H5bar_overlap_chk.1, z5_5bar_H5bar_overlap_chk.2.1,
      fun M kTen hsum i0 i1 i2 h01 h02 h12 hz0 hz1 hz2 =>
        z5xZM_sum_obstruction kTen hsum i0 i1 i2 h01 h02 h12 hz0 hz1 hz2,
      fun {A} _ φ i fi hfi f4 hf4 hsig => ?_⟩⟩
  have heq := mechB_carrier_chk.2.2 i fi hfi f4 hf4 hsig
  rw [heq, map_neg, map_add]
  abel


/-! ## §2 Exact `V_YM = 0` D-Flat `45 + 15` Dimopoulos-Wilczek Escape & Steinberg `W(E_8)` No-Go (`W7-2`)

*Full-adjoint `W8-2` scope disclosure:* Restricting the commutator kernel of `Phi_Dflat` to
`higgs24` alone leaves precisely `4` massless Higgs roots (`1 H_u + 1 H_d`, matching `huDT` / `-huDT`),
which is what `DW45Escape_VYMZero_And_SteinbergWE8Centralizer` proves here. Wave 8 (`W8-2`)
subsequently audited `Phi_Dflat` across the full `248`-dimensional `E_8` adjoint and showed that
`X^+_{nuc4}` also lifts all `copy1..4` quarks and `e^c`, keeps `D_TT` invertible, and mixes
`L(copy2, copy3) <-> H_d` into `8` RPV zero modes. -/

/-! ### §2.1 Pure `45_{B-L}`, `V_YM` Tilt Obstruction, and Exact D-Flat `45 + 15` Escape -/

/-- Rational `H_{B-L} = 2 * hBL2 = ![-2/3, -1, -4/3, -2, -1, 0, 0, 0]` (`norm^2 = 4/3`). -/
def hBLVec : Fin 8 → ℚ := (2 : ℚ) • hBL2

/-- Rational `SU(4)` `A_3` Cartan `H_{A3}(1, 0, 0, -1) = ![2, 3, 4, 6, 5, 4, 2, 1]`. -/
def hA3Int : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 2, 1]
def hA3Vec : Fin 8 → ℚ := intToRat8 hA3Int

/-- D-flat `45 + 15` Cartan direction `H_{B-L} + H_{A3}(1, 0, 0, -1)`. -/
def hDflatVec : Fin 8 → ℚ := hBLVec + hA3Vec

/-- Cleared integer vector `3 * H_{B-L} = ![-2, -3, -4, -6, -3, 0, 0, 0]`. -/
def threeBL : Fin 8 → ℤ := ![-2, -3, -4, -6, -3, 0, 0, 0]

/-- Cleared integer vector `3 * (H_{B-L} + H_{A3}) = ![4, 6, 8, 12, 12, 12, 6, 3]`. -/
def threeDflat : Fin 8 → ℤ := threeBL + (3 : ℤ) • hA3Int

/-- Cleared integer vector `6 * hY = ![-2, -3, -4, -6, 0, 0, 0, 0]`. -/
def sixHYVec : Fin 8 → ℤ := ![-2, -3, -4, -6, 0, 0, 0, 0]

/-- Embed a rational Cartan vector `v : Fin 8 -> Q` as a Hermitian `E8AlgElem`. -/
noncomputable def elemOfCartanQ (v : Fin 8 → ℚ) : E8AlgElem where
  h := fun i => ((v i : ℝ) : ℂ)
  terms := []

/-- `45_{B-L}` Cartan element `H_{B-L}` in `E8AlgElem`. -/
noncomputable def H_BL_elem : E8AlgElem := elemOfCartanQ hBLVec

/-- `SU(2)_R` Cartan element `h_{T3R}` in `E8AlgElem`. -/
noncomputable def H_T3R_elem : E8AlgElem := elemOfCartanQ hT3R

/-- `15` (`SU(4)`) Cartan element `H_{A3}(1, 0, 0, -1)` in `E8AlgElem`. -/
noncomputable def H_A3_elem : E8AlgElem := elemOfCartanQ hA3Vec

/-- Hermitian `nu^c_4` real component `X^+_{nuc4} = E_{r_nu4} + cRoot8 r_nu4 E_{-r_nu4}`. -/
def X_nuc4_plus_elem : E8AlgElem where
  h := 0
  terms := [(r_nu4, 1), (-r_nu4, (cRoot8 r_nu4 : ℂ))]

/-- Tilted `45` Cartan `Phi_1(c) = H_{B-L} + c H_{T3R}` in `C_{45}(G_{SM})`. -/
noncomputable def Phi_tilt (c : ℝ) : E8AlgElem :=
  e8Add H_BL_elem (e8Smul (c : ℂ) H_T3R_elem)

/-- Exact D-flat `45 + 15` background `Phi_Dflat = H_{B-L} + H_{A3}(1, 0, 0, -1) + X^+_{nuc4}`. -/
noncomputable def Phi_Dflat : E8AlgElem :=
  e8Add (e8Add H_BL_elem H_A3_elem) X_nuc4_plus_elem

/-- Single root generator `E_r` in `E8AlgElem`. -/
def E_root (r : Fin 8 → ℤ) : E8AlgElem where
  h := 0
  terms := [(r, 1)]

/-- `W_R^{+-}` roots inside `d5Slab5_20`. -/
def wRPlus : Fin 8 → ℤ := ![0, 0, 0, 0, 1, 0, 0, 0]
def wRMinus : Fin 8 → ℤ := ![0, 0, 0, 0, -1, 0, 0, 0]

/-- Exact `4` commuting `higgs24` roots surviving `Phi_Dflat` (`1 H_u + 1 H_d`). -/
def higgsDflat4 : List (Fin 8 → ℤ) :=
  higgs24.filter fun r => decide (pair8 threeDflat r = 0 ∧ r + r_nu4 ∉ e8Roots ∧ r - r_nu4 ∉ e8Roots)

private lemma e8lit_cartan_dflat_chk :
    E8lit *ᵥ threeBL = ![0, 0, 0, -2, 0, 3, 0, 0] ∧
    E8lit *ᵥ hA3Int = ![0, 0, 0, 0, 0, 1, -1, 0] ∧
    E8lit *ᵥ threeDflat = ![0, 0, 0, -2, 0, 6, -3, 0] ∧
    E8lit *ᵥ sixHYVec = ![0, 0, 0, -5, 6, 0, 0, 0] := by
  decide +kernel

private lemma pairQ_hBLVec_eq (r : Fin 8 → ℤ) :
    pairQ hBLVec (intToRat8 r) = (pair8 threeBL r : ℚ) / 3 := by
  have hm : E8lit.map (Int.cast : ℤ → ℚ) *ᵥ hBLVec = ![0, 0, 0, -2 / 3, 0, 1, 0, 0] := by
    ext i; fin_cases i <;>
      simp [hBLVec, hBL2, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> norm_num
  rw [pairQ_mulVec_const hBLVec _ hm]
  unfold pair8
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, E8lit_symm, e8lit_cartan_dflat_chk.1]
  simp [dotProduct, Fin.sum_univ_eight]
  ring

private lemma pairQ_hA3Vec_eq (r : Fin 8 → ℤ) :
    pairQ hA3Vec (intToRat8 r) = (pair8 hA3Int r : ℚ) := by
  unfold hA3Vec
  rw [pairQ_intToRat8]

private lemma pairQ_hDflatVec_eq (r : Fin 8 → ℤ) :
    pairQ hDflatVec (intToRat8 r) = (pair8 threeDflat r : ℚ) / 3 := by
  have hm : E8lit.map (Int.cast : ℤ → ℚ) *ᵥ hDflatVec = ![0, 0, 0, -2 / 3, 0, 2, -1, 0] := by
    ext i; fin_cases i <;>
      simp [hDflatVec, hBLVec, hBL2, hA3Vec, hA3Int, intToRat8, E8lit, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight] <;> norm_num
  rw [pairQ_mulVec_const hDflatVec _ hm]
  unfold pair8
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, E8lit_symm, e8lit_cartan_dflat_chk.2.2.1]
  simp [dotProduct, Fin.sum_univ_eight]
  ring

private lemma pair8_sixHYVec_eq (r : Fin 8 → ℤ) :
    pair8 sixHYVec r = EdgeAxes.sixY r := by
  unfold pair8 EdgeAxes.sixY
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, E8lit_symm, e8lit_cartan_dflat_chk.2.2.2]
  simp [dotProduct, Fin.sum_univ_eight]
  ring

private lemma pure45BL_dw_chk :
    (∀ r ∈ smGauge8, pair8 threeBL r = 0) ∧
    (∀ r ∈ higgs24, pair8 threeBL r = 0) ∧
    (∀ r ∈ d5Leptoquark12, pair8 threeBL r = 2 ∨ pair8 threeBL r = -2) ∧
    (∀ r ∈ coltrip36, pair8 threeBL r = 2 ∨ pair8 threeBL r = -2) ∧
    (∀ r ∈ higgs24, EdgeAxes.sixY r = 3 ∨ EdgeAxes.sixY r = -3) := by
  decide +kernel

private lemma nuc4_bracket_data_chk :
    r_nu4 ∈ e8Roots ∧ -r_nu4 ∈ e8Roots ∧ r_nu4 ≠ -r_nu4 ∧ cRoot8 r_nu4 = -1 ∧
    E8lit *ᵥ r_nu4 = ![0, 0, 0, 0, -1, 1, 0, 0] ∧
    pair8 threeBL r_nu4 = 3 ∧
    pair8 hA3Int r_nu4 = -1 ∧
    pair8 threeDflat r_nu4 = 0 := by
  decide +kernel

private lemma elemOfCartanQ_pairing (v : Fin 8 → ℚ) (r : Fin 8 → ℤ) :
    (∑ i : Fin 8, ((v i : ℝ) : ℂ) * ((E8lit *ᵥ r) i : ℂ)) =
      ((pairQ v (intToRat8 r) : ℝ) : ℂ) := by
  have hQ : pairQ v (intToRat8 r) = ∑ i : Fin 8, v i * ((E8lit *ᵥ r) i : ℚ) := by
    simp only [pairQ, dotProduct, Matrix.mulVec, Matrix.map_apply, intToRat8]
    push_cast
    rfl
  have hR : (∑ i : Fin 8, (v i : ℝ) * ((E8lit *ᵥ r) i : ℝ)) =
      (pairQ v (intToRat8 r) : ℝ) := by
    rw [hQ, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.cast_mul, Rat.cast_intCast]
  rw [← hR, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_intCast]

private lemma phi_tilt_bracket_eq (c : ℝ) :
    let br := e8Bracket (Phi_tilt c) X_nuc4_plus_elem
    br.h = 0 ∧
    (∀ r : Fin 8 → ℤ, e8Coeff br r =
      if r = r_nu4 then ((1 - c / 2 : ℝ) : ℂ)
      else if r = -r_nu4 then ((1 - c / 2 : ℝ) : ℂ)
      else 0) ∧
    (e8KillingB br br).re = -(2 - c) ^ 2 / 2 ∧
    (E8Eq br e8Zero ↔ c = 2) := by
  rcases nuc4_bracket_data_chk with ⟨_, _, hne, hcr, _, hbl, _, _⟩
  have hcr_neg : cRoot8 (-r_nu4) = -1 := by decide +kernel
  have hp_bl : pairQ hBLVec (intToRat8 r_nu4) = 1 := by
    rw [pairQ_hBLVec_eq, hbl]; norm_num
  have hp_t3r : pairQ hT3R (intToRat8 r_nu4) = -1 / 2 := by
    have hm : E8lit.map (Int.cast : ℤ → ℚ) *ᵥ hT3R = ![0, 0, 0, -1 / 2, 1, -1 / 2, 0, 0] :=
      E8_mulVec_cartanVecs.2.1
    rw [pairQ_mulVec_const hT3R _ hm]
    simp [r_nu4, Fin.sum_univ_eight]
    norm_num
  have hpair_pos : (∑ i : Fin 8, (Phi_tilt c).h i * ((E8lit *ᵥ r_nu4) i : ℂ)) =
      ((1 - c / 2 : ℝ) : ℂ) := by
    simp only [Phi_tilt, e8Add, e8Smul, H_BL_elem, H_T3R_elem, elemOfCartanQ,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    rw [elemOfCartanQ_pairing hBLVec r_nu4, hp_bl]
    have hs : (∑ i : Fin 8, (c : ℂ) * ((hT3R i : ℝ) : ℂ) * ((E8lit *ᵥ r_nu4) i : ℂ)) =
        (c : ℂ) * ∑ i : Fin 8, ((hT3R i : ℝ) : ℂ) * ((E8lit *ᵥ r_nu4) i : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hs, elemOfCartanQ_pairing hT3R r_nu4, hp_t3r]
    push_cast; ring
  have hpair_neg : (∑ i : Fin 8, (Phi_tilt c).h i * ((E8lit *ᵥ (-r_nu4)) i : ℂ)) =
      -((1 - c / 2 : ℝ) : ℂ) := by
    have hm : ∀ i : Fin 8, ((E8lit *ᵥ (-r_nu4)) i : ℂ) = -((E8lit *ᵥ r_nu4) i : ℂ) := fun i => by
      rw [Matrix.mulVec_neg, Pi.neg_apply, Int.cast_neg]
    simp_rw [hm, mul_neg, Finset.sum_neg_distrib, hpair_pos]
  let br := e8Bracket (Phi_tilt c) X_nuc4_plus_elem
  have hbrh : br.h = 0 := by
    ext i
    have ht0 : (Phi_tilt c).terms = [] := by
      simp [Phi_tilt, e8Add, e8Smul, H_BL_elem, H_T3R_elem, elemOfCartanQ]
    change (((Phi_tilt c).terms.map fun p =>
      (X_nuc4_plus_elem.terms.map fun q =>
        if p.1 = -q.1 then p.2 * q.2 * (cRoot8 p.1 : ℂ) * (p.1 i : ℂ) else 0).sum).sum) = 0
    rw [ht0]
    simp
  have hbr_terms : br.terms =
      [(r_nu4, ((1 - c / 2 : ℝ) : ℂ)), (-r_nu4, ((1 - c / 2 : ℝ) : ℂ))] := by
    have ht0 : (Phi_tilt c).terms = [] := by
      simp [Phi_tilt, e8Add, e8Smul, H_BL_elem, H_T3R_elem, elemOfCartanQ]
    change (X_nuc4_plus_elem.terms.map fun q =>
        (q.1, (∑ i : Fin 8, (Phi_tilt c).h i * ((E8lit *ᵥ q.1) i : ℂ)) * q.2)) ++
      ((Phi_tilt c).terms.map fun p =>
        (p.1, -(∑ i : Fin 8, X_nuc4_plus_elem.h i * ((E8lit *ᵥ p.1) i : ℂ)) * p.2)) ++
      ((Phi_tilt c).terms.flatMap fun p =>
        X_nuc4_plus_elem.terms.flatMap fun q => e8RootPairBracket p.1 p.2 q.1 q.2) = _
    rw [ht0]
    simp only [List.map_nil, List.flatMap_nil, List.append_nil, X_nuc4_plus_elem, List.map_cons]
    rw [hpair_pos, hpair_neg, hcr, mul_one]
    have hneg1 : -((1 - c / 2 : ℝ) : ℂ) * ((-1 : ℤ) : ℂ) = ((1 - c / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hneg1]
  have hcoeff : ∀ r : Fin 8 → ℤ, e8Coeff br r =
      if r = r_nu4 then ((1 - c / 2 : ℝ) : ℂ)
      else if r = -r_nu4 then ((1 - c / 2 : ℝ) : ℂ)
      else 0 := by
    intro r
    rw [e8Coeff, hbr_terms]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases h1 : r = r_nu4
    · subst h1
      have hne' : -r_nu4 ≠ r_nu4 := fun h => hne h.symm
      simp [hne']
    · by_cases h2 : r = -r_nu4
      · subst h2
        simp [h1, ne_comm.mp h1]
      · simp [h1, h2, ne_comm.mp h1, ne_comm.mp h2]
  have hkb : (e8KillingB br br).re = -(2 - c) ^ 2 / 2 := by
    have hne' : -r_nu4 ≠ r_nu4 := fun h => hne h.symm
    have hnn : -(-r_nu4) = r_nu4 := neg_neg r_nu4
    have hkill : e8KillingB br br = -2 * ((1 - c / 2 : ℝ) : ℂ) ^ 2 := by
      rw [e8KillingB, hbrh]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      rw [hbr_terms]
      simp [hnn, hne, hne', hcr, hcr_neg]
      ring
    rw [hkill]
    simp [Complex.mul_re, sq]
    ring
  have heq : E8Eq br e8Zero ↔ c = 2 := by
    constructor
    · intro h
      have hr := h.2 r_nu4
      rw [hcoeff r_nu4, e8Coeff_zero_loc] at hr
      simp only [ite_true] at hr
      have hre := congrArg Complex.re hr
      simp only [Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    · rintro rfl
      refine ⟨hbrh, fun r => ?_⟩
      rw [hcoeff r, e8Coeff_zero_loc]
      split_ifs <;> simp
  exact ⟨hbrh, hcoeff, hkb, heq⟩

private lemma phi_Dflat_commutes_A3_nuc4 :
    E8Eq (e8Bracket (e8Add H_BL_elem H_A3_elem) X_nuc4_plus_elem) e8Zero ∧
    V_YM_planes 1 [e8Add H_BL_elem H_A3_elem, X_nuc4_plus_elem] = 0 := by
  rcases nuc4_bracket_data_chk with ⟨_, _, _, _, _, _, _, hdflat⟩
  have hp_df : pairQ hDflatVec (intToRat8 r_nu4) = 0 := by
    rw [pairQ_hDflatVec_eq, hdflat]; norm_num
  have hpair_pos : (∑ i : Fin 8, (e8Add H_BL_elem H_A3_elem).h i * ((E8lit *ᵥ r_nu4) i : ℂ)) = 0 := by
    simp only [e8Add, H_BL_elem, H_A3_elem, elemOfCartanQ, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    rw [elemOfCartanQ_pairing hBLVec r_nu4, elemOfCartanQ_pairing hA3Vec r_nu4,
      ← Complex.ofReal_add, ← Rat.cast_add]
    have hsum : pairQ hBLVec (intToRat8 r_nu4) + pairQ hA3Vec (intToRat8 r_nu4) =
        pairQ hDflatVec (intToRat8 r_nu4) := by
      simp [pairQ, hDflatVec, dotProduct, Matrix.mulVec, add_mul, Finset.sum_add_distrib]
    rw [hsum, hp_df]
    simp
  have hpair_neg : (∑ i : Fin 8, (e8Add H_BL_elem H_A3_elem).h i * ((E8lit *ᵥ (-r_nu4)) i : ℂ)) = 0 := by
    have hm : ∀ i : Fin 8, ((E8lit *ᵥ (-r_nu4)) i : ℂ) = -((E8lit *ᵥ r_nu4) i : ℂ) := fun i => by
      rw [Matrix.mulVec_neg, Pi.neg_apply, Int.cast_neg]
    simp_rw [hm, mul_neg, Finset.sum_neg_distrib, hpair_pos, neg_zero]
  have hbrh : (e8Bracket (e8Add H_BL_elem H_A3_elem) X_nuc4_plus_elem).h = 0 := by
    ext i
    have ht0 : (e8Add H_BL_elem H_A3_elem).terms = [] := by
      simp [e8Add, H_BL_elem, H_A3_elem, elemOfCartanQ]
    change (((e8Add H_BL_elem H_A3_elem).terms.map fun p =>
      (X_nuc4_plus_elem.terms.map fun q =>
        if p.1 = -q.1 then p.2 * q.2 * (cRoot8 p.1 : ℂ) * (p.1 i : ℂ) else 0).sum).sum) = 0
    rw [ht0]
    simp
  have ht_zero : (e8Bracket (e8Add H_BL_elem H_A3_elem) X_nuc4_plus_elem).terms =
      [(r_nu4, 0), (-r_nu4, 0)] := by
    have ht0 : (e8Add H_BL_elem H_A3_elem).terms = [] := by
      simp [e8Add, H_BL_elem, H_A3_elem, elemOfCartanQ]
    change (X_nuc4_plus_elem.terms.map fun q =>
        (q.1, (∑ i : Fin 8, (e8Add H_BL_elem H_A3_elem).h i * ((E8lit *ᵥ q.1) i : ℂ)) * q.2)) ++
      ((e8Add H_BL_elem H_A3_elem).terms.map fun p =>
        (p.1, -(∑ i : Fin 8, X_nuc4_plus_elem.h i * ((E8lit *ᵥ p.1) i : ℂ)) * p.2)) ++
      ((e8Add H_BL_elem H_A3_elem).terms.flatMap fun p =>
        X_nuc4_plus_elem.terms.flatMap fun q => e8RootPairBracket p.1 p.2 q.1 q.2) = _
    rw [ht0]
    simp only [List.map_nil, List.flatMap_nil, List.append_nil, X_nuc4_plus_elem, List.map_cons]
    rw [hpair_pos, hpair_neg]
    simp
  have hbr_zero : ∀ r : Fin 8 → ℤ,
      e8Coeff (e8Bracket (e8Add H_BL_elem H_A3_elem) X_nuc4_plus_elem) r = 0 := by
    intro r
    rw [e8Coeff, ht_zero]
    simp
  have hkill0 : e8KillingB (e8Bracket (e8Add H_BL_elem H_A3_elem) X_nuc4_plus_elem)
      (e8Bracket (e8Add H_BL_elem H_A3_elem) X_nuc4_plus_elem) = 0 := by
    rw [e8KillingB, hbrh, ht_zero]
    simp
  refine ⟨⟨hbrh, fun r => by rw [hbr_zero r, e8Coeff_zero_loc]⟩, ?_⟩
  simp [V_YM_planes, pairsSym, hkill0]

private lemma e8Coeff_e8RootPairBracket_loc (a : Fin 8 → ℤ) (ca : ℂ) (b : Fin 8 → ℤ) (cb : ℂ)
    (s : Fin 8 → ℤ) :
    ((e8RootPairBracket a ca b cb).map fun p => if p.1 = s then p.2 else 0).sum =
      if a + b ∈ e8Roots ∧ a + b = s then (epsTits a b : ℂ) * ca * cb else 0 := by
  unfold e8RootPairBracket
  by_cases hm : a + b ∈ e8Roots
  · simp only [hm, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, true_and]
  · simp [hm]

private lemma phi_Dflat_bracket_root_coeffs {r : Fin 8 → ℤ}
    (hr_ne1 : r ≠ r_nu4) (hr_ne2 : r ≠ -r_nu4) :
    (e8Bracket Phi_Dflat (E_root r)).h = 0 ∧
    e8Coeff (e8Bracket Phi_Dflat (E_root r)) r = (((pair8 threeDflat r : ℝ) / 3 : ℝ) : ℂ) ∧
    e8Coeff (e8Bracket Phi_Dflat (E_root r)) (r + r_nu4) =
      (if r + r_nu4 ∈ e8Roots then (epsTits r_nu4 r : ℂ) else 0) ∧
    e8Coeff (e8Bracket Phi_Dflat (E_root r)) (r - r_nu4) =
      (if r - r_nu4 ∈ e8Roots then (epsTits (-r_nu4) r : ℂ) * (cRoot8 r_nu4 : ℂ) else 0) ∧
    (∀ s : Fin 8 → ℤ, s ≠ r → s ≠ r + r_nu4 → s ≠ r - r_nu4 →
      e8Coeff (e8Bracket Phi_Dflat (E_root r)) s = 0) := by
  have hp1 : r_nu4 ≠ -r := fun h => hr_ne2 (by rw [← neg_neg r, ← h])
  have hp2 : -r_nu4 ≠ -r := fun h => hr_ne1 (neg_inj.mp h).symm
  have hbrh : (e8Bracket Phi_Dflat (E_root r)).h = 0 := by
    ext i
    have ht_df : Phi_Dflat.terms = [(r_nu4, 1), (-r_nu4, (cRoot8 r_nu4 : ℂ))] := by
      simp [Phi_Dflat, e8Add, H_BL_elem, H_A3_elem, elemOfCartanQ, X_nuc4_plus_elem]
    change (Phi_Dflat.terms.map fun p =>
      ((E_root r).terms.map fun q =>
        if p.1 = -q.1 then p.2 * q.2 * (cRoot8 p.1 : ℂ) * (p.1 i : ℂ) else 0).sum).sum = 0
    rw [ht_df]
    simp [E_root, hp1, hp2]
  have hPhi_h : Phi_Dflat.h = (e8Add H_BL_elem H_A3_elem).h := by
    ext i
    simp [Phi_Dflat, e8Add, X_nuc4_plus_elem]
  have hpair_r : (∑ i : Fin 8, Phi_Dflat.h i * ((E8lit *ᵥ r) i : ℂ)) =
      (((pair8 threeDflat r : ℝ) / 3 : ℝ) : ℂ) := by
    rw [hPhi_h]
    simp only [e8Add, H_BL_elem, H_A3_elem, elemOfCartanQ, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    rw [elemOfCartanQ_pairing hBLVec r, elemOfCartanQ_pairing hA3Vec r,
      ← Complex.ofReal_add, ← Rat.cast_add]
    have hsum : pairQ hBLVec (intToRat8 r) + pairQ hA3Vec (intToRat8 r) =
        pairQ hDflatVec (intToRat8 r) := by
      simp [pairQ, hDflatVec, dotProduct, Matrix.mulVec, add_mul, Finset.sum_add_distrib]
    rw [hsum, pairQ_hDflatVec_eq]
    push_cast; rfl
  have ht_eq : (e8Bracket Phi_Dflat (E_root r)).terms =
      [(r, (((pair8 threeDflat r : ℝ) / 3 : ℝ) : ℂ)), (r_nu4, 0), (-r_nu4, 0)] ++
        (e8RootPairBracket r_nu4 1 r 1 ++ e8RootPairBracket (-r_nu4) (cRoot8 r_nu4 : ℂ) r 1) := by
    have ht_df : Phi_Dflat.terms = [(r_nu4, 1), (-r_nu4, (cRoot8 r_nu4 : ℂ))] := by
      simp [Phi_Dflat, e8Add, H_BL_elem, H_A3_elem, elemOfCartanQ, X_nuc4_plus_elem]
    have hYh : (E_root r).h = 0 := rfl
    have hYt : (E_root r).terms = [(r, 1)] := rfl
    have h0z1 : -(∑ i : Fin 8, (0 : Fin 8 → ℂ) i * ((E8lit *ᵥ r_nu4) i : ℂ)) = 0 := by simp
    have h0z2 : -(∑ i : Fin 8, (0 : Fin 8 → ℂ) i * ((E8lit *ᵥ (-r_nu4)) i : ℂ)) = 0 := by simp
    change ((E_root r).terms.map fun q =>
        (q.1, (∑ i : Fin 8, Phi_Dflat.h i * ((E8lit *ᵥ q.1) i : ℂ)) * q.2)) ++
      (Phi_Dflat.terms.map fun p =>
        (p.1, -(∑ i : Fin 8, (E_root r).h i * ((E8lit *ᵥ p.1) i : ℂ)) * p.2)) ++
      (Phi_Dflat.terms.flatMap fun p =>
        (E_root r).terms.flatMap fun q => e8RootPairBracket p.1 p.2 q.1 q.2) = _
    rw [ht_df, hYh, hYt]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hpair_r, mul_one, h0z1, h0z2, zero_mul]
    rfl
  have hcomm_p : r_nu4 + r = r + r_nu4 := add_comm _ _
  have hcomm_m : -r_nu4 + r = r - r_nu4 := by ext i; simp [sub_eq_add_neg]; ring
  have hcoeff_gen : ∀ s : Fin 8 → ℤ,
      e8Coeff (e8Bracket Phi_Dflat (E_root r)) s =
        (if r = s then (((pair8 threeDflat r : ℝ) / 3 : ℝ) : ℂ) else 0) +
        (if r + r_nu4 ∈ e8Roots ∧ r + r_nu4 = s then (epsTits r_nu4 r : ℂ) else 0) +
        (if r - r_nu4 ∈ e8Roots ∧ r - r_nu4 = s
          then (epsTits (-r_nu4) r : ℂ) * (cRoot8 r_nu4 : ℂ) else 0) := by
    intro s
    rw [e8Coeff, ht_eq]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, ite_self, e8Coeff_e8RootPairBracket_loc, hcomm_p, hcomm_m,
      mul_one, add_assoc]
  have h_rp : r ≠ r + r_nu4 := fun h => by
    have h0 := congrFun h 0; simp [r_nu4] at h0
  have h_rm : r ≠ r - r_nu4 := fun h => by
    have h0 := congrFun h 0; simp [r_nu4] at h0
  have h_pm : r + r_nu4 ≠ r - r_nu4 := fun h => by
    have h0 := congrFun h 0; simp [r_nu4] at h0
  refine ⟨hbrh, ?_, ?_, ?_, ?_⟩
  · rw [hcoeff_gen r]; simp [h_rp.symm, h_rm.symm]
  · rw [hcoeff_gen (r + r_nu4)]; simp [h_rp, h_pm.symm]
  · rw [hcoeff_gen (r - r_nu4)]; simp [h_rm, h_pm]
  · intro s hs1 hs2 hs3
    rw [hcoeff_gen s]; simp [hs1.symm, hs2.symm, hs3.symm]

private lemma phi_Dflat_bracket_root_iff {r : Fin 8 → ℤ}
    (hr_ne1 : r ≠ r_nu4) (hr_ne2 : r ≠ -r_nu4) :
    E8Eq (e8Bracket Phi_Dflat (E_root r)) e8Zero ↔
      (pair8 threeDflat r = 0 ∧ r + r_nu4 ∉ e8Roots ∧ r - r_nu4 ∉ e8Roots) := by
  rcases phi_Dflat_bracket_root_coeffs hr_ne1 hr_ne2 with ⟨hbrh, hc_r, hc_rp, hc_rm, hother⟩
  have hcr : cRoot8 r_nu4 = -1 := nuc4_bracket_data_chk.2.2.2.1
  constructor
  · intro h
    have hr0 := h.2 r; rw [hc_r, e8Coeff_zero_loc] at hr0
    have hre := congrArg Complex.re hr0
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    have hpz : pair8 threeDflat r = 0 := by
      have : (pair8 threeDflat r : ℝ) = 0 := by linarith
      exact_mod_cast this
    have hrp := h.2 (r + r_nu4); rw [hc_rp, e8Coeff_zero_loc] at hrp
    have hnp : r + r_nu4 ∉ e8Roots := by
      intro hm
      simp only [hm, ite_true] at hrp
      have heps : epsTits r_nu4 r = 1 ∨ epsTits r_nu4 r = -1 := by
        unfold epsTits; split_ifs <;> simp
      rcases heps with he | he <;> rw [he] at hrp <;> simp at hrp
    have hrm := h.2 (r - r_nu4); rw [hc_rm, e8Coeff_zero_loc] at hrm
    have hnm : r - r_nu4 ∉ e8Roots := by
      intro hm
      simp only [hm, ite_true, hcr] at hrm
      have heps : epsTits (-r_nu4) r = 1 ∨ epsTits (-r_nu4) r = -1 := by
        unfold epsTits; split_ifs <;> simp
      rcases heps with he | he <;> rw [he] at hrm <;> norm_num at hrm
    exact ⟨hpz, hnp, hnm⟩
  · rintro ⟨hpz, hnp, hnm⟩
    refine ⟨hbrh, fun s => ?_⟩
    rw [e8Coeff_zero_loc]
    by_cases hs1 : s = r
    · subst hs1; rw [hc_r, hpz]; simp
    · by_cases hs2 : s = r + r_nu4
      · subst hs2; rw [hc_rp]; simp [hnp]
      · by_cases hs3 : s = r - r_nu4
        · subst hs3; rw [hc_rm]; simp [hnm]
        · exact hother s hs1 hs2 hs3

private def vecEq8 (u v : Fin 8 → ℤ) : Bool :=
  (List.finRange 8).all fun i => u i == v i

private lemma vecEq8_iff {u v : Fin 8 → ℤ} : vecEq8 u v = true ↔ u = v := by
  unfold vecEq8
  rw [List.all_eq_true]
  constructor
  · intro h; ext i; exact beq_iff_eq.mp (h i (List.mem_finRange i))
  · intro h i _; rw [h]; exact beq_iff_eq.mpr rfl

private lemma vecEq8_ne_iff {u v : Fin 8 → ℤ} : (!vecEq8 u v) = true ↔ u ≠ v := by
  cases h : vecEq8 u v
  · simp only [Bool.not_false, true_iff]; intro heq; rw [← vecEq8_iff] at heq; simp [h] at heq
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_not]; exact vecEq8_iff.mp h

private lemma vecEq8_eq_decide (u v : Fin 8 → ℤ) : vecEq8 u v = decide (u = v) :=
  Bool.eq_iff_iff.mpr (vecEq8_iff.trans decide_eq_true_iff.symm)

private def memVec8 (L : List (Fin 8 → ℤ)) (r : Fin 8 → ℤ) : Bool :=
  L.any fun x => vecEq8 x r

private lemma memVec8_iff {L : List (Fin 8 → ℤ)} {r : Fin 8 → ℤ} : memVec8 L r = true ↔ r ∈ L := by
  unfold memVec8
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hxq⟩; rwa [← vecEq8_iff.mp hxq]
  · intro hr; exact ⟨r, hr, vecEq8_iff.mpr rfl⟩

private lemma memVec8_not_mem_iff {L : List (Fin 8 → ℤ)} {r : Fin 8 → ℤ} :
    (!memVec8 L r) = true ↔ r ∉ L := by
  cases h : memVec8 L r
  · simp only [Bool.not_false, true_iff]; intro hm; rw [← memVec8_iff] at hm; simp [h] at hm
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_not]; exact memVec8_iff.mp h

private def dflatSectorsA : Bool :=
  (smGauge8.all fun r =>
    !vecEq8 r r_nu4 && !vecEq8 r (-r_nu4) && (pair8 threeDflat r == 0) &&
    !memVec8 e8Roots (r + r_nu4) && !memVec8 e8Roots (r - r_nu4)) &&
  (d5Leptoquark12.all fun r => !vecEq8 r r_nu4 && !vecEq8 r (-r_nu4) && (pair8 threeDflat r != 0)) &&
  (coltrip36.all fun r => !vecEq8 r r_nu4 && !vecEq8 r (-r_nu4) && (pair8 threeDflat r != 0)) &&
  (d5Slab5_20.all fun r =>
    !vecEq8 r r_nu4 && !vecEq8 r (-r_nu4) &&
    ((pair8 threeDflat r != 0) || vecEq8 r wRPlus || vecEq8 r wRMinus))

private def dflatSectorsB : Bool :=
  memVec8 d5Slab5_20 wRPlus && memVec8 d5Slab5_20 wRMinus &&
  memVec8 e8Roots (wRPlus + r_nu4) && memVec8 e8Roots (wRMinus - r_nu4)

private def dflatSectorsC : Bool :=
  (higgsDflat4.length == 4) &&
  ((higgsDflat4.filter fun r => EdgeAxes.sixY r == 3).length == 2) &&
  ((higgsDflat4.filter fun r => EdgeAxes.sixY r == -3).length == 2) &&
  memVec8 higgsDflat4 huDT && memVec8 higgsDflat4 (-huDT) &&
  (higgs24.all fun r => !vecEq8 r r_nu4 && !vecEq8 r (-r_nu4))

private lemma dflatSectorsBool_eq :
    dflatSectorsA = true ∧ dflatSectorsB = true ∧ dflatSectorsC = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma dflatEpsTits_eq :
    epsTits r_nu4 wRPlus = 1 ∧ epsTits (-r_nu4) (wRPlus + r_nu4) = -1 ∧
    epsTits (-r_nu4) wRMinus = 1 ∧ epsTits r_nu4 (wRMinus - r_nu4) = -1 := by
  decide

private lemma dflat_sectors_chk :
    (∀ r ∈ smGauge8, r ≠ r_nu4 ∧ r ≠ -r_nu4 ∧
      pair8 threeDflat r = 0 ∧ r + r_nu4 ∉ e8Roots ∧ r - r_nu4 ∉ e8Roots) ∧
    (∀ r ∈ d5Leptoquark12, r ≠ r_nu4 ∧ r ≠ -r_nu4 ∧ pair8 threeDflat r ≠ 0) ∧
    (∀ r ∈ coltrip36, r ≠ r_nu4 ∧ r ≠ -r_nu4 ∧ pair8 threeDflat r ≠ 0) ∧
    (∀ r ∈ d5Slab5_20, r ≠ r_nu4 ∧ r ≠ -r_nu4 ∧
      (pair8 threeDflat r ≠ 0 ∨ r = wRPlus ∨ r = wRMinus)) ∧
    wRPlus ∈ d5Slab5_20 ∧ wRMinus ∈ d5Slab5_20 ∧
    wRPlus + r_nu4 ∈ e8Roots ∧ wRMinus - r_nu4 ∈ e8Roots ∧
    epsTits r_nu4 wRPlus = 1 ∧ epsTits (-r_nu4) (wRPlus + r_nu4) = -1 ∧
    epsTits (-r_nu4) wRMinus = 1 ∧ epsTits r_nu4 (wRMinus - r_nu4) = -1 ∧
    higgsDflat4.length = 4 ∧
    (higgsDflat4.filter fun r => decide (EdgeAxes.sixY r = 3)).length = 2 ∧
    (higgsDflat4.filter fun r => decide (EdgeAxes.sixY r = -3)).length = 2 ∧
    huDT ∈ higgsDflat4 ∧ (-huDT) ∈ higgsDflat4 ∧
    (∀ r ∈ higgs24, r ≠ r_nu4 ∧ r ≠ -r_nu4) := by
  rcases dflatSectorsBool_eq with ⟨hA, hB, hC⟩
  rcases dflatEpsTits_eq with ⟨hb5, hb6, hb7, hb8⟩
  unfold dflatSectorsA at hA
  unfold dflatSectorsB at hB
  unfold dflatSectorsC at hC
  simp only [Bool.and_eq_true] at hA hB hC
  rcases hA with ⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩
  rcases hB with ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩
  rcases hC with ⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩
  have hsix3 : (fun r => EdgeAxes.sixY r == 3) = (fun r => decide (EdgeAxes.sixY r = 3)) :=
    funext fun r => Bool.eq_iff_iff.mpr (beq_iff_eq.trans decide_eq_true_iff.symm)
  have hsixm3 : (fun r => EdgeAxes.sixY r == -3) = (fun r => decide (EdgeAxes.sixY r = -3)) :=
    funext fun r => Bool.eq_iff_iff.mpr (beq_iff_eq.trans decide_eq_true_iff.symm)
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_,
    memVec8_iff.mp hb1, memVec8_iff.mp hb2, memVec8_iff.mp hb3, memVec8_iff.mp hb4,
    hb5, hb6, hb7, hb8,
    beq_iff_eq.mp hc1, ?_, ?_, memVec8_iff.mp hc4, memVec8_iff.mp hc5, fun r hr => ?_⟩
  · have h := (List.all_eq_true.mp ha1) r hr
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩
    exact ⟨vecEq8_ne_iff.mp x1, vecEq8_ne_iff.mp x2, beq_iff_eq.mp x3,
      memVec8_not_mem_iff.mp x4, memVec8_not_mem_iff.mp x5⟩
  · have h := (List.all_eq_true.mp ha2) r hr
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨x1, x2⟩, x3⟩
    exact ⟨vecEq8_ne_iff.mp x1, vecEq8_ne_iff.mp x2, bne_iff_ne.mp x3⟩
  · have h := (List.all_eq_true.mp ha3) r hr
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨x1, x2⟩, x3⟩
    exact ⟨vecEq8_ne_iff.mp x1, vecEq8_ne_iff.mp x2, bne_iff_ne.mp x3⟩
  · have h := (List.all_eq_true.mp ha4) r hr
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with ⟨⟨x1, x2⟩, (x3 | x4) | x5⟩
    · exact ⟨vecEq8_ne_iff.mp x1, vecEq8_ne_iff.mp x2, Or.inl (bne_iff_ne.mp x3)⟩
    · exact ⟨vecEq8_ne_iff.mp x1, vecEq8_ne_iff.mp x2, Or.inr (Or.inl (vecEq8_iff.mp x4))⟩
    · exact ⟨vecEq8_ne_iff.mp x1, vecEq8_ne_iff.mp x2, Or.inr (Or.inr (vecEq8_iff.mp x5))⟩
  · rw [← hsix3]; exact beq_iff_eq.mp hc2
  · rw [← hsixm3]; exact beq_iff_eq.mp hc3
  · have h := (List.all_eq_true.mp hc6) r hr
    simp only [Bool.and_eq_true] at h
    exact ⟨vecEq8_ne_iff.mp h.1, vecEq8_ne_iff.mp h.2⟩

/-! ### §2.2 Steinberg `W(E_8)` Centralizer `Phi_cent(smGauge8) = A_5` (`30` Roots), `Phi_cent(G_{SM}) = A_4` (`20` Roots), and `120`-Element `W(A_4)` No-Go -/

/-- All `30` roots in `Phi_cent(smGauge8)` (`A_5 = SU(6)`). -/
def phiCentSM : List (Fin 8 → ℤ) :=
  e8Roots.filter fun r => decide (smGauge8.all fun s => pair8 r s == 0)

/-- All `20` roots in `Phi_cent(G_{SM})` (`A_4 = SU(5)` = `"the room"`). -/
def phiCentGSM : List (Fin 8 → ℤ) :=
  phiCentSM.filter fun r => decide (pair8 r sixHYVec == 0)

/-- `A_4` simple roots (`4` roots in chain order) spanning `Phi_cent(G_{SM})`. -/
def a4Simple : Fin 4 → Fin 8 → ℤ
  | 0 => ![2, 3, 4, 6, 5, 3, 2, 1]
  | 1 => ![0, 0, 0, 0, 0, 1, 0, 0]
  | 2 => ![0, 0, 0, 0, 0, 0, 1, 0]
  | 3 => ![0, 0, 0, 0, 0, 0, 0, 1]

/-- `A_5` simple roots (`5` roots in chain order) spanning `Phi_cent(smGauge8)`. -/
def a5Simple : Fin 5 → Fin 8 → ℤ
  | 0 => ![0, 0, 0, 0, 0, 0, 0, 1]
  | 1 => ![0, 0, 0, 0, 0, 0, 1, 0]
  | 2 => ![0, 0, 0, 0, 0, 1, 0, 0]
  | 3 => ![0, 0, 0, 0, 1, 0, 0, 0]
  | 4 => ![2, 3, 4, 6, 4, 3, 2, 1]

/-- Exact `8 x 8` integer matrix of root reflection `v -> v - <r, v> r`. -/
def reflMat8 (r : Fin 8 → ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  let rC := applyMat8 E8lit r
  Matrix.of fun i j => (if i = j then 1 else 0) - r i * rC j

lemma reflMat8_mulVec (r v : Fin 8 → ℤ) :
    reflMat8 r *ᵥ v = reflRoot8 r v := by
  ext i
  simp only [reflMat8, reflRoot8, applyMat8_eq_mulVec, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pair8, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : E8lit j k = E8lit k j := by
    have := congrFun (congrFun E8lit_symm k) j
    simpa [Matrix.transpose_apply] using this
  rw [hij]
  ring

/-- Word action of `w : List (Fin 4)` in `W(A_4)` on `ℤ^8`. -/
def applyWordA4 (w : List (Fin 4)) (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  w.foldr (fun k u => reflRoot8 (a4Simple k) u) v

/-- Matrix of a word `w : List (Fin 4)` in `W(A_4)`. -/
def evalWordMatA4 (w : List (Fin 4)) : Matrix (Fin 8) (Fin 8) ℤ :=
  w.foldr (fun k M => mulMat8 (reflMat8 (a4Simple k)) M) 1

/-- Canonical `120 = 2 * 3 * 4 * 5` reduced Coxeter words of `W(A_4) ~= S_5`. -/
def wA4_words120 : List (List (Fin 4)) :=
  ([[ ], [0]] : List (List (Fin 4))).flatMap fun w0 =>
    ([[ ], [1], [1, 0]] : List (List (Fin 4))).flatMap fun w1 =>
      ([[ ], [2], [2, 1], [2, 1, 0]] : List (List (Fin 4))).flatMap fun w2 =>
        ([[ ], [3], [3, 2], [3, 2, 1], [3, 2, 1, 0]] : List (List (Fin 4))).map fun w3 =>
          w0 ++ w1 ++ w2 ++ w3

/-- Explicit `120`-element list of `8 x 8` integer matrices of `W(A_4)`. -/
def wA4_120 : List (Matrix (Fin 8) (Fin 8) ℤ) :=
  wA4_words120.map evalWordMatA4

/-- Regular `A_4` Weyl vector `rho_{A_4}` (`pair8 rhoA4 (a4Simple k) = 1`) separating all `120` elements. -/
def rhoA4 : Fin 8 → ℤ := ![4, 6, 8, 12, 10, 9, 7, 4]

/-- Order-`6` `W(A_5)` Coxeter element `s_0 ∘ s_1 ∘ s_2 ∘ s_3 ∘ s_4`. -/
def wA5_cox (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ([0, 1, 2, 3, 4] : List (Fin 5)).foldr (fun k u => reflRoot8 (a5Simple k) u) v

/-- Order-`5` `W(A_4)` Coxeter element `s_0 ∘ s_1 ∘ s_2 ∘ s_3`. -/
def wA4_cox (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  applyWordA4 [0, 1, 2, 3] v

/-- The `6` weights `W_6[0..5]` of the fundamental `6`-rep of `A_5 = SU(6)` (times `6` as integer `ℤ^8` vectors). -/
def sixW6_0 : Fin 8 → ℤ :=
  5 • a5Simple 0 + 4 • a5Simple 1 + 3 • a5Simple 2 + 2 • a5Simple 3 + a5Simple 4

def sixW6 (i : Fin 6) : Fin 8 → ℤ :=
  match i with
  | 0 => sixW6_0
  | 1 => sixW6_0 - 6 • a5Simple 0
  | 2 => sixW6_0 - 6 • a5Simple 0 - 6 • a5Simple 1
  | 3 => sixW6_0 - 6 • a5Simple 0 - 6 • a5Simple 1 - 6 • a5Simple 2
  | 4 => sixW6_0 - 6 • a5Simple 0 - 6 • a5Simple 1 - 6 • a5Simple 2 - 6 • a5Simple 3
  | 5 => sixW6_0 - 6 • a5Simple 0 - 6 • a5Simple 1 - 6 • a5Simple 2 - 6 • a5Simple 3 - 6 • a5Simple 4

private lemma phiCent_counts_gram_chk :
    phiCentSM.length = 30 ∧
    phiCentGSM.length = 20 ∧
    Matrix.of (fun i j : Fin 4 => pair8 (a4Simple i) (a4Simple j)) = CartanMatrix.A 4 ∧
    Matrix.of (fun i j : Fin 5 => pair8 (a5Simple i) (a5Simple j)) = CartanMatrix.A 5 ∧
    (∀ k : Fin 4, a4Simple k ∈ phiCentGSM ∧ pair8 (a4Simple k) (a4Simple k) = 2) ∧
    (∀ k : Fin 5, a5Simple k ∈ phiCentSM ∧ pair8 (a5Simple k) (a5Simple k) = 2) := by
  decide +kernel

private lemma a4Simple_invariants_chk :
    (∀ k : Fin 4, ∀ s ∈ smGauge8, pair8 (a4Simple k) s = 0) ∧
    (∀ k : Fin 4, pair8 (a4Simple k) sixHYVec = 0) ∧
    (∀ k : Fin 4, ∀ l ∈ d5Leptoquark12, pair8 (a4Simple k) l = 0) ∧
    (∀ k : Fin 4, e8Roots.all (fun r => decide (rootKey32 (reflRoot8 (a4Simple k) r) ∈ rootKeys240)) = true) ∧
    (∀ k : Fin 4, allBounded16 (e8Roots.map (reflRoot8 (a4Simple k))) = true) := by
  decide +kernel

private lemma a4Simple_preserves_e8Roots (k : Fin 4) {r : Fin 8 → ℤ} (hr : r ∈ e8Roots) :
    reflRoot8 (a4Simple k) r ∈ e8Roots := by
  have hk := of_decide_eq_true ((List.all_eq_true.mp (a4Simple_invariants_chk.2.2.2.1 k)) r hr)
  have hbd := allBounded16_spec (a4Simple_invariants_chk.2.2.2.2 k) _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  exact (mem_rootList_iff_key hbd).mpr hk

private lemma applyWordA4_cons (k : Fin 4) (ks : List (Fin 4)) (v : Fin 8 → ℤ) :
    applyWordA4 (k :: ks) v = reflRoot8 (a4Simple k) (applyWordA4 ks v) := rfl

private lemma evalWordMatA4_cons (k : Fin 4) (ks : List (Fin 4)) :
    evalWordMatA4 (k :: ks) = mulMat8 (reflMat8 (a4Simple k)) (evalWordMatA4 ks) := rfl

private lemma evalWordMatA4_mulVec (w : List (Fin 4)) (v : Fin 8 → ℤ) :
    evalWordMatA4 w *ᵥ v = applyWordA4 w v := by
  induction w with
  | nil => simp [evalWordMatA4, applyWordA4]
  | cons k ks ih =>
    rw [evalWordMatA4_cons, applyWordA4_cons, mulMat8_eq_mul, ← Matrix.mulVec_mulVec, ih,
      reflMat8_mulVec]

private lemma applyWordA4_invariants (w : List (Fin 4)) :
    (∀ u v : Fin 8 → ℤ, pair8 (applyWordA4 w u) (applyWordA4 w v) = pair8 u v) ∧
    (∀ r ∈ e8Roots, applyWordA4 w r ∈ e8Roots) ∧
    (∀ s ∈ smGauge8, applyWordA4 w s = s) ∧
    applyWordA4 w sixHYVec = sixHYVec ∧
    (∀ l ∈ d5Leptoquark12, applyWordA4 w l = l) := by
  induction w with
  | nil => exact ⟨fun _ _ => rfl, fun _ h => h, fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  | cons k ks ih =>
    rcases ih with ⟨hp, hr, hsm, hhy, hlq⟩
    have hkk : pair8 (a4Simple k) (a4Simple k) = 2 := (phiCent_counts_gram_chk.2.2.2.2.1 k).2
    refine ⟨fun u v => ?_, fun r hre => ?_, fun s hs => ?_, ?_, fun l hl => ?_⟩
    · rw [applyWordA4_cons, applyWordA4_cons, pair8_reflRoot8_invariant _ _ _ hkk, hp]
    · rw [applyWordA4_cons]; exact a4Simple_preserves_e8Roots k (hr r hre)
    · rw [applyWordA4_cons, hsm s hs, reflRoot8, a4Simple_invariants_chk.1 k s hs,
        zero_smul, sub_zero]
    · rw [applyWordA4_cons, hhy, reflRoot8, a4Simple_invariants_chk.2.1 k,
        zero_smul, sub_zero]
    · rw [applyWordA4_cons, hlq l hl, reflRoot8, a4Simple_invariants_chk.2.2.1 k l hl,
        zero_smul, sub_zero]

private def wA4_withKeys : List (ℤ × Matrix (Fin 8) (Fin 8) ℤ) :=
  wA4_120.map fun M => (rootKey32 (applyMat8 M rhoA4), M)

private def memWA4Fast (M : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  let k := rootKey32 (applyMat8 M rhoA4)
  match wA4_withKeys.find? fun p => p.1 == k with
  | some p => matEqBool M p.2
  | none => false

private lemma memWA4Fast_spec {M : Matrix (Fin 8) (Fin 8) ℤ} (h : memWA4Fast M = true) :
    M ∈ wA4_120 := by
  unfold memWA4Fast at h
  cases hf : wA4_withKeys.find? (fun p => p.1 == rootKey32 (applyMat8 M rhoA4)) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf] at h
    have heq : M = p.2 := mat_eq_of_bool h
    have hp_mem : p ∈ wA4_withKeys := List.mem_of_find?_eq_some hf
    rcases List.mem_map.1 hp_mem with ⟨M', hM', rfl⟩
    rwa [heq]

private lemma wA4_120_props_chk :
    wA4_words120.length = 120 ∧
    (wA4_120.map fun M => rootKey32 (applyMat8 M rhoA4)).Nodup ∧
    (wA4_120.all fun M => (List.finRange 4).all fun k =>
      memWA4Fast (mulMat8 (reflMat8 (a4Simple k)) M)) = true ∧
    (phiCentGSM.all fun r => memWA4Fast (reflMat8 r)) = true := by
  decide +kernel

private def wA5CoxAndW6Bool : Bool :=
  ((e8Roots.filter fun r => vecEq8 (wA5_cox r) r).length == 8) &&
  (smGauge8.all fun s => vecEq8 (wA5_cox s) s) &&
  (!vecEq8 (wA5_cox sixHYVec) sixHYVec) &&
  (d5Leptoquark12.all fun l => !vecEq8 (wA5_cox l) l) &&
  ((List.finRange 6).all fun i =>
    pair8 sixHYVec (sixW6 i) == (![6, 6, 6, 6, -30, 6] : Fin 6 → ℤ) i) &&
  (smGauge8.all fun r => pair8 sixHYVec r % 6 == 0) &&
  (d5Leptoquark12.all fun r => pair8 sixHYVec r % 6 != 0) &&
  ((e8Roots.filter fun r => vecEq8 (wA4_cox r) r).length == 20) &&
  ((smGauge8 ++ d5Leptoquark12).all fun s => vecEq8 (wA4_cox s) s)

private lemma wA5CoxAndW6Bool_eq : wA5CoxAndW6Bool = true := by
  decide +kernel

private lemma wA5_cox_and_W6_chk :
    (e8Roots.filter fun r => decide (wA5_cox r = r)).length = 8 ∧
    (∀ s ∈ smGauge8, wA5_cox s = s) ∧
    wA5_cox sixHYVec ≠ sixHYVec ∧
    (∀ l ∈ d5Leptoquark12, wA5_cox l ≠ l) ∧
    (∀ i : Fin 6, pair8 sixHYVec (sixW6 i) = (![6, 6, 6, 6, -30, 6] : Fin 6 → ℤ) i) ∧
    (∀ r ∈ smGauge8, pair8 sixHYVec r % 6 = 0) ∧
    (∀ r ∈ d5Leptoquark12, pair8 sixHYVec r % 6 ≠ 0) ∧
    (e8Roots.filter fun r => decide (wA4_cox r = r)).length = 20 ∧
    (∀ s ∈ smGauge8 ++ d5Leptoquark12, wA4_cox s = s) := by
  have h := wA5CoxAndW6Bool_eq
  unfold wA5CoxAndW6Bool at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  have hfw5 : (fun r => vecEq8 (wA5_cox r) r) = (fun r => decide (wA5_cox r = r)) :=
    funext fun r => vecEq8_eq_decide _ _
  have hfw4 : (fun r => vecEq8 (wA4_cox r) r) = (fun r => decide (wA4_cox r = r)) :=
    funext fun r => vecEq8_eq_decide _ _
  exact ⟨by rw [← hfw5]; exact beq_iff_eq.mp h1,
    fun s hs => vecEq8_iff.mp ((List.all_eq_true.mp h2) s hs),
    vecEq8_ne_iff.mp h3,
    fun l hl => vecEq8_ne_iff.mp ((List.all_eq_true.mp h4) l hl),
    fun i => beq_iff_eq.mp ((List.all_eq_true.mp h5) i (List.mem_finRange i)),
    fun r hr => beq_iff_eq.mp ((List.all_eq_true.mp h6) r hr),
    fun r hr => bne_iff_ne.mp ((List.all_eq_true.mp h7) r hr),
    by rw [← hfw4]; exact beq_iff_eq.mp h8,
    fun s hs => vecEq8_iff.mp ((List.all_eq_true.mp h9) s hs)⟩

/-- **Section 2 Theorem (`DW45Escape_VYMZero_And_SteinbergWE8Centralizer`, `W7-2`, `shape, not a result`):**
(Restricted to `higgs24`, `4` Higgs roots commute with `Phi_Dflat`; see §2 header for Wave 8's
full `248`-dimensional `E_8` adjoint `W8-2` audit.) -/
theorem DW45Escape_VYMZero_And_SteinbergWE8Centralizer :
    ((∀ r ∈ smGauge8, pairQ hBLVec (intToRat8 r) = 0) ∧
      (∀ r ∈ higgs24, pairQ hBLVec (intToRat8 r) = 0) ∧
      (∀ r ∈ d5Leptoquark12, pairQ hBLVec (intToRat8 r) = 2 / 3 ∨ pairQ hBLVec (intToRat8 r) = -2 / 3) ∧
      (∀ r ∈ coltrip36, pairQ hBLVec (intToRat8 r) = 2 / 3 ∨ pairQ hBLVec (intToRat8 r) = -2 / 3)) ∧
    ((∀ g c : ℝ, V_YM_planes g [Phi_tilt c, X_nuc4_plus_elem] = g ^ 2 * (2 - c) ^ 2 / 2) ∧
      (∀ c : ℝ, E8Eq (e8Bracket (Phi_tilt c) X_nuc4_plus_elem) e8Zero ↔ c = 2) ∧
      (∀ h ∈ higgs24, pairQ ((2 : ℚ) • hY) (intToRat8 h) = 1 ∨
        pairQ ((2 : ℚ) • hY) (intToRat8 h) = -1)) ∧
    (E8Eq (e8Bracket (e8Add H_BL_elem H_A3_elem) X_nuc4_plus_elem) e8Zero ∧
      (∀ g : ℝ, V_YM_planes g [e8Add H_BL_elem H_A3_elem, X_nuc4_plus_elem] = 0) ∧
      (∀ r ∈ smGauge8, E8Eq (e8Bracket Phi_Dflat (E_root r)) e8Zero) ∧
      (∀ r ∈ d5Leptoquark12, ¬ E8Eq (e8Bracket Phi_Dflat (E_root r)) e8Zero) ∧
      (∀ r ∈ coltrip36, ¬ E8Eq (e8Bracket Phi_Dflat (E_root r)) e8Zero) ∧
      (∀ r ∈ d5Slab5_20, ¬ E8Eq (e8Bracket Phi_Dflat (E_root r)) e8Zero) ∧
      wRPlus ∈ d5Slab5_20 ∧ wRMinus ∈ d5Slab5_20 ∧
      e8Coeff (e8Bracket Phi_Dflat (E_root wRPlus)) (wRPlus + r_nu4) = 1 ∧
      e8Coeff (e8Bracket Phi_Dflat (E_root wRMinus)) (wRMinus - r_nu4) = -1 ∧
      higgsDflat4.length = 4 ∧
      (higgsDflat4.filter fun r => decide (EdgeAxes.sixY r = 3)).length = 2 ∧
      (higgsDflat4.filter fun r => decide (EdgeAxes.sixY r = -3)).length = 2 ∧
      huDT ∈ higgsDflat4 ∧ (-huDT) ∈ higgsDflat4 ∧
      (∀ h ∈ higgs24, E8Eq (e8Bracket Phi_Dflat (E_root h)) e8Zero ↔ h ∈ higgsDflat4)) ∧
    (phiCentSM.length = 30 ∧ phiCentGSM.length = 20 ∧
      Matrix.of (fun i j : Fin 4 => pair8 (a4Simple i) (a4Simple j)) = CartanMatrix.A 4 ∧
      Matrix.of (fun i j : Fin 5 => pair8 (a5Simple i) (a5Simple j)) = CartanMatrix.A 5 ∧
      wA4_120.length = 120 ∧ wA4_120.Nodup ∧
      (∀ M ∈ wA4_120, ∀ k : Fin 4, mulMat8 (reflMat8 (a4Simple k)) M ∈ wA4_120) ∧
      (∀ r ∈ phiCentGSM, reflMat8 r ∈ wA4_120) ∧
      (∀ M ∈ wA4_120,
        (∀ u v : Fin 8 → ℤ, pair8 (M *ᵥ u) (M *ᵥ v) = pair8 u v) ∧
        (∀ r ∈ e8Roots, M *ᵥ r ∈ e8Roots) ∧
        (∀ s ∈ smGauge8, M *ᵥ s = s) ∧
        M *ᵥ sixHYVec = sixHYVec ∧
        (∀ l ∈ d5Leptoquark12, M *ᵥ l = l)) ∧
      ((e8Roots.filter fun r => decide (wA5_cox r = r)).length = 8 ∧
        (∀ s ∈ smGauge8, wA5_cox s = s) ∧
        wA5_cox sixHYVec ≠ sixHYVec ∧
        (∀ l ∈ d5Leptoquark12, wA5_cox l ≠ l) ∧
        (∀ i : Fin 6, pair8 sixHYVec (sixW6 i) = (![6, 6, 6, 6, -30, 6] : Fin 6 → ℤ) i) ∧
        (∀ r ∈ smGauge8, pair8 sixHYVec r % 6 = 0) ∧
        (∀ r ∈ d5Leptoquark12, pair8 sixHYVec r % 6 ≠ 0) ∧
        (e8Roots.filter fun r => decide (wA4_cox r = r)).length = 20 ∧
        (∀ s ∈ smGauge8 ++ d5Leptoquark12, wA4_cox s = s))) := by
  rcases pure45BL_dw_chk with ⟨hbl_sm, hbl_h24, hbl_lq, hbl_ct, hhy_h24⟩
  rcases dflat_sectors_chk with ⟨hdf_sm, hdf_lq, hdf_ct, hdf_sl, hwrp_m, hwrm_m,
    hwrp_root, hwrm_root, heps_p, _, heps_m, _, h4len, h4u, h4d, hhu_m, hhd_m, h24_ne⟩
  have hp_sm : ∀ r ∈ smGauge8, pairQ hBLVec (intToRat8 r) = 0 := fun r hr => by
    rw [pairQ_hBLVec_eq, hbl_sm r hr]; norm_num
  have hp_h24 : ∀ r ∈ higgs24, pairQ hBLVec (intToRat8 r) = 0 := fun r hr => by
    rw [pairQ_hBLVec_eq, hbl_h24 r hr]; norm_num
  have hp_lq : ∀ r ∈ d5Leptoquark12,
      pairQ hBLVec (intToRat8 r) = 2 / 3 ∨ pairQ hBLVec (intToRat8 r) = -2 / 3 := fun r hr => by
    rcases hbl_lq r hr with h | h <;> rw [pairQ_hBLVec_eq, h] <;> norm_num
  have hp_ct : ∀ r ∈ coltrip36,
      pairQ hBLVec (intToRat8 r) = 2 / 3 ∨ pairQ hBLVec (intToRat8 r) = -2 / 3 := fun r hr => by
    rcases hbl_ct r hr with h | h <;> rw [pairQ_hBLVec_eq, h] <;> norm_num
  have hvym_tilt : ∀ g c : ℝ, V_YM_planes g [Phi_tilt c, X_nuc4_plus_elem] = g ^ 2 * (2 - c) ^ 2 / 2 := by
    intro g c
    simp only [V_YM_planes, pairsSym, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.append_nil, add_zero]
    rw [(phi_tilt_bracket_eq c).2.2.1]
    ring
  have h2hy_h24 : ∀ h ∈ higgs24,
      pairQ ((2 : ℚ) • hY) (intToRat8 h) = 1 ∨ pairQ ((2 : ℚ) • hY) (intToRat8 h) = -1 := by
    intro h hh
    have hq : pairQ ((2 : ℚ) • hY) (intToRat8 h) = (EdgeAxes.sixY h : ℚ) / 3 := by
      rw [← pair8_sixHYVec_eq h, ← pairQ_intToRat8 sixHYVec h]
      have hs : (2 : ℚ) • hY = (1 / 3 : ℚ) • intToRat8 sixHYVec := by
        ext i; fin_cases i <;> simp [hY, hT3R, hBL2, sixHYVec, intToRat8] <;> norm_num
      rw [hs]
      unfold pairQ
      rw [smul_dotProduct]
      ring
    rcases hhy_h24 h hh with hval | hval <;> rw [hq, hval] <;> norm_num
  have hvym_df : ∀ g : ℝ, V_YM_planes g [e8Add H_BL_elem H_A3_elem, X_nuc4_plus_elem] = 0 := by
    intro g
    have h0 := phi_Dflat_commutes_A3_nuc4.2
    simp only [V_YM_planes, pairsSym, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.append_nil, add_zero] at h0 ⊢
    have hre : (e8KillingB (e8Bracket (e8Add H_BL_elem H_A3_elem) X_nuc4_plus_elem)
        (e8Bracket (e8Add H_BL_elem H_A3_elem) X_nuc4_plus_elem)).re = 0 := by
      nlinarith [h0]
    rw [hre, mul_zero]
  have hdf_sm_br : ∀ r ∈ smGauge8, E8Eq (e8Bracket Phi_Dflat (E_root r)) e8Zero := by
    intro r hr
    rcases hdf_sm r hr with ⟨h1, h2, h3, h4, h5⟩
    exact (phi_Dflat_bracket_root_iff h1 h2).mpr ⟨h3, h4, h5⟩
  have hdf_lq_br : ∀ r ∈ d5Leptoquark12, ¬ E8Eq (e8Bracket Phi_Dflat (E_root r)) e8Zero := by
    intro r hr heq
    rcases hdf_lq r hr with ⟨h1, h2, h3⟩
    exact h3 ((phi_Dflat_bracket_root_iff h1 h2).mp heq).1
  have hdf_ct_br : ∀ r ∈ coltrip36, ¬ E8Eq (e8Bracket Phi_Dflat (E_root r)) e8Zero := by
    intro r hr heq
    rcases hdf_ct r hr with ⟨h1, h2, h3⟩
    exact h3 ((phi_Dflat_bracket_root_iff h1 h2).mp heq).1
  have hdf_sl_br : ∀ r ∈ d5Slab5_20, ¬ E8Eq (e8Bracket Phi_Dflat (E_root r)) e8Zero := by
    intro r hr heq
    rcases hdf_sl r hr with ⟨h1, h2, h3⟩
    have hp := (phi_Dflat_bracket_root_iff h1 h2).mp heq
    rcases h3 with hnz | rfl | rfl
    · exact hnz hp.1
    · exact hp.2.1 hwrp_root
    · exact hp.2.2 hwrm_root
  have hwrp_c : e8Coeff (e8Bracket Phi_Dflat (E_root wRPlus)) (wRPlus + r_nu4) = 1 := by
    have h12 := hdf_sl wRPlus hwrp_m
    rw [(phi_Dflat_bracket_root_coeffs h12.1 h12.2.1).2.2.1]
    simp [hwrp_root, heps_p]
  have hwrm_c : e8Coeff (e8Bracket Phi_Dflat (E_root wRMinus)) (wRMinus - r_nu4) = -1 := by
    have h12 := hdf_sl wRMinus hwrm_m
    have hcr : cRoot8 r_nu4 = -1 := nuc4_bracket_data_chk.2.2.2.1
    rw [(phi_Dflat_bracket_root_coeffs h12.1 h12.2.1).2.2.2.1]
    simp [hwrm_root, hcr, heps_m]
  have hdf_h24_iff : ∀ h ∈ higgs24, E8Eq (e8Bracket Phi_Dflat (E_root h)) e8Zero ↔ h ∈ higgsDflat4 := by
    intro h hh
    rcases h24_ne h hh with ⟨h1, h2⟩
    rw [phi_Dflat_bracket_root_iff h1 h2]
    simp only [higgsDflat4, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hp => ⟨hh, hp⟩, fun ⟨_, hp⟩ => hp⟩
  rcases phiCent_counts_gram_chk with ⟨h30, h20, hA4g, hA5g, _, _⟩
  rcases wA4_120_props_chk with ⟨hwlen, hwnodup, hwclosed, hphi_in⟩
  have hwA4_len : wA4_120.length = 120 := by rw [wA4_120, List.length_map, hwlen]
  have hwA4_nodup : wA4_120.Nodup := List.Nodup.of_map _ hwnodup
  have hwA4_closed : ∀ M ∈ wA4_120, ∀ k : Fin 4, mulMat8 (reflMat8 (a4Simple k)) M ∈ wA4_120 := by
    intro M hM k
    have hk := (List.all_eq_true.mp ((List.all_eq_true.mp hwclosed) M hM)) k (List.mem_finRange k)
    exact memWA4Fast_spec hk
  have hwA4_phi20 : ∀ r ∈ phiCentGSM, reflMat8 r ∈ wA4_120 := fun r hr =>
    memWA4Fast_spec ((List.all_eq_true.mp hphi_in) r hr)
  have hwA4_inv : ∀ M ∈ wA4_120,
      (∀ u v : Fin 8 → ℤ, pair8 (M *ᵥ u) (M *ᵥ v) = pair8 u v) ∧
      (∀ r ∈ e8Roots, M *ᵥ r ∈ e8Roots) ∧
      (∀ s ∈ smGauge8, M *ᵥ s = s) ∧
      M *ᵥ sixHYVec = sixHYVec ∧
      (∀ l ∈ d5Leptoquark12, M *ᵥ l = l) := by
    intro M hM
    rcases List.mem_map.1 hM with ⟨w, _, rfl⟩
    simp_rw [evalWordMatA4_mulVec]
    exact applyWordA4_invariants w
  refine ⟨⟨hp_sm, hp_h24, hp_lq, hp_ct⟩,
    ⟨hvym_tilt, fun c => (phi_tilt_bracket_eq c).2.2.2, h2hy_h24⟩,
    ⟨phi_Dflat_commutes_A3_nuc4.1, hvym_df, hdf_sm_br, hdf_lq_br, hdf_ct_br, hdf_sl_br,
      hwrp_m, hwrm_m, hwrp_c, hwrm_c, h4len, h4u, h4d, hhu_m, hhd_m, hdf_h24_iff⟩,
    ⟨h30, h20, hA4g, hA5g, hwA4_len, hwA4_nodup, hwA4_closed, hwA4_phi20, hwA4_inv,
      wA5_cox_and_W6_chk⟩⟩


/-! ## §3 Exact Bloch Zero-Sum UV Horizon Theorem, Two-Sided Wormhole Parity, & `T_H^2` Evaporation ODE (`W7-3`) -/

/-! ### §3.1 1D PG Wilson-Dirac Dispersion `omegaPlus`, Group Velocity `vgPlus`, Bloch Zero-Sum, & UV Escape -/

/-- Quadratic `W_2(r, k) = r (1 - cos k)` Wilson mass. -/
noncomputable def W_2 (r k : ℝ) : ℝ := r * (1 - Real.cos k)

/-- Derivative `dW_2(r, k) = r sin k`. -/
noncomputable def dW_2 (r k : ℝ) : ℝ := r * Real.sin k

/-- Quartic `W_4(r, k) = r (1 - cos k)^2` Wilson mass (lifted from `FCCDiracWalk3D`). -/
noncomputable def W_4 (r k : ℝ) : ℝ := r * (1 - Real.cos k) ^ 2

/-- Derivative `dW_4(r, k) = 2 r (1 - cos k) sin k`. -/
noncomputable def dW_4 (r k : ℝ) : ℝ := 2 * r * (1 - Real.cos k) * Real.sin k

/-- Rest-frame Dirac energy `E_rest(W, k) = sqrt(sin^2 k + W(k)^2)`. -/
noncomputable def E_rest (W : ℝ → ℝ) (k : ℝ) : ℝ :=
  Real.sqrt (Real.sin k ^ 2 + (W k) ^ 2)

/-- Positive-rest-energy `1+1D` PG lattice dispersion `omega_+(k) = v sin k + sqrt(sin^2 k + W(k)^2)`. -/
noncomputable def omegaPlus (v : ℝ) (W : ℝ → ℝ) (k : ℝ) : ℝ :=
  v * Real.sin k + E_rest W k

/-- Group velocity `v_{g,+}(k) = v cos k + (sin k cos k + W(k) W'(k)) / E_rest(W, k)`. -/
noncomputable def vgPlus (v : ℝ) (W dW : ℝ → ℝ) (k : ℝ) : ℝ :=
  v * Real.cos k + (Real.sin k * Real.cos k + W k * dW k) / E_rest W k

private lemma omegaPlus_hasDerivAt {v : ℝ} {W dW : ℝ → ℝ} {k : ℝ}
    (hW : HasDerivAt W (dW k) k) (hnz : Real.sin k ^ 2 + (W k) ^ 2 ≠ 0) :
    HasDerivAt (omegaPlus v W) (vgPlus v W dW k) k := by
  have hs : HasDerivAt Real.sin (Real.cos k) k := Real.hasDerivAt_sin k
  have h1 : HasDerivAt (fun x => v * Real.sin x) (v * Real.cos k) k :=
    (hasDerivAt_const k v).mul hs |>.congr_deriv (by ring)
  have hsin2 : HasDerivAt (fun x => Real.sin x ^ 2) (2 * Real.sin k * Real.cos k) k :=
    (hs.fun_pow 2).congr_deriv (by simp)
  have hW2 : HasDerivAt (fun x => (W x) ^ 2) (2 * W k * dW k) k :=
    (hW.fun_pow 2).congr_deriv (by simp)
  have hsum : HasDerivAt (fun x => Real.sin x ^ 2 + (W x) ^ 2)
      (2 * (Real.sin k * Real.cos k + W k * dW k)) k :=
    (hsin2.add hW2).congr_deriv (by ring)
  have hsq : HasDerivAt (E_rest W)
      ((Real.sin k * Real.cos k + W k * dW k) / E_rest W k) k := by
    refine (hsum.sqrt hnz).congr_deriv ?_
    unfold E_rest
    have hE_ne : Real.sqrt (Real.sin k ^ 2 + W k ^ 2) ≠ 0 := by
      intro h0
      have hsq0 : Real.sqrt (Real.sin k ^ 2 + W k ^ 2) ^ 2 = 0 := by rw [h0]; norm_num
      have hnn : 0 ≤ Real.sin k ^ 2 + W k ^ 2 := by positivity
      rw [Real.sq_sqrt hnn] at hsq0
      exact hnz hsq0
    field_simp [hE_ne]
  exact h1.add hsq

private lemma W_2_hasDerivAt (r k : ℝ) : HasDerivAt (W_2 r) (dW_2 r k) k := by
  have hc : HasDerivAt (fun x => 1 - Real.cos x) (Real.sin k) k := by
    have h := (hasDerivAt_const k (1 : ℝ)).sub (Real.hasDerivAt_cos k)
    exact h.congr_deriv (by ring)
  exact ((hasDerivAt_const k r).mul hc).congr_deriv (by simp [dW_2])

private lemma W_4_hasDerivAt (r k : ℝ) : HasDerivAt (W_4 r) (dW_4 r k) k := by
  have hc : HasDerivAt (fun x => 1 - Real.cos x) (Real.sin k) k := by
    have h := (hasDerivAt_const k (1 : ℝ)).sub (Real.hasDerivAt_cos k)
    exact h.congr_deriv (by ring)
  have hp : HasDerivAt (fun x => (1 - Real.cos x) ^ 2) (2 * (1 - Real.cos k) * Real.sin k) k :=
    (hc.fun_pow 2).congr_deriv (by simp)
  exact ((hasDerivAt_const k r).mul hp).congr_deriv (by simp [dW_4]; ring)

private lemma E_rest_pos_of_sin_ne_zero (W : ℝ → ℝ) {k : ℝ} (hs : Real.sin k ≠ 0) :
    0 < Real.sin k ^ 2 + (W k) ^ 2 := by
  have : 0 < Real.sin k ^ 2 := sq_pos_of_ne_zero hs
  positivity

private lemma vgPlus_bound (v : ℝ) {W dW : ℝ → ℝ} {C : ℝ} (hC : ∀ k, |dW k| ≤ C) (k : ℝ) :
    ‖vgPlus v W dW k‖ ≤ |v| + 1 + C := by
  have hcos : |Real.cos k| ≤ 1 := Real.abs_cos_le_one k
  have h1 : |v * Real.cos k| ≤ |v| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg v) hcos
  have h2 : |(Real.sin k * Real.cos k + W k * dW k) / E_rest W k| ≤ 1 + C := by
    have hC0 : 0 ≤ C := (abs_nonneg (dW k)).trans (hC k)
    by_cases hE : E_rest W k = 0
    · rw [hE, div_zero, abs_zero]
      linarith
    · have hEpos : 0 < E_rest W k :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hE)
      have hsin_le : |Real.sin k| ≤ E_rest W k := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (W k)])
      have hW_le : |W k| ≤ E_rest W k := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.sin k)])
      rw [abs_div, abs_of_pos hEpos, div_le_iff₀ hEpos]
      have htri : |Real.sin k * Real.cos k + W k * dW k| ≤ |Real.sin k| * 1 + |W k| * C := by
        calc |Real.sin k * Real.cos k + W k * dW k|
            ≤ |Real.sin k * Real.cos k| + |W k * dW k| := abs_add_le _ _
          _ = |Real.sin k| * |Real.cos k| + |W k| * |dW k| := by rw [abs_mul, abs_mul]
          _ ≤ |Real.sin k| * 1 + |W k| * C :=
              add_le_add (mul_le_mul_of_nonneg_left hcos (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (hC k) (abs_nonneg _))
      calc |Real.sin k * Real.cos k + W k * dW k|
          ≤ |Real.sin k| * 1 + |W k| * C := htri
        _ ≤ E_rest W k * 1 + E_rest W k * C :=
            add_le_add (mul_le_mul_of_nonneg_right hsin_le zero_le_one)
              (mul_le_mul_of_nonneg_right hW_le hC0)
        _ = (1 + C) * E_rest W k := by ring
  rw [Real.norm_eq_abs]
  have htri : |vgPlus v W dW k| ≤ |v * Real.cos k| + |(Real.sin k * Real.cos k + W k * dW k) / E_rest W k| :=
    abs_add_le _ _
  linarith

private lemma vgPlus_continuousAt {v : ℝ} {W dW : ℝ → ℝ}
    (hW : Continuous W) (hdW : Continuous dW) {k : ℝ} (hE : E_rest W k ≠ 0) :
    ContinuousAt (vgPlus v W dW) k := by
  have hE_cont : Continuous (E_rest W) :=
    ((Real.continuous_sin.pow 2).add (hW.pow 2)).sqrt
  exact (continuousAt_const.mul Real.continuous_cos.continuousAt).add
    (((Real.continuous_sin.continuousAt.mul Real.continuous_cos.continuousAt).add
      (hW.continuousAt.mul hdW.continuousAt)).div hE_cont.continuousAt hE)

private lemma bloch_zero_sum_split {v : ℝ} {W dW : ℝ → ℝ} {C : ℝ}
    (hW_cont : Continuous W) (hdW_cont : Continuous dW)
    (hW_deriv : ∀ k, HasDerivAt W (dW k) k) (hW_per : W Real.pi = W (-Real.pi))
    (hdW_bd : ∀ k, |dW k| ≤ C) :
    ∫ k in (-Real.pi)..Real.pi, vgPlus v W dW k = 0 := by
  have hE_cont : Continuous (E_rest W) :=
    ((Real.continuous_sin.pow 2).add (hW_cont.pow 2)).sqrt
  have hOm_cont : Continuous (omegaPlus v W) :=
    (continuous_const.mul Real.continuous_sin).add hE_cont
  have hvg_cont_Ioo1 : ContinuousOn (vgPlus v W dW) (Ioo (-Real.pi) 0) := by
    intro k hk
    have hsnz : Real.sin k ≠ 0 := (Real.sin_neg_of_neg_of_neg_pi_lt hk.2 hk.1).ne
    have hEnz : E_rest W k ≠ 0 :=
      (Real.sqrt_pos.mpr (E_rest_pos_of_sin_ne_zero W hsnz)).ne'
    exact (vgPlus_continuousAt hW_cont hdW_cont hEnz).continuousWithinAt
  have hvg_cont_Ioo2 : ContinuousOn (vgPlus v W dW) (Ioo 0 Real.pi) := by
    intro k hk
    have hsnz : Real.sin k ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2).ne'
    have hEnz : E_rest W k ≠ 0 :=
      (Real.sqrt_pos.mpr (E_rest_pos_of_sin_ne_zero W hsnz)).ne'
    exact (vgPlus_continuousAt hW_cont hdW_cont hEnz).continuousWithinAt
  have hint1 : IntervalIntegrable (vgPlus v W dW) volume (-Real.pi) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
    exact IntegrableOn.of_bound measure_Ioo_lt_top
      (hvg_cont_Ioo1.aestronglyMeasurable measurableSet_Ioo) (|v| + 1 + C)
      (ae_of_all _ fun k => vgPlus_bound v hdW_bd k)
  have hint2 : IntervalIntegrable (vgPlus v W dW) volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    exact IntegrableOn.of_bound measure_Ioo_lt_top
      (hvg_cont_Ioo2.aestronglyMeasurable measurableSet_Ioo) (|v| + 1 + C)
      (ae_of_all _ fun k => vgPlus_bound v hdW_bd k)
  have hI1 : ∫ k in (-Real.pi)..0, vgPlus v W dW k = omegaPlus v W 0 - omegaPlus v W (-Real.pi) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [Real.pi_pos])
      hOm_cont.continuousOn (fun k hk => omegaPlus_hasDerivAt (hW_deriv k)
        (E_rest_pos_of_sin_ne_zero W (Real.sin_neg_of_neg_of_neg_pi_lt hk.2 hk.1).ne).ne') hint1
  have hI2 : ∫ k in (0 : ℝ)..Real.pi, vgPlus v W dW k = omegaPlus v W Real.pi - omegaPlus v W 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
      hOm_cont.continuousOn (fun k hk => omegaPlus_hasDerivAt (hW_deriv k)
        (E_rest_pos_of_sin_ne_zero W (Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2).ne').ne') hint2
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, hI2]
  have hper : omegaPlus v W Real.pi = omegaPlus v W (-Real.pi) := by
    simp [omegaPlus, E_rest, hW_per]
  linarith

private lemma bloch_zero_sum_gapped {v : ℝ} {W dW : ℝ → ℝ}
    (hdW_cont : Continuous dW) (hW_deriv : ∀ k, HasDerivAt W (dW k) k)
    (hW_per : W Real.pi = W (-Real.pi))
    (hgap : ∀ k ∈ uIcc (-Real.pi) Real.pi, Real.sin k ^ 2 + (W k) ^ 2 ≠ 0) :
    (∀ k ∈ uIcc (-Real.pi) Real.pi, HasDerivAt (omegaPlus v W) (vgPlus v W dW k) k) ∧
    ∫ k in (-Real.pi)..Real.pi, vgPlus v W dW k = 0 := by
  have hW_cont : Continuous W := continuous_iff_continuousAt.mpr fun k => (hW_deriv k).continuousAt
  have hderiv : ∀ k ∈ uIcc (-Real.pi) Real.pi, HasDerivAt (omegaPlus v W) (vgPlus v W dW k) k :=
    fun k hk => omegaPlus_hasDerivAt (hW_deriv k) (hgap k hk)
  have hcont : ContinuousOn (vgPlus v W dW) (uIcc (-Real.pi) Real.pi) := by
    intro k hk
    have hEnz : E_rest W k ≠ 0 := by
      intro h0
      have hsq : Real.sqrt (Real.sin k ^ 2 + W k ^ 2) ^ 2 = 0 := by
        change (E_rest W k) ^ 2 = 0; rw [h0]; norm_num
      have hnn : 0 ≤ Real.sin k ^ 2 + W k ^ 2 := by positivity
      rw [Real.sq_sqrt hnn] at hsq
      exact hgap k hk hsq
    exact (vgPlus_continuousAt hW_cont hdW_cont hEnz).continuousWithinAt
  have hint : ∫ k in (-Real.pi)..Real.pi, vgPlus v W dW k = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp [omegaPlus, E_rest, hW_per]
  exact ⟨hderiv, hint⟩

/-! ### §3.2 Two-Sided Smooth Wormhole Parity-Chirality Symmetry on `H_PG` (`W7-3`) -/

/-- Parity-chirality involution `P_WH` on `Fin N x Fin 2`: reverses sites `x -> Fin.rev x` (`y -> -y`)
and flips spinor chirality via `sigma_x` (`0 <-> 1`). -/
def P_WH (N : ℕ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = Fin.rev q.1 ∧ p.2 ≠ q.2 then 1 else 0

private lemma P_WH_unitary_invol (N : ℕ) :
    (P_WH N)ᴴ = P_WH N ∧ P_WH N * P_WH N = 1 := by
  have hdag : (P_WH N)ᴴ = P_WH N := by
    ext p q
    simp only [Matrix.conjTranspose_apply, P_WH, Matrix.of_apply]
    have hrev : (q.1 = Fin.rev p.1) ↔ (p.1 = Fin.rev q.1) := by
      constructor <;> intro h <;> simp [h]
    have hne : (q.2 ≠ p.2) ↔ (p.2 ≠ q.2) := ne_comm
    split_ifs with h1 h2 h2
    · simp
    · exact absurd ⟨hrev.mp h1.1, hne.mp h1.2⟩ h2
    · exact absurd ⟨hrev.mpr h2.1, hne.mpr h2.2⟩ h1
    · simp
  have hsq : P_WH N * P_WH N = 1 := by
    ext p q
    let p' : Fin N × Fin 2 := (Fin.rev p.1, 1 - p.2)
    have hp'_2 : p'.2 ≠ p.2 := by rcases fin2_cases p.2 with h | h <;> simp [p', h]
    rw [Matrix.mul_apply, Finset.sum_eq_single p']
    · by_cases hpq : p = q
      · subst hpq
        have h1 : p.1 = Fin.rev p'.1 ∧ p.2 ≠ p'.2 := ⟨by simp [p'], hp'_2.symm⟩
        have h2 : p'.1 = Fin.rev p.1 ∧ p'.2 ≠ p.2 := ⟨rfl, hp'_2⟩
        have hp1 : P_WH N p p' = 1 := by
          dsimp [P_WH]; split_ifs with h <;> [rfl; exact absurd h1 h]
        have hp2 : P_WH N p' p = 1 := by
          dsimp [P_WH]; split_ifs with h <;> [rfl; exact absurd h2 h]
        rw [hp1, hp2, mul_one, Matrix.one_apply_eq]
      · have h2 : ¬(p'.1 = Fin.rev q.1 ∧ p'.2 ≠ q.2) := by
          intro ⟨ha, hb⟩
          apply hpq
          apply Prod.ext
          · exact Fin.rev_injective ha
          · rcases fin2_cases p.2 with hp | hp <;> rcases fin2_cases q.2 with hq | hq <;>
              simp_all [p']
        have hp2 : P_WH N p' q = 0 := by
          dsimp [P_WH]; split_ifs with h <;> [exact absurd h h2; rfl]
        rw [hp2, mul_zero, Matrix.one_apply_ne hpq]
    · intro b _ hb
      have hne : ¬(p.1 = Fin.rev b.1 ∧ p.2 ≠ b.2) := by
        intro ⟨ha, hbn⟩
        apply hb
        apply Prod.ext
        · change b.1 = Fin.rev p.1; rw [ha, Fin.rev_rev]
        · rcases fin2_cases p.2 with hp | hp <;> rcases fin2_cases b.2 with hbp | hbp <;>
            simp_all [p']
      have hp0 : P_WH N p b = 0 := by
        dsimp [P_WH]; split_ifs with h <;> [exact absurd h hne; rfl]
      rw [hp0, zero_mul]
    · intro hp; exact absurd (Finset.mem_univ p') hp
  exact ⟨hdag, hsq⟩

private lemma P_WH_mul_left_right {N : ℕ} (M : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ)
    (p q : Fin N × Fin 2) :
    (P_WH N * M * P_WH N) p q = M (Fin.rev p.1, 1 - p.2) (Fin.rev q.1, 1 - q.2) := by
  let p' : Fin N × Fin 2 := (Fin.rev p.1, 1 - p.2)
  let q' : Fin N × Fin 2 := (Fin.rev q.1, 1 - q.2)
  have hp1 : (P_WH N * M) p q' = M p' q' := by
    rw [Matrix.mul_apply, Finset.sum_eq_single p']
    · have hp' : p.1 = Fin.rev p'.1 ∧ p.2 ≠ p'.2 := by
        rcases fin2_cases p.2 with h | h <;> simp [p', h]
      have hp0 : P_WH N p p' = 1 := by
        dsimp [P_WH]; split_ifs with h <;> [rfl; exact absurd hp' h]
      rw [hp0, one_mul]
    · intro b _ hb
      have hne : ¬(p.1 = Fin.rev b.1 ∧ p.2 ≠ b.2) := by
        intro ⟨h1, h2⟩
        apply hb
        apply Prod.ext
        · change b.1 = Fin.rev p.1; rw [h1, Fin.rev_rev]
        · rcases fin2_cases p.2 with hp | hp <;> rcases fin2_cases b.2 with hb2 | hb2 <;>
            simp_all [p']
      have hp0 : P_WH N p b = 0 := by
        dsimp [P_WH]; split_ifs with h <;> [exact absurd h hne; rfl]
      rw [hp0, zero_mul]
    · intro hp; exact absurd (Finset.mem_univ p') hp
  rw [Matrix.mul_apply, Finset.sum_eq_single q']
  · have hq' : q'.1 = Fin.rev q.1 ∧ q'.2 ≠ q.2 := by
      rcases fin2_cases q.2 with h | h <;> simp [q', h]
    have hq0 : P_WH N q' q = 1 := by
      dsimp [P_WH]; split_ifs with h <;> [rfl; exact absurd hq' h]
    rw [hp1, hq0, mul_one]
  · intro b _ hb
    have hne : ¬(b.1 = Fin.rev q.1 ∧ b.2 ≠ q.2) := by
      intro ⟨h1, h2⟩
      apply hb
      apply Prod.ext
      · exact h1
      · rcases fin2_cases q.2 with hq | hq <;> rcases fin2_cases b.2 with hb2 | hb2 <;>
          simp_all [q']
    have hq0 : P_WH N b q = 0 := by
      dsimp [P_WH]; split_ifs with h <;> [exact absurd h hne; rfl]
    rw [hq0, mul_zero]
  · intro hq; exact absurd (Finset.mem_univ q') hq

private lemma sigmaX_hOnSitePG (a b : Fin 2) :
    hOnSitePG (1 - a) (1 - b) = hOnSitePG a b := by
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [hOnSitePG]

private lemma sigmaX_hHopAdjPG (vm : ℝ) (a b : Fin 2) :
    hHopAdjPG vm (1 - a) (1 - b) = hHopPG (-vm) a b := by
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [hHopPG, hHopAdjPG] <;> ring

private lemma sigmaX_hHopPG (vm : ℝ) (a b : Fin 2) :
    hHopPG vm (1 - a) (1 - b) = hHopAdjPG (-vm) a b := by
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [hHopPG, hHopAdjPG] <;> ring

private lemma H_PG_wormhole_intertwine {N : ℕ} (v : Fin N → ℝ) :
    P_WH N * H_PG v * P_WH N = H_PG (fun x => -v (Fin.rev x)) := by
  ext p q
  rw [P_WH_mul_left_right]
  simp only [H_PG, Matrix.of_apply]
  have hrev_eq : (Fin.rev p.1 = Fin.rev q.1) ↔ (p.1 = q.1) :=
    ⟨fun h => Fin.rev_injective h, congrArg Fin.rev⟩
  have hstep1 : (q.1.val + 1 = p.1.val) ↔ ((Fin.rev p.1).val + 1 = (Fin.rev q.1).val) := by
    simp only [Fin.val_rev]; omega
  have hstep2 : (p.1.val + 1 = q.1.val) ↔ ((Fin.rev q.1).val + 1 = (Fin.rev p.1).val) := by
    simp only [Fin.val_rev]; omega
  by_cases h1 : p.1 = q.1
  · have h1r := hrev_eq.mpr h1
    simp only [eq_true h1, eq_true h1r, ite_true]
    exact sigmaX_hOnSitePG p.2 q.2
  · have h1r := mt hrev_eq.mp h1
    by_cases h2 : p.1.val + 1 = q.1.val
    · have h2r := hstep2.mp h2
      have h3 : ¬q.1.val + 1 = p.1.val := by omega
      have h3r : ¬(Fin.rev p.1).val + 1 = (Fin.rev q.1).val := fun h => h3 (hstep1.mpr h)
      simp only [eq_false h1, eq_false h1r, eq_true h2, eq_false h3r, eq_true h2r, ite_false,
        ite_true]
      rw [sigmaX_hHopAdjPG ((v (Fin.rev q.1) + v (Fin.rev p.1)) / 2) p.2 q.2]
      congr 1
      ring
    · have h3r : ¬(Fin.rev q.1).val + 1 = (Fin.rev p.1).val := fun h => h2 (hstep2.mpr h)
      by_cases h3 : q.1.val + 1 = p.1.val
      · have h2r := hstep1.mp h3
        simp only [eq_false h1, eq_false h1r, eq_false h2, eq_true h2r, eq_true h3, ite_false,
          ite_true]
        rw [sigmaX_hHopPG ((v (Fin.rev p.1) + v (Fin.rev q.1)) / 2) p.2 q.2]
        congr 1
        ring
      · have h2r : ¬(Fin.rev p.1).val + 1 = (Fin.rev q.1).val := fun h => h3 (hstep1.mpr h)
        simp only [eq_false h1, eq_false h1r, eq_false h2, eq_false h2r, eq_false h3, eq_false h3r,
          ite_false]

private lemma U_Cayley_wormhole_commute {N : ℕ} (dt : ℝ) (v : Fin N → ℝ)
    (hodd : ∀ x : Fin N, v (Fin.rev x) = -v x) :
    P_WH N * H_PG v = H_PG v * P_WH N ∧
    P_WH N * U_Cayley dt (H_PG v) = U_Cayley dt (H_PG v) * P_WH N := by
  have hrev_v : (fun x : Fin N => -v (Fin.rev x)) = v := funext fun x => by rw [hodd x]; ring
  have hinv := (P_WH_unitary_invol N).2
  have hinter := H_PG_wormhole_intertwine v
  rw [hrev_v] at hinter
  have hcommH : P_WH N * H_PG v = H_PG v * P_WH N := by
    calc P_WH N * H_PG v = (P_WH N * H_PG v) * (P_WH N * P_WH N) := by rw [hinv, mul_one]
      _ = (P_WH N * H_PG v * P_WH N) * P_WH N := by simp only [Matrix.mul_assoc]
      _ = H_PG v * P_WH N := by rw [hinter]
  have hAplus : P_WH N * A_plus dt (H_PG v) = A_plus dt (H_PG v) * P_WH N := by
    unfold A_plus
    rw [Matrix.mul_add, Matrix.add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, hcommH]
  have hAminus : P_WH N * A_minus dt (H_PG v) = A_minus dt (H_PG v) * P_WH N := by
    unfold A_minus
    rw [Matrix.mul_sub, Matrix.sub_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, hcommH]
  have hH := (UnitaryCayley_PGHorizonWalk_And_SU2CoinNoGo.{0}.2.2 N dt v).1
  have hu : IsUnit (A_plus dt (H_PG v)).det :=
    (UnitaryCayley_PGHorizonWalk_And_SU2CoinNoGo.{0}.2.1 dt (H_PG v) hH).1
  have hmul_inv : A_plus dt (H_PG v) * (A_plus dt (H_PG v))⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hinv_mul : (A_plus dt (H_PG v))⁻¹ * A_plus dt (H_PG v) = 1 := Matrix.nonsing_inv_mul _ hu
  have hAplusInv : P_WH N * (A_plus dt (H_PG v))⁻¹ = (A_plus dt (H_PG v))⁻¹ * P_WH N := by
    calc P_WH N * (A_plus dt (H_PG v))⁻¹
        = ((A_plus dt (H_PG v))⁻¹ * A_plus dt (H_PG v)) * (P_WH N * (A_plus dt (H_PG v))⁻¹) := by
            rw [hinv_mul, one_mul]
      _ = (A_plus dt (H_PG v))⁻¹ * (A_plus dt (H_PG v) * P_WH N) * (A_plus dt (H_PG v))⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (A_plus dt (H_PG v))⁻¹ * (P_WH N * A_plus dt (H_PG v)) * (A_plus dt (H_PG v))⁻¹ := by
            rw [hAplus]
      _ = (A_plus dt (H_PG v))⁻¹ * P_WH N * (A_plus dt (H_PG v) * (A_plus dt (H_PG v))⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = (A_plus dt (H_PG v))⁻¹ * P_WH N := by rw [hmul_inv, mul_one]
  have hcommU : P_WH N * U_Cayley dt (H_PG v) = U_Cayley dt (H_PG v) * P_WH N := by
    unfold U_Cayley
    rw [← Matrix.mul_assoc, hAminus, Matrix.mul_assoc, hAplusInv, ← Matrix.mul_assoc]
  exact ⟨hcommH, hcommU⟩

/-! ### §3.3 Autonomous Energy-Conserving `T_H^2` Evaporation ODE (`W7-3`) -/

/-- Autonomous Stefan-Boltzmann evaporation constant
`c_evap(gamma, G) = gamma * (pi / 12) / (8 * pi * G)^2 = gamma / (768 * pi * G^2)`. -/
noncomputable def c_evap (γ G : ℝ) : ℝ :=
  γ * (Real.pi / 12) / (8 * Real.pi * G) ^ 2

/-- Finite autonomous evaporation time `t_evap(M_0, gamma, G) = M_0^3 / (3 * c_evap(gamma, G))`. -/
noncomputable def t_evap_auto (M₀ γ G : ℝ) : ℝ :=
  M₀ ^ 3 / (3 * c_evap γ G)

private lemma c_evap_eq_and_pos {γ G : ℝ} (hγ : 0 < γ) (hG : 0 < G) :
    0 < c_evap γ G ∧
    c_evap γ G = γ / (768 * Real.pi * G ^ 2) ∧
    ∀ M : ℝ, 0 < M → γ * Phi_Dirac (tempHawking G M) = c_evap γ G / M ^ 2 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpos : 0 < c_evap γ G := by unfold c_evap; positivity
  have heq : c_evap γ G = γ / (768 * Real.pi * G ^ 2) := by
    unfold c_evap
    field_simp [hpi.ne', hG.ne']
    ring
  have hflux : ∀ M : ℝ, 0 < M → γ * Phi_Dirac (tempHawking G M) = c_evap γ G / M ^ 2 := by
    intro M hM
    have hTH : Phi_Dirac (tempHawking G M) = (Real.pi / 12) * tempHawking G M ^ 2 :=
      (FermionicBogoliubov_CAR_HawkingSpectrum_And_DiracFlux.2.2.2.2.2.2 G M hG hM).2.2.1
    have hTeq : tempHawking G M = 1 / (8 * Real.pi * G * M) := by
      unfold tempHawking UnruhEffect.tempUnruh surfaceGravitySchw
      field_simp [hpi.ne', hG.ne', hM.ne']
      ring
    rw [hTH, hTeq]
    unfold c_evap
    field_simp [hpi.ne', hG.ne', hM.ne']
  exact ⟨hpos, heq, hflux⟩

/-- **Section 3 Theorem (`BlochZeroSum_WormholeParity_And_AutonomousEvapODE`, `W7-3`, `shape, not a result`):** -/
theorem BlochZeroSum_WormholeParity_And_AutonomousEvapODE :
    ((∀ v r : ℝ,
        ∫ k in (-Real.pi)..Real.pi, vgPlus v (W_2 r) (dW_2 r) k = 0 ∧
        ∫ k in (-Real.pi)..Real.pi, vgPlus v (W_4 r) (dW_4 r) k = 0) ∧
      (∀ (v : ℝ) (W dW : ℝ → ℝ),
        Continuous dW → (∀ k, HasDerivAt W (dW k) k) → W Real.pi = W (-Real.pi) →
        (∀ k ∈ uIcc (-Real.pi) Real.pi, Real.sin k ^ 2 + (W k) ^ 2 ≠ 0) →
        (∀ k ∈ uIcc (-Real.pi) Real.pi, HasDerivAt (omegaPlus v W) (vgPlus v W dW k) k) ∧
        ∫ k in (-Real.pi)..Real.pi, vgPlus v W dW k = 0) ∧
      (∀ v r : ℝ, 0 < r →
        vgPlus v (W_2 r) (dW_2 r) Real.pi = -v ∧
        vgPlus v (W_4 r) (dW_4 r) Real.pi = -v ∧
        (v < -1 → 1 < vgPlus v (W_2 r) (dW_2 r) Real.pi ∧
          1 < vgPlus v (W_4 r) (dW_4 r) Real.pi))) ∧
    ((∀ (N : ℕ) (dt : ℝ) (v : Fin N → ℝ),
        (P_WH N)ᴴ = P_WH N ∧ P_WH N * P_WH N = 1 ∧
        P_WH N * H_PG v * P_WH N = H_PG (fun x => -v (Fin.rev x)) ∧
        ((∀ x : Fin N, v (Fin.rev x) = -v x) →
          P_WH N * H_PG v = H_PG v * P_WH N ∧
          P_WH N * U_Cayley dt (H_PG v) = U_Cayley dt (H_PG v) * P_WH N)) ∧
      (∀ T_H : ℝ, 0 < T_H → Phi_Dirac T_H = (Real.pi / 12) * T_H ^ 2)) ∧
    ((∀ (M₀ γ G t : ℝ), 0 < M₀ → 0 < γ → 0 < G →
        0 ≤ t → t < t_evap_auto M₀ γ G →
        let M := M_evap M₀ (c_evap γ G)
        0 < M t ∧
        M t ^ 3 = M₀ ^ 3 - 3 * c_evap γ G * t ∧
        HasDerivAt M (-γ * Phi_Dirac (tempHawking G (M t))) t ∧
        M 0 = M₀ ∧
        M (t_evap_auto M₀ γ G) = 0 ∧
        t_evap_auto M₀ γ G = 256 * Real.pi * G ^ 2 * M₀ ^ 3 / γ) ∧
      (∀ (γ T_H lambda : ℝ), 0 < γ → 0 < T_H → 0 < lambda →
        (γ * Phi_Dirac (lambda * T_H)) / (γ * Phi_Dirac T_H) = lambda ^ 2) ∧
      (∀ (γ G M₁ M₂ : ℝ), 0 < γ → 0 < G → 0 < M₁ → 0 < M₂ →
        (γ * Phi_Dirac (tempHawking G M₂)) / (γ * Phi_Dirac (tempHawking G M₁)) =
          (tempHawking G M₂ / tempHawking G M₁) ^ 2)) := by
  have hbloch24 : ∀ v r : ℝ,
      ∫ k in (-Real.pi)..Real.pi, vgPlus v (W_2 r) (dW_2 r) k = 0 ∧
      ∫ k in (-Real.pi)..Real.pi, vgPlus v (W_4 r) (dW_4 r) k = 0 := by
    intro v r
    have hW2_cont : Continuous (W_2 r) :=
      continuous_const.mul (continuous_const.sub Real.continuous_cos)
    have hdW2_cont : Continuous (dW_2 r) := continuous_const.mul Real.continuous_sin
    have hW2_per : W_2 r Real.pi = W_2 r (-Real.pi) := by simp [W_2]
    have hdW2_bd : ∀ k, |dW_2 r k| ≤ |r| := fun k => by
      rw [dW_2, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_sin_le_one k)
    have hW4_cont : Continuous (W_4 r) :=
      continuous_const.mul ((continuous_const.sub Real.continuous_cos).pow 2)
    have hdW4_cont : Continuous (dW_4 r) :=
      ((continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul Real.continuous_sin)
    have hW4_per : W_4 r Real.pi = W_4 r (-Real.pi) := by simp [W_4]
    have hdW4_bd : ∀ k, |dW_4 r k| ≤ 4 * |r| := fun k => by
      have h1mc : |1 - Real.cos k| ≤ 2 := by
        have := Real.abs_cos_le_one k
        rw [abs_le] at this ⊢
        constructor <;> linarith
      have hs : |Real.sin k| ≤ 1 := Real.abs_sin_le_one k
      rw [dW_4, abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      calc 2 * |r| * |1 - Real.cos k| * |Real.sin k|
          ≤ 2 * |r| * 2 * 1 := by
              refine mul_le_mul ?_ hs (abs_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_left h1mc (by positivity)
        _ = 4 * |r| := by ring
    exact ⟨bloch_zero_sum_split hW2_cont hdW2_cont (W_2_hasDerivAt r) hW2_per hdW2_bd,
      bloch_zero_sum_split hW4_cont hdW4_cont (W_4_hasDerivAt r) hW4_per hdW4_bd⟩
  have hpi_val : ∀ v r : ℝ, 0 < r →
      vgPlus v (W_2 r) (dW_2 r) Real.pi = -v ∧
      vgPlus v (W_4 r) (dW_4 r) Real.pi = -v ∧
      (v < -1 → 1 < vgPlus v (W_2 r) (dW_2 r) Real.pi ∧
        1 < vgPlus v (W_4 r) (dW_4 r) Real.pi) := by
    intro v r hr
    have h2 : vgPlus v (W_2 r) (dW_2 r) Real.pi = -v := by
      simp [vgPlus, W_2, dW_2, E_rest, Real.sin_pi, Real.cos_pi]
    have h4 : vgPlus v (W_4 r) (dW_4 r) Real.pi = -v := by
      simp [vgPlus, W_4, dW_4, E_rest, Real.sin_pi, Real.cos_pi]
    refine ⟨h2, h4, fun hv => ⟨by rw [h2]; linarith, by rw [h4]; linarith⟩⟩
  have hflux_dirac : ∀ T_H : ℝ, 0 < T_H → Phi_Dirac T_H = (Real.pi / 12) * T_H ^ 2 :=
    fun T_H hTH =>
      (FermionicBogoliubov_CAR_HawkingSpectrum_And_DiracFlux.2.2.2.2.1 T_H hTH).2.2.1
  have hode : ∀ (M₀ γ G t : ℝ), 0 < M₀ → 0 < γ → 0 < G →
      0 ≤ t → t < t_evap_auto M₀ γ G →
      let M := M_evap M₀ (c_evap γ G)
      0 < M t ∧ M t ^ 3 = M₀ ^ 3 - 3 * c_evap γ G * t ∧
      HasDerivAt M (-γ * Phi_Dirac (tempHawking G (M t))) t ∧
      M 0 = M₀ ∧ M (t_evap_auto M₀ γ G) = 0 ∧
      t_evap_auto M₀ γ G = 256 * Real.pi * G ^ 2 * M₀ ^ 3 / γ := by
    intro M₀ γ G t hM₀ hγ hG ht0 ht_lt
    rcases c_evap_eq_and_pos hγ hG with ⟨hc_pos, hc_eq, hflux⟩
    have hcore := (RindlerLimit_UnruhTolman_ConicalRegularity_And_HawkingTemperature.2.2.2
      M₀ (c_evap γ G) t hM₀ hc_pos ht_lt)
    rcases hcore with ⟨hMt_pos, hMt_cube, hderiv, hM0, hM_end⟩
    have hflux_t := hflux (M_evap M₀ (c_evap γ G) t) hMt_pos
    have hd' : HasDerivAt (M_evap M₀ (c_evap γ G))
        (-γ * Phi_Dirac (tempHawking G (M_evap M₀ (c_evap γ G) t))) t := by
      refine hderiv.congr_deriv ?_
      rw [show -γ * Phi_Dirac (tempHawking G (M_evap M₀ (c_evap γ G) t)) =
          -(γ * Phi_Dirac (tempHawking G (M_evap M₀ (c_evap γ G) t))) by ring, hflux_t]
      ring
    have htev : t_evap_auto M₀ γ G = 256 * Real.pi * G ^ 2 * M₀ ^ 3 / γ := by
      unfold t_evap_auto
      rw [hc_eq]
      field_simp [hγ.ne', hG.ne', Real.pi_pos.ne']
      ring
    exact ⟨hMt_pos, hMt_cube, hd', hM0, hM_end, htev⟩
  have hscale1 : ∀ (γ T_H lambda : ℝ), 0 < γ → 0 < T_H → 0 < lambda →
      (γ * Phi_Dirac (lambda * T_H)) / (γ * Phi_Dirac T_H) = lambda ^ 2 := by
    intro γ T_H lam hγ hTH hlam
    have h1 := hflux_dirac (lam * T_H) (mul_pos hlam hTH)
    have h2 := hflux_dirac T_H hTH
    rw [h1, h2]
    field_simp [hγ.ne', Real.pi_pos.ne', hTH.ne']
  have hscale2 : ∀ (γ G M₁ M₂ : ℝ), 0 < γ → 0 < G → 0 < M₁ → 0 < M₂ →
      (γ * Phi_Dirac (tempHawking G M₂)) / (γ * Phi_Dirac (tempHawking G M₁)) =
        (tempHawking G M₂ / tempHawking G M₁) ^ 2 := by
    intro γ G M₁ M₂ hγ hG hM₁ hM₂
    have hT1 : 0 < tempHawking G M₁ := by
      unfold tempHawking UnruhEffect.tempUnruh surfaceGravitySchw; positivity
    have hT2 : 0 < tempHawking G M₂ := by
      unfold tempHawking UnruhEffect.tempUnruh surfaceGravitySchw; positivity
    rw [hflux_dirac _ hT2, hflux_dirac _ hT1]
    field_simp [hγ.ne', Real.pi_pos.ne', hT1.ne']
  refine ⟨⟨hbloch24, fun v W dW hdWc hdWh hper hgap =>
    bloch_zero_sum_gapped hdWc hdWh hper hgap, hpi_val⟩,
    ⟨fun N dt v => ⟨(P_WH_unitary_invol N).1, (P_WH_unitary_invol N).2,
      H_PG_wormhole_intertwine v, fun hodd => U_Cayley_wormhole_commute dt v hodd⟩, hflux_dirac⟩,
    ⟨hode, hscale1, hscale2⟩⟩


/-! ## §4 Bundled Master Theorem (`W7-1`, `W7-2`, `W7-3`) & `#print axioms` -/

/-- **Master Clean-Crystal Theorem (`Z5Anarchy_DW45Escape_And_BlochHorizonNoGo_master`, `shape, not a result`):**
Bundles all three Wave-7 structural breakthroughs into one theorem:
1. **§1 `Z_5` `SU(5)_{vis} x SU(5)_{hid}` `5bar`-Anarchy & Seesaw Escape (`W7-1`):**
   `E_8` `Z_5` grading (`40 + 50 + 50 + 50 + 50`), `W = [0,0,0,0,-1,1,0,0]` splitting `10` as
   `(-1, 0, 0, 0, +1)` and `5bar` with `4` degenerate `q = 0` copies, `E_{10}` `(1, 1)` real roots
   `H_{5, 00}^+`, `H_{5, 44}^0`, Type-I seesaw `O(1)` `M_nu` with unitary `|U_PMNS_wit| >= 1/3` and
   `jarlskogJ != 0`, plus the honest `Z_5` `5bar`/`H_{5bar}` overlap, `Z_5 x Z_M` sum law, and
   Mechanism B `copy4` obstruction.
2. **§2 Exact `V_YM = 0` D-Flat `45 + 15` Dimopoulos-Wilczek Escape & Steinberg `W(E_8)` No-Go (`W7-2`):**
   Pure `45_{B-L}` DW splitting, `V_YM` tilt `(2 - c)^2 / 2 -> 2 H_Y` obstruction, exact
   `V_YM = 0` `Phi_Dflat = H_{B-L} + H_{A3}(1,0,0,-1) + X^+_{nuc4}` leaving `smGauge8` + exact `4`
   massless Higgs roots (`huDT`/`-huDT`) while lifting `d5Leptoquark12`, `coltrip36`, and `W_R^{+-}`,
   plus the `20`-root `A_4` centralizer & `120`-element `W(A_4)` fixed-point no-go vs `W(A_5)` Coxeter.
3. **§3 Bloch Zero-Sum UV Horizon Theorem, Two-Sided Wormhole Parity, & `T_H^2` Evaporation ODE (`W7-3`):**
   `integral_{-pi}^{pi} vgPlus = 0` and `vgPlus(pi) = -v` for all `W_2, W_4` (`v < -1 -> vgPlus(pi) > 1`),
   `P_WH` wormhole intertwining on `H_PG` and `U_Cayley`, and autonomous `M(t) = M_evap M_0 (c_evap gamma G) t`
   solving `M'(t) = -gamma * Phi_Dirac(tempHawking G (M t))` with exact `T_H^2` scaling. -/
theorem Z5Anarchy_DW45Escape_And_BlochHorizonNoGo_master :
    ((∑ i : Fin 9, Ten.delta9 i * kacS5_SU5 i) = 5 ∧
      (z5SU5Sector 1).length = 50 ∧ (z5SU5Sector 2).length = 50 ∧
      (∀ r ∈ tenSU5 0, wHidFunctional r = -1) ∧
      (∀ r ∈ tenSU5 1 ++ tenSU5 2 ++ tenSU5 3, wHidFunctional r = 0) ∧
      (∀ r ∈ tenSU5 4, wHidFunctional r = 1) ∧
      (∀ r ∈ fivebarSU5 1 2 ++ fivebarSU5 1 3 ++ fivebarSU5 2 3 ++ fivebarSU5 0 4,
        wHidFunctional r = 0) ∧
      IsRoot (cartanE 10) v10_H5_00_plus ∧ nrmE 10 v10_H5_00_plus = 2 ∧
      IsRoot (cartanE 10) v10_H5_44_zero ∧ nrmE 10 v10_H5_44_zero = 2 ∧
      (U_PMNS_wit * U_PMNS_witᴴ = 1 ∧ U_PMNS_witᴴ * U_PMNS_wit = 1) ∧
      (∀ i j : Fin 3, (1 / 9 : ℝ) ≤ ‖U_PMNS_wit i j‖ ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        jarlskogJ (Y_e_FN 1 ε) M_nu_wit ≠ 0 ∧ jarlskogJ (Y_e_FN 1 ε) M_nu_all9 ≠ 0)) ∧
    ((∀ g c : ℝ, V_YM_planes g [Phi_tilt c, X_nuc4_plus_elem] = g ^ 2 * (2 - c) ^ 2 / 2) ∧
      (∀ g : ℝ, V_YM_planes g [e8Add H_BL_elem H_A3_elem, X_nuc4_plus_elem] = 0) ∧
      (∀ r ∈ smGauge8, E8Eq (e8Bracket Phi_Dflat (E_root r)) e8Zero) ∧
      (∀ r ∈ d5Leptoquark12, ¬ E8Eq (e8Bracket Phi_Dflat (E_root r)) e8Zero) ∧
      (∀ r ∈ coltrip36, ¬ E8Eq (e8Bracket Phi_Dflat (E_root r)) e8Zero) ∧
      (∀ r ∈ d5Slab5_20, ¬ E8Eq (e8Bracket Phi_Dflat (E_root r)) e8Zero) ∧
      higgsDflat4.length = 4 ∧ huDT ∈ higgsDflat4 ∧ (-huDT) ∈ higgsDflat4 ∧
      (∀ h ∈ higgs24, E8Eq (e8Bracket Phi_Dflat (E_root h)) e8Zero ↔ h ∈ higgsDflat4) ∧
      phiCentGSM.length = 20 ∧ wA4_120.length = 120 ∧ wA4_120.Nodup ∧
      (∀ M ∈ wA4_120,
        (∀ s ∈ smGauge8, M *ᵥ s = s) ∧ M *ᵥ sixHYVec = sixHYVec ∧
        (∀ l ∈ d5Leptoquark12, M *ᵥ l = l)) ∧
      ((e8Roots.filter fun r => decide (wA5_cox r = r)).length = 8 ∧
        wA5_cox sixHYVec ≠ sixHYVec ∧ ∀ l ∈ d5Leptoquark12, wA5_cox l ≠ l)) ∧
    ((∀ v r : ℝ,
        ∫ k in (-Real.pi)..Real.pi, vgPlus v (W_2 r) (dW_2 r) k = 0 ∧
        ∫ k in (-Real.pi)..Real.pi, vgPlus v (W_4 r) (dW_4 r) k = 0) ∧
      (∀ v r : ℝ, 0 < r → v < -1 →
        1 < vgPlus v (W_2 r) (dW_2 r) Real.pi ∧
        1 < vgPlus v (W_4 r) (dW_4 r) Real.pi) ∧
      (∀ (N : ℕ) (dt : ℝ) (v : Fin N → ℝ),
        P_WH N * H_PG v * P_WH N = H_PG (fun x => -v (Fin.rev x)) ∧
        ((∀ x : Fin N, v (Fin.rev x) = -v x) →
          P_WH N * U_Cayley dt (H_PG v) = U_Cayley dt (H_PG v) * P_WH N)) ∧
      (∀ (M₀ γ G t : ℝ), 0 < M₀ → 0 < γ → 0 < G → 0 ≤ t → t < t_evap_auto M₀ γ G →
        HasDerivAt (M_evap M₀ (c_evap γ G))
          (-γ * Phi_Dirac (tempHawking G (M_evap M₀ (c_evap γ G) t))) t ∧
        M_evap M₀ (c_evap γ G) (t_evap_auto M₀ γ G) = 0) ∧
      (∀ (γ T_H lambda : ℝ), 0 < γ → 0 < T_H → 0 < lambda →
        (γ * Phi_Dirac (lambda * T_H)) / (γ * Phi_Dirac T_H) = lambda ^ 2)) := by
  rcases Z5_SU5Anarchy_E10H5_PMNS_And_Tradeoffs with
    ⟨⟨h1a, _, h1s1, h1s2, _⟩, ⟨_, _, h1t0, h1t123, h1t4, h1fb0, _⟩,
     ⟨h1r00p, h1n00p, _, _, _, h1r44z, h1n44z, _⟩,
     ⟨_, _, _, _, h1u, h1ent, _, h1jar, _⟩, _⟩
  rcases DW45Escape_VYMZero_And_SteinbergWE8Centralizer with
    ⟨_, ⟨h2tilt, _⟩, ⟨_, h2v0, h2sm, h2lq, h2ct, h2sl, _, _, _, _, h2len, _, _, h2hu, h2hd, h2iff⟩,
     ⟨_, h2p20, _, _, h2wlen, h2wnodup, _, _, h2winv, ⟨h2c8, _, h2chy, h2clq, _⟩⟩⟩
  rcases BlochZeroSum_WormholeParity_And_AutonomousEvapODE with
    ⟨⟨h3bloch, _, h3pi⟩, ⟨h3wh, _⟩, ⟨h3ode, h3sc, _⟩⟩
  refine ⟨⟨h1a, h1s1, h1s2, h1t0, h1t123, h1t4, h1fb0, h1r00p, h1n00p, h1r44z, h1n44z,
      h1u, h1ent, h1jar⟩,
    ⟨h2tilt, h2v0, h2sm, h2lq, h2ct, h2sl, h2len, h2hu, h2hd, h2iff, h2p20, h2wlen, h2wnodup,
      fun M hM => ⟨(h2winv M hM).2.2.1, (h2winv M hM).2.2.2.1, (h2winv M hM).2.2.2.2⟩,
      ⟨h2c8, h2chy, h2clq⟩⟩,
    ⟨h3bloch, fun v r hr hv => (h3pi v r hr).2.2 hv,
      fun N dt v => ⟨(h3wh N dt v).2.2.1, fun hodd => ((h3wh N dt v).2.2.2 hodd).2⟩,
      fun M₀ γ G t hM₀ hγ hG ht0 ht_lt =>
        ⟨(h3ode M₀ γ G t hM₀ hγ hG ht0 ht_lt).2.2.1, (h3ode M₀ γ G t hM₀ hγ hG ht0 ht_lt).2.2.2.2.1⟩,
      h3sc⟩⟩

#print axioms Z5Anarchy_DW45Escape_And_BlochHorizonNoGo_master

end Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo
