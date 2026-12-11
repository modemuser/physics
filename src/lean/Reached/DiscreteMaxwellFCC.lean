import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.Copy1GaugeAlgebra
import Reached.QuantumFoundations
import Reached.LightConeAndLocality

/-!
# Discrete Maxwell on `FCC12`, `SU(3)` Bond-Covariant Gauss, `curlA3Mat` TT Modes, and Dynamical Leapfrog

**Records:** CRY-106, CRY-423, CRY-429
**Shows:**
- Proves the main results (fccOpp12_invol, fccShiftVec_neg_opp, d0FCC_isSkew, curlTriFCC_d0, curlTriFCC_gauge_inv, divTetFCC_bianchi, fcc_div_sum_zero, fccShiftZ3_eq_shifts12) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/DiscreteMaxwellFCC] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the.
**Rests on:** none (mathematics only)
-/

namespace Reached.DiscreteMaxwellFCC

open Matrix BigOperators
open scoped Kronecker
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
  Physics.SpaceTime.Core
  Physics.Particles.Copy1GaugeAlgebra
  Reached.QuantumFoundations
  Reached.LightConeAndLocality

/-! ## §6 `FCC12` Discrete Maxwell Cochain Complex, `SU(3)` Bond Covariant Gauss, and `curlA3Mat` `2+2+1` `TT` Modes (`CRY-106`, `CRY-077`, Hostile Read AV) -/

/-- Skew-symmetry of a `1`-form on oriented `FCC12` edges (`F(x + s_e, opp e) = -F(x, e)`). -/
def IsSkew1Form {R : Type*} [Ring R] (F : FCC12 → Fin 12 → R) : Prop :=
  ∀ (x : FCC12) (e : Fin 12), F (x + fccShiftVec e) (fccOpp12 e) = -F x e

/-- Closed oriented `FCC12` triangle condition (`s_{e1} + s_{e2} + s_{e3} = 0`). -/
def IsFccTri (e1 e2 e3 : Fin 12) : Prop :=
  fccShiftVec e1 + fccShiftVec e2 + fccShiftVec e3 = 0

/-- Oriented `FCC12` tetrahedron condition sharing vertex `x` and shifts `ea, eb, ec` with cross-edges `eba, eca, ecb`. -/
def IsFccTet (ea eb ec eba eca ecb : Fin 12) : Prop :=
  fccShiftVec ea + fccShiftVec eba = fccShiftVec eb ∧
  fccShiftVec ea + fccShiftVec eca = fccShiftVec ec ∧
  fccShiftVec eb + fccShiftVec ecb = fccShiftVec ec

/-- Discrete gradient / exterior derivative `d0 φ` on `FCC12` edges. -/
def d0FCC {R : Type*} [Ring R] (φ : FCC12 → R) (x : FCC12) (e : Fin 12) : R :=
  φ (x + fccShiftVec e) - φ x

/-- Discrete edge curl / circulation around an oriented `FCC12` triangle `(e1, e2, e3)` at `x`. -/
def curlTriFCC {R : Type*} [Ring R] (A : FCC12 → Fin 12 → R) (x : FCC12) (e1 e2 e3 : Fin 12) : R :=
  A x e1 + A (x + fccShiftVec e1) e2 + A (x + fccShiftVec e1 + fccShiftVec e2) e3

/-- Discrete vertex divergence `∑_{e=0}^{11} E x e` on `FCC12`. -/
def divFCC {R : Type*} [AddCommMonoid R] (E : FCC12 → Fin 12 → R) (x : FCC12) : R :=
  ∑ e : Fin 12, E x e

/-- Sum of oriented triangle circulations over the `4` faces of an `FCC12` tetrahedron (`Bianchi` / `div B`). -/
def divTetFCC {R : Type*} [Ring R] (F : FCC12 → Fin 12 → R) (x : FCC12)
    (ea eb ec eba eca ecb : Fin 12) : R :=
  curlTriFCC F x ea eba (fccOpp12 eb) +
  curlTriFCC F x eb ecb (fccOpp12 ec) +
  curlTriFCC F x ec (fccOpp12 eca) (fccOpp12 ea) +
  curlTriFCC F (x + fccShiftVec ea) eca (fccOpp12 ecb) (fccOpp12 eba)

/-- Boundary sum of an arbitrary oriented triangle `2`-cochain `B_face` over the `4` faces of a tetrahedron. -/
def tetFaceFlux {R : Type*} [Ring R] (B_face : FCC12 → Fin 12 × Fin 12 × Fin 12 → R) (x : FCC12)
    (ea eb ec eba eca ecb : Fin 12) : R :=
  B_face x (ea, eba, fccOpp12 eb) +
  B_face x (eb, ecb, fccOpp12 ec) +
  B_face x (ec, fccOpp12 eca, fccOpp12 ea) +
  B_face (x + fccShiftVec ea) (eca, fccOpp12 ecb, fccOpp12 eba)

/-- Fast integer coordinate triple for each of the `12` `FCC12` shifts. -/
private def fccShiftZ3 : Fin 12 → ℤ × ℤ × ℤ
  | 0 => (1, 1, 0)    | 1 => (1, -1, 0)   | 2 => (1, 0, 1)    | 3 => (1, 0, -1)
  | 4 => (0, 1, 1)    | 5 => (0, 1, -1)   | 6 => (-1, -1, 0)  | 7 => (-1, 1, 0)
  | 8 => (-1, 0, -1)  | 9 => (-1, 0, 1)   | 10 => (0, -1, -1) | 11 => (0, -1, 1)

/-- All `48` ordered closed triangles incident to `0` on `FCC12`. -/
def fccTriList : List (Fin 12 × Fin 12 × Fin 12) :=
  [(0, 8, 11), (0, 9, 10), (0, 10, 9), (0, 11, 8), (1, 4, 8), (1, 5, 9), (1, 8, 4), (1, 9, 5),
   (2, 5, 6), (2, 6, 5), (2, 7, 10), (2, 10, 7), (3, 4, 6), (3, 6, 4), (3, 7, 11), (3, 11, 7),
   (4, 1, 8), (4, 3, 6), (4, 6, 3), (4, 8, 1), (5, 1, 9), (5, 2, 6), (5, 6, 2), (5, 9, 1),
   (6, 2, 5), (6, 3, 4), (6, 4, 3), (6, 5, 2), (7, 2, 10), (7, 3, 11), (7, 10, 2), (7, 11, 3),
   (8, 0, 11), (8, 1, 4), (8, 4, 1), (8, 11, 0), (9, 0, 10), (9, 1, 5), (9, 5, 1), (9, 10, 0),
   (10, 0, 9), (10, 2, 7), (10, 7, 2), (10, 9, 0), (11, 0, 8), (11, 3, 7), (11, 7, 3), (11, 8, 0)]

private lemma fccOpp12_invol (e : Fin 12) : fccOpp12 (fccOpp12 e) = e := by
  fin_cases e <;> rfl

private lemma fccShiftVec_neg_opp (e : Fin 12) : fccShiftVec (fccOpp12 e) = -fccShiftVec e := by
  ext i
  fin_cases e <;> fin_cases i <;> decide

private lemma d0FCC_isSkew {R : Type*} [CommRing R] (φ : FCC12 → R) : IsSkew1Form (d0FCC φ) := by
  intro x e
  unfold d0FCC
  rw [add_assoc, fccShiftVec_neg_opp, add_neg_cancel, add_zero]
  ring

private lemma curlTriFCC_d0 {R : Type*} [CommRing R] (φ : FCC12 → R) (x : FCC12)
    {e1 e2 e3 : Fin 12} (htri : IsFccTri e1 e2 e3) :
    curlTriFCC (d0FCC φ) x e1 e2 e3 = 0 := by
  unfold curlTriFCC d0FCC
  have hcyc : x + fccShiftVec e1 + fccShiftVec e2 + fccShiftVec e3 = x := by
    rw [add_assoc x (fccShiftVec e1) (fccShiftVec e2),
      add_assoc x (fccShiftVec e1 + fccShiftVec e2) (fccShiftVec e3), htri, add_zero]
  rw [hcyc]
  ring

private lemma curlTriFCC_gauge_inv {R : Type*} [CommRing R] (A : FCC12 → Fin 12 → R)
    (φ : FCC12 → R) (x : FCC12) {e1 e2 e3 : Fin 12} (htri : IsFccTri e1 e2 e3) :
    curlTriFCC (fun u e => A u e + d0FCC φ u e) x e1 e2 e3 = curlTriFCC A x e1 e2 e3 := by
  have hsplit : curlTriFCC (fun u e => A u e + d0FCC φ u e) x e1 e2 e3 =
      curlTriFCC A x e1 e2 e3 + curlTriFCC (d0FCC φ) x e1 e2 e3 := by
    unfold curlTriFCC
    ring
  rw [hsplit, curlTriFCC_d0 φ x htri, add_zero]

private lemma divTetFCC_bianchi {R : Type*} [CommRing R] (F : FCC12 → Fin 12 → R)
    (hskew : IsSkew1Form F) (x : FCC12)
    {ea eb ec eba eca ecb : Fin 12} (htet : IsFccTet ea eb ec eba eca ecb) :
    divTetFCC F x ea eb ec eba eca ecb = 0 := by
  obtain ⟨hab, hac, hbc⟩ := htet
  have h1 : x + fccShiftVec ea + fccShiftVec eba = x + fccShiftVec eb := by
    rw [add_assoc, hab]
  have h2 : x + fccShiftVec eb + fccShiftVec ecb = x + fccShiftVec ec := by
    rw [add_assoc, hbc]
  have h3 : x + fccShiftVec ec + fccShiftVec (fccOpp12 eca) = x + fccShiftVec ea := by
    rw [add_assoc, fccShiftVec_neg_opp, ← hac]
    abel
  have h4 : x + fccShiftVec ea + fccShiftVec eca + fccShiftVec (fccOpp12 ecb) = x + fccShiftVec eb := by
    rw [add_assoc x (fccShiftVec ea) (fccShiftVec eca), hac, add_assoc, fccShiftVec_neg_opp, ← hbc]
    abel
  have h5 : x + fccShiftVec ea + fccShiftVec eca = x + fccShiftVec ec := by
    rw [add_assoc, hac]
  have hs_ea : F (x + fccShiftVec ea) (fccOpp12 ea) = -F x ea := hskew x ea
  have hs_eb : F (x + fccShiftVec eb) (fccOpp12 eb) = -F x eb := hskew x eb
  have hs_ec : F (x + fccShiftVec ec) (fccOpp12 ec) = -F x ec := hskew x ec
  have hs_eba : F (x + fccShiftVec eb) (fccOpp12 eba) = -F (x + fccShiftVec ea) eba := by
    rw [← h1]; exact hskew (x + fccShiftVec ea) eba
  have hs_eca : F (x + fccShiftVec ec) (fccOpp12 eca) = -F (x + fccShiftVec ea) eca := by
    rw [← h5]; exact hskew (x + fccShiftVec ea) eca
  have hs_ecb : F (x + fccShiftVec ec) (fccOpp12 ecb) = -F (x + fccShiftVec eb) ecb := by
    rw [← h2]; exact hskew (x + fccShiftVec eb) ecb
  unfold divTetFCC curlTriFCC
  rw [h1, h2, h3, h4, h5, hs_ea, hs_eb, hs_ec, hs_eba, hs_eca, hs_ecb]
  ring

private lemma fcc_div_sum_zero {R : Type*} [CommRing R] (E : FCC12 → Fin 12 → R)
    (hskew : IsSkew1Form E) : ∑ x : FCC12, divFCC E x = 0 := by
  unfold divFCC
  rw [Finset.sum_comm]
  have hpair : ∑ e : Fin 12, (∑ x : FCC12, E x e) =
      ∑ k : Fin 6, ((∑ x : FCC12, E x ⟨k.val, by omega⟩) +
        ∑ x : FCC12, E x ⟨k.val + 6, by omega⟩) := by
    rw [sum_univ_12, Fin.sum_univ_six]
    change (∑ x : FCC12, E x 0) + ((∑ x, E x 1) + ((∑ x, E x 2) + ((∑ x, E x 3) + ((∑ x, E x 4) +
      ((∑ x, E x 5) + ((∑ x, E x 6) + ((∑ x, E x 7) + ((∑ x, E x 8) + ((∑ x, E x 9) +
      ((∑ x, E x 10) + (∑ x, E x 11))))))))))) =
      ((∑ x, E x 0) + (∑ x, E x 6)) + ((∑ x, E x 1) + (∑ x, E x 7)) +
      ((∑ x, E x 2) + (∑ x, E x 8)) + ((∑ x, E x 3) + (∑ x, E x 9)) +
      ((∑ x, E x 4) + (∑ x, E x 10)) + ((∑ x, E x 5) + (∑ x, E x 11))
    abel
  rw [hpair]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hopp : fccOpp12 ⟨k.val, by omega⟩ = ⟨k.val + 6, by omega⟩ := by
    fin_cases k <;> rfl
  rw [← Equiv.sum_comp (Equiv.addRight (fccShiftVec ⟨k.val, by omega⟩))
    (fun y => E y ⟨k.val + 6, by omega⟩)]
  simp only [Equiv.coe_addRight, ← hopp]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [hskew x ⟨k.val, by omega⟩, add_neg_cancel]

private lemma fccShiftZ3_eq_shifts12 (e : Fin 12) :
    fccShifts12 e 0 = ((fccShiftZ3 e).1 : ZMod 12) ∧
    fccShifts12 e 1 = ((fccShiftZ3 e).2.1 : ZMod 12) ∧
    fccShifts12 e 2 = ((fccShiftZ3 e).2.2 : ZMod 12) := by
  fin_cases e <;> decide

private lemma fccTriList_props :
    fccTriList.length = 48 ∧
    (∀ t ∈ fccTriList, IsFccTri t.1 t.2.1 t.2.2) ∧
    (0, 8, 11) ∈ fccTriList ∧
    IsFccTri 0 8 11 ∧
    IsFccTet 0 2 4 11 9 7 := by
  have hlen : fccTriList.length = 48 := rfl
  have hall : fccTriList.all (fun t =>
      let p1 := fccShiftZ3 t.1
      let p2 := fccShiftZ3 t.2.1
      let p3 := fccShiftZ3 t.2.2
      p1.1 + p2.1 + p3.1 == 0 && p1.2.1 + p2.2.1 + p3.2.1 == 0 &&
        p1.2.2 + p2.2.2 + p3.2.2 == 0) = true := by decide
  have hmem : ∀ t ∈ fccTriList, fccShifts12 t.1 + fccShifts12 t.2.1 + fccShifts12 t.2.2 = 0 := by
    intro ⟨e1, e2, e3⟩ ht
    have hsum := List.all_eq_true.mp hall (e1, e2, e3) ht
    dsimp only at hsum
    simp only [Bool.and_eq_true, beq_iff_eq] at hsum
    rcases hsum with ⟨⟨hx, hy⟩, hz⟩
    have h1 := fccShiftZ3_eq_shifts12 e1
    have h2 := fccShiftZ3_eq_shifts12 e2
    have h3 := fccShiftZ3_eq_shifts12 e3
    ext i
    fin_cases i
    · change fccShifts12 e1 0 + fccShifts12 e2 0 + fccShifts12 e3 0 = 0
      rw [h1.1, h2.1, h3.1, ← Int.cast_add, ← Int.cast_add, hx, Int.cast_zero]
    · change fccShifts12 e1 1 + fccShifts12 e2 1 + fccShifts12 e3 1 = 0
      rw [h1.2.1, h2.2.1, h3.2.1, ← Int.cast_add, ← Int.cast_add, hy, Int.cast_zero]
    · change fccShifts12 e1 2 + fccShifts12 e2 2 + fccShifts12 e3 2 = 0
      rw [h1.2.2, h2.2.2, h3.2.2, ← Int.cast_add, ← Int.cast_add, hz, Int.cast_zero]
  have h0811 : (0, 8, 11) ∈ fccTriList := List.mem_cons_self
  have htri : ∀ t ∈ fccTriList, IsFccTri t.1 t.2.1 t.2.2 := by
    intro t ht
    apply Subtype.ext
    exact hmem t ht
  have htet : IsFccTet 0 2 4 11 9 7 := by
    refine ⟨Subtype.ext (by decide), Subtype.ext (by decide), Subtype.ext (by decide)⟩
  exact ⟨hlen, htri, h0811, htri (0, 8, 11) h0811, htet⟩

/-- Left matter spinor update `nx = cos θ • u - sin θ • (U *ᵥ v)` on a unitary bond `(u, v)`. -/
noncomputable def bondUpdateL {n : Type*} [Fintype n] (θ : ℝ) (U : Matrix n n ℂ)
    (u v : n → ℂ) : n → ℂ :=
  (Real.cos θ : ℂ) • u - (Real.sin θ : ℂ) • (U *ᵥ v)

/-- Right matter spinor update `ny = sin θ • (Uᴴ *ᵥ u) + cos θ • v` on a unitary bond `(u, v)`. -/
noncomputable def bondUpdateR {n : Type*} [Fintype n] (θ : ℝ) (U : Matrix n n ℂ)
    (u v : n → ℂ) : n → ℂ :=
  (Real.sin θ : ℂ) • (Uᴴ *ᵥ u) + (Real.cos θ : ℂ) • v

private lemma mul_outerC_mul_conjTranspose {n : Type*} [Fintype n]
    (U : Matrix n n ℂ) (a b : n → ℂ) :
    U * outerC a b * Uᴴ = outerC (U *ᵥ a) (U *ᵥ b) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, outerC, Matrix.of_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

private lemma trace_outerC_mul {n : Type*} [Fintype n]
    (a : n → ℂ) (T : Matrix n n ℂ) :
    (outerC a a * T).trace = cInner a (T *ᵥ a) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outerC, Matrix.of_apply,
    cInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma bond_covariant_gauss {n : Type*} [Fintype n] [DecidableEq n]
    (θ : ℝ) (U : Matrix n n ℂ) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (u v : n → ℂ) :
    let nx := bondUpdateL θ U u v
    let ny := bondUpdateR θ U u v
    let dRhoU := outerC nx nx - outerC u u
    let dRhoV := outerC ny ny - outerC v v
    cNormSq nx + cNormSq ny = cNormSq u + cNormSq v ∧
    dRhoU = -(U * dRhoV * Uᴴ) ∧
    dRhoV = -(Uᴴ * dRhoU * U) ∧
    (∀ T : Matrix n n ℂ,
      (cInner nx (T *ᵥ nx) - cInner u (T *ᵥ u)) =
        -(cInner ny ((Uᴴ * T * U) *ᵥ ny) - cInner v ((Uᴴ * T * U) *ᵥ v))) := by
  intro nx ny dRhoU dRhoV
  have hUny : U *ᵥ ny = (Real.sin θ : ℂ) • u + (Real.cos θ : ℂ) • (U *ᵥ v) := by
    dsimp only [ny, bondUpdateR]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      hUr, Matrix.one_mulVec]
  have houter : outerC nx nx + U * outerC ny ny * Uᴴ =
      outerC u u + U * outerC v v * Uᴴ := by
    rw [mul_outerC_mul_conjTranspose U ny ny, mul_outerC_mul_conjTranspose U v v, hUny]
    set w : n → ℂ := U *ᵥ v
    have hc : star (Real.cos θ : ℂ) = (Real.cos θ : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hs : star (Real.sin θ : ℂ) = (Real.sin θ : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hcs : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
        (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    ext i j
    simp only [Matrix.add_apply, outerC, Matrix.of_apply, nx, bondUpdateL,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_add,
      star_mul', hc, hs]
    calc ((Real.cos θ : ℂ) * u i - (Real.sin θ : ℂ) * w i) *
            ((Real.cos θ : ℂ) * star (u j) - (Real.sin θ : ℂ) * star (w j)) +
          ((Real.sin θ : ℂ) * u i + (Real.cos θ : ℂ) * w i) *
            ((Real.sin θ : ℂ) * star (u j) + (Real.cos θ : ℂ) * star (w j))
        = ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) *
            (u i * star (u j) + w i * star (w j)) := by ring
      _ = u i * star (u j) + w i * star (w j) := by rw [hcs, one_mul]
  have hdU : dRhoU = -(U * dRhoV * Uᴴ) := by
    dsimp only [dRhoU, dRhoV]
    rw [Matrix.mul_sub, Matrix.sub_mul, eq_neg_iff_add_eq_zero]
    calc (outerC nx nx - outerC u u) + (U * outerC ny ny * Uᴴ - U * outerC v v * Uᴴ)
        = (outerC nx nx + U * outerC ny ny * Uᴴ) - (outerC u u + U * outerC v v * Uᴴ) := by abel
      _ = 0 := sub_eq_zero.mpr houter
  have hdV : dRhoV = -(Uᴴ * dRhoU * U) := by
    calc dRhoV = 1 * dRhoV * 1 := by simp
      _ = (Uᴴ * U) * dRhoV * (Uᴴ * U) := by rw [hUl]
      _ = Uᴴ * (U * dRhoV * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (-dRhoU) * U := by
          rw [hdU, neg_neg]
      _ = -(Uᴴ * dRhoU * U) := by simp
  have hnorm : cNormSq nx + cNormSq ny = cNormSq u + cNormSq v := by
    have htr : ((outerC nx nx + U * outerC ny ny * Uᴴ).trace) =
        ((outerC u u + U * outerC v v * Uᴴ).trace) := congrArg Matrix.trace houter
    have htr_outer : ∀ a : n → ℂ, (outerC a a).trace = (cNormSq a : ℂ) := by
      intro a
      rw [← Matrix.mul_one (outerC a a), trace_outerC_mul, Matrix.one_mulVec, cInner_self_eq]
    have htr_conj : ∀ a : n → ℂ, (U * outerC a a * Uᴴ).trace = (cNormSq a : ℂ) := by
      intro a
      rw [mul_outerC_mul_conjTranspose, htr_outer, ← cInner_self_eq, cInner_unitary U hUl, cInner_self_eq]
    rw [Matrix.trace_add, Matrix.trace_add, htr_outer nx, htr_outer u,
      htr_conj ny, htr_conj v, ← Complex.ofReal_add, ← Complex.ofReal_add] at htr
    exact Complex.ofReal_injective htr
  refine ⟨hnorm, hdU, hdV, fun T => ?_⟩
  have htr : ((dRhoU * T).trace) = ((-(U * dRhoV * Uᴴ) * T).trace) := by
    rw [hdU]
  have hL : (dRhoU * T).trace = cInner nx (T *ᵥ nx) - cInner u (T *ᵥ u) := by
    dsimp only [dRhoU]
    rw [Matrix.sub_mul, Matrix.trace_sub, trace_outerC_mul, trace_outerC_mul]
  have hR : (-(U * dRhoV * Uᴴ) * T).trace =
      -(cInner ny ((Uᴴ * T * U) *ᵥ ny) - cInner v ((Uᴴ * T * U) *ᵥ v)) := by
    rw [Matrix.neg_mul, Matrix.trace_neg]
    congr 1
    calc (U * dRhoV * Uᴴ * T).trace
        = ((U * (dRhoV * Uᴴ * T))).trace := by simp only [Matrix.mul_assoc]
      _ = ((dRhoV * Uᴴ * T) * U).trace := Matrix.trace_mul_comm _ _
      _ = (dRhoV * (Uᴴ * T * U)).trace := by simp only [Matrix.mul_assoc]
      _ = ((outerC ny ny - outerC v v) * (Uᴴ * T * U)).trace := rfl
      _ = cInner ny ((Uᴴ * T * U) *ᵥ ny) - cInner v ((Uᴴ * T * U) *ᵥ v) := by
          rw [Matrix.sub_mul, Matrix.trace_sub, trace_outerC_mul, trace_outerC_mul]
  rw [← hL, ← hR, htr]

/-- Transverse-plus (`+`) trace-free polarization vector in `Sym_0(ℚ^3)`. -/
def ePlus5 : Fin 5 → ℚ := ![1, 0, 0, 0, 0]
/-- Transverse-cross (`x`) trace-free polarization vector in `Sym_0(ℚ^3)`. -/
def eCross5 : Fin 5 → ℚ := ![0, 1, 0, 0, 0]
/-- First longitudinal-transverse vector polarization in `Sym_0(ℚ^3)`. -/
def eVec1_5 : Fin 5 → ℚ := ![0, 0, 1, 0, 0]
/-- Second longitudinal-transverse vector polarization in `Sym_0(ℚ^3)`. -/
def eVec2_5 : Fin 5 → ℚ := ![0, 0, 0, 1, 0]
/-- Pure-longitudinal scalar trace-free polarization in `Sym_0(ℚ^3)`. -/
def eLong5 : Fin 5 → ℚ := ![0, 0, 0, 0, 1]

/-- Ordered `2+2+1` basis of `ℚ^5` (`TT +, x`, vector `1, 2`, longitudinal). -/
def ttBasis5 : Fin 5 → Fin 5 → ℚ := ![ePlus5, eCross5, eVec1_5, eVec2_5, eLong5]

/-- Helicity-`±2` complex `TT` eigenmodes `(e_+ ∓ i e_x)` of `curlA3Mat 0 0 k`. -/
noncomputable def eTT_C (s : ℂ) : Fin 5 → ℂ :=
  (fun i => (ePlus5 i : ℂ)) + s • (fun i => (eCross5 i : ℂ))

private lemma curlA3_TT_modes (k : ℚ) :
    (∀ i : Fin 5, (sym0Of (ttBasis5 i)).trace = 0 ∧ (sym0Of (ttBasis5 i))ᵀ = sym0Of (ttBasis5 i)) ∧
    LinearIndependent ℚ ttBasis5 ∧
    (curlA3Mat 0 0 k *ᵥ ePlus5 = k • eCross5 ∧
     curlA3Mat 0 0 k *ᵥ eCross5 = (-k) • ePlus5 ∧
     (curlA3Mat 0 0 k ^ 2) *ᵥ ePlus5 = (-(k ^ 2)) • ePlus5 ∧
     (curlA3Mat 0 0 k ^ 2) *ᵥ eCross5 = (-(k ^ 2)) • eCross5) ∧
    (curlA3Mat 0 0 k *ᵥ eVec1_5 = (k / 2) • eVec2_5 ∧
     curlA3Mat 0 0 k *ᵥ eVec2_5 = (-(k / 2)) • eVec1_5 ∧
     (curlA3Mat 0 0 k ^ 2) *ᵥ eVec1_5 = (-(k ^ 2 / 4)) • eVec1_5 ∧
     (curlA3Mat 0 0 k ^ 2) *ᵥ eVec2_5 = (-(k ^ 2 / 4)) • eVec2_5) ∧
    (curlA3Mat 0 0 k *ᵥ eLong5 = 0) ∧
    (let AC := (curlA3Mat 0 0 k).map (Rat.cast : ℚ → ℂ)
     AC *ᵥ eTT_C Complex.I = ((-Complex.I) * (k : ℂ)) • eTT_C Complex.I ∧
     AC *ᵥ eTT_C (-Complex.I) = (Complex.I * (k : ℂ)) • eTT_C (-Complex.I)) := by
  have hsym0 : ∀ i : Fin 5, (sym0Of (ttBasis5 i)).trace = 0 ∧ (sym0Of (ttBasis5 i))ᵀ = sym0Of (ttBasis5 i) := by
    intro i
    fin_cases i
    · refine ⟨by simp [Matrix.trace, sym0Of, ttBasis5, ePlus5, Fin.sum_univ_three], ?_⟩
      ext a b; fin_cases a <;> fin_cases b <;> simp [sym0Of, ttBasis5, ePlus5]
    · refine ⟨by simp [Matrix.trace, sym0Of, ttBasis5, eCross5, Fin.sum_univ_three], ?_⟩
      ext a b; fin_cases a <;> fin_cases b <;> simp [sym0Of, ttBasis5, eCross5]
    · refine ⟨by simp [Matrix.trace, sym0Of, ttBasis5, eVec1_5, Fin.sum_univ_three], ?_⟩
      ext a b; fin_cases a <;> fin_cases b <;> simp [sym0Of, ttBasis5, eVec1_5]
    · refine ⟨by simp [Matrix.trace, sym0Of, ttBasis5, eVec2_5, Fin.sum_univ_three], ?_⟩
      ext a b; fin_cases a <;> fin_cases b <;> simp [sym0Of, ttBasis5, eVec2_5]
    · refine ⟨by simp [Matrix.trace, sym0Of, ttBasis5, eLong5, Fin.sum_univ_three]; ring, ?_⟩
      ext a b; fin_cases a <;> fin_cases b <;> simp [sym0Of, ttBasis5, eLong5]
  have hlin : LinearIndependent ℚ ttBasis5 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hci := congrFun hc i
    fin_cases i <;>
      simpa [ttBasis5, ePlus5, eCross5, eVec1_5, eVec2_5, eLong5, Fin.sum_univ_succ] using hci
  have hp : curlA3Mat 0 0 k *ᵥ ePlus5 = k • eCross5 := by
    ext i; fin_cases i <;>
      simp [curlA3Mat, ePlus5, eCross5, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hc : curlA3Mat 0 0 k *ᵥ eCross5 = (-k) • ePlus5 := by
    ext i; fin_cases i <;>
      simp [curlA3Mat, ePlus5, eCross5, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hp2 : (curlA3Mat 0 0 k ^ 2) *ᵥ ePlus5 = (-(k ^ 2)) • ePlus5 := by
    rw [sq, ← Matrix.mulVec_mulVec, hp, Matrix.mulVec_smul, hc, smul_smul]
    congr 1; ring
  have hc2 : (curlA3Mat 0 0 k ^ 2) *ᵥ eCross5 = (-(k ^ 2)) • eCross5 := by
    rw [sq, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hp, smul_smul]
    congr 1; ring
  have hv1 : curlA3Mat 0 0 k *ᵥ eVec1_5 = (k / 2) • eVec2_5 := by
    ext i; fin_cases i <;>
      · simp [curlA3Mat, eVec1_5, eVec2_5, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; try ring
  have hv2 : curlA3Mat 0 0 k *ᵥ eVec2_5 = (-(k / 2)) • eVec1_5 := by
    ext i; fin_cases i <;>
      · simp [curlA3Mat, eVec1_5, eVec2_5, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; try ring
  have hv1_2 : (curlA3Mat 0 0 k ^ 2) *ᵥ eVec1_5 = (-(k ^ 2 / 4)) • eVec1_5 := by
    rw [sq, ← Matrix.mulVec_mulVec, hv1, Matrix.mulVec_smul, hv2, smul_smul]
    congr 1; ring
  have hv2_2 : (curlA3Mat 0 0 k ^ 2) *ᵥ eVec2_5 = (-(k ^ 2 / 4)) • eVec2_5 := by
    rw [sq, ← Matrix.mulVec_mulVec, hv2, Matrix.mulVec_smul, hv1, smul_smul]
    congr 1; ring
  have hl : curlA3Mat 0 0 k *ᵥ eLong5 = 0 := by
    ext i; fin_cases i <;>
      simp [curlA3Mat, eLong5, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hcast_mv : ∀ v : Fin 5 → ℚ,
      ((curlA3Mat 0 0 k).map (Rat.cast : ℚ → ℂ)) *ᵥ (fun i => (v i : ℂ)) =
        fun i => ((curlA3Mat 0 0 k *ᵥ v) i : ℂ) := by
    intro v
    ext i
    simp [Matrix.mulVec, dotProduct]
  have hC1 : ((curlA3Mat 0 0 k).map (Rat.cast : ℚ → ℂ)) *ᵥ eTT_C Complex.I =
      ((-Complex.I) * (k : ℂ)) • eTT_C Complex.I := by
    unfold eTT_C
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hcast_mv, hcast_mv, hp, hc]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_neg]
    calc (k : ℂ) * (eCross5 i : ℂ) + Complex.I * (-(k : ℂ) * (ePlus5 i : ℂ))
        = (-Complex.I * (k : ℂ)) * (ePlus5 i : ℂ) +
            (-(Complex.I * Complex.I)) * ((k : ℂ) * (eCross5 i : ℂ)) := by
            rw [Complex.I_mul_I]; ring
      _ = (-Complex.I * (k : ℂ)) * ((ePlus5 i : ℂ) + Complex.I * (eCross5 i : ℂ)) := by ring
  have hC2 : ((curlA3Mat 0 0 k).map (Rat.cast : ℚ → ℂ)) *ᵥ eTT_C (-Complex.I) =
      (Complex.I * (k : ℂ)) • eTT_C (-Complex.I) := by
    unfold eTT_C
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hcast_mv, hcast_mv, hp, hc]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_neg]
    calc (k : ℂ) * (eCross5 i : ℂ) + (-Complex.I) * (-(k : ℂ) * (ePlus5 i : ℂ))
        = (Complex.I * (k : ℂ)) * (ePlus5 i : ℂ) +
            (-(Complex.I * Complex.I)) * ((k : ℂ) * (eCross5 i : ℂ)) := by
            rw [Complex.I_mul_I]; ring
      _ = (Complex.I * (k : ℂ)) * ((ePlus5 i : ℂ) + (-Complex.I) * (eCross5 i : ℂ)) := by ring
  exact ⟨hsym0, hlin, ⟨hp, hc, hp2, hc2⟩, ⟨hv1, hv2, hv1_2, hv2_2⟩, hl, hC1, hC2⟩

/-- **Headline Theorem 6 (`CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes`, `CRY-106`, `CRY-077`, Hostile Read AV, `shape, not a result`):**
1. **Discrete `FCC12` Maxwell Cochain Complex (`CRY-106`):**
   - `fccTriList` enumerates all `48` closed oriented triangles per site (`(0, 8, 11)` included),
     and `(0, 2, 4)` with `(11, 9, 7)` forms an exact oriented `FCC12` tetrahedron (`IsFccTet`).
   - Exact gradient skew-symmetry `IsSkew1Form (d0FCC φ)`, exact `curl (d0 φ) = 0` on every `IsFccTri`,
     exact gauge invariance `curl (A + d0 φ) = curl A`, exact tetrahedral Bianchi / Faraday
     `divTetFCC F = 0` for every skew `1`-form `F` (so `tetFaceFlux (B - curl E) = tetFaceFlux B`),
     and exact global discrete Gauss neutrality `∑ x : FCC12, divFCC E x = 0`.
2. **Hostile Read AV Non-Abelian `SU(3)` Bond Covariant-Gauss Identity:**
   - For ANY unitary link `U : Matrix n n ℂ` (`Uᴴ * U = 1`, `U * Uᴴ = 1`), the orthogonal matter
     bond rotation `(bondUpdateL θ U u v, bondUpdateR θ U u v)` preserves `cNormSq` identically,
     satisfies exact covariant density-matrix transfer `Δρ_u = -(U * Δρ_v * Uᴴ)` and
     `Δρ_v = -(Uᴴ * Δρ_u * U)`, and conserves `(T * ·).trace` color-charge Gauss laws at BOTH `u`
     and `v` for every generator `T`; instantiated explicitly on `n = Fin 3` (`SU(3)` fundamental)
     and `n = Fin 16` (`E_8` `copy1` link `U_su3_0 φ` with `L_su3 a`, `L_su3_casimir`, and `T_su2 b`).
3. **`curlA3Mat 0 0 k` Gravitational-Wave `2 + 2 + 1` `TT` Polarization Modes (`CRY-077`):**
   - Decomposes `Sym_0(ℚ^3)` into orthogonal-sector basis `ttBasis5`:
     `2` transverse-traceless (`TT`) `+`/`x` eigenmodes of `(curlA3Mat 0 0 k)^2` with eigenvalue `-k^2`
     (complex helicity `∓i*k` eigenstates `eTT_C (±i)`), `2` vector modes with eigenvalue `-k^2 / 4`,
     and `1` zero-mode longitudinal scalar (`curlA3Mat 0 0 k *ᵥ eLong5 = 0`), linked directly to
     `CurlA3_MinPoly_And_Delta9_Parity_SO13_Involution`. -/
theorem CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes :
    ((fccTriList.length = 48 ∧ (∀ t ∈ fccTriList, IsFccTri t.1 t.2.1 t.2.2) ∧
        (0, 8, 11) ∈ fccTriList ∧ IsFccTet 0 2 4 11 9 7) ∧
      (∀ {R : Type} [CommRing R] (φ : FCC12 → R), IsSkew1Form (d0FCC φ)) ∧
      (∀ {R : Type} [CommRing R] (φ : FCC12 → R) (x : FCC12) {e1 e2 e3 : Fin 12},
        IsFccTri e1 e2 e3 → curlTriFCC (d0FCC φ) x e1 e2 e3 = 0) ∧
      (∀ {R : Type} [CommRing R] (A : FCC12 → Fin 12 → R) (φ : FCC12 → R) (x : FCC12)
        {e1 e2 e3 : Fin 12}, IsFccTri e1 e2 e3 →
        curlTriFCC (fun u e => A u e + d0FCC φ u e) x e1 e2 e3 = curlTriFCC A x e1 e2 e3) ∧
      (∀ {R : Type} [CommRing R] (F : FCC12 → Fin 12 → R), IsSkew1Form F →
        ∀ (x : FCC12) {ea eb ec eba eca ecb : Fin 12}, IsFccTet ea eb ec eba eca ecb →
          divTetFCC F x ea eb ec eba eca ecb = 0) ∧
      (∀ {R : Type} [CommRing R] (B_face : FCC12 → Fin 12 × Fin 12 × Fin 12 → R)
        (E : FCC12 → Fin 12 → R), IsSkew1Form E →
        ∀ (x : FCC12),
          tetFaceFlux (fun u t => B_face u t - curlTriFCC E u t.1 t.2.1 t.2.2) x 0 2 4 11 9 7 =
            tetFaceFlux B_face x 0 2 4 11 9 7) ∧
      (∀ {R : Type} [CommRing R] (E : FCC12 → Fin 12 → R),
        IsSkew1Form E → ∑ x : FCC12, divFCC E x = 0)) ∧
    ((∀ {n : Type} [Fintype n] [DecidableEq n]
        (θ : ℝ) (U : Matrix n n ℂ), Uᴴ * U = 1 → U * Uᴴ = 1 →
        ∀ u v : n → ℂ,
          let nx := bondUpdateL θ U u v
          let ny := bondUpdateR θ U u v
          let dRhoU := outerC nx nx - outerC u u
          let dRhoV := outerC ny ny - outerC v v
          cNormSq nx + cNormSq ny = cNormSq u + cNormSq v ∧
          dRhoU = -(U * dRhoV * Uᴴ) ∧
          dRhoV = -(Uᴴ * dRhoU * U) ∧
          (∀ T : Matrix n n ℂ,
            (cInner nx (T *ᵥ nx) - cInner u (T *ᵥ u)) =
              -(cInner ny ((Uᴴ * T * U) *ᵥ ny) - cInner v ((Uᴴ * T * U) *ᵥ v)))) ∧
      (∀ (θ : ℝ) (U : Matrix (Fin 3) (Fin 3) ℂ), Uᴴ * U = 1 → U * Uᴴ = 1 →
        ∀ (u v : Fin 3 → ℂ) (T : Matrix (Fin 3) (Fin 3) ℂ),
          let nx := bondUpdateL θ U u v
          let ny := bondUpdateR θ U u v
          cInner nx (T *ᵥ nx) - cInner u (T *ᵥ u) =
            -(cInner ny ((Uᴴ * T * U) *ᵥ ny) - cInner v ((Uᴴ * T * U) *ᵥ v))) ∧
      (∀ (θ φ : ℝ) (u v : Fin 16 → ℂ),
        let U := U_su3_0 φ
        let nx := bondUpdateL θ U u v
        let ny := bondUpdateR θ U u v
        cNormSq nx + cNormSq ny = cNormSq u + cNormSq v ∧
        (outerC nx nx - outerC u u) = -(U * (outerC ny ny - outerC v v) * Uᴴ) ∧
        (∀ a : Fin 8, cInner nx (L_su3 a *ᵥ nx) - cInner u (L_su3 a *ᵥ u) =
          -(cInner ny ((Uᴴ * L_su3 a * U) *ᵥ ny) - cInner v ((Uᴴ * L_su3 a * U) *ᵥ v))) ∧
        (∀ b : Fin 3, (cInner nx (T_su2 b *ᵥ nx) - cInner u (T_su2 b *ᵥ u)) +
          (cInner ny (T_su2 b *ᵥ ny) - cInner v (T_su2 b *ᵥ v)) = 0))) ∧
    (∀ k : ℚ,
      (∀ i : Fin 5, (sym0Of (ttBasis5 i)).trace = 0 ∧ (sym0Of (ttBasis5 i))ᵀ = sym0Of (ttBasis5 i)) ∧
      LinearIndependent ℚ ttBasis5 ∧
      (curlA3Mat 0 0 k *ᵥ ePlus5 = k • eCross5 ∧
       curlA3Mat 0 0 k *ᵥ eCross5 = (-k) • ePlus5 ∧
       (curlA3Mat 0 0 k ^ 2) *ᵥ ePlus5 = (-(k ^ 2)) • ePlus5 ∧
       (curlA3Mat 0 0 k ^ 2) *ᵥ eCross5 = (-(k ^ 2)) • eCross5) ∧
      (curlA3Mat 0 0 k *ᵥ eVec1_5 = (k / 2) • eVec2_5 ∧
       curlA3Mat 0 0 k *ᵥ eVec2_5 = (-(k / 2)) • eVec1_5 ∧
       (curlA3Mat 0 0 k ^ 2) *ᵥ eVec1_5 = (-(k ^ 2 / 4)) • eVec1_5 ∧
       (curlA3Mat 0 0 k ^ 2) *ᵥ eVec2_5 = (-(k ^ 2 / 4)) • eVec2_5) ∧
      (curlA3Mat 0 0 k *ᵥ eLong5 = 0) ∧
      (let AC := (curlA3Mat 0 0 k).map (Rat.cast : ℚ → ℂ)
       AC *ᵥ eTT_C Complex.I = ((-Complex.I) * (k : ℂ)) • eTT_C Complex.I ∧
       AC *ᵥ eTT_C (-Complex.I) = (Complex.I * (k : ℂ)) • eTT_C (-Complex.I)) ∧
      (let A := curlA3Mat 0 0 k
       A * (A ^ 2 + (k ^ 2) • (1 : Matrix (Fin 5) (Fin 5) ℚ)) *
         (A ^ 2 + ((k ^ 2) / 4) • (1 : Matrix (Fin 5) (Fin 5) ℚ)) = 0)) := by
  rcases fccTriList_props with ⟨hlen, htri, h0811, _, htet⟩
  rcases E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras with ⟨_, _, _, _, _, _, _, _, hLT, _, _⟩
  refine ⟨⟨⟨hlen, htri, h0811, htet⟩, fun {_} _ φ => d0FCC_isSkew φ,
      fun {_} _ φ x {_ _ _} h => curlTriFCC_d0 φ x h,
      fun {_} _ A φ x {_ _ _} h => curlTriFCC_gauge_inv A φ x h,
      fun {_} _ F hs x {_ _ _ _ _ _} h => divTetFCC_bianchi F hs x h, ?_,
      fun {_} _ E hs => fcc_div_sum_zero E hs⟩,
    ⟨fun {_} _ _ θ U hUl hUr u v => bond_covariant_gauss θ U hUl hUr u v,
      fun θ U hUl hUr u v T => (bond_covariant_gauss θ U hUl hUr u v).2.2.2 T, ?_⟩, ?_⟩
  · intro R _ B_face E hs x
    have hsplit : tetFaceFlux (fun u t => B_face u t - curlTriFCC E u t.1 t.2.1 t.2.2) x 0 2 4 11 9 7 =
        tetFaceFlux B_face x 0 2 4 11 9 7 - divTetFCC E x 0 2 4 11 9 7 := by
      unfold tetFaceFlux divTetFCC
      ring
    rw [hsplit, divTetFCC_bianchi E hs x htet, sub_zero]
  · intro θ φ u v
    have hL := copy1_involution_unitaries φ
    have hUl : (U_su3_0 φ)ᴴ * U_su3_0 φ = 1 := hL.2.2.2
    have hUr : U_su3_0 φ * (U_su3_0 φ)ᴴ = 1 :=
      herm_right_unitary H_su3_0 hL.2.1 hL.2.2.1 φ
    have hbg := bond_covariant_gauss θ (U_su3_0 φ) hUl hUr u v
    refine ⟨hbg.1, hbg.2.1, fun a => hbg.2.2.2 (L_su3 a), fun b => ?_⟩
    have hcomm : U_su3_0 φ * T_su2 b = T_su2 b * U_su3_0 φ :=
      (copy1_poly_unitary_comm (L_su3 0) (T_su2 b) (hLT 0 b) φ).2
    have hconj : (U_su3_0 φ)ᴴ * T_su2 b * U_su3_0 φ = T_su2 b := by
      rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, hUl, Matrix.one_mul]
    have hT := hbg.2.2.2 (T_su2 b)
    rw [hconj] at hT
    linear_combination hT
  · intro k
    obtain ⟨hsym0, hlin, hTT, hVec, hLong, hC1, hC2⟩ := curlA3_TT_modes k
    have hmin := CurlA3_MinPoly_And_Delta9_Parity_SO13_Involution.2.1 0 0 k
    have hksq : (0 : ℚ) ^ 2 + 0 ^ 2 + k ^ 2 = k ^ 2 := by ring
    rw [hksq] at hmin
    exact ⟨hsym0, hlin, hTT, hVec, hLong, ⟨hC1, hC2⟩, hmin⟩


/-! ## Local Lattice Shift Helpers for Dynamical Maxwell Leapfrog -/

private lemma fccOpp12_invol4 (e : Fin 12) : fccOpp12 (fccOpp12 e) = e := by
  fin_cases e <;> rfl

private lemma fccShiftVec_neg_opp4 (e : Fin 12) :
    fccShiftVec (fccOpp12 e) = -fccShiftVec e := by
  ext i; fin_cases e <;> fin_cases i <;> decide


private lemma fcc_sum_addRight {R : Type*} [AddCommMonoid R] (s : FCC12) (f : FCC12 → R) :
    (∑ x : FCC12, f (x + s)) = ∑ x : FCC12, f x :=
  Fintype.sum_equiv (Equiv.addRight s) (fun x => f (x + s)) f (fun _ => rfl)


/-! ## §5 `fccTriList` Completeness (Read AY §3B) and Full Dynamical Discrete Maxwell Leapfrog on `FCC12` (`CRY-106` / `MAT-024`) -/

private def fccShiftZ3_4 : Fin 12 → ℤ × ℤ × ℤ
  | 0 => (1, 1, 0)    | 1 => (1, -1, 0)   | 2 => (1, 0, 1)    | 3 => (1, 0, -1)
  | 4 => (0, 1, 1)    | 5 => (0, 1, -1)   | 6 => (-1, -1, 0)  | 7 => (-1, 1, 0)
  | 8 => (-1, 0, -1)  | 9 => (-1, 0, 1)   | 10 => (0, -1, -1) | 11 => (0, -1, 1)

private def isFccTriBool (e1 e2 e3 : Fin 12) : Bool :=
  let p1 := fccShiftZ3_4 e1
  let p2 := fccShiftZ3_4 e2
  let p3 := fccShiftZ3_4 e3
  p1.1 + p2.1 + p3.1 == 0 && p1.2.1 + p2.2.1 + p3.2.1 == 0 && p1.2.2 + p2.2.2 + p3.2.2 == 0

private lemma fccShiftZ3_4_props (e : Fin 12) :
    fccShifts12 e 0 = ((fccShiftZ3_4 e).1 : ZMod 12) ∧
    fccShifts12 e 1 = ((fccShiftZ3_4 e).2.1 : ZMod 12) ∧
    fccShifts12 e 2 = ((fccShiftZ3_4 e).2.2 : ZMod 12) ∧
    -1 ≤ (fccShiftZ3_4 e).1 ∧ (fccShiftZ3_4 e).1 ≤ 1 ∧
    -1 ≤ (fccShiftZ3_4 e).2.1 ∧ (fccShiftZ3_4 e).2.1 ≤ 1 ∧
    -1 ≤ (fccShiftZ3_4 e).2.2 ∧ (fccShiftZ3_4 e).2.2 ≤ 1 := by
  fin_cases e <;> decide

private lemma isFccTri_iff_bool (e1 e2 e3 : Fin 12) :
    IsFccTri e1 e2 e3 ↔ isFccTriBool e1 e2 e3 = true := by
  have h1 := fccShiftZ3_4_props e1
  have h2 := fccShiftZ3_4_props e2
  have h3 := fccShiftZ3_4_props e3
  constructor
  · intro htri
    have hz : fccShifts12 e1 + fccShifts12 e2 + fccShifts12 e3 = 0 := congrArg Subtype.val htri
    have hx0 := congrFun hz 0
    have hy0 := congrFun hz 1
    have hz0 := congrFun hz 2
    simp only [Pi.add_apply, Pi.zero_apply] at hx0 hy0 hz0
    have hcx : (((fccShiftZ3_4 e1).1 + (fccShiftZ3_4 e2).1 + (fccShiftZ3_4 e3).1 : ℤ) : ZMod 12) = 0 := by
      push_cast; rw [← h1.1, ← h2.1, ← h3.1, hx0]
    have hcy : (((fccShiftZ3_4 e1).2.1 + (fccShiftZ3_4 e2).2.1 + (fccShiftZ3_4 e3).2.1 : ℤ) : ZMod 12) = 0 := by
      push_cast; rw [← h1.2.1, ← h2.2.1, ← h3.2.1, hy0]
    have hcz : (((fccShiftZ3_4 e1).2.2 + (fccShiftZ3_4 e2).2.2 + (fccShiftZ3_4 e3).2.2 : ℤ) : ZMod 12) = 0 := by
      push_cast; rw [← h1.2.2.1, ← h2.2.2.1, ← h3.2.2.1, hz0]
    obtain ⟨kx, hkx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp hcx
    obtain ⟨ky, hky⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp hcy
    obtain ⟨kz, hkz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp hcz
    have sx : (fccShiftZ3_4 e1).1 + (fccShiftZ3_4 e2).1 + (fccShiftZ3_4 e3).1 = 0 := by omega
    have sy : (fccShiftZ3_4 e1).2.1 + (fccShiftZ3_4 e2).2.1 + (fccShiftZ3_4 e3).2.1 = 0 := by omega
    have sz : (fccShiftZ3_4 e1).2.2 + (fccShiftZ3_4 e2).2.2 + (fccShiftZ3_4 e3).2.2 = 0 := by omega
    simp [isFccTriBool, sx, sy, sz]
  · intro hb
    simp only [isFccTriBool, Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb with ⟨⟨sx, sy⟩, sz⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · change fccShifts12 e1 0 + fccShifts12 e2 0 + fccShifts12 e3 0 = 0
      rw [h1.1, h2.1, h3.1, ← Int.cast_add, ← Int.cast_add, sx, Int.cast_zero]
    · change fccShifts12 e1 1 + fccShifts12 e2 1 + fccShifts12 e3 1 = 0
      rw [h1.2.1, h2.2.1, h3.2.1, ← Int.cast_add, ← Int.cast_add, sy, Int.cast_zero]
    · change fccShifts12 e1 2 + fccShifts12 e2 2 + fccShifts12 e3 2 = 0
      rw [h1.2.2.1, h2.2.2.1, h3.2.2.1, ← Int.cast_add, ← Int.cast_add, sz, Int.cast_zero]

private lemma fccTriList_nodup_and_complete :
    fccTriList.Nodup ∧ (∀ e1 e2 e3 : Fin 12, IsFccTri e1 e2 e3 ↔ (e1, e2, e3) ∈ fccTriList) := by
  have hnd : fccTriList.Nodup := by decide
  have hall : ((List.finRange 12).all fun e1 => (List.finRange 12).all fun e2 =>
      (List.finRange 12).all fun e3 => !(isFccTriBool e1 e2 e3) || fccTriList.contains (e1, e2, e3)) = true := by
    decide
  have hMax := CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes.1.1
  refine ⟨hnd, fun e1 e2 e3 => ⟨fun htri => ?_, fun hmem => hMax.2.1 (e1, e2, e3) hmem⟩⟩
  have hb := (isFccTri_iff_bool e1 e2 e3).mp htri
  have h1 := List.all_eq_true.mp hall e1 (List.mem_finRange e1)
  have h2 := List.all_eq_true.mp h1 e2 (List.mem_finRange e2)
  have h3 := List.all_eq_true.mp h2 e3 (List.mem_finRange e3)
  simp only [hb, Bool.not_true, Bool.false_or] at h3
  exact List.contains_iff_mem.mp h3

/-- Real inner product on `FCC12` edge `1`-cochains. -/
def edgeInner (E1 E2 : FCC12 → Fin 12 → ℝ) : ℝ :=
  ∑ x : FCC12, ∑ e : Fin 12, E1 x e * E2 x e

/-- Real inner product on `FCC12` triangle `2`-cochains summed over all `48` triangles in `fccTriList`. -/
def triInner (B1 B2 : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ) : ℝ :=
  ∑ x : FCC12, (fccTriList.map fun t => B1 x t * B2 x t).sum

/-- Triangle curl `curlTri2 E x (e1, e2, e3) = curlTriFCC E x e1 e2 e3` on `FCC12`. -/
def curlTri2 (E : FCC12 → Fin 12 → ℝ) (x : FCC12) (t : Fin 12 × Fin 12 × Fin 12) : ℝ :=
  curlTriFCC E x t.1 t.2.1 t.2.2

/-- Raw un-skew-symmetrized formal adjoint of `curlTri2` over `fccTriList`. -/
def curlStarRaw (B : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ) (x : FCC12) (e : Fin 12) : ℝ :=
  (fccTriList.map fun t =>
    (if t.1 = e then B x t else 0) +
    (if t.2.1 = e then B (x + fccShiftVec (fccOpp12 t.1)) t else 0) +
    (if t.2.2 = e then B (x + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t else 0)).sum

/-- Skew-symmetrized discrete adjoint curl `curlStarFCC B` on `FCC12` (automatically `IsSkew1Form`). -/
noncomputable def curlStarFCC (B : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ) (x : FCC12) (e : Fin 12) : ℝ :=
  (1 / 2 : ℝ) * (curlStarRaw B x e - curlStarRaw B (x + fccShiftVec e) (fccOpp12 e))

/-- One symplectic Yee/leapfrog step of discrete Faraday + Ampere-Maxwell equations on `FCC12`. -/
noncomputable def maxwellStep (dt : ℝ) (J_t : FCC12 → Fin 12 → ℝ)
    (EB : (FCC12 → Fin 12 → ℝ) × (FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ)) :
    (FCC12 → Fin 12 → ℝ) × (FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ) :=
  let B' := fun x t => EB.2 x t - dt * curlTri2 EB.1 x t
  let E' := fun x e => EB.1 x e + dt * curlStarFCC B' x e - dt * J_t x e
  (E', B')

/-- Discrete Maxwell trajectory `(E_t, B_t)` over `t : ℕ` on `FCC12`. -/
noncomputable def maxwellTraj (dt : ℝ) (E0 : FCC12 → Fin 12 → ℝ)
    (B0 : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ) (J : ℕ → FCC12 → Fin 12 → ℝ) :
    ℕ → (FCC12 → Fin 12 → ℝ) × (FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ)
  | 0 => (E0, B0)
  | t + 1 => maxwellStep dt (J t) (maxwellTraj dt E0 B0 J t)

/-- Symplectic discrete shadow electromagnetic energy conserved identically by vacuum leapfrog. -/
noncomputable def emShadowEnergy (dt : ℝ) (E : FCC12 → Fin 12 → ℝ)
    (B : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * edgeInner E E + (1 / 2 : ℝ) * triInner B B -
    (dt / 2 : ℝ) * triInner B (curlTri2 E)

/-- Explicit nontrivial skew `1`-cochain witness `E_test` on `FCC12` (`E_test 0 0 = 1`, `E_test s_0 6 = -1`). -/
def E_test_FCC : FCC12 → Fin 12 → ℝ :=
  fun x e => if x = 0 ∧ e = 0 then 1 else if x = fccShiftVec 0 ∧ e = 6 then -1 else 0

private lemma list_sum_map_mul_left {α : Type*} (c : ℝ) (l : List α) (f : α → ℝ) :
    c * (l.map f).sum = (l.map fun a => c * f a).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

private lemma list_sum_map_sum_fintype {α β : Type*} [Fintype β] (l : List α) (f : β → α → ℝ) :
    (∑ b : β, (l.map fun a => f b a).sum) = (l.map fun a => ∑ b : β, f b a).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private lemma curlStarFCC_isSkew (B : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ) :
    IsSkew1Form (curlStarFCC B) := by
  intro x e
  unfold curlStarFCC
  rw [add_assoc, fccShiftVec_neg_opp4, add_neg_cancel, add_zero, fccOpp12_invol4]
  ring

private lemma edgeInner_symm (E1 E2 : FCC12 → Fin 12 → ℝ) : edgeInner E1 E2 = edgeInner E2 E1 := by
  unfold edgeInner
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma triInner_symm (B1 B2 : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ) :
    triInner B1 B2 = triInner B2 B1 := by
  unfold triInner
  refine Finset.sum_congr rfl fun x _ => congrArg List.sum (List.map_congr_left fun t _ => mul_comm _ _)

private lemma edgeInner_curlStarRaw_eq (E : FCC12 → Fin 12 → ℝ)
    (B : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ) :
    edgeInner E (curlStarRaw B) = triInner (curlTri2 E) B := by
  unfold edgeInner curlStarRaw triInner curlTri2 curlTriFCC
  simp_rw [list_sum_map_mul_left, list_sum_map_sum_fintype]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  have hsplit : (∑ x : FCC12, ∑ e : Fin 12, E x e *
      ((if t.1 = e then B x t else 0) +
       (if t.2.1 = e then B (x + fccShiftVec (fccOpp12 t.1)) t else 0) +
       (if t.2.2 = e then B (x + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t else 0))) =
      (∑ x : FCC12, E x t.1 * B x t) +
      (∑ x : FCC12, E x t.2.1 * B (x + fccShiftVec (fccOpp12 t.1)) t) +
      (∑ x : FCC12, E x t.2.2 * B (x + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t) := by
    have hinner : ∀ x : FCC12, (∑ e : Fin 12, E x e *
        ((if t.1 = e then B x t else 0) +
         (if t.2.1 = e then B (x + fccShiftVec (fccOpp12 t.1)) t else 0) +
         (if t.2.2 = e then B (x + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t else 0))) =
        E x t.1 * B x t + E x t.2.1 * B (x + fccShiftVec (fccOpp12 t.1)) t +
          E x t.2.2 * B (x + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t := by
      intro x
      simp only [mul_add, Finset.sum_add_distrib]
      have s1 : (∑ e : Fin 12, E x e * (if t.1 = e then B x t else 0)) = E x t.1 * B x t := by
        rw [Finset.sum_eq_single t.1]
        · simp
        · intro e _ he; simp [he.symm]
        · intro h; exact absurd (Finset.mem_univ t.1) h
      have s2 : (∑ e : Fin 12, E x e * (if t.2.1 = e then B (x + fccShiftVec (fccOpp12 t.1)) t else 0)) =
          E x t.2.1 * B (x + fccShiftVec (fccOpp12 t.1)) t := by
        rw [Finset.sum_eq_single t.2.1]
        · simp
        · intro e _ he; simp [he.symm]
        · intro h; exact absurd (Finset.mem_univ t.2.1) h
      have s3 : (∑ e : Fin 12, E x e *
            (if t.2.2 = e then B (x + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t else 0)) =
          E x t.2.2 * B (x + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t := by
        rw [Finset.sum_eq_single t.2.2]
        · simp
        · intro e _ he; simp [he.symm]
        · intro h; exact absurd (Finset.mem_univ t.2.2) h
      rw [s1, s2, s3]
    simp_rw [hinner, Finset.sum_add_distrib]
  rw [hsplit]
  have hsh2 : (∑ x : FCC12, E x t.2.1 * B (x + fccShiftVec (fccOpp12 t.1)) t) =
      ∑ x : FCC12, E (x + fccShiftVec t.1) t.2.1 * B x t := by
    rw [← fcc_sum_addRight (fccShiftVec t.1) (fun y => E y t.2.1 * B (y + fccShiftVec (fccOpp12 t.1)) t)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_assoc, fccShiftVec_neg_opp4, add_neg_cancel, add_zero]
  have hsh3 : (∑ x : FCC12, E x t.2.2 * B (x + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t) =
      ∑ x : FCC12, E (x + fccShiftVec t.1 + fccShiftVec t.2.1) t.2.2 * B x t := by
    rw [← fcc_sum_addRight (fccShiftVec t.1 + fccShiftVec t.2.1)
      (fun y => E y t.2.2 * B (y + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hback : x + (fccShiftVec t.1 + fccShiftVec t.2.1) + fccShiftVec (fccOpp12 t.1) +
        fccShiftVec (fccOpp12 t.2.1) = x := by
      rw [fccShiftVec_neg_opp4, fccShiftVec_neg_opp4]
      abel
    have hf : x + (fccShiftVec t.1 + fccShiftVec t.2.1) = x + fccShiftVec t.1 + fccShiftVec t.2.1 := by abel
    rw [hback, hf]
  rw [hsh2, hsh3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma edgeInner_curlStar_adjoint (E : FCC12 → Fin 12 → ℝ) (hskew : IsSkew1Form E)
    (B : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ) :
    edgeInner E (curlStarFCC B) = triInner (curlTri2 E) B := by
  have hswap_neg : (∑ x : FCC12, ∑ e : Fin 12, E x e * curlStarRaw B (x + fccShiftVec e) (fccOpp12 e)) =
      -edgeInner E (curlStarRaw B) := by
    rw [Finset.sum_comm]
    let eOpp : Fin 12 ≃ Fin 12 := ⟨fccOpp12, fccOpp12, fccOpp12_invol4, fccOpp12_invol4⟩
    rw [← Equiv.sum_comp eOpp (fun e => ∑ x : FCC12, E x e * curlStarRaw B (x + fccShiftVec e) (fccOpp12 e))]
    have hterm : ∀ e : Fin 12,
        (∑ x : FCC12, E x (fccOpp12 e) * curlStarRaw B (x + fccShiftVec (fccOpp12 e)) (fccOpp12 (fccOpp12 e))) =
          -(∑ x : FCC12, E x e * curlStarRaw B x e) := by
      intro e
      rw [← fcc_sum_addRight (fccShiftVec e)
        (fun y => E y (fccOpp12 e) * curlStarRaw B (y + fccShiftVec (fccOpp12 e)) (fccOpp12 (fccOpp12 e)))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hskew x e, fccOpp12_invol4, add_assoc, fccShiftVec_neg_opp4, add_neg_cancel, add_zero]
      ring
    have hmap : ∀ e : Fin 12, eOpp e = fccOpp12 e := fun _ => rfl
    simp_rw [hmap, hterm]
    rw [Finset.sum_neg_distrib, Finset.sum_comm]
    rfl
  have heq : edgeInner E (curlStarFCC B) = edgeInner E (curlStarRaw B) := by
    unfold edgeInner curlStarFCC
    simp_rw [show ∀ (x : FCC12) (e : Fin 12),
        E x e * ((1 / 2 : ℝ) * (curlStarRaw B x e - curlStarRaw B (x + fccShiftVec e) (fccOpp12 e))) =
        (1 / 2 : ℝ) * (E x e * curlStarRaw B x e -
          E x e * curlStarRaw B (x + fccShiftVec e) (fccOpp12 e)) from fun _ _ => by ring]
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hL : (∑ x : FCC12, ∑ e : Fin 12, E x e * curlStarRaw B x e) = edgeInner E (curlStarRaw B) := rfl
    rw [hL, hswap_neg]
    ring
  rw [heq, edgeInner_curlStarRaw_eq]

private lemma edgeInner_d0_eq_div (φ : FCC12 → ℝ) (F : FCC12 → Fin 12 → ℝ) (hskew : IsSkew1Form F) :
    edgeInner (d0FCC φ) F = -2 * ∑ x : FCC12, φ x * divFCC F x := by
  unfold edgeInner d0FCC divFCC
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hfirst : (∑ x : FCC12, ∑ e : Fin 12, φ (x + fccShiftVec e) * F x e) =
      -∑ x : FCC12, ∑ e : Fin 12, φ x * F x e := by
    rw [Finset.sum_comm]
    let eOpp : Fin 12 ≃ Fin 12 := ⟨fccOpp12, fccOpp12, fccOpp12_invol4, fccOpp12_invol4⟩
    rw [← Equiv.sum_comp eOpp (fun e => ∑ x : FCC12, φ (x + fccShiftVec e) * F x e)]
    have hterm : ∀ e : Fin 12,
        (∑ x : FCC12, φ (x + fccShiftVec (fccOpp12 e)) * F x (fccOpp12 e)) =
          -(∑ x : FCC12, φ x * F x e) := by
      intro e
      rw [← fcc_sum_addRight (fccShiftVec e) (fun y => φ (y + fccShiftVec (fccOpp12 e)) * F y (fccOpp12 e))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [add_assoc, fccShiftVec_neg_opp4, add_neg_cancel, add_zero, hskew x e]
      ring
    have hmap : ∀ e : Fin 12, eOpp e = fccOpp12 e := fun _ => rfl
    simp_rw [hmap, hterm]
    rw [Finset.sum_neg_distrib, Finset.sum_comm]
  have hmul : (∑ x : FCC12, φ x * ∑ e : Fin 12, F x e) =
      ∑ x : FCC12, ∑ e : Fin 12, φ x * F x e :=
    Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  rw [hfirst, hmul]
  ring

private lemma divFCC_curlStarFCC (B : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ) (x₀ : FCC12) :
    divFCC (curlStarFCC B) x₀ = 0 := by
  let φ : FCC12 → ℝ := Pi.single x₀ 1
  have h1 := edgeInner_d0_eq_div φ (curlStarFCC B) (curlStarFCC_isSkew B)
  have h2 := edgeInner_curlStar_adjoint (d0FCC φ)
    (CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes.1.2.1 φ) B
  have hzero : triInner (curlTri2 (d0FCC φ)) B = 0 := by
    unfold triInner curlTri2
    refine Finset.sum_eq_zero fun x _ => ?_
    have htri : ∀ t ∈ fccTriList, curlTriFCC (d0FCC φ) x t.1 t.2.1 t.2.2 * B x t = 0 := fun t ht => by
      have hct := CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes.1.2.2.1 φ x
        (CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes.1.1.2.1 t ht)
      rw [hct, zero_mul]
    have hlist : ∀ l : List (Fin 12 × Fin 12 × Fin 12),
        (∀ t ∈ l, curlTriFCC (d0FCC φ) x t.1 t.2.1 t.2.2 * B x t = 0) →
        (l.map fun t => curlTriFCC (d0FCC φ) x t.1 t.2.1 t.2.2 * B x t).sum = 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons t ts ih =>
          intro ht
          simp only [List.map_cons, List.sum_cons]
          rw [ht t List.mem_cons_self, zero_add]
          exact ih fun t' ht' => ht t' (List.mem_cons_of_mem t ht')
    exact hlist fccTriList htri
  have hsum : (∑ x : FCC12, φ x * divFCC (curlStarFCC B) x) = divFCC (curlStarFCC B) x₀ := by
    rw [Finset.sum_eq_single x₀]
    · simp [φ, Pi.single_eq_same]
    · intro x _ hx; simp [φ, Pi.single_eq_of_ne hx]
    · intro hx; exact absurd (Finset.mem_univ x₀) hx
  rw [hsum, h2, hzero] at h1
  linarith

private lemma curlStarFCC_linear (B1 B2 : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ) (c : ℝ) :
    (∀ x e, curlStarFCC (fun u t => B1 u t - B2 u t) x e = curlStarFCC B1 x e - curlStarFCC B2 x e) ∧
    (∀ x e, curlStarFCC (fun u t => c * B1 u t) x e = c * curlStarFCC B1 x e) := by
  have hraw_sub : ∀ x e, curlStarRaw (fun u t => B1 u t - B2 u t) x e =
      curlStarRaw B1 x e - curlStarRaw B2 x e := by
    intro x e
    unfold curlStarRaw
    have hf : ∀ t : Fin 12 × Fin 12 × Fin 12,
        ((if t.1 = e then B1 x t - B2 x t else 0) +
         (if t.2.1 = e then B1 (x + fccShiftVec (fccOpp12 t.1)) t - B2 (x + fccShiftVec (fccOpp12 t.1)) t else 0) +
         (if t.2.2 = e then B1 (x + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t -
            B2 (x + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t else 0)) =
        ((if t.1 = e then B1 x t else 0) +
         (if t.2.1 = e then B1 (x + fccShiftVec (fccOpp12 t.1)) t else 0) +
         (if t.2.2 = e then B1 (x + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t else 0)) +
        (-((if t.1 = e then B2 x t else 0) +
         (if t.2.1 = e then B2 (x + fccShiftVec (fccOpp12 t.1)) t else 0) +
         (if t.2.2 = e then B2 (x + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t else 0))) := by
      intro t; split_ifs <;> ring
    rw [List.map_congr_left (fun t _ => hf t), list_sum_map_add]
    have hneg2 : (fccTriList.map fun t => -((if t.1 = e then B2 x t else 0) +
        (if t.2.1 = e then B2 (x + fccShiftVec (fccOpp12 t.1)) t else 0) +
        (if t.2.2 = e then B2 (x + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t else 0))).sum =
        -(fccTriList.map fun t => (if t.1 = e then B2 x t else 0) +
        (if t.2.1 = e then B2 (x + fccShiftVec (fccOpp12 t.1)) t else 0) +
        (if t.2.2 = e then B2 (x + fccShiftVec (fccOpp12 t.1) + fccShiftVec (fccOpp12 t.2.1)) t else 0)).sum := by
      rw [← neg_one_mul, list_sum_map_mul_left]
      congr 1; apply List.map_congr_left; intro t _; ring
    rw [hneg2]
    ring
  have hraw_mul : ∀ x e, curlStarRaw (fun u t => c * B1 u t) x e = c * curlStarRaw B1 x e := by
    intro x e
    unfold curlStarRaw
    rw [list_sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro t _
    split_ifs <;> ring
  refine ⟨fun x e => ?_, fun x e => ?_⟩
  · unfold curlStarFCC; rw [hraw_sub, hraw_sub]; ring
  · unfold curlStarFCC; rw [hraw_mul, hraw_mul]; ring

private lemma edgeInner_bilin (E1 E2 E3 : FCC12 → Fin 12 → ℝ) (c : ℝ) :
    edgeInner (fun x e => E1 x e + c * E2 x e) E3 =
      edgeInner E1 E3 + c * edgeInner E2 E3 := by
  unfold edgeInner
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma triInner_bilin (B1 B2 B3 : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ) (c : ℝ) :
    triInner (fun x t => B1 x t + c * B2 x t) B3 =
      triInner B1 B3 + c * triInner B2 B3 := by
  unfold triInner
  have hf : ∀ x : FCC12,
      (fccTriList.map fun t => (B1 x t + c * B2 x t) * B3 x t).sum =
        (fccTriList.map fun t => B1 x t * B3 x t).sum +
        c * (fccTriList.map fun t => B2 x t * B3 x t).sum := by
    intro x
    rw [list_sum_map_mul_left, ← list_sum_map_add]
    congr 1; apply List.map_congr_left; intro t _; ring
  simp_rw [hf, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma vacuum_shadow_energy_step (dt : ℝ) (E : FCC12 → Fin 12 → ℝ)
    (hskew : IsSkew1Form E) (B : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ) :
    let EB' := maxwellStep dt 0 (E, B)
    emShadowEnergy dt EB'.1 EB'.2 = emShadowEnergy dt E B := by
  intro EB'
  set B' : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ := EB'.2
  set E' : FCC12 → Fin 12 → ℝ := EB'.1
  have hB' : B' = fun x t => B x t - dt * curlTri2 E x t := rfl
  have hE' : E' = fun x e => E x e + dt * curlStarFCC B' x e := by
    ext x e; dsimp only [E', B', EB', maxwellStep]; simp [Pi.zero_apply]
  have hskew' : IsSkew1Form E' := by
    intro x e
    rw [hE']
    simp only [hskew x e, curlStarFCC_isSkew B' x e]
    ring
  have hadj1 : triInner B' (curlTri2 E') = edgeInner E' (curlStarFCC B') := by
    rw [triInner_symm, ← edgeInner_curlStar_adjoint E' hskew' B']
  have hadj0 : edgeInner (curlStarFCC B') E = triInner B' (curlTri2 E) := by
    rw [edgeInner_symm, edgeInner_curlStar_adjoint E hskew B', triInner_symm]
  have hE_part : (1 / 2 : ℝ) * edgeInner E' E' - (dt / 2 : ℝ) * triInner B' (curlTri2 E') =
      (1 / 2 : ℝ) * edgeInner E E + (dt / 2 : ℝ) * triInner B' (curlTri2 E) := by
    rw [hadj1]
    rw [show (1 / 2 : ℝ) * edgeInner E' E' - (dt / 2 : ℝ) * edgeInner E' (curlStarFCC B') =
        (1 / 2 : ℝ) * edgeInner (fun x e => E' x e + (-dt) * curlStarFCC B' x e) E' by
      rw [edgeInner_bilin E' (curlStarFCC B') E' (-dt), edgeInner_symm (curlStarFCC B') E']; ring]
    have heqE : (fun x e => E' x e + (-dt) * curlStarFCC B' x e) = E := by
      ext x e; rw [hE']; ring
    rw [heqE, edgeInner_symm E E', hE', edgeInner_bilin E (curlStarFCC B') E dt, hadj0]
    ring
  have hB_part : (1 / 2 : ℝ) * triInner B' B' + (dt / 2 : ℝ) * triInner B' (curlTri2 E) =
      (1 / 2 : ℝ) * triInner B B - (dt / 2 : ℝ) * triInner B (curlTri2 E) := by
    have heqB : (fun x t => B' x t + dt * curlTri2 E x t) = B := by
      ext x t; rw [hB']; ring
    have hstep1 : (1 / 2 : ℝ) * triInner B' B' + (dt / 2 : ℝ) * triInner B' (curlTri2 E) =
        (1 / 2 : ℝ) * triInner B B' := by
      rw [← heqB, triInner_bilin B' (curlTri2 E) B' dt, triInner_symm (curlTri2 E) B']
      ring
    rw [hstep1, triInner_symm B B', hB']
    rw [show (fun x t => B x t - dt * curlTri2 E x t) = fun x t => B x t + (-dt) * curlTri2 E x t by
        ext x t; ring,
      triInner_bilin B (curlTri2 E) B (-dt), triInner_symm (curlTri2 E) B]
    ring
  unfold emShadowEnergy
  change (1 / 2 : ℝ) * edgeInner E' E' + (1 / 2 : ℝ) * triInner B' B' -
      (dt / 2 : ℝ) * triInner B' (curlTri2 E') =
    (1 / 2 : ℝ) * edgeInner E E + (1 / 2 : ℝ) * triInner B B -
      (dt / 2 : ℝ) * triInner B (curlTri2 E)
  linarith [hE_part, hB_part]

private lemma E_test_FCC_props :
    IsSkew1Form E_test_FCC ∧
    curlTri2 E_test_FCC 0 (0, 8, 11) = 1 ∧
    1 ≤ edgeInner E_test_FCC (curlStarFCC (curlTri2 E_test_FCC)) ∧
    curlStarFCC (curlTri2 E_test_FCC) ≠ 0 := by
  have hs0 : fccShiftVec 0 ≠ 0 := by
    intro h; exact absurd (congrArg Subtype.val h) (by decide)
  have hback : fccShiftVec 0 + fccShiftVec 6 = 0 := by
    apply Subtype.ext; funext i; fin_cases i <;> decide
  have hopp0 : ∀ e : Fin 12, fccOpp12 e = 0 → e = 6 := by decide
  have hopp6 : ∀ e : Fin 12, fccOpp12 e = 6 → e = 0 := by decide
  have hskew : IsSkew1Form E_test_FCC := by
    intro x e
    unfold E_test_FCC
    by_cases hx0 : x = 0 <;> by_cases he0 : e = 0
    · subst hx0; subst he0
      have hopp : fccOpp12 0 = 6 := rfl
      rw [hopp, zero_add]
      simp [hs0.symm]
    · have hne1 : ¬ (x + fccShiftVec e = 0 ∧ fccOpp12 e = 0) := by
        rintro ⟨hx, he⟩
        have he6 : e = 6 := hopp0 e he
        subst he6; subst hx0
        have h6 : fccShiftVec 6 ≠ 0 := by
          intro h; exact absurd (congrArg Subtype.val h) (by decide)
        rw [zero_add] at hx; exact h6 hx
      have hne2 : ¬ (x + fccShiftVec e = fccShiftVec 0 ∧ fccOpp12 e = 6) := by
        rintro ⟨_, he⟩
        exact he0 (hopp6 e he)
      rw [if_neg hne1, if_neg hne2]
      simp [hx0, he0, hs0.symm]
    · subst he0
      by_cases hx1 : x = fccShiftVec 0
      · have hne1 : ¬ (x + fccShiftVec 0 = 0 ∧ fccOpp12 0 = 0) := by
          rintro ⟨_, he⟩; exact absurd he (by decide)
        have hne2 : ¬ (x + fccShiftVec 0 = fccShiftVec 0 ∧ fccOpp12 0 = 6) := by
          rintro ⟨hx, _⟩
          rw [hx1] at hx
          have h0 : fccShiftVec 0 = 0 := add_left_cancel (a := fccShiftVec 0) (by simpa using hx)
          exact hs0 h0
        rw [if_neg hne1, if_neg hne2]
        simp [hx0, hx1, hs0]
      · have hne1 : ¬ (x + fccShiftVec 0 = 0 ∧ fccOpp12 0 = 0) := by
          rintro ⟨_, he⟩; exact absurd he (by decide)
        have hne2 : ¬ (x + fccShiftVec 0 = fccShiftVec 0 ∧ fccOpp12 0 = 6) := by
          rintro ⟨hx, _⟩
          have : x = 0 := by
            calc x = x + fccShiftVec 0 - fccShiftVec 0 := (add_sub_cancel_right _ _).symm
              _ = 0 := by rw [hx, sub_self]
          exact hx0 this
        rw [if_neg hne1, if_neg hne2]
        simp [hx0, hx1]
    · by_cases hx1 : x = fccShiftVec 0 <;> by_cases he6 : e = 6
      · subst hx1; subst he6
        have hopp : fccOpp12 6 = 0 := rfl
        simp [hopp, hback]
      · have hne1 : ¬ (x + fccShiftVec e = 0 ∧ fccOpp12 e = 0) := by
          rintro ⟨_, he⟩; exact he6 (hopp0 e he)
        have hne2 : ¬ (x + fccShiftVec e = fccShiftVec 0 ∧ fccOpp12 e = 6) := by
          rintro ⟨_, he⟩; exact he0 (hopp6 e he)
        rw [if_neg hne1, if_neg hne2]
        simp [hx0, hx1, he6, hs0]
      · subst he6
        have hne1 : ¬ (x + fccShiftVec 6 = 0 ∧ fccOpp12 6 = 0) := by
          rintro ⟨hx, _⟩
          have hx' : x = fccShiftVec 0 := by
            calc x = x + (fccShiftVec 6 + fccShiftVec 0) := by rw [add_comm (fccShiftVec 6), hback, add_zero]
              _ = (x + fccShiftVec 6) + fccShiftVec 0 := (add_assoc _ _ _).symm
              _ = fccShiftVec 0 := by rw [hx, zero_add]
          exact hx1 hx'
        have hne2 : ¬ (x + fccShiftVec 6 = fccShiftVec 0 ∧ fccOpp12 6 = 6) := by
          rintro ⟨_, he⟩; exact absurd he (by decide)
        rw [if_neg hne1, if_neg hne2]
        simp [hx0, hx1]
      · have hne1 : ¬ (x + fccShiftVec e = 0 ∧ fccOpp12 e = 0) := by
          rintro ⟨_, he⟩; exact he6 (hopp0 e he)
        have hne2 : ¬ (x + fccShiftVec e = fccShiftVec 0 ∧ fccOpp12 e = 6) := by
          rintro ⟨_, he⟩; exact he0 (hopp6 e he)
        rw [if_neg hne1, if_neg hne2]
        simp [hx0, hx1]
  have hcurl : curlTri2 E_test_FCC 0 (0, 8, 11) = 1 := by
    unfold curlTri2 curlTriFCC E_test_FCC
    have h8 : (8 : Fin 12) ≠ 0 ∧ (8 : Fin 12) ≠ 6 := by decide
    have h11 : (11 : Fin 12) ≠ 0 ∧ (11 : Fin 12) ≠ 6 := by decide
    simp [h8, h11]
  have hinner : 1 ≤ edgeInner E_test_FCC (curlStarFCC (curlTri2 E_test_FCC)) := by
    rw [edgeInner_curlStar_adjoint E_test_FCC hskew (curlTri2 E_test_FCC)]
    unfold triInner
    have hge : (fccTriList.map fun t => curlTri2 E_test_FCC 0 t * curlTri2 E_test_FCC 0 t).sum ≤
        ∑ x : FCC12, (fccTriList.map fun t => curlTri2 E_test_FCC x t * curlTri2 E_test_FCC x t).sum := by
      have hlist_nn : ∀ (l : List (Fin 12 × Fin 12 × Fin 12)) (g : Fin 12 × Fin 12 × Fin 12 → ℝ),
          (∀ t, 0 ≤ g t) → 0 ≤ (l.map g).sum := by
        intro l g hg
        induction l with
        | nil => simp
        | cons t ts ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (hg t) ih
      exact Finset.single_le_sum
        (f := fun x : FCC12 => (fccTriList.map fun t => curlTri2 E_test_FCC x t * curlTri2 E_test_FCC x t).sum)
        (fun x _ => hlist_nn fccTriList _ (fun _ => mul_self_nonneg _))
        (Finset.mem_univ (0 : FCC12))
    have h0811 : 1 ≤ (fccTriList.map fun t => curlTri2 E_test_FCC 0 t * curlTri2 E_test_FCC 0 t).sum := by
      have hmem : (0, 8, 11) ∈ fccTriList :=
        CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes.1.1.2.2.1
      have hsub : ∀ (l : List (Fin 12 × Fin 12 × Fin 12)) (g : Fin 12 × Fin 12 × Fin 12 → ℝ),
          (∀ t, 0 ≤ g t) → (0, 8, 11) ∈ l → g (0, 8, 11) ≤ (l.map g).sum := by
        intro l g hg hl
        induction l with
        | nil => simp at hl
        | cons t ts ih =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hl with rfl | hts
            · have hnn : 0 ≤ (ts.map g).sum := by
                clear ih hl; induction ts with
                | nil => simp
                | cons a as ih' => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (hg a) ih'
              linarith
            · exact le_add_of_nonneg_of_le (hg t) (ih hts)
      have hge1 := hsub fccTriList (fun t => curlTri2 E_test_FCC 0 t * curlTri2 E_test_FCC 0 t)
        (fun t => mul_self_nonneg _) hmem
      rw [hcurl, mul_one] at hge1
      exact hge1
    linarith
  have hnz : curlStarFCC (curlTri2 E_test_FCC) ≠ 0 := by
    intro hz
    have he0 : edgeInner E_test_FCC (curlStarFCC (curlTri2 E_test_FCC)) = 0 := by
      simp [edgeInner, hz]
    linarith
  exact ⟨hskew, hcurl, hinner, hnz⟩

/-- **Headline Theorem 5 (`CleanCrystal_FullDiscreteMaxwell_FCC12_AmpereLeapfrog_And_TriComplete`, `CRY-106` / `MAT-024`, Read AY §3B, `shape, not a result`):**
1. **Read AY §3B Hardening (`fccTriList`):** Certifies `fccTriList.Nodup` (`length = 48`) and exhaustive
   completeness `∀ e1 e2 e3 : Fin 12, IsFccTri e1 e2 e3 ↔ (e1, e2, e3) ∈ fccTriList`.
2. **Exact Discrete `FCC12` Adjoint Curl & Divergence-Free Identity:**
   - `curlStarFCC B` is skew-symmetric (`IsSkew1Form (curlStarFCC B)`), satisfies the exact discrete
     Stokes/Green adjoint law `edgeInner E (curlStarFCC B) = triInner (curlTri2 E) B` for all skew `E`,
     and is identically divergence-free everywhere (`divFCC (curlStarFCC B) x = 0` for all `B`, `x`).
3. **Full Dynamical Maxwell Leapfrog on `FCC12` (`864` sites):**
   - For ANY `dt`, skew `E0`, skew current `J t`, and initial `B0`, `(E_t, B_t) := maxwellTraj dt E0 B0 J t`
     satisfies:
     - **Skew preservation:** `IsSkew1Form (E_t)` for all `t : ℕ`;
     - **All-time Gauss's law & global charge conservation:** if `divFCC E0 = ρ 0` and charge continuity
       `ρ (t + 1) x - ρ t x = -dt * divFCC (J t) x` holds, then `divFCC (E_t) x = ρ t x` for ALL `t, x`,
       and `∑ x, ρ (t + 1) x = ∑ x, ρ t x`;
     - **All-time tetrahedral Bianchi / no-monopole conservation:** `tetFaceFlux B_t x 0 2 4 11 9 7 =
       tetFaceFlux B0 x 0 2 4 11 9 7` for all `t, x` (and `= 0` if initially `0`);
     - **Vacuum symplectic shadow EM energy conservation (`J = 0`):** `emShadowEnergy dt E_t B_t =
       emShadowEnergy dt E0 B0` for ALL `t : ℕ`;
     - **Vacuum `2`-step Maxwell wave equations (`J = 0`):**
       `E_{t+2} - 2 E_{t+1} + E_t = -dt^2 curlStarFCC (curlTri2 E_{t+1})` and
       `B_{t+2} - 2 B_{t+1} + B_t = -dt^2 curlTri2 (curlStarFCC B_{t+1})`;
     - **Nontriviality:** explicit skew witness `E_test_FCC` has `curlStarFCC (curlTri2 E_test_FCC) ≠ 0`. -/
theorem CleanCrystal_FullDiscreteMaxwell_FCC12_AmpereLeapfrog_And_TriComplete :
    (fccTriList.length = 48 ∧ fccTriList.Nodup ∧
      (∀ e1 e2 e3 : Fin 12, IsFccTri e1 e2 e3 ↔ (e1, e2, e3) ∈ fccTriList)) ∧
    ((∀ B, IsSkew1Form (curlStarFCC B)) ∧
      (∀ E, IsSkew1Form E → ∀ B, edgeInner E (curlStarFCC B) = triInner (curlTri2 E) B) ∧
      (∀ B (x : FCC12), divFCC (curlStarFCC B) x = 0)) ∧
    ((∀ (dt : ℝ) (E0 : FCC12 → Fin 12 → ℝ) (B0 : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ)
        (J : ℕ → FCC12 → Fin 12 → ℝ),
        IsSkew1Form E0 → (∀ t, IsSkew1Form (J t)) →
        let traj := maxwellTraj dt E0 B0 J
        (∀ t, IsSkew1Form (traj t).1) ∧
        (∀ (ρ : ℕ → FCC12 → ℝ),
          (∀ x, divFCC E0 x = ρ 0 x) →
          (∀ t x, ρ (t + 1) x - ρ t x = -dt * divFCC (J t) x) →
          ∀ t x, divFCC (traj t).1 x = ρ t x ∧ ∑ y : FCC12, ρ (t + 1) y = ∑ y : FCC12, ρ t y) ∧
        (∀ t x, tetFaceFlux (traj t).2 x 0 2 4 11 9 7 = tetFaceFlux B0 x 0 2 4 11 9 7)) ∧
      (∀ (dt : ℝ) (E0 : FCC12 → Fin 12 → ℝ) (B0 : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ),
        IsSkew1Form E0 →
        let traj := maxwellTraj dt E0 B0 0
        (∀ t : ℕ, emShadowEnergy dt (traj t).1 (traj t).2 = emShadowEnergy dt E0 B0) ∧
        (∀ (t : ℕ) (x : FCC12) (e : Fin 12),
          (traj (t + 2)).1 x e - 2 * (traj (t + 1)).1 x e + (traj t).1 x e =
            -(dt ^ 2) * curlStarFCC (curlTri2 (traj (t + 1)).1) x e) ∧
        (∀ (t : ℕ) (x : FCC12) (u : Fin 12 × Fin 12 × Fin 12),
          (traj (t + 2)).2 x u - 2 * (traj (t + 1)).2 x u + (traj t).2 x u =
            -(dt ^ 2) * curlTri2 (curlStarFCC (traj (t + 1)).2) x u)) ∧
      (IsSkew1Form E_test_FCC ∧ curlStarFCC (curlTri2 E_test_FCC) ≠ 0)) := by
  have hPart2 := CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes.1
  have htri := fccTriList_nodup_and_complete
  have htet : IsFccTet 0 2 4 11 9 7 := hPart2.1.2.2.2
  have hskew_traj : ∀ (dt : ℝ) (E0 : FCC12 → Fin 12 → ℝ) (B0 : FCC12 → Fin 12 × Fin 12 × Fin 12 → ℝ)
      (J : ℕ → FCC12 → Fin 12 → ℝ),
      IsSkew1Form E0 → (∀ t, IsSkew1Form (J t)) → ∀ t, IsSkew1Form (maxwellTraj dt E0 B0 J t).1 := by
    intro dt E0 B0 J hE0 hJ t
    induction t with
    | zero => exact hE0
    | succ t ih =>
        intro x e
        simp only [maxwellTraj, maxwellStep]
        rw [ih x e, curlStarFCC_isSkew _ x e, hJ t x e]
        ring
  refine ⟨⟨hPart2.1.1, htri.1, htri.2⟩,
    ⟨curlStarFCC_isSkew, edgeInner_curlStar_adjoint, divFCC_curlStarFCC⟩,
    ⟨?_, ?_, ⟨E_test_FCC_props.1, E_test_FCC_props.2.2.2⟩⟩⟩
  · intro dt E0 B0 J hE0 hJ traj
    have hsk := hskew_traj dt E0 B0 J hE0 hJ
    refine ⟨hsk, fun ρ hρ0 hcont => ?_, fun t x => ?_⟩
    · have hdiv : ∀ t x, divFCC (traj t).1 x = ρ t x := by
        intro t
        induction t with
        | zero => exact hρ0
        | succ t ih =>
            intro x
            have hstep : divFCC (traj (t + 1)).1 x = divFCC (traj t).1 x - dt * divFCC (J t) x := by
              change (∑ e : Fin 12, ((traj t).1 x e +
                dt * curlStarFCC (fun u u_1 => (traj t).2 u u_1 - dt * curlTri2 (traj t).1 u u_1) x e -
                dt * J t x e)) = divFCC (traj t).1 x - dt * divFCC (J t) x
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              have hc0 : (∑ e : Fin 12, curlStarFCC
                  (fun u u_1 => (traj t).2 u u_1 - dt * curlTri2 (traj t).1 u u_1) x e) =
                  divFCC (curlStarFCC (fun u u_1 => (traj t).2 u u_1 - dt * curlTri2 (traj t).1 u u_1)) x := rfl
              rw [hc0, divFCC_curlStarFCC, mul_zero, add_zero]
              rfl
            rw [hstep, ih x]
            linarith [hcont t x]
      have hcons : ∀ t : ℕ, ∑ y : FCC12, ρ (t + 1) y = ∑ y : FCC12, ρ t y := by
        intro t
        have hsum : (∑ y : FCC12, (ρ (t + 1) y - ρ t y)) = -dt * ∑ y : FCC12, divFCC (J t) y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => hcont t y
        rw [Finset.sum_sub_distrib, hPart2.2.2.2.2.2.2 (J t) (hJ t), mul_zero, sub_eq_zero] at hsum
        exact hsum
      exact fun t x => ⟨hdiv t x, hcons t⟩
    · induction t with
      | zero => rfl
      | succ t ih =>
          change tetFaceFlux (fun u v => (traj t).2 u v - dt * curlTri2 (traj t).1 u v) x 0 2 4 11 9 7 =
            tetFaceFlux B0 x 0 2 4 11 9 7
          have hlin : tetFaceFlux (fun u v => (traj t).2 u v - dt * curlTri2 (traj t).1 u v) x 0 2 4 11 9 7 =
              tetFaceFlux (traj t).2 x 0 2 4 11 9 7 - dt * divTetFCC (traj t).1 x 0 2 4 11 9 7 := by
            unfold tetFaceFlux divTetFCC curlTri2
            ring
          rw [hlin, hPart2.2.2.2.2.1 (traj t).1 (hsk t) x htet, mul_zero, sub_zero, ih]
  · intro dt E0 B0 hE0 traj
    have hJ0 : ∀ t : ℕ, IsSkew1Form ((0 : ℕ → FCC12 → Fin 12 → ℝ) t) := fun _ _ _ => by simp
    have hsk := hskew_traj dt E0 B0 0 hE0 hJ0
    have hEn : ∀ t : ℕ, emShadowEnergy dt (traj t).1 (traj t).2 = emShadowEnergy dt E0 B0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
          change emShadowEnergy dt (maxwellStep dt 0 (traj t)).1 (maxwellStep dt 0 (traj t)).2 = _
          rw [vacuum_shadow_energy_step dt (traj t).1 (hsk t) (traj t).2, ih]
    have hwaveE : ∀ (t : ℕ) (x : FCC12) (e : Fin 12),
        (traj (t + 2)).1 x e - 2 * (traj (t + 1)).1 x e + (traj t).1 x e =
          -(dt ^ 2) * curlStarFCC (curlTri2 (traj (t + 1)).1) x e := by
      intro t x e
      have h1 : (traj (t + 1)).1 x e - (traj t).1 x e =
          dt * curlStarFCC (traj (t + 1)).2 x e := by
        change ((traj t).1 x e + dt * curlStarFCC (traj (t + 1)).2 x e - dt * 0) - (traj t).1 x e = _
        ring
      have h2 : (traj (t + 2)).1 x e - (traj (t + 1)).1 x e =
          dt * curlStarFCC (traj (t + 2)).2 x e := by
        change ((traj (t + 1)).1 x e + dt * curlStarFCC (traj (t + 2)).2 x e - dt * 0) -
            (traj (t + 1)).1 x e = _
        ring
      have hdiff : (traj (t + 2)).1 x e - 2 * (traj (t + 1)).1 x e + (traj t).1 x e =
          dt * (curlStarFCC (traj (t + 2)).2 x e - curlStarFCC (traj (t + 1)).2 x e) := by
        linarith [h1, h2]
      have hBstep : (traj (t + 2)).2 = fun u v => (traj (t + 1)).2 u v - dt * curlTri2 (traj (t + 1)).1 u v := rfl
      have hlinSub := (curlStarFCC_linear (traj (t + 1)).2 (fun u v => dt * curlTri2 (traj (t + 1)).1 u v) dt).1
      have hlinMul := (curlStarFCC_linear (curlTri2 (traj (t + 1)).1) (traj (t + 1)).2 dt).2
      have hcs : curlStarFCC (traj (t + 2)).2 x e =
          curlStarFCC (traj (t + 1)).2 x e - dt * curlStarFCC (curlTri2 (traj (t + 1)).1) x e := by
        rw [hBstep, hlinSub, hlinMul]
      rw [hdiff, hcs]
      ring
    have hwaveB : ∀ (t : ℕ) (x : FCC12) (u : Fin 12 × Fin 12 × Fin 12),
        (traj (t + 2)).2 x u - 2 * (traj (t + 1)).2 x u + (traj t).2 x u =
          -(dt ^ 2) * curlTri2 (curlStarFCC (traj (t + 1)).2) x u := by
      intro t x u
      have h1 : (traj (t + 1)).2 x u - (traj t).2 x u = -dt * curlTri2 (traj t).1 x u := by
        change ((traj t).2 x u - dt * curlTri2 (traj t).1 x u) - (traj t).2 x u = _
        ring
      have h2 : (traj (t + 2)).2 x u - (traj (t + 1)).2 x u = -dt * curlTri2 (traj (t + 1)).1 x u := by
        change ((traj (t + 1)).2 x u - dt * curlTri2 (traj (t + 1)).1 x u) - (traj (t + 1)).2 x u = _
        ring
      have hdiff : (traj (t + 2)).2 x u - 2 * (traj (t + 1)).2 x u + (traj t).2 x u =
          -dt * (curlTri2 (traj (t + 1)).1 x u - curlTri2 (traj t).1 x u) := by
        linarith [h1, h2]
      have hEstep : (traj (t + 1)).1 = fun y e => (traj t).1 y e + dt * curlStarFCC (traj (t + 1)).2 y e := by
        ext y e; change (traj t).1 y e + dt * curlStarFCC (traj (t + 1)).2 y e - dt * 0 = _; ring
      have hcurl_diff : curlTri2 (traj (t + 1)).1 x u - curlTri2 (traj t).1 x u =
          dt * curlTri2 (curlStarFCC (traj (t + 1)).2) x u := by
        unfold curlTri2 curlTriFCC
        rw [hEstep]
        dsimp only
        ring
      rw [hdiff, hcurl_diff]
      ring
    exact ⟨hEn, hwaveE, hwaveB⟩



/-! ## Axiom check -/

#print axioms CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes
#print axioms CleanCrystal_FullDiscreteMaxwell_FCC12_AmpereLeapfrog_And_TriComplete

end Reached.DiscreteMaxwellFCC
