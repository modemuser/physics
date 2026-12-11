import Mathlib
import Physics.Particles.EdgeAxes

/-!
# Electroweak `sin² θ_W = 3/8` and uniqueness of `w_Z = w_T3 - (3/8) w_Q`

**Records:** CRY-880
**Shows:**
- §1 **Rational E8 pairing and unscaled dual vectors**: `pair8Q`, `q8Q`, `castQ`, bilinearity and symmetry of `pair8Q`, `pair8Q_castQ`, `wT3`, `wY`, `wQ`, `wZ`, exact decompositions `wQ = wT3 + wY`, `wZ = wT3 - (3/8) • wQ = (5/8) • wT3 - (3/8) • wY`, and `ew_dual_forms_rat` connecting to `EdgeAxes.dual_forms_eq` (plus.
- §2 **Electroweak Gram matrix and `sin² θ_W = 3/8` from `EdgeAxes.ew_geometry_and_sin2`**: `ew_gram_from_EdgeAxes`, `pair8Q_wT3_wY`, `q8Q_wT3`, `q8Q_wY`, `q8Q_wQ`, `pair8Q_wQ_wZ`, `q8Q_wZ`, `pair8Q_wT3_wQ`, `pair8Q_wY_wQ`, `pair8Q_wT3_wZ`, `pair8Q_wY_wZ`, and `sin2_thetaW_eq`.
- §3 **Electroweak plane and uniqueness of `wZ` orthogonal to `wQ`**: `ewPlane`, linear independence of `{wT3, wQ}` (`ew_basis_T3_Q_linIndep`) and `{wT3, wY}` (`ew_basis_T3_Y_linIndep`), `ewPlane_eq_span_T3_Y`, `mem_ewPlane_iff`, `mem_ewPlane_iff_T3_Y`, `ew_comb_orth_wQ_iff` (`pair8Q (a • wT3 + b • wQ) wQ = 0 ↔ b =.
- §4 **Bundled `HL-06.2` master theorem**: `hypercharge_uniqueness_HL06_2`.
**Does not show:**
- `E8lit` (`Ten`) and the Bourbaki E8 Cartan pairing `pair8` (`WebMotion`), lifted to `pair8Q` on `Fin 8 → ℚ`.
- Standard Model electroweak charge dual vectors `wT3_2`, `wY_6`, `wQ_3`, `wZ_8` from `Physics.EdgeAxes` (shape, not a result; zero experimental comparison).
- Why the Standard Model electroweak charges sit at nodes `2, 4, 5` of Bourbaki E8, or why `Q = T3 + Y` (put-in readings; textbook `SU(5)`/`SO(10)` normalization, shape not a result).
- Comparison with any measured Weinberg angle, RG running from `3/8`, or anomaly traces (the anomaly traces are already proved in `EdgeAxes.copy_anomaly_traces`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.HyperchargeUniqueness

open Matrix Physics.E8.Storeys
open Physics.Billiard.Ten (E8lit q8)
open Physics.Billiard.WebMotion (pair8)
open Physics.Particles.EdgeAxes
  (wT3_2 wY_6 wQ_3 wZ_8 twoT3 sixY threeQ fortyEightZ dual_forms_eq ew_geometry_and_sin2
   dayVec Z_GUT_invariant_iff)

/-! ## §1 Rational E8 Cartan pairing and unscaled electroweak dual vectors -/

/-- Cast an integer E8 vector `Fin 8 → ℤ` to `Fin 8 → ℚ`. -/
def castQ (x : Fin 8 → ℤ) : Fin 8 → ℚ := fun i => (x i : ℚ)

/-- Rational E8 Cartan pairing on `Fin 8 → ℚ`, extending `WebMotion.pair8`. -/
def pair8Q (x y : Fin 8 → ℚ) : ℚ :=
  x ⬝ᵥ (E8lit.map (Int.castRingHom ℚ) *ᵥ y)

/-- Rational E8 squared norm `q8Q x = pair8Q x x`. -/
def q8Q (x : Fin 8 → ℚ) : ℚ := pair8Q x x

theorem E8lit_symm : E8litᵀ = E8lit := by decide +kernel

theorem pair8Q_symm (x y : Fin 8 → ℚ) : pair8Q x y = pair8Q y x := by
  unfold pair8Q
  have hsym : (E8lit.map (Int.castRingHom ℚ))ᵀ = E8lit.map (Int.castRingHom ℚ) := by
    rw [← Matrix.transpose_map, E8lit_symm]
  calc x ⬝ᵥ (E8lit.map (Int.castRingHom ℚ) *ᵥ y)
      = (E8lit.map (Int.castRingHom ℚ) *ᵥ y) ⬝ᵥ x := dotProduct_comm _ _
    _ = y ⬝ᵥ ((E8lit.map (Int.castRingHom ℚ))ᵀ *ᵥ x) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = y ⬝ᵥ (E8lit.map (Int.castRingHom ℚ) *ᵥ x) := by rw [hsym]

theorem pair8Q_add_left (x y z : Fin 8 → ℚ) : pair8Q (x + y) z = pair8Q x z + pair8Q y z := by
  simp only [pair8Q, add_dotProduct]

theorem pair8Q_add_right (x y z : Fin 8 → ℚ) : pair8Q x (y + z) = pair8Q x y + pair8Q x z := by
  simp only [pair8Q, Matrix.mulVec_add, dotProduct_add]

theorem pair8Q_sub_left (x y z : Fin 8 → ℚ) : pair8Q (x - y) z = pair8Q x z - pair8Q y z := by
  simp only [pair8Q, sub_dotProduct]

theorem pair8Q_sub_right (x y z : Fin 8 → ℚ) : pair8Q x (y - z) = pair8Q x y - pair8Q x z := by
  simp only [pair8Q, Matrix.mulVec_sub, dotProduct_sub]

theorem pair8Q_smul_left (c : ℚ) (x y : Fin 8 → ℚ) : pair8Q (c • x) y = c * pair8Q x y := by
  simp only [pair8Q, smul_dotProduct, smul_eq_mul]

theorem pair8Q_smul_right (c : ℚ) (x y : Fin 8 → ℚ) : pair8Q x (c • y) = c * pair8Q x y := by
  simp only [pair8Q, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem pair8Q_castQ (x y : Fin 8 → ℤ) : pair8Q (castQ x) (castQ y) = (pair8 x y : ℚ) := by
  unfold pair8Q pair8 castQ
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, eq_intCast]
  push_cast
  rfl

theorem q8Q_castQ (x : Fin 8 → ℤ) : q8Q (castQ x) = (q8 x : ℚ) :=
  pair8Q_castQ x x

/-- Unscaled weak-isospin dual vector `w_T3 = (1/2) wT3_2 = [0, 1/2, 0, 0, 0, 0, 0, 0]`. -/
def wT3 : Fin 8 → ℚ := (1 / 2 : ℚ) • castQ wT3_2

/-- Unscaled hypercharge dual vector `w_Y = (1/6) wY_6 = [-1/3, -1/2, -2/3, -1, 0, 0, 0, 0]`. -/
def wY : Fin 8 → ℚ := (1 / 6 : ℚ) • castQ wY_6

/-- Unscaled electric-charge dual vector `w_Q = (1/3) wQ_3 = [-1/3, 0, -2/3, -1, 0, 0, 0, 0]`. -/
def wQ : Fin 8 → ℚ := (1 / 3 : ℚ) • castQ wQ_3

/-- Unscaled neutral-current dual vector `w_Z = (1/8) wZ_8 = [1/8, 1/2, 1/4, 3/8, 0, 0, 0, 0]`. -/
def wZ : Fin 8 → ℚ := (1 / 8 : ℚ) • castQ wZ_8

theorem wT3_eq : wT3 = ![0, 1 / 2, 0, 0, 0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [wT3, castQ, wT3_2]

theorem wY_eq : wY = ![-1 / 3, -1 / 2, -2 / 3, -1, 0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [wY, castQ, wY_6] <;> norm_num

theorem wQ_eq : wQ = ![-1 / 3, 0, -2 / 3, -1, 0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [wQ, castQ, wQ_3] <;> norm_num

theorem wZ_eq : wZ = ![1 / 8, 1 / 2, 1 / 4, 3 / 8, 0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [wZ, castQ, wZ_8] <;> norm_num

private theorem wT3_0 : wT3 0 = 0 := by simp [wT3, castQ, wT3_2]
private theorem wT3_1 : wT3 1 = 1 / 2 := by simp [wT3, castQ, wT3_2]
private theorem wQ_0 : wQ 0 = -1 / 3 := by simp [wQ, castQ, wQ_3]; norm_num
private theorem wQ_1 : wQ 1 = 0 := by simp [wQ, castQ, wQ_3]
private theorem wY_0 : wY 0 = -1 / 3 := by simp [wY, castQ, wY_6]; norm_num
private theorem wY_1 : wY 1 = -1 / 2 := by simp [wY, castQ, wY_6]; norm_num
private theorem wZ_1 : wZ 1 = 1 / 2 := by simp [wZ, castQ, wZ_8]; norm_num

/-- Electric charge dual vector splits as `w_Q = w_T3 + w_Y`. -/
theorem wQ_eq_wT3_add_wY : wQ = wT3 + wY := by
  ext i; fin_cases i <;> simp [wQ, wT3, wY, castQ, wQ_3, wT3_2, wY_6] <;> norm_num

/-- Hypercharge dual vector in `{w_T3, w_Q}` coordinates: `w_Y = w_Q - w_T3`. -/
theorem wY_eq_wQ_sub_wT3 : wY = wQ - wT3 := by
  ext i; fin_cases i <;> simp [wY, wQ, wT3, castQ, wY_6, wQ_3, wT3_2] <;> norm_num

/-- Neutral-current dual vector in `{w_T3, w_Q}` coordinates: `w_Z = w_T3 - (3/8) w_Q`. -/
theorem wZ_eq_wT3_sub_wQ : wZ = wT3 - (3 / 8 : ℚ) • wQ := by
  ext i; fin_cases i <;> simp [wZ, wT3, wQ, castQ, wZ_8, wT3_2, wQ_3] <;> norm_num

/-- Neutral-current dual vector in `{w_T3, w_Y}` coordinates: `w_Z = (5/8) w_T3 - (3/8) w_Y`. -/
theorem wZ_eq_wT3_sub_wY : wZ = (5 / 8 : ℚ) • wT3 - (3 / 8 : ℚ) • wY := by
  ext i; fin_cases i <;> simp [wZ, wT3, wY, castQ, wZ_8, wT3_2, wY_6] <;> norm_num

/-- Pairing with `wT3`, `wY`, `wQ`, `wZ` reproduces the unscaled SM linear forms of
`EdgeAxes.dual_forms_eq` on every `x : Fin 8 → ℤ`. -/
theorem ew_dual_forms_rat (x : Fin 8 → ℤ) :
    pair8Q (castQ x) wT3 = (twoT3 x : ℚ) / 2 ∧
    pair8Q (castQ x) wY = (sixY x : ℚ) / 6 ∧
    pair8Q (castQ x) wQ = (threeQ x : ℚ) / 3 ∧
    pair8Q (castQ x) wZ = (fortyEightZ x : ℚ) / 48 := by
  rcases dual_forms_eq x with ⟨hT3, hY, hQ, hZ, _hBL, _hHML⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold wT3
    rw [pair8Q_smul_right, pair8Q_castQ, hT3]
    ring
  · unfold wY
    rw [pair8Q_smul_right, pair8Q_castQ, hY]
    ring
  · unfold wQ
    rw [pair8Q_smul_right, pair8Q_castQ, hQ]
    ring
  · have hzQ : (6 : ℚ) * (pair8 x wZ_8 : ℚ) = (fortyEightZ x : ℚ) := by exact_mod_cast hZ
    unfold wZ
    rw [pair8Q_smul_right, pair8Q_castQ]
    linarith

/-- On all 256 orientations `o`, `dayVec o` is orthogonal to `wZ` iff `o 2 = o 3`. -/
theorem dayVec_orth_wZ_iff (o : Fin 8 → Bool) :
    pair8Q (castQ (dayVec o)) wZ = 0 ↔ o 2 = o 3 := by
  unfold wZ
  rw [pair8Q_smul_right, pair8Q_castQ, mul_eq_zero]
  have hne : (1 / 8 : ℚ) ≠ 0 := by norm_num
  simp only [hne, false_or, Int.cast_eq_zero]
  exact (Z_GUT_invariant_iff o).1

/-! ## §2 Electroweak Gram matrix and `sin² θ_W = 3/8` from `EdgeAxes.ew_geometry_and_sin2` -/

/-- Rational electroweak norms, orthogonalities, and `sin² θ_W = w_T3² / w_Q² = 3/8`, lifted
directly from `EdgeAxes.ew_geometry_and_sin2`. -/
theorem ew_gram_from_EdgeAxes :
    pair8Q wT3 wY = 0 ∧
    q8Q wT3 = 1 / 2 ∧
    q8Q wY = 5 / 6 ∧
    q8Q wQ = 4 / 3 ∧
    pair8Q wQ wZ = 0 ∧
    q8Q wZ = 5 / 16 ∧
    pair8Q wT3 wT3 / pair8Q wQ wQ = 3 / 8 := by
  rcases ew_geometry_and_sin2 with
    ⟨hT3Y, hT3, hY, hQ, hQZ, hZ, _hHML, _hBL, _hv1D, hsin2⟩
  have hT3_sq : pair8Q wT3 wT3 = (q8 wT3_2 : ℚ) / 4 := by
    unfold wT3
    rw [pair8Q_smul_left, pair8Q_smul_right, pair8Q_castQ, Physics.Billiard.WebMotion.pair8_self]
    ring
  have hQ_sq : pair8Q wQ wQ = (q8 wQ_3 : ℚ) / 9 := by
    unfold wQ
    rw [pair8Q_smul_left, pair8Q_smul_right, pair8Q_castQ, Physics.Billiard.WebMotion.pair8_self]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold wT3 wY
    rw [pair8Q_smul_left, pair8Q_smul_right, pair8Q_castQ, hT3Y]
    norm_num
  · change pair8Q wT3 wT3 = 1 / 2
    rw [hT3_sq, hT3]
    norm_num
  · unfold q8Q wY
    rw [pair8Q_smul_left, pair8Q_smul_right, pair8Q_castQ, Physics.Billiard.WebMotion.pair8_self, hY]
    norm_num
  · change pair8Q wQ wQ = 4 / 3
    rw [hQ_sq, hQ]
    norm_num
  · unfold wQ wZ
    rw [pair8Q_smul_left, pair8Q_smul_right, pair8Q_castQ, hQZ]
    norm_num
  · unfold q8Q wZ
    rw [pair8Q_smul_left, pair8Q_smul_right, pair8Q_castQ, Physics.Billiard.WebMotion.pair8_self, hZ]
    norm_num
  · rw [hT3_sq, hQ_sq]
    exact hsin2

theorem pair8Q_wT3_wY : pair8Q wT3 wY = 0 := ew_gram_from_EdgeAxes.1
theorem q8Q_wT3 : q8Q wT3 = 1 / 2 := ew_gram_from_EdgeAxes.2.1
theorem q8Q_wY : q8Q wY = 5 / 6 := ew_gram_from_EdgeAxes.2.2.1
theorem q8Q_wQ : q8Q wQ = 4 / 3 := ew_gram_from_EdgeAxes.2.2.2.1
theorem pair8Q_wQ_wZ : pair8Q wQ wZ = 0 := ew_gram_from_EdgeAxes.2.2.2.2.1
theorem q8Q_wZ : q8Q wZ = 5 / 16 := ew_gram_from_EdgeAxes.2.2.2.2.2.1

/-- Textbook `SU(5)`/`SO(10)` electroweak ratio `sin² θ_W = w_T3² / w_Q² = 3/8` (shape, not a result). -/
theorem sin2_thetaW_eq : pair8Q wT3 wT3 / pair8Q wQ wQ = 3 / 8 :=
  ew_gram_from_EdgeAxes.2.2.2.2.2.2

theorem pair8Q_wT3_wQ : pair8Q wT3 wQ = 1 / 2 := by
  rw [wQ_eq_wT3_add_wY, pair8Q_add_right, pair8Q_wT3_wY, add_zero]
  exact q8Q_wT3

theorem pair8Q_wY_wQ : pair8Q wY wQ = 5 / 6 := by
  rw [wQ_eq_wT3_add_wY, pair8Q_add_right, pair8Q_symm wY wT3, pair8Q_wT3_wY, zero_add]
  exact q8Q_wY

theorem pair8Q_wT3_wZ : pair8Q wT3 wZ = 5 / 16 := by
  rw [wZ_eq_wT3_sub_wQ, pair8Q_sub_right, pair8Q_smul_right, pair8Q_wT3_wQ]
  have h1 : pair8Q wT3 wT3 = 1 / 2 := q8Q_wT3
  rw [h1]
  norm_num

theorem pair8Q_wY_wZ : pair8Q wY wZ = -5 / 16 := by
  rw [wZ_eq_wT3_sub_wQ, pair8Q_sub_right, pair8Q_smul_right, pair8Q_symm wY wT3,
    pair8Q_wT3_wY, pair8Q_wY_wQ]
  norm_num

/-! ## §3 The 2D electroweak plane and uniqueness of `w_Z` orthogonal to `w_Q` -/

/-- The 2D electroweak plane in `E8 ⊗ ℚ`, spanned by `{wT3, wQ}` (equivalently `{wT3, wY}`). -/
abbrev ewPlane : Submodule ℚ (Fin 8 → ℚ) :=
  Submodule.span ℚ ({wT3, wQ} : Set (Fin 8 → ℚ))

/-- `{wT3, wQ}` is linearly independent over `ℚ`. -/
theorem ew_basis_T3_Q_linIndep (a b : ℚ) (h : a • wT3 + b • wQ = 0) : a = 0 ∧ b = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  rw [wT3_0, wQ_0] at h0
  rw [wT3_1, wQ_1] at h1
  constructor <;> linarith

/-- `{wT3, wY}` is linearly independent over `ℚ`. -/
theorem ew_basis_T3_Y_linIndep (a b : ℚ) (h : a • wT3 + b • wY = 0) : a = 0 ∧ b = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  rw [wT3_0, wY_0] at h0
  rw [wT3_1, wY_1] at h1
  constructor <;> linarith

/-- `span {wT3, wQ} = span {wT3, wY}`. -/
theorem ewPlane_eq_span_T3_Y :
    ewPlane = Submodule.span ℚ ({wT3, wY} : Set (Fin 8 → ℚ)) := by
  apply le_antisymm
  · rw [ewPlane, Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [wQ_eq_wT3_add_wY]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [wY_eq_wQ_sub_wT3]
      exact Submodule.sub_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Submodule.subset_span (Set.mem_insert _ _))

private theorem range_pair_eq (u v : Fin 8 → ℚ) :
    Set.range ![u, v] = ({u, v} : Set (Fin 8 → ℚ)) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem mem_ewPlane_iff (v : Fin 8 → ℚ) :
    v ∈ ewPlane ↔ ∃ a b : ℚ, v = a • wT3 + b • wQ := by
  unfold ewPlane
  rw [← range_pair_eq wT3 wQ, Submodule.mem_span_range_iff_exists_fun ℚ]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c 0, c 1, ?_⟩
    rw [Fin.sum_univ_two]
    simp
  · rintro ⟨a, b, rfl⟩
    refine ⟨![a, b], ?_⟩
    rw [Fin.sum_univ_two]
    simp

theorem mem_ewPlane_iff_T3_Y (v : Fin 8 → ℚ) :
    v ∈ ewPlane ↔ ∃ a b : ℚ, v = a • wT3 + b • wY := by
  rw [ewPlane_eq_span_T3_Y, ← range_pair_eq wT3 wY, Submodule.mem_span_range_iff_exists_fun ℚ]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c 0, c 1, ?_⟩
    rw [Fin.sum_univ_two]
    simp
  · rintro ⟨a, b, rfl⟩
    refine ⟨![a, b], ?_⟩
    rw [Fin.sum_univ_two]
    simp

theorem pair8Q_ew_comb_wQ (a b : ℚ) :
    pair8Q (a • wT3 + b • wQ) wQ = (1 / 2 : ℚ) * a + (4 / 3 : ℚ) * b := by
  rw [pair8Q_add_left, pair8Q_smul_left, pair8Q_smul_left, pair8Q_wT3_wQ]
  have hQ : pair8Q wQ wQ = 4 / 3 := q8Q_wQ
  rw [hQ]
  ring

/-- **Linear orthogonality criterion in `{wT3, wQ}` (`HL-06.2`):**
`pair8Q (a • wT3 + b • wQ) wQ = 0 ↔ b = -(3 / 8) * a`. -/
theorem ew_comb_orth_wQ_iff (a b : ℚ) :
    pair8Q (a • wT3 + b • wQ) wQ = 0 ↔ b = -(3 / 8 : ℚ) * a := by
  rw [pair8Q_ew_comb_wQ]
  constructor <;> intro h <;> linarith

/-- **Vector uniqueness in `{wT3, wQ}` (`HL-06.2`):**
`pair8Q (a • wT3 + b • wQ) wQ = 0 ↔ a • wT3 + b • wQ = a • wZ`. -/
theorem ew_comb_orth_wQ_eq_smul_wZ (a b : ℚ) :
    pair8Q (a • wT3 + b • wQ) wQ = 0 ↔ a • wT3 + b • wQ = a • wZ := by
  constructor
  · intro horth
    have hb : b = -(3 / 8 : ℚ) * a := (ew_comb_orth_wQ_iff a b).1 horth
    rw [hb, wZ_eq_wT3_sub_wQ]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    rw [h, pair8Q_smul_left, pair8Q_symm wZ wQ, pair8Q_wQ_wZ, mul_zero]

/-- **Linear orthogonality criterion in `{wT3, wY}` (`HL-06.2`):**
`pair8Q (a • wT3 + b • wY) wQ = 0 ↔ 5 * b = -3 * a` (i.e. `(5, -3)` spans the 1D orthogonal line,
giving `wZ = (5/8) • wT3 - (3/8) • wY`). -/
theorem ew_T3_Y_comb_orth_wQ_iff (a b : ℚ) :
    pair8Q (a • wT3 + b • wY) wQ = 0 ↔ 5 * b = -3 * a := by
  rw [pair8Q_add_left, pair8Q_smul_left, pair8Q_smul_left, pair8Q_wT3_wQ, pair8Q_wY_wQ]
  constructor <;> intro h <;> linarith

theorem ew_T3_Y_comb_orth_wQ_eq_smul_wZ (a b : ℚ) :
    pair8Q (a • wT3 + b • wY) wQ = 0 ↔ a • wT3 + b • wY = ((8 / 5 : ℚ) * a) • wZ := by
  constructor
  · intro horth
    have hb : 5 * b = -3 * a := (ew_T3_Y_comb_orth_wQ_iff a b).1 horth
    have hb' : b = -(3 / 5 : ℚ) * a := by linarith
    rw [hb', wZ_eq_wT3_sub_wY]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    rw [h, pair8Q_smul_left, pair8Q_symm wZ wQ, pair8Q_wQ_wZ, mul_zero]

/-- Every vector in `ewPlane` orthogonal to `wQ` is a scalar multiple of `wZ`. -/
theorem ewPlane_orth_wQ_iff_exists_smul_wZ {v : Fin 8 → ℚ} (hv : v ∈ ewPlane) :
    pair8Q v wQ = 0 ↔ ∃ c : ℚ, v = c • wZ := by
  constructor
  · intro horth
    rcases (mem_ewPlane_iff v).1 hv with ⟨a, b, rfl⟩
    exact ⟨a, (ew_comb_orth_wQ_eq_smul_wZ a b).1 horth⟩
  · rintro ⟨c, rfl⟩
    rw [pair8Q_smul_left, pair8Q_symm wZ wQ, pair8Q_wQ_wZ, mul_zero]

/-- The `wQ`-orthogonal subspace inside the 2D electroweak plane `ewPlane` is exactly the 1D line
`Submodule.span ℚ {wZ}`. -/
theorem ewPlane_orth_wQ_iff_mem_span_wZ {v : Fin 8 → ℚ} (hv : v ∈ ewPlane) :
    pair8Q v wQ = 0 ↔ v ∈ Submodule.span ℚ ({wZ} : Set (Fin 8 → ℚ)) := by
  rw [ewPlane_orth_wQ_iff_exists_smul_wZ hv, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩

/-- Normalized uniqueness (`v 1 = 1 / 2`, i.e. unit `wT3`-coefficient): `wZ` is the unique
vector in `ewPlane` orthogonal to `wQ` with `v 1 = 1 / 2`. -/
theorem wZ_unique_normalized_T3 {v : Fin 8 → ℚ} (hv : v ∈ ewPlane)
    (horth : pair8Q v wQ = 0) (hnorm : v 1 = 1 / 2) : v = wZ := by
  obtain ⟨c, rfl⟩ := (ewPlane_orth_wQ_iff_exists_smul_wZ hv).1 horth
  have hc : c * (1 / 2 : ℚ) = 1 / 2 := by
    simpa [Pi.smul_apply, smul_eq_mul, wZ_1] using hnorm
  have hc1 : c = 1 := by linarith
  rw [hc1, one_smul]

/-- Normalized uniqueness (`pair8Q v wT3 = 5 / 16`): `wZ` is the unique vector in `ewPlane`
orthogonal to `wQ` with `pair8Q v wT3 = 5 / 16`. -/
theorem wZ_unique_normalized_pair {v : Fin 8 → ℚ} (hv : v ∈ ewPlane)
    (horth : pair8Q v wQ = 0) (hnorm : pair8Q v wT3 = 5 / 16) : v = wZ := by
  obtain ⟨c, rfl⟩ := (ewPlane_orth_wQ_iff_exists_smul_wZ hv).1 horth
  rw [pair8Q_smul_left, pair8Q_symm wZ wT3, pair8Q_wT3_wZ] at hnorm
  have hc1 : c = 1 := by linarith
  rw [hc1, one_smul]

/-- Unit-`T3` coefficient uniqueness: `b = -3/8` is the unique scalar with `wT3 + b • wQ ⊥ wQ`. -/
theorem wZ_unique_unit_T3_coeff {b : ℚ} (horth : pair8Q (wT3 + b • wQ) wQ = 0) :
    b = -(3 / 8 : ℚ) ∧ wT3 + b • wQ = wZ := by
  have horth' : pair8Q ((1 : ℚ) • wT3 + b • wQ) wQ = 0 := by
    simpa only [one_smul] using horth
  have hb := (ew_comb_orth_wQ_iff 1 b).1 horth'
  have hv := (ew_comb_orth_wQ_eq_smul_wZ 1 b).1 horth'
  simp only [one_smul, mul_one] at hb hv
  exact ⟨hb, hv⟩

/-! ## §4 Bundled `HL-06.2` master theorem -/

/-- **Bundled `HL-06.2` (`CRY-298` delta):**
Inside E8's 2D electroweak plane `ewPlane = span ℚ {wT3, wQ} = span ℚ {wT3, wY}`:
1. `wQ = wT3 + wY` and `wZ = wT3 - (3/8) • wQ = (5/8) • wT3 - (3/8) • wY`.
2. `wT3 ⊥ wY`, `wT3² = 1/2`, `wY² = 5/6`, `wQ² = 4/3`, `wQ ⊥ wZ`, `wZ² = 5/16`.
3. `sin² θ_W = wT3² / wQ² = 3/8` (lifted from `EdgeAxes.ew_geometry_and_sin2`).
4. Uniqueness of `wZ` orthogonal to `wQ` in the electroweak plane:
   `pair8Q (a • wT3 + b • wQ) wQ = 0 ↔ b = -(3/8) * a`, equivalently `a • wT3 + b • wQ = a • wZ`,
   and for every `v ∈ ewPlane`, `pair8Q v wQ = 0 ↔ v ∈ span ℚ {wZ}`. -/
theorem hypercharge_uniqueness_HL06_2 :
    wQ = wT3 + wY ∧
    wZ = wT3 - (3 / 8 : ℚ) • wQ ∧
    wZ = (5 / 8 : ℚ) • wT3 - (3 / 8 : ℚ) • wY ∧
    pair8Q wT3 wY = 0 ∧
    q8Q wT3 = 1 / 2 ∧
    q8Q wY = 5 / 6 ∧
    q8Q wQ = 4 / 3 ∧
    pair8Q wQ wZ = 0 ∧
    q8Q wZ = 5 / 16 ∧
    pair8Q wT3 wT3 / pair8Q wQ wQ = 3 / 8 ∧
    (∀ a b : ℚ, pair8Q (a • wT3 + b • wQ) wQ = 0 ↔ b = -(3 / 8 : ℚ) * a) ∧
    (∀ a b : ℚ, pair8Q (a • wT3 + b • wQ) wQ = 0 ↔ a • wT3 + b • wQ = a • wZ) ∧
    (∀ v ∈ ewPlane, pair8Q v wQ = 0 ↔ v ∈ Submodule.span ℚ ({wZ} : Set (Fin 8 → ℚ))) :=
  ⟨wQ_eq_wT3_add_wY, wZ_eq_wT3_sub_wQ, wZ_eq_wT3_sub_wY, pair8Q_wT3_wY, q8Q_wT3, q8Q_wY,
   q8Q_wQ, pair8Q_wQ_wZ, q8Q_wZ, sin2_thetaW_eq, ew_comb_orth_wQ_iff,
   ew_comb_orth_wQ_eq_smul_wZ, fun _ hv => ewPlane_orth_wQ_iff_mem_span_wZ hv⟩

#print axioms hypercharge_uniqueness_HL06_2
#print axioms ew_comb_orth_wQ_iff
#print axioms ew_comb_orth_wQ_eq_smul_wZ
#print axioms ewPlane_orth_wQ_iff_mem_span_wZ

end Physics.Particles.HyperchargeUniqueness
