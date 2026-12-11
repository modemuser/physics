import Mathlib
import Physics.E8.Basic

/-!
# Two times: E12's form and the walk's form on four link coefficients

**Records:** CRY-665
**Shows:**
- Four real coefficients `a : Fin 4 → ℝ`, the four space vectors `s_0 = ½(1,1,1)`, `s_1 = ½(1,-1,-1)`, `s_2 = ½(-1,1,-1)`, `s_3 = ½(-1,-1,1)` (products of signs `+1`).
- `sum_s`, `s_dot`: `Σ s_i = 0`; `s_i · s_j = 3/4` if `i = j`, else `-1/4`.
- `S2_eq`: `S2 = |x|² + (T/2)²` (the four links are orthonormal in `(T/2, x)`).
- `QE_eq`, `QW_eq`: `Q_E = |x|² - (3/4) T²`, `Q_W = (Q_E + S2)/2 = Q_E + T²/2`.
- Gram matrices (`GE`, `GW`, `Smat`): `Q_E = a ⬝ G_E a` with `G_E = 1 - J`, `Q_W = a ⬝ G_W a` with `G_W = 1 - J/2`, `G_W = (G_E + 1)/2`, `G_W = -S` with `S = J/2 - 1`, `G_W G_W = 1`.
**Does not show:**
- That `T` is a body's proper time and that the walk's waves travel at `1/2` are from the runs and from `WalkOnLinksLaw` / `WaveEquationOnLinks`, not proved here. This file is the algebra of the two forms only.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TwoTimes

open Matrix

/-- The four space vectors `s_i ∈ ℝ³`. -/
noncomputable def sv : Fin 4 → Fin 3 → ℝ :=
  ![![1/2, 1/2, 1/2], ![1/2, -1/2, -1/2], ![-1/2, 1/2, -1/2], ![-1/2, -1/2, 1/2]]

variable (a : Fin 4 → ℝ)

/-- Time `T = Σ a_i`. -/
noncomputable def T : ℝ := ∑ i, a i
/-- Space part, component `k`. -/
noncomputable def x (k : Fin 3) : ℝ := ∑ i, a i * sv i k
/-- `|x|²`. -/
noncomputable def xx : ℝ := ∑ k, x a k ^ 2
/-- `Σ a_i²`. -/
noncomputable def S2 : ℝ := ∑ i, a i ^ 2
/-- E12's form. -/
noncomputable def QE : ℝ := S2 a - T a ^ 2
/-- The walk's form. -/
noncomputable def QW : ℝ := xx a - T a ^ 2 / 4

lemma sum_s (k : Fin 3) : ∑ i, sv i k = 0 := by
  fin_cases k <;> simp [sv, Fin.sum_univ_four] <;> norm_num

lemma s_dot (i j : Fin 4) :
    ∑ k, sv i k * sv j k = if i = j then 3 / 4 else -1 / 4 := by
  fin_cases i <;> fin_cases j <;> simp [sv, Fin.sum_univ_three] <;> norm_num

lemma xx_expand : xx a = (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) * (3 / 4)
    - (a 0 * a 1 + a 0 * a 2 + a 0 * a 3 + a 1 * a 2 + a 1 * a 3 + a 2 * a 3) / 2 := by
  simp only [xx, x, Fin.sum_univ_three, Fin.sum_univ_four, sv]
  simp
  ring

lemma S2_eq : S2 a = xx a + (T a / 2) ^ 2 := by
  rw [xx_expand]; simp only [S2, T, Fin.sum_univ_four]; ring

lemma QE_eq : QE a = xx a - 3 / 4 * T a ^ 2 := by
  have := S2_eq a
  simp only [QE]; nlinarith [this]

lemma QW_eq : QW a = (QE a + S2 a) / 2 ∧ QW a = QE a + T a ^ 2 / 2 := by
  have := S2_eq a
  constructor <;> simp only [QW, QE] <;> nlinarith [this]

/-! ### Gram matrices -/

/-- The all-ones matrix. -/
def J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ _ => 1
/-- `G_E = 1 - J`. -/
def GE : Matrix (Fin 4) (Fin 4) ℝ := 1 - J
/-- `G_W = 1 - J/2`. -/
noncomputable def GW : Matrix (Fin 4) (Fin 4) ℝ := 1 - (1 / 2 : ℝ) • J
/-- The four-link scattering `S = (2/4) J - 1`. -/
noncomputable def Smat : Matrix (Fin 4) (Fin 4) ℝ := (2 / 4 : ℝ) • J - 1

lemma GE_entry (i j : Fin 4) : GE i j = if i = j then 0 else -1 := by
  fin_cases i <;> fin_cases j <;> simp [GE, J]

lemma QE_gram : QE a = a ⬝ᵥ (GE.mulVec a) := by
  simp only [QE, S2, T, GE, J, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct,
    Matrix.mulVec, Fin.sum_univ_four]
  simp
  ring

lemma QW_gram : QW a = a ⬝ᵥ (GW.mulVec a) := by
  have h := (QW_eq a).2
  have h2 : QE a = a ⬝ᵥ (GE.mulVec a) := QE_gram a
  rw [h, h2]
  simp only [T, GE, GW, J, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct,
    Matrix.mulVec, Fin.sum_univ_four]
  simp
  ring

lemma GW_eq : GW = (1 / 2 : ℝ) • (GE + 1) := by
  ext i j; simp [GW, GE, J]; ring

lemma GW_eq_neg_S : GW = -Smat := by
  ext i j; simp [GW, Smat, J]; ring

lemma GW_sq : GW * GW = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GW, J, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-! ### A single link -/

/-- The unit coefficient vector `e_i`. -/
def e (i : Fin 4) : Fin 4 → ℝ := fun j => if j = i then 1 else 0

lemma link_T (i : Fin 4) : T (e i) = 1 := by
  fin_cases i <;> simp [T, e, Fin.sum_univ_four]

lemma link_xx (i : Fin 4) : xx (e i) = 3 / 4 := by
  rw [xx_expand]; fin_cases i <;> simp [e] <;> norm_num

lemma link_QE (i : Fin 4) : QE (e i) = 0 := by
  rw [QE_eq, link_xx, link_T]; norm_num

lemma link_QW (i : Fin 4) : QW (e i) = 1 / 2 := by
  rw [QW, link_xx, link_T]; norm_num

lemma link_speed (i : Fin 4) : xx (e i) = 3 / 4 * T (e i) ^ 2 := by
  rw [link_xx, link_T]; norm_num

lemma QW_null_iff : QW a = 0 ↔ xx a = T a ^ 2 / 4 := by
  simp only [QW]; constructor <;> intro h <;> linarith

/-! ### Any number of simplex directions -/

/-- For `q = d + 1` unit-normalised simplex directions with `|x|² = S2 - T²/q` (orthonormality
in `(T/√q, x)`): on a single link `S2 = 1`, `T = 1`, so `|x|² = (d/q) T²`, i.e.
`|x|² = (3/4) T²` for `d = 3`, and `Q_E = S2 - T² = 0`. -/
lemma simplex_identity (d : ℕ) (S2' T' xx' : ℝ) (hx : xx' = S2' - T' ^ 2 / (d + 1))
    (h1 : S2' = 1) (hT : T' = 1) :
    xx' = (d / (d + 1 : ℝ)) * T' ^ 2 ∧ S2' - T' ^ 2 = 0 := by
  subst h1 hT
  have : (d + 1 : ℝ) ≠ 0 := by positivity
  constructor
  · rw [hx]; field_simp; ring
  · norm_num

end Physics.SpaceTime.TwoTimes
