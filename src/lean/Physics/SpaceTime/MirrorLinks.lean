import Mathlib
import Physics.E8.Basic

/-!
# Mirror links, space coordinates of the four links, and the eight-link scattering

**Records:** CRY-549
**Shows:**
- Mirror links `m i = S e_i = (1/2) w - e_i` (`S = (1/2) J - 1`): `mirror_apply`, `mirror_null` (null for `N`), `pair_m_e` (pairing with `e_j` is `-3/2` if `i = j`, else `-1/2`), `gram_m` (Gram of the `m_i` is again `1 - J`), `sum_pair` (`e_i + e_j = m_k + m_l` for `{i,j,k,l}` all of `0..3`), `two_m_int` / `m_not_int`.
- Space-time coordinates `X : e_j ↦ (1, s_j)`, `s_j` the four half-integer body-diagonal vectors: `X_m` (`X m_i = (1, -s_i)`), `Q_M_eq` (`aᵀ N a = |x|² - (3/4) t²`), `Q_M_axes`.
- Tight frame: `frame_sum`, `frame_zero`, `s norm`, `s_dot`.
- Old eight-link scattering `scatter8 = (1/4) J_8 - 1`, written on `Fin 4 ⊕ Fin 4` (first four wires, last four wires): `scatter8_sq`, `scatter8_eq_neg_reflection` (minus the reflection in the all-ones vector), `Phi_scatter8` (`Φ * scatter8 = S * Φ`, `Φ` sending the first four basis vectors to `e_i`, the last four to.
- The wave form `Q_L(t,x) = |x|² - (1/4) t²`: `QL_e`, `QL_pair` with the explicit table `X(e_i + e_j) = (2, ±unit axis)`, `QL_em`, `QL_w`, `QL_eq_QM`.
**Does not show:**
- That `M'` (the span of the `m_i`) is the E8-perp of a second E12 with the tail reversed (run 1617, Python); that `Q_L` is the form of the waves (run 1618; nothing about walks is in this file); which of the two forms `Q_M`, `Q_L` is physical. The words mirror, link, wave, light-like are readings.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.MirrorLinks

open Matrix

abbrev V := Fin 4 → ℚ

def J4 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun _ _ => 1
def N : Matrix (Fin 4) (Fin 4) ℚ := 1 - J4
def S : Matrix (Fin 4) (Fin 4) ℚ := (1/2 : ℚ) • J4 - 1
def w : V := fun _ => 1
def e (i : Fin 4) : V := fun j => if j = i then 1 else 0
def m (i : Fin 4) : V := (1/2 : ℚ) • w - e i
def pair (a b : V) : ℚ := a ⬝ᵥ (N *ᵥ b)

theorem mirror_apply (i : Fin 4) : S *ᵥ e i = m i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [S, J4, m, e, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

theorem mirror_null (i : Fin 4) : pair (m i) (m i) = 0 := by
  fin_cases i <;>
    simp [pair, N, J4, m, e, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

theorem pair_m_e (i j : Fin 4) :
    pair (m i) (e j) = if i = j then -3/2 else -1/2 := by
  fin_cases i <;> fin_cases j <;>
    simp [pair, N, J4, m, e, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

theorem gram_m (i j : Fin 4) : pair (m i) (m j) = if i = j then 0 else -1 := by
  fin_cases i <;> fin_cases j <;>
    simp [pair, N, J4, m, e, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

theorem gram_e (i j : Fin 4) : pair (e i) (e j) = if i = j then 0 else -1 := by
  fin_cases i <;> fin_cases j <;>
    simp [pair, N, J4, m, e, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

/-- `e_i + e_j = m_k + m_l` whenever `i,j,k,l` are the four labels. -/
theorem sum_pair (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) : e i + e j = m k + m l := by
  ext x
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases x <;>
    simp_all [m, e, w] <;> norm_num

theorem two_m_int (i j : Fin 4) : ∃ z : ℤ, (2 : ℚ) * m i j = z := by
  fin_cases i <;> fin_cases j <;> simp [m, e, w] <;> norm_num <;> exact ⟨_, rfl⟩

theorem m_not_int (i j : Fin 4) : ¬ ∃ z : ℤ, m i j = z := by
  rintro ⟨z, hz⟩
  have : (2 : ℚ) * m i j = 2 * z := by rw [hz]
  fin_cases i <;> fin_cases j <;> simp [m, e, w] at this <;>
    first
    | (have h1 : (1 : ℚ) = 2 * z := by linarith
       have h2 : (1 : ℤ) = 2 * z := by exact_mod_cast h1
       omega)
    | (have h1 : (-1 : ℚ) = 2 * z := by linarith
       have h2 : (-1 : ℤ) = 2 * z := by exact_mod_cast h1
       omega)

/-! ### Space-time coordinates -/

/-- Space part of link `j`. -/
def s : Fin 4 → Fin 3 → ℚ :=
  ![![1/2, 1/2, 1/2], ![1/2, -1/2, -1/2], ![-1/2, 1/2, -1/2], ![-1/2, -1/2, 1/2]]

def tt (a : V) : ℚ := ∑ j, a j
def xx (a : V) : Fin 3 → ℚ := fun k => ∑ j, a j * s j k

theorem X_e (j : Fin 4) : tt (e j) = 1 ∧ xx (e j) = s j := by
  refine ⟨?_, ?_⟩
  · fin_cases j <;> simp [tt, e, Fin.sum_univ_four]
  · ext k; fin_cases j <;> fin_cases k <;> simp [xx, e, s, Fin.sum_univ_four]

theorem X_m (i : Fin 4) : tt (m i) = 1 ∧ xx (m i) = fun k => - s i k := by
  refine ⟨?_, ?_⟩
  · fin_cases i <;> simp [tt, m, e, w, Fin.sum_univ_four] <;> norm_num
  · ext k; fin_cases i <;> fin_cases k <;> simp [xx, m, e, w, s, Fin.sum_univ_four] <;> norm_num

theorem Q_M_eq (a : V) :
    a ⬝ᵥ (N *ᵥ a) = ∑ k, (xx a k)^2 - (3/4) * (tt a)^2 := by
  simp [N, J4, xx, tt, s, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.one_apply]
  ring

/-- The form in `(t, x)`: a sum over the three axes of `x² - t²/4`. -/
def QM (t : ℚ) (x : Fin 3 → ℚ) : ℚ := ∑ k, ((x k)^2 - t^2/4)

theorem Q_M_axes (a : V) : a ⬝ᵥ (N *ᵥ a) = QM (tt a) (xx a) := by
  rw [Q_M_eq]; simp [QM, Fin.sum_univ_three]; ring

/-! ### Tight frame -/

theorem frame_sum (k l : Fin 3) : ∑ j, s j k * s j l = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;> simp [s, Fin.sum_univ_four] <;> norm_num

theorem frame_zero (k : Fin 3) : ∑ j, s j k = 0 := by
  fin_cases k <;> simp [s, Fin.sum_univ_four] <;> norm_num

theorem s_norm (j : Fin 4) : ∑ k, (s j k)^2 = 3/4 := by
  fin_cases j <;> simp [s, Fin.sum_univ_three] <;> norm_num

theorem s_dot (i j : Fin 4) (h : i ≠ j) : ∑ k, s i k * s j k = -1/4 := by
  fin_cases i <;> fin_cases j <;> simp_all [s, Fin.sum_univ_three] <;> norm_num

/-! ### The eight-link scattering, on `Fin 4 ⊕ Fin 4` -/

abbrev W8 := Fin 4 ⊕ Fin 4

def J8 : Matrix W8 W8 ℚ := Matrix.of fun _ _ => 1
def scatter8 : Matrix W8 W8 ℚ := (1/4 : ℚ) • J8 - 1

theorem scatter8_sq : scatter8 * scatter8 = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    simp [scatter8, J8, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type,
      Fin.sum_univ_four] <;> norm_num

/-- Minus the reflection in the all-ones vector (standard dot product, `u.u = 8`). -/
theorem scatter8_eq_neg_reflection :
    scatter8 = -(1 - (2/8 : ℚ) • Matrix.vecMulVec (fun _ : W8 => (1:ℚ)) (fun _ => 1)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [scatter8, J8, Matrix.vecMulVec, Matrix.one_apply] <;> norm_num

/-- `Φ`: first four basis vectors to `e_i`, last four to `m_i`. -/
def Phi : Matrix (Fin 4) W8 ℚ := Matrix.of fun j c => Sum.elim (fun i => e i j) (fun i => m i j) c

theorem Phi_scatter8 : Phi * scatter8 = S * Phi := by
  ext j c
  rcases c with c | c <;> fin_cases j <;> fin_cases c <;>
    simp [Phi, scatter8, J8, S, J4, e, m, w, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_sum_type, Fin.sum_univ_four] <;> norm_num

def S2 : Matrix W8 W8 ℚ := Matrix.fromBlocks S 0 0 S
def K : Matrix W8 W8 ℚ :=
  Matrix.fromBlocks ((-1/4 : ℚ) • J4) ((1/4 : ℚ) • J4) ((1/4 : ℚ) • J4) ((-1/4 : ℚ) • J4)

theorem scatter8_split : scatter8 - S2 = K := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    simp [scatter8, S2, K, J8, J4, S, Matrix.fromBlocks, Matrix.one_apply] <;> norm_num

def H4 : Matrix (Fin 4) (Fin 4) ℚ :=
  (1/2 : ℚ) • !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

theorem H4_symm : H4ᵀ = H4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H4]

theorem H4_sq : H4 * H4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num

theorem S_eq_H4 : S = H4 * Matrix.diagonal ![1, -1, -1, -1] * H4 := by
  have hd : Matrix.diagonal ![(1:ℚ), -1, -1, -1] = !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, J4, H4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-! ### The wave form -/

def QL (a : V) : ℚ := ∑ k, (xx a k)^2 - (1/4) * (tt a)^2

theorem QL_e (i : Fin 4) : QL (e i) = 1/2 := by
  fin_cases i <;> simp [QL, tt, xx, e, s, Fin.sum_univ_four, Fin.sum_univ_three] <;> norm_num

/-- Table: `X(e_i+e_j) = (2, v)` with `v` a unit axis vector; `Q_L = 0`. -/
theorem QL_pair (i j : Fin 4) (h : i ≠ j) : QL (e i + e j) = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [QL, tt, xx, e, s, Fin.sum_univ_four,
    Fin.sum_univ_three] <;> norm_num

theorem X_pair01 : tt (e 0 + e 1) = 2 ∧ xx (e 0 + e 1) = ![1, 0, 0] := by
  refine ⟨?_, ?_⟩
  · simp [tt, e, Fin.sum_univ_four]; norm_num
  · ext k; fin_cases k <;> simp [xx, e, s, Fin.sum_univ_four] <;> norm_num
theorem X_pair02 : tt (e 0 + e 2) = 2 ∧ xx (e 0 + e 2) = ![0, 1, 0] := by
  refine ⟨?_, ?_⟩
  · simp [tt, e, Fin.sum_univ_four]; norm_num
  · ext k; fin_cases k <;> simp [xx, e, s, Fin.sum_univ_four] <;> norm_num
theorem X_pair03 : tt (e 0 + e 3) = 2 ∧ xx (e 0 + e 3) = ![0, 0, 1] := by
  refine ⟨?_, ?_⟩
  · simp [tt, e, Fin.sum_univ_four]; norm_num
  · ext k; fin_cases k <;> simp [xx, e, s, Fin.sum_univ_four] <;> norm_num
theorem X_pair12 : tt (e 1 + e 2) = 2 ∧ xx (e 1 + e 2) = ![0, 0, -1] := by
  refine ⟨?_, ?_⟩
  · simp [tt, e, Fin.sum_univ_four]; norm_num
  · ext k; fin_cases k <;> simp [xx, e, s, Fin.sum_univ_four] <;> norm_num
theorem X_pair13 : tt (e 1 + e 3) = 2 ∧ xx (e 1 + e 3) = ![0, -1, 0] := by
  refine ⟨?_, ?_⟩
  · simp [tt, e, Fin.sum_univ_four]; norm_num
  · ext k; fin_cases k <;> simp [xx, e, s, Fin.sum_univ_four] <;> norm_num
theorem X_pair23 : tt (e 2 + e 3) = 2 ∧ xx (e 2 + e 3) = ![-1, 0, 0] := by
  refine ⟨?_, ?_⟩
  · simp [tt, e, Fin.sum_univ_four]; norm_num
  · ext k; fin_cases k <;> simp [xx, e, s, Fin.sum_univ_four] <;> norm_num

theorem X_em (i : Fin 4) : tt (e i + m i) = 2 ∧ xx (e i + m i) = 0 := by
  refine ⟨?_, ?_⟩
  · fin_cases i <;> simp [tt, m, e, w, Fin.sum_univ_four] <;> norm_num
  · ext k; fin_cases i <;> fin_cases k <;> simp [xx, m, e, w, s, Fin.sum_univ_four] <;> norm_num

theorem QL_em (i : Fin 4) : QL (e i + m i) = -1 := by
  obtain ⟨h1, h2⟩ := X_em i
  simp [QL, h1, h2]; norm_num

theorem QL_w : QL w = -4 := by
  simp [QL, tt, xx, w, s, Fin.sum_univ_four, Fin.sum_univ_three]; norm_num

theorem QL_eq_QM (a : V) : QL a = a ⬝ᵥ (N *ᵥ a) + (1/2) * (tt a)^2 := by
  rw [Q_M_eq]; simp [QL]; ring

/-! ### `S = w0 * g` -/

def w0 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun j i => if j = Fin.rev i then 1 else 0
def g : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun j i => m (Fin.rev i) j

theorem S_eq_w0_g : S = w0 * g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, J4, w0, g, m, e, w, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply,
      Fin.rev] <;> norm_num

end Physics.SpaceTime.MirrorLinks
