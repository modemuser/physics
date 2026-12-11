import Mathlib
import Physics.SpaceTime.TwoTimes

/-!
# Shared lines, planes, directions, and `Q(n)` in `S₀` coordinates

**Records:** CRY-902
**Shows:**
- §0 `Q_dir_nonneg`, `Q_dir_le_one_third`: on every nonzero vector `v : Fin 3 → ℝ`, `0 ≤ Q_dir v ≤ 1/3`.
- §1 `k2_shared_line_and_drift`: for any two shared links `i < j` (`Fin 4`), `a = pairCoeff i j a_i a_j` gives `T a = a_i + a_j` and `x a = ((a_i + a_j)/2) • (sv i + sv j) + ((a_i - a_j)/2) • (sv i - sv j)`.
- §2 `k3_shared_plane_and_drift`, `k3_shared_plane_surjective`: for any missing link `l : Fin 4` (three shared links `≠ l`), `a l = 0` gives `x a ⬝ᵥ sv l = -(T a)/4`, every in-plane difference `sv i - sv j` (`i,j ≠ l`) is orthogonal to the body diagonal `sv l` (`norm² = 3/4`, `Q_dir = 1/3`), and.
- §3 `k1_shared_point`: for one shared link `i`, `a r = if r = i then t else 0` moves along `sv i` (`Q_dir = 1/3`).
- §4 `s2Int_eq_two_sv`, `direction_counts_13`, `pairwise_cosSq_values`, `all13_distinct_lines`, `Q_dir_classes`: `s2Int i` is proved equal to `2 * sv i`; the integer canonical classes `cubeDirs`, `faceDirs`, `bodyDirs` have cardinalities `3, 6, 4` (`13` union), pairwise non-collinearity (`u ≠ v → cosSqRat u v < 1`).
**Does not show:**
- The spatial cube-axis assignment `TwoTimes.sv` (`s_0 = ½(1,1,1)`, `s_1 = ½(1,-1,-1)`, `s_2 = ½(-1,1,-1)`, `s_3 = ½(-1,-1,1)`) and the dispersive anisotropy polynomial `Q_dir v = (v₀²v₁² + v₀²v₂² + v₁²v₂²) / |v|⁴` from `spine/predictions-firm.md`.
- Link combinatorics across the 70 kinds in `Fin 8` (formalized separately in `SeventySubStages.lean`).
- Dynamics or arrival-direction phenomenology (cosmic rays).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.SharedLines

open Matrix Finset
open Physics.SpaceTime.TwoTimes (sv T x s_dot sum_s)

noncomputable section

/-- Homogenized direction-dependent anisotropy `Q(n) = n_x² n_y² + n_x² n_z² + n_y² n_z²`
for an unnormalized nonzero vector `v : Fin 3 → ℝ`. -/
def Q_dir (v : Fin 3 → ℝ) : ℝ :=
  (v 0 ^ 2 * v 1 ^ 2 + v 0 ^ 2 * v 2 ^ 2 + v 1 ^ 2 * v 2 ^ 2) / (v ⬝ᵥ v) ^ 2

/-- `Q_dir` is nonnegative for every 3-vector. -/
theorem Q_dir_nonneg (v : Fin 3 → ℝ) : 0 ≤ Q_dir v := by
  unfold Q_dir
  positivity

/-- `Q_dir` never exceeds `1/3` on any nonzero 3-vector. -/
theorem Q_dir_le_one_third (v : Fin 3 → ℝ) (hv : v ⬝ᵥ v ≠ 0) : Q_dir v ≤ 1 / 3 := by
  unfold Q_dir
  have hvpos : 0 < (v ⬝ᵥ v) ^ 2 := sq_pos_of_ne_zero hv
  rw [div_le_div_iff₀ hvpos (by norm_num)]
  have hnorm : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hnorm]
  nlinarith [sq_nonneg (v 0 ^ 2 - v 1 ^ 2), sq_nonneg (v 0 ^ 2 - v 2 ^ 2),
    sq_nonneg (v 1 ^ 2 - v 2 ^ 2)]

/-- Link vector supported on two shared links `i ≠ j` in `Fin 4`. -/
def pairCoeff (i j : Fin 4) (a_i a_j : ℝ) : Fin 4 → ℝ :=
  fun r => if r = i then a_i else if r = j then a_j else 0

/-! ## §1 Two shared links (`k = 2`, 6 pairs): face-diagonal line + cube-axis drift -/

/-- For `k = 2` shared links `i < j`, fixed time `T a` gives a face-diagonal line along `sv i - sv j`
(`Q_dir = 1/4`) orthogonal to the cube-axis drift `sv i + sv j` (`Q_dir = 0`). -/
theorem k2_shared_line_and_drift (i j : Fin 4) (hij : i < j) (a_i a_j : ℝ) :
    let a := pairCoeff i j a_i a_j
    T a = a_i + a_j ∧
    (∀ k : Fin 3, x a k = ((a_i + a_j) / 2) * (sv i k + sv j k) +
      ((a_i - a_j) / 2) * (sv i k - sv j k)) ∧
    (sv i + sv j) ⬝ᵥ (sv i - sv j) = 0 ∧
    (sv i - sv j) ⬝ᵥ (sv i - sv j) = 2 ∧
    (sv i + sv j) ⬝ᵥ (sv i + sv j) = 1 ∧
    Q_dir (sv i - sv j) = 1 / 4 ∧
    Q_dir (sv i + sv j) = 0 := by
  have hne : i ≠ j := ne_of_lt hij
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [T, pairCoeff]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_four]
  · intro k
    simp only [x, pairCoeff]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [Fin.sum_univ_four, sv] <;> ring
  · fin_cases i <;> fin_cases j <;>
      simp_all [dotProduct, Fin.sum_univ_three, sv] <;> norm_num
  · fin_cases i <;> fin_cases j <;>
      simp_all [dotProduct, Fin.sum_univ_three, sv] <;> norm_num
  · fin_cases i <;> fin_cases j <;>
      simp_all [dotProduct, Fin.sum_univ_three, sv] <;> norm_num
  · unfold Q_dir
    fin_cases i <;> fin_cases j <;>
      simp_all [dotProduct, Fin.sum_univ_three, sv] <;> norm_num
  · unfold Q_dir
    fin_cases i <;> fin_cases j <;>
      simp_all [dotProduct, Fin.sum_univ_three, sv] <;> norm_num

/-! ## §2 Three shared links (`k = 3`, 4 triples): body-diagonal-orthogonal 2D plane -/

/-- For `k = 3` shared links (`a l = 0`), the shared set is the 2D `{111}` plane
`x a · sv l = -T a / 4` perpendicular to the body diagonal `sv l` (`Q_dir = 1/3`). -/
theorem k3_shared_plane_and_drift (l : Fin 4) (a : Fin 4 → ℝ) (hal : a l = 0) :
    x a ⬝ᵥ sv l = -(T a) / 4 ∧
    (∀ i j : Fin 4, i ≠ l → j ≠ l → (sv i - sv j) ⬝ᵥ sv l = 0) ∧
    sv l ⬝ᵥ sv l = 3 / 4 ∧
    Q_dir (sv l) = 1 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [x, T, dotProduct]
    fin_cases l <;> simp_all [Fin.sum_univ_three, Fin.sum_univ_four, sv] <;> ring
  · intro i j hi hj
    fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp_all [dotProduct, Fin.sum_univ_three, sv] <;> norm_num
  · fin_cases l <;> simp [dotProduct, Fin.sum_univ_three, sv] <;> norm_num
  · unfold Q_dir
    fin_cases l <;> simp [dotProduct, Fin.sum_univ_three, sv] <;> norm_num

/-- Full 2D plane characterization for `k = 3`: every `(τ, y)` satisfying `y · sv l = -τ / 4`
arises from link coefficients `a` with `a l = 0` and `T a = τ`. -/
theorem k3_shared_plane_surjective (l : Fin 4) (τ : ℝ) (y : Fin 3 → ℝ)
    (hy : y ⬝ᵥ sv l = -τ / 4) :
    ∃ a : Fin 4 → ℝ, a l = 0 ∧ T a = τ ∧ x a = y := by
  refine ⟨fun i => if i = l then 0 else τ / 4 + y ⬝ᵥ sv i, ?_, ?_, ?_⟩
  · simp
  · fin_cases l <;>
      (simp_all [T, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, sv]; linarith)
  · ext k
    fin_cases l <;> fin_cases k <;>
      (simp_all [x, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, sv]; linarith)

/-! ## §3 One shared link (`k = 1`, 4 singletons): point moving along body diagonal -/

/-- For `k = 1` shared link `i`, the shared set is a single point moving along `sv i` (`Q_dir = 1/3`). -/
theorem k1_shared_point (i : Fin 4) (t : ℝ) :
    let a : Fin 4 → ℝ := fun r => if r = i then t else 0
    T a = t ∧ (∀ k : Fin 3, x a k = t * sv i k) ∧ Q_dir (sv i) = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;> simp [T]
  · intro k; fin_cases i <;> fin_cases k <;> simp [x, sv]
  · unfold Q_dir; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, sv] <;> norm_num

/-! ## §4 Exact direction census (3 + 6 + 4 = 13 unoriented lines), `Q_dir`, and pairwise angles -/

/-- Canonical unoriented integer representative of a cube direction (normalized up to `±1`). -/
def canonDir (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  if v 0 > 0 ∨ (v 0 = 0 ∧ (v 1 > 0 ∨ (v 1 = 0 ∧ v 2 > 0))) then v else -v

/-- The 4 tetrahedral direction vectors scaled by `2` (all integer `±1` entries). -/
def s2Int : Fin 4 → Fin 3 → ℤ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- Integer representation equality: `s2Int i = 2 • sv i`. -/
theorem s2Int_eq_two_sv (i : Fin 4) (k : Fin 3) :
    (s2Int i k : ℝ) = 2 * sv i k := by
  fin_cases i <;> fin_cases k <;> simp [s2Int, sv] <;> norm_num

/-- The 3 canonical cube-axis unoriented integer directions (`sv i + sv j`). -/
def cubeDirs : Finset (Fin 3 → ℤ) :=
  ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 < p.2).image
    fun p => canonDir (s2Int p.1 + s2Int p.2)

/-- The 6 canonical face-diagonal unoriented integer directions (`sv i - sv j`). -/
def faceDirs : Finset (Fin 3 → ℤ) :=
  ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 < p.2).image
    fun p => canonDir (s2Int p.1 - s2Int p.2)

/-- The 4 canonical body-diagonal unoriented integer directions (`sv l`). -/
def bodyDirs : Finset (Fin 3 → ℤ) :=
  (Finset.univ : Finset (Fin 4)).image fun l => canonDir (s2Int l)

/-- Exact cardinalities of the unoriented directions: `3 + 6 + 4 = 13`. -/
theorem direction_counts_13 :
    cubeDirs.card = 3 ∧
    faceDirs.card = 6 ∧
    bodyDirs.card = 4 ∧
    (cubeDirs ∪ faceDirs ∪ bodyDirs).card = 13 := by
  decide

/-- Integer Euclidean dot product on `Fin 3 → ℤ`. -/
def dotInt (u v : Fin 3 → ℤ) : ℤ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Rational squared cosine between two integer directions. -/
def cosSqRat (u v : Fin 3 → ℤ) : ℚ :=
  (dotInt u v : ℚ) ^ 2 / ((dotInt u u : ℚ) * (dotInt v v : ℚ))

/-- Integer cross-multiplied predicate `(u · v)^2 * den = num * |u|^2 |v|^2`. -/
abbrev cosSqIs (u v : Fin 3 → ℤ) (num den : ℤ) : Prop :=
  dotInt u v ^ 2 * den = num * (dotInt u u * dotInt v v)

private lemma dir_norms_pos_cube : ∀ u ∈ cubeDirs, 0 < dotInt u u := by decide

private lemma dir_norms_pos_face : ∀ u ∈ faceDirs, 0 < dotInt u u := by decide

private lemma dir_norms_pos_body : ∀ u ∈ bodyDirs, 0 < dotInt u u := by decide

private lemma dir_norms_pos :
    ∀ u ∈ cubeDirs ∪ faceDirs ∪ bodyDirs, 0 < dotInt u u := by
  intro u hu
  rcases Finset.mem_union.mp hu with hcf | hb
  · rcases Finset.mem_union.mp hcf with hc | hf
    · exact dir_norms_pos_cube u hc
    · exact dir_norms_pos_face u hf
  · exact dir_norms_pos_body u hb

private lemma cosSqIs_to_rat {u v : Fin 3 → ℤ} {num den : ℤ}
    (hu : 0 < dotInt u u) (hv : 0 < dotInt v v) (hd : den ≠ 0)
    (h : cosSqIs u v num den) : cosSqRat u v = (num : ℚ) / (den : ℚ) := by
  unfold cosSqRat
  unfold cosSqIs at h
  have huq : (dotInt u u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hu)
  have hvq : (dotInt v v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hv)
  have hdq : (den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  rw [div_eq_div_iff (mul_ne_zero huq hvq) hdq]
  exact_mod_cast h

/-- Every pair of distinct representatives in the 13 directions spans a distinct 1D line (`cos² θ < 1`). -/
theorem all13_distinct_lines :
    ∀ u ∈ cubeDirs ∪ faceDirs ∪ bodyDirs, ∀ v ∈ cubeDirs ∪ faceDirs ∪ bodyDirs,
      u ≠ v → cosSqRat u v < 1 := by
  intro u hu v hv hne
  have huq : (0 : ℚ) < dotInt u u := by exact_mod_cast dir_norms_pos u hu
  have hvq : (0 : ℚ) < dotInt v v := by exact_mod_cast dir_norms_pos v hv
  unfold cosSqRat
  rw [div_lt_one (mul_pos huq hvq)]
  have h :
      ∀ x ∈ cubeDirs ∪ faceDirs ∪ bodyDirs, ∀ y ∈ cubeDirs ∪ faceDirs ∪ bodyDirs,
        x ≠ y → dotInt x y ^ 2 < dotInt x x * dotInt y y := by decide
  exact_mod_cast h u hu v hv hne

private theorem pairwise_cosSqIs_values :
    (∀ u ∈ cubeDirs, ∀ v ∈ cubeDirs, cosSqIs u v 0 1 ∨ cosSqIs u v 1 1) ∧
    (∀ u ∈ faceDirs, ∀ v ∈ faceDirs, cosSqIs u v 0 1 ∨ cosSqIs u v 1 4 ∨ cosSqIs u v 1 1) ∧
    (∀ u ∈ bodyDirs, ∀ v ∈ bodyDirs, cosSqIs u v 1 9 ∨ cosSqIs u v 1 1) ∧
    (∀ u ∈ cubeDirs, ∀ v ∈ faceDirs, cosSqIs u v 0 1 ∨ cosSqIs u v 1 2) ∧
    (∀ u ∈ cubeDirs, ∀ v ∈ bodyDirs, cosSqIs u v 1 3) ∧
    (∀ u ∈ faceDirs, ∀ v ∈ bodyDirs, cosSqIs u v 0 1 ∨ cosSqIs u v 2 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Exact pairwise squared cosines across all canonical direction classes (`0, 1/9, 1/4, 1/3, 1/2, 2/3, 1`). -/
theorem pairwise_cosSq_values :
    (∀ u ∈ cubeDirs, ∀ v ∈ cubeDirs, cosSqRat u v = 0 ∨ cosSqRat u v = 1) ∧
    (∀ u ∈ faceDirs, ∀ v ∈ faceDirs, cosSqRat u v = 0 ∨ cosSqRat u v = 1/4 ∨ cosSqRat u v = 1) ∧
    (∀ u ∈ bodyDirs, ∀ v ∈ bodyDirs, cosSqRat u v = 1/9 ∨ cosSqRat u v = 1) ∧
    (∀ u ∈ cubeDirs, ∀ v ∈ faceDirs, cosSqRat u v = 0 ∨ cosSqRat u v = 1/2) ∧
    (∀ u ∈ cubeDirs, ∀ v ∈ bodyDirs, cosSqRat u v = 1/3) ∧
    (∀ u ∈ faceDirs, ∀ v ∈ bodyDirs, cosSqRat u v = 0 ∨ cosSqRat u v = 2/3) := by
  have hc_pos := dir_norms_pos_cube
  have hf_pos := dir_norms_pos_face
  have hb_pos := dir_norms_pos_body
  have ⟨hcc, hff, hbb, hcf, hcb, hfb⟩ := pairwise_cosSqIs_values
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    rcases hcc u hu v hv with h | h
    · left; simpa using cosSqIs_to_rat (hc_pos u hu) (hc_pos v hv) (by norm_num) h
    · right; simpa using cosSqIs_to_rat (hc_pos u hu) (hc_pos v hv) (by norm_num) h
  · intro u hu v hv
    rcases hff u hu v hv with h | h | h
    · left; simpa using cosSqIs_to_rat (hf_pos u hu) (hf_pos v hv) (by norm_num) h
    · right; left; simpa using cosSqIs_to_rat (hf_pos u hu) (hf_pos v hv) (by norm_num) h
    · right; right; simpa using cosSqIs_to_rat (hf_pos u hu) (hf_pos v hv) (by norm_num) h
  · intro u hu v hv
    rcases hbb u hu v hv with h | h
    · left; simpa using cosSqIs_to_rat (hb_pos u hu) (hb_pos v hv) (by norm_num) h
    · right; simpa using cosSqIs_to_rat (hb_pos u hu) (hb_pos v hv) (by norm_num) h
  · intro u hu v hv
    rcases hcf u hu v hv with h | h
    · left; simpa using cosSqIs_to_rat (hc_pos u hu) (hf_pos v hv) (by norm_num) h
    · right; simpa using cosSqIs_to_rat (hc_pos u hu) (hf_pos v hv) (by norm_num) h
  · intro u hu v hv
    simpa using cosSqIs_to_rat (hc_pos u hu) (hb_pos v hv) (by norm_num) (hcb u hu v hv)
  · intro u hu v hv
    rcases hfb u hu v hv with h | h
    · left; simpa using cosSqIs_to_rat (hf_pos u hu) (hb_pos v hv) (by norm_num) h
    · right; simpa using cosSqIs_to_rat (hf_pos u hu) (hb_pos v hv) (by norm_num) h

private abbrev QIs (u : Fin 3 → ℤ) (num den : ℤ) : Prop :=
  (u 0 ^ 2 * u 1 ^ 2 + u 0 ^ 2 * u 2 ^ 2 + u 1 ^ 2 * u 2 ^ 2) * den = num * (dotInt u u) ^ 2

private theorem QIs_classes :
    (∀ u ∈ cubeDirs, QIs u 0 1) ∧
    (∀ u ∈ faceDirs, QIs u 1 4) ∧
    (∀ u ∈ bodyDirs, QIs u 1 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `Q_dir` evaluated on the integer representatives equals `0`, `1/4`, and `1/3` respectively. -/
theorem Q_dir_classes :
    (∀ u ∈ cubeDirs, Q_dir (fun k => (u k : ℝ)) = 0) ∧
    (∀ u ∈ faceDirs, Q_dir (fun k => (u k : ℝ)) = 1 / 4) ∧
    (∀ u ∈ bodyDirs, Q_dir (fun k => (u k : ℝ)) = 1 / 3) := by
  have ⟨hqc, hqf, hqb⟩ := QIs_classes
  have to_Q : ∀ (u : Fin 3 → ℤ) (hu : 0 < dotInt u u) (num den : ℤ) (hd : den ≠ 0),
      QIs u num den → Q_dir (fun k => (u k : ℝ)) = (num : ℝ) / (den : ℝ) := by
    intro u hu num den hd hq
    unfold Q_dir
    have hdot : ((fun k => (u k : ℝ)) ⬝ᵥ fun k => (u k : ℝ)) = (dotInt u u : ℝ) := by
      simp [dotProduct, dotInt, Fin.sum_univ_three]
    rw [hdot]
    have hposR : ((dotInt u u : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr (ne_of_gt hu))
    have hdR : (den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    rw [div_eq_div_iff hposR hdR]
    unfold QIs at hq
    dsimp only
    exact_mod_cast hq
  refine ⟨?_, ?_, ?_⟩
  · intro u hu; simpa using to_Q u (dir_norms_pos_cube u hu) 0 1 (by norm_num) (hqc u hu)
  · intro u hu; simpa using to_Q u (dir_norms_pos_face u hu) 1 4 (by norm_num) (hqf u hu)
  · intro u hu; simpa using to_Q u (dir_norms_pos_body u hu) 1 3 (by norm_num) (hqb u hu)

end

end Physics.SpaceTime.SharedLines