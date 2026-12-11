import Mathlib
import TopDown.Einstein.LightConeCounts
import Physics.Billiard.Ten

/-!
# The old map's two light counts are E10's level and frame

**Records:** CRY-041
**Shows:**
- Proves the main results (tenth_eq, image_coords, image_level, image_frame, image_xpart, image_nrm, image_nrm_interval, image_nrm_nR_nL) on the module's objects.
**Does not show:**
- the map itself, and with it which direction is "right": `deltaV` for a step right, `deltaV + tenth` for a step left (the other choice is the tenth mirror of this one, `image_swap`).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.WebIsTheInterval

open Physics.Billiard.Ten TopDown.Einstein.LightConeCounts

/-- **Put in.** The reader's map from a path to a vector of E10: each step right is `deltaV`, each
step left is `deltaV + tenth`. -/
def image (p : List Bool) : Fin 10 → ℤ :=
  (rights p : ℤ) • deltaV + (lefts p : ℤ) • (deltaV + tenth)

theorem tenth_eq : tenth = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  funext i
  fin_cases i <;> simp [tenth, Pi.single_apply]

theorem image_coords (p : List Bool) :
    image p = ![2 * (rights p + lefts p : ℤ), 3 * (rights p + lefts p), 4 * (rights p + lefts p),
      6 * (rights p + lefts p), 5 * (rights p + lefts p), 4 * (rights p + lefts p),
      3 * (rights p + lefts p), 2 * (rights p + lefts p), (rights p + lefts p : ℤ), lefts p] := by
  funext i
  fin_cases i <;> simp [image, deltaV, tenth_eq] <;> ring

theorem image_level (p : List Bool) : level (image p) = lefts p := by
  simp [level, image_coords]

theorem image_frame (p : List Bool) : frame (image p) = rights p := by
  simp [frame, image_coords]

theorem image_xpart (p : List Bool) : xpart (image p) = 0 := by
  funext i
  fin_cases i <;> simp [xpart, image_coords] <;> ring

/-- The length of the image: minus twice the product of the two counts of steps. -/
theorem image_nrm (p : List Bool) : nrm (image p) = -2 * ((rights p : ℤ) * lefts p) := by
  rw [form_eq, image_xpart, image_level, image_frame]
  have : q8 (0 : Fin 8 → ℤ) = 0 := by simp [q8]
  rw [this]; ring

/-- Twice the length is minus the old map's product of its two light-cone counts. -/
theorem image_nrm_interval (p : List Bool) :
    2 * nrm (image p) = -((crossR p : ℤ) * (crossL p : ℤ)) := by
  rw [image_nrm]; unfold crossR crossL; push_cast; ring

/-- The same in the old map's own `nR`, `nL` (density one): the old interval is `-2` times the length. -/
theorem image_nrm_nR_nL (p : List Bool) :
    nR 1 p * nL 1 p = -2 * (nrm (image p) : ℚ) := by
  have h := prod_eq_four 1 1 p
  rw [h, image_nrm]; push_cast; ring

/-- Appending a step right adds `deltaV`. -/
theorem image_snoc_true (p : List Bool) : image (p ++ [true]) = image p + deltaV := by
  simp [image, rights, lefts, List.count_append, add_smul]
  abel

/-- Appending a step left adds `deltaV + tenth`. -/
theorem image_snoc_false (p : List Bool) : image (p ++ [false]) = image p + (deltaV + tenth) := by
  simp [image, rights, lefts, List.count_append, add_smul]
  abel

theorem image_cons_true (p : List Bool) : image (true :: p) = deltaV + image p := by
  simp [image, rights, lefts, add_smul]
  abel

theorem image_cons_false (p : List Bool) : image (false :: p) = (deltaV + tenth) + image p := by
  simp [image, rights, lefts, add_smul]
  abel

/-- The image does not depend on the order of the steps. -/
theorem image_perm {p q : List Bool} (h : p.Perm q) : image p = image q := by
  unfold image rights lefts
  rw [h.count_eq true, h.count_eq false]

/-- Exchanging every step (right for left). -/
def swap (p : List Bool) : List Bool := p.map not

theorem rights_swap (p : List Bool) : rights (swap p) = lefts p := by
  induction p with
  | nil => simp [swap, rights, lefts]
  | cons a q ih =>
    cases a <;> simp_all [swap, rights, lefts]

theorem lefts_swap (p : List Bool) : lefts (swap p) = rights p := by
  induction p with
  | nil => simp [swap, rights, lefts]
  | cons a q ih =>
    cases a <;> simp_all [swap, rights, lefts]

/-- **The tenth mirror of the image is the image of the swapped path.** -/
theorem image_swap (p : List Bool) : mirror 9 (image p) = image (swap p) := by
  rw [image_coords (swap p), lefts_swap, rights_swap, image_coords p]
  funext i
  fin_cases i <;>
    simp [mirror, Physics.E8.Storeys.refl, C10, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The tenth mirror exchanges the two counts: level and frame of the image. -/
theorem image_swap_counts (p : List Bool) :
    level (mirror 9 (image p)) = rights p ∧ frame (mirror 9 (image p)) = lefts p := by
  rw [(mirror_nine (image p)).1, (mirror_nine (image p)).2.1, image_frame, image_level]
  exact ⟨rfl, rfl⟩

/-- At level nought with E8 part nought the length is nought: no interval lives in the stack. -/
theorem level_zero_no_interval {v : Fin 10 → ℤ} (h : level v = 0) (hx : xpart v = 0) :
    nrm v = 0 := by
  rw [level_zero_nrm h, hx]; simp [q8]

/-- A path with no step left: its image is a multiple of `deltaV`, of length nought. -/
theorem image_level_zero {p : List Bool} (h : lefts p = 0) :
    image p = (rights p : ℤ) • deltaV ∧ level (image p) = 0 ∧ nrm (image p) = 0 := by
  refine ⟨?_, by rw [image_level, h]; rfl, ?_⟩
  · simp [image, h]
  · rw [image_nrm, h]; simp

/-- Every vector whose E8 part is nought is `frame • deltaV + level • (deltaV + tenth)`. -/
theorem of_xpart_zero {v : Fin 10 → ℤ} (hx : xpart v = 0) :
    v = frame v • deltaV + level v • (deltaV + tenth) := by
  have e0 := congrFun hx 0
  have e1 := congrFun hx 1
  have e2 := congrFun hx 2
  have e3 := congrFun hx 3
  have e4 := congrFun hx 4
  have e5 := congrFun hx 5
  have e6 := congrFun hx 6
  have e7 := congrFun hx 7
  simp [xpart] at e0 e1 e2 e3 e4 e5 e6 e7
  funext i
  fin_cases i <;> simp [frame, level, deltaV, tenth_eq] <;> omega

/-- The image of `a` steps right then `b` steps left is the vector with frame `a` and level `b`. -/
theorem image_replicate (a b : ℕ) :
    image (List.replicate a true ++ List.replicate b false) =
      (a : ℤ) • deltaV + (b : ℤ) • (deltaV + tenth) := by
  simp [image, rights, lefts, List.count_replicate]

end Mixed.Bridge.WebIsTheInterval
