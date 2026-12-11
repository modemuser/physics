import Physics.Billiard.Ten
import Physics.Stack.Nine
import Physics.Stack.MovedFrame
import Mathlib

/-!
# A place is a root one level up

**Records:** CRY-241, CRY-265, CRY-267, CRY-268
**Shows:**
- Shown (all proofs; the finite checks are `simp` and `ring` on 8 and 10 coordinates, with the cases of the eight nodes; no `decide` on a table larger than 10 x 10).**
- `form_apply`: the web's form of two vectors is `pair (xpart v) (xpart w) - (level v * frame w + level w * frame v)`: E8's form on the E8 parts minus a plane `ab`.
- THE PLACES ARE ROOTS (`place_isRoot`; textbook in kind: E10's lattice is E8's plus a hyperbolic plane and its real roots are its vectors of square two, Kac): for EVERY whole vector `x` of E8's lattice (not only for the 240 roots), `place x` is a root of the web, in the sense of `Ten`: it is in the orbit of the ten.
- ONE PLACE FOR EACH VECTOR, AND ITS FRAME (`levelOne_length_two_iff`, `place_unique`, `levelOne_bij`): a web vector at level one with E8 part `x` and frame `n` has length two exactly when `pair x x = 2 (n + 1)`, i.e.
- THE PLACE POINTS AT ITS MOVED FRAME (`place_pairs_stack`, `perp_set`, `moved_root`, `place_perp_moved`): for any E8 part `alpha` and any frame `m`, `form (place x) (mk alpha 0 m) = pair alpha x - m`.
**Does not show:**
- E8 and the model's order of nodes; the web's diagram (as in `Ten`: textbook T(2,3,7); model runs 692 and 693 are data); the words "place" and "a root one level up" as a picture of (a reading, CRY-230); "moved frame" as a place's table (CRY-129, a reading).
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Stack.PlaceIsARoot

open Physics.E8.Storeys Matrix

local notation "pair" => Physics.E8.Roof.pair

/-! ## 0. Coordinates -/

/-- **Put in (a name).** The web vector with E8 part `x`, level `l` and frame `f`. -/
def mk (x : Fin 8 → ℤ) (l f : ℤ) : Fin 10 → ℤ :=
  ![x 0 + 2 * (f + l), x 1 + 3 * (f + l), x 2 + 4 * (f + l), x 3 + 6 * (f + l),
    x 4 + 5 * (f + l), x 5 + 4 * (f + l), x 6 + 3 * (f + l), x 7 + 2 * (f + l), f + l, l]

theorem xpart_mk (x : Fin 8 → ℤ) (l f : ℤ) : Physics.Billiard.Ten.xpart (mk x l f) = x := by
  funext i
  fin_cases i <;> simp [Physics.Billiard.Ten.xpart, mk] <;> omega

theorem level_mk (x : Fin 8 → ℤ) (l f : ℤ) : Physics.Billiard.Ten.level (mk x l f) = l := by
  simp [Physics.Billiard.Ten.level, mk]

theorem frame_mk (x : Fin 8 → ℤ) (l f : ℤ) : Physics.Billiard.Ten.frame (mk x l f) = f := by
  simp [Physics.Billiard.Ten.frame, mk]

/-- Every web vector is some `mk`. -/
theorem eta (v : Fin 10 → ℤ) : mk (Physics.Billiard.Ten.xpart v) (Physics.Billiard.Ten.level v) (Physics.Billiard.Ten.frame v) = v := by
  funext i
  fin_cases i <;> simp [mk, Physics.Billiard.Ten.xpart, Physics.Billiard.Ten.level, Physics.Billiard.Ten.frame] <;> omega

theorem pair_eq_lit (x y : Fin 8 → ℤ) : pair x y = x ⬝ᵥ (Physics.Billiard.Ten.E8lit *ᵥ y) := by
  unfold Physics.E8.Roof.pair
  rw [Physics.Billiard.Ten.E8lit_eq]

/-- **The web's form in the new coordinates.** -/
theorem form_apply (v w : Fin 10 → ℤ) :
    Physics.Billiard.Ten.form v w = pair (Physics.Billiard.Ten.xpart v) (Physics.Billiard.Ten.xpart w) -
      (Physics.Billiard.Ten.level v * Physics.Billiard.Ten.frame w + Physics.Billiard.Ten.level w * Physics.Billiard.Ten.frame v) := by
  rw [pair_eq_lit]
  simp [Physics.Billiard.Ten.form, Physics.Billiard.Ten.C10, Physics.Billiard.Ten.E8lit, Physics.Billiard.Ten.xpart, Physics.Billiard.Ten.level, Physics.Billiard.Ten.frame, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]
  ring

theorem form_mk (x y : Fin 8 → ℤ) (l m f g : ℤ) :
    Physics.Billiard.Ten.form (mk x l f) (mk y m g) = pair x y - (l * g + m * f) := by
  rw [form_apply, xpart_mk, xpart_mk, level_mk, level_mk, frame_mk, frame_mk]

theorem nrm_mk (x : Fin 8 → ℤ) (l f : ℤ) : Physics.Billiard.Ten.nrm (mk x l f) = pair x x - 2 * (l * f) := by
  unfold Physics.Billiard.Ten.nrm; rw [form_mk]; ring

/-! ## 1. Half the square, and the bilinear pairing -/

/-- Half of `pair x x`, as a polynomial (E8's lattice is even). -/
def hh (x : Fin 8 → ℤ) : ℤ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 - x 0 * x 2 -
    x 2 * x 3 - x 3 * x 1 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 6 * x 7

theorem pair_self (x : Fin 8 → ℤ) : pair x x = 2 * hh x := by
  rw [pair_eq_lit]
  simp [hh, Physics.Billiard.Ten.E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem pair_add_left (a b c : Fin 8 → ℤ) : pair (a + b) c = pair a c + pair b c := by
  simp [Physics.E8.Roof.pair, add_dotProduct]

theorem pair_add_right (a b c : Fin 8 → ℤ) : pair a (b + c) = pair a b + pair a c := by
  simp [Physics.E8.Roof.pair, Matrix.mulVec_add, dotProduct_add]

theorem pair_zero_left (a : Fin 8 → ℤ) : pair 0 a = 0 := by
  simp [Physics.E8.Roof.pair]

theorem pair_zero_right (a : Fin 8 → ℤ) : pair a 0 = 0 := by
  simp [Physics.E8.Roof.pair]

theorem hh_zero : hh 0 = 0 := by simp [hh]

theorem hh_add (x z : Fin 8 → ℤ) : hh (x + z) = hh x + hh z + pair x z := by
  have h1 := pair_self x
  have h2 := pair_self z
  have h3 := pair_self (x + z)
  simp only [pair_add_left, pair_add_right] at h3
  have h4 := Physics.Stack.Nine.pair_comm z x
  linarith

theorem hh_sub (x z : Fin 8 → ℤ) : hh (x - z) = hh x + hh z - pair x z := by
  have h := hh_add (x - z) z
  rw [sub_add_cancel] at h
  have h2 := Physics.Stack.Nine.pair_sub_left x z z
  have h3 := pair_self z
  linarith

theorem hh_refl (j : Fin 8) (y : Fin 8 → ℤ) : hh (refl E8 j y) = hh y := by
  have h := Physics.Stack.Nine.pair_refl j y y
  rw [pair_self, pair_self] at h
  linarith

theorem hh_nonneg (x : Fin 8 → ℤ) : 0 ≤ hh x := by
  have := Physics.Stack.Nine.pair_nonneg x
  rw [pair_self] at this
  omega

theorem hh_eq_zero (x : Fin 8 → ℤ) : hh x = 0 ↔ x = 0 := by
  rw [← Physics.Stack.Nine.pair_eq_zero_iff, pair_self]
  omega

theorem hh_root {x : Fin 8 → ℤ} (h : IsRoot E8 x) : hh x = 1 := by
  have := Physics.Stack.Nine.root_norm_two x h
  rw [pair_self] at this
  omega

theorem root_of_hh {x : Fin 8 → ℤ} (h : hh x = 1) : IsRoot E8 x := by
  apply Physics.Stack.Nine.norm_two_root
  rw [pair_self, h]; norm_num

/-! ## 2. The mirrors in the new coordinates -/

/-- The node `i` of E8 as a node of the web. -/
def nd (i : Fin 8) : Fin 10 := Fin.castLE (by norm_num) i

theorem nd_lt (i : Fin 8) : ((nd i : Fin 10) : ℕ) < 8 := i.2

theorem xpart_sub (v w : Fin 10 → ℤ) : Physics.Billiard.Ten.xpart (v - w) = Physics.Billiard.Ten.xpart v - Physics.Billiard.Ten.xpart w := by
  funext i
  fin_cases i <;> simp [Physics.Billiard.Ten.xpart] <;> ring

theorem xpart_smul (c : ℤ) (v : Fin 10 → ℤ) : Physics.Billiard.Ten.xpart (c • v) = c • Physics.Billiard.Ten.xpart v := by
  funext i
  fin_cases i <;> simp [Physics.Billiard.Ten.xpart] <;> ring

theorem xpart_single (i : Fin 8) : Physics.Billiard.Ten.xpart (Pi.single (nd i) (1 : ℤ)) = Pi.single i 1 := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [Physics.Billiard.Ten.xpart, nd, Pi.single_apply, Fin.castLE]

theorem row_low (i : Fin 8) (v : Fin 10 → ℤ) :
    (Physics.Billiard.Ten.C10 *ᵥ v) (nd i) = (E8 *ᵥ Physics.Billiard.Ten.xpart v) i := by
  rw [Physics.Billiard.Ten.E8lit_eq]
  fin_cases i <;>
    simp [nd, Fin.castLE, Physics.Billiard.Ten.C10, Physics.Billiard.Ten.E8lit, Physics.Billiard.Ten.xpart, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring

theorem xpart_mirror_low (i : Fin 8) (v : Fin 10 → ℤ) :
    Physics.Billiard.Ten.xpart (Physics.Billiard.Ten.mirror (nd i) v) = refl E8 i (Physics.Billiard.Ten.xpart v) := by
  have h : Physics.Billiard.Ten.mirror (nd i) v = v - (Physics.Billiard.Ten.C10 *ᵥ v) (nd i) • Pi.single (nd i) 1 := rfl
  rw [h, xpart_sub, xpart_smul, xpart_single, row_low]
  rfl

/-- **The mirror of a node of E8 turns the E8 part by E8's mirror and leaves level and frame.** -/
theorem mirror_low_mk (i : Fin 8) (x : Fin 8 → ℤ) (l f : ℤ) :
    Physics.Billiard.Ten.mirror (nd i) (mk x l f) = mk (refl E8 i x) l f := by
  have h1 := (Physics.Billiard.Ten.mirror_low (nd i) (nd_lt i) (mk x l f))
  have h2 := xpart_mirror_low i (mk x l f)
  rw [← eta (Physics.Billiard.Ten.mirror (nd i) (mk x l f)), h1.1, h1.2, h2, xpart_mk, level_mk, frame_mk]

theorem xpart_mirror_eight (v : Fin 10 → ℤ) :
    Physics.Billiard.Ten.xpart (Physics.Billiard.Ten.mirror 8 v) = Physics.Billiard.Ten.xpart v - (Physics.Billiard.Ten.xpart v 7 + Physics.Billiard.Ten.level v) • θ := by
  funext j
  fin_cases j <;>
    simp [Physics.Billiard.Ten.xpart, Physics.Billiard.Ten.mirror, Physics.E8.Storeys.refl, Pi.single_apply, Physics.Billiard.Ten.row_eight, Physics.Billiard.Ten.level, θ] <;>
    first | omega | ring

/-- **The closing mirror.** -/
theorem mirror_eight_mk (x : Fin 8 → ℤ) (l f : ℤ) :
    Physics.Billiard.Ten.mirror 8 (mk x l f) = mk (x - (x 7 + l) • θ) l (f + x 7 + l) := by
  have h2 := xpart_mirror_eight (mk x l f)
  have h3 := Physics.Billiard.Ten.mirror_eight_frame (mk x l f)
  have h4 := Physics.Billiard.Ten.mirror_eight_level 8 (by decide) (mk x l f)
  rw [← eta (Physics.Billiard.Ten.mirror 8 (mk x l f)), h2, h3, h4, xpart_mk, level_mk, frame_mk]
  congr 1
  ring

/-- **The tenth mirror exchanges level and frame and leaves the E8 part.** -/
theorem mirror_nine_mk (x : Fin 8 → ℤ) (l f : ℤ) : Physics.Billiard.Ten.mirror 9 (mk x l f) = mk x f l := by
  have h := Physics.Billiard.Ten.mirror_nine (mk x l f)
  rw [← eta (Physics.Billiard.Ten.mirror 9 (mk x l f)), h.1, h.2.1, h.2.2, xpart_mk, level_mk, frame_mk]

theorem refl_add_smul (j : Fin 8) (a b : Fin 8 → ℤ) (c : ℤ) :
    refl E8 j (a + c • b) = refl E8 j a + c • refl E8 j b := by
  simp only [Physics.Stack.Nine.refl_def]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  ext k
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## 3. Shifts of the web are carried by mirrors -/

/-- The reflection of E8 in `β`, acting on the E8 part of a web vector (level and frame kept). -/
def sE (β : Fin 8 → ℤ) (v : Fin 10 → ℤ) : Fin 10 → ℤ :=
  mk (Physics.Billiard.Ten.xpart v - pair (Physics.Billiard.Ten.xpart v) β • β) (Physics.Billiard.Ten.level v) (Physics.Billiard.Ten.frame v)

theorem sE_mk (β : Fin 8 → ℤ) (y : Fin 8 → ℤ) (l f : ℤ) :
    sE β (mk y l f) = mk (y - pair y β • β) l f := by
  simp [sE, xpart_mk, level_mk, frame_mk]

theorem sE_simple (j : Fin 8) (v : Fin 10 → ℤ) :
    sE (Pi.single j (1 : ℤ)) v = Physics.Billiard.Ten.mirror (nd j) v := by
  rw [← eta v, sE_mk, mirror_low_mk, Physics.Stack.Nine.refl_def,
    Physics.Stack.Nine.pair_single_right]

theorem sE_conj (j : Fin 8) (β v : Fin 8 → ℤ) (l f : ℤ) :
    Physics.Billiard.Ten.mirror (nd j) (sE β (Physics.Billiard.Ten.mirror (nd j) (mk v l f))) = sE (refl E8 j β) (mk v l f) := by
  rw [mirror_low_mk, sE_mk, mirror_low_mk, sE_mk, Physics.Stack.Nine.refl_sub_smul,
    Physics.Stack.Nine.refl_refl, Physics.Stack.Nine.pair_refl_left]

theorem sE_isRoot {β : Fin 8 → ℤ} (hβ : IsRoot E8 β) :
    ∀ v, IsRoot Physics.Billiard.Ten.C10 v → IsRoot Physics.Billiard.Ten.C10 (sE β v) := by
  induction hβ with
  | simple j =>
    intro v hv
    rw [sE_simple]
    exact IsRoot.refl (nd j) hv
  | @refl j w _ ih =>
    intro v hv
    have h := sE_conj j w (Physics.Billiard.Ten.xpart v) (Physics.Billiard.Ten.level v) (Physics.Billiard.Ten.frame v)
    rw [eta] at h
    rw [← h]
    exact IsRoot.refl (nd j) (ih _ (IsRoot.refl (nd j) hv))

/-- **The shift by `x` on web vectors** (the Eichler transvection, written in coordinates):
`mk y l f` goes to `mk (y + l x) l (f + pair y x + l hh x)`. -/
def T (x : Fin 8 → ℤ) (v : Fin 10 → ℤ) : Fin 10 → ℤ :=
  mk (Physics.Billiard.Ten.xpart v + Physics.Billiard.Ten.level v • x) (Physics.Billiard.Ten.level v)
    (Physics.Billiard.Ten.frame v + pair (Physics.Billiard.Ten.xpart v) x + Physics.Billiard.Ten.level v * hh x)

theorem T_mk (x y : Fin 8 → ℤ) (l f : ℤ) :
    T x (mk y l f) = mk (y + l • x) l (f + pair y x + l * hh x) := by
  simp [T, xpart_mk, level_mk, frame_mk]

theorem T_zero (v : Fin 10 → ℤ) : T 0 v = v := by
  rw [← eta v, T_mk, smul_zero, add_zero, pair_zero_right, hh_zero]
  simp

theorem T_add_mk (x z y : Fin 8 → ℤ) (l f : ℤ) :
    T x (T z (mk y l f)) = T (x + z) (mk y l f) := by
  rw [T_mk, T_mk, T_mk, hh_add, pair_add_left, pair_add_right,
    Physics.Stack.Nine.pair_smul_left, Physics.Stack.Nine.pair_comm z x]
  have : y + l • z + l • x = y + l • (x + z) := by rw [smul_add]; abel
  rw [this]
  congr 1
  ring

theorem T_add (x z : Fin 8 → ℤ) (v : Fin 10 → ℤ) : T x (T z v) = T (x + z) v := by
  have h := T_add_mk x z (Physics.Billiard.Ten.xpart v) (Physics.Billiard.Ten.level v) (Physics.Billiard.Ten.frame v)
  rw [eta] at h
  exact h

theorem T_conj_mk (j : Fin 8) (β y : Fin 8 → ℤ) (l f : ℤ) :
    Physics.Billiard.Ten.mirror (nd j) (T β (Physics.Billiard.Ten.mirror (nd j) (mk y l f))) = T (refl E8 j β) (mk y l f) := by
  rw [mirror_low_mk, T_mk, mirror_low_mk, T_mk, refl_add_smul, Physics.Stack.Nine.refl_refl,
    Physics.Stack.Nine.pair_refl_left, hh_refl]

theorem T_conj (j : Fin 8) (β : Fin 8 → ℤ) (v : Fin 10 → ℤ) :
    T (refl E8 j β) v = Physics.Billiard.Ten.mirror (nd j) (T β (Physics.Billiard.Ten.mirror (nd j) v)) := by
  have h := T_conj_mk j β (Physics.Billiard.Ten.xpart v) (Physics.Billiard.Ten.level v) (Physics.Billiard.Ten.frame v)
  rw [eta] at h
  exact h.symm

/-- **The shift by the top root is the closing mirror, then E8's mirror in the top root.** -/
theorem T_theta (v : Fin 10 → ℤ) : T θ v = sE θ (Physics.Billiard.Ten.mirror 8 v) := by
  rw [← eta v, mirror_eight_mk, sE_mk, T_mk]
  have hθ : hh θ = 1 := hh_root θ_isRoot
  have e1 : pair (Physics.Billiard.Ten.xpart v - (Physics.Billiard.Ten.xpart v 7 + Physics.Billiard.Ten.level v) • θ) θ =
      Physics.Billiard.Ten.xpart v 7 - (Physics.Billiard.Ten.xpart v 7 + Physics.Billiard.Ten.level v) * 2 := by
    rw [Physics.Stack.Nine.pair_sub_left, Physics.Stack.Nine.pair_smul_left,
      Physics.Stack.Nine.pair_theta, Physics.Stack.Nine.pair_theta_theta]
  have e2 : Physics.Billiard.Ten.xpart v - (Physics.Billiard.Ten.xpart v 7 + Physics.Billiard.Ten.level v) • θ -
      (Physics.Billiard.Ten.xpart v 7 - (Physics.Billiard.Ten.xpart v 7 + Physics.Billiard.Ten.level v) * 2) • θ = Physics.Billiard.Ten.xpart v + Physics.Billiard.Ten.level v • θ := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e1, e2, Physics.Stack.Nine.pair_theta, hθ, mul_one]

/-- **The shift by a root of E8 is a word of the web's mirrors**: it keeps roots. -/
theorem T_isRoot {β : Fin 8 → ℤ} (h : Physics.Stack.Nine.OrbitTheta β) :
    ∀ v, IsRoot Physics.Billiard.Ten.C10 v → IsRoot Physics.Billiard.Ten.C10 (T β v) := by
  induction h with
  | base =>
    intro v hv
    rw [T_theta]
    exact sE_isRoot θ_isRoot _ (IsRoot.refl 8 hv)
  | @step j w _ ih =>
    intro v hv
    rw [T_conj]
    exact IsRoot.refl (nd j) (ih _ (IsRoot.refl (nd j) hv))

/-- The shifts that keep roots. -/
def Preserves (x : Fin 8 → ℤ) : Prop := ∀ v, IsRoot Physics.Billiard.Ten.C10 v → IsRoot Physics.Billiard.Ten.C10 (T x v)

theorem preserves_zero : Preserves 0 := by
  intro v hv
  rw [T_zero]
  exact hv

theorem preserves_add {x z : Fin 8 → ℤ} (hx : Preserves x) (hz : Preserves z) :
    Preserves (x + z) := by
  intro v hv
  rw [← T_add]
  exact hx _ (hz v hv)

theorem preserves_root {β : Fin 8 → ℤ} (h : IsRoot E8 β) : Preserves β :=
  T_isRoot (Physics.Stack.Nine.root_in_orbit β h)

theorem preserves_smul_single (j : Fin 8) (k : ℤ) : Preserves (k • (Pi.single j 1 : Fin 8 → ℤ)) := by
  have e : IsRoot E8 (Pi.single j 1 : Fin 8 → ℤ) := IsRoot.simple j
  have en : Preserves (-(Pi.single j 1 : Fin 8 → ℤ)) := preserves_root (IsRoot.neg cert8.diag e)
  induction k using Int.induction_on with
  | zero =>
    rw [zero_smul]
    exact preserves_zero
  | succ i ih =>
    rw [add_smul, one_smul]
    exact preserves_add ih (preserves_root e)
  | pred i ih =>
    have h : (-(i : ℤ) - 1) • (Pi.single j 1 : Fin 8 → ℤ) =
        (-(i : ℤ)) • (Pi.single j 1 : Fin 8 → ℤ) + -(Pi.single j 1 : Fin 8 → ℤ) := by
      rw [sub_smul, one_smul, sub_eq_add_neg]
    rw [h]
    exact preserves_add ih en

theorem preserves_sum (f : Fin 8 → Fin 8 → ℤ) :
    ∀ s : Finset (Fin 8), (∀ j ∈ s, Preserves (f j)) → Preserves (∑ j ∈ s, f j) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    exact preserves_zero
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact preserves_add (h a (Finset.mem_insert_self a s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- **The shift by every whole vector keeps roots.** -/
theorem preserves_all (x : Fin 8 → ℤ) : Preserves x := by
  have e : x = ∑ j, x j • (Pi.single j 1 : Fin 8 → ℤ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact preserves_sum _ _ (fun j _ => preserves_smul_single j (x j))

/-! ## 4. The places -/

/-- **Put in (a reading, CRY-230; tower status: our reading).** The place of the whole vector `x`:
the web vector at level one with E8 part `x`, whose length is two. -/
def place (x : Fin 8 → ℤ) : Fin 10 → ℤ := mk x 1 (hh x - 1)

theorem xpart_place (x : Fin 8 → ℤ) : Physics.Billiard.Ten.xpart (place x) = x := xpart_mk _ _ _
theorem level_place (x : Fin 8 → ℤ) : Physics.Billiard.Ten.level (place x) = 1 := level_mk _ _ _
theorem frame_place (x : Fin 8 → ℤ) : Physics.Billiard.Ten.frame (place x) = hh x - 1 := frame_mk _ _ _

theorem tenth_eq : Physics.Billiard.Ten.tenth = mk 0 1 (-1) := by
  funext i
  fin_cases i <;> simp [Physics.Billiard.Ten.tenth, mk, Pi.single_apply]

/-- The place of `x` is the tenth node shifted by `x`. -/
theorem place_eq_T (x : Fin 8 → ℤ) : place x = T x Physics.Billiard.Ten.tenth := by
  rw [tenth_eq, T_mk, pair_zero_left]
  have h1 : (0 : Fin 8 → ℤ) + (1 : ℤ) • x = x := by simp
  rw [h1]
  unfold place
  congr 1
  ring

/-- **Every whole vector of E8's lattice is a root of the web one level up.** -/
theorem place_isRoot (x : Fin 8 → ℤ) : IsRoot Physics.Billiard.Ten.C10 (place x) := by
  rw [place_eq_T]
  exact preserves_all x _ (IsRoot.simple 9)

theorem mk_length_two_iff (x : Fin 8 → ℤ) (f : ℤ) : Physics.Billiard.Ten.nrm (mk x 1 f) = 2 ↔ f = hh x - 1 := by
  rw [nrm_mk, pair_self]
  omega

/-- **The frame of a level-one vector of length two.** A web vector at level one with E8 part `x`
and frame `n` has length two exactly when `n = hh x - 1`, i.e. `pair x x = 2 (n + 1)`. -/
theorem levelOne_length_two_iff (v : Fin 10 → ℤ) (h : Physics.Billiard.Ten.level v = 1) :
    Physics.Billiard.Ten.nrm v = 2 ↔ Physics.Billiard.Ten.frame v = hh (Physics.Billiard.Ten.xpart v) - 1 := by
  have e : mk (Physics.Billiard.Ten.xpart v) 1 (Physics.Billiard.Ten.frame v) = v := by
    have := eta v
    rwa [h] at this
  rw [show Physics.Billiard.Ten.nrm v = Physics.Billiard.Ten.nrm (mk (Physics.Billiard.Ten.xpart v) 1 (Physics.Billiard.Ten.frame v)) from congrArg Physics.Billiard.Ten.nrm e.symm]
  exact mk_length_two_iff _ _

/-- **One place for each vector.** A root of the web at level one with E8 part `x` is `place x`. -/
theorem place_unique {x : Fin 8 → ℤ} {v : Fin 10 → ℤ} (hr : IsRoot Physics.Billiard.Ten.C10 v) (hl : Physics.Billiard.Ten.level v = 1)
    (hx : Physics.Billiard.Ten.xpart v = x) : v = place x := by
  have h2 := Physics.Billiard.Ten.root_norm hr
  have hf := (levelOne_length_two_iff v hl).1 h2
  rw [hx] at hf
  have e := eta v
  rw [hl, hf, hx] at e
  exact e.symm

theorem exists_unique_place (x : Fin 8 → ℤ) :
    ∃! v, IsRoot Physics.Billiard.Ten.C10 v ∧ Physics.Billiard.Ten.level v = 1 ∧ Physics.Billiard.Ten.xpart v = x := by
  refine ⟨place x, ⟨place_isRoot x, level_place x, xpart_place x⟩, ?_⟩
  rintro v ⟨h1, h2, h3⟩
  exact place_unique h1 h2 h3

/-- **A place is a root one level up, one for each whole vector of E8's lattice.** -/
theorem levelOne_bij :
    Set.BijOn place Set.univ {v | IsRoot Physics.Billiard.Ten.C10 v ∧ Physics.Billiard.Ten.level v = 1} := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    exact ⟨place_isRoot x, level_place x⟩
  · intro x _ y _ h
    have := congrArg Physics.Billiard.Ten.xpart h
    rwa [xpart_place, xpart_place] at this
  · rintro v ⟨h1, h2⟩
    exact ⟨Physics.Billiard.Ten.xpart v, Set.mem_univ _, (place_unique h1 h2 rfl).symm⟩

/-- **The least frame of a place is -1, at the place of nought only.** -/
theorem place_frame_ge (x : Fin 8 → ℤ) :
    -1 ≤ Physics.Billiard.Ten.frame (place x) ∧ (Physics.Billiard.Ten.frame (place x) = -1 ↔ x = 0) := by
  rw [frame_place]
  have h := hh_nonneg x
  have h2 := hh_eq_zero x
  refine ⟨by omega, ?_⟩
  constructor
  · intro h3
    exact h2.1 (by omega)
  · intro h3
    have := h2.2 h3
    omega

/-! ## 5. A place points at its moved frame -/

theorem mk_single (j : Fin 8) : mk (Pi.single j 1) 0 0 = Pi.single (nd j) (1 : ℤ) := by
  funext i
  fin_cases j <;> fin_cases i <;> simp [mk, nd, Pi.single_apply, Fin.castLE]

/-- The roots of E8, at level nought and frame nought, are roots of the web (the first eight nodes). -/
theorem lvl0_root {ρ : Fin 8 → ℤ} (h : IsRoot E8 ρ) : IsRoot Physics.Billiard.Ten.C10 (mk ρ 0 0) := by
  induction h with
  | simple j =>
    rw [mk_single]
    exact IsRoot.simple _
  | @refl j w _ ih =>
    rw [← mirror_low_mk]
    exact IsRoot.refl (nd j) ih

/-- **A moved frame is made of roots of the web.** For every whole vector `x` and root `α` of E8,
`α` at frame `pair α x` is a root of the web. -/
theorem moved_root {α : Fin 8 → ℤ} (x : Fin 8 → ℤ) (h : IsRoot E8 α) :
    IsRoot Physics.Billiard.Ten.C10 (mk α 0 (pair α x)) := by
  have := preserves_all x _ (lvl0_root h)
  rw [T_mk] at this
  simpa using this

/-- **The pairing of a place with a stack vector.** -/
theorem place_pairs_stack (x α : Fin 8 → ℤ) (m : ℤ) :
    Physics.Billiard.Ten.form (place x) (mk α 0 m) = pair α x - m := by
  unfold place
  rw [form_mk, Physics.Stack.Nine.pair_comm x α]
  ring

/-- Level-nought vectors are `mk`. -/
theorem lvl0_eq (v : Fin 10 → ℤ) (h : Physics.Billiard.Ten.level v = 0) : mk (Physics.Billiard.Ten.xpart v) 0 (Physics.Billiard.Ten.frame v) = v := by
  have := eta v
  rwa [h] at this

/-- **The stack roots at right angles to the place of `x` are exactly its moved frame.** -/
theorem perp_set (x : Fin 8 → ℤ) :
    {v | Physics.Billiard.Ten.level v = 0 ∧ Physics.Billiard.Ten.nrm v = 2 ∧ Physics.Billiard.Ten.form (place x) v = 0} =
      {v | ∃ α, IsRoot E8 α ∧ v = mk α 0 (pair α x)} := by
  ext v
  constructor
  · rintro ⟨hl, hn, hf⟩
    have e := lvl0_eq v hl
    have hn2 : pair (Physics.Billiard.Ten.xpart v) (Physics.Billiard.Ten.xpart v) = 2 := by
      rw [← e, nrm_mk] at hn
      linarith
    have hα : IsRoot E8 (Physics.Billiard.Ten.xpart v) := Physics.Stack.Nine.norm_two_root _ hn2
    refine ⟨Physics.Billiard.Ten.xpart v, hα, ?_⟩
    have hf' : Physics.Billiard.Ten.form (place x) (mk (Physics.Billiard.Ten.xpart v) 0 (Physics.Billiard.Ten.frame v)) = 0 := by
      rw [e]; exact hf
    rw [place_pairs_stack] at hf'
    have h3 : Physics.Billiard.Ten.frame v = pair (Physics.Billiard.Ten.xpart v) x := by omega
    rw [← h3]
    exact e.symm
  · rintro ⟨α, hα, rfl⟩
    refine ⟨level_mk _ _ _, ?_, ?_⟩
    · rw [nrm_mk, Physics.Stack.Nine.root_norm_two α hα]; ring
    · rw [place_pairs_stack]; ring

/-- The ten-vector of a nine-vector: the same numbers, nought on the tenth node. -/
def ext9 (u : Fin 9 → ℤ) : Fin 10 → ℤ := ![u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8, 0]

theorem ext9_ofPair (α : Fin 8 → ℤ) (n : ℤ) :
    ext9 (Physics.Stack.Nine.ofPair α n) = mk α 0 n := by
  funext i
  fin_cases i <;> simp [ext9, Physics.Stack.Nine.ofPair, mk]

theorem ext9_moved (x α : Fin 8 → ℤ) :
    ext9 (Physics.Stack.MovedFrame.moved x α) = mk α 0 (pair α x) := by
  unfold Physics.Stack.MovedFrame.moved
  exact ext9_ofPair _ _

/-- **A place is at right angles to a stack vector exactly when it is in the place's moved frame**
(`MovedFrame.moved`; the sign is the one of `Nine.shiftBy`). -/
theorem place_perp_moved (x α : Fin 8 → ℤ) (m : ℤ) :
    Physics.Billiard.Ten.form (place x) (ext9 (Physics.Stack.Nine.ofPair α m)) = 0 ↔
      ext9 (Physics.Stack.Nine.ofPair α m) = ext9 (Physics.Stack.MovedFrame.moved x α) := by
  rw [ext9_ofPair, ext9_moved, place_pairs_stack]
  constructor
  · intro h
    have : m = pair α x := by omega
    rw [this]
  · intro h
    have := congrArg Physics.Billiard.Ten.frame h
    rw [frame_mk, frame_mk] at this
    omega

/-- **The shift by `x` on the web acts on the stack as `Nine.shiftBy x`.** -/
theorem T_on_stack (x : Fin 8 → ℤ) (u : Fin 9 → ℤ) :
    T x (ext9 u) = ext9 (Physics.Stack.Nine.shiftBy x u) := by
  have e : u = Physics.Stack.Nine.ofPair (Physics.Stack.Nine.wOf u)
      (Physics.Stack.Nine.frameOf u) := (Physics.Stack.Nine.ofPair_wOf u).symm
  rw [e, ext9_ofPair, Physics.Stack.Nine.shiftBy_ofPair, ext9_ofPair, T_mk]
  simp

/-! ## 6. The tenth node and the tenth mirror -/

theorem tenth_is_place_zero : Physics.Billiard.Ten.tenth = place 0 := by
  rw [tenth_eq, place, hh_zero]
  simp

/-- **The tenth mirror carries frame one of the stack onto frame nought of the places.** -/
theorem tenth_mirror_frame_one {α : Fin 8 → ℤ} (h : IsRoot E8 α) :
    IsRoot Physics.Billiard.Ten.C10 (mk α 0 1) ∧ Physics.Billiard.Ten.mirror 9 (mk α 0 1) = place α ∧
      Physics.Billiard.Ten.level (place α) = 1 ∧ Physics.Billiard.Ten.frame (place α) = 0 := by
  have hh1 := hh_root h
  have e : place α = mk α 1 0 := by simp [place, hh1]
  refine ⟨?_, ?_, level_place α, ?_⟩
  · have := IsRoot.refl 9 (place_isRoot α)
    rw [e] at this
    have h2 : Physics.Billiard.Ten.mirror 9 (mk α 1 0) = mk α 0 1 := mirror_nine_mk α 1 0
    rw [← h2]
    exact this
  · rw [e]; exact mirror_nine_mk α 0 1
  · rw [frame_place, hh1]; norm_num

/-- **The second copy of the 240.** The tenth mirror carries the roots of the web at level nought
and frame one (the roots of E8 at frame one of the stack) one to one onto the roots at level one
and frame nought (the places of the roots of E8). -/
theorem tenth_mirror_onto :
    Physics.Billiard.Ten.mirror 9 '' {v | IsRoot Physics.Billiard.Ten.C10 v ∧ Physics.Billiard.Ten.level v = 0 ∧ Physics.Billiard.Ten.frame v = 1} =
      {v | IsRoot Physics.Billiard.Ten.C10 v ∧ Physics.Billiard.Ten.level v = 1 ∧ Physics.Billiard.Ten.frame v = 0} := by
  ext w
  constructor
  · rintro ⟨v, ⟨hr, hl, hf⟩, rfl⟩
    have hn := Physics.Billiard.Ten.root_norm hr
    have e := lvl0_eq v hl
    rw [hf] at e
    have hn2 : pair (Physics.Billiard.Ten.xpart v) (Physics.Billiard.Ten.xpart v) = 2 := by
      rw [← e, nrm_mk] at hn
      linarith
    have hα := Physics.Stack.Nine.norm_two_root _ hn2
    obtain ⟨-, h2, h3, h4⟩ := tenth_mirror_frame_one hα
    rw [← e, h2]
    exact ⟨place_isRoot _, h3, h4⟩
  · rintro ⟨hr, hl, hf⟩
    have hn := Physics.Billiard.Ten.root_norm hr
    have e := eta w
    rw [hl, hf] at e
    have hn2 : pair (Physics.Billiard.Ten.xpart w) (Physics.Billiard.Ten.xpart w) = 2 := by
      rw [← e, nrm_mk] at hn
      linarith
    have hα := Physics.Stack.Nine.norm_two_root _ hn2
    obtain ⟨h1, h2, h3, h4⟩ := tenth_mirror_frame_one hα
    refine ⟨mk (Physics.Billiard.Ten.xpart w) 0 1, ⟨h1, level_mk _ _ _, frame_mk _ _ _⟩, ?_⟩
    have h5 := mirror_nine_mk (Physics.Billiard.Ten.xpart w) 0 1
    rw [h5]
    exact e

/-! ## 7. Two places -/

/-- **Two places: the pairing of their roots.** -/
theorem place_pair_formula (x y : Fin 8 → ℤ) :
    Physics.Billiard.Ten.form (place x) (place y) = 2 - hh (x - y) := by
  unfold place
  rw [form_mk, hh_sub]
  ring

theorem place_pair_two (x y : Fin 8 → ℤ) :
    2 * Physics.Billiard.Ten.form (place x) (place y) = 4 - pair (x - y) (x - y) := by
  rw [place_pair_formula, pair_self]
  ring

/-- **The table** by the square `d = pair (x - y) (x - y)` of the difference. -/
theorem place_pair_table (x y : Fin 8 → ℤ) :
    (pair (x - y) (x - y) = 0 → x = y ∧ Physics.Billiard.Ten.form (place x) (place y) = 2) ∧
    (pair (x - y) (x - y) = 2 → Physics.Billiard.Ten.form (place x) (place y) = 1) ∧
    (pair (x - y) (x - y) = 4 → Physics.Billiard.Ten.form (place x) (place y) = 0) ∧
    (pair (x - y) (x - y) = 6 → Physics.Billiard.Ten.form (place x) (place y) = -1) ∧
    (pair (x - y) (x - y) = 8 → Physics.Billiard.Ten.form (place x) (place y) = -2) := by
  have h := place_pair_two x y
  refine ⟨fun h0 => ⟨?_, by omega⟩, fun h0 => by omega, fun h0 => by omega, fun h0 => by omega,
    fun h0 => by omega⟩
  have := (Physics.Stack.Nine.pair_eq_zero_iff (x - y)).1 h0
  exact sub_eq_zero.1 this

end Physics.Stack.PlaceIsARoot
