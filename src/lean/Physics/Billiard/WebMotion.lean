import Physics.Billiard.Ten
import Mathlib

/-!
# Motion, two-body split, inside vectors, and Lehmer's turn on the web (E10)

**Records:** CRY-089, CRY-265, CRY-266, CRY-270, CRY-271, CRY-272, CRY-292
**Shows:**
- §1 Bilinear form and light-front motion identities (`CRY-266`): `form_bilin`, `newton_form`, `newton_form_rat`, `einstein_form`, `M2_mirror`, `M2_root`, `smallest_body_props`.
- §2 Two-body reduced-level frame split (`CRY-270`): `two_body_frame_split_int`, `two_body_frame_split_rat`.
- §3 Universal level-1 inside-vector theorem (`CRY-272`): `no_opposite_level_root_split`, `level_one_root_split_unique`.
- §4 Stack-shift commutativity (`CRY-271`), full E10 9-mirror day (`CRY-265`), and Lehmer's degree-10 polynomial for `M10` (`CRY-265`): `shiftBy_nrm`, `shiftBy_commute`, `M_F_mulVec_eq`, `M_G9_mulVec_eq`, `M_G10_mulVec_eq`, `day9_action`, `M10_lehmer`.
**Does not show:**
- `C10`: the ten-node Cartan matrix from `Physics.Ten`.
- The bipartite half-step order: `F` = nodes `{2, 3, 5, 7, 9}` (0-based `{1, 2, 4, 6, 8}`), `G9` = nodes `{1, 4, 6, 8}` (0-based `{0, 3, 5, 7}`), and `G10` = `G9` together with node 10 (0-based `9`), with `F` first (`M_dayStep = M_G9 * M_F`, `M10 = M_G10 * M_F`). **Textbook vs model's own.**
- Textbook: light-front identities rewriting any `(9, 1)` quadratic form as Newton and Einstein forms (`newton_form`, `einstein_form`), the two-body reduced-mass frame split (`two_body_frame_split_int`, `two_body_frame_split_rat`), abelian lattice shifts (`shiftBy_commute`, `shiftBy_nrm`), and Lehmer's degree-10.
- model's own: extending the 9-mirror day vector `Tday = (1, 0, 0, 3, 0, 2, 0, 1)` to arbitrary web level `L : ℤ` (`day9_action`), showing the smallest body `(0, 1, 1)` is moved only by the closing mirror (`smallest_body_props`), and the universal integer proof that every level-1 inside vector splits into norm-2 vectors.
**Rests on:** none (mathematics only)
-/

namespace Physics.Billiard.WebMotion

open Physics.E8.Storeys Matrix Physics.Billiard.Ten

/-! ## §1 Bilinear pairing and light-front motion identities (CRY-266) -/

/-- E8's symmetric bilinear pairing on eight integer coordinates. -/
def pair8 (x y : Fin 8 → ℤ) : ℤ := x ⬝ᵥ (E8lit *ᵥ y)

/-- Minus the ten-node norm: positive on inside vectors (bodies), -2 on roots, 0 on light line. -/
def M2 (v : Fin 10 → ℤ) : ℤ := -nrm v

theorem pair8_self (x : Fin 8 → ℤ) : pair8 x x = q8 x := rfl

theorem pair8_symm (x y : Fin 8 → ℤ) : pair8 x y = pair8 y x := by
  simp [pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem q8_add_smul (a b : ℤ) (x y : Fin 8 → ℤ) :
    q8 (a • x + b • y) = a ^ 2 * q8 x + 2 * a * b * pair8 x y + b ^ 2 * q8 y := by
  simp [q8, pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem q8_add (x y : Fin 8 → ℤ) : q8 (x + y) = q8 x + 2 * pair8 x y + q8 y := by
  simpa using q8_add_smul 1 1 x y

theorem q8_sub_smul (a b : ℤ) (x y : Fin 8 → ℤ) :
    q8 (a • x - b • y) = a ^ 2 * q8 x - 2 * a * b * pair8 x y + b ^ 2 * q8 y := by
  have h : a • x - b • y = a • x + (-b) • y := by
    ext i; simp; ring
  rw [h, q8_add_smul]
  ring

/-- The ten-node bilinear pairing in `(x, L, f)` coordinates. -/
theorem form_bilin (v w : Fin 10 → ℤ) :
    form v w = pair8 (xpart v) (xpart w) - Ten.level v * frame w - frame v * Ten.level w := by
  simp [form, pair8, xpart, Ten.level, frame, C10, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem nrm_add (v w : Fin 10 → ℤ) : nrm (v + w) = nrm v + 2 * form v w + nrm w := by
  simp [nrm, form, C10, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem xpart_add (v w : Fin 10 → ℤ) : xpart (v + w) = xpart v + xpart w := by
  ext i
  fin_cases i <;> simp [xpart] <;> ring

theorem level_add (v w : Fin 10 → ℤ) : level (v + w) = level v + level w := rfl

theorem frame_add (v w : Fin 10 → ℤ) : frame (v + w) = frame v + frame w := by
  simp [frame]; ring

/-- **Newton's form (cleared of denominators):** `2 * L * f = x^2 + M^2` for every web vector. -/
theorem newton_form (v : Fin 10 → ℤ) :
    2 * level v * frame v = q8 (xpart v) + M2 v := by
  have h := form_eq v
  unfold M2
  linarith

/-- **Newton's form over `ℚ`:** `f = (x^2 + M^2) / (2 * L)` whenever `L ≠ 0`. -/
theorem newton_form_rat {v : Fin 10 → ℤ} (hL : (level v : ℚ) ≠ 0) :
    (frame v : ℚ) = ((q8 (xpart v) : ℚ) + (M2 v : ℚ)) / (2 * (level v : ℚ)) := by
  have h : (2 * (level v : ℚ)) * (frame v : ℚ) = (q8 (xpart v) : ℚ) + (M2 v : ℚ) := by
    exact_mod_cast newton_form v
  have h2L : (2 : ℚ) * (level v : ℚ) ≠ 0 := mul_ne_zero two_ne_zero hL
  exact (eq_div_iff h2L).2 (by linarith)

/-- **Einstein's form:** `(L + f)^2 = 2 * x^2 + (L - f)^2 + 2 * M^2` for every web vector. -/
theorem einstein_form (v : Fin 10 → ℤ) :
    (level v + frame v) ^ 2 = 2 * q8 (xpart v) + (level v - frame v) ^ 2 + 2 * M2 v := by
  have h := newton_form v
  linarith [show (level v + frame v) ^ 2 - (level v - frame v) ^ 2 = 4 * level v * frame v by ring]

/-- Every one of the ten node mirrors keeps `M2`. -/
theorem M2_mirror (i : Fin 10) (v : Fin 10 → ℤ) : M2 (mirror i v) = M2 v := by
  unfold M2 nrm
  rw [mirror_form]

/-- Every real root has `M2 = -2` (outside the light cone; no single root is a body). -/
theorem M2_root {v : Fin 10 → ℤ} (h : IsRoot C10 v) : M2 v = -2 := by
  unfold M2
  rw [root_norm h]

/-- **Smallest body `(0, 1, 1)` (`negVec`):** `x = 0`, `L = 1`, `f = 1`, `M2 = 2`, fixed by all
nine mirrors other than the closing mirror (node 9, index 8), and moved by the closing mirror. -/
theorem smallest_body_props :
    xpart negVec = 0 ∧ level negVec = 1 ∧ frame negVec = 1 ∧ M2 negVec = 2 ∧
      (∀ i : Fin 10, i ≠ 8 → mirror i negVec = negVec) ∧ mirror 8 negVec ≠ negVec := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel⟩
  intro i hi
  fin_cases i
  all_goals first | exact absurd rfl hi | decide +kernel

/-! ## §2 Two-body reduced-level frame split (CRY-270) -/

/-- **Two-body frame split (exact integer form):** for any two norm-2 vectors `v1, v2` of levels
`L1, L2`, the sum of their frames splits into a centre-of-mass term and a reduced-level relative
tilt term minus the two bowl bottoms. -/
theorem two_body_frame_split_int {v1 v2 : Fin 10 → ℤ} (h1 : nrm v1 = 2) (h2 : nrm v2 = 2) :
    2 * level v1 * level v2 * (level v1 + level v2) * (frame v1 + frame v2) =
      level v1 * level v2 * q8 (xpart v1 + xpart v2) +
        q8 (level v2 • xpart v1 - level v1 • xpart v2) -
        2 * (level v1 + level v2) ^ 2 := by
  have e1 : 2 * level v1 * frame v1 = q8 (xpart v1) - 2 := by
    have := form_eq v1; linarith
  have e2 : 2 * level v2 * frame v2 = q8 (xpart v2) - 2 := by
    have := form_eq v2; linarith
  rw [q8_add, q8_sub_smul]
  linear_combination
    level v2 * (level v1 + level v2) * e1 + level v1 * (level v1 + level v2) * e2

/-- **Two-body frame split over `ℚ`:** `f1 + f2 = q8(x1+x2)/(2(L1+L2)) +
(L1*L2/(2(L1+L2))) * q8(x1/L1 - x2/L2) - 1/L1 - 1/L2` whenever `L1, L2, L1 + L2 ≠ 0`. -/
theorem two_body_frame_split_rat {v1 v2 : Fin 10 → ℤ} (h1 : nrm v1 = 2) (h2 : nrm v2 = 2)
    (hL1 : (level v1 : ℚ) ≠ 0) (hL2 : (level v2 : ℚ) ≠ 0)
    (hL12 : (level v1 : ℚ) + (level v2 : ℚ) ≠ 0) :
    (frame v1 : ℚ) + (frame v2 : ℚ) =
      (q8 (xpart v1 + xpart v2) : ℚ) / (2 * ((level v1 : ℚ) + (level v2 : ℚ))) +
        (q8 (level v2 • xpart v1 - level v1 • xpart v2) : ℚ) /
          (2 * (level v1 : ℚ) * (level v2 : ℚ) * ((level v1 : ℚ) + (level v2 : ℚ))) -
        1 / (level v1 : ℚ) - 1 / (level v2 : ℚ) := by
  have hint :
      2 * (level v1 : ℚ) * (level v2 : ℚ) * ((level v1 : ℚ) + (level v2 : ℚ)) *
          ((frame v1 : ℚ) + (frame v2 : ℚ)) =
        (level v1 : ℚ) * (level v2 : ℚ) * (q8 (xpart v1 + xpart v2) : ℚ) +
          (q8 (level v2 • xpart v1 - level v1 • xpart v2) : ℚ) -
          2 * ((level v1 : ℚ) + (level v2 : ℚ)) ^ 2 := by
    exact_mod_cast two_body_frame_split_int h1 h2
  field_simp [hL1, hL2, hL12]
  linarith

/-! ## §3 Universal level-1 inside-vector theorem (CRY-272) -/

/-- Exact integer identity behind the `-k/(k+1) - (k+1)/k > -3` bound: for any two norm-2 vectors
with `level r1 = -k` and `level r2 = k + 1`, `2*k*(k+1)*form r1 r2` is bounded below by
`-2*(k^2 + (k+1)^2)`. -/
private theorem opposite_level_pairing_bound {r1 r2 : Fin 10 → ℤ} {k : ℤ}
    (h1 : nrm r1 = 2) (h2 : nrm r2 = 2) (hL1 : level r1 = -k) (hL2 : level r2 = k + 1) :
    2 * k * (k + 1) * form r1 r2 =
      q8 ((k + 1) • xpart r1 + k • xpart r2) - 2 * (k ^ 2 + (k + 1) ^ 2) := by
  have e1 : -2 * k * frame r1 = q8 (xpart r1) - 2 := by
    have := form_eq r1; rw [hL1] at this; linarith
  have e2 : 2 * (k + 1) * frame r2 = q8 (xpart r2) - 2 := by
    have := form_eq r2; rw [hL2] at this; linarith
  have hb : form r1 r2 = pair8 (xpart r1) (xpart r2) + k * frame r2 - (k + 1) * frame r1 := by
    have := form_bilin r1 r2; rw [hL1, hL2] at this; linarith
  rw [q8_add_smul]
  linear_combination 2 * k * (k + 1) * hb + (k + 1) ^ 2 * e1 + k ^ 2 * e2

private theorem no_neg_first_level {r1 r2 : Fin 10 → ℤ}
    (h1 : nrm r1 = 2) (h2 : nrm r2 = 2)
    (hsum : level r1 + level r2 = 1) (hneg : nrm (r1 + r2) < 0) (hL1 : level r1 < 0) : False := by
  set k : ℤ := -level r1
  have hk : 1 ≤ k := by omega
  have hL1' : level r1 = -k := by omega
  have hL2' : level r2 = k + 1 := by omega
  have hpair_eq := opposite_level_pairing_bound h1 h2 hL1' hL2'
  have hq : 0 ≤ q8 ((k + 1) • xpart r1 + k • xpart r2) := q8_nonneg _
  have hform_lt : form r1 r2 ≤ -3 := by
    have hna := nrm_add r1 r2
    omega
  have hkpos : 0 < k * (k + 1) := by nlinarith
  have hupper : 2 * k * (k + 1) * form r1 r2 ≤ -6 * k * (k + 1) := by nlinarith
  have hlower : -2 * (k ^ 2 + (k + 1) ^ 2) ≤ 2 * k * (k + 1) * form r1 r2 := by linarith
  nlinarith

/-- **Universal level-1 inside-vector theorem (CRY-272):** for EVERY level-1 inside vector `v`
(`level v = 1`, `nrm v < 0`), NO decomposition `v = r1 + r2` into norm-2 vectors can use
opposite-sign levels; every norm-2 pair decomposition is a level-0 stack root plus a level-1
place. -/
theorem no_opposite_level_root_split {v r1 r2 : Fin 10 → ℤ}
    (hL : level v = 1) (hneg : nrm v < 0) (hv : v = r1 + r2)
    (h1 : nrm r1 = 2) (h2 : nrm r2 = 2) :
    (level r1 = 0 ∧ level r2 = 1) ∨ (level r1 = 1 ∧ level r2 = 0) := by
  have hsum : level r1 + level r2 = 1 := by
    rw [← level_add, ← hv]; exact hL
  have hneg' : nrm (r1 + r2) < 0 := by rw [← hv]; exact hneg
  by_cases hlt1 : level r1 < 0
  · exact False.elim (no_neg_first_level h1 h2 hsum hneg' hlt1)
  · by_cases hlt2 : level r2 < 0
    · have hsum2 : level r2 + level r1 = 1 := by omega
      have hneg2 : nrm (r2 + r1) < 0 := by rw [add_comm]; exact hneg'
      exact False.elim (no_neg_first_level h2 h1 hsum2 hneg2 hlt2)
    · omega

/-- Once a level-1 decomposition is ordered as level `0 + 1`, the level-0 part is an E8 root
(`q8 (xpart r1) = 2`), and the level-1 place `r2` and frame `frame r1` are uniquely determined
by `xpart r1`. -/
theorem level_one_root_split_unique {v r1 r2 : Fin 10 → ℤ}
    (hv : v = r1 + r2) (h1 : nrm r1 = 2) (h2 : nrm r2 = 2)
    (hL1 : level r1 = 0) (hL2 : level r2 = 1) :
    q8 (xpart r1) = 2 ∧
      xpart r2 = xpart v - xpart r1 ∧
      2 * frame r2 = q8 (xpart v - xpart r1) - 2 ∧
      frame r1 = frame v - frame r2 := by
  have hq1 : q8 (xpart r1) = 2 := by
    have := form_eq r1; rw [hL1] at this; linarith
  have hx2 : xpart r2 = xpart v - xpart r1 := by
    have := xpart_add r1 r2; rw [← hv] at this
    ext i; have hi := congrFun this i; simp at hi ⊢; omega
  have hf2 : 2 * frame r2 = q8 (xpart v - xpart r1) - 2 := by
    have := form_eq r2; rw [hL2, hx2] at this; linarith
  have hf1 : frame r1 = frame v - frame r2 := by
    have := frame_add r1 r2; rw [← hv] at this; omega
  exact ⟨hq1, hx2, hf2, hf1⟩

/-! ## §4 Stack shifts, full E10 9-mirror day, and Lehmer's polynomial (CRY-265, CRY-271) -/

/-- Exact E8 half-square `q8 u / 2` (always integral because `q8 u` is even). -/
theorem q8_even (x : Fin 8 → ℤ) : 2 ∣ q8 x := by
  refine ⟨x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 -
    x 0 * x 2 - x 2 * x 3 - x 3 * x 1 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 6 * x 7, ?_⟩
  simp [q8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- Reconstruct a 10-vector in simple-root coordinates from `(x, L, f)`. -/
def ofWeb (x : Fin 8 → ℤ) (L f : ℤ) : Fin 10 → ℤ :=
  ![x 0 + (f + L) * 2, x 1 + (f + L) * 3, x 2 + (f + L) * 4, x 3 + (f + L) * 6,
    x 4 + (f + L) * 5, x 5 + (f + L) * 4, x 6 + (f + L) * 3, x 7 + (f + L) * 2,
    f + L, L]

theorem xpart_ofWeb (x : Fin 8 → ℤ) (L f : ℤ) : xpart (ofWeb x L f) = x := by
  ext i; fin_cases i <;> simp [xpart, ofWeb]

theorem level_ofWeb (x : Fin 8 → ℤ) (L f : ℤ) : level (ofWeb x L f) = L := rfl

theorem frame_ofWeb (x : Fin 8 → ℤ) (L f : ℤ) : frame (ofWeb x L f) = f := by
  simp [frame, ofWeb]

theorem ofWeb_inv (v : Fin 10 → ℤ) : ofWeb (xpart v) (Ten.level v) (frame v) = v := by
  ext i; fin_cases i <;> simp [ofWeb, xpart, Ten.level, frame]

/-- Un-lifted stack shift `T_u` on E10: `(x, L, f) ↦ (x + L•u, L, f + pair8 x u + L*(q8 u / 2))`. -/
def shiftBy (u : Fin 8 → ℤ) (v : Fin 10 → ℤ) : Fin 10 → ℤ :=
  ofWeb (xpart v + level v • u) (level v) (frame v + pair8 (xpart v) u + level v * (q8 u / 2))

/-- Un-lifted stack shifts keep the ten-node norm identically. -/
theorem shiftBy_nrm (u : Fin 8 → ℤ) (v : Fin 10 → ℤ) : nrm (shiftBy u v) = nrm v := by
  rw [form_eq, form_eq, shiftBy, xpart_ofWeb, level_ofWeb, frame_ofWeb]
  have h2 : 2 * (q8 u / 2) = q8 u := Int.mul_ediv_cancel' (q8_even u)
  rw [show xpart v + level v • u = (1 : ℤ) • xpart v + level v • u by ext i; simp]
  rw [q8_add_smul]
  linear_combination -(level v) ^ 2 * h2

/-- **Un-lifted stack shifts commute identically on E10 (CRY-271):**
`shiftBy u (shiftBy w v) = shiftBy (u + w) v`. -/
theorem shiftBy_commute (u w : Fin 8 → ℤ) (v : Fin 10 → ℤ) :
    shiftBy u (shiftBy w v) = shiftBy (u + w) v := by
  unfold shiftBy
  rw [xpart_ofWeb, level_ofWeb, frame_ofWeb]
  have hx : xpart v + level v • w + level v • u = xpart v + level v • (u + w) := by
    ext i; simp; ring
  have hp : pair8 (xpart v + level v • w) u = pair8 (xpart v) u + level v * pair8 w u := by
    simp [pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  have hp2 : pair8 (xpart v) (u + w) = pair8 (xpart v) u + pair8 (xpart v) w := by
    simp [pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  have h2u : 2 * (q8 u / 2) = q8 u := Int.mul_ediv_cancel' (q8_even u)
  have h2w : 2 * (q8 w / 2) = q8 w := Int.mul_ediv_cancel' (q8_even w)
  have h2uw : 2 * (q8 (u + w) / 2) = q8 (u + w) := Int.mul_ediv_cancel' (q8_even (u + w))
  have hq : q8 (u + w) / 2 = q8 u / 2 + pair8 w u + q8 w / 2 := by
    have := q8_add u w
    have hsym := pair8_symm u w
    omega
  have hf :
      frame v + pair8 (xpart v) w + level v * (q8 w / 2) + pair8 (xpart v + level v • w) u +
          level v * (q8 u / 2) =
        frame v + pair8 (xpart v) (u + w) + level v * (q8 (u + w) / 2) := by
    rw [hp, hp2, hq]; ring
  rw [hx, hf]

/-- The bipartite day vector `Tday = (1, 0, 0, 3, 0, 2, 0, 1)` of square `30`. -/
def Tday : Fin 8 → ℤ := ![1, 0, 0, 3, 0, 2, 0, 1]

theorem q8_Tday : q8 Tday = 30 := by decide +kernel

/-- Half-step `F` (nodes `{2, 3, 5, 7, 9}`, 0-based `{1, 2, 4, 6, 8}`) as a `10 x 10` matrix. -/
def M_F : Cm 10 :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 1, 0, 0, 0, 0, 0, 0; 1, 0, -1, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, -1, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, -1, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, -1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Half-step `G9` (nodes `{1, 4, 6, 8}`, 0-based `{0, 3, 5, 7}`) as a `10 x 10` matrix. -/
def M_G9 : Cm 10 :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, -1, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, -1, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, -1, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Half-step `G10` (nodes `{1, 4, 6, 8, 10}`, 0-based `{0, 3, 5, 7, 9}`) as a `10 x 10` matrix. -/
def M_G10 : Cm 10 :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, -1, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, -1, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, -1, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, -1]

/-- One 9-mirror double half-step `G9 * F` on E10. -/
def M_dayStep : Cm 10 :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0; 0, -1, 0, 1, 0, 0, 0, 0, 0, 0; 1, 0, -1, 1, 0, 0, 0, 0, 0, 0;
    1, -1, -1, 2, -1, 1, 0, 0, 0, 0; 0, 0, 0, 1, -1, 1, 0, 0, 0, 0;
    0, 0, 0, 1, -1, 1, -1, 1, 0, 0; 0, 0, 0, 0, 0, 1, -1, 1, 0, 0;
    0, 0, 0, 0, 0, 1, -1, 1, -1, 1; 0, 0, 0, 0, 0, 0, 0, 1, -1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- One 10-mirror double half-step `G10 * F` on E10 (the hyperbolic bipartite Coxeter element). -/
def M10 : Cm 10 :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0; 0, -1, 0, 1, 0, 0, 0, 0, 0, 0; 1, 0, -1, 1, 0, 0, 0, 0, 0, 0;
    1, -1, -1, 2, -1, 1, 0, 0, 0, 0; 0, 0, 0, 1, -1, 1, 0, 0, 0, 0;
    0, 0, 0, 1, -1, 1, -1, 1, 0, 0; 0, 0, 0, 0, 0, 1, -1, 1, 0, 0;
    0, 0, 0, 0, 0, 1, -1, 1, -1, 1; 0, 0, 0, 0, 0, 0, 0, 1, -1, 1;
    0, 0, 0, 0, 0, 0, 0, 1, -1, 0]

theorem M_F_mulVec_eq (v : Fin 10 → ℤ) :
    M_F *ᵥ v = mirror 8 (mirror 6 (mirror 4 (mirror 2 (mirror 1 v)))) := by
  ext i
  fin_cases i <;>
    simp [M_F, Physics.E8.Storeys.refl, C10, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply] <;> ring

theorem M_G9_mulVec_eq (v : Fin 10 → ℤ) :
    M_G9 *ᵥ v = mirror 7 (mirror 5 (mirror 3 (mirror 0 v))) := by
  ext i
  fin_cases i <;>
    simp [M_G9, Physics.E8.Storeys.refl, C10, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply] <;> ring

theorem M_G10_mulVec_eq (v : Fin 10 → ℤ) :
    M_G10 *ᵥ v = mirror 9 (mirror 7 (mirror 5 (mirror 3 (mirror 0 v)))) := by
  ext i
  fin_cases i <;>
    simp [M_G10, Physics.E8.Storeys.refl, C10, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply] <;> ring

theorem halfSteps_sq :
    M_F * M_F = 1 ∧ M_G9 * M_G9 = 1 ∧ M_G10 * M_G10 = 1 ∧
      M_G9 * M_F = M_dayStep ∧ M_G10 * M_F = M10 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private def M_day2 : Cm 10 :=
  !![0, -1, 0, 1, -1, 1, 0, 0, 0, 0; 1, 0, -1, 1, -1, 1, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 1, 0, 0, 0, 0; 1, -1, -2, 3, -2, 2, -1, 1, 0, 0;
    1, -1, -1, 2, -1, 1, -1, 1, 0, 0; 1, -1, -1, 2, -1, 1, -1, 1, -1, 1;
    0, 0, 0, 1, -1, 1, -1, 1, -1, 1; 0, 0, 0, 1, -1, 1, -1, 0, 0, 1;
    0, 0, 0, 0, 0, 1, -1, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def M_day5 : Cm 10 :=
  !![1, -1, -1, 2, -2, 2, -1, 0, 0, 1; 1, -1, -2, 3, -2, 2, -2, 1, 0, 1;
    1, -2, -2, 4, -3, 3, -2, 1, -1, 2; 2, -3, -4, 7, -5, 4, -3, 2, -1, 3;
    2, -2, -3, 5, -4, 3, -2, 2, -1, 2; 2, -2, -3, 4, -3, 3, -2, 2, -1, 2;
    1, -2, -2, 3, -2, 2, -1, 1, 0, 1; 0, -1, -1, 2, -2, 2, -1, 1, 0, 1;
    0, 0, -1, 1, -1, 1, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def M_day10 : Cm 10 :=
  !![2, -2, -3, 4, -3, 3, -2, 1, -1, 4; 2, -2, -4, 6, -5, 4, -3, 2, -1, 5;
    3, -4, -5, 8, -6, 5, -4, 3, -2, 7; 4, -6, -8, 13, -10, 8, -6, 4, -2, 11;
    3, -5, -6, 10, -8, 7, -5, 3, -1, 8; 3, -4, -5, 8, -7, 6, -4, 3, -1, 7;
    2, -3, -4, 6, -5, 4, -2, 2, -1, 5; 1, -2, -3, 4, -3, 3, -2, 2, -1, 4;
    1, -1, -2, 2, -1, 1, -1, 1, 0, 2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Thirty 9-mirror double half-steps (one full day on E10). -/
def M_day30 : Cm 10 :=
  !![5, -6, -8, 12, -10, 8, -6, 4, -2, 31; 6, -8, -12, 18, -15, 12, -9, 6, -3, 45;
    8, -12, -15, 24, -20, 16, -12, 8, -4, 60; 12, -18, -24, 37, -30, 24, -18, 12, -6, 93;
    10, -15, -20, 30, -24, 20, -15, 10, -5, 75; 8, -12, -16, 24, -20, 17, -12, 8, -4, 62;
    6, -9, -12, 18, -15, 12, -8, 6, -3, 45; 4, -6, -8, 12, -10, 8, -6, 5, -2, 31;
    2, -3, -4, 6, -5, 4, -3, 2, 0, 15; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

theorem M_dayStep_pow30 : M_dayStep ^ 30 = M_day30 := by
  have h2 : M_dayStep * M_dayStep = M_day2 := by decide +kernel
  have h5 : M_day2 * M_day2 * M_dayStep = M_day5 := by decide +kernel
  have h10 : M_day5 * M_day5 = M_day10 := by decide +kernel
  have h30 : M_day10 * M_day10 * M_day10 = M_day30 := by decide +kernel
  have p2 : M_dayStep ^ 2 = M_day2 := by rw [sq, h2]
  have p5 : M_dayStep ^ 5 = M_day5 := by
    calc M_dayStep ^ 5 = (M_dayStep ^ 2) * (M_dayStep ^ 2) * M_dayStep := by
          simp [pow_succ, mul_assoc]
      _ = M_day5 := by rw [p2, h5]
  have p10 : M_dayStep ^ 10 = M_day10 := by
    calc M_dayStep ^ 10 = (M_dayStep ^ 5) * (M_dayStep ^ 5) := by rw [← pow_add]
      _ = M_day10 := by rw [p5, h10]
  calc M_dayStep ^ 30 = (M_dayStep ^ 10) * (M_dayStep ^ 10) * (M_dayStep ^ 10) := by
        rw [← pow_add, ← pow_add]
    _ = M_day30 := by rw [p10, h30]

/-- **Full E10 action of a 9-mirror day (`CRY-265`):** for EVERY web vector `v` at ANY level `L`,
thirty 9-mirror double half-steps equal `shiftBy Tday v`:
`(x, L, f) ↦ (x + L•Tday, L, f + pair8 x Tday + 15*L)`. -/
theorem day9_action (v : Fin 10 → ℤ) :
    xpart ((M_dayStep ^ 30) *ᵥ v) = xpart v + Ten.level v • Tday ∧
      Ten.level ((M_dayStep ^ 30) *ᵥ v) = Ten.level v ∧
      frame ((M_dayStep ^ 30) *ᵥ v) = frame v + pair8 (xpart v) Tday + 15 * Ten.level v := by
  rw [M_dayStep_pow30]
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [xpart, Ten.level, Tday, M_day30, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  · simp [Ten.level, M_day30, dotProduct, Fin.sum_univ_succ]
  · simp [frame, Ten.level, xpart, pair8, Tday, E8lit, M_day30, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]
    ring

/-- Consequently, a 9-mirror day on E10 is identically the stack shift `shiftBy Tday`. -/
theorem day9_eq_shiftBy (v : Fin 10 → ℤ) : (M_dayStep ^ 30) *ᵥ v = shiftBy Tday v := by
  have ⟨hx, hL, hf⟩ := day9_action v
  rw [← ofWeb_inv ((M_dayStep ^ 30) *ᵥ v), hx, hL, hf]
  unfold shiftBy
  rw [q8_Tday]
  have h15 : (15 : ℤ) * Ten.level v = Ten.level v * ((30 : ℤ) / 2) := by omega
  rw [h15]

private def M10_2 : Cm 10 :=
  !![0, -1, 0, 1, -1, 1, 0, 0, 0, 0; 1, 0, -1, 1, -1, 1, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 1, 0, 0, 0, 0; 1, -1, -2, 3, -2, 2, -1, 1, 0, 0;
    1, -1, -1, 2, -1, 1, -1, 1, 0, 0; 1, -1, -1, 2, -1, 1, -1, 1, -1, 1;
    0, 0, 0, 1, -1, 1, -1, 1, -1, 1; 0, 0, 0, 1, -1, 1, -1, 1, -1, 0;
    0, 0, 0, 0, 0, 1, -1, 1, -1, 0; 0, 0, 0, 0, 0, 1, -1, 0, 0, 0]

private def M10_3 : Cm 10 :=
  !![1, 0, -1, 1, -1, 1, -1, 1, 0, 0; 0, -1, -1, 2, -1, 1, -1, 1, 0, 0;
    1, -1, -1, 2, -2, 2, -1, 1, 0, 0; 1, -2, -2, 4, -3, 3, -2, 2, -1, 1;
    1, -1, -2, 3, -2, 2, -1, 1, -1, 1; 1, -1, -2, 3, -2, 2, -1, 1, -1, 0;
    1, -1, -1, 2, -1, 1, -1, 1, -1, 0; 1, -1, -1, 2, -1, 1, -1, 0, 0, 0;
    0, 0, 0, 1, -1, 1, -1, 0, 0, 0; 0, 0, 0, 1, -1, 0, 0, 0, 0, 0]

private def M10_4 : Cm 10 :=
  !![0, -1, -1, 2, -1, 1, -1, 1, -1, 1; 1, -1, -1, 2, -2, 2, -1, 1, -1, 1;
    1, -1, -2, 3, -2, 2, -2, 2, -1, 1; 2, -2, -3, 5, -4, 4, -3, 3, -2, 1;
    1, -2, -2, 4, -3, 3, -2, 2, -1, 0; 1, -2, -2, 4, -3, 3, -2, 1, 0, 0;
    1, -1, -2, 3, -2, 2, -1, 0, 0, 0; 1, -1, -2, 3, -2, 1, 0, 0, 0, 0;
    1, -1, -1, 2, -1, 0, 0, 0, 0, 0; 1, -1, -1, 1, 0, 0, 0, 0, 0, 0]

private def M10_5 : Cm 10 :=
  !![1, -1, -1, 2, -2, 2, -1, 1, -1, 0; 1, -1, -2, 3, -2, 2, -2, 2, -1, 0;
    1, -2, -2, 4, -3, 3, -2, 2, -2, 1; 2, -3, -4, 7, -5, 5, -4, 3, -2, 1;
    2, -2, -3, 5, -4, 4, -3, 2, -1, 1; 2, -2, -3, 5, -4, 3, -2, 2, -1, 1;
    1, -2, -2, 4, -3, 2, -1, 1, 0, 0; 1, -2, -2, 3, -2, 2, -1, 1, 0, 0;
    1, -1, -2, 2, -1, 1, 0, 0, 0, 0; 0, 0, -1, 1, -1, 1, 0, 0, 0, 0]

private def M10_6 : Cm 10 :=
  !![1, -1, -2, 3, -2, 2, -2, 1, 0, 0; 1, -2, -2, 4, -3, 3, -2, 1, -1, 1;
    2, -2, -3, 5, -4, 4, -3, 2, -1, 0; 3, -4, -5, 9, -7, 6, -4, 3, -2, 1;
    2, -3, -4, 7, -5, 4, -3, 3, -2, 1; 2, -3, -4, 6, -4, 4, -3, 3, -2, 1;
    2, -2, -3, 4, -3, 3, -2, 2, -1, 1; 1, -1, -2, 3, -3, 3, -2, 2, -1, 1;
    0, -1, -1, 2, -2, 2, -1, 1, 0, 0; 0, -1, 0, 1, -1, 1, -1, 1, 0, 0]

private def M10_7 : Cm 10 :=
  !![1, -2, -2, 4, -3, 2, -1, 1, -1, 1; 2, -2, -3, 5, -4, 3, -2, 2, -1, 0;
    2, -3, -4, 7, -5, 4, -3, 2, -1, 1; 4, -5, -7, 11, -8, 7, -5, 4, -2, 1;
    3, -4, -5, 8, -6, 6, -4, 3, -2, 1; 2, -3, -4, 7, -6, 6, -4, 3, -2, 1;
    1, -2, -3, 5, -4, 4, -3, 3, -2, 1; 1, -2, -2, 4, -3, 3, -3, 3, -2, 1;
    1, -1, -1, 2, -2, 2, -2, 2, -1, 1; 1, 0, -1, 1, -1, 1, -1, 1, -1, 1]

private def M10_9 : Cm 10 :=
  !![1, -2, -3, 5, -4, 4, -3, 2, -1, 1; 2, -3, -4, 7, -6, 5, -3, 3, -2, 1;
    3, -4, -6, 9, -7, 7, -5, 4, -2, 1; 5, -7, -9, 15, -12, 11, -8, 7, -4, 2;
    4, -6, -7, 12, -9, 8, -6, 5, -3, 2; 4, -5, -7, 11, -8, 7, -5, 4, -3, 2;
    3, -3, -5, 8, -6, 5, -4, 3, -2, 1; 2, -3, -4, 7, -5, 4, -3, 2, -1, 0;
    1, -2, -2, 4, -3, 3, -2, 1, -1, 0; 1, -1, -1, 2, -2, 2, -1, 0, 0, 0]

private def M10_10 : Cm 10 :=
  !![2, -3, -3, 6, -5, 4, -3, 3, -2, 1; 3, -4, -5, 8, -6, 6, -5, 4, -2, 1;
    3, -5, -6, 11, -9, 8, -6, 5, -3, 2; 6, -8, -11, 18, -14, 13, -10, 8, -5, 3;
    5, -6, -9, 14, -11, 10, -7, 6, -4, 2; 4, -6, -8, 13, -10, 9, -6, 5, -3, 1;
    3, -5, -6, 10, -7, 6, -4, 3, -2, 1; 3, -4, -5, 8, -6, 5, -3, 2, -1, 1;
    2, -2, -3, 5, -4, 3, -2, 1, 0, 0; 1, -1, -2, 3, -2, 1, -1, 1, 0, 0]

/-- **Lehmer's degree-10 polynomial for the 10-mirror bipartite turn `M10 = G10 * F` (`CRY-265`):**
`M10^10 + M10^9 - M10^7 - M10^6 - M10^5 - M10^4 - M10^3 + M10 + I = 0`. -/
theorem M10_lehmer :
    M10 ^ 10 + M10 ^ 9 - M10 ^ 7 - M10 ^ 6 - M10 ^ 5 - M10 ^ 4 - M10 ^ 3 + M10 + 1 = 0 := by
  have h2 : M10 * M10 = M10_2 := by decide +kernel
  have h3 : M10_2 * M10 = M10_3 := by decide +kernel
  have h4 : M10_3 * M10 = M10_4 := by decide +kernel
  have h5 : M10_4 * M10 = M10_5 := by decide +kernel
  have h6 : M10_5 * M10 = M10_6 := by decide +kernel
  have h7 : M10_6 * M10 = M10_7 := by decide +kernel
  have h9 : M10_7 * M10_2 = M10_9 := by decide +kernel
  have h10 : M10_9 * M10 = M10_10 := by decide +kernel
  have p2 : M10 ^ 2 = M10_2 := by rw [sq, h2]
  have p3 : M10 ^ 3 = M10_3 := by rw [pow_succ, p2, h3]
  have p4 : M10 ^ 4 = M10_4 := by rw [pow_succ, p3, h4]
  have p5 : M10 ^ 5 = M10_5 := by rw [pow_succ, p4, h5]
  have p6 : M10 ^ 6 = M10_6 := by rw [pow_succ, p5, h6]
  have p7 : M10 ^ 7 = M10_7 := by rw [pow_succ, p6, h7]
  have p9 : M10 ^ 9 = M10_9 := by
    calc M10 ^ 9 = M10 ^ 7 * M10 ^ 2 := by rw [← pow_add]
      _ = M10_9 := by rw [p7, p2, h9]
  have p10 : M10 ^ 10 = M10_10 := by rw [pow_succ, p9, h10]
  rw [p10, p9, p7, p6, p5, p4, p3]
  decide +kernel

#print axioms newton_form
#print axioms einstein_form
#print axioms smallest_body_props
#print axioms two_body_frame_split_rat
#print axioms no_opposite_level_root_split
#print axioms level_one_root_split_unique
#print axioms shiftBy_commute
#print axioms day9_action
#print axioms M10_lehmer

end Physics.Billiard.WebMotion
