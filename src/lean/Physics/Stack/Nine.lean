import Physics.E8.Ground
import Physics.E8.Roof

/-!
# The ninth node: E9, the stack of frames

**Records:** CRY-034
**Shows:**
- `C9_delta`, `delta_marks`, `delta_sum`, `C9_det`, `kernel_one_dim`, `E8_det`: `delta` (nine whole numbers: E8's marks 2, 3, 4, 6, 5, 4, 3, 2 on E8's nodes in the model's order, which are `θ` of Roof (`delta_marks`), and 1 on the closing node) is in the kernel of `C9`; its entries add to 30; `det C9 = 0` (from the.
- `form9_eq`, `form9_nonneg`, `form9_eq_zero_iff`: for a nine-vector `v`, `form9 v = v .
- `norm two root`, `root9_iff`, `roots9_iff_pair`, `ofPair_inj`, `frame_eq_image`, `frame_card`, `frame_disjoint`: a nine-vector has form 2 exactly when its image `wOf v` is one of the 240 roots of E8 (the hard direction, `norm two root`: every whole-number vector of E8's form of length two is a root; proof by the.
- `closing_mirror_root`, `theta_mirror_root`, `theta_then_closing`, `closing_then_theta`, `frame_move`, `shift_in_group`: the mirror in the closing node sends `alpha + n delta` to `s_theta(alpha) + (n + g) delta`, where `g = alpha_8` (the coefficient on E8's node 8, the pairing with theta, the ceiling of Ground at the.
- `C10_det`: the ten-node diagram `CartanMatrix.E 10` has determinant exactly -1 (certificate `2520 * C10' = T^T N T` after reversing the order of the nodes, one entry of `N` negative; `decide +kernel`).
**Does not show:**
- `frame n`: "the E8 at frame count n" (model status: our reading), `theStraight := delta` ("The stack of E8 frames is the straight line"; our reading), `aDay v := v + theStraight` (one step of the frame count; our reading). E8, the order of its nodes: lattice/textbook as in `Ground`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.Nine

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof

/-! ## Objects -/

/-- The nine-by-nine Cartan matrix: E8's eight nodes in the tower's order and the closing node
attached to node 8. This is Mathlib's `CartanMatrix.E 9` (textbook: affine E8). -/
abbrev C9 : Matrix (Fin 9) (Fin 9) ℤ := CartanMatrix.E 9

/-- The ten-node diagram, one more node hanging on the closing node (`CartanMatrix.E 10`;
textbook: E10). -/
abbrev C10 : Matrix (Fin 10) (Fin 10) ℤ := CartanMatrix.E 10

/-- The direction of length nought, as nine whole numbers: the marks of the highest root on E8's
nodes in the tower's order (2, 3, 4, 6, 5, 4, 3, 2) and 1 on the closing node. -/
def delta : Fin 9 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1]

/-- The form on nine whole numbers. -/
def form9 (v : Fin 9 → ℤ) : ℤ := v ⬝ᵥ (C9 *ᵥ v)

/-- "Forget delta": the E8 part of `v - v_9 * delta`, the first eight coordinates, written out by
the marks. -/
def wOf (v : Fin 9 → ℤ) : Fin 8 → ℤ :=
  ![v 0 - 2 * v 8, v 1 - 3 * v 8, v 2 - 4 * v 8, v 3 - 6 * v 8, v 4 - 5 * v 8, v 5 - 4 * v 8,
    v 6 - 3 * v 8, v 7 - 2 * v 8]

/-- The frame count: the coefficient on the closing node. -/
def frameOf (v : Fin 9 → ℤ) : ℤ := v 8

/-- The nine-vector of `alpha + n * delta`: the first eight coordinates `alpha_k + n * mark_k`,
the ninth `n`. -/
def ofPair (w : Fin 8 → ℤ) (n : ℤ) : Fin 9 → ℤ :=
  ![w 0 + 2 * n, w 1 + 3 * n, w 2 + 4 * n, w 3 + 6 * n, w 4 + 5 * n, w 5 + 4 * n,
    w 6 + 3 * n, w 7 + 2 * n, n]

/-- Length two: the real roots of the nine-node diagram. -/
def IsRoot9 (v : Fin 9 → ℤ) : Prop := form9 v = 2

/-- The mirror in node `i` of the nine-node diagram: `v - (C9 v)_i * e_i`. -/
def mirror9 (i : Fin 9) (v : Fin 9 → ℤ) : Fin 9 → ℤ := v - (C9 *ᵥ v) i • Pi.single i 1

/-- The mirror in an E8 vector `beta`, acting on nine-vectors: `v - <wOf v, beta> * (beta, 0)`. -/
def mirrorRoot (β : Fin 8 → ℤ) (v : Fin 9 → ℤ) : Fin 9 → ℤ :=
  v - pair (wOf v) β • ofPair β 0

/-- The shift of the frame count by the pairing with `beta`: `alpha + n delta` to
`alpha + (n + <alpha, beta>) delta`. -/
def shiftBy (β : Fin 8 → ℤ) (v : Fin 9 → ℤ) : Fin 9 → ℤ := v + pair (wOf v) β • delta

/-! ## Put in: Working pictures -/

/-- **Put in (our reading, we 28 Nov).** The E8 at frame count `n`: the roots of E9 whose frame
count is `n`. -/
def frame (n : ℤ) : Set (Fin 9 → ℤ) := {v | IsRoot9 v ∧ frameOf v = n}

/-- **Put in (our reading, we 28 Nov).** The straight: the direction of delta, the count of
frames. -/
def theStraight : Fin 9 → ℤ := delta

/-- **Put in (our reading, we 28 Nov).** One step of the frame count: add the straight once. That
this is what a day does is NOT shown. -/
def aDay (v : Fin 9 → ℤ) : Fin 9 → ℤ := v + theStraight

/-! ## E8: the integer certificates -/

/-- Upper triangular integer factor of the certificate `60 * E8 = T^T N T`. -/
def T8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0;
     0, 2, 0, -1, 0, 0, 0, 0;
     0, 0, 3, -2, 0, 0, 0, 0;
     0, 0, 0, 5, -6, 0, 0, 0;
     0, 0, 0, 0, 4, -5, 0, 0;
     0, 0, 0, 0, 0, 3, -4, 0;
     0, 0, 0, 0, 0, 0, 2, -3;
     0, 0, 0, 0, 0, 0, 0, 1]

/-- The positive weights of the certificate. -/
def N8 : Fin 8 → ℤ := ![30, 30, 10, 2, 3, 5, 10, 30]

/-- The certificate: `60 * E8 = T8^T * diag N8 * T8` (an 8x8x8 check). -/
theorem sixty_E8 : (60 : ℤ) • E8 = T8ᵀ * diagonal N8 * T8 := by decide +kernel

theorem T8_upper : T8.IsUpperTriangular := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | decide

/-- **The 8x8 minor.** E8's Cartan matrix has determinant exactly 1. -/
theorem E8_det : E8.det = 1 := by
  have h := congrArg Matrix.det sixty_E8
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_of_isUpperTriangular T8_upper] at h
  have hp : ∏ i, T8 i i = 1440 := by decide +kernel
  have hn : ∏ i, N8 i = 81000000 := by decide +kernel
  rw [hp, hn, Fintype.card_fin] at h
  have h60 : (60 : ℤ) ^ 8 ≠ 0 := by norm_num
  apply mul_left_cancel₀ h60
  rw [h]; norm_num

/-- The integer inverse of E8's matrix. -/
def E8inv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 4,  5,  7, 10,  8,  6,  4, 2;
      5,  8, 10, 15, 12,  9,  6, 3;
      7, 10, 14, 20, 16, 12,  8, 4;
     10, 15, 20, 30, 24, 18, 12, 6;
      8, 12, 16, 24, 20, 15, 10, 5;
      6,  9, 12, 18, 15, 12,  8, 4;
      4,  6,  8, 12, 10,  8,  6, 3;
      2,  3,  4,  6,  5,  4,  3, 2]

theorem E8inv_mul : E8inv * E8 = 1 := by decide +kernel

/-! ## The form of E8: sums of squares, bilinearity, reflections -/

/-- The sixty-fold form as a sum of squares (integer identity). -/
theorem sixty_form (w : Fin 8 → ℤ) : 60 * pair w w =
    30 * (2 * w 0 - w 2) ^ 2 + 30 * (2 * w 1 - w 3) ^ 2 + 10 * (3 * w 2 - 2 * w 3) ^ 2 +
    2 * (5 * w 3 - 6 * w 4) ^ 2 + 3 * (4 * w 4 - 5 * w 5) ^ 2 + 5 * (3 * w 5 - 4 * w 6) ^ 2 +
    10 * (2 * w 6 - 3 * w 7) ^ 2 + 30 * (w 7) ^ 2 := by
  simp [pair, dotProduct, mulVec, Fin.sum_univ_succ, E8, CartanMatrix.E] <;> ring

theorem pair_nonneg (w : Fin 8 → ℤ) : 0 ≤ pair w w := by
  have h := sixty_form w
  have : 0 ≤ 60 * pair w w := by rw [h]; positivity
  omega

theorem pair_eq_zero_iff (w : Fin 8 → ℤ) : pair w w = 0 ↔ w = 0 := by
  constructor
  · intro h0
    have h := sixty_form w
    rw [h0] at h
    have s1 := sq_nonneg (2 * w 0 - w 2)
    have s2 := sq_nonneg (2 * w 1 - w 3)
    have s3 := sq_nonneg (3 * w 2 - 2 * w 3)
    have s4 := sq_nonneg (5 * w 3 - 6 * w 4)
    have s5 := sq_nonneg (4 * w 4 - 5 * w 5)
    have s6 := sq_nonneg (3 * w 5 - 4 * w 6)
    have s7 := sq_nonneg (2 * w 6 - 3 * w 7)
    have s8 := sq_nonneg (w 7)
    have e1 : (2 * w 0 - w 2) ^ 2 = 0 := by linarith
    have e2 : (2 * w 1 - w 3) ^ 2 = 0 := by linarith
    have e3 : (3 * w 2 - 2 * w 3) ^ 2 = 0 := by linarith
    have e4 : (5 * w 3 - 6 * w 4) ^ 2 = 0 := by linarith
    have e5 : (4 * w 4 - 5 * w 5) ^ 2 = 0 := by linarith
    have e6 : (3 * w 5 - 4 * w 6) ^ 2 = 0 := by linarith
    have e7 : (2 * w 6 - 3 * w 7) ^ 2 = 0 := by linarith
    have e8 : (w 7) ^ 2 = 0 := by linarith
    have a1 := pow_eq_zero_iff (two_ne_zero) |>.1 e1
    have a2 := pow_eq_zero_iff (two_ne_zero) |>.1 e2
    have a3 := pow_eq_zero_iff (two_ne_zero) |>.1 e3
    have a4 := pow_eq_zero_iff (two_ne_zero) |>.1 e4
    have a5 := pow_eq_zero_iff (two_ne_zero) |>.1 e5
    have a6 := pow_eq_zero_iff (two_ne_zero) |>.1 e6
    have a7 := pow_eq_zero_iff (two_ne_zero) |>.1 e7
    have a8 := pow_eq_zero_iff (two_ne_zero) |>.1 e8
    have z0 : w 0 = 0 := by omega
    have z1 : w 1 = 0 := by omega
    have z2 : w 2 = 0 := by omega
    have z3 : w 3 = 0 := by omega
    have z4 : w 4 = 0 := by omega
    have z5 : w 5 = 0 := by omega
    have z6 : w 6 = 0 := by omega
    have z7 : w 7 = 0 := by omega
    funext i
    fin_cases i <;> simp [z0, z1, z2, z3, z4, z5, z6, z7]
  · rintro rfl
    simp [pair]

theorem pair_comm (u v : Fin 8 → ℤ) : pair u v = pair v u := by
  simp [pair, dotProduct, mulVec, Fin.sum_univ_succ, E8, CartanMatrix.E] <;> ring

theorem pair_sub_left (a b c : Fin 8 → ℤ) : pair (a - b) c = pair a c - pair b c := by
  simp [pair, sub_dotProduct]

theorem pair_sub_right (a b c : Fin 8 → ℤ) : pair a (b - c) = pair a b - pair a c := by
  simp [pair, Matrix.mulVec_sub, dotProduct_sub]

theorem pair_smul_left (k : ℤ) (a b : Fin 8 → ℤ) : pair (k • a) b = k * pair a b := by
  unfold pair
  rw [smul_dotProduct, smul_eq_mul]

theorem pair_smul_right (k : ℤ) (a b : Fin 8 → ℤ) : pair a (k • b) = k * pair a b := by
  unfold pair
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem pair_single_left (i : Fin 8) (v : Fin 8 → ℤ) : pair (Pi.single i 1) v = (E8 *ᵥ v) i := by
  unfold pair
  rw [single_dotProduct, one_mul]

theorem pair_single_right (u : Fin 8 → ℤ) (i : Fin 8) : pair u (Pi.single i 1) = (E8 *ᵥ u) i := by
  rw [pair_comm]; exact pair_single_left i u

theorem pair_single_single (i : Fin 8) : pair (Pi.single i 1) (Pi.single i 1) = 2 := by
  rw [pair_single_left]
  simp [cert8.diag i]

theorem refl_def (i : Fin 8) (u : Fin 8 → ℤ) :
    refl E8 i u = u - (E8 *ᵥ u) i • Pi.single i 1 := rfl

/-- A mirror keeps the E8 form (polarised: two vectors). -/
theorem pair_refl (i : Fin 8) (u v : Fin 8 → ℤ) :
    pair (refl E8 i u) (refl E8 i v) = pair u v := by
  have e := pair_single_single i
  simp only [refl_def]
  simp only [pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right, e]
  simp only [pair_single_left, pair_single_right]
  ring

theorem refl_refl (i : Fin 8) (v : Fin 8 → ℤ) : refl E8 i (refl E8 i v) = v := by
  have h : (E8 *ᵥ refl E8 i v) i = -(E8 *ᵥ v) i := by
    calc (E8 *ᵥ refl E8 i v) i = pair (Pi.single i 1) (refl E8 i v) := (pair_single_left i _).symm
      _ = pair (Pi.single i 1) (v - (E8 *ᵥ v) i • Pi.single i 1) := rfl
      _ = -(E8 *ᵥ v) i := by
        rw [pair_sub_right, pair_smul_right, pair_single_single, pair_single_left]
        ring
  calc refl E8 i (refl E8 i v) = refl E8 i v - (E8 *ᵥ refl E8 i v) i • Pi.single i 1 := rfl
    _ = v := by
      rw [h, neg_smul, sub_neg_eq_add, refl_def]
      abel

theorem pair_refl_left (i : Fin 8) (u v : Fin 8 → ℤ) :
    pair (refl E8 i u) v = pair u (refl E8 i v) := by
  have := pair_refl i u (refl E8 i v)
  rwa [refl_refl] at this

theorem refl_sub_smul (j : Fin 8) (a b : Fin 8 → ℤ) (c : ℤ) :
    refl E8 j (a - c • b) = refl E8 j a - c • refl E8 j b := by
  simp only [refl_def]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  ext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## Item 1: the kernel -/

theorem C9_delta : C9 *ᵥ delta = 0 := by decide

theorem delta_marks : (∀ j : Fin 8, delta j.castSucc = θ j) ∧ delta 8 = 1 := by decide

theorem delta_sum : ∑ i, delta i = 30 := by decide

theorem delta_ne : delta ≠ 0 := by
  intro h
  have := congrFun h 8
  simp [delta] at this

/-- E8 sits in the top left corner of the nine-node matrix. -/
theorem C9_top : Matrix.of (fun i j : Fin 8 => C9 i.castSucc j.castSucc) = E8 := by decide

/-- The nine-node matrix has determinant nought (a kernel vector, so no expansion). -/
theorem C9_det : C9.det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.1 ⟨delta, delta_ne, C9_delta⟩

/-- **The kernel is one-dimensional**: `C9 v = 0` exactly when `v` is a whole multiple of `delta`. -/
theorem kernel_one_dim (v : Fin 9 → ℤ) : C9 *ᵥ v = 0 ↔ ∃ n : ℤ, v = n • delta := by
  constructor
  · intro hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    have h3 := congrFun hv 3
    have h4 := congrFun hv 4
    have h5 := congrFun hv 5
    have h6 := congrFun hv 6
    have h7 := congrFun hv 7
    have h8 := congrFun hv 8
    simp [mulVec, dotProduct, Fin.sum_univ_succ, CartanMatrix.E] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨v 8, ?_⟩
    funext i
    fin_cases i <;> simp [delta] <;> omega
  · rintro ⟨n, rfl⟩
    rw [mulVec_smul, C9_delta, smul_zero]

/-! ## Item 2: the form -/

theorem wOf_apply (v : Fin 9 → ℤ) (k : Fin 8) : wOf v k = v k.castSucc - v 8 * θ k := by
  fin_cases k <;> first | rfl | (simp [wOf, θ] <;> ring)

theorem wOf_add (a b : Fin 9 → ℤ) : wOf (a + b) = wOf a + wOf b := by
  funext k; simp only [wOf_apply, Pi.add_apply]; ring

theorem wOf_sub (a b : Fin 9 → ℤ) : wOf (a - b) = wOf a - wOf b := by
  funext k; simp only [wOf_apply, Pi.sub_apply]; ring

theorem wOf_smul (c : ℤ) (a : Fin 9 → ℤ) : wOf (c • a) = c • wOf a := by
  funext k; simp only [wOf_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem frameOf_add (a b : Fin 9 → ℤ) : frameOf (a + b) = frameOf a + frameOf b := rfl
theorem frameOf_sub (a b : Fin 9 → ℤ) : frameOf (a - b) = frameOf a - frameOf b := rfl
theorem frameOf_smul (c : ℤ) (a : Fin 9 → ℤ) : frameOf (c • a) = c * frameOf a := rfl

theorem form9_eq (v : Fin 9 → ℤ) : form9 v = pair (wOf v) (wOf v) := by
  simp [form9, pair, wOf, dotProduct, mulVec, Fin.sum_univ_succ, CartanMatrix.E] <;> ring

theorem form9_nonneg (v : Fin 9 → ℤ) : 0 ≤ form9 v := by
  rw [form9_eq]; exact pair_nonneg _

theorem wOf_delta : wOf delta = 0 := by decide
theorem frameOf_delta : frameOf delta = 1 := by decide

theorem ofPair_apply_eight (w : Fin 8 → ℤ) (n : ℤ) : ofPair w n 8 = n := by simp [ofPair]

theorem wOf_ofPair (w : Fin 8 → ℤ) (n : ℤ) : wOf (ofPair w n) = w := by
  funext k
  fin_cases k <;> simp [wOf, ofPair]

theorem frameOf_ofPair (w : Fin 8 → ℤ) (n : ℤ) : frameOf (ofPair w n) = n := by
  simp [frameOf, ofPair]

theorem ofPair_wOf (v : Fin 9 → ℤ) : ofPair (wOf v) (frameOf v) = v := by
  funext i
  fin_cases i <;> simp [wOf, frameOf, ofPair]

theorem ext9 {v u : Fin 9 → ℤ} (hw : wOf v = wOf u) (hf : frameOf v = frameOf u) : v = u := by
  calc v = ofPair (wOf v) (frameOf v) := (ofPair_wOf v).symm
    _ = ofPair (wOf u) (frameOf u) := by rw [hw, hf]
    _ = u := ofPair_wOf u

theorem ofPair_inj {a b : Fin 8 → ℤ} {n m : ℤ} (h : ofPair a n = ofPair b m) : a = b ∧ n = m := by
  have h1 := congrArg wOf h
  have h2 := congrArg frameOf h
  rw [wOf_ofPair, wOf_ofPair] at h1
  rw [frameOf_ofPair, frameOf_ofPair] at h2
  exact ⟨h1, h2⟩

theorem delta_eq : delta = ofPair 0 1 := by decide

/-- **The form is never negative and is nought exactly on the multiples of delta.** -/
theorem form9_eq_zero_iff (v : Fin 9 → ℤ) : form9 v = 0 ↔ ∃ n : ℤ, v = n • delta := by
  constructor
  · intro h
    rw [form9_eq, pair_eq_zero_iff] at h
    refine ⟨frameOf v, ext9 ?_ ?_⟩
    · rw [h, wOf_smul, wOf_delta, smul_zero]
    · rw [frameOf_smul, frameOf_delta]; ring
  · rintro ⟨n, rfl⟩
    unfold form9
    rw [mulVec_smul, C9_delta]
    simp

/-! ## Item 3: the roots of E9 -/

/-- Integer height bound for the descent: the vector `rho` in simple-root coordinates. -/
def rho8 : Fin 8 → ℤ := ![46, 68, 91, 135, 110, 84, 57, 29]

theorem pair_scaled (w : Fin 8 → ℤ) :
    pair (18 • w - rho8) (18 • w - rho8) = 324 * pair w w - 36 * ∑ j, w j + 620 := by
  simp [pair, dotProduct, mulVec, Fin.sum_univ_succ, E8, CartanMatrix.E, rho8] <;> ring

/-- Every vector of length two has coordinate sum at most 35 (integer Cauchy-Schwarz). -/
theorem height_le (w : Fin 8 → ℤ) (h : pair w w = 2) : ∑ j, w j ≤ 35 := by
  have := pair_nonneg (18 • w - rho8)
  rw [pair_scaled, h] at this
  omega

theorem height_refl (i : Fin 8) (w : Fin 8 → ℤ) :
    ∑ j, refl E8 i w j = ∑ j, w j - (E8 *ᵥ w) i := by
  simp [Physics.E8.Storeys.refl, Finset.sum_sub_distrib, Pi.single_apply]

/-- The vectors of length two that pair non-negatively with every node are only `θ`. -/
theorem dominant_norm_two (w : Fin 8 → ℤ) (h2 : pair w w = 2) (hd : ∀ i, 0 ≤ (E8 *ᵥ w) i)
    (hb : ∑ j, w j ≤ 35) : w = θ := by
  have hE : E8inv *ᵥ (E8 *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, E8inv_mul, Matrix.one_mulVec]
  obtain ⟨c, hc⟩ : ∃ c, c = E8 *ᵥ w := ⟨_, rfl⟩
  rw [← hc] at hE hd
  have e0 := congrFun hE 0
  have e1 := congrFun hE 1
  have e2 := congrFun hE 2
  have e3 := congrFun hE 3
  have e4 := congrFun hE 4
  have e5 := congrFun hE 5
  have e6 := congrFun hE 6
  have e7 := congrFun hE 7
  simp [E8inv, mulVec, dotProduct, Fin.sum_univ_succ] at e0 e1 e2 e3 e4 e5 e6 e7
  have d0 := hd 0
  have d1 := hd 1
  have d2 := hd 2
  have d3 := hd 3
  have d4 := hd 4
  have d5 := hd 5
  have d6 := hd 6
  have d7 := hd 7
  simp [Fin.sum_univ_succ] at hb
  have k0 : c 0 = 0 := by omega
  have k1 : c 1 = 0 := by omega
  have k2 : c 2 = 0 := by omega
  have k3 : c 3 = 0 := by omega
  have k4 : c 4 = 0 := by omega
  have k5 : c 5 = 0 := by omega
  have k6 : c 6 = 0 := by omega
  have k7 : c 7 ≤ 1 := by omega
  have hz : c 7 ≠ 0 := by
    intro h0
    have hw0 : w = 0 := by
      funext i
      fin_cases i <;> simp <;> omega
    rw [hw0] at h2
    simp [pair] at h2
  funext i
  fin_cases i <;> simp [θ] <;> omega

/-- **Every whole-number vector of length two in E8's form is a root.** Descent by reflections:
the coordinate sum rises, is bounded by 35, and the end of the descent pairs non-negatively with
every node, which is only `θ`. -/
theorem norm_two_root (w : Fin 8 → ℤ) (h : pair w w = 2) : IsRoot E8 w := by
  have key : ∀ N : ℕ, ∀ w : Fin 8 → ℤ, pair w w = 2 → 35 - ∑ j, w j ≤ (N : ℤ) → IsRoot E8 w := by
    intro N
    induction N with
    | zero =>
      intro w h2 hN
      by_cases hd : ∀ i, 0 ≤ (E8 *ᵥ w) i
      · rw [dominant_norm_two w h2 hd (height_le w h2)]; exact θ_isRoot
      · push_neg at hd
        obtain ⟨i, hi⟩ := hd
        have hb := height_le (refl E8 i w) (by rw [pair_refl]; exact h2)
        rw [height_refl] at hb
        omega
    | succ N ih =>
      intro w h2 hN
      by_cases hd : ∀ i, 0 ≤ (E8 *ᵥ w) i
      · rw [dominant_norm_two w h2 hd (height_le w h2)]; exact θ_isRoot
      · push_neg at hd
        obtain ⟨i, hi⟩ := hd
        have hw' := ih (refl E8 i w) (by rw [pair_refl]; exact h2) (by rw [height_refl]; omega)
        have : w = refl E8 i (refl E8 i w) := (refl_refl i w).symm
        rw [this]
        exact IsRoot.refl i hw'
  exact key (35 - ∑ j, w j).toNat w h (by omega)

/-- A root has length two. Finite check over the 240. -/
theorem root_norm_two (w : Fin 8 → ℤ) (h : IsRoot E8 w) : pair w w = 2 := by
  have key : ∀ w ∈ rootList (k := 8) P8, pair w w = 2 := by decide +kernel
  exact key w (cert8.mem_rootList.1 h)

theorem root_iff_norm_two (w : Fin 8 → ℤ) : IsRoot E8 w ↔ pair w w = 2 :=
  ⟨root_norm_two w, norm_two_root w⟩

/-- **A nine-vector has form 2 exactly when its image is a root of E8.** -/
theorem root9_iff (v : Fin 9 → ℤ) : IsRoot9 v ↔ IsRoot E8 (wOf v) := by
  unfold IsRoot9
  rw [form9_eq, root_iff_norm_two]

/-- **The roots of E9**: exactly `alpha + n * delta`, `alpha` one of the 240 roots of E8, `n` any
whole number. -/
theorem roots9_iff_pair (v : Fin 9 → ℤ) :
    IsRoot9 v ↔ ∃ α n, IsRoot E8 α ∧ v = ofPair α n := by
  constructor
  · intro h
    exact ⟨wOf v, frameOf v, (root9_iff v).1 h, (ofPair_wOf v).symm⟩
  · rintro ⟨α, n, hα, rfl⟩
    rw [root9_iff, wOf_ofPair]; exact hα

/-- One E8 for each whole number: the roots of frame count `n` are the 240 roots of E8, shifted
by `n * delta`. -/
theorem frame_eq_image (n : ℤ) : frame n = (fun α => ofPair α n) '' roots E8 := by
  ext v
  constructor
  · rintro ⟨h, hf⟩
    refine ⟨wOf v, (root9_iff v).1 h, ?_⟩
    simp only
    rw [← hf]; exact ofPair_wOf v
  · rintro ⟨α, hα, rfl⟩
    exact ⟨(root9_iff _).2 (by rw [wOf_ofPair]; exact hα), frameOf_ofPair α n⟩

theorem frame_card (n : ℤ) : (frame n).ncard = 240 := by
  rw [frame_eq_image, Set.ncard_image_of_injective _ (fun a b h => (ofPair_inj h).1)]
  exact E8_roots_card

theorem frame_disjoint {m n : ℤ} (h : m ≠ n) : Disjoint (frame m) (frame n) := by
  rw [Set.disjoint_left]
  rintro v ⟨_, hm⟩ ⟨_, hn⟩
  exact h (hm.symm.trans hn)

/-- The frame count of every root of E9 is a whole number, and every whole number occurs. -/
theorem frame_onto (n : ℤ) : ∃ v, IsRoot9 v ∧ frameOf v = n :=
  ⟨ofPair θ n, (root9_iff _).2 (by rw [wOf_ofPair]; exact θ_isRoot), frameOf_ofPair _ _⟩

/-- One step of the frame count: keeps the E8 part and the form, raises the frame count by one. -/
theorem aDay_frame (v : Fin 9 → ℤ) :
    wOf (aDay v) = wOf v ∧ frameOf (aDay v) = frameOf v + 1 := by
  unfold aDay theStraight
  rw [wOf_add, wOf_delta, add_zero, frameOf_add, frameOf_delta]
  exact ⟨rfl, rfl⟩

theorem aDay_mem_frame {n : ℤ} {v : Fin 9 → ℤ} (h : v ∈ frame n) : aDay v ∈ frame (n + 1) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, b⟩ := aDay_frame v
  exact ⟨(root9_iff _).2 (by rw [a]; exact (root9_iff _).1 h1), by rw [b, h2]⟩

/-! ## Item 4: the mirrors -/

theorem closing_pairing (v : Fin 9 → ℤ) : (C9 *ᵥ v) 8 = -(wOf v 7) := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, CartanMatrix.E, wOf] <;> ring

theorem node_pairing (j : Fin 8) (v : Fin 9 → ℤ) :
    (C9 *ᵥ v) j.castSucc = (E8 *ᵥ wOf v) j := by
  fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, CartanMatrix.E, wOf] <;> ring

theorem wOf_single_node : ∀ j : Fin 8, wOf (Pi.single j.castSucc 1) = Pi.single j 1 := by
  decide +kernel

theorem frameOf_single_node : ∀ j : Fin 8, frameOf (Pi.single j.castSucc 1) = 0 := by
  decide +kernel

theorem wOf_single_eight : wOf (Pi.single 8 1) = -θ := by decide +kernel
theorem frameOf_single_eight : frameOf (Pi.single 8 1) = 1 := by decide +kernel

theorem ofPair_single : ∀ j : Fin 8, ofPair (Pi.single j 1) 0 = Pi.single j.castSucc 1 := by
  decide +kernel

/-- The mirror in a node of E8 (nodes 1 to 8): the E8 part is reflected, the frame count stays. -/
theorem mirror_node (j : Fin 8) (v : Fin 9 → ℤ) :
    wOf (mirror9 j.castSucc v) = refl E8 j (wOf v) ∧
      frameOf (mirror9 j.castSucc v) = frameOf v := by
  unfold mirror9
  rw [node_pairing]
  refine ⟨?_, ?_⟩
  · rw [wOf_sub, wOf_smul, wOf_single_node]; rfl
  · rw [frameOf_sub, frameOf_smul, frameOf_single_node]; ring

theorem mirror_closing_eq (v : Fin 9 → ℤ) : mirror9 8 v = v + (wOf v 7) • Pi.single 8 1 := by
  unfold mirror9
  rw [closing_pairing, neg_smul, sub_neg_eq_add]

/-- The mirror in the closing node: reflects the E8 part in theta and raises the frame count by
the coefficient on node 8. -/
theorem mirror_closing (v : Fin 9 → ℤ) :
    wOf (mirror9 8 v) = wOf v - (wOf v 7) • θ ∧ frameOf (mirror9 8 v) = frameOf v + wOf v 7 := by
  rw [mirror_closing_eq]
  refine ⟨?_, ?_⟩
  · rw [wOf_add, wOf_smul, wOf_single_eight, smul_neg, sub_eq_add_neg]
  · rw [frameOf_add, frameOf_smul, frameOf_single_eight]; ring

theorem wOf_mirrorRoot' (β : Fin 8 → ℤ) (v : Fin 9 → ℤ) :
    wOf (mirrorRoot β v) = wOf v - pair (wOf v) β • β := by
  unfold mirrorRoot
  rw [wOf_sub, wOf_smul, wOf_ofPair]

theorem frame_mirrorRoot (β : Fin 8 → ℤ) (v : Fin 9 → ℤ) :
    frameOf (mirrorRoot β v) = frameOf v := by
  unfold mirrorRoot
  rw [frameOf_sub, frameOf_smul, frameOf_ofPair]; ring

theorem pair_theta (w : Fin 8 → ℤ) : pair w θ = w 7 := grade_eq_pairing w

theorem pair_theta_theta : pair θ θ = 2 := by decide

/-- Mirror in theta, on a root `alpha + n delta`: the E8 part is reflected, the frame count stays. -/
theorem theta_mirror_root (α : Fin 8 → ℤ) (n : ℤ) :
    mirrorRoot θ (ofPair α n) = ofPair (α - α 7 • θ) n := by
  apply ext9
  · rw [wOf_mirrorRoot', wOf_ofPair, wOf_ofPair, pair_theta]
  · rw [frame_mirrorRoot, frameOf_ofPair, frameOf_ofPair]

/-- Mirror in the closing node, on a root `alpha + n delta`: reflects alpha in theta and moves the
frame count by `alpha_8`. -/
theorem closing_mirror_root (α : Fin 8 → ℤ) (n : ℤ) :
    mirror9 8 (ofPair α n) = ofPair (α - α 7 • θ) (n + α 7) := by
  apply ext9
  · rw [(mirror_closing _).1, wOf_ofPair, wOf_ofPair]
  · rw [(mirror_closing _).2, frameOf_ofPair, frameOf_ofPair, wOf_ofPair]

theorem theta_seven : θ 7 = 2 := by decide

/-- **Mirror in theta, then in the closing node: a shift.** For every nine-vector. -/
theorem theta_then_closing (v : Fin 9 → ℤ) :
    mirrorRoot θ (mirror9 8 v) = v + (wOf v 7) • delta := by
  apply ext9
  · rw [wOf_mirrorRoot', (mirror_closing v).1, wOf_add, wOf_smul, wOf_delta, smul_zero, add_zero]
    simp only [pair_sub_left, pair_smul_left, pair_theta]
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, theta_seven]
    ring
  · rw [frame_mirrorRoot, (mirror_closing v).2, frameOf_add, frameOf_smul, frameOf_delta]; ring

/-- The other order: closing node first, then theta: the shift the other way. -/
theorem closing_then_theta (v : Fin 9 → ℤ) :
    mirror9 8 (mirrorRoot θ v) = v - (wOf v 7) • delta := by
  apply ext9
  · rw [(mirror_closing _).1, wOf_mirrorRoot', wOf_sub, wOf_smul, wOf_delta, smul_zero, sub_zero]
    simp only [pair_theta]
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, theta_seven]
    ring
  · rw [(mirror_closing _).2, frame_mirrorRoot, wOf_mirrorRoot', frameOf_sub, frameOf_smul,
      frameOf_delta]
    simp only [pair_theta, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, theta_seven]
    ring

/-- **The frame moves.** For a root `alpha + n delta`, mirror in theta then in the closing node gives
`alpha + (n + g) delta` with `g` the ceiling of Ground at the roof: g is -2..2, 2 only for theta,
-2 only for -theta. Counts of the 240: 1, 56, 126, 56, 1 (E8Storeys `grade_card`; the 126 are E7's
roots, `grade_zero`). -/
theorem frame_move (α : Fin 8 → ℤ) (n : ℤ) (hα : IsRoot E8 α) :
    mirrorRoot θ (mirror9 8 (ofPair α n)) = ofPair α (n + ceiling 7 α) ∧
    (-2 ≤ ceiling 7 α ∧ ceiling 7 α ≤ 2) ∧ (ceiling 7 α = 2 ↔ α = θ) ∧
      (ceiling 7 α = -2 ↔ α = -θ) := by
  have hs : α ∈ Storey 8 := by
    show α ∈ towerSet 8
    rw [towerSet_eight]; exact hα
  refine ⟨?_, ceiling_roof hs⟩
  rw [theta_then_closing]
  apply ext9
  · rw [wOf_add, wOf_smul, wOf_delta, smul_zero, add_zero, wOf_ofPair, wOf_ofPair]
  · rw [frameOf_add, frameOf_smul, frameOf_delta, frameOf_ofPair, frameOf_ofPair, wOf_ofPair]
    simp [ceiling]

/-- The counts of roots by frame move: 1, 56, 126, 56, 1 (re-export). -/
theorem frame_move_counts :
    (grade 2).ncard = 1 ∧ (grade 1).ncard = 56 ∧ (grade 0).ncard = 126 ∧
      (grade (-1)).ncard = 56 ∧ (grade (-2)).ncard = 1 := grade_card

/-- Every one of the nine mirrors keeps the form of E9 (so keeps the roots of E9). -/
theorem mirror9_form (i : Fin 9) (v : Fin 9 → ℤ) : form9 (mirror9 i v) = form9 v := by
  induction i using Fin.lastCases with
  | last =>
    change form9 (mirror9 8 v) = form9 v
    rw [form9_eq, form9_eq, (mirror_closing v).1]
    have p1 : pair (wOf v) θ = wOf v 7 := pair_theta _
    have p2 : pair θ (wOf v) = wOf v 7 := by rw [pair_comm]; exact pair_theta _
    simp only [pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right, p1, p2,
      pair_theta_theta]
    ring
  | cast j =>
    rw [form9_eq, form9_eq, (mirror_node j v).1, pair_refl]

theorem mirror9_invol (i : Fin 9) (v : Fin 9 → ℤ) : mirror9 i (mirror9 i v) = v := by
  have hd : C9 i i = 2 := by revert i; decide
  have h : (C9 *ᵥ mirror9 i v) i = -(C9 *ᵥ v) i := by
    unfold mirror9
    rw [mulVec_sub, mulVec_smul]
    simp [hd] <;> ring
  calc mirror9 i (mirror9 i v) = mirror9 i v - (C9 *ᵥ mirror9 i v) i • Pi.single i 1 := rfl
    _ = v := by
      rw [h, neg_smul, sub_neg_eq_add]
      unfold mirror9
      abel

theorem mirror9_add_delta (i : Fin 9) (x : Fin 9 → ℤ) (m : ℤ) :
    mirror9 i (x + m • delta) = mirror9 i x + m • delta := by
  unfold mirror9
  rw [mulVec_add, mulVec_smul, C9_delta, smul_zero, add_zero]
  abel

/-! ### Every mirror in a root is a word in the nine mirrors; so is every shift by a root -/

/-- Words in the nine mirrors: the smallest set of maps containing the identity and the nine
mirrors and closed under composition (and under pointwise equality). -/
inductive InGroup : ((Fin 9 → ℤ) → (Fin 9 → ℤ)) → Prop
  | id : InGroup fun v => v
  | mirror (i : Fin 9) : InGroup (mirror9 i)
  | comp {f g : (Fin 9 → ℤ) → (Fin 9 → ℤ)} : InGroup f → InGroup g → InGroup fun v => f (g v)
  | congr {f g : (Fin 9 → ℤ) → (Fin 9 → ℤ)} : (∀ v, f v = g v) → InGroup g → InGroup f

theorem mirrorRoot_single (j : Fin 8) (v : Fin 9 → ℤ) :
    mirrorRoot (Pi.single j 1) v = mirror9 j.castSucc v := by
  unfold mirrorRoot mirror9
  rw [pair_single_right, node_pairing, ofPair_single]

theorem conj_mirrorRoot (j : Fin 8) (β : Fin 8 → ℤ) (v : Fin 9 → ℤ) :
    mirror9 j.castSucc (mirrorRoot β (mirror9 j.castSucc v)) = mirrorRoot (refl E8 j β) v := by
  have h1 := mirror_node j v
  have h2 := mirror_node j (mirrorRoot β (mirror9 j.castSucc v))
  apply ext9
  · rw [h2.1, wOf_mirrorRoot' β, h1.1, refl_sub_smul, refl_refl, pair_refl_left,
      wOf_mirrorRoot' (refl E8 j β)]
  · rw [h2.2, frame_mirrorRoot β, h1.2, frame_mirrorRoot (refl E8 j β)]

/-- The mirror in every root of E8 is a word in the nine mirrors (induction along the reflections
that make the roots). -/
theorem mirrorRoot_in_group (β : Fin 8 → ℤ) (h : IsRoot E8 β) : InGroup (mirrorRoot β) := by
  induction h with
  | simple j =>
    exact InGroup.congr (fun v => mirrorRoot_single j v) (InGroup.mirror _)
  | @refl j v hv ih =>
    exact InGroup.congr (fun w => (conj_mirrorRoot j v w).symm)
      (InGroup.comp (InGroup.mirror _) (InGroup.comp ih (InGroup.mirror _)))

/-- The roots reached from theta by E8's mirrors. -/
inductive OrbitTheta : (Fin 8 → ℤ) → Prop
  | base : OrbitTheta θ
  | step (i : Fin 8) {v : Fin 8 → ℤ} : OrbitTheta v → OrbitTheta (refl E8 i v)

/-- A word of E8's mirrors applied to a vector. -/
def word (l : List (Fin 8)) (v : Fin 8 → ℤ) : Fin 8 → ℤ := l.foldr (fun i acc => refl E8 i acc) v

theorem orbit_word (l : List (Fin 8)) : OrbitTheta (word l θ) := by
  induction l with
  | nil => exact OrbitTheta.base
  | cons i l ih => exact OrbitTheta.step i ih

/-- Words (by breadth-first search over the 240 roots) from theta to each simple root. -/
def words : Fin 8 → List (Fin 8) :=
  ![[2, 3, 4, 5, 6, 7, 1, 3, 4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7],
    [3, 4, 5, 6, 7, 2, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7],
    [3, 4, 5, 6, 7, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7],
    [4, 5, 6, 7, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7],
    [5, 6, 7, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7],
    [6, 7, 4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7],
    [7, 5, 4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7],
    [6, 5, 4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7]]

theorem words_ok : ∀ j : Fin 8, Pi.single j 1 = word (words j) θ := by decide +kernel

/-- Every root of E8 is reached from theta by E8's mirrors (E8 has one orbit of roots). -/
theorem root_in_orbit (β : Fin 8 → ℤ) (h : IsRoot E8 β) : OrbitTheta β := by
  induction h with
  | simple j => rw [words_ok j]; exact orbit_word _
  | @refl j v hv ih => exact OrbitTheta.step j ih

theorem shiftBy_theta (v : Fin 9 → ℤ) : shiftBy θ v = mirrorRoot θ (mirror9 8 v) := by
  unfold shiftBy
  rw [pair_theta]
  exact (theta_then_closing v).symm

theorem conj_shift (j : Fin 8) (β : Fin 8 → ℤ) (v : Fin 9 → ℤ) :
    mirror9 j.castSucc (shiftBy β (mirror9 j.castSucc v)) = shiftBy (refl E8 j β) v := by
  have h1 := mirror_node j v
  unfold shiftBy
  rw [mirror9_add_delta, mirror9_invol, h1.1, pair_refl_left]

theorem shift_orbit (β : Fin 8 → ℤ) (h : OrbitTheta β) : InGroup (shiftBy β) := by
  induction h with
  | base =>
    exact InGroup.congr shiftBy_theta
      (InGroup.comp (mirrorRoot_in_group θ θ_isRoot) (InGroup.mirror 8))
  | @step j v hv ih =>
    exact InGroup.congr (fun w => (conj_shift j v w).symm)
      (InGroup.comp (InGroup.mirror _) (InGroup.comp ih (InGroup.mirror _)))

/-- **Shifts by every root.** For every root `beta` of E8, the shift of the frame count by the
pairing with `beta` is a word in the nine mirrors. -/
theorem shift_in_group (β : Fin 8 → ℤ) (h : IsRoot E8 β) : InGroup (shiftBy β) :=
  shift_orbit β (root_in_orbit β h)

/-- What a shift does: `alpha + n delta` goes to `alpha + (n + <alpha, beta>) delta`. -/
theorem shiftBy_ofPair (β α : Fin 8 → ℤ) (n : ℤ) :
    shiftBy β (ofPair α n) = ofPair α (n + pair α β) := by
  unfold shiftBy
  apply ext9
  · rw [wOf_add, wOf_smul, wOf_delta, smul_zero, add_zero, wOf_ofPair, wOf_ofPair]
  · rw [frameOf_add, frameOf_smul, frameOf_delta, frameOf_ofPair, frameOf_ofPair, wOf_ofPair]
    ring

/-! ## Item 5: one node further -/

/-- Upper triangular integer factor of the certificate for the ten-node diagram (nodes in reverse
order). -/
def T10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 3, -2, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 4, -3, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 5, -4, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 6, -5, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 7, -6, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 8, -7, -7, 0;
     0, 0, 0, 0, 0, 0, 0, 9, -7, -8;
     0, 0, 0, 0, 0, 0, 0, 0, 4, -7;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- The weights of the certificate; one is negative. -/
def N10 : Fin 10 → ℤ := ![1260, 420, 210, 126, 84, 60, 45, 35, 70, -630]

/-- The ten-node matrix with its nodes in reverse order. -/
def C10rev : Matrix (Fin 10) (Fin 10) ℤ := C10.submatrix Fin.revPerm Fin.revPerm

theorem T10_upper : T10.IsUpperTriangular := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | decide

theorem C10_fac : (2520 : ℤ) • C10rev = T10ᵀ * diagonal N10 * T10 := by decide +kernel

/-- **One node further.** The ten-node diagram (one more node hanging on the closing node) has
Cartan determinant exactly -1. With nine nodes the form has one direction of length nought; with
ten its determinant is minus one. -/
theorem C10_det : C10.det = -1 := by
  have h := congrArg Matrix.det C10_fac
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_of_isUpperTriangular T10_upper] at h
  have hp : ∏ i, T10 i i = 1451520 := by decide +kernel
  have hn : ∏ i, N10 i = -(1260 * 420 * 210 * 126 * 84 * 60 * 45 * 35 * 70 * 630) := by
    decide +kernel
  have hr : C10rev.det = C10.det := Matrix.det_submatrix_equiv_self Fin.revPerm C10
  rw [hp, hn, Fintype.card_fin, hr] at h
  have hk : (2520 : ℤ) ^ 10 ≠ 0 := by norm_num
  apply mul_left_cancel₀ hk
  rw [h]; norm_num

/-! ## Item 6: the two 30s -/

/-- Two 30s: the marks of delta add to 30 (the height of theta, 29, plus one for the closing node),
and the 15th power of E8's Coxeter element is minus the identity. The tie is textbook (the Coxeter
number is the height of the highest root plus one): not proved here. -/
theorem two_thirties :
    ∑ i, delta i = 30 ∧
      Physics.E8.RootsAsPieces.coxeter E8 Physics.E8.RootsAsPieces.colA8 Physics.E8.RootsAsPieces.colB8 ^ 15 = -1 :=
  ⟨delta_sum, coxeter_fifteen⟩

end Physics.Stack.Nine
