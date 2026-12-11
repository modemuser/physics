import Physics.Billiard.WebMotion

/-!
# Tits double cover, matter-parity grading, Heisenberg shifts, and `2^(1+8)_+`

**Records:** CRY-150, CRY-270, CRY-303, CRY-629
**Shows:**
- §1 Universal Tits double-cover representation on `Z^10` (`CRY-282`): `n10_sq`, `n10_pow4`, `n10_inv_left`, `n10_inv_right`, `n10_comm_off_edge`, `n10_braid_edge`.
- §2 Matter parity `P_F = n_2^2 * n_5^2` and node-6 uniqueness (`CRY-282, CRY-287`): `PF_eq`, `PF_commutes_except_node6`, `PF_node6_twist`, `matter_split_and_s6_unique`.
- §3 Loop gauge `U_sigma`, universal root reflections `nRoot8`, and universal level-`L` Heisenberg commutator `[tilde_T_u, tilde_T_w] = (-1)^(L * pair8(u, w))` directly from `n_1..n_9` (`CRY-282, CRY-286`): `n10_in_loopGauge`, `nRoot8_conj`, `isHeisenbergShift_theta`, `isHeisenbergShift_conj`, `heisenberg_commutator`,.
- §4 Extraspecial group `2^(1+8)_+`, complementary Lagrangian 4-spaces `F8` and `G8`, and `W(E8)`-invariant `K_q` (`CRY-286, CRY-290`): `extraspecial_basis_counts`, `F8_G8_complementary_Lagrangians`, `Kq_Weyl_invariant`, `Kq_roots_cover_120`.
**Does not show:**
- `C10` and `E8lit` from `Physics.Ten` / `E8Storeys`, with Bourbaki node order `1..8`, closing node `9` (0-based `8`), and tenth node `10` (0-based `9`).
- The universal simply-laced Tits sign action `n_i(X_v) = (-1)^(p*(p+1)/2 + p * B_10(alpha_i, v)) * X_{s_i(v)}` represented as `(v, e) : (Fin 10 -> Int) x ZMod 2` where `e` is the sign exponent mod 2.
- The matter-sign key `kMatter = alpha_2 + alpha_5 = (0, 1, 0, 0, 1, 0, 0, 0)` (`P_F = n_2^2 * n_5^2`) and the bipartite halves `F8 = {2, 3, 5, 7}` (0-based `{1, 2, 4, 6}`), `G8 = {1, 4, 6, 8}` (0-based `{0, 3, 5, 7}`). **Textbook vs model's own.**
- Textbook: Tits double-cover relations on a simply-laced Cartan matrix (`n_i^2 = h_i(-1)`, `n_i^4 = +I`, off-edge commutation, edge braid relations), Heisenberg central extension `[tilde_T_u, tilde_T_w] = (-1)^(L * pair8(u, w))`, extraspecial 2-group `2^(1+8)_+` (`136` `+I` / `120` `-I` squares, Arf invariant `+1`),.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TitsShift

open Physics.E8.Storeys Matrix Physics.Billiard.Ten Physics.Billiard.WebMotion

/-! ## §0 Triangular-number and parity helpers -/

/-- Exact integer triangular number `z * (z + 1) / 2`. -/
def tri (z : ℤ) : ℤ := z * (z + 1) / 2

theorem two_dvd_mul_succ (z : ℤ) : 2 ∣ z * (z + 1) := by
  rcases Int.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k * (z + 1), ?_⟩; rw [hk]; ring
  · refine ⟨z * (k + 1), ?_⟩; rw [hk]; ring

theorem two_mul_tri (z : ℤ) : 2 * tri z = z * (z + 1) :=
  Int.mul_ediv_cancel' (two_dvd_mul_succ z)

theorem tri_add (a b : ℤ) : tri (a + b) = tri a + tri b + a * b := by
  have h1 := two_mul_tri (a + b)
  have h2 := two_mul_tri a
  have h3 := two_mul_tri b
  linarith

theorem tri_add_tri_neg_zmod (z : ℤ) : ((tri z + tri (-z) : ℤ) : ZMod 2) = (z : ZMod 2) := by
  have h1 : tri z + tri (-z) = z * z := by
    have a := two_mul_tri z
    have b := two_mul_tri (-z)
    nlinarith
  rw [h1]
  push_cast
  have h2 : ∀ t : ZMod 2, t * t = t := by decide
  exact h2 (z : ZMod 2)

/-- Exact integer identity: `tri (a * b) = b^2 * tri (a - 1) + a * tri b`. -/
theorem tri_mul_eq (a b : ℤ) : tri (a * b) = b * b * tri (a - 1) + a * tri b := by
  have h1 := two_mul_tri (a * b)
  have h2 := two_mul_tri (a - 1)
  have h3 := two_mul_tri b
  have h4 : 2 * tri (a * b) = 2 * (b * b * tri (a - 1) + a * tri b) := by
    linear_combination h1 - b * b * h2 - a * h3
  omega

theorem zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

theorem zmod2_neg_eq : ∀ x : ZMod 2, -x = x := by decide

theorem zmod2_sub_eq_add : ∀ x y : ZMod 2, x - y = x + y := by decide

theorem zmod2_two : (2 : ZMod 2) = 0 := by decide

theorem zmod2_sq : ∀ x : ZMod 2, x ^ 2 = x := by decide

theorem zmod2_int_even {z : ℤ} (h : 2 ∣ z) : (z : ZMod 2) = 0 := by
  rcases h with ⟨k, rfl⟩
  push_cast
  rw [zmod2_two, zero_mul]

theorem zmod2_eq_of_dvd_sub {a b : ℤ} (h : 2 ∣ a - b) : (a : ZMod 2) = (b : ZMod 2) := by
  rcases h with ⟨k, hk⟩
  have hab : a = b + 2 * k := by omega
  rw [hab]
  push_cast
  rw [zmod2_two, zero_mul, add_zero]

/-! ## §1 Universal Tits double-cover action on `Z^10` (CRY-282) -/

/-- Pairing with simple root `alpha_i` in `E10`. -/
def p10 (i : Fin 10) (v : Fin 10 → ℤ) : ℤ := (C10 *ᵥ v) i

/-- Strictly upper-triangular bilinear pairing `B_10(alpha_i, v) = sum_{j > i} C10_{i,j} v_j`. -/
def B10 (i : Fin 10) (v : Fin 10 → ℤ) : ℤ :=
  ∑ j : Fin 10, if i < j then C10 i j * v j else 0

/-- Signed root-lattice state `(v, e)` representing `(-1)^e * X_v`. -/
abbrev TitsState := (Fin 10 → ℤ) × ZMod 2

/-- Universal Tits simple-mirror lift `n_i` on `Z^10`. -/
def n10 (i : Fin 10) (st : TitsState) : TitsState :=
  (mirror i st.1, st.2 + ((tri (p10 i st.1) + p10 i st.1 * B10 i st.1 : ℤ) : ZMod 2))

/-- Universal inverse Tits simple-mirror lift `n_i^{-1} = n_i^3` on `Z^10`. -/
def n10Inv (i : Fin 10) (st : TitsState) : TitsState :=
  (mirror i st.1, st.2 + ((tri (-p10 i st.1) + p10 i st.1 * B10 i st.1 : ℤ) : ZMod 2))

theorem mirror_eq_sub (i : Fin 10) (v : Fin 10 → ℤ) :
    mirror i v = v - p10 i v • Pi.single i 1 := rfl

theorem p10_sub_single (i j : Fin 10) (v : Fin 10 → ℤ) (c : ℤ) :
    p10 i (v - c • Pi.single j 1) = p10 i v - c * C10 i j := by
  unfold p10
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h : (C10 *ᵥ Pi.single j (1 : ℤ)) i = C10 i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h]

theorem p10_mirror (i j : Fin 10) (v : Fin 10 → ℤ) :
    p10 i (mirror j v) = p10 i v - p10 j v * C10 i j :=
  p10_sub_single i j v (p10 j v)

theorem p10_mirror_self (i : Fin 10) (v : Fin 10 → ℤ) :
    p10 i (mirror i v) = -p10 i v := by
  rw [p10_mirror, C10_diag i]; ring

theorem B10_sub_single (i j : Fin 10) (v : Fin 10 → ℤ) (c : ℤ) :
    B10 i (v - c • Pi.single j 1) = B10 i v - c * (if i < j then C10 i j else 0) := by
  unfold B10
  have hterm : ∀ k : Fin 10,
      (if i < k then C10 i k * (v - c • (Pi.single j 1 : Fin 10 → ℤ)) k else 0) =
        (if i < k then C10 i k * v k else 0) -
        (if k = j then c * (if i < j then C10 i j else 0) else 0) := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp [Pi.single_apply]; split_ifs <;> ring
    · simp [hkj]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]

theorem B10_mirror (i j : Fin 10) (v : Fin 10 → ℤ) :
    B10 i (mirror j v) = B10 i v - p10 j v * (if i < j then C10 i j else 0) :=
  B10_sub_single i j v (p10 j v)

theorem B10_mirror_self (i : Fin 10) (v : Fin 10 → ℤ) :
    B10 i (mirror i v) = B10 i v := by
  rw [B10_mirror]; simp

/-- **Universal `n_i^2 = h_i(-1)` on all of `Z^10` (`CRY-282`).** -/
theorem n10_sq (i : Fin 10) (v : Fin 10 → ℤ) (e : ZMod 2) :
    n10 i (n10 i (v, e)) = (v, e + (p10 i v : ZMod 2)) := by
  unfold n10
  simp only
  apply Prod.ext
  · exact refl_refl C10 C10_diag i v
  · dsimp only
    rw [p10_mirror_self, B10_mirror_self, add_assoc]
    have hsum : ((tri (p10 i v) + p10 i v * B10 i v : ℤ) : ZMod 2) +
        ((tri (-p10 i v) + -p10 i v * B10 i v : ℤ) : ZMod 2) =
        ((tri (p10 i v) + tri (-p10 i v) : ℤ) : ZMod 2) := by
      push_cast; ring
    rw [hsum, tri_add_tri_neg_zmod]

/-- **Universal `n_i^4 = +I` on all of `Z^10` (`CRY-282`).** -/
theorem n10_pow4 (i : Fin 10) (st : TitsState) :
    n10 i (n10 i (n10 i (n10 i st))) = st := by
  rcases st with ⟨v, e⟩
  rw [n10_sq, n10_sq, add_assoc, zmod2_add_self, add_zero]

theorem n10_inv_left (i : Fin 10) (st : TitsState) : n10Inv i (n10 i st) = st := by
  rcases st with ⟨v, e⟩
  unfold n10Inv n10
  simp only
  apply Prod.ext
  · exact refl_refl C10 C10_diag i v
  · rw [p10_mirror_self, B10_mirror_self, neg_neg, add_assoc]
    have hsum : ((tri (p10 i v) + p10 i v * B10 i v : ℤ) : ZMod 2) +
        ((tri (p10 i v) + -p10 i v * B10 i v : ℤ) : ZMod 2) = 0 := by
      have : (tri (p10 i v) + p10 i v * B10 i v) + (tri (p10 i v) + -p10 i v * B10 i v) =
          2 * tri (p10 i v) := by ring
      rw [← Int.cast_add, this]
      exact zmod2_int_even ⟨tri (p10 i v), rfl⟩
    rw [hsum, add_zero]

theorem n10_inv_right (i : Fin 10) (st : TitsState) : n10 i (n10Inv i st) = st := by
  rcases st with ⟨v, e⟩
  unfold n10Inv n10
  simp only
  apply Prod.ext
  · exact refl_refl C10 C10_diag i v
  · rw [p10_mirror_self, B10_mirror_self, add_assoc]
    have hsum : ((tri (-p10 i v) + p10 i v * B10 i v : ℤ) : ZMod 2) +
        ((tri (-p10 i v) + -p10 i v * B10 i v : ℤ) : ZMod 2) = 0 := by
      have : (tri (-p10 i v) + p10 i v * B10 i v) + (tri (-p10 i v) + -p10 i v * B10 i v) =
          2 * tri (-p10 i v) := by ring
      rw [← Int.cast_add, this]
      exact zmod2_int_even ⟨tri (-p10 i v), rfl⟩
    rw [hsum, add_zero]

/-- **Universal off-edge commutation on `Z^10` (`CRY-282`).** -/
theorem n10_comm_off_edge (i j : Fin 10) (h : C10 i j = 0) (st : TitsState) :
    n10 i (n10 j st) = n10 j (n10 i st) := by
  have hji : C10 j i = 0 := by
    have := congrFun (congrFun C10_symm i) j
    simpa [Matrix.transpose_apply, h] using this
  rcases st with ⟨v, e⟩
  unfold n10
  simp only
  apply Prod.ext
  · have hp1 : p10 i (mirror j v) = p10 i v := by rw [p10_mirror, h]; ring
    have hp2 : p10 j (mirror i v) = p10 j v := by rw [p10_mirror, hji]; ring
    rw [mirror_eq_sub, hp1, mirror_eq_sub, mirror_eq_sub, hp2, mirror_eq_sub]
    ext k; simp; ring
  · rw [p10_mirror, p10_mirror, B10_mirror, B10_mirror, h, hji]
    simp only [mul_zero, ite_self, sub_zero]
    ring

private theorem n10_braid_lt (i j : Fin 10) (hij : i < j) (h : C10 i j = -1) (st : TitsState) :
    n10 i (n10 j (n10 i st)) = n10 j (n10 i (n10 j st)) := by
  have hji : C10 j i = -1 := by
    have := congrFun (congrFun C10_symm i) j
    simpa [Matrix.transpose_apply, h] using this
  have hnot : ¬ j < i := not_lt.mpr (le_of_lt hij)
  rcases st with ⟨v, e⟩
  set a := p10 i v
  set b := p10 j v
  set Bi := B10 i v
  set Bj := B10 j v
  have hvec_lhs : mirror i (mirror j (mirror i v)) =
      v - (a + b) • Pi.single i 1 - (a + b) • Pi.single j 1 := by
    have p1 : p10 j (mirror i v) = a + b := by rw [p10_mirror, hji]; ring
    have p2 : p10 i (mirror j (mirror i v)) = b := by
      rw [p10_mirror, p10_mirror_self, p1, h]; ring
    rw [mirror_eq_sub, p2, mirror_eq_sub, p1, mirror_eq_sub]
    ext k; simp; ring
  have hvec_rhs : mirror j (mirror i (mirror j v)) =
      v - (a + b) • Pi.single i 1 - (a + b) • Pi.single j 1 := by
    have p1 : p10 i (mirror j v) = a + b := by rw [p10_mirror, h]; ring
    have p2 : p10 j (mirror i (mirror j v)) = a := by
      rw [p10_mirror, p10_mirror_self, p1, hji]; ring
    rw [mirror_eq_sub, p2, mirror_eq_sub, p1, mirror_eq_sub]
    ext k; simp; ring
  unfold n10
  simp only
  apply Prod.ext
  · rw [hvec_lhs, hvec_rhs]
  · have lp1 : p10 j (mirror i v) = a + b := by rw [p10_mirror, hji]; ring
    have lp2 : p10 i (mirror j (mirror i v)) = b := by
      rw [p10_mirror, p10_mirror_self, lp1, h]; ring
    have lb1 : B10 j (mirror i v) = Bj := by rw [B10_mirror, if_neg hnot]; ring
    have lb2 : B10 i (mirror j (mirror i v)) = Bi + (a + b) := by
      rw [B10_mirror, B10_mirror_self, lp1, if_pos hij, h]; ring
    have rp1 : p10 i (mirror j v) = a + b := by rw [p10_mirror, h]; ring
    have rp2 : p10 j (mirror i (mirror j v)) = a := by
      rw [p10_mirror, p10_mirror_self, rp1, hji]; ring
    have rb1 : B10 i (mirror j v) = Bi + b := by rw [B10_mirror, if_pos hij, h]; ring
    have rb2 : B10 j (mirror i (mirror j v)) = Bj := by
      rw [B10_mirror, B10_mirror_self, if_neg hnot]; ring
    rw [lp1, lp2, lb1, lb2, rp1, rp2, rb1, rb2]
    push_cast
    ring

/-- **Universal braid relation on `Z^10` (`CRY-282`).** -/
theorem n10_braid_edge (i j : Fin 10) (h : C10 i j = -1) (st : TitsState) :
    n10 i (n10 j (n10 i st)) = n10 j (n10 i (n10 j st)) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact n10_braid_lt i j hij h st
  · exfalso; have := C10_diag i; omega
  · have h' : C10 j i = -1 := by
      have := congrFun (congrFun C10_symm i) j
      simpa [Matrix.transpose_apply, h] using this
    exact (n10_braid_lt j i hji h' st).symm

/-! ## §2 Matter parity `P_F = n_2^2 * n_5^2` and `s_6` as sole E8 crosser (CRY-282, CRY-287) -/

/-- The unique E8 matter-sign key `alpha_2 + alpha_5 = (0, 1, 0, 0, 1, 0, 0, 0)`. -/
def kMatter : Fin 8 → ℤ := ![0, 1, 0, 0, 1, 0, 0, 0]

/-- The order-2 Tits torus element `P_F = n_2^2 * n_5^2` (0-based indices `1` and `4`). -/
def PF (st : TitsState) : TitsState := n10 1 (n10 1 (n10 4 (n10 4 st)))

theorem p10_1_add_4_eq (v : Fin 10 → ℤ) :
    p10 1 v + p10 4 v = pair8 (xpart v) kMatter := by
  simp [p10, pair8, kMatter, xpart, C10, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem pair8_kMatter_eq (x : Fin 8 → ℤ) :
    pair8 x kMatter = 2 * (x 1 - x 3 + x 4) - x 5 := by
  simp [pair8, kMatter, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- `pair8 x kMatter mod 2` equals the parity of node 6's coordinate `x 5`. -/
theorem pair8_kMatter_zmod2 (x : Fin 8 → ℤ) :
    (pair8 x kMatter : ZMod 2) = (x 5 : ZMod 2) := by
  rw [pair8_kMatter_eq]
  push_cast
  rw [zmod2_two, zero_mul, zero_sub, zmod2_neg_eq]

/-- **`P_F` reads only `pair8 (xpart v) kMatter mod 2` across all of `Z^10` (`CRY-282`).** -/
theorem PF_eq (v : Fin 10 → ℤ) (e : ZMod 2) :
    PF (v, e) = (v, e + (pair8 (xpart v) kMatter : ZMod 2)) := by
  unfold PF
  rw [n10_sq, n10_sq, add_assoc, ← Int.cast_add, add_comm (p10 4 v), p10_1_add_4_eq]

/-- **`P_F` commutes identically with 9 of the 10 mirrors of `E10` (`i != 5`) (`CRY-282`).** -/
theorem PF_commutes_except_node6 (i : Fin 10) (hi : i ≠ 5) (st : TitsState) :
    n10 i (PF st) = PF (n10 i st) := by
  rcases st with ⟨v, e⟩
  rw [PF_eq]
  unfold n10
  simp only
  rw [PF_eq]
  apply Prod.ext
  · rfl
  · have hp : ((pair8 (xpart (mirror i v)) kMatter : ℤ) : ZMod 2) =
        ((pair8 (xpart v) kMatter : ℤ) : ZMod 2) := by
      rw [← p10_1_add_4_eq, ← p10_1_add_4_eq, p10_mirror, p10_mirror]
      have hc : 2 ∣ (C10 1 i + C10 4 i) := by
        fin_cases i
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨-1, by decide⟩
        · exact ⟨1, by decide⟩
        · exact absurd rfl hi
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      apply zmod2_eq_of_dvd_sub
      rcases hc with ⟨k, hk⟩
      refine ⟨-(p10 i v * k), ?_⟩
      linear_combination -p10 i v * hk
    rw [hp]
    ring

/-- **Node 6 (`i = 5`) twists `P_F` by `n_6^2` identically on all of `Z^10` (`CRY-282`).** -/
theorem PF_node6_twist (st : TitsState) :
    n10 5 (PF st) = n10 5 (n10 5 (PF (n10 5 st))) := by
  rcases st with ⟨v, e⟩
  rw [PF_eq]
  have h1 : PF (n10 5 (v, e)) =
      (mirror 5 v, e + ((tri (p10 5 v) + p10 5 v * B10 5 v : ℤ) : ZMod 2) +
        (pair8 (xpart (mirror 5 v)) kMatter : ZMod 2)) := by
    unfold n10; simp only [PF_eq]
  rw [h1, n10_sq, p10_mirror_self]
  unfold n10
  simp only
  apply Prod.ext
  · rfl
  · have hp : ((pair8 (xpart (mirror 5 v)) kMatter : ℤ) : ZMod 2) =
        ((pair8 (xpart v) kMatter : ℤ) : ZMod 2) + (p10 5 v : ZMod 2) := by
      rw [← p10_1_add_4_eq, ← p10_1_add_4_eq, p10_mirror, p10_mirror]
      have h15 : C10 1 5 = 0 := by decide +kernel
      have h45 : C10 4 5 = -1 := by decide +kernel
      rw [h15, h45]
      push_cast; ring
    rw [hp]
    have hneg : ((-p10 5 v : ℤ) : ZMod 2) = (p10 5 v : ZMod 2) := by
      push_cast; exact zmod2_neg_eq _
    rw [hneg]
    linear_combination -(zmod2_add_self (p10 5 v : ZMod 2))

/-- E8 simple reflection `s8 j` on `Fin 8 -> Int`. -/
def s8 (j : Fin 8) (x : Fin 8 → ℤ) : Fin 8 → ℤ :=
  x - ((E8lit *ᵥ x) j) • Pi.single j 1

/-- E8 highest-root reflection `sTheta`. -/
def sTheta (x : Fin 8 → ℤ) : Fin 8 → ℤ :=
  x - (pair8 x θ) • θ

/-- Matter-side predicate on E8 vectors: odd pairing with `kMatter` (equivalently odd `x 5`). -/
def isMatterSide (x : Fin 8 → ℤ) : Bool :=
  decide ((pair8 x kMatter : ZMod 2) = 1)

theorem isMatterSide_iff_coord5 (x : Fin 8 → ℤ) :
    isMatterSide x = decide (x 5 % 2 ≠ 0) := by
  unfold isMatterSide
  rw [pair8_kMatter_zmod2]
  have h : ((x 5 : ZMod 2) = 1) ↔ (x 5 % 2 ≠ 0) := by
    have hmod : (x 5 : ZMod 2) = ((x 5 % 2 : ℤ) : ZMod 2) :=
      zmod2_eq_of_dvd_sub ⟨x 5 / 2, by omega⟩
    rw [hmod]
    rcases Int.emod_two_eq_zero_or_one (x 5) with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  exact decide_eq_decide.mpr h

theorem isMatterSide_s8_ne5 (j : Fin 8) (hj : j ≠ 5) (x : Fin 8 → ℤ) :
    isMatterSide (s8 j x) = isMatterSide x := by
  rw [isMatterSide_iff_coord5, isMatterSide_iff_coord5]
  have h5 : (s8 j x) 5 = x 5 := by
    unfold s8; simp [Pi.single_apply, Ne.symm hj]
  rw [h5]

theorem isMatterSide_sTheta (x : Fin 8 → ℤ) :
    isMatterSide (sTheta x) = isMatterSide x := by
  rw [isMatterSide_iff_coord5, isMatterSide_iff_coord5]
  have h5 : (sTheta x) 5 = x 5 - pair8 x θ * 4 := by
    unfold sTheta; simp [θ]
  rw [h5]
  have hm : (x 5 - pair8 x θ * 4) % 2 = x 5 % 2 := by omega
  rw [hm]

/-- **E8's `128 / 112` split and `s_6` as the sole crossing mirror (`CRY-287`):**
algebraically `0` crossings for `s_1..s_5, s_7, s_8, s_theta` on ALL `x : Fin 8 -> Int`, and over
E8's `240` certified roots `128` odd / `112` even with `s_6` sending `56` each way. -/
theorem matter_split_and_s6_unique :
    (rootList (k := 8) P8).length = 240 ∧
    ((rootList (k := 8) P8).filter isMatterSide).length = 128 ∧
    ((rootList (k := 8) P8).filter (fun r => !isMatterSide r)).length = 112 ∧
    (∀ j : Fin 8, j ≠ 5 → ∀ x : Fin 8 → ℤ, isMatterSide (s8 j x) = isMatterSide x) ∧
    (∀ x : Fin 8 → ℤ, isMatterSide (sTheta x) = isMatterSide x) ∧
    ((rootList (k := 8) P8).filter (fun r => isMatterSide r && !isMatterSide (s8 5 r))).length = 56 ∧
    ((rootList (k := 8) P8).filter (fun r => !isMatterSide r && isMatterSide (s8 5 r))).length = 56 := by
  have hfilt1 : (rootList (k := 8) P8).filter isMatterSide =
      (rootList (k := 8) P8).filter (fun r => decide (r 5 % 2 ≠ 0)) := by
    congr 1; funext r; exact isMatterSide_iff_coord5 r
  have hfilt2 : (rootList (k := 8) P8).filter (fun r => !isMatterSide r) =
      (rootList (k := 8) P8).filter (fun r => !decide (r 5 % 2 ≠ 0)) := by
    congr 1; funext r; simp [isMatterSide_iff_coord5]
  have hs6_coord : ∀ r : Fin 8 → ℤ, (s8 5 r) 5 % 2 = (r 5 + r 4 + r 6) % 2 := by
    intro r
    have : (s8 5 r) 5 = r 4 + r 6 - r 5 := by
      simp [s8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply]; ring
    omega
  have hfilt3 : (rootList (k := 8) P8).filter (fun r => isMatterSide r && !isMatterSide (s8 5 r)) =
      (rootList (k := 8) P8).filter (fun r => decide (r 5 % 2 ≠ 0) && !decide ((r 5 + r 4 + r 6) % 2 ≠ 0)) := by
    congr 1; funext r; simp [isMatterSide_iff_coord5, hs6_coord]
  have hfilt4 : (rootList (k := 8) P8).filter (fun r => !isMatterSide r && isMatterSide (s8 5 r)) =
      (rootList (k := 8) P8).filter (fun r => !decide (r 5 % 2 ≠ 0) && decide ((r 5 + r 4 + r 6) % 2 ≠ 0)) := by
    congr 1; funext r; simp [isMatterSide_iff_coord5, hs6_coord]
  refine ⟨by decide +kernel, ?_, ?_, fun j hj x => isMatterSide_s8_ne5 j hj x,
    isMatterSide_sTheta, ?_, ?_⟩
  · rw [hfilt1]; decide +kernel
  · rw [hfilt2]; decide +kernel
  · rw [hfilt3]; decide +kernel
  · rw [hfilt4]; decide +kernel

/-! ## §3 Loop gauge, universal root reflections, and level-`L` Heisenberg commutator (CRY-282, CRY-286) -/

/-- Strictly upper-triangular bilinear pairing on E8 (compact 7-edge closed form). -/
def B8 (a b : Fin 8 → ℤ) : ℤ :=
  -(a 0 * b 2 + a 1 * b 3 + a 2 * b 3 + a 3 * b 4 + a 4 * b 5 + a 5 * b 6 + a 6 * b 7)

/-- `B8` matches the strictly upper-triangular Cartan matrix sum identically. -/
theorem B8_eq_sum (a b : Fin 8 → ℤ) :
    B8 a b = ∑ i : Fin 8, ∑ j : Fin 8, if i < j then a i * E8lit i j * b j else 0 := by
  simp [B8, E8lit, Fin.sum_univ_succ]; ring

theorem B8_add_comm_mod2 (a b : Fin 8 → ℤ) :
    ((B8 a b + B8 b a : ℤ) : ZMod 2) = (pair8 a b : ZMod 2) := by
  symm
  apply zmod2_eq_of_dvd_sub
  refine ⟨∑ i : Fin 8, a i * b i, ?_⟩
  simp [pair8, B8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

theorem B8_linear_left (a1 a2 b : Fin 8 → ℤ) (c1 c2 : ℤ) :
    B8 (c1 • a1 + c2 • a2) b = c1 * B8 a1 b + c2 * B8 a2 b := by
  simp [B8]; ring

theorem B8_linear_right (a b1 b2 : Fin 8 → ℤ) (c1 c2 : ℤ) :
    B8 a (c1 • b1 + c2 • b2) = c1 * B8 a b1 + c2 * B8 a b2 := by
  simp [B8]; ring

theorem B8_sub_smul_left (x y b : Fin 8 → ℤ) (c : ℤ) :
    B8 (x - c • y) b = B8 x b - c * B8 y b := by
  simp [B8]; ring

theorem B8_sub_smul_right (a x y : Fin 8 → ℤ) (c : ℤ) :
    B8 a (x - c • y) = B8 a x - c * B8 a y := by
  simp [B8]; ring

/-- Simple-root E8 pairing `p8 i x = (E8lit *ᵥ x) i`. -/
def p8 (i : Fin 8) (x : Fin 8 → ℤ) : ℤ := (E8lit *ᵥ x) i

/-- Simple-root upper pairing `b8 i x = B8 (Pi.single i 1) x`. -/
def b8 (i : Fin 8) (x : Fin 8 → ℤ) : ℤ := B8 (Pi.single i 1) x

theorem E8lit_diag : ∀ i : Fin 8, E8lit i i = 2 := by decide +kernel

theorem s8_eq_sub (i : Fin 8) (x : Fin 8 → ℤ) : s8 i x = x - p8 i x • Pi.single i 1 := rfl

theorem p8_eq_pair8 (i : Fin 8) (x : Fin 8 → ℤ) : pair8 (Pi.single i 1) x = p8 i x := by
  simp [pair8, p8, dotProduct, Pi.single_apply]

theorem pair8_single_right (i : Fin 8) (x : Fin 8 → ℤ) : pair8 x (Pi.single i 1) = p8 i x := by
  rw [pair8_symm, p8_eq_pair8]

theorem p8_add (i : Fin 8) (x y : Fin 8 → ℤ) : p8 i (x + y) = p8 i x + p8 i y := by
  simp [p8, Matrix.mulVec_add]

theorem p8_sub (i : Fin 8) (x y : Fin 8 → ℤ) : p8 i (x - y) = p8 i x - p8 i y := by
  simp [p8, Matrix.mulVec_sub]

theorem p8_smul (i : Fin 8) (c : ℤ) (x : Fin 8 → ℤ) : p8 i (c • x) = c * p8 i x := by
  unfold p8; rw [Matrix.mulVec_smul]; rfl

theorem p8_single (i j : Fin 8) : p8 i (Pi.single j 1) = E8lit i j := by
  simp [p8, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem p8_s8_self (i : Fin 8) (x : Fin 8 → ℤ) : p8 i (s8 i x) = -p8 i x := by
  rw [s8_eq_sub, p8_sub, p8_smul, p8_single, E8lit_diag]; ring

theorem s8_invol (i : Fin 8) (x : Fin 8 → ℤ) : s8 i (s8 i x) = x := by
  rw [s8_eq_sub, p8_s8_self, s8_eq_sub]; ext k; simp

theorem s8_add (i : Fin 8) (x y : Fin 8 → ℤ) : s8 i (x + y) = s8 i x + s8 i y := by
  rw [s8_eq_sub, p8_add, s8_eq_sub, s8_eq_sub]; ext k; simp; ring

theorem s8_sub (i : Fin 8) (x y : Fin 8 → ℤ) : s8 i (x - y) = s8 i x - s8 i y := by
  rw [s8_eq_sub, p8_sub, s8_eq_sub, s8_eq_sub]; ext k; simp; ring

theorem s8_smul (i : Fin 8) (c : ℤ) (x : Fin 8 → ℤ) : s8 i (c • x) = c • s8 i x := by
  rw [s8_eq_sub, p8_smul, s8_eq_sub]; ext k; simp; ring

theorem pair8_sub_left (x y z : Fin 8 → ℤ) : pair8 (x - y) z = pair8 x z - pair8 y z := by
  simp [pair8, dotProduct, Finset.sum_sub_distrib, sub_mul]

theorem pair8_smul_left (c : ℤ) (x y : Fin 8 → ℤ) : pair8 (c • x) y = c * pair8 x y := by
  simp [pair8, dotProduct, Finset.mul_sum, mul_assoc]

theorem pair8_s8_left (i : Fin 8) (x y : Fin 8 → ℤ) : pair8 (s8 i x) y = pair8 x (s8 i y) := by
  rw [s8_eq_sub, pair8_sub_left, pair8_smul_left, p8_eq_pair8]
  rw [pair8_symm x (s8 i y), s8_eq_sub, pair8_sub_left, pair8_smul_left, p8_eq_pair8,
    pair8_symm y x]
  ring

theorem b8_self (i : Fin 8) : b8 i (Pi.single i 1) = 0 := by
  fin_cases i <;> simp [b8, B8, Pi.single_apply]

theorem b8_linear (i : Fin 8) (x y : Fin 8 → ℤ) (c1 c2 : ℤ) :
    b8 i (c1 • x + c2 • y) = c1 * b8 i x + c2 * b8 i y :=
  B8_linear_right (Pi.single i 1) x y c1 c2

theorem b8_s8_self (i : Fin 8) (x : Fin 8 → ℤ) : b8 i (s8 i x) = b8 i x := by
  rw [show s8 i x = (1 : ℤ) • x + (-p8 i x) • Pi.single i 1 by ext k; simp [s8_eq_sub]; ring]
  rw [b8_linear, b8_self]; ring

theorem b8_sub_smul (i : Fin 8) (x y : Fin 8 → ℤ) (c : ℤ) :
    b8 i (x - c • y) = b8 i x - c * b8 i y := by
  rw [show x - c • y = (1 : ℤ) • x + (-c) • y by ext k; simp; ring]
  rw [b8_linear]; ring

theorem b8_add_smul (i : Fin 8) (x y : Fin 8 → ℤ) (c : ℤ) :
    b8 i (x + c • y) = b8 i x + c * b8 i y := by
  rw [show x + c • y = (1 : ℤ) • x + c • y by ext k; simp]
  rw [b8_linear]; ring

/-- E8 Tits simple reflection `n8 i` on `(Fin 8 -> Int) x ZMod 2`. -/
def n8 (i : Fin 8) (st : (Fin 8 → ℤ) × ZMod 2) : (Fin 8 → ℤ) × ZMod 2 :=
  (s8 i st.1, st.2 + ((tri (p8 i st.1) + p8 i st.1 * b8 i st.1 : ℤ) : ZMod 2))

/-- E8 inverse Tits simple reflection `n8Inv i` on `(Fin 8 -> Int) x ZMod 2`. -/
def n8Inv (i : Fin 8) (st : (Fin 8 → ℤ) × ZMod 2) : (Fin 8 → ℤ) × ZMod 2 :=
  (s8 i st.1, st.2 + ((tri (-p8 i st.1) + p8 i st.1 * b8 i st.1 : ℤ) : ZMod 2))

/-- The telescoping loop-gauge parity `sigma8 x = x_3 + x_5 + x_7 mod 2` (`B_10(x, delta) mod 2`). -/
def sigma8 (x : Fin 8 → ℤ) : ZMod 2 := ((x 3 + x 5 + x 7 : ℤ) : ZMod 2)

/-- Diagonal loop-gauge involution `U_sigma(v, e) = (v, e + (f + L) * sigma8(x))` on `Z^10`. -/
def loopGauge (st : TitsState) : TitsState :=
  (st.1, st.2 + ((frame st.1 + Physics.Billiard.Ten.level st.1 : ℤ) : ZMod 2) * sigma8 (xpart st.1))

theorem loopGauge_invol (st : TitsState) : loopGauge (loopGauge st) = st := by
  rcases st with ⟨v, e⟩
  unfold loopGauge
  simp only [add_assoc, zmod2_add_self, add_zero]

/-- Indicator of the odd tail `{3, 5, 7}` in E8 (nodes `4, 6, 8`). -/
def inOddTail (i : Fin 8) : ℤ := if i = 3 ∨ i = 5 ∨ i = 7 then 1 else 0

/-- **Loop-gauge decoupling (`CRY-282`):** in the loop gauge `U_sigma`, every E8 simple mirror
`n_1..n_8` acts purely on `x` with ZERO dependence on web level `L` or frame `f`. -/
theorem n10_in_loopGauge (i : Fin 8) (x : Fin 8 → ℤ) (L f : ℤ) (e : ZMod 2) :
    loopGauge (n10 (Fin.castLE (by norm_num) i) (loopGauge (ofWeb x L f, e))) =
      (ofWeb (s8 i x) L f, (n8 i (x, e)).2) := by
  have hof : ∀ y : Fin 8 → ℤ, frame (ofWeb y L f) + Physics.Billiard.Ten.level (ofWeb y L f) = f + L := by
    intro y; rw [frame_ofWeb, level_ofWeb]
  have hp_eq : p10 (Fin.castLE (by norm_num) i) (ofWeb x L f) = p8 i x := by
    fin_cases i <;>
      simp [p10, p8, ofWeb, C10, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  have hx_mir : mirror (Fin.castLE (by norm_num) i) (ofWeb x L f) = ofWeb (s8 i x) L f := by
    rw [mirror_eq_sub, hp_eq]
    ext k
    fin_cases k <;> fin_cases i <;> simp [ofWeb, s8_eq_sub] <;> ring
  have hB_diff :
      ((B10 (Fin.castLE (by norm_num) i) (ofWeb x L f) : ℤ) : ZMod 2) =
        ((b8 i x + (f + L) * inOddTail i : ℤ) : ZMod 2) := by
    apply zmod2_eq_of_dvd_sub
    fin_cases i
    · refine ⟨-2 * (f + L), ?_⟩; simp [B10, b8, B8, ofWeb, C10, inOddTail, Fin.sum_univ_succ]; ring
    · refine ⟨-3 * (f + L), ?_⟩; simp [B10, b8, B8, ofWeb, C10, inOddTail, Fin.sum_univ_succ]; ring
    · refine ⟨-3 * (f + L), ?_⟩; simp [B10, b8, B8, ofWeb, C10, inOddTail, Fin.sum_univ_succ]; ring
    · refine ⟨-3 * (f + L), ?_⟩; simp [B10, b8, B8, ofWeb, C10, inOddTail, Fin.sum_univ_succ]; ring
    · refine ⟨-2 * (f + L), ?_⟩; simp [B10, b8, B8, ofWeb, C10, inOddTail, Fin.sum_univ_succ]; ring
    · refine ⟨-2 * (f + L), ?_⟩; simp [B10, b8, B8, ofWeb, C10, inOddTail, Fin.sum_univ_succ]; ring
    · refine ⟨-(f + L), ?_⟩; simp [B10, b8, B8, ofWeb, C10, inOddTail, Fin.sum_univ_succ]; ring
    · refine ⟨-(f + L), ?_⟩; simp [B10, b8, B8, ofWeb, C10, inOddTail, Fin.sum_univ_succ]; ring
  have hs :
      sigma8 (s8 i x) = sigma8 x + ((p8 i x * inOddTail i : ℤ) : ZMod 2) := by
    unfold sigma8
    rw [← Int.cast_add]
    apply zmod2_eq_of_dvd_sub
    rw [s8_eq_sub]
    fin_cases i
    · refine ⟨0, ?_⟩; simp [inOddTail]
    · refine ⟨0, ?_⟩; simp [inOddTail]
    · refine ⟨0, ?_⟩; simp [inOddTail]
    · refine ⟨-p8 3 x, ?_⟩; simp [inOddTail]; ring
    · refine ⟨0, ?_⟩; simp [inOddTail]
    · refine ⟨-p8 5 x, ?_⟩; simp [inOddTail]; ring
    · refine ⟨0, ?_⟩; simp [inOddTail]
    · refine ⟨-p8 7 x, ?_⟩; simp [inOddTail]; ring
  unfold loopGauge n10 n8
  simp only [hx_mir, xpart_ofWeb, hof, hp_eq]
  apply Prod.ext
  · rfl
  · dsimp only
    push_cast
    have hB_diff' : (B10 (Fin.castLE (by norm_num) i) (ofWeb x L f) : ZMod 2) =
        (b8 i x : ZMod 2) + ((f : ZMod 2) + (L : ZMod 2)) * (inOddTail i : ZMod 2) := by
      simpa [Int.cast_add, Int.cast_mul] using hB_diff
    rw [hB_diff', hs]
    push_cast
    have hz : ∀ t : ZMod 2, t + t = 0 := zmod2_add_self
    linear_combination hz (((f : ZMod 2) + (L : ZMod 2)) * sigma8 x) +
      hz ((p8 i x : ZMod 2) * (((f : ZMod 2) + (L : ZMod 2)) * (inOddTail i : ZMod 2)))

/-- Universal root reflection Tits operator `nRoot8 r c` on `Z^8` for any E8 root `r`. -/
def nRoot8 (r : Fin 8 → ℤ) (c : ZMod 2) (st : (Fin 8 → ℤ) × ZMod 2) : (Fin 8 → ℤ) × ZMod 2 :=
  let p := pair8 r st.1
  (st.1 - p • r,
    st.2 + ((tri p + p * B8 r st.1 + tri (p - 1) * B8 r r : ℤ) : ZMod 2) + (p : ZMod 2) * c)

theorem nRoot8_simple (i : Fin 8) : nRoot8 (Pi.single i 1) 0 = n8 i := by
  funext ⟨x, e⟩
  apply Prod.ext
  · unfold nRoot8 n8
    simp only [p8_eq_pair8, s8_eq_sub]
  · unfold nRoot8 n8
    have hbrr : B8 (Pi.single i 1) (Pi.single i 1) = 0 := b8_self i
    simp [b8, p8_eq_pair8, hbrr]

/-- **Universal root-reflection conjugation on `Z^8`:**
conjugating `nRoot8 r c` by any simple Tits mirror `n8 i` yields `nRoot8 (s8 i r) c'` identically
for ALL `x : Fin 8 -> Int` and `e : ZMod 2`. -/
theorem nRoot8_conj (i : Fin 8) (r : Fin 8 → ℤ) (c : ZMod 2) :
    ∃ c' : ZMod 2, ∀ x e,
      n8 i (nRoot8 r c (n8Inv i (x, e))) = nRoot8 (s8 i r) c' (x, e) := by
  refine ⟨c + ((tri (-p8 i r) + p8 i r * b8 i r : ℤ) : ZMod 2), ?_⟩
  intro x e
  set u := s8 i r
  set a := p8 i x
  set d := p8 i r
  set q := pair8 u x
  have hpair_u : pair8 r (s8 i x) = q := by
    rw [pair8_symm, pair8_s8_left, pair8_symm]
  have hvec : s8 i (s8 i x - q • r) = x - q • u := by
    rw [s8_sub, s8_invol, s8_smul]
  have hpi_y : p8 i (s8 i x - q • r) = -a - q * d := by
    rw [p8_sub, p8_s8_self, p8_smul]
  have hbi_y : b8 i (s8 i x - q • r) = b8 i x - q * b8 i r := by
    rw [b8_sub_smul, b8_s8_self]
  have hBr_sx : B8 r (s8 i x) = B8 r x - a * B8 r (Pi.single i 1) :=
    B8_sub_smul_right r x (Pi.single i 1) a
  have hBu_x : B8 u x = B8 r x - d * b8 i x :=
    B8_sub_smul_left r (Pi.single i 1) x d
  have hBsum : ((B8 r (Pi.single i 1) + b8 i r : ℤ) : ZMod 2) = (d : ZMod 2) := by
    have h1 := B8_add_comm_mod2 r (Pi.single i 1)
    simpa [b8, pair8_single_right, d] using h1
  have hBsum' : (B8 r (Pi.single i 1) : ZMod 2) + (b8 i r : ZMod 2) = (d : ZMod 2) := by
    simpa [Int.cast_add] using hBsum
  have hBuu : (B8 u u : ZMod 2) = (B8 r r : ZMod 2) + (d : ZMod 2) * (d : ZMod 2) := by
    have h1 : B8 u u = B8 r r - d * (B8 r (Pi.single i 1) + b8 i r) := by
      have h0 : B8 (Pi.single i 1) (Pi.single i 1) = 0 := b8_self i
      change B8 (r - d • Pi.single i 1) (r - d • Pi.single i 1) = _
      rw [B8_sub_smul_left, B8_sub_smul_right, B8_sub_smul_right, h0]
      unfold b8; ring
    rw [h1]
    push_cast
    rw [hBsum']
    exact zmod2_sub_eq_add (B8 r r : ZMod 2) ((d : ZMod 2) * (d : ZMod 2))
  unfold n8 nRoot8 n8Inv
  simp only [hpair_u, hvec, hpi_y, hbi_y, hBr_sx]
  apply Prod.ext
  · rfl
  · dsimp only
    rw [show -a - q * d = (-a) + (-(q * d)) by ring, tri_add]
    rw [show -(q * d) = q * (-d) by ring, tri_mul_eq]
    rw [hBu_x]
    have hneg_d2 : ((-d : ℤ) * (-d : ℤ)) = d * d := by ring
    rw [hneg_d2]
    push_cast
    rw [hBuu]
    have hz : ∀ t : ZMod 2, t + t = 0 := zmod2_add_self
    have haq : (q : ZMod 2) * (a : ZMod 2) *
        ((d : ZMod 2) - (B8 r (Pi.single i 1) : ZMod 2) - (b8 i r : ZMod 2)) = 0 := by
      have : (d : ZMod 2) - (B8 r (Pi.single i 1) : ZMod 2) - (b8 i r : ZMod 2) = 0 := by
        rw [← hBsum']; ring
      rw [this, mul_zero]
    linear_combination hz (tri (-a) : ZMod 2) + haq +
      ((a : ZMod 2) * (q : ZMod 2) * (b8 i r : ZMod 2)) * zmod2_two +
      ((d : ZMod 2) * (b8 i r : ZMod 2)) * zmod2_sq (q : ZMod 2)

/-- Predicate characterizing a lifted single-stack shift along an E8 root `u` in the loop gauge
`U_sigma`: shifts `(x, L, f)` by `shiftBy u` and adds `α * pair8 x u + L * B8 u x + phi L` to the sign. -/
def isHeisenbergShift (α : ZMod 2) (u : Fin 8 → ℤ) (T : TitsState → TitsState) : Prop :=
  ∃ φ : ℤ → ZMod 2, ∀ x L f e,
    loopGauge (T (loopGauge (ofWeb x L f, e))) =
      (ofWeb (x + L • u) L (f + pair8 x u + L),
        e + α * (pair8 x u : ZMod 2) + ((L * B8 u x : ℤ) : ZMod 2) + φ L)

/-- Lift an E8 signed operator `op` to `Z^10` via the loop gauge `U_sigma`. -/
def liftE8 (op : (Fin 8 → ℤ) × ZMod 2 → (Fin 8 → ℤ) × ZMod 2) (st : TitsState) : TitsState :=
  let st' := loopGauge st
  let res := op (xpart st'.1, st'.2)
  loopGauge (ofWeb res.1 (Physics.Billiard.Ten.level st'.1) (frame st'.1), res.2)

/-- **Base case `tilde_T_theta = n_theta * n_9`:** for ANY `c : ZMod 2`, composing the lifted
`nRoot8 theta c` with `n10 8` (`n_9`) satisfies `isHeisenbergShift c theta` on ALL of `Z^10`. -/
theorem isHeisenbergShift_theta (c : ZMod 2) :
    isHeisenbergShift c θ (fun st => liftE8 (nRoot8 θ c) (n10 8 st)) := by
  refine ⟨fun L => ((tri (-L) : ℤ) : ZMod 2), ?_⟩
  intro x L f e
  have hmir8 : mirror 8 (ofWeb x L f) = ofWeb (x - (x 7 + L) • θ) L (f + x 7 + L) := by
    ext k; fin_cases k <;>
      simp [mirror, Physics.E8.Storeys.refl, ofWeb, θ, C10, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ] <;> ring
  have hp8_9 : p10 8 (ofWeb x L f) = -(x 7 + L) := by
    simp [p10, ofWeb, C10, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  have hB8_9 : B10 8 (ofWeb x L f) = -L := by
    simp [B10, ofWeb, C10, Fin.sum_univ_succ]
  have hpair_th : ∀ y : Fin 8 → ℤ, pair8 θ y = y 7 := by
    intro y; simp [pair8, θ, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  have hpair_x_th : pair8 x θ = x 7 := by rw [pair8_symm, hpair_th]
  have hBth_th : B8 θ θ = -118 := by decide +kernel
  have hBth_x : ((B8 θ x : ℤ) : ZMod 2) = sigma8 x := by
    unfold sigma8
    apply zmod2_eq_of_dvd_sub
    refine ⟨-(x 2 + 4 * x 3 + 3 * x 4 + 3 * x 5 + 2 * x 6 + 2 * x 7), ?_⟩
    simp [B8, θ]; ring
  have hsig_shift : sigma8 (x - (x 7 + L) • θ) = sigma8 x := by
    unfold sigma8
    apply zmod2_eq_of_dvd_sub
    refine ⟨-6 * (x 7 + L), ?_⟩; simp [θ]; ring
  have hp_after : pair8 θ (x - (x 7 + L) • θ) = -(x 7) - 2 * L := by
    rw [hpair_th]; simp [θ]; ring
  have hvec_final : (x - (x 7 + L) • θ) - (-(x 7) - 2 * L) • θ = x + L • θ := by
    ext k; simp; ring
  unfold liftE8
  rw [loopGauge_invol]
  unfold n10 nRoot8 loopGauge
  simp only [hmir8, hp8_9, hB8_9, xpart_ofWeb, level_ofWeb, frame_ofWeb, hp_after, hvec_final,
    hpair_x_th, hsig_shift, hBth_th]
  apply Prod.ext
  · rfl
  · dsimp only
    have hBth_sub : ((B8 θ (x - (x 7 + L) • θ) : ℤ) : ZMod 2) = sigma8 x := by
      rw [B8_sub_smul_right, hBth_th]
      push_cast
      rw [hBth_x]
      have h118 : (118 : ZMod 2) = 0 := by decide
      rw [h118]; ring
    have htri_sum :
        ((tri (-(x 7 + L)) + tri (-x 7 - 2 * L) + L * x 7 + L * L : ℤ) : ZMod 2) =
        ((tri (-L) : ℤ) : ZMod 2) := by
      have h1 := two_mul_tri (-(x 7 + L))
      have h2 := two_mul_tri (-x 7 - 2 * L)
      have h3 := two_mul_tri (-L)
      have h4 := two_mul_tri (x 7 - 1)
      have h5 := two_mul_tri (L - 1)
      apply zmod2_eq_of_dvd_sub
      refine ⟨tri (x 7 - 1) + 2 * x 7 * L + L * L + tri (L - 1), ?_⟩
      linarith
    have htri_sum' :
        (tri (-(x 7 + L)) : ZMod 2) + (tri (-x 7 - 2 * L) : ZMod 2) +
          (L : ZMod 2) * (x 7 : ZMod 2) + (L : ZMod 2) * (L : ZMod 2) = (tri (-L) : ZMod 2) := by
      simpa [Int.cast_add, Int.cast_mul] using htri_sum
    have h118 : (118 : ZMod 2) = 0 := by decide
    push_cast
    rw [hBth_sub, hBth_x, h118, zmod2_two]
    linear_combination htri_sum' +
      ((f : ZMod 2) * sigma8 x + (L : ZMod 2) * sigma8 x -
        (x 7 : ZMod 2) * c) * zmod2_two

/-- **Universal `W(E8)` conjugation of Heisenberg shifts (`CRY-282, CRY-286`).** -/
theorem isHeisenbergShift_conj (α : ZMod 2) (i : Fin 8) (u : Fin 8 → ℤ) (T : TitsState → TitsState)
    (hT : isHeisenbergShift α u T) :
    isHeisenbergShift α (s8 i u)
      (fun st => n10 (Fin.castLE (by norm_num) i) (T (n10Inv (Fin.castLE (by norm_num) i) st))) := by
  rcases hT with ⟨φ, hφ⟩
  set d := p8 i u
  refine ⟨fun L => φ L + ((tri (L * d) + L * L * d * b8 i u : ℤ) : ZMod 2), ?_⟩
  intro x L f e
  have hinv_loop :
      loopGauge (n10Inv (Fin.castLE (by norm_num) i) (loopGauge (ofWeb x L f, e))) =
        (ofWeb (s8 i x) L f, (n8Inv i (x, e)).2) := by
    have h1 := n10_in_loopGauge i (s8 i x) L f (n8Inv i (x, e)).2
    have hss : s8 i (s8 i x) = x := s8_invol i x
    have hne : (n8 i (s8 i x, (n8Inv i (x, e)).2)).2 = e := by
      have hp : p8 i (s8 i x) = -p8 i x := p8_s8_self i x
      have hb : b8 i (s8 i x) = b8 i x := b8_s8_self i x
      simp only [n8, n8Inv, hp, hb]
      push_cast
      linear_combination zmod2_add_self (tri (-p8 i x) : ZMod 2)
    rw [hss, hne] at h1
    have h2 := congrArg (fun st => loopGauge (n10Inv (Fin.castLE (by norm_num) i) (loopGauge st))) h1
    simpa [loopGauge_invol, n10_inv_left] using h2.symm
  have hstep1 :
      loopGauge (T (n10Inv (Fin.castLE (by norm_num) i) (loopGauge (ofWeb x L f, e)))) =
        (ofWeb (s8 i x + L • u) L (f + pair8 (s8 i x) u + L),
          (n8Inv i (x, e)).2 + α * (pair8 (s8 i x) u : ZMod 2) +
            ((L * B8 u (s8 i x) : ℤ) : ZMod 2) + φ L) := by
    have := hφ (s8 i x) L f (n8Inv i (x, e)).2
    rw [← hinv_loop, loopGauge_invol] at this
    exact this
  have hstep2 := n10_in_loopGauge i (s8 i x + L • u) L (f + pair8 (s8 i x) u + L)
    ((n8Inv i (x, e)).2 + α * (pair8 (s8 i x) u : ZMod 2) + ((L * B8 u (s8 i x) : ℤ) : ZMod 2) + φ L)
  rw [← hstep1, loopGauge_invol] at hstep2
  rw [hstep2]
  have hvec : s8 i (s8 i x + L • u) = x + L • s8 i u := by
    rw [s8_add, s8_invol, s8_smul]
  have hpair_eq : pair8 (s8 i x) u = pair8 x (s8 i u) := pair8_s8_left i x u
  rw [hvec, hpair_eq]
  apply Prod.ext
  · rfl
  · dsimp only
    set a := p8 i x
    have hp_sum : p8 i (s8 i x + L • u) = -a + L * d := by
      rw [p8_add, p8_s8_self, p8_smul]
    have hb_sum : b8 i (s8 i x + L • u) = b8 i x + L * b8 i u := by
      rw [b8_add_smul, b8_s8_self]
    have hBu_sx : B8 u (s8 i x) = B8 u x - a * B8 u (Pi.single i 1) :=
      B8_sub_smul_right u x (Pi.single i 1) a
    have hBsu_x : B8 (s8 i u) x = B8 u x - d * b8 i x :=
      B8_sub_smul_left u (Pi.single i 1) x d
    have hBsum : ((B8 u (Pi.single i 1) + b8 i u : ℤ) : ZMod 2) = (d : ZMod 2) := by
      have h1 := B8_add_comm_mod2 u (Pi.single i 1)
      simpa [b8, pair8_single_right, d] using h1
    unfold n8 n8Inv
    simp only [hp_sum, hb_sum, hBu_sx, hBsu_x, tri_add]
    push_cast
    have hBsum' : (B8 u (Pi.single i 1) : ZMod 2) + (b8 i u : ZMod 2) = (d : ZMod 2) := by
      simpa [Int.cast_add] using hBsum
    have hz : ∀ t : ZMod 2, t + t = 0 := zmod2_add_self
    have haL : (a : ZMod 2) * (L : ZMod 2) *
        ((d : ZMod 2) - (B8 u (Pi.single i 1) : ZMod 2) - (b8 i u : ZMod 2)) = 0 := by
      have : (d : ZMod 2) - (B8 u (Pi.single i 1) : ZMod 2) - (b8 i u : ZMod 2) = 0 := by
        rw [← hBsum']; ring
      rw [this, mul_zero]
    linear_combination hz (tri (-a) : ZMod 2) +
      hz ((L : ZMod 2) * (d : ZMod 2) * (b8 i x : ZMod 2)) - haL -
      (a : ZMod 2) * (L : ZMod 2) * ((B8 u (Pi.single i 1) : ZMod 2) + (b8 i u : ZMod 2)) * zmod2_two

/-- **Universal Level-`L` Heisenberg Commutator on ALL of `Z^10` (`CRY-282, CRY-286`):**
`[tilde_T_u, tilde_T_w] = (-1)^(Ten.level v * pair8 u w)` identically on every `v : Fin 10 -> Int`. -/
theorem heisenberg_commutator (α : ZMod 2) (u w : Fin 8 → ℤ) (Tu Tw : TitsState → TitsState)
    (hu : isHeisenbergShift α u Tu) (hw : isHeisenbergShift α w Tw) (v : Fin 10 → ℤ) (e : ZMod 2) :
    (Tu (Tw (v, e))).1 = (Tw (Tu (v, e))).1 ∧
      (Tu (Tw (v, e))).2 - (Tw (Tu (v, e))).2 = ((Physics.Billiard.Ten.level v * pair8 u w : ℤ) : ZMod 2) := by
  rcases hu with ⟨φu, hφu⟩
  rcases hw with ⟨φw, hφw⟩
  set x := xpart v
  set L := Physics.Billiard.Ten.level v
  set f := frame v
  have hv : v = ofWeb x L f := (ofWeb_inv v).symm
  set e0 := (loopGauge (ofWeb x L f, e)).2
  have hv0 : (v, e) = loopGauge (ofWeb x L f, e0) := by
    rw [hv]; exact (loopGauge_invol (ofWeb x L f, e)).symm
  have h1 : loopGauge (Tw (v, e)) =
      (ofWeb (x + L • w) L (f + pair8 x w + L),
        e0 + α * (pair8 x w : ZMod 2) + ((L * B8 w x : ℤ) : ZMod 2) + φw L) := by
    rw [hv0]; exact hφw x L f e0
  have h12 : loopGauge (Tu (Tw (v, e))) =
      (ofWeb ((x + L • w) + L • u) L ((f + pair8 x w + L) + pair8 (x + L • w) u + L),
        (e0 + α * (pair8 x w : ZMod 2) + ((L * B8 w x : ℤ) : ZMod 2) + φw L) +
          α * (pair8 (x + L • w) u : ZMod 2) + ((L * B8 u (x + L • w) : ℤ) : ZMod 2) + φu L) := by
    have := hφu (x + L • w) L (f + pair8 x w + L)
      (e0 + α * (pair8 x w : ZMod 2) + ((L * B8 w x : ℤ) : ZMod 2) + φw L)
    rw [← h1, loopGauge_invol] at this
    exact this
  have h2 : loopGauge (Tu (v, e)) =
      (ofWeb (x + L • u) L (f + pair8 x u + L),
        e0 + α * (pair8 x u : ZMod 2) + ((L * B8 u x : ℤ) : ZMod 2) + φu L) := by
    rw [hv0]; exact hφu x L f e0
  have h21 : loopGauge (Tw (Tu (v, e))) =
      (ofWeb ((x + L • u) + L • w) L ((f + pair8 x u + L) + pair8 (x + L • u) w + L),
        (e0 + α * (pair8 x u : ZMod 2) + ((L * B8 u x : ℤ) : ZMod 2) + φu L) +
          α * (pair8 (x + L • u) w : ZMod 2) + ((L * B8 w (x + L • u) : ℤ) : ZMod 2) + φw L) := by
    have := hφw (x + L • u) L (f + pair8 x u + L)
      (e0 + α * (pair8 x u : ZMod 2) + ((L * B8 u x : ℤ) : ZMod 2) + φu L)
    rw [← h2, loopGauge_invol] at this
    exact this
  have hx_eq : (x + L • w) + L • u = (x + L • u) + L • w := by ext k; simp; ring
  have hpwu : pair8 (x + L • w) u = pair8 x u + L * pair8 w u := by
    simp [pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  have hpuw : pair8 (x + L • u) w = pair8 x w + L * pair8 u w := by
    simp [pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  have hf_eq : (f + pair8 x w + L) + pair8 (x + L • w) u + L =
      (f + pair8 x u + L) + pair8 (x + L • u) w + L := by
    rw [hpwu, hpuw, pair8_symm w u]; ring
  have hv_eq : (Tu (Tw (v, e))).1 = (Tw (Tu (v, e))).1 := by
    have a := congrArg Prod.fst h12
    have b := congrArg Prod.fst h21
    simp only [loopGauge] at a b
    rw [a, b, hx_eq, hf_eq]
  refine ⟨hv_eq, ?_⟩
  have hdiff_lg : (Tu (Tw (v, e))).2 - (Tw (Tu (v, e))).2 =
      (loopGauge (Tu (Tw (v, e)))).2 - (loopGauge (Tw (Tu (v, e)))).2 := by
    unfold loopGauge; simp only [hv_eq]; ring
  rw [hdiff_lg, h12, h21]
  simp only
  have hBuw : B8 u (x + L • w) = B8 u x + L * B8 u w := by
    simpa using B8_linear_right u x w 1 L
  have hBwu : B8 w (x + L • u) = B8 w x + L * B8 w u := by
    simpa using B8_linear_right w x u 1 L
  rw [hpwu, hpuw, hBuw, hBwu, pair8_symm w u]
  have hLsq : (L : ZMod 2) * (L : ZMod 2) = (L : ZMod 2) := by
    have : ∀ t : ZMod 2, t * t = t := by decide
    exact this _
  have hBadd := B8_add_comm_mod2 u w
  push_cast
  have hsub : (B8 u w : ZMod 2) - (B8 w u : ZMod 2) = (pair8 u w : ZMod 2) := by
    rw [zmod2_sub_eq_add]; simpa [Int.cast_add] using hBadd
  calc
    (e0 + α * (pair8 x w : ZMod 2) + (L : ZMod 2) * (B8 w x : ZMod 2) + φw L +
        α * ((pair8 x u : ZMod 2) + (L : ZMod 2) * (pair8 u w : ZMod 2)) +
        (L : ZMod 2) * ((B8 u x : ZMod 2) + (L : ZMod 2) * (B8 u w : ZMod 2)) + φu L) -
      (e0 + α * (pair8 x u : ZMod 2) + (L : ZMod 2) * (B8 u x : ZMod 2) + φu L +
        α * ((pair8 x w : ZMod 2) + (L : ZMod 2) * (pair8 u w : ZMod 2)) +
        (L : ZMod 2) * ((B8 w x : ZMod 2) + (L : ZMod 2) * (B8 w u : ZMod 2)) + φw L)
      = ((L : ZMod 2) * (L : ZMod 2)) * ((B8 u w : ZMod 2) - (B8 w u : ZMod 2)) := by ring
    _ = (L : ZMod 2) * (pair8 u w : ZMod 2) := by rw [hLsq, hsub]

/-- **Universal torus-parity grading of lifted shifts on ALL of `Z^10` (`CRY-286`):**
`[P_k, tilde_T_u] = (-1)^(L * pair8(u, k))`. -/
theorem torusParity_shift_commutator (α : ZMod 2) (u k : Fin 8 → ℤ) (Tu : TitsState → TitsState)
    (hu : isHeisenbergShift α u Tu) (v : Fin 10 → ℤ) (e : ZMod 2) :
    let Pk : TitsState → TitsState := fun st => (st.1, st.2 + (pair8 (xpart st.1) k : ZMod 2))
    (Pk (Tu (v, e))).1 = (Tu (Pk (v, e))).1 ∧
      (Pk (Tu (v, e))).2 - (Tu (Pk (v, e))).2 = ((Physics.Billiard.Ten.level v * pair8 u k : ℤ) : ZMod 2) := by
  intro Pk
  rcases hu with ⟨φu, hφu⟩
  set x := xpart v
  set L := Physics.Billiard.Ten.level v
  set f := frame v
  have hv : v = ofWeb x L f := (ofWeb_inv v).symm
  set e0 := (loopGauge (ofWeb x L f, e)).2
  have hv0 : (v, e) = loopGauge (ofWeb x L f, e0) := by
    rw [hv]; exact (loopGauge_invol (ofWeb x L f, e)).symm
  have h1 : loopGauge (Tu (v, e)) =
      (ofWeb (x + L • u) L (f + pair8 x u + L),
        e0 + α * (pair8 x u : ZMod 2) + ((L * B8 u x : ℤ) : ZMod 2) + φu L) := by
    rw [hv0]; exact hφu x L f e0
  have hv1 : (Tu (v, e)).1 = ofWeb (x + L • u) L (f + pair8 x u + L) := by
    have := congrArg Prod.fst h1; simpa [loopGauge] using this
  have hpk_lg : loopGauge (Pk (v, e)) = (ofWeb x L f, e0 + (pair8 x k : ZMod 2)) := by
    rw [hv]
    unfold Pk loopGauge
    simp only [xpart_ofWeb]
    apply Prod.ext
    · rfl
    · have he0 : e0 = e + ((frame (ofWeb x L f) + Physics.Billiard.Ten.level (ofWeb x L f) : ℤ) : ZMod 2) * sigma8 x := by
        simp [e0, loopGauge, xpart_ofWeb]
      rw [he0]; ring
  have h2 : loopGauge (Tu (Pk (v, e))) =
      (ofWeb (x + L • u) L (f + pair8 x u + L),
        (e0 + (pair8 x k : ZMod 2)) + α * (pair8 x u : ZMod 2) +
          ((L * B8 u x : ℤ) : ZMod 2) + φu L) := by
    have := hφu x L f (e0 + (pair8 x k : ZMod 2))
    rw [← hpk_lg, loopGauge_invol] at this
    exact this
  have hv2 : (Tu (Pk (v, e))).1 = ofWeb (x + L • u) L (f + pair8 x u + L) := by
    have := congrArg Prod.fst h2; simpa [loopGauge] using this
  refine ⟨by simp [Pk, hv1, hv2], ?_⟩
  have hdiff : (Pk (Tu (v, e))).2 - (Tu (Pk (v, e))).2 =
      (loopGauge (Pk (Tu (v, e)))).2 - (loopGauge (Tu (Pk (v, e)))).2 := by
    unfold loopGauge; simp only [Pk, hv1, hv2]; ring
  have hlg_pk : (loopGauge (Pk (Tu (v, e)))).2 =
      (loopGauge (Tu (v, e))).2 + (pair8 (x + L • u) k : ZMod 2) := by
    unfold Pk loopGauge; simp only [hv1, xpart_ofWeb]; ring
  have hp_add : pair8 (x + L • u) k = pair8 x k + L * pair8 u k := by
    simp [pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  rw [hdiff, hlg_pk, h1, h2]
  simp only [hp_add]
  push_cast; ring

/-! ## §4 Extraspecial `2^(1+8)_+`, Lagrangian halves `F8` & `G8`, and `W(E8)`-invariant `K_q` (CRY-286, CRY-290) -/

/-- Fast bit-packed representation of a binary coset `n in Fin 256` (`E8 / 2 E8`). -/
def bitAt (n : ℕ) (k : ℕ) : ℤ := if n.testBit k then 1 else 0

def vecOfMask (n : ℕ) : Fin 8 → ℤ := fun i => bitAt n i.val

def maskOfVec (x : Fin 8 → ℤ) : ℕ :=
  (if x 0 % 2 ≠ 0 then 1 else 0) + (if x 1 % 2 ≠ 0 then 2 else 0) +
  (if x 2 % 2 ≠ 0 then 4 else 0) + (if x 3 % 2 ≠ 0 then 8 else 0) +
  (if x 4 % 2 ≠ 0 then 16 else 0) + (if x 5 % 2 ≠ 0 then 32 else 0) +
  (if x 6 % 2 ≠ 0 then 64 else 0) + (if x 7 % 2 ≠ 0 then 128 else 0)

/-- Fast boolean evaluation of `sqBasis(c) = B8(c, c) mod 2` on `n : Fin 256` (`7` E8 edges). -/
def sqBasisMask (n : ℕ) : Bool :=
  let b0 := n.testBit 0; let b1 := n.testBit 1; let b2 := n.testBit 2; let b3 := n.testBit 3
  let b4 := n.testBit 4; let b5 := n.testBit 5; let b6 := n.testBit 6; let b7 := n.testBit 7
  xor (xor (xor (xor (xor (xor (b0 && b2) (b1 && b3)) (b2 && b3)) (b3 && b4)) (b4 && b5))
    (b5 && b6)) (b6 && b7)

/-- Fast boolean evaluation of `quadQ(c) = q8(c)/2 mod 2` on `n : Fin 256`. -/
def quadQMask (n : ℕ) : Bool :=
  let b0 := n.testBit 0; let b1 := n.testBit 1; let b2 := n.testBit 2; let b3 := n.testBit 3
  let b4 := n.testBit 4; let b5 := n.testBit 5; let b6 := n.testBit 6; let b7 := n.testBit 7
  xor (xor (xor (xor (xor (xor (xor (xor b0 b1) b2) b3) b4) b5) b6) b7) (sqBasisMask n)

/-- Weyl vector `rho = C8^{-1} (1,...,1)` (`q8(rho) = 620`, `q8(rho)/2 = 310` even). -/
def weylRho : Fin 8 → ℤ := ![46, 68, 91, 135, 110, 84, 57, 29]

/-- Exact integer identity linking `q8(x)/2`, `B8(x, x)`, and `sum x_i^2`. -/
theorem q8_half_eq (x : Fin 8 → ℤ) :
    q8 x / 2 = (∑ i : Fin 8, x i ^ 2) + B8 x x := by
  have h : q8 x = 2 * ((∑ i : Fin 8, x i ^ 2) + B8 x x) := by
    simp [q8, B8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  omega

/-- Exact `sqBasis` identity with `q(x + weylRho) - q(weylRho) mod 2` on ALL `x : Fin 8 -> Int`! -/
theorem sqBasis_eq_weylRho (x : Fin 8 → ℤ) :
    ((B8 x x : ℤ) : ZMod 2) =
      ((q8 (x + weylRho) / 2 - q8 weylRho / 2 : ℤ) : ZMod 2) := by
  have h1 : q8 (x + weylRho) / 2 - q8 weylRho / 2 = q8 x / 2 + pair8 x weylRho := by
    have ha := q8_add x weylRho
    have h2x := Int.mul_ediv_cancel' (q8_even x)
    have h2r := Int.mul_ediv_cancel' (q8_even weylRho)
    have h2xr := Int.mul_ediv_cancel' (q8_even (x + weylRho))
    omega
  have hpair_rho : pair8 x weylRho = ∑ i : Fin 8, x i := by
    simp [pair8, weylRho, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [h1, q8_half_eq, hpair_rho]
  have hd : 2 ∣ ((∑ i : Fin 8, x i ^ 2) + (∑ i : Fin 8, x i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    have := two_dvd_mul_succ (x i)
    simpa [sq, mul_add, add_mul] using this
  have hz := zmod2_int_even hd
  push_cast at hz ⊢
  linear_combination -hz

/-- **Exact extraspecial `2^(1+8)_+` coset counts (`CRY-286`):**
across all `256` cosets `0..255`, `sqBasis` gives `136` `+I` squares (`272` group elements) and
`120` `-I` squares (`240` elements of order `4`), and `quadQ` gives `136` even (`1` zero + `135`
sq-4) and `120` odd (root) cosets. -/
theorem extraspecial_basis_counts :
    ((List.range 256).filter (fun n => !sqBasisMask n)).length = 136 ∧
    ((List.range 256).filter (fun n => sqBasisMask n)).length = 120 ∧
    ((List.range 256).filter (fun n => !quadQMask n)).length = 136 ∧
    ((List.range 256).filter (fun n => quadQMask n)).length = 120 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Complementary Lagrangian 4-spaces `F8` and `G8` (`CRY-286`, pure algebra):**
every `a, b` supported on `F8 = {1, 2, 4, 6}` or `G8 = {0, 3, 5, 7}` satisfies `2 ∣ pair8 a b`
and `B8 a a = 0` identically over `Z`, `F8 ∩ G8 = {0}`, and every `x : Fin 8 -> Int` splits
uniquely as `xF + xG`. -/
def inF8Z (x : Fin 8 → ℤ) : Prop := x 0 = 0 ∧ x 3 = 0 ∧ x 5 = 0 ∧ x 7 = 0
def inG8Z (x : Fin 8 → ℤ) : Prop := x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 6 = 0

theorem F8_G8_complementary_Lagrangians :
    (∀ a b : Fin 8 → ℤ, inF8Z a → inF8Z b → 2 ∣ pair8 a b) ∧
    (∀ a b : Fin 8 → ℤ, inG8Z a → inG8Z b → 2 ∣ pair8 a b) ∧
    (∀ a : Fin 8 → ℤ, inF8Z a → B8 a a = 0) ∧
    (∀ a : Fin 8 → ℤ, inG8Z a → B8 a a = 0) ∧
    (∀ a : Fin 8 → ℤ, inF8Z a → inG8Z a → a = 0) ∧
    (∀ x : Fin 8 → ℤ, ∃ f g : Fin 8 → ℤ, inF8Z f ∧ inG8Z g ∧ x = f + g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ⟨ha0, ha3, ha5, ha7⟩ ⟨hb0, hb3, hb5, hb7⟩
    refine ⟨a 1 * b 1 + a 2 * b 2 + a 4 * b 4 + a 6 * b 6, ?_⟩
    simp [pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      ha0, ha3, ha5, ha7, hb0, hb3, hb5, hb7]; ring
  · intro a b ⟨ha1, ha2, ha4, ha6⟩ ⟨hb1, hb2, hb4, hb6⟩
    refine ⟨a 0 * b 0 + a 3 * b 3 + a 5 * b 5 + a 7 * b 7, ?_⟩
    simp [pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      ha1, ha2, ha4, ha6, hb1, hb2, hb4, hb6]; ring
  · intro a ⟨ha0, ha3, ha5, ha7⟩
    simp [B8, ha0, ha3, ha5, ha7]
  · intro a ⟨ha1, ha2, ha4, ha6⟩
    simp [B8, ha1, ha2, ha4, ha6]
  · intro a ⟨h0, h3, h5, h7⟩ ⟨h1, h2, h4, h6⟩
    ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · intro x
    refine ⟨![0, x 1, x 2, 0, x 4, 0, x 6, 0], ![x 0, 0, 0, x 3, 0, x 5, 0, x 7],
      ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    ext i; fin_cases i <;> simp

/-- **`W(E8)`-invariance of `K_q`'s quadratic form `q(x) = q8(x)/2 mod 2` (`CRY-290`, universal):**
`q8 (s8 j x) = q8 x` identically over `Z` for all `j : Fin 8` and `x : Fin 8 -> Int`, and shifting
`x` by `2 * y` preserves `q8(x) / 2 mod 2`, so `q` descends to a `W(E8)`-invariant quadratic form
on `E8 / 2 E8`. -/
theorem Kq_Weyl_invariant :
    (∀ j : Fin 8, ∀ x : Fin 8 → ℤ, q8 (s8 j x) = q8 x) ∧
    (∀ x y : Fin 8 → ℤ, ((q8 (x + (2 : ℤ) • y) / 2 : ℤ) : ZMod 2) = ((q8 x / 2 : ℤ) : ZMod 2)) := by
  constructor
  · intro j x
    calc q8 (s8 j x) = pair8 (s8 j x) (s8 j x) := rfl
      _ = pair8 x (s8 j (s8 j x)) := pair8_s8_left j x (s8 j x)
      _ = q8 x := by rw [s8_invol]; rfl
  · intro x y
    have hq : q8 (x + (2 : ℤ) • y) = q8 x + 4 * pair8 x y + 4 * q8 y := by
      have := q8_add_smul 1 2 x y
      simpa using this
    have h2a := Int.mul_ediv_cancel' (q8_even (x + (2 : ℤ) • y))
    have h2b := Int.mul_ediv_cancel' (q8_even x)
    have hd : q8 (x + (2 : ℤ) • y) / 2 = q8 x / 2 + 2 * (pair8 x y + q8 y) := by omega
    rw [hd]
    push_cast
    rw [zmod2_two, zero_mul, add_zero]

/-- **All `240` certified E8 roots cover the `120` `quadQ = 1` cosets (`2` roots per coset, `CRY-290`).** -/
theorem Kq_roots_cover_120 :
    (∀ r ∈ rootList (k := 8) P8, quadQMask (maskOfVec r) = true) ∧
    ((rootList (k := 8) P8).map maskOfVec).dedup.length = 120 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

#print axioms n10_sq
#print axioms n10_pow4
#print axioms n10_comm_off_edge
#print axioms n10_braid_edge
#print axioms PF_commutes_except_node6
#print axioms PF_node6_twist
#print axioms matter_split_and_s6_unique
#print axioms n10_in_loopGauge
#print axioms nRoot8_conj
#print axioms isHeisenbergShift_theta
#print axioms isHeisenbergShift_conj
#print axioms heisenberg_commutator
#print axioms torusParity_shift_commutator
#print axioms sqBasis_eq_weylRho
#print axioms extraspecial_basis_counts
#print axioms F8_G8_complementary_Lagrangians
#print axioms Kq_Weyl_invariant
#print axioms Kq_roots_cover_120

end Physics.SpaceTime.TitsShift
