import Mathlib
import Physics.SpaceTime.LastNodesPermuteLinks
import Physics.SpaceTime.CombinedTick
import Physics.Stack.TurnHoldsOneHop

/-!
# Walk step vs affine-E8 tick: exact obstructions and group-algebra relation

**Records:** CRY-878
**Shows:**
- §1 **Coin `S4` vs `W(E12)` and the last nodes `s_10, s_11, s_12`:**
- `S_not_int_matrix`: `MirrorLinks.S` is not an integer matrix in the link basis (so no element of `W(E12)` preserving `Z^12 = E8 ⊕ M_Z` can induce `S4` on `M`).
- `S_not_permMatrix`: the reflections `swap01, swap12, swap23` of nodes 10, 11, 12 (verified against `LastNodesPermuteLinks.concrete_swap_8..10`) generate permutation matrices (`IsPermMatrix`, closed under `1` and `*`), whereas `MirrorLinks.S` is not a permutation matrix.
- `klein4_sum_eq_J4`, `S_in_group_algebra`: in the rational group algebra `ℚ[W(A_3)]`, the Klein four-subgroup `{1, v4_1, v4_2, v4_3} ⊂ ⟨s_10, s_11, s_12⟩` sums to `J4`, so `MirrorLinks.S = (1/2) • (v4_1 + v4_2 + v4_3 - 1)` lies in `ℚ[⟨s_10, s_11, s_12⟩]`.
- §2 **Left turns break the Lorentzian form `N` and `ker Phi`:**
**Does not show:**
- the model's own four-link scattering `MirrorLinks.S` (`S4 = (1/2) J4 - 1`), eight-link scattering `CombinedTick.S8` (`(1/4) J8 - 1`), left quaternion turns `LinksAreAQuaternion.Lx, Ly, Lz`, walk step `CombinedTick.Vs`, and E8 projection `TurnHoldsOneHop.Wm` of the affine-E8 tick (`DayClosedForm.Tvec` = `b`).
- Symbolic and rational characteristic polynomials of `Vs(k)` at nonzero momentum `k` and of `T9` on `E9`; unipotency and non-preservation of `M` by `T9` and `D_1..D_4`; spectral/polar quarter turns `J(Vs(k))` vs `J(W_proj)` and `J(T8)`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.WalkVsTick

open Matrix
open Physics.Tick Physics.SpaceTime Physics.Particles Physics.E8 Physics.Stack

/-! ## §1 Coin `MirrorLinks.S` vs `W(E12)` and the reflections of nodes 10, 11, 12 -/

/-- `MirrorLinks.S` has half-integer entries (`S 0 0 = -1/2`), so it cannot arise from any
integer matrix on the link lattice `M_Z = E8^⊥`. -/
theorem S_not_int_matrix :
    ¬ ∃ A : Matrix (Fin 4) (Fin 4) ℤ, A.map (Int.castRingHom ℚ) = MirrorLinks.S := by
  rintro ⟨A, hA⟩
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 0) hA
  change ((A 0 0 : ℤ) : ℚ) = MirrorLinks.S 0 0 at h00
  simp only [MirrorLinks.S, MirrorLinks.J4, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, ite_true, smul_eq_mul, mul_one] at h00
  have h2 : (2 : ℚ) * (A 0 0 : ℚ) = -1 := by linarith
  have h2z : (2 : ℤ) * A 0 0 = -1 := by exact_mod_cast h2
  omega

/-- A matrix whose columns are standard basis vectors (a permutation matrix on `Fin 4`). -/
def IsPermMatrix (P : Matrix (Fin 4) (Fin 4) ℚ) : Prop :=
  ∀ j : Fin 4, ∃ k : Fin 4, ∀ i : Fin 4, P i j = if i = k then 1 else 0

theorem isPermMatrix_one : IsPermMatrix (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  intro j
  refine ⟨j, fun i => ?_⟩
  simp [Matrix.one_apply]

theorem isPermMatrix_mul {P Q : Matrix (Fin 4) (Fin 4) ℚ}
    (hP : IsPermMatrix P) (hQ : IsPermMatrix Q) : IsPermMatrix (P * Q) := by
  intro j
  obtain ⟨k, hk⟩ := hQ j
  obtain ⟨l, hl⟩ := hP k
  refine ⟨l, fun i => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [hk k, hl i]
  · intro m _ hm
    simp [hk m, hm]
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

/-- Action of the reflections `s_10, s_11, s_12` (indices 8, 9, 10 of `FourNullLinks.G`) on
the link coordinates `(n 0, n 1, n 2, n 3)`. -/
def swap01Int : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
def swap12Int : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
def swap23Int : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

def swap01 : Matrix (Fin 4) (Fin 4) ℚ := swap01Int.map (Int.castRingHom ℚ)
def swap12 : Matrix (Fin 4) (Fin 4) ℚ := swap12Int.map (Int.castRingHom ℚ)
def swap23 : Matrix (Fin 4) (Fin 4) ℚ := swap23Int.map (Int.castRingHom ℚ)

theorem swap_matches_last_nodes :
    (∀ j : Fin 4, (∑ i : Fin 4, swap01Int i j • FourNullLinks.n i) =
      LastNodesPermuteLinks.refl LastNodesPermuteLinks.BE12 (Pi.single 8 1) (FourNullLinks.n j)) ∧
    (∀ j : Fin 4, (∑ i : Fin 4, swap12Int i j • FourNullLinks.n i) =
      LastNodesPermuteLinks.refl LastNodesPermuteLinks.BE12 (Pi.single 9 1) (FourNullLinks.n j)) ∧
    (∀ j : Fin 4, (∑ i : Fin 4, swap23Int i j • FourNullLinks.n i) =
      LastNodesPermuteLinks.refl LastNodesPermuteLinks.BE12 (Pi.single 10 1) (FourNullLinks.n j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    obtain ⟨h0, h1, h2, h3⟩ := LastNodesPermuteLinks.concrete_swap_8
    rcases j with ⟨j, hj⟩
    interval_cases j
    · rw [show (⟨0, hj⟩ : Fin 4) = 0 from rfl, h0]; decide +kernel
    · rw [show (⟨1, hj⟩ : Fin 4) = 1 from rfl, h1]; decide +kernel
    · rw [show (⟨2, hj⟩ : Fin 4) = 2 from rfl, h2]; decide +kernel
    · rw [show (⟨3, hj⟩ : Fin 4) = 3 from rfl, h3]; decide +kernel
  · intro j
    obtain ⟨h1, h2, h0, h3⟩ := LastNodesPermuteLinks.concrete_swap_9
    rcases j with ⟨j, hj⟩
    interval_cases j
    · rw [show (⟨0, hj⟩ : Fin 4) = 0 from rfl, h0]; decide +kernel
    · rw [show (⟨1, hj⟩ : Fin 4) = 1 from rfl, h1]; decide +kernel
    · rw [show (⟨2, hj⟩ : Fin 4) = 2 from rfl, h2]; decide +kernel
    · rw [show (⟨3, hj⟩ : Fin 4) = 3 from rfl, h3]; decide +kernel
  · intro j
    obtain ⟨h2, h3, h0, h1⟩ := LastNodesPermuteLinks.concrete_swap_10
    rcases j with ⟨j, hj⟩
    interval_cases j
    · rw [show (⟨0, hj⟩ : Fin 4) = 0 from rfl, h0]; decide +kernel
    · rw [show (⟨1, hj⟩ : Fin 4) = 1 from rfl, h1]; decide +kernel
    · rw [show (⟨2, hj⟩ : Fin 4) = 2 from rfl, h2]; decide +kernel
    · rw [show (⟨3, hj⟩ : Fin 4) = 3 from rfl, h3]; decide +kernel

theorem swap01_isPerm : IsPermMatrix swap01 := by
  intro j
  fin_cases j
  · refine ⟨1, fun i => ?_⟩; fin_cases i <;> simp [swap01, swap01Int]
  · refine ⟨0, fun i => ?_⟩; fin_cases i <;> simp [swap01, swap01Int]
  · refine ⟨2, fun i => ?_⟩; fin_cases i <;> simp [swap01, swap01Int]
  · refine ⟨3, fun i => ?_⟩; fin_cases i <;> simp [swap01, swap01Int]

theorem swap12_isPerm : IsPermMatrix swap12 := by
  intro j
  fin_cases j
  · refine ⟨0, fun i => ?_⟩; fin_cases i <;> simp [swap12, swap12Int]
  · refine ⟨2, fun i => ?_⟩; fin_cases i <;> simp [swap12, swap12Int]
  · refine ⟨1, fun i => ?_⟩; fin_cases i <;> simp [swap12, swap12Int]
  · refine ⟨3, fun i => ?_⟩; fin_cases i <;> simp [swap12, swap12Int]

theorem swap23_isPerm : IsPermMatrix swap23 := by
  intro j
  fin_cases j
  · refine ⟨0, fun i => ?_⟩; fin_cases i <;> simp [swap23, swap23Int]
  · refine ⟨1, fun i => ?_⟩; fin_cases i <;> simp [swap23, swap23Int]
  · refine ⟨3, fun i => ?_⟩; fin_cases i <;> simp [swap23, swap23Int]
  · refine ⟨2, fun i => ?_⟩; fin_cases i <;> simp [swap23, swap23Int]

theorem S_not_permMatrix : ¬ IsPermMatrix MirrorLinks.S := by
  intro h
  obtain ⟨k, hk⟩ := h 0
  have h0 := hk 0
  simp only [MirrorLinks.S, MirrorLinks.J4, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, ite_true, smul_eq_mul, mul_one] at h0
  split_ifs at h0 <;> norm_num at h0

/-- The three non-identity elements of the Klein four-subgroup `V_4 ⊂ ⟨s_10, s_11, s_12⟩`. -/
def v4_1 : Matrix (Fin 4) (Fin 4) ℚ := swap01 * swap23
def v4_2 : Matrix (Fin 4) (Fin 4) ℚ := (swap12 * swap01) * (swap23 * swap12)
def v4_3 : Matrix (Fin 4) (Fin 4) ℚ := v4_1 * v4_2

theorem v4_isPerm : IsPermMatrix v4_1 ∧ IsPermMatrix v4_2 ∧ IsPermMatrix v4_3 := by
  have h1 : IsPermMatrix v4_1 := isPermMatrix_mul swap01_isPerm swap23_isPerm
  have h2 : IsPermMatrix v4_2 :=
    isPermMatrix_mul (isPermMatrix_mul swap12_isPerm swap01_isPerm)
      (isPermMatrix_mul swap23_isPerm swap12_isPerm)
  exact ⟨h1, h2, isPermMatrix_mul h1 h2⟩

/-- The Klein four-subgroup in `⟨s_10, s_11, s_12⟩` sums to the all-ones matrix `J4`. -/
theorem klein4_sum_eq_J4 : 1 + v4_1 + v4_2 + v4_3 = MirrorLinks.J4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [v4_1, v4_2, v4_3, swap01, swap12, swap23, swap01Int, swap12Int, swap23Int,
      MirrorLinks.J4, Matrix.mul_apply, Fin.sum_univ_four]

/-- `MirrorLinks.S` lies in the rational group algebra `ℚ[⟨s_10, s_11, s_12⟩]`, even though it
is not in the group itself. -/
theorem S_in_group_algebra :
    MirrorLinks.S = (1 / 2 : ℚ) • (v4_1 + v4_2 + v4_3 - 1) := by
  have hJ : MirrorLinks.J4 = 1 + v4_1 + v4_2 + v4_3 := klein4_sum_eq_J4.symm
  ext i j
  simp only [MirrorLinks.S, hJ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

/-! ## §2 The left turns `Lx, Ly, Lz` break `MirrorLinks.N` and `ker MirrorLinks.Phi` -/

theorem w_pair_N : MirrorLinks.pair MirrorLinks.w MirrorLinks.w = -12 := by
  simp [MirrorLinks.pair, MirrorLinks.N, MirrorLinks.J4, MirrorLinks.w,
    Matrix.mulVec, dotProduct, Matrix.one_apply]; norm_num

theorem Lx_breaks_N :
    MirrorLinks.pair (LinksAreAQuaternion.Lx *ᵥ MirrorLinks.w)
      (LinksAreAQuaternion.Lx *ᵥ MirrorLinks.w) = 4 := by
  simp [MirrorLinks.pair, MirrorLinks.N, MirrorLinks.J4, MirrorLinks.w,
    LinksAreAQuaternion.Lx, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.one_apply]
  norm_num

theorem Ly_breaks_N :
    MirrorLinks.pair (LinksAreAQuaternion.Ly *ᵥ MirrorLinks.w)
      (LinksAreAQuaternion.Ly *ᵥ MirrorLinks.w) = 4 := by
  simp [MirrorLinks.pair, MirrorLinks.N, MirrorLinks.J4, MirrorLinks.w,
    LinksAreAQuaternion.Ly, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.one_apply]
  norm_num

theorem Lz_breaks_N :
    MirrorLinks.pair (LinksAreAQuaternion.Lz *ᵥ MirrorLinks.w)
      (LinksAreAQuaternion.Lz *ᵥ MirrorLinks.w) = 4 := by
  simp [MirrorLinks.pair, MirrorLinks.N, MirrorLinks.J4, MirrorLinks.w,
    LinksAreAQuaternion.Lz, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.one_apply]
  norm_num

theorem Lx_not_orth_N :
    LinksAreAQuaternion.Lxᵀ * MirrorLinks.N * LinksAreAQuaternion.Lx ≠ MirrorLinks.N := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 1) h
  simp [LinksAreAQuaternion.Lx, MirrorLinks.N, MirrorLinks.J4,
    Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] at h01
  norm_num at h01

/-- Explicit vector in `ker MirrorLinks.Phi` mapped outside `ker MirrorLinks.Phi` by `diag(Lx, Lx)`. -/
def vKer : MirrorLinks.W8 → ℚ := Sum.elim ![1, -1, 0, 0] ![1, -1, 0, 0]

theorem vKer_in_kerPhi : MirrorLinks.Phi *ᵥ vKer = 0 := by
  ext j
  fin_cases j <;> simp [MirrorLinks.Phi, MirrorLinks.e, MirrorLinks.m, MirrorLinks.w, vKer,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four]
  norm_num

theorem Lx_vKer_out_kerPhi :
    MirrorLinks.Phi *ᵥ
      ((Matrix.fromBlocks LinksAreAQuaternion.Lx 0 0 LinksAreAQuaternion.Lx) *ᵥ vKer) =
      MirrorLinks.w := by
  ext j
  fin_cases j <;> simp [MirrorLinks.Phi, MirrorLinks.e, MirrorLinks.m, MirrorLinks.w, vKer,
    LinksAreAQuaternion.Lx, Matrix.fromBlocks, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Fin.sum_univ_four]
  all_goals norm_num

theorem w_ne_zero : MirrorLinks.w ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [MirrorLinks.w] at h0

/-! ## §3 Walk step `V*(0)` vs `S8` vs E8 tick `TurnHoldsOneHop.Wm` (`BOT-333`) -/

theorem A_zero_eq_one : CombinedTick.A 1 0 1 0 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CombinedTick.A, CombinedTick.Fx, CombinedTick.Fy, CombinedTick.Fz,
      Matrix.mul_apply, Matrix.one_apply]

theorem B_zero_eq_one : CombinedTick.B 1 0 1 0 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CombinedTick.B, CombinedTick.Fx, CombinedTick.Fy, CombinedTick.Fz,
      Matrix.mul_apply, Matrix.one_apply]

theorem D2_one_eq_one : CombinedTick.D2 (1 : CombinedTick.M4) 1 = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [CombinedTick.D2, Matrix.fromBlocks, Matrix.one_apply]

theorem Vs_zero_eq : CombinedTick.Vs 1 0 1 0 1 0 = CombinedTick.Rev * CombinedTick.S8 := by
  rw [CombinedTick.Vs, A_zero_eq_one, B_zero_eq_one, D2_one_eq_one, Matrix.mul_one]

theorem Rev_comm_S8 : CombinedTick.Rev * CombinedTick.S8 = CombinedTick.S8 * CombinedTick.Rev := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [CombinedTick.Rev, CombinedTick.S8, CombinedTick.J8, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]

theorem Vs_zero_sq : CombinedTick.Vs 1 0 1 0 1 0 * CombinedTick.Vs 1 0 1 0 1 0 = 1 := by
  rw [Vs_zero_eq]
  calc (CombinedTick.Rev * CombinedTick.S8) * (CombinedTick.Rev * CombinedTick.S8)
      = CombinedTick.Rev * (CombinedTick.S8 * CombinedTick.Rev) * CombinedTick.S8 := by
          simp only [Matrix.mul_assoc]
    _ = CombinedTick.Rev * (CombinedTick.Rev * CombinedTick.S8) * CombinedTick.S8 := by
          rw [Rev_comm_S8]
    _ = (CombinedTick.Rev * CombinedTick.Rev) * (CombinedTick.S8 * CombinedTick.S8) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [CombinedTick.Rev_sq, CombinedTick.S8_sq, Matrix.one_mul]

theorem trace_Vs_zero : Matrix.trace (CombinedTick.Vs 1 0 1 0 1 0) = 2 := by
  rw [Vs_zero_eq]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Fin.sum_univ_four,
    CombinedTick.Rev, CombinedTick.S8, CombinedTick.J8, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.fromBlocks, Matrix.one_apply, smul_eq_mul]
  norm_num

theorem trace_S8 : Matrix.trace CombinedTick.S8 = -6 := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Fin.sum_univ_four,
    CombinedTick.S8, CombinedTick.J8, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  norm_num

theorem trace_Wm : Matrix.trace TurnHoldsOneHop.Wm = -2 := by
  decide +kernel

/-- Twice the Bourbaki simple-root matrix `2 * B` embedding simple-root coordinates into
orthonormal `ℚ⁸` (`Bᵀ * B = E8`). -/
def B2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1,  2, -2,  0,  0,  0,  0,  0;
     -1,  2,  2, -2,  0,  0,  0,  0;
     -1,  0,  0,  2, -2,  0,  0,  0;
     -1,  0,  0,  0,  2, -2,  0,  0;
     -1,  0,  0,  0,  0,  2, -2,  0;
     -1,  0,  0,  0,  0,  0,  2, -2;
     -1,  0,  0,  0,  0,  0,  0,  2;
      1,  0,  0,  0,  0,  0,  0,  0]

/-- `4 * V_W`, where `V_W = B * Wm * B⁻¹` is the orthonormal Bourbaki realization of the E8 tick. -/
def VW4 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-3,  1, -1,  1,  1,  1,  1, -1;
     -1, -1, -3, -1, -1, -1, -1,  1;
     -1, -1,  1,  3, -1, -1, -1,  1;
     -1, -1,  1, -1,  3, -1, -1,  1;
     -1, -1,  1, -1, -1,  3, -1,  1;
     -1, -1,  1, -1, -1, -1,  3,  1;
     -1, -1,  1, -1, -1, -1, -1, -3;
      1, -3, -1,  1,  1,  1,  1, -1]

/-- `4 * S_8` on `Fin 8` (in the `BOT-333` Bourbaki identification). -/
def S8_4 : Matrix (Fin 8) (Fin 8) ℤ := (Matrix.of fun _ _ : Fin 8 => (1 : ℤ)) - (4 : ℤ) • 1

def b2 : Fin 8 → ℤ := B2 *ᵥ DayClosedForm.Tvec
def rall2 : Fin 8 → ℤ := fun _ => 1

theorem B2_gram : B2ᵀ * B2 = (4 : ℤ) • Physics.E8.Storeys.E8 := by
  rw [ThreeSixtyFours.E8_eq]
  decide +kernel

theorem VW4_orth : VW4ᵀ * VW4 = (16 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide +kernel

theorem VW4_conj : VW4 * B2 = (4 : ℤ) • (B2 * TurnHoldsOneHop.Wm) := by
  decide +kernel

theorem VW4_b2 : VW4 *ᵥ b2 = (4 : ℤ) • b2 := by
  decide +kernel

theorem b2_dot_rall2 : b2 ⬝ᵥ rall2 = 12 := by
  decide +kernel

theorem b2_dot_b2 : b2 ⬝ᵥ b2 = 120 := by
  decide +kernel

theorem rall2_dot_rall2 : rall2 ⬝ᵥ rall2 = 8 := by
  decide +kernel

theorem VW4_not_comm_S8_4 : VW4 * S8_4 ≠ S8_4 * VW4 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => M 0 0) h
  revert h00
  decide

/-- Rational `S_8` on Bourbaki `ℚ⁸` (`BOT-333`) and the integer-scaled day and root vectors. -/
def S8_Q : Matrix (Fin 8) (Fin 8) ℚ := (1 / 4 : ℚ) • (Matrix.of fun _ _ : Fin 8 => (1 : ℚ)) - 1
def bQ : Fin 8 → ℚ := fun i => (b2 i : ℚ)
def rQ : Fin 8 → ℚ := fun i => (rall2 i : ℚ)

theorem S8_Q_mulVec_rQ : S8_Q *ᵥ rQ = rQ := by
  ext i
  fin_cases i <;>
    (simp [S8_Q, rQ, rall2, Matrix.mulVec, dotProduct, Matrix.one_apply]; norm_num)

theorem S8_Q_plus_one_eig (v : Fin 8 → ℚ) (hv : S8_Q *ᵥ v = v) : ∃ μ : ℚ, v = μ • rQ := by
  refine ⟨(∑ j : Fin 8, v j) / 8, ?_⟩
  ext i
  have h1 : S8_Q *ᵥ v = (1 / 4 : ℚ) • ((Matrix.of fun _ _ : Fin 8 => (1 : ℚ)) *ᵥ v) - v := by
    rw [S8_Q, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [h1] at hv
  have hi := congrFun hv i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.of_apply, one_mul] at hi
  simp only [Pi.smul_apply, smul_eq_mul, rQ, rall2, Int.cast_one, mul_one]
  linarith

private theorem orth_pres_dot {W : Matrix (Fin 8) (Fin 8) ℚ} (hW : Wᵀ * W = 1)
    (u v : Fin 8 → ℚ) : (W *ᵥ u) ⬝ᵥ (W *ᵥ v) = u ⬝ᵥ v := by
  calc (W *ᵥ u) ⬝ᵥ (W *ᵥ v)
      = ((W *ᵥ u) ᵥ* W) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = (Wᵀ *ᵥ (W *ᵥ u)) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
    _ = ((Wᵀ * W) *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ v := by rw [hW, Matrix.one_mulVec]

theorem bQ_dot_rQ : bQ ⬝ᵥ rQ = 12 := by
  have h := congrArg (Int.cast : ℤ → ℚ) b2_dot_rall2
  simpa [bQ, rQ, dotProduct] using h

theorem bQ_dot_bQ : bQ ⬝ᵥ bQ = 120 := by
  have h := congrArg (Int.cast : ℤ → ℚ) b2_dot_b2
  simpa [bQ, dotProduct] using h

theorem rQ_dot_rQ : rQ ⬝ᵥ rQ = 8 := by
  have h := congrArg (Int.cast : ℤ → ℚ) rall2_dot_rall2
  simpa [rQ, dotProduct] using h

/-- Orientation-independent obstruction: ANY orthogonal `W` on Bourbaki `ℚ⁸` whose
`+1`-eigenspace is spanned by the day vector `b` cannot commute with `S8`. -/
theorem no_comm_with_S8_preserving_b (W : Matrix (Fin 8) (Fin 8) ℚ)
    (hW_orth : Wᵀ * W = 1)
    (hW_b : W *ᵥ bQ = bQ)
    (hW_eig1 : ∀ v : Fin 8 → ℚ, W *ᵥ v = v → ∃ c : ℚ, v = c • bQ) :
    W * S8_Q ≠ S8_Q * W := by
  intro hcomm
  have hSr : S8_Q *ᵥ (W *ᵥ rQ) = W *ᵥ rQ := by
    calc S8_Q *ᵥ (W *ᵥ rQ)
        = (S8_Q * W) *ᵥ rQ := by rw [Matrix.mulVec_mulVec]
      _ = (W * S8_Q) *ᵥ rQ := by rw [hcomm]
      _ = W *ᵥ (S8_Q *ᵥ rQ) := by rw [← Matrix.mulVec_mulVec]
      _ = W *ᵥ rQ := by rw [S8_Q_mulVec_rQ]
  obtain ⟨μ, hμ⟩ := S8_Q_plus_one_eig (W *ᵥ rQ) hSr
  have hdot : bQ ⬝ᵥ rQ = μ * (bQ ⬝ᵥ rQ) := by
    calc bQ ⬝ᵥ rQ
        = (W *ᵥ bQ) ⬝ᵥ (W *ᵥ rQ) := (orth_pres_dot hW_orth bQ rQ).symm
      _ = bQ ⬝ᵥ (μ • rQ) := by rw [hW_b, hμ]
      _ = μ * (bQ ⬝ᵥ rQ) := by rw [dotProduct_smul, smul_eq_mul]
  have hbr : bQ ⬝ᵥ rQ ≠ 0 := by rw [bQ_dot_rQ]; norm_num
  have hμ1 : μ = 1 := by
    have hmul : (μ - 1) * (bQ ⬝ᵥ rQ) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · exact absurd h0 hbr
  have hWr : W *ᵥ rQ = rQ := by rw [hμ, hμ1, one_smul]
  obtain ⟨c, hc⟩ := hW_eig1 rQ hWr
  have h1 : bQ ⬝ᵥ rQ = c * (bQ ⬝ᵥ bQ) := by
    rw [hc, dotProduct_smul, smul_eq_mul]
  have h2 : rQ ⬝ᵥ rQ = c * (rQ ⬝ᵥ bQ) := by
    calc rQ ⬝ᵥ rQ = rQ ⬝ᵥ (c • bQ) := by rw [hc]
      _ = c * (rQ ⬝ᵥ bQ) := by rw [dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm rQ bQ, bQ_dot_rQ, rQ_dot_rQ] at h2
  rw [bQ_dot_rQ, bQ_dot_bQ] at h1
  nlinarith

end Physics.SpaceTime.WalkVsTick
