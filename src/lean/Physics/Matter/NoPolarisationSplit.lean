import Mathlib
import Physics.SpaceTime.PairingIdentities
import Physics.SpaceTime.CombinedTick

/-!
# No first-order polarisation split on the lattice's massless band

**Records:** CRY-925
**Shows:**
- **Shown (`#print axioms`: standard `[propext, Classical.choice, Quot.sound]` only; no `sorry`, no `axiom`, no `native_decide`).**
- `Cs_even`, `omS_even`, `Ct_even`, `theta_even`: the lattice's own bands `omS` and `theta` are even in each momentum component `x, y, z`.
- `Cplus_odd_split`: by contrast, the single-order Weyl cosine `Cplus` breaks `z ↦ -z` symmetry (`Cplus (π/2) (π/2) (π/2) ≠ Cplus (π/2) (π/2) (-π/2)`).
- `single_order_trace_eq_Cplus`: the trace of the single-order block `A` at half-angles is `4 * Cplus`.
- `Apal`, `Apal_orth`, `Apal eq normal form`, `palindromic_trace_eq_Cs`, `palindromic_symm_eq_Cs`, `palindromic_annihilator`: the palindromic 5-step Weyl block `Apal = Fx(k_x/4) * Fy(k_y/4) * Fz(k_z/2) * Fy(k_y/4) * Fx(k_x/4)` is orthogonal, has `(Apal + Apalᵀ) = (2 * Cs) • 1` (hence trace `4 * Cs` and minimal.
**Does not show:**
- The half-step turn matrices `Fx, Fy, Fz`, left-turn quaternions `Lx, Ly, Lz`, and single-order forward block `A = Fz * Fy * Fx` from `CombinedTick`.
- The scalar/triplet cosine `Cs x y z = cos(x/2) cos(y/2) cos(z/2)` and Weyl cosine `Cplus x y z = Cs x y z - sin(x/2) sin(y/2) sin(z/2)` from `PairingIdentities`.
- Helicity decomposition into transverse `±1` states on `V*` (`HL-27.2`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.NoPolarisationSplit

open Real Matrix
open Physics.SpaceTime.PairingIdentities
open Physics.SpaceTime.CombinedTick (M4 Lx Ly Lz Fx Fy Fz Lt L_sq F_transpose F_mul_T T_mul_F A)

/-! ## §1 Evenness of `Cs`, `omS`, `Ct`, `theta` vs chirality split of `Cplus` -/

theorem Cs_even (x y z : ℝ) :
    Cs (-x) y z = Cs x y z ∧ Cs x (-y) z = Cs x y z ∧ Cs x y (-z) = Cs x y z := by
  unfold Cs
  simp [neg_div, cos_neg]

theorem omS_even (x y z : ℝ) :
    omS (-x) y z = omS x y z ∧ omS x (-y) z = omS x y z ∧ omS x y (-z) = omS x y z := by
  unfold omS
  rcases Cs_even x y z with ⟨hx, hy, hz⟩
  exact ⟨by rw [hx], by rw [hy], by rw [hz]⟩

theorem Ct_even (x y z : ℝ) :
    Ct (-x) y z = Ct x y z ∧ Ct x (-y) z = Ct x y z ∧ Ct x y (-z) = Ct x y z := by
  unfold Ct
  simp [cos_neg]

theorem theta_even (x y z : ℝ) :
    theta (-x) y z = theta x y z ∧ theta x (-y) z = theta x y z ∧ theta x y (-z) = theta x y z := by
  unfold theta
  rcases Ct_even x y z with ⟨hx, hy, hz⟩
  exact ⟨by rw [hx], by rw [hy], by rw [hz]⟩

/-- The single-order Weyl walk cosine `Cplus` splits under parity reflection `z ↦ -z`. -/
theorem Cplus_odd_split :
    Cplus (π / 2) (π / 2) (π / 2) = 0 ∧
    Cplus (π / 2) (π / 2) (-(π / 2)) = √2 / 2 ∧
    Cplus (π / 2) (π / 2) (π / 2) ≠ Cplus (π / 2) (π / 2) (-(π / 2)) := by
  have hc : cos (π / 2 / 2) = √2 / 2 := by
    rw [show π / 2 / 2 = π / 4 by ring]; exact cos_pi_div_four
  have hs : sin (π / 2 / 2) = √2 / 2 := by
    rw [show π / 2 / 2 = π / 4 by ring]; exact sin_pi_div_four
  have h1 : Cplus (π / 2) (π / 2) (π / 2) = 0 := by
    unfold Cplus; rw [hc, hs]; ring
  have h2 : Cplus (π / 2) (π / 2) (-(π / 2)) = √2 / 2 := by
    unfold Cplus
    rw [show -(π / 2) / 2 = -(π / 2 / 2) by ring, cos_neg, sin_neg, hc, hs]
    have hsq : (√2) ^ 2 = 2 := sq_sqrt (by norm_num)
    linear_combination (√2 / 4) * hsq
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hpos : 0 < √2 := by positivity
  linarith

/-! ## §2 Quaternion algebra and single-order trace -/

theorem L_anti :
    Lx * Ly = -(Ly * Lx) ∧ Ly * Lx = -(Lx * Ly) ∧
    Ly * Lz = -(Lz * Ly) ∧ Lz * Ly = -(Ly * Lz) ∧
    Lz * Lx = -(Lx * Lz) ∧ Lx * Lz = -(Lz * Lx) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Lx, Ly, Lz])

theorem L_traces :
    (1 : M4).trace = 4 ∧ Lx.trace = 0 ∧ Ly.trace = 0 ∧ Lz.trace = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.trace, Fin.sum_univ_four, Lx, Ly, Lz]

theorem single_order_trace_eq_Cplus (x y z : ℝ) :
    (A (cos (x / 2)) (sin (x / 2)) (cos (y / 2)) (sin (y / 2)) (cos (z / 2)) (sin (z / 2))).trace =
      4 * Cplus x y z := by
  rw [Physics.SpaceTime.CombinedTick.A_exp]
  simp [Physics.SpaceTime.CombinedTick.Aexp, Matrix.trace, Fin.sum_univ_four, Cplus]
  ring

/-! ## §3 Palindromic 5-step Weyl block and zero polarisation split -/

/-- General quaternion conjugation identity for commuting axis: `(c 1 - s L) * (c 1 - s L)`. -/
private lemma F_mul_F (L : M4) (hL : L * L = -1) (c s : ℝ) :
    (c • (1 : M4) - s • L) * (c • (1 : M4) - s • L) =
      (c ^ 2 - s ^ 2) • (1 : M4) - (2 * c * s) • L := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hL, smul_neg]
  ext i j
  simp [sub_eq_add_neg]
  ring

/-- General quaternion conjugation by `(c 1 - s L1)` when `L1 * L2 = -(L2 * L1)`. -/
private lemma F_conj_anti (L1 L2 : M4) (h1 : L1 * L1 = -1) (hanti : L1 * L2 = -(L2 * L1))
    (c s : ℝ) :
    (c • (1 : M4) - s • L1) * L2 * (c • (1 : M4) - s • L1) = (c ^ 2 + s ^ 2) • L2 := by
  have hcomm : L2 * (c • (1 : M4) - s • L1) = (c • (1 : M4) + s • L1) * L2 := by
    ext i j
    simp [Matrix.mul_sub, Matrix.add_mul, hanti]
    ring
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
  have hsq : (c • (1 : M4) - s • L1) * (c • (1 : M4) + s • L1) = (c ^ 2 + s ^ 2) • (1 : M4) := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, h1, smul_neg]
    ext i j
    simp [sub_eq_add_neg]
    ring
  rw [hsq, Matrix.smul_mul, Matrix.one_mul]

/-- Palindromic 5-step Weyl block at wavevector `(x, y, z)`:
`Fx(x/4) * Fy(y/4) * Fz(z/2) * Fy(y/4) * Fx(x/4)`. -/
noncomputable def Apal (x y z : ℝ) : M4 :=
  Fx (cos (x / 4)) (sin (x / 4)) *
    Fy (cos (y / 4)) (sin (y / 4)) *
    Fz (cos (z / 2)) (sin (z / 2)) *
    Fy (cos (y / 4)) (sin (y / 4)) *
    Fx (cos (x / 4)) (sin (x / 4))

theorem Apal_orth (x y z : ℝ) :
    Apal x y z * (Apal x y z)ᵀ = 1 ∧ (Apal x y z)ᵀ * Apal x y z = 1 := by
  have hx1 : (Fx (cos (x / 4)) (sin (x / 4))) * (Fx (cos (x / 4)) (sin (x / 4)))ᵀ = 1 := by
    rw [(F_mul_T _ _).1, cos_sq_add_sin_sq, one_smul]
  have hy1 : (Fy (cos (y / 4)) (sin (y / 4))) * (Fy (cos (y / 4)) (sin (y / 4)))ᵀ = 1 := by
    rw [(F_mul_T _ _).2.1, cos_sq_add_sin_sq, one_smul]
  have hz1 : (Fz (cos (z / 2)) (sin (z / 2))) * (Fz (cos (z / 2)) (sin (z / 2)))ᵀ = 1 := by
    rw [(F_mul_T _ _).2.2, cos_sq_add_sin_sq, one_smul]
  have hx2 : (Fx (cos (x / 4)) (sin (x / 4)))ᵀ * (Fx (cos (x / 4)) (sin (x / 4))) = 1 := by
    rw [(T_mul_F _ _).1, cos_sq_add_sin_sq, one_smul]
  have hy2 : (Fy (cos (y / 4)) (sin (y / 4)))ᵀ * (Fy (cos (y / 4)) (sin (y / 4))) = 1 := by
    rw [(T_mul_F _ _).2.1, cos_sq_add_sin_sq, one_smul]
  have hz2 : (Fz (cos (z / 2)) (sin (z / 2)))ᵀ * (Fz (cos (z / 2)) (sin (z / 2))) = 1 := by
    rw [(T_mul_F _ _).2.2, cos_sq_add_sin_sq, one_smul]
  have stepL : ∀ (P Q : M4), P * Pᵀ = 1 → Q * Qᵀ = 1 → (P * Q) * (P * Q)ᵀ = 1 := by
    intro P Q hP hQ
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, hP]
  have stepR : ∀ (P Q : M4), Pᵀ * P = 1 → Qᵀ * Q = 1 → (P * Q)ᵀ * (P * Q) = 1 := by
    intro P Q hP hQ
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, hP, Matrix.one_mul, hQ]
  unfold Apal
  exact ⟨stepL _ _ (stepL _ _ (stepL _ _ (stepL _ _ hx1 hy1) hz1) hy1) hx1,
    stepR _ _ (stepR _ _ (stepR _ _ (stepR _ _ hx2 hy2) hz2) hy2) hx2⟩

/-- Normal form of `Apal x y z`: exact scalar `Cs x y z • 1` plus pure skew part in `span{Lx, Ly, Lz}`. -/
theorem Apal_eq_normal_form (x y z : ℝ) :
    Apal x y z =
      Cs x y z • (1 : M4) -
        (sin (x / 2) * cos (y / 2) * cos (z / 2)) • Lx -
        (sin (y / 2) * cos (z / 2)) • Ly -
        (sin (z / 2)) • Lz := by
  have hcx : cos (x / 4) ^ 2 - sin (x / 4) ^ 2 = cos (x / 2) := by
    simpa [show 2 * (x / 4) = x / 2 by ring] using (Real.cos_two_mul' (x / 4)).symm
  have hsx : 2 * cos (x / 4) * sin (x / 4) = sin (x / 2) := by
    have := (Real.sin_two_mul (x / 4)).symm
    rw [show 2 * (x / 4) = x / 2 by ring] at this
    linarith
  have hcy : cos (y / 4) ^ 2 - sin (y / 4) ^ 2 = cos (y / 2) := by
    simpa [show 2 * (y / 4) = y / 2 by ring] using (Real.cos_two_mul' (y / 4)).symm
  have hsy : 2 * cos (y / 4) * sin (y / 4) = sin (y / 2) := by
    have := (Real.sin_two_mul (y / 4)).symm
    rw [show 2 * (y / 4) = y / 2 by ring] at this
    linarith
  have hny : cos (y / 4) ^ 2 + sin (y / 4) ^ 2 = 1 := cos_sq_add_sin_sq (y / 4)
  have hnx : cos (x / 4) ^ 2 + sin (x / 4) ^ 2 = 1 := cos_sq_add_sin_sq (x / 4)
  have hyF : Fy (cos (y / 4)) (sin (y / 4)) * Fy (cos (y / 4)) (sin (y / 4)) =
      cos (y / 2) • (1 : M4) - sin (y / 2) • Ly := by
    unfold Fy
    rw [F_mul_F Ly L_sq.2.1, hcy, hsy]
  have hxF : Fx (cos (x / 4)) (sin (x / 4)) * Fx (cos (x / 4)) (sin (x / 4)) =
      cos (x / 2) • (1 : M4) - sin (x / 2) • Lx := by
    unfold Fx
    rw [F_mul_F Lx L_sq.1, hcx, hsx]
  have hyLz : Fy (cos (y / 4)) (sin (y / 4)) * Lz * Fy (cos (y / 4)) (sin (y / 4)) = Lz := by
    unfold Fy
    rw [F_conj_anti Ly Lz L_sq.2.1 L_anti.2.2.1, hny, one_smul]
  have hxLy : Fx (cos (x / 4)) (sin (x / 4)) * Ly * Fx (cos (x / 4)) (sin (x / 4)) = Ly := by
    unfold Fx
    rw [F_conj_anti Lx Ly L_sq.1 L_anti.1, hnx, one_smul]
  have hxLz : Fx (cos (x / 4)) (sin (x / 4)) * Lz * Fx (cos (x / 4)) (sin (x / 4)) = Lz := by
    unfold Fx
    rw [F_conj_anti Lx Lz L_sq.1 L_anti.2.2.2.2.2, hnx, one_smul]
  have hmid :
      Fy (cos (y / 4)) (sin (y / 4)) * Fz (cos (z / 2)) (sin (z / 2)) *
        Fy (cos (y / 4)) (sin (y / 4)) =
      (cos (y / 2) * cos (z / 2)) • (1 : M4) -
        (sin (y / 2) * cos (z / 2)) • Ly - sin (z / 2) • Lz := by
    set Y := Fy (cos (y / 4)) (sin (y / 4))
    have hFz : Fz (cos (z / 2)) (sin (z / 2)) =
        cos (z / 2) • (1 : M4) - sin (z / 2) • Lz := rfl
    calc Y * Fz (cos (z / 2)) (sin (z / 2)) * Y
        = Y * (cos (z / 2) • (1 : M4) - sin (z / 2) • Lz) * Y := by rw [hFz]
      _ = cos (z / 2) • (Y * Y) - sin (z / 2) • (Y * Lz * Y) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one]
      _ = cos (z / 2) • (cos (y / 2) • (1 : M4) - sin (y / 2) • Ly) - sin (z / 2) • Lz := by
            rw [hyF, hyLz]
      _ = (cos (y / 2) * cos (z / 2)) • (1 : M4) -
            (sin (y / 2) * cos (z / 2)) • Ly - sin (z / 2) • Lz := by
            simp only [smul_sub, smul_smul]; ring_nf
  set X := Fx (cos (x / 4)) (sin (x / 4))
  calc Apal x y z
      = X * (Fy (cos (y / 4)) (sin (y / 4)) * Fz (cos (z / 2)) (sin (z / 2)) *
          Fy (cos (y / 4)) (sin (y / 4))) * X := by
          unfold Apal; dsimp only [X]; simp only [Matrix.mul_assoc]
    _ = X * ((cos (y / 2) * cos (z / 2)) • (1 : M4) -
          (sin (y / 2) * cos (z / 2)) • Ly - sin (z / 2) • Lz) * X := by rw [hmid]
    _ = (cos (y / 2) * cos (z / 2)) • (X * X) -
          (sin (y / 2) * cos (z / 2)) • (X * Ly * X) - sin (z / 2) • (X * Lz * X) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one]
    _ = (cos (y / 2) * cos (z / 2)) • (cos (x / 2) • (1 : M4) - sin (x / 2) • Lx) -
          (sin (y / 2) * cos (z / 2)) • Ly - sin (z / 2) • Lz := by
          rw [hxF, hxLy, hxLz]
    _ = Cs x y z • (1 : M4) -
          (sin (x / 2) * cos (y / 2) * cos (z / 2)) • Lx -
          (sin (y / 2) * cos (z / 2)) • Ly -
          (sin (z / 2)) • Lz := by
          unfold Cs
          simp only [smul_sub, smul_smul]
          ring_nf

/-- The palindromic 5-step Weyl walk has trace `4 * Cs`, independent of chirality/order. -/
theorem palindromic_trace_eq_Cs (x y z : ℝ) :
    (Apal x y z).trace = 4 * Cs x y z := by
  rw [Apal_eq_normal_form]
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    L_traces.1, L_traces.2.1, L_traces.2.2.1, L_traces.2.2.2]
  ring

/-- Its symmetric part `(1/2)(Apal + Apalᵀ)` is purely scalar `Cs • 1` (zero splitting across the 4 states). -/
theorem palindromic_symm_eq_Cs (x y z : ℝ) :
    Apal x y z + (Apal x y z)ᵀ = (2 * Cs x y z) • (1 : M4) := by
  rw [Apal_eq_normal_form]
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Lt.1, Lt.2.1, Lt.2.2]
  ext i j
  simp [sub_eq_add_neg]
  ring

/-- Every state annihilates `Apal^2 - 2 Cs Apal + 1 = 0`: identical eigenphase `± omS` for all polarisations. -/
theorem palindromic_annihilator (x y z : ℝ) :
    Apal x y z * Apal x y z - (2 * Cs x y z) • Apal x y z + 1 = 0 := by
  have h1 := palindromic_symm_eq_Cs x y z
  have h2' := (Apal_orth x y z).2
  have hmul' : (Apal x y z + (Apal x y z)ᵀ) * Apal x y z = (2 * Cs x y z) • Apal x y z := by
    rw [h1, Matrix.smul_mul, Matrix.one_mul]
  rw [Matrix.add_mul, h2'] at hmul'
  ext i j
  have hij := congrArg (fun M : M4 => M i j) hmul'
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.zero_apply] at hij ⊢
  linarith

#print axioms Cs_even
#print axioms omS_even
#print axioms Ct_even
#print axioms theta_even
#print axioms Cplus_odd_split
#print axioms single_order_trace_eq_Cplus
#print axioms Apal_orth
#print axioms Apal_eq_normal_form
#print axioms palindromic_trace_eq_Cs
#print axioms palindromic_symm_eq_Cs
#print axioms palindromic_annihilator

end Physics.Matter.NoPolarisationSplit
