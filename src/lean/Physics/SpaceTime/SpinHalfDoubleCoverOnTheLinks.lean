import Mathlib
import Physics.SpaceTime.CombinedTick
import Physics.SpaceTime.ThirdsOnLinks
import Physics.SpaceTime.DiracOnThePair

/-!
# Spin-1/2 double cover and Stern-Gerlach projectors on the model's links

**Records:** CRY-171, CRY-763
**Shows:**
- Exact matrix algebra on the model's 4×4 quaternion link units `CombinedTick.Lx`, `CombinedTick.Ly`, `CombinedTick.Lz` (`CombinedTick` / `LinksAreAQuaternion` / `DiracOnThePair`) and complexified observables `ThirdsOnLinks.Mx = i Lx`, `My = i Ly`, `Mz = i Lz` (`ThirdsOnLinks`), with no `sorry` and no axiom:
- **Quaternion algebra and anticommutation (`L_cast_mul`, `M_anti`, `M_herm`):** From `CombinedTick.L_cast`, `LinksAreAQuaternion.Lx_Ly`/`Ly_Lz`/`Lz_Lx`, `DiracOnThePair.L_anti`, and `ThirdsOnLinks.M_eq`, `ThirdsOnLinks.M_sq`: `Lx * Ly = Lz`, `Ly * Lz = Lx`, `Lz * Lx = Ly`; `ThirdsOnLinks.Mx, My, Mz` are Hermitian.
- **Spin-1/2 double cover (`Fx_add`, `Fx_pi`, `Fx_two_pi`, `Fx_add_pi`, `Fx_add_two_pi`, `Fx_conj_Ly`, `Fx_conj_Lz`, `Fy_conj_Lz`):** The quaternion turn `CombinedTick.Fx (cos α) (sin α) = cos α • 1 - sin α • Lx` composes by adding angles (`Fx(cos(α+β), sin(α+β)) = Fx(cos α, sin α) * Fx(cos β, sin β)`), is orthogonal.
- **Stern-Gerlach projectors built from `ThirdsOnLinks.Mx, Mz` (`M_dir`, `projPlus`, `projMinus`, `Pp`, `Pm`):** For `M_dir θ = sin θ • Mx + cos θ • Mz`, `Pp θ = (1/2)(1 + M_dir θ)`, `Pm θ = (1/2)(1 - M_dir θ)` (so `M_dir 0 = Mz`, `M_dir (π/2) = Mx`):
- `M_dir θ` is a Hermitian involution; `Pp θ, Pm θ` are orthogonal Hermitian projectors summing to `1`.
**Does not show:**
- That `±1/2` along a wire is dynamically selected by a magnetic gradient on a lattice (spin `±1/2` along a wire is a reading, as recorded in the map audit); the Born probability rule `hBorn` is not derived from the model's counting premises and is taken as an explicit hypothesis for the final probability clause only.
- `passProb : (Fin 4 → ℂ) → ThirdsOnLinks.C4 → ℝ` and `hBorn : ∀ (ψ : Fin 4 → ℂ) (P : ThirdsOnLinks.C4), Pᴴ = P → P * P = P → innerC ψ ψ = 1 → passProb ψ P = (innerC ψ (P *ᵥ ψ)).re`, used ONLY for the final Born-probability clause.
- New definitions (explicit expressions in `ThirdsOnLinks.Mx, Mz` and `Fin 4 → ℂ`): `M_dir`, `projPlus`, `projMinus`, `Pp`, `Pm`, `innerC`, `psiZPlus`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.SpinHalfDoubleCoverOnTheLinks

open Matrix Complex Physics.SpaceTime Physics.Matter Physics.Tick

noncomputable section

/-! ### 1. Quaternion algebra on `CombinedTick.Lx/Ly/Lz` and anticommutation of `ThirdsOnLinks.Mx/My/Mz` -/

theorem L_cast_mul :
    CombinedTick.Lx * CombinedTick.Ly = CombinedTick.Lz ∧
    CombinedTick.Ly * CombinedTick.Lz = CombinedTick.Lx ∧
    CombinedTick.Lz * CombinedTick.Lx = CombinedTick.Ly := by
  have hcast := CombinedTick.L_cast
  have hxy : (LinksAreAQuaternion.Lx * LinksAreAQuaternion.Ly).map (Rat.cast : ℚ → ℝ) =
      LinksAreAQuaternion.Lz.map (Rat.cast : ℚ → ℝ) := by
    rw [LinksAreAQuaternion.Lx_Ly]
  have hyz : (LinksAreAQuaternion.Ly * LinksAreAQuaternion.Lz).map (Rat.cast : ℚ → ℝ) =
      LinksAreAQuaternion.Lx.map (Rat.cast : ℚ → ℝ) := by
    rw [LinksAreAQuaternion.Ly_Lz]
  have hzx : (LinksAreAQuaternion.Lz * LinksAreAQuaternion.Lx).map (Rat.cast : ℚ → ℝ) =
      LinksAreAQuaternion.Ly.map (Rat.cast : ℚ → ℝ) := by
    rw [LinksAreAQuaternion.Lz_Lx]
  change (LinksAreAQuaternion.Lx * LinksAreAQuaternion.Ly).map (Rat.castHom ℝ) =
    LinksAreAQuaternion.Lz.map (Rat.castHom ℝ) at hxy
  change (LinksAreAQuaternion.Ly * LinksAreAQuaternion.Lz).map (Rat.castHom ℝ) =
    LinksAreAQuaternion.Lx.map (Rat.castHom ℝ) at hyz
  change (LinksAreAQuaternion.Lz * LinksAreAQuaternion.Lx).map (Rat.castHom ℝ) =
    LinksAreAQuaternion.Ly.map (Rat.castHom ℝ) at hzx
  rw [Matrix.map_mul] at hxy hyz hzx
  change (LinksAreAQuaternion.Lx.map (Rat.cast : ℚ → ℝ)) *
      (LinksAreAQuaternion.Ly.map (Rat.cast : ℚ → ℝ)) =
    LinksAreAQuaternion.Lz.map (Rat.cast : ℚ → ℝ) at hxy
  change (LinksAreAQuaternion.Ly.map (Rat.cast : ℚ → ℝ)) *
      (LinksAreAQuaternion.Lz.map (Rat.cast : ℚ → ℝ)) =
    LinksAreAQuaternion.Lx.map (Rat.cast : ℚ → ℝ) at hyz
  change (LinksAreAQuaternion.Lz.map (Rat.cast : ℚ → ℝ)) *
      (LinksAreAQuaternion.Lx.map (Rat.cast : ℚ → ℝ)) =
    LinksAreAQuaternion.Ly.map (Rat.cast : ℚ → ℝ) at hzx
  rw [hcast.1, hcast.2.1, hcast.2.2] at hxy hyz hzx
  exact ⟨hxy, hyz, hzx⟩

theorem L_mul_rev :
    CombinedTick.Ly * CombinedTick.Lx = -CombinedTick.Lz ∧
    CombinedTick.Lz * CombinedTick.Ly = -CombinedTick.Lx ∧
    CombinedTick.Lx * CombinedTick.Lz = -CombinedTick.Ly := by
  have ha := DiracOnThePair.L_anti
  have hm := L_cast_mul
  refine ⟨?_, ?_, ?_⟩
  · have := eq_neg_of_add_eq_zero_right ha.1
    rw [hm.1] at this; exact this
  · have := eq_neg_of_add_eq_zero_right ha.2.2
    rw [hm.2.1] at this; exact this
  · have := eq_neg_of_add_eq_zero_left ha.2.1
    rw [hm.2.2] at this; exact this

theorem L_map_C :
    CombinedTick.Lx.map (Complex.ofRealHom : ℝ →+* ℂ) = ThirdsOnLinks.Lx ∧
    CombinedTick.Ly.map (Complex.ofRealHom : ℝ →+* ℂ) = ThirdsOnLinks.Ly ∧
    CombinedTick.Lz.map (Complex.ofRealHom : ℝ →+* ℂ) = ThirdsOnLinks.Lz := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [CombinedTick.Lx, CombinedTick.Ly, CombinedTick.Lz,
      ThirdsOnLinks.Lx, ThirdsOnLinks.Ly, ThirdsOnLinks.Lz])

theorem L_anti_C :
    ThirdsOnLinks.Lx * ThirdsOnLinks.Ly + ThirdsOnLinks.Ly * ThirdsOnLinks.Lx = 0 ∧
    ThirdsOnLinks.Lx * ThirdsOnLinks.Lz + ThirdsOnLinks.Lz * ThirdsOnLinks.Lx = 0 ∧
    ThirdsOnLinks.Ly * ThirdsOnLinks.Lz + ThirdsOnLinks.Lz * ThirdsOnLinks.Ly = 0 := by
  have hc := L_map_C
  have ha := DiracOnThePair.L_anti
  have h1 : (CombinedTick.Lx * CombinedTick.Ly + CombinedTick.Ly * CombinedTick.Lx).map
      (Complex.ofRealHom : ℝ →+* ℂ) = 0 := by
    rw [ha.1]; ext i j; simp
  have h2 : (CombinedTick.Lx * CombinedTick.Lz + CombinedTick.Lz * CombinedTick.Lx).map
      (Complex.ofRealHom : ℝ →+* ℂ) = 0 := by
    rw [ha.2.1]; ext i j; simp
  have h3 : (CombinedTick.Ly * CombinedTick.Lz + CombinedTick.Lz * CombinedTick.Ly).map
      (Complex.ofRealHom : ℝ →+* ℂ) = 0 := by
    rw [ha.2.2]; ext i j; simp
  have hadd : ∀ A B : CombinedTick.M4,
      (A + B).map (Complex.ofRealHom : ℝ →+* ℂ) =
        A.map (Complex.ofRealHom : ℝ →+* ℂ) + B.map (Complex.ofRealHom : ℝ →+* ℂ) := by
    intro A B; ext i j; simp
  rw [hadd, Matrix.map_mul, Matrix.map_mul, hc.1, hc.2.1] at h1
  rw [hadd, Matrix.map_mul, Matrix.map_mul, hc.1, hc.2.2] at h2
  rw [hadd, Matrix.map_mul, Matrix.map_mul, hc.2.1, hc.2.2] at h3
  exact ⟨h1, h2, h3⟩

/-- `ThirdsOnLinks.Mx, My, Mz` pairwise anticommute: `M_a M_b + M_b M_a = 0`. -/
theorem M_anti :
    ThirdsOnLinks.Mx * ThirdsOnLinks.My + ThirdsOnLinks.My * ThirdsOnLinks.Mx = 0 ∧
    ThirdsOnLinks.Mx * ThirdsOnLinks.Mz + ThirdsOnLinks.Mz * ThirdsOnLinks.Mx = 0 ∧
    ThirdsOnLinks.My * ThirdsOnLinks.Mz + ThirdsOnLinks.Mz * ThirdsOnLinks.My = 0 := by
  have hm := ThirdsOnLinks.M_eq
  have ha := L_anti_C
  refine ⟨?_, ?_, ?_⟩
  · rw [hm.1, hm.2.1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, ← smul_add,
      ha.1, smul_zero]
  · rw [hm.1, hm.2.2.1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, ← smul_add,
      ha.2.1, smul_zero]
  · rw [hm.2.1, hm.2.2.1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, ← smul_add,
      ha.2.2, smul_zero]

/-- `ThirdsOnLinks.Mx, My, Mz` are Hermitian. -/
theorem M_herm :
    ThirdsOnLinks.Mxᴴ = ThirdsOnLinks.Mx ∧
    ThirdsOnLinks.Myᴴ = ThirdsOnLinks.My ∧
    ThirdsOnLinks.Mzᴴ = ThirdsOnLinks.Mz := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [ThirdsOnLinks.Mx, ThirdsOnLinks.My, ThirdsOnLinks.Mz, Matrix.conjTranspose_apply])

/-! ### 2. Spin-1/2 double cover on `CombinedTick.Fx` -/

theorem Fx_mul (c₁ s₁ c₂ s₂ : ℝ) :
    CombinedTick.Fx c₁ s₁ * CombinedTick.Fx c₂ s₂ =
      CombinedTick.Fx (c₁ * c₂ - s₁ * s₂) (c₁ * s₂ + s₁ * c₂) := by
  unfold CombinedTick.Fx
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, CombinedTick.L_sq.1, smul_neg]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.neg_apply, smul_eq_mul]
  ring

theorem Fy_mul (c₁ s₁ c₂ s₂ : ℝ) :
    CombinedTick.Fy c₁ s₁ * CombinedTick.Fy c₂ s₂ =
      CombinedTick.Fy (c₁ * c₂ - s₁ * s₂) (c₁ * s₂ + s₁ * c₂) := by
  unfold CombinedTick.Fy
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, CombinedTick.L_sq.2.1, smul_neg]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.neg_apply, smul_eq_mul]
  ring

theorem Fx_add (α β : ℝ) :
    CombinedTick.Fx (Real.cos (α + β)) (Real.sin (α + β)) =
      CombinedTick.Fx (Real.cos α) (Real.sin α) * CombinedTick.Fx (Real.cos β) (Real.sin β) := by
  rw [Fx_mul, Real.cos_add, Real.sin_add]
  ring_nf

theorem Fx_zero : CombinedTick.Fx (Real.cos 0) (Real.sin 0) = 1 := by
  simp [CombinedTick.Fx]

theorem Fx_pi : CombinedTick.Fx (Real.cos Real.pi) (Real.sin Real.pi) = -1 := by
  simp [CombinedTick.Fx, Real.cos_pi, Real.sin_pi]

theorem Fx_two_pi : CombinedTick.Fx (Real.cos (2 * Real.pi)) (Real.sin (2 * Real.pi)) = 1 := by
  simp [CombinedTick.Fx, Real.cos_two_pi, Real.sin_two_pi]

theorem Fx_add_pi (α : ℝ) :
    CombinedTick.Fx (Real.cos (α + Real.pi)) (Real.sin (α + Real.pi)) =
      -(CombinedTick.Fx (Real.cos α) (Real.sin α)) := by
  rw [Fx_add, Fx_pi, Matrix.mul_neg, Matrix.mul_one]

theorem Fx_add_two_pi (α : ℝ) :
    CombinedTick.Fx (Real.cos (α + 2 * Real.pi)) (Real.sin (α + 2 * Real.pi)) =
      CombinedTick.Fx (Real.cos α) (Real.sin α) := by
  rw [Fx_add, Fx_two_pi, Matrix.mul_one]

theorem Fx_orth (α : ℝ) :
    CombinedTick.Fx (Real.cos α) (Real.sin α) *
        (CombinedTick.Fx (Real.cos α) (Real.sin α))ᵀ = 1 ∧
    (CombinedTick.Fx (Real.cos α) (Real.sin α))ᵀ *
        CombinedTick.Fx (Real.cos α) (Real.sin α) = 1 := by
  have h1 := (CombinedTick.F_mul_T (Real.cos α) (Real.sin α)).1
  have h2 := (CombinedTick.T_mul_F (Real.cos α) (Real.sin α)).1
  rw [Real.cos_sq_add_sin_sq, one_smul] at h1 h2
  exact ⟨h1, h2⟩

theorem neg_one_ne_one_M4 : (-1 : CombinedTick.M4) ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00
  linarith

/-- Conjugating `CombinedTick.Ly` by `CombinedTick.Fx (cos α) (sin α)` rotates `(Ly, Lz)` by TWICE
the angle `2α`: `Fx(α) * Ly * Fx(α)ᵀ = cos(2α) • Ly - sin(2α) • Lz`. -/
theorem Fx_conj_Ly (α : ℝ) :
    CombinedTick.Fx (Real.cos α) (Real.sin α) * CombinedTick.Ly *
        (CombinedTick.Fx (Real.cos α) (Real.sin α))ᵀ =
      Real.cos (2 * α) • CombinedTick.Ly - Real.sin (2 * α) • CombinedTick.Lz := by
  rw [(CombinedTick.F_transpose (Real.cos α) (Real.sin α)).1]
  unfold CombinedTick.Fx
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  have hxy := L_cast_mul.1
  have hyx := L_mul_rev.1
  have hxz := L_cast_mul.2.2
  have hLxLyLx : CombinedTick.Lx * CombinedTick.Ly * CombinedTick.Lx = CombinedTick.Ly := by
    rw [hxy, hxz]
  rw [hLxLyLx, hxy, hyx]
  have hcos : Real.cos (2 * α) = Real.cos α * Real.cos α - Real.sin α * Real.sin α := by
    rw [two_mul, Real.cos_add]
  have hsin : Real.sin (2 * α) = 2 * (Real.sin α * Real.cos α) := by
    rw [Real.sin_two_mul]; ring
  rw [hcos, hsin]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Conjugating `CombinedTick.Lz` by `CombinedTick.Fx (cos α) (sin α)` rotates `(Ly, Lz)` by TWICE
the angle `2α`: `Fx(α) * Lz * Fx(α)ᵀ = sin(2α) • Ly + cos(2α) • Lz`. -/
theorem Fx_conj_Lz (α : ℝ) :
    CombinedTick.Fx (Real.cos α) (Real.sin α) * CombinedTick.Lz *
        (CombinedTick.Fx (Real.cos α) (Real.sin α))ᵀ =
      Real.sin (2 * α) • CombinedTick.Ly + Real.cos (2 * α) • CombinedTick.Lz := by
  rw [(CombinedTick.F_transpose (Real.cos α) (Real.sin α)).1]
  unfold CombinedTick.Fx
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  have hxz := L_mul_rev.2.2
  have hzx := L_cast_mul.2.2
  have hyx := L_mul_rev.1
  have hLxLzLx : CombinedTick.Lx * CombinedTick.Lz * CombinedTick.Lx = CombinedTick.Lz := by
    rw [hxz, Matrix.neg_mul, hyx, neg_neg]
  rw [hLxLzLx, hxz, hzx]
  have hcos : Real.cos (2 * α) = Real.cos α * Real.cos α - Real.sin α * Real.sin α := by
    rw [two_mul, Real.cos_add]
  have hsin : Real.sin (2 * α) = 2 * (Real.sin α * Real.cos α) := by
    rw [Real.sin_two_mul]; ring
  rw [hcos, hsin]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Conjugating `CombinedTick.Lz` by `CombinedTick.Fy (cos α) (sin α)`:
`Fy(α) * Lz * Fy(α)ᵀ = cos(2α) • Lz - sin(2α) • Lx`. -/
theorem Fy_conj_Lz (α : ℝ) :
    CombinedTick.Fy (Real.cos α) (Real.sin α) * CombinedTick.Lz *
        (CombinedTick.Fy (Real.cos α) (Real.sin α))ᵀ =
      Real.cos (2 * α) • CombinedTick.Lz - Real.sin (2 * α) • CombinedTick.Lx := by
  rw [(CombinedTick.F_transpose (Real.cos α) (Real.sin α)).2.1]
  unfold CombinedTick.Fy
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  have hyz := L_cast_mul.2.1
  have hzy := L_mul_rev.2.1
  have hxy := L_cast_mul.1
  have hLyLzLy : CombinedTick.Ly * CombinedTick.Lz * CombinedTick.Ly = CombinedTick.Lz := by
    rw [hyz, hxy]
  rw [hLyLzLy, hyz, hzy]
  have hcos : Real.cos (2 * α) = Real.cos α * Real.cos α - Real.sin α * Real.sin α := by
    rw [two_mul, Real.cos_add]
  have hsin : Real.sin (2 * α) = 2 * (Real.sin α * Real.cos α) := by
    rw [Real.sin_two_mul]; ring
  rw [hcos, hsin]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-! ### 3. Stern-Gerlach projectors built from `ThirdsOnLinks.Mx, Mz` -/

/-- Directional spin observable in the `x-z` plane at angle `θ` to `z`, built from
`ThirdsOnLinks.Mx, Mz`. -/
def M_dir (θ : ℝ) : ThirdsOnLinks.C4 :=
  (Real.sin θ : ℂ) • ThirdsOnLinks.Mx + (Real.cos θ : ℂ) • ThirdsOnLinks.Mz

/-- `+1` spectral projector `(1 + M)/2`. -/
def projPlus (M : ThirdsOnLinks.C4) : ThirdsOnLinks.C4 := (1 / 2 : ℂ) • (1 + M)

/-- `-1` spectral projector `(1 - M)/2`. -/
def projMinus (M : ThirdsOnLinks.C4) : ThirdsOnLinks.C4 := (1 / 2 : ℂ) • (1 - M)

/-- Stern-Gerlach `+` and `-` projectors along `n(θ) = (sin θ, 0, cos θ)`. -/
def Pp (θ : ℝ) : ThirdsOnLinks.C4 := projPlus (M_dir θ)
def Pm (θ : ℝ) : ThirdsOnLinks.C4 := projMinus (M_dir θ)

theorem M_dir_zero : M_dir 0 = ThirdsOnLinks.Mz := by
  simp [M_dir]

theorem M_dir_pi_div_two : M_dir (Real.pi / 2) = ThirdsOnLinks.Mx := by
  simp [M_dir]

theorem Pp_zero : Pp 0 = projPlus ThirdsOnLinks.Mz := by
  rw [Pp, M_dir_zero]

theorem Pp_pi_div_two : Pp (Real.pi / 2) = projPlus ThirdsOnLinks.Mx := by
  rw [Pp, M_dir_pi_div_two]

theorem M_dir_sq (θ : ℝ) : M_dir θ * M_dir θ = 1 := by
  unfold M_dir
  have hs := ThirdsOnLinks.M_sq
  have ha := M_anti.2.1
  calc ((Real.sin θ : ℂ) • ThirdsOnLinks.Mx + (Real.cos θ : ℂ) • ThirdsOnLinks.Mz) *
        ((Real.sin θ : ℂ) • ThirdsOnLinks.Mx + (Real.cos θ : ℂ) • ThirdsOnLinks.Mz)
      = ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • (ThirdsOnLinks.Mx * ThirdsOnLinks.Mx) +
          ((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) •
            (ThirdsOnLinks.Mx * ThirdsOnLinks.Mz + ThirdsOnLinks.Mz * ThirdsOnLinks.Mx) +
          ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • (ThirdsOnLinks.Mz * ThirdsOnLinks.Mz) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
    _ = (((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 : ℝ) : ℂ) • (1 : ThirdsOnLinks.C4) := by
          rw [hs.1, hs.2.2, ha, smul_zero, add_zero, ← add_smul]
          push_cast
          ring_nf
    _ = 1 := by rw [Real.sin_sq_add_cos_sq]; simp

theorem M_dir_herm (θ : ℝ) : (M_dir θ)ᴴ = M_dir θ := by
  unfold M_dir
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    M_herm.1, M_herm.2.2]
  change (starRingEnd ℂ) (Real.sin θ : ℂ) • ThirdsOnLinks.Mx +
      (starRingEnd ℂ) (Real.cos θ : ℂ) • ThirdsOnLinks.Mz =
    (Real.sin θ : ℂ) • ThirdsOnLinks.Mx + (Real.cos θ : ℂ) • ThirdsOnLinks.Mz
  rw [Complex.conj_ofReal, Complex.conj_ofReal]

theorem projPlus_idem {M : ThirdsOnLinks.C4} (hM : M * M = 1) :
    projPlus M * projPlus M = projPlus M := by
  unfold projPlus
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, hM]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

theorem projMinus_idem {M : ThirdsOnLinks.C4} (hM : M * M = 1) :
    projMinus M * projMinus M = projMinus M := by
  unfold projMinus
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, hM]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

theorem projPlus_projMinus {M : ThirdsOnLinks.C4} (hM : M * M = 1) :
    projPlus M * projMinus M = 0 := by
  unfold projPlus projMinus
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, hM]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

theorem projPlus_herm {M : ThirdsOnLinks.C4} (hH : Mᴴ = M) : (projPlus M)ᴴ = projPlus M := by
  unfold projPlus
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hH]
  simp

theorem projMinus_herm {M : ThirdsOnLinks.C4} (hH : Mᴴ = M) : (projMinus M)ᴴ = projMinus M := by
  unfold projMinus
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
  simp

theorem projPlus_add_projMinus (M : ThirdsOnLinks.C4) : projPlus M + projMinus M = 1 := by
  unfold projPlus projMinus
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

theorem M_dir_anticomm_Mz (θ : ℝ) :
    M_dir θ * ThirdsOnLinks.Mz + ThirdsOnLinks.Mz * M_dir θ =
      ((2 * Real.cos θ : ℝ) : ℂ) • 1 := by
  unfold M_dir
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ThirdsOnLinks.M_sq.2.2]
  have h1 : (Real.sin θ : ℂ) • (ThirdsOnLinks.Mx * ThirdsOnLinks.Mz) +
      (Real.sin θ : ℂ) • (ThirdsOnLinks.Mz * ThirdsOnLinks.Mx) = 0 := by
    rw [← smul_add, M_anti.2.1, smul_zero]
  ext i j
  have h1ij := congrFun (congrFun h1 i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h1ij
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  linear_combination h1ij

/-- Fundamental Stern-Gerlach projector identity:
`Pp θ * projPlus ThirdsOnLinks.Mz * Pp θ = cos²(θ / 2) • Pp θ`. -/
theorem Pp_Pz_Pp (θ : ℝ) :
    Pp θ * projPlus ThirdsOnLinks.Mz * Pp θ = ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) • Pp θ := by
  have hsq : M_dir θ * M_dir θ = 1 := M_dir_sq θ
  have hac := M_dir_anticomm_Mz θ
  have hMzM : M_dir θ * ThirdsOnLinks.Mz * M_dir θ =
      ((2 * Real.cos θ : ℝ) : ℂ) • M_dir θ - ThirdsOnLinks.Mz := by
    have hsub : M_dir θ * ThirdsOnLinks.Mz =
        ((2 * Real.cos θ : ℝ) : ℂ) • 1 - ThirdsOnLinks.Mz * M_dir θ :=
      eq_sub_of_add_eq hac
    rw [hsub, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, hsq, Matrix.mul_one]
  have h1 : (1 + M_dir θ) * (1 + ThirdsOnLinks.Mz) * (1 + M_dir θ) =
      ((2 * (1 + Real.cos θ) : ℝ) : ℂ) • (1 + M_dir θ) := by
    calc (1 + M_dir θ) * (1 + ThirdsOnLinks.Mz) * (1 + M_dir θ)
        = (1 + M_dir θ) * 1 * (1 + M_dir θ) +
            (1 + M_dir θ) * ThirdsOnLinks.Mz * (1 + M_dir θ) := by
            simp only [Matrix.mul_add, Matrix.add_mul]
            abel
      _ = (2 : ℂ) • (1 + M_dir θ) +
            (ThirdsOnLinks.Mz + (M_dir θ * ThirdsOnLinks.Mz + ThirdsOnLinks.Mz * M_dir θ) +
              M_dir θ * ThirdsOnLinks.Mz * M_dir θ) := by
            congr 1
            · simp only [Matrix.mul_one, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add, hsq]
              ext i j; simp; ring
            · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
              abel
      _ = (2 : ℂ) • (1 + M_dir θ) +
            (ThirdsOnLinks.Mz + ((2 * Real.cos θ : ℝ) : ℂ) • 1 +
              (((2 * Real.cos θ : ℝ) : ℂ) • M_dir θ - ThirdsOnLinks.Mz)) := by
            rw [hac, hMzM]
      _ = ((2 * (1 + Real.cos θ) : ℝ) : ℂ) • (1 + M_dir θ) := by
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
              smul_eq_mul]
            push_cast
            ring
  unfold Pp projPlus
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h1, smul_smul]
  have hhalf : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hhalf]
  congr 1
  push_cast
  ring

/-- Symmetric form: `projPlus ThirdsOnLinks.Mz * Pp θ * projPlus ThirdsOnLinks.Mz = cos²(θ / 2) • projPlus ThirdsOnLinks.Mz`. -/
theorem Pz_Pp_Pz (θ : ℝ) :
    projPlus ThirdsOnLinks.Mz * Pp θ * projPlus ThirdsOnLinks.Mz =
      ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) • projPlus ThirdsOnLinks.Mz := by
  have hMzsq := ThirdsOnLinks.M_sq.2.2
  have hac := M_anti.2.1
  have hMzMxMz : ThirdsOnLinks.Mz * ThirdsOnLinks.Mx * ThirdsOnLinks.Mz = -ThirdsOnLinks.Mx := by
    have hsub : ThirdsOnLinks.Mz * ThirdsOnLinks.Mx = -(ThirdsOnLinks.Mx * ThirdsOnLinks.Mz) :=
      eq_neg_of_add_eq_zero_right hac
    rw [hsub, Matrix.neg_mul, Matrix.mul_assoc, hMzsq, Matrix.mul_one]
  have h0 : (1 + ThirdsOnLinks.Mz) * ThirdsOnLinks.Mx * (1 + ThirdsOnLinks.Mz) = 0 := by
    calc (1 + ThirdsOnLinks.Mz) * ThirdsOnLinks.Mx * (1 + ThirdsOnLinks.Mz)
        = (ThirdsOnLinks.Mx + ThirdsOnLinks.Mz * ThirdsOnLinks.Mx * ThirdsOnLinks.Mz) +
            (ThirdsOnLinks.Mx * ThirdsOnLinks.Mz + ThirdsOnLinks.Mz * ThirdsOnLinks.Mx) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
            abel
      _ = 0 := by rw [hMzMxMz, add_neg_cancel, hac, add_zero]
  have h1 : (1 + ThirdsOnLinks.Mz) * (1 + M_dir θ) * (1 + ThirdsOnLinks.Mz) =
      ((2 * (1 + Real.cos θ) : ℝ) : ℂ) • (1 + ThirdsOnLinks.Mz) := by
    unfold M_dir
    have hA : (1 + ThirdsOnLinks.Mz) * 1 * (1 + ThirdsOnLinks.Mz) =
        (2 : ℂ) • (1 + ThirdsOnLinks.Mz) := by
      simp only [Matrix.mul_one, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add, hMzsq]
      ext i j; simp; ring
    have hB : (1 + ThirdsOnLinks.Mz) * ThirdsOnLinks.Mz * (1 + ThirdsOnLinks.Mz) =
        (2 : ℂ) • (1 + ThirdsOnLinks.Mz) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hMzsq]
      ext i j; simp; ring
    calc (1 + ThirdsOnLinks.Mz) *
            (1 + ((Real.sin θ : ℂ) • ThirdsOnLinks.Mx + (Real.cos θ : ℂ) • ThirdsOnLinks.Mz)) *
            (1 + ThirdsOnLinks.Mz)
        = (1 + ThirdsOnLinks.Mz) * 1 * (1 + ThirdsOnLinks.Mz) +
            (Real.sin θ : ℂ) •
              ((1 + ThirdsOnLinks.Mz) * ThirdsOnLinks.Mx * (1 + ThirdsOnLinks.Mz)) +
            (Real.cos θ : ℂ) •
              ((1 + ThirdsOnLinks.Mz) * ThirdsOnLinks.Mz * (1 + ThirdsOnLinks.Mz)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
            abel
      _ = (2 : ℂ) • (1 + ThirdsOnLinks.Mz) +
            (Real.cos θ : ℂ) • ((2 : ℂ) • (1 + ThirdsOnLinks.Mz)) := by
            rw [hA, h0, smul_zero, add_zero, hB]
      _ = ((2 * (1 + Real.cos θ) : ℝ) : ℂ) • (1 + ThirdsOnLinks.Mz) := by
            ext i j
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            push_cast; ring
  unfold Pp projPlus
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h1, smul_smul]
  have hhalf : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hhalf]
  congr 1; push_cast; ring

/-- Orthogonal outcome: `Pm θ * projPlus ThirdsOnLinks.Mz * Pm θ = sin²(θ / 2) • Pm θ`. -/
theorem Pm_Pz_Pm (θ : ℝ) :
    Pm θ * projPlus ThirdsOnLinks.Mz * Pm θ = ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) • Pm θ := by
  have hsq : M_dir θ * M_dir θ = 1 := M_dir_sq θ
  have hac := M_dir_anticomm_Mz θ
  have hMzM : M_dir θ * ThirdsOnLinks.Mz * M_dir θ =
      ((2 * Real.cos θ : ℝ) : ℂ) • M_dir θ - ThirdsOnLinks.Mz := by
    have hsub : M_dir θ * ThirdsOnLinks.Mz =
        ((2 * Real.cos θ : ℝ) : ℂ) • 1 - ThirdsOnLinks.Mz * M_dir θ :=
      eq_sub_of_add_eq hac
    rw [hsub, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, hsq, Matrix.mul_one]
  have h1 : (1 - M_dir θ) * (1 + ThirdsOnLinks.Mz) * (1 - M_dir θ) =
      ((2 * (1 - Real.cos θ) : ℝ) : ℂ) • (1 - M_dir θ) := by
    calc (1 - M_dir θ) * (1 + ThirdsOnLinks.Mz) * (1 - M_dir θ)
        = (1 - M_dir θ) * 1 * (1 - M_dir θ) +
            (1 - M_dir θ) * ThirdsOnLinks.Mz * (1 - M_dir θ) := by
            simp only [Matrix.mul_add, Matrix.add_mul]
      _ = (2 : ℂ) • (1 - M_dir θ) +
            (ThirdsOnLinks.Mz - (M_dir θ * ThirdsOnLinks.Mz + ThirdsOnLinks.Mz * M_dir θ) +
              M_dir θ * ThirdsOnLinks.Mz * M_dir θ) := by
            congr 1
            · simp only [Matrix.mul_one, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub, hsq]
              ext i j; simp; ring
            · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
              abel
      _ = (2 : ℂ) • (1 - M_dir θ) +
            (ThirdsOnLinks.Mz - ((2 * Real.cos θ : ℝ) : ℂ) • 1 +
              (((2 * Real.cos θ : ℝ) : ℂ) • M_dir θ - ThirdsOnLinks.Mz)) := by
            rw [hac, hMzM]
      _ = ((2 * (1 - Real.cos θ) : ℝ) : ℂ) • (1 - M_dir θ) := by
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
              smul_eq_mul]
            push_cast; ring
  unfold Pm projMinus projPlus
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h1, smul_smul]
  have hhalf : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hhalf]
  congr 1; push_cast; ring

/-- `z → x → z` algebraic projector identity: `P_+(z) P_+(x) P_+(z) = (1/2) P_+(z)`. -/
theorem Pz_Px_Pz :
    projPlus ThirdsOnLinks.Mz * projPlus ThirdsOnLinks.Mx * projPlus ThirdsOnLinks.Mz =
      (1 / 2 : ℂ) • projPlus ThirdsOnLinks.Mz := by
  have h := Pz_Pp_Pz (Real.pi / 2)
  rw [Pp_pi_div_two] at h
  rw [h]
  congr 1
  have hcos : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four]
    ring_nf
    norm_num
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, hcos]
  norm_num

/-- `x → z → x` algebraic projector identity: `P_+(x) P_+(z) P_+(x) = (1/2) P_+(x)`. -/
theorem Px_Pz_Px :
    projPlus ThirdsOnLinks.Mx * projPlus ThirdsOnLinks.Mz * projPlus ThirdsOnLinks.Mx =
      (1 / 2 : ℂ) • projPlus ThirdsOnLinks.Mx := by
  have h := Pp_Pz_Pp (Real.pi / 2)
  rw [Pp_pi_div_two] at h
  rw [h]
  congr 1
  have hcos : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four]
    ring_nf
    norm_num
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, hcos]
  norm_num

/-- Sequential `z → x → z` projector chain gives `(1/4) P_+(z)`. -/
theorem Pz_Px_Pz_Px_Pz :
    projPlus ThirdsOnLinks.Mz * projPlus ThirdsOnLinks.Mx * projPlus ThirdsOnLinks.Mz *
        projPlus ThirdsOnLinks.Mx * projPlus ThirdsOnLinks.Mz =
      (1 / 4 : ℂ) • projPlus ThirdsOnLinks.Mz := by
  calc projPlus ThirdsOnLinks.Mz * projPlus ThirdsOnLinks.Mx * projPlus ThirdsOnLinks.Mz *
          projPlus ThirdsOnLinks.Mx * projPlus ThirdsOnLinks.Mz
      = (projPlus ThirdsOnLinks.Mz * projPlus ThirdsOnLinks.Mx * projPlus ThirdsOnLinks.Mz) *
          projPlus ThirdsOnLinks.Mx * projPlus ThirdsOnLinks.Mz := by
          simp only [Matrix.mul_assoc]
    _ = ((1 / 2 : ℂ) • projPlus ThirdsOnLinks.Mz) * projPlus ThirdsOnLinks.Mx *
          projPlus ThirdsOnLinks.Mz := by rw [Pz_Px_Pz]
    _ = (1 / 2 : ℂ) • (projPlus ThirdsOnLinks.Mz * projPlus ThirdsOnLinks.Mx *
          projPlus ThirdsOnLinks.Mz) := by
          simp only [Matrix.smul_mul]
    _ = (1 / 2 : ℂ) • ((1 / 2 : ℂ) • projPlus ThirdsOnLinks.Mz) := by rw [Pz_Px_Pz]
    _ = (1 / 4 : ℂ) • projPlus ThirdsOnLinks.Mz := by rw [smul_smul]; norm_num

/-! ### 4. Born reading for sequential Stern-Gerlach probabilities -/

/-- Standard complex inner product on `Fin 4 → ℂ`, conjugate-linear in the first argument. -/
def innerC (u v : Fin 4 → ℂ) : ℂ := ∑ i : Fin 4, star (u i) * v i

theorem innerC_mulVec_left (A : ThirdsOnLinks.C4) (u v : Fin 4 → ℂ) :
    innerC (A *ᵥ u) v = innerC u (Aᴴ *ᵥ v) := by
  simp only [innerC, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem innerC_smul_left (c : ℂ) (u v : Fin 4 → ℂ) :
    innerC (c • u) v = star c * innerC u v := by
  simp only [innerC, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem innerC_smul_right (c : ℂ) (u v : Fin 4 → ℂ) :
    innerC u (c • v) = c * innerC u v := by
  simp only [innerC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Explicit normalized `+z` eigenstate `(1/√2, 0, 0, i/√2)` of `ThirdsOnLinks.Mz`. -/
def psiZPlus : Fin 4 → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • ![1, 0, 0, Complex.I]

theorem psiZPlus_norm : innerC psiZPlus psiZPlus = 1 := by
  simp only [innerC, psiZPlus, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.star_def,
    map_mul, Complex.conj_I, map_one, map_zero, mul_zero, add_zero]
  have hconj : (starRingEnd ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [hconj]
  have hrt : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  push_cast
  field_simp
  rw [Complex.I_sq, sq, hrt]
  norm_num

theorem psiZPlus_eigen : projPlus ThirdsOnLinks.Mz *ᵥ psiZPlus = psiZPlus := by
  have hMz : ThirdsOnLinks.Mz *ᵥ psiZPlus = psiZPlus := by
    ext i
    fin_cases i <;>
      simp [ThirdsOnLinks.Mz, psiZPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · calc -(Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I))
          = -(Complex.I * Complex.I * (Real.sqrt 2 : ℂ)⁻¹) := by ring
        _ = (Real.sqrt 2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]; ring
    · ring
  unfold projPlus
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hMz]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem born_z_to_n (ψ : Fin 4 → ℂ) (θ : ℝ)
    (hnorm : innerC ψ ψ = 1) (hz : projPlus ThirdsOnLinks.Mz *ᵥ ψ = ψ) :
    innerC ψ (Pp θ *ᵥ ψ) = ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
  have hPzh := projPlus_herm M_herm.2.2
  calc innerC ψ (Pp θ *ᵥ ψ)
      = innerC (projPlus ThirdsOnLinks.Mz *ᵥ ψ) (Pp θ *ᵥ (projPlus ThirdsOnLinks.Mz *ᵥ ψ)) := by
          rw [hz]
    _ = innerC ψ ((projPlus ThirdsOnLinks.Mz * Pp θ * projPlus ThirdsOnLinks.Mz) *ᵥ ψ) := by
          rw [innerC_mulVec_left, hPzh, Matrix.mul_assoc, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = innerC ψ ((((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) • projPlus ThirdsOnLinks.Mz) *ᵥ ψ) := by
          rw [Pz_Pp_Pz]
    _ = ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) * innerC ψ (projPlus ThirdsOnLinks.Mz *ᵥ ψ) := by
          rw [Matrix.smul_mulVec, innerC_smul_right]
    _ = ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by rw [hz, hnorm, mul_one]

theorem born_z_to_neg_z (ψ : Fin 4 → ℂ) (hz : projPlus ThirdsOnLinks.Mz *ᵥ ψ = ψ) :
    innerC ψ (projMinus ThirdsOnLinks.Mz *ᵥ ψ) = 0 := by
  have hPzh := projPlus_herm M_herm.2.2
  calc innerC ψ (projMinus ThirdsOnLinks.Mz *ᵥ ψ)
      = innerC (projPlus ThirdsOnLinks.Mz *ᵥ ψ) (projMinus ThirdsOnLinks.Mz *ᵥ ψ) := by rw [hz]
    _ = innerC ψ ((projPlus ThirdsOnLinks.Mz * projMinus ThirdsOnLinks.Mz) *ᵥ ψ) := by
          rw [innerC_mulVec_left, hPzh, Matrix.mulVec_mulVec]
    _ = 0 := by
          rw [projPlus_projMinus ThirdsOnLinks.M_sq.2.2, Matrix.zero_mulVec]
          simp [innerC]

theorem born_z_to_x (ψ : Fin 4 → ℂ)
    (hnorm : innerC ψ ψ = 1) (hz : projPlus ThirdsOnLinks.Mz *ᵥ ψ = ψ) :
    innerC ψ (projPlus ThirdsOnLinks.Mx *ᵥ ψ) = (1 / 2 : ℂ) := by
  have h := born_z_to_n ψ (Real.pi / 2) hnorm hz
  rw [Pp_pi_div_two] at h
  rw [h]
  have hcos : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four]; ring_nf; norm_num
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, hcos]
  norm_num

theorem post_x_norm (ψ : Fin 4 → ℂ)
    (hnorm : innerC ψ ψ = 1) (hz : projPlus ThirdsOnLinks.Mz *ᵥ ψ = ψ) :
    let ψ₁ := ((Real.sqrt 2 : ℝ) : ℂ) • (projPlus ThirdsOnLinks.Mx *ᵥ ψ)
    innerC ψ₁ ψ₁ = 1 ∧ projPlus ThirdsOnLinks.Mx *ᵥ ψ₁ = ψ₁ := by
  intro ψ₁
  have hPxh := projPlus_herm M_herm.1
  have hPxi := projPlus_idem ThirdsOnLinks.M_sq.1
  have hinner : innerC (projPlus ThirdsOnLinks.Mx *ᵥ ψ)
      (projPlus ThirdsOnLinks.Mx *ᵥ ψ) = (1 / 2 : ℂ) := by
    rw [innerC_mulVec_left, hPxh, Matrix.mulVec_mulVec, hPxi]
    exact born_z_to_x ψ hnorm hz
  refine ⟨?_, ?_⟩
  · simp only [ψ₁, innerC_smul_left, innerC_smul_right, hinner, Complex.star_def,
      Complex.conj_ofReal]
    have hrt : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    calc (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (1 / 2 : ℂ))
        = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * (1 / 2 : ℂ) := by ring
      _ = 1 := by rw [hrt]; norm_num
  · simp only [ψ₁, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPxi]

theorem born_x_to_z (ψ₁ : Fin 4 → ℂ) (hnorm : innerC ψ₁ ψ₁ = 1)
    (hx : projPlus ThirdsOnLinks.Mx *ᵥ ψ₁ = ψ₁) :
    innerC ψ₁ (projPlus ThirdsOnLinks.Mz *ᵥ ψ₁) = (1 / 2 : ℂ) := by
  have hPxh := projPlus_herm M_herm.1
  calc innerC ψ₁ (projPlus ThirdsOnLinks.Mz *ᵥ ψ₁)
      = innerC (projPlus ThirdsOnLinks.Mx *ᵥ ψ₁)
          (projPlus ThirdsOnLinks.Mz *ᵥ (projPlus ThirdsOnLinks.Mx *ᵥ ψ₁)) := by rw [hx]
    _ = innerC ψ₁ ((projPlus ThirdsOnLinks.Mx * projPlus ThirdsOnLinks.Mz *
          projPlus ThirdsOnLinks.Mx) *ᵥ ψ₁) := by
          rw [innerC_mulVec_left, hPxh, Matrix.mul_assoc, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = innerC ψ₁ (((1 / 2 : ℂ) • projPlus ThirdsOnLinks.Mx) *ᵥ ψ₁) := by rw [Px_Pz_Px]
    _ = (1 / 2 : ℂ) := by
          rw [Matrix.smul_mulVec, innerC_smul_right, hx, hnorm, mul_one]

/-! ### 5. Collecting theorem -/

/-- **Collecting theorem (`spin_half_double_cover`, CRY-171):**
On the tower's 4×4 quaternion link units `CombinedTick.Lx, Ly, Lz` (`CombinedTick.Fx`) and
complexified observables `ThirdsOnLinks.Mx, My, Mz` (`ThirdsOnLinks`):
1. `ThirdsOnLinks.Mx, My, Mz` pairwise anticommute and square to `1`.
2. `CombinedTick.Fx (cos α) (sin α)` composes by adding angles, equals `-1 ≠ 1` at `α = π` and
   `+1` at `α = 2π`, and conjugates `CombinedTick.Ly, Lz` by double the angle `2α`.
3. The Stern-Gerlach projectors `Pp θ = (1/2)(1 + sin θ Mx + cos θ Mz)` built from
   `ThirdsOnLinks.Mx, Mz` obey `Pp θ * projPlus Mz * Pp θ = cos²(θ/2) • Pp θ` and the `z → x → z`
   projector chain `(1/4) • projPlus Mz` (with no assumptions).
4. Under the explicit Born reading `hBorn` (and with non-empty normalized `+z` eigenstates),
   a `+z` beam passes `n(θ)` with probability `cos²(θ/2)`, fails `-z` with probability `0`, and
   passes `z → x → z` with probability `(1/2) * (1/2) = 1/4`. -/
theorem spin_half_double_cover
    (passProb : (Fin 4 → ℂ) → ThirdsOnLinks.C4 → ℝ)
    (hBorn : ∀ (ψ : Fin 4 → ℂ) (P : ThirdsOnLinks.C4),
      Pᴴ = P → P * P = P → innerC ψ ψ = 1 → passProb ψ P = (innerC ψ (P *ᵥ ψ)).re) :
    (ThirdsOnLinks.Mx * ThirdsOnLinks.Mx = 1 ∧
      ThirdsOnLinks.My * ThirdsOnLinks.My = 1 ∧
      ThirdsOnLinks.Mz * ThirdsOnLinks.Mz = 1 ∧
      ThirdsOnLinks.Mx * ThirdsOnLinks.My + ThirdsOnLinks.My * ThirdsOnLinks.Mx = 0 ∧
      ThirdsOnLinks.Mx * ThirdsOnLinks.Mz + ThirdsOnLinks.Mz * ThirdsOnLinks.Mx = 0 ∧
      ThirdsOnLinks.My * ThirdsOnLinks.Mz + ThirdsOnLinks.Mz * ThirdsOnLinks.My = 0) ∧
    (∀ α β : ℝ,
      CombinedTick.Fx (Real.cos (α + β)) (Real.sin (α + β)) =
        CombinedTick.Fx (Real.cos α) (Real.sin α) *
        CombinedTick.Fx (Real.cos β) (Real.sin β)) ∧
    (CombinedTick.Fx (Real.cos Real.pi) (Real.sin Real.pi) = -1 ∧
      (-1 : CombinedTick.M4) ≠ 1 ∧
      CombinedTick.Fx (Real.cos (2 * Real.pi)) (Real.sin (2 * Real.pi)) = 1) ∧
    (∀ α : ℝ,
      CombinedTick.Fx (Real.cos α) (Real.sin α) * CombinedTick.Ly *
          (CombinedTick.Fx (Real.cos α) (Real.sin α))ᵀ =
        Real.cos (2 * α) • CombinedTick.Ly - Real.sin (2 * α) • CombinedTick.Lz ∧
      CombinedTick.Fx (Real.cos α) (Real.sin α) * CombinedTick.Lz *
          (CombinedTick.Fx (Real.cos α) (Real.sin α))ᵀ =
        Real.sin (2 * α) • CombinedTick.Ly + Real.cos (2 * α) • CombinedTick.Lz) ∧
    (∀ θ : ℝ,
      Pp θ * projPlus ThirdsOnLinks.Mz * Pp θ = ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) • Pp θ ∧
      projPlus ThirdsOnLinks.Mz * Pp θ * projPlus ThirdsOnLinks.Mz =
        ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) • projPlus ThirdsOnLinks.Mz) ∧
    (projPlus ThirdsOnLinks.Mz * projPlus ThirdsOnLinks.Mx * projPlus ThirdsOnLinks.Mz *
        projPlus ThirdsOnLinks.Mx * projPlus ThirdsOnLinks.Mz =
      (1 / 4 : ℂ) • projPlus ThirdsOnLinks.Mz) ∧
    (∃ ψ₀ : Fin 4 → ℂ, innerC ψ₀ ψ₀ = 1 ∧ projPlus ThirdsOnLinks.Mz *ᵥ ψ₀ = ψ₀) ∧
    (∀ ψ : Fin 4 → ℂ, innerC ψ ψ = 1 → projPlus ThirdsOnLinks.Mz *ᵥ ψ = ψ →
      (∀ θ : ℝ, passProb ψ (Pp θ) = Real.cos (θ / 2) ^ 2) ∧
      passProb ψ (projMinus ThirdsOnLinks.Mz) = 0 ∧
      let ψ₁ := ((Real.sqrt 2 : ℝ) : ℂ) • (projPlus ThirdsOnLinks.Mx *ᵥ ψ)
      innerC ψ₁ ψ₁ = 1 ∧ projPlus ThirdsOnLinks.Mx *ᵥ ψ₁ = ψ₁ ∧
      passProb ψ (projPlus ThirdsOnLinks.Mx) = 1 / 2 ∧
      passProb ψ₁ (projPlus ThirdsOnLinks.Mz) = 1 / 2 ∧
      passProb ψ (projPlus ThirdsOnLinks.Mx) * passProb ψ₁ (projPlus ThirdsOnLinks.Mz) = 1 / 4) := by
  refine ⟨⟨ThirdsOnLinks.M_sq.1, ThirdsOnLinks.M_sq.2.1, ThirdsOnLinks.M_sq.2.2,
      M_anti.1, M_anti.2.1, M_anti.2.2⟩,
    Fx_add, ⟨Fx_pi, neg_one_ne_one_M4, Fx_two_pi⟩,
    fun α => ⟨Fx_conj_Ly α, Fx_conj_Lz α⟩,
    fun θ => ⟨Pp_Pz_Pp θ, Pz_Pp_Pz θ⟩,
    Pz_Px_Pz_Px_Pz,
    ⟨psiZPlus, psiZPlus_norm, psiZPlus_eigen⟩, ?_⟩
  intro ψ hnorm hz
  have h1 := post_x_norm ψ hnorm hz
  have hp_x : passProb ψ (projPlus ThirdsOnLinks.Mx) = 1 / 2 := by
    rw [hBorn ψ (projPlus ThirdsOnLinks.Mx) (projPlus_herm M_herm.1)
        (projPlus_idem ThirdsOnLinks.M_sq.1) hnorm,
      born_z_to_x ψ hnorm hz]
    norm_num
  have hp_xz : passProb (((Real.sqrt 2 : ℝ) : ℂ) • (projPlus ThirdsOnLinks.Mx *ᵥ ψ))
      (projPlus ThirdsOnLinks.Mz) = 1 / 2 := by
    rw [hBorn _ (projPlus ThirdsOnLinks.Mz) (projPlus_herm M_herm.2.2)
        (projPlus_idem ThirdsOnLinks.M_sq.2.2) h1.1,
      born_x_to_z _ h1.1 h1.2]
    norm_num
  refine ⟨fun θ => ?_, ?_, h1.1, h1.2, hp_x, hp_xz, ?_⟩
  · rw [hBorn ψ (Pp θ) (projPlus_herm (M_dir_herm θ)) (projPlus_idem (M_dir_sq θ)) hnorm,
      born_z_to_n ψ θ hnorm hz, Complex.ofReal_re]
  · rw [hBorn ψ (projMinus ThirdsOnLinks.Mz) (projMinus_herm M_herm.2.2)
        (projMinus_idem ThirdsOnLinks.M_sq.2.2) hnorm,
      born_z_to_neg_z ψ hz, Complex.zero_re]
  · rw [hp_x, hp_xz]
    norm_num

end

end Physics.SpaceTime.SpinHalfDoubleCoverOnTheLinks

#print axioms Physics.SpaceTime.SpinHalfDoubleCoverOnTheLinks.spin_half_double_cover
