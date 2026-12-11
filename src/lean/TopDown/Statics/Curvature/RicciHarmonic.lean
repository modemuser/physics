import Mathlib

/-!
# The Ricci tensor of the counts' metric for a general harmonic potential (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-056, STA-057
**Shows:**
- Formalises top-down statements including met_mul_inv, D_two, D_four, christ_static, Nc_ne, Bc_ne.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Curvature.RicciHarmonic

open Finset

noncomputable section

variable {A : Type*} [Field A] [CharZero A]

/-- Christoffel symbols `Γ^a_bc = ½ g^{ad}(∂_c g_db + ∂_b g_dc − ∂_d g_bc)`. -/
def christ (D : Fin 4 → Derivation ℚ A A) (g gi : Fin 4 → Fin 4 → A) (a b c : Fin 4) : A :=
  (1 / 2) * ∑ d, gi a d * (D c (g d b) + D b (g d c) - D d (g b c))

/-- Ricci tensor `R_bc = ∂_a Γ^a_bc − ∂_c Γ^a_ba + Γ^a_ad Γ^d_bc − Γ^a_cd Γ^d_ba`. -/
def ricci (D : Fin 4 → Derivation ℚ A A) (g gi : Fin 4 → Fin 4 → A) (b c : Fin 4) : A :=
  ∑ a, (D a (christ D g gi a b c) - D c (christ D g gi a b a)) +
    ∑ a, ∑ d, (christ D g gi a a d * christ D g gi d b c -
      christ D g gi a c d * christ D g gi d b a)

/-- Static diagonal metric `diag(−N², B, B, B)`. -/
def met (N B : A) : Fin 4 → Fin 4 → A :=
  fun a b => if a = b then (if a = 0 then -N ^ 2 else B) else 0

/-- Its inverse `diag(−N⁻², B⁻¹, B⁻¹, B⁻¹)`. -/
def metInv (N B : A) : Fin 4 → Fin 4 → A :=
  fun a b => if a = b then (if a = 0 then -(N ^ 2)⁻¹ else B⁻¹) else 0

omit [CharZero A] in
theorem met_mul_inv {N B : A} (hN : N ≠ 0) (hB : B ≠ 0) (a c : Fin 4) :
    ∑ b, met N B a b * metInv N B b c = if a = c then 1 else 0 := by
  unfold met metInv
  by_cases hac : a = c
  · subst hac
    by_cases ha : a = 0 <;> simp [ha, hN, hB]
  · simp [hac]

variable (D : Fin 4 → Derivation ℚ A A)

lemma D_two (a : Fin 4) : D a (2 : A) = 0 := by
  have := (D a).map_natCast 2
  simpa using this

lemma D_four (a : Fin 4) : D a (4 : A) = 0 := by
  have := (D a).map_natCast 4
  simpa using this

/-- The table of Christoffel symbols of `diag(−N², B, B, B)` for static `N`, `B`. -/
def Gam (N B : A) (a b c : Fin 4) : A :=
  if a = 0 then
    (if b = 0 ∧ c ≠ 0 then D c N * N⁻¹ else if c = 0 ∧ b ≠ 0 then D b N * N⁻¹ else 0)
  else if b = 0 ∧ c = 0 then N * D a N * B⁻¹
  else if b = 0 ∨ c = 0 then 0
  else (if a = b then D c B * (2 * B)⁻¹ else 0) + (if a = c then D b B * (2 * B)⁻¹ else 0) -
    (if b = c then D a B * (2 * B)⁻¹ else 0)

/-- **Christoffel symbols of a static metric** `diag(−N², B, B, B)`. -/
theorem christ_static {N B : A} (hN : N ≠ 0) (hB : B ≠ 0) (hN0 : D 0 N = 0) (hB0 : D 0 B = 0)
    (a b c : Fin 4) : christ D (met N B) (metInv N B) a b c = Gam D N B a b c := by
  unfold christ
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [met, metInv, Gam, Derivation.leibniz_pow, hN0, hB0] <;>
    field_simp

/-! ## The counts' metric -/

/-- Clock factor `N = T/H`. -/
def Nc (P : A) : A := (1 - P) * (1 + P)⁻¹
/-- Ruler factor `B = H⁴`. -/
def Bc (P : A) : A := (1 + P) ^ 4

/-- The counts' metric for half-potential `P = U/2`. -/
def gC (P : A) : Fin 4 → Fin 4 → A := met (Nc P) (Bc P)
/-- Its inverse. -/
def gCi (P : A) : Fin 4 → Fin 4 → A := metInv (Nc P) (Bc P)

/-- The flat Laplacian `ΔP = D₁D₁P + D₂D₂P + D₃D₃P`. -/
def lap (P : A) : A := D 1 (D 1 P) + D 2 (D 2 P) + D 3 (D 3 P)

/-- `|∇P|²`. -/
def grad2 (P : A) : A := D 1 P ^ 2 + D 2 P ^ 2 + D 3 P ^ 2

variable {D} {P : A}

omit [CharZero A] in
lemma Nc_ne (hH : 1 + P ≠ 0) (hT : 1 - P ≠ 0) : Nc P ≠ 0 :=
  mul_ne_zero hT (inv_ne_zero hH)

omit [CharZero A] in
lemma Bc_ne (hH : 1 + P ≠ 0) : Bc P ≠ 0 := pow_ne_zero 4 hH

lemma D0_Nc (h0 : D 0 P = 0) : D 0 (Nc P) = 0 := by
  simp [Nc, Derivation.leibniz, Derivation.leibniz_inv, h0]

lemma D0_Bc (h0 : D 0 P = 0) : D 0 (Bc P) = 0 := by
  simp [Bc, Derivation.leibniz_pow, h0]

/-- The Christoffel symbols of the counts' metric, as a function. -/
lemma christ_counts (hH : 1 + P ≠ 0) (hT : 1 - P ≠ 0) (h0 : D 0 P = 0) :
    christ D (gC P) (gCi P) = Gam D (Nc P) (Bc P) := by
  funext a b c
  exact christ_static D (Nc_ne hH hT) (Bc_ne hH) (D0_Nc h0) (D0_Bc h0) a b c

/-- **`R₀₀ = −(2T/H⁷)·ΔP`.** -/
theorem ricci_00 (hH : 1 + P ≠ 0) (hT : 1 - P ≠ 0) (h0 : D 0 P = 0) :
    ricci D (gC P) (gCi P) 0 0 = -(2 * (1 - P) / (1 + P) ^ 7) * lap D P := by
  unfold ricci
  rw [christ_counts hH hT h0]
  simp [Fin.sum_univ_four, Gam, Nc, Bc, lap, Derivation.leibniz, Derivation.leibniz_pow,
    Derivation.leibniz_inv]
  field_simp
  ring

/-- **`R₀₀ = 0` for a harmonic potential.** -/
theorem ricci_00_harmonic (hH : 1 + P ≠ 0) (hT : 1 - P ≠ 0) (h0 : D 0 P = 0)
    (hharm : lap D P = 0) :
    ricci D (gC P) (gCi P) 0 0 = 0 := by
  rw [ricci_00 hH hT h0, hharm, mul_zero]

/-- **`R₀ᵢ = 0`.** -/
theorem ricci_0i (hH : 1 + P ≠ 0) (hT : 1 - P ≠ 0) (h0 : D 0 P = 0)
    (hc : ∀ a b x, D a (D b x) = D b (D a x)) (c : Fin 4) (hc0 : c ≠ 0) :
    ricci D (gC P) (gCi P) 0 c = 0 ∧ ricci D (gC P) (gCi P) c 0 = 0 := by
  have h0' : ∀ a, D 0 (D a P) = 0 := fun a => by rw [hc 0 a, h0, map_zero]
  unfold ricci
  rw [christ_counts hH hT h0]
  fin_cases c <;> first
    | (simp at hc0; done)
    | (constructor <;>
        simp [Fin.sum_univ_four, Gam, Nc, Bc, Derivation.leibniz, Derivation.leibniz_pow,
          Derivation.leibniz_inv, D_two, D_four, h0, h0'])

set_option maxHeartbeats 1600000 in
/-- **`R_ij` for any potential**, spatial `i, j`:
`R_ij = 2(P·DᵢDⱼP − 3pᵢpⱼ + δᵢⱼ|∇P|²)/(H·T) − δᵢⱼ·(2/H)·ΔP`. -/
theorem ricci_ij (hH : 1 + P ≠ 0) (hT : 1 - P ≠ 0) (h0 : D 0 P = 0)
    (hc : ∀ a b x, D a (D b x) = D b (D a x)) (b c : Fin 4) (hb : b ≠ 0) (hc0 : c ≠ 0) :
    ricci D (gC P) (gCi P) b c =
      2 * (P * D b (D c P) - 3 * D b P * D c P + (if b = c then grad2 D P else 0)) /
          ((1 + P) * (1 - P)) -
        (if b = c then 2 / (1 + P) * lap D P else 0) := by
  have h21 : D 2 (D 1 P) = D 1 (D 2 P) := hc 2 1 P
  have h31 : D 3 (D 1 P) = D 1 (D 3 P) := hc 3 1 P
  have h32 : D 3 (D 2 P) = D 2 (D 3 P) := hc 3 2 P
  unfold ricci
  rw [christ_counts hH hT h0]
  fin_cases b <;> fin_cases c <;> first
    | (simp at hb; done)
    | (simp at hc0; done)
    | (simp [Fin.sum_univ_four, Gam, Nc, Bc, lap, grad2, Derivation.leibniz,
          Derivation.leibniz_pow, Derivation.leibniz_inv, D_two, D_four, h21, h31, h32]
       field_simp
       ring)

/-- **`R_ij` for a harmonic potential**, spatial `i, j`:
`R_ij = 2(P·DᵢDⱼP − 3pᵢpⱼ + δᵢⱼ|∇P|²)/(H·T)`. -/
theorem ricci_ij_harmonic (hH : 1 + P ≠ 0) (hT : 1 - P ≠ 0) (h0 : D 0 P = 0)
    (hc : ∀ a b x, D a (D b x) = D b (D a x)) (hharm : lap D P = 0) (b c : Fin 4) (hb : b ≠ 0)
    (hc0 : c ≠ 0) :
    ricci D (gC P) (gCi P) b c =
      2 * (P * D b (D c P) - 3 * D b P * D c P + (if b = c then grad2 D P else 0)) /
          ((1 + P) * (1 - P)) := by
  rw [ricci_ij hH hT h0 hc b c hb hc0, hharm]
  simp

/-- **The formula in terms of the potential `U = 2P`**: for a static harmonic `U` with
`H = 1 + U/2 ≠ 0`, `T = 1 − U/2 ≠ 0`, and spatial `i, j`,
`R_ij = (U·DᵢDⱼU − 3·DᵢU·DⱼU + δᵢⱼ|∇U|²)/(2·H·T)`. -/
theorem ricci_ij_U {U : A} (hH : 1 + U / 2 ≠ 0) (hT : 1 - U / 2 ≠ 0) (h0 : D 0 U = 0)
    (hc : ∀ a b x, D a (D b x) = D b (D a x)) (hharm : lap D U = 0) (b c : Fin 4) (hb : b ≠ 0)
    (hc0 : c ≠ 0) :
    ricci D (gC (U / 2)) (gCi (U / 2)) b c =
      (U * D b (D c U) - 3 * D b U * D c U + (if b = c then grad2 D U else 0)) /
        (2 * ((1 + U / 2) * (1 - U / 2))) := by
  have hP : ∀ a, D a (U / 2) = D a U / 2 := fun a => by
    rw [Derivation.leibniz_div_const _ _ _ (D_two D a)]; simp [div_eq_inv_mul]
  have hPP : ∀ a a', D a (D a' (U / 2)) = D a (D a' U) / 2 := fun a a' => by
    rw [hP, Derivation.leibniz_div_const _ _ _ (D_two D a)]; simp [div_eq_inv_mul]
  have h0' : D 0 (U / 2) = 0 := by rw [hP, h0, zero_div]
  have hharm' : lap D (U / 2) = 0 := by
    unfold lap at hharm ⊢
    rw [hPP, hPP, hPP, ← add_div, ← add_div, hharm, zero_div]
  rw [ricci_ij_harmonic hH hT h0' hc hharm' b c hb hc0]
  have hg : grad2 D (U / 2) = grad2 D U / 4 := by
    unfold grad2; rw [hP, hP, hP]; ring
  rw [hPP, hP, hP, hg]
  have h1 : (1 + U / 2) * (1 - U / 2) ≠ 0 := mul_ne_zero hH hT
  by_cases hbc : b = c
  · simp only [hbc, ite_true]; field_simp; ring
  · simp only [hbc, ite_false]; field_simp; ring

end

end TopDown.Statics.Curvature.RicciHarmonic
