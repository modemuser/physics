import TopDown.Einstein.LinearisedEinstein

/-!
# A slowly turning body, at first order (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-079
**Shows:**
- Formalises top-down statements including Dx00, Dx11, Dx22, Dx01, Dx02, Dx10.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.FrameDragging

open TopDown.Einstein.LinearisedEinstein

variable {A : Type*} [CommRing A]

/-- Coordinates and one over the distance. -/
structure Space (A : Type*) [CommRing A] where
  D : Fin 3 → Derivation ℤ A A
  comm : ∀ a b f, D a (D b f) = D b (D a f)
  x : Fin 3 → A
  s : A
  Dx : ∀ i j, D i (x j) = if i = j then 1 else 0
  Ds : ∀ i, D i s = -(x i * s ^ 3)
  rs : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * s ^ 2 = 1

namespace Space

variable (P : Space A)

/-- The Laplacian. -/
def lap (f : A) : A := P.D 0 (P.D 0 f) + P.D 1 (P.D 1 f) + P.D 2 (P.D 2 f)

theorem Dx00 : P.D 0 (P.x 0) = 1 := by rw [P.Dx]; simp
theorem Dx11 : P.D 1 (P.x 1) = 1 := by rw [P.Dx]; simp
theorem Dx22 : P.D 2 (P.x 2) = 1 := by rw [P.Dx]; simp
theorem Dx01 : P.D 0 (P.x 1) = 0 := by rw [P.Dx]; simp
theorem Dx02 : P.D 0 (P.x 2) = 0 := by rw [P.Dx]; simp
theorem Dx10 : P.D 1 (P.x 0) = 0 := by rw [P.Dx]; simp
theorem Dx12 : P.D 1 (P.x 2) = 0 := by rw [P.Dx]; simp
theorem Dx20 : P.D 2 (P.x 0) = 0 := by rw [P.Dx]; simp
theorem Dx21 : P.D 2 (P.x 1) = 0 := by rw [P.Dx]; simp

/-- **`1/r` is harmonic.** -/
theorem lap_s : P.lap P.s = 0 := by
  unfold lap
  simp only [P.Ds, map_neg, map_nsmul, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    P.Dx00, P.Dx11, P.Dx22]
  have h := P.rs
  simp only [nsmul_eq_mul]
  push_cast
  linear_combination (3 * P.s ^ 3) * h

/-- The flow of a turning body: `F_i = M_ij·x_j·s³`. -/
def flow (M : Fin 3 → Fin 3 → ℤ) (i : Fin 3) : A :=
  M i 0 • (P.x 0 * P.s ^ 3) + M i 1 • (P.x 1 * P.s ^ 3) + M i 2 • (P.x 2 * P.s ^ 3)

/-- **The flow of a turning body has no divergence.** -/
theorem flow_div (M : Fin 3 → Fin 3 → ℤ) (hM : ∀ i j, M i j = -M j i) :
    P.D 0 (P.flow M 0) + P.D 1 (P.flow M 1) + P.D 2 (P.flow M 2) = 0 := by
  have h00 : M 0 0 = 0 := by have := hM 0 0; omega
  have h11 : M 1 1 = 0 := by have := hM 1 1; omega
  have h22 : M 2 2 = 0 := by have := hM 2 2; omega
  unfold flow
  simp only [map_add, map_zsmul, map_nsmul, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, P.Ds, P.Dx00, P.Dx11, P.Dx22, P.Dx01, P.Dx02, P.Dx10, P.Dx12, P.Dx20, P.Dx21]
  rw [h00, h11, h22, hM 1 0, hM 2 0, hM 2 1]
  simp only [nsmul_eq_mul, zsmul_eq_mul]
  push_cast
  ring

/-- **Each part of the flow is harmonic.** -/
theorem flow_harmonic (M : Fin 3 → Fin 3 → ℤ) (i : Fin 3) : P.lap (P.flow M i) = 0 := by
  unfold lap flow
  simp only [map_add, map_zsmul, map_nsmul, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, P.Ds, P.Dx00, P.Dx11, P.Dx22, P.Dx01, P.Dx02, P.Dx10, P.Dx12, P.Dx20, P.Dx21,
    map_zero, Derivation.map_one_eq_zero]
  have h := P.rs
  simp only [nsmul_eq_mul, zsmul_eq_mul]
  push_cast
  linear_combination (15 * P.s ^ 5 * ((M i 0 : A) * P.x 0 + (M i 1 : A) * P.x 1
    + (M i 2 : A) * P.x 2)) * h

/-- The four derivations of a field that does not change in time. -/
def D4 : Fin 4 → Derivation ℤ A A := ![0, P.D 0, P.D 1, P.D 2]

/-- The potentials of a mass `m` and an angular momentum `M` outside a body that turns steadily:
`Ψ₀₀ = m/r`, `Ψ₀ᵢ = −Fᵢ`, no stress. -/
def pot (m : ℤ) (M : Fin 3 → Fin 3 → ℤ) : Fin 4 → Fin 4 → A :=
  ![![m • P.s, -P.flow M 0, -P.flow M 1, -P.flow M 2],
    ![-P.flow M 0, 0, 0, 0],
    ![-P.flow M 1, 0, 0, 0],
    ![-P.flow M 2, 0, 0, 0]]

theorem box_static (f : A) : box P.D4 f = P.lap f := by
  unfold box S4 lap D4
  simp

theorem lap_neg (f : A) : P.lap (-f) = -P.lap f := by
  unfold lap; simp only [map_neg]; ring

theorem lap_zsmul (m : ℤ) (f : A) : P.lap (m • f) = m • P.lap f := by
  unfold lap; simp only [map_zsmul, smul_add]

theorem lap_zero : P.lap (0 : A) = 0 := by
  unfold lap; simp

theorem lap_int_mul (m : ℤ) (f : A) : P.lap ((m : A) * f) = (m : A) * P.lap f := by
  rw [← zsmul_eq_mul, lap_zsmul, zsmul_eq_mul]

/-- **Outside a slowly turning body Einstein's equations hold at first order.** The linearised
Ricci tensor of `h = 4Ψ − 2ηΨ`, with the potentials of a mass and an angular momentum, is zero. -/
theorem turning_exterior (m : ℤ) (M : Fin 3 → Fin 3 → ℤ) (hM : ∀ i j, M i j = -M j i)
    (a b : Fin 4) :
    ricci2 P.D4 (hOf (P.pot m M)) a b + ricci2 P.D4 (hOf (P.pot m M)) a b = 0 := by
  have hD : ∀ a b f, P.D4 a (P.D4 b f) = P.D4 b (P.D4 a f) := by
    intro a b f
    fin_cases a <;> fin_cases b <;> simp [D4, P.comm]
  have hbox : ∀ a b, box P.D4 (P.pot m M a b) = -((0 : A) * (fun _ _ => (0 : A)) a b) := by
    intro a b
    rw [box_static]
    fin_cases a <;> fin_cases b <;>
      simp [pot, lap_neg, lap_zsmul, lap_int_mul, lap_zero, P.lap_s, P.flow_harmonic]
  have hg : ∀ n, S4 (fun l => P.D4 l (P.pot m M l n)) = 0 := by
    intro n
    have hdiv := P.flow_div M hM
    unfold S4
    fin_cases n <;> simp [pot, D4]
    linear_combination -hdiv
  have h := einstein_first_order P.D4 hD (P.pot m M) (fun _ _ => 0) 0 hbox hg a b
  rw [h]
  simp

/-- **The dragging rate.** For a body turning about the third axis, the flow is
`(J/2)·s³·(−x₁, x₀, 0)`; four times the flow around the axis, `x₀·F₁ − x₁·F₀`, is `2J/r³` times
the distance from the axis squared. -/
theorem dragging_rate (J x0 x1 s : ℝ) :
    4 * (x0 * (J / 2 * s ^ 3 * x0) - x1 * (J / 2 * s ^ 3 * (-x1)))
      = 2 * J * s ^ 3 * (x0 ^ 2 + x1 ^ 2) := by
  ring

end Space

end TopDown.Einstein.FrameDragging
