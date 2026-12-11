import TopDown.Einstein.SixEquationsLeftover

/-!
# The ruler by direction is the one rule, fed by the field's own stress (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-038, EIN-039, MAT-018
**Shows:**
- Formalises top-down statements including lap_sub, lap_zero, psi_source, psi_gauge, h_is_rule, stress_div_free.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.RulerByDirection

open TopDown.Einstein.RulerRepair TopDown.Einstein.SixEquationsLeftover

variable {A : Type*} [CommRing A] (D : Fin 3 → Derivation ℤ A A)

/-- The potential of the field's stress: `Ψ_ij = u·v·δ_ij − 2χ_ij`. -/
def psi (u v : A) (χ : Fin 3 → Fin 3 → A) (i j : Fin 3) : A :=
  (if i = j then u * v else 0) - (χ i j + χ i j)

/-- The stress of two tables' slopes: `t_ij = Dᵢu·Dⱼv + Dⱼu·Dᵢv − δ_ij·∇u·∇v`. -/
def stress (u v : A) (i j : Fin 3) : A :=
  D i u * D j v + D j u * D i v - (if i = j then dot3 D u v else 0)

theorem lap_sub (x y : A) : RulerRepair.lap D (x - y) = RulerRepair.lap D x - RulerRepair.lap D y := by
  unfold RulerRepair.lap; simp only [map_sub]; ring

theorem lap_zero : RulerRepair.lap D (0 : A) = 0 := by
  unfold RulerRepair.lap; simp

/-- **A potential of the stress**: `∇²Ψ_ij = −2·t_ij`. -/
theorem psi_source (u v : A) (χ : Fin 3 → Fin 3 → A) (hu : RulerRepair.lap D u = 0)
    (hv : RulerRepair.lap D v = 0)
    (hlap : ∀ i j, RulerRepair.lap D (χ i j) = D i u * D j v + D j u * D i v) (i j : Fin 3) :
    RulerRepair.lap D (psi u v χ i j) = -(2 * stress D u v i j) := by
  unfold psi stress
  rw [lap_sub, RulerRepair.lap_add, hlap]
  by_cases h : i = j
  · simp only [h, ite_true]; rw [lap_mul D u v hu hv]; ring
  · simp only [h, ite_false]; rw [lap_zero]; ring

/-- **No divergence**: `∂ⱼΨ_ij = 0`. -/
theorem psi_gauge (u v : A) (χ : Fin 3 → Fin 3 → A)
    (hdiv : ∀ i, (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2))
        + (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2)) = D i (u * v)) (i : Fin 3) :
    D 0 (psi u v χ i 0) + D 1 (psi u v χ i 1) + D 2 (psi u v χ i 2) = 0 := by
  have h := hdiv i
  fin_cases i <;> simp [psi] at h ⊢ <;> linear_combination -h

/-- **The repair's `h` is the rule's `h`**: `4Ψ_ij − 2δ_ij·Ψ_kk = 2uv·δ_ij − 8χ_ij`. -/
theorem h_is_rule (u v : A) (χ : Fin 3 → Fin 3 → A) (htr : χ 0 0 + χ 1 1 + χ 2 2 = u * v)
    (i j : Fin 3) :
    4 * psi u v χ i j -
        2 * dl i j * (psi u v χ 0 0 + psi u v χ 1 1 + psi u v χ 2 2) =
      2 * dl i j * (u * v) - 8 * χ i j := by
  by_cases h : i = j
  · simp [psi, dl, h]; linear_combination 4 * htr
  · simp [psi, dl, h]; ring

/-- **The stress is kept** away from the bodies: `∂ⱼt_ij = 0`. -/
theorem stress_div_free (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v : A)
    (hu : RulerRepair.lap D u = 0) (hv : RulerRepair.lap D v = 0) (i : Fin 3) :
    D 0 (stress D u v i 0) + D 1 (stress D u v i 1) + D 2 (stress D u v i 2) = 0 := by
  unfold RulerRepair.lap at hu hv
  fin_cases i
  · simp [stress, dot3, Derivation.leibniz]
    linear_combination (D 0 v) * hu + (D 0 u) * hv +
      D 0 v * hD 0 0 u + D 1 v * hD 1 0 u + D 2 v * hD 2 0 u +
      D 0 u * hD 0 0 v + D 1 u * hD 1 0 v + D 2 u * hD 2 0 v
  · simp [stress, dot3, Derivation.leibniz]
    linear_combination (D 1 v) * hu + (D 1 u) * hv +
      D 0 v * hD 0 1 u + D 1 v * hD 1 1 u + D 2 v * hD 2 1 u +
      D 0 u * hD 0 1 v + D 1 u * hD 1 1 v + D 2 u * hD 2 1 v
  · simp [stress, dot3, Derivation.leibniz]
    linear_combination (D 2 v) * hu + (D 2 u) * hv +
      D 0 v * hD 0 2 u + D 1 v * hD 1 2 u + D 2 v * hD 2 2 u +
      D 0 u * hD 0 2 v + D 1 u * hD 1 2 v + D 2 u * hD 2 2 v

/-- **Gravity's stress less the electric one.** -/
theorem stress_split (u v : A) (i j : Fin 3) :
    4 * stress D u v i j = stress D (u + v) (u + v) i j - stress D (u - v) (u - v) i j := by
  by_cases h : i = j
  · simp [stress, dot3, h]; ring
  · simp [stress, dot3, h]; ring

/-- **Balanced bodies: no stress.** -/
theorem stress_balanced (u v : A) (hv : ∀ i, D i v = 0) (i j : Fin 3) :
    stress D u v i j = 0 := by
  simp [stress, dot3, hv]

/-! ## At the bodies: the stress loses what the pull gives -/

/-- **The stress's divergence, sources and all**: `∂ⱼt_ij = Dᵢu·∇²v + ∇²u·Dᵢv`. No condition on
`u`, `v`: where there is matter the Laplacians are its densities (times `−4π`). -/
theorem stress_div (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v : A) (i : Fin 3) :
    D 0 (stress D u v i 0) + D 1 (stress D u v i 1) + D 2 (stress D u v i 2) =
      D i u * RulerRepair.lap D v + RulerRepair.lap D u * D i v := by
  unfold RulerRepair.lap
  fin_cases i
  · simp [stress, dot3, Derivation.leibniz]
    linear_combination D 0 v * hD 0 0 u + D 1 v * hD 1 0 u + D 2 v * hD 2 0 u +
      D 0 u * hD 0 0 v + D 1 u * hD 1 0 v + D 2 u * hD 2 0 v
  · simp [stress, dot3, Derivation.leibniz]
    linear_combination D 0 v * hD 0 1 u + D 1 v * hD 1 1 u + D 2 v * hD 2 1 u +
      D 0 u * hD 0 1 v + D 1 u * hD 1 1 v + D 2 u * hD 2 1 v
  · simp [stress, dot3, Derivation.leibniz]
    linear_combination D 0 v * hD 0 2 u + D 1 v * hD 1 2 u + D 2 v * hD 2 2 u +
      D 0 u * hD 0 2 v + D 1 u * hD 1 2 v + D 2 u * hD 2 2 v

/-- The pull on what sits at a place, Newton's and Coulomb's together, times `4π`: the density of
mass `−∇²U` times the slope of `U = u + v`, less the density of charge `−∇²F` times the slope of
`F = u − v`. -/
def pull (u v : A) (i : Fin 3) : A :=
  -RulerRepair.lap D (u + v) * D i (u + v) - -RulerRepair.lap D (u - v) * D i (u - v)

/-- **Momentum is kept between bodies and field**: twice the stress's divergence plus the pull
is nothing. What the field's stress loses at a body is what Newton's and Coulomb's pull gives
it. (With the stress `t/2π` and the pull over `4π` this is `∂ⱼT_ij + fᵢ = 0`.) -/
theorem momentum_balance (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v : A) (i : Fin 3) :
    2 * (D 0 (stress D u v i 0) + D 1 (stress D u v i 1) + D 2 (stress D u v i 2)) +
      pull D u v i = 0 := by
  rw [stress_div D hD]
  unfold pull
  rw [RulerRepair.lap_add, lap_sub]
  simp only [map_add, map_sub]
  ring

/-- **Kept exactly when bodies move by the pull.** If `P` is (`4π` times) the change of the
bodies' momentum in a tick, the whole source, bodies and field, is kept (`2·∂ⱼt_ij + Pᵢ = 0`)
exactly when `P` is the pull. -/
theorem kept_iff_pull (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v P : A) (i : Fin 3) :
    2 * (D 0 (stress D u v i 0) + D 1 (stress D u v i 1) + D 2 (stress D u v i 2)) + P = 0 ↔
      P = pull D u v i := by
  have h := momentum_balance D hD u v i
  constructor
  · intro hP; linear_combination hP - h
  · intro hP; rw [hP]; exact h

/-- **Each table's strength is pulled by the other table's slope.** For a body with strengths
`s₊`, `s₋` in the two tables (mass `s₊ + s₋`, charge `s₊ − s₋`): mass times the slope of `U` less
charge times the slope of `F` is `2·(s₊·Dᵢv + s₋·Dᵢu)`. -/
theorem pull_is_cross (u v sp sm : A) (i : Fin 3) :
    (sp + sm) * D i (u + v) - (sp - sm) * D i (u - v) = 2 * (sp * D i v + sm * D i u) := by
  simp only [map_add, map_sub]; ring

/-- **Like strengths: no pull between balanced bodies.** A body with no strength in the second
table (`s₋ = 0`) in a field whose second table is flat feels nothing. -/
theorem balanced_no_pull (u v sp : A) (hv : ∀ i, D i v = 0) (i : Fin 3) :
    (sp + 0) * D i (u + v) - (sp - 0) * D i (u - v) = 0 := by
  simp [hv]

end TopDown.Einstein.RulerByDirection
