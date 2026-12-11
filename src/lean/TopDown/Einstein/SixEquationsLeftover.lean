import TopDown.Einstein.EnergyEquationAtRest
import TopDown.Einstein.RulerRepair

/-!
# Two tables of any shapes: the exact leftover, and its repair at second order (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-004, EIN-050, MAT-017
**Shows:**
- Formalises top-down statements including Ntw_ne, D0_Ntw, D0_L, two_shapes_ricci_00, two_shapes_ricci_ij, twist_one_shape.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.SixEquationsLeftover

open Finset TopDown.Statics.Curvature.RicciHarmonic TopDown.Einstein.RicciTwoShares TopDown.Charge.EinsteinMaxwell TopDown.Einstein.EnergyEquationAtRest

noncomputable section

section Exact

variable {A : Type*} [Field A] [CharZero A] {D : Fin 4 → Derivation ℚ A A}

/-- The clock of two tables: `(χ + ψ − χψ)/(χψ)`, that is `(1 − u₊u₋)/L`. -/
def Ntw (χ ψ : A) : A := (χ + ψ - χ * ψ) / (χ * ψ)

/-- The twist of the two tables, `Wᵢ = u₊·Dᵢu₋ − u₋·Dᵢu₊`. -/
def twist (D : Fin 4 → Derivation ℚ A A) (χ ψ : A) (i : Fin 4) : A :=
  (χ - 1) * D i ψ - (ψ - 1) * D i χ

/-- The difference of the slopes, `Δᵢ = Dᵢu₋ − Dᵢu₊`. -/
def diffSlope (D : Fin 4 → Derivation ℚ A A) (χ ψ : A) (i : Fin 4) : A := D i ψ - D i χ

/-- `X_ij = 2WᵢWⱼ + ΔᵢWⱼ + ΔⱼWᵢ`. -/
def xTerm (D : Fin 4 → Derivation ℚ A A) (χ ψ : A) (i j : Fin 4) : A :=
  2 * twist D χ ψ i * twist D χ ψ j + diffSlope D χ ψ i * twist D χ ψ j +
    diffSlope D χ ψ j * twist D χ ψ i

/-- The cross term `C_ij`. -/
def crossTerm (D : Fin 4 → Derivation ℚ A A) (χ ψ : A) (i j : Fin 4) : A :=
  (χ - 1) * D i (D j ψ) + (ψ - 1) * D i (D j χ) - 3 * (D i χ * D j ψ + D j χ * D i ψ) +
    (if i = j then 2 * dot D χ ψ else 0)

variable {χ ψ : A}

lemma Ntw_ne (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (hm : χ + ψ - χ * ψ ≠ 0) : Ntw χ ψ ≠ 0 :=
  div_ne_zero hm (mul_ne_zero hχ hψ)

lemma D0_Ntw (hχ0 : D 0 χ = 0) (hψ0 : D 0 ψ = 0) : D 0 (Ntw χ ψ) = 0 := by
  simp [Ntw, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hχ0, hψ0]

lemma D0_L (hχ0 : D 0 χ = 0) (hψ0 : D 0 ψ = 0) : D 0 (χ * ψ) = 0 := by
  simp [Derivation.leibniz, hχ0, hψ0]

set_option maxHeartbeats 6400000 in
/-- **Two shapes, time–time, exact.** `R₀₀/N² − |E|² = (W·W + Δ·W)/(L³·(1 − u₊u₋))`. -/
theorem two_shapes_ricci_00 (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (hm : χ + ψ - χ * ψ ≠ 0)
    (hχ0 : D 0 χ = 0) (hψ0 : D 0 ψ = 0) (hχh : lap D χ = 0) (hψh : lap D ψ = 0) :
    ricci D (gL (Ntw χ ψ) (χ * ψ)) (gLi (Ntw χ ψ) (χ * ψ)) 0 0 / Ntw χ ψ ^ 2 - fieldE2 D χ ψ =
      (twist D χ ψ 1 * (twist D χ ψ 1 + diffSlope D χ ψ 1) +
          twist D χ ψ 2 * (twist D χ ψ 2 + diffSlope D χ ψ 2) +
          twist D χ ψ 3 * (twist D χ ψ 3 + diffSlope D χ ψ 3)) /
        ((χ * ψ) ^ 3 * (χ + ψ - χ * ψ)) := by
  have h3χ : D 3 (D 3 χ) = -D 1 (D 1 χ) - D 2 (D 2 χ) := by
    unfold lap at hχh; linear_combination hχh
  have h3ψ : D 3 (D 3 ψ) = -D 1 (D 1 ψ) - D 2 (D 2 ψ) := by
    unfold lap at hψh; linear_combination hψh
  rw [ricci_00_general (Ntw_ne hχ hψ hm) (mul_ne_zero hχ hψ) (D0_Ntw hχ0 hψ0) (D0_L hχ0 hψ0)]
  simp [Ntw, fieldE2, fieldE, twist, diffSlope, lap, dot, div_eq_mul_inv,
    Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv, h3χ, h3ψ]
  field_simp
  ring

set_option maxHeartbeats 12800000 in
/-- **Two shapes, space–space, exact.** The leftover is the cross term less the twist's part,
over `1 − u₊u₋`. -/
theorem two_shapes_ricci_ij (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (hm : χ + ψ - χ * ψ ≠ 0)
    (hχ0 : D 0 χ = 0) (hψ0 : D 0 ψ = 0) (hχh : lap D χ = 0) (hψh : lap D ψ = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) :
    ricci D (gL (Ntw χ ψ) (χ * ψ)) (gLi (Ntw χ ψ) (χ * ψ)) i j -
        (χ * ψ) ^ 2 * ((if i = j then fieldE2 D χ ψ else 0) -
          2 * fieldE D χ ψ i * fieldE D χ ψ j) =
      (crossTerm D χ ψ i j -
          (2 * xTerm D χ ψ i j -
              (if i = j then (xTerm D χ ψ 1 1 + xTerm D χ ψ 2 2 + xTerm D χ ψ 3 3) / 2 else 0)) /
            (χ * ψ)) /
        (χ + ψ - χ * ψ) := by
  have h3χ : D 3 (D 3 χ) = -D 1 (D 1 χ) - D 2 (D 2 χ) := by
    unfold lap at hχh; linear_combination hχh
  have h3ψ : D 3 (D 3 ψ) = -D 1 (D 1 ψ) - D 2 (D 2 ψ) := by
    unfold lap at hψh; linear_combination hψh
  have hm3 : χ + ψ - ψ * χ ≠ 0 := by rwa [mul_comm ψ χ]
  rw [eq_div_iff hm]
  rw [ricci_ij_general (Ntw_ne hχ hψ hm) (mul_ne_zero hχ hψ) (D0_Ntw hχ0 hψ0) (D0_L hχ0 hψ0) hc
    i j hi hj]
  by_cases hij : i = j
  · subst hij
    simp [Ntw, fieldE2, fieldE, twist, diffSlope, xTerm, crossTerm, lap, dot, div_eq_mul_inv,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv, h3χ, h3ψ]
    field_simp
    ring
  · simp [hij, Ntw, fieldE, twist, diffSlope, xTerm, crossTerm, div_eq_mul_inv,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv]
    field_simp
    ring

/-- **One shape, no twist.** For `χ = 1 + a·g`, `ψ = 1 + b·g` with constants `a`, `b`: `W = 0`. -/
theorem twist_one_shape {a b g : A} (ha : ∀ i, D i a = 0) (hb : ∀ i, D i b = 0) (i : Fin 4) :
    twist D (1 + a * g) (1 + b * g) i = 0 := by
  have h1 : D i (1 : A) = 0 := (D i).map_one_eq_zero
  unfold twist
  simp only [Derivation.leibniz, smul_eq_mul, map_add, h1, ha, hb]
  ring

end Exact

section SecondOrder

open TopDown.Einstein.RulerRepair

variable {A : Type*} [CommRing A] (D : Fin 3 → Derivation ℤ A A)

/-- `∇u·∇v` in space. -/
def dot3 (u v : A) : A := D 0 u * D 0 v + D 1 u * D 1 v + D 2 u * D 2 v

theorem lap_mul (u v : A) (hu : RulerRepair.lap D u = 0) (hv : RulerRepair.lap D v = 0) :
    RulerRepair.lap D (u * v) = 2 * dot3 D u v := by
  unfold RulerRepair.lap at hu hv ⊢
  unfold dot3
  simp only [Derivation.leibniz, smul_eq_mul, map_add]
  linear_combination v * hu + u * hv

/-- **The tensor count sourced by the two tables' slopes repairs the ruler at second order.**
With `H_ij = 4u·v·δ_ij − 16·χ_ij` (twice the added part), the bracket of the linear expression
for `H`, plus twice the cross term, is zero. -/
theorem repair_two_tables (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v : A)
    (χ : Fin 3 → Fin 3 → A) (hu : RulerRepair.lap D u = 0) (hv : RulerRepair.lap D v = 0)
    (hlap : ∀ i j, RulerRepair.lap D (χ i j) = D i u * D j v + D j u * D i v)
    (hdiv : ∀ i, (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2))
        + (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2)) = D i (u * v))
    (htr : χ 0 0 + χ 1 1 + χ 2 2 = u * v) (i j : Fin 3) :
    4 * D i (D j (u * v))
      - 8 * ((D 0 (D i (χ j 0)) + D 1 (D i (χ j 1)) + D 2 (D i (χ j 2)))
          + (D 0 (D j (χ i 0)) + D 1 (D j (χ i 1)) + D 2 (D j (χ i 2))))
      - 2 * dl i j * RulerRepair.lap D (u * v) + 8 * RulerRepair.lap D (χ i j)
      - 6 * D i (D j (u * v)) + 8 * D i (D j (χ 0 0 + χ 1 1 + χ 2 2))
      + 2 * (u * D i (D j v) + v * D i (D j u) - 3 * (D i u * D j v + D j u * D i v)
          + 2 * dl i j * dot3 D u v) = 0 := by
  have eX : D i (D j (u * v)) =
      u * D i (D j v) + v * D i (D j u) + D i u * D j v + D j u * D i v := by
    simp only [Derivation.leibniz, smul_eq_mul, map_add]; ring
  have eL := lap_mul D u v hu hv
  have e1 : (D 0 (D i (χ j 0)) + D 1 (D i (χ j 1)) + D 2 (D i (χ j 2)))
      + (D 0 (D i (χ j 0)) + D 1 (D i (χ j 1)) + D 2 (D i (χ j 2)))
      = D i (D j (u * v)) := by
    have h := congrArg (D i) (hdiv j)
    simp only [map_add] at h
    rw [hD 0 i, hD 1 i, hD 2 i]
    linear_combination h
  have e2 : (D 0 (D j (χ i 0)) + D 1 (D j (χ i 1)) + D 2 (D j (χ i 2)))
      + (D 0 (D j (χ i 0)) + D 1 (D j (χ i 1)) + D 2 (D j (χ i 2)))
      = D i (D j (u * v)) := by
    have h := congrArg (D j) (hdiv i)
    simp only [map_add] at h
    rw [hD 0 j, hD 1 j, hD 2 j, hD i j (u * v)]
    linear_combination h
  have eT : D i (D j (χ 0 0 + χ 1 1 + χ 2 2)) = D i (D j (u * v)) := by rw [htr]
  linear_combination (-2 : A) * eX - 4 * e1 - 4 * e2 - 2 * dl i j * eL + 8 * hlap i j + 8 * eT

/-- **The trace condition agrees with the source**: `∇²(tr χ) = ∇²(u·v)`. -/
theorem cross_trace_consistent (u v : A) (χ : Fin 3 → Fin 3 → A) (hu : RulerRepair.lap D u = 0)
    (hv : RulerRepair.lap D v = 0)
    (hlap : ∀ i j, RulerRepair.lap D (χ i j) = D i u * D j v + D j u * D i v) :
    RulerRepair.lap D (χ 0 0 + χ 1 1 + χ 2 2) = RulerRepair.lap D (u * v) := by
  rw [lap_mul D u v hu hv, RulerRepair.lap_add, RulerRepair.lap_add, hlap, hlap, hlap]
  unfold dot3
  ring

/-- **On a link.** Along a direction `n` the source `Σ nᵢnⱼ(Dᵢu·Dⱼv + Dⱼu·Dᵢv)` is twice the
step of `u` along `n` times the step of `v` along `n`. -/
theorem source_on_link (u v : A) (n : Fin 3 → A) :
    ∑ i, ∑ j, n i * n j * (D i u * D j v + D j u * D i v) =
      2 * (∑ i, n i * D i u) * (∑ i, n i * D i v) := by
  simp only [Fin.sum_univ_three]
  ring

end SecondOrder

end

end TopDown.Einstein.SixEquationsLeftover
