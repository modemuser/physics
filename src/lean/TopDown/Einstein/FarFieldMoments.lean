import Mathlib

/-!
# The moments of a conserved source, and the far fields (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-079, EIN-084, EIN-095, WAL-106
**Shows:**
- Formalises top-down statements including parts, dt_mul, div0, divi, D_one, mass_kept.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Weak field, first order; the packet is wide and part of it reaches the centre. The partner's term is put in by hand (the centre is kept still). By hand only: that in Einstein the ruler by direction takes up the ringing part.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.FarFieldMoments

variable {A B : Type*} [CommRing A] [AddCommGroup B]

/-- The densities, the integral over space, and a conserved source. -/
structure Source (A B : Type*) [CommRing A] [AddCommGroup B] where
  Dt : Derivation ℤ A A
  D : Fin 3 → Derivation ℤ A A
  y : Fin 3 → A
  Dy : ∀ i j, D i (y j) = if i = j then 1 else 0
  Dty : ∀ i, Dt (y i) = 0
  dt : B →+ B
  I : A →+ B
  It : ∀ f, I (Dt f) = dt (I f)
  Ii : ∀ i f, I (D i f) = 0
  T00 : A
  T0 : Fin 3 → A
  T : Fin 3 → Fin 3 → A
  sym : ∀ i j, T i j = T j i
  cons0 : Dt T00 + (D 0 (T0 0) + D 1 (T0 1) + D 2 (T0 2)) = 0
  consi : ∀ i, Dt (T0 i) + (D 0 (T i 0) + D 1 (T i 1) + D 2 (T i 2)) = 0

namespace Source

variable (S : Source A B)

/-- Integration by parts: `I (D k f · g) = −I (f · D k g)`. -/
theorem parts (k : Fin 3) (f g : A) : S.I (S.D k f * g) = -S.I (f * S.D k g) := by
  have h := S.Ii k (f * g)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add] at h
  rw [mul_comm (S.D k f) g]
  exact eq_neg_of_add_eq_zero_right h

/-- The time derivative passes a factor that does not change in time. -/
theorem dt_mul (f g : A) (hg : S.Dt g = 0) : S.dt (S.I (f * g)) = S.I (S.Dt f * g) := by
  rw [← S.It, Derivation.leibniz, hg, smul_zero, zero_add, smul_eq_mul, mul_comm]

/-- The integral of the divergence of the momentum against `g` is the momentum against the
gradient of `g`. -/
theorem div0 (g : A) :
    S.I (S.Dt S.T00 * g) = S.I (S.T0 0 * S.D 0 g) + S.I (S.T0 1 * S.D 1 g) + S.I (S.T0 2 * S.D 2 g) := by
  have h : S.Dt S.T00 = -(S.D 0 (S.T0 0) + S.D 1 (S.T0 1) + S.D 2 (S.T0 2)) :=
    eq_neg_of_add_eq_zero_left S.cons0
  rw [h, neg_mul, map_neg, add_mul, add_mul, map_add, map_add, S.parts, S.parts, S.parts]
  abel

theorem divi (i : Fin 3) (g : A) :
    S.I (S.Dt (S.T0 i) * g)
      = S.I (S.T i 0 * S.D 0 g) + S.I (S.T i 1 * S.D 1 g) + S.I (S.T i 2 * S.D 2 g) := by
  have h : S.Dt (S.T0 i) = -(S.D 0 (S.T i 0) + S.D 1 (S.T i 1) + S.D 2 (S.T i 2)) :=
    eq_neg_of_add_eq_zero_left (S.consi i)
  rw [h, neg_mul, map_neg, add_mul, add_mul, map_add, map_add, S.parts, S.parts, S.parts]
  abel

theorem D_one (k : Fin 3) : S.D k (1 : A) = 0 := by simp

/-- **The mass does not change.** -/
theorem mass_kept : S.dt (S.I S.T00) = 0 := by
  have h := S.div0 1
  simp only [mul_one, S.D_one, mul_zero, map_zero, add_zero] at h
  rw [← S.It, h]

/-- **The momentum does not change.** -/
theorem momentum_kept (i : Fin 3) : S.dt (S.I (S.T0 i)) = 0 := by
  have h := S.divi i 1
  simp only [mul_one, S.D_one, mul_zero, map_zero, add_zero] at h
  rw [← S.It, h]

/-- **The first moment of the energy changes by the momentum.** -/
theorem centre (i : Fin 3) : S.dt (S.I (S.T00 * S.y i)) = S.I (S.T0 i) := by
  rw [S.dt_mul _ _ (S.Dty i), S.div0]
  simp only [S.Dy]
  fin_cases i <;> simp

theorem Dt_yy (i j : Fin 3) : S.Dt (S.y i * S.y j) = 0 := by
  rw [Derivation.leibniz, S.Dty, S.Dty, smul_zero, smul_zero, add_zero]

/-- **The second moment of the energy changes by the first moment of the momentum.** -/
theorem second_moment_rate (i j : Fin 3) :
    S.dt (S.I (S.T00 * (S.y i * S.y j))) = S.I (S.T0 i * S.y j) + S.I (S.T0 j * S.y i) := by
  rw [S.dt_mul _ _ (S.Dt_yy i j), S.div0]
  simp only [Derivation.leibniz, smul_eq_mul, S.Dy]
  fin_cases i <;> fin_cases j <;> simp [mul_add] <;> abel

/-- The first moment of the momentum changes by the stress. -/
theorem first_moment_rate (i j : Fin 3) :
    S.dt (S.I (S.T0 i * S.y j)) = S.I (S.T i j) := by
  rw [S.dt_mul _ _ (S.Dty j), S.divi]
  simp only [S.Dy]
  fin_cases j <;> simp

/-- **The second time derivative of the second moment is twice the integral of the stress.** -/
theorem virial (i j : Fin 3) :
    S.dt (S.dt (S.I (S.T00 * (S.y i * S.y j)))) = S.I (S.T i j) + S.I (S.T i j) := by
  rw [S.second_moment_rate, map_add, S.first_moment_rate, S.first_moment_rate, S.sym j i]

/-- **The angular momentum does not change.** -/
theorem spin_kept (i j : Fin 3) :
    S.dt (S.I (S.T0 i * S.y j) - S.I (S.T0 j * S.y i)) = 0 := by
  rw [map_sub, S.first_moment_rate, S.first_moment_rate, S.sym j i, sub_self]

/-- **The tensor count's far field.** Twice the time derivative of `I (T_ij)` is the third time
derivative of the second moment. -/
theorem tensor_far (i j : Fin 3) :
    S.dt (S.I (S.T i j)) + S.dt (S.I (S.T i j))
      = S.dt (S.dt (S.dt (S.I (S.T00 * (S.y i * S.y j))))) := by
  rw [S.virial, map_add]

/-- **The flow's far field.** Twice the second time derivative of the first moment of the
momentum is the third time derivative of the second moment. -/
theorem flow_far (i j : Fin 3) :
    S.dt (S.dt (S.I (S.T0 i * S.y j))) + S.dt (S.dt (S.I (S.T0 i * S.y j)))
      = S.dt (S.dt (S.dt (S.I (S.T00 * (S.y i * S.y j))))) := by
  rw [S.virial, map_add, S.first_moment_rate]

/-- **No dipole.** The first moment of the energy has no second time derivative. -/
theorem dipole_none (i : Fin 3) : S.dt (S.dt (S.I (S.T00 * S.y i))) = 0 := by
  rw [S.centre, S.momentum_kept]

/-- **A source that does not change: the first moment of its momentum is its angular
momentum.** If the second moment of the energy does not change, `I (T0_i·y_j) = −I (T0_j·y_i)`. -/
theorem static_flow_moment (i j : Fin 3)
    (hst : S.dt (S.I (S.T00 * (S.y i * S.y j))) = 0) :
    S.I (S.T0 i * S.y j) = -S.I (S.T0 j * S.y i) := by
  have h := S.second_moment_rate i j
  rw [hst] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end Source

end TopDown.Einstein.FarFieldMoments
