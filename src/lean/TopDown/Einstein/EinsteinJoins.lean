import TopDown.Einstein.Twist
import TopDown.Einstein.MaxwellStress

/-!
# Three joins on the Einstein line (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-007, EIN-051, EIN-058, EIN-060
**Shows:**
- Formalises top-down statements including magnetic_begins, magnetic_rests, all_ten, gauge_kept_ten, rate_is_hamilton, force_is_lorentz.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.EinsteinJoins

section Faraday

open TopDown.Einstein.SixEquationsLeftover TopDown.Einstein.Twist

variable {A : Type*} [Field A] [CharZero A] {D : Fin 4 → Derivation ℚ A A} {χ ψ : A}

/-- **A magnetic field begins**: the magnetic part changes in time by minus the curl of the
twist over the ruler. -/
theorem magnetic_begins (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (hc : ∀ i j x, D i (D j x) = D j (D i x))
    (P : Fin 4 → A)
    (hE : ∀ i, D i (P 0) - D 0 (P i) = Ntw χ ψ * flux D χ ψ i / (χ * ψ)) (i j : Fin 4) :
    D 0 (D i (P j) - D j (P i)) =
      -(D i (twist D χ ψ j / (χ * ψ)) - D j (twist D χ ψ i / (χ * ψ))) := by
  have h := faraday_from_twist hχ hψ hc i j
  rw [← hE j, ← hE i] at h
  simp only [map_sub] at h ⊢
  have c1 := hc i j (P 0)
  have c2 := hc i 0 (P j)
  have c3 := hc j 0 (P i)
  linear_combination -h - c2 + c3 + c1

/-- **With no twist the magnetic part does not change.** -/
theorem magnetic_rests (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (hc : ∀ i j x, D i (D j x) = D j (D i x))
    (P : Fin 4 → A)
    (hE : ∀ i, D i (P 0) - D 0 (P i) = Ntw χ ψ * flux D χ ψ i / (χ * ψ))
    (hW : ∀ k, twist D χ ψ k = 0) (i j : Fin 4) :
    D 0 (D i (P j) - D j (P i)) = 0 := by
  rw [magnetic_begins hχ hψ hc P hE i j, hW i, hW j]
  simp

end Faraday

section Ten

open TopDown.Einstein.LinearisedEinstein TopDown.Einstein.EnergyMomentumKept TopDown.Einstein.TenPotentialsStress

variable {A : Type*} [CommRing A] (D : Fin 4 → Derivation ℤ A A)

/-- **All ten, whatever the flow does.** -/
theorem all_ten (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Ψ B S : Fin 4 → Fin 4 → A) (κ : A)
    (hbox : ∀ m n, box D (Ψ m n) = -(κ * (B m n + S m n)))
    (hg : ∀ n, S4 (fun l => D l (Ψ l n)) = 0) (m n : Fin 4) :
    ricci2 D (hOf Ψ) m n + ricci2 D (hOf Ψ) m n =
      2 * (4 * (κ * (B m n + S m n)) - 2 * (κ * (eta m n * tr (fun a b => B a b + S a b)))) :=
  einstein_first_order D hD Ψ (fun a b => B a b + S a b) κ hbox hg m n

/-- **The rule keeps its own condition with the potentials' own stress fed back.** -/
theorem gauge_kept_ten (hD : ∀ a b x, D a (D b x) = D b (D a x))
    (Ψ B S Ψ₁ T₁ : Fin 4 → Fin 4 → A) (κ : A) (hκ : ∀ a, D a κ = 0)
    (hbox : ∀ m n, box D (Ψ m n) = -(κ * (B m n + S m n)))
    (hS : ∀ m n, 2 * κ * S m n = tenStress D Ψ₁ m n)
    (hbox1 : ∀ m n, box D (Ψ₁ m n) = -(κ * T₁ m n)) (n : Fin 4)
    (hP : 2 * S4 (fun l => D l (B l n)) = SS (fun a b => T₁ a b * D n (hOf Ψ₁ a b))) :
    2 * box D (S4 (fun l => D l (Ψ l n))) = 0 := by
  have d2 : ∀ k, D k (2 : A) = 0 := fun k => by
    have : (2 : A) = ((2 : ℤ) : A) := by norm_num
    rw [this]; exact (D k).map_intCast 2
  have dk : ∀ l x, D l (2 * κ * x) = 2 * κ * D l x := fun l x => by
    simp only [Derivation.leibniz, smul_eq_mul, hκ, d2]; ring
  have eS : S4 (fun l => D l (tenStress D Ψ₁ l n)) = 2 * κ * S4 (fun l => D l (S l n)) := by
    simp only [S4]
    rw [← hS 0 n, ← hS 1 n, ← hS 2 n, ← hS 3 n, dk, dk, dk, dk]
    ring
  have tk := ten_kept D hD Ψ₁ T₁ κ (S4 (fun l => D l (B l n))) hbox1 n hP
  have eB : S4 (fun l => D l (B l n + S l n)) =
      S4 (fun l => D l (B l n)) + S4 (fun l => D l (S l n)) := by
    unfold S4; simp only [map_add]; ring
  rw [gauge_from_conservation D hD Ψ (fun m n => B m n + S m n) κ hκ hbox n, eB]
  linear_combination -tk + eS

end Ten

section Rates

/-- **The textbook's rate for a field at rest is `GeodesicStep`'s premise.** -/
theorem rate_is_hamilton (N L s ch gN gL : ℝ) (hN : N ≠ 0) (hL : L ≠ 0) (hch : ch ≠ 0) :
    (1 / 2) * (N / ch) * ((ch / N) ^ 2 * (-(2 * N * gN)) + (s / L) ^ 2 * (2 * L * gL)) =
      -ch * gN + N * (s ^ 2 / ch) * gL / L := by
  field_simp

open TopDown.Einstein.LinearisedEinstein in
/-- **The rate on charge and current in space**: charge times the electric part plus current
crossed with the magnetic part. `ρ = −J₀`, `E₁ = F₁₀`, `B₃ = F₁₂`, `B₂ = F₃₁`. -/
theorem force_is_lorentz {A : Type*} [CommRing A] (J : Fin 4 → A) (F : Fin 4 → Fin 4 → A)
    (hdiag : ∀ a, F a a = 0) (hanti : ∀ a b, F a b = -F b a) :
    S4 (fun l => J l * F 1 l) = (-J 0) * F 1 0 + (J 2 * F 1 2 - J 3 * F 3 1) ∧
      S4 (fun l => J l * F 2 l) = (-J 0) * F 2 0 + (J 3 * F 2 3 - J 1 * F 1 2) ∧
      S4 (fun l => J l * F 3 l) = (-J 0) * F 3 0 + (J 1 * F 3 1 - J 2 * F 2 3) := by
  simp only [S4]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiag 1, hanti 1 3]; ring
  · rw [hdiag 2, hanti 2 1]; ring
  · rw [hdiag 3, hanti 3 2]; ring

end Rates

end TopDown.Einstein.EinsteinJoins
