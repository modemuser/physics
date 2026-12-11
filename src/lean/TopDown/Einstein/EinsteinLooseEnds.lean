import TopDown.Einstein.TwoBodiesRepair
import TopDown.Einstein.HeldBodies
import TopDown.Einstein.GeodesicStep
import TopDown.Einstein.ElectricStressSign
import TopDown.Einstein.LandauLifshitzVariable

/-!
# Loose ends of the Einstein line, closed (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-019, EIN-040, EIN-045, EIN-065, EIN-070
**Shows:**
- Formalises top-down statements including fourteen_isotropic, eight_not_isotropic, fourteen_long_isotropic, links_give_stress_weighted, add_line, charged_rapidity.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.EinsteinLooseEnds

open Finset

/-! ## 1. A net with the right fourth moments -/

/-- The fourteen link directions: six along the axes, eight along the diagonals. -/
def dir14 : Fin 14 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1],
    ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1],
    ![-1, 1, 1], ![-1, 1, -1], ![-1, -1, 1], ![-1, -1, -1]]

/-- Their weights: an axis link counts eight times a diagonal one. -/
def w14 : Fin 14 → ℤ := ![8, 8, 8, 8, 8, 8, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Kronecker's delta in whole numbers. -/
def dZ (i j : Fin 3) : ℤ := if i = j then 1 else 0

/-- **The fourteen links are alike in all directions up to fourth moments.** -/
theorem fourteen_isotropic : ∀ i j k l : Fin 3,
    ∑ e, w14 e * dir14 e i * dir14 e j * dir14 e k * dir14 e l =
      8 * (dZ i j * dZ k l + dZ i k * dZ j l + dZ i l * dZ j k) := by
  decide

/-- The eight diagonal links alone are not: along an axis they have 8, across 8, where alike in
all directions needs three to one. -/
theorem eight_not_isotropic :
    (∑ e : Fin 14, (if 6 ≤ e.val then 1 else 0) * dir14 e 0 * dir14 e 0 * dir14 e 0 * dir14 e 0 = 8) ∧
      (∑ e : Fin 14, (if 6 ≤ e.val then 1 else 0) * dir14 e 0 * dir14 e 0 * dir14 e 1 * dir14 e 1 = 8) := by
  decide

/-- The crystal's fourteen links (`FourteenLinks.lean`): eight corners and six links two cells
along an axis. -/
def dir14long : Fin 14 → Fin 3 → ℤ :=
  ![![2, 0, 0], ![-2, 0, 0], ![0, 2, 0], ![0, -2, 0], ![0, 0, 2], ![0, 0, -2],
    ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1],
    ![-1, 1, 1], ![-1, 1, -1], ![-1, -1, 1], ![-1, -1, -1]]

/-- Weights: a corner link counts twice a long axis link. -/
def w14long : Fin 14 → ℤ := ![1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2]

/-- **The crystal's fourteen links, a corner link counted twice an axis link, are alike in all
directions up to fourth moments.** -/
theorem fourteen_long_isotropic : ∀ i j k l : Fin 3,
    ∑ e, w14long e * dir14long e i * dir14long e j * dir14long e k * dir14long e l =
      16 * (dZ i j * dZ k l + dZ i k * dZ j l + dZ i l * dZ j k) := by
  decide

/-- **Weighted links give the stress.** -/
theorem links_give_stress_weighted {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    (n : ι → Fin 3 → A) (w : ι → A) (c : A)
    (hiso : ∀ i j k l, ∑ e, w e * n e i * n e j * n e k * n e l =
      c * (TopDown.Einstein.LinkMeeting.dl i j * TopDown.Einstein.LinkMeeting.dl k l +
        TopDown.Einstein.LinkMeeting.dl i k * TopDown.Einstein.LinkMeeting.dl j l +
        TopDown.Einstein.LinkMeeting.dl i l * TopDown.Einstein.LinkMeeting.dl j k))
    (a b : Fin 3 → A) (i j : Fin 3) :
    ∑ e, w e * n e i * n e j * ((∑ k, n e k * a k) * (∑ l, n e l * b l)) =
      c * (a i * b j + a j * b i +
        TopDown.Einstein.LinkMeeting.dl i j * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)) := by
  have h1 : ∀ e, w e * n e i * n e j * ((∑ k, n e k * a k) * (∑ l, n e l * b l)) =
      ∑ k, ∑ l, a k * b l * (w e * n e i * n e j * n e k * n e l) := by
    intro e
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    ring
  have h2 : ∑ e, ∑ k, ∑ l, a k * b l * (w e * n e i * n e j * n e k * n e l) =
      ∑ k, ∑ l, a k * b l * (c * (TopDown.Einstein.LinkMeeting.dl i j * TopDown.Einstein.LinkMeeting.dl k l +
        TopDown.Einstein.LinkMeeting.dl i k * TopDown.Einstein.LinkMeeting.dl j l +
        TopDown.Einstein.LinkMeeting.dl i l * TopDown.Einstein.LinkMeeting.dl j k)) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum, hiso]
  rw [sum_congr rfl fun e _ => h1 e, h2]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, TopDown.Einstein.LinkMeeting.dl] <;> ring

/-! ## 2. Held bodies: one line at a time -/

section Lines

open TopDown.Einstein.RulerRepair TopDown.Einstein.SixEquationsLeftover TopDown.Einstein.HeldBodies

variable {A : Type*} [CommRing A] (D : Fin 3 → Derivation ℤ A A)

/-- **Adding one line's piece** keeps the source and lowers the mismatch by that line's forces. -/
theorem add_line (u v : A) (χ : Fin 3 → Fin 3 → A) (R n : Fin 3 → A) (k Λ p q : A)
    (hlap : ∀ i j, RulerRepair.lap D (χ i j) = D i u * D j v + D j u * D i v)
    (hdiv : ∀ i, (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2))
        + (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2)) = D i (χ 0 0 + χ 1 1 + χ 2 2) + R i)
    (hk : ∀ a, D a k = 0) (hn : ∀ a i, D a (n i) = 0)
    (hunit : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1) (hΛ : RulerRepair.lap D Λ = 0)
    (haxis : n 0 * D 0 Λ + n 1 * D 1 Λ + n 2 * D 2 Λ = q - p) :
    (∀ a b, RulerRepair.lap D (χ a b + hold k Λ n a b) = D a u * D b v + D b u * D a v) ∧
      ∀ a, (D 0 (χ a 0 + hold k Λ n a 0) + D 1 (χ a 1 + hold k Λ n a 1) +
            D 2 (χ a 2 + hold k Λ n a 2))
          + (D 0 (χ a 0 + hold k Λ n a 0) + D 1 (χ a 1 + hold k Λ n a 1) +
            D 2 (χ a 2 + hold k Λ n a 2)) =
        D a ((χ 0 0 + hold k Λ n 0 0) + (χ 1 1 + hold k Λ n 1 1) + (χ 2 2 + hold k Λ n 2 2)) +
          (R a + 2 * k * n a * (p - q)) := by
  have c := d_hold_coeff D k n hk hn
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · rw [RulerRepair.lap_add, hlap, lap_hold D k Λ n hk hn hΛ, add_zero]
  · have h := hdiv a
    unfold hold
    simp only [map_add, Derivation.leibniz, smul_eq_mul, c, mul_zero, add_zero]
    fin_cases a
    · simp [dl] at h ⊢
      linear_combination h + (-2 * k * n 0) * haxis + (k * D 0 Λ) * hunit
    · simp [dl] at h ⊢
      linear_combination h + (-2 * k * n 1) * haxis + (k * D 1 Λ) * hunit
    · simp [dl] at h ⊢
      linear_combination h + (-2 * k * n 2) * haxis + (k * D 2 Λ) * hunit

end Lines

/-! ## 3. A charged body's step -/

section Charged

open TopDown.Einstein.GeodesicStep

variable {A : Type*} [Field A] [CharZero A] {d : Derivation ℚ A A}
  {N L s ch Φ qc : A} {n gN gL gΦ : Fin 3 → A}

/-- **The rapidity of a charged body along its motion.** -/
theorem charged_rapidity (hL : L ≠ 0) (hn : dot3 n n = 1)
    (hdL : d L = N / L * (s / ch) * dot3 n gL)
    (hH : ∀ i, d (L * s * n i) = -ch * gN i + N * (s ^ 2 / ch) * gL i / L - qc * gΦ i) :
    d s = -ch * dot3 n gN / L - qc * dot3 n gΦ / L := by
  have hp := dir_perp d hn
  have h0 := hH 0; have h1 := hH 1; have h2 := hH 2
  rw [d_mom] at h0 h1 h2
  have key : d s * L = -ch * dot3 n gN - qc * dot3 n gΦ := by
    unfold dot3 at hn hp hdL ⊢
    linear_combination n 0 * h0 + n 1 * h1 + n 2 * h2 - L * s * hp - (L * d s + s * d L) * hn
      - s * hdL
  field_simp
  linear_combination key

/-- **Clock × cosh φ plus charge × potential is kept.** -/
theorem charged_energy_kept (hL : L ≠ 0) (hch : ch ≠ 0) (hcs : ch * ch - s * s = 1)
    (hn : dot3 n n = 1) (hq : d qc = 0) (hdN : d N = N / L * (s / ch) * dot3 n gN)
    (hdL : d L = N / L * (s / ch) * dot3 n gL)
    (hdΦ : d Φ = N / L * (s / ch) * dot3 n gΦ)
    (hH : ∀ i, d (L * s * n i) = -ch * gN i + N * (s ^ 2 / ch) * gL i / L - qc * gΦ i) :
    d (N * ch + qc * Φ) = 0 := by
  have h1 := charged_rapidity hL hn hdL hH
  have hc := congrArg d hcs
  have d1 : d (1 : A) = 0 := d.map_one_eq_zero
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, d1] at hc
  have hdN' : d N * ch = N / L * s * dot3 n gN := by rw [hdN]; field_simp
  have hdΦ' : d Φ * ch = N / L * s * dot3 n gΦ := by rw [hdΦ]; field_simp
  have key : ch * d (N * ch + qc * Φ) = 0 := by
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hq, mul_zero, add_zero]
    linear_combination ch * hdN' + (N / 2) * hc + N * s * h1 + qc * hdΦ'
  exact (mul_eq_zero.mp key).resolve_left hch

end Charged

/-! ## 4. The field's momentum carries the weight of its energy -/

section MomentumWeight

open TopDown.Dynamics.Field.LinkWeightsStress

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ι : Type*} [Fintype ι]

/-- **The weight of a field's momentum is fixed by the pull it gives.** -/
theorem momentum_weight (S : LinkSetting A ι) (g : ℝ) (hg : g ≠ 0) (w : ι → A)
    (hw : ∀ e, w (S.opp e) = S.sh (S.opp e) (w e)) (hconst : ∀ e, S.d (w e) = 0)
    {U₀ U₁ U₂ src : A} (h : U₂ + U₀ = M S w U₁ + M S w U₁ + (2 * g) • src) (c Pb₀ Pb₁ : ℝ)
    (hb : Pb₁ - Pb₀ = c * S.I (src * S.d U₁)) :
    Pb₁ + c * Pf S g U₁ U₂ = Pb₀ + c * Pf S g U₀ U₁ := by
  have hf := link_field_mom S g hg w hw h
  have z : ∑ e, S.I (S.d (w e) * (U₁ * S.sh e U₁)) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [hconst e, zero_mul, map_zero]
  rw [z, mul_zero, add_zero] at hf
  linear_combination hb + c * hf

/-- **And no other weight will do**, when the plain term is not nothing. -/
theorem momentum_weight_unique (S : LinkSetting A ι) (g : ℝ) (hg : g ≠ 0) (w : ι → A)
    (hw : ∀ e, w (S.opp e) = S.sh (S.opp e) (w e)) (hconst : ∀ e, S.d (w e) = 0)
    {U₀ U₁ U₂ src : A} (h : U₂ + U₀ = M S w U₁ + M S w U₁ + (2 * g) • src) (c a Pb₀ Pb₁ : ℝ)
    (hb : Pb₁ - Pb₀ = c * S.I (src * S.d U₁)) (hne : S.I (src * S.d U₁) ≠ 0)
    (hkept : Pb₁ + a * Pf S g U₁ U₂ = Pb₀ + a * Pf S g U₀ U₁) : a = c := by
  have hf := link_field_mom S g hg w hw h
  have z : ∑ e, S.I (S.d (w e) * (U₁ * S.sh e U₁)) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [hconst e, zero_mul, map_zero]
  rw [z, mul_zero, add_zero] at hf
  have h1 : (c - a) * S.I (src * S.d U₁) = 0 := by linear_combination -hb + hkept - a * hf
  have h2 := (mul_eq_zero.mp h1).resolve_right hne
  linarith

end MomentumWeight

/-! ## 5. The second-order algebra of run 1190 -/

/-- With `h = 2uv·δ − 8χ` and `tr χ = uv`: `−2uv·δ + (tr h)·δ − 2h_ij = −8·(uv·δ − 2χ_ij)`.
(Twice the second-order part of `√(−g)·g^ij` for the ruler `L²δ + h`: `N·L` gives `−uv`, the
root of the determinant gives `½ tr h`, the inverse gives `−h`.) -/
theorem gothic_second_order {A : Type*} [CommRing A] (u v δ χij trχ : A) (htr : trχ = u * v) :
    -(2 * (u * v)) * δ + (6 * (u * v) - 8 * trχ) * δ - 2 * (2 * (u * v) * δ - 8 * χij) =
      -(8 * (u * v * δ - 2 * χij)) := by
  rw [htr]; ring

end TopDown.Einstein.EinsteinLooseEnds
