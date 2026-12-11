import Mathlib
import TopDown.Charge.MaxwellEquations
import TopDown.Charge.LorentzForce

/-!
# Light, as Maxwell's equations give it (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-027, MAT-030
**Shows:**
- Formalises top-down statements including curl_curl, curl_D, curl_neg, potentials_are_maxwell, difference_obeys_maxwell, maxwell_waves.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Charge.LightWaves

open TopDown.Einstein.LinearisedEinstein TopDown.Charge.MaxwellEquations TopDown.Charge.LorentzForce

/-! ## Part A: every field -/

section PartA

variable {A : Type*} [CommRing A] (D : Fin 4 → Derivation ℤ A A)

/-- The space Laplacian of one component. -/
def lap (x : A) : A := D 1 (D 1 x) + D 2 (D 2 x) + D 3 (D 3 x)

/-- Maxwell's four equations for fields `Ev`, `Bv` with charge `ρ` and current `J`. -/
structure Maxwell (Ev Bv : Fin 3 → A) (ρ : A) (J : Fin 3 → A) : Prop where
  gauss : div D Ev = ρ
  no_monopoles : div D Bv = 0
  faraday : ∀ i, curl D Ev i = -(D 0 (Bv i))
  ampere : ∀ i, curl D Bv i - D 0 (Ev i) = J i

variable (hD : ∀ a b x, D a (D b x) = D b (D a x))

include hD in
/-- TEXTBOOK. **Curl of the curl.** `curl (curl V) = grad (div V) − lap V`, each component. -/
theorem curl_curl (V : Fin 3 → A) (i : Fin 3) :
    curl D (curl D V) i = Ds D i (div D V) - lap D (V i) := by
  fin_cases i <;>
  simp [curl, div, lap, Ds, map_sub, map_add, hD 1 2 (V 1), hD 1 3 (V 2), hD 2 3 (V 2),
    hD 2 1 (V 0), hD 3 1 (V 0), hD 3 2 (V 1)] <;> ring

include hD in
/-- TEXTBOOK. The curl of a derivative is the derivative of the curl. -/
theorem curl_D (a : Fin 4) (V : Fin 3 → A) (i : Fin 3) :
    curl D (fun j => D a (V j)) i = D a (curl D V i) := by
  fin_cases i <;> simp [curl, map_sub, hD 1 a, hD 2 a, hD 3 a]

/-- The curl of minus a field is minus its curl. -/
theorem curl_neg (V : Fin 3 → A) (i : Fin 3) :
    curl D (fun j => -V j) i = -curl D V i := by
  fin_cases i <;> simp [curl, map_neg] <;> ring

include hD in
/-- RULE. **Potentials give Maxwell.** The fields of potentials obeying the rule in time,
with the gauge condition, obey all four of Maxwell's equations. -/
theorem potentials_are_maxwell (Φ ρ : A) (Av J : Fin 3 → A)
    (hΦ : box D Φ = -ρ) (hA : ∀ i, box D (Av i) = -(J i)) (hg : D 0 Φ + div D Av = 0) :
    Maxwell D (E D Φ Av) (B D Av) ρ J :=
  ⟨gauss D hD Φ ρ Av hΦ hg, no_monopoles D hD Av, faraday D hD Φ Av,
    ampere_maxwell D hD Φ Av J hA hg⟩

include hD in
/-- RULE. **The two tables' difference obeys Maxwell.** Each table obeying the rule in time with
its own sources and gauge condition, the fields of the difference obey Maxwell's equations with
charge `σ₊ − σ₋` and current `j₊ − j₋`. -/
theorem difference_obeys_maxwell (Up Um σp σm : A) (Fp Fm jp jm : Fin 3 → A)
    (hUp : box D Up = -σp) (hUm : box D Um = -σm)
    (hFp : ∀ i, box D (Fp i) = -(jp i)) (hFm : ∀ i, box D (Fm i) = -(jm i))
    (hgp : D 0 Up + div D Fp = 0) (hgm : D 0 Um + div D Fm = 0) :
    Maxwell D (E D (Up - Um) (fun i => Fp i - Fm i)) (B D (fun i => Fp i - Fm i))
      (σp - σm) (fun i => jp i - jm i) :=
  let h := difference_rule D Up Um σp σm Fp Fm jp jm hUp hUm hFp hFm hgp hgm
  potentials_are_maxwell D hD _ _ _ _ h.1 h.2.1 h.2.2

include hD in
/-- TEXTBOOK. **Waves from Maxwell's equations alone.** With no charge and no current, every
component of `Ev` and of `Bv` has `box = 0`. -/
theorem maxwell_waves (Ev Bv : Fin 3 → A) (h : Maxwell D Ev Bv 0 0) (i : Fin 3) :
    box D (Ev i) = 0 ∧ box D (Bv i) = 0 := by
  have hF : curl D Ev = fun j => -(D 0 (Bv j)) := funext h.faraday
  have hA : curl D Bv = fun j => D 0 (Ev j) := funext fun j => by
    have := h.ampere j; simp only [Pi.zero_apply] at this; exact sub_eq_zero.mp this
  have cE := curl_curl D hD Ev i
  have cB := curl_curl D hD Bv i
  rw [hF, curl_neg, curl_D D hD, hA, h.gauss, map_zero] at cE
  rw [hA, curl_D D hD, hF, h.no_monopoles, map_zero] at cB
  unfold box S4 lap at *
  constructor
  · linear_combination cE
  · simp only [map_neg] at cB
    linear_combination cB

/-- The dot product of two space vectors. -/
def dotA (v w : Fin 3 → A) : A := v 0 * w 0 + v 1 * w 1 + v 2 * w 2

/-- TEXTBOOK. **Poynting: the field's energy is kept.** Twice the energy `Σ Evᵢ² + Σ Bvᵢ²`
changes in time by minus twice the divergence of `Ev × Bv`, less twice the work `Σ Jᵢ Evᵢ`. -/
theorem poynting (Ev Bv : Fin 3 → A) (ρ : A) (J : Fin 3 → A) (h : Maxwell D Ev Bv ρ J) :
    D 0 (dotA Ev Ev + dotA Bv Bv) + 2 * div D (cross Ev Bv) = -2 * dotA J Ev := by
  have a0 := h.ampere 0
  have a1 := h.ampere 1
  have a2 := h.ampere 2
  have f0 := h.faraday 0
  have f1 := h.faraday 1
  have f2 := h.faraday 2
  simp [curl] at a0 a1 a2 f0 f1 f2
  simp only [dotA, div, cross, map_add, map_sub, Derivation.leibniz, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [← a0, ← a1, ← a2]
  linear_combination 2 * Bv 0 * f0 + 2 * Bv 1 * f1 + 2 * Bv 2 * f2

/-- A pair of space vectors (in complex words, `E + iB`). -/
abbrev Pair (A : Type*) := (Fin 3 → A) × (Fin 3 → A)

/-- The quarter turn on pairs, `(X, Y) ↦ (−Y, X)`: multiplication by `i`. -/
def Jq (p : Pair A) : Pair A := (-p.2, p.1)

/-- Two quarter turns are minus one. -/
theorem Jq_Jq (p : Pair A) : Jq (Jq p) = -p := by
  simp [Jq]; rfl

/-- The curl of a pair, each part. -/
def curlP (p : Pair A) : Pair A := (curl D p.1, curl D p.2)

/-- The time change of a pair, each part. -/
def D0P (p : Pair A) : Pair A := (fun i => D 0 (p.1 i), fun i => D 0 (p.2 i))

/-- TEXTBOOK. **One equation.** With no current, `D₀ Ev = curl Bv` and `D₀ Bv = −curl Ev` hold
exactly when `D₀ (Ev, Bv) = −Jq (curl (Ev, Bv))`: for `F = E + iB`, `D₀ F = −i curl F`. -/
theorem one_equation (Ev Bv : Fin 3 → A) :
    ((∀ i, D 0 (Ev i) = curl D Bv i) ∧ (∀ i, D 0 (Bv i) = -curl D Ev i))
      ↔ D0P D (Ev, Bv) = -Jq (curlP D (Ev, Bv)) := by
  simp only [D0P, Jq, curlP, Prod.neg_mk, neg_neg, Prod.mk.injEq, funext_iff, Pi.neg_apply]

/-- TEXTBOOK. **Duality.** With no sources, `(Ev, Bv) ↦ (Bv, −Ev)` sends solutions of Maxwell's
equations to solutions. -/
theorem duality (Ev Bv : Fin 3 → A) (h : Maxwell D Ev Bv 0 0) :
    Maxwell D Bv (fun i => -Ev i) 0 0 := by
  refine ⟨h.no_monopoles, ?_, fun i => ?_, fun i => ?_⟩
  · have := h.gauss; simp only [div, map_neg] at this ⊢; linear_combination -this
  · have := h.ampere i; simp only [Pi.zero_apply] at this; rw [map_neg, neg_neg]
    linear_combination this
  · have := h.faraday i; rw [curl_neg, Pi.zero_apply]; linear_combination -this

include hD in
/-- TEXTBOOK. **Gauss from Ampère.** The divergence of `curl Bv − D₀ Ev = J` gives
`D₀ (div Ev) = −div J`. -/
theorem gauss_from_ampere (Ev Bv J : Fin 3 → A) (hA : ∀ i, curl D Bv i - D 0 (Ev i) = J i) :
    D 0 (div D Ev) = -div D J := by
  simp only [div]
  rw [← hA 0, ← hA 1, ← hA 2]
  simp [curl, map_sub, map_add, hD 1 0, hD 2 0, hD 3 0, hD 1 2, hD 1 3, hD 2 3]
  ring

include hD in
/-- TEXTBOOK. **Gauss's law, once true, stays true.** If charge is kept,
`D₀ ρ + div J = 0`, then `D₀ (div Ev − ρ) = 0`. -/
theorem gauss_kept (Ev Bv J : Fin 3 → A) (ρ : A) (hA : ∀ i, curl D Bv i - D 0 (Ev i) = J i)
    (hc : D 0 ρ + div D J = 0) : D 0 (div D Ev - ρ) = 0 := by
  rw [map_sub, gauss_from_ampere D hD Ev Bv J hA]
  linear_combination -hc

end PartA

/-! ## Part B: one plane wave -/

section PartB

/-- The dot product of two real space vectors. -/
def dot (v w : Fin 3 → ℝ) : ℝ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2

/-- TEXTBOOK. **The triple product.** `a × (b × c) = (a·c) b − (a·b) c`. -/
theorem triple (a b c : Fin 3 → ℝ) :
    cross a (cross b c) = dot a c • b - dot a b • c := by
  ext i; fin_cases i <;> simp [cross, dot] <;> ring

/-- The cross product takes a number out of its second place. -/
theorem cross_smul (a b : Fin 3 → ℝ) (r : ℝ) : cross a (r • b) = r • cross a b := by
  ext i; fin_cases i <;> simp [cross] <;> ring

/-- Maxwell's equations, with no sources, for the wave `E0 cos(k·x − w t)`,
`B0 cos(k·x − w t)`. -/
structure IsWave (k : Fin 3 → ℝ) (w : ℝ) (E0 B0 : Fin 3 → ℝ) : Prop where
  gaussE : dot k E0 = 0
  gaussB : dot k B0 = 0
  faraday : cross k E0 = w • B0
  ampere : cross k B0 = -w • E0

/-- RULE. **Light goes at speed one.** For a wave, `(w² − |k|²) • E0 = 0` and
`(w² − |k|²) • B0 = 0`; so a wave that is not nothing has `w² = |k|²`. -/
theorem light_speed_one (k : Fin 3 → ℝ) (w : ℝ) (E0 B0 : Fin 3 → ℝ) (h : IsWave k w E0 B0) :
    (w ^ 2 - dot k k) • E0 = 0 ∧ (w ^ 2 - dot k k) • B0 = 0 ∧
      (E0 ≠ 0 ∨ B0 ≠ 0 → w ^ 2 = dot k k) := by
  have tE := triple k k E0
  have tB := triple k k B0
  rw [h.faraday, cross_smul, h.ampere, h.gaussE, zero_smul, zero_sub, smul_smul] at tE
  rw [h.ampere, cross_smul, h.faraday, h.gaussB, zero_smul, zero_sub, smul_smul] at tB
  have hE : (w ^ 2 - dot k k) • E0 = 0 := by
    rw [sub_smul, show w ^ 2 = -(w * -w) by ring, neg_smul, tE, neg_neg, sub_self]
  have hB : (w ^ 2 - dot k k) • B0 = 0 := by
    rw [sub_smul, show w ^ 2 = -(-w * w) by ring, neg_smul, tB, neg_neg, sub_self]
  refine ⟨hE, hB, fun hne => ?_⟩
  rcases hne with hne | hne
  · exact sub_eq_zero.mp ((smul_eq_zero.mp hE).resolve_right hne)
  · exact sub_eq_zero.mp ((smul_eq_zero.mp hB).resolve_right hne)

/-- RULE. **Light swings across.** `E0` and `B0` are across `k` and across each other, and,
when `w ≠ 0`, of equal size. -/
theorem light_swings_across (k : Fin 3 → ℝ) (w : ℝ) (E0 B0 : Fin 3 → ℝ)
    (h : IsWave k w E0 B0) (hw : w ≠ 0) :
    dot k E0 = 0 ∧ dot k B0 = 0 ∧ dot E0 B0 = 0 ∧ dot E0 E0 = dot B0 B0 := by
  have c0 := congrFun h.faraday 0
  have c1 := congrFun h.faraday 1
  have c2 := congrFun h.faraday 2
  have d0 := congrFun h.ampere 0
  have d1 := congrFun h.ampere 1
  have d2 := congrFun h.ampere 2
  simp [cross] at c0 c1 c2 d0 d1 d2
  refine ⟨h.gaussE, h.gaussB, ?_, ?_⟩
  · have : w * dot E0 B0 = 0 := by
      simp only [dot]
      linear_combination (-(E0 0)) * c0 - E0 1 * c1 - E0 2 * c2
    exact (mul_eq_zero.mp this).resolve_left hw
  · have : w * (dot E0 E0 - dot B0 B0) = 0 := by
      simp only [dot]
      linear_combination E0 0 * d0 + E0 1 * d1 + E0 2 * d2 + B0 0 * c0 + B0 1 * c1
        + B0 2 * c2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw)

/-- RULE. **Two ways of swinging.** For `k = (0, 0, κ)`, `κ ≠ 0`, `w = κ`, the waves are exactly
`E0 = (a, b, 0)`, `B0 = (−b, a, 0)` for real `a`, `b`. -/
theorem two_ways_of_swinging (κ : ℝ) (hκ : κ ≠ 0) (E0 B0 : Fin 3 → ℝ) :
    IsWave ![0, 0, κ] κ E0 B0 ↔ ∃ a b : ℝ, E0 = ![a, b, 0] ∧ B0 = ![-b, a, 0] := by
  constructor
  · intro h
    have g1 := h.gaussE
    have g2 := h.gaussB
    have c0 := congrFun h.faraday 0
    have c1 := congrFun h.faraday 1
    simp [cross, dot] at g1 g2 c0 c1
    refine ⟨E0 0, E0 1, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [g1.resolve_left hκ]
    · have e0 : B0 0 = -E0 1 := by
        have := mul_left_cancel₀ hκ (show κ * B0 0 = κ * -E0 1 by linear_combination -c0)
        exact this
      have e1 : B0 1 = E0 0 := (c1.resolve_right hκ).symm
      ext i; fin_cases i <;> simp [e0, e1, g2.resolve_left hκ]
  · rintro ⟨a, b, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [dot]
    · simp [dot]
    · ext i; fin_cases i <;> simp [cross]
    · ext i; fin_cases i <;> simp [cross]

/-- RULE. **Energy flows along the wave.** For a wave with `w ≠ 0`,
`E0 × B0 = (|E0|² / w) • k`. -/
theorem energy_flows_along_k (k : Fin 3 → ℝ) (w : ℝ) (E0 B0 : Fin 3 → ℝ)
    (h : IsWave k w E0 B0) (hw : w ≠ 0) :
    cross E0 B0 = (dot E0 E0 / w) • k := by
  have t := triple E0 k E0
  have hk : dot E0 k = 0 := by rw [← h.gaussE]; simp only [dot]; ring
  rw [h.faraday, cross_smul, hk, zero_smul, sub_zero] at t
  rw [div_eq_inv_mul, mul_smul, ← t, smul_smul, inv_mul_cancel₀ hw, one_smul]

end PartB

end TopDown.Charge.LightWaves
