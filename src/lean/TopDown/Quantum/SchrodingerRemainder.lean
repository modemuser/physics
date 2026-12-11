import TopDown.Quantum.Schrodinger

/-!
# How far the slow part is from Schrödinger's equation (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-026, BOD-053, QUA-012, QUA-014
**Shows:**
- Formalises top-down statements including cross_as_commutators, pot_as_site, remainder_identity, schrodinger_remainder, rest_sq_slope, newton_weight.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.SchrodingerRemainder

open TopDown.Quantum.DiracInField TopDown.Quantum.Schrodinger

section Cross

variable {R : Type*} [Ring R] (G : DiracInField.Field R)

set_option linter.unusedSimpArgs false in
/-- **The mixed term is made of the mass's coefficient taken past the move.** -/
theorem cross_as_commutators (Γ Γ' : R) (hΓ : G.S * G.cm = G.cm * G.S + Γ)
    (hΓ' : G.S' * G.cm = G.cm * G.S' + Γ') :
    (G.c0 * G.S - G.S' * G.c0) * ((G.cm * G.S' + G.S' * G.cm) * G.Y)
        + ((G.cm * G.S' + G.S' * G.cm) * G.Y) * (G.c0 * G.S - G.S' * G.c0)
      = ((G.c0 * Γ * G.S' - Γ' * G.c0 * G.S') + (G.c0 * Γ * G.S' - Γ' * G.c0 * G.S')
          + (G.c0 * G.S - G.S' * G.c0) * Γ' + Γ' * (G.c0 * G.S' - G.S * G.c0)) * G.Y := by
  have YS' : G.Y * G.S' = G.S * G.Y := by
    have := congrArg (fun z => G.S * z * G.S') G.YS
    simp only [← mul_assoc, G.SS', one_mul] at this
    rw [mul_assoc, mul_assoc, G.SS', mul_one] at this
    exact this.symm
  have yK : G.Y * (G.c0 * G.S - G.S' * G.c0) = (G.c0 * G.S' - G.S * G.c0) * G.Y := by
    have a1 : G.Y * (G.c0 * G.S) = G.c0 * G.S' * G.Y := by
      rw [← mul_assoc, G.Y0, mul_assoc, G.YS, mul_assoc]
    have a2 : G.Y * (G.S' * G.c0) = G.S * G.c0 * G.Y := by
      rw [← mul_assoc, YS', mul_assoc, G.Y0, mul_assoc]
    rw [mul_sub, a1, a2, sub_mul]
  -- without Y: a statement about the coefficients and the move
  have core : (G.c0 * G.S - G.S' * G.c0) * (G.cm * G.S' + G.S' * G.cm)
        + (G.cm * G.S' + G.S' * G.cm) * (G.c0 * G.S' - G.S * G.c0)
      = (G.c0 * Γ * G.S' - Γ' * G.c0 * G.S') + (G.c0 * Γ * G.S' - Γ' * G.c0 * G.S')
          + (G.c0 * G.S - G.S' * G.c0) * Γ' + Γ' * (G.c0 * G.S' - G.S * G.c0) := by
    have r1 : ∀ w : R, G.S * (G.cm * w) = G.cm * (G.S * w) + Γ * w := fun w => by
      rw [← mul_assoc, hΓ, add_mul, mul_assoc]
    have r2 : ∀ w : R, G.S' * (G.cm * w) = G.cm * (G.S' * w) + Γ' * w := fun w => by
      rw [← mul_assoc, hΓ', add_mul, mul_assoc]
    have r3 : ∀ w : R, G.c0 * (G.cm * w) = G.cm * (G.c0 * w) := fun w => by
      rw [← mul_assoc, ← G.m0, mul_assoc]
    have r4 : G.c0 * G.cm = G.cm * G.c0 := G.m0.symm
    have r5 : ∀ w : R, G.S * (G.S' * w) = w := fun w => by rw [← mul_assoc, G.SS', one_mul]
    have r6 : ∀ w : R, G.S' * (G.S * w) = w := fun w => by rw [← mul_assoc, G.S'S, one_mul]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, r1, r2, r3, r4, r5, r6, hΓ, hΓ',
      G.SS', G.S'S, mul_one]
    abel
  calc (G.c0 * G.S - G.S' * G.c0) * ((G.cm * G.S' + G.S' * G.cm) * G.Y)
        + ((G.cm * G.S' + G.S' * G.cm) * G.Y) * (G.c0 * G.S - G.S' * G.c0)
      = ((G.c0 * G.S - G.S' * G.c0) * (G.cm * G.S' + G.S' * G.cm)) * G.Y
        + (G.cm * G.S' + G.S' * G.cm) * (G.Y * (G.c0 * G.S - G.S' * G.c0)) := by noncomm_ring
    _ = ((G.c0 * G.S - G.S' * G.c0) * (G.cm * G.S' + G.S' * G.cm)
        + (G.cm * G.S' + G.S' * G.cm) * (G.c0 * G.S' - G.S * G.c0)) * G.Y := by
        rw [yK]; noncomm_ring
    _ = _ := by rw [core]

set_option linter.unusedSimpArgs false in
/-- **The potential term is a number at the sites, and the mass's coefficient past the move.**
`(c_m S⁻¹ + S⁻¹ c_m)(c_m S + S c_m)` is four times `c_m²` plus terms that each hold `Γ'` or `Γ`. -/
theorem pot_as_site (Γ Γ' : R) (hΓ : G.S * G.cm = G.cm * G.S + Γ)
    (hΓ' : G.S' * G.cm = G.cm * G.S' + Γ') :
    (G.cm * G.S' + G.S' * G.cm) * (G.cm * G.S + G.S * G.cm)
      = (G.cm * G.cm + G.cm * G.cm + G.cm * G.cm + G.cm * G.cm)
        + (G.cm * Γ' * G.S + G.cm * Γ' * G.S + G.cm * Γ' * G.S + G.cm * Γ' * G.S
          + Γ' * G.cm * G.S + Γ' * G.cm * G.S + G.cm * G.S' * Γ + G.cm * G.S' * Γ + Γ' * Γ) := by
  have r1 : ∀ w : R, G.S * (G.cm * w) = G.cm * (G.S * w) + Γ * w := fun w => by
    rw [← mul_assoc, hΓ, add_mul, mul_assoc]
  have r2 : ∀ w : R, G.S' * (G.cm * w) = G.cm * (G.S' * w) + Γ' * w := fun w => by
    rw [← mul_assoc, hΓ', add_mul, mul_assoc]
  have r5 : ∀ w : R, G.S * (G.S' * w) = w := fun w => by rw [← mul_assoc, G.SS', one_mul]
  have r6 : ∀ w : R, G.S' * (G.S * w) = w := fun w => by rw [← mul_assoc, G.S'S, one_mul]
  simp only [mul_add, add_mul, mul_assoc, r1, r2, r5, r6, hΓ, hΓ', G.SS', G.S'S, mul_one]
  abel

end Cross

section Identity

variable {R : Type*} [Ring R] [Algebra ℝ R] (G : DiracInField.Field R)

/-- **What is left of the slow part's equation, as an identity**: the difference between its
centred difference in time and "energy of motion plus potential" is the second difference in
time, the mixed term and the terms with the ruler's term. -/
theorem remainder_identity (J : R) (c s c2 s2 : ℝ)
    (hJ : J * J = -1) (hJW : J * G.W = G.W * J) (hJW' : J * G.W' = G.W' * J)
    (hcs : c ^ 2 + s ^ 2 = 1) (hc2 : c2 = c ^ 2 - s ^ 2) (hs2 : s2 = 2 * c * s) :
    let V : R := (c • (1 : R) + s • J) * G.W
    let V' : R := (c • (1 : R) - s • J) * G.W'
    let K : R := G.c0 * G.S - G.S' * G.c0
    let M : R := (G.cm * G.S' + G.S' * G.cm) * G.Y
    let Ru : R := (G.cd * G.S' + G.S' * G.cd) * G.X
    let Pot : R := (G.cm * G.S' + G.S' * G.cm) * (G.cm * G.S + G.S * G.cm) - (4 * s ^ 2) • (1 : R)
    s2 • (J * (V * V - V' * V')) - (-(K * K) + Pot)
      = c2 • ((V - V') * (V - V')) - (K * M + M * K) - ((K + M) * Ru + Ru * (K + M) + Ru * Ru) := by
  intro V V' K M Ru Pot
  -- the identity
  have hV : V * V' = 1 := by
    have h1 : (c • (1 : R) + s • J) * (c • (1 : R) - s • J) = 1 := by
      have e : (c • (1 : R) + s • J) * (c • (1 : R) - s • J) = (c * c + s * s) • (1 : R) := by
        simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ, smul_neg]
        module
      rw [e, show c * c + s * s = 1 by nlinarith [hcs], one_smul]
    have pW : G.W * (c • (1 : R) - s • J) = (c • (1 : R) - s • J) * G.W := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hJW]
    show (c • (1 : R) + s • J) * G.W * ((c • (1 : R) - s • J) * G.W') = 1
    rw [mul_assoc, ← mul_assoc G.W, pW, mul_assoc, G.W_W', mul_one, h1]
  have hV' : V' * V = 1 := by
    have h1 : (c • (1 : R) - s • J) * (c • (1 : R) + s • J) = 1 := by
      have e : (c • (1 : R) - s • J) * (c • (1 : R) + s • J) = (c * c + s * s) • (1 : R) := by
        simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ, smul_neg]
        module
      rw [e, show c * c + s * s = 1 by nlinarith [hcs], one_smul]
    have pW : G.W' * (c • (1 : R) + s • J) = (c • (1 : R) + s • J) * G.W' := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hJW']
    show (c • (1 : R) - s • J) * G.W' * ((c • (1 : R) + s • J) * G.W) = 1
    rw [mul_assoc, ← mul_assoc G.W', pW, mul_assoc, G.W'_W, mul_one, h1]
  have id1 := slow_in_field G J c s c2 s2 hJ hJW hJW' hcs hc2 hs2
  have sq := (second_is_square V V' hV hV').1
  have e : s2 • (J * (V * V - V' * V')) - (-(K * K) + Pot)
      = c2 • ((V - V') * (V - V')) - (K * M + M * K) - ((K + M) * Ru + Ru * (K + M) + Ru * Ru) := by
    simp only at id1
    rw [id1, ← sq]
    module
  exact e

end Identity

section Bound

variable {R : Type*} [SeminormedRing R] [NormedAlgebra ℝ R] (G : DiracInField.Field R)

/-- **How far the slow part is from Schrödinger's equation.** -/
theorem schrodinger_remainder (J Γ Γ' : R) (c s c2 s2 η r : ℝ)
    (hJ : J * J = -1) (hJW : J * G.W = G.W * J) (hJW' : J * G.W' = G.W' * J)
    (hcs : c ^ 2 + s ^ 2 = 1) (hc2 : c2 = c ^ 2 - s ^ 2) (hs2 : s2 = 2 * c * s)
    (hΓ : G.S * G.cm = G.cm * G.S + Γ) (hΓ' : G.S' * G.cm = G.cm * G.S' + Γ')
    (nS : ‖G.S‖ ≤ 1) (nS' : ‖G.S'‖ ≤ 1) (nY : ‖G.Y‖ ≤ 1) (n0 : ‖G.c0‖ ≤ 1) (nm : ‖G.cm‖ ≤ 1)
    (nΓ : ‖Γ‖ ≤ η) (nΓ' : ‖Γ'‖ ≤ η)
    (nR : ‖(G.cd * G.S' + G.S' * G.cd) * G.X‖ ≤ r) :
    let V : R := (c • (1 : R) + s • J) * G.W
    let V' : R := (c • (1 : R) - s • J) * G.W'
    let K : R := G.c0 * G.S - G.S' * G.c0
    let Pot : R := (G.cm * G.S' + G.S' * G.cm) * (G.cm * G.S + G.S * G.cm) - (4 * s ^ 2) • (1 : R)
    ‖s2 • (J * (V * V - V' * V')) - (-(K * K) + Pot)‖
      ≤ |c2| * ‖(V - V') * (V - V')‖ + 8 * η + (8 * r + r ^ 2) := by
  intro V V' K Pot
  set M : R := (G.cm * G.S' + G.S' * G.cm) * G.Y with hM
  set Ru : R := (G.cd * G.S' + G.S' * G.cd) * G.X with hRu
  have hη : 0 ≤ η := le_trans (norm_nonneg _) nΓ
  have hr : 0 ≤ r := le_trans (norm_nonneg _) nR
  -- the identity
  have hV : V * V' = 1 := by
    have h1 : (c • (1 : R) + s • J) * (c • (1 : R) - s • J) = 1 := by
      have e : (c • (1 : R) + s • J) * (c • (1 : R) - s • J) = (c * c + s * s) • (1 : R) := by
        simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ, smul_neg]
        module
      rw [e, show c * c + s * s = 1 by nlinarith [hcs], one_smul]
    have pW : G.W * (c • (1 : R) - s • J) = (c • (1 : R) - s • J) * G.W := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hJW]
    show (c • (1 : R) + s • J) * G.W * ((c • (1 : R) - s • J) * G.W') = 1
    rw [mul_assoc, ← mul_assoc G.W, pW, mul_assoc, G.W_W', mul_one, h1]
  have hV' : V' * V = 1 := by
    have h1 : (c • (1 : R) - s • J) * (c • (1 : R) + s • J) = 1 := by
      have e : (c • (1 : R) - s • J) * (c • (1 : R) + s • J) = (c * c + s * s) • (1 : R) := by
        simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ, smul_neg]
        module
      rw [e, show c * c + s * s = 1 by nlinarith [hcs], one_smul]
    have pW : G.W' * (c • (1 : R) + s • J) = (c • (1 : R) + s • J) * G.W' := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hJW']
    show (c • (1 : R) - s • J) * G.W' * ((c • (1 : R) + s • J) * G.W) = 1
    rw [mul_assoc, ← mul_assoc G.W', pW, mul_assoc, G.W'_W, mul_one, h1]
  have id1 := slow_in_field G J c s c2 s2 hJ hJW hJW' hcs hc2 hs2
  have sq := (second_is_square V V' hV hV').1
  have e : s2 • (J * (V * V - V' * V')) - (-(K * K) + Pot)
      = c2 • ((V - V') * (V - V')) - (K * M + M * K) - ((K + M) * Ru + Ru * (K + M) + Ru * Ru) := by
    simp only at id1
    rw [id1, ← sq]
    module
  -- sizes
  have nK : ‖K‖ ≤ 2 := by
    calc ‖G.c0 * G.S - G.S' * G.c0‖ ≤ ‖G.c0 * G.S‖ + ‖G.S' * G.c0‖ := norm_sub_le _ _
      _ ≤ ‖G.c0‖ * ‖G.S‖ + ‖G.S'‖ * ‖G.c0‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * 1 + 1 * 1 := by gcongr
      _ = 2 := by norm_num
  have nK2 : ‖G.c0 * G.S' - G.S * G.c0‖ ≤ 2 := by
    calc ‖G.c0 * G.S' - G.S * G.c0‖ ≤ ‖G.c0 * G.S'‖ + ‖G.S * G.c0‖ := norm_sub_le _ _
      _ ≤ ‖G.c0‖ * ‖G.S'‖ + ‖G.S‖ * ‖G.c0‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * 1 + 1 * 1 := by gcongr
      _ = 2 := by norm_num
  have nM : ‖M‖ ≤ 2 := by
    calc ‖(G.cm * G.S' + G.S' * G.cm) * G.Y‖ ≤ ‖G.cm * G.S' + G.S' * G.cm‖ * ‖G.Y‖ := norm_mul_le _ _
      _ ≤ (‖G.cm‖ * ‖G.S'‖ + ‖G.S'‖ * ‖G.cm‖) * ‖G.Y‖ := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (1 * 1 + 1 * 1) * 1 := by gcongr
      _ = 2 := by norm_num
  have nT : ‖G.c0 * Γ * G.S' - Γ' * G.c0 * G.S'‖ ≤ 2 * η := by
    calc ‖G.c0 * Γ * G.S' - Γ' * G.c0 * G.S'‖ ≤ ‖G.c0 * Γ * G.S'‖ + ‖Γ' * G.c0 * G.S'‖ :=
          norm_sub_le _ _
      _ ≤ ‖G.c0‖ * ‖Γ‖ * ‖G.S'‖ + ‖Γ'‖ * ‖G.c0‖ * ‖G.S'‖ :=
          add_le_add ((norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _))
            ((norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _))
      _ ≤ 1 * η * 1 + η * 1 * 1 := by gcongr
      _ = 2 * η := by ring
  have nX : ‖K * M + M * K‖ ≤ 8 * η := by
    have hx : K * M + M * K = ((G.c0 * Γ * G.S' - Γ' * G.c0 * G.S')
        + (G.c0 * Γ * G.S' - Γ' * G.c0 * G.S') + K * Γ' + Γ' * (G.c0 * G.S' - G.S * G.c0)) * G.Y :=
      cross_as_commutators G Γ Γ' hΓ hΓ'
    rw [hx]
    calc ‖((G.c0 * Γ * G.S' - Γ' * G.c0 * G.S') + (G.c0 * Γ * G.S' - Γ' * G.c0 * G.S') + K * Γ'
          + Γ' * (G.c0 * G.S' - G.S * G.c0)) * G.Y‖
        ≤ ‖(G.c0 * Γ * G.S' - Γ' * G.c0 * G.S') + (G.c0 * Γ * G.S' - Γ' * G.c0 * G.S') + K * Γ'
          + Γ' * (G.c0 * G.S' - G.S * G.c0)‖ * ‖G.Y‖ := norm_mul_le _ _
      _ ≤ (2 * η + 2 * η + 2 * η + η * 2) * 1 := by
          gcongr
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add nT nT)) ?_)) ?_)
          · exact (norm_mul_le _ _).trans (by gcongr)
          · exact (norm_mul_le _ _).trans (by gcongr)
      _ = 8 * η := by ring
  have nRest : ‖(K + M) * Ru + Ru * (K + M) + Ru * Ru‖ ≤ 8 * r + r ^ 2 := by
    have nKM : ‖K + M‖ ≤ 4 := (norm_add_le _ _).trans (by linarith)
    calc ‖(K + M) * Ru + Ru * (K + M) + Ru * Ru‖
        ≤ ‖K + M‖ * ‖Ru‖ + ‖Ru‖ * ‖K + M‖ + ‖Ru‖ * ‖Ru‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _))
      _ ≤ 4 * r + r * 4 + r * r := by gcongr
      _ = 8 * r + r ^ 2 := by ring
  rw [e]
  calc ‖c2 • ((V - V') * (V - V')) - (K * M + M * K)
        - ((K + M) * Ru + Ru * (K + M) + Ru * Ru)‖
      ≤ ‖c2 • ((V - V') * (V - V'))‖ + ‖K * M + M * K‖
        + ‖(K + M) * Ru + Ru * (K + M) + Ru * Ru‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ |c2| * ‖(V - V') * (V - V')‖ + 8 * η + (8 * r + r ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (add_le_add le_rfl nX) nRest

end Bound

section Newton

open Real

/-- **The slope of the potential in the field.** The mass's coefficient is `sin E_r = (N/L)·sin(m L)`
with the clock `N = (1 − U/2)/(1 + U/2)` and the ruler `L = (1 + U/2)²`. Its square has, at no
field, the slope `2 sin m·(m cos m − 2 sin m)` in `U`. -/
theorem rest_sq_slope (m : ℝ) :
    HasDerivAt (fun U : ℝ => ((1 - U / 2) / (1 + U / 2) ^ 3 * sin (m * (1 + U / 2) ^ 2)) ^ 2)
      (2 * sin m * (m * cos m - 2 * sin m)) 0 := by
  have hid : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
  have hp : HasDerivAt (fun u : ℝ => 1 + u / 2) (1 / 2) 0 := hid.const_add 1
  have hq : HasDerivAt (fun u : ℝ => 1 - u / 2) (-(1 / 2)) 0 := hid.const_sub 1
  have hg := hq.div (hp.pow 3) (by norm_num)
  have hin : HasDerivAt (fun u : ℝ => m * (1 + u / 2) ^ 2) (m * (2 * (1 + (0 : ℝ) / 2) ^ 1 * (1 / 2))) 0 := by
    have := (hp.pow 2).const_mul m
    simpa using this
  have hsin := (hasDerivAt_sin (m * (1 + (0 : ℝ) / 2) ^ 2)).comp 0 hin
  have hf := (hg.mul hsin).pow 2
  convert hf using 1
  · funext U
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply]
  · norm_num
    left
    ring

/-- That slope is `sin 2m·(m − 2 tan m)`: so the potential term over `4 sin 2E`, which is the
potential energy in Schrödinger's equation, has the slope `−(2 tan m − m)` in the field: Newton's
`−m` for a small mass, and the lattice's weight for a heavy one. -/
theorem newton_weight (m : ℝ) (hc : cos m ≠ 0) :
    2 * sin m * (m * cos m - 2 * sin m) = sin (2 * m) * (m - 2 * tan m) := by
  rw [sin_two_mul, tan_eq_sin_div_cos]
  field_simp

/-- **The inertial mass of the body at no field is `tan m`.** `Schrodinger.motion_exact` gives the energy
of motion `P²/2M` with `M = sin 2E_r/(2 cos² θ cos² μ)`; at no field `θ = 0`, `E_r = μ = m`. -/
theorem inertial_mass (m : ℝ) (hc : cos m ≠ 0) : sin (2 * m) / (2 * cos m ^ 2) = tan m := by
  rw [sin_two_mul, tan_eq_sin_div_cos]
  field_simp

/-- **Weight over inertial mass.** The weight of the potential is `2 tan m − m`
(`newton_weight`), the inertial mass `tan m`: their ratio is `2 − m·cot m`. -/
theorem fall_ratio (m : ℝ) (hs : sin m ≠ 0) (hc : cos m ≠ 0) :
    (2 * tan m - m) / tan m = 2 - m * (cos m / sin m) := by
  rw [tan_eq_sin_div_cos]
  field_simp

/-- **Newton's law with one mass on both sides, up to the mass's angle squared.** For a mass
angle `0 < m ≤ 1` the ratio of weight to inertial mass lies between `1` and `1 + m²/2`. It is one
only in the limit of a small angle. -/
theorem fall_ratio_bounds (m : ℝ) (h0 : 0 < m) (h1 : m ≤ 1) :
    1 ≤ 2 - m * (cos m / sin m) ∧ 2 - m * (cos m / sin m) ≤ 1 + m ^ 2 / 2 := by
  have hpi : m < π / 2 := by linarith [pi_gt_three]
  have hsin : 0 < sin m := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_gt_three])
  have hcos : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  have htan : m < tan m := lt_tan h0 hpi
  have a1 : m * cos m < sin m := by
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
    exact htan
  have a2 : (1 - m ^ 2 / 2) * sin m ≤ m * cos m := by
    have c1 : 1 - m ^ 2 / 2 ≤ cos m := one_sub_sq_div_two_le_cos
    have c2 : sin m ≤ m := sin_le h0.le
    have c3 : 0 ≤ 1 - m ^ 2 / 2 := by nlinarith
    nlinarith
  have e : m * (cos m / sin m) = m * cos m / sin m := by ring
  rw [e]
  constructor
  · have : m * cos m / sin m ≤ 1 := by rw [div_le_one hsin]; exact a1.le
    linarith
  · have : 1 - m ^ 2 / 2 ≤ m * cos m / sin m := by rw [le_div_iff₀ hsin]; exact a2
    linarith

/-- For one part with a mass angle `0 < m ≤ μ ≤ 1`: its weight `2 tan m − m` lies between its
inertial mass `tan m` and `(1 + μ²/2)` times it, and the inertial mass is positive. -/
theorem part_bounds (m μ : ℝ) (h0 : 0 < m) (hμ : m ≤ μ) (h1 : μ ≤ 1) :
    0 < tan m ∧ tan m ≤ 2 * tan m - m ∧ 2 * tan m - m ≤ (1 + μ ^ 2 / 2) * tan m := by
  have hpi : m < π / 2 := by linarith [pi_gt_three]
  have hsin : 0 < sin m := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_gt_three])
  have hcos : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  have ht : 0 < tan m := tan_pos_of_pos_of_lt_pi_div_two h0 hpi
  have hr := fall_ratio m hsin.ne' hcos.ne'
  obtain ⟨b1, b2⟩ := fall_ratio_bounds m h0 (hμ.trans h1)
  rw [← hr] at b1 b2
  rw [le_div_iff₀ ht] at b1
  rw [div_le_iff₀ ht] at b2
  refine ⟨ht, by linarith, ?_⟩
  have : m ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ h0.le hμ 2
  nlinarith

/-- **A body of many parts.** Let a body be made of parts with mass angles `m i`, each between
`0` and `μ ≤ 1`, that move together, so that their weights add and their inertial masses add.
Then the ratio of its weight to its inertial mass lies between `1` and `1 + μ²/2`, with `μ` the
largest angle of a part, however large the body. -/
theorem composite_fall {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (m : ι → ℝ) (μ : ℝ)
    (h0 : ∀ i ∈ s, 0 < m i) (hμ : ∀ i ∈ s, m i ≤ μ) (h1 : μ ≤ 1) :
    1 ≤ (∑ i ∈ s, (2 * tan (m i) - m i)) / (∑ i ∈ s, tan (m i))
      ∧ (∑ i ∈ s, (2 * tan (m i) - m i)) / (∑ i ∈ s, tan (m i)) ≤ 1 + μ ^ 2 / 2 := by
  have hpos : 0 < ∑ i ∈ s, tan (m i) :=
    Finset.sum_pos (fun i hi => (part_bounds (m i) μ (h0 i hi) (hμ i hi) h1).1) hs
  constructor
  · rw [le_div_iff₀ hpos, one_mul]
    exact Finset.sum_le_sum fun i hi => (part_bounds (m i) μ (h0 i hi) (hμ i hi) h1).2.1
  · rw [div_le_iff₀ hpos, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (part_bounds (m i) μ (h0 i hi) (hμ i hi) h1).2.2

/-- **Equal parts.** A body of total mass angle `M ≤ 1` in `n` equal parts has the ratio at most
`1 + (M/n)²/2`: the departure from Newton's law falls as the square of the number of parts. -/
theorem equal_parts (M : ℝ) (n : ℕ) (hn : 0 < n) (hM0 : 0 < M) (hM1 : M ≤ 1) :
    1 ≤ 2 - (M / n) * (cos (M / n) / sin (M / n))
      ∧ 2 - (M / n) * (cos (M / n) / sin (M / n)) ≤ 1 + (M / n) ^ 2 / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < M / n := div_pos hM0 (by linarith)
  have h1 : M / n ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  exact fall_ratio_bounds (M / n) h0 h1

end Newton

end TopDown.Quantum.SchrodingerRemainder
