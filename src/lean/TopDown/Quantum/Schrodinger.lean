import TopDown.Quantum.DiracInField

/-!
# The slow part of a state: Schrödinger's equation with one term more (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-011, QUA-012
**Shows:**
- Formalises top-down statements including slow_core, slow_identity, slow_any, second_is_square, mass_twice, slow_in_field.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.Schrodinger

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The identity for the slow part, with what the step taken twice is left open: `Q` stands for
`(W − W⁻¹)² + 4 sin² E`. `c, s` are cosine and sine of the phase at rest, `c2, s2` of twice it. -/
theorem slow_core (W W' Q J : R) (c s c2 s2 : ℝ) (hWW' : W * W' = 1) (hW'W : W' * W = 1)
    (hsq : (W - W') * (W - W') = Q - (4 * s ^ 2) • (1 : R))
    (hJ : J * J = -1) (hJW : J * W = W * J) (hJW' : J * W' = W' * J)
    (hcs : c ^ 2 + s ^ 2 = 1) (hc2 : c2 = c ^ 2 - s ^ 2) (hs2 : s2 = 2 * c * s) :
    let V : R := (c • (1 : R) + s • J) * W
    let V' : R := (c • (1 : R) - s • J) * W'
    s2 • (J * (V * V - V' * V')) = c2 • (V * V + V' * V' - (2 : ℝ) • (1 : R)) - Q := by
  intro V V'
  -- the turn taken out, twice
  have hΩ : (c • (1 : R) + s • J) * (c • (1 : R) + s • J) = c2 • (1 : R) + s2 • J := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ, smul_neg]
    rw [hc2, hs2]; module
  have hΩb : (c • (1 : R) - s • J) * (c • (1 : R) - s • J) = c2 • (1 : R) - s2 • J := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ, smul_neg]
    rw [hc2, hs2]; module
  have h22 : c2 ^ 2 + s2 ^ 2 = 1 := by rw [hc2, hs2]; nlinarith [hcs]
  have hinv : (c2 • (1 : R) - s2 • J) * (c2 • (1 : R) + s2 • J) = 1 := by
    have e : (c2 • (1 : R) - s2 • J) * (c2 • (1 : R) + s2 • J) = (c2 * c2 + s2 * s2) • (1 : R) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ, smul_neg]
      module
    rw [e, show c2 * c2 + s2 * s2 = 1 by nlinarith [h22], one_smul]
  have hinv' : (c2 • (1 : R) + s2 • J) * (c2 • (1 : R) - s2 • J) = 1 := by
    have e : (c2 • (1 : R) + s2 • J) * (c2 • (1 : R) - s2 • J) = (c2 * c2 + s2 * s2) • (1 : R) := by
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ, smul_neg]
      module
    rw [e, show c2 * c2 + s2 * s2 = 1 by nlinarith [h22], one_smul]
  -- the phase passes the step
  have pW : W * (c • (1 : R) + s • J) = (c • (1 : R) + s • J) * W := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hJW]
  have pW' : W' * (c • (1 : R) - s • J) = (c • (1 : R) - s • J) * W' := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hJW']
  have hVV : V * V = (c2 • (1 : R) + s2 • J) * (W * W) := by
    show (c • (1 : R) + s • J) * W * ((c • (1 : R) + s • J) * W) = _
    rw [mul_assoc, ← mul_assoc W, pW, ← hΩ]
    simp only [mul_assoc]
  have hVV' : V' * V' = (c2 • (1 : R) - s2 • J) * (W' * W') := by
    show (c • (1 : R) - s • J) * W' * ((c • (1 : R) - s • J) * W') = _
    rw [mul_assoc, ← mul_assoc W', pW', ← hΩb]
    simp only [mul_assoc]
  have hW2 : W * W = (c2 • (1 : R) - s2 • J) * (V * V) := by
    rw [hVV, ← mul_assoc, hinv, one_mul]
  have hW2' : W' * W' = (c2 • (1 : R) + s2 • J) * (V' * V') := by
    rw [hVV', ← mul_assoc, hinv', one_mul]
  have hsum : W * W + W' * W' = Q - (4 * s ^ 2) • (1 : R) + (2 : ℝ) • (1 : R) := by
    have e : (W - W') * (W - W') = W * W + W' * W' - (2 : ℝ) • (1 : R) := by
      rw [sub_mul, mul_sub, mul_sub, hWW', hW'W, two_smul]; abel
    rw [← hsq, e]; abel
  rw [hW2, hW2'] at hsum
  simp only [sub_mul, add_mul, smul_mul_assoc, one_mul] at hsum
  have hc : c2 = 1 - 2 * s ^ 2 := by rw [hc2]; nlinarith [hcs]
  simp only [mul_sub]
  rw [hc] at hsum ⊢
  linear_combination (norm := module) -hsum

/-- **The identity for the slow part, in a uniform field.** With `(W − W⁻¹)² = γ²·D² − 4 sin² E`:
`sin 2E·J·(V² − V'²) = cos 2E·(V² + V'² − 2) − γ²·D²`. -/
theorem slow_identity (W W' D J : R) (γ c s c2 s2 : ℝ) (hWW' : W * W' = 1) (hW'W : W' * W = 1)
    (hsq : (W - W') * (W - W') = (γ ^ 2) • (D * D) - (4 * s ^ 2) • (1 : R))
    (hJ : J * J = -1) (hJW : J * W = W * J) (hJW' : J * W' = W' * J)
    (hcs : c ^ 2 + s ^ 2 = 1) (hc2 : c2 = c ^ 2 - s ^ 2) (hs2 : s2 = 2 * c * s) :
    let V : R := (c • (1 : R) + s • J) * W
    let V' : R := (c • (1 : R) - s • J) * W'
    s2 • (J * (V * V - V' * V')) = c2 • (V * V + V' * V' - (2 : ℝ) • (1 : R)) - (γ ^ 2) • (D * D) :=
  slow_core W W' ((γ ^ 2) • (D * D)) J c s c2 s2 hWW' hW'W hsq hJ hJW hJW' hcs hc2 hs2

/-- **The identity for the slow part, for any step in any field.** The phase taken out is the
same number at every site (the phase at rest far away); then
`sin 2E·J·(V² − V'²) = cos 2E·(V² + V'² − 2) − ((W − W⁻¹)² + 4 sin² E)`. -/
theorem slow_any (W W' J : R) (c s c2 s2 : ℝ) (hWW' : W * W' = 1) (hW'W : W' * W = 1)
    (hJ : J * J = -1) (hJW : J * W = W * J) (hJW' : J * W' = W' * J)
    (hcs : c ^ 2 + s ^ 2 = 1) (hc2 : c2 = c ^ 2 - s ^ 2) (hs2 : s2 = 2 * c * s) :
    let V : R := (c • (1 : R) + s • J) * W
    let V' : R := (c • (1 : R) - s • J) * W'
    s2 • (J * (V * V - V' * V')) = c2 • (V * V + V' * V' - (2 : ℝ) • (1 : R))
      - ((W - W') * (W - W') + (4 * s ^ 2) • (1 : R)) :=
  slow_core W W' ((W - W') * (W - W') + (4 * s ^ 2) • (1 : R)) J c s c2 s2 hWW' hW'W
    (by abel) hJ hJW hJW' hcs hc2 hs2

/-- **The extra term is the main term's own square.** For a step `V` with inverse `V'`:
the second difference `V² + V'² − 2` is `(V − V')²`, and the centred difference `V² − V'²` is
`(V − V')·(V + V')`. So the extra term of the slow part's equation is the square of what the main
term has once: it is small against the main term exactly where one step changes the slow part
little. -/
theorem second_is_square (V V' : R) (h1 : V * V' = 1) (h2 : V' * V = 1) :
    V * V + V' * V' - (2 : ℝ) • (1 : R) = (V - V') * (V - V')
      ∧ V * V - V' * V' = (V - V') * (V + V') := by
  constructor
  · rw [sub_mul, mul_sub, mul_sub, h1, h2, two_smul]; abel
  · rw [sub_mul, mul_add, mul_add, h1, h2]; abel

section InField

open TopDown.Quantum.DiracInField

variable (G : DiracInField.Field R)

/-- **The mass's term taken twice, in any field**: `(c_m S⁻¹ + S⁻¹ c_m)·Y`, twice, is minus
`(c_m S⁻¹ + S⁻¹ c_m)·(c_m S + S c_m)`: four products of the mass's coefficient at a site and at the
sites one move away. In a uniform field it is `−4 c_m²`. -/
theorem mass_twice :
    ((G.cm * G.S' + G.S' * G.cm) * G.Y) * ((G.cm * G.S' + G.S' * G.cm) * G.Y)
      = -((G.cm * G.S' + G.S' * G.cm) * (G.cm * G.S + G.S * G.cm)) := by
  have YS' : G.Y * G.S' = G.S * G.Y := by
    have := congrArg (fun z => G.S * z * G.S') G.YS
    simp only [← mul_assoc, G.SS', one_mul] at this
    rw [mul_assoc, mul_assoc, G.SS', mul_one] at this
    exact this.symm
  have yB : G.Y * (G.cm * G.S' + G.S' * G.cm) = (G.cm * G.S + G.S * G.cm) * G.Y := by
    have a1 : G.Y * (G.cm * G.S') = G.cm * G.S * G.Y := by
      rw [← mul_assoc, G.Ym, mul_assoc, YS', mul_assoc]
    have a2 : G.Y * (G.S' * G.cm) = G.S * G.cm * G.Y := by
      rw [← mul_assoc, YS', mul_assoc, G.Ym, mul_assoc]
    rw [mul_add, a1, a2, add_mul]
  calc ((G.cm * G.S' + G.S' * G.cm) * G.Y) * ((G.cm * G.S' + G.S' * G.cm) * G.Y)
      = (G.cm * G.S' + G.S' * G.cm) * (G.Y * (G.cm * G.S' + G.S' * G.cm)) * G.Y := by noncomm_ring
    _ = (G.cm * G.S' + G.S' * G.cm) * (G.cm * G.S + G.S * G.cm) * (G.Y * G.Y) := by
        rw [yB]; noncomm_ring
    _ = _ := by rw [G.YY]; noncomm_ring

/-- **The slow part in any field: Schrödinger's equation with a potential, and what else there
is.** Take out the phase at rest far away, `E`, the same at every site. Then

`sin 2E·J·(V² − V'²) = cos 2E·(V² + V'² − 2) − K·K + Pot − (K·M + M·K) − Rest`,

with `K = c₀S − S⁻¹c₀` the speed and momentum, `M` the mass's term,
`Pot = (c_m S⁻¹ + S⁻¹ c_m)(c_m S + S c_m) − 4 sin² E` the mass's coefficient squared at the site
and its neighbours less its value far away, and `Rest` the terms with the ruler's term `Ru`. -/
theorem slow_in_field (J : R) (c s c2 s2 : ℝ) (hJ : J * J = -1) (hJW : J * G.W = G.W * J)
    (hJW' : J * G.W' = G.W' * J) (hcs : c ^ 2 + s ^ 2 = 1) (hc2 : c2 = c ^ 2 - s ^ 2)
    (hs2 : s2 = 2 * c * s) :
    let V : R := (c • (1 : R) + s • J) * G.W
    let V' : R := (c • (1 : R) - s • J) * G.W'
    let K : R := G.c0 * G.S - G.S' * G.c0
    let M : R := (G.cm * G.S' + G.S' * G.cm) * G.Y
    let Ru : R := (G.cd * G.S' + G.S' * G.cd) * G.X
    let Pot : R := (G.cm * G.S' + G.S' * G.cm) * (G.cm * G.S + G.S * G.cm) - (4 * s ^ 2) • (1 : R)
    s2 • (J * (V * V - V' * V')) = c2 • (V * V + V' * V' - (2 : ℝ) • (1 : R))
      - K * K + Pot - (K * M + M * K) - ((K + M) * Ru + Ru * (K + M) + Ru * Ru) := by
  intro V V' K M Ru Pot
  have h := slow_any G.W G.W' J c s c2 s2 G.W_W' G.W'_W hJ hJW hJW' hcs hc2 hs2
  have e : G.W - G.W' = K + M + Ru := G.step_in_field
  have hM : M * M = -((G.cm * G.S' + G.S' * G.cm) * (G.cm * G.S + G.S * G.cm)) := mass_twice G
  have hsq : (G.W - G.W') * (G.W - G.W') = K * K + M * M + (K * M + M * K)
      + ((K + M) * Ru + Ru * (K + M) + Ru * Ru) := by rw [e]; noncomm_ring
  simp only at h
  rw [h, hsq, hM]
  show _ = c2 • (V * V + V' * V' - (2 : ℝ) • (1 : R)) - K * K
      + ((G.cm * G.S' + G.S' * G.cm) * (G.cm * G.S + G.S * G.cm) - (4 * s ^ 2) • (1 : R))
      - (K * M + M * K) - ((K + M) * Ru + Ru * (K + M) + Ru * Ru)
  abel

end InField

end TopDown.Quantum.Schrodinger
