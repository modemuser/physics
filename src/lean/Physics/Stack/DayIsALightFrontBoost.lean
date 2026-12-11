import Mathlib
import Physics.Billiard.WebMotion

/-!
# The day on the web is a light-front boost

**Records:** CRY-836
**Shows:**
- `Tday norm half`: `q8 Tday = 30 ∧ ((q8 Tday : ℤ) / 2) = 15`.
- `day9_light_front_coords`: exact `(x, L, f)` coordinate map of `day9 v` with `q8 Tday / 2 = 15`.
- `day9_preserves_web_form`, `day9_preserves_form`: exact invariance of `q8 x - 2 * L * f`, `nrm`, `M2`, and `form` under `day9` (and `shiftBy_preserves_web_form`, `shiftBy_preserves_form` for arbitrary `u : Fin 8 → ℤ`).
- `shiftBy_Tday_mul_coords`, `shiftBy_Tday_group_law`, `day9_pow_eq_shiftBy`, `day9_pow_light_front`: exact multi-day boost coordinates, `ℤ`-group law, `M_dayStep ^ (30 * k)` identification for `k : ℕ`, and invariance.
- `day_is_a_light_front_boost`: collecting theorem.
**Does not show:**
- That `(x, L, f)` are physical transverse momentum, plus-momentum, and minus-momentum `(p_⊥, p_+, p_-)`, or that `Tday` is a physical boost velocity (`CRY-831` interpretation).
- The E12 walk comparison (parity mismatch with 30 walk hops) and frame-sum decompositions of `CRY-831`.
- Why the bipartite 9-mirror step `M_dayStep = M_G9 * M_F` is singled out among Coxeter orders. No external assumptions (unconditional theorems on `Storeys.WebMotion` and `Storeys.Ten`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.DayIsALightFrontBoost

open Matrix Physics.Billiard.Ten Physics.Billiard.WebMotion

/-- One 9-mirror day on E10 (`30` double half-steps `M_dayStep = M_G9 * M_F`). -/
abbrev day9 (v : Fin 10 → ℤ) : Fin 10 → ℤ := (M_dayStep ^ 30) *ᵥ v

/-! ## 1. Norm of `Tday` and basic `pair8` / `q8` scaling helpers -/

/-- `Tday` has `E8` squared length `30` and half-square `15`. -/
theorem Tday_norm_half : q8 Tday = 30 ∧ ((q8 Tday : ℤ) / 2) = 15 := by
  refine ⟨q8_Tday, ?_⟩
  rw [q8_Tday]
  norm_num

theorem pair8_zero_right (x : Fin 8 → ℤ) : pair8 x 0 = 0 := by
  simp [pair8, E8lit, Matrix.mulVec, dotProduct]

theorem pair8_smul_right (k : ℤ) (x u : Fin 8 → ℤ) : pair8 x (k • u) = k * pair8 x u := by
  simp [pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem pair8_smul_left (k : ℤ) (x u : Fin 8 → ℤ) : pair8 (k • x) u = k * pair8 x u := by
  rw [pair8_symm, pair8_smul_right, pair8_symm]

theorem q8_smul (k : ℤ) (u : Fin 8 → ℤ) : q8 (k • u) = k ^ 2 * q8 u := by
  have h := q8_add_smul k 0 u 0
  simpa using h

theorem q8_smul_half (k : ℤ) (u : Fin 8 → ℤ) : q8 (k • u) / 2 = k ^ 2 * (q8 u / 2) := by
  have hu : 2 * (q8 u / 2) = q8 u := Int.mul_ediv_cancel' (q8_even u)
  have hku : 2 * (q8 (k • u) / 2) = q8 (k • u) := Int.mul_ediv_cancel' (q8_even (k • u))
  have hq : q8 (k • u) = k ^ 2 * q8 u := q8_smul k u
  have h2 : 2 * (q8 (k • u) / 2) = 2 * (k ^ 2 * (q8 u / 2)) := by
    calc 2 * (q8 (k • u) / 2) = q8 (k • u) := hku
      _ = k ^ 2 * q8 u := hq
      _ = k ^ 2 * (2 * (q8 u / 2)) := by rw [hu]
      _ = 2 * (k ^ 2 * (q8 u / 2)) := by ring
  omega

/-! ## 2. Coordinate form and invariance of a single 9-mirror day -/

/-- Coordinate action of `shiftBy u` in `(xpart, level, frame)` coordinates. -/
theorem shiftBy_coords (u : Fin 8 → ℤ) (v : Fin 10 → ℤ) :
    (xpart (shiftBy u v), level (shiftBy u v), frame (shiftBy u v)) =
      (xpart v + level v • u, level v,
        frame v + pair8 (xpart v) u + (q8 u / 2) * level v) := by
  unfold shiftBy
  rw [xpart_ofWeb, level_ofWeb, frame_ofWeb]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ring

/-- Explicit coordinate form of `day9 v = (M_dayStep ^ 30) *ᵥ v` with `q8 Tday / 2 = 15`. -/
theorem day9_light_front_coords (v : Fin 10 → ℤ) :
    (xpart (day9 v), level (day9 v), frame (day9 v)) =
      (xpart v + level v • Tday, level v,
        frame v + pair8 (xpart v) Tday + (q8 Tday / 2) * level v) := by
  have ⟨hx, hL, hf⟩ := day9_action v
  have hhalf : q8 Tday / 2 = 15 := Tday_norm_half.2
  refine Prod.ext hx (Prod.ext hL ?_)
  rw [hf, hhalf]

/-- `shiftBy u` preserves the web quadratic form `q8 x - 2 * L * f`, `nrm`, and `M2`. -/
theorem shiftBy_preserves_web_form (u : Fin 8 → ℤ) (v : Fin 10 → ℤ) :
    q8 (xpart (shiftBy u v)) - 2 * level (shiftBy u v) * frame (shiftBy u v) =
      q8 (xpart v) - 2 * level v * frame v ∧
    nrm (shiftBy u v) = nrm v ∧
    M2 (shiftBy u v) = M2 v := by
  have hn : nrm (shiftBy u v) = nrm v := shiftBy_nrm u v
  have hq :
      q8 (xpart (shiftBy u v)) - 2 * level (shiftBy u v) * frame (shiftBy u v) =
        q8 (xpart v) - 2 * level v * frame v := by
    rw [← form_eq (shiftBy u v), ← form_eq v]
    exact hn
  have hm : M2 (shiftBy u v) = M2 v := by
    unfold M2
    rw [hn]
  exact ⟨hq, hn, hm⟩

/-- `shiftBy u` preserves the full ten-node bilinear pairing `form`. -/
theorem shiftBy_preserves_form (u : Fin 8 → ℤ) (v w : Fin 10 → ℤ) :
    form (shiftBy u v) (shiftBy u w) = form v w := by
  rw [form_bilin, form_bilin]
  unfold shiftBy
  rw [xpart_ofWeb, level_ofWeb, frame_ofWeb, xpart_ofWeb, level_ofWeb, frame_ofWeb]
  have hp :
      pair8 (xpart v + level v • u) (xpart w + level w • u) =
        pair8 (xpart v) (xpart w) + level w * pair8 (xpart v) u +
          level v * pair8 (xpart w) u + level v * level w * q8 u := by
    simp [pair8, q8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have h2 : 2 * (q8 u / 2) = q8 u := Int.mul_ediv_cancel' (q8_even u)
  rw [hp]
  linear_combination -(level v * level w) * h2

/-- `day9` preserves the web quadratic form `q8 x - 2 * L * f`, `nrm`, and `M2`. -/
theorem day9_preserves_web_form (v : Fin 10 → ℤ) :
    q8 (xpart (day9 v)) - 2 * level (day9 v) * frame (day9 v) =
      q8 (xpart v) - 2 * level v * frame v ∧
    nrm (day9 v) = nrm v ∧
    M2 (day9 v) = M2 v := by
  dsimp only [day9]
  rw [day9_eq_shiftBy v]
  exact shiftBy_preserves_web_form Tday v

/-- `day9` preserves the full ten-node bilinear pairing `form`. -/
theorem day9_preserves_form (v w : Fin 10 → ℤ) : form (day9 v) (day9 w) = form v w := by
  dsimp only [day9]
  rw [day9_eq_shiftBy v, day9_eq_shiftBy w]
  exact shiftBy_preserves_form Tday v w

/-! ## 3. Multi-day light-front boost group law (`k : ℤ` and `M_dayStep ^ (30 * k)` for `k : ℕ`) -/

/-- Shifting by `0 : Fin 8 → ℤ` is the identity on `Fin 10 → ℤ`. -/
theorem shiftBy_zero (v : Fin 10 → ℤ) : shiftBy 0 v = v := by
  unfold shiftBy
  have hq : q8 (0 : Fin 8 → ℤ) / 2 = 0 := by decide +kernel
  have hx : xpart v + level v • (0 : Fin 8 → ℤ) = xpart v := by ext i; simp
  rw [hx, pair8_zero_right, hq]
  simp only [mul_zero, add_zero]
  exact ofWeb_inv v

/-- Exact coordinates and form invariance of the `k`-day boost `shiftBy (k • Tday)` for `k : ℤ`. -/
theorem shiftBy_Tday_mul_coords (k : ℤ) (v : Fin 10 → ℤ) :
    xpart (shiftBy (k • Tday) v) = xpart v + (k * level v) • Tday ∧
    level (shiftBy (k • Tday) v) = level v ∧
    frame (shiftBy (k • Tday) v) =
      frame v + k * pair8 (xpart v) Tday + 15 * k ^ 2 * level v ∧
    q8 (xpart (shiftBy (k • Tday) v)) -
        2 * level (shiftBy (k • Tday) v) * frame (shiftBy (k • Tday) v) =
      q8 (xpart v) - 2 * level v * frame v ∧
    nrm (shiftBy (k • Tday) v) = nrm v ∧
    M2 (shiftBy (k • Tday) v) = M2 v := by
  have hc := shiftBy_coords (k • Tday) v
  have hinv := shiftBy_preserves_web_form (k • Tday) v
  have hx : xpart v + level v • (k • Tday) = xpart v + (k * level v) • Tday := by
    ext i; simp; ring
  have hq : q8 (k • Tday) / 2 = 15 * k ^ 2 := by
    rw [q8_smul_half, Tday_norm_half.2]
    ring
  have hf :
      frame v + pair8 (xpart v) (k • Tday) + (q8 (k • Tday) / 2) * level v =
        frame v + k * pair8 (xpart v) Tday + 15 * k ^ 2 * level v := by
    rw [pair8_smul_right, hq]
  have hx' : xpart (shiftBy (k • Tday) v) = xpart v + (k * level v) • Tday := by
    have h0 := congrArg Prod.fst hc
    dsimp at h0
    rw [h0, hx]
  have hL' : level (shiftBy (k • Tday) v) = level v := by
    have h0 := congrArg (fun p => p.2.1) hc
    exact h0
  have hf' :
      frame (shiftBy (k • Tday) v) =
        frame v + k * pair8 (xpart v) Tday + 15 * k ^ 2 * level v := by
    have h0 := congrArg (fun p => p.2.2) hc
    dsimp at h0
    rw [h0, hf]
  exact ⟨hx', hL', hf', hinv.1, hinv.2.1, hinv.2.2⟩

/-- Group law of light-front boosts along `Tday` over `ℤ`. -/
theorem shiftBy_Tday_group_law (k₁ k₂ : ℤ) (v : Fin 10 → ℤ) :
    shiftBy ((0 : ℤ) • Tday) v = v ∧
    shiftBy (k₁ • Tday) (shiftBy (k₂ • Tday) v) = shiftBy ((k₁ + k₂) • Tday) v ∧
    shiftBy ((-k₁) • Tday) (shiftBy (k₁ • Tday) v) = v := by
  refine ⟨?_, ?_, ?_⟩
  · rw [zero_smul]
    exact shiftBy_zero v
  · rw [shiftBy_commute, ← add_smul]
  · rw [shiftBy_commute, ← add_smul, neg_add_cancel, zero_smul]
    exact shiftBy_zero v

/-- `k` iterated 9-mirror days `(M_dayStep ^ (30 * k)) *ᵥ v` equal `shiftBy ((k : ℤ) • Tday) v`. -/
theorem day9_pow_eq_shiftBy (k : ℕ) (v : Fin 10 → ℤ) :
    (M_dayStep ^ (30 * k)) *ᵥ v = shiftBy ((k : ℤ) • Tday) v := by
  induction k with
  | zero =>
    simp [Matrix.one_mulVec, shiftBy_zero]
  | succ k ih =>
    have hpow : M_dayStep ^ (30 * (k + 1)) = (M_dayStep ^ 30) * (M_dayStep ^ (30 * k)) := by
      rw [Nat.mul_succ, add_comm, pow_add]
    rw [hpow, ← Matrix.mulVec_mulVec, ih, day9_eq_shiftBy, shiftBy_commute]
    have hsmul : Tday + (k : ℤ) • Tday = ((k + 1 : ℕ) : ℤ) • Tday := by
      ext i
      simp [Nat.cast_add]
      ring
    rw [hsmul]

/-- Explicit coordinate form, invariance, and `ℕ`-iterates for `k` days of `M_dayStep ^ 30`. -/
theorem day9_pow_light_front (k : ℕ) (v : Fin 10 → ℤ) :
    (M_dayStep ^ (30 * k)) *ᵥ v = shiftBy ((k : ℤ) • Tday) v ∧
    xpart ((M_dayStep ^ (30 * k)) *ᵥ v) = xpart v + ((k : ℤ) * level v) • Tday ∧
    level ((M_dayStep ^ (30 * k)) *ᵥ v) = level v ∧
    frame ((M_dayStep ^ (30 * k)) *ᵥ v) =
      frame v + (k : ℤ) * pair8 (xpart v) Tday + 15 * (k : ℤ) ^ 2 * level v ∧
    q8 (xpart ((M_dayStep ^ (30 * k)) *ᵥ v)) -
        2 * level ((M_dayStep ^ (30 * k)) *ᵥ v) * frame ((M_dayStep ^ (30 * k)) *ᵥ v) =
      q8 (xpart v) - 2 * level v * frame v ∧
    nrm ((M_dayStep ^ (30 * k)) *ᵥ v) = nrm v ∧
    M2 ((M_dayStep ^ (30 * k)) *ᵥ v) = M2 v := by
  have heq := day9_pow_eq_shiftBy k v
  have hc := shiftBy_Tday_mul_coords (k : ℤ) v
  rw [← heq] at hc
  exact ⟨heq, hc⟩

/-! ## 4. Collecting theorem (`CRY-831`) -/

/-- **Collecting theorem (`CRY-831`):**
1. `q8 Tday = 30` and `(q8 Tday : ℤ) / 2 = 15`.
2. One 9-mirror day `day9 v = (M_dayStep ^ 30) *ᵥ v` acts in `(xpart, level, frame)` coordinates
   as `(x, L, f) ↦ (x + L • Tday, L, f + pair8 x Tday + (q8 Tday / 2) * L)` (`= shiftBy Tday v`).
3. `day9` preserves the web quadratic form `q8 x - 2 * L * f`, `nrm`, `M2`, and the full bilinear
   form `form`.
4. Multi-day boosts form an exact `ℤ`-group via `shiftBy (k • Tday)` with coordinates
   `(x + (k * L) • Tday, L, f + k * pair8 x Tday + 15 * k² * L)`, matching
   `(M_dayStep ^ (30 * k)) *ᵥ v` for all `k : ℕ` and preserving `q8 x - 2 * L * f`, `nrm`, and `M2`. -/
theorem day_is_a_light_front_boost :
    (q8 Tday = 30 ∧ ((q8 Tday : ℤ) / 2) = 15) ∧
    (∀ v : Fin 10 → ℤ,
      day9 v = shiftBy Tday v ∧
      (xpart (day9 v), level (day9 v), frame (day9 v)) =
        (xpart v + level v • Tday, level v,
          frame v + pair8 (xpart v) Tday + (q8 Tday / 2) * level v) ∧
      q8 (xpart (day9 v)) - 2 * level (day9 v) * frame (day9 v) =
        q8 (xpart v) - 2 * level v * frame v ∧
      nrm (day9 v) = nrm v ∧
      M2 (day9 v) = M2 v) ∧
    (∀ v w : Fin 10 → ℤ, form (day9 v) (day9 w) = form v w) ∧
    (∀ (k₁ k₂ : ℤ) (v : Fin 10 → ℤ),
      shiftBy ((0 : ℤ) • Tday) v = v ∧
      shiftBy (k₁ • Tday) (shiftBy (k₂ • Tday) v) = shiftBy ((k₁ + k₂) • Tday) v ∧
      xpart (shiftBy (k₁ • Tday) v) = xpart v + (k₁ * level v) • Tday ∧
      level (shiftBy (k₁ • Tday) v) = level v ∧
      frame (shiftBy (k₁ • Tday) v) =
        frame v + k₁ * pair8 (xpart v) Tday + 15 * k₁ ^ 2 * level v ∧
      q8 (xpart (shiftBy (k₁ • Tday) v)) -
          2 * level (shiftBy (k₁ • Tday) v) * frame (shiftBy (k₁ • Tday) v) =
        q8 (xpart v) - 2 * level v * frame v ∧
      nrm (shiftBy (k₁ • Tday) v) = nrm v ∧
      M2 (shiftBy (k₁ • Tday) v) = M2 v) ∧
    (∀ (k : ℕ) (v : Fin 10 → ℤ),
      (M_dayStep ^ (30 * k)) *ᵥ v = shiftBy ((k : ℤ) • Tday) v ∧
      q8 (xpart ((M_dayStep ^ (30 * k)) *ᵥ v)) -
          2 * level ((M_dayStep ^ (30 * k)) *ᵥ v) * frame ((M_dayStep ^ (30 * k)) *ᵥ v) =
        q8 (xpart v) - 2 * level v * frame v) := by
  refine ⟨Tday_norm_half, ?_, ?_, ?_, ?_⟩
  · intro v
    have hinv := day9_preserves_web_form v
    exact ⟨day9_eq_shiftBy v, day9_light_front_coords v, hinv.1, hinv.2.1, hinv.2.2⟩
  · intro v w
    exact day9_preserves_form v w
  · intro k₁ k₂ v
    have hg := shiftBy_Tday_group_law k₁ k₂ v
    have hc := shiftBy_Tday_mul_coords k₁ v
    exact ⟨hg.1, hg.2.1, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩
  · intro k v
    have hp := day9_pow_light_front k v
    exact ⟨hp.1, hp.2.2.2.2.1⟩

#print axioms day_is_a_light_front_boost

end Physics.Stack.DayIsALightFrontBoost
