import TopDown.Statics.Bodies.ExtendedMatter

/-!
# Binding energy as a theorem (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-047
**Shows:**
- Formalises top-down statements including cell_bound, eucl_pos, binding_bound, binding_energy.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Bodies.BindingEnergy

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential TopDown.Statics.Bodies.ExtendedMatter Finset Filter Topology

noncomputable section

/-- **The algebra behind the binding energy** (exact). If `w_a − q_a = (g/2)·w_a·q_b` and
`w_b − q_b = (g/2)·w_b·q_a` with everything nonnegative, then for `d, c > 0` and `δ = |g·d − c|`:
`|d·c(w_a − q_a) − (c w_a)(c w_b)/2| ≤ (c w_a)(c w_b)·(δ/(2c) + (c + δ)·w_a/(4d))`. -/
lemma cell_bound {g d c wa wb qa qb : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 < c) (hwa : 0 ≤ wa)
    (hwb : 0 ≤ wb) (hqa0 : 0 ≤ qa) (hqb0 : 0 ≤ qb) (sha : wa - qa = g / 2 * wa * qb)
    (shb : wb - qb = g / 2 * wb * qa) :
    |d * (c * (wa - qa)) - c * wa * (c * wb) / 2| ≤
      c * wa * (c * wb) * (|g * d - c| / (2 * c) + (c + |g * d - c|) * wa / (4 * d)) := by
  set δ := |g * d - c| with hδ
  have hqa : qa ≤ wa := by have : 0 ≤ g / 2 * wa * qb := by positivity
                           linarith
  have hqb : qb ≤ wb := by have : 0 ≤ g / 2 * wb * qa := by positivity
                           linarith
  have e : d * (c * (wa - qa)) - c * wa * (c * wb) / 2 =
      c * wa / 2 * ((g * d - c) * qb - c * (g / 2) * wb * qa) := by
    linear_combination (d * c) * sha - (c * c * wa / 2) * shb
  have hX : |(g * d - c) * qb - c * (g / 2) * wb * qa| ≤ δ * wb + c * (g / 2) * wb * wa := by
    calc |(g * d - c) * qb - c * (g / 2) * wb * qa|
        ≤ |(g * d - c) * qb| + |c * (g / 2) * wb * qa| := abs_sub _ _
      _ = δ * qb + c * (g / 2) * wb * qa := by
          rw [abs_mul (g * d - c) qb, abs_of_nonneg hqb0,
            abs_of_nonneg (show 0 ≤ c * (g / 2) * wb * qa by positivity)]
      _ ≤ δ * wb + c * (g / 2) * wb * wa := by
          have := abs_nonneg (g * d - c)
          gcongr
  have hgd : g * d ≤ c + δ := by linarith [le_abs_self (g * d - c)]
  have hg' : g ≤ (c + δ) / d := by rw [le_div_iff₀ hd]; linarith
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  have hδ0 : 0 ≤ δ := abs_nonneg _
  calc c * wa / 2 * |(g * d - c) * qb - c * (g / 2) * wb * qa|
      ≤ c * wa / 2 * (δ * wb + c * (g / 2) * wb * wa) := by gcongr
    _ ≤ c * wa / 2 * (δ * wb + c * ((c + δ) / d / 2) * wb * wa) := by gcongr
    _ = c * wa * (c * wb) * (δ / (2 * c) + (c + δ) * wa / (4 * d)) := by
        field_simp
        ring

lemma eucl_pos {x : Z3} (hx : x ≠ 0) : 0 < eucl x := by
  rw [eucl_eq_norm, norm_pos_iff]
  intro h
  apply hx
  funext i
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h
  simpa [vec] using this

variable {lam : ℝ} {τ η : Z3 → ℝ}

/-- **Explicit binding-energy bound at finite separation** (exact; no named hypothesis). With
`d = |a − b|`, `c = 2/π`, `M_i = c·Qw(k_i)`, and `δ = |G(a − b)·d − c|`:
each cell's deficit is `M_aM_b/(2d)` and the pair's is `M_aM_b/d`, up to the stated errors. -/
theorem binding_bound {a b : Z3} (hab : a ≠ b) {k : Z3 → ℝ} (hka0 : 0 < k a) (hka1 : k a < 1)
    (hkb0 : 0 < k b) (hkb1 : k b < 1) (hs : BCCSteady (kS {a, b} k) lam τ η) (hlam : 0 < lam) :
    let d := eucl (a - b)
    let c := cBCC
    let wa := Qw (k a)
    let wb := Qw (k b)
    let Qa := srcAt (kS {a, b} k) lam τ a
    let Qb := srcAt (kS {a, b} k) lam τ b
    let δ := |G (a - b) * d - c|
    |d * (c * (wa - Qa)) - c * wa * (c * wb) / 2| ≤
        c * wa * (c * wb) * (δ / (2 * c) + (c + δ) * wa / (4 * d)) ∧
    |d * (c * (wb - Qb)) - c * wa * (c * wb) / 2| ≤
        c * wa * (c * wb) * (δ / (2 * c) + (c + δ) * wb / (4 * d)) ∧
    |d * (c * ((wa - Qa) + (wb - Qb))) - c * wa * (c * wb)| ≤
        c * wa * (c * wb) * (δ / c + (c + δ) * (wa + wb) / (4 * d)) := by
  intro d c wa wb Qa Qb δ
  obtain ⟨-, -, -, sha, shb, -, -⟩ := two_cells hab hka0 hka1 hkb0 hkb1 hs hlam
  have hd : 0 < d := eucl_pos (sub_ne_zero.mpr hab)
  have hc : 0 < c := by simp only [c]; unfold cBCC; positivity
  have hg : 0 ≤ G (a - b) := G_nonneg _
  have hwa : 0 ≤ wa := by simp only [wa]; unfold Qw; have := one_le_G0; positivity
  have hwb : 0 ≤ wb := by simp only [wb]; unfold Qw; have := one_le_G0; positivity
  have hk0 : ∀ x, 0 ≤ kS {a, b} k x := kS_nonneg (fun s hs => by
    rcases mem_insert.mp hs with h | h
    · rw [h]; exact hka0.le
    · rw [mem_singleton.mp h]; exact hkb0.le)
  have hk1 : ∀ x, kS {a, b} k x ≤ 1 := fun x => (kS_lt (S := {a, b}) (k := k) (fun s hs => by
    rcases mem_insert.mp hs with h | h
    · rw [h]; exact hka1
    · rw [mem_singleton.mp h]; exact hkb1) x).le
  have hQa : 0 ≤ Qa := srcAt_nonneg hs hlam hk0 hk1 a
  have hQb : 0 ≤ Qb := srcAt_nonneg hs hlam hk0 hk1 b
  have h1 := cell_bound hd hg hc hwa hwb hQa hQb sha shb
  have h2 := cell_bound hd hg hc hwb hwa hQb hQa shb sha
  rw [show c * wb * (c * wa) = c * wa * (c * wb) by ring] at h2
  refine ⟨h1, h2, ?_⟩
  have e : d * (c * ((wa - Qa) + (wb - Qb))) - c * wa * (c * wb) =
      (d * (c * (wa - Qa)) - c * wa * (c * wb) / 2) + (d * (c * (wb - Qb)) - c * wa * (c * wb) / 2) := by
    ring
  rw [e]
  calc _ ≤ |d * (c * (wa - Qa)) - c * wa * (c * wb) / 2| +
        |d * (c * (wb - Qb)) - c * wa * (c * wb) / 2| := abs_add_le _ _
    _ ≤ c * wa * (c * wb) * (δ / (2 * c) + (c + δ) * wa / (4 * d)) +
        c * wa * (c * wb) * (δ / (2 * c) + (c + δ) * wb / (4 * d)) := add_le_add h1 h2
    _ = c * wa * (c * wb) * (δ / c + (c + δ) * (wa + wb) / (4 * d)) := by
        field_simp
        ring

/-- **Run 941 end theorem: the binding energy** (given F). For fixed `0 < k_a, k_b < 1`, with
`M_i = (2/π)·Qw(k_i)` the masses alone: for every `ε > 0` there is `R` such that every pair of cells
`a`, `b` on the same BCC copy with `|a − b| ≥ R`, in any steady state, has
`|d·ΔM − M_aM_b| ≤ ε` and `|d·(2/π)(Qw_i − Q_i) − M_aM_b/2| ≤ ε` for each cell, `d = |a − b|`.
That is, `ΔM = M_aM_b/d + o(1/d)`. -/
theorem binding_energy (hF : BCCGreenAsymptotics cBCC) {κa κb : ℝ} (ha0 : 0 < κa) (ha1 : κa < 1)
    (hb0 : 0 < κb) (hb1 : κb < 1) :
    ∀ ε > 0, ∃ R, ∀ (a b : Z3) (k τ η : Z3 → ℝ) (lam : ℝ), 0 < lam → k a = κa → k b = κb →
      BCC (a - b) → R ≤ eucl (a - b) → BCCSteady (kS {a, b} k) lam τ η →
      |eucl (a - b) * (cBCC * ((Qw κa - srcAt (kS {a, b} k) lam τ a) +
          (Qw κb - srcAt (kS {a, b} k) lam τ b))) - cBCC * Qw κa * (cBCC * Qw κb)| ≤ ε ∧
      |eucl (a - b) * (cBCC * (Qw κa - srcAt (kS {a, b} k) lam τ a)) -
          cBCC * Qw κa * (cBCC * Qw κb) / 2| ≤ ε ∧
      |eucl (a - b) * (cBCC * (Qw κb - srcAt (kS {a, b} k) lam τ b)) -
          cBCC * Qw κa * (cBCC * Qw κb) / 2| ≤ ε := by
  intro ε hε
  set c := cBCC with hcdef
  have hc : 0 < c := by rw [hcdef]; unfold cBCC; positivity
  set wa := Qw κa with hwadef
  set wb := Qw κb with hwbdef
  have hwa : 0 ≤ wa := by rw [hwadef]; unfold Qw; have := one_le_G0; positivity
  have hwb : 0 ≤ wb := by rw [hwbdef]; unfold Qw; have := one_le_G0; positivity
  set P := c * wa * (c * wb) with hP
  have hP0 : 0 ≤ P := by positivity
  set A := P / c with hA
  set B := P * (c + 1) * (wa + wb) / 4 with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set δ0 := min 1 (ε / (2 * (A + 1))) with hδ0
  have hδ0pos : 0 < δ0 := lt_min one_pos (by positivity)
  have hδ01 : δ0 ≤ 1 := min_le_left _ _
  have hδ0ε : δ0 ≤ ε / (2 * (A + 1)) := min_le_right _ _
  obtain ⟨R0, hR0⟩ := hF δ0 hδ0pos
  refine ⟨max (max R0 1) (2 * (B + 1) / ε), fun a b k τ η lam hlam hka hkb hB' hR hs => ?_⟩
  set d := eucl (a - b) with hddef
  have hd1 : 1 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hd0 : 0 < d := by linarith
  have hdB : 2 * (B + 1) / ε ≤ d := le_trans (le_max_right _ _) hR
  have hab : a ≠ b := by
    intro h
    rw [h, sub_self] at hddef
    have : eucl (0 : Z3) = 0 := by simp [eucl]
    linarith
  -- F at the separation: δ = |G(a − b)·d − c| ≤ δ0
  have hF' := hR0 (a - b) hB' (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR)
  rw [← hddef] at hF'
  have hδ : |G (a - b) * d - c| ≤ δ0 := by
    have e : G (a - b) * d - c = d * (G (a - b) - c / d) := by field_simp
    rw [e, abs_mul, abs_of_pos hd0]
    calc d * |G (a - b) - c / d| ≤ d * (δ0 / d) := by gcongr
      _ = δ0 := by field_simp
  obtain ⟨h1, h2, h3⟩ := binding_bound hab (k := k) (by rw [hka]; exact ha0) (by rw [hka]; exact ha1)
    (by rw [hkb]; exact hb0) (by rw [hkb]; exact hb1) hs hlam
  simp only [hka, hkb] at h1 h2 h3
  rw [← hcdef, ← hwadef, ← hwbdef, ← hddef, ← hP] at h1 h2 h3
  set δ := |G (a - b) * d - c| with hδdef
  have hδ00 : 0 ≤ δ := abs_nonneg _
  -- the common bound `A·δ0 + B/d ≤ ε`
  have hAε : A * δ0 < ε / 2 := by
    calc A * δ0 ≤ A * (ε / (2 * (A + 1))) := by gcongr
      _ < ε / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hBε : B / d < ε / 2 := by
    rw [div_lt_iff₀ hd0]
    rw [div_le_iff₀ hε] at hdB
    nlinarith
  have htot : P * (δ / c + (c + δ) * (wa + wb) / (4 * d)) ≤ A * δ0 + B / d := by
    have e1 : P * (δ / c) = A * δ := by rw [hA]; ring
    have e2 : P * ((c + δ) * (wa + wb) / (4 * d)) ≤ B / d := by
      rw [hB, show P * ((c + δ) * (wa + wb) / (4 * d)) =
        P * (c + δ) * (wa + wb) / 4 / d by field_simp]
      gcongr
      linarith
    rw [mul_add, e1]
    have : A * δ ≤ A * δ0 := by gcongr
    linarith
  have hcell : ∀ w, 0 ≤ w → w ≤ wa + wb →
      P * (δ / (2 * c) + (c + δ) * w / (4 * d)) ≤ P * (δ / c + (c + δ) * (wa + wb) / (4 * d)) := by
    intro w hw0 hw
    gcongr
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have := hcell wa hwa (by linarith)
    linarith
  · have := hcell wb hwb (by linarith)
    linarith

end

end TopDown.Statics.Bodies.BindingEnergy
