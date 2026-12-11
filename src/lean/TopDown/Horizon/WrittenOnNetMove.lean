import TopDown.Horizon.WrittenIsOverlap

/-!
# The move with hops, on the whole net: the four-link tick; the overlap in terms of what arrives (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-119
**Shows:**
- Formalises top-down statements including ov_Pm, ov_after_move, encC_hopC, turn_is_flip, round_comm, Rf_smul.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Narrowed 27 Nov (WrittenOnNetMove): in Lean, for the whole net (any base Net, fields in any commutative real algebra): the body's step with hops is, in links and times four, FourLinks.tick a b of the hopped links for turns of the form a =.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.WrittenOnNetMove

open TopDown.Horizon.WrittenIsOverlap TopDown.Dynamics.Coupling.WalkMomentum TopDown.Rule.FourLinks Finset Matrix

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-! ## The overlap after a move -/

/-- **The sign flip of the space wires drops out of the overlap.** -/
theorem ov_Pm {q : ℕ} [NeZero q] (N : Net A q) (M : Matrix (Fin q) (Fin q) ℝ) (hM : Mᵀ * M = 1)
    (χ : Amp A q) :
    ov (wireSetting N M hM) (Pm χ) = ov (wireSetting N M hM) χ := by
  rw [ov_is_time_less_space, ov_is_time_less_space]
  have h : ∀ w, WrittenIsOverlap.sq (Pm χ) w = WrittenIsOverlap.sq χ w := by
    intro w
    unfold WrittenIsOverlap.sq Pm
    simp only
    by_cases hw : w = 0
    · simp [κ, hw]
    · simp [κ, hw]
  simp only [h]

/-- **The overlap after a move in terms of what arrives.** What arrives is the hopped links
`hopm N (mixm M4ᵀ ψ)`; four times the overlap at `move ψ` is `2·(sum)² − 4·(sum of squares)`
of its plain part plus the same of its turned part. -/
theorem ov_after_move (N : Net A 4) (ψ : Amp A 4) :
    4 * ov (wireSetting N M4 M4_orth) ((wireSetting N M4 M4_orth).move ψ) =
      (2 * total ((hopm N (mixm M4ᵀ ψ)).1 0, (hopm N (mixm M4ᵀ ψ)).1 1,
          (hopm N (mixm M4ᵀ ψ)).1 2, (hopm N (mixm M4ᵀ ψ)).1 3) ^ 2 -
        4 * ((hopm N (mixm M4ᵀ ψ)).1 0 ^ 2 + (hopm N (mixm M4ᵀ ψ)).1 1 ^ 2 +
          (hopm N (mixm M4ᵀ ψ)).1 2 ^ 2 + (hopm N (mixm M4ᵀ ψ)).1 3 ^ 2)) +
      (2 * total ((hopm N (mixm M4ᵀ ψ)).2 0, (hopm N (mixm M4ᵀ ψ)).2 1,
          (hopm N (mixm M4ᵀ ψ)).2 2, (hopm N (mixm M4ᵀ ψ)).2 3) ^ 2 -
        4 * ((hopm N (mixm M4ᵀ ψ)).2 0 ^ 2 + (hopm N (mixm M4ᵀ ψ)).2 1 ^ 2 +
          (hopm N (mixm M4ᵀ ψ)).2 2 ^ 2 + (hopm N (mixm M4ᵀ ψ)).2 3 ^ 2)) := by
  have hmv : (wireSetting N M4 M4_orth).move ψ = Pm (mixm M4 (hopm N (mixm M4ᵀ ψ))) := rfl
  rw [hmv, ov_Pm, ov_of_mix]

/-! ## Complex amounts on links, over any algebra of fields -/

/-- Complex numbers over the fields `A`: `A[i]`. -/
abbrev Cx (A : Type*) [CommRing A] := QuadraticAlgebra A (-1 : A) 0

/-- The plain and turned parts of the complex amounts on the four links. -/
def encC (z : Four (Cx A)) : Amp A 4 :=
  (toFin (z.1.re, z.2.1.re, z.2.2.1.re, z.2.2.2.re),
    toFin (z.1.im, z.2.1.im, z.2.2.1.im, z.2.2.2.im))

/-- Each link hops. -/
def hopC (N : Net A 4) (z : Four (Cx A)) : Four (Cx A) :=
  (⟨N.hop 0 z.1.re, N.hop 0 z.1.im⟩, ⟨N.hop 1 z.2.1.re, N.hop 1 z.2.1.im⟩,
    ⟨N.hop 2 z.2.2.1.re, N.hop 2 z.2.2.1.im⟩, ⟨N.hop 3 z.2.2.2.re, N.hop 3 z.2.2.2.im⟩)

theorem encC_hopC (N : Net A 4) (z : Four (Cx A)) : encC (hopC N z) = hopm N (encC z) := by
  ext w <;> fin_cases w <;> rfl

/-- **At every place of the net, the body's turn is the flip after the sign flip of the space
wires.** `turn (c − s·i) (−(c + s·i))` on the wires is `flip c s ∘ Pm`, for any `c`, `s`. -/
theorem turn_is_flip (N : Net A 4) (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ * M = 1)
    (c s : A) (z : Four (Cx A)) :
    encC (turn (⟨c, -s⟩ : Cx A) (-(⟨c, s⟩ : Cx A)) z) =
      flip (wireSetting N M hM) c s (Pm (encC z)) := by
  show _ = c • Pm (encC z) + s • Kl (Pm (encC z))
  ext w <;> fin_cases w <;>
    simp [encC, toFin, turn, Pm, Kl, κ]

/-! ## The rounds as one linear map on the wires -/

/-- A pair of four-vectors read off the wires. -/
def ofFinA (r : Fin 4 → A) : Four A := (r 0, r 1, r 2, r 3)

/-- The two rounds on the plain and turned parts. -/
def Rf (ψ : Amp A 4) : Amp A 4 := rounds (ofFinA ψ.1) (ofFinA ψ.2)

omit [Algebra ℝ A] in
lemma round_comm (x : Four A) : round1 (round2 x) = round2 (round1 x) := by
  simp only [round1, round2, meet, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

omit [Algebra ℝ A] in
lemma Rf_smul (a : A) (ψ : Amp A 4) : Rf (a • ψ) = a • Rf ψ := by
  ext w <;> fin_cases w <;> simp [Rf, rounds, ofFinA, toFin, round1, round2, meet] <;> ring

omit [Algebra ℝ A] in
lemma Rf_add (ψ φ : Amp A 4) : Rf (ψ + φ) = Rf ψ + Rf φ := by
  ext w <;> fin_cases w <;> simp [Rf, rounds, ofFinA, toFin, round1, round2, meet] <;> ring

omit [Algebra ℝ A] in
lemma Rf_Rf (ψ : Amp A 4) : Rf (Rf ψ) = (4 : A) • ψ := by
  ext w <;> fin_cases w <;> simp [Rf, rounds, ofFinA, toFin, round1, round2, meet] <;> ring

lemma Pm_smul (a : A) (ψ : Amp A 4) : Pm (a • ψ) = a • Pm ψ := by
  ext w <;> simp [Pm, Algebra.smul_def] <;> ring

lemma mix_eq (ψ : Amp A 4) : mixm M4 ψ = algebraMap ℝ A (1 / 2) • Rf ψ := by
  simp only [mixm, Rf, rounds, ofFinA, mix_M4_is_half_rounds, algebraMap_smul]
  rfl

lemma h4 : (4 : A) * (algebraMap ℝ A (1 / 2) * algebraMap ℝ A (1 / 2)) = 1 := by
  rw [← map_mul, (map_ofNat (algebraMap ℝ A) 4).symm, ← map_mul]; norm_num

lemma mix_mix (ψ : Amp A 4) : mixm M4 (mixm M4 ψ) = ψ := by
  rw [mix_eq, mix_eq, Rf_smul, Rf_Rf, smul_smul, smul_smul]
  have := h4 (A := A)
  rw [show algebraMap ℝ A (1 / 2) * algebraMap ℝ A (1 / 2) * 4 = 1 by
    linear_combination this, one_smul]

lemma M4_symm : M4ᵀ = M4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M4]

/-- **The overlap after the move, read off the complex amounts that arrive** (the hopped links
`y = hopC N z`): four times it is `2·(sum)² − 4·(sum of squares)` of the real parts plus the same
of the imaginary parts. -/
theorem ov_after_move_links (N : Net A 4) (z : Four (Cx A)) :
    4 * ov (wireSetting N M4 M4_orth) ((wireSetting N M4 M4_orth).move (mixm M4 (encC z))) =
      (2 * total ((hopC N z).1.re, (hopC N z).2.1.re, (hopC N z).2.2.1.re,
          (hopC N z).2.2.2.re) ^ 2 -
        4 * ((hopC N z).1.re ^ 2 + (hopC N z).2.1.re ^ 2 + (hopC N z).2.2.1.re ^ 2 +
          (hopC N z).2.2.2.re ^ 2)) +
      (2 * total ((hopC N z).1.im, (hopC N z).2.1.im, (hopC N z).2.2.1.im,
          (hopC N z).2.2.2.im) ^ 2 -
        4 * ((hopC N z).1.im ^ 2 + (hopC N z).2.1.im ^ 2 + (hopC N z).2.2.1.im ^ 2 +
          (hopC N z).2.2.2.im ^ 2)) := by
  rw [ov_after_move, M4_symm, mix_mix, ← encC_hopC]
  simp [encC, toFin]

/-! ## The move with hops is the four-link tick -/

/-- **The body's step with hops is the four-link tick, for the whole net.** From the complex
amounts `z` of the links, the wires `M4 ℓ`, the body's step `flip c s (move ·)` of `WalkMomentum`
(with `wireSetting`'s move: back to links, hop, to wires, sign flip), written back in links and
times four, is `FourLinks.tick (c − s·i) (−(c + s·i))` of the hopped links. -/
theorem step_is_fourlink_tick (N : Net A 4) (c s : A) (z : Four (Cx A)) :
    (4 : A) • mixm M4 (flip (wireSetting N M4 M4_orth) c s
        ((wireSetting N M4 M4_orth).move (mixm M4 (encC z)))) =
      encC (tick (⟨c, -s⟩ : Cx A) (-(⟨c, s⟩ : Cx A)) (hopC N z)) := by
  have hmv : (wireSetting N M4 M4_orth).move (mixm M4 (encC z)) =
      Pm (mixm M4 (hopm N (encC z))) := by
    show Pm (mixm M4 (hopm N (mixm M4ᵀ (mixm M4 (encC z))))) = _
    rw [M4_symm, mix_mix]
  have hfl : ∀ χ : Amp A 4, flip (wireSetting N M4 M4_orth) c s χ = c • χ + s • Kl χ :=
    fun _ => rfl
  have hKl : ∀ (a : A) (χ : Amp A 4), Kl (a • χ) = a • Kl χ := fun a χ => map_smul Kl a χ
  have hturn : Rf (c • Pm (Rf (hopm N (encC z))) + s • Kl (Pm (Rf (hopm N (encC z))))) =
      encC (tick (⟨c, -s⟩ : Cx A) (-(⟨c, s⟩ : Cx A)) (hopC N z)) := by
    rw [← encC_hopC]
    generalize hopC N z = y
    ext w <;> fin_cases w <;>
      simp [Rf, rounds, ofFinA, toFin, encC, round1, round2, meet, tick, turn, Pm, Kl, κ] <;>
      ring
  have e : ∀ H : Amp A 4, c • Pm (algebraMap ℝ A (1 / 2) • Rf H) +
      s • Kl (Pm (algebraMap ℝ A (1 / 2) • Rf H)) =
      algebraMap ℝ A (1 / 2) • (c • Pm (Rf H) + s • Kl (Pm (Rf H))) := by
    intro H
    rw [Pm_smul, hKl, smul_comm c, smul_comm s, smul_add]
  rw [hmv, hfl, mix_eq, mix_eq, e, Rf_smul, smul_smul, smul_smul, hturn,
    show (4 : A) * algebraMap ℝ A (1 / 2) * algebraMap ℝ A (1 / 2) = 1 by
      rw [mul_assoc]; exact h4, one_smul]

end TopDown.Horizon.WrittenOnNetMove
