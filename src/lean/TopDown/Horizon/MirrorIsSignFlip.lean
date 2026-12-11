import TopDown.Horizon.QuarterCircle

/-!
# On a line, the mirror behind a horizon is a sign flip of the back-going amount (BOT-246) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-160
**Shows:**
- `coin_neg`: `coin(−θ) = D·coin θ·D`, `D = diag(1, −1)`. This is for every `θ`, on a line only.
- `step_mirror`: one tick of the mirrored rule is `Ĝ ∘ step θ ∘ G`, where `G` flips the sign of `B` at the places of `S` and `Ĝ` flips it at `x` when `x + 1` is in `S` (the back-going amount lands one place down).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.MirrorIsSignFlip

open Matrix TopDown.Horizon.QuarterCircle TopDown.Body.TurnFromBounce

/-- The sign flip of the back-going amount. -/
def D : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- **(1) The body's coin at `−θ` is `D·(coin at θ)·D`.** -/
theorem coin_neg (θ : ℂ) : coin (-θ) = D * coin θ * D := by
  unfold coin
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [alike, D, Matrix.mul_apply, Fin.sum_univ_two, Complex.cos_neg, Complex.sin_neg]

/-- The coin on an amount pair, by components. -/
theorem coin_apply (θ : ℂ) (v : Fin 2 → ℂ) :
    (coin θ *ᵥ v) 0 = Complex.cos θ * v 0 + -(Complex.I * Complex.sin θ) * v 1 ∧
      (coin θ *ᵥ v) 1 = -(Complex.I * Complex.sin θ) * v 0 + Complex.cos θ * v 1 := by
  constructor <;> simp [coin, alike, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A sign pair: `B` with its sign flipped. -/
def flipB (s : ℂ) (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![v 0, s * v 1]

/-- The coin at `−θ` on `v` is the coin at `θ` on `v` with `B` flipped, with `B` flipped after
(the componentwise form of `coin_neg`). -/
theorem coin_neg_apply (θ : ℂ) (v : Fin 2 → ℂ) :
    (coin (-θ) *ᵥ v) 0 = (coin θ *ᵥ flipB (-1) v) 0 ∧
      (coin (-θ) *ᵥ v) 1 = (-1) * (coin θ *ᵥ flipB (-1) v) 1 := by
  obtain ⟨a0, a1⟩ := coin_apply (-θ) v
  obtain ⟨b0, b1⟩ := coin_apply θ (flipB (-1) v)
  simp only [flipB, Matrix.cons_val_zero, Matrix.cons_val_one] at b0 b1 ⊢
  rw [a0, a1, b0, b1, Complex.cos_neg, Complex.sin_neg]
  constructor <;> ring

section Line

variable (S : ℤ → Prop) [DecidablePred S]

/-- The state of the line: both amounts at every place. -/
abbrev St := ℤ → Fin 2 → ℂ

/-- One tick of the line walk with the turn `θ x` at each place `x`. -/
noncomputable def step (θ : ℤ → ℂ) (ψ : St) : St := fun x =>
  ![(coin (θ (x - 1)) *ᵥ ψ (x - 1)) 0, (coin (θ (x + 1)) *ᵥ ψ (x + 1)) 1]

/-- The mirrored turn on the stretch `S`: `−θ` on `S`, `θ` off it. -/
def mirrorTurn (θ : ℤ → ℂ) (x : ℤ) : ℂ := if S x then -θ x else θ x

/-- The sign `−1` on the stretch, `1` off it. -/
def sgn (x : ℤ) : ℂ := if S x then -1 else 1

theorem sgn_mul_self (x : ℤ) : sgn S x * sgn S x = 1 := by
  unfold sgn; split_ifs <;> norm_num

/-- `G`: the sign of the back-going amount flipped at the places of `S`. -/
def G (ψ : St) : St := fun x => flipB (sgn S x) (ψ x)

/-- `Ĝ`: the sign of `B` at `x` flipped when `x + 1` is in `S` (where it lands). -/
def Gh (φ : St) : St := fun x => flipB (sgn S (x + 1)) (φ x)

/-- `E`: the sign of `B` flipped on the links that cross an edge of `S`. -/
def E (φ : St) : St := fun x => flipB (sgn S x * sgn S (x + 1)) (φ x)

theorem G_G (ψ : St) : G S (G S ψ) = ψ := by
  funext x i
  fin_cases i
  · simp [G, flipB]
  · simp [G, flipB, ← mul_assoc, sgn_mul_self]

theorem G_Gh (φ : St) : G S (Gh S φ) = E S φ := by
  funext x i
  fin_cases i
  · simp [G, Gh, E, flipB]
  · simp [G, Gh, E, flipB]; ring

theorem E_apply_one (φ : St) (x : ℤ) :
    E S φ x 1 = (if S x ↔ S (x + 1) then 1 else -1) * φ x 1 := by
  unfold E flipB sgn
  by_cases h1 : S x <;> by_cases h2 : S (x + 1) <;> simp [h1, h2]

/-- Deep inside or far outside (no edge) `E` does nothing; at an edge it flips `B`. -/
theorem E_no_edge (φ : St) (h : ∀ x, S x ↔ S (x + 1)) : E S φ = φ := by
  funext x i
  fin_cases i
  · simp [E, flipB]
  · simp [E_apply_one, h x]

/-- **(2a) One tick of the mirrored rule is `Ĝ ∘ step θ ∘ G`.** -/
theorem step_mirror (θ : ℤ → ℂ) (ψ : St) :
    step (mirrorTurn S θ) ψ = Gh S (step θ (G S ψ)) := by
  funext x i
  have key : ∀ y, ((coin (mirrorTurn S θ y) *ᵥ ψ y) 0 = (coin (θ y) *ᵥ G S ψ y) 0) ∧
      ((coin (mirrorTurn S θ y) *ᵥ ψ y) 1 = sgn S y * (coin (θ y) *ᵥ G S ψ y) 1) := by
    intro y
    by_cases h : S y
    · simp only [mirrorTurn, sgn, G, h, ite_true]
      exact coin_neg_apply (θ y) (ψ y)
    · simp only [mirrorTurn, sgn, G, h, ite_false, flipB]
      obtain ⟨a0, a1⟩ := coin_apply (θ y) (ψ y)
      obtain ⟨b0, b1⟩ := coin_apply (θ y) ![ψ y 0, 1 * ψ y 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at b0 b1 ⊢
      rw [a0, a1, b0, b1]
      simp
  fin_cases i
  · simp only [step, Gh, flipB, Fin.zero_eta, Matrix.cons_val_zero]
    exact (key (x - 1)).1
  · simp only [step, Gh, flipB, Fin.mk_one, Matrix.cons_val_one]
    rw [(key (x + 1)).2]
    simp

/-- **(2b) The mirrored tick is the plain tick with the edge flips, conjugated by the sign of the
back-going amount on the stretch**: `G ∘ (E ∘ step θ) ∘ G`. -/
theorem step_mirror_eq_conj (θ : ℤ → ℂ) (ψ : St) :
    step (mirrorTurn S θ) ψ = G S (E S (step θ (G S ψ))) := by
  rw [step_mirror, ← G_Gh, G_G]

/-- **(2c) `n` ticks of the mirrored rule are `G ∘ (E ∘ step θ)^n ∘ G`.** -/
theorem iterate_mirror (θ : ℤ → ℂ) (n : ℕ) (ψ : St) :
    (step (mirrorTurn S θ))^[n] ψ = G S ((fun φ => E S (step θ φ))^[n] (G S ψ)) := by
  induction n with
  | zero => simp [G_G]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, step_mirror_eq_conj, G_G,
      Function.iterate_succ_apply']

/-- With no edge to the stretch (`S` empty or everything) the mirrored run is the plain run
conjugated by `G` alone. -/
theorem no_edge_mirror (θ : ℤ → ℂ) (h : ∀ x, S x ↔ S (x + 1)) (n : ℕ) (ψ : St) :
    (step (mirrorTurn S θ))^[n] ψ = G S ((step θ)^[n] (G S ψ)) := by
  rw [iterate_mirror]
  congr 2
  have : (fun φ => E S (step θ φ)) = step θ := by
    funext φ; exact E_no_edge S _ h
  rw [this]

/-- The two amounts' sizes squared at a place. -/
noncomputable def dens (φ : St) (x : ℤ) : ℝ := Complex.normSq (φ x 0) + Complex.normSq (φ x 1)

/-- The meeting of the two amounts: the real part of `Ā·B`. -/
noncomputable def meet (φ : St) (x : ℤ) : ℝ := ((starRingEnd ℂ) (φ x 0) * φ x 1).re

theorem normSq_sgn_mul (s : ℂ) (hs : s * s = 1) (z : ℂ) : Complex.normSq (s * z) = Complex.normSq z := by
  have : Complex.normSq s * Complex.normSq s = 1 := by
    rw [← Complex.normSq_mul, hs]; simp
  have h1 : Complex.normSq s = 1 := by
    have h0 : 0 ≤ Complex.normSq s := Complex.normSq_nonneg s
    nlinarith
  rw [Complex.normSq_mul, h1, one_mul]

theorem dens_G (ψ : St) (x : ℤ) : dens (G S ψ) x = dens ψ x := by
  unfold dens G flipB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [normSq_sgn_mul _ (sgn_mul_self S x)]

theorem meet_G (ψ : St) (x : ℤ) : meet (G S ψ) x = (if S x then -1 else 1) * meet ψ x := by
  unfold meet G flipB sgn
  by_cases h : S x <;> simp [h]

/-- The run is not told apart by densities: the mirrored run and the plain run with edge flips
(started from the gauge-flipped state) have the same densities at every tick and place, and the
meeting changes sign inside `S` and nowhere else. -/
theorem density_meeting_mirror (θ : ℤ → ℂ) (n : ℕ) (ψ : St) (x : ℤ) :
    dens ((step (mirrorTurn S θ))^[n] ψ) x =
        dens ((fun φ => E S (step θ φ))^[n] (G S ψ)) x ∧
      meet ((step (mirrorTurn S θ))^[n] ψ) x =
        (if S x then -1 else 1) * meet ((fun φ => E S (step θ φ))^[n] (G S ψ)) x := by
  rw [iterate_mirror]
  exact ⟨dens_G S _ x, meet_G S _ x⟩

/-- A state with no back-going amount on the stretch is fixed by `G` (the packet starts outside). -/
theorem gauge_fixed (ψ : St) (h : ∀ x, S x → ψ x 1 = 0) : G S ψ = ψ := by
  funext x i
  fin_cases i
  · simp [G, flipB]
  · by_cases hx : S x
    · simp [G, flipB, h x hx]
    · simp [G, flipB, sgn, hx]

/-- **(3) For a state starting outside the stretch**: the mirrored run and the plain run with the
edge flips `E` have the same densities at every tick and place; the meeting is the same outside
`S` and has the opposite sign inside. -/
theorem density_same_meeting_flips (θ : ℤ → ℂ) (ψ : St) (h : ∀ x, S x → ψ x 1 = 0) (n : ℕ) (x : ℤ) :
    dens ((step (mirrorTurn S θ))^[n] ψ) x = dens ((fun φ => E S (step θ φ))^[n] ψ) x ∧
      meet ((step (mirrorTurn S θ))^[n] ψ) x =
        (if S x then -1 else 1) * meet ((fun φ => E S (step θ φ))^[n] ψ) x := by
  have := density_meeting_mirror S θ n ψ x
  rwa [gauge_fixed S ψ h] at this

theorem meeting_outside (θ : ℤ → ℂ) (ψ : St) (h : ∀ x, S x → ψ x 1 = 0) (n : ℕ) (x : ℤ)
    (hx : ¬ S x) :
    meet ((step (mirrorTurn S θ))^[n] ψ) x = meet ((fun φ => E S (step θ φ))^[n] ψ) x := by
  rw [(density_same_meeting_flips S θ ψ h n x).2]; simp [hx]

theorem meeting_inside (θ : ℤ → ℂ) (ψ : St) (h : ∀ x, S x → ψ x 1 = 0) (n : ℕ) (x : ℤ)
    (hx : S x) :
    meet ((step (mirrorTurn S θ))^[n] ψ) x = -meet ((fun φ => E S (step θ φ))^[n] ψ) x := by
  rw [(density_same_meeting_flips S θ ψ h n x).2]; simp [hx]

end Line

end TopDown.Horizon.MirrorIsSignFlip
