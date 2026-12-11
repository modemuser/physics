import Mathlib

/-!
# With the weights put in, the weak flip is the one charge-keeping bijection of the eight states of three wires; the zigzag's flip share (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-133, MAT-134
**Shows:**
- `equal_charge_pairs`: with the charge weights put in (front 2, back -1, W 3, in thirds; so front = back + W), among the eight states of the three wires (front, back, W) exactly one pair of different states shares a charge: (1,0,0) and (0,1,1).
- `weak_flip_unique`: a bijection of the eight states of the three wires that keeps the charge is the identity or the weak flip `(1,0,0) <-> (0,1,1)`. The flip is a bijection (it is a swap), keeps the charge (`weak_flip_keeps_charge`), and is its own inverse (`weak_flip_involutive`).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- The phase is put in by hand (LATCH_ANGLE); squaring amplitudes is the reader's step; no ones and zeros turn into the angle. Over many days the share of days flipped tends to 1/2 at any nonzero angle.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Matter.PianoSixteen

open Matrix Complex

/-! ## 1. The weak flip -/

/-- Three wires: front, back, W. Charge in thirds, weights put in. -/
def qs (s : Bool × Bool × Bool) : ℤ :=
  (if s.1 then 2 else 0) + (if s.2.1 then -1 else 0) + (if s.2.2 then 3 else 0)

abbrev TT : Bool × Bool × Bool := (true, false, false)
abbrev UU : Bool × Bool × Bool := (false, true, true)

theorem equal_charge_pairs :
    ∀ a b : Bool × Bool × Bool, qs a = qs b → a = b ∨ (a = TT ∧ b = UU) ∨ (a = UU ∧ b = TT) := by
  decide

/-- The weak flip: front 1, back 0, W 0 <-> front 0, back 1, W 1. -/
def weakFlip : Equiv.Perm (Bool × Bool × Bool) := Equiv.swap TT UU

theorem weak_flip_keeps_charge : ∀ s, qs (weakFlip s) = qs s := by decide

theorem weak_flip_involutive : weakFlip * weakFlip = 1 := by
  simp [weakFlip]

theorem weak_flip_unique (σ : Equiv.Perm (Bool × Bool × Bool)) (h : ∀ s, qs (σ s) = qs s) :
    σ = 1 ∨ σ = weakFlip := by
  have hp : ∀ s, σ s = s ∨ (s = TT ∧ σ s = UU) ∨ (s = UU ∧ σ s = TT) := by
    intro s
    rcases equal_charge_pairs (σ s) s (h s) with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  by_cases hT : σ TT = TT
  · left
    apply Equiv.ext; intro s
    rcases hp s with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa using h1
    · subst h1; simp [hT] at h2
    · subst h1
      have : σ UU = σ TT := by rw [h2, hT]
      have := σ.injective this
      exact absurd this (by decide)
  · right
    have hTU : σ TT = UU := by
      rcases hp TT with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd h1 hT
      · exact h2
      · exact absurd h1 (by decide)
    have hUT : σ UU = TT := by
      rcases hp UU with h1 | ⟨h1, _⟩ | ⟨_, h2⟩
      · have : σ UU = σ TT := by rw [h1, hTU]
        exact absurd (σ.injective this) (by decide)
      · exact absurd h1 (by decide)
      · exact h2
    apply Equiv.ext; intro s
    rcases hp s with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs1 : s ≠ TT := fun e => by subst e; exact hT h1
      have hs2 : s ≠ UU := fun e => by subst e; rw [hUT] at h1; exact absurd h1 (by decide)
      simp [weakFlip, Equiv.swap_apply_of_ne_of_ne hs1 hs2, h1]
    · subst h1; simp [weakFlip, h2]
    · subst h1; simp [weakFlip, h2]

/-- Two wires only: front, back, weights 2 and -1. -/
def qs2 (s : Bool × Bool) : ℤ := (if s.1 then 2 else 0) + (if s.2 then -1 else 0)

theorem qs2_injective : Function.Injective qs2 := by decide

theorem two_wires_none (σ : Equiv.Perm (Bool × Bool)) (h : ∀ s, qs2 (σ s) = qs2 s) : σ = 1 := by
  apply Equiv.ext; intro s
  exact qs2_injective (h s)

/-! ## 2. The three-beat day with the latch in the middle -/

/-- The quarter turn then Hadamard on the pair (u, d + W), unnormalised (BoxRefocus `hs`). -/
def Mm : Matrix (Fin 2) (Fin 2) ℂ := !![1, I; 1, -I]

/-- The latch: a phase `z` on the flipped state. -/
def Lz (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, z]

theorem day_entries (z : ℂ) :
    Mm * Mm * Lz z * Mm =
      !![(1 + I) * (z + 1), (1 - I) * (z - 1); (-1 + I) * (z - 1), (1 + I) * (z + 1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mm, Lz, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem no_flip_without_latch : (Mm * Mm * Lz 1 * Mm) 1 0 = 0 := by
  rw [day_entries]; simp

theorem normSq_flip_entry (z : ℂ) : Complex.normSq ((Mm * Mm * Lz z * Mm) 1 0) = 2 * Complex.normSq (z - 1) := by
  rw [day_entries]
  simp [Complex.normSq_mul]
  have : Complex.normSq (-1 + I) = 2 := by simp [Complex.normSq_apply]; norm_num
  rw [this]; simp

theorem normSq_stay_entry (z : ℂ) : Complex.normSq ((Mm * Mm * Lz z * Mm) 0 0) = 2 * Complex.normSq (z + 1) := by
  rw [day_entries]
  simp [Complex.normSq_mul]
  have : Complex.normSq (1 + I) = 2 := by simp [Complex.normSq_apply]; norm_num
  rw [this]; simp

theorem stay_plus_flip (z : ℂ) (hz : Complex.normSq z = 1) :
    (Complex.normSq ((Mm * Mm * Lz z * Mm) 0 0) + Complex.normSq ((Mm * Mm * Lz z * Mm) 1 0)) / 8 = 1 := by
  rw [normSq_stay_entry, normSq_flip_entry]
  simp only [Complex.normSq_apply] at hz ⊢
  simp
  nlinarith [hz]

/-- The share that flips, for a latch of angle `theta`: `sin^2(theta/2)`. -/
theorem flip_share (θ : ℝ) :
    Complex.normSq ((Mm * Mm * Lz (Complex.exp (θ * I)) * Mm) 1 0) / 8 = (1 - Real.cos θ) / 2 := by
  rw [normSq_flip_entry, Complex.exp_mul_I]
  simp [Complex.normSq_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem flip_share_quarter :
    Complex.normSq ((Mm * Mm * Lz (Complex.exp ((Real.pi / 2 : ℝ) * I)) * Mm) 1 0) / 8 = 1 / 2 := by
  rw [flip_share]; simp

end TopDown.Matter.PianoSixteen
