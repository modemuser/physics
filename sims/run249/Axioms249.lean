import Mathlib

/-!
# Run 249 — momentum on the 6-neighbour lattice cannot spread sideways

Labels: `plane_momentum_stream`, `plane_momentum_invariant`, `six_axis_plane_invariant`
*new to us (the 2D HPP lattice gas has the same kind of spurious invariant: textbook, Frisch–Hasslacher–Pomeau 1986)*.

Setting: a periodic box `Cell n = ZMod n × ZMod n × ZMod n`, walkers with velocities from a finite set `V`.
`f p c` is the number (or mean number) of walkers in cell `p` with velocity `c`, read right after the
collisions of a step. One step of a lattice gas is **streaming** (`f' p c = f (p - shift c) c`: every walker moves
by its velocity) followed by a **collision** that acts cell by cell and conserves each cell's momentum.

The y-momentum of the plane `x = x₀` is `Σ_{p.1 = x₀} Σ_c vy c · f p c`.

If every velocity that carries y-momentum has no x-component (`vy c ≠ 0 → (shift c).1 = 0`), which is true
for the 6 axis velocities of physics's lattice, then streaming and any momentum-conserving collision keep the
y-momentum of **every** plane `x = x₀` separately. So conserved momentum cannot diffuse across planes: zero
shear viscosity, no 1/r³ dragging. The 18-velocity set (with edges such as (1,1,0)) violates the hypothesis.
-/

namespace Physics

open Finset

noncomputable section

/-- Cells of a periodic box of side `n`. -/
abbrev Cell (n : ℕ) := ZMod n × ZMod n × ZMod n

variable {n : ℕ} [NeZero n] {V : Type*} [Fintype V]

/-- y-momentum of the plane `x = x₀`. -/
def planeMomY (vy : V → ℝ) (f : Cell n → V → ℝ) (x₀ : ZMod n) : ℝ :=
  ∑ p ∈ univ.filter (fun p : Cell n => p.1 = x₀), ∑ c, vy c * f p c

/-- Streaming: every walker moves by its velocity. -/
def stream (shift : V → Cell n) (f : Cell n → V → ℝ) : Cell n → V → ℝ :=
  fun p c => f (p - shift c) c

/-- Shifting by a vector with zero x-component maps the plane `x = x₀` onto itself. -/
lemma plane_sum_shift (g : Cell n → ℝ) (s : Cell n) (hs : s.1 = 0) (x₀ : ZMod n) :
    ∑ p ∈ univ.filter (fun p : Cell n => p.1 = x₀), g (p - s) =
      ∑ p ∈ univ.filter (fun p : Cell n => p.1 = x₀), g p := by
  refine Finset.sum_nbij' (fun p => p - s) (fun p => p + s) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    simp [Prod.fst_sub, hs, hp]
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    simp [Prod.fst_add, hs, hp]
  · intro p _; simp
  · intro p _; simp
  · intro p _; rfl

/-- **Streaming keeps the y-momentum of every plane `x = x₀`** when velocities that carry
y-momentum have no x-component. -/
theorem plane_momentum_stream (shift : V → Cell n) (vy : V → ℝ)
    (hv : ∀ c, vy c ≠ 0 → (shift c).1 = 0) (f : Cell n → V → ℝ) (x₀ : ZMod n) :
    planeMomY vy (stream shift f) x₀ = planeMomY vy f x₀ := by
  unfold planeMomY stream
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases h : vy c = 0
  · simp [h]
  · rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    exact plane_sum_shift (fun p => f p c) (shift c) (hv c h) x₀

/-- A collision acts cell by cell and conserves each cell's y-momentum. -/
def ConservesMomY (vy : V → ℝ) (C : (Cell n → V → ℝ) → (Cell n → V → ℝ)) : Prop :=
  ∀ f p, ∑ c, vy c * C f p c = ∑ c, vy c * f p c

/-- **Any momentum-conserving lattice gas on such a velocity set keeps the y-momentum of every plane
`x = x₀`, for all time.** The collisions may change at every step (`C k`), e.g. random pairings. -/
theorem plane_momentum_invariant (shift : V → Cell n) (vy : V → ℝ)
    (hv : ∀ c, vy c ≠ 0 → (shift c).1 = 0)
    (C : ℕ → (Cell n → V → ℝ) → (Cell n → V → ℝ)) (hC : ∀ k, ConservesMomY vy (C k))
    (f₀ : Cell n → V → ℝ) (x₀ : ZMod n) :
    ∀ t : ℕ, planeMomY vy (Nat.rec f₀ (fun k f => C k (stream shift f)) t) x₀ = planeMomY vy f₀ x₀ := by
  intro t
  induction t with
  | zero => rfl
  | succ k ih =>
    have hcoll : ∀ g, planeMomY vy (C k g) x₀ = planeMomY vy g x₀ := by
      intro g
      unfold planeMomY
      exact Finset.sum_congr rfl (fun p _ => hC k g p)
    simp only
    rw [hcoll, plane_momentum_stream shift vy hv, ih]

/-- The six axis velocities of physics's cubic lattice. -/
inductive Dir6 | px | mx | py | my | pz | mz
  deriving DecidableEq

instance : Fintype Dir6 where
  elems := {.px, .mx, .py, .my, .pz, .mz}
  complete := by intro c; cases c <;> simp

/-- Displacement of each axis velocity. -/
def Dir6.shift (n : ℕ) : Dir6 → Cell n
  | .px => (1, 0, 0) | .mx => (-1, 0, 0)
  | .py => (0, 1, 0) | .my => (0, -1, 0)
  | .pz => (0, 0, 1) | .mz => (0, 0, -1)

/-- y-component of each axis velocity. -/
def Dir6.vy : Dir6 → ℝ
  | .py => 1 | .my => -1 | _ => 0

/-- **physics's lattice:** with the six axis velocities, every momentum-conserving walker gas keeps the
y-momentum of each plane `x = x₀` forever. -/
theorem six_axis_plane_invariant (C : ℕ → (Cell n → Dir6 → ℝ) → (Cell n → Dir6 → ℝ))
    (hC : ∀ k, ConservesMomY Dir6.vy (C k)) (f₀ : Cell n → Dir6 → ℝ) (x₀ : ZMod n) (t : ℕ) :
    planeMomY Dir6.vy (Nat.rec f₀ (fun k f => C k (stream (Dir6.shift n) f)) t) x₀ =
      planeMomY Dir6.vy f₀ x₀ := by
  refine plane_momentum_invariant (Dir6.shift n) Dir6.vy ?_ C hC f₀ x₀ t
  intro c hc
  cases c <;> simp_all [Dir6.vy, Dir6.shift]

/-- **The existing walk forgets momentum.** For an unbiased hop (each of the 6 directions with
probability 1/6, independent of the past), the mean velocity after the hop is 0, whatever came before. -/
theorem walk_forgets (vx : Dir6 → ℝ) (hsym : vx .px = -vx .mx ∧ vx .py = -vx .my ∧ vx .pz = -vx .mz) :
    ∑ c, (1 / 6 : ℝ) * vx c = 0 := by
  obtain ⟨h1, h2, h3⟩ := hsym
  have : (univ : Finset Dir6) = {.px, .mx, .py, .my, .pz, .mz} := by
    ext c; cases c <;> simp
  rw [this]
  simp [Finset.sum_insert, h1, h2, h3]

end

end Physics
#print axioms Physics.plane_momentum_stream
#print axioms Physics.plane_momentum_invariant
#print axioms Physics.six_axis_plane_invariant
#print axioms Physics.walk_forgets
