import Mathlib

/-!
# Counting down the rungs (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-077, MAT-002, STA-036
**Shows:**
- Formalises top-down statements including links_step, simplex_is_table, disagreements, first_disagreement, six_in_four, five_in_three.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Not adopted and in no paper (to be decided); a lattice with two share-fields is not built.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.RungCountDown

/-- One more cell brings as many new links as there were cells. -/
theorem links_step (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring

/-- `d + 1` cells have as many links as a table in `d` directions has entries. -/
theorem simplex_is_table (d : ℕ) : 2 * (d + 1).choose 2 = d * (d + 1) := by
  induction d with
  | zero => decide
  | succ k ih => rw [links_step, Nat.mul_add, ih]; ring

/-- Twice the links of `d + 1 + j` cells, plus twice the six-like count of moves of a rigid shape,
is twice the placings plus twice the links left over. -/
theorem disagreements (d j : ℕ) :
    (d + 1 + j) * (d + j) + d * (d + 1) = 2 * ((d + 1 + j) * d) + (j + 1) * j := by ring

/-- With one cell more than a table needs (`j = 1`), exactly one link is left over. -/
theorem first_disagreement (d : ℕ) :
    (d + 2) * (d + 1) + d * (d + 1) = 2 * ((d + 2) * d) + 2 * 1 := by ring

theorem six_in_four : Nat.choose 6 2 = (6 * 4 - 10) + 1 := by decide
theorem five_in_three : Nat.choose 5 2 = (5 * 3 - 6) + 1 := by decide
theorem four_in_two : Nat.choose 4 2 = (4 * 2 - 3) + 1 := by decide

/-- The two equations alike in all directions hold exactly when each share obeys the plain rule. -/
theorem shares_plain (α ω LA LW : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) :
    (ω * LA - α * LW = 0 ∧ ω * LA + 7 * α * LW = 0) ↔ (LA = 0 ∧ LW = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hW : LW = 0 := by
      have : 8 * α * LW = 0 := by linear_combination h2 - h1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (by linarith : α = 0) hα
      · exact h
    have hA : LA = 0 := by
      have : ω * LA = 0 := by rw [hW] at h1; linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hω
      · exact h
    exact ⟨hA, hW⟩
  · rintro ⟨rfl, rfl⟩; constructor <;> ring

/-- The five-number part is the second change of the product less four times the product of slopes. -/
theorem leftover_product (α ω : ℝ) (a w : Fin 3 → ℝ) (A W : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    α * W i j + ω * A i j - 3 * (a i * w j + a j * w i)
      = (α * W i j + ω * A i j + a i * w j + a j * w i) - 4 * (a i * w j + a j * w i) := by ring

/-- With `α = (1 − u)/2`, `ω = (1 + u)/2`: slopes `∓g/2`, second changes `∓H/2`. -/
theorem leftover_one_field (u : ℝ) (g : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    (1 - u) / 2 * (H i j / 2) + (1 + u) / 2 * (-(H i j) / 2)
        - 3 * ((-(g i) / 2) * (g j / 2) + (-(g j) / 2) * (g i / 2))
      = (3 * (g i * g j) - u * H i j) / 2 := by ring

/-- For one field `U = 2u` the leftover is paper III's formula: `−E/(αω)` has the numerator of
`(U ∂∂U − 3 ∂U ∂U)/(8αω)` (`RicciHarmonic.ricci_ij_U`), which `RulerRepair.repair_second_order` cancels. -/
theorem leftover_is_paper_ricci (u : ℝ) (g : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    -((3 * (g i * g j) - u * H i j) / 2)
      = ((2 * u) * (2 * H i j) - 3 * ((2 * g i) * (2 * g j))) / 8 := by ring

/-! ## The body, counted down

A body is one link of the solid. Its phase along the link is its mass times the link's length. In a
cell with clock `N` and ruler `L`, a link one tick long that goes `v` in space has squared length
`s² = N² − L² v²`. The phase per tick is `−m s`; its slope in `v` is the momentum, and momentum times
`v` less the phase is the energy. -/

/-- Momentum times speed, less the phase per tick, is the energy `m N² / s`. -/
theorem link_energy (m N L v s : ℝ) (hs : s ≠ 0) (hs2 : s ^ 2 = N ^ 2 - L ^ 2 * v ^ 2) :
    (m * L ^ 2 * v / s) * v + m * s = m * N ^ 2 / s := by
  field_simp
  linear_combination m * hs2

/-- **The body's law from the link's length.** Energy and momentum of a body whose phase is its mass
times the length of the link obey `E² = N² m² + (N/L)² p²`. -/
theorem link_shell (m N L v s : ℝ) (hs : s ≠ 0) (hL : L ≠ 0)
    (hs2 : s ^ 2 = N ^ 2 - L ^ 2 * v ^ 2) :
    (m * N ^ 2 / s) ^ 2 = N ^ 2 * m ^ 2 + (N / L) ^ 2 * (m * L ^ 2 * v / s) ^ 2 := by
  have h : (m * N ^ 2 / s) ^ 2 - (N ^ 2 * m ^ 2 + (N / L) ^ 2 * (m * L ^ 2 * v / s) ^ 2)
      = m ^ 2 * N ^ 2 * (N ^ 2 - L ^ 2 * v ^ 2 - s ^ 2) / s ^ 2 := by
    field_simp
    ring
  have h0 : N ^ 2 - L ^ 2 * v ^ 2 - s ^ 2 = 0 := by linarith
  rw [h0] at h
  simp at h
  linarith

/-- That law is the small-angle form of the lattice's law for the body (paper II): dwell cosine
`N/L`, mass angle `m L`. -/
theorem link_shell_lattice_form (m N L p : ℝ) (hL : L ≠ 0) :
    N ^ 2 * m ^ 2 + (N / L) ^ 2 * p ^ 2 = (N / L) ^ 2 * ((m * L) ^ 2 + p ^ 2) := by
  field_simp

/-- The same law with all ten numbers: clock `N`, the table `h` of the inverse ruler, the flow `F`. -/
noncomputable def shell (E m N : ℝ) (h : Fin 3 → Fin 3 → ℝ) (F p : Fin 3 → ℝ) : ℝ :=
  -(E / N) ^ 2 + ∑ i, ∑ j, h i j * (p i + E * F i) * (p j + E * F j) + m ^ 2

/-- Without flow the three offsets drop out. -/
theorem shell_no_flow (E m N : ℝ) (h : Fin 3 → Fin 3 → ℝ) (p : Fin 3 → ℝ) :
    shell E m N h (fun _ => 0) p = -(E / N) ^ 2 + ∑ i, ∑ j, h i j * p i * p j + m ^ 2 := by
  simp [shell]

/-- With a ruler alike in all directions and no flow, the ten-number law is the two-share law. -/
theorem shell_two_shares (E m N L : ℝ) (p : Fin 3 → ℝ) (hN : N ≠ 0) (hL : L ≠ 0) :
    shell E m N (fun i j => if i = j then 1 / L ^ 2 else 0) (fun _ => 0) p = 0
      ↔ E ^ 2 = N ^ 2 * m ^ 2 + (N / L) ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
  simp only [shell, Fin.sum_univ_three]
  simp
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    field_simp
    field_simp at h
    linarith

/-! ## The same law in three writings: clock and ruler, the two shares, the chronon -/

/-- In the two shares, clock `α/ω` and ruler `(2ω)²`: `E² = (α/ω)² m² + (α/4ω³)² p²`. -/
theorem shell_in_shares (α ω m P : ℝ) (hω : ω ≠ 0) :
    (α / ω) ^ 2 * m ^ 2 + ((α / ω) / (2 * ω) ^ 2) ^ 2 * P
      = (α / ω) ^ 2 * m ^ 2 + (α / (4 * ω ^ 3)) ^ 2 * P := by
  field_simp
  ring

/-- Light's slowness, ruler over clock, in the shares: `4ω³/α`. -/
theorem slowness_in_shares (α ω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) :
    (2 * ω) ^ 2 / (α / ω) = 4 * ω ^ 3 / α := by
  field_simp
  ring

/-- **The chronon's form.** Read the body's energy by the cell's clock, `t = E/N`, and its momentum
by the cell's ruler, `x = p/L`. Then the law is `t² − |x|² = m²`: the determinant of the chronon
`t·1 + x·σ` is the mass squared. -/
theorem chronon_shell (E m N L : ℝ) (p : Fin 3 → ℝ) (hN : N ≠ 0) (hL : L ≠ 0) :
    (E / N) ^ 2 - ((p 0 / L) ^ 2 + (p 1 / L) ^ 2 + (p 2 / L) ^ 2) = m ^ 2
      ↔ E ^ 2 = N ^ 2 * m ^ 2 + (N / L) ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    field_simp
    field_simp at h
    linarith

end TopDown.Chi.RungCountDown
