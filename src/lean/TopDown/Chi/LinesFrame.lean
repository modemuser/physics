import TopDown.Chi.LinesAndTables

/-!
# The four lines as a frame of space-time; what the even ten and the odd six hold (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-079, MAT-043
**Shows:**
- Formalises top-down statements including frame_reads, frame_unique, quadratic_is_linear, ticking_odd, ticking_even, smooth_table.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- The reading used (halves on a line arrived from the two cells along it) is not derived from scattering; nothing in time.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.LinesFrame

/-- **Any four numbers on the lattice's four lines are a number and a vector along the lines.** -/
theorem frame_reads (g1 g2 g3 g4 : ℝ) :
    g1 = (g1 + g2 + g3 + g4) / 4 + (g1 + g2 - g3 - g4) / 4 + (g1 - g2 + g3 - g4) / 4 +
        (g1 - g2 - g3 + g4) / 4 ∧
    g2 = (g1 + g2 + g3 + g4) / 4 + (g1 + g2 - g3 - g4) / 4 - (g1 - g2 + g3 - g4) / 4 -
        (g1 - g2 - g3 + g4) / 4 ∧
    g3 = (g1 + g2 + g3 + g4) / 4 - (g1 + g2 - g3 - g4) / 4 + (g1 - g2 + g3 - g4) / 4 -
        (g1 - g2 - g3 + g4) / 4 ∧
    g4 = (g1 + g2 + g3 + g4) / 4 - (g1 + g2 - g3 - g4) / 4 - (g1 - g2 + g3 - g4) / 4 +
        (g1 - g2 - g3 + g4) / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **And only one.** The four directions `(1; m k)` are independent. -/
theorem frame_unique (t0 tx ty tz : ℝ) (h1 : t0 + tx + ty + tz = 0) (h2 : t0 + tx - ty - tz = 0)
    (h3 : t0 - tx + ty - tz = 0) (h4 : t0 - tx - ty + tz = 0) :
    t0 = 0 ∧ tx = 0 ∧ ty = 0 ∧ tz = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **On the lattice's lines a second slope along a line reads as a slope.** `s` are the signs
of a line (`s₁s₂s₃ = 1`), `H` a symmetric table. -/
theorem quadratic_is_linear (s1 s2 s3 hxx hyy hzz hxy hyz hzx : ℝ) (q1 : s1 ^ 2 = 1)
    (q2 : s2 ^ 2 = 1) (q3 : s3 ^ 2 = 1) (hs : s1 * s2 * s3 = 1) :
    hxx * s1 ^ 2 + hyy * s2 ^ 2 + hzz * s3 ^ 2 + 2 * (hxy * (s1 * s2) + hyz * (s2 * s3) +
        hzx * (s3 * s1)) =
      hxx + hyy + hzz + 2 * (hyz * s1 + hzx * s2 + hxy * s3) := by
  have e12 : s1 * s2 = s3 := by linear_combination s3 * hs - s1 * s2 * q3
  have e23 : s2 * s3 = s1 := by linear_combination s1 * hs - s2 * s3 * q1
  have e31 : s3 * s1 = s2 := by linear_combination s2 * hs - s3 * s1 * q2
  rw [e12, e23, e31, q1, q2, q3]; ring

/-- The product of two directions. -/
def dot (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- The cross product of `a`, `b` along the cross product of `c`, `d`. -/
def crossDot (a b c d : Fin 3 → ℝ) : ℝ :=
  (a 1 * b 2 - a 2 * b 1) * (c 1 * d 2 - c 2 * d 1) +
    (a 2 * b 0 - a 0 * b 2) * (c 2 * d 0 - c 0 * d 2) +
    (a 0 * b 1 - a 1 * b 0) * (c 0 * d 1 - c 1 * d 0)

/-- A line's ticking in a smooth field: a half, less half the slope along the line. -/
noncomputable def tick (g m : Fin 3 → ℝ) : ℝ := (1 - dot g m) / 2

variable {ι : Type*}

/-- **The odd part of the tickings**: the slope of the difference and the cross product. -/
theorem ticking_odd (m : ι → Fin 3 → ℝ) (gp gm : Fin 3 → ℝ) (k l : ι) :
    tick gp (m k) * tick gm (m l) - tick gp (m l) * tick gm (m k) =
      1 / 4 * ((dot gm (m k) - dot gp (m k)) - (dot gm (m l) - dot gp (m l)) +
        crossDot gp gm (m k) (m l)) := by
  unfold tick dot crossDot; ring

/-- **The even part of the tickings**: a half, the slope of the sum, and the cross term. -/
theorem ticking_even (m : ι → Fin 3 → ℝ) (gp gm : Fin 3 → ℝ) (k l : ι) :
    tick gp (m k) * tick gm (m l) + tick gp (m l) * tick gm (m k) =
      1 / 2 - 1 / 4 * ((dot gp (m k) + dot gm (m k)) + (dot gp (m l) + dot gm (m l))) +
        1 / 4 * (dot gp (m k) * dot gm (m l) + dot gm (m k) * dot gp (m l)) := by
  unfold tick dot; ring

/-- **The cross meeting in a smooth field**: the tickings' product less the product of the two
fields along the product of the two lines. -/
theorem smooth_table (m : ι → Fin 3 → ℝ) (gp gm : Fin 3 → ℝ) (up um : ℝ) (k l : ι) :
    LinesAndTables.crossM (fun k l => dot (m k) (m l)) (fun i => tick gp (m i))
        (fun _ => up / 2) (fun i => tick gm (m i)) (fun _ => um / 2) k l =
      tick gp (m k) * tick gm (m l) - up * um / 4 * dot (m k) (m l) := by
  unfold LinesAndTables.crossM; ring

/-- **The odd part of the tickings is one simple piece**: its time–space part
`τ₀₊τ⃗₋ − τ₀₋τ⃗₊` is at right angles to its space–space part `τ⃗₊ × τ⃗₋`. -/
theorem ticking_simple (ap am : ℝ) (vp vm : Fin 3 → ℝ) :
    (ap * vm 0 - am * vp 0) * (vp 1 * vm 2 - vp 2 * vm 1) +
      (ap * vm 1 - am * vp 1) * (vp 2 * vm 0 - vp 0 * vm 2) +
      (ap * vm 2 - am * vp 2) * (vp 0 * vm 1 - vp 1 * vm 0) = 0 := by ring

/-- **Bits alone give the exact flux.** `dχ`, `dψ` are the slopes of `χ`, `ψ` times the cell
size; the forward half on line `k` is `(χ − dχ·m k)/4`. -/
theorem bits_odd (m : ι → Fin 3 → ℝ) (χ ψ : ℝ) (dχ dψ : Fin 3 → ℝ) (k l : ι) :
    (χ - dot dχ (m k)) / 4 * ((ψ - dot dψ (m l)) / 4) -
        (χ - dot dχ (m l)) / 4 * ((ψ - dot dψ (m k)) / 4) =
      1 / 16 * ((ψ * dot dχ (m l) - χ * dot dψ (m l)) - (ψ * dot dχ (m k) - χ * dot dψ (m k)) +
        crossDot dχ dψ (m k) (m l)) := by
  unfold dot crossDot; ring

end TopDown.Chi.LinesFrame
