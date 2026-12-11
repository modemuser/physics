import Mathlib
import Physics.Tick.TheSquareOfTheCopies
import Physics.Tick.TheLadderOfFour
import Physics.Tick.CountsOfARoot
import Physics.SpaceTime.TurningGenerationsTurnsLinks
import Physics.Matter.ABodyGivesOffAFrame

/-!
# The frame under the charges (`TheFrameUnderTheCharges`)

**Records:** CRY-1740
**Shows:**
- `turn_of_four_fixes_the_generations_group`: every integer vector `g` perpendicular to `alpha_7`, `alpha_8` and `theta` is fixed by `C4`. (`perp_iff`: these are the vectors whose coordinates on nodes 6, 7, 8 vanish.)
- `charge_moves_the_frame_along_time`: for such a `g` and EVERY integer vector `a`, `frame4 (s_g a) i = frame4 a i - ⟨a, g⟩ f(g)` on each of the four links.
- `the_forty`: the roots perpendicular to `alpha_7`, `alpha_8`, `theta` are exactly 40, their day sums `-6..6` come `2, 1, 3, 3, 6, 4, 2, 4, 6, 3, 3, 1, 2` times; `alpha_1`, `alpha_3`, `alpha_1 + alpha_3` have day sums `-2, -2, -4` and `alpha_2` has `-3`.
- `colour_is_a_clock_of_three`: with `c = s_{alpha_1} s_{alpha_3}` (`colourTurn`, of order three on every vector), for every root `a` with `⟨a, alpha_1⟩`, `⟨a, alpha_3⟩` not both zero that is not a combination of `alpha_1` and `alpha_3` alone: `a, c a, c² a` are distinct, have one spatial part, their own times differ.
- `one_colour_is_space_like`: for each of the 96 ladder roots (`isOddN6`) with `⟨a, alpha_1⟩`, `⟨a, alpha_3⟩` not both zero, exactly one of `a, c a, c² a` has own time `2` or `-2`, and exactly one has `massSq < 0`.
**Does not show:**
- The formula of `T` in `Y`, `T_3`, the colour weights and `B - L` (`T = -4Y - 12T_3 - 8w_1 - 8w_2 - 10(B - L)`, computed in run 1973), which needs the labels; that a frame is what is measured; anything about sets of several roots (colourless sets, run 1972); the other orders of the turn of four; that the forty are a.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.TheFrameUnderTheCharges

open Matrix
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.ThreeSixtyFours (pairD)
open Physics.Stack.LineOfSix (mir)
open Physics.Tick.TickIsThreeClocks (theta)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulVec8_eq pair8 pair_eq_pair8 E8Tab)
open Physics.Tick.TheSquareOfTheCopies
  (C4 C4_2 C4inv pairD_eq_pair c4FixedVecs b0Vec b1Vec b2Vec b3Vec f08 f18 f28 f38)
open Physics.Tick.TheLadderOfFour (isOddN6)
open Physics.Tick.CountsOfARoot (daySum bDualV8_eq dotV8 toV8 bDualV8)
open Physics.SpaceTime.TurningGenerationsTurnsLinks (frame4)
open Physics.Matter.ABodyGivesOffAFrame (ownTime massSq)

set_option maxHeartbeats 4000000

/-! ## The frame in coordinates -/

/-- The spatial part of a frame, times four: `4 f_i - T`. -/
def spatial (f : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => 4 * f i - ownTime f

/-- The four day sums of `v`, each raised by `d`. -/
def shifted (v : Vec8) (d : ℤ) : Fin 4 → ℤ := ![f08 v + d, f18 v + d, f28 v + d, f38 v + d]

theorem daySum_eq_f08 (v : Vec8) : daySum v = f08 v := by
  rw [← bDualV8_eq]; simp only [dotV8, toV8, bDualV8, f08]; ring

/-- The project's frame, on the simple-root coordinates. -/
theorem frame4_eq (a : Vec8) : frame4 a = shifted a 0 := by
  simp only [frame4, daySum_eq_f08, mulVec8_eq]
  ext i
  fin_cases i <;>
    simp [shifted, mulVec8, f08, f18, f28, f38, C4, C4_2, C4inv] <;>
    ring

theorem pair_node (g : Vec8) :
    pair g (node 0) = 2 * g 0 - g 2 ∧ pair g (node 1) = 2 * g 1 - g 3 ∧
    pair g (node 2) = 2 * g 2 - g 0 - g 3 ∧
    pair g (node 6) = 2 * g 6 - g 5 - g 7 ∧ pair g (node 7) = 2 * g 7 - g 6 ∧
    pair g theta = g 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← pairD_eq_pair] <;>
    simp [pairD, node, theta] <;> ring

/-- Perpendicular to `alpha_7`, `alpha_8`, `theta`: no coordinate on nodes 6, 7, 8. -/
theorem perp_iff (g : Vec8) :
    (pair g (node 6) = 0 ∧ pair g (node 7) = 0 ∧ pair g theta = 0) ↔
      (g 5 = 0 ∧ g 6 = 0 ∧ g 7 = 0) := by
  obtain ⟨-, -, -, e6, e7, eθ⟩ := pair_node g
  rw [e6, e7, eθ]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## 1. The turn of four fixes the group of one generation -/

theorem turn_of_four_fixes_the_generations_group (g : Vec8)
    (h7 : pair g (node 6) = 0) (h8 : pair g (node 7) = 0) (hθ : pair g theta = 0) :
    C4 *ᵥ g = g := by
  obtain ⟨h5, h6, h7'⟩ := (perp_iff g).1 ⟨h7, h8, hθ⟩
  rw [mulVec8_eq]
  ext i
  fin_cases i <;> simp [mulVec8, C4, h5, h6, h7']

/-! ## 2. A charge moves the frame only along time -/

theorem charge_moves_the_frame_along_time (g a : Vec8)
    (h7 : pair g (node 6) = 0) (h8 : pair g (node 7) = 0) (hθ : pair g theta = 0) :
    ∀ i, frame4 (mir g a) i = frame4 a i - pair a g * daySum g := by
  obtain ⟨h5, h6, h7'⟩ := (perp_iff g).1 ⟨h7, h8, hθ⟩
  rw [← pairD_eq_pair, daySum_eq_f08, frame4_eq, frame4_eq]
  intro i
  fin_cases i <;>
    simp [shifted, mir, f08, f18, f28, f38, h5, h6, h7'] <;> ring

theorem charge_changes_only_the_own_time (g a : Vec8)
    (h7 : pair g (node 6) = 0) (h8 : pair g (node 7) = 0) (hθ : pair g theta = 0) :
    ownTime (frame4 (mir g a)) = ownTime (frame4 a) - 4 * (pair a g * daySum g) ∧
    spatial (frame4 (mir g a)) = spatial (frame4 a) := by
  have h := charge_moves_the_frame_along_time g a h7 h8 hθ
  have hT : ownTime (frame4 (mir g a)) = ownTime (frame4 a) - 4 * (pair a g * daySum g) := by
    simp only [ownTime, Fin.sum_univ_four, h]; ring
  refine ⟨hT, ?_⟩
  funext i
  simp only [spatial, hT, h]; ring

/-! ## 6. Own time is a charge -/

/-- `tau`, on the simple roots. -/
def tau : Vec8 := ![0, 6, 8, 24, 10, 0, 0, 0]

theorem tau_eq_sum : tau = ∑ i : Fin 4, c4FixedVecs i := by
  ext j
  fin_cases j <;> simp [tau, Fin.sum_univ_four, c4FixedVecs, b0Vec, b1Vec, b2Vec, b3Vec]

/-- The own time on the simple-root coordinates. -/
def tOf (a : Vec8) : ℤ := -8 * a 0 - 12 * a 1 - 8 * a 2 + 24 * a 3 - 4 * a 4 - 10 * a 5

theorem ownTime_shifted (a : Vec8) (d : ℤ) : ownTime (shifted a d) = tOf a + 4 * d := by
  simp [ownTime, shifted, Fin.sum_univ_four, f08, f18, f28, f38, tOf]; ring

theorem own_time_is_a_charge (a : Vec8) :
    ownTime (frame4 a) = pair a tau ∧
    ownTime (frame4 a) = -8 * a 0 - 12 * a 1 - 8 * a 2 + 24 * a 3 - 4 * a 4 - 10 * a 5 ∧
    tau = ∑ i : Fin 4, c4FixedVecs i := by
  refine ⟨?_, ?_, tau_eq_sum⟩
  · rw [frame4_eq, ownTime_shifted, pair_eq_pair8]
    simp [pair8, E8Tab, tau, tOf, Fin.sum_univ_eight]; ring
  · rw [frame4_eq, ownTime_shifted, tOf]; ring

/-! ## 3. The forty -/

/-- The roots of E8 perpendicular to `alpha_7`, `alpha_8` and `theta`. -/
def forty : List Vec8 :=
  rl.filter fun v => decide (pair v (node 6) = 0 ∧ pair v (node 7) = 0 ∧ pair v theta = 0)

private lemma forty_eq :
    forty = rl.filter fun v => decide (v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0) := by
  unfold forty
  congr 1
  funext v
  exact decide_eq_decide.2 (perp_iff v)

theorem the_forty :
    forty.length = 40 ∧
    ([-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6].map fun k : ℤ =>
        (forty.filter fun v => decide (daySum v = k)).length) =
      [2, 1, 3, 3, 6, 4, 2, 4, 6, 3, 3, 1, 2] ∧
    node 0 ∈ forty ∧ node 2 ∈ forty ∧ node 0 + node 2 ∈ forty ∧ node 1 ∈ forty ∧
    daySum (node 0) = -2 ∧ daySum (node 2) = -2 ∧ daySum (node 0 + node 2) = -4 ∧
    daySum (node 1) = -3 := by
  have hd : (fun (k : ℤ) (v : Vec8) => decide (daySum v = k)) =
      fun (k : ℤ) (v : Vec8) => decide (f08 v = k) := by
    funext k v; rw [daySum_eq_f08]
  have hmem : ∀ v : Vec8, v ∈ forty ↔ v ∈ rl ∧ (v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0) := by
    intro v; rw [forty_eq, List.mem_filter]; simp
  have hr : node 0 ∈ rl ∧ node 2 ∈ rl ∧ node 0 + node 2 ∈ rl ∧ node 1 ∈ rl := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [forty_eq]; decide +kernel
  · show ([-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6].map fun k : ℤ =>
        (forty.filter ((fun (k : ℤ) (v : Vec8) => decide (daySum v = k)) k)).length) = _
    rw [hd, forty_eq]; decide +kernel
  · exact (hmem _).2 ⟨hr.1, by simp [node]⟩
  · exact (hmem _).2 ⟨hr.2.1, by simp [node]⟩
  · exact (hmem _).2 ⟨hr.2.2.1, by simp [node]⟩
  · exact (hmem _).2 ⟨hr.2.2.2, by simp [node]⟩
  · rw [daySum_eq_f08]; simp [f08, node]
  · rw [daySum_eq_f08]; simp [f08, node]
  · rw [daySum_eq_f08]; simp [f08, node]
  · rw [daySum_eq_f08]; simp [f08, node]

/-! ## 4. Colour is a clock of three -/

/-- The colour cycle `c = s_{alpha_1} s_{alpha_3}` (older labels). -/
def colourTurn (a : Vec8) : Vec8 := mir (node 0) (mir (node 2) a)

/-- `⟨a, alpha_1⟩` and `⟨a, alpha_3⟩` on the coordinates. -/
def p1Of (a : Vec8) : ℤ := 2 * a 0 - a 2
def p3Of (a : Vec8) : ℤ := 2 * a 2 - a 0 - a 3

theorem p1Of_eq (a : Vec8) : pair a (node 0) = p1Of a := (pair_node a).1
theorem p3Of_eq (a : Vec8) : pair a (node 2) = p3Of a := (pair_node a).2.2.1

theorem colourTurn_apply (a : Vec8) :
    colourTurn a = ![a 0 - (p1Of a + p3Of a), a 1, a 2 - p3Of a, a 3, a 4, a 5, a 6, a 7] := by
  ext i
  fin_cases i <;> simp [colourTurn, mir, pairD, node, p1Of, p3Of] <;> ring

theorem colourTurn_cube (a : Vec8) : colourTurn (colourTurn (colourTurn a)) = a := by
  ext i
  fin_cases i <;> simp [colourTurn_apply, p1Of, p3Of] <;> ring

/-- The frame of `c a` and of `c² a`, for every integer vector `a`: the frame of `a` moved along
time only. -/
theorem colour_turn_frame (a : Vec8) :
    frame4 (colourTurn a) = shifted a (2 * (p1Of a + 2 * p3Of a)) ∧
    frame4 (colourTurn (colourTurn a)) = shifted a (2 * (2 * p1Of a + p3Of a)) ∧
    ownTime (frame4 (colourTurn a)) = ownTime (frame4 a) + 8 * (p1Of a + 2 * p3Of a) ∧
    ownTime (frame4 (colourTurn (colourTurn a))) = ownTime (frame4 a) + 8 * (2 * p1Of a + p3Of a) ∧
    spatial (frame4 (colourTurn a)) = spatial (frame4 a) ∧
    spatial (frame4 (colourTurn (colourTurn a))) = spatial (frame4 a) := by
  have h1 : frame4 (colourTurn a) = shifted a (2 * (p1Of a + 2 * p3Of a)) := by
    rw [frame4_eq]; ext i
    fin_cases i <;> simp [shifted, colourTurn_apply, f08, f18, f28, f38, p1Of, p3Of] <;> ring
  have h2 : frame4 (colourTurn (colourTurn a)) = shifted a (2 * (2 * p1Of a + p3Of a)) := by
    rw [frame4_eq]; ext i
    fin_cases i <;> simp [shifted, colourTurn_apply, f08, f18, f28, f38, p1Of, p3Of] <;> ring
  have hs : ∀ d, spatial (shifted a d) = spatial (shifted a 0) := by
    intro d; funext i
    simp only [spatial, ownTime_shifted]
    fin_cases i <;> simp [shifted] <;> ring
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · rw [h1, frame4_eq, ownTime_shifted, ownTime_shifted]; ring
  · rw [h2, frame4_eq, ownTime_shifted, ownTime_shifted]; ring
  · rw [h1, frame4_eq, hs]
  · rw [h2, frame4_eq, hs]

/-- `a` is a combination of `alpha_1` and `alpha_3` alone. -/
def inColourPlane (a : Vec8) : Prop :=
  a 1 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0

instance (a : Vec8) : Decidable (inColourPlane a) := by unfold inColourPlane; infer_instance

private def sixCases (p1 p3 : ℤ) : Prop :=
  (p1 = 1 ∧ p3 = 0) ∨ (p1 = 0 ∧ p3 = 1) ∨ (p1 = -1 ∧ p3 = 0) ∨ (p1 = 0 ∧ p3 = -1) ∨
  (p1 = 1 ∧ p3 = -1) ∨ (p1 = -1 ∧ p3 = 1)

private instance (p1 p3 : ℤ) : Decidable (sixCases p1 p3) := by unfold sixCases; infer_instance

private lemma roots_six_cases :
    ∀ v ∈ rl, (p1Of v = 0 ∧ p3Of v = 0) ∨ inColourPlane v ∨ sixCases (p1Of v) (p3Of v) := by
  have h : (rl.all fun v =>
      decide ((p1Of v = 0 ∧ p3Of v = 0) ∨ inColourPlane v ∨ sixCases (p1Of v) (p3Of v))) = true := by
    decide +kernel
  intro v hv
  exact of_decide_eq_true (List.all_eq_true.mp h v hv)

theorem coloured_roots_count :
    (rl.filter fun v => decide (¬ (pair v (node 0) = 0 ∧ pair v (node 2) = 0) ∧
      ¬ inColourPlane v)).length = 162 ∧
    (rl.filter fun v => decide (inColourPlane v)).length = 6 := by
  have hf : (fun v : Vec8 => decide (¬ (pair v (node 0) = 0 ∧ pair v (node 2) = 0) ∧
      ¬ inColourPlane v)) =
      fun v : Vec8 => decide (¬ (p1Of v = 0 ∧ p3Of v = 0) ∧ ¬ inColourPlane v) := by
    funext v; rw [p1Of_eq, p3Of_eq]
  rw [hf]
  refine ⟨by decide +kernel, by decide +kernel⟩

theorem colour_is_a_clock_of_three (a : Vec8) (ha : a ∈ rl)
    (hc : ¬ (pair a (node 0) = 0 ∧ pair a (node 2) = 0)) (hp : ¬ inColourPlane a) :
    let T0 := ownTime (frame4 a)
    let T1 := ownTime (frame4 (colourTurn a))
    let T2 := ownTime (frame4 (colourTurn (colourTurn a)))
    (a ≠ colourTurn a ∧ colourTurn a ≠ colourTurn (colourTurn a) ∧
      a ≠ colourTurn (colourTurn a)) ∧
    colourTurn (colourTurn (colourTurn a)) = a ∧
    (spatial (frame4 (colourTurn a)) = spatial (frame4 a) ∧
      spatial (frame4 (colourTurn (colourTurn a))) = spatial (frame4 a)) ∧
    ((T1 - T0 = 8 ∧ T2 - T0 = 16) ∨ (T1 - T0 = 16 ∧ T2 - T0 = 8) ∨
      (T1 - T0 = -8 ∧ T2 - T0 = -16) ∨ (T1 - T0 = -16 ∧ T2 - T0 = -8) ∨
      (T1 - T0 = -8 ∧ T2 - T0 = 8) ∨ (T1 - T0 = 8 ∧ T2 - T0 = -8)) ∧
    (T0 % 8 = T1 % 8 ∧ T1 % 8 = T2 % 8) ∧
    (T0 % 24 ≠ T1 % 24 ∧ T1 % 24 ≠ T2 % 24 ∧ T0 % 24 ≠ T2 % 24) := by
  intro T0 T1 T2
  obtain ⟨-, -, e1, e2, s1, s2⟩ := colour_turn_frame a
  rw [p1Of_eq, p3Of_eq] at hc
  have h6 : sixCases (p1Of a) (p3Of a) := by
    rcases roots_six_cases a ha with h | h | h
    · exact absurd h hc
    · exact absurd h hp
    · exact h
  have e1' : T1 = T0 + 8 * (p1Of a + 2 * p3Of a) := e1
  have e2' : T2 = T0 + 8 * (2 * p1Of a + p3Of a) := e2
  have hd : (T1 - T0 = 8 ∧ T2 - T0 = 16) ∨ (T1 - T0 = 16 ∧ T2 - T0 = 8) ∨
      (T1 - T0 = -8 ∧ T2 - T0 = -16) ∨ (T1 - T0 = -16 ∧ T2 - T0 = -8) ∨
      (T1 - T0 = -8 ∧ T2 - T0 = 8) ∨ (T1 - T0 = 8 ∧ T2 - T0 = -8) := by
    unfold sixCases at h6
    rcases h6 with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ <;>
      rw [h1, h3] at e1' e2' <;> omega
  have hm : T0 % 24 ≠ T1 % 24 ∧ T1 % 24 ≠ T2 % 24 ∧ T0 % 24 ≠ T2 % 24 := by omega
  refine ⟨⟨?_, ?_, ?_⟩, colourTurn_cube a, ⟨s1, s2⟩, hd, by omega, hm⟩
  · intro h; exact hm.1 (congrArg (fun x => ownTime (frame4 x) % 24) h)
  · intro h; exact hm.2.1 (congrArg (fun x => ownTime (frame4 x) % 24) h)
  · intro h; exact hm.2.2 (congrArg (fun x => ownTime (frame4 x) % 24) h)

/-- The exclusion in `colour_is_a_clock_of_three` is needed: on `alpha_1` the cycle gives
`alpha_1, alpha_3, -(alpha_1 + alpha_3)`-type own times `-8, -8, 16`. -/
theorem the_colour_roots_are_not_a_clock :
    ownTime (frame4 (node 0)) = -8 ∧ ownTime (frame4 (colourTurn (node 0))) = -8 ∧
    ownTime (frame4 (colourTurn (colourTurn (node 0)))) = 16 := by
  obtain ⟨-, -, e1, e2, -, -⟩ := colour_turn_frame (node 0)
  have h0 : ownTime (frame4 (node 0)) = -8 := by
    rw [(own_time_is_a_charge _).2.1]; simp [node]
  have hp1 : p1Of (node 0) = 2 := by simp [p1Of, node]
  have hp3 : p3Of (node 0) = -1 := by simp [p3Of, node]
  rw [hp1, hp3, h0] at e1 e2
  exact ⟨h0, by rw [e1]; norm_num, by rw [e2]; norm_num⟩

/-! ## 5. One colour is space-like -/

/-- `m²` of the frame of `v` with each day sum raised by `d`, written out. -/
def msqOf (v : Vec8) (d : ℤ) : ℤ :=
  (f08 v + d + (f18 v + d) + (f28 v + d) + (f38 v + d)) *
      (f08 v + d + (f18 v + d) + (f28 v + d) + (f38 v + d)) -
    ((f08 v + d) * (f08 v + d) + (f18 v + d) * (f18 v + d) + (f28 v + d) * (f28 v + d) +
      (f38 v + d) * (f38 v + d))

theorem massSq_shifted (v : Vec8) (d : ℤ) : massSq (shifted v d) = msqOf v d := by
  simp [massSq, Physics.Matter.ABodyGivesOffAFrame.pair, shifted, msqOf, Fin.sum_univ_four]

private def oneSpaceLike (v : Vec8) : Prop :=
  ([tOf v + 4 * 0, tOf v + 4 * (2 * (p1Of v + 2 * p3Of v)),
      tOf v + 4 * (2 * (2 * p1Of v + p3Of v))].filter
        fun t => decide (t = 2 ∨ t = -2)).length = 1 ∧
  ([msqOf v 0, msqOf v (2 * (p1Of v + 2 * p3Of v)),
      msqOf v (2 * (2 * p1Of v + p3Of v))].filter fun m => decide (m < 0)).length = 1

private instance (v : Vec8) : Decidable (oneSpaceLike v) := by unfold oneSpaceLike; infer_instance

private lemma quark_roots_check :
    ∀ v ∈ rl, isOddN6 v = true → ¬ (p1Of v = 0 ∧ p3Of v = 0) → oneSpaceLike v := by
  have h : (rl.all fun v =>
      decide (isOddN6 v = true → ¬ (p1Of v = 0 ∧ p3Of v = 0) → oneSpaceLike v)) = true := by
    decide +kernel
  intro v hv
  exact of_decide_eq_true (List.all_eq_true.mp h v hv)

theorem quark_roots_count :
    (rl.filter fun v => isOddN6 v &&
      decide (¬ (pair v (node 0) = 0 ∧ pair v (node 2) = 0))).length = 96 := by
  have hf : (fun v : Vec8 => isOddN6 v &&
      decide (¬ (pair v (node 0) = 0 ∧ pair v (node 2) = 0))) =
      fun v : Vec8 => isOddN6 v && decide (¬ (p1Of v = 0 ∧ p3Of v = 0)) := by
    funext v; rw [p1Of_eq, p3Of_eq]
  rw [hf]
  decide +kernel

theorem one_colour_is_space_like (a : Vec8) (ha : a ∈ rl) (hl : isOddN6 a = true)
    (hc : ¬ (pair a (node 0) = 0 ∧ pair a (node 2) = 0)) :
    ([ownTime (frame4 a), ownTime (frame4 (colourTurn a)),
        ownTime (frame4 (colourTurn (colourTurn a)))].filter
          fun t => decide (t = 2 ∨ t = -2)).length = 1 ∧
    ([massSq (frame4 a), massSq (frame4 (colourTurn a)),
        massSq (frame4 (colourTurn (colourTurn a)))].filter
          fun m => decide (m < 0)).length = 1 := by
  obtain ⟨h1, h2, -, -, -, -⟩ := colour_turn_frame a
  rw [p1Of_eq, p3Of_eq] at hc
  have h := quark_roots_check a ha hl hc
  unfold oneSpaceLike at h
  rw [h1, h2, frame4_eq, ownTime_shifted, ownTime_shifted, ownTime_shifted,
    massSq_shifted, massSq_shifted, massSq_shifted]
  exact h

end Physics.Matter.TheFrameUnderTheCharges

#print axioms Physics.Matter.TheFrameUnderTheCharges.turn_of_four_fixes_the_generations_group
#print axioms Physics.Matter.TheFrameUnderTheCharges.charge_moves_the_frame_along_time
#print axioms Physics.Matter.TheFrameUnderTheCharges.charge_changes_only_the_own_time
#print axioms Physics.Matter.TheFrameUnderTheCharges.the_forty
#print axioms Physics.Matter.TheFrameUnderTheCharges.colour_is_a_clock_of_three
#print axioms Physics.Matter.TheFrameUnderTheCharges.one_colour_is_space_like
#print axioms Physics.Matter.TheFrameUnderTheCharges.own_time_is_a_charge
