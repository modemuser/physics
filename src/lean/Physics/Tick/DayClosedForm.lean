import Physics.Particles.TwoFives
import Physics.Tick.ChargeAbove
import Mathlib

/-!
# A closed form for the day

**Records:** CRY-246
**Shows:**
- Shown (finite checks by `decide +kernel`, and algebra by `ring`; no `sorry`, no new axiom, no `native_decide`).**
- `join_orth`: the eight join vectors are at right angles in pairs (all 56 ordered pairs of different joins). `join_sq`: their squares are the products of the two marks at the join, 8, 24, 18, 30, 20, 12, 6, 2; `join_sq_sum`: they add to 120.
- Each join is a named direction (identities of vectors, as pairings with every vector or as vector equalities): `join45_hyper` (join 4-5 is minus `hypAVec`'s direction, i.e.
- The readings of the day on the wires, in closed form for every choice of the eight signs: `fvec_Sv`, `rvec_Sv` (the closed forms), `weak_reading` (the two weak wires read 0 and plus or minus 3, one of each, whatever the signs), `colour_reading` (the three colour wires read three consecutive odd numbers, a ladder of.
- Out from the hub (`outE`): `out_day`: the day's vector is `(3, 6, 8, 15, 10, 6, 3, 1)`. `day_parts`: it is minus the charge's direction `cV` plus a colour ladder `Lc` plus the room's ladder `Lr` (vector identity); `parts_orth`: the three at right angles, `parts_sq`: of squares 12, 8, 10.
**Does not show:**
- E8 and its node order (as in `Ground`), and the closing node of the nine-node diagram hung on node 8. The marks `1; 2, 3, 4, 6, 5, 4, 3, 2` (closing node; nodes 1 to 8) are the coefficients of the top root with the closing node's 1 (the top root is checked to be a root, `top_is_root`).
- The nine mirrors, once a turn**, and **the order as eight yes-or-no's**, one for each join of the nine-node diagram (1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8, closing-8): the sign `e i`.
- The names of the wires** (`TwoFives`: colour is the forces' slots 0, 1, 2; weak slots 3, 4; the room's five places; hypercharge and the charge are `ChargeAbove`'s vectors `hypAVec`, `elecAVec`, `weakVec`). They change no number.
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Tick.DayClosedForm

open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.TwoFives (Fw Rw fvec rvec dot)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.ChargeAbove (hypAVec weakVec elecAVec)

/-! ## 1. The eight join vectors -/

/-- The eight join vectors (node coefficients, scale 1), in the order 1-3, 3-4, 4-2, 4-5, 5-6, 6-7,
7-8, closing-8: the marks `(1;) 2, 3, 4, 6, 5, 4, 3, 2` on the first-named node's side of the cut,
read in E8 (the note's vectors, a working note of the archive). -/
def Jv : Fin 8 → V :=
  ![![2, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 4, 0, 0, 0, 0, 0], ![0, -3, 0, 0, 0, 0, 0, 0],
    ![2, 3, 4, 6, 0, 0, 0, 0], ![2, 3, 4, 6, 5, 0, 0, 0], ![2, 3, 4, 6, 5, 4, 0, 0],
    ![2, 3, 4, 6, 5, 4, 3, 0], ![-2, -3, -4, -6, -5, -4, -3, -2]]

/-- The two marks at each join (closing node 1; nodes 1 to 8: 2, 3, 4, 6, 5, 4, 3, 2): joins 1-3, 3-4,
4-2, 4-5, 5-6, 6-7, 7-8, closing-8. -/
def joinMarks : Fin 8 → ℤ × ℤ :=
  ![(2, 4), (4, 6), (6, 3), (6, 5), (5, 4), (4, 3), (3, 2), (1, 2)]

/-- The top root, the marks of nodes 1 to 8. The closing join's vector is minus it. -/
theorem top_is_root : (![2, 3, 4, 6, 5, 4, 3, 2] : V) ∈ rl := by decide +kernel

theorem join_last_is_minus_top : Jv 7 = -(![2, 3, 4, 6, 5, 4, 3, 2] : V) := by decide +kernel

/-- **The eight are at right angles in pairs** (the 28 pairings are nought). -/
theorem join_orth : ∀ i j : Fin 8, i ≠ j → pairD (Jv i) (Jv j) = 0 := by decide +kernel

/-- **Their squares are the products of the two marks at the join.** -/
theorem join_sq : ∀ i : Fin 8, pairD (Jv i) (Jv i) = (joinMarks i).1 * (joinMarks i).2 := by
  decide +kernel

/-- Which add to 120. -/
theorem join_sq_sum : ∑ i : Fin 8, pairD (Jv i) (Jv i) = 120 := by decide +kernel

/-- Twice a day's vector for the eight signs (or any eight whole numbers) `e`. -/
def Sv (e : Fin 8 → ℤ) : V := fun k => ∑ i : Fin 8, e i * Jv i k

/-- **The cross terms vanish.** For any eight whole numbers the square of the sum is the sum of
`e i ^ 2` times the squares of the joins. -/
theorem Sv_sq (e : Fin 8 → ℤ) :
    pairD (Sv e) (Sv e) =
      8 * e 0 ^ 2 + 24 * e 1 ^ 2 + 18 * e 2 ^ 2 + 30 * e 3 ^ 2 + 20 * e 4 ^ 2 + 12 * e 5 ^ 2 +
        6 * e 6 ^ 2 + 2 * e 7 ^ 2 := by
  simp only [pairD, Sv, Jv, Fin.sum_univ_eight]
  simp
  ring

/-- Eight signs. -/
def Signs (e : Fin 8 → ℤ) : Prop := ∀ i, e i = 1 ∨ e i = -1

theorem sq_of_sign {x : ℤ} (h : x = 1 ∨ x = -1) : x ^ 2 = 1 := by rcases h with h | h <;> subst h <;> norm_num

/-- **Every signed half-sum has square 30** (`Sv e` is twice it, square 120): all 256 sign choices
as one algebraic statement. -/
theorem day_sq (e : Fin 8 → ℤ) (h : Signs e) : pairD (Sv e) (Sv e) = 120 := by
  rw [Sv_sq, sq_of_sign (h 0), sq_of_sign (h 1), sq_of_sign (h 2), sq_of_sign (h 3),
    sq_of_sign (h 4), sq_of_sign (h 5), sq_of_sign (h 6), sq_of_sign (h 7)]
  norm_num

/-! ## 2. Each join is a named direction -/

/-- **Join 4-5 is hypercharge's direction** (scale 1): its pairing with every vector is minus
`ChargeAbove`'s `hypAVec` (which is six times hypercharge's own vector, a covector in node
coefficients), that is `pair v hyperY`. -/
theorem join45_hyper (v : V) : pairD (Jv 3) v = -(hypAVec ⬝ᵥ v) := by
  simp [pairD, Jv, Physics.Tick.ChargeAbove.hypAVec, dotProduct, Fin.sum_univ_eight]
  ring

/-- **Join 4-2 is minus three times the weak root** (node 2's root): `weakVec` is the covector of
that root. -/
theorem join42_weak (v : V) : pairD (Jv 2) v = -3 * (weakVec ⬝ᵥ v) := by
  simp [pairD, Jv, Physics.Tick.ChargeAbove.weakVec, dotProduct, Fin.sum_univ_eight]
  ring

/-- Node 2's root as a vector, `weakVec` its covector: `pairD` of it with any vector. -/
theorem weakVec_is_node2 (v : V) : weakVec ⬝ᵥ v = pairD (![0, 1, 0, 0, 0, 0, 0, 0] : V) v := by
  simp [pairD, Physics.Tick.ChargeAbove.weakVec, dotProduct, Fin.sum_univ_eight]
  ring

/-- Join 1-3 is twice node 1's root; join 4-2 is minus three times node 2's root (vectors). -/
theorem join13_node1 : Jv 0 = (2 : ℤ) • (![1, 0, 0, 0, 0, 0, 0, 0] : V) := by decide +kernel
theorem join42_node2 : Jv 2 = (-3 : ℤ) • (![0, 1, 0, 0, 0, 0, 0, 0] : V) := by decide +kernel

/-- The forces' and the room's wires as vectors (times 5, `TwoFives.Fw`, `Rw`). -/
def fw (i : Fin 5) : V := (Fw.getD i 0 : V)
def rw' (i : Fin 5) : V := (Rw.getD i 0 : V)

/-- **The four forces' joins as combinations of the forces' wires** (scaled by 5): colour's two
directions (joins 1-3, 3-4), the weak (4-2) and hypercharge's (4-5). -/
theorem join_wires_forces :
    (5 : ℤ) • Jv 0 = (2 : ℤ) • fw 0 - (2 : ℤ) • fw 1 ∧
    (5 : ℤ) • Jv 1 = (2 : ℤ) • fw 0 + (2 : ℤ) • fw 1 - (4 : ℤ) • fw 2 ∧
    (5 : ℤ) • Jv 2 = (-3 : ℤ) • fw 3 + (3 : ℤ) • fw 4 ∧
    (5 : ℤ) • Jv 3 = (2 : ℤ) • fw 0 + (2 : ℤ) • fw 1 + (2 : ℤ) • fw 2 - (3 : ℤ) • fw 3 - (3 : ℤ) • fw 4 := by
  decide +kernel

/-- Same name as the brief's: the colour part of the above (joins 1-3, 3-4). -/
theorem join_wires_colour :
    (5 : ℤ) • Jv 0 = (2 : ℤ) • fw 0 - (2 : ℤ) • fw 1 ∧
    (5 : ℤ) • Jv 1 = (2 : ℤ) • fw 0 + (2 : ℤ) • fw 1 - (4 : ℤ) • fw 2 :=
  ⟨join_wires_forces.1, join_wires_forces.2.1⟩

/-- **The last four joins are along the room's wires**: each peels one place off the rest. -/
theorem join_wires_room :
    (5 : ℤ) • Jv 4 = (4 : ℤ) • rw' 0 - rw' 1 - rw' 2 - rw' 3 - rw' 4 ∧
    (5 : ℤ) • Jv 5 = (3 : ℤ) • rw' 1 - rw' 2 - rw' 3 - rw' 4 ∧
    (5 : ℤ) • Jv 6 = (2 : ℤ) • rw' 2 - rw' 3 - rw' 4 ∧
    (5 : ℤ) • Jv 7 = rw' 4 - rw' 3 := by
  decide +kernel

/-- The readings of each join on the ten wires (times 5): forces' five, then room's five. -/
theorem join_readings :
    (List.finRange 8).map (fun i => (fvec (Jv i), rvec (Jv i))) =
      [([10, -10, 0, 0, 0], [0, 0, 0, 0, 0]), ([10, 10, -20, 0, 0], [0, 0, 0, 0, 0]),
       ([0, 0, 0, -15, 15], [0, 0, 0, 0, 0]), ([10, 10, 10, -15, -15], [0, 0, 0, 0, 0]),
       ([0, 0, 0, 0, 0], [20, -5, -5, -5, -5]), ([0, 0, 0, 0, 0], [0, 15, -5, -5, -5]),
       ([0, 0, 0, 0, 0], [0, 0, 10, -5, -5]), ([0, 0, 0, 0, 0], [0, 0, 0, -5, 5])] := by
  decide +kernel

/-! ## 3. The readings in closed form, for every choice of the eight signs

Naming of the signs: `e 0` join 1-3, `e 1` join 3-4, `e 2` join 4-2, `e 3` join 4-5, `e 4` join 5-6,
`e 5` join 6-7, `e 6` join 7-8, `e 7` join closing-8. (In the note: e1, e2, e4, e5, g6, g7, g8, g0.) -/

/-- The forces' five readings of twice the day (ten times the day's readings): the closed form. -/
theorem fvec_Sv (e : Fin 8 → ℤ) :
    fvec (Sv e) = [10 * (e 3 + e 1 + e 0), 10 * (e 3 + e 1 - e 0), 10 * (e 3 - 2 * e 1),
      -15 * (e 3 + e 2), -15 * (e 3 - e 2)] := by
  simp only [fvec, Fw, pairD, Sv, Jv, Fin.sum_univ_eight, List.map_cons, List.map_nil]
  simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- The room's five readings of twice the day (ten times the day's readings): the closed form. -/
theorem rvec_Sv (e : Fin 8 → ℤ) :
    rvec (Sv e) = [20 * e 4, 5 * (-e 4 + 3 * e 5), 5 * (-e 4 - e 5 + 2 * e 6),
      5 * (-e 4 - e 5 - e 6 - e 7), 5 * (-e 4 - e 5 - e 6 + e 7)] := by
  simp only [rvec, Rw, pairD, Sv, Jv, Fin.sum_univ_eight, List.map_cons, List.map_nil]
  simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **The weak pair always reads nought and plus or minus three** (ten times: 0 and plus or minus 30,
one of each), for all sign choices. -/
theorem weak_reading (e : Fin 8 → ℤ) (h : Signs e) :
    ((fvec (Sv e)).getD 3 0 = 0 ∧ ((fvec (Sv e)).getD 4 0 = 30 ∨ (fvec (Sv e)).getD 4 0 = -30)) ∨
    (((fvec (Sv e)).getD 3 0 = 30 ∨ (fvec (Sv e)).getD 3 0 = -30) ∧ (fvec (Sv e)).getD 4 0 = 0) := by
  rw [fvec_Sv]
  rcases h 2 with h2 | h2 <;> rcases h 3 with h3 | h3 <;> simp [h2, h3]

/-- **The colour wires read an odd ladder of step two, never nought** (ten times: 30, 10, -10 or
10, -10, -30, in some order). -/
theorem colour_reading (e : Fin 8 → ℤ) (h : Signs e) :
    ((fvec (Sv e)).take 3).Perm [30, 10, -10] ∨ ((fvec (Sv e)).take 3).Perm [10, -10, -30] := by
  rw [fvec_Sv]
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 3 with h3 | h3 <;>
    simp [h0, h1, h3] <;> decide

theorem colour_never_nought (e : Fin 8 → ℤ) (h : Signs e) :
    (fvec (Sv e)).getD 0 0 ≠ 0 ∧ (fvec (Sv e)).getD 1 0 ≠ 0 ∧ (fvec (Sv e)).getD 2 0 ≠ 0 := by
  rw [fvec_Sv]
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 3 with h3 | h3 <;>
    simp [h0, h1, h3]

/-- **The room's five read the ladder 2, 1, 0, -1, -2 as a multiset, with storey 5's place (place 0)
at an end** (ten times: 20, 10, 0, -10, -20), for all 16 choices of the four long-arm signs. -/
theorem room_reading (e : Fin 8 → ℤ) (h : Signs e) :
    (rvec (Sv e)).Perm [20, 10, 0, -10, -20] ∧
      ((rvec (Sv e)).getD 0 0 = 20 ∨ (rvec (Sv e)).getD 0 0 = -20) := by
  rw [rvec_Sv]
  rcases h 4 with h4 | h4 <;> rcases h 5 with h5 | h5 <;> rcases h 6 with h6 | h6 <;>
    rcases h 7 with h7 | h7 <;> simp [h4, h5, h6, h7] <;> decide

/-! ## 4. Out from the hub -/

/-- **Out from the hub** (our rule): at every join the node nearer the hub first. The signs of
joins 1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8, closing-8 (first-named node first is plus; the colour
arm's two joins are named from the hub's side, so they read minus; run 1389). Put in. -/
def outE : Fin 8 → ℤ := ![-1, -1, 1, 1, 1, 1, 1, -1]

theorem outE_signs : Signs outE := by
  intro i; fin_cases i <;> simp [outE]

/-- The day out from the hub, as a vector (node coefficients). -/
def Tvec : V := ![3, 6, 8, 15, 10, 6, 3, 1]

/-- **The day out from the hub is half the signed sum of the join vectors.** -/
theorem out_day : Sv outE = (2 : ℤ) • Tvec := by decide +kernel

/-- Three times the charge's direction (`ChargeAbove`'s charge: `elecAVec ⬝ᵥ v = q3 v`), as a vector in
node coefficients. -/
def cV : V := ![-1, 0, -2, -3, 0, 0, 0, 0]
/-- The colour ladder (-2, 0, 2 on the colour wires, nought elsewhere), as a vector. -/
def Lc : V := ![-2, 0, -2, 0, 0, 0, 0, 0]
/-- The room's ladder (2, 1, 0, -1, -2 on the five places, nought on the forces' wires), as a vector. -/
def Lr : V := ![4, 6, 8, 12, 10, 6, 3, 1]

/-- The two ladders as combinations of the wires (times 5). -/
theorem ladders_are_wires :
    (5 : ℤ) • Lc = (-2 : ℤ) • fw 0 + (2 : ℤ) • fw 2 ∧
    (5 : ℤ) • Lr = (2 : ℤ) • rw' 0 + rw' 1 - rw' 3 - (2 : ℤ) • rw' 4 := by
  decide +kernel

/-- **The charge** is `cV`'s pairing: `pairD cV v` is ChargeAbove's `q3 v` for every vector. -/
theorem charge_pairing (v : V) : pairD cV v = Physics.Particles.Sixteen.q3 v := by
  rw [← Physics.Tick.ChargeAbove.elecAVec_eq]
  simp [pairD, cV, Physics.Tick.ChargeAbove.elecAVec, dotProduct, Fin.sum_univ_eight]
  ring

/-- **The day out from the hub is minus the charge's direction, plus a colour ladder, plus the
room's ladder**: an identity of vectors. -/
theorem day_parts : Tvec = -cV + Lc + Lr := by decide +kernel

/-- The three parts at right angles. -/
theorem parts_orth : pairD cV Lc = 0 ∧ pairD cV Lr = 0 ∧ pairD Lc Lr = 0 := by decide +kernel

/-- Of squares 12, 8, 10 (adding to the day's 30). -/
theorem parts_sq : pairD cV cV = 12 ∧ pairD Lc Lc = 8 ∧ pairD Lr Lr = 10 ∧ pairD Tvec Tvec = 30 := by
  decide +kernel

/-- Five times the colour rung and five times the room rung, from the wires of `TwoFives`. -/
def colourRung5 (v : V) : ℤ := dot [-2, 0, 2, 0, 0] (fvec v)
def roomRung5 (v : V) : ℤ := dot [2, 1, 0, -1, -2] (rvec v)

/-- **For every vector, the pairing with the day's vector is minus three times its charge plus its
colour rung plus its room rung** (all times 5, so that whole numbers stay whole): the day's frames a
day, out from the hub. -/
theorem day_pairing (v : V) :
    5 * pairD Tvec v = -5 * Physics.Particles.Sixteen.q3 v + colourRung5 v + roomRung5 v := by
  rw [← charge_pairing]
  simp [pairD, Tvec, cV, colourRung5, roomRung5, dot, Physics.Particles.TwoFives.fvec,
    Physics.Particles.TwoFives.rvec, Fw, Rw, Fin.sum_univ_eight]
  ring

/-- The rungs are whole for the 240 roots (five times a rung is divisible by five). -/
theorem rungs_integral : ∀ v ∈ rl, colourRung5 v % 5 = 0 ∧ roomRung5 v % 5 = 0 := by
  decide +kernel

/-! ## 5. The roots at rest -/

/-- The pair (two roots). -/
def restA : List V :=
  [![-1, -2, -2, -3, -2, -2, -1, -1], ![1, 2, 2, 3, 2, 2, 1, 1]]

/-- The triangle's six. -/
def restB : List V :=
  [![-2, -2, -3, -4, -3, -2, -2, -1], ![-1, -1, -2, -2, -1, -1, -1, 0],
   ![-1, -1, -1, -2, -2, -1, -1, -1], ![1, 1, 1, 2, 2, 1, 1, 1], ![1, 1, 2, 2, 1, 1, 1, 0],
   ![2, 2, 3, 4, 3, 2, 2, 1]]

/-- The twenty. -/
def restC : List V :=
  [![-1, -2, -3, -4, -4, -3, -2, -1], ![-1, -2, -2, -3, -3, -2, -1, 0],
   ![-1, -1, -2, -3, -3, -3, -2, -1], ![-1, -1, -2, -2, -2, -1, 0, 0],
   ![-1, -1, -1, -2, -2, -2, -1, 0], ![-1, 0, -1, -1, -1, -1, 0, 0],
   ![0, -1, -1, -2, -2, -2, -2, -1], ![0, -1, -1, -1, -1, 0, 0, 0],
   ![0, -1, 0, -1, -1, -1, -1, 0], ![0, 0, -1, -1, -1, -1, -1, -1],
   ![0, 0, 1, 1, 1, 1, 1, 1], ![0, 1, 0, 1, 1, 1, 1, 0], ![0, 1, 1, 1, 1, 0, 0, 0],
   ![0, 1, 1, 2, 2, 2, 2, 1], ![1, 0, 1, 1, 1, 1, 0, 0], ![1, 1, 1, 2, 2, 2, 1, 0],
   ![1, 1, 2, 2, 2, 1, 0, 0], ![1, 1, 2, 3, 3, 3, 2, 1], ![1, 2, 2, 3, 3, 2, 1, 0],
   ![1, 2, 3, 4, 4, 3, 2, 1]]

/-- **Exactly 28 of the 240 roots are at rest under the day.** -/
theorem rest_count : (rl.filter fun v => pairD Tvec v = 0).length = 28 := by decide +kernel

/-- **They are the 2 + 6 + 20 roots of the three lists.** -/
theorem rest_split :
    restA.length = 2 ∧ restB.length = 6 ∧ restC.length = 20 ∧
    (∀ v ∈ rl, pairD Tvec v = 0 ↔ (v ∈ restA ∨ v ∈ restB ∨ v ∈ restC)) ∧
    (∀ v ∈ restA ++ restB ++ restC, v ∈ rl) ∧ (restA ++ restB ++ restC).Nodup := by
  decide +kernel

/-- The mirror in a root `r` (squared length 2), by the diagram's form. -/
def refl (r v : V) : V := v - pairD v r • r

/-- Each of the three is closed under the mirrors in its own roots. -/
theorem rest_closed_A : ∀ r ∈ restA, ∀ w ∈ restA, refl r w ∈ restA := by decide +kernel
theorem rest_closed_B : ∀ r ∈ restB, ∀ w ∈ restB, refl r w ∈ restB := by decide +kernel
theorem rest_closed_C : ∀ r ∈ restC, ∀ w ∈ restC, refl r w ∈ restC := by decide +kernel

/-- The three are at right angles to one another. -/
theorem rest_orth :
    (∀ a ∈ restA, ∀ b ∈ restB, pairD a b = 0) ∧ (∀ a ∈ restA, ∀ c ∈ restC, pairD a c = 0) ∧
    (∀ b ∈ restB, ∀ c ∈ restC, pairD b c = 0) := by
  decide +kernel

end Physics.Tick.DayClosedForm
