# Run 2411: the ladder in the game loop, antimatter first (13 Dec 2026)

**Searched first.** Records: CRY-1821 (open: annihilation of a resting pair without a hidden root), CRY-1824, CRY-1832
(the plate's 'light' meeting: a and -a turn into two lights, the sum kept, the step undone by a second meeting);
CRY-NEW-198, 199, 203 (runs 2409, 2410: on the holon net a chronon drifts by its hypercharge, 30 P_1 a a day; the
18 Q Q Q proton triples move as one, the 72 mixed ones part and no meeting holds them). Nothing on antiprotons, and
nothing on the proton and the positron sharing a root.

**What the seesaw says, exact (checked before any prediction, all 100 slot pairs):**
- proton(k) is labelled Lbar (charge +1, Y = 1/2): the positron's root. electron(k) = -proton(k) is L. All 90
  antiproton triples (66 Qbar d^c u^c, 18 Qbar Qbar Qbar, 6 X u^c u^c) sum to the electron's root.
  So as one root, proton = positron and antiproton = electron; only the inside (three quark chronons or one) tells
  them apart.
- Sums of two seesaw roots: p + e is a neutral ring root (hydrogen, Y = 0) when the slots share one index and nought
  on the same slot; p + n on disjoint slots is e^c (the deuteron, Y = 1); p + p and n + n are never roots (no diproton,
  no dineutron); n + e and p + nu on one slot give the W (beta decay's vertex); D + e is Lbar (deuterium);
  D + p, D + n, D + D are never roots (helium-3, triton, helium-4 are more than one root); H + H is a ring root in
  1080 of 3600 placements (H2), nought in 180.

**Consequence for the ladder.** Built from composite roots, the proton would be the positron and hydrogen on one slot
would annihilate. So the ladder is built from the fundamental chronons (quarks and leptons, one root each), and
composites are clusters of chronons. Annihilation is only between a chronon and its exact opposite.

**Rungs and predictions (written before any of them is run):**
1. e+ e-: one chronon a and -a, placed to meet on one holon. P1: they annihilate into the light pair (the plate's rule);
   before, each reads body over four frames.
2. p and e: the uud triple and an L chronon. P2: no chronon of the triple is the electron's opposite, so they never
   annihilate, on any of the 90 triples (hydrogen is stable).
3. p and pbar: a triple and an antitriple chosen independently from the 90 each. P3: they annihilate exactly when the
   triples are opposite, 90 of 8100 pairs; otherwise quark-antiquark pairs are left over (mesons) - count how many
   chronons survive; nature leaves about five pions (from memory, a guide).
4. The proton alone over many years. P4: the Q Q Q triples hold, the mixed part (as in run 2409); no chronon turns
   into a lepton (no proton decay: measured lifetime above 1e34 years, from memory, a guide).
5. Hydrogen, deuterium, helium-4 as clusters, built by adding only what nature adds (no naked quark next to an atom):
   P5: hydrogen's electron drifts against its proton (Y -1/2 against +1/2) and parts unless a meeting binds them;
   this is the expected first failure on the ladder.
Each rung reads what the screen shows (body, light, space, nothing) at every window.

## Added before running: the direction of the loop (asked in the session after the predictions above)

**Searched.** CRY-626 (Lean: the tick returns every root in 30; E9's step never returns on 212 of 240), CRY-058 (Lean:
under any shift a root and its opposite move opposite ways along the stack; the hunch of 28 Nov that the arrow, the
hand and antimatter are connected), CRY-357 (open: the baryon asymmetry), the book's section 'What is conserved and what
never returns' (the arrow is a presupposition, the growing count, not a consequence).
**Checked first (exact):** W^30 = 1 and W^-1 = W^29 on E8. W^15 is NOT -1 (two roots go to their opposite, 126 are
fixed): antimatter is not the particle half a day on. A guess of mine, wrong, not used.

**Rung 0 and predictions.**
0a. Every engine of the loop (Roots, Plate, the holon net) runs backward exactly: forward T ticks then back T gives the
    start. P0a: yes for all three (the net: x -> x - k alpha, alpha -> W^-1 alpha). The loop's direction is then only in
    t += 1 and in the readers, whose records are only appended to.
0b. Feynman-Stueckelberg on the holon net: a chronon run backward drifts exactly as its opposite run forward.
    P0b: yes, exactly, under 'every' (the day's drift is 30 P_1 a, and -a has -30 P_1 a); under 'bit' and 'signed'
    not exactly the same path, the same drift.
0c. Running the loop backward with the readers still reading: the engine returns, the record keeps growing.
    P0c: the record cannot tell a backward run from a forward run of the time-reversed start.

## Checked in the session (exact, stack.frame at the last commit): own time T on the stack, by object
proton T < 0 on all ten slots (-18 to -4); electron T > 0 on all ten (+4 to +18, exactly the negatives); neutron
T <= 0, neutrino T >= 0; hydrogen (p + e, one shared index) T from -8 to +8, symmetric about nought; deuteron T < 0
(-24, -18, -16). By kind of root (-, 0, +): L (0, 1, 19), e (0, 0, 5), d (0, 4, 26), u (15, 0, 0), Q (20, 5, 5);
their conjugates the reverse. So on the stack the electron runs opposite to the proton, and they meet in every atom.
The reading 'antimatter is matter going backward, and the two never meet' (asked in the session; a published relative
from memory, a guide: the CPT-symmetric universe of Boyle, Finn and Turok, 2018) is exact as f(-a) = -f(a) (CRY-058),
but 'never meet' fails at the level of roots: the proton's backward partner is the electron's root. What separates
the proton from the positron, and the antiproton from the electron, is the inside (three quark chronons or one).
New rung, prediction before running: P6. on the net and on the stack, a proton triple and an antiproton triple part
and do not meet again when started apart; e+ and e- do the same; what differs is only whether a meeting annihilates.

## Results (run.py, out.txt; engine machine.world.World; tests tests/machine/test_world.py, tests/laws/test_edge_cases.py)

**Rung 0, the arrow (exact, all 240 roots).**
- 0a CONFIRMED for the World: a year forward and back returns every chronon. W^-1 is the tick's reflections in the
  reverse order (each reflection its own inverse). Plate and holon net not re-tested here (the plate's unstep exists).
- 0b CONFIRMED: a day of -a forward moves exactly as a day of a backward.
- 0c, sharper than predicted: a chronon a run backward walks exactly the holons that -W^-1 a_T walks forward when the
  tick's reflections act in the reverse order, on all 240 for a year. Time reversal = charge conjugation x the reversed
  hand: CPT as an identity of the tick (CRY-NEW-204). That the reversed order is spatial parity is a reading.
**Rung 1 CONFIRMED.** Placed to meet at tick 7, all 240 pairs annihilate at their first meeting (212 at tick 7, 20 at
  tick 2, 8 at tick 1). The positron's root is the proton root (Lbar, +1).
**Rung 2 CONFIRMED.** No quark of the 90 proton triples is opposite to any of the ten electrons (0 of 900): hydrogen
  never annihilates.
**Rung 3, partly.** p and pbar on one holon: 90 of 8100 annihilate whole (the exact opposites, as predicted), 1710 lose
  one pair, 6300 none, never two pairs. Left over q qbar' pairs that sum to one root: 2 to 4 of the 9 pairs. Nature's
  about five pions need pair creation, which the world does not have: not compared.
**Rung 4 CONFIRMED, stronger:** the tick keeps the name of every one of the 240 roots, so no quark ever becomes a
  lepton: no proton decay in the world. (The tick frame's labels are invariant under the tick.)
**Rung 5, the predicted failure.** With hydrogen's electron on a slot sharing one index (p + e a ring root): the Q Q Q
  proton holds (spread 0); the electron drifts off at a steady speed, separation^2 = 69120 y^2 after y years;
  deuterium the same at twice the speed; the mixed proton parts as in run 2409. The screen reads nucleus, electron and
  atom as space at the year's ticks. A binding is missing: the next run.
**Rung 6 CONFIRMED.** A proton and its exact antiproton two edges apart: one pair meets in 77 of 1800 placements over
  four years, never more; a chronon and its opposite: 176 of 14400. Antimatter started apart drifts away by its opposite
  hypercharge and meets only head on.
**Slips.** Rung 5 first put the electron on the proton's own slot, where electron(k) = -proton(k) and the atom sums to
  nought (the screen showed 'nothing'); corrected before any number was used. The first CPT script had a muddled
  placement; rewritten before running.
**Limits.** Crossing on every tick only; one meeting (annihilation); light from an annihilation is not followed; no
  pair creation; no binding.
