# Run 2768: is the bit a half of the One?

The owner (16 Dec): "this whole project used to be called the one ... Every chronon has alpha plus omega equals 1. And this
feels like you now telling me that some mysterious Q and Q bar ... has 2. ... Where are we wrong?" And, mid-run: "we
have a definition for bit, and it's not one of the ground units ... Maybe we're wrong to include temperature in our base
set, and we should include bit. And then the 2 disappears."

Package: `src/python/physics/modem/stack/bit_readings.py` (new); a `reading` switch (an argument, no Setting) on
`modem.screen.places.Places` and on `modem.stack.size_two.line_excess/link_path/link_excess`; `math.cube.over_bits` and
`determinant(..., base='bits')`. Tests: `tests/modem/stack/test_bit_readings.py` (level 1, in run_all). Record CRY-NEW-556.

## Searched first

`registry.py find`: "half norm bit", "own time square root velocity bit", "sqrt3/2 link body", "half cube side",
"size two", "faster than light", "own time", "light-like tick", "bit velocity"; `seen.py` "half the bit", "own time sqrt".
Built on, not redone: CRY-1557 (whole reading, tau = sqrt(1 - g^2), alpha the share of own time), CRY-1558, CRY-1587
(sum g^2 = Q + 3s), CRY-1651 (Lean, tau^2 = -3), CRY-NEW-555 (run 2767), CRY-656 (two cones; (T/2, x) orthonormal;
link body beta = sqrt3/2), CRY-794/CRY-065 (light at half a cube side). Nothing on the half-norm reading was found.

## Tested, targets first (seen red: the stub raised; then green or expected failure)

1. Per tick, tau^2 + v^2 = 1 with tau real, all 240 x 30:
   - whole v = g: EXPECTED FAILURE, 60 ticks with tau^2 = -3.
   - halves v = h = g/2: GREEN. tau^2 = 1 (3780), 3/4 (3360), 0 (60). Not chosen: w^t alpha = h theta + x_perp,
     h = <x, theta>/<theta, theta>, and <x_perp, x_perp>/2 = 1 - h^2 computed from the vectors (Pythagoras in E8).
     The reflection moves x by g theta = 2 h theta: g is the mirror image's distance, h the distance to the mirror.
     Mean h^2 = 1/8 = 1/rank, mean tau^2 = 7/8.
2. Law tests fed by the bit, under halves:
   - one link a step per tick, lone chronon (run 2767 red): GREEN, max 1/2 on the 180, 1 on the 60.
   - one link a step over every window k >= 1, links and line (run 2767 red for k = 2, 3): GREEN.
   - places: halves from `at` = half of whole from `2 at`, same merges and endings tick by tick: GREEN (linearity).
     Who meets whom is unchanged; the halves reading is a change of scale of the links, i.e. of initial separations.
   - E, Q, alpha, omega, N = alpha/omega, 1/T = ln(alpha/omega): reading-free (v = 0 iff g = 0): GREEN. The gravity laws
     (Schwarzschild clock and ruler, perihelion, light bending; observer.spacetime.gravity, M put in) read no velocity
     of the bit: untouched.
   - day drift linear: sum h = f/2 = <alpha, b>/2: GREEN (sign reading breaks it on the 60).
   - alpha = share of own time (CRY-1557): EXPECTED FAILURE under halves, sum tau = E + (sqrt3/2)(Q - s).
   - the whole action a day with hbar the One (modem.translation.action): EXPECTED FAILURE, sum h^2 = S/4
     (3/2, 3, 7/2, 15/4, 19/4, 5, 15/2); whole again with the quantum 1/4: a change of unit.
   - frame / day sums / intervals: degree 1 and 2 in g, scale by 1/2 and 1/4, every sign kept (not a separate test).
3. Structure met:
   - h = T/2 of the screen step g e_j exactly: CRY-656's frame (T/2, x) in which the links are orthonormal.
     tau^2 = |x|^2 = 3/4 on the 3360 ticks of size one; on the size-two tick E8 gives (tau^2, h^2) = (0, 1), the
     screen (|x|^2, (T/2)^2) = (3, 1); on an empty tick (1, 0) vs (0, 0). Two splits of the One agree on size one only.
   - a halves tick of size one: (v^2, tau^2) = (1/4, 3/4); CRY-656's link body (beta^2, tau^2) = (3/4, 1/4): swapped.
     |v| = 1/2 is the walk's light speed in cube sides a step, but under halves it is not light (tau != 0). Numbers
     met, no mechanism tested.
   - every screen step g n_j is null for every g; zigzags n_a - n_b are space-like (<u, u> = 2) for the 180 too: the
     space-like windows of run 2767 are not the 60's alone.
4. The one on both levels: EXPECTED FAILURE for any reading v = phi(g) of the bit alone with (i) tau real per tick,
   (ii) sum tau = E, (iii) linear drift. By hand: (ii) forces phi(+-1) = +-1 and |phi(+-2)| = 1, then the 60's drift is
   f -+ 1. Table: whole (F, F, T), halves (T, F, T), sign (T, T, F). Read in halves the One holds per tick and in
   squares a day: sum h^2 + sum tau^2 = 30, sum h^2 = (Q + 3s)/4; the counted alpha + omega = 1 holds in every reading.
5. The owner's bit as a base unit:
   - the cube: Theta = M L^2 T^-2 S^-1 is unimodular; k_B -> (0, 0, 0, 1); det(c, hbar, G, k_B) = 2 -> -2. The 2 is
     det of c, hbar, G over (M, L, T) = -2, with no temperature in it. GREEN as computed; the 2 does not go.
   - a unit of the bit with every bit at most one bit: GREEN with the half-norm unit (h in {0, +-1/2, +-1}).
   - a unit with every carrying tick exactly one bit: EXPECTED FAILURE: a unit scales all bits alike, the 2 : 1 is E8's.
   - the imaginary own time read whole: tau = i sqrt3 is a space-like step (v^2 = 4 > 1): sideways, not backwards; the
     three-tick window on the links has T = 0, <u, u> = 6 (halves 3/2): GREEN as a fact.
   CPT guard: every reading odd in g; a place read in halves runs back exactly.

## Predictions

Predicted before: halves green per tick (held, and found to be forced: Pythagoras); share of own time red under halves
(held); places equivalent up to doubled separations (held); counts reading-free (held); the cube's 2 survives the base
change (held: unimodular). Not predicted: the swap with CRY-656's link body, and that ordinary zigzags are space-like.

## Results: what this says to the owner's question

The one is the half-norm of a root, <alpha, alpha>/2 = 1. The bit g = <x, theta> is measured in the reflection's
integer, which is twice the part along the reader; in the unit of the One it is h = g/2 and every tick of every root
keeps h^2 + tau^2 = 1. Nothing is wrong with alpha + omega = 1 (counts) and nothing is wrong with the 2: the 2 is the
size of one root, <theta, theta>. What is wrong is reading g, not g/2, as a velocity in units of the fastest. The cost
of the halves: alpha is the share of empty ticks, no longer also the share of own time.

## Slips, limits

- A first draft of the places test had a malformed assertion (caught before running).
- Standard order of the nine reflections; default link order; lone chronons and a fixed set of eight places.
- The halves reading is not adopted and not a Setting; if adopted it is an ansatz (reaches: one link a step per tick;
  to_find: what fixes the unit <theta, theta>/2).
- Record id CRY-NEW-556 taken from the brief; renumber at the train if it collides.
