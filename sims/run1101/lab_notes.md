# Run 1101: a winding that travels: does it drag a body's path? (2026-11-20; probing)



Build: the lattice step along a line of L = 32 cells (run 1080's code), light (no mass flip), dwell 0.25.
Each cell's direction has size 0.5 and winds about z once per N = 32 steps; from cell to cell along x its
phase is shifted, q full windings over the L cells (q = 0: the same everywhere; q = +-1, +-2: travelling
along +-x at L/(q N) cells per step). Waves along x with momentum 0 and +-p0.

By hand: all a winding does comes from the phase a spin gathers per turn, opposite for the two spin
states. Dragging of orbits is blind to spin.

## Predictions
D0. q = 0 reproduces run 1100: +-m at rest, pairs sqrt(c'^2 p^2 + m^2) along x.
D1. q != 0: the energies for +p0 and -p0 differ (a wave going with the winding sees it wind more slowly).
D2. That difference has opposite sign for the two spin states (to leading order): no dragging alike for
    both. A part alike for both, if any, is smaller by a factor of about m / (c p0).
D3. Reversing q reverses the difference.

## Results
First pass (travel1101.py) VOID for q != 0: my rule for picking the long-wave states returned the same
state several times. Second pass (travel2_1101.py) lists every state that is mostly a long wave: eight
(four, twice over for the lattice's two copies).
D0. Held: q = 0 gives +-1.003 m at rest and +-3.14 m at c'p = 3m (sqrt(10) = 3.16).
D1. Held: for q = 2, 4 the energies at +p0 and -p0 differ (3.194 against 3.211 m; 3.165 against 3.271 m).
D2. FAILED. The difference is the SAME for both spin states (spread within a branch 1e-16) and the same
    for the upper and the lower branch: E -> E - w p. That is the form of a flow, not of a turning of the
    spin.
D3. Held: reversing q reverses w, exactly.
Odd q: no long-wave states at rest (q = 1): a spin turned once round comes back with the opposite sign, so
the wave must carry half a winding of momentum. Not followed.
Scaling (scale1101.py), w in cells per step:
   size 0.50: q = 6: -1.143e-2, -1.141e-2 at p = 0.037, 0.074;  q = 8: -2.32e-2, -2.35e-2
   size 0.25: q = 6: -3.01e-3,  -3.03e-3;                        q = 8: -6.23e-3, -6.32e-3
   so for q = 6, 8: linear in p (1%), w goes as the size squared (ratios 3.8, 3.7), and doubles from q = 6
   to 8. For q = 2, 4 w is NOT the same at the two momenta (it even changes sign): not a clean flow there.
   The rest energy rises with q (1.35e-2, 1.53e-2, 1.77e-2, 2.43e-2 for q = 2, 4, 6, 8 at size 0.5).

## What it means
A winding that travels acts on a wave's path: a term -w p, alike for both spin states and both branches,
reversing with the direction of travel, of first order in the size squared. For the tighter windings it
is a clean flow. My by-hand argument (everything opposite for the two spin states) was wrong.
Not understood: the law for w in the pitch; the mess at q = 2, 4; the odd windings. No comparison yet
with what a turning body's flow must be (part 7).
