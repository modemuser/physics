# run2361: does the tower of seesaws give a nucleon a two-state spin, and do like pairs then pull?

## Searched first
registry: 'nucleon spin', 'spin doublet root', 'spin singlet triplet', 'exchange like pair', 'isospin nucleon': nothing
for nucleons; spin on the map is the walk's (two chi at E12, BOT-102 to BOT-112). Run 2358 (CRY-NEW-142): the carriers
between nucleon roots are 120 ring movers and the W root's 20 links. Run 2360 (CRY-NEW-144): the seesaw tower
p + e_L = 0, n + nu = 0, e_L + nu = e_R on all 30 links. Scratch table2.py of 8 Dec: like pairs pull X = 3 + 6 (a . b).

## Asked (exact)
A seesaw is a root s with its SU(2) (E_s, E_-s, H_s); it pairs roots r with r . s = -1 into doublets (r, r + s).
S1. Isospin: does one root pair all 10 protons with all 10 neutrons? (the W)
S2. Spin: is there a root s orthogonal to that W (so it commutes with it) for which every one of the 20 nucleon roots
    has r . s = +1 or -1 and r + s (or r - s) is a nucleon of the same kind? Then each nucleon has two states.
    If no single root, the best s: how many nucleons it pairs.
S3. For every like pair, the gain at the neighbour distance (forms A, B); for doublet partners of the best s apart.
S4. The exchange of two doublet partners on neighbouring holons, |r, r+s> <-> |r+s, r> by E_-s on one and E_s on the
    other: its sign eps(-s, r+s) eps(s, r), the same for all doublets or not.

## Predictions
P1. S1 yes: the single W root.
P2. S2 no: no single charge-blind root pairs all 20; a mover pairs 3 + 3 protons and 3 + 3 neutrons at most.
P3. Every like pair pushes in the day balance, doublet partners included.
P4. The exchange sign is the same for all doublets.

## Results (out.txt, out_rule.txt; exact; seconds)
P1 HELD: the W root pairs all 10 protons with all 10 neutrons: isospin is one seesaw.
P2 HELD: no root orthogonal to that W gives every nucleon two states within its kind; the best (ring movers) pair 6 of
the 10 possible doublets, 8 of the 20 nucleons have r . s = 0 and are left out.
P3 HELD: every like pair pushes. Form A, neighbour gain in units u = 3.0759 (= 12 x 0.2563): like pairs -u/2 (disjoint
slots), -3u/2 (sharing a place; the doublet partners of the best mover are these, the strongest push); unlike pairs
2u (root product -1, the link), u (0), 0 (same slot). Form B: like -0.31 to -1.41, unlike up to 1.255.
P4 HELD: the exchange sign eps(-s, r+s) eps(s, r) is -1 for all 6 doublets of the mover and all 10 of the W.
The force in one line, exact on all 190 nucleon pairs (a reading of exact integers):
    V . V' = 6 (a . b) - 3/2 + 18 t3 t3',    t3 = +1/2 for a proton, -1/2 for a neutron,
so the bits' pull between nucleons is a direct term in the root product and an isospin term; there is no spin term.

## Reading
- The seesaws give isospin, exactly and whole (one W, ten doublets). They do not give spin: no charge-blind seesaw
  reaches every nucleon. Spin on the map is the walk's (two chi at E12), above the roots; it has never met a nucleon.
- The nucleon force of the day balance has the shape textbook physics writes as V_0 + V_tau tau.tau', with the root
  product as its range part; textbook nucleon forces also carry sigma.sigma' and (sigma.sigma')(tau.tau'), which is
  what makes like pairs nearly bind in the singlet. Ours has no sigma: that is the missing term, named.

## Slip: a rediscovery (found after the run, on a follow-up question)
The search words ('nucleon spin', 'spin doublet root', ...) returned nothing; a direct scan of the records for 'spin'
with chi or chirality found CRY-1949 (run 2183): no sl(2) commuting with the standard model in E8 gives every nucleon
root spin 1/2 (0, 4 or 6 of ten slots). S2 here repeats it (6 doublets of 10). Also on the map: CRY-1950 (spin 1/2 put
in across the modem as root x two-component spinor: nuclear J classes right, 10 of 14 J-parities), CRY-2006 (two
chronons' event of two: the difference channel is the singlet, weight sin^2(Theta/2) = (1 - h1.h2)/2 with h = chi i
conj(chi) the chronon's spin direction; Pauli's 2 per orbital), CRY-2037 (Bell from that singlet), CRY-005 (spin in
E12's A3, orthogonal to E8). The record CRY-NEW-145 now says what is new and what is not.

Ported 13 Dec: the w root, the doublets and the exchange's loop sign now live in physics.matter.seesaws (w, loop_sign; tests in tests/test_seesaws.py). The best spin root (6 of 10) repeats CRY-1949 and is not ported.
