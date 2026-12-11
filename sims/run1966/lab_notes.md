# Run 1966: identifying places by a turn: a mirror of two places, the turn of three, the tick's ring of five

Files: `run.py`, `out.txt`. Exact: integers, Fractions, sympy. Tick's-frame labels, the standard order. Two hands (CRY-1186).
Preamble, sign cocycle and sectors are run 1963's. No record written, nothing committed, no Lean.

## Searched first
`registry.py find` and `seen.py`, four sets of words each: 'Tits lift order four', 'identify places mirror projection generations',
'circulant golden ratio masses', 'monodromy up-type diagonal': no record and no line holds them (0 hits each). By id: CRY-1626 (run 1959:
up-type table antisymmetric at every order, (r, r, 0)), CRY-1627 (run 1962: the ten, one slot), CRY-1629 (run 1963: A, E E^T = S - A A^T,
the classes 5 (p^2 -+ p q - q^2)^2 for the tick's 5 + 5), CRY-1628 (literature: a monodromy identifying two weights), CRY-1156 and CRY-1186
((sqrt3, sqrt3, 0) on the triple), CRY-1182 (the sign in Lean). Not found on file: any lift of a turn to the root vectors (a sign for each
root vector), any projection on an eigen-sector of a turn, the orders 4 / 30 / 60 of such lifts. `ls sims/run1966`: free.
The turn of three in the tick's frame is run 1959's (s_7 s_8 carried over by run 1937's element), not core's s_7 s_8 used directly.

## Predicted (written before the first run that printed any result)
The coordinator's, verbatim:
P1. Any recombination of the places that is a unitary change of basis (any lifted turn, used only to rename states) leaves the spectra unchanged: identification can only matter as a PROJECTION (keeping one eigen-sector of the lifted turn).
P2. The mirror of two places i, j is the reflection in the mover i>j. Its lift to the algebra (the Tits lift n = exp(e) exp(−f) exp(e), built with the project's cocycle) has order 4, not 2, on the tens at i and j: eigenvalues ±i there, no invariant state in that plane; it fixes the neutral doublet root on {i,j} and its opposite (up to a sign: report it). In the eigenbasis the up-type term from the amount on {i,j} is diagonal: it joins the +i state of Q with the −i state of u^c (and the reverse), amplitude the amount.
P3. Keeping one eigen-sector of that mirror (one state for the identified pair plus the three other places = FOUR generations out of five places): up type (a, 0, 0, 0) from the amount a on {i,j} alone, rank one; lepton and down by the sum rule (0, a, a, a): the generation with the heavy up type has a massless down type and lepton. 
P4. Amounts invariant under the lifted tick (one amount a on the five neighbouring pairs of the ring 1,2,3,4,X, one amount b on the five others, with whatever signs or phases the lifted tick forces: find them; say if no nonzero invariant exists, and if the lifted tick has order 30 or 60 on these roots): spectrum up (0, m1, m1, m2, m2) with m_k = 2|a sin(2πk/5) + b sin(4πk/5)|; a alone gives m1/m2 = golden ratio (1.618…), no hierarchy; the massless one is the invariant mode.
P5. Amounts invariant under the lifted turn of three on the pairs {1,2},{2,3},{1,3} (equal a up to forced signs) and c on {4,X}: up type among places 1,2,3: (√3 a, √3 a, 0), the massless one the invariant sector; lepton/down from the sum rule. No splitting of the pair.
P6 (overall). No hierarchy from identification alone. If any of P2–P5 fails in a way that SPLITS a degenerate pair or gives a diagonal term with a different pattern, that is the interesting result: report it first.

Mine, by hand, before any result was printed (the first attempt stopped at set-up on a missing name):
M1. The sign in P2 is +1 exactly: the lift is exp of brackets with e and f, and both annihilate a root vector whose root has product 0 with the mover.
M2. No lift of the mirror that leaves the amount on {i,j} alone can join an eigenstate of Q with the SAME-labelled eigenstate of u^c: on the
    plane of the two tens the lift g has det g = its eigenvalue on the amount = 1, so its eigenvalues are l, 1/l, and the amount (the
    antisymmetric form of the plane) joins l with 1/l. The same sector (i with i) gives the table nought. So P3's (a, 0, 0, 0) needs
    Q's sector i with u^c's sector -i. A lift of order 2 with an invariant state on the plane turns the amount's sign.
M3. The mirror fixes four of the ten amounts ({i,j} and the three pairs among the other places) and has n^2 = -1 on the six that share a
    place. With all four (a; c1, c2, c3, r^2 = sum c^2): kept up (a, r, r, 0), kept down and lepton (r, a, a, sqrt(a^2 + r^2)).
M4. Two mirrors (1~2, 3~4): invariant amounts only a on {1,2}, b on {3,4}; three generations with up (a, b, 0) and down = lepton
    (b, a, sqrt(a^2 + b^2)): no degenerate pair left, the sizes a, b free; the crossing (heavy up, light down) is against the measured shape
    for the third generation.
M5. The tick is not a Coxeter element of E8 (it fixes the day vector), so its lifts are not all conjugate; the tick itself swaps the
    neutral and the charged member and turns colour, so it has no invariant NEUTRAL amount; W^6 moves places only. The ring of five built
    from four mirrors is inside the group of the five places and has order 5 exactly, eigenvalues the five fifth roots of 1 on the tens,
    each twice on the ten amounts, each four times on the 20 movers. P4's P is 5 (a^2 -+ a b - b^2)^2 (run 1963's two classes).
M6. In the tick's modes Q's mode k joins u^c's mode -k for invariant amounts (the table is 'diagonal' if the generation is Q's mode k with
    u^c's mode -k); Q's mode k with u^c's mode k is nought for ANY amounts (antisymmetry), though the product rule would allow it.
M7. All ten pairs behave alike in P3 ({4,X} does not differ): the mirrors are conjugate in the group of the five places.

## Tested
0 set-up: Tits' lift n_beta = exp(ad e) exp(-ad f) exp(ad e) of a reflection as a signed permutation of the 240 root vectors
(n E_g = E_g for <g, beta> = 0; eps(beta, g) E_(g+beta) for -1; -sgm eps(-beta, g) E_(g-beta) for +1; e -> -f, f -> -e), checked to be an
automorphism on all 13440 brackets and the Killing form. Tables as the invariant form B(psi, psi') = K([psi, psi'], H), H = sum phi_r E_r;
the neutral doublet root carries the conjugate of its opposite's amount (the compact form's conjugation), which recovers run 1963.
1 P1. 2 P2 and P3 for each of the ten pairs (eigen-sectors by projectors; up, down, lepton and the 40 x 40 neutral table restricted to
kept sectors). 3 the lifted tick (nine lifts in the standard order; all 512 choices of each lift or its inverse), its rings and signs,
(lifted tick)^6 and the ring of five c5 from four mirrors; the up-type joins in c5's modes (arithmetic modulo z^4 + z^3 + z^2 + z + 1).
4 P4. 5 P5 (run 1959's turn of three = the mirrors 1>2 and 2>3; c3) and keeping one of its sectors. 6 two mirrors 1~2, 3~4.
7 three other choices of the bracket's sign (another order of the simple roots; with rephasings even under a -> -a; with any rephasing).
Run time 35 s.

## Results (out.txt). All computed exactly unless marked by hand; nothing in Lean.
STRUCTURE
- P1 HELD. A lifted turn used as a change of basis leaves the mass^2 polynomials of up, down and lepton unchanged (mirror, turn of
  three, ring of five), and the table in the turned basis is the table of the amounts turned back.
- P2 HELD; the sign is +1 (M1). For each of the ten pairs: the lift of the mirror has order 4 on the 240 root vectors; n^2 = -1 on the
  tens at i and j (Q, u^c, e^c: n Q_i = -Q_j, n Q_j = +Q_i; eigenvalues i, -i; no invariant state), n = 1 on the three other tens; the
  neutral doublet root on {i,j} and its opposite are fixed with sign +1. Of the ten amounts the mirror fixes four ({i,j} and the three
  pairs of the other places) and has n^2 = -1 on the six that share a place with {i,j} (M3). In the eigenbasis the amount a on {i,j}
  joins Q's sector i with u^c's sector -i and Q's -i with u^c's i, size |a|, nothing else.
- M2 HELD (computed for the Tits lift; the general statement by hand): Q's sector i with u^c's SAME sector i gives the table nought
  (x^4 = 0). The 'term of a generation with itself' exists only if the generation is Q's sector i together with u^c's sector -i.
- P3 HELD. Keeping Q's (and e^c's) sector i and u^c's sector -i with the three other places (four generations), amount a on {i,j} alone:
  up (a, 0, 0, 0), down = lepton (0, a, a, a). With all four amounts the mirror fixes (a; c1, c2, c3, r^2 = c1^2 + c2^2 + c3^2):
  up (a, r, r, 0); down = lepton (r, a, a, sqrt(a^2 + r^2)); unprojected up (a, a, r, r, 0), down (a, a, r, r, sqrt(a^2 + r^2)).
  The sum rule m_u^2 + m_d^2 = S holds generation by generation after the projection. All ten pairs give identical polynomials and
  neutral counts: {4,X} does not differ (M7).
  Neutral table (a and its conjugate on {i,j}): unprojected rank 24 of 40. Sectors of the mirror on the 40: 15 with 1, 12 with i, 12 with
  -i, 1 with -1. Kept sectors 1 and i (27 states): rank 12, 15 without mass; of the 7 kept neutral doublet members (the root itself, the
  three on the other pairs, three on {I,k}) 4 are without mass: the root and the three on the pairs of the other places. Sector 1 alone
  (15 states): no entry at all.
- The lifted tick. The nine lifts in the standard order give the tick on the roots; its order on the 240 root vectors is 30, and
  (lift)^30 = +1 on every root vector. Taking each of the nine lifts or its inverse (the sign of that root vector): 256 lifted ticks of
  order 30 and 256 of order 60; the two classes differ by the half turn about the day vector, exp(i pi 6Y) (sign -1 on Q and the
  doublets). So 30 or 60 is not a property of the tick: a lift of the tick is fixed only up to a turn about the day vector (M5: the tick
  fixes that vector; by hand: up to conjugation that turn is the only freedom). Rings of the standard lift (length L, sign product e,
  eigenvalues the L-th roots of e): Q 30 (+), u^c 15 (+), d^c 15 (-) twice, e^c 5 (-), doublets 10 (+) twice, movers 5 (+) four times,
  X 6 (+) twice, gluons 3 (+) twice, W 2 (+).
  The tick itself carries a neutral doublet root to the charged member on the next pair (ring of ten: neutral on five pairs, charged on
  five): an amount invariant under the tick itself is not neutral. (lifted tick)^6 keeps charge and colour and moves each place one on;
  it is the same turn of the roots as c5 = the four mirrors 4>X, 3>4, 2>3, 1>2 and differs from it by signs. Both have order 5; sign
  product +1 on every ring of five (for the order-60 lifts: -1 on Q and the doublets, and then no invariant amount without the half turn).
  Eigenvalues of c5: the five fifth roots of 1 on the five tens of one kind and colour; each fifth root twice on the ten neutral doublet
  roots (two rings: neighbouring pairs, the others); each four times on the 20 movers.
- Selection rule in c5's modes (Q mode k, u^c mode l, amount mode m): 40 nonzero joins, all with k + l + m = 0 mod 5; the rule would
  allow 50: the 10 missing are exactly k = l (through the amount's mode -2k): no join of Q's mode k with u^c's mode k for ANY amounts
  (M6; the table is antisymmetric in any basis the two tens share).
- P4 HELD. Invariant amounts exist (a on the five neighbouring pairs, b on the five others, signs forced by the lift: for c5
  a, a, a, a, -a on 12, 23, 34, 1X, 4X and b, -b, b, b, -b on 13, 14, 24, 2X, 3X as field components). Up mass^2: x (x^2 - S x + P)^2,
  S = 5 a^2 + 5 b^2, P = 5 (a^2 -+ a b - b^2)^2; down = lepton (x - S)(x^2 - S x + P)^2. m_k = 2 |a sin(2 pi k/5) + s b sin(4 pi k/5)|,
  k = 1, 2, each twice, and 0. The sign s of b depends on the lift and on the bracket's sign (run 1963's two classes are one). In the
  modes the table is nonzero only at (k, -k): (1,4), (2,3), (3,2), (4,1), sizes m_1, m_2, m_2, m_1; mode 0, the invariant state, joins
  nothing. a alone: m_1/m_2 = (1 + sqrt5)/2. A large ratio only at a tuned b/a near (-1 +- sqrt5)/2 (P = 0).
- P5 HELD. Run 1959's turn of three in the tick's frame is exactly the two mirrors 1>2 and 2>3 (order 3 as a lift, sign product +1 on
  all rings). Invariant amounts: a on the triangle (a, a, -a on 12, 23, 13), c on {4,X}, and also d on the three {k,4}, e on the three
  {k,X}. a and c: up (sqrt3 a, sqrt3 a, c, c, 0), down = lepton (sqrt3 a, sqrt3 a, c, c, sqrt(3a^2 + c^2)). With d, e:
  up (sqrt3 a, sqrt3 a, t, t, 0), t^2 = c^2 + 3d^2 + 3e^2. No splitting of the pair by invariant amounts.
  Keeping one sector (five places -> three generations: Q's sector w with u^c's sector w*, and places 4, X): up (sqrt3 a, c, c),
  down = lepton (c, sqrt3 a, sqrt3 a). Keeping the invariant state instead: up (0, c, c), down (sqrt(3a^2 + c^2), sqrt3 a, sqrt3 a).
- Two mirrors (1~2 and 3~4, X left). The lifts commute. Amounts fixed by both: only those on {1,2} and {3,4} (M4). Kept: Q, e^c in
  sectors (i,1), (1,i), (1,1) = generations I, II, X; u^c in (-i,1), (1,-i), (1,1). Tables (sizes):
      up        I    II   X          down = lepton   five-bar on {I,X}  {II,X}  {1,2}  {3,4}
      I         a    0    0          I                     b              0       0      0
      II        0    b    0          II                    0              a       0      0
      X         0    0    0          X                     0              0       b      a
  up (a, b, 0); down = lepton (b, a, sqrt(a^2 + b^2)): three different masses in each kind, no degenerate pair; m_u^2 + m_d^2 = a^2 + b^2
  in each generation. With all ten amounts (not required invariant) the 3 x 3 up table has I-II = (k13 + i k14 + i k23 + k24)/2,
  I-X = (k1X + i k2X)/sqrt2, II-X = (k3X + i k4X)/sqrt2, X-X = 0: the off-diagonal joins need amounts the mirrors do not fix.
  Neutral table (amounts on {1,2}, {3,4} and conjugates; unprojected rank 32): kept sectors (1,1), (i,1), (1,i), (i,i): 18 states,
  rank 12, 6 without mass; of 5 kept neutral doublet members 2 are without mass (the two that carry the amounts).
- Hostile check: three other choices of the bracket's sign give identical facts (orders, sectors, the fixed sign +1, all P2, P3, P5,
  two-mirror polynomials, neutral counts, the mode joins, the 256 + 256 split), once the two conventions are taken out (the sign of b in
  P4; each lift or its inverse in the tick). The first comparison flagged exactly those two.

READING
- Identification matters only as a projection (P1). With a mirror the published way out (CRY-1628) is reproduced inside the algebra: the
  amount on {i,j} becomes a rank-one term of one generation with itself, provided that generation is read as Q's sector i with u^c's
  sector -i (the amount joins a state with its conjugate partner, never with the same-labelled one).
- Five places -> four generations (one mirror): up (a, r, r, 0), down = lepton (r, a, a, sqrt(a^2 + r^2)).
  Five places -> three generations (two mirrors): up (a, b, 0), down = lepton (b, a, sqrt(a^2 + b^2)).
  Five places -> three generations (the turn of three, one sector): up (sqrt3 a, c, c), down = lepton (c, sqrt3 a, sqrt3 a).
- Shapes against the measured masses (a GUIDE; nothing fitted): the two-mirror reading has no degenerate pair, which is new, but the
  sizes a, b are free amounts, and the sum rule crosses the kinds: the generation heaviest in the up type is lightest in the down type
  and lepton, the generation heaviest in down and lepton has no up-type mass, and down = lepton exactly. Measured: the third generation
  is heaviest in all three kinds. The shape does not match.
- GUIDE (sizes only): the ring-of-five amounts (a = 1) seen through the two mirrors give up (1.84, 0.82, 0.66), down (1.80, 1.37, 0.63):
  no hierarchy.
- P6 HELD as worded: no ratio is forced by identification alone. What identification does do: it takes away one of each degenerate pair
  (the pairs are a state and its conjugate partner under the turn), and gives the diagonal term in the sense above.

## Failed predictions
None of P1 to P6 and M1 to M7 failed. To be said plainly against P4's wording: 'the lifted tick' has no single order (30 or 60 by the
signs of the nine root vectors), the tick itself has no invariant neutral amount (it swaps the doublet's members), so P4 was done with
(lifted tick)^6 and with c5; and the sign of b in m_k is a convention. P3's (a, 0, 0, 0) needs the sectors chosen as i for Q and -i for
u^c; with one and the same sector for both kinds the up-type table is nought.

## Slips
The predictions were typed into this file after a first attempt had stopped at set-up on a missing name (PRIMES), before any result was
printed. Further stops: the modes of the amounts indexed over the wrong ring; a symbol table keyed by roots and read by pairs; a quote in
a string. c5 was first built in the order that turns the places backwards (now 4>X first: place t to t + 1, as W^6). core's
`turn_of_three` says 's_7 first' but the matrix S[7] S[8] applies s_8 first; the lift is now built in the matrix's order (the first
order printed 'False' for the comparison with the roots). The first hostile comparison stored the sign of b and the tick's order as
facts; they are conventions (see above), and the 512 lifts were added because of it.

## Limits
Amounts are symbols: no size is derived; which sector is kept is chosen by hand (Q and e^c: i; u^c and the five-bars: -i), and keeping
different sectors for Q and u^c of one ten is not an operation of the unbroken group: what would do the projection in the machine is not
shown. The general statement M2 (any lift) and 'the lift of the tick is fixed up to a turn about the day vector' are by hand; computed
are the Tits lifts and the 512 sign choices. Matter roots only; the eight directions that are not roots are not states; tree level.
The neutral 'kept sector' (1 and i) is one choice. Measured masses are used only as a guide to shape, from memory. The published papers
(CRY-1628) are still unread: 'their mechanism' rests on the search summary. Not in Lean.

## New relative to
- CRY-1626 (no term of a generation with itself from amounts on roots; (r, r, 0)): here the term exists after a projection on an
  eigen-sector of a lifted mirror, between Q's sector i and u^c's sector -i; without projection nothing changes (P1).
- CRY-1629 (A, E E^T = S - A A^T, spectra (s1, s1, s2, s2, 0)): here the degenerate pairs are a state and its partner under a turn; the
  projection keeps one of each; the sum rule survives generation by generation; the classes 5 (p^2 -+ p q - q^2)^2 of its 8 (c) are the
  amounts invariant under the ring of five, with m_k = 2 |a sin(2 pi k/5) -+ b sin(4 pi k/5)|.
- CRY-1628 (the lead: a monodromy identifying two weights; the tick and the turn of three as candidates): probed. The mirror does it
  (rank one); the turn of three and the ring of five do not split a pair by invariant amounts; the tick itself is not a turn of the
  places alone (W^6 is).
- CRY-1156, CRY-1186 ((sqrt3, sqrt3, 0) on the triple): recovered as the amounts invariant under the turn of three, the massless one
  being its invariant state; new: the turn of three of run 1959 is the two mirrors 1>2, 2>3, and one of its sectors with 4, X gives
  (sqrt3 a, c, c).
- New objects on file: the lift of a turn to the root vectors (signs), its orders (mirror 4; turn of three 3; ring of five 5; tick 30
  or 60), and the selection rule in the ring's modes with the ten missing same-label joins.
