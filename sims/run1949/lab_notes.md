# Run 1949: the join from a kind's frame to the walk: what are the walk's mass angle and charge strength for a kind?

new: (1) the meeting sequence M_t = <W^t a, b> between a left root and its right partner, by kind and by place, in the tick's-frame labels: one
sequence per kind for e, d, u whatever the places; the joining ticks (M = -1: the sum is a root, a colourless doublet) e 18, u 8, d 6 a day; no opposite
meeting (M = +1) on any tick where the pair is neutral; (2) ten named identifications of the walk's mass angle with a counted number, each scored;
(3) the couplings as shares side by side. NEW relative to CRY-1562 (meetings of any two roots: the sum rule and the shares with the carriers), CRY-1519
(pooled counts of a left-right pair; old labels: no same-generation pair joined by a root), CRY-1114 (which places a mass term joins), CRY-1557 (omega = v^2 + r),
CRY-1569 (first atom: m and g added by hand), CRY-959 (an electron of E8 on the walk's wires with a background amount put in).
reproduced: g_t = <W^t a, theta>; the classes of counts and r by kind (CRY-1557, run 1931's reversals); sum_t M_t = f f' on every pair (CRY-1562);
meeting shares 2/3 (quark, gluon root) and 1 (doublet, W root); the walk's shell cos w = cos m cos phi to 9e-16 (CRY-623); sin^2 theta_W = 3/8 (CRY-010);
T = 4F + 6 and <v, v> = -(3/4) T^2 + 5 (CRY-1515); three space-like steps a day (CRY-1564).

## Searched first
`registry.py find mass angle walk from chi` (663 loose hits) and `seen.py "mass angle" kind`; then every record of the new map with 'mass' and a particle
word in its title (85). The routes to the masses already on file, so that nothing here repeats one unknowingly:

| # | route | records | outcome |
|---|---|---|---|
| 1 | Koide's form, phase 2/9, amplitude sqrt2 (leptons) | CRY-664, 708, 731, 843, 954, 1517 | fits leptons to 3e-5; the count behind it is open |
| 2 | family ladder from the distance to the seam of the joined chain | CRY-578, 581 | dead as stated |
| 3 | mass angle = momentum in the eight E8 directions (walk on 1920 light roots) | CRY-576 | a law, no ladder |
| 4 | meeting along Higgs-shaped roots (hypothesis H), E8's bracket as mass matrix | CRY-644, 911, 959, 960, 1155, 1186, 1187 | skew tables: masses in equal pairs, never three different |
| 5 | Koide's circulant against E8's coupling | CRY-648 | (0, m, m), Q = 1/2 |
| 6 | islands E9, E13, E21, E38; volume along E38's day; Toda masses | CRY-681, 687, 688, 698, 563 | no family step |
| 7 | family phase per tick / per third; speed reading; yearly swing | CRY-703, 717, 723, 909, 1571 | swing excluded as stated |
| 8 | tick's-frame mass matrices 5 x 10 (ring reading), skew 5 x 5 array h | CRY-996, 999, 1007, 1114 | two masses per kind, s0^2 = s1^2 + s2^2 |
| 9 | amplification further up the tower (powers of a turn's stretch) | CRY-998, 1169, 1170 | a lead |
| 10 | ring seen sideways; rational readings of a ring of three | CRY-1112 | not found |
| 11 | rest mass as a linear reading of the eight charges | CRY-1140 | must be mu |Q| |
| 12 | non-linear readings of a root (sqrt m linear) | CRY-1141 | forced relations fail |
| 13 | rung = least number of Higgs roots joining a particle's two roots | CRY-1168, 1227 | whole numbers, handful of shapes |
| 14 | active mass by marking, by generation | CRY-1220, 1221, 1244, 1390 | same M for all kinds |
| 15 | pairing of wires inside the closed set C1 as a Dirac mass | CRY-1245 | 0 of 384 |
| 16 | latitude / half angle of the 23 rings of the tick | CRY-1293, 1343 | orders nothing |
| 17 | whole-number triples n1 < n2 < n3 <= 30 for ln of lepton ratios | CRY-1378 | none within 3 sigma |
| 18 | the remainder read as a height through the hinge | CRY-1469 | fails |
| 19 | pooled counts of a left with its right partner (2/9 for e of generation 1) | CRY-1514, 1519 | 2 of 16 cells; no same-generation pair joined by a root (old labels) |
| 20 | any count stepping equally or 2 : 1 across generations; frame's T ladder | CRY-1555, 1517 | leptons 5.6 per cent at best, quarks fail |
| 21 | quark mixing from amounts on Higgs-shaped roots | CRY-842, 845, 846, 849 (withdrawn), 861, 917 | closed at this level |
| 22 | old map: Feynman's checkerboard, flip chance put in by hand | MAT-091 | by hand |

Relevant and not about masses: CRY-088/623 (the walk's mass term: W = (cos m - sin m K) U, cos w = cos m cos phi), CRY-1205 (fall), CRY-1569 (first atom:
m = pi/4, g = pi/(tan m a_B) added by hand), CRY-1557 (omega = v^2 + r), CRY-1562 (meetings), CRY-1559 (charge in ticks), CRY-1566 (one dot in thirty).
What is NOT on file: a single-root 'turning back' number set equal to sin m; the meeting sequence M_t between a left and its right partner by kind and
place in the tick's frame; the couplings as shares side by side. Route 19 pooled counts (unsigned, added); here the two partners' MEETINGS are used.

## Tested
What the walk needs per body (read off `src/python/physics/walk.py`): one angle m (W = (cos m - sin m K) U; K swaps the left-hand and right-hand ticks V_L, V_R; sin m is the
amplitude per step to change hand), a phase per step q A (charge times potential), and the two hands' content (which 8 + 8 wires). Against it, per root of E8
in the tick's-frame labels: omega, v = f/30, r, alpha, reversals; per old-label root: the frame's T and <v, v> and the own time along the parallel path.

Candidates, NAMED BEFORE ANY COMPARISON (each is an identification tried, a guide to where to look, not a result):
- (a) sin^2 m = r (ripple energy, with r = mean g^2 - v^2)
- (b) sin^2 m = reversals per day / 30;  (b') sin^2 m = reversals / Q (per event)
- (c) cos m = |f|/Q = |v|/omega (straightness: net over gross). The brief writes |v|/sqrt(omega) and says the right-handed electron then has cos m = 1; that is
  true of |f|/Q, not of |v|/sqrt(omega) = 1/sqrt5. Both are carried: (c) = |v|/omega, (c2) = |v|/sqrt(omega).
- (d) tan m = sqrt(r)/|v|. By hand: where omega = v^2 + r this IS (c2). So (d) = (c2) on the 180 roots without a dot of size two.
- (e1) m proportional to sqrt(-<v, v>) = sqrt(3 T^2/4 - 5) of the body's frame (ratios only); (e2) sin m = (own time along the parallel path)/120.
- (f1) sin^2 m = share of ticks on which the left and the right partner meet (M_t != 0); (f2) sin m = |sum_t M_t|/30 = |f f'|/30; (f3) sin^2 m = mean_t M_t^2
  (capped at 1). 'A mass is how often left meets right.'
A left-right pair: left root a, right root b with electric charges adding to zero and colour weights adding to zero (the joiner then has the Higgs's charges).

## Predicted (before running)
P1. (d) = (c2) exactly on 180 roots; they differ only on the 60 quark doublets.
P2. Every single-root candidate (a) to (d) gives the left and the right partner of each kind DIFFERENT angles (L against e^c, Q against u^c and d^c): none is a mass.
P3. (a): the W heaviest (m = pi/2), gluons next (sin^2 m = 2/3): fails on the gluons. (b): W, gluons, singlets at the top, e^c massless: fails the same way.
    (c): e^c massless, everything with f = 0 at m = pi/2 (W, gluons, singlets alike): fails on gluons and on the right-handed neutrino being the heaviest.
P4. sum_t M_t = f f' for every left-right pair whatever the places (CRY-1562): so (f2) is 36 |Y_L Y_R|/30: nu 0, d 1/15, u 2/15, e 3/5. Order nu < d < u < e:
    the neutrino massless (good), the electron heaviest (wrong). No dependence on place at all.
P5. The unsigned share (f1) and mean M^2 (f3) depend on the kind pair and on the RELATIVE places of the two partners (two or three values per kind), never on
    the absolute place: the tick moves the five places alike, so no generation gets a number of its own. (Guess; could be one value per kind.)
P6. In the tick's frame a + b is a root (M_0 = -1) only for some relative places: for e and d when the ten's place is outside the five-bar's pair; for u when
    the two tens sit on different places. The joiner is colourless with T_3 = +-1/2, Y = -+1/2.
P7. No tick ever turns a left partner into its right partner (W^t a = +-b never: different classes of counts). So the walk's swap K has no image as a tick.
P8. Couplings: the meeting shares 2/3 (quark, gluons) and 1 (doublet, W) are the share of carrier roots not orthogonal to the state (4 of 6, 2 of 2): which
    carriers act, not how strongly. With roots as the unit of length: strong : weak : electric = 1 : 1 : 3/8, and 3/8 = 18/(18 + 30).
P9. No candidate passes all three sanity points (one mass for left and right; gluons and neutrinos light, W heavy; e < u, d ... < t). Guide comparison: all
    candidates give ratios of order one between kinds against measured ratios up to 3.4e5.
P10. Any candidate with m of order one for the electron puts one link at the electron's Compton wavelength: dead as an absolute angle whatever the ordering.

## Results (run.py -> out.txt, results.json; extra.py -> out_extra.txt, results_extra.json; exact on the counted side; not Lean)

**1. What the walk needs.** W = (cos m - sin m K) U, U = diag(V_L, V_R), K^2 = -1, K has only off-diagonal blocks: per step the weight sin^2 m changes
hand (checked: 0.151647 at m = 0.4); at m = pi/2 and k = 0 the body turns back every step. Free per body: ONE angle m; a charge (a phase q A per step, a
whole number per gauge direction); which 8 + 8 wires are the two hands. cos w = cos m cos phi.

**2. The counted side by kind** (tick's-frame labels; angles in units of pi/2):

| kind | (E, Q) | abs f | omega | abs v | r | alpha | reversals | (a) | (b) | (b') | (c) | (c2) = (d) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| W | (0, 30) | 0 | 1 | 0 | 1 | 0 | 30 | 1 | 1 | 1 | 1 | 1 |
| gluon | (10, 20) | 0 | 2/3 | 0 | 2/3 | 1/3 | 20 | 0.608 | 0.608 | 1 | 1 | 1 |
| singlet (nu^c) | (18, 12) | 0 | 2/5 | 0 | 2/5 | 3/5 | 12 | 0.436 | 0.436 | 1 | 1 | 1 |
| X | (15, 15) | 5 | 1/2 | 1/6 | 17/36 | 1/2 | 10 | 0.482 | 0.392 | 0.608 | 0.784 | 0.849 |
| L | (15, 15) | 3 | 1/2 | 1/10 | 49/100 | 1/2 | 12 | 0.494 | 0.436 | 0.705 | 0.872 | 0.910 |
| Q | (14, 16) | 1 | 8/15 | 1/30 | 569/900 | 7/15 | 16 | 0.585 | 0.521 | 1 | 0.960 | 0.971 (d: 0.973) |
| d^c | (16, 14) | 2 | 7/15 | 1/15 | 104/225 | 8/15 | 12 | 0.476 | 0.436 | 0.753 | 0.909 | 0.938 |
| u^c | (18, 12) | 4 | 2/5 | 2/15 | 86/225 | 3/5 | 8 | 0.424 | 0.346 | 0.608 | 0.784 | 0.865 |
| e^c | (24, 6) | 6 | 1/5 | 1/5 | 4/25 | 4/5 | 0 | 0.262 | 0 | 0 | 0 | 0.705 |

The body (old labels): T and <v, v> are the same for the four generations of a kind (the frame is turned, CRY-1512); by kind: e T = 18, e^c -14, nu 6,
nu^c -10, quarks three values by colour (-6, 2, 10 and the like). Own time along the parallel path (of 120): 23.16 (e), 30.09 (e^c), 33.32 (nu, nu^c), 33.3
to 43.5 (quarks). (e1) and (e2) therefore give left and right different numbers and all generations the same one.

**3. Left meets right.** In the tick's frame the tick moves every place of the ring of five on by one, flips weak isospin every tick (a left root is the
electron on even ticks, the neutrino on odd ones) and turns colour by a third. For a left root a and a right root b with charges and colour adding to zero:

| kind | pairs | f f' | M_t over a day (-1, 0, +1) | share of meeting ticks | depends on places? | on the neutral ticks (-1, 0, +1) |
|---|---|---|---|---|---|---|
| e (L with e^c) | 50 | -18 | 18, 12, 0 | 3/5 | no | 9, 6, 0 of 15 |
| d (Q with d^c) | 150 | +2 | 6, 16, 8 | 7/15 | no | 3, 2, 0 of 5 |
| u (Q with u^c) | 75 | -4 | 8, 18, 4 | 2/5 | no | 4, 1, 0 of 5 |
| nu (L with a singlet) | 200 | 0 | 6, 18, 6 or 12, 6, 12 | 2/5 or 4/5 | yes: two values, by relative place | 3, 9, 3 or 6, 3, 6 of 15 |

- The meeting sequence of a charged kind is ONE sequence, the same for every choice of places: no generation and no pairing of generations has a number of
  its own. Only which tick is the first joining one (M_0) depends on the places: M_0 = -1 exactly when the ten's place is outside the five-bar's pair (e, d)
  or the two tens sit on different places (u): P6 confirmed.
- The electron's pair never meets with the opposite sign: its 18 meetings are all joinings, so unsigned = signed = 3/5.
- Whenever M_t = -1 the sum is a root of kind L (colourless, a doublet, hypercharge 1/2 in size): the Higgs's charges. This is the tick's-frame counterpart of
  CRY-1519 (4) and CRY-1114.
- No power of the tick carries a left root onto plus or minus its right partner (P7): the walk's swap K has no image as a tick; its image is the joining root.
- Candidates on the pair: (f1) = (f3) (all meetings have size one): u 2/5 < d 7/15 < e 3/5 < nu 4/5 (or nu 2/5); (f2) sin m = abs(f f')/30 = (6/5) abs(Y_L Y_R):
  nu 0 < d 1/15 < u 2/15 < e 3/5.
- Found after the first results, NOT named in advance, so a lead only: (h) the share of joining ticks among the neutral ticks: nu 1/5 or 2/5 with as many
  opposite (net 0), e 3/5, d 3/5, u 4/5. Order nu < e = d < u. e = d is the unified theories' relation between the down-type and the charged-lepton masses at
  the top (the b and the tau): here it is the statement that both pairs are a ten with a five-bar.

**3b. Guide comparison** (cached Particle Data Group values; guides): e 0.511, mu 105.66, tau 1776.9; u 2.16, d 4.70, s 92.9, c 1272.9, b 4186, t 172604 MeV.
By kind (geometric means) nu << e 45.8 < d 122 < u 780; in generation 1 e < u < d. Largest ratio t/e = 3.4e5.

| candidate | one mass for left and right? | massless | heaviest | order of kinds | verdict |
|---|---|---|---|---|---|
| (a) sin^2 m = r | no (L 0.494, e^c 0.262) | none | W, then gluons | e_R < u_R < nu_R < d_R < L < Q < gluon < W | dead: gluons heavy; a number of each chirality |
| (b) reversals/30 | no | e^c | W, then gluons | as (a) with e_R = 0 | dead, same reasons |
| (b') reversals/Q | no | e^c | W, gluons, singlets, Q at pi/2 | | dead: gluons and nu^c at the top |
| (c) cos m = abs f/Q | no | e^c | everything with f = 0 | | dead: gluons, nu^c at pi/2 with the W |
| (c2) = (d) | no | none | everything with f = 0 | | dead, same |
| (e1), (e2) body's frame | no (e 18, e^c -14) | none | e | the same for all generations | dead as a mass; a ladder in T was already scored (CRY-1517, CRY-1555) |
| (f1) = (f3) meeting share | yes | none | nu (4/5) or e | u < d < e < nu | dead: neutrino at the top, electron above the quarks |
| (f2) abs(f f')/30 | yes | nu, exactly | e | nu < d < u < e | half alive: neutrino massless because the singlet's day sum is zero; electron above the quarks is wrong at every generation |
| (h) joinings on neutral ticks (post hoc) | yes | nu (net) | u | nu < e = d < u | a lead: the order of kinds is right in generations 2 and 3 at low energy only for u > d; e = d holds only at the top; ratios 3 : 3 : 4 against thousands |

No candidate separates the generations: every number here is the same on all five places (the tick moves them alike; CRY-1567).

**4. Couplings as shares** (exact):

| candidate | strong | weak | electric |
|---|---|---|---|
| G1 share of ticks a state meets a carrier root | 2/3 per gluon root (1 with any of the six) | 1 | no carrier root; share of ticks with charge: e^c, Q, u^c, d^c 1; L 1/2; singlet 0 |
| G1' sum over carriers of mean M^2 | 4 (quark) | 2 (doublet) | none |
| G2 the carrier's own share of dots | 2/3 | 1 | none |
| G3 squared length of the charge direction (a root is 2) | 2 | 2 (T_3: 1/2) | q: 4/3 = 1/2 + 5/6, with 5/6 = 30/36 |
| G4 the dots' energy on the force's ring | ring of three: 2/9 for every coloured root, 2/3 for a gluon | ring of two: 1/4 for every doublet, 1 for the W | steady part: Y^2/25 |
| G5 one dot in thirty at the top (CRY-1566) | 1/30 | 1/30 | 1/80 |

G1 and G1' are which carriers act, not how strongly: 4 of the 6 gluon roots and 2 of the 2 W roots are not orthogonal to the state at every tick; 4 and 2 are
2 h |lambda|^2 (h = 3, 2; |lambda|^2 = 2/3, 1/2). At the top, with roots as the unit: strong : weak : electric = 1 : 1 : 3/8, and
sin^2 theta_W = (1/2)/(1/2 + 30/36) = 18/(18 + 30): the 30 is the squared length of the day vector. The shares 2/3 : 1 are NOT the ratio of the strengths
(which is 1 : 1). Nothing here gives the size of the one coupling. No claim about 1/137.

**5. The first atom with a candidate's numbers** (a consequence of candidates, not a result): the electron's pair has sin m = 3/5 under (f2) and (h) alike, so
tan m = 3/4 (a 3, 4, 5 triangle again). With G5, alpha = 1/80: Bohr radius = pi/(g tan m) = 1/(alpha tan m) = 106.7 links (124.3 with m in place of tan m, the
brief's form); with alpha = 1/30 unsplit: 40.0 links. CRY-1569's own relation is g = pi/(tan m a_B).

**6. The join, unsparing.** Structurally: the walk's two hands are the weak doublet (left) and the singlet (right) of one kind; the walk's swap K is the
joining root, a colourless doublet with the Higgs's charges, which exists on a fixed set of ticks a day for each kind (18, 8, 6); the walk's charge is the
counted charge (the steady part and the rings of the dots); the walk's one angle m is (the amount on the joining root) times (how often it is there). The
counted side gives the second factor and nothing for the first. Alive: only the pair's signed meeting, sin m proportional to f f' (equivalently the joinings
on neutral ticks), and only as ratios between kinds at the top: neutrino 0, down = electron, up larger by 4/3. Dead: every single-root number (a) to (e)
(each gives the two chiralities different angles and makes the gluons as heavy as the W or heavier than matter), the unsigned meeting share (neutrino on
top), and every candidate as an absolute angle: sin m = 3/5 for the electron would make a link 3/4 of the electron's reduced Compton wavelength, 2.9e-13 m,
with the walk's fourth-order departure from Lorentz symmetry at the scale of atoms. And every candidate is blind to the generation, by structure: the tick
moves the five places alike. So the tick's dots do not hold the masses; at most they hold which kinds are joined how often. The one computation that would
settle the join: put E8's roots on the walk's wires as CRY-959 did (left root on the left-hand wires, right partner on the right-hand ones), let the swap act
with one angle mu on exactly the joining ticks of the day in place of a background put in, and read the day's shell: by CRY-732 (Lean: a meeting on p of n
ticks has rest phase (p/n) m) it must come out as cos w = cos m cos phi with m = mu x (signed joinings)/30 for every kind. If it does, the join is one
number mu and the table above; if the shell breaks (as it did by 0.5 to 7 per cent when the tick was put into the line experiments, CRY-1008), there is no
join at the level of a day and the mass belongs to the pair (tick, turn of four), where the generations are told apart.

## Failed predictions
- P5 failed for the charged kinds: the unsigned meeting share does not depend on the relative places at all (one sequence per kind); only the neutrino's
  pair has two values.
- P3 in part: under (b') and (c) the quark doublets also sit at or next to pi/2; I had not expected Q to reverse at every dot (16 of 16).
- Not predicted: the electron's pair meets with one sign only; on neutral ticks no charged pair has an opposite meeting; e = d and u = 4/3 of it there.
- P1, P2, P4, P6, P7, P8, P9, P10 held.

## Slips
- The brief's (c) 'cos m = |v|/sqrt(omega) gives the right-handed electron cos m = 1' is true of |f|/Q; |v|/sqrt(omega) is 1/sqrt5 and equals (d). Both carried.
- The brief's Bohr radius 1/(m g/pi) is the small-angle form; CRY-1569 used tan m. Both given.
- My first table of meetings summed over all thirty ticks although the left root changes charge every tick and colour every third; extra.py splits them.
  The split and candidate (h) came after seeing results: (h) is a lead, not a candidate named in advance.

## Limits
- Standard order of the nine reflections only; tick's-frame labels for the pairs (through the translation of CRY-1567 the same roots carry the older names,
  with place k = generation k; nothing here depends on the place, so the translation was not needed and was not run).
- 'Neutral pair' (charges and colour weights adding to zero) is my definition of a left-right partner in the tick's frame.
- The candidates are identifications tried by hand; nothing ties a share of ticks to the walk's angle yet. The W's and the Higgs's own masses are not addressed
  by a pair candidate. Masses at the top were not computed (no running done here); 'e = d at the top' cites the published unification relation from memory.
- Not Lean. No hostile second read.
