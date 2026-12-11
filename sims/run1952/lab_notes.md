# Run 1952: the Higgs blinks: do the dots of a Higgs-type root fall in step with the meetings of the pair it joins?

new: (1) the tick-by-tick product of a Higgs-type root's dots with the meetings of the pair it joins, as a matrix over (generation of the left, generation of the
right) for e, d, u, nu, with NO background amount put in; (2) the pattern of joins by generation in the tick's frame through run 1937's translation: every
off-diagonal entry, no diagonal one, the joiner one of the twelve neutral Higgs-shaped roots; (3) of six named definitions of 'in step' five are blind to the
generation (every entry the same number) and one, the signed sum S2 = sum_t h_t M_t, is not: it sees the places only relative to the place of the reader's root
theta; (4) the cubic sum of a closed triple is 0 for leptons and -2 for quarks whatever the places (by hand, then checked). NEW relative to CRY-1575 (the pair's
meeting sequence alone: blind), CRY-1519 (older labels: no same-generation join; unsigned pooled counts), CRY-1114 and CRY-996 (which places a term joins; bracket
entries times a free background), CRY-1154 (the four rings of ten), CRY-1193 (mixing from the bracket's skew matrices).
reproduced: 40 Higgs-type roots, four on each of the ten pairs of places, four rings of ten (CRY-1114, CRY-1154); 24 'Higgs_10_6' in the older labels on the six pairs
inside {1, 2, 3, 4} (CRY-1567); the rule of joins in places (CRY-1114); no same-generation join (CRY-1519 (4)); the meeting counts e 18, 12, 0; d 6, 16, 8; u 8, 18, 4;
nu 6, 18, 6 or 12, 6, 12 (CRY-1575); the fives' amplitudes (1 + sqrt5)/5 and (sqrt5 - 1)/5, steady part -6Y/30, ring of two = T_3, no ring of three on colourless roots
(CRY-1556, CRY-1561); sum_t M_t = f f' (CRY-1562).

(Everything from 'Searched first' to 'Predicted' was written BEFORE run.py was run; the header above and everything from 'Results' on, after.)

## Searched first
`registry.py find Higgs root matrix generations` (334 records at least half of the words) and `registry.py find mass matrix places ring of five` (714); the 22 routes
tabled in sims/run1949/lab_notes.md; records read in full: CRY-1575, 1519, 1567, 1576, 1573, 1562, 1556, 1561 and the five nearest earlier attempts:

| record | what it computed | the 'amount' on the Higgs-type root | outcome | how this run differs |
|---|---|---|---|---|
| CRY-996 (run 1830) 'ring-reading 5 x 10 matrices' | tick's frame; e and d matrices 5 x 10, u 5 x 5, entries E8's bracket times a background on the ten neutral pair roots | free numbers (random or uniform background), put in | (s0, s1, s1, s2, s2), s0^2 = s1^2 + s2^2; u (0, a, a, b, b) | no background: the entry is a COUNT of ticks read from the dots of the joining root and the pair's meetings |
| CRY-1114 (run 1871) mass graph on the five places | which places a mass term joins (up: ten p, ten q, Higgs on {p, q}; down, lepton: ten p, five-bar {q, r}, Higgs {s, t}); bracket signs | free link strengths | up matrix skew: one massless, equal pairs | the same rule of joins is re-derived as 'which entries exist' and carried through the translation to generations; entries are counts, not brackets (no skew sign) |
| CRY-1155, CRY-1186, CRY-1193 (batch 14, 15) | bracket matrices on the triple {0, 1, 2}; exchange sign; mixing | two free strengths c_tri, c_34 | up (sqrt3, sqrt3, 0), down = lepton = unit; mixing 35 and 45 degrees | the triple here is generations 1, 2, 3 through run 1937's translation (X and 4 the two other places); entries from dots |
| CRY-644 (run 1670) hypothesis H, older labels | crossing graph along (10, 6) roots, cos w = cos(m sigma) cos phi | one scale m put in, graph 0/1 | copy block skew: never three different masses | the graph's 0/1 entry is replaced by a tick count for each join |
| CRY-1154 (batch 14) | day average of a static link set under the tick: pentagon, golden ratio; Higgs-type roots on four rings of ten | static link strengths | (2, phi, phi, 1/phi, 1/phi)/5 | the same four rings of ten; here the rings' own dots are the amount, and the pair's meeting sequence is the other factor |
| CRY-1575 (run 1949) | the meeting sequence M_t of a left with its right partner, one per kind | none (second factor only) | blind to generation | adds the third sequence, the joiner's dots h_t, and asks whether the product sees the places |
| CRY-1519 (run 1928) | pooled counts of left, right and joiner over 90 ticks, older labels | unsigned pooled counts | 8 of 96 triples at (30, 60) | signed, tick by tick, in the tick's frame, per (generation of left, generation of right) |

Not found on file: any tick-by-tick product of a Higgs-type root's dots with the meetings of the pair it joins; a mass matrix whose entries are counts with no background put in.

## Tested
Tick's-frame labels (physics.labels.tick_frame_label), standard order, places 1, 2, 3, 4, X in the tick's order through run 1937's `gN_matrix` (older root = gN a;
generation and older kind read from old_label(gN a)). Dots g_t(a) = <W^t a, theta>; meetings M_t(a, b) = <W^t a, b>.

Conventions, fixed now:
- A left member a (e: kind L with charge -1; nu: L with charge 0; d: Q with charge -1/3; u: Q with charge 2/3) and a right member b written as the left-handed
  conjugate (e^c, the 20 singlets, d^c, u^c), as in run 1949. A JOIN is a triple (a, b, h) of roots with a + b + h = 0 and h colourless, a weak doublet, |Y| = 1/2
  (tick's-frame kinds L or Lbar). Charges balance because the sum is zero: h has charge -(q_a + q_b) = 0: the joiner is the neutral member. M_0(a, b) = -1.
- Generation of a root: the copy 1..4 of old_label(gN a) when that is matter; otherwise its places are given (X, or a pair inside 1..4) and it has no generation.
- Sequences: l_t = g_t(a), r_t = g_t(b), h_t = g_t(h); l_t + r_t + h_t = 0 on every tick (the tick is linear).

DEFINITIONS of 'blinking in step' (item 3), fixed now, for a join (a, b, h):
- (S1) the number of ticks of the day on which h has a dot (h_t != 0) and left meets right (M_t(a, b) != 0). Also split by the sign of M_t: S1- (M = -1, joining) and S1+ (M = +1).
- (S2) the signed sum over the day  S2 = sum_t h_t M_t(a, b).
- (S3) the triple count: ticks with l_t, r_t, h_t all non-zero.
- (S4) the cubic sum  S4 = sum_t l_t r_t h_t.
- (S5) the phase difference on the ring of five: with x^(k) = (1/30) sum_t x_t e^(-2 pi i k t/5) (k = 1, 2), S5_k = arg h^(k) - arg M^(k) in tenths of a turn (a whole number of twentieths if it is not one of tenths; said in the results), where defined (both components non-zero).
- (S2') added before running, the unsigned companion of S2:  sum_t |h_t| |M_t| counted with the sign of M only, S2' = sum_t |h_t| M_t  ('the Higgs has a dot' times 'the pair joins (-1) or opposes (+1)').
For each: the matrix over (generation of left j, generation of right k), j, k = 1..4, for each kind; entry 'none' where no join exists; if several joins (colours) share (j, k) the set of values is given. Also the full matrices on all five places (e, d: 10 pairs x 5; u: 5 x 5; nu: 10 pairs x 20 singlets).
'Mass matrix' of a definition S for a kind: the 4 x 4 array S(j, k) with 0 where there is no join; its singular values are the 'masses' of the reading; for circulants the eigenvalues too.

By hand before running (derivations):
- S4. Since l + r + h = 0 tick by tick, l^3 + r^3 + h^3 = 3 l r h. For a dot of size at most one x^3 = x, so sum_t (l^3 + r^3 + h^3) = f_a + f_b + f_h = 0 (day sums are linear).
  Only a dot of size two contributes: x^3 - x = +-6. So S4 = 2 (n_(+2) - n_(-2)), n the number of ticks on which one of the three is +-2. Leptons have no dot of size two: S4 = 0.
  A doublet quark is theta (dot +2... sign by convention) on one tick a day: S4 = +-2 for d and u, whatever the places. In ring amplitudes: sum_t l r h = 30 sum over triples of ring frequencies adding to zero of
  l^ r^ h^; with l^ = -(r^ + h^) on every frequency the places' phases cancel between the terms: the cubic invariant of a closed triple does not see the places.
- S3. l + r + h = 0 with all three non-zero and sizes at most one is impossible; so S3 = 0 for e and nu, and for quarks S3 = number of ticks where the doublet is +-theta: 1.
- S2. sum_t h_t M_t = 30 [ (f_h/30)(f_a f_b/30) + ring two + ring three + (1/2) sum_k Re(...) on the ring of five ]. Ring three: h is colourless: 0. Ring two: M's component is <P_2 W^t a, b>, and b is a
  weak singlet (no component along the W's root): 0. So S2 = f_a f_b f_h/30 + (the ring of five's term): for the electron |f_a f_b f_h|/30 = 54/30 = 9/5, for d 6/30 = 1/5, for u 12/30 = 2/5, for nu 0. S2 is a whole
  number, so the ring-of-five term is a whole number minus that; it is the only place the places can enter, through the phase difference S5.
- Which entries exist (from CRY-1114's rule and CRY-1567's places): e: L on {j, X}, e^c at k: needs k outside {j, X}: j != k; h on the two OTHER generations' pair. d: Q at j, d^c on {k, X}: j != k; h on the other two.
  u: Q at j, u^c at k, j != k, h on {j, k}. nu: L on {j, X} with the singlet X -> k: h on {j, k}, j != k.

## Predicted (before running)
P1. 40 Higgs-type roots in the tick's frame (L, Lbar), four on each of the ten pairs of places, class (15, 15), ring length 10, four rings of ten; 24 of them are 'Higgs_10_6' in the older labels: those on the six pairs inside {1, 2, 3, 4}; the other 16 are the older labels' lepton doublets ({k, X}).
P2. The roots that actually join a left to a right at t = 0 are the NEUTRAL ones: 20 in the tick's frame (ten pairs, two signs), 12 in the older labels (six pairs of generations, two signs). So our 12 is there: the twelve neutral Higgs-shaped roots (CRY-853), one for each pair of generations and sign. No set of 12 among dots or rings.
P3. Components of every Higgs-type root: steady +-1/10 (f = +-3), ring of two amplitude 1/2, no ring of three, the two fives (1 + sqrt5)/5 and (sqrt5 - 1)/5 (CRY-1556); the phase on the ring of five tells the pair of places (ten values in twentieths of a turn).
P4. Joins: for all four kinds the generation matrix has NO diagonal entry and all 12 off-diagonal ones (4 x 4), as derived above; in the tick's frame this is CRY-1519 (4). On five places: e, d 30 of 50 entries, u 20 of 25.
P5. S3 = 0 (e, nu), 1 (d, u); S4 = 0 (e, nu), +-2 (d, u): the same for every entry: blind to generation.
P6. S1 and S2 DO depend on (j, k) (unlike the meeting sequence alone, CRY-1575): two or three values per kind, a function of the positions of j, k relative to X on the ring of five; not symmetric in j, k for e and d (a guess).
    On all five places the u matrix is a circulant (a function of q - p mod 5); the e and d matrices are block circulant under the shift of all places.
P7. All entries are whole numbers of size at most 15 (h has 15 dots); eigenvalue and singular-value ratios of order one: no ratio beyond 10 unless a value is exactly zero. A zero (rank 3 of 4, or rank 2 of 3) is likely for at least one kind (guess: u on the three, as with the bracket).
P8. Guide: misfit of two to five orders of magnitude against 1 : 207 : 3477 and the quarks' ratios for every definition.
P9. Mixing: a genuine rotation with large angles (tens of degrees) or a permutation, not the identity and not small angles; nothing near 13 degrees except by accident.
P10. 'Heavy = in step' fails as an ordering: no definition orders tau > mu > e on generations 3, 2, 1 for leptons AND b > s > d AND t > c > u at once.

## Results (run.py -> out.txt, results.json; extra.py -> out_extra.txt, results_extra.json; exact whole numbers on the counted side; singular values exact where the polynomial factors, else digits; not Lean)

**1. The Higgs-type roots.** Tick's frame: 40 colourless weak doublets with |Y| = 1/2 (20 of kind L, 20 Lbar), four on each of the ten pairs of places (two signs
times two members), all of class (15, 15), ring length 10, day sum +-3; they are four rings of ten (L and Lbar, each on neighbouring and on non-neighbouring pairs).
Through the translation 24 are the older labels' 'Higgs_10_6' (the six pairs inside {1, 2, 3, 4}) and 16 are the older lepton doublets (the four pairs {k, X}).
Neutral at t = 0: 20 (ten pairs, two signs); of them 12 are older Higgs-type: one for each pair of generations and sign. Components of every one: steady +-1/10,
ring of two +-1/2, ring of three 0, the fives (1 + sqrt5)/5 and (sqrt5 - 1)/5 (which of the two is on the first harmonic swaps between the two kinds of ring); the
pair of phases on the ring of five (whole tenths of a turn) names the pair of places one to one. The thirty dots of each are in out.txt and results.json: 15 dots a
day, 9 of one sign and 6 of the other. Numbers the structure has: 40, 24, 20, 12, 10 (pairs), 6 (pairs of generations), 4 (rings). Our 12 is the twelve
neutral Higgs-shaped roots between generations (CRY-853); each kind uses six of them (e and d the L ones, u and nu the Lbar ones).

**2. Which root joins which pair.** Convention as fixed above (a + b + h = 0; h neutral). Joins: e 30 of 50 pairs, d 90 of 450, u 60 of 225, nu 60 of 200; no sum is a
root of another kind. Rule in places, without exception: e: L on {q, r}, e^c at p outside it, h on the two remaining places; d: Q at p, d^c on {q, r}, h on the two
remaining; u: Q at p, u^c at q != p, h on {p, q}; nu: L on {j, X} with the singlet X > k, h on {j, k}. By generation (left on {j, X} or at j; right at k or on {k, X}):

| kind | entries (j, k) that exist | joiner for (j, k) | joins per entry |
|---|---|---|---|
| e | all 12 with j != k; no diagonal | L on the pair of the two OTHER generations | 1 |
| d | all 12 with j != k; no diagonal | L on the pair of the two other generations | 3 (colours) |
| u | all 12 with j != k; no diagonal | Lbar on {j, k} itself | 3 |
| nu | all 12 with j != k; no diagonal | Lbar on {j, k} itself | 1 |

So CRY-1519's 'a mass term always crosses generations' holds in the tick's frame through the translation, with the reason in places: the left member's and the right
member's place sets must be disjoint, and one generation's left and right share a place. All twelve joiners between generations are older 'Higgs_10_6'; the other
joins (18 of 30 for e, and so on) involve a member on X or on a pair inside {1, 2, 3, 4}, which the older labels do not call matter.

**3. Blinking in step.** For every entry the joiner has 15 dots a day. One value per entry (the colours agree) for every definition.

| definition | e | d | u | nu | sees the generation? |
|---|---|---|---|---|---|
| S1 (h has a dot and the pair meets) | 9 | 7 | 6 | 12 or 6 | no (nu: by neighbouring places, as its meeting share) |
| S1- (on joining ticks) / S1+ (on opposing ticks) | 9 / 0 | 3 / 4 | 4 / 2 | 6 / 6 or 3 / 3 | no |
| S2' = sum abs(h_t) M_t | -9 | +1 | -2 | 0 | no |
| S3 (all three have a dot) | 0 | 1 | 1 | 0 | no |
| S4 = sum l r h | 0 | -2 | -2 | 0 | no: as derived, 2 (n_(+2) - n_(-2)) |
| S2 = sum h_t M_t | -9, -3, +3 | -7, -1, +5 | -2, +4 | -12, -6, 0, 6, 12 | YES |
| S5 (phase difference, tenths of a turn) | whole tenths, all values | whole tenths | whole tenths | odd twentieths | yes, but it is not by itself S2 (the two fives' amplitudes differ) |

S2 by rings, exactly as derived: S2 = f_a f_b f_h/30 + (ring of five), nothing from the rings of two and three: e: -9/5 + (-36/5, -6/5, 24/5); d: 1/5 + (-36/5, -6/5, 24/5);
u: 2/5 + (-12/5, 18/5); nu: 0 + (0, +-6, +-12). The steps are 6. In plain counts S2 = -(plus dots - minus dots of the joiner on the joining ticks) + (the same on the
opposing ticks): electron: the 9 common ticks carry the joiner's dots as 9 + 0 (S2 = -9: fully in step, 4 of 30 joins), 6 + 3 (-3, 16 joins) or 3 + 6 (+3, 10 joins).

The S2 matrices (row = generation of the left, column = generation of the right; 0 on the diagonal = no join):
- e:  [[0, -3, -3, 3], [-3, 0, -3, 3], [3, 3, 0, 3], [-9, -3, -3, 0]]
- d:  [[0, -1, -1, 5], [5, 0, -1, -1], [-1, 5, 0, -1], [-7, -7, 5, 0]]
- u:  [[0, -2, -2, 4], [-2, 0, 4, 4], [4, -2, 0, 4], [-2, -2, -2, 0]]
- nu: [[0, 6, 6, 0], [-6, 0, 6, 0], [12, 0, 0, 0], [-6, 0, -12, 0]]
Every other definition gives c (J - 1): the same number c in every off-diagonal entry (c = 9, 7, 6 for S1; 9, 3, 4 for S1-; -9, 1, -2 for S2').

**4. Structure.**
- The blind definitions: c (J - 1) on n generations has eigenvalues (n - 1) c once and -c (n - 1) times: singular values (3, 1, 1, 1) c on four, (2, 1, 1) c on three, and on
  all five places (4, 1, 1, 1, 1) c for u, (3 sqrt2, sqrt3 x 4) c for e and d. One apart and the rest alike; full rank, no zero. It is a circulant on any number of places
  (trivially); no phase, no golden ratio. If the singular values were read as square roots of masses, (2, 1, 1) has Koide's Q = 6/16 = 3/8 (a count, no mechanism looked for).
- S2 is NOT a circulant on the five places and is not unchanged under the shift of all places (u on five places: first row (0, -2, -2, 4, 4) but rows differ; singular
  values (8, 2 sqrt10, 2 sqrt10, 4, 4); e on 10 x 5: (16.75, 3 sqrt11, 3 sqrt7, 3 sqrt7, 7.25); d: (16.26, 3 sqrt7 x 3, 2.94)). Reason, seen after the run: under the tick
  a, b, h move together, M_t(Wa, Wb) = M_t(a, b) stays, but h's dots shift by one tick: the dots are read against the reader's root theta, the meetings are not. The
  average of S2 over the day's thirty shifts is f_a f_b f_h/30, blind. So the place dependence of S2 is the position of the triple relative to the READER, and theta has a
  place: it is an anti-doublet quark at place 4 (extra.py).
- S2 on four generations (all rank 4, none symmetric or antisymmetric): e: singular values 11.404, 6.116, 3.526, 0.329 (product 81; characteristic polynomial of M M^T
  x^4 - 180 x^3 + 6966 x^2 - 61236 x + 6561), largest over smallest 34.6; d: 11.965, 5.951, 4.964, 0.891 (ratio 13.4); u: 7.543, 5.565, 4.362, 1.048 (ratio 7.2);
  nu: 15.97, 13.57, 5.37, 0 (rank 3: one massless). On generations 1, 2, 3: e (6, 3, 3); d (sqrt((53 + sqrt105)/2), sqrt((53 - sqrt105)/2), 1) = (5.62, 4.62, 1);
  u (sqrt(22 + 2 sqrt21), sqrt(22 - 2 sqrt21), 2) = (5.58, 3.58, 2); nu (13.84, 9.21, 3.39). Not circulant under the turn of three. No golden ratio in any of them.
- Which fifth place (extra.py, after the run): keeping the tick's order and moving the fifth place round, the four-generation singular values are the SAME for the four
  choices in which the reader's place is one of the four generations, and different when the fifth place is the reader's: e (15, 9, 3 sqrt5, 3 sqrt5), d (6.08, 6.08, 5, 3),
  u (2 sqrt10, 2 sqrt10, 4, 0): there one up-type generation is massless. The three-generation values change with the choice (e: ratio 2 to 9.3, once rank 2).
- The form on five places analogous to Koide's: a Hermitian circulant has lambda_k = c_0 (1 + A_1 cos(2 pi k/5 + d_1) + A_2 cos(4 pi k/5 + d_2)), sum lambda^2/(sum lambda)^2 =
  (1 + (A_1^2 + A_2^2)/2)/5 against (1 + A^2/2)/3 on three: two amplitudes and two phases in place of one each. None of the matrices here is of that form: the blind ones
  have c_0 = 0 and no phase; S2 is not a circulant.

**5. Guide comparison** (measured values from the cache sims/run1926/pdg: e 0.511, mu 105.66, tau 1776.9; d 4.70, s 92.9, b 4186; u 2.16,
c 1272.9, t 172604 (direct measurements) MeV; the quark masses in the schemes of the Particle Data Group's summary, not brought to one scale; GUIDES). Measured: e 1 : 206.8 : 3477; d 1 : 19.8 : 891; u 1 : 589 : 79909.

| definition | generations | e: largest/smallest (misfit in orders of magnitude; with squares) | d | u |
|---|---|---|---|---|
| S1, S1-, S2' | 3 | 2 (3.2; 2.9) | 2 (2.7; 2.4) | 2 (4.6; 4.3) |
| S1, S1-, S2' | 4 | 3 (3.1; 2.6) | 3 (2.5; 2.0) | 3 (4.4; 4.0) |
| S2 | 3 | 2 (3.2; 2.9) | 5.6 (2.2; 1.5) | 2.8 (4.5; 4.0) |
| S2 | 4 | 34.6 (2.0; 0.5) | 13.4 (1.8; 0.7) | 7.2 (4.1; 3.2) |

Only S2 on four generations passes a factor of ten (e 34.6, d 13.4), through one small singular value of a nearly singular whole-number matrix, not through a ladder: the
electron's squares run 1 : 115 : 345 : 1199 against 1 : 207 : 3477 with a fourth to place; the up type misses by four orders. Every other ratio is 2 or 3. So blinking in
step with whole dots does not make the hierarchy: entries are whole numbers between -12 and 12. Where an amplification could sit (named, not claimed): the amount on the
joining root itself (CRY-1575's first factor), a power of the day count, the exponential of a height (CRY-1556 B1), a stretch further up the tower (CRY-998, CRY-1169).

**6. Mixing.** For the blind definitions the up and down matrices are both multiples of J - 1: they commute, share their eigenvectors, and the mismatch is the identity
(with a free turn inside the equal pair: no angle is defined). For S2 on generations 1, 2, 3 (non-degenerate; in digits): |V| = [[0.877, 0.214, 0.430], [0.121, 0.965, 0.232],
[0.465, 0.151, 0.872]]: a genuine rotation, theta_12 = 13.7, theta_23 = 14.9, theta_13 = 25.5 degrees against the measured 13.0, 2.4, 0.2 (from memory). theta_12 lands
near the Cabibbo angle; the other two are off by factors of 6 and 100, and with the fifth place chosen otherwise theta_12 is 10.4, 26.0, 54.3 or 59.3 degrees (extra.py): the
13.7 belongs to one choice (the one in which the turn of three cycles the three and fixes the reader's place and X) and was not predicted: an accident until something
singles that choice out and repairs the other two angles. On four generations: all entries of |V| between 0.03 and 0.88, no small-angle structure.

**7. Our picture, exactly.** 'The Higgs' is one of twelve roots: the neutral colourless doublets with the Higgs's hypercharge that sit on a pair of generations, one
for each of the six pairs and each sign (forty in all on the ten pairs of the five places, twenty of them neutral). 'It blinks': each has a dot on 15 of the 30 ticks, 9 of
one sign and 6 of the other, a steady part 1/10, a ripple of two (its weak isospin) and two ripples of five whose phases are its pair of places. A particle's left and right
members meet on a fixed number of ticks a day (e 18; d 6 joining and 8 opposing; u 8 and 4), and the Higgs-type root that joins them always joins DIFFERENT generations: for
the electron and the down type the root on the two other generations, for the up type and the neutrino the root on the two themselves. 'In step' can be counted six ways. Five
give every pair of generations the same number (electron 9 of 9 joining ticks carry a Higgs dot; down 3 of 6 and 4 of 8; up 4 of 8 and 2 of 4): in step, but equally for all.
The sixth, the signed sum S2, tells the pairs apart (electron -9, -3 or +3; down -7, -1, +5; up -2, +4), and what it reads is where the pair's Higgs root stands relative to
the reader's root. In none is there a number for a generation (the diagonal is empty), and 'heavy = in step' does not hold: the fully in step electron entries (S2 = -9) are
(left of 4, right of 1) and three joins off the generations; the singular values are within a factor of 2 to 35 of each other against 3477. What survives of the picture:
twelve Higgs-type roots that blink, one per pair of generations and sign; a mass term is a meeting of left and right on that root; the size of the masses is not in the dots.

## Failed predictions
- P6 failed twice: S1 does NOT depend on (j, k) for the charged kinds (one number per kind); and S2 is not a circulant on the five places nor unchanged under the shift of all
  places (I had taken the meeting sequence to shift with the tick; it does not).
- P7 failed in part: two ratios beyond ten without an exact zero (e 34.6, d 13.4, S2 on four generations); the zero guessed for the up type on the three is not there (rank 3);
  zeros occur for nu (S2, four generations) and for u when the fifth place is the reader's. Entries reach 12 in size, within the bound.
- P3 in part: the two fives' amplitudes swap between the rings on neighbouring and non-neighbouring pairs (not predicted).
- P9: held for S2 (a genuine rotation with large angles); not predicted: the identity for the five blind definitions, and theta_12 = 13.7 degrees for one choice.
- P1, P2, P4, P5, P8, P10 held (S4 = -2 for both quark kinds: the sign was left open).

## Slips
- The first run stopped in item 4 on a sympy sort (complex radicals of a quartic); the helper now gives exact values where the polynomial factors to degree two and digits
  otherwise. Items 1 to 3 were not changed by it.
- My derivation for P6 was wrong (see above); the correct statement is in Results 4.
- extra.py (the reader's place; the five choices of the fifth place; S2 as signs on the joining ticks) was written after seeing results: checks, not predictions.

## Limits
- Standard order of the nine reflections only. The translation is run 1937's gN (one of 120; the tick does not choose the fifth place); the four-generation S2 spectrum is the
  same for four of the five cyclic choices, the three-generation numbers and the mixing angles are not.
- S2's dependence on the places is its dependence on the reader's root theta. Another reader (another root) moves the pattern; averaged over the day's shifts it is blind.
- 'A matrix of whole-number counts read as a mass matrix' is a reading tried here; nothing ties a count of ticks to the walk's angle (CRY-1575), and E8's bracket gives the
  up-type entries a sign pattern (skew, CRY-1114) that counts do not have.
- Three colours give the same value in every entry; isospin is fixed by taking the neutral joiner. The charged joiners (a left neutrino with a right electron) were not tabled.
- Measured values are guides, quark masses in mixed schemes; the mixing angles are from memory. Mixing in digits, not exact. Not Lean. No hostile second read.
