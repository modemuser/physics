# run2184: the two time axes of the mirrored holons: straight and coil, the swap, the modem's form, the doublet (9 Dec 2026)

A subagent's run to a brief. On 9 Dec we late: 'a second time-like direction. We already have complex time, so kind of
a straight part and a coil wound around it. And one picture I have of the modem is there you can kind of swap the
coilage from one to the other, or like they are interfering the coils. And I kind of have the same picture now for
those two time directions where they coil around each other and thus swap states between two holons. The mirrored
holons.' `predictions.md` (closed before `run.py` was written), `run.py` (40 s;
`PYTHONPATH=. .venv/bin/python sims/run2184/run.py > sims/run2184/out.txt`), `out.txt` (201 lines), `results.json`,
`err.txt` (empty), `draft_record.json` (a list of three drafts). Nothing outside `sims/run2184/` touched; nothing
filed; no git; nothing fetched. 26 checks, none failing in the final script (two failed on the first pass: my slips,
below). `sims/run2183/` did not exist when this folder was made; 2184 was the number given.
Observer's side throughout (lattices above the stack; no tick applied). Labels: the tick's frame (CRY-1885), standard
order, five places, carried to the nine links by run 2168's isometry phi; 72 placements (2 eights x 36 pairs of
links), ten classes by signature as in run 2182, one representative each for sections 3c and 5.

    M_17 = Z^9 on the links, <a,b> = a.b - AB;  N (norm -72),  t = (-5,-5,3^7) (norm -8);  E8'' = N-perp,  E8' = t-perp
    d_0 = (-2,-2,1^7) = tau_0 + N/3,  <d_0,d_0> = 6 = 14 - 8;   r(a) = a + lambda(a) d_0,  lambda(a) = a_i + a_j

## Searched first
`registry.py find` / `seen.py`: 'complex time' (CRY-004 proven: the count of days the straight, the tick the coil;
CRY-552: the day an Eichler transformation; BOT-404, CRY-548, CRY-020 (the same; BOT-247: two
E8s with parallel lines between), 'two time' (CRY-1907, CRY-1942, the working rules's two times t and T), 'hyperbolic
rotation' 0, 'boost between holons' 0, 'swap' and 'exchange' (old-map records on the two chi of a pair; nothing on
holons), 'symmetric antisymmetric' 0, 'level splitting' 0, 'infinite dihedral' 0, 'ladder of E8' (run 2171's notes
only), '3/11' (not this). On file: CRY-1907 (r, cosh 11/3, 'the boost does not carry E8'' to E8''), CRY-1941,
CRY-1942 (lambda, p = 4/7 or 1, signs by k), CRY-1922, CRY-1923 (chord law; the modem keeps u and inverts the
trace), CRY-1913 (storey equation), CRY-860 (the one i). NOT on file: the group of the two mirrors and its orbit;
the split of a root into fixed and plane part; the swap on the labelled roots; what d_0 is in labels; the pair in
the modem's form; any doublet.

## STRUCTURE (asserted in run.py unless marked 'by hand')

**3. The swap.** r is the one element that exchanges the holons and fixes the shared part.
- **No nucleon root is fixed**, in any of the 72 placements: a nucleon root is a triangle of the links and a
  triangle has lambda = -2/3, 1/3, 4/3, never 0. The shared A6 + A1 (44 roots) holds, by kind: Q and Qbar (10 to
  24), movers h_a - h_b and other neutral singlets (8 to 20), e^c (0 to 10), X (0 to 6), gluons (2 for p = 4/7, all
  6 for p = 1). The changer c = p - n is never shared (3 lambda(c) = +-1, +-2, +-4).
- **Neither kinds nor slots are exchanged.** r(a) is no root of E8''; put back on E8'' it is a + lambda tau_0 with

      |a + lambda tau_0|^2 = 2 + 8 lambda^2 = 26/9, 50/9, 146/9,      <a, r b> = <a,b> - 3 lambda(a) lambda(b) never 2

  (census over the ten classes in out.txt: same root 5/3, 2/3, -10/3; same slot other kind 7/3, 4/3, 1/3, -5/3).
  Every root moves along ONE direction, by a third-integer amount: r(a) - a = lambda(a) d_0.
- Table by slot (3 lambda_p, 3 lambda_n): c1, c3: all ten slots (-1,-2) or (-2,-1); c4, c5: all (-2,2) or (2,-2);
  c0, c2: four slots (-1,-2), six (2,1) (or with kinds exchanged); c6, c8: one slot (-4,-2), six (-1,1), three
  (2,4); c7, c9: four (-4,-2), six (-1,1). lambda_p - lambda_n = lambda(c), the same for every slot. r(a) sits in
  E8' at level 3 lambda (run 2168's bodies: levels 1, 2, 4 have 1, 1, 3 link masses at rest).
- **d_0 in our labels** is tau_0 (N carries no label): a lattice vector of E8'' of norm 14, not a root, not null, a
  Weyl image of the fundamental weight whose stabiliser is A6 + A1; -2 tau_0 = the sum of the seven triangles through
  both links. (Y, T3, Q), colour, products with the five places:

  | class | Y | T3 | Q | colour part | places | seven triangles |
  |---|---|---|---|---|---|---|
  | c6 (p = 1) | -1 | 1 | 0 | 0 | -3 -3 0 0 0 | 3 n, 3 d^c, 1 pbar |
  | c7 | 2 | 1 | 3 | 0 | 0 3 3 3 3 | 4 pbar, 3 u^c |
  | c8 | -1 | -1 | -2 | 0 | -3 -3 0 0 0 | 3 p, 3 d^c, 1 nbar |
  | c9 | 2 | -1 | 1 | 0 | 0 3 3 3 3 | 4 nbar, 3 u^c |
  | c0 / c2 (p = 4/7) | -1/2 | -+1/2 | -1 / 0 | norm 6 | -3 0 0 0 0 | 2 Q, 4 d^c, 1 u^c |
  | c1 / c3 | 5/2 | -+1/2 | 2 / 3 | norm 6 | 3 3 3 3 3 | 2 X, 5 u^c |
  | c4 / c5 | 0 | +-2 | +-2 | norm 6 | 0 0 0 0 0 | 5 Q, 1 W, 1 X |

  In c4, c5 (both links added places) the colourless part of d_0 is exactly twice the changer (by hand from Y = 0,
  T3 = +-2, no places: norm 8 = |2c|^2): the swap moves a nucleon root along the proton-neutron line, but by
  lambda x 2 = 4/3 of the step, not by one. A whole charge crosses only for roots with whole lambda (edges).

**4. The pair in the modem's form: an identity.** For a mirror in tau + n with |tau|^2 = a:

    |n|^2 = -b (time-like):  <n, r n>/<n,n> = (a + b)/(a - b) = cosh eta
    |n|^2 = +b (the time axis turned by a quarter):       = (a - b)/(a + b) = cos theta
    cos theta cosh eta = 1,    sin theta = tanh eta = 2 sqrt(ab)/(a + b) = u,    tan(theta/2) = tanh(eta/2) = sqrt(b/a)

(sympy, and explicitly on the links with <N,N> turned from -72 to +72: d_0 has norm 22, the mirror turns N/3 by
cos theta = 3/11, fixes the same A6 + A1; tr R tr B = (6/11)(22/3) = 4.) So the two time axes ARE a Mercator pair:
turning the time AXIS by a quarter inverts the trace and keeps u, which is the modem's map (CRY-1923); turning the
RAPIDITY by a quarter (eta -> i theta, the tower's continuation, CRY-1913) gives cos theta = 11/3, no real angle.

    N against t (a, b = 14, 8):           cosh 11/3,  cos theta = 3/11,  u = 4 sqrt7/11,  half form 2/sqrt7
    in the seven nucleon dimensions (8, 2):  cosh 5/3,   cos theta = 3/5,   u = 4/5,          half form 1/2

- 1/2 here is tan(theta/2) = tanh(eta/2) = sqrt(2/8), the ratio of the time part to the space part of the mirror
  vector; in the storey equation sin 54 = sin 30 + sin 18 (phi/2 = 1/2 + 1/(2 phi)) the 1/2 is a u. The Mercator
  partners of the three storey angles are e^(2x) = phi^3/(2 phi - 1), 3, (2 phi - 1) phi^3, and the middle one is
  the pair's e^eta = 3. **A coincidence of values so far**: the pair's eta = ln 3 = 1.0986 (1.9733 for 11/3) is far
  above every storey's rapidity (below 0.2812), and nothing computed ties the norms 8 and 2 to E8's angle.
- Days' values u in {-3/5, -1/5, -1/15, 0, 1/15, 1/3, 1}: 4/5 and 1/2 are not among them. One meeting:
  cos theta = sech eta = 3/5 = |u| of a place's day: u_pair^2 + u_place^2 = 1, sinh eta sinh phi = (4/3)(3/4) = 1,
  e^(-eta) = 1/3 = tanh(phi/2). The 3-4-5 triangle again (run 2173 met it between stages sharing one link). No
  derivation: a lead, not closed.

**1. The plane.** e^eta = (11 + 4 sqrt7)/3 = (2 + sqrt7)^2/3, cosh(eta/2) = sqrt(7/3), sinh(eta/2) = 2/sqrt3; for
5/3: e^eta = 3. The boost B = r s_tau (rapidity eta) carries the time axis N/3 to t but only the 44 shared roots of
the lattice (44 of 240 images are whole); the holon is carried by the mirror r, which is the reflection about the
axis at rapidity eta/2 (half the boost is not rational). The 5/3 is not between N and t: it is between
n_U = d_0 - tau_U (norm 6 - 14p = -2) and its image, inside the seven nucleon dimensions when part of tau_0 is
coloured. Chord: 12 sinh^2(eta/2) = 16 (11/3) and 4 (5/3); two stages reach (4 - k)/2 = 1/2 .. 2 only and
|P|^2 < 4: no pair of stages, no (|P|^2, k) on file has it. Own chord |N/3 - t|^2 = 128/3 = (64/9)<d_0,d_0>. The
pair is strictly on the continuous side under the quarter turn of the rapidity. Also: cosh between t_(12) and the
other 35 axes t_(ij) is 9 (one link shared, 14) or 17 (none, 21).

**2. Coil around each other.** The two mirrors: r (in d_0; exchanges the holons) and r_N (in N; fixes E8''
pointwise). r r_N r = r_t.

    r r_N = (-B_eta) on the plane + identity on seven dimensions;  trace -1/3;  eigenvalues 1^7, -(11 +- 4 sqrt7)/3:  INFINITE order
    (r r_N)^2 = r_t r_N = the boost by 2 eta, trace 7 + 466/9
    a = a_0 + c tau_0,  c = -3 lambda/14:   |a_0|^2 = 2 - 9 lambda^2/14,  plane part 9 lambda^2/14
    (r r_N)^m a = a_0 + c (-1)^m [cosh(m eta) tau_0 + (14/9) s_m N] = a_0 + c (-1)^m [x_m t - y_m N/3]
    s_m = sinh(m eta)/sinh(eta) = 0, 1, 22/3, 475/9, 10252/27;   cosh(m eta) = 1, 11/3, 233/9, 5027/27, 108497/81
    x_m = (3 s_(m+1) - 11 s_m)/8 = 3/8, 11/8, 233/24, 5027/72;    y_m = (3 s_m - 11 s_(m-1))/8 = 11/8, 3/8, 11/8, 233/24

| \|lambda\| | roots of E8'' | fixed (straight) | in the plane |
|---|---|---|---|
| 0 | 44 (A6 + A1) | 2 | 0 |
| 1/3 | 84 triangles | 27/14 | 1/14 |
| 2/3 | 70 triangles | 12/7 | 2/7 |
| 1 | 28 edges | 19/14 | 9/14 |
| 4/3 | 14 triangles | 6/7 | 8/7 |

(inside the seven nucleon dimensions with p = 4/7 the plane part is 9 lambda^2/8: 1/8, 1/2.) The orbit is a ladder:
time axes u_m = s_m t - s_(m-1) N/3 at rapidities m eta, holons L_m = (r r_N)^m E8'' at right angles to u_m, all
sharing the same A6 + A1 and no other root pairwise (m = 0..3; denominators 3, 1, 3, 9). Everything is rational.
The only compact part is the sign (-1)^m: a turn of period 2 on the plane part; the rest grows as cosh, sinh.

**5. The doublet.** One member: |a +- r a|^2/2 = 4 - 3 lambda^2 (even), 3 lambda^2 (odd, along d_0): 11/3 and 1/3
(|lambda| = 1/3), 8/3 and 4/3 (2/3), -4/3 and 16/3 (4/3): the odd one is lower except at 4/3, where the even one is
time-like. A closed four C1 with k members C2 (V(C2) > 0, all 30 fours, ten classes):
- SWAP, X = C1 u r C2 against r X: N+- = V(X) +- K, K = det[<x_i, r x_j>]. k = 3: wherever V != 0 the seven span
  d_0 and K = -V: even combination 0, odd 2V < 0 (48 to 50 %), else all 0. k = 4: all 0. k = 2: K = -V in 57 to
  59 %. k = 1: K = -V in 40 %; values (V, K)/(V1 V2) in c0: (-5/18, 5/72), (1/18, -19/72), (1/18, -1/18),
  (2/9, -2/9), (5/9, -7/18), (13/18, -5/9): the odd combination is the larger wherever V > 0 (K < 0).
- HOP, Y = C1 u C2 in one holon against X: N+- = (V(Y) + V(X))/2 +- K'. In c0 to c3 with k = 1 BOTH combinations
  are positive in every case, the lower one always 1/36 or 1/9 of V(C1)V(C2), although V(X) < 0 in a fifth; with
  k = 2, 3 negative combinations occur; k = 4 all 0. In c4 to c9 k = 1 has negative ones as well.

## GUIDE (run 2174's loader; 14 nuclides with 5 <= A <= 8, Z, N >= 2; rules fixed in predictions.md; nothing fitted)
Measured: A = 5: none bound; 6: He-6, Li-6 (not Be-6); 7: Li-7, Be-7 (not He-7, B-7); 8: He-8, Li-8, B-8 (not Be-8,
C-8). Baseline 'nothing bound': 7 of 14.

| rule | classes | hits | called bound |
|---|---|---|---|
| hop, min(N+, N-) < 0 | c0 to c3 (36 placements) | **8** | A = 6 and 7, all; nothing at A = 5, 8 |
| the same | c4 to c9 | 6 | A = 5, 6, 7 |
| hop split, hop plus, swap minus (all classes); hop minus (c0-c3, c6-c9) | | 6 | A = 5, 6 |
| swap split, swap neg (all) | | 6 | A = 5, 6, 7 |
| swap plus | c0-c3, c6-c9 | 5 | A = 5 only |
| swap plus, hop minus | c4, c5 | 7 | nothing |

**The one question** (Li-6, Li-7 bound; He-5, Li-5, Be-8 not): YES for one rule of eight, 'the hop doublet has a
negative combination', in the classes c0 to c3; no for all others. It is the first completion in runs 2174 to 2184
that leaves A = 5 out while keeping lithium. Against that: it scores 8 of 14, one above the baseline; it calls
Be-6, He-7, B-7 bound (no cost for an uneven split of kinds, as before) and every bound A = 8 unbound (rank 7); it
holds in half the placements only; why 'negative' should mean 'bound' is not derived. A lead, not a result.

## READING (kept apart)
- 'A straight part and a coil': every root splits exactly into a part both mirrors fix (straight, in the shared
  A6 + A1's span) and a part in the plane of the two time axes. For the real time axes the plane part does not
  coil: it flips sign each step and grows like cosh(m eta); the 'coil' is a hyperbola with a period-2 sign. It
  becomes a circle (cos theta = 3/11) when the time AXIS is turned by a quarter, and that turn is the modem's own
  pairing u = sin theta = tanh eta. So holds as an identity for the pair of time
  axes; 'swap the coilage from one to the other' is then the statement that one u serves both the rotation and the
  boost.
- 'Swap states between two holons': the swap exists and is unique (r), but it does not turn a proton into a
  neutron or move a slot: it carries every state along one fixed direction d_0, by thirds. Nothing a nucleon root
  is can be handed over whole; what is shared whole is quarks, movers, gluons, e^c.
- The agent's remark: the hop doublet at A = 5 has a lower combination that is small and positive (1/36, 1/9) in
  half the placements, where A = 6, 7 go negative. If the sign is what separates 'holds a clock of its own' (run
  2182's remark) from not, A = 5 is the one that never does.

## Predictions: held and FAILED
Held: item 1 (closed forms, no stage chord, the 5/3 plane); item 2 (-B_eta, infinite order, traces, the norm split,
the counts by lambda); item 3 (no nucleon root fixed; neither kinds nor slots; norm 2 + 8 lambda^2; colourless iff
p = 1); item 4 (the identity; 1/2 a tangent of a half angle; partners phi^3/(2 phi - 1), 3, (2 phi - 1) phi^3; no
derivation found for sin 30 or 3/5); item 5 (k = 4 all 0; k = 3: K = -V, even 0, odd 2V < 0; 'plus' calls all
A = 7 unbound; all call Be-8 unbound).
**FAILED**: 'no rule removes A = 5 while keeping Li-6, Li-7': hop / neg does, in c0 to c3.
Not predicted (said 'I do not know'): Y, T3, Q of d_0; that in c4, c5 its colourless part is twice the changer;
k = 1, 2 patterns; that the lower hop combination at A = 5 is 1/36 or 1/9.

## Slips
- First pass, two checks failed by my own arithmetic in the script's text and one sign: cosh(3 eta) written as
  4939/27 (it is 5027/27), and B^m tau_0 written with -(14/9) s_m N (it is +). Corrected; no other number changed.
- The text said acosh(11/3) = 1.9697; it is 1.9733. Corrected.
- After the first pass one block was added to 5b: the k = 1 hop values printed in full and a check of the sign
  pattern already seen in the table. Same objects, no new rule; the guide rules were not touched.

## Limits
- One pair of mirrored holons; the first E8 of E17 (at right angles to both) not involved. Sections 3c and 5 on one
  representative per class; classes are by signature, not shown to be orbits.
- The doublets are norms of even and odd combinations in the lattice's own form; no Hamiltonian, no energy: 'lower'
  is 'smaller norm'. Which sign means binding is not decided by anything here. C1 is always a closed four.
- The Euclidean partner (time axis turned) is a construction on the same nine coordinates, not a lattice found in
  the tower. Eight guide rules on 14 nuclides: one hit above baseline is within what eight tries can give.
- No hostile read.

## New relative to which record
CRY-1907 had r, cosh 11/3 and 'no clean u for the modem'; CRY-1942 the signs by k and p; CRY-1922, CRY-1923 the
chord law and 'the modem keeps u and inverts the trace'. New: the group of the two mirrors (infinite, -B_eta, the
ladder of holons sharing A6 + A1); the exact split of each root into a fixed and a plane part by lambda; the swap
on the labelled roots (none fixed, neither kinds nor slots, d_0's labels, twice the changer in c4, c5); the
Mercator identity for the mirror pair (cos theta cosh eta = 1 with cos theta = 3/11, 3/5), which corrects 'no clean
u' to 'u = tanh eta = sin theta, irrational for N against t, 4/5 in the nucleon dimensions'; the two doublets and
the hop rule that leaves A = 5 out.

Next computation: the hop doublet with the kinds counted, i.e. the same N+- for C1 not a closed four (t + d, He-3
+ d, uneven splits), to see whether the sign rule also puts Be-6, He-7, B-7 out, and in which placements.
