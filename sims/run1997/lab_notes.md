# Run 1997: the modems as mirrors (7 Dec 2026 wave)

**Question (our hunch, to be made exact).** The modems at the different levels work like mirrors; different particles
are reflected back into E12 through different mirrors, and that gives them different masses. In order: (1) which mirror
belongs to which root; (2) does a mirror see only its own roots, and is it a copy of the storey's turn; (3) what comes
back on E12's four links; (4) as a guide only, sizes.

**Searched first.** `registry.py find` and `seen.py`: 'slab generation', 'storey of a root', 'mirror return' (0 records,
0 lines each), 'first appears' (6 records, none on this), 'Coxeter plane projection' (0), 'cyclotomic part' (run 1624's
notes). On file and built on: CRY-1753 (Phi_h of E_k at E_n iff n = k mod h), CRY-284, 291, 299, 318, 328 (the five
pockets ker Phi_h(T_N): zero node k + 1, the split E_k + A_(h-1), determinants 125, 196, 676, 15987, 2927521, squared
projections of the roots by copy), CRY-295, CRY-330, CRY-552, CRY-1734, CRY-1752, CRY-1754 to 1756. NOT on file: the
storey at which a root first appears against kind and generation; the pocket as a copy of E_k's own turn (intertwining,
sense of the turn, the factor per Coxeter plane); what a pocket returns on E12's links. Runs 1994 to 1996 not read.

**Tested** (`run.py`, exact: sympy rationals; floats only for the by-hand factor and step 4; `out.txt`, 1077 lines).
- Storey of a root r = sum c_i a_i: s(r) = max{i : c_i != 0} (nodes as in src/python/physics/e8; E_k = the first k nodes).
- Mirror of storey k: the pocket P = ker Phi(c_N) in E_N, N = k + h, Phi = Phi_h (and, separately, the whole
  characteristic polynomial of c_k). (N, k, h) = (9, 3, 6), (9, 4, 5), (13, 5, 8), (18, 6, 12), (25, 7, 18), (38, 8, 30).
  c_N in two orders: 'standard' (the tick's order 4, 2, 3, 5, 1, 6, 7, 8, 9, then 10..N) and bipartite.
- What it sees: n(r) = |pi_P r|^2 for the 240 roots (form of E_N).
- Back into E12: y = orthogonal projection of pi_P r on E12 (N >= 12; the nested projections E_N > .. > E13 > E12 equal
  the direct one because every E_n, n != 9, is non-degenerate); its part perpendicular to E8 is sum f_i n_i on the four
  null links; T = sum f_i, m^2 = T^2 - sum f_i^2 (= -<v, v>, as CRY-1734); also |E8 part|^2 and the part in E12's Phi_3
  plane. Everything is linear in r, so f_i and T are written in the forms (Y, T3, p1, p3, B-L, c6, c7, c8), older labels.
- Labels: older (colour on nodes 1, 3; copy = (c6, c7, c8)) unless 'tick' is said.

## Results. STRUCTURE first, READING marked.

### 1. Which mirror belongs to which root
- Slabs 2, 2, 4, 12, 20, 32, 54, 114 (MAT-046 again).
- **Older labels: the storey is the generation and nothing else.** Copies 1, 2, 3, 4 sit at storeys 6, 7, 8, 8 (all 32
  roots of each); the slab of storey 6 IS copy 1 with its opposites. All sixteen states of a copy are at one storey: the
  storey does not tell up from down, lepton from quark, left from right, lepton from down quark. Others: W at storey 2,
  gluons at 1 and 3, the (3, 2) leptoquarks at 4, the twenty of storey 5 are 'other triplet or 10/6', the rest at 7, 8.
  So by storey: copy 1 -> E18 (6 above E12), copy 2 -> E25 (13 above), copies 3 and 4 -> E38 (26 above); the forces
  -> E9 and E13. Three mirrors for four copies.
- **It depends on which copy is called first.** C4 sends copy (1, 2, 3, 4) to (4, 1, 2, 3), storeys (8, 6, 7, 8); the
  turn of three s_7 s_8 sends (1, 2, 3) to (2, 3, 1). The diagram's chain is fixed; that copy 1 is the one lowest on
  the chain is the labels' numbering (a put-in of the older labels), not forced here.
- **Tick's labels: not a function of kind or place, with one exception.** Every kind is spread over storeys (L: 2, 4,
  5, 6, 7, 8; Q: 4 to 8; ...); 62 of 93 (kind, place) classes hold more than one storey. The exception: the five e^c
  (count class (24, 6), one ring of the tick) sit one at each storey 4, 5, 6, 7, 8 (places 2, 1, 0, 4, 3), a chain
  r_4 = -a_4, r_5 = r_4 - (a_2 + a_3 + a_4 + a_5), ...: each e^c has its own mirror E9, E13, E18, E25, E38.

### 2. Is the mirror a copy of the storey's turn, and does it see only its own roots
- **E9's carriers are E3's and E4's turns: exact.** E3 = A2 x A1 has Coxeter polynomial Phi_2 Phi_3; the Phi_2 Phi_3
  part of E9 (dimension 3) vanishes on node 4 and restricts onto all of E3 (same turn), mirrored on the arm A5 (nodes 5
  to 9, Coxeter number 6 = the order of E3's turn; 3 + 6 = 9). The Phi_5 part vanishes on node 5: E4 = A4 against the
  chain A4. In the tick's labels the squared projection on the E3 part is a function of the kind alone (L 1/2, Q 7/6,
  u^c 2/3, d^c 2/3, e^c 0, gluon 2, W 2, X 7/6, singlets 0: the colour and weak part) and on the E4 part likewise (L
  6/5, Q 4/5, u^c 4/5, d^c 6/5, e^c 4/5, singlets 2, forces 0: the ring of five). READING: at E9 the two mirrors are
  the forces (E3) and the generations' ring (E4).
- **The mirror statement** (all six pockets, both orders, and also for the whole polynomial of c_k: E13 Phi_2 Phi_8 = D5,
  E18 Phi_3 Phi_12 = E6, E25 Phi_2 Phi_18 = E7): every p in P is p = (u, 0, w), zero on node k + 1, u on E_k, w on the
  chain A_(h-1); u -> p -> w are bijections ker Phi(c_k) -> P -> ker Phi(c_A) and
      (c_N p)|E_k = c_k u,   (c_N p)|chain = c_A w      (the SAME turn on both halves, not the inverse),
      <p, p>_N = <u, u>_k + <w, w>_A = kappa_m <u, u>_k on the Coxeter plane of exponent m,
      kappa_m = 1 + h u_end(m)^2 / (2 sin^2(pi m / h))
  (u_end(m): entry at the node joined to k + 1 of the unit eigenvector of E_k's adjacency matrix with eigenvalue
  2 cos(pi m / h); by hand, agrees with the exact values to ten digits). Exact: kappa = 3 (plane), 4 (line) for E3 in
  E9; kappa^2 - 5 kappa + 5 = 0, (5 +- sqrt 5)/2, for E4 in E9; kappa^2 - 6 kappa + 7, 3 +- sqrt 2, at E13 (and 3 on the
  Phi_2 line); kappa^2 - 8 kappa + 13, 4 +- sqrt 3, at E18 (3 on the Phi_3 plane); kappa^3 - 15 kappa^2 + 63 kappa - 73
  at E25 (4 on the Phi_2 line); kappa^4 - 34 kappa^3 + 336 kappa^2 - 1294 kappa + 1711 at E38 (3.229, 4.368, 5.924,
  20.479). The constant terms 5, 7, 13, 73, 1711 are the denominators of all squared projections (and 1711^2 = 2927521,
  26^2, 14^2 are CRY-299's determinants). So: **a copy, not a reversed image; not an isometry up to one factor** (one
  factor per Coxeter plane). For a root r of E_k: n(r) = sum_m |r_m|^2 / kappa_m (r_m its part in the plane m).
- **The mirror does not see only its own roots.** Squared projections, mean over own storey / lower storeys / higher:
  E9(E4) 14/15, 11/10, 1; E13 22/35, 26/35, 171/175; E18 41/104, 11/26, 113/182; E25 0.454, 0.523, 0.613; E38 0.353,
  0.401, -. Higher storeys are seen more strongly, not less. The one selective fact: **a mirror misses no root at or
  below its own storey; every blind root lies above it** (zeros by storey: E9/E3 30 at storeys 4 to 8; E9/E4 20 at 5 to
  8; E13 6 at 6, 7, 8; E18 4 at 7, 8; E25 2 at 8; E38 none; both orders). E38 sees all 240, with eight values 370/1711
  to 894/1711. On its own storey no mirror gives one value (E13: 3/7, 4/7, 6/7, 8/7; E18: 3/13, 5/13, 6/13, 10/13).
- By kind and copy (older labels) the projections are order-one fractions with no pattern by kind; by copy the means
  repeat CRY-299 (E13: 5/7, 5/7, 5/7, 11/7; E18: 41, 51, 47, 93 over 104; E38: 679, 716, 679, 514 over 1711).
- **Order of the reflections.** Standard against bipartite: the same multiset of projections for every mirror, but not
  root by root; what is returned on the links differs even as a multiset at E13, E18, E25. In the standard order the
  five e^c have one value on every mirror (0, 4/5, 4/7, 6/13, 30/73, 370/1711); in the bipartite order five. Which root
  gets which number is a property of the order chosen (a put-in to count), the mirror statement above is not.

### 3. Back into E12
- E9's two mirrors return one link only, a null frame f n_1 (180 roots; 60 nothing): light-like, no mass. f_1 = (2/5) Y
  - (1/15) p1 + (1/15) p3 + (1/5) c6 - (1/5) c8 for E4's.
- E13, E18, E25, E38 return four independent link forms, independent also of the body's own four day forms (rank 8
  together). Own time of what comes back (standard order):
      E13: T = (2/7) Y + (2/7) T3 + (13/63) p1 + (17/63) p3 + (2/21)(B-L) + (1/3) c6 + (2/21) c7 - (1/21) c8
      E18: T = (4/13) Y + (4/13) T3 + (17/117) p1 + (53/234) p3 + (1/156)(B-L) + (3/52) c6 + (7/26) c7 + (1/39) c8
      E25: T = (91/657) Y + (2/9) T3 + (7/73) p1 + (52/219) p3 - (245/2628)(B-L) - (47/2628) c6 + (55/657) c7 + (191/657) c8
      E38: T = (35/5133) Y + (130/5133) T3 + (358/15399) p1 + (13/261) p3 + (361/20532)(B-L) + (57/6844) c6 + (49/1711) c7 - (202/5133) c8
  (all f_i in out.txt). Unlike the body's own T (CRY-1734), the mirror's own time has generation terms.
- Sizes, |m^2| over the 128 matter roots: E13 2/147 to 78/49; E18 4/507 to 725/1014; E25 0.0016 to 0.405; E38 0.0012 to
  0.103. Time-like / space-like of 240: 152/82, 156/80, 98/140, 16/224. Through the own mirror: copy 1 (E18) |m^2| 0.008
  to 0.14, copy 2 (E25) 0.006 to 0.10, copies 3, 4 (E38) 0.001 to 0.057: **all order one or below, the same size from
  every mirror, both signs, no order by kind or generation.** Lepton and down differ by charges only. The numbers
  shrink slowly with the height of the mirror (largest |m^2| 1.59, 0.71, 0.41, 0.10): a factor 15, not a hierarchy.
- The part in E12's own Phi_3 plane: order one fractions (E13: up to 73/294), zero for E9's E4 mirror.

### 4. Guide only (nothing chosen by it)
Product of the spectral radii of the turns of E13..E_N (CRY-330): E18 4.88, E25 34.3, E38 1325; there and back 23.8,
1178, 1.75 x 10^6. Between the mirrors of copies 1, 2, 3: one way 7.0 and 38.6 (ln 1.95, 3.65); there and back 49.6 and
1489 (ln 3.90, 7.31); E38 against E18 there and back 7.4 x 10^4 (with lambda_N^d instead: 8.3 x 10^4). Measured
(sims/run1926/pdg, errors from the files): mu/e 206.77, tau/mu 16.818; c/u 589 +- 19, t/c 135.6 +- 0.5, t/u 79909 +-
2600; s/d 19.8 +- 0.3, b/s 45.1 +- 0.4, b/d 891 +- 13 (ln 5.33, 2.82; 6.38, 4.91; 2.98, 3.81). So the distances with the
growth give spreads of the measured SIZE (ln 2 to 11 against ln 3 to 11); the steps grow upward (13 - 6 < 26 - 13),
as for the down quarks and against the leptons and up quarks. t/u against 7.4 or 8.3 x 10^4 is a post hoc closeness
between two readings, quark masses in different schemes: a guide, no more. Step 3's numbers add nothing to it.

## Predictions
Held: P1a, P1b (copy -> storey 6, 7, 8, 8; kinds not told apart), P1d (depends on the numbering), P2a (zero node, same
turn, both orders), P2c (E3 in E9 on the arm A5; the whole polynomial of E_k returns), P2d (not only its own roots;
several values on the own storey; E38 sees all), P3a (generation terms in the returned own time; E9 returns a null
vector on one link), P3b (order one from every mirror), P4 (the size, in logarithm).
**FAILED:** P2b for E9: I said the E4 pocket is an exact mirror image with one factor 2; it is (5 +- sqrt 5)/2 by plane
(node 4 is not an end of the chain 1-3-4-2; the formula itself held everywhere). P1c in part: I guessed no kind has a
storey per place; the five e^c do. Not predicted: that every blind root lies above the mirror's own storey; that at E9
the projections are functions of the tick's kind alone.

## Slips
First run stopped at sympy's nroots (replaced by float eigenvalues, used only for display; the exact polynomial is
printed). One placeholder line (rank with the day forms) was wrong code and was replaced before any result was read.
In out.txt the note '(= 60 x dimension seen through E8)' after the sum of projections is right only at E9. The
ordering '(first colour state listed by sorted T)' is by T, colours not named.

## Limits and what was not done
Only two orders of the reflections; the selection of an order is open. 'Back into E12' is the orthogonal projection:
other readings (the chain's turn as a clock: h = 12, 18, 30 turns to come back; the Salem part acting on what is
returned) were not tried here (runs 1995, 1996 have the Salem part). No amounts, no mass term, no Lean. kappa_m's formula
is by hand and checked, not proved. The tick's own turn in other label frames not tried.

## New relative to which record
- CRY-1753 (the rule n = k mod h): here what returns is shown to be E_k's own turn acting on E_k's own space, the same
  sense, carried on a chain of h - 1 nodes, with the factor per plane; and E9 = E3 + E4 exactly.
- CRY-284, 291, 299, 318 (pockets, zero node, projections by copy): new are the storey of each root against the labels
  (copy = storey 6, 7, 8, 8), the intertwining, kappa_m, that blind roots lie only above, and the return on E12's links.
- CRY-1752 (rings of the tick): the rings of 2, 3 and of 5 are E3 and E4 returned.
- CRY-1734, 1754, 1756: a second place where generation terms enter an own time (the mirror's return), order one.

## View
STRUCTURE: every root has a storey; each storey's turn returns exactly once per h on a chain, as a copy; in the older
labels the storey is the generation. READING: 'each particle has its own mirror' is then true as 'each GENERATION has
the first mirror in which it itself turns' (not each kind), given the numbering of the copies and with copies 3 and 4
sharing E38. But the mirrors do not single out their own roots, and what they return to E12 is order one from all of
them: the mirror alone gives no mass. If the hunch is right the mass is in the distance (the growth between E12 and the
mirror), and the missing piece is a rule that makes a root use the first mirror that holds it and no other. A flat
answer on step 3; the direction it leaves is the distance and the chain.
