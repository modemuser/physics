# run2137 lab notes: Pauli's principle as E8's alternating sign

(BRIEF.md beside this file is the brief; not changed.)

## Searched first (7 Dec)
- `registry.py find Pauli exclusion antisymmetric`, `find alternating sign Weyl determinant`, `find Slater Vandermonde
  fermion`, `find anticommute extraspecial Pauli`, `find Frenkel-Kac cocycle commutator`, `find mod 2 Pauli roots
  anticommute`, `find Clifford pairwise anticommuting roots`: 0 records each (the half-of-words match is strict).
- `seen.py Pauli`, `seen.py exchange sign`, and a grep of the registry for anticommut / (-1)^<a,b>:
  - CRY-162 (Cl(10) Jordan-Wigner on C^32 put in, c^dag^2 = 0, {0,1} occupations; the Pauli box, "second fill").
  - CRY-238 (our Pauli hunch: pairs in copy1 have pair8 in {0,1}; 2a is never an E8 root; tied to CRY-162).
  - CRY-772, CRY-785 (Lean): the exchange sign of two WALKERS is not forced by the walk; with the same value of the
    second factor the pair is the singlet, sign -1 ("same second factor" put in).
  - CRY-1182 (Lean): Frenkel-Kac eps(a,b) bimultiplicative, eps(a,b) eps(b,a) = (-1)^<a,b>, 2-cocycle.
  - CRY-1021 (Lean): the same sign on Z^12: the four links' shifts anticommute.
  - CRY-1186, CRY-962 (old map HL-58): exchange signs of the bracket's Yukawa tensor; Frenkel-Kac constants pass
    all Jacobi checks; the sign of a contact coupling is put in.
  - CRY-311, CRY-319, CRY-363: the Weil / Clifford group of E8 is N_SO(16)(2^{1+8}_+), 16 x 16 real representation;
    E10's has "496 skew Paulis". So E8/2E8 as an extraspecial (Pauli) group is on the map.
  - MAT-007, QUA-102 (old map, open): why only unlike things meet; what two like bodies do.
  - run 2136 (read only): its coordinator's note holds exactly: a meeting at product +1 leaves b' = -a', at -1
    a' = b' = a + b; product +-2, barred. A pair just met is reopened after one tick by any third meeting.
  - Not found: any record that the X2 meeting condition is the odd commutator sign, or that a meeting sends the
    mod-2 classes (A, B) to (A+B, A+B), or a largest set of mutually meetable chronons. Not found is not absent.

## Tested
Coordinator's notes checked first (below, under Results). Then:
- A (exact_facts.py): the exact facts the sign question rests on (moves graph, stabilisers, mod 2, cliques, the
  twisted group algebra of E8/2E8).
- B, test 1 (routes.py): labelled chronons, a route = a sequence of single meetings (X2). Exchange (a, b, c..) ->
  (b, a, c..) with the third parties back where they were (strict) or anywhere (loose). For three chronons all
  ordered starts up to E8's Weyl group (a fixed; b one per product class; c all 240), all routes up to the closure of
  the reachable set with parities; for four chronons a sample, routes up to L = 8.
- C, tests 2 and 3 (amplitudes.py): ticks of matchings (maximal, as run 2133; or all matchings including none),
  amplitude A_T(C) = sum over routes of T ticks ending at configuration C of the route's sign, both conventions.
  Antisymmetry under the swap of labels 1, 2; vanishing on equal (and opposite) configurations; and the start put
  in antisymmetric, for comparison.

## Predicted (before running)
BRIEF.md, verbatim:
1: every exchange route has odd length (sign −1): not certain; parity of routes in a Coxeter group is fixed by
   the element, so it holds iff the exchange is one element of odd length — check.
2: yes, walls cancel (textbook).
3: not predicted with confidence; this is where the hunch stands or falls.

Coordinator's, verbatim: with the per-reflection convention a meeting has sign +1 and nothing antisymmetric can
come out by itself; with the per-meeting convention antisymmetry of an exchange requires the exchange to be realised
only by routes with an odd number of meetings, which I expect to FAIL for some routes (low confidence); test 3
(antisymmetry by itself) not predicted.

Mine (by hand, before any computation):
- The X2 rule reads only the states, never the labels, so the one-tick operator U on labelled configurations
  commutes with every permutation of labels. Then for any sign that is label-blind (per meeting, per reflection, or
  any function of the states), A_T = U^T psi_0 has the exchange symmetry of the start psi_0 and no other: a start
  with two equal chronons stays symmetric in them for ever, and antisymmetry comes out only if put in at the start,
  or if U^T annihilates the symmetric part. With the per-reflection sign (all +1) U^T is a nonnegative matrix, so
  the symmetric part of U^T delta is nonzero whenever any route exists: antisymmetry cannot come by itself. With the
  per-meeting sign at fixed numbers of meetings the same holds; with ticks of mixed numbers of meetings it is a
  computation (expected: does not vanish).
- Test 1: a chronon's moves go to roots at product +1; that graph has triangles, so I expect exchange routes of
  BOTH parities for three chronons wherever an exchange is reachable at all (the per-meeting sign of an exchange
  not fixed). Whether three chronons can exchange at all with the third back home: not predicted.
- Test 2: no cancellation on equal configurations in the route sum: meetings never use the reflections that fix a
  state (those are by roots orthogonal to it, and orthogonal chronons do not meet). The textbook cancellation of
  Weyl's alternating sum needs a sum over group ELEMENTS, each once, which the meetings do not make.
- A4/A5/A6 (written before running A): meetable <=> (-1)^<a,b> = -1 is immediate; I expect the largest mutually
  meetable set to be 9 (the bound 2m + 1 for anticommuting elements of an extraspecial group 2^{1+2m}, m = 4),
  and the Clifford modes to come out exactly.

## Results (7 Dec; everything exact integers; total runtime about 4 minutes)

Files: `e8tab.py` (tables), `exact_facts.py` -> `exact_facts.json` (A), `routes.py` -> `routes_n3.json`,
`routes_more.json` / `routes_more.out` (test 1), `chronon_parity.py` -> `chronon_parity.json` (note 3),
`odd_loop.py` -> `odd_loop.json` (the three-meeting loop, the 8-cliques), `amplitudes.py` -> `amplitudes.json`
(tests 2, 3), `progress.json`, `dashboard.html` (`dashboard.py`).

### The coordinator's notes, checked
1. Holds. Per reflection, a meeting carries (-1)^2 = +1 and every route has sign +1 (equivalently the product over
   chronons of (-1)^(own meetings) = (-1)^(2M) = +1). Per meeting, a route of M meetings carries (-1)^M. The
   structure does not pick either: X2 applies two reflections and says nothing about a sign. Both carried below.
2. Holds (run 2136's check, redone here on all 26 880 ordered meetable pairs: equal after a meeting at -1,
   opposite after +1; each chronon moves to a root at product +1 with its old state). Exchange is defined here on
   LABELLED chronons: chronon k keeps its label through every meeting; exchange of 0 and 1 means the configuration
   (r_0, r_1, r_2, ...) -> (r_1, r_0, r_2, ...) with the third parties back where they started (strict). Identities
   are never read from states.
3. Holds as stated, and decides less than hoped: eps(w) is a homomorphism, but a chronon's net element is not fixed
   by its start and end state. Exact: each root is orthogonal to 126 roots, so 63 reflections fix it (W(E7)); the
   elements w with w a = b form a coset with both parities. The graph of a chronon's moves (roots joined at product
   +1) has degree 56, 60 480 triangles, is connected, and every ordered pair of roots is joined by walks of both
   parities (length <= 6). So "the parity of a -> b" is not a function of (a, b) in E8. It IS fixed inside an A2
   (the moves there are the hexagon, a 6-cycle, bipartite): see test 1.

### Test 1: exchange routes (single meetings)
- Three chronons, every ordered start up to W(E8) (a fixed; b one per product class; all 240 c), all routes to the
  closure (at most 73 configurations reached): the exchange is reachable only when the three live in one A2:
  for <a,b> = +-1 only when c = +-a or +-b (4 of 240 c each); for b = -a whenever c meets a (112 of 240); for
  <a,b> = 0 never; for b = a trivially (no meeting), and by an odd route for the 112 c that meet a.
  **Wherever an exchange is reachable, routes of BOTH parities reach it.** Shortest: <a,b> = +-1: odd 3, even 6;
  b = -a: even 6, odd 9; b = a: even 0, odd 3.
  Example (a = -theta, b = -theta + a_8 at <a,b> = +1, c = a; simple-root coordinates in routes_n3.json):
  odd route of 3 meetings (1,2), (0,1), (1,2); even route of 6 meetings (0,1), (1,2), (0,1), (1,2), (0,2), (1,2).
- Four chronons (3000 random + 3000 structured starts, routes up to 10 meetings) and five (600 + 600, up to 8):
  in every four-chronon start where an exchange was reached, both parities were reached. For five, 129 starts
  reached it at even length only within the cap of 8; eight of them rerun to 12 all have an odd route at 9 (6 + 3).
  No start reached an exchange by odd routes only. Exchanges with <a,b> = 0 do occur from four chronons on.
- The reason, exact (odd_loop.py, all 26 880 + 26 880 cases): **(a, a, c) and (a, -a, c) with <a,c> = +-1 come
  back to themselves after the three meetings (0,2), (1,2), (0,1).** Every meeting at -1 makes an equal pair and
  every meeting at +1 an opposite pair, so odd loops are everywhere: the per-meeting sign is not a function of the
  configuration, and no exchange has a fixed per-meeting sign once a third meets a pair. By hand, e.g. <a,c> = -1:
  (a,a,c) -> (a+c, a, a+c) -> (a+c, -c, c) -> (a, a, c).
- Per chronon (its own reflections, note 3; chronon_parity.json): three chronons: each chronon's own parity at the
  exchange is fixed (A2's hexagon): the two exchanged chronons are both odd for <a,b> = +1 and for b = -a, both even
  for <a,b> = -1 and b = a; the third is even. Four chronons (120 starts, L <= 8): own parities of the two exchanged
  chronons both 0 or both 1, and both occur for the same start in 73 of 120 (not fixed). In every case seen the
  exchanged pair's own signs are EQUAL, so their product, the pair's sign under exchange in this convention, is +1:
  symmetric, never antisymmetric (seen, not proven beyond three chronons).

### Test 2: walls
- Textbook, trivially true and not useful here: every root of E8 is on a wall (fixed by 63 reflections), so Weyl's
  alternating sum over the whole group vanishes for a single root.
- The route sums do not realise it. Meetings never use the reflections that fix a state (those are by roots
  orthogonal to it, and orthogonal chronons do not meet). Equal configurations carry amplitude under both
  conventions: e.g. start (a, a, c), all matchings, T = 8: per reflection 1085 of 6561 (all +); per meeting |.| 401
  of 3245 with signed sum 221; four chronons (equal pair + two), T = 6: per meeting signed sum on the equal diagonal
  -1791 (of |.| 3293). Partial cancellation, never zero. The brief's prediction 2 fails for route sums.

### Test 3: antisymmetry by itself? No: only if put in.
- Exact, by hand, checked in every run: X2 reads states, never labels, so the tick operator U commutes with every
  permutation of labels (A_T[sigma psi_0] = sigma A_T[psi_0] held exactly in all 36 runs: 9 starts x {maximal, all
  matchings} x {per meeting, per reflection}). Hence A_T = U^T psi_0 has exactly the exchange symmetry of psi_0.
  Any label-blind sign (per meeting, per reflection, any function of the states, e.g. Tits lift signs) keeps this.
- Computed: no unsymmetrised start gave sym = |A + sigma A| = 0; a start with two equal chronons stays purely
  SYMMETRIC in them for ever (anti = 0 in every run): the opposite of Pauli.
- Put in (psi_0 = delta_C0 - delta_sigmaC0): A stays antisymmetric and zero on the equal diagonal at every T (all
  runs). That is the Slater determinant put in by hand, not found.

### Where the sign does live in E8 (part A; a lead, not a Pauli result of the route sums)
- Exact: two chronons may meet iff (-1)^<a,b> = -1, the commutator sign of E8's lattice operators (Frenkel-Kac,
  eps(a,b) eps(b,a) = (-1)^<a,b>, cocycle-independent; CRY-1182 has it in Lean). Mod 2E8 the 240 roots fall in 120
  classes {a, -a}; after a meeting BOTH chronons sit in the class of a + b (the product of the two anticommuting
  "Paulis" of 2^{1+8}_+, which then commute: barred).
- A largest set of chronons that may all meet each other has 8 (not 9 as I predicted: the 9th anticommuting element
  of the extraspecial group squares to +1 and is no root); 8640 such sets of classes; Gram I + J up to signs.
- In the twisted group algebra of E8/2E8 (256 x 256 regular representation, exact) the 8 operators e_g square to -1
  and anticommute pairwise: Cl(0,8) = M_16(R) (the 16 of CRY-319). With one i (CRY-857), c_k = (Gamma_2k +
  i Gamma_2k+1)/2, Gamma = i e_g: c_k^2 = 0 and {c_j, c_k^dag} = delta_jk exactly: four fermion modes, Pauli's
  exclusion in CAR form. Put in: carrying chronons as the lattice's operators rather than states; the choice of 8
  and the pairing into modes; the i. Compare CRY-162, where Cl(10) on C^32 is put in by Jordan-Wigner: here the
  anticommutation comes from E8's own sign. Run 2133's "body of four" (all mutual products +-1) is 4 mutually
  anticommuting generators, two such modes (a reading).

### Labels
Textbook: det s = -1, eps(w), Weyl's alternating sum, walls, the Frenkel-Kac commutator sign, extraspecial 2^{1+8}_+,
Cl(0,8) = M_16(R), CAR from Clifford generators, the 2m+1 bound. Known, our reading: meetable = anticommuting;
mod 2 a meeting is (A, B) -> (AB, AB); a body of four = two modes. New to us: the three-meeting loop and with it
that the per-meeting sign of a configuration or exchange is not defined; the exchange in three chronons only within
an A2; the equivariance argument closing test 3 for every label-blind sign; 8 (not 9) mutually meetable, 8640 sets.

### Predictions, plainly
- Brief 1 (every exchange route odd): FAILED. Both parities wherever an exchange exists (exact for three
  chronons; four and five within caps), because of the exact three-meeting loop.
- Brief 2 (walls cancel): FAILED for the route sums (holds only for the textbook sum over group elements).
- Brief 3: answered: antisymmetry does not come out by itself; it stays only if put in (exact argument + runs).
- Coordinator's: per reflection +1, nothing antisymmetric by itself: HELD. Per meeting, exchange fails to be odd for
  some routes: HELD (for all reachable exchanges, not just some).
- Mine: equivariance and test 3: held; both parities: held; no wall cancellation: held; largest mutually meetable
  set 9: FAILED (8).

## Slips
- First four-chronon test ran routes to closure and did not finish in 2 minutes (the reachable set from four
  generic roots is large); stopped, rerun with caps (L = 10 for four, 8 for five).
- chronon_parity.py at 300 four-chronon starts and L = 10 timed out at 115 s; cut to 120 starts and L = 8.
- amplitudes.py's diagonal measure looks only at labels 0, 1; equal pairs among other labels are not counted there.

## Limits
- Four and five chronons: samples with caps on the route length, not closures; "both parities" is exact only for
  three chronons and for every start with an equal/opposite pair and a meetable third (the loop lemma).
- Test 3's sums use ticks of matchings with equal weight per branch (no amplitudes from the walk, no phases); the
  equivariance argument covers any label-blind weight, but not weights that read labels (none comes from X2).
- The Clifford lead uses the twisted group algebra as the chronons' operators: a choice, not something X2 does.

## Lean candidates
(i) the three-meeting loop on all roots; (ii) meetable <=> odd commutator sign, and the mod-2 class after a meeting;
(iii) S_n-equivariance of X2 and its corollary (exchange symmetry of U^T psi_0 = that of psi_0); (iv) the eight
mutually anticommuting operators and CAR on E8/2E8 (finite, decidable); (v) in an A2 a chronon's own parity is fixed.
