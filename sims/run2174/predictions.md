# run2174: predictions, closed before run.py was written (9 Dec 2026)

Question: which sets of nucleon roots are STATES? Run 2172 (CRY-1920) counted every set: far too many. Here: sets
counted up to the symmetry an observer does not see, and under candidate rules, against the measured adopted levels
(registry/data/iaea_levels.csv, IAEA Live Chart; thresholds from iaea_ground_states.csv).
Labels: the tick's frame, standard order, five places (20 nucleon roots: Z, N <= 10).

Searched first: 'bound states' (6 records, none nuclear: the walk, hydrogen), 'levels below threshold' (0), 'orbit of
clusters' (0), 'states up to symmetry' (0), 'excited' (CRY-1920 only on this subject), 'stabiliser places' (0).
On file: CRY-1898 (systems), CRY-1899 (no exchange pair: at most four), CRY-1900 (pairs of fours: exchange minus
links = 4 or 8), CRY-1910 (sum G^2), CRY-1911, CRY-1919 to CRY-1921. Nothing on orbits, on a state rule, or on levels.

## Rules, fixed here before any count (products among members: -1 a link, +1 an exchange pair, 0 orthogonal)
- R0 every set (CRY-1920), counted in orbits.
- R1 no exchange pair. R2 every member linked to at least one other. R3 lowest |S|^2 of the nuclide only.
- R4 S is a root, twice a root, or in the integer lattice of the five places.
- R5 the least sum G^2 = 6|S|^2 - (3/2)A^2 + (9/2)(N-Z)^2. Inside one nuclide this IS R3; to make it a different
  rule it is read across isobars: only the (Z, N) whose least G^2 is the least of its A has states (then R3's).
- R7 most links. R8 most links, then fewest exchange pairs. R10 R2 and, among those, lowest |S|^2.
- R12 one orthogonal block: all products 0 (no link and no exchange pair).
- R13 fewest orthogonal blocks: the set splits into k blocks, each with all products 0, with k the least any set of
  the nuclide allows. R14 = R13 and exchange pairs - links < 0 (|S|^2 < 2A: the blocks hold each other); a single
  block (k = 1) counts as a state as it is.
- Baseline: 'every nuclide has exactly one state'.
Predicted number of bound states = number of orbits the rule leaves. Measured = 0 if the ground state is above its
lowest break-up threshold, else 1 + levels below it.

## Predictions
1. Measured, A <= 8 (from memory, the table rules): no bound excited state for d, t, He-3, He-4, He-6, He-8, Li-6
   (2186 is above alpha + d at 1474), B-8; exactly one for Li-7 (478), Be-7 (429), Li-8 (981); unbound ground states
   at A = 5, Be-8, and the light exotic ones. For 8 < A <= 16 the counts grow to 5 to 10 near C-12, N-14, O-16. I do
   not know the count of 'none' over A <= 16.
2. The group: pointwise stabiliser of the five places = reflections in the roots perpendicular to all five = the six
   gluons and +-c: S_3 x Z_2, order 12; with S_5 from the movers' reflections the stabiliser is S_5 x S_3 x Z_2,
   order 1440 (Steinberg's theorem, the one step by hand). On the 20 nucleon roots: S_5 on slots, the changer's
   reflection swaps p and n in a slot, the gluons do nothing: S_5 x Z_2, order 240. The tick: a 5-cycle on places
   TIMES the kind exchange (guess, 60 per cent: it shifts even and odd ticks); its square a pure 5-cycle.
   Particle-hole: (Z, N) and (10 - Z, 10 - N) have the same orbits and levels shifted (the sum of all 20 is a
   multiple of s5). So O-16 = He-4's scheme, C-12 = Be-8's, Ne-20 one set: a failure against Ne-20's 2+ expected.
   Orbits R0: d 3 (one a level); t at least 5; He-4 some tens (guess 25 to 40).
3. Rules: R1: d 2, t 2, He-4 2, nothing for A >= 5 (CRY-1899). R2: d 1, t 1 (the 30 with two links), He-4 3 to 6,
   closed four NOT among them. R3: d 1, t 2, He-4 2 or 3. R4: d 1 or 2; t and every odd A with N - Z = 1: NONE (a
   place-lattice vector has N = Z and A even; a root has A <= 2); He-4 a few. R5: only N = Z or |N - Z| = 1 survive:
   fails He-6, He-8, Li-8. R12: d, t, He-3, He-4 exactly ONE each (the 60, the t with n on disjoint slots and p
   sharing a place with each, the closed four) and nothing for A >= 5. R13/R14: Be-8 has NO state under R14 (two
   fours have exchange - links = 4 or 8 > 0, CRY-1900) as measured; A = 5 as four-plus-one has exchange - links
   >= 0, but a three-plus-two split may come out negative: I do not know; Li-6: I guess some orbits survive R14.
   Overall: no rule gives the measured count for every nuclide with A <= 8. Because the measured table for A <= 8
   is almost all 0 or 1, the baseline 'one state' will be hard to beat; I expect R12 + R14 to do best on the
   bound ones and every rule to fail on which nuclei are unbound (H-4.., He-5, Li-5).
4. First excited energies against Delta|S|^2: weak; |rank correlation| < 0.4; no single unit (the measured 2+
   energies of light even-even nuclei spread from 1.6 to 7 MeV and the ladder's step is always 2 for R0).
5. Spin: no candidate dimension (orbit size, multiplicity of the sum S, ring orbit, S_5 irreducible parts) hits
   2J + 1 above its shuffled null. Orbit sizes are divisors of 240, mostly 30 to 240; ground 2J + 1 is 1 to 6.
