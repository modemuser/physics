# run2159: predictions, closed before run.py was written (9 Dec 2026)

Searched first (registry.py find / seen.py): 'closed four capacity', 'eight places closure', 'oscillator tetrahedral',
'magic oscillator movers'. On file: CRY-1834 (eight places, sorting), CRY-1867 (three-fillers, brackets E6/E7/E8, grading),
CRY-1868 (series = roots named by up to three of n places; readings A and B), CRY-1874 (capacity on five: 10 fours at
most twice a root, 15 at most three times; the stop at fourteen is a beam pile's), CRY-1871 (184 open). Not on file:
closed fours or capacity on six, seven, eight places; the oscillator numbers 2, 8, 20, 40, 70, 112 as any count on places
(0 hits for 'oscillator tetrahedral' outside the source note in CRY-1870's neighbourhood).

By hand, A8 picture (h_i = e_i - e_9; three-filler T_ijk = e_i+e_j+e_k - c/3; six-filler leaving a, b empty
S_ab = c/3 - e_a - e_b - e_9), all to be asserted by enumeration:

P1. Classes of m-subsets of the eight under what keeps both the day sum f and sigma (S5 x S3): (a, b) = (how many of the
    five, how many of the three added): 3, 4, 4, 4, 3, 2, 1 classes for m = 2..8. Under the tick alone (W^2, order 15 on
    the eight) more orbits; number not predicted.
P2. Roots named within m places: C(m,1) places, C(m,2) six-fillers, C(m,3) three-fillers (and opposites): the series.
    sigma(T_ijk) = 1 - (number of added places in ijk), sigma(S_ab) = (added in ab) - 1, sigma(place) = 0 or -1: so the
    sign of sigma does NOT name a kind once an added place is in the name (sigma = 0 occurs). Kind by grade does.
P3. Roots that fill exactly three of the m places and are against none (run 2156's definition, on a subset):
    m = 2: 0; 3: 16 (1 + 10 six-fillers + 5 places outside); 4: 20 (4 + 16); 5: 20 (10 + 10); 6: 20; 7: 35; 8: 56.
P4. Closed fours (four roots of grades 1, 2, sum = twice a place): the grade forces two three-fillers and two six-fillers
    (1+1+2+2 = 6); orthogonal ones are T_xjk, T_xlm, S_ab, S_cd with {j,k,l,m} = {a,b,c,d}, the two matchings different:
    6 m C(m-1, 4) = 0, 0, 0, 30, 180, 630, 1680 for m = 2..8. No closed four below five places on named roots.
    Fours that are not orthogonal two by two: do not know whether any exist.
P5. Capacity by closed fours: the six-fillers are the scarce kind (C(m,2) against C(m,3)), so fours <= cap C(m,2) / 2.
    Guess: attained. Once a root: 5, 7, 10, 14 fours on 5, 6, 7, 8 places = 10, 14, 20, 28 of a kind; twice: 10, 15, 21,
    28 fours = 20, 30, 42, 56 of a kind. (Not sure the bound is attained at once-a-root on five: guess yes.)
    So capacity by closed fours grows like m^2, the series like m^3: I expect it to give NEITHER reading's column
    (not 28 at five once or twice; not 50, 82, 126 anywhere), but 28 at eight places once a root, and 20 at five twice.
    Plain counting gives cap x (number of roots of the kind): the series itself only if places, both grades and
    opposites are all counted as holders, i.e. reading (B) by definition.
P6. Oscillator: n(n+1)(n+2)/3 = n(n^2+5)/3 + n(n-1) identically; the roots named by up to three of n places TOGETHER WITH
    the n(n-1) movers within them are the roots supported on n+1 of the nine indices: n(n+1) + 2 C(n+1, 3). So
    2, 8, 20, 40, 70, 112, 168, 240 for n = 1..8, for every subset: the oscillator's eighth number is all 240 roots.
    Under brackets these close to 2, 8, 20, 40, 72, 126, 240, 240: for n <= 4 they are closed already (A1, A2+A1, A4, D5:
    the root systems E2?, E3, E4, E5), from n = 5 not (disjoint triples add). So measured 2, 8, 20 = roots of A1, A2+A1, A4.
    Also series(n) = osc(n-1) + 2n (the textbook's lowered orbital of 2n states <-> the n places with opposites).
P7. Verdict expected: no count here derives a closure; (A) is not supported by capacity on subsets (its 28 at five was
    the beam's 14 of 15); (B) remains a definition-count; the oscillator count is a new exact relative of (B).
Do not know: orbits under W^2; whether non-orthogonal fours exist; whether the once-a-root bounds are attained.
