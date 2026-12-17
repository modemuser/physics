# Run 2783: the meeting's lights with headings at E12, and one coupling per light

Budget two hours, one round. Built on runs 2781 and 2782 (CRY-NEW-565, CRY-NEW-566, modem.demodulation.meeting).

## Searched first

- `registry.py find`: "null roots E12" (0), "three photons heading" (0), "coupling per photon" (0), "positronium rate"
  (0), "null heading" (1: CRY-NEW-245, run 2448: a light steps along a null heading d of the links, reflected to
  P d = (sum d / 2)(1, 1, 1, 1) - d; opposites radiate two lights back to back, e_j and P e_j), "fine structure
  reading point" (0), "three lights" (CRY-NEW-566), "fine structure" (CRY-NEW-32, CRY-2072, CRY-1985, CRY-1569: the
  walk's fine structure, not alpha's reading).
- `seen.py`: "null E12" (0), "three lights" (CRY-NEW-566, run 2782's notes), "positronium" (CRY-NEW-565, 566, 108),
  "alpha per light" (0), "ortho para" (0).
- Beside it: CRY-NEW-523 (only +-u2 travel without ticking, i.e. T = 0 over the hop's period on 't mod 4'),
  CRY-NEW-545 (radiation's two lights take headings e_j and P e_j from the roots), CRY-NEW-524 (the bracket's
  C: E_a -> E_-a, H -> -H), modem.stack.e12_tick (E12's form G12 = E8 + (1 - J) on the four null links), links.py
  (heading, parity; the default order 'forward then mirror' moves no lone root in space, run 2435/2436).
- New relative to them: the null list read in E12's form (not the observer's T = 0); a light's E8 content from E12's
  form; three null headings on the links' net; one coupling per light.

## The E12 reading, by hand before any code

E12's form on the four links is 1 - J: Q(d) = |d|^2 - (sum d)^2 = -2 sum_{i<k} d_i d_k (always even). Write
T = sum d (the links' time) and x = d . SPACE2 / 2 (raster's space): Q(d) = |x|^2 - (3/4) T^2. A link e_j is null
(T = 1, |x|^2 = 3/4), and so is P e_j. A move with T = 0 and x != 0, the observer's "travels without ticking" of
+-u2 (photon.moves_null), has Q = |x|^2 > 0: SPACELIKE in E12's form.

The whole 12-vector: G12((A, p)) = <A, A> + Q(p). Read the move p as the four-momentum and the root A as the inner
part (E12 = E8 + links): a 12-null state has Q(p) = -<A, A>. For a root, <A, A> = 2: Q(p) = -2, timelike: a body.
A null heading (Q(p) = 0) needs <A, A> = 0, and E8 is definite, so A = 0: weight nought, a Cartan state.

## Predictions (written before the module and the tests ran)

1. Null list, the hop's period move d(a) over a whole period of the link order, every start phase:
   'forward then mirror' (default): every root moves along time only or not at all (run 2435): Q = -12 k^2 or 0:
   NO root is null. 't mod 4': +-u2 have T = 0, x != 0: spacelike, not null; I expect no root null at all.
   So run 2781's "+-u2 the only null movers" is the observer's T = 0, and in E12's form +-u2 is spacelike.
2. Per tick every hop g e_j is along one link: null (or still) for every root: a statement with no content.
3. In the twelve-form reading no root carries a null heading; a light's E8 content is weight nought (Cartan),
   C-odd (H -> -H, bracket.charge_conjugation), so n lights have C = (-1)^n: para (C even) to even, ortho to odd.
4. Headings on the links' net Z^4: the eight place headings {e_j, P e_j} (cube corners) give two lights back to
   back but never three (no three body diagonals of a cube are coplanar). General null d in Z^4 (e.g. (2, 2, -1, 0))
   give three lights at rest, sum K (1, 1, 1, 1): N3(K) > 0 from K = 2 or so. Ortho to three: GREEN (C and
   kinematics), para to two: GREEN, no one light: GREEN (K (1,1,1,1) is timelike).
5. The two-light share of para -> 1: among light outcomes with one alpha per light, 1 - O(alpha^2): green; but the
   119 other root pairs {c, -c} of the zero day carry no alpha and stay: over everything the meeting changes, RED.
6. Dalitz density of three lights counted on the net: flat (the textbook's uniform three-body massless phase space)
   to about 10 per cent at K ~ 20; the count ratio N3/N2 grows like K^2 times arithmetic noise.
7. lambda_p/lambda_o with one alpha per light and phase space only: the textbook's phase-space ratio
   R2/R3 = (pi/2) / (pi^2 M^2 / 32) = 16 / (pi M^2), M = 2 m: 4/pi; times alpha^-1: 163 (alpha = 1/128) or 174.5
   (CODATA). The factor 9 pi / [4 (pi^2 - 9)] is NOT a phase-space ratio: it is phase space times the squared QED
   amplitudes (Pirenne; Ore and Powell's pi^2 - 9 is the integral of their spectrum); the missing factor is
   9 pi^2 / (16 (pi^2 - 9)) = 6.39. 1135: RED; 1114: RED.

   Slip, caught while writing the tests (before any computing): R3 for three massless bodies is pi^2 M^2 / 8, not
   pi^2 M^2 / 32 (integrate cos theta_12 against delta(M - E1 - E2 - E3): R3 = pi^2 int dE1 dE2, the triangle has
   area M^2 / 8). So R2/R3 = 4 / (pi M^2) = 1/(pi m^2): with one alpha per light and phase space only,
   lambda_p/lambda_o = 1/(pi alpha) = 40.7 (alpha = 1/128) or 43.6 (CODATA); the missing factor of the leading order
   is 9 pi^2 / (4 (pi^2 - 9)) = 25.5 (QED's squared amplitudes and spin counting). On the net (covolume sqrt 3 in
   (E, p), E = (sqrt 3 / 2) T; Q even, so a point of Q = 0 stands for 2 delta(Q)): N3(K) ~ (2^3 / 3) R3 with
   M = 2 sqrt 3 K, i.e. 4 pi^2 K^2; per (T1, T2) cell 2 pi^2. Predicted: within 5 per cent at K = 12 (the p-adic
   densities of an indefinite form could move it; then red).

## Tested, and why

Targets first, in `src/python/physics/tests/modem/demodulation/test_meeting_headings.py` (H1 to H6 of the brief), run
red (the module `physics.modem.stack.headings` missing: import error) before a line of it was written. Code: a new
modem module `modem/stack/headings.py` (E12's form on the links, the period move, the null list, a light's content,
null headings on the net and their counts at rest, the Dalitz bands) beside `modem.stack.links`, and a section of
`modem/demodulation/meeting.py` (C of n lights, light outcomes, rate ratio, two-light share). Config: `light_heading`
(ansatz: a light is null in G12 with a null heading, so weight nought) and `coupling_per_light` (put in, switch).

## Results (computed, exact counts; tests: 9 ok, 5 expected failures; sims/run2783/sweep.txt)

THE NULL LIST (E12's form, the hop's move over a whole period, every start):

| order | null | timelike | spacelike | still |
|---|---|---|---|---|
| t mod 4 | 0 | 400 | 456 | 104 |
| forward then mirror (default) | 0 | 1696 | 0 | 224 |
| shifted | 0 | 3392 | 0 | 448 |

+-u2 under 't mod 4': d = (-+15, +-15, -+15, +-15), T = 0, Q = 900: spacelike. So no root is null in E12's form; run
2781's "+-u2 the only null movers" is the observer's T = 0 (photon.moves_null), which E12's form reads as spacelike.
Tick by tick every hop is on one link and null (no content). In G12, a root with a null 12-vector has Q(p) = -2
(a body); a null heading forces <A, A> = 0, A = 0: a light is weight nought, C-odd (bracket: H -> -H).

HYPOTHESIS (A), lights with headings: GREEN for the selection.
- no one light: Q(K(1,1,1,1)) = -12 K^2 != 0. GREEN.
- para to two lights: N_2(K) > 0 at every K (the shell T_1 = 2K; 8 at K = 2^k, the cube corners; 32 at K = 12),
  C(2 lights) = +1. GREEN.
- ortho never to two (C(2) = +1), to three: N_3(12) = 4656 > 0, C(3) = -1. GREEN.
- the places' eight headings e_j, P e_j balance only as 4 opposite pairs, never three: a third light needs other
  null headings of the net, e.g. (2, 2, -1, 0).
- three lights' E8 content: all weight nought, so the day of any number of lights is the zero day and C, not the
  day, fixes the count. No root is null in E12's reading, so lights beyond +-u2 are not other roots.

PHASE SPACE on the net (N_3 against (8/3) R_3 = 4 pi^2 K^2; sweep K = 4..28):
N_3/(4 pi^2 K^2) = 0.65, 0.38, 1.00, 0.97, 0.90, 0.57, 0.76, 0.17, 0.82 (K = 12), ..., 1.28 (K = 28); mean 0.78; least
where K = 5 mod 6 (0.17, 0.11, 0.08 at 11, 17, 23). Dalitz bands flat within ten per cent at K = 18, 24, 27, 28; not
at K = 12 (9.1, 16.0, 15.9). Volume target RED, Dalitz target RED (at the test's K = 12).

HYPOTHESIS (B), one coupling per light: RED for the ratio.
- lambda_p/lambda_o = alpha^2 R_2 / (alpha^3 R_3/m^2) = 1/(pi alpha): 40.7 (1/alpha = 128), 43.6 (CODATA) in the
  continuum; on the net at K = 12: 49.7 and 53.3; over K = 4..28 it runs 24.3 to 510. Target 1135.0 RED; 1114 RED.
- The textbook's 9 pi/(4 (pi^2 - 9)) is NOT a phase-space ratio (the brief said it is): it is phase space times
  QED's squared amplitudes and spin counting; the missing factor is 9 pi^2/(4 (pi^2 - 9)) = 25.5. Which parts here
  are the package's: the null headings, their counts, C of a light, alpha = 1/128 at the reading point; textbook:
  R_2 = pi/2 (the two-light shell's volume, used as is), R_4 (for the four-light correction), the comparison values.
- two-light share of para: among light outcomes 1 - alpha^2 pi^2/3 = 0.99980; over everything the meeting changes
  1.6e-5: the zero day's 119 other root pairs {c, -c} carry no light and no coupling. RED.

## Predictions, held or failed

1. Null list empty under every order: HELD. +-u2 spacelike: HELD.
2. Per tick null for every root: HELD (trivial).
3. Light content weight nought, C-odd, C = (-1)^n: HELD (by hand, checked in code).
4. Cube corners never three, general null headings three from small K: HELD (N_3(2) = 120 > 0 already).
5. Share red over everything, ~1 among lights: HELD.
6. Dalitz flat within 10 per cent at K ~ 20: FAILED (K = 20: 8.0, 13.8, 10.4); volume within 5 per cent at
   K = 12: FAILED (0.82). Not predicted: the deep arithmetic dips at K = 5 mod 6.
7. Ratio about 1/(pi alpha) and red: HELD after the slip (R_3 / 32 -> / 8, corrected before computing).

## Slips

- R_3 written by hand as pi^2 M^2 / 32 in the predictions; it is pi^2 M^2 / 8 (caught before any computing).
- Predicted the missing QED factor as 6.39 (from the wrong R_3); it is 25.5.
- The sweep's first runs used physics-atom's installed package (no PYTHONPATH) and K = 2, 3 (an empty Dalitz band);
  `dalitz_bands` now raises for such K.
- The first expected-failure message gave the swing as 0.32 to 1.68 from even K only; over all K it is 0.08 to 1.68.
- Inherited guards fixed on the way: run 2781's `_pair_sums` returned a mutable dict from a cache (test_cache), and
  run 2782's 1114 line carried a library pi without the paper's mark (math.test_turn).

## Limits

- K, the pair's move on the links, is not fixed by anything: every phase-space number on the net moves with it, and
  the exact null shells make the count arithmetic, not smooth. A smooth phase space needs an average over K or a
  shell of width, both put in.
- The two-light shell's R_2 is the textbook's pi/2: the net's N_2 is a sphere count (8 at powers of 2).
- No squared amplitudes, no spin states (para/ortho read as C = +1, -1), no binding: the rate ratio cannot reach
  1135 from phase space and one coupling per light alone.
- The twelve-form reading (a light null in G12 with a null heading) is an ansatz: the full tick T_j keeps G12 but
  stretches; the modem's restricted tick keeps E8 beside null links that do not pair.
- Weight-nought lights are invisible to the day, so demodulation does not produce them: their count comes from C and
  the headings, not from the day.

## Why the sweep script stays

`sweep.py` sweeps the pair's move K over 4..28 to make `sweep.txt` (the net's three-light count against K, the Dalitz
bands, the rate ratio per K). The physics it calls is in the package (`physics.modem.stack.headings`,
`physics.modem.demodulation.meeting`); the script only loops and writes the table, which is too slow for a test.
