# run2144: E8's own addition as a Life rule on the plate (7 Dec)

And: the order in which pixels are calculated must not matter.

Kinds: [exact] exact integers, every case enumerated or an exact count; [computed] a simulation with seeds (the arithmetic
is still exact integers); [by hand]; [reading]. Words: pixel, the plate, root, chronon (a root with its opposite).

## The rule and the run's choices
Square plate, periodic, one global tick. A pixel holds the zero vector (empty) or one E8 root. For every pixel at once,
from the old plate:

    s_x = sum of S_y over the neighbours y of x,        S'_x = s_x if <s_x, s_x> = 2,  else 0.

From the structure: E8's lattice addition and its form (a sum is a root iff its norm is 2). The run's choices, all of them:
1. the neighbourhood (all four run: N4 = four nearest; N4+ = those and the pixel itself; N8 = eight; N8+ = eight and itself);
2. "otherwise empty" (a sum that is not a root leaves nothing; nothing else was tried);
3. the square plate with periodic edges, sizes 32 and 64 as briefed (60 and 48 added as a check, see Slips/Limits);
4. the starts (one root, two roots, random soups with roots drawn uniformly from the 240, small seeds).
No tick, no frame map, no link layout, no partition is used.

## Searched first
The coordinator: `registry.py find` / `seen.py` for game of life, cellular automaton, sum of neighbours is a root: nothing
on file as a rule; run 2133 (CRY-1805) has creation alone (x 3/2 a tick) and two-in-one-out (halving). Mine:
- `registry.py find game of life`, `find cellular automaton`, `find still life oscillator glider`;
  `seen.py parity rule replicat`, `seen.py sum of neighbours is a root`; grep of the registry for Fredkin, parity rule.
- Fredkin appears only as the three-bit GATE (CRY-067, CRY-115, CRY-423, CRY-429 to 431; WAL-143): reversible computation
  targets, not a plate rule. No record of Fredkin's parity rule or of a Life-like rule.
- MAT-127 (old map): "neighbours' sum minus own amount" on the NODES of the diagram (the reflections fired by colour),
  root count = gates x clock. A sum over neighbours, but of the diagram, not of a plate; not this rule.
- CRY-1619: k roots with every product -1 have a sum of norm k(3 - k): two make a root, three a vector of no length.
  Reproduced inside the table below (it is why three mutually meeting roots die).
- BOT-160 ("odd loops tick, even loops remember"): a different machine; not used.
- H-074 ('t Hooft's cellular automaton, hollow diamond): named, not read, not tested here.
Published relatives (named, not read): Conway's Life (B3/S23); Fredkin's parity rule (new state = parity of the neighbour
count; every pattern is copied after 2^n ticks); 't Hooft's cellular automaton interpretation (H-074).

## Tested
`addition.py` (the table), `run_main.py` (W, lone root, pairs, crossings, what is kept, update order, reversibility, soups,
frames), `zoo.py` (finite seeds, wallpapers on small tori, long soups, one-root soups), a short check at the end
(`checks.out`). Library `life.py`. Measures (1) to (7) of the brief; details with each result.

## Predicted
`predictions.md`, written before any script ran: the coordinator's five sentences verbatim and mine, P1 to P11.

## Runtime
addition 2.3 s; W 0.1; lone 1.1; order 0.1; kept 0.3; pairs 8; crossings 20; reversibility 52; soups 35; frames 0.5;
long soups 14; wallpapers 42; finite zoo 162; last check about 20. About six minutes in all. One round; pairs and
crossings were run twice (second time with better measures, same rule; see Slips).
`dashboard.html` reads `progress.js` (same content as `progress.json`); `play.html` plays two lone roots and three soups
from `frames.js`; numbers in `results.json`; raw output in `*.out`.

## Results

### 0. The tick drops out [exact + computed]
W is linear and keeps every product, so W(sum) = sum of W and a root stays a root. With the rule "new state = W applied
to the result", state_W(t) = W^t state(t): confirmed pixel for pixel, 60 ticks, L = 32, all four neighbourhoods. In the
frame that turns with the tick the two rules are one. Said once; dropped from here on.

### 1. E8's addition: birth and death [exact]
R_k = number of ordered k-tuples of roots whose sum is a root, Z_k = whose sum is zero. Exact for every k = 1..9 (the
count of tuples with a given sum is invariant under E8's Weyl group, so it is convolved on dominant vectors only;
checked against direct enumeration for k <= 3, all 13,824,000 triples, and a sample of 10^6 for k = 4..9).

| k | sum is a root R_k | share | sum is zero Z_k | share | neither (share) |
|---|---|---|---|---|---|
| 1 | 240 | 1 | 0 | 0 | 0 |
| 2 | 13,440 | 7/30 = 0.23333 | 240 | 1/240 = 4.17e-3 | 0.76250 |
| 3 | 1,260,720 | 1751/19200 = 0.09120 | 13,440 | 9.72e-4 | 0.90783 |
| 4 | 137,813,760 | 0.04154 | 1,260,720 | 3.80e-4 | 0.95808 |
| 5 | 17,141,798,400 | 0.02153 | 137,813,760 | 1.73e-4 | 0.97830 |
| 6 | 2,336,327,078,400 | 0.01223 | 17,141,798,400 | 8.97e-5 | 0.98769 |
| 7 | 341,350,907,713,200 | 0.00744 | 2,336,327,078,400 | 5.09e-5 | 0.99251 |
| 8 | 52,662,239,747,443,200 | 0.00478 | 341,350,907,713,200 | 3.10e-5 | 0.99519 |
| 9 | 8,487,669,918,847,875,840 | 0.00321 | 52,662,239,747,443,200 | 1.99e-5 | 0.99677 |

- a + b is a root iff <a, b> = -1 (56 of the 240 partners of a root); zero iff <a, b> = -2 (b = -a). [exact, all 57,600]
- Z_k = R_(k-1) [exact; by hand: a sum is zero iff the first k - 1 add to minus the last].
- Every occupied count m >= 1 allows a birth; none is excluded. With empties, a neighbourhood with m occupied pixels of n
  has C(n, m) 240^m configurations, C(n, m) R_m of them give a root: the shares by m are the column above. Over all 241^n
  configurations the share that gives a root is 0.04237 (N4), 0.02195 (N4+), 0.00487 (N8), 0.00327 (N8+).
- So birth is easy for one neighbour (certain), and falls to 23, 9, 4, 2, 1.2, 0.7, 0.5, 0.3 per cent for 2..9.
  Death is the rule's default: anything that is not a root. A pixel never "survives": it is re-made or not.

### 2. Three exact facts that shape everything else
- **Gram only** [by hand; computed check]: every later state is an integer combination of the seed's roots and the rule
  only asks for norms, so a seed's whole history depends only on the Gram matrix of its roots. Checked: two triples with
  equal Gram matrices and no root in common give the same occupied pictures for 20 ticks, all four neighbourhoods. The
  rule commutes with all of E8's Weyl group, with -1, with shifts and with the square's symmetries [computed check].
- **Nothing finite stays finite-sized** [by hand; confirmed on 225,029 seeds]: take the top row of any finite pattern and
  its leftmost pixel x. The pixel above it (N4, N4+), or above and to the left (N8, N8+), has exactly one occupied
  neighbour, x; so it is born with x's root. Hence on the unbounded plate the bounding box of EVERY finite pattern
  grows by exactly one pixel a tick on all four sides, in all four neighbourhoods. No finite pattern dies, stays, blinks
  in place, or travels.
- **One root alone is a two-state rule** [exact]: with only r (and empties), s_x = n r, a root iff n = 1: "born iff
  exactly one occupied neighbour". With r and -r: iff (number of r) - (number of -r) = +-1.

### 3. A lone root (measure 1) [exact; L = 160, 64 ticks, no wrap]
- Speed: the half-width is exactly t at every tick, all four neighbourhoods: one pixel a tick.
- N4: identical to Fredkin's parity rule for all 64 ticks; population 4^(number of ones in t written in twos):
  1, 4, 4, 16, 4, 16, 16, 64, 4, ...; at t = 2^n exactly four copies of the root at distance 2^n along the axes.
- N4+: differs from the parity rule at tick 2; population 5, 4, 20, 4, 20, 16, 80, 4, ... (5 x 4^(ones - 1) at odd t,
  4^ones at even t); at t = 2^n four copies on the axes (the parity rule would keep five).
- N8: differs from parity at tick 2; 8, 4, 32, 4, 32, 16, 128, 4, ...; at t = 2^n four copies at the DIAGONAL corners
  (+-2^n, +-2^n) (the parity rule has eight). N8+: 9, 4, 36, 4, ...; the same four diagonal copies.
- Only the one root is ever in use. The rule is exactly the "one neighbour" rule (checked pixel for pixel).
- On a torus of side 2^m a lone root dies at tick 2^(m-1) (L = 32: tick 16; L = 64: tick 32; all four), because the four
  copies land on one pixel. L = 60: N4, N4+ die at tick 32; N8, N8+ enter a cycle of period 60. L = 48: N8, N8+ period 16.

### 4. Two roots (measure 2) [exact; L = 96, 32 ticks]
Classes by <a, b>; "sum" = the two evolved alone and added. Full table in `main3.out`, `results.json: pairs`.
- Only <a, b> = -1 makes a new root: a + b appears where one a and one b arrive together (first at the first shared
  pixel); the roots in use are a, b, a + b (3). For 0, +1, +2 the only roots ever in use are a and b (2; 1 for b = a);
  for -2 the two cancel where they arrive together (0 = empty).
- Fusion (-1) and annihilation (-2) are the LINEAR outcomes (the sum is itself a root, or zero). Products 0, +1, +2 kill:
  a pixel reached by both is emptied, where the sum would hold a + b (not a root).
- 0, +1, +2 give the same pictures as each other in every case run (the pattern only asks whether m a + n b is a root).
- N4, odd distance (1, 3; also 17): the two never interact at all, for every product: populations equal the two alone
  (2048 at t = 31), no difference in 32 (48) ticks. N4 at even L is two independent plates, the two colours of the
  checkerboard (new colour-0 pixels are blind to old colour-0 pixels; checked).
- N4, distance 2: population at t = 31 is 1056 (1072 for -1) against 2048 for the two alone: about half is lost.
- N8, distance 1, products 0, +1, +2: 420 at t = 31 against 4096; -1: 256; -2: 972. Nothing passes; nothing bound forms
  (it cannot: section 2).

### 5. Soups (measure 3) [computed; L = 32, 64; densities 1, 2, 5, 10, 20, 50, 100 per cent; 3 seeds; 500 ticks; 168 runs]
- No soup settles and none enters a cycle within 500 ticks; 164 of 168 are still active at tick 500. The four that die
  are all L = 32 at 100 per cent: N8 one seed of three, N8+ all three, at tick 17 (first tick leaves 1 to 5 roots on the
  plate; each then dies at tick 16 of its own life, the torus effect of section 3). At L = 64 nothing dies.
- 100 per cent start: the share after ONE tick is the table's R_n / 240^n: 0.040 to 0.048 (N4; exact 0.0415), 0.019 to
  0.023 (N4+; 0.0215), 0.005 to 0.007 (N8; 0.0048), 0.003 to 0.004 (N8+; 0.0032). It then grows back.
- Every density ends at ONE share for a neighbourhood (mean of the last 200 ticks, L = 64):

| | N4 | N4+ | N8 | N8+ |
|---|---|---|---|---|
| occupied share | 0.338 | 0.3066 | 0.2287 | 0.2125 |
| births = deaths per pixel per tick | 0.2235 | 0.2500 | 0.1910 | 0.2023 |
| the one-root rule alone (L = 60) | 0.3375 | 0.3065 | 0.2282 | 0.2127 |
| mean field with the table's shares | 0.425 | 0.382 | 0.447 / 0.133 (period 2) | 0.437 / 0.106 |

  Births and deaths balance to four digits. The share is that of the one-root rule ("exactly one neighbour"), not the
  mean field's; with r and -r mixed it is 0.365, 0.337, 0.270, 0.276.
- **The roots die out** [computed; not predicted]: roots in use fall steadily. L = 64, 10 per cent, N4: 199 at the
  start, 169 at t = 20, 104 at 100, 39 at 500, 19 at 1000, 13 at 2000. N8: 199, 102, 58, 12, 3, 3. From 100 per cent
  (N8, L = 60): 14 roots survive the first tick, 7 at 500, ONE at 2000 (share of the top root 1.00). At late times a root
  and its opposite are never both in use. [reading] The soup is patches each holding one root; where patches of different
  roots touch, the sums are mostly not roots (76 per cent of pairs of roots add to neither a root nor zero), and the
  patches coarsen like competing species (fusions add a few new roots early: 14 to 18 in one run, then down); 32 per cent (N4) of occupied pixels hold the same root two ticks later.
- Period of the final state: none found (no state repeated in 500 ticks, nor in 2000 ticks in the eight long runs at
  L = 60, 64). Pattern type: an irregular, ever-changing texture at a fixed share; no blinking order.

### 6. Zoo (measure 4)
**Finite seeds, unbounded plate** [exact, 6 ticks each, plate 18, no wrap]:
- all placements of 1, 2, 3 roots in a 3 x 3 patch, roots up to Gram class (1; 5 pairs; 49 ordered triples): 25,029 seeds;
- 100,000 random seeds of 1 to 6 roots in a 4 x 4 patch, roots from all 240; and 100,000 with roots from one A2.

| kind | N4 | N4+ | N8 | N8+ |
|---|---|---|---|---|
| dies | 0 | 0 | 0 | 0 |
| still life | 0 | 0 | 0 | 0 |
| oscillator | 0 | 0 | 0 | 0 |
| glider | 0 | 0 | 0 | 0 |
| grows one pixel a tick on every side | 225,029 | 225,029 | 225,029 | 225,029 |

  As section 2 says it must. Smallest growth: one root (a "replicator": 4 copies at every t = 2^n). The fewest pixels at
  t = 6 among the seeds: 8 (two opposite roots at (0,0), (2,2)), and 4 for an A2 seed of four.
**Wallpapers: plate-filling periodic patterns** [computed; tori of side 3, 4, 5, 6; 4000 random plates each, alphabet all
of E8 or one A2; state at tick 60 compared with all shifted copies for 64 more ticks; 32,000 plates a neighbourhood]:

| | N4 | N4+ | N8 | N8+ |
|---|---|---|---|---|
| dead by tick 60 | 15,759 | 26,924 | 29,972 | 31,452 |
| still | 4,118 | 1,015 | 690 | 8 |
| oscillator | 10,099 | 2,578 | 995 | 339 |
| returns as a shifted copy | 2,004 | 728 | 343 | 201 |
| no return in 64 ticks | 20 | 755 | 0 | 0 |

  Periods seen: 2, 3, 4, 5, 6, 8, 10, 12, 16, 18, 20, 28, 36, 40, 50, 60. Smallest examples (roots in simple-root
  coordinates; (x, y) on the torus):
  - still, N4, 3 x 3 torus, 4 pixels, one root r = (0,0,-1,0,0,0,0,0) at (0,0), (0,2), (1,1), (2,1).
  - still, N8, 3 x 3 torus, 2 pixels, r = (-1,-1,-2,-3,-2,-2,-1,-1) at (0,0), (2,1).
  - oscillator, N8, 3 x 3 torus, period 2, 2 pixels: (1,1,1,1,1,1,0,0) at (1,1) and (1,1,1,1,0,0,0,0) at (2,0).
  - oscillator, N4, 6 x 6 torus, period 4, 2 pixels: -a8 at (2,3), +a8 at (5,2).
  - shifted copy, N4, 6 x 6 torus: 3 pixels, back after 6 ticks moved by (4, 0) (= -2: a third of a pixel a tick);
    N8+, 6 x 6: back after 3 ticks moved by (1, 1). These fill the plate periodically; they are not gliders: on the
    unbounded plate each is an infinite pattern (and many of the "shifts" are by half the torus).
  - The A2 stripes [by hand, confirmed L = 6, 9]: columns a, b, c with a + b + c = 0, a = -theta, b = a8, c = theta - a8.
    N4: 2 c_i + c_(i-1) + c_(i+1) = c_i, a still life with every pixel occupied. N8: 2 c_i + 3 c_(i-1) + 3 c_(i+1) = -c_i,
    period 2, every root to its opposite. N4+ and N8+: dies (2 c_i, 0). Along diagonals: N4 dies, N4+ and N8 period 2.

### 7. Reversibility and what is kept (measure 5)
- Not injective [exact]: 0, a, -a on the 3 x 3 torus, all 3^9 = 19,683 plates, have 2,905 (N4), 3,751 (N4+), 4,069 (N8),
  3 (N8+; there the neighbourhood is the whole plate) images. Sampled: A2 on 3 x 3, 987,632 distinct plates give 230,154
  (N4) images; E8 at 30 per cent on 4 x 4, 197,419 give 195,755 (N4), 163,124 (N8). On 8 x 8 with all of E8 a sample of
  10^5 shows no collision in N4, N4+, N8 (36 in N8+): the sample is too thin to see them, the map is still many-to-one
  (every plate whose sums are all non-roots goes to the empty plate; by hand).
- Counts are not kept (the count is the same on 3 of 300 ticks).
- The total vector sum is not kept, and does not follow the linear law n x total (0 of 300 ticks, all four); not modulo
  2 (0 to 20 of 300), not modulo 3; <total, theta> and the total height are not kept; parities of count and height are at
  chance (about 150 of 300). [computed, L = 32, 20 per cent]
- Kept [by hand; computed checks]: the lattice spanned by the starting roots (no root outside it can appear); the Weyl
  group's symmetry, -1, shifts; for N4 at even L the two colours of the checkerboard as two independent plates. Not kept:
  the set of roots in use (it shrinks, section 5).

### 8. Linear where it does not kill (measure 6) [exact; two lone roots, L = 192, 48 ticks]
The rule is S' = K(A S): A the linear sum over neighbours, K the killing of non-roots. For two patterns far apart
K(A(S + S')) = K(A S) + K(A S') until a pixel receives from both.
- Distance 16: the plain sum first fails at t = 8 (= d/2, where the fronts first share a pixel) for products 0 and +1,
  and only at t = 16 for -1 and -2, where the meeting is fusion or cancelling, which the sum already gives.
- After the crossing the fronts are not what they were: N4, d = 16, t = 47: population 1280 (1408 for -1) against 2048
  for the two alone; N8: 2048 (3584 for -1) against 4096. Summed over 48 ticks N4 loses a third (7518 of 11,280).
  Copying fronts do not pass through each other as in a linear rule; they cut each other.
- N4, d = 17: no difference at all (opposite colours). N8, d = 17 (the fronts meet between pixels): 30,664 pixels summed
  over time against 20,280 alone for products 0, +1: the cut fronts fill in more, not less.

### 9. Order of calculation (measure 7) [exact]
- The synchronous rule reads only the old plate: computed pixel by pixel in a random order from the old plate it equals
  the tick computed all at once (N4, N8). No partition, no sub-steps, no order.
- In place (each pixel overwritten as it is computed) it is a different rule. A lone root, L = 33, one sweep:
  synchronous 4 pixels (N4), 8 (N8); raster order 128 (N4), 211 (N8) (the root is smeared along the sweep: (-1, 0),
  (-1, 1), ..., a whole line and more); reverse raster also 128 but a different picture; three random orders 9, 8, 10.

## The coordinator's predictions
1. "A lone root copies itself outward at one pixel a tick, as in Fredkin's rule." HELD for N4 (identical to the parity
   rule, 64 ticks). Speed HELD for all four. "As in Fredkin's rule" FAILED for N4+, N8, N8+ from tick 2 (four copies at
   t = 2^n, not five, eight, nine; the rule is "exactly one", not "odd").
2. "A dense random start dies within a few ticks, because the sum of four random roots is rarely a root." FAILED. It
   thins in one tick to 4 per cent (N4) or 0.5 per cent (N8), as the reason says, and then grows back to the steady
   share. (Four of 24 runs at 100 per cent do die, at tick 17, all at L = 32 with eight neighbours: the torus.)
3. "Sparse starts settle into blinking patterns of period 2." FAILED: no cycle in 500 (2000) ticks; a steady irregular
   texture.
4. "No glider with four neighbours." HELD, and exact by hand: no finite pattern can even stay bounded.
5. Same answer: none, exact.
6. "Not reversible." HELD.

## Failed predictions (mine)
- P5: I expected the lone root not to replicate cleanly at t = 2^n. It does, in all four (four copies), and in N4 it is
  the parity rule exactly; I had "maybe in N4". Failed for N4+, N8, N8+.
- P6: "does not die": four of 168 died (L = 32, 100 per cent, eight neighbours), a torus effect I did not foresee. The
  steady share is the one-root rule's, not near the mean field's (0.338 against 0.425 for N4; N8's mean field blinks, the
  plate does not). The loss of roots was not predicted at all.
- P7: I wrote that 0, +1, +2 "kill each other where they overlap" (held) but lumped -2 with them in effect; -2 gives
  different pictures (N8, d = 1: 972 against 420 at t = 31).
- P9: "superposition fails from the first shared pixel": only for products 0, +1, +2. For -1 and -2 the first meeting is
  what the sum gives, and it fails later (t = d in the case run).
- Held: P1, P2, P3, P4, P8, P10 (N4+ along diagonals, period 2, I had not listed), P11.

## Slips
- `progress.json` lost its soup block: the soups ran in the background while a second process wrote the same file. Rebuilt
  from `results.json` (nothing lost there). The dashboard shows it.
- Pairs and crossings were run twice: the first version reported only t = 32, a power of two, where every pattern is back
  to a few copies and tells nothing. Second version: t = 31 / 47 and sums over time. Rule unchanged.
- The 10^6 sample for k = 5 gave a zero share of 2.16e-4 against the exact 1.73e-4 (3 sigma). A second sample of 4 x 10^6
  gives 1.80e-4; the exact count stands (and Z_5 = R_4 by hand).
- "Fused" pixels are counted only where the state is +-(a + b); "killed"/"born" are against the sum with non-roots emptied.
- The wallpaper search calls any return as a shifted copy "travelling"; many are shifts by half the torus after one tick,
  a symmetry of the pattern, not motion. Said in the table's wording.

## Limits
- 500 ticks (2000 in eight runs): the roots are still dying out at the end; whether every soup ends on one root, and
  what the one-root texture does in the very long run, is not settled.
- L = 32 and 64 are powers of two, the sizes at which a lone root's copies collide exactly. L = 60 was added for the long
  runs only.
- "Otherwise empty" is the only death tried. The pixel's own root has no say unless the neighbourhood includes it.
- The finite zoo runs 6 ticks; the proof by hand, not the run, is what covers all time.
- The wallpapers are a sample on tori up to 6, not a census.
- Collisions on large plates are shown by hand, not by the sample.

## What is new relative to which record
- CRY-1805 (run 2133): creation alone (X1) grew by 3/2 a tick, two-in-one-out (X1m) halved, on a net with no near and far.
  NEW: with places given (the plate) and E8's addition as the only rule, creation and annihilation balance by themselves
  at a fixed share (0.338, 0.307, 0.229, 0.213), births equal to deaths; and the balance is not E8's: it is the one-root
  rule's, and the 240 roots are used up.
- CRY-1579: the doubling tree from the first distinction, a cloud that diffuses. NEW: on the plate a lone root is a
  replicator with a front at exactly one pixel a tick and four copies at every 2^n; in N4 Fredkin's parity rule exactly.
- CRY-1619 (k roots that all meet): the table R_k, Z_k for k = 1..9 as exact counts over ALL tuples is new; Z_k = R_(k-1).
- CRY-1815 (run 2142) and CRY-1812: those plates carry nothing compact under the hop or the one-way reflection. NEW: the
  same answer for addition, here with a proof by hand for every finite pattern and all four neighbourhoods; and unlike
  those rules this one is order-free without a partition, and not reversible.
- Nothing on file had the Gram-only statement, the bounding-box statement, or the A2 stripes.

## In two sentences
E8's addition by itself gives a balance of creation and annihilation (births equal deaths at a fixed share for any start),
but not a stable life: nothing finite holds its size, the texture never settles, and the roots themselves die out toward one.
Nothing compact travels: every finite pattern spreads at one pixel a tick, and what moves are fronts that cut each other.
