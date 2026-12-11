# Run 1262: can a machine with no chance in it make a stream that strays like chance?

Probe, one round, first reader. Ones and zeros only (tick 0, bit 1), whole-number counts, NO random
numbers anywhere. Asked for by BOT-139 (A) and BOT-137: the map's "draws" read as counts of a fixed
stream need two things more, neighbours in time differing at 2α·ω and a count that strays like the
root of the number of ticks (QUA-087). Can gates on ones and zeros, with nothing fed from outside,
make such a stream?

**Straying, said once.** The straying of a stream at tick n is D(n) = (ones in the first n ticks) −
n·ω: how far the count of bits has run ahead of, or behind, its share. A NEW word here for what the
mathematicians call the discrepancy of the count.

## Searched first

`scripts/registry.py find`: "straying" (BOT-137 only: names the straying count as needing chance and
says the test is a grown gate graph, which is this run), "discrepancy" (0), "root of the number of
ticks" (0), "never repeats" (BOT-115, BOT-116, BOT-117, BOT-125, BOT-139), "chance-like" (BOT-139),
"pseudo random" (0), "rule 30" (0), "cellular automaton" (0), "block entropy" (BOT-139's next probe
(A), this run), "feeds on itself" (0).
`scripts/seen.py`: "discrepancy" (run 1254's guess: an irrational clock's count strays about log N at
fixed settings; under the experimenter's seeded switching it strays like √N, QUA-093/095), "random
walk" (only Green's function citations, unrelated), "Sturmian", "pseudorandom", "Thue-Morse",
"rule 30" (0 each), "strays" (BOT-139, QUA-093, StreamSpread.lean's NOT-shown list), "block entropy"
(run 1261 R1: block entropy of the ring of three and of independent draws, by formula), "sqrt N"
(run 1254), "never repeats" (NoGrowthNoReals, BOT-115 to 117, BOT-125).
So: no run on the map measures how a deterministic stream's count strays beyond the ring of three
(run 1261, bounded by 2/3) and run 1254's clock. No run reads streams out of a grown gate graph
(run 1257 measured shares only). The question is new on the map; the measures (discrepancy, window
variance, gap law, block count) are textbook.

## Tested

Four measures on every stream x(0), x(1), ... of ones and zeros, share ω of ones, α = 1 − ω:
- M1 straying: max |D| over the first n ticks for n = 1e3, 1e4, ...; the slope s of log max|D|
  against log n; the window ratio: the mean over ALL windows of length L of (ones in the window −
  L·ω)², over L·α·ω, for L = 10, 100, 1e3, 1e4, 1e5 (1 for independent draws, falling to nothing for
  a rigid stream, above 1 for a clumped one).
- M2 neighbours: share of n with x(n) ≠ x(n + d), d = 1, 2, 3, 5, 10, 100, over 2α·ω.
- M3 gaps: the number of bits between two ticks; distinct lengths; the total-variation distance
  from the memoryless law (share α·ω^g for g bits).
- M4 blocks: the number of distinct blocks of k ticks, k = 1..20, against k + 1 (most rigid
  never-repeating) and against the count independent draws of the same ω would show in the same
  number of ticks (computed exactly from the formula, no draws).
ω: the exact share where it is known (carry streams, ring, Thue-Morse); otherwise the stream's own
share over all its ticks (then D(N) = 0 by construction; said per stream).

Streams (exact rules in run.py and results.json):
S1 controls: ring of three; carry streams of √2 − 1 (BOT-117's rule), √3 − 1, √5 − 2, √7 − 2;
  Thue-Morse (the parity of the counter's wires: second rigid control); the binary places of √2
  (isqrt; a marked CONTROL believed chance-like, normality of √2 is not proven).
S2 NOR trees over carry streams of √p − ⌊√p⌋ for the first primes, depth 1 to 5 (2 to 32 leaves).
S3 run 1257's growing graph, floor's gate (inputs passed, NOR on a fresh tick), pairings halves,
  fold, consecutive, to about 1.2e7 wires: (iii) the answers in the order made; (ii) the last layer
  read across; (i) a place followed in time, defined below; plus a scan of all 288 lossless
  2-in-3-out gates x 3 pairings on (iii) at about 2e5 wires (window ratio at L = 100, neighbours).
S4 feeding on itself with growth: (a) x(n) = NOR(x(n − 1), x(⌊n/2⌋)); (b) x(n) = NOR(x(n − s),
  x(n − 2s)), s = ⌊√n⌋; (c) a widening row from one seed, each cell a gate of its three neighbours
  of the row before, l XOR (c OR r) (Wolfram's rule 30; XOR and OR are made of NORs, put in), read
  at the seed's place (the centre); (d) control: x(n) = NOR(x(n − 1), x(n − 3)), bounded delays,
  must repeat (BOT-116).

Verdict marks (put in, set before running): chance-like if the window ratio lies in [0.8, 1.25] at
every L up to 1e4 AND every lag's neighbour ratio in [0.9, 1.1] AND the gap distance below 0.02 AND
the blocks at k = 20 within 10% of the chance count; rigid if the window ratio at L = 1e3 is below
0.05 or the straying slope s is below 0.2; in between otherwise.

## Predicted before (written and saved before the first real run)

The lead's:
1. The carry rule and the √2 rule stray by a bounded amount (at most about one), have two gap
   lengths, k + 1 blocks: rigid, not chance-like, for every measure.
2. One NOR of two rigid streams is still rigid-like: straying grows at most like log n; neighbours
   do not differ at 2αω.
3. Straying grows with the depth of the tree; with enough streams met it passes for chance on
   windows much shorter than the joint structure, but never exactly: the window ratio stays below 1
   at long windows.
4. The growing graph's streams with far pairings stray like the root (chance-like); with neighbour
   pairing they stay more rigid. Least sure.
5. So: the machine delivers chance-like straying only where growth and mixing are both present,
   and only in the long run.
Against A: every machine stream rigid at every depth and wiring. For A: a plain wiring giving the
root law.

Mine, where I add or differ:
- Ring of three: |D| ≤ 2/3; window ratio about c/L, falling; neighbours 2/3 against 4/9 (ratio 1.5);
  one gap length; 3 blocks for every k ≥ 2.
- Carry streams: |D| < 1 (WAL-134); window ratio falls like 1/L; for ω < 1/2 every one is alone, so
  neighbours differ at 2ω, ratio 1/α (1.71 for √2 − 1); for ω > 1/2 ratio 1/ω. Two gap lengths;
  exactly k + 1 blocks (a textbook fact for such streams).
- Thue-Morse: |D| ≤ 1 (every even pair holds one one); neighbours 2/3 against 1/2; three gap
  lengths (0, 1, 2 bits); blocks grow like a line in k (about 3k to 4k), not k + 1: rigid but not
  the most rigid.
- √2's places: chance-like on all four (a guess; a finite check of an unproven normality).
- S2 trees, where I differ from guess 3 in emphasis: the output of a tree is the indicator of a set
  of boxes on a torus of as many dimensions as leaves; its straying in a window grows like a power
  of log L with the power rising with the leaves. So at depth 1 rigid (ratio falling like 1/L); at
  depth 4 and 5 (16, 32 leaves) the window ratio near 1 for L up to 1e3 or more and falling only at
  longer windows, which I may not reach; neighbours near 2αω at depth 3 or more; blocks near the
  chance count at k ≤ 12, short at k = 20 for depth ≤ 3. Verdict depth 1, 2 rigid; 3 in between;
  4, 5 in between or chance-like within the reach of the run. Never proven chance-like: the torus
  bound says the ratio falls to nothing at long enough windows, for every depth.
- S3 answers stream, halves and fold: in the layer, wires 3j, 3j + 1, 3j + 2 come from one gate
  (x, y and their NOR), so neighbouring answers read linked wires; I expect neighbours off 2αω (not
  within 10%), a window ratio not near 1 (could be above 1: clumps by layer); verdict in between,
  not chance-like. Consecutive: further from chance than halves. A place followed in time in this
  graph has one tick per layer, about 40 ticks at 1.2e7 wires: too short to fit any growth law;
  this is itself a finding (a place in a graph that widens by 3/2 a layer sees log N ticks).
- S4: (a) NOR with x(n − 1) as an input forbids two bits in a row, so its blocks and neighbours fail
  by construction: in between or rigid. (b) in between or chance-like. (c) the widening row of
  three-input gates read at its centre: chance-like on all four up to about 1e6 ticks (a guess from
  what is known of rule 30, not from the map). (d) repeats: rigid.
- Q1 then: yes, the widening row read at one place, and nothing simpler among those tried; Q3: both
  needs delivered within what can be checked, never proven, and only by a growing machine (the
  bounded-delay control repeats); where the growth is a tree of fixed rigid streams, only on short
  windows.

## Results

Run: `.venv/bin/python sims/run1262/run.py` (all parts, 203 s; log in `run.log`), then
`run.py S1x` (2.5 s) for two controls with proofs added to S1 at the coordinator's request after
the main run had finished (Rudin-Shapiro, Champernowne); the part run adds to `results.json`. One
round; no measure was rerun. Everything computed; no random numbers anywhere. Numbers below are
read from `results.json`. "wr(L)" is the window ratio at window L; "nb(d)" the neighbours ratio at
lag d (1 = 2α·ω); "gap TV" the distance of the gap law from the memoryless law; "b20" distinct
blocks of 20 against what independent draws of that share would show in as many ticks.

| stream (ticks) | share | max\|D\| at 1e3 / 1e5 / end | wr 10, 100, 1e3, 1e4, 1e5 | 2H | nb 1 / 2 / 100 | gap TV (lengths) | b20 found / chance | verdict |
|---|---|---|---|---|---|---|---|---|
| S1a ring of three (1e7) | 2/3 | 0.7 / 0.7 / 0.7 | 0.1, 0.01, 0.001, 0, 0 | 0.0 | 1.5 / 1.5 / 1.5 | 0.85 (1) | 3 / 8.3e5 | rigid |
| S1b carry √2 − 1 (1e7) | 0.4142 | 1.0 / 1.0 / 1.0 | 0.05 ... 0 | 0.02 | 1.71 / 0.71 / 1.71 | 0.46 (2) | 21 / 1.0e6 | rigid |
| S1b carry √3, √5, √7 (1e7) | 0.73, 0.24, 0.65 | 1.0 each | ≤ 0.13 at 10, ≤ 0.001 at 1e3 | ~0 | 1.37, 1.31, 1.55 | 0.13 to 0.75 (2) | 21 each | rigid |
| S1c Thue-Morse (1e7) | 1/2 | 0.5 / 0.5 / 0.5 | 0.1, 0.011, 0.001, 0, 0 | 0.0 | 1.33 / 1.33 / 1.08 | 0.29 (3) | 60 / 1.05e6 | rigid |
| S1d places of √2, CONTROL (4.2e6) | 0.4997 | 9 / 227 / 799 | 1.00, 1.00, 0.98, 0.92, 0.97 | 0.99 | 1.001 / 0.999 / 1.001 | 0.0009 (23) | 1029202 / 1029369 | chance-like |
| S1e Rudin-Shapiro, PROOF (1e7) | 1/2 | 31.5 / 256 / 3072 | 1.00, 1.00, 1.00, 1.00, 0.98 | 1.00 | 1.000 / 1.000 / 1.000 | 0.094 (5) | 152 / 1.05e6 | in between (blocks, gaps) |
| S1f Champernowne, PROOF (1e7) | 0.521 (→ 1/2) | 64 / 4096 / 262144 | 1.0, 4.5, 34, 240, 1415 | 1.80 | 0.995 / 0.997 / 0.963 | 0.022 (21) | 1012866 / 1048500 | in between (straying) |
| S2 NOR tree depth 1 (2 leaves) | 0.157 | 3.4 / 9.4 / 15.4 | 0.44, 0.23, 0.03, 0.005, 0.001 | 0.32 | 1.19 / 1.19 / 1.11 | 0.054 (2) | 198 / 1.97e5 | rigid |
| depth 2 (4 leaves) | 0.615 | 11.5 / 26 / 61 | 0.38, 0.26, 0.57, 0.014, 0.010 | 0.56 | 1.27 / 1.17 / 1.25 | 0.24 (6) | 18315 / 9.8e5 | rigid |
| depth 3 (8 leaves) | 0.262 | 14 / 58 / 327 | 0.68, 0.91, 0.62, 0.14, 0.044 | 0.68 | 1.18 / 1.11 / 1.13 | 0.071 (4) | 81174 / 5.6e5 | in between |
| depth 4 (16 leaves) | 0.619 | 15 / 117 / 1016 | 0.83, 0.85, 0.56, 0.25, 0.22 | 0.83 | 1.15 / 1.02 / 1.08 | 0.13 (27) | 679879 / 9.7e5 | in between |
| depth 5 (32 leaves) | 0.193 | 17 / 283 / 712 | 0.90, 0.89, 0.60, 0.46, 0.52 | 0.92 | 1.09 / 1.00 / 1.06 | 0.029 (9) | 227702 / 3.0e5 | in between |
| S3 floor gate, halves, answers in order made (1.79e7) | 0.3819 | 6.7 / 97 / 1063 | 0.47, 0.42, 0.47, 0.51, 0.54 | 1.02 | 1.13 / 1.13 / 1.00 | 0.075 (5) | 455752 / 1.02e6 | in between |
| fold, answers | 0.3821 | 7.4 / 90 / 2268 | 0.50, 0.43, 0.49, 0.53, 0.73 | 1.04 | 1.12 / 1.11 / 1.00 | 0.064 (5) | 475469 / 1.02e6 | in between |
| consecutive, answers | 0.3656 | 14 / 101 / 437 | 0.29, 0.17, 0.13, 0.13, 0.10 | 0.90 | 1.39 / 1.04 / 1.02 | 0.21 (4) | 6158 / 9.9e5 | in between |
| halves, last layer across | 0.3819 | 4 / 67 / 631 | 0.26, 0.11, 0.12, 0.13, 0.13 | 0.94 | 1.17 / 1.17 / 1.00 | 0.087 (4) | 9345 / 1.02e6 | in between |
| fold, last layer | 0.3821 | 6 / 130 / 783 | 0.27, 0.13, 0.13, 0.14, 0.17 | 0.96 | 1.17 / 1.17 / 1.00 | 0.086 (4) | 9319 | in between |
| consecutive, last layer | 0.3656 | 15 / 99 / 364 | 0.23, 0.11, 0.06, 0.05, 0.04 | 0.82 | 1.16 / 1.16 / 1.00 | 0.079 (4) | 1664 | in between |
| S4a NOR(x(n−1), x(⌊n/2⌋)) (1e7) | 1/3 | 1.7 / 2.7 / 4.2 | 0.18, 0.02, 0.002, 0, 0 | 0.09 | 1.5 / 0.75 / 0.38 | 0.28 (2) | 37 / 8.3e5 | rigid |
| S4b NOR(x(n−s), x(n−2s)), s = ⌊√n⌋ (1e7) | 0.375 | 7.7 / 74 / 964 | 2.0, 19, 148, 27, 4.8 | 1.09 | 1.60 / 0.004 / 0.07 | 0.37 (3) | 290 / 9.6e5 | in between (clumped) |
| S4d control NOR(x(n−1), x(n−3)) (1e7) | 1/2 | 1.5 | 0 | | 2.0 / 0.0 / 0.0 | 0.75 (2) | 4 | rigid (period 4) |
| S4c widening row (rule 30), the seed's cell (2^20) | 0.5007 | 23 / 193 / 242 | 1.00, 0.99, 1.00, 0.93, 0.70 | 0.97 | 1.001 / 0.998 / 1.001 | 0.0014 (22) | 662481 / 662813 | chance-like |

Notes on the table (computed unless said):
- Carry streams: straying never reaches one (WAL-134, a recount); exactly k + 1 blocks for every
  k ≤ 20 (the textbook least for a never-repeating stream); two gap lengths; neighbours 1/α for
  ω < 1/2 and 1/ω for ω > 1/2, as guessed by hand. The ring and the carry streams are the most
  rigid streams there are.
- Thue-Morse: straying at most 1/2, blocks 60 at k = 20 (3k), three gap lengths: rigid.
- The window ratio of the window variance against L (slope 2H, 1 for the root law, 0 for bounded
  straying): rigid controls 0.0; trees 0.32, 0.56, 0.68, 0.83, 0.92 with depth; the floor gate's
  answers 1.02 and 1.04; rule 30 0.97; √2's places 0.99.
- The straying slope s fitted to max|D| is a poor reading for chance-like streams (one maximum per
  decade; rule 30 gives 0.36, √2's places 0.53, Rudin-Shapiro 0.50). The window ratio and 2H are
  the readings to trust; s only separates bounded from growing.
- S2: the measured shares match the product of the tick shares up the tree (WAL-144, Weyl, by
  hand) to 6e-5 at depth 4 and 5e-5 at depth 5; at depths 1 to 3 the own share equals it to the
  printed digits.
- S3, a place followed in time. The graph widens by about 3/2 a layer, so in 40 layers (1.8e7
  wires) a place has at most 40 ticks; from the first layer with 2000 gates, 20. Three readings,
  each put in: (1) a place is "the k-th gate of each layer": with halves and fold, pooled over 2697
  places of 20 ticks, neighbours 0.997 and 0.979 of 2α·ω and the spread of a place's count over 20
  ticks 0.99 and 1.04 of 20·α·ω: a spread ACROSS 2697 places pooled, not along one place's time, so it says nothing of a place's own straying; with consecutive pairing every
  place is frozen (all 20 ticks alike, ratio exactly 20, neighbours 0), because gate k reads the
  same passed-on wires layer after layer. (2) A place is a causal chain, the gate that reads the
  last answer: two bits never stand side by side (a NOR fed its own last answer; pairs 11 share 0
  in all 2696 or 2697 chains), neighbours 1.56 to 1.62 of 2α·ω. (3) Following one wire: the floor
  gate passes its inputs on unchanged, so a wire followed through the passes never changes (by
  hand). No growth law can be fitted to 20 or 40 ticks.
- S3 scan (all 288 lossless 2-in-3-out gates x 3 pairings, answers stream, about 2.1e5 ticks):
  29 of 864 near chance on windows (wr 10, 100, 1e3 in [0.8, 1.25]) and neighbours (nb 1, 10 in
  [0.9, 1.1]): 16 with halves, 10 with fold, 3 with consecutive; 7 rigid (all consecutive); 828 in
  between. wr(1e3) quantiles 0, 10, 25, 50, 75, 90, 100%: 0.001, 0.21, 0.44, 1.33, 7.5, 21, 911 (so
  many are clumped, ratio far above 1). Of the 29, the far pairings have blocks of 10 at 915 to 1019
  of about 1024; the 3 consecutive ones 532 to 645. Blocks of 20 and gaps were not measured in the
  scan.
- S1e Rudin-Shapiro: the window ratio is 1.00 at every L and every lag's neighbours 1.000; max|D|
  over the root (√(n/4)) between 1.6 and 2.0 at every decade: the root law in shape and in size.
  Yet only 152 blocks of 20 (linear, 8k − 8 from k = 8) and gap TV 0.094: in blocks it is rigid.
  Textbook (not checked here beyond the numbers): its ±1 sums are proven to stay below a fixed
  multiple of √n, and its pair correlations vanish at every lag but nothing.
- S1f Champernowne: every block of 16 and below present at k = 16 (65536), blocks of 20 at 97% of
  the chance count, gaps near memoryless (TV 0.022), neighbours 0.995; but it strays like
  n / log n (max|D| 262144 at 1e7; 2H = 1.80; wr 1415 at 1e5): each written number starts with a
  one, so ones run ahead.

## Answers

Q1. Yes, within what was checked. The simplest found: a row of gates widening from one seed bit,
each cell the gate l XOR (c OR r) of the three cells above it (rule 30), read at the seed's own
cell. Over 2^20 ticks: window ratio 1.00, 0.99, 1.00, 0.93 at L = 10 to 1e4 (0.70 at 1e5 rests on
about ten independent windows), 2H = 0.97, neighbours 1.001 of 2α·ω, every lag within 0.2%, gaps
memoryless to 0.0014, every block up to 16 present and blocks of 20 at 99.95% of the chance count.
How sure: a finite check at 1e6 ticks; that rule 30's centre is chance-like for ever is an open
question in mathematics, not proven. A stream with a PROOF of the two things the map needs is
Rudin-Shapiro (a growing counter read through a whole-number rule): neighbours at 2α·ω at every
lag and straying like the root, proven; but it is not a gate graph of the model and it has few
blocks. The model's own floor gate (run 1257, halves or fold) strays with the root's exponent
(2H = 1.02, 1.04; max|D| over the root 0.43 to 0.64 at every decade up to 1.8e7) but at about half
the size (window ratio 0.42 to 0.54 at every L), with neighbours 12 to 13% off 2α·ω: the root law
in the whole stream's numbers only; second reader: this is not a property of the graph. Every 4th gate of each layer (any offset) strays FASTER than the root (window ratio 1.34 at 10 rising to 12 to 15 at 1e5, halves; 2H about 1.23); every 2nd gives 0.78, every 3rd 0.50; the whole stream's 0.5 is a cancellation between these residue classes plus anti-agreement at lags 1 to 3 (c about -0.12 each; every (x, y, NOR) triple holds one or two ones); at windows of 1e6 and 3e6 the ratio drifts (0.44, 0.35 halves; 0.62, 0.82 fold). Not chance-like, and no root law of any size.

Q2. Growth alone is not enough (S4a stays rigid, its straying 4.2 at 1e7; carry streams on a
growing tick count are the most rigid of all). Many rigid streams met in a tree is not enough at
long windows: straying grows with depth (2H 0.32 to 0.92) and at depth 5 short windows nearly pass
(0.90 at L = 10) while long ones stay at 0.5; by the torus picture (by hand) the ratio falls to
nothing at long enough windows for any fixed number of leaves. One case did it (rule 30, read inside the row; the scan's 29 gates were checked on three measures at 2e5 ticks only), and widening rows of two-input NOR gates from one bit are rigid (second reader: all bits, or period 3), so growth with local mixing is not enough; the step that did it is a three-input gate with a parity. In that case: a widening graph whose
gates read wires that themselves came out of the widening graph, mixed with each other (rule 30's
row; the floor gate's far pairings get a flat ratio only through cancellation between sub-streams that stray faster than the root (second reader); the 29 scan gates pass at 2e5). Far pairings
beat neighbour pairing in the floor's graph (halves/fold vs consecutive: wr 0.5 vs 0.1 to 0.3,
blocks 4.6e5 vs 6e3), but rule 30 shows a purely local wiring can do it with a three-input gate.
What stays rigid whatever is done: a NOR fed its own last answer (two bits never side by side:
S4a, the causal chains of S3); any finite box (S4d repeats with period 4); any carry stream; and a
wire the floor gate passes on (it never changes).

Q3. Neighbours at 2α·ω: delivered by rule 30's row (to 0.1%), by Rudin-Shapiro (proven), by the
floor graph's "place = k-th gate" over 20 layers (0.98, 1.00); not by the floor graph's answer
stream (1.12, 1.13 at lags 1 to 3, 1.00 from lag 10 on), nor by any tree or carry stream. Straying
like the root: rule 30 and Rudin-Shapiro in full; not the floor graph's far pairings (a flat ratio by cancellation between faster-straying sub-streams, second reader)
(half the size); the trees only on short windows. Both are delivered at every length checked,
not "only in the long run": where they hold (rule 30), they hold from L = 10; where they fail (the
trees), they fail at long windows.

Q4. For working answer A: not refuted; supported in a qualified way. A deterministic stream made by
gates with no chance and nothing from outside can meet both needs (rule 30, checked; Rudin-Shapiro,
proven), so the map's 'draws' do not force chance. But the model's own grown graph, as wired so far
(run 1257's floor gate), meets them only in exponent, not in size, and which stream "a place" is,
in a graph that widens, is not settled: every reading of a place followed in time was put in, and
a place has only about log N ticks. So A needs one more thing named: a place's stream must be read
across a widening, mixing graph, not down a causal chain (a causal chain of NORs is rigid by
construction). Squares as shares (QUA-022): untouched as long-run shares; a carry stream gives a
share more exactly than chance (straying below one). The Bell runs' kept counter (QUA-093,
QUA-095) is a carry: its marks at fixed settings stray by less than one, rigid, not chance-like;
the √N straying of QUA-093 came from the switching of settings, not from chance: second reader, settings switched by two RIGID carry streams (√2, √3) give the same root-size straying of the count at each setting pair (0.83 to 1.71 of the root at 1e5 pairs); a cycle of four keeps it near 3 to 4. Nothing in QUA-093 or QUA-095 needs chance-like straying from the machine: they use averages only. If the map needs a
pair's marks to stray like chance at fixed settings, the kept counter does not give it; a
widening row read at one place would have to be its feed (not tried).

Forgetting (coordinator's question). `Forgets` (TopDown/Floor/ForgettingBridge.lean, BOT-063, withdrawn)
and `ForgetsPair` (TopDown/Floor/PairwiseForgetting.lean, BOT-064/065) are hypotheses on a probability
law μ over starts: the joint law of two wall bits at times t and t + k is within ε(k) of the
product of their single laws. Run 1262 measures a single deterministic run by time averages. Second reader: read literally, with μ the point law of one machine from one start, ForgetsPair holds with ε = 0 for EVERY stream (the joint of two point laws is their product), carry streams included: vacuous; it says something only once the time average along one run is put in as the law. M2
at lag k is the same kind of statement read with the time average as the law: for one spot,
share differing = 2α·ω − 2c(k), so nb(k) = 1 − c(k)/(α·ω), and ForgetsPair with ε(k) → 0 is
nb(k) → 1 (by hand). Two differences: (1) reading μ as a time average along one run is put in;
(2) M1's root law is a summed statement, window ratio → 1 + 2Σc(k)/(α·ω), which pairwise
forgetting with ε(k) ≤ a/k + b (box_merge_factor_tail) does not give, since Σ 1/k diverges.
Carry streams do not forget in this sense (nb(100) = 1.71 for √2 − 1: the pair covariance never
decays). Rudin-Shapiro forgets pairwise exactly at every lag, yet has 152 blocks of 20: pairwise
forgetting is much weaker than chance.

Two different things, said once: straying like the root (Rudin-Shapiro: yes, proven; blocks few)
and every block at its fair share (Champernowne: yes, proven; strays like n / log n) are separate.
The machine streams: rule 30 has both; the floor graph's far pairings have neither (the flat window ratio is a cancellation between sub-streams that stray faster than the root, second reader; the first reading was: root
exponent at half size; blocks of 20 at 45%); trees at depth 4 and 5 have blocks near fair up to
k = 12 (4095 of 4096; 3722 of 4010) but not the root law at long windows.

## Failed predictions

- Lead 4 (least sure): the floor graph's far pairings do NOT stray like chance (and, second reader, not even the root's exponent: sub-streams stray faster, the whole stream's flat ratio is a cancellation); first reading: they have the
  root's exponent but half its size, and neighbours 12 to 13% off. Half failed. Neighbour pairing
  more rigid: held.
- Lead 5: "only where growth and mixing are both present": held in that both were present where
  it worked; "only in the long run": failed. Rule 30 is chance-like from L = 10; the trees are
  near chance at SHORT windows and fail at long ones, the opposite way round.
- Mine: trees' neighbours near 2α·ω from depth 3: failed (1.18 at depth 3, 1.15 at 4, within 10%
  only at depth 5: 1.09). S4b "in between or chance-like": in between, but not as guessed: it is
  clumped (window ratio 148 at L = 1e3, x(n) = x(n + 2) at 99.8% of ticks), a stream that wanders
  far while being rigid locally. My guess that the floor graph's ratio "could be above 1": it is
  below (0.42 to 0.54).
- Held: lead 1 (all four measures), lead 2 (depth 1: straying 15 at 1e7, neighbours 1.19), lead 3
  (straying grows with depth; ratio below 1 at long windows), mine on the controls (Thue-Morse 3k
  blocks, 3 gap lengths; carry neighbours 1/α, 1/ω), rule 30 chance-like, S4a rigid by the 11 ban,
  "a place in time has about log N ticks".

## Slips

- A first draft of the causal-chain code in run.py was broken (dead code); replaced before the
  first real run of S3. No number came from it.
- `want()` was briefly written in a roundabout way for the added S1x part; same behaviour,
  tidied after the run.
- The fitted straying slope s is noisy for chance-like streams (see the notes); the verdict mark
  "rigid if s < 0.2" did not misfire on any stream here, but it could.
- Own share used as ω for the gate streams makes D(end) = 0 by construction (a bridge); exact ω
  for carry, ring, Thue-Morse, Rudin-Shapiro, Champernowne and the trees.
- The verdict marks are mine; Rudin-Shapiro reads "in between" only through blocks and gaps.

## Limits

- Lengths: 1e7 ticks for most, 1.8e7 for the floor graph, 4.2e6 for √2's places, 2^20 for rule 30;
  wr(1e5) rests on about 100 (1e7) or 10 (2^20) independent windows.
- Trees: one shape (balanced, paired in order), leaves the roots of the first 32 primes; depth to 5.
- Floor graph: one gate (passes inputs, NOR on the third wire), start (0, 0), odd wire carried, three
  pairings; the scan only at 2e5 wires with three measures. The 4-out doublings and the lossy rings
  of run 1257 were not read.
- Rule 30 uses a three-input gate: five two-input NORs a cell, the fewest (second reader's search: none with four), v = NOR(c, r), n = NOR(l, v), p = NOR(l, n), q = NOR(v, n), out = NOR(p, q); it needs copies of wires (each cell's answer feeds four gate inputs of the next row), ticks fed at both growing edges and a clock firing a row at once. Second reader: two-input NOR rows from one bit are rigid at 2^16; no other two-input NOR row that is
  chance-like was looked for. Which rule, which wiring and which place are put in.
- No Lean; nothing here is a limit shown. Rule 30's randomness is not proven by anyone.

## What it is and is not

It is: a measurement, on named deterministic streams of ones and zeros, of how their counts stray,
how neighbours differ, their gap law and their blocks; it finds a plain widening row of gates whose
one place passes all four tests as far as checked, a proven counter stream that meets exactly the
two needs of the map, and that the model's own grown graph (run 1257) meets the root law in shape
but not in size. It is not: a proof that any machine stream is chance-like; a derivation of which
stream a place is; a choice of rule 30 or of any wiring for the model (all put in); a comparison
with anything measured.
