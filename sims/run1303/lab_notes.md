# Run 1303: the tower's day, its three pulses and its arrow, redone (BOT-173, 174, 175, 178, 180; BOT-172, 177 further; BOT-169, 170, 171, 179 cited)

First reader. One round. Ones and zeros and whole numbers only; every count is over ALL starts (2^n) of the stated net
(engine.py: numpy, whole state table, cycles by squaring the step map; checked that the cycle set is closed and the step
injective on it). Fixed seeds appear only where an old script chose a random start; I replace that by the census.

## Searched first

`registry.py find`: "three pulses hub" (BOT-174, 177, 178, 156, 160, 165, 173, 175, 204, 205, 209, 214), "roots slabs"
(MAT-046, MAT-130, BOT-180), "neutrino"; `seen.py`: "neutrino", "240 roots", "neutrino arrow one-way". Nothing on the map
redoes the hub net of runs 752 to 761, 804, 805 or the 80/160 split.
Already redone on the map, cited and not redone here:
- BOT-169: exact, run 1265 (TopDown/Floor/RingClocks.day_share_three_eight): 1440 of 2048 starts tick at 24 = (6/8)(240/256). DONE.
- BOT-170: in part, runs 1265 and 1266 (five-ring up 55.5%, three-ring kills, valve into a latch 5696/8192 up; the ladder,
  latches, antiphase triangles, bowtie not built). I leave it in part.
- BOT-171: run 1291 (2/9 as an angle: 726 and the speed scan). Cited, not redone.
- BOT-172: shape reproduced in run 1265 (odd ring bridges 5 and 7 up, never down; the pinned offset NOT checked): I check the offset.
- BOT-177: run 1265 (NOT chains carry no day) and 1266 (guessed hub-to-roof loop, bridge length matters by parity only; the
  touch at even distance is a polarity count). I add the exhaustive census of the hub net of 752/754 over bridge lengths 3..8.
- BOT-179: reading; 1266 argued no link can pass a pace (RingLinks.entry_lap). Not redone; I add what a count could be.
- BOT-173, 174, 175, 178, 180: not redone on the map; redone here.
Variables register (registry/variables.json) has FLOOR_RING 3 (put in), FLOOR_CLOCK 6 (proven from the ring), ROOF_RING 8 (put in),
ROOF_CLOCK 8, DAY = lcm(FLOOR_CLOCK, ROOF_CLOCK) (proven), GEN_SPACING = DAY/GENERATIONS (counted), GENERATIONS 3 (put in),
NEUTRINO_ONE_WAY (put in), ROOT_SLABS_ON/OFF (textbook), ROOTS 240 (proven, MAT-046).
Old code present and checked against its index line: 746, 735, 752, 753, 754, 758, 759, 804, 805 match. No code: 686, 755, 756,
760, 761, 762 to 769, 801 to 803 (worked from the records' words where used).

## Tested

A. Exhaustive census of the net of run 752 (latch 0-1, colour triangle 2-4, hub 5 = NOR(latch, colour) plus return, octagon 6-13,
   bridge of L NOT gates 14.., the bridge's first gate also reads the hub, the roof's first gate also reads the bridge's last),
   hub NOR and NAND, L = 4..7, return none / direct (roof node 3 into hub) / ring of 3 / ring of 5 (up to 25 bits).
   What share of starts is on a day of 24, hub pulses a day, hub on-share, offset parity (BOT-173, 172).
B. Run 754's net (adds the E8 clock, a ring of 6 whose third gate reads its own first, 24 bits), four variants, exhaustive:
   how many starts reach three pulses 8 apart, with colour ticking and without, the counts of E8 on in the 8 ticks before each
   pulse (BOT-174), where the single pulse falls against the colour clock (BOT-175, runs 753, 760).
C. The ring sizes varied: floor ring F and roof ring R in {(3,8), (4,6), (6,10), (3,10), (5,8), (3,6), (3,4)}, same hub net, no E8
   clock: pulses a day against the lcm arithmetic. Also the bare "two clocks and a NOR reader" with no coupling.
D. Runs 758 and 759 (background drift loops) rerun on a three-pulse cycle found by the census.
E. Run 746's lag covariances exactly; what "2, -1, -1" are.
F. Runs 804 and 805 (mixer with pulses; with windows) exhaustively; the phases a beat of b ticks reaches on a clock of 6.
G. The arrow: the source is untouched by a one-way link (checked on the table), the offset parity with and without the link.
H. BOT-180 as a count of E8: the nested sub-diagram root counts from the Cartan matrix, the 80/160 split, how many node
   orders and sign choices give it, the Z_2 and Z_3 gradings of the 240 roots.

## Predicted before (saved before the first real run)

Lead's: the day is lcm(6, 8) and three pulses is 24/8, exact and carried by the two ring sizes put in; 2, -1, -1 are three
phases a third apart read as counts; the arrow is the triviality that a one-way link leaves its source alone, named.
Mine, by hand, sharper:
1. Run 752's "up to 69%" and "about 1%" are samples; exhaustive shares will be of the same size but not equal to them. NAND
   hub is the NOR net with ones and zeros swapped (De Morgan, as in run 1266 R3) only if the whole net is complemented; the
   tower's NAND-hub-only is a different net, so its shares may differ.
2. Three pulses 8 apart occur (exhaustive count not zero) only in the net with the E8 ring of 6 reading into the return; the
   fraction is small (about 1%); colour not ticking in every such cycle (run 761 stands).
3. The three counts (1,1,2) and (2,3,3) are not the only triples; they are window counts of one gate's on-ticks over the day (4
   or 8 on of 24); "centred, times three" is 3c - sum(c), and gives (2,-1,-1) whenever one window has one more than the other
   two. Arithmetic of a period-3 pulse of share 1/3: 9 x lag-covariance, p(1-p) = 2/9 and -p^2 = -1/9 (run 746).
4. Pulses a day = clock(F)/gcd(clock(F), clock(R)) when the hub pulses once a roof beat: three for (3,8), (3,10), (3,4)? (6/2 = 3),
   two for (4,6), (6,10) three, (5,8) five. So "three" = floor ring size when odd: not 24/8 as a law; 24/8 = 6/gcd(6,8).
5. A one-way link leaves its source untouched by construction (the source's rows of the step table do not read the target).
   What is not trivial: which bridges keep the day (parity of the bridge ring, run 1265) and the pinned offset parity.
6. 80 and 160: E8's nested sub-diagram root counts 2, 4, 8, 20, 40, 72, 126, 240 give the slabs; the split 80:160 is
   the alternating sum and many subsets of the slabs also give 80; no Z_3 grading of the roots gives 80:160.

## What the old code did, in plain words, and what was put in

Run 752 (37 lines, code matches its index line): a net of 14+L (+return ring) gates, random starts (seed 23, 800 per case), each NOR:
a latch of two NOTs (0,1), a colour triangle of NOTs (2-4), the hub (5) = NOR(latch node 0, colour node 2) plus a return, an octagon
of NOTs (6-13), a bridge of L NOTs (14..) whose first gate also reads the hub and whose last gate is read by the octagon's first gate;
return: none, the octagon's node 3 straight into the hub, or through a ring of 3 or 5. A cycle is "24" when the colour+octagon pattern
repeats after 24 ticks. Prints the share of 24, the parity of the offset (first octagon rise minus first colour rise) and the hub
on-share. PUT IN: the wiring, L, the ring sizes 3 and 8, the return node (octagon node 3), NOR or NAND hub, seeds and sample size.
Run 753: the same net (L=4, direct return): where the single pulse falls against the colour rise (mod 6) and the octagon rise (mod 8).
Run 754: adds a ring of 6 NOTs whose third gate also reads its first (the E8 clock, "3+5 shape"); four variants (nothing reads it; the
hub, the octagon's landing gate, or the return gate reads it); share of 24, pulses a day, gaps. Run 758: on a three-pulse cycle
(found by random search), the E8 gate's on-count in the 8 ticks before each pulse, then a "drift loop" of odd length m (a ring of NOTs
started alternating with one defect, pulse = both first gates off) ORed in; counts averaged over all offsets. Run 759: two such loops.
Run 746: lag covariances of x = (1,0,0) and its complement, exactly. Run 735: the slab sums. Runs 804, 805: a mixer (clock ring 3, roof
ring 8, a beat or window gate set, a hub ring H of 5 or 7 with three gates written into three of its gates) classified by cycles.
No code: 755, 756, 760, 761 (words of the records only), 762 to 769, 801 to 803, 686 (the 80/160 text is in 735).
Measured values: none used. PUT IN in all: the wiring, ring sizes, random seeds, "colour ticking" as a filter, the anthropic cut.

## Results (computed unless said; "starts" are of all 2^n; engine checked: cycle set closed, step injective on it)

A. Run 752 net, exhaustive (results_A.json). 24-day share, hub NOR with the direct return: L=4 41.1%, L=5 3.6%, L=6 7.0%, L=7 2.5%;
   hub NAND: L=4 and 6 exactly 0%, L=5 53.0% (ring3 return 67.5%, ring5 65.6%), L=7 47.2% (ring3 63.2%). So the tower's "up to 69%" is
   a sample of this size (about 63 to 68%; 69 not reproduced as a maximum; its n was 800). Without the return the NOR hub shows only
   4 or 8 pulses a day (on 1/6 or 1/3): the tower's "thirds and sixths", reproduced. With the direct return and L=4 the hub fires
   once a day from 8.86% of starts (on-share 1/24), twice a day from 11.14% (1/12), three times 1.07%, four 1.66%, six 1.25%
   (reproduced; also at L=6: 0.54% once; L=5, 7: 0.24% and 0.13%). NAND with a ring return, L=5 and 7: the hub is off for exactly one
   tick of 24 (23 on of 24) in 9.55% (L=5, ring3) and 11.16% (L=7, ring3): reproduced. The offset parity: both parities occur (0: 50824
   cycles-weighted starts, 1: 45608, mixed 11360 at L=4 direct): no pin without a one-way link from floor up.
B. Run 754 net, exhaustive, 24 bits (results_B.json, results_I.json). Three pulses 8 apart: 1.24% of starts when the return reads the E8
   ring (the tower's "about 1%" reproduces); also 3.48% when nothing reads it, 1.34% hub reads it, 1.42% landing reads it, counted by the whole state's period (second reader: their colour + octagon frame has period 8, so the old code would not count them as a day of 24). In EVERY such
   cycle (all 16 + 100 + 40 + 16 cycles) the colour triangle has period 2, not 6: zero of them have the colour ticking (run 761 stands
   exactly; the anthropic cut "with colour" selects the empty set). In every one the hub's own pattern has period 8 (the octagon's) and
   the 24 is the E8 ring's 6 (period 6 or 3) side by side with the octagon's 8. The E8 gate's on-counts in the 8 ticks before the three
   pulses are, sorted, exactly (1,1,2) in 1 of 2 classes and (2,3,3) in the other: no other triple occurs (exhaustive); in time order
   they are rotations of (1,1,2), (1,2,1), (2,1,1) and (3,3,2), (3,2,3), (2,3,3). The single pulse (run 753, 760): in every single-pulse
   24-cycle with the colour ticking the pulse is one tick before the colour rise (mod 6 = 5) in the plain, landing and return variants
   (252, 70, 44 cycles; 1486592, 666238, 378386 starts); it is NOT so when the hub reads the E8 ring (residues 5, 0, 4 in 65%, 17%, 18%).
   The tower's "550 cycles" is its 6000-start sample (8.86% of 6000 = 531).
C. Ring sizes varied (results_C.json): the same hub net, rings (F,R). Equally spaced pulses at the roof clock with k = day/R_clock appear for
   (3,8) k=3 gap 8, (3,10) k=3 gap 10, (3,4) k=3 gap 4, (4,6) k=2 gap 6, (6,10) k=3 gap 10 (the last without any E8 ring); they do NOT
   appear for (5,8) (predicted 5 gap 8; found only 2 gap 20) or (5,6) (predicted 5, found 3 gap 10). Other equal spacings appear too
   ((4,6): 3 gap 4, 6 gap 2; (3,4): 2 gap 6; (3,6): 3 gap 2): any k equally spaced pulses in a day have gap day/k by arithmetic. The
   bare reader (a NOR of one floor gate and one roof gate, no coupling, results C_bare_reader) has a broad spread of pulses a day for every
   pair, e.g. (3,8): 1 to 7 runs a day, mode 4 (36.7%): "three" is one value of many; no pair has a single number.
   Day = lcm(clock F, clock R) is the frame period of most day-keeping starts in all pairs (day_lcm in the table).
D. Runs 758 and 759 (results_D.json). The rule "the background loop splits the two equal pulses only when its lap shares a factor 3
   with the day, by 3 over its length" reproduces for odd m = 3..39: split = 3/m exactly (1, 0.333, 0.2, 0.143, 0.111, 0.091, 0.077) when 3 | m,
   zero otherwise. For even m my first test ("split iff 3 | m") failed: an even drift ring does not drift (the pattern is a fixed
   alternation), so there is no split at m = 6, 12, ...; the tower's rule is for odd m. Two loops (759): equal lengths add exactly (9 and
   9: 0.667 = 3/9 + 3/9; 15, 15; 21, 21; 27, 27; 33, 33), unequal lengths give less than the sum (27, 33: 0.192 against 0.202;
   9, 15: 0.467 against 0.533): they beat. Loop 3 saturates. The phase of the Fourier mode of the three counts (shift) takes values
   0.52 (= pi/6) to 1.03; none near 2/9 = 0.222 (a guide only).
E. Run 746 exactly: x = (1,0,0): lag covariances 2/9, -1/9, -1/9 (in ninths 2, -1, -1); with the NAND mirror -2, +1, +1: reproduced. In
   the E8 cycles: windows of 8 ticks on a pattern of period 6 land on 6/gcd(6,8) = 3 phases (phases t, t+2, t+4); the counts are s6 plus a
   pair sum, and sum to 4 s6 = the E8 gate's on-ticks in the day (4 or 8 of 24: on-share 1/6 or 1/3). "3c - sum c" gives (-1,-1,2) for
   (1,1,2) and (-2,1,1) for (2,3,3): any three counts with one window one more than the other two give (2,-1,-1) up to sign and rotation.
F. Runs 804, 805 exhaustive (results_F.json, 21 to 23 bits, six wirings each). 804 (single-tick beat into the hub): of the starts on a
   clean clock (75%), a beat once in 8 on a 24-day (16.41% of all starts) leaves the hub DEAD in every case (hub states <= 2): 0 alive in all six wirings:
   reproduced. 805 (windows): the roof holding three gates open: 14.06% of starts alive with exactly 3 distinct hub windows, 2.34%
   dead, in all six wirings (the counts are identical across the six: not checked why). The walk needs 8 against 6: a beat of b ticks
   reaches 6/gcd(6,b) phases of a clock of 6 (checked b = 1..24): b = 6 one phase, b = 8 three. 801 to 803 have no code.
G. The arrow (results_G.json). (i) With the one-way link floor to roof (5-bridge) the floor's rows of the full step table depend
   only on the floor's bits (checked on the whole table: True): the source is untouched, by construction. (ii) Day kept (floor period 6 and
   roof period 8 on cycles of period divisible by 24), floor 3, roof 8, bridge ring B, tap t: up B=3 never; B=5 taps 0, 2, 4: 55.47%,
   52.73%, 47.85% (taps 1, 3: 0%); B=7 taps 0, 2, 4, 6: 53.13%, 50.20%, 46.19%, 40.53% (odd taps 0%); down: 0% for every B and tap; no link
   70.31% (45/64). (iii) The offset: in EVERY surviving up-link cycle all roof rises are an even number of ticks from the floor's rise
   (parity class 0; 100% of 36352 + 34560 + 31360 + 139264 + 131584 + 121088 + 106240 starts); with no link the classes 0, 1 and mixed
   occur (55296, 55296, 73728 starts). So the tower's "pinned at zero, even" holds over all starts of these nets (14 to 18 bits, one wiring per bridge and tap); not proven, and possibly the parity of the path from floor node 0 to roof node 3 (tap + 2 gates), not checked.
H. BOT-180, by Cartan matrix (Bourbaki order 1..8), computed: roots of the first k nodes 0, 2, 4, 8, 20, 40, 72, 126, 240; slabs 2, 2, 4,
   12, 20, 32, 54, 114 = the tower's list; alternating sums 80 and 160; without E1's own 2: 160 and 78. Of the 256 ways to pick slabs,
   only two sum to 80 (they differ by swapping the two slabs of size 2): the alternation is the one choice. Of the 40320 orders of the
   eight nodes, 76 give the alternating split 80:160 (0.19%); the spread is wide (8:232 to 120:120). Z_2 gradings of the roots: 112:128
   only (255 of 255). Z_3 gradings: (72,84,84), (78,81,81), (78,78,84), (57,57,126): no map of the root lattice onto Z_2 or Z_3 (all coweights mod 2 and mod 3) has a class of 80 roots (second reader: none onto Z_4, Z_5, Z_6 either; Z-gradings and other splits not checked). Z gradings
   by one node: levels 56/126/56... (node 8), none with 80. So 80 + 160 is a sum along the tower's node order, not a grading of E8.
J. BOT-177 colourless guess, A GUIDE ONLY, NOT A RESULT (hub = NOR(latch, return), no colour tap, a wiring I guessed; the real wiring of 762 is unknown): three pulses 8 apart in
   21.7% of starts (L=4, nothing reads E8) and 5.5% (return reads E8), against 1.2 to 3.5% with colour: the direction of the tower's
   "16% against 1%" (not equal: guessed gate). By L: 3: 19.9%, 4: 21.7%, 5: 0.8% (plain): parity of the bridge again.

## Slips and failed predictions

- Prediction 2 failed only under my changed criterion (full state period 24). Second reader: with the old code's criterion (colour + octagon frame period 24) three pulses 8 apart occur only when the return reads the E8 ring (1.24%); the 3.48%, 1.34%, 1.42% cycles have frame period 8, their 24 being an E8 ring the frame does not see. Prediction 2 held under the tower's criterion.
- Prediction 1: the tower's "up to 69%" is not the maximum here (67.5%); I had no number for it. Not a failure of the shape.
- Prediction 4 FAILED in its general form: three a day is not clk(F)/gcd of the rings in the bare reader (broad spread); in the
  coupled net the equal spacing at the roof clock appears for F in {3, 4, 6} and not for F = 5.
- My first test of the drift rule ("split iff 3 | m for all m") failed for even m (no drift): rule restricted to odd m.
- First version of the offset class used the tower's first-rise difference, which is not shift invariant when the octagon node rises
  several times; replaced by the set of parities of all (roof rise minus floor first rise), which is.
- Run 1 of the engine with k=12 squarings assumes transients below 4096: asserted by closure and injectivity on every net.

## Limits

Exhaustive for the named nets only (<= 25 bits; ring return 5 with L=7 (26 bits) was not run). The wiring of runs 752 to 754
is a read of the code, not of the tower's drawing. Runs 755, 756, 760 to 769 and 801 to 803 have no code; the single-pulse claim (760)
is tested in the net of 753 and 754, which is my guess of its net. The tower's measured fits are not touched.

## What it is and is not

Computed (a census of every start of each net), not proven in Lean. The day of 24 and its three pulses 8 apart are carried by the two
ring sizes put in (6 or 3 for the colour, 8 for the roof): the hub's pulse train has the octagon's period 8 in every three-pulse
cycle, and the 24 is the E8 ring's 6 against that 8 (colour not ticking). The one-way link is trivial for its source; what
is not trivial is the parity pin, which was shown here by count only. The 80:160 is a sum along an order of E8's nodes, not a grading.
