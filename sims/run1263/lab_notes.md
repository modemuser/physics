# Run 1263: does a net of the model's own gate, wired alike at every place, give a stream at a place that forgets in the mean?

Probe, one round, first reader. Ones and zeros only (tick 0, bit 1), whole-number counts, NO random
numbers anywhere (every start is named below; none is drawn). Asked for by BOT-146 (the assumption
to be named: the machine's stream at a place forgets in the mean) and by the working reading of
the lead (a place is a fixed address in a net wired alike, read once a layer).

**Forgets in the mean, said once.** A stream x(0), x(1), ... of ones and zeros with long-run share ω
of ones (α = 1 − ω) forgets in the mean when the mean, over all windows of L ticks, of (ones in the
window − L·ω)², divided by L·α·ω (the window ratio), tends to one as L grows (BOT-145). A stream that
repeats has a ratio falling to nothing (rigid); a clumped one has a ratio above one.

## Searched first

`scripts/registry.py find`: "forgets in the mean" (BOT-139, BOT-145, BOT-146: the assumption and
the working reading, this run's brief), "widening row" (BOT-139, BOT-140: rule 30 read at an inner
cell chance-like, edges rigid, widening rows of NOR(l, r), NOR(l, c), XOR(l, r) rigid), "lossless
gate ring" (0), "reversible" (BOT-062: a reversible block rule, Critters, built from NOR circuits,
a bijection on the box; WAL-142, the adopted heat), "gate row" (0), "period ring" (0).
`scripts/seen.py`: "toffoli ring" (0), "reversible cellular" (0), "second order NOR" (0), "rule 30"
(31 lines, all run 1262 and its records).
So: no run on the map runs a row or ring of the three-in-three-out gate (t ← t xor NOR(x, y)) wired
alike at every place; run 1262 ran three widening rows of two-input gates and rule 30; BOT-062 has
a reversible block rule (Critters) built of NOR circuits in Lean, about its being a bijection and
its fairness over a law of starts, not about one run's stream at a place. The question is new on
the map. The second-order form x(t + 1) = x(t − 1) xor f(neighbours at t) is a textbook way to
make any rule reversible (Fredkin's); here it is simply the floor gate with its third wire taken
from the place's own last value: named as a wiring, put in.

## Tested

The measures, on every stream at a place (code in run.py; `measure` follows run 1262's):
- shares: ω own share over all ticks of the run, α = 1 − ω; first half against second half;
- window ratio WR(L) at L = 10, 100, 1e3, 1e4, 1e5 where the run has at least 10·L ticks; and the
  same on the thinned sub-streams x(m·n + r), m = 2, 3, 4, every offset r (reported: the offset
  r = 0 and the range over offsets);
- neighbours NB(d): share of n with x(n) ≠ x(n + d) over 2αω, d = 1, 2, 3, 5, 10, 100;
- blocks: distinct blocks of length k = 1..20 over the count independent draws of the same share
  would show in as many ticks (a formula, no draws);
- period: on a ring (a finite box) the run is searched for its lead-in and period (exact, by keeping
  every state seen, up to a cap of ticks named per part); on a widening line none is expected.
How each stream is read: the value at one fixed address (named per machine: the seed's place 0, or
place N//2) once a tick, in tick order. Nothing else is read in the stream.
Verdict (set before running): rigid if a period is found within the run, or WR(1e3) < 0.05;
forgets in the mean if WR(L) is within the band of one at every L checked, on the whole stream and on
the thinned streams (m = 2, 3, 4, every offset); in between otherwise. The band: 5%, widened to
3·√(2L/n) where n is the stream's length (the size by which a chance stream's WR(L) scatters when it
rests on only n/L independent windows, by hand: the mean of n/L independent squares of a unit normal
has spread √(2L/n)); so at n = 2^20, L = 1e4 the band is ±0.41 and at L = 1e3 ±0.13; at L ≤ 100 it
is 5%. Run 1262's rule 30 (WR 0.93 at 1e4) is rerun as the control the band must pass.

Machines (exact definitions in run.py and results.json; every wiring put in):
- A. One two-input gate a cell, x'(i) = G(x(i + a), x(i + b)), a < b in {−2..2} (10 pairs), G NOR
  and NAND and, to widen the class, all 16 two-input gates; on a widening line from one bit (row
  at tick t = cells −t..t; cells outside read as ticks) and on rings N = 31, 61, 127, 1021 from one
  bit at place 0.
- B(ii). The three-in-three-out floor gate t ← t xor NOR(x, y), every place alike:
  (ii-a) order k = 2, 3, 4: each place holds its last k values; x(t + 1, i) = x(t + 1 − k, i) xor
  NOR(x(t, i + a), x(t, i + b)), the target wire the place's oldest value, the two controls the
  newest values of places i + a, i + b (10 pairs), all places at once (the controls are only read,
  so the step is one-to-one); start: x(0) one bit at place 0, older layers all ticks;
  (ii-b) three wires a place (p, q, r): the gate r ← r xor NOR(p, q) at every place, then the
  three wires are given new roles by a permutation π of (p, q, r) (6) and moved by shifts
  (s_p, s_q, s_r) in {−1, 0, 1} (27): 162 wirings, each one-to-one; start: wire r at place 0 a
  bit, all else ticks.
  Rings N = 31, 61, 127 (and small N for periods), and the widening line.
- B(iii). Heat to the wall: each place holds two wires (u, v); wires move by (s_u, s_v) in
  {−1, 0, 1}²; the floor gate (u, v) → (u, v, NOR(u, v)) at each place; one of the three outputs goes
  to the wall (thrown away); the two kept become (u, v) in either order: 9 × 3 × 2 = 54 wirings.
  Rings; lead-in and period from one bit and from a second start (the carry stream of √2 − 1 laid
  along the ring, whole-number rule, named).
- B(i). Widening by the gate's third wire: this is part D(2).
- C. NOR circuits a cell: every function of (l, c, r) that a circuit of k two-input NORs reaches,
  k = 1..5 (inputs l, c, r, and a tick as a fixed input, said separately; a wire may feed several
  gates: copies, put in); the least k for each of the 256 rules; every rule reached with k ≤ 4 run
  on a widening line from one bit, read at the seed's place; then the two two-deep forms of the
  brief with offsets in {−2..2}, and all functions of five neighbours reached by 3 NORs, screened.
- D. The best machine of B or C (1) on the widening line and (2) on a graph whose layer doubles:
  cell j of layer L + 1 reads cells ⌊j/2⌋ + offsets of layer L (each place has two under it, and
  the two differ by which pair they read; exact rule in run.py), and (2') run 1257's 3/2 growth.
  (2a) a path followed down (always the left child; always the right), (2b) the share and spread
  across a layer, read in place order, and thinned.

Added at the coordinator's request before the first real run (our note, no change to the
parts): wherever a three arises from twos with nothing put in, it is reported plainly (periods of
three or a multiple of three, shares of a third and two thirds, the third wire of the gate, three-
input against two-input rules); rings are run at sizes that are multiples of three (30, 33, 63, 129,
1023), powers of two (32, 64, 128, 1024) and others (31, 61, 127, 1021), and the period and verdict
are compared across them. Where a three is only bookkeeping of the chosen wiring, that is said.

## Predicted before (written and saved before the first real run)

The lead's:
1. Every row of a single two-input NOR, wired alike, is rigid.
2. The three-in-three-out lossless gate on a ring repeats with a period that grows fast with ring
   size, and over a period a place's stream forgets in the mean for some local wirings: a reversible
   box that mixes. Least sure of this one.
3. With the heat thrown away the row dies to all alike within a few ticks.
4. Two NORs a cell are not enough for a chance-like widening row; three or four may be.
5. Growth by a factor a layer does not help a stream forget, and makes "a place" ill-defined; the
   line widening one link a tick is the cleaner machine.
6. Where a stream forgets, its shares are a half and a half unless the wiring breaks the balance of
   ones and zeros.
Against the working reading: no net of the model's own gate, wired alike, has a stream at a place
that forgets in the mean. For it: a plain local wiring of the lossless gate that does.

Mine, where I add or differ:
- A, by hand before running: a rule reading only x(i + a), x(i + b) is, up to a shift of a cells a
  tick and an interleaving of d = b − a copies, the one rule x'(i) = G(x(i), x(i + 1)). So the ten
  offset pairs are one rule per gate read along ten different lines; for NOR that rule is
  Wolfram's 3 (or 17) shifted, which settles to stripes. Prediction: every NOR and NAND row rigid,
  on the line and on every ring; and all 16 two-input gates rigid at a place from one bit (XOR and
  XNOR are additive: Pascal's triangle mod 2, a place's stream periodic by Lucas's rule). Guess 1
  holds and widens to every two-input gate.
- B(ii-a), where I am surer than the lead: the floor gate already holds a parity (t xor ...), the
  step run 1262 found needed (rule 30 = l xor (c or r)). Order 2 with offsets (−1, +1) is the
  reversible form of NOR(l, r) (Wolfram's 5R); with controls at i + a, i + b and the target at i
  by hand the space-time splits into two classes of i + t (mod 2) that never meet exactly when a
  and b are both odd (the target (i, t ± 1) and the controls (i + a, t) are then in one class), so
  for (−1, +1) the stream at a place interleaves two unlinked streams; thinning by 2 will show it. I predict
  at least one offset pair at order 2 forgets in the mean on the widening line and on rings of
  N ≥ 61 over 2^20 ticks, share 1/2 within 0.01; pairs (0, 1) or (−1, 0) (the centre as a control)
  more rigid; small rings (N ≤ 12) repeat within the cap with periods growing roughly like 2^N or
  faster; over one full period the share is an exact fraction near 1/2. Orders 3 and 4 like order
  2 or more mixed.
- B(ii-b) partitioned, three wires a place: if π leaves the target's role on the same wire, the two
  control wires are never targets and never change (the gate passes them), so those wirings are
  rigid by construction (by hand: 2 of the 6 role permutations fix r... every π with π(r) = r). With
  roles cycling (p → q → r → p) and unequal shifts I expect some to mix, fewer than in (ii-a).
- B(iii): every one of the 54 dies to a short cycle (period at most a few times N) within about N
  ticks, never forgets; many to all alike; agrees with guess 3 except that "a few ticks" will be
  about N ticks on a ring of N where a pattern has to drift out.
- C: k = 1: 3 functions of two of l, c, r up to roles (NOR, and NOT); k = 2, 3: monotone-like and
  simple rules, all rigid or class-2 from one bit. Rule 30 (and its mirror 86, complements 135,
  149) needs 5 (run 1262 found none with 4; recomputed here). I predict no rule of (l, c, r) with
  k ≤ 4 forgets in the mean from one bit (guess 4's "three or four may be" fails), so the least is
  5 for a row with one time level. With the floor gate's parity counted as one gate, the least is
  one gate a place at order 2 (B ii-a). Radius-two circuits of 3 NORs: none forgets.
- D: on the doubling graph a path has about log2(width) ≤ 24 ticks, too short for any window ratio
  beyond L = 10 (guess 5 holds); across a layer a chance-like rule gives a layer whose spread in
  place order is near chance, but that is a spread across places, not a place's stream. The 3/2
  graph as in run 1262. The choice changes what "a place" is, not the shares of the rule.
- E: shares 1/2 where a reversible rule forgets (guess 6 holds); no third, no 0.382 at a place of
  any forgetting stream; 0.382 only in run 1257's answers stream, which is not a place.

## Results

Runs (one round; logs run_part1..7.log; all numbers in results.json under the part names; everything
computed, no random numbers): `run.py CTRL A B3 C` (192 s), `run.py B2A B2B C5`, then follow-ups
added after seeing results and named as such: `B2C` (the role three-cycle across ring sizes, asked by
Our note on threes), `B2R` (order-k from a √2 start), `D`, `PH` (a check of my own mid-run
guess), `DC` (the cone, after the widening line came out rigid), `B2L` (large rings). WR = window
ratio, own share; "thinned" = every 2nd, 3rd, 4th tick, every offset; NB = neighbours over 2αω.

Control. Rule 30 at the seed's place, 2^20 ticks: WR 1.00, 0.99, 1.00, 0.93, 0.70 at L = 10..1e5;
thinned by 2 within 0.81 to 1.03; NB(1) 1.001; blocks of 20 at 99.95% of chance: passes the band
(the 0.70 at 1e5 rests on ten windows, band ±1.31). The band rule works as meant on the control.

A. One two-input gate a cell (160 rows on the line, 2^15 ticks; 520 rings, 2^18 ticks).
- Line, from one bit, cell 0: 156 of 160 rigid (repeat or WR(1e3) < 0.05). The four others are XOR
  and XNOR at offsets (−2, 1), (−1, 2): clumped (WR 1.5, 6.6, 27.5; 170 blocks of 20 against
  5422): in between, not forgetting. Every NOR and NAND row rigid; NOR(x(i − 1), x(i)) settles at the
  seed's cell to period 3, share exactly 1/3.
- Rings N = 30, 31, 32, 33, 61, 63, 64, 127, 128, 129, 1021, 1023, 1024, one bit at place 0: every NOR
  row has lead-in 0 and period 2 (offsets (−1, 1), (−2, 2)) or 2N (the other eight pairs), share at
  place 0 exactly (N − 1)/(2N) over the period, or all bits; every NAND row period 2 after one tick,
  share 1/2. No dependence on N being a multiple of three or a power of two. XOR and XNOR (linear
  rows): at N a power of two they die to all alike (period 1 after N/2 or N ticks); at N = 61, 1021
  no repeat within 2^17, and those streams are clumped (WR rising to 3 to 243 at 1e4); periods
  2^10 − 1 at N = 33 and 2^14 − 1 at N = 129 (multiples of three as arithmetic of twos, bookkeeping).
  No two-input row forgets on any ring or line tried. By hand (before running, held): a rule reading
  x(i + a), x(i + b) is d = b − a interleaved copies of G(x(i), x(i + 1)) read along a line that
  moves a cells a tick: the ten offset pairs are one rule per gate.

B(ii-a). Order k = 2, 3, 4, the floor gate with the place's own oldest value as the third wire
(30 wirings). None forgets, anywhere.
- Widening line from one bit (2^16): 27 of 30 rigid (shares 1/4, 1/3, 1/2, 2/3, 3/8 ...), three in
  between (clumped; k = 3 (−2, 2), k = 4 (−2, 1), (−1, 2)).
- Rings N = 31, 32, 33, 61, 63, 64, 127, 128, 129, one bit, 2^20 ticks: 39 repeat, 231 in between,
  0 forget. The in-between ones are either clumped (WR(1e3) 3 to 220, e.g. k = 2 (−2, −1): 134 to
  223) or below one and flat (k = 2 (−1, 0), (0, 1), (−2, 0), (0, 2): share 0.333, WR about 0.23 at
  every L, but thinned by 2 at 2 to 6: a flat ratio by cancellation between residue classes, the
  same trap as the last second read).
- From a √2 start on every layer (B2R, N = 63, 64, 127, places 0 and N/2, 180 streams): 0 forget,
  106 rigid, 74 in between. So the start is not what keeps them from forgetting.
- Small rings (the start returns, since the step is one-to-one): k = 2 (−1, 1) periods 5, 12, 11,
  30, 17, 48, ... (about 3N or 8N, short); k = 2 (−2, −1) up to 1150 at N = 17; k = 3, 4 up to
  ~1e6 at N = 11, and above 2^21 for k = 4 (−2, 1) from N = 7.
- My own mid-run guess (PH, not in Predicted before): that the clumps are long runs of the uniform
  background's cycle. Failed: the stream sits in the background cycle less than 0.3% of the ticks;
  instead the local share drifts slowly (blocks of 1000 ticks between 0.37 and 0.94).
- The uniform state of order k cycles with period 2^k − 1 for k = 2, 3, 4 (3, 7, 15), not in general (second read: k = 5 gives cycles 3, 7, 21; k = 8 gives 3 and 63). At order two this agrees on its cycle with
  x(t + 1) = NOR(x(t), x(t − 1)) on a place (it is x(t − 1) xor NOT x(t), which keeps all bits fixed where NOR would lose): 1, 0, 0, 1, 0, 0: period three, share a third, from two
  wires and one NOR with nothing else put in.

B(ii-b). Three wires a place, gate r ← r xor NOR(p, q), then roles permuted and wires shifted (162
wirings; screen at N = 61, 2^16 ticks: 48 forget, 24 in between, 90 repeat).
- Identity roles and the swap of the two controls (54): repeat, as predicted.
- Swaps that move the target into one control slot and leave the other control slot in place (54):
  by hand, that control wire never takes an answer, so it stays all ticks from this start, and the
  gate is r ← r xor NOT q, an affine (xor-only) machine; the computation agrees: they forget at
  N = 61 only from one bit (period beyond 2^20, like the XOR rings) and repeat at N = 63, 64, 127. Second read: from the √2 start they forget at N = 127 too ((2, 1, 0) with shifts (−1, 0, 0): WR 0.998, 0.988, 1.016, 0.855, 0.735), so the window measure does not tell a NOR at work from xor driven by a moving fixed pattern. Not NOR at
  work; set aside.
- The three-cycle of roles (new p = old q, new q = old r, new r = old p: each wire takes the answer
  one tick in three and is a control the other two) (54): at N = 61, 2^16: 24 forget, 12 in between,
  18 repeat. Six shift classes up to mirror were run at 18 sizes (B2C, 2^20 ticks, one bit on wire r
  at place 0, stream = slot r at place 0):

  | shifts | forgets at | in between at |
  |---|---|---|
  | (0, −1, 0) | 60, 61, 63, 65, 96, 127, 128, 129, 255, 256, 257 | 16, 30, 31, 32, 33, 48, 64 |
  | (0, 0, −1) | 60, 61, 63, 65, 96, 127, 128, 129, 257 | 16 to 48, 64, 255, 256 |
  | (−1, 0, −1) | 61, 63, 65, 127, 128, 129, 255, 256, 257 | 16 to 60, 64, 96 |
  | (−1, −1, 0) | 61, 63, 65, 127, 129, 255, 256, 257 | 16 to 60, 64, 96, 128 |
  | (−1, −1, 1) | 61, 63, 127, 129, 255, 257 | every even N (WR flat near 0.5), 31, 33, 65 |
  | (−1, 1, −1) | 63, 65, 127, 129, 255, 257 | every even N (WR flat near 0.5), 31, 33, 61 |

  A forgetting stream, (0, −1, 0) at N = 127: share 0.5002 (halves 0.4996, 0.5008); WR 0.99, 1.00,
  1.01, 0.95, 1.32 at L = 10..1e5; thinned by 2, 3, 4 at every offset within 0.59 to 1.24 at 1e4
  and 0.85 to 1.09 at 1e3; NB 1.000, 1.003, 1.000, 1.001, 1.000, 1.000 at d = 1, 2, 3, 5, 10, 100;
  every block of 16 present, blocks of 20 at 99.95% of chance. At N = 61, 63, 128, 257 the same to
  within the band. No period within 2^20 at any N ≥ 16 run.
  Periods, exact, from one bit (B2C, cap 2^23): N = 2: 4 to 42; 3: 113 or 339; 4: 84 to 2444; 5:
  4385 (all six); 6: 1356 to 146220; 7: 128772 or 599340; 8: 100 to 4204664, and above 8388608 for
  (−1, 0, −1). The state count is 2^(3N); at N = 7, 599340 is 0.29 of the 2^21 states: the orbit
  from one bit covers a large share of the box. A reversible box that mixes (guess 2 holds here).
- Large rings (B2L, 2^20 ticks): at N = 1021 all six in between, at N = 4093 clumped (WR(1e3) 2.1 to
  3.8, up to 14 at 1e4 for (0, 0, −1)); only (−1, 1, −1) stays near one. The bigger the ring, the less
  the stream forgets within a fixed run, from one bit. Second read: this is the one bit's slow spread, not the ring: at N = 4093 the first quarter is clumped (WR(1e3) 5.4 to 11.8), the last quarter near one; from the √2 start N = 1021 and 4093 pass from the first tick.
- The same gate on a line widening one place a side a tick, places outside held at ticks (D line,
  2^18, places 0, ±10, 100): rigid at every place for five classes, exact tail periods 21 with 8 ones
  (share 8/21), 4 with 2, 9 with 3 (share 1/3); (−1, 1, −1) clumped (WR 1.0, 1.4, 2.9, 3.7).
- On the cone (DC: an unbounded row all started at ticks, one bit at place 0, nothing masked or fed;
  the seed's influence widens one link a tick): rigid at every place read for five classes, back in
  the all-ticks background cycle (period 4, share exactly 1/4); (−1, 1, −1) in between (one residue
  class of the thinned-by-2 stream rigid, WR 0.0). So for five classes the wave passes a place and leaves. Second read: (−1, 1, −1) splits the net into two halves (place plus tick even or odd) that never meet; one bit seeds one, and the seeded half stays active at every place read; from a block of 63 places both halves stay active, the inner quarter 87% off the background to 2^18 ticks, place 0 at share 0.501, WR 0.996, 1.000, 1.135, 0.987 at L = 10 to 1e4;
  on a ring it comes round again and again, and only then does the place's stream forget.

B(iii). Heat to the wall (54 wirings x 9 ring sizes x 2 starts = 972 runs). Every run settles within
at most N − 1 ticks into a cycle of period 1, 2 or 3, or N, 3N/2 (even N), 2N or 3N; none ends all
alike (counted: 0 of 972); every one rigid. Where the kept pair is (v, NOR(u, v)), a place runs
x(t + 1) = NOR(x(t − 1), x(t)): period three, share a third (36 runs with share 1/3 at place 0).
Shares at place 0 over the period, most often: 1/2, 1, 0, 1/3, and fractions like 1/64, 1/128, 1/30,
65/128 (exact counts over the period).

C. NOR circuits a cell.
- Least two-input NORs for each of the 256 rules of (l, c, r), no tick input: 3 rules need none, 6
  need 1, 13 need 2, 26 need 3, 43 need 4, 48 need 5, 117 need more (with a tick as an input: 4, 7,
  12, 25, 43, 48, 117). Rule 30 and its mirror 86 need 5 (run 1262's count confirmed); their
  complements 135, 149 more than 5.
- All 256 rules on a widening line from one bit, 2^16, cell 0: forget: 30, 86 (5 NORs), and 45, 75,
  89, 101, 135, 149 (more than 5); in between: 137, 161, 193 (5), 126, 129, 169, 225 (more); all
  others rigid. No rule with 4 NORs or fewer forgets.
- Five cells (offsets −2..2), every function reached by 3 NORs (181 up to mirror) and by exactly 4
  (594 more), tick allowed as an input, which includes both two-deep forms of the brief: screened on
  a widening line at 2^12 (WR(10), WR(100), thinned-by-2 WR(10) in [0.8, 1.25], NB(1) in [0.9, 1.1];
  rule 30 passes this screen: 0.975, 0.993, 0.92 and 0.93, 0.98): none passes. So the least is 5
  NORs a cell (rule 30 or 86), for reach one; for reach two, more than 4 (5 not scanned).
- Counted as the floor gate, the three-cycle ring in B(ii-b) needs one gate a place a tick. Second read: a change of unit; the write r xor NOR(p, q) is NOT rule 30 of (r, p, q) (rule 225, six NORs), so the ring and the row forget by one function.

D. Line against growth by a factor.
- The line: see B(ii-b): fed ticks at the edges, rigid; as a cone, rigid for five classes; for (−1, 1, −1) and its mirrors an active region grows and stays (second read). The ring of fixed size is not
  the only form in which our gate's stream forgets.
- Doubling (each place of layer L has two under it; place j of layer L + 1 takes slot k's wire from
  place ⌊j/2⌋ − sh[k] of layer L; every wire goes to two places: copies, put in): from one place,
  every layer stays all alike for ever (by hand: two copies of one place are alike, and a step that
  treats every place alike keeps them alike; computed to layer 22): no distinction is ever made.
  From a first layer of 16 places with one bit (put in): the seed's region keeps a fixed fraction of
  each layer, share across layer 22 between 0.03 and 0.10, clumped across (WR 10, 99, 970 at 10,
  100, 1e3: in between). A path followed down (always the left child, always the right) has 19 to
  23 ticks: shares 5/19, 6/23, too short for any window ratio. Growth by 3/2 (run 1257) was not
  rerun: run 1262 found about 40 ticks a place.
- So the choice changes the answer: on a fixed ring the gate's stream forgets; on a line or cone
  widening one link a tick it does not for five classes and does for the (−1, 1, −1) family (second read); with doubling nothing is made at all from one
  place. "A place followed in time" is a fixed address on the ring and the line, put in; on the
  doubling graph it is a chosen path, put in, with about log2 of the width in ticks.

E. Shares. Every stream that forgets has share 0.4990 to 0.5011 (long-run estimates over 2^20 ticks,
first and second halves within 0.0014); the share does not depend on the shift class, the place, or
the ring size beyond that. No forgetting stream has a third, two thirds or 0.382. Exact shares seen
in rigid streams: 1/3 (NOR(l, c) on the line; order-2 rings with a centre control, long run 0.333;
heat-thrown rings; the three-cycle gate on the line, period 9), 1/4 (the cone's background), 8/21 =
0.38095 (the three-cycle gate on the line, period 21; close to but not 0.382), (N − 1)/(2N) (NOR
rings). One in-between stream depends on three dividing N: order 3, offsets (−1, 2): share 0.413 at
N = 33, 63, 129 and 0.380 to 0.383 at N = 31, 32, 61, 64, 127, 128 (long-run).

Threes, as the machines give them (our note):
- From one NOR whose answer is copied to both inputs, one copy a tick late (a copy and one stored bit, put in; the same NOR with no delay runs 1, 0, period two, and longer delays give 4, 5, 7): x(t + 1) = NOR(x(t), x(t − 1)) runs 1, 0, 0:
  period three, a third. It is the uniform state of the order-2 floor-gate ring (2^2 − 1 = 3; order
  3 gives 7, order 4 gives 15), the heat-thrown place with kept pair (v, NOR), and NOR(l, c) at the
  seed of a widening line. Every one of these is rigid.
- The gate's three wires for two (WAL-143): from one bit the only wiring of our gate found to forget is the one (second read: from the √2 start the wirings with a never-target wire forget too)
  where the three wires take the answer in turn, one tick in three. The three is the gate's count of
  wires (forced by two in, three out); the turn-taking is a wiring, put in. Wirings in which one
  wire never takes an answer reduce to xor-only machines.
- Three-input against two-input: no two-input row forgets; among rules of three cells, the fewest
  NORs for one that forgets is 5; the floor gate (three wires in, three out) does it in one gate a
  place on a ring.
- Ring sizes: multiples of three behave like their neighbours in every family except one in-between
  share (0.413 against 0.38); evenness matters more (two shift classes of the three-cycle are flat at
  half size on every even ring) and powers of two most (XOR rings die; N = 16, 32, 64 in between).
- Periods: 3, 9 and 21 on the line; 3N in the heat-thrown rings; 339 = 3 x 113 at N = 3; 2^10 − 1 and
  2^14 − 1 in XOR rings (arithmetic of twos, bookkeeping).

## Slips

- The first PH check crashed for order 4 (a slice too short for period 15); fixed and rerun, numbers
  above are from the rerun.
- My Predicted-before note on B(ii-b) said "π(r) = r" makes rigid; the real reason a wiring fails is a
  control wire that never takes an answer (then the gate is xor-only); the identity and the
  control-swap repeat, the other two transpositions are affine and forget only at N = 61.
- The verdict band is tight at short L on thinned streams: N = 64, (0, −1, 0) fails on one thinned
  number (1.078 at L = 100, every 4th tick, 2.8 times the chance scatter); "in between" near the band
  edge is not a strong statement either way.
- Follow-up parts (B2C, B2R, PH, DC, B2L) were added after the first results; each is named above.

## Limits

- 2^20 ticks a stream at most (2^18 on lines); a ring's "forgets" means no repeat and the band met
  within the run, not for ever; the periods are finite (BOT-116) and grow fast with N.
- Starts: one bit, or the binary places of √2 (named, believed chance-like, not proven). Nothing else.
- Five-cell circuits of 5 NORs and wider reaches not scanned; heat-thrown kinds only the 54 listed.
- Doubling run only for the three-cycle gate, with copies put in; 3/2 growth not rerun.

## What it is and is not

- It is: a computation that a ring of fixed size of the floor gate, every place alike, the three
  wires taking the answer in turn, gives at a fixed place a stream that forgets in the mean (window
  ratio within the band at L = 10..1e5, thinned by 2, 3, 4, neighbours within 0.3% at six lags,
  blocks of 20 at chance), share a half, for most sizes from 60 to 257 within 2^20 ticks; that the
  same machine on a line or cone widening one link a tick is rigid at a place from one bit; that no
  row of one two-input gate, no rule with 4 NORs or fewer (reach one or two), no order-k wiring and no
  heat-thrown wiring forgets.
- It is not: a proof of forgetting for any machine; it says nothing of other starts than the two
  named; "forgets" on a ring is a statement about a closed box whose wave comes round, and a larger
  ring forgets less in the same time.
- For the working reading: not against it, as corrected by the second read (a net widening one link a tick, read at a fixed
  address): our gate there gives a rigid stream for five of six classes; for (−1, 1, −1) the half the start seeds stays active, chance-like at L up to 100, mildly clumped at 1e3 to 1e4 from one place, within the band from 63 places (second read). For a reading in which a place is in a
  closed box of fixed size: our gate does forget, with one wiring put in (roles in turn).
