# Run 1265: the tower's clocks redone, ring sizes as variables

First reader. One round. Ones and zeros and whole numbers only; no random numbers anywhere
(every count below is over ALL starts of the stated network, or the restriction is named).

## Searched first

`registry.py find`: "ring of NOR" (nothing), "odd loops tick" (BOT-060, BOT-160), "day 24 clock"
(BOT-169, BOT-170, BOT-171 to BOT-178, BOT-066, BOT-155, BOT-163), "return wire" (BOT-161, BOT-183,
BOT-187, WAL-155). `seen.py`: "ring oscillator" (only BOT-160), "period clock day", "latch even"
(BOT-164, BOT-177, MAT-094). Nothing on the map redoes a ring of NORs or the day; BOT-066 (Lean,
TopDown/Floor/NandLoop, NandValve, NorValve) is the one proven piece and it fixes the tower's wiring:
in our wiring of runs 679-680 (sims/run921/classify921.py, TopDown/Floor/NandLoop.lean) a
ring is a chain of ONE-INPUT NORs, `a1 = NOR(a0)`, i.e. NOT of the predecessor, and a feed enters a
ring gate as the second input of a two-input NOR, `b0 = NOR(b4, a2)`. BOT-060's second reader
already judged "odd loops tick, even remember" to be parity, not three.

## Tested

The machine: plain NOR gates, all firing together each tick. Wirings of a ring of n gates
(gate i, indices mod n), each a case:
- W1 "predecessor twice" (the tower's, run 921): x_i' = NOR(x_{i-1}, x_{i-1}) = NOT x_{i-1}.
- W2 "both neighbours": x_i' = NOR(x_{i-1}, x_{i+1}).
- W3 "predecessor and itself": x_i' = NOR(x_{i-1}, x_i).
- W4 "two predecessors": x_i' = NOR(x_{i-1}, x_{i-2}) (n >= 3; the ring form of BOT-147's NOR
  fed its last two answers).
A1 every start for n = 1..16; A2 what makes an even ring tick with period n; A3 the rotor; B1 two
rings unlinked; B2 one-way and two-way links through chains of k NOT gates (k = 1..8), and the
tower's named five-ring bridge; B3 return wires; C1 FLOOR_RING in {3,5,7} x ROOF_RING in {4,6,8,10}.
Settings read through sims/params.py (FLOOR_RING, ROOF_RING, FLOOR_CLOCK, ROOF_CLOCK, DAY,
RETURN_LENGTHS_KEPT, BRIDGE_LENGTHS_DAY, ONE_WAY_BRIDGES), overrides in code for C1 (register not edited).

## Predicted before (saved before the first real run)

The lead's guesses:
1. A ring of n NORs, each reading its two neighbours, has no fixed state when n is odd and has them
   when n is even; the main cycle of an odd ring has period 2n. So "odd loops tick, even loops
   remember" and FLOOR_CLOCK = 2 x FLOOR_RING are theorems for every odd n.
2. The roof's 8 does not come from a plain even ring; it needs something more (a twist or a feed).
3. Two unlinked clocks tick at the least common multiple; the tower's 70% is the share of starts in
   which both rings are on their ticking cycle, and it reproduces for some wiring.
4. One-way links keep the day more often than two-way ones; the exact bridge lengths (3, 4, 8
   against 5, 6, 7) reproduce only in part.
5. Return wires: kept when the delay keeps the ring's own phase, in line with the tower's rule; the
   rule is provable.
6. Nothing simple singles out (3, 8) among nearby pairs, except that 24 is the smallest day
   divisible by both 3 and 8 with both rings ticking. Least sure of this one.

The first reader's own, by hand before running (where they differ):
- R1. Guess 1 holds for W1 (the tower's wiring), not for W2: with both neighbours the ring of three
  has fixed states (100: NOR(0,0)=1, NOR(1,0)=0, NOR(0,1)=0), so W2 contradicts "three can never
  settle". For W1 by hand: T^k(x)_i = x_{i-k} xor (k odd), so T^n = identity (n even) or
  complement (n odd); every start is on a cycle (T is one-to-one), odd rings have no fixed state,
  even rings exactly two (the alternating states); periods divide 2n (odd) or n (even).
- R2. Guess 2 fails for W1: an even ring of NOT gates ticks with period n from every start except
  the few with a shorter spatial period; for n = 8 that is 256 - 16 = 240 starts at period 8.
  So the roof's 8 is the plain octagon in the tower's own wiring; "even loops remember" only means
  "have two fixed states (out of 2^n)".
- R3. Side by side (W1, 3 and 8): period 24 exactly when the triangle has period 6 (6 of 8) and the
  octagon period 8 (240 of 256): 1440 of 2048 = 45/64 = 70.3%. The tower's 70% reproduces exactly.
- R4. The triangle's stream at one gate is 1,1,1,0,0,0 (share 1/2, period 6), NOT BOT-147's 1,0,0
  (share 1/3, period 3). A ring of three NOT gates is one NOT fed its own answer from three ticks
  back (y(t+3) = NOT y(t)), not one NOR with a memory of two.
- R5. Return wire into the ring of three (W1): by hand the free 6-cycle passes undisturbed exactly
  when the loop length L through the return is 0 or 3 mod 6 (a multiple of 6, or an odd multiple of
  3); L = 1, 5 mod 6 disturb it; whether the disturbed ring still ticks I cannot say by hand. So the
  tower's "every odd length is kept" may fail in this wiring (its ring was a hub, not this).
- R6. One-way into the octagon from the triangle: unsure; down (octagon into triangle) I expect the
  triangle, forced by a period-8 signal, to lose period 6 often.

## Results

All counts below are computed over every start of the stated network (exhaustive), unless a
restriction is named. Lean: `TopDown/Floor/RingClocks.lean` (checked with `lake env lean`, exit 0,
no warnings, standard axioms only). Runtime about 90 s.

### A1. Rings, every start, n = 1..16 (results.json "A1")
- W1 (tower's wiring, NOT of the predecessor): T is one-to-one, every start is on a cycle (lead-in
  0). Odd n: no fixed state; periods 2 (only 00..0 and 11..1) and divisors of 2n; the share at the
  full period 2n is (2^n - 2)/2^n for prime n (3: 6/8; 5: 30/32; 7: 126/128). Even n: exactly two
  fixed states (the alternating ones), periods divide n; at period n: 4: 12/16, 6: 54/64,
  8: 240/256, 10: 990/1024. The count law by hand, which is the binary necklace count (d L(d) starts at least period d for even n, e L(e) at period 2e for odd n, L the number of binary Lyndon words) (k even: 2^gcd(k,n) states repeat after k
  ticks; k odd: 2^gcd(k,n) if n/gcd(k,n) is even, else none) matches the computed counts for
  every n = 1..16. PROVEN in Lean for every n: the shift-and-flip formula, no fixed state for odd n,
  exactly two for even n, every start back after 2n (n for even n), least period of the one-bit
  start 2n (odd) or n (even), n >= 3.
- W2 (both neighbours): every n has fixed states, including odd n (n = 3: 3 fixed states, 100,
  010, 001); no period above 2 for any n. "Three can never settle" FAILS in this wiring (Lean:
  `bothNeighbours_three_settles`).
- W3 (predecessor and itself): no fixed state for ANY n (odd or even); n = 3 has periods 2 and 3
  only; for n >= 4 the longest period is 2n (n = 8: 200 of 256 starts at period 16, 8 at period 8).
  Odd/even makes no difference to settling.
- W4 (two predecessors): fixed states exactly when 3 divides n (3 of them); otherwise as W3. The fixed states are BOT-147's stream 1, 0, 0 laid round the ring (along the ring x_i = NOR(x_{i-1}, x_{i-2})); they exist exactly when the ring holds whole copies of it. The three is the length of that stream, set by a memory of two: bookkeeping, not a three from twos.
So the tower's sentence "odd loops tick, even loops remember" holds in W1 only, and there only as "only even rings can hold still": even rings tick from all but a few starts (254 of 256 for n = 8).

### A2. The roof's 8
In W1 an even ring needs nothing more: it ticks with period n from all but the starts with a
shorter spatial period (octagon: 240 of 256 at period 8, 12 at 4, 2 at 2, 2 fixed). Tower register
says "98% of starts tick" for the octagon (692-693, random starts); here 254/256 = 99.2% tick
(period > 1) and 240/256 = 93.75% tick at exactly 8. Second read: 252/256 = 98.4% have period above 2, and that is the tower's 98%. Its whole list of tick shares (E3 75%, E4 75%, E5 94%, E6 94%, E7 98%, E8 98%; E4 holds 12%) is exactly the W1 share of starts with period above 2 (6/8, 12/16, 30/32, 60/64, 126/128, 252/256; fixed 2/16): the tower counted the all-on/all-off blink as not ticking, and its single rings were W1. A twist (an extra NOT, making the loop odd)
would turn the even ring into an odd one with period 2(n+1); not needed. In W3/W4 the 8-ring's
longest period is 16, not 8.

### A3. The rotor (n = 3, W1)
From 100: 100, 101, 001, 011, 010, 110, back at tick 6 (Lean `rotor_three`). Read as the colour
phase sum_k x_k e^{2 pi i k/3} (a reading): constant size, the phase steps by -60 degrees each tick
(300 mod 360), one full turn in six ticks. At one gate the stream is 1,1,0,0,0,1 (share 1/2,
period 6); proven for every odd ring and every start: y(t + n) = NOT y(t), exactly n ones in every
2n ticks. BOT-147's NOR fed its last two answers runs 1,0,0 (share 1/3, period 3). Not the same
machine: the ring of three is one NOT fed its own answer three ticks back.

### B1. Side by side, unlinked (W1, 3 and 8)
Joint least period = lcm of the two least periods (Lean, any sizes). 1440 of 2048 starts tick at 24
= 45/64 = 70.3% (Lean `day_share_three_eight`, exact). The tower's 70% REPRODUCES, exactly, in W1.
Other wirings: W2 day 2 (nothing ticks above 2), W3 floor clock 3 and roof 16, day 48 (600/2048),
W4 day 16. Only W1 gives 6, 8, 24 and 70%.

### B2. Links (W1, floor 3, roof 8; the feed enters as the second input of a ring gate, as in run 921)
- A one-way wire up (floor gate into roof gate), direct or through a chain of k = 1..8 NOT gates:
  the day survives in 0 starts for every k. Whenever the floor ticks at 6, the roof FREEZES (into
  its alternating latch); the roof keeps 8 only when the floor sits on its 000/111 blink.
  Reason, and it is a choice of the link: a feed enters a NOR's spare input and NOR(x, f) is at most NOT x, so every link here can only write zeros (proven part in Lean, `fed_lap`): one lap later the roof's entry gate holds its value AND
  NOT the input, so ones are only erased; the floor's stream 111000 puts a one into both parity
  classes, and the lap classes of 8 meet the 6-tick stream in parity classes (by hand).
- One-way down (roof into floor), k = 0..8: 0 starts keep the day; the floor keeps 6 in only
  6/2048 (k = 0) to 1608/524288 (k = 8).
- Two-way, every pair of offsets: 0 starts keep the day for every k = 0..8 (k <= 4 all starts;
  k = 5..8 RESTRICTED to the 2048 ring starts with every chain gate starting at 0).
- A RING bridge (an odd ring of L NOT gates, its gate 0 reading floor gate 0, roof gate 0 reading
  the bridge's gate t): up, L = 5: taps 0, 2, 4 keep the day in 36352, 34560, 31360 of 65536
  starts (55.5%, 52.7%, 47.9%); taps 1, 3: 0. L = 7: even taps 53.1%, 50.2%, 46.2%, 40.5%; odd
  taps 0. L = 3: 0 at every tap. Down: 0 at every tap for L = 3, 5, 7. Second read: on every surviving cycle the bridge's tap is on at ticks of one parity only, so it erases the roof's lap classes of that parity; only 3 joint cycles survive per tap. The day is kept by a partly erased roof.
  Tower: 54% through a five-ring upward (721), 47% upward, 0% downward, only odd bridges 5 and 7
  (747-748), a three-ring bridge kills (717-724). All of these REPRODUCE in shape and roughly in
  size (55.5/52.7/47.9% against 54/47%); the exact tower wiring and its sampled starts are not on
  disk, so the match of the percentages is a reading, not a reproduction.
- The tower's ladder (18%), latch bridges, antiphase triangles, bowtie: not built (wirings not
  recoverable).
- The tower's bridge lengths 3, 4, 8 carry, 5, 6, 7 lock (762-769): in its setting (a colourless
  loop from a hub to the roof); NOT TESTED here (that setting was not built): no chain of NOT gates of any length 1..8 carries
  the day in this setting, so the rule does not transfer.

### B3. Return wires into one ring (W1; gate r taps, chain of m NOT gates, back into gate 0's second input; loop length L = r + 1 + m)
By hand and checked: seen at gate 0 the ring with a return is ONE NOR gate fed its own past at lags
n and L (with flips by parity). Computed (ring 3, L = 1..18, every placement):
- the clock 6 is kept (in some starts) ONLY for L = 3, 9, 15 (most starts: 6/8 to 26/32; 784/1024;
  41688/131072 at L = 15 where periods 9 and 18 also appear) and L = 6, 12, 18 (229/256, 1030/16384,
  5716/1048576: at 12 and 18 the ring mostly runs the loop's own period 12, 18);
- for every other L (1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17) the clock is kept in 0 starts; the
  ring then runs period L (L even) or L + 3 (L odd), with a few frozen starts for even L.
Ring 5 (clock 10): kept only for L = 5, 10, 15 (96-99%), 0 for every other L checked (1..18).
Rule found: the ring keeps its clock only when the return loop is a multiple of the ring's length
n (by hand: exactly then the free clock passes undisturbed, L = 0 mod n for the lag recursion). The placement L = n, r = n - 1, m = 0 is the bare ring (the return is the predecessor wire itself), kept by construction.
The tower's rule (kept when odd or a multiple of 6; 4, 8, 10, 14, 16 freeze) was NOT TESTED in its own setting (its return ran from a hub ring into the generation clock, and the observable was a frozen row of boxes); it fails in
this wiring: 5, 7, 11, 13, 17 are odd and lose the clock here (they tick at another period; they do
not freeze); 4, 8, 10, 14, 16 lose it too (mostly ticking at L, a few frozen). The tower's ring was a
hub fed by a generation clock and "freeze its row" was about boxes; that wiring is not on disk.

### C1. Ring sizes as variables (overrides in code; register not edited)
| floor | roof | clocks | day | side by side, both rings on their longest cycle | share | direct one-way up/down keeps day | ring bridge L != floor, even tap |
|---|---|---|---|---|---|---|---|
| 3 | 4 | 6, 4 | 12 | 72/128 | 0.5625 | no | yes (L 5, 7) |
| 3 | 6 | 6, 6 | 6 | 324/512 | 0.6328 | yes (2a divides b) | yes |
| 3 | 8 | 6, 8 | 24 | 1440/2048 | 0.7031 | no | yes (L 5, 7) |
| 3 | 10 | 6, 10 | 30 | 5940/8192 | 0.7251 | no | yes (L 5, 7) |
| 5 | 4 | 10, 4 | 20 | 360/512 | 0.7031 | no | yes (L 3, 7) |
| 5 | 6 | 10, 6 | 30 | 1620/2048 | 0.7910 | no | yes (L 3, 7) |
| 5 | 8 | 10, 8 | 40 | 7200/8192 | 0.8789 | no | yes (L 3, 7) |
| 5 | 10 | 10, 10 | 10 | 29700/32768 | 0.9064 | yes (2a divides b) | yes |
| 7 | 4 | 14, 4 | 28 | 1512/2048 | 0.7383 | no | yes (L 3, 5) |
| 7 | 6 | 14, 6 | 42 | 6804/8192 | 0.8306 | no | yes (L 3, 5) |
| 7 | 8 | 14, 8 | 56 | 30240/32768 | 0.9229 | no | yes (L 3, 5) |
| 7 | 10 | 14, 10 | 70 | 124740/131072 | 0.9517 | no | L 3 (5, 7 not run: over 20 bits) |
Rules (computed over these 12 pairs): a direct one-way link (k = 0..3, either way) keeps the day
exactly when the floor's clock 2a divides the roof ring b, and then the day is just b; a ring bridge
of odd length L carries the day up from even taps exactly when L differs from the floor ring a, and
never when L = a (except where 2a divides b). (3, 8) behaves like every pair with 2a not dividing b.
Nothing in the machine singles out (3, 8): its share 45/64 is shared with (5, 4); the only thing
special is that 24 is divisible by 3 and by 8, which holds because the rings are 3 and 8. Second read: every share in the side-by-side column is the product of the two single-ring shares, so it says nothing about the day. Where several pairs of periods share the lcm, the joint period equals the day in more starts: (3, 6) 504/512, (3, 10) 6120/8192, (5, 10) 32760/32768, (7, 6) 7560/8192.

## Slips
- The first B3 bookkeeping wrote ring periods through an odd dict union; rewritten before the
  recorded run. The `twisted` helper was dead code and removed before the recorded run.
- C1b (ring bridges for other pairs) was added after the first pass, in the same round, because
  the ring bridge was the only link that carried the day for (3, 8). Named here, not hidden.
- Lean: an `if_pos`/`ite` deprecation and an unused `skip` were cleaned; no statement changed.

## Limits
- Ring wirings W1 to W4 only; the tower's hub, generation clock, latch bridges, ladder and bowtie
  are not rebuilt (not recoverable from the records on disk).
- Two-way bridges with k = 5..8: restricted starts (chain gates start at 0), named above.
- Feeds enter as the second input of a two-input NOR (as in run 921); a three-input NOR was not
  needed and not used.
- Counts are exact; percentages of the tower came from its random starts, so a close percentage is
  a reading of agreement, not a reproduction.

## What it is and is not
It is: an exact redo of the tower's clock numbers 6, 8, 24 and 70% in the tower's own wiring (the arithmetic of a delay line with a flip: a rotating register for even rings, a Johnson counter for odd ones), with
the ring sizes as parameters; a proof that FLOOR_CLOCK = 2 x FLOOR_RING (odd) and ROOF_CLOCK =
ROOF_RING (even) are one law; the finding that the wiring is the whole story (W2 settles a ring of
three); the mechanism of why links kill the day (an even ring fed on one input only loses ones).
It is not: a reason why 3 and 8 (nothing here forces them), a redo of the tower's return-wire rule
or bridge lengths 3, 4, 8 (not reproduced in the settings built here), or any reading of colour,
spin, neutrinos or generations.
