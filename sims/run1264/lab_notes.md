# Run 1264: the gate of three wires on an open net and on a closed one; does an inner place forget, and can its share be other than a half?

Probe, one round, first reader. Ones and zeros only (tick 0, bit 1), whole-number counts, NO random
numbers anywhere: every start is named by a whole-number rule below; chance reference values are
formulas, never drawn. Lean beside it: `TopDown/Floor/GateOfThree.lean` (G1 to G7).

**Forgets in the mean, said once.** A stream x(0), x(1), ... of ones and zeros with long-run share ω
of ones (α = 1 − ω) forgets in the mean when the mean, over all windows of L ticks, of (ones in the
window − L·ω)², divided by L·α·ω (the window ratio, WR), tends to one as L grows (BOT-145, BOT-146).
A stream that repeats has a ratio falling to nothing (rigid); a clumped one has a ratio above one.

## Searched first

`scripts/registry.py find`: "gate of three" (0), "role turn open net" (0), "active region" (BOT-146,
BOT-149, BOT-152: the named assumption, run 1263's open-net result, the working reading; BOT-152 now
also records our picture of the closed net, the graph joined back to its beginning), "conserved
count gate" (0). `scripts/seen.py`: "rule 30 flipped" (one line, run 1263 in notes/lab_notes.md),
"two halves" (117 lines, none about this net beyond BOT-149), "close the loop" (0), "share other
than a half" (0). So: run 1263 and its second read (notes/rows-second-read.json) are the only
work on this machine; nothing on the map has run it to 2^22 ticks, compared open and closed nets
from the same start, looked for a conserved count, or written the machine as one bit a place.

## The machine (exact; as the second reader's `ring.py`, which this run follows)

Each place holds three wires p, q, r. Each tick: r ← r xor NOR(p, q); then the roles turn (turn A:
new p = old q, new q = old r, new r = old p; turn B, its inverse: new p = old r, new q = old p,
new r = old q); then the wire in slot j moves s_j places (the value at place i goes to i + s_j).
Shifts s = (s_p, s_q, s_r). The family under test: turn A with s = (−1, 1, −1); its mirror (1, −1, 1);
for turn B the matching (−1, 1, 1) and (1, −1, −1).

Backgrounds: a place started all ticks (0, 0, 0) cycles (0,0,0) → (0,1,0) → (1,0,0) → (0,0,1),
period four, slot r reads 0, 0, 0, 1 (share 1/4) (Lean `background_cycle`); all bits (1,1,1) is fixed
(`all_bits_fixed`).

Nets (named here; which one is read is said in every result):
- OPEN-BG: the line ℤ, every place outside the start block started all ticks; nothing fed. Places
  outside the start's cone run the background cycle. Equivalently a line widening one link a tick
  whose new edge places arrive in the background's phase. An infinite start of ticks, put in.
- OPEN-TICKS: a line widening one link a tick each side from the block; places outside the cone are
  held at (0,0,0) every tick (fed ticks at the edges), as run 1263's "D line".
- RING-N: N places joined in a ring.

How a stream is read: slot r of one fixed place, once a tick, in tick order. With odd shifts the net
splits into two halves (place + tick even, place + tick odd: Lean `halves_never_meet`); a start on
place 0 alone stirs only the half with place + tick even (`one_place_stirs_one_half`), so for a
one-place start place P is read at the ticks t with t ≡ P (mod 2) only (places 0, 10, 100, 1000 at
even ticks). For block starts the place is read every tick, and each half separately (that is the
thinned-by-2 stream at offsets 0 and 1).

Starts (whole-number rules): ONE-p, ONE-q, ONE-r: a bit on that wire at place 0, all else ticks.
BLOCK-k (k = 3, 7, 15, 63): places −⌊k/2⌋ .. k − 1 − ⌊k/2⌋, wire j gets bits j·k .. (j+1)·k − 1 of
the binary places of √2 (`isqrt(2·4^n)`, as the second reader). ALT-63: the same block with the
binary places of √3 instead (a second start). R5 starts named there.

## Tested

R1 (long run): OPEN-BG, turn A, (−1, 1, −1), T = 2^22 ticks; starts ONE-p, ONE-q, ONE-r, BLOCK-3, 7,
15, 63, ALT-63, and the mirror (1, −1, 1) from BLOCK-63; plus OPEN-TICKS from BLOCK-63 at 2^20.
Places 0, 10, 100, 1000. Measures on each stream: share over the four quarters of the run; WR at
L = 10, 100, 1e3, 1e4, 1e5 over the whole stream and over its last half; the same on the streams
thinned by 2, 3, 4 (every offset); neighbours NB(d) = share of n with x(n) ≠ x(n + d), over 2αω, at
d = 1, 2, 3, 5, 10, 100; distinct blocks of 16 against the count for independent draws of the same
share (formula); a lock test: the last quarter searched for a period up to 2^16. Active region at
ticks 2^10 .. 2^21: the share of places in the stirred half(s) whose three wires differ from the
background, over the inner quarter of the cone.
The band (as run 1263): WR within max(0.05, 3·√(2L/n)) of one, n the stream's length.
Engine: each half kept as Python whole numbers (bit j = place 2j + parity), the background on both
sides kept by two's complement (an all-ones background is −1); from T/2 on, the part outside the
read places' cone of dependence is cut away. Self-test before use: the cut engine against the
full-line engine of the second reader's `mk` on the same start to 2^13 ticks, every read value
equal.
R2: OPEN-BG, BLOCK-63 and ONE-r, 2^16 ticks: the edges of the region off the background against t;
share of ones (slot r, and all three wires) across the region at ticks 2^12 .. 2^16 in 16 strips;
streams at places 0, ±T/16, ±T/8 (inside) compared.
R3: all 27 shifts × both turns, OPEN-BG and OPEN-TICKS, from BLOCK-15 and BLOCK-63, 2^14 ticks:
active or locked at place 0 and at the inner quarter; tail period and share where locked. The
one-bit-a-place form of G6 checked on the simulation (every written value equal to the rule's).
R4: by inspection of the step and G3/G6: copies, clocks, edges.
R5: OPEN-BG and RING-127, (−1, 1, −1), 2^18 ticks, starts with different shares: BLOCK-63 all bits;
BLOCK-63 with a bit on every wire at every 4th place; BLOCK-63 bits on r only; a sea of all bits
(the fixed background) with a block of 63 ticks; BLOCK-63 √2. Share of ones in the active region
(slot r and three wires) and at place 0. Conserved counts: on rings N = 3, 4 (every state, 2^9 and
2^12 states), every additive count Σ_i f(state at i) with f any function of a place's three wires
(8 values, tick-dependent with period dividing 12 allowed), solved exactly as a linear system over
the rationals; plus the count of ones on each wire, and Σ over the written values in the G6 form.
R6: where a three arises with nothing chosen.
R7 (added by the coordinator before the first real run, from our picture): every one of the 54
wirings, the same finite start (BLOCK-15 placed on a line of N = 2^10 places, all else ticks): (a)
OPEN-TICKS-like: the line of N places, places beyond its two ends held at ticks (fed ticks); (b) the
same N places with the two ends joined into a ring (at the moment of joining the ends are all ticks,
so nothing is put in but the joining). 2^16 ticks. Per wiring: locks or stays active in each; share
and WR at an inner place (N/2); the bits crossing the join per tick (wires that pass from place
N − 1 to 0 or back, and how many of them are ones), as a steady stream, bursts or one wave going
round (its mean, its spread across windows of N ticks, and its autocorrelation at the ring's
round-trip time). (1) Late closing: run (a) until place N/2 has locked (or 2^15 ticks), then join and
run 2^16 more: does it unlock, and how long after the join (in units of N ticks). (2) Smallest
closed nets: N = 1, 2, 3 for every wiring: the full cycle structure (all 2^(3N) states) and the
cycle of the single first distinction (one bit among ticks).

## Predicted before (written and saved before the first real run)

The lead's (as given):
1. G1 to G4 hold; G5 may not be clean.
2. R1: from a block of places the stream at an inner place forgets at every window to 1e5 and its
   share stays a half; from one place the long-window clumping fades slowly. Least sure of the
   one-place case.
3. R2: the active region widens one link a tick each side and looks the same at every inner place.
4. R3: one half of the (−1, 1, −1) net is a rule-30 row in disguise; the other families lock.
5. R4: this machine needs ticks at the edges and no copies.
6. R5: the share inside the active region is a half whatever the start: the machine forgets the
   start's share. If so, shares other than a half need something this machine does not have.
Against the working reading: a drifting share, places that lock, or clumping that grows. For it: an
inner place that forgets at every window from more than one start.

Mine, where I add or differ (written after the Lean, which is already checked; before any run):
- G1 to G5 all hold (checked in Lean before this note: G5 went through as "period divides 2N after
  at most 2N ticks, from every start"; the exact law 2 or 2N is not proven).
- Guess 4 fails in its first half, by Lean (G6, G7): with either turn and any shifts the machine is
  one bit a place, a(m, t) = a(m − d3, t − 3) xor NOR(a(m − d1, t − 1), a(m − d2, t − 2)), third
  order in time and one-to-one; rule 30 is first order and loses, so no one-to-one relabelling makes
  either half a rule-30 row. For (−1, 1, −1), (d1, d2, d3) = (1, 0, −1). By hand: of the 27 triples
  only (1, 0, −1) and (−1, 0, 1) take inputs from both sides of the place; every other wiring
  listens to one side only, so on an open line a disturbance can only run one way at a fixed place
  relative to its inputs. I predict this is what singles the family out: it is exactly the
  two-sided pair (four wirings over both turns), and all others lock on OPEN-BG.
- R1: BLOCK-k (k ≥ 15) and ALT-63: share 0.500 ± 0.002 in every quarter, WR within the band at every
  L to 1e5 and on the thinned streams; no lock. BLOCK-3 and BLOCK-7 the same but slower to settle.
  One place: I do NOT expect the clumping to fade: I predict WR(1e4) at place 0 between 1.4 and 2.5 at
  2^22, about where the second reader found it, because a one-place start may leave a slow
  large-scale structure in its half. Least sure here.
- OPEN-TICKS (fed plain ticks): clumped (WR(100) above 1.3), as the second reader found; OPEN-BG is
  the clean one. So for R4: the machine needs no copies and no clock firing a row at once (the
  gates of one tick act on disjoint wires, so any order gives the same), but it needs the right
  thing at the edges: the background's own cycle (an infinite start of ticks, or edges fed the
  background's phase), not plain ticks.
- R2: edges of the region exactly one link a tick each side (shifts are ±1, so no faster; I predict
  not slower); share 0.50 in every strip of the inner region, lower near the edges.
- R5: no additive count of a place's three wires is conserved (tick-dependent or not) except the
  trivial constant; the share inside the active region is 0.50 ± 0.01 for every start with any
  active region, including the region in a sea of bits. The start's share is forgotten. A start that
  makes no active region keeps its own rigid share (1/4 for the all-ticks background, 1 for all
  bits).
- R7: on the ring (b) the classes that forgot in run 1263 forget again (most, at N = 1024 by 2^16
  ticks perhaps not yet all); on the open line fed ticks (a) five classes lock and (−1, 1, −1) stays
  active but clumped. Across the join: exactly the number of non-zero shifts in wires a tick cross
  (one, two or three: a fixed number, by construction), with ones among them at about the region's
  share once the ring is stirred: a steady stream, not a single wave. Late closing: the locked line
  unlocks within a few N ticks after joining for the classes that forget on rings. Smallest nets:
  N = 1 has 8 states, the single bit falls into short cycles (period at most 8); N = 2 periods to
  42; N = 3 the longest cycle 339 = 3·113 (from the second read). None of them "fails to lock": every
  closed net repeats (Lean `ring_returns`); "not short" must be said against 2^(3N).

### Added to R7 after the R1 run had started (the coordinator's two later messages), before any R7 result was seen

The join read as a horizon, each defined exactly in run.py `JOIN_DEF` and named as put in: (a) `held`:
the open line, places beyond the ends held at ticks; their gates fire, so what enters is what an
all-ticks place hands on after one gate and one turn ((0,1,0) for turn A). Checked before any result:
equal at every tick to the masked open line of R7 (a). (c) `ticks`: a tick (0) enters on every
crossing wire. (a) and (c) are NOT the same machine in general: they differ exactly where a crossing
slot's held value is a bit (for turn A, slot q). (d) `nor2`, `nand2`: per crossing slot, NOR or NAND of
this tick's arrival and the slot's arrival one tick before (a stored bit, put in). (d') `valve_nor`,
`valve_nand`: ONE gate reads two arriving wires and writes one entering wire, all others ticks (which
two and which one: slot order, put in). (e) `or_dir`, (e') `or_all`: the entering wires carry only
whether a bit arrived (direction-wise or over all). (f) `clock`: every entering wire carries the
background's own cycle, whatever arrives: nothing passes, the time is kept. Return paths: a plain
join with d = 0..18 extra ticks of delay. Starts: 64 (16 for delays) named blocks of 15 places, wire j
of start s = bits s·45 + 15j .. of √2. N = 1024 and 2^16 ticks for the 54 wirings; N = 256 and 2^14
ticks for the counts over starts (six classes of turn A).

Predicted (mine, written before these results): `ring` and `clock` keep the inside alive for most
classes and most starts; `held`, `ticks` and the valves keep (−1, 1, −1) active (it is self-stirring)
but lock the other classes; `nor2`/`nand2` and `or_all` push many bits in and lock most classes;
no NOR-against-NAND difference like BOT-066's (this gate is not that loop). Delays: no effect on
whether a class forgets, except that for odd shifts an odd delay joins the two halves of an even ring.
"Lets nothing through but keeps time" is exact for `clock` by construction (entering wires do not
depend on arrivals); whether it keeps the inside alive is the test.

## Results

Everything below is computed (exact whole-number runs) unless said "by hand" or "Lean". Numbers in
`results/*.json` under the part names; logs of the runs were kept in the scratchpad; the shard
files (1.1 GB of raw streams) were deleted after assembly. Slips that changed how the run was made are under Slips.

Lean (`TopDown/Floor/GateOfThree.lean`, checked with `lake env lean`, no sorry, axioms propext,
Classical.choice, Quot.sound only): G1 to G7 all go through, G5 included (see the file's header).

SELFTEST (before any real run). The half-line engine with its cut equals the second reader's ring
engine at every read value for (−1, 1, −1), (1, −1, 1) and turn B (−1, 1, 1), from ONE-r, ONE-p and
BLOCK-15, to 2^13 ticks, and with the cut switched on to 2^16 ticks; the fed-ticks engine equals the
masked ring; the plain unpacked engine equals the packed ring; the one-bit-a-place rule of G6 holds at
every place and tick for all 54 wirings (0 mismatches).

R1 (long run; OPEN-BG, turn A, (−1, 1, −1) and the mirror; 2^22 ticks; slot r; places 0, 10, 100,
1000). One-place starts are read in the seeded half only: place P at the ticks t ≡ P (mod 2), 2^21
ticks a stream; block starts every tick, 2^22 ticks. Over all 40 streams (10 starts × 4 places):
- No place locks (no period up to 2^16 in the last quarter). The share does not drift: every quarter
  of every stream between 0.4987 and 0.5016. The active region does not thin: the share of places
  off the background in the inner quarter stays 0.874 to 0.876 from t = 2^14 to 2^21 in every
  stirred half (7/8 is the share of three-bit states other than the background's one), share of
  ones on r there 0.497 to 0.503.
- Short windows pass: WR at L = 10 within 1% of one, at L = 100 within 0.5% to 6% (BLOCK-15 and the
  1000-place streams highest, 1.03 to 1.06); neighbours at lags 1 to 100 within 0.16% of 2αω; every
  block of 16 present (65536 of 65536); thinned by 2, 3, 4 within 2% to 14% at L ≤ 100.
- Long windows are mildly clumped in every stream, from every start: WR(1e3) 1.05 to 1.36 (band 0.07
  to 0.09), WR(1e4) 1.02 to 1.39 (last half up to 1.46; band 0.21 to 0.29); at 1e5 0.74 to 1.45 (inside the band 0.66 to
  0.93). Last half against whole run: about the same (no clear fading within the run). Worst start:
  BLOCK-15 (1.26 to 1.36 at 1e3, 1.21 to 1.39 at 1e4); best: BLOCK-3, BLOCK-7, BLOCK-63, ALT-63
  (1.05 to 1.16 at 1e3, 1.07 to 1.20 at 1e4 at place 0 and 10). The mirror wiring the same (1.05 to
  1.19, 1.13 to 1.21).
- One place: WR(1e3) 1.08 to 1.27, WR(1e4) 1.02 to 1.28 at 2^22, against 1.48 and 1.86 found by the
  second reader at 2^19 at place 0: the one-place clumping has faded to the level of the block starts,
  not to one.
- By the verdict fixed before running (every L within the band, also thinned), every stream is "in
  between", by a margin of 5% to 45% at L = 1e3 to 1e4, never at L ≤ 100 beyond 6%. Remainder, not
  chased: R2 found places to the left of the start (the slow side) within the band at 2^16 and those
  to the right higher; all R1 places are on the right (fast) side.
  Second reader (own engine from the definition, checked against `mk`; 2^22 ticks; BLOCK-63, BLOCK-15,
  ONE-r; places −10000 to 1000000): the excess is a lasting echo, not a drift. Every stirred stream
  agrees with itself 320 ticks later more often than chance (correlation 0.047 ± 0.003; 0.007 at 640
  ticks), at every start, every place and every stretch from 2^19 to 2^22. That alone gives a window
  ratio of about 1.07 at 1e3 and 1.10 at 1e4, which is the BLOCK-63 and one-place level. The echo
  spreads into the region from its fast side: a place on the slow side is free of it until a
  boundary moving left about one link in fifteen ticks reaches it (−10000 near tick 150000, −30000
  near tick 490000); this is R2's left-against-right difference. Rings of 127 and 1021 places from a
  full start have no echo (below 0.001; window ratios 0.86 to 1.06 at 1e3 and 1e4 over the last half).
  BLOCK-15's larger excess (1.25 to 1.30) adds a correlation between its two halves, which never meet
  (0.15 at a single lag of about 80 ticks, echoes 320 ticks apart): a shared structure from the start.

R2 (OPEN-BG, (−1, 1, −1), 2^16 ticks). The region does NOT widen one link a tick on each side. It
widens one link in TWO ticks to the right (corrected by the second reader from this run's own R2.json, e.g. right edge 8192 at t = 16384 from one place, 32799 at 65536 from BLOCK-63: right edge at place t/2 for every t
checked) and one link in three ticks to the left (left edge at −(t − 4)/3: −21844 at t = 65536).
From BLOCK-63 the same speeds (edges −21877 and 32799 at t = 65536). By hand from G6: the place's
inputs are its left neighbour one tick back and its right neighbour three ticks back, so a change
can move right at most one link a tick and left at most one link in three ticks. The region's right edge in fact moves one link in two ticks (into the background the NOR is blocked by its bits); its left edge moves with the wires' mean drift (shifts −1, 1, −1 over a three-tick turn: one link in three ticks to the left). Only the sum, five sixths of a link a tick, does not depend on which frame the places are counted in. Inside, the region is alike: in 16
strips across it at t = 2^12 .. 2^16, share of ones on r 0.485 to 0.516 at 2^16 (BLOCK-63) and
0.24 to 0.27 from one place (one half stirred, the other at the background, which reads 0 at those
ticks), places off the background 0.86 to 0.88 (BLOCK-63), 0.43 to 0.45 (one place). Streams at
places 0, ±1, ±4096, ±8192 over the last 2^15 ticks: shares 0.498 to 0.505; WR at L = 10 and 100
within 0.87 to 1.05 (BLOCK-63) everywhere; at L = 1000 the places to the right are higher (1.32, 1.40,
1.65 at 0, 4096, 8192) than those to the left (1.03, 1.15); from one place (seeded half only) the right
side is clumped (WR(1000) 2.1 to 2.5 at 0, 4096, 8192) and the left side is not (0.67, 0.90).

R3 (all 27 shifts × both turns; OPEN-BG and OPEN-TICKS; BLOCK-15 and BLOCK-63; 2^14 ticks; place 0
and 50, last half). Active at place 0 in all four cases: exactly the four wirings whose G6 offsets
are (d1, d2, d3) = (1, 0, −1) or (−1, 0, 1): turn A (−1, 1, −1), (1, −1, 1); turn B (−1, 1, 1),
(1, −1, −1). These are the only two triples of the 27 (per turn) whose inputs lie on both sides of
the place (by hand). Shares 0.484 to 0.522, inner quarter 0.87 to 0.89 off the background (OPEN-BG).
Every other wiring locks at place 0 in at least one case; most lock in all four, at the background
(period 4, share 1/4) on OPEN-BG and at short periods on OPEN-TICKS (shares 2/8, 8/21, 2/7, 3/9,
2/6, 2/4); a few one-sided wirings keep place 50 active while place 0 locks, and turn B (1, 0, −1)
(offsets (1, 1, 0)) is active at place 0 from 63 places but strongly clumped (WR(100) 24 and 20).
Both turns give the same table up to relabelling (G6: the turn only changes which shifts give which
offsets). Rule-30 in disguise: no (Lean G7; the half is a third-order rule that loses nothing, the
rule-30 row loses).

R1T (the widening line fed held ticks: places outside the cone held at (0,0,0), their gates firing;
(−1, 1, −1); BLOCK-63; 2^20 ticks; every tick at places 0, 10, 100, 1000). The region stays active
(inner quarter 0.87 to 0.88 off the background to t = 2^19, share 0.50) and the share does not drift
(quarters 0.496 to 0.502), but every place is clumped: WR 1.00, 1.19 to 1.29, 1.87 to 2.18, 1.89 to
2.20, 1.25 to 1.64 at L = 10 to 1e5 (whole run), 1.14 to 1.17 at L = 100 and 1.62 to 1.69 at 1e3
over the last half; the same on both halves (thinned by 2). In between, as the second reader found at
2^18; it does not fade between the halves of the run by much (1e3: 1.9 to 1.6).

R4 (by inspection of the step and Lean G3, G6). Copies: none. Each wire goes to exactly one place a
tick, the gate passes two wires on and writes the third; the step is one-to-one and onto (G3). A clock
firing a row at once: not needed beyond one link a tick: the gates of one tick act on disjoint wires,
so any order gives the same; what is needed is that the three wires of a place arrive together (one
link a tick for every wire). Edges: on an unbounded line the place outside the start runs its own
background cycle; that is an infinite start of ticks, put in, or equivalently edges fed the
background's period-four cycle. Fed plain held ticks (the gates outside firing on (0,0,0)) is a
different feed: see R1T and R7.

R5 (shares). No additive count of a place's three wires is conserved on rings N = 3 and 4, for any
tick dependence with period 1, 2, 3, 4, 6 or 12, beyond the trivial ones (the number of places, per
half on the even ring): the null spaces equal the trivial ones exactly (R5C). The share inside the
active region (OPEN-BG, 2^16, inner quarter of the cone) is 0.50 from starts with share 1 (ALLBITS-63:
0.501), 1/3 (RONLY-63: 0.504), 0.53 (SQRT2-63: 0.498); QUARTER-63 (bits at every fourth place, all in
one half) stirs only one half: that half sits at 0.50 and the other at the background, so place 0's
stream is 0.503 on one parity of ticks and exactly 0 on the other (whole stream 0.252, WR 0.65, not
forgetting as a whole). In a sea of bits (all bits is fixed) a block of 63 ticks or of √2 bits is
carried away, not wiped out (second reader: the step is one-to-one on the line, Lean G3, so a block cannot vanish; it drifts left one link in three ticks, the wires' mean drift, and widens slowly: 56 places off the sea at tick 0, 188 at tick 4000, then from −1365 to −1150), so the place read sees all bits. On the ring N = 127 (2^18 ticks) starts with share
0.24, 0.75, 0.0026 (one bit) all go to 0.50 (ring mean after the first quarter 0.503, 0.500, 0.502;
place 0 forgets within band); the ring all bits but one tick on r keeps share 0.9974 for ever and
repeats with period 381 = 3 × 127: the lone tick travels round without spreading.

R6 (threes with nothing chosen beyond the wiring). (i) The left speed of the active region is exactly
one link in three ticks (R2; by hand from G6: the input on that side is three ticks old because each
wire is the target one tick in three). It is the turn's three, not a new number. (ii) One place alone
(N = 1): the eight states fall into cycles 4 (the background, with every one-bit state on it), 3 (the
three two-bit states, turned round by the turn) and 1 (all bits). (iii) A lone tick among bits on a
ring of 127: period 3 × 127. (iv) Locked shares 8/21, 3/9, 2/6 on lines fed ticks; N = 3 rings: the
longest cycle 339 = 3 × 113. All of these are the turn's period three showing through; none is a
three the wiring did not already hold.

R7 (open line fed held ticks, against the same N = 1024 places joined into a ring; BLOCK-15; 2^16
ticks; place N/2). Of 54 wirings: open locks in 52 (2 in between), ring forgets in 24, in between in 18
(clumped, WR(1000) 6 to 135), locks in 12. The (−1, 1, −1) family: open locks with period 1440 (share
0.505 to 0.525); ring forgets (share 0.502, WR 0.97, 0.94, 0.96). Across the join (b): the number of
wires crossing a tick is fixed by the wiring (the shifts that are not 0: 1, 2 or 3); for wirings that
forget, the ones crossing are about half of them (0.50, 1.00, 1.48 a tick) and the tick-by-tick
indicator "a one crossed" has WR near one (0.96 to 1.27 at L = 100): a steady stream like chance, not
bursts, not one wave going round. For wirings in between the crossing stream is clumped (WR 6 to 18).
The open line loses the same wires at its ends and takes in the held ticks' constant answer. Late
join: run open until the line's state repeats (or 2^15 ticks), then join (the ends at the join are NOT
all ticks then; they hold what the locked line holds: e.g. (1, 0), (1, 0), (1, 0) on p, q, r): 16 of
the 42 wirings that had locked open no longer repeat within 4096 ticks; 12 of them forget, the (−1, 1, −1) family among them, and 4 are strongly clumped (window ratio about 680 at 1000: turn A (0, −1, −1), (0, 1, 1) and their turn-B twins) (second reader, from R7.json); the inner
place first departs from the open line's locked stream 1.5 N ticks after the join (the join's change
reaching the middle at one link in three ticks) or 0.75 N for others. Smallest closed nets: N = 1:
cycles 4, 3, 1; the one bit lies on the background's 4-cycle. N = 2 (shifts 0 or 1): longest cycle 42
of 64 states. N = 3: longest cycle 339 of 512 (turn A, 16 of 27 shift choices), and a single bit on q
or r runs that 339-cycle for (−1, 1, −1); a bit on p a 15-cycle. Every closed net repeats (Lean
`ring_returns`); none of N = 1, 2, 3 is "not locked" in any sense beyond a cycle of up to 339 ticks.

R7, the join as a horizon (R7V: 54 wirings, N = 1024, 2^16 ticks; R7M: six classes of turn A, 64
starts, N = 256, 2^14 ticks; R7D: return paths). Over 64 starts (R7M), (−1, 1, −1):
plain join forgets 64/64 (1.50 bits enter a tick); held ticks (a) locks 64/64 (period 360); a tick
enters (c) locks 64/64 (period 360); per-slot NOR valve (d) forgets 63/64 (1.10 bits a tick); per-slot
NAND valve in between 53, forgets 11 (1.88 a tick); ONE NOR gate or ONE NAND gate at the join locks
64/64 into all bits; "a bit came" marks (e, e') lock 64/64 into all bits; the clock join (f) forgets
54/64 by the band at L ≤ 100 only (L = 1000 is not measured at 2^14 ticks; at L = 100 the band admits 0.53 to 1.47), locks 10/64 (period 2880) (0.75 bits a tick enter, none of them from what arrived). WITHDRAWN by the second reader (own join engine): run to 2^16 ticks at N = 256 the clock join locks (period 5760 in 3 of 4 starts, the fourth no period up to 2^14 and window ratio 0.06 at 1000), and at 2^14 its stream is far more regular than chance (0.74 at 100, 0.12 at 1000) in every start; a clock one, two or three ticks late does the same (locks, period 5760, or the same regularity). For the
one-sided classes ((0, −1, 0), (0, 0, −1), (−1, 0, −1), (−1, −1, 0), (−1, −1, 1)): held and tick joins
lock 64/64; the clock join locks 64/64 (period 4 to 16); the per-slot NOR valve keeps them
forgetting in 61 to 64 of 64 (0.25 to 0.55 bits a tick); the ONE NOR gate in 61 to 64 of 64 (0.25
bits a tick) except (−1, −1, 0): 6 forget, 58 in between; the ONE NAND gate: (−1, 0, −1) 64, (0, 0,
−1) 60, (0, −1, 0) 0 (64 in between), (−1, −1, 0) 1 (63 in between), (−1, −1, 1) locks 64/64 into all
bits. So here the NOR valve keeps the inside going more often than the NAND valve, the other way
round from BOT-066's loop by the gate's name. By what is handed in it is the same lean: the valve that mostly hands in ticks (NOR here; the pinned latch behind the NAND valve there), the word a NOR does not hear, does better. The clash is elsewhere: total silence (join (c), a tick on every entering wire, which is what the tower's pinned latch sends) keeps the tower's clock but freezes this machine in every start. Here NAND valves do not kill (−1, 1, −1); they leave it stirred and clumped. In the 54-wiring table (R7V), (a)
and (c) differ in general (24 locks against 26; they are the same machine exactly where every crossing
slot's held answer is a tick) and (a) is equal at every tick to the masked open line (checked).
Return path of d extra ticks at a plain join (R7D, d = 0 .. 18, 16 starts each, six classes): every
d keeps every class forgetting in 15 or 16 of 16 starts; no length freezes the inside; nothing
depends on d being odd, even, or a multiple of three or six.
Lost at the join per tick (by hand): plain join nothing; held ticks, a tick, and the clock all 2^k
arrival patterns give one entering pattern (k crossing wires); per-slot valve: of the 4 pairs
(arrival, last arrival) 3 give one answer and 1 the other; ONE gate: reads 2 of k wires, 3 of their 4
values give one answer; marks: 2^k − 1 patterns give "a bit came".

## Slips

- Pools of worker processes (Python `multiprocessing`) stalled in this environment with no error
  (workers never ran). The first R1 launch and the first launch of the other parts were stopped and
  rerun as shell processes, one per shard (`shards.sh`, `pmap` in run.py). What is computed did not
  change. R1 was restarted once more (8 shards to 15) to get more processes; no result had been read.
- The first R7V pass crashed after computing (the table of losses lacked two join names); fixed and
  rerun whole.
- R5C's first version counted no trivial solution when a matrix was all zeros; fixed before any
  number was used.
- I first took the open line "fed ticks" (outside places held at ticks, their gates firing) to be the
  same as "a tick enters at the join". It is not: what enters from a held-ticks place is its gate's
  answer after the turn, (0, 1, 0) for turn A. Both are now run and named (`held`, `ticks`).
- `HalfLine.active` takes the inner quarter of a cone symmetric about the start; the true region is
  [−t/3, t/2] (R2; the right edge corrected by the second reader), so that quarter lies inside it.
- Lead's guess 3 and my own prediction for R2 (one link a tick each side) failed: one link in two ticks to
  the right, one in three ticks to the left.

## Limits

- 2^22 ticks at most (R1), 2^16 for R2, R5, R7; 2^14 for R3 and the counts over starts. Rings N = 3, 4
  for the conserved counts; N = 1, 2, 3 for full cycle structures; N = 256 and 1024 for joins.
- Starts: the named blocks of √2 and √3 places, one bit, the R5 blocks, 64 named blocks for the
  joins. Nothing else.
- "Forgets" is the window ratio and its thinned and neighbour forms within the band, over the run; it
  is not a proof, and BOT-151 holds: the measure does not tell a NOR at work from xor.
- Every finite closed or fed net repeats in the end (Lean `ring_returns`; BOT-116); on rings and
  fixed lines "forgets" is a statement within the run.
- The join definitions (which two wires a one-gate valve reads, the stored bit of the per-slot
  valves, the clock join) are put in, each named.

## Predictions against results

Lead's: 1 held, and G5 went through too. 2 failed in its strict form: from blocks the share stays a
half and no place locks, but no stream passes the band at L = 1e3 to 1e4 (WR 1.05 to 1.39); the
one-place clumping did fade (1.86 to about 1.2 at 1e4) but not to one, and the one place is no worse
than the blocks now. 3 failed: one link in two ticks to the right, one in three ticks to the left; inside
alike (held). 4 failed in its first half (no rule-30 row in disguise; Lean G7) and held in its second
(every other family locks at place 0, R3). 5 held for copies (none) and needs a sharper word for the
edges: plain held ticks keep the region active but clumped (R1T, WR 1.9 at 1e3); the background's own
cycle (an infinite start of ticks, or edges fed that cycle) gives the cleaner stream. 6 held: the
share inside the active region is a half from every start that makes one.
Mine: G1 to G7 held. The two-sided family is exactly what stays active (held). One-place clumping I
predicted would stay at 1.4 to 2.5: failed (it faded to 1.02 to 1.28). Blocks within band: failed
(mild clumping at 1e3 to 1e4). OPEN-TICKS clumped: held. R2 one link a tick each side: failed. R5: no
conserved additive count (held); a half everywhere active (held); a sea of bits carries any block away from the place read (drifted, not wiped out: second reader)
(not predicted). R7: ring forgets for many (held: 24 of 54 within band, 18 in between); open fed ticks
locks five classes (held, and it locks the (−1, 1, −1) family too on a fixed line: not predicted);
crossing is a steady chance-like stream (held); late join unlocks the forgetting classes (held for 16
of 42; 12 forget, 4 clumped); smallest nets as predicted. Joins: the clock join seemed to keep (−1, 1, −1) alive (54/64; withdrawn: it locks, period 5760, when run to 2^16, second reader) and no
other class (held only for that family); valves lock most (failed: per-slot NOR valves keep most
classes forgetting); no NOR/NAND difference (failed: NOR valves keep more than NAND here, the other
way from BOT-066); delays change nothing (held).

## What it is and is not

- It is: Lean facts about the gate of three wires (G1 to G7), checked; and a computation that on the
  unbounded line started all ticks outside a finite block, the (−1, 1, −1) family keeps a region that
  grows one link in two ticks to the right and one in three to the left, inside which every place stays
  stirred to 2^22 ticks with share a half that does not drift, from ten starts, chance-like at windows
  up to a hundred ticks and mildly clumped (5% to 40%) at a thousand to ten thousand.
- It is not: a proof that any stream forgets; a pass of the band at long windows; a reason to prefer
  the open net to the closed one: on a ring of the same size every class that has inputs on both
  sides, and many that have not, forgets within the run; the open line fed plain ticks locks unless
  it widens.
- Shares other than a half: none found in a stirred place. Only a mixture of a stirred half (1/2)
  and a dead half (the background) gives another long-run count, and that stream does not forget as
  a whole.
