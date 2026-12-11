# Run 1280: does the NAND stretch run a recursion, or do the streams only agree as sequences?

Probe, one round, exact integers, no chance. numpy. No Lean (a holding recursion is stated exactly for Lean later).

## Searched first
- `registry.py find` "NAND recursion last two answers", "seam leak stream delay"; `seen.py` "NAND stretch fed its own answers",
  "gate seam stream share two thirds". Found: BOT-147 and BOT-183 (NAND fed its last two answers runs 0,1,1; the machine's
  own third-order rule on written values), BOT-235 (the open match: w=4 leak stream 0,1,1, "matches, not tested"), BOT-233/234/236,
  notes/gate-seam-second-read.json item 9. No record tests it.
- Code reused: sims/run1275/run_lib.py (machine, wiring (-1,1,-1), turn p<-q, q<-r, r<-p). Setup as run 1275 part B:
  ones everywhere (p,q,r all 1) on the NOR side, noughts (0,0,0) in a NAND stretch of w places, open line, long enough that nothing wraps.

## Tested
Written value W[t,m] = r after the gate at tick t at place m. For each width w (1 to 8 and 16, main wiring; mirror wiring (1,-1,1)
with the leak to the right; other turn for w=1,4):
 A. Recursion search: for each place m in the stretch and 3 places either side (and, for the leak, places out to 12 left of the stretch),
    every binary function f of the 16, every pair of earlier values W[t-a, m+u], W[t-b, m+v] with delays 1..D (D=16, also a=b) and
    offsets u,v in -2..2: is W[t,m] = f(...) for ALL ticks t >= t0, to T = 8192? Report the smallest t0 per hit (exact, last violation + 1).
 B. The same with only the place's own past (u=v=0): the pure "fed its own answers" form.
 C. The machine's own third-order rule (BOT-183) is exact for all of them; it is NOT the thing sought (it has a xor and three terms).
    The question is a two-input recursion with ONE gate (NAND), as in BOT-183.
 D. For w with periodic stream: the exact period and share of each place in the stretch and the leaking edge; for non-periodic (w=8,16),
    whether any recursion holds and from when.
 E. Count how many hits are just consequences of periodicity (any period-P sequence trivially satisfies x[t]=x[t-P]); report the hits that are NAND-form
    and not a delay-copy, and the minimum delays.

## Predicted before (lead's prediction, plus mine)
- Lead: the stretch of four runs x[t] = NAND(x[t-a], x[t-b]) at its leaking edge for some fixed delays a,b from some tick on; widths 2 and 6 run the same with other delays.
- Mine, weakly: the stream 0,1,1 repeating satisfies x[t]=NAND(x[t-1],x[t-2]) by construction, so for any place whose settled stream is 0,1,1 the recursion
  holds from the tick the stream settles. Whether it holds from the start of the run (not only once settled) is the test; I expect NOT from tick 0 but from a
  small t0 (lead-in), possibly growing with distance from the stretch since the stream arrives at -t/3. For w=2,6 (period 6) I expect
  NAND with delays (a,b) that are not (1,2), if any; a period-6 stream may not be a NAND recursion at all (guess 50%). For w=3,5,7 (period 5/10) a NAND
  recursion with longer delays or none. I expect hits to be explained by periodicity (E) and no recursion at w=8,16.

## Results
(see below, written after the run)

Code: `run.py` (search of every two-input recursion over places and delays, results_a..e.json, logs log_*.txt), `analyse.py` (results.json).
All computed, exact (bit-for-bit over 8192 ticks), one round, main wiring (-1,1,-1) unless said; mirror wiring (1,-1,1) the same numbers reflected.

### R0. The exact rule at every place, every tick (computed, all widths, places a-40 to a+w+40, t >= 3)
W[m,t] = W[m+1,t-3] xor g_m(W[m,t-2], W[m-1,t-1]), g_m = NOR on the NOR side and NAND in the stretch. This is BOT-183's third-order rule with NAND at the
stretch's places; the NOR version is proven in Lean (written_rotate); the NAND version is the same one-line proof with g changed (by hand, not in Lean).
Held at every checked place and tick, w = 1..8, 16 and mirror w = 1, 2, 4, 6.

### R1. The stretch's inside freezes in a chain; the edge place's xor term is a constant
In every width the stretch's places other than the leaking edge go to constants, one after another from the far end: the end place nought from tick about 5,
the next one from 16 to 28 (w up to 6), and so on alternately 0, 1, 0, 1 (w = 4: 0,1,0 behind the edge; w = 6: 0,1,0,1,0). Lock ticks: w = 2: 4; w = 3: 24; w = 4: 19;
w = 5: 22; w = 6: 28; w = 7: 68; w = 8: 49; w = 16: 118. (w = 1: the place to the right is the right side, one for ever, proven shield.)
So at the leaking edge place s0 the xor term W[s0+1,t-3] is the constant c: c = 0 for even w (also w = 1: c = 1, the right side), c = 1 for odd w.

### R2. THE RECURSION THAT HOLDS EXACTLY AND EARLY (computed; by hand from R0 and R1)
Edge place of the stretch, w = 2, 4, 6, 8, 16 (c = 0):  W[s0,t] = NAND( W[s0-1, t-1], W[s0, t-2] )  exactly from tick 16 (w=2, start of my window), 21 (w=4), 30 (w=6), 51 (w=8), 120 (w=16) to 8191.
That is lock tick of the xor-term place + 2 (by hand: + 3). For odd w and w = 1 (c = 1): W[s0,t] = AND(same two) = 1 xor NAND: from 26 (w=3), 24 (w=5), 70 (w=7), 16 (w=1).
Two delays, 1 and 2, one on the leaking neighbour (the first NOR place to the left) and one on the place itself. It is a NAND of two earlier bits, but NOT "its own last two answers":
one of the two is the neighbour's. Nothing in it is chosen; it is R0 with the frozen xor term.

### R3. Own-place recursion x[t] = NAND(x[t-1], x[t-2]) (the BOT-183 form): NOT from the start; only after the stream locks
- w = 4: the edge place and the first leak places: holds exactly from tick 2057 / 2055 (the tick at which the stream locks into 0,1,1; locks at 2058, 2059, 2060 along the places).
  Before that the stream is irregular (e.g. 1,0,0,0,1,0,0,0,1,1,1,1,1,0,0,0,1,1,1,1,0,1,1,1,1,...). It is the stream's periodicity that makes it hold: any sequence of period 3
  that goes 0,1,1 satisfies it. Held from the lock onward at left1, left2, left3, left6, left12.
- w = 16: the same stream 0,1,1, period 3, locks at tick 6401 (edge 6399), recursion (1,2) holds from about 6415 at left3. This CORRECTS BOT-235 ("w = 8, 16 no period by 8192"):
  w = 16 does settle, at 6401, within 8192 ticks. w = 8 does not lock by 8192 (not chased).
- w = 2 and 6 (period 6, streams 1,0,0,1,1,1 / 1,1,1,0,0,1 by place): own-place recursion x[t] = NAND(x[t-2], x[t-4]) holds from tick 18 / 36 (w = 2) and 4367 (w = 6, the lock). Delays (2,4).
  So the period-6 stream is the 0,1,1 recursion run on delay 2: two interleaved copies, one on even ticks and one on odd ticks (consistent with BOT-183's two halves, not tested as such).
  Delay (1,2) own does not hold (NOR(1,2) holds, 8189: never).
- w = 1: no NAND recursion at the leak with small delays (best delays (2,5), (5,8) from 8187 = never); period 10 and 180: nothing found.
- w = 3, 5, 7 (period 5 or 10 near, 180 far): NAND recursions at leak3 with delays (1,4) from 30 (w=3), (4,6) from 31 (w=5), (1,4) from 71 (w=7): these are near the locking tick (the period-5 or 10 stream satisfies many two-delay rules); at the edge place the stream is the constant 0 (AND of two bits that are never both one).
  A search over delays 1..16 at the farther leak (12 places) finds only a period 180 stream with no short recursion; I did not test it further.
- w = 8: nothing by 8192 ticks (no lock; best own-place NAND t0 near 8186, which is the end of the run).
- Other turn (p from r, q from p, r from q): w = 1 has recursion hits from tick 16 at the leak (log_e), w = 2 and 4 none (a pulse only, BOT-235).

### R4. What this does to the lead
- PREDICTION "the stretch of four runs x[t] = NAND(x[t-a], x[t-b]) at its leaking edge for some fixed delays from some tick on": HELD, but with a twist that was not predicted:
  at the edge place (a = 1 on the neighbour, b = 2 on itself) from tick 21, exact and early, because the xor term is frozen; and (a, b) = (1, 2) on the place's own past only from tick 2057, because the stream locks. The agreement with BOT-183's NAND-fed-its-last-two-answers is then exact AFTER the lock, as sequences; before the lock the stretch does not run it.
- PREDICTION "widths 2 and 6 run the same with other delays": HELD for the own-place form with delays (2,4); the edge form with (1,2) is the same for all even w.
- PREDICTION "hits are explained by periodicity, no recursion at w = 8, 16": HALF FAILED. w = 16 locks at 6401 and runs the w = 4 stream; w = 8 does not lock by 8192.
- The share 2/3 of w = 2, 4, 6, 16 is the NAND-recursion's fixed stream 0,1,1 (period 3) or its delay-2 double; the odd widths do not run a NAND recursion at the edge (it is AND there) and give shares near 2/5 and 41/90 etc.

## Slips
- The first version of the search skipped any table with an unseen input pair, so it found nothing for 0,1,1 (the pair 00 never occurs). Fixed: unseen pairs are free and the hit is checked against the named gate (NAND, NOR, AND, OR, XOR) over all ticks from 16 on.
- Hits with t0 = 16 are, not from tick 0; ticks 0 to 15 were not tested for the edge-neighbour rule.

## Limits
- One start (ones outside, noughts in the stretch), main wiring to 8192 ticks, delays 1..16, place offsets -2..2; mirror wiring for w = 1, 2, 4, 6 only; other turn for w = 1, 2, 4 only.
- Recursion search covers two-input recursions with the five gates NAND, NOR, AND, OR, XOR (in the first search, all tables with at least three input pairs seen). Three-input or longer recursions not searched except R0.
- Why the stream locks at 2058 (w = 4), 4370 (w = 6), 6400 (w = 16) and 22 (w = 2) is not known; w = 8 not locked by 8192 (not run longer). Not chased.
- No Lean. R0's NAND version and R2 are by hand from R0 plus computed constants; R1's constants are computed to 8192, not proven.

## What it is and is not
It is: a computed answer that the stretch's leaking edge runs an exact two-input NAND recursion early (neighbour at delay 1, itself at delay 2), from the machine's own rule with the xor term frozen; and that the "NAND fed its own last two answers" form holds for the stream only after it locks. It is not: a proof, a reason for the shares, a horizon, or a closing of the lead; the 2/3 match is left open (tried: own-place and edge-neighbour recursions; not tried: why the lock ticks are what they are, w = 8 beyond 8192, three-term recursions, other turns beyond w = 4; next test: prove the freezing chain in Lean, show the lock tick).
