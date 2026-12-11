# Run 1364: a rotor walk on the net of eight steps (fixed order, whole numbers, no chance)

## Searched first
- `registry.py find rotor walk`, `rotor router`, `fair hops`, `fixed order thirds`; `seen.py` of the same words.
  Found: CRY-186 (fair hop = split, lazy product walk, run 1363), CRY-184 (field at rest from days),
  CRY-129 (amount at a place = days rendered; STA-026 = expected visits), CRY-128 (eight steps = differences
  of two neighbours), BOT-339 (thirds in a fixed order, a hand comes with it, QUA-127), BOT-164/BOT-291
  (a ring of three as a rotor; not a rotor walk on a net). No record has a rotor walk (pointer cycling through
  steps) on a net: new here as a test, not a new concept on the map. The hostile read (second-read-wave-five)
  asks: can fair shares come from a fixed order with no chance.
- Textbook (from memory, not looked up): rotor-router (Priezzhev et al. 1996 as Eulerian walkers; Propp machine);
  Cooper and Spencer 2006: on Z^d the rotor walk from one source sent n times has visit counts within a constant
  of n times the fair walk's expected visits, constant independent of n.

## Tested
1. Eight-step rotor on whole triples (all coordinates of one parity), one fixed order at every place, n chips sent
   ONE AFTER ANOTHER from the origin to an absorbing box (absorbed when any |coordinate| >= R), R = 8, 12, 16.
   Visits per place against n G(x); G = expected visits of the fair walk to the same box, floats (sparse solve).
2. Orders: (a) three-thirds binary counter x fastest, then y, then z; (b) the other two cyclic orders, and the three
   non-cyclic orders; (c) reflected Gray code; (d) three random fixed orders (seeds 1,2,3), (e) a reversed (a).
   Start: all pointers at 0, and (smaller set) random pointers (seed fixed). Hand: dipole, mirror asymmetry,
   angular momentum L = sum of x cross step over all moves (circulation), mean exit point.
3. Product form: three rotors per place (one per axis, 4 states: stay,+,stay,-, and three other phase patterns),
   a day takes the axes in a fixed order, sequentially (later axis reads the pointer at the place reached) or
   simultaneously. Fair comparison: product of three lazy walks (stay 1/2, +-1/4), absorbed at day end.
4. Exact identity of the chip counts: counts at the step out of a place are ceil((v - o)/8), identity
   v(x) = n [x=0] + sum over steps s of d(x - s, s); correction e = d - v/8; checked in integers.

## Predicted before (saved before the first real run)
P1. Discrepancy max|v - nG| bounded in n for every R (flat for n from 10^2 up), between about 1 and 6 visits,
    growing with R at most like log R (R=16 within a factor 1.6 of R=8); not a power.
P2. Every order bounded; the order changes the constant (factor up to about 2), not the class. Hand: with all
    pointers started alike a bounded dipole and bounded L (L/n -> 0); NO steady circulation growing like n.
    Cyclic relabelling of axes turns the hand; non-cyclic (a transposition) mirrors it. Random start: smaller hand.
    The reversed order gives the mirrored hand. We expect a hand; my guess is that what appears is a bounded
    offset of the starting state, not a steady curl.
P3. Product form also bounded; adjacent stays (B pattern) more coherent, larger constant; axis order changes
    the constant; no steady circulation.
P4. Identity exact (all integers); |sum of the eight e into a place| <= 7 crude, observed max about 2 to 3,
    not growing with n.

## Results (all computed; integers for the walks, floats only for G, fits and the fair baseline; files: results.json, results_ext.json, check_dipole.json)
One round, plus one extension of the same tests (`run.py ext`: larger n for R=16, and R=24; phase offsets for the simultaneous form).
1. Eight-step rotor, chips one after another from the origin to the absorbing box. Max |v - nG|, every order: a big
   transient (peak about 1.15 R at n of a few hundred to a thousand: 8.5, 12, 17, 27.5 for R = 8, 12, 16, 24), then flat in n
   from n = 3*10^4: counter order xyz R=8: 4.0, R=12: 4.8, R=16: 4.9, R=24: 5.95; random order 1: 3.2, 4.0, 4.4, 4.9.
   Bounded in n at each R (Cooper-Spencer-like, textbook); growth with R is slow (about +1 per +8 in R here) and I cannot tell log from
   a power of about 0.36 with four sizes and max-over-places statistic. Random pointer start has no transient (about 6 from n=100 on).
2. Order. All six counter orders (a, the cyclic b, the non-cyclic b) and the reversed counter give IDENTICAL discrepancy
   numbers: they are relabellings of the axes (and a point reflection) of one another and the box is symmetric: by hand,
   confirmed. So "thirds in the other cyclic order" changes nothing but which axis carries which share of the hand.
   Gray and random orders: same class (3 to 6), no ordering of constants worth a claim.
   HAND, all pointers started in phase (the same order everywhere, every place at the same point of the order):
   a standing DIPOLE of the exit points, not a curl. Exit sum E = sum over places of P_(v mod 8), P_m = first m steps of the order
   (exact, integers, three orders checked: check_dipole.py). For the counter order the mean partial sum is (1/2, 1, 2): E ratio 1:2:4
   in the order of the thirds (x fastest smallest); numerically 420:774:1720 (R=8). It does not grow with n, it grows with the
   number of places (about R^3). Gray: (0,0,2); random: whatever the order's partial sums give. The reversed order negates it;
   relabelling permutes it (cyclic: permutes; transposition: permutes, L changes sign as a pseudovector: seen in the numbers).
   Random pointer start: E is of the size of the noise (tens to a couple of hundred), no standing hand.
   Circulation L = sum x cross step: bounded in n at every R, sign changes with n, a few hundred at R=8 to a thousand at R=16 after
   the transient; the fair walk's noise at n=10^4 is 2500 to 5000; no steady curl (L/n goes to nought). Mirror differences
   |v(x) - v(-x)| (per axis and all three): 4 to 9, the size of the discrepancy: no separate hand in the visit counts.
3. Product form, three 4-state rotors per place, sequential (the later axis reads the pointer at the place reached):
   bounded, discrepancy 3 to 5 (R=8 and 12), 4.1 at R=16 at n=10^5, mirror differences 2 (smaller than the eight-step rotor's 4 to 9).
   The six axis orders are again relabellings of one another (identical numbers). Dipole of exits (1691,1881,2138) at R=8: 1:1.1:1.26, small.
   SIMULTANEOUS form (all three pointers read at the day's start place): FAILS. With equal phases the walker only moves
   along the diagonal and the discrepancy is 15 n; with phases (0,1,2), (0,2,1) the discrepancy grows like 0.4 n. The three pointers of a place
   advance in lockstep, so a place realises only four joint steps in a fixed cycle, never the product of three independent shares.
   Sequential order breaks the lockstep because the later axis meets a different place's pointer. So a fixed order of the thirds is
   what makes the product form work. (Not tried: a simultaneous form with pointers of different periods.)
4. Exact identity (integers, every interior place, every run): the departures of a place by the step at pointer position k are
   d = ceil((v - o)/8), o = (k - p0) mod 8 (checked at all places), and the balance v(x) = n[x=0] + sum_s d(x-s, s) holds exactly.
   With e = d - v/8 (|e| <= 7/8, attained), sum over the eight steps of e = 0 at each place, and
   (sum of the eight neighbours' v) - 8 v(x) = -8 sum_(steps into x) e   for every x off the source (integers, checked),
   i.e. the mean over the eight neighbours less v is minus the sum of eight bounded terms, |.| <= 7 crude;
   observed maximum 2.4 to 3.25 (R=8 to 24), measured at the end of each run only. In u = v/n: off the source, |mean u_nbr - u| <= 3.25/n here.
   Representation v - nG = (I-P)^-1 (sum of e into the place) checked in floats to 1e-11. The correction is fixed by v mod 8 and the start pointer:
   e_(y,s) = [s among the first (v mod 8) steps from the start] - (v mod 8)/8.

## Slips
- First draft of the axis-rotor loop carried two stray lines adding to L; removed before the run that counts.
- Prediction P1 (flat from n=100) was wrong for the aligned start; P2 expected the cyclic orders to differ in constant: they are relabellings.

## Limits
Box walls are in every number (absorption), not the infinite net; four sizes only, one seed for random pointers and random orders;
the correction's maximum was taken at the final n only; chips one after another (one walker at a time); no Lean; the fair G is floats.

## What it is and is not
A test of the textbook rotor walk on this net. It shows fair visit counts up to a small bounded error from a fixed order with no chance,
with whole numbers, and that the fixed order brings a bounded dipole when all places are in phase. It does not show that a day of the
machine is such a rotor, nor where the rotor's start state comes from (put in: all pointers equal, or random with a seed).
