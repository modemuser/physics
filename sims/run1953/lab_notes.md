# Run 1953: events cause events (AN EXPLORATION: a play-through with rules stated before running; not a result for the map)

new: against CRY-1572 and CRY-1577 (one chi or all 240: nothing is created; a line; a ball that never grows), CRY-1562 and CRY-1573
(a dot is a meeting; a root is a sum of two in 28 ways) and CRY-1570 (what a law of growth must do); against the old map's BOT-118,
BOT-121 (a graph that grows; its rate set by choices) and COS-040 ('2 in, 2 out'): three ways of letting a meeting make a chi,
played through. (2a) If the theta that the ninth reflection takes off a chi goes on as a chi, the count obeys N(t) = N(t-1) + dots,
and grows in the long run by lambda = 1.420459016800 a tick, the largest root of x^30 - 1 = sum_s |d_s| x^(29-s) with d_s theta's own
dots; it doubles every 1.9749 ticks; 10^61 chi after 400 ticks; the world's shares settle at omega_w = 0.420448, alpha_w = 0.579552
(NOT 19/40, NOT 16/30); the world is the reader's two rings only (60 roots, all Q and Qbar by the tick's-frame labels). The causal
graph is a binary tree: every event one in and two out (two in, two out with the reader's root counted); layers counted by DEPTH
double exactly, layers counted by TICK grow by 1.42. On pixels the cloud is a diffusion (r^2 = 1.09 t), an ellipsoid 1.7 : 1 : 1,
within one step of lattice time, ever denser: not an expanding sphere. (1) Joining with parents kept never reaches 240 kinds: the
reader has day sum f = 1 and joining adds day sums, so the world fills exactly the roots with f > 0 (108 to 129 kinds by start) and
no opposites; the count grows linearly by kind, faster than exponentially by head. (3) All nine reflections emitting: 87/20 chi per
chi per tick on average, lambda_3 = 5.6395, only 120 of the 240 roots ever present. (2b) Joining at one pixel lowers the factor to
about 1.24 and brings in 237 to 239 kinds.
reproduced: the products of a root with the 240 (1, 56, 126, 56, 1); 6720 pairs at product -1 and 2240 closed triples (CRY-1430,
CRY-1479); theta's class (14, 16) with one dot of size two (CRY-1557); the marks' sums 30 and 120; f(theta) = 1.

(The rules and the predictions below were written BEFORE any code of this run was run.)

## Searched first

`registry.py find closed triples` (CRY-1430, CRY-1479, CRY-1497: the 2240 closed triples; their bits cancel by linearity),
`find causal graph grows events` (0 records), `find doubling layer` (old map: BOT-310, BOT-314), `find events cause events creation`
(0 records); `seen.py causal graph growth` (old map: BOT-118 a finite start and a graph that grows 'by design', the doubling a
guess; BOT-121 the growth rate from one NOR is set by four choices; BOT-061 'an event being two chi meeting'; BOT-391; COS-040
'2 in, 2 out or something'), `seen.py emit theta dot creates chi` (only CRY-1563). The name run1953 was free (ls). On file:
- CRY-1562: a dot is a meeting of two chi, M_t(a, b) = <W^t a, b> in {-2..2}; every root has a nonzero product with 114 of 240.
- CRY-1572: with one chi, or all 240 from the first tick, nothing is created; node 9's reflection is the hop by the dot; one line.
- CRY-1577: the line subtracted leaves a ball that never grows. 'No sphere that grows.'
- CRY-1573: every root is a sum of two roots in 28 ways; on every tick exactly one of the two carries the W's dot.
- CRY-1570: the measured history demands H ~ T^2 early and a change from deceleration to acceleration; no reading gave it.
- CRY-1557, CRY-1563: alpha is the share of empty ticks; a measured clock counts events (N = alpha/omega per event).
- Old map (labelled as old map; gates are set aside): BOT-116, BOT-117 (a finite box gives fractions; an irrational mean needs
  infinitely many states), BOT-118 (the start is finite, the graph grows).
- Not on file: any rule by which a meeting creates a chi; a growth law of the count of chi from the structure; a causal graph of
  events on the new map; a cloud that grows by creation.

## What the structure offers (facts, checked first in run.py)

(F1) s_b(a) = a - <a, b> b. For two roots: <a, b> = -1: a + b is a root; +1: a - b is a root; 0: nothing; +-2: same or opposite.
     Per root: 1, 56, 126, 56, 1 roots at product 2, 1, 0, -1, -2.
(F2) One tick is nine such meetings in a row (order 4, 2, 3, 5, 1, 6, 7, 8, 0); the ninth, with theta, leaves the dot.
(F3) On the stack each dot adds copies of alpha_0 = delta - theta; marks 1, 2, 3, 4, 5, 6, 4, 2, 3 add to 30, squares to 120.
What is the structure's own: the nine reflections and the products. What every rule set below ADDS: that the root split off or
joined becomes a chi of its own, stepped by the tick like any other; and (rule set 1) that parents stay.

## The rules (fixed here, before running)

Common: the world is a multiset of chi (roots with whole-number multiplicity). Tick t = 1, 2, ... takes the world of tick t - 1 to the
world of tick t. Inside a tick every chi a goes through the first eight reflections (L a), meets theta with product
d = <L a, theta> (the dot of this tick; d = -<W a, theta>), and leaves as W a = L a - d theta. A chi made in tick t is first
stepped in tick t + 1. An EVENT is a meeting with nonzero product. Shares of the world at tick t: omega_w = (chi with d != 0)/(all chi),
alpha_w = 1 - omega_w. The reader's root theta is fixed (it is node 0's root); it is not counted as a chi of the world.

RULE SET 1 (joining only; parents stay). Start {c, -c}, c = alpha_1; also c = theta; c = u2 = (1,2,2,3,2,2,1,1). Each tick: step every
chi by W; then every pair with product -1 adds its sum; a chi with product -1 with the reader adds a + theta. Two versions, because
'every pair present' can be read two ways:
  1a (by kind): each unordered pair of DISTINCT ROOTS present adds one copy of its sum per tick.
  1b (by head): each unordered pair of individual chi adds one copy: n_a n_b copies of a + b.
RULE SET 2 (the dot emits). Start as above. 2a: each tick, every chi with dot d adds |d| chi sign(d) theta to the world (literally
L a = W a + d theta: the theta that the ninth reflection takes off becomes a chi); nothing else. So N(t) = N(t-1) + sum |d|.
2b: 2a on pixels, and then, at each pixel, chi with product -1 are replaced by their sum (see pixels; a meeting needs one place).
The pairing when several could join is NOT given by the structure: fixed here as greedy over pairs of roots in the order of the
package's root list, min(n_a, n_b) joins each. That order is an added choice.
RULE SET 3 (all nine emit). Each tick, at reflection k (root r_k = alpha_k, or theta for the ninth) with product p = <a_(k-1), r_k>
the chi goes on as a_k = a_(k-1) - p r_k and |p| chi sign(p) r_k are added. New chi start at the next tick.
PIXELS (rule set 2): a position is four whole numbers c on the four null links (CRY-1572's M; space X = sum c_i e_i with
e = (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1) in half cube sides; lattice time T = sum c_i in units sqrt3/2). Reading (S) of CRY-1572:
only the dot crosses: in tick t the chi hops -d along link ((t - 1) mod 4) (the links take turns). The emitted theta is created at
the pixel where the meeting was (the parent's pixel before its hop). All start at the origin.
CAUSAL GRAPH (rule set 2a): a node is an event (a chi's tick with a dot); an edge joins an event to the next event of each chi that
leaves it (the parent going on; each emitted theta). A root node 'start' for each starting chi.
THROUGH THE WALL: u = omega_w - alpha_w, clock N = alpha_w/omega_w, ruler psi^2 = (2 omega_w)^2. Times: ticks; events per chi
(d tau = omega_w dt); all events of the world counted (tau = running sum of events). Scale factors: the ruler; (count)^(1/3); the count;
the cloud's rms radius. D = (dH/d tau)/H^2 by differences; k from H ~ a^(-k) (T ~ 1/a).

## Predicted (before running)

P1 (1a): the kinds saturate at 240 within 8 ticks of the first event; after that 6720 = 240 x 56 / 2 pair events a tick plus the
   reader's, so the count grows LINEARLY, about 6720 + 56 a tick. No doubling.
P2 (1b): faster than any exponential (N' ~ N + c N^2): past 10^6 within 4 ticks of saturation; doubling time shrinks every tick.
P3 (1): from alpha_1 the first event is not at tick 1 (<alpha_1, theta> = 0); the first kind born is NOT an electron or a photon
   (no root is a photon); guess: a quark doublet (the reader's own class (14, 16)). From u2 the first event is at tick 1.
P4 (2a): exactly exponential in the long run; the factor per tick lambda is the largest root of
   x^30 - 1 = sum_s |d_s| x^(29 - s), d_s the dots of theta along its ring (16 dots, one of size two: 17 chi a day per chi);
   guess lambda between 1.45 and 1.60; NOT 1 + 19/40 exactly (the world is all reader-ring roots, young ones in excess);
   doubling time under 2 ticks; omega_w tends to a constant between 0.45 and 0.58, not 16/30 exactly (age structure).
P5 (2a): the world holds at most 60 + 2 distinct roots (theta's ring, its opposite's, and the two starters' rings).
P6 (3): mean emission per chi per tick over the 240 roots is 9 x 116/240 = 87/20 = 4.35; lambda near 5.35 (4 to 6.5); the world
   holds the rings of the plus and minus node roots: fewer than 240 distinct roots (guess 150 to 220).
P7 (causal graph, 2a): in-degree 1 (2 if the reader's theta is counted as coming in), out-degree 2 (3 at a dot of size two): '2 in,
   2 out' holds when the reader is counted; layers by tick grow by lambda, not by 2; longest chain = one event a tick at best.
P8 (wall): shares settle, so ruler and clock settle: no expansion by the ruler. Count^(1/3): exponential in ticks and in events per
   chi (D -> 0, never a deceleration); in all-events time the count is linear: D = -3 for count^(1/3), -1 for the count; none
   changes sign late. k = 0 in ticks; 3 and 1 in all-events time.
P9 (cloud, 2a): a branching walk: rms radius grows as the square root of the tick (a diffusion) about a centre that may drift;
   round to within 20 per cent (the links take turns); Gaussian profile; with a = rms radius: D = -2 and k = 2 (any diffusion
   does this). The lattice time T also spreads: half the cloud 'backward'.
P10 (2b): joining lowers the growth rate but it stays exponential (guess lambda between 1.2 and 1.5); new kinds appear beyond
   the reader's rings.
P11: a few million chi are reached near tick 30 to 36 in 2a.

## Tested

run.py (facts; rule sets 1a, 1b, 2a, 3 as exact counts on the 240 roots from the three starts; the causal graph of 2a chi by chi
to tick 22; 2a on pixels exactly to tick 82 and as exact moments to tick 300; 2b on pixels to 3 million chi; the wall's ratios);
check_rule1.py (written after the first run, when rule set 1 did not reach 240 kinds: where it stops and why);
build_page.py (events.html from page_template.html and page_data.json). Outputs: out.txt, out_rule1.txt, results.json.

## Results

Facts. (F1) to (F3) hold as stated; the ninth product is d = <L a, theta> = -<W a, theta>; theta's dots by age are
1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, -1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -2 (16 dots, sum |d| = 17; the
dot of size two comes at age 29, when theta comes back to itself); -theta is on another ring.

Rule set 1 (joining; parents stay). Without the reader nothing ever happens ({c, -c} have product -2 for ever). With it:
first event in tick 2 (alpha_1) or 1 (theta, u2). The kinds do NOT reach 240: they stop at 129 (alpha_1, tick 15), 114 (theta,
tick 25), 108 (u2, tick 16), each set closed under joining. Reason (seen after the run, by hand): the day sum f is kept by the tick
and adds under joining, f(theta) = 1, so everything made has f above the starters': the world is the 106 roots with f > 0 plus the
starters and what they give at f <= 0. Almost no root has its opposite present (2 of 108 from u2). First born from alpha_1: a Q
(tick 2), then L and Qbar (3), dbar and u^c (4), a gluon (5), X (6), W, ebar, a singlet (7): quarks first, the electron's kind in
tick 7; nothing like 'immediately photons and electrons'. 1a: the count grows linearly, 828 (u2), about 983 (theta), about 1433
(alpha_1) a tick. 1b: log10 N = 5.9, 8.6, 13.6, 23.0, 41.9, 79.2 at ticks 9 to 14 from alpha_1: the exponent itself grows.
Shares 1a late: omega_w about 0.43 to 0.45.

Rule set 2a (the dot emits). N(t) = N(t-1) + sum |d| exactly. From alpha_1: 2, 2, 4, 8, 12, 18, 26, 36, 48, 68, 98, 138, ...;
first dot in tick 2 (theta, u2: tick 1). lambda = 1.420459016800 (ln 0.35098; next root 1.127, so the factor is reached to nine
digits by tick 120); the limit shares follow from the age weights lambda^(-s): omega_w = 0.420447774, alpha_w = 0.579552226,
lambda - 1 = omega_w + 1.1e-5 (the dots of size two). The young are in excess and a young theta has few dots (ages 1 to 4 are
empty): that is why omega_w is below 16/30 and below 19/40. theta and -theta are made in equal numbers at every tick checked.
62 distinct roots at most (the reader's two rings and the two starters). 3 million chi in tick 40 (38 from u2, 41 from theta).

Rule set 3 (all nine emit). Emission per chi per tick: 2 to 10, mean 87/20 exactly (e^c 6, X 16/3, u^c 24/5, L 22/5, d^c 62/15,
Q, W, gluons, singlets 4); per day 120 to 180. lambda_3 = 5.6395044 (doubling in 0.40 tick); 3 million chi in tick 9. Only the
rings of the plus and minus node roots are ever present: 120 of 240 (Q 30, Qbar 30, d^c 15, dbar 15, L 10, Lbar 10, e^c 5, ebar 5);
never a W, gluon, X, u^c or singlet. 91 per cent of the world is a node root just made; omega_w = 0.4283.

The causal graph (2a). Events per tick: 0, 2, 4, 4, 6, 8, 10, 12, 20, 30, 40, 56, 80, 112, 160, 232, 334, 472, 664, 942, 1336,
1902: the ratio tends to lambda = 1.42, not 2. In-degree 1; out-degree 2 at each of the 384 events old enough to check (3 at a dot
of size two, first possible in tick 30). Counting the reader's root as coming in: two in, two out. By depth from the start the
layers are 2, 2, 4, 8, 16, 32, 64, 128, 256 (complete to depth 8 at tick 22): they double. The deepest chain after 22 ticks has 21
events; a chain gains at most one event a tick, on theta's ring 16 in 30 ticks, never more than 4 ticks apart. The graph is a tree:
no two chi ever meet in 2a, so there is no event with two chi coming in.

Pixels (2a). Exact to tick 82 (9.0 x 10^12 chi on 28499 pixels, 19903 points of space); the count agrees with the count law at
every tick; moments exact to tick 300. Occupied pixels: 1017 at tick 30, 9803 at 60, 26407 at 80. rms radius (half cube sides):
5.48 (30), 7.92 (60), 11.32 (120), 18.01 (300): r^2 = 1.090 t - 2.6, power 0.509: a diffusion. Centre at the origin exactly.
Not round: principal variances 0.59 : 0.60 : 1.80 of their mean at tick 300 (sd 1 : 1 : 1.74); the long axis is the cube axis
y = n_1 - n_2 + n_3 - n_4 (links of odd ticks against links of even ticks). Lattice time T: mean 0, sd 0.715 at every tick from 15
on; half the chi at T = 0, a quarter each side: the cloud is a thin slab in T. Profile at tick 82: <r^4>/<r^2>^2 = 1.80 (Gaussian
ball 1.67); the farthest occupied point at 7.5 sigma. The density at every place grows without bound (the fullest point holds
0.4 per cent of all chi at tick 82).

Rule set 2b (joining at one pixel). 3 million chi in tick 55 (alpha_1, theta) or 53 (u2); factor per tick about 1.243 to 1.246
(mean of the last 20 ticks; it wobbles with period 4, the links' turn); joins are 50 to 62 per cent of the dots; omega_w about
0.55; 237 to 239 kinds present; by share Qbar 0.37, Q 0.34, d^c 0.09, dbar 0.08, L and Lbar 0.03 each, X 0.017, u^c 0.014,
singlets 0.006, W 0.004, gluons 0.003, e^c 0.0002. More Qbar than Q: the greedy order is not symmetric under a -> -a.

Through the wall (2a). The shares settle within a day: u = -0.1591, clock N = 1.3784, ruler 0.7071 (to six digits 1/sqrt 2: not
checked as exact): no expansion by the ruler. D = (dH/dtau)/H^2: count or count^(1/3) in ticks or in events per chi: 0 (pure
exponential: N = exp(0.8348 tau) with tau in events per chi); in all-events time the count is linear in tau (one chi per event):
D = -1 for the count, -3 for its cube root (the differences give -1.02, -3.06 at this coarse step), k = 1, 3; with the cloud's rms
radius as scale: D = -2.000, k = 2.000 in ticks and in events per chi (a diffusion). Nothing changes from slowing to speeding up.

## Predictions: held and failed

Held: P2 (faster than exponential), P4 in part (exactly exponential; 'not 19/40, not 16/30'; its range failed, below), P5 (at most 62
roots), P7 (in 1, out 2; two in two out with the reader; layers by tick grow by lambda), P8 (0; -1 and -3; no change of sign),
P9 in part (diffusion; D = -2, k = 2), P10 in part (still exponential, new kinds).
Failed: P1 (the kinds do not saturate at 240: 108 to 129; the late rate is 828 to 1433 a tick, not 6776). P3 in part (first born
from alpha_1 is a Q, not the reader's own Qbar; 'not an electron' held). P4's range (lambda = 1.4205, below 1.45; omega_w = 0.4204,
below 0.45): I took the dots as spread evenly over theta's day; they are not, the first four ages are empty. P6 (lambda_3 = 5.64,
inside the range, but 120 distinct roots, not 150 to 220). P9: not round (1.74 : 1 : 1 in sd, guessed within 20 per cent); the
lattice time does NOT spread (sd 0.715 for ever), so there is no 'backward half'. P10's range (1.24 is inside 1.2 to 1.5: held).
P11 (3 million in tick 40, guessed 30 to 36). Not predicted: layers by depth double exactly; rule set 1 makes a world of one sign
of the day sum; rule set 3 never makes half the roots.

## Slips

- The first run printed 'all 240 kinds present at tick None' for rule set 1: my prediction, not the play, was wrong; check_rule1.py
  was written after it to find where the kinds stop. The reason given (day sums add) is by hand.
- D for the all-events time comes out -3.06 and -1.02, not -3 and -1: central differences across a factor of 1.42 a tick.
- The dot of this tick is d = <L a, theta>, the product actually met by the ninth reflection; the package's g_t = <W^t a, theta>
  is minus the next one. A theta just made therefore has its dot of size two at age 29, not at once.

## Limits and what is whose

- The structure's own: the products, the nine reflections, that a meeting at product -1 or +1 has a third root in it. ADDED by
  every rule set: that this third root is a chi of its own from then on; in rule set 1 that the parents stay and that 'present'
  means anywhere; in 2b the order of pairing; on pixels the reading (S) of the hop and where the new chi starts.
- 2a's law is one linear table iterated (the tick's permutation plus two rows): lambda is its largest eigenvalue. The reader's root
  is singled out by hand as the only thing a chi meets; chi never meet each other in 2a.
- What does not look like our world: a world of Q and Qbar only (2a); a density that grows without bound at every place; no
  expansion (the cloud diffuses; the shares, so the ruler and the clock, stop changing after a day); never a change from slowing to
  speeding up; the count has no end (10^61 at tick 400, 10^183 at tick 1200); rule set 1 by head and rule set 3 are faster still.
- One order of the nine reflections; tick's-frame labels for the names; three starts.
- A page: events.html (local; its script checked with node; two headless screenshots looked at and deleted).
