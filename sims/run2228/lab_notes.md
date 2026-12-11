# run2228: equal weight from one orbit? (10 Dec)

Our discussion: does the start being the first chronon's whole W(E8) orbit (all 240 roots at one pixel at tick 0,
one of each; run 2227) force the equal weight over hidden ripples that Born's Z0 needs (run 2225)? Written only
inside `sims/run2228`. Words as in runs 2225 and 2227: chronon (a root of E8 carried by the tick), fibre (the roots a
coarse reader cannot tell apart: one class (sigma, f), CRY-1829), ripple (p3, p5), the start (tick 0, all 240 roots on
one pixel, frame 0 on all four stacks), a meeting (two chronons holding the same four frame numbers on one tick, run
2227's dictionary).

## Searched first

`registry.py find` "equal weight orbit start", "typicality Weyl orbit", "one of each root", "sampling without
replacement"; `seen.py` with the same words. Hits: only CRY-2047 (on "one of each root"). Read in full: CRY-2045,
CRY-2046 (run 2225: lab notes and run.py), CRY-2047, CRY-2048 (run 2227: lab notes, run.py, out.txt), CRY-1829,
CRY-1828, CRY-039, CRY-096; run 2226's lab notes and summary (read only). BOT-268 and COS-024 taken from the brief and
run 2227's notes. Nothing on file derives equal weight from the start's orbit; nothing computes the hidden law over
the meetings that the one start actually makes.

Checked before computing: run 2225's bit table G[a, t] = <W^t a, theta> equals run 2227's `tick.bits` (all 240 x 30):
the two runs use one convention.

## Tested (plan)

Machine: run 2227's, unchanged: no firings; chronon alpha carries four renderings C4^i alpha; place c_i(t) =
sum_{s<t} g_s(C4^i alpha); a meeting of a, b at tick t is c_a(t) = c_b(t). The reading of run 2225: the current root
r = W^t alpha, its coarse class (sigma(r), f(r)), its hidden part = which root of the fibre (equivalently its
(p3, p5) ripple values at tick t). The firing test of run 2225 at a meeting: bits <r_a, theta>, <r_b, theta> opposite
and +-1. "Equal weight" = uniform on fibre X x fibre Y, under which P(fire | X, Y, t) = P_eq(X, Y, parity) (CRY-1829,
CRY-2045).

(1) Over the meeting events of the one start (tick 0: all 28680 pairs; ticks 1..62; and the 123 co-moving pairs over
    one day), for each class pair (X, Y): the hidden law over X x Y against uniform (total variation, cells reached),
    and fires against equal-weight fires; split into tick 0 / ticks > 0 / co-moving.
(2) The (0, 0) fibre: its root system (inner products), which isometries keep it, whether the whole W(E8), the
    normaliser (480) or the start's own symmetry join 6 and 20; the symmetry group of the whole one-start history
    (elements of the normaliser that map the four-rendering bit table to itself up to a relabelling of ticks); the
    share of Born's readings (pairs, equal-weight fires) that touch (0, 0).
(3) Typicality: frequencies over the meetings that occur against equal-weight shares; the size of any departure and
    its law in the fibre size.
(4) The joint law of (setting chronon's hidden part, pair's hidden part) over the distinct triples the one start
    holds: exact mutual information, Hall's measurement-dependence M (total variation between p(lambda | a) for the
    two values of a setting read off the setting chronon), the best local CHSH it allows; against run 2226 (product
    start: I = 0 before contact) and Hall's threshold.

## Predicted (written before any computation)

Side chat: the orbit gives equal weight over fibres and hidden parts; Born's weight, Boltzmann's weight and the horizon
problem are one fact.

Coordinator: (1) holds exactly for one-ring fibres (the 120 act transitively, the start is W(E8)-invariant); (0, 0)
stays split 6 + 20 under anything that keeps the tick, so a small exact departure lives there; (3) frequencies over a
day's meetings equal equal-weight shares exactly, not O(1/N); (4) the joint law is a product only for pairs that have
not met since the start.

Mine (by hand, before running):
- Q1 (exact, 90 %): at tick 0 every pair meets, so over X x Y with X != Y the hidden law is exactly the full product,
  uniform: equal weight holds exactly, with no symmetry argument needed (one of each is the counting measure). For
  X = Y the law is uniform on X x X minus the diagonal ("one of each": no chronon meets its own copy). The diagonal
  never fires (equal bits), so the tick-0 fire share in a same-class pair is P_eq |X| / (|X| - 1): an exact departure
  of order 1/|X|, upward. This contradicts the coordinator's "exact, not O(1/N)" for same-class pairs.
- Q1' (computed, 75 %): meetings at ticks > 0 are selected by c_a(t) = c_b(t), a condition on the pair's own bit
  history, so their hidden law is far from uniform (TV of order 0.5 or more) and their fire share departs strongly
  from equal weight, like run 2225's "repeat meetings" (and the 123 co-moving pairs, which share all four day sums,
  most of all: I expect them to fire well below equal weight).
- Q2 (exact, 85 %): the (0, 0) fibre is the set of roots orthogonal to u2 and to the day vector, a root subsystem
  of 26 roots = A4 (20) + A2 (6). Any isometry that keeps the 26 as a set is an automorphism of A4 + A2 and keeps each
  component, so NO linear symmetry, of W(E8), the normaliser, or anything else, joins 6 and 20. The reading-keeping
  subgroup of the whole W(E8) (pointwise stabiliser of u2 and d) is W(A4) x W(A2), order 720: transitive on each part,
  not across. The start's own symmetry once the tick is kept is at most the normaliser; with theta and the four
  renderings kept I expect it to be tiny (trivial or order 2). The one start does not need the symmetry: it holds the
  6 and the 20 one each, which is the equal weight on (0, 0) by counting.
- Q3 (exact, 85 %): typicality holds exactly at tick 0 for X != Y and up to the factor |X|/(|X|-1) for X = Y; summed
  over all tick-0 pairs the departure is small (below 1 %) and positive. Over ticks > 0 it fails (Q1').
- Q4 (exact, 80 %): over distinct triples (s, a, b) the joint law is uniform on distinct triples: a product except for
  the exclusion of coincident roots. Where the setting chronon's fibre equals one of the pair's (size n):
  I = log2(n/(n-1)) bits (0.0484 for n = 30, comparable with Hall's least 0.046 bits!), M = 1/(n - 1) for a balanced
  setting; for different fibres I = 0 exactly. Best local CHSH below 2 + 2M, far from 2 sqrt2 for n >= 4.
  So the one start is not a product start (run 2226's assumption), but the correlation it leaves is the
  "without replacement" correlation of one finite orbit, negative and of order 1/n.

If Q1 to Q4 hold: Boltzmann's equal weight at the start is supplied by "one of each" for the snapshot reading at the
start, exactly up to the exclusion term; it is NOT supplied for meetings after the start (which are history-selected),
and Born's Z0 for readings made at later meetings still needs the snapshot put-in.

## Runtime

`run.py` -> `out.txt` (and `results.json`), 7 s, 80 MB, one process. Exact integers and fractions; floats only in
printing and in the mutual informations.

## Results

Marks: [exact] enumerated in integers or fractions; [by hand] argued; [reading].

**Checks [exact].** The 21 classes (sigma, f) and their sizes are run 2225's; sigma(W a) = -sigma(a), f(W a) = f(a), so
the tick maps fibre (sigma, f) onto fibre (-sigma, f); the ripple decomposition
$g_t = f/30 + (\sigma/2)(-1)^t + p_3(t \bmod 3) + p_5(t \bmod 5)$ holds for all 240 roots, and $(p_3, p_5)$ tells the
roots of every fibre apart (so "the hidden part" = "which root of the fibre"). Meeting events of the one start:
28680 pairs at tick 0 (all 240 on one pixel), 17167 later meetings of non-co-moving pairs (last at tick 62), 2412
meetings of the 123 co-moving pairs in one day. Pixel occupancy at later meetings ranges 2 to 60; exactly two on the
pixel (the only meetings where run 2145's firing can act) in 435 + 418 of them.

### (1) The hidden law over the meetings that occur

**At the start [exact].** Every pair meets at tick 0, and the start holds each root once. So for classes $X \ne Y$ the
hidden law over $X \times Y$ is the full product, exactly uniform (all 420 off-diagonal class pairs). For $X = Y$ it
is uniform on $X \times X$ minus the diagonal (no chronon meets its own copy):
$$\mathrm{TV}\big(\mu_{XX}, \mathrm{unif}(X\times X)\big) = \frac1{n_X},\qquad
\frac{\text{fires}}{\text{equal-weight fires}} = \frac{n_X}{n_X - 1}$$
(15/14, 30/29, 26/25 in the classes that fire; the diagonal never fires because a root's bit equals its own). The
two singleton fibres $(\pm2, 0)$ ($\pm\theta$) never meet their own class. Over all tick-0 pairs: 6272 ordered firing
pairs (exactly CRY-1829's 6272: the start's snapshot holds every firing pair of E8 once) against
$244084/39 = 6258.56$ under equal weight: departure $+131/61021 = +0.215\,\%$.

**At every tick, one chronon at a time [exact, and by hand].** $W^t$ permutes the roots, so the current roots at any
tick are again all 240, one of each: a single chronon's hidden part is exactly uniform on its fibre at every tick,
over the start's chronons. The one start IS run 2225's invariant measure, one copy of it, for one chronon at a time.

**After the start [exact counts].** Meetings at $t > 0$ are selected by $c_a(t) = c_b(t)$, a condition on the pair's
own bit history: none of the 351 class pairs met later has a uniform hidden law; event-weighted TV from uniform
0.55 (max 0.99). Fires against equal weight:

| meetings | events (ordered) | fires | equal weight | departure |
|---|---|---|---|---|
| start, tick 0 | 57,360 | 6,272 | 6,258.56 | +0.215 % |
| later, non-co-moving (t = 1..62) | 34,334 | 3,574 | 3,390.94 | +5.40 % |
| 123 co-moving pairs, one day | 4,824 | 44 | 395.08 | -88.9 % |
| later + co-moving | 39,158 | 3,618 | 3,786.02 | -4.44 % |
| later + co-moving, exactly two on the pixel | 1,706 | 256 | 143.48 | +78.4 % |

By tick the later departures swing from -100 % (ticks 28 to 30: the co-moving pairs' day boundary, 0 of 10.9) to
several hundred per cent (ticks 32 to 40). The reason is structural, not a sampling error: in the one start a
chronon's place is a function of its own root (place and charge are one count), so "these two are on one pixel" is a
statement about their hidden parts. In run 2225's gas positions were drawn independently of roots, which is what made
the snapshot law uniform on fibres.

### (2) The (0, 0) fibre

**[exact]** The fibre (0, 0) is exactly the set of roots orthogonal to $u_2$ and to the day vector $d$, and it is a root
system: $A_2 \oplus A_4$, the 6 (rank 2, pure period 3, $p_5 = 0$) and the 20 (rank 4, pure period 5, $p_3 = 0$).
- The reading-keeping subgroup of the whole $W(E_8)$ (pointwise stabiliser of $u_2$ and $d$; Steinberg: generated by
  the reflections in the roots orthogonal to both) is $W(A_4) \times W(A_2)$, order 720. It is transitive on 20 of the
  21 fibres and splits (0, 0) as 6 + 20. Only 15 of its elements commute with the tick. Run 2225's 120
  reading-keeping normaliser elements all lie inside it.
- All 480 normaliser elements keep (0, 0) as a set; none joins 6 and 20.
- **[by hand]** No isometry of any kind can join them: an isometry that keeps the 26 roots as a set is an
  automorphism of the root system $A_2 \oplus A_4$, and an automorphism keeps irreducible components, which here are
  not even isomorphic. So the split does not depend on keeping the tick: it is fixed by the reading itself.
- The start's own symmetry with its dynamics: the permutations of the 240 chronons that keep the whole meeting history
  (which pairs meet at which tick, 0 to 89) have exactly the orbits of $\langle C_4, -1\rangle$ (colour refinement
  gives an upper bound equal to them; $C_4$, the cyclic relabelling of the four links, and $-1$ both keep the
  history): orbit sizes 8 (22), 4 (6), 2 (20). Of the normaliser only $\pm1$ keep it. $C_4$ does not keep the reading;
  $-1$ sends $(\sigma, f) \to (-\sigma, -f)$. Inside (0, 0) the orbits have sizes 2 and 4. So the one start with its
  dynamics has almost no symmetry; it acts transitively on no fibre larger than 2.
- What carries equal weight on (0, 0) is not a symmetry but the count: the start holds the 6 and the 20 once each. It
  matters for Born's readings: the +1 bit has share 1/3 in the 6 and 1/5 in the 20, so a weight $w$ on the $A_2$ part
  gives $P(g = +1 \mid (0,0)) = w/3 + (1-w)/5$, and only the counting weight $w = 6/26$ gives the equal-weight $6/26$.
- Share of Born's readings that touch (0, 0): 5889 of 28680 pairs at the start (20.5 %), 636 of 3136 firing pairs
  (20.3 %), 4392 of 19579 later meetings (22.4 %).

### (3) Typicality

**[exact]** Frequencies over the meetings that occur equal the equal-weight shares exactly at the start for every
$X \ne Y$, and up to the factor $n_X/(n_X - 1)$ for $X = Y$ (the "without replacement" term of one finite orbit:
$O(1/n_X)$ with $n_X$ the fibre size, not $O(1/N)$ with $N$ the number of meetings, and it does not shrink with time).
They fail for the meetings after the start, by -89 % to +78 % depending on the selection (table above). The start's
snapshot is a 240-chronon contact, not a two-chronon reading of run 2225's kind; the two-chronon readings that occur
are all after the start and all history-selected (every pair met before, at the start).

### (4) The setting chronon and the pair

**[exact]** Over the start's distinct triples (setting chronon $s$, pair $a, b$), the joint law is uniform on distinct
triples: a product except for the exclusion of equal roots. Given the classes:
$$I(s; (a,b)) = 0\ \ (\text{different fibres}),\quad \log_2\frac{n}{n-1}\ \ (s \text{ shares one fibre}),\quad
\log_2\frac{n}{n-2}\ \ (s, a, b \text{ in one fibre}),$$
0.0489 and 0.0995 bits at $n = 30$ (enumeration agrees with the closed forms for n = 2 to 30). Averaged over all
13,651,680 ordered triples: 0.0115 bits; the setting shares a fibre with the pair in 13.6 % of triples. With both
setting chronons and the pair in one fibre of size n and balanced binary settings (worst of 6 to 12 tried, exact):
$$M = \frac{2}{n-2},\qquad S_{\rm best} = 2 + 2M = 2 + \frac4{n-2}$$
(2.1429 at n = 30, 2.1667 at 26, 2.2222 at 20, 2.5 at 10, 3 at 6, 4 at 4). Hall's threshold $M \ge \sqrt2 - 1$ is
reached only for $n \le 6$: four distinct chronons in one fibre of at most 6 roots. Over the later meetings, with $s$
any of the other 238 chronons, the exclusion information is 0.0116 bits on average; the pair's own two hidden parts
are strongly dependent (about 1.2 bits given classes, with a finite-sample bias I did not remove).

Against run 2226 (product start: $I = 0$ exactly before contact): the one start is not a product, but the correlation
it leaves between a setting chronon and a pair is the exclusion of one finite orbit, negative, zero across fibres,
of order $1/n$ within one. It reaches Hall's threshold only in fibres of 6 roots or fewer.

## Predictions: held or failed

- Side chat (orbit gives equal weight over fibres and hidden parts; Born's, Boltzmann's weight and the horizon
  problem one fact): HELD IN PART. Held for one chronon at every tick and for the start's snapshot of pairs (exact up
  to the exclusion term). FAILED for the meetings after the start, which are the only two-chronon readings that occur.
- Coordinator: (1) "exactly for the one-ring fibres because the 120 act transitively": the result holds, but not for
  that reason: it holds for every fibre including (0, 0) and the two-ring ones, because the start holds each root once;
  no symmetry is needed and the start's own symmetry (with its dynamics) is too small to do it. "(0, 0) stays split
  under anything that keeps the tick, so a departure lives there": the split HELD and is stronger (no isometry at all
  joins it); the departure FAILED: the count gives (0, 0) equal weight. (3) "exact, not O(1/N)": FAILED for
  same-class pairs (factor n/(n-1)) and for all later meetings. (4) "a product only for pairs that have not met since
  the start": every pair met at the start; the start's law is product-minus-exclusion; later meetings are not product.
- Mine: Q1 HELD (exact, including 1/n and n/(n-1)). Q1' HELD (TV 0.55, departures -89 % to +78 %); I said
  co-moving pairs fire well below: held (-89 %). Q2 HELD (A2 + A4, 720, no join); I expected the start's symmetry to be
  "trivial or order 2": it is $\langle C_4, -1\rangle$-sized (orbits up to 8), still not transitive. Q3 HELD (+0.215 % at
  tick 0, below 1 %). Q4 HELD in the closed forms; not predicted: S_best = 2 + 4/(n-2) exactly and the threshold n <= 6.

## Slips

- A leftover placeholder loop and an unused object array in the first draft of run.py were removed before the run
  that wrote out.txt (they did not touch any printed number). One extra check (2c) was added and the run repeated.

## Limits

- Run 2227's machine with no firings. Of the later meetings, 853 are exactly two on the pixel and 128 pairs among
  them would fire under run 2145's rule; firing changes the roots and the later history, not modelled. The start
  itself (240 on one pixel) is not a firing meeting under that rule.
- The chronon's reading is taken on rendering 0 (alpha itself); the four renderings enter only through the meeting
  condition.
- The dictionary of run 2227 is put in (frames as places, four renderings in parallel). Under CRY-831's other reading
  (the day a light-front boost) chronons stay within the wobble of the start, meetings would be different.
- One E8 only (the plate's many pixels not tested). The "joint law" in (4) is a frequency over which chronons are
  called setting and pair, over one fixed state.
- Hall: settings tried are balanced functions (a handful), not a full optimisation; the S_best formula is for those.
- Mutual informations at later meetings carry finite-sample bias. Not Lean; no hostile read.

## What is put in

Run 2227's dictionary and meeting rule; the one start (one of each root at one pixel); run 2225's reading (coarse
class of the current root; the firing test on rendering 0); that a setting is a balanced function of one chronon's
root.

## What this does to Z0's put-ins (CRY-2045)

- Equal weight at the start (Boltzmann's): SUPPLIED for one chronon at every tick and for the start's own snapshot of
  pairs, by counting (the start is one complete orbit), exact up to the exclusion term $n/(n-1)$ in same-class pairs.
  NOT supplied for the readings that actually happen afterwards: those are two-chronon meetings, and in the one start
  a meeting selects the hidden parts.
- A reading sees a one-tick snapshot, not the pair's history: still put in, and now sharper: with the one start, no
  later meeting is a snapshot (place is a function of the root).
- The joint rule at the meeting: untouched.
So Born's last put-in and the horizon problem are one fact only at the start itself; for readings after it they are
not, unless the snapshot put-in is kept.

## What is new relative to which record

- CRY-2045 (run 2225): its "not derived: that the machine is IN the invariant measure" is answered for one chronon
  (the one start is one copy of the invariant measure at every tick) and for the start's snapshot; new: the (0, 0)
  fibre is the root system $A_2 \oplus A_4$, the full reading-keeping subgroup of W(E8) is $W(A_4) \times W(A_2)$
  (720, containing run 2225's 120), and no isometry joins its two parts; the start supplies the 6 : 20 weight by count.
- CRY-2047 / CRY-2048 (run 2227): the start's meeting history has automorphism orbits of $\langle C_4, -1\rangle$ only;
  meetings after the start are history-selected (TV 0.55; -89 % to +78 % in firing); the correlation the start leaves
  between a setting chronon and a pair is the exclusion term, 0 across fibres, $\log_2(n/(n-1))$ within, mean 0.0115
  bits; Hall's threshold needs four chronons in a fibre of at most 6 roots.
- CRY-1829: the start's snapshot holds each of its 6272 firing pairs exactly once.
- Run 2226: product start I = 0; the one start is product-minus-exclusion.

## Lean drafts (text only; not written)

```lean
-- the (0,0) fibre is a root system A2 ⊕ A4; its two parts are not joined by any isometry keeping it
theorem fibre00_eq_orth : fibre (0,0) = {r ∈ E8.roots | ⟪r, u2⟫ = 0 ∧ ⟪r, dayVec⟫ = 0}
theorem fibre00_components : (components (fibre (0,0))).map card = [6, 20]   -- by decide on the 26 × 26 Gram
theorem readingStab_card : (pointwiseStab {u2, dayVec} : Subgroup (Weyl E8)).card = 720
-- the start's snapshot: for X ≠ Y every (a, b) ∈ X × Y occurs once; X = Y misses the diagonal
-- fires among distinct same-class pairs = P_eq(X,X) · n², i.e. P_eq · n(n-1) · n/(n-1)
theorem start_fires_same_class (X : Fibre) :
    ((X.offDiag).filter fun p => fires p.1 p.2).card = peq X X * X.card ^ 2
theorem start_firing_pairs_card : ((E8.roots ×ˢ E8.roots).filter fires).card = 6272
-- exclusion information and Hall's M for four distinct chronons in one fibre of size n (balanced settings)
theorem hall_M_one_fibre (n : ℕ) (hn : 4 ≤ n) (h2 : Even n) : hallM n = 2 / (n - 2)
```
