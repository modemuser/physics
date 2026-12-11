# run2229: do readings in a crowded plate mix back to equal weight? (10 Dec)

Written only inside `sims/run2229`. Words as in runs 2225,
2227, 2228: chronon (a root of E8 carried by the tick), fibre (the roots a coarse reader cannot tell apart: one class
(sigma, f), CRY-1829), hidden part (which root of the fibre, equivalently the ripples (p3, p5)), the one start (tick 0,
all 240 roots on one pixel, one of each, frame 0 on all four stacks; run 2227), a meeting (two chronons on one pixel at
one tick), a firing ("passing the bit", run 2145, a put-in: exactly two on the pixel, bits <r, theta> opposite and
+-1, both reflected in theta).

## Searched first

`registry.py find` "mixing hidden firing", "crowded plate equal weight"; `seen.py` "mixing firings plate", "ergodic
hidden ripples". Hits read: CRY-2045, CRY-2046 (run 2225), CRY-2047, CRY-2048 (run 2227), CRY-2049 (run 2228: lab
notes, run.py, out.txt), CRY-2050 (run 2226: after contact a small closed plate is superdeterministic; with six
environment chronons the excess setting-pair information decays to a finite-size floor in about 270 ticks), CRY-1828,
CRY-1829, CRY-1811 to CRY-1817 (plate couplings; CRY-1812 the hop plate, exactly periodic with period 60), CRY-1826,
BOT-146, QUA-027. Nothing on file measures the hidden law at meetings with firings switched on in the one start, nor on
a plate of many one-start pixels. CRY-2050 is the nearest: it measures setting-pair information, not the meeting's
hidden law against equal weight, and it starts from equal weight (every hidden root enumerated), not from the one start.

Checked before writing the predictions (scratch probe): theta's class is (sigma, f) = (1, 1); a firing sends a root
with bit b = +-1 from class (sigma, f) to (sigma - b, f - b), so every firing changes the class by one step on both
coordinates; (0, 0) roots with bit -1 (6 of them) go to (1, 1), with bit +1 (6) to (-1, -1); a root enters (0, 0)
only by firing (the tick keeps (0, 0) and keeps A2 and A4 apart). The turn of the four links C4 does NOT commute with
the tick W and does NOT keep the classes: the four renderings W^t C4^i alpha of one chronon sit in four different
classes in general.

## Tested (plan)

Machine A (run 2227/2228's, with firings switched on): a chronon carries four current roots r_i (rendering i, start
C4^i alpha) and four link counts c_i in Z^4; at tick t: meetings are equal c (all four); a firing acts at a pixel
holding exactly two; then c_i += <r_i, theta>, r_i <- W r_i. Two arms for what a firing does to the four renderings,
both put in, both bijections:
- arm L ("each link its own stack"): on link i, if the two rendering-i roots have opposite bits +-1, both are
  reflected in theta; four independent firings per meeting.
- arm O ("a chronon is one root"): the test is on rendering 0; if it fires, rendering 0 is reflected in theta and the
  other three follow as W^t C4^i W^-t r_0 (the relation the free motion keeps).
Machine B (the hop plate of CRY-1812 / run 2225, unchanged: one link a tick, layout (ii), hop, tick, firing).

Readings: at each meeting of exactly two (the readings where the firing acts: Born's readings of run 2225) the class
pair (X, Y) of the current roots (rendering 0) and the hidden pair (x, y). Against equal weight (uniform on X x Y):
the pooled chi-square over all class pairs divided by its degrees of freedom (exactly 1 in expectation for independent
uniform draws, whatever the counts), the event-weighted TV minus its sampling floor, and fires against
P_eq(X, Y) = (n+_X n-_Y + n-_X n+_Y)/(|X||Y|), with a binomial z. By windows of days and by kind of meeting
(same pixel of origin or not; first meeting of the pair or a repeat; co-moving or not).

(1) One E8, the one start, unbounded Z^4, firings on (arms L, O, and none as a check against run 2228), 3,000 ticks.
(2) Plates: (2a) a regular raster of one-start pixels on a 4-torus: by hand it is one E8 on the quotient torus;
    checked by simulation; scan the quotient torus side s. (2b) K one-start pixels at random sites of a 4-torus,
    K scanned, several seeds (disorder put in by the sites; and a variant with each pixel at its own random phase of
    the day). (2c) the hop plate with K one-start pixels at random sites. N = 240 K chronons.
(3) Rate: departures against ticks and against K, and the period of the whole state where it can be found.
(4) The (0, 0) fibre: share of the (0, 0)-occupants of link 0 in A2 against 6/26 over time; chronons that have been
    in both A2 and A4.

## Predicted (written before any computation)

Coordinator: (1) firings alone on one E8 do not mix (bijection on a finite set: periodic), TV stays order one for
co-moving pairs; (2) on a plate the period grows with N, time-averaged TV at meetings falls like 1/sqrt(meetings)
for non-co-moving kinds but not for co-moving ones; (4) firings move chronons only within class changes by +-1, so
they never pass between A2 and A4 unless the class changes; the 6:20 share is fixed by the start's count.

Mine (by hand, before running):
- M1 (75 %): on unbounded Z^4 the one start with firings is NOT a finite system: non-co-moving chronons drift apart
  at their day velocities; firings at exactly-two meetings change day vectors and add a few meetings, but after a few
  days the only meetings left are co-moving clusters that recur. Selection stays order one (chi2/dof far above 1,
  fires off by tens of per cent), the history goes quiet or periodic. No mixing.
- M2 (90 %, by hand): a REGULAR raster of one-start pixels, ticking in unison from one start each, is invariant under
  the raster's translations forever (the step commutes with translations); it is exactly one E8 on the quotient
  torus, repeated. N copies add nothing: no O(1/N) can come from a regular plate. What changes the answer is the
  quotient torus volume (how often the 240 meet again), not N.
- M3 (65 %): on the small quotient tori (s = 2 to 6) meetings recur all the time; firings plus recurrence spread the
  hidden law partly, but a single E8 of 240 chronons on a small torus stays selected: chi2/dof well above 1 at every
  window, fires within +-20 % but not within noise. Period: finite; found within 10^5 ticks only for the smallest s.
- M4 (70 %): with disorder (random pixel sites, K one-starts), cross-pixel meetings see the sites' differences, which
  average the selection away: for cross-origin first meetings chi2/dof falls towards 1 and the fire departure towards
  0 as K grows, like 1/sqrt(K) (a finite sample of site differences), and over time it does not improve much at fixed
  K (the disorder, not the dynamics, does the work). Same-origin and repeat meetings keep their selection. So if
  equal weight returns, it is supplied by the disorder of the start (a put-in), not by mixing: BOT-146 is not supplied.
- M5 (60 %): the hop plate (2c) is the slowest: free motion is bounded (period 60, no drift), so chronons from far
  pixels never meet unless firings unbind them; cross-pixel meetings only between near pixels.
- M6 (4) (70 %): chronons DO pass between A2 and A4 (leave (0, 0) by firing into (+-1, +-1), tick around, fire back
  into the other part); the share in A2 among (0, 0)-occupants does not stay at 6/26 exactly once firings act (the
  multiset of roots is not kept by firings), but wanders around it; with many pixels and disorder it approaches 6/26
  within noise. This contradicts the coordinator's (4) on the first part.
- M7: firings break the one start's exact single-chronon equal weight (the multiset of current roots changes), by a
  few per cent in the fibres that fire.

## Runtime

`run.py` -> `out.txt`, `results.json` (65 s, 149 MB peak); `run_b.py` -> `out_b.txt` (controls: no firing; 12,000
ticks; arm O); `run_c.py` -> `out_c.txt` (equal-weight starts); `analysis.py` -> `analysis.out` (all tables below).
One process at a time. run_b and run_c were written AFTER reading run.py's results (said so in their headers).

## Results

Marks: [exact] integer machine, exact equality or enumeration; [computed] statistics over the exact machine's
histories; [by hand]; [reading]. "Departure" is $(n_{\rm fire} - \sum P_{\rm eq}) / \sum P_{\rm eq}$ over the
readings named, with $P_{\rm eq}(X,Y) = (n^+_X n^-_Y + n^-_X n^+_Y)/(|X||Y|)$ (CRY-1829, snapshot form), z its binomial
z-score; chi2/dof the pooled $\chi^2$ of the hidden pairs $(x,y)$ against uniform on $X\times Y$ over its degrees of
freedom ($=1$ in expectation for independent uniform draws). "Pooled" = every exactly-two meeting, all four links.

**Checks [exact].** Free motion reproduces run 2228: 17,167 later non-co-moving co-located pairs (ticks 1 to 89) and
853 exactly-two meetings. theta's class is (1, 1); a firing moves a root with bit $b=\pm1$ from $(\sigma,f)$ to
$(\sigma-b, f-b)$ (all firable roots); the tick keeps A2 and A4 apart; 4 of the 6 A2 roots and 8 of the 20 A4 roots can
fire. The renderings' relation for arm O, $W^t C_4^i W^{-t}$, checked on all roots and phases.

### (1) One E8, the one start, unbounded $\mathbb Z^4$, with firings

[computed] Firings act (arm L: 1,400 link firings in 3,000 ticks; arm O: 118, none after tick 90), but the machine goes
quiet: non-co-moving chronons drift apart and the meetings left are co-moving clusters that recur every day.
Pooled departure by window $[0,30), [30,90), [90,300), [300,900), [900,3000)$:
arm none $-52, -47, -93, -93, -93\,\%$; arm L $-54, -19, -75, -93, -99\,\%$; arm O $-53, -29, -100, -100, -100\,\%$.
Co-moving chi2/dof grows to 80 (arm L). **No mixing**; one E8 in open space ends in a periodic set of clusters that do
not fire.

### (2a) A regular raster of one-start pixels is one E8 on the quotient torus

[by hand, checked exactly] The step commutes with translations and the raster start is invariant under the raster's
translations, so the state stays invariant: a raster of spacing $s$ is one E8 on $\mathbb Z^4/s\mathbb Z^4$, repeated.
Check: 16 pixels at spacing 4 on the 8-torus give exactly 16 times the events and fires of one E8 on the 4-torus
(62,640 and 6,736). **A regular plate adds nothing with N: no O(1/N) can come from it.**
One E8 on the $s$-torus, arm L (arm O alike), pooled departure in $[900,3000)$, and the period of the whole state:

| s | pooled departure | period (cap 60,000) |
|---|---|---|
| 2 | no exactly-two meeting ever | 60 (free motion) |
| 3 | $-100\,\%$: exactly-two meetings never fire | 90 (= free motion) |
| 4 | $+27.0\,\%$ (z +55), stable from tick 300 | > 60,000 (free motion: 120) |
| 5 | $-2.8\,\%$ (z −4.5) | |
| 6 | $+20.0\,\%$ | |
| 8 | $+25.1\,\%$ | |
| 12 | $+26.9\,\%$ (still moving) | |

So one E8 alone settles, if at all, at an order-ten-per-cent departure set by the torus: it does not reach equal weight.

### (2b) A plate with disorder: K one-start pixels at random sites of a 4-torus (arm L)

[computed] Pooled departure (four links), three seeds (two at K = 32, 48):

| L, K (N = 240 K) | $[0,30)$ | $[30,90)$ | $[90,300)$ | $[300,900)$ | $[900,3000)$ |
|---|---|---|---|---|---|
| 8, 1 (= torus 8) | −59 | −32 | −39 | −5.4 | +25.1 |
| 8, 2 | −56 to −58 | −29 to −38 | −33 to −39 | −2.0 to +1.1 | −0.8, −0.3, +1.8 |
| 8, 4 | −58 to −65 | −22 to −30 | −3.7 to −12 | +0.2 to +1.8 | −0.16, +0.48, −0.11 |
| 8, 8 | −56 to −60 | −9.4 to −19 | −0.6 to +1.0 | −0.5 to +0.3 | +0.03, +0.11, −0.13 |
| 8, 16 | −49 to −58 | −3.3 to −6.2 | +0.15 to +0.36 | −0.19 to −0.01 | +0.01, +0.12, −0.01 |
| 8, 32 | −51, −54 | −2.7, −2.7 | −0.3, +0.7 | −0.3, +0.06 | +0.01, +0.01 |
| 12, 4 | −54 to −56 | −28 to −30 | −49 to −55 | −13 to −19 | −0.3, −0.8, +1.2 |
| 12, 16 | −52 to −54 | −10 to −18 | −7 to −10 | 0.0 to +0.5 | +0.36, −0.06, −0.10 |
| 12, 48 | −51, −53 | −0.05, +0.46 | −0.4, −0.6 | −0.07, +0.10 | +0.07, 0.00 |

(per cent). Long history (K = 16, L = 8, seed 0, 12,000 ticks): $[3000,10000)$ $+0.12\,\%$ (z 1.8),
$[10000,12000)$ $0.00\,\%$ (z 0.03); whole run, rendering 0, 8.4 million readings: $+0.08\,\%$ (z 0.8), hidden-law
chi2/dof 1.058. Each pixel at its own phase of the day (K = 4, 16): the same, $-0.66$ and $+0.03\,\%$ late.

**Firings do the work, not the disorder [computed, control].** The same plates with NO firing (K = 4, 16): pooled
$-61\,\%$ and $-56\,\%$ in $[900,3000)$, chi2/dof 95 and 245, no trend. Arm O (one root a chronon) on K = 16:
$+0.19\,\%$ late, $-0.41\,\%$ (z −2.1) over the run, but chi2/dof 2.1 (it mixes, more slowly, kind by kind worse).

**Rate [computed].** Day 1 is at $\approx -55\,\%$ for every K (the one start's own selection, run 2228). The window
$[30,90)$ falls roughly as $1/K$ at L = 8 ($-30, -27, -13, -5, -2.7\,\%$ for K = 2, 4, 8, 16, 32); the time to come
within 1 % is about $t_{1\%} \approx 1200/K$ ticks ($\approx 40/K$ days) at L = 8, longer on the sparser L = 12 torus at
equal K. Afterwards the pooled departure is within its counting noise, $|\varepsilon| \lesssim 1/\sqrt{n_{\rm readings}}$
($\le 0.1\,\%$ for $n \sim 10^6$ to $10^7$). A reading: the relaxation clock is the rate of cross-pixel meetings
with firings, which grows with the crowd.

**Kinds [computed, with an equal-weight control].** Conditioned on the pair's own history the departures do not
vanish: late, first meetings $+0.6$ to $+8.5\,\%$ (cross-pixel, falling as about $1/K$: $+8.5, +2.5, +1.55, +1.14,
+0.64\,\%$ for K = 2 to 32), repeat meetings $-4$ to $-8\,\%$ at L = 8 and $-14\,\%$ at L = 12, not shrinking with K;
over 12,000 ticks the repeat deficit decays ($-3.9 \to -1.1 \to -0.7\,\%$), the first-meeting excess does not
($+1.1\,\%$). The SAME plate started at equal weight (roots drawn uniformly, run_c) has the same kind departures:
cross-first $+1.5$ to $+2.7\,\%$, cross-repeat $-4.1$ to $-4.9\,\%$ (one-start plate: $+1.15$, $-3.9\,\%$); run
2225's equal-weight hop gas had first $+56\,\%$, repeat $-19\,\%$. So these are properties of the equilibrium
(conditioning on history is not a one-tick snapshot, and run 2225's snapshot theorem does not cover it), not a
memory of the one start. By hand: at the invariant measure, a reading conditioned only on who is on which pixel at one
tick has exactly equal weight (CRY-2045 (1)); the pooled readings are such readings, the first/repeat split is not.
Not foreseen: the equal-weight iid start is WORSE than the one start on a plate (pooled $-42$ to $-48\,\%$ for good):
it puts equal roots on one pixel, which ride together forever with equal bits and never fire; one of each per pixel
excludes them.

### (2c) The hop plate (CRY-1812's plate, run 2225's step) with one-start pixels

[computed] It does not settle in 3,000 ticks: pooled over the run $-5.4, -6.9, -1.4, -1.5\,\%$ (L = 24, K = 1, 4, 16,
64) and $-10.0, -4.8, -2.6\,\%$ (L = 48, K = 4, 16, 64), chi2/dof 1.6 to 6.4; late cross-first $+5$ to $+34\,\%$,
cross-repeat $-20$ to $-43\,\%$, close to its own equal-weight control (cross-first $+21$ to $+33\,\%$, cross-repeat
$-29$ to $-33\,\%$). Its single-chronon marginal at L = 48, K = 64 has chi2/dof 3.5 (not relaxed). The four-link
machine mixes; the one-link-a-tick hop plate mixes slowly if at all on these sizes.

### (3) The single chronon

[computed] Firings break the one start's exact single-chronon equal weight (one of each) and replace it by a fair-draw
one: within-fibre chi2/dof of the current roots 0.76 to 1.35 at tick 3,000 in every firing run of machine A, TV
falling as the sampling floor $\approx 1/\sqrt N$: 0.40, 0.30, 0.19, 0.13, 0.09, 0.065, 0.052 for N = 240 to 11,520.

### (4) The (0, 0) fibre: A2 and A4

[computed] **Firings join what no isometry can.** A chronon leaves (0, 0) only by firing (to $(1,1)$ or $(-1,-1)$),
ticks there, and comes back by firing into either part. Chronons (rendering 0) that have been in both A2 and A4 by
tick 3,000: 8 of 240 (open space), 148 to 202 of 240 (one E8 on tori 4 to 8), 787 of 960 (K = 4), 3,700 of 3,840
(K = 16), 7,119 and 7,196 of 7,680 (K = 32). The A2 share among (0, 0)'s occupants: for one E8 it wanders (0 to 0.5);
on the plate it goes to the counting share $6/26 = 0.2308$ within counting noise: 0.237, 0.233, 0.227 (K = 16),
0.235, 0.237 (K = 32), 0.247 (L = 12, K = 48, 1,263 occupants, $\pm 0.012$). The (0, 0) fibre's total occupancy stays
near $26/240$ of the chronons (875 of 7,680 against 832). Side chat's shape (a reading, not a result): if A2 + A4 is
label reading (A)'s clock of three and ring of five, a firing passes a chronon from the colour clock to the
generation ring and back.

## Predictions: held or failed

- Coordinator (1) "firings alone on one E8 do not mix; periodic; TV order one for co-moving": HELD (open space: quiet
  clusters, $-93$ to $-100\,\%$; one E8 on small tori: periods 60, 90 where firings never act, > 60,000 on the 4-torus,
  departures $+20$ to $+27\,\%$ stable). On the 5-torus one E8 comes within $-2.8\,\%$: not predicted.
- Coordinator (2) "period grows with N; TV at meetings falls like $1/\sqrt{\rm meetings}$ for non-co-moving kinds, not
  co-moving": HELD IN PART. Pooled readings fall to counting noise (that is the $1/\sqrt n$ law), co-moving meetings
  dissolve (late co-moving events are a few hundred, at P_eq within noise). But first and repeat meetings keep
  departures that do not fall with $n$: they are the equilibrium's, present at equal weight too.
- Coordinator (4) "firings never pass between A2 and A4 unless the class changes; 6:20 fixed by the start": FAILED. A
  firing always changes the class; chronons pass (up to 94 %), and the share returns to 6:20 by the crowd's mixing,
  not by the start's count.
- Mine: M1 HELD. M2 HELD (exact check). M3 HELD IN PART (s = 5 near, others $+20\,\%$). M4 FAILED: the disorder alone
  does nothing ($-56\,\%$ without firings); the firings mix, given a crowd of more than one pixel. M5 HELD IN PART (the
  hop plate is the slowest; cross-pixel meetings do occur). M6 HELD (pass; 6/26 on the plate, wanders for one E8). M7
  HELD (and stronger: the marginal becomes a fair draw).

## Slips

- The first launch kept the pairs met in a Python set and reached 448 MB at K = 32; stopped by me before the L = 12
  runs, replaced by a bit array; nothing printed changed (the runs are deterministic).
- The equal-weight iid control (run_c) is contaminated as a pooled control by equal roots on one pixel (frozen pairs);
  only its kind-by-kind numbers are used.
- K = 1 on the 8-torus is the same history for all seeds (one site is translation-equivalent): three identical rows.
- TV against uniform is a weak statistic at these counts (its sampling floor is 0.4 to 0.97); the conclusions rest on
  fires against P_eq and on chi2/dof.
- Machine B's last window "[3000, 3001)" is one tick (its tick counter starts at 1); ignore it.

## Limits

- The firing rule (run 2145, "passing the bit") is put in; so is which renderings it acts on (arm L, each link its
  own stack; arm O mixes more slowly). Machine A's dictionary (run 2227: four link counts as places) is put in.
- Disorder of pixel sites (random sites, or random phases) is put in; a regular raster is one E8 and does not mix.
- "Equal weight" is tested through the firing statistic and chi2/dof over class pairs, not cell by cell for every
  (X, Y); the pooled hidden law keeps chi2/dof 1.06 (12,000 ticks) to 2.1 (L = 12, K = 48, repeated pairs counted
  again).
- 3,000 ticks (12,000 once); tori 8 and 12; N up to 11,520. Not Lean; no hostile read.

## What is put in

The one start per pixel; random sites (disorder); run 2145's firing rule; arm L (or O); run 2227's dictionary; the
reading as rendering 0's class and root at an exactly-two meeting.

## What this does to Z0's put-ins (CRY-2045, CRY-2049)

- Equal weight over the meeting's hidden pairs, for readings pooled over meetings (a one-tick snapshot of who meets):
  **supplied by the machine, computed**, for the four-link machine with firings on a crowd of more than one
  disordered pixel: the plate relaxes from the one start's $-55\,\%$ to $|\varepsilon| < 0.1\,\%$ within
  $\sim 40/K$ days and stays there (12,000 ticks). This is BOT-146 ("the stream at a place forgets in the mean")
  observed in the mean of the readings, not proven; with no firings, or with one E8 alone, or on the hop plate at these
  sizes, it fails. Boltzmann's equal a priori weight is therefore no longer a separate put-in here: the firing rule and
  a crowd with disorder carry it.
- Readings conditioned on the pair's history (first meeting, repeat meeting) carry a stable departure even at
  equilibrium: first $+0.6$ to $+8\,\%$ ($\propto 1/K$), repeat $-1$ to $-14\,\%$ (decaying slowly in time). Neck-out
  (a reading, where and how big): if a Bell or Born experiment's reading were such a conditioned reading (a pair that
  met at its source is a "repeat" meeting), run 2225's bounds give $\Delta S \le 1.17|\varepsilon| \approx 0.01$ to
  0.16 and a one-way signalling of $0.71|\varepsilon|$; Poh et al. 2015 ($S = 2.82759 \pm 0.00051$, from memory) allow
  $|\varepsilon| \lesssim 10^{-3}$, and Sorkin bounds ($10^{-2}$ to $10^{-3}$) similar. So either an experiment's
  reading is a snapshot reading (pooled), or the meeting's joint rule must absorb the history term: open, and the
  sharpest thing this run hands on.
- The joint rule at the meeting (QUA-089): untouched.

## What is new relative to which record

- CRY-2049 (run 2228, no firings, one E8): with firings, one E8 still does not mix (open space or small tori); a
  regular raster is exactly one E8 on the quotient torus [exact]; a disordered crowd of one-start pixels with firings
  relaxes the readings to equal weight (pooled $|\varepsilon| < 0.1\,\%$) in $\sim 40/K$ days [computed]; without
  firings it does not; the single chronon's exact equal weight becomes a fair draw; the (0, 0) fibre's A2 and A4 are
  joined by firings and the 6 : 20 share returns by mixing.
- CRY-2045 (run 2225): its "no dynamics leads to it (a biased start stays at $-60\,\%$ for 3,000 ticks)" was for the
  hop plate with a biased start; here the four-link machine leads to it, the hop plate still only slowly. Its gas's
  first/repeat split ($+56$/$-19\,\%$) is an equilibrium property; here its size on the four-link plate ($+1$/$-4\,\%$).
- CRY-2050 (run 2226): "with more chronons the excess washes to a finite-size floor": the same direction, for the
  meeting's hidden law instead of the setting-pair information.
- BOT-146: observed in the mean of the readings on this machine; not supplied as a theorem.
