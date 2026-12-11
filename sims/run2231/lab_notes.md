# run2231: how the history-conditioned departure scales, what a reading is, and whether the modem sets the scale (10 Dec)

Written only inside
`sims/run2231`. Words as in run 2229: chronon, fibre (class (sigma, f), CRY-1829), hidden part, the one start, a
meeting (exactly two chronons on one pixel at one tick; the reading is rendering 0's pair of roots there), a firing
(run 2145's "passing the bit", a put-in; arm L: each link its own stack), departure
$\varepsilon = (n_{\rm fire} - \sum P_{\rm eq})/\sum P_{\rm eq}$ with
$P_{\rm eq}(X,Y) = (n^+_X n^-_Y + n^-_X n^+_Y)/(|X||Y|)$.

## Searched first

`registry.py find` "repeat meeting departure scaling", "modem coarse grain counts B"; `seen.py` "detector crowd
reading", "history conditioned reading Bell". Read: CRY-2054, CRY-2055 (run 2229: the open question this run attacks),
CRY-2045, CRY-2046 (run 2225: equal weight is the invariant measure for snapshot readings; a weight off by
$\varepsilon$ moves CHSH by at most $1.17\varepsilon$ and B's marginal by at most $0.71\varepsilon$), CRY-2049 (run
2228), CRY-2050 (run 2226: setting-pair information washes to a finite-size floor in about 270 ticks), CRY-2051,
CRY-1281 (Lean: for whole counts $\pi/2 - \theta_k = 2\arcsin\sqrt{k/B}$, a step of about $2/\sqrt B$), CRY-1829,
CRY-1807 (run 2136, another machine: a meeting is forgotten after two ticks, repeats at mean field), BOT-146, BOT-308.
Run 2229's `analysis.out`: at L = 12 the cross-repeat departure is $-14\,\%$ at K = 4, 16 and 48 alike, while
chi2/dof of repeat meetings grows with K (1.03, 1.27, 2.06). Nothing on file models a detector as a crowd, measures the
repeat departure against the lag, the intervening meetings or the intervening firings, or scales it at fixed density.

## Tested (plan)

Machine A of run 2229 unchanged (imported from `sims/run2229/run.py`): K one-start pixels at random sites of the
4-torus of side L, arm L, exact integers. New bookkeeping per chronon: its count of meetings $M$, of link firings $F$
(any link) and of link-0 firings; a ring of its last $H = 256$ meetings (partner, tick, $M$ then, $F$ then); a bitset
of all pairs ever met. For every reading after a burn-in of 900 ticks (T = 3,000): first or repeat; for a repeat the
lag $\Delta t$ since the pair's last meeting, the meetings $m$ of the two in between, the firings $\varphi$ of the two
in between, whether the last meeting fired, $\Delta t \bmod 30$; for a first meeting, $k$ = meetings of each side since
its own last link-0 firing (the "source").

(1) Scaling: K = 2 to 128 at L = 8 (density $\rho = 240K/L^4$ from 0.12 to 7.5); K = 5 to 150 at fixed
    $\rho \approx 0.94$ (L = 6, 8, 10, 12, 14); $\rho$ from 0.1 to 3 at K = 16 and K = 64. Fit $\varepsilon$ against K,
    $\rho$, $\Delta t$, $m$, $\varphi$.
(2) A detector: the crowd is the detector, a reading is the probe chronon's meeting with a fresh crowd chronon
    (never met) $k$ meetings after its source firing; profile $\varepsilon(k)$; also the pair's own re-meeting.
(3) The modem's B made a variable: a reading that counts fires over the first B meetings after the source,
    $\bar\varepsilon(B) = \sum_{k\le B}(f_k - p_k)/\sum_{k\le B} p_k$; fit $B^{-1}$ against $B^{-1/2}$. The day (30)
    and frame (120): structure of $\varepsilon_{\rm rep}$ in $\Delta t$ and $\Delta t \bmod 30$. Rapidity: say whether
    the machine has such a variable at the meeting.
(4) Against data: map K, B, $\rho$ to a lab, apply run 2225's bounds.

## Predicted (written before any computation)

Coordinator's: (1) the repeat departure decays with the intervening meetings, $\varepsilon_{\rm rep} \propto 1/(1+m)$,
so it falls as the density rises; (2) a detector reading is a first meeting with a fresh partner, departure
$\propto 1/K_{\rm det}$, negligible for a macroscopic detector: no conflict; (3) if a modem quantity sets it, $1/\sqrt B$
is likeliest (40 %).

Mine (by hand, before running):
- Q1 (70 %): between two meetings of a pair, if neither fires with anyone else, the pair's joint state is carried by
  the tick alone (a bijection) and their relative path repeats with the day; so the repeat memory is lost only by
  intervening FIRINGS, roughly geometrically, $\varepsilon_{\rm rep}(\varphi) \approx \varepsilon_0 q^{\varphi}$, not as
  $1/(1+m)$ (non-firing meetings should not erase it). Strongest at short lags ($\Delta t < 30$), with structure in
  $\Delta t \bmod 30$.
- Q2 (65 %): at fixed density the repeat departure does NOT go to zero with K: the short-lag repeats are local and
  their share and departure do not depend on the size of the crowd; it goes to a floor (a few per cent). At fixed L,
  growing K raises the density, adds intervening firings, and lowers it.
- Q3 (55 %): the first-meeting excess is the compensation of the repeats (pooled is at equal weight):
  $\varepsilon_{\rm first} n_{\rm first} \approx -\varepsilon_{\rm rep} n_{\rm rep}$. So at fixed density it also
  goes to a floor (order 0.5 to 1 %), not to zero; its $\approx 1/K$ fall in run 2229 is the density, not K.
- Q4 (50 %): a detector reading (fresh partner, $k$ meetings after the source firing) departs at $k = 1$ by about a per
  cent and the departure decays within a few meetings; averaged over B meetings it falls as $1/B$ (a summable tail),
  not $1/\sqrt B$ (15 %); the day of 30 shows in the lag structure but does not set the size.
- Q5 (60 %): against the data there is a conflict at the per-cent level for a reading at $k = 1$, unless the reading
  averages over many meetings; I expect to have to say "conflict if a reading is a single meeting".

## Runtime

`run.py exact` (exact enumeration at the product measure, 79 s, 160 MB peak footprint), `run.py exactfr` (the day law
in exact fractions, seconds), `run.py fixedL | fixedrho | rho | B` (machine A scans, 10 to 57 s each, at most 335 MB),
`analysis.py` -> `analysis.out`. `out.txt` is all of these concatenated; `results_*.json` the numbers. One process at
a time. T = 3,000 ticks, burn-in 900 ticks, readings counted from tick 900 on.

## Results

Marks: [exact] enumeration over all 240 x 240 root pairs at the product (equal-weight) measure, exact fractions where
given; [computed] statistics over the exact integer machine's histories (binomial sigma in brackets; readings of
repeated pairs are correlated, so the true errors are somewhat larger; the seed spread is within them). Departure
$\varepsilon = (\sum f - \sum P_{\rm eq})/\sum P_{\rm eq}$ of link-0 fires at exactly-two meetings.

### (A) The mechanism, exact: the departure is the day's

[exact] A chronon whose link-0 root fired at a meeting (the "source": bit $b \to -b$, $r \to s_\theta r$) and then
meets nobody for $\ell$ ticks carries the root $W^\ell s_\theta r$; nothing in between changes it ($W$ is a
permutation of order 30). Its reading with a fresh partner (root uniform, the equilibrium marginal of run 2229 (3))
departs from equal weight by an amount that depends on $\ell$ only through $\gcd(\ell, 30)$, i.e. only through which of
the day's carriers 2, 3, 5 have completed whole periods:

| $\gcd(\ell,30)$ | 1, 15 | 2 | 3, 5 | 6, 10 | 30 |
|---|---|---|---|---|---|
| source fired | $+\tfrac{86}{1279} = +6.72\,\%$ | $-\tfrac{29}{224} = -12.95\,\%$ | $-\tfrac{109}{1279} = -8.52\,\%$ | $+\tfrac{1}{64} = +1.56\,\%$ | $+\tfrac{33}{32} = +103.1\,\%$ |
| source did not fire | $-\tfrac{86}{10421}$ | $+\tfrac{29}{1726}$ | $+\tfrac{109}{10421}$ | $-\tfrac{7}{3452}$ | $-\tfrac{231}{1726}$ |

exactly periodic in $\ell$ with period 30 (checked to $\ell = 60$), never decaying. Over one day (flight time uniform
mod 30):
$$\bar\varepsilon_{\rm fired} = +\frac{16}{2623} = +0.610\,\%, \qquad \bar\varepsilon_{\rm not\ fired} = -\frac{16}{20777} = -0.077\,\%,$$
and the source unconditioned gives $0$ for every $\ell$ (check: the step keeps the uniform law), so the two
compensate with the source's fire probability $2\cdot 56^2/240^2$. Two values coincide in pairs, 3 with 5 and 1 with
15, 6 with 10: the law sees "how many of the odd carriers 3, 5 are in phase", and the carrier 2. Not foreseen.

[exact] The pair's own re-meeting, free flight (each of the four links an independent uniform pair at the source, fired
link by link, first common return of all four displacements at lag $\ell$): $\varepsilon_{\rm rep}(\ell) = -30.2,
-35.6, -32.1, -35.9, -34.8, +13.1, -11.2, -12.9, -14.8, +21.2\,\%$ for $\ell = 1..10$; returns concentrate at
$\ell \le 10$ ($P = 0.022$ to $0.018$ a lag for 1 to 6, then $0.003$); over all lags 1 to 60 $\varepsilon_{\rm rep} =
-22.2\,\%$ (floats). This is the infinite-dilute value of the repeat departure.

[computed] The crowd reproduces both laws. First meetings binned by the ticks $\ell$ since a side's own last link-0
firing (L = 8, K = 16): $+7.9, -11.5, -7.6, -12.3, -4.3, +2.2, +8.3, -9.7\,\%$ for $\ell = 1..8$, $+112.0 \pm 1.6\,\%$
at $\ell = 30$, $-12.9$ at $\ell = 32$ (exact $+6.7, -12.9, -8.5, -12.9, -8.5, +1.6, +6.7, -12.9$; $+103.1$; $-12.9$);
the crowd's partner is not quite uniform, which shifts values by a few points. Repeats with no intervening firing
($\varphi = 0$) by lag: $-29.2, -36.6, -27.9, -31.6, -32.9, +13.7\,\%$ ($\ell = 1..6$) against the exact $-30.2,
-35.6, -32.1, -35.9, -34.8, +13.1$.

So the history-conditioned departure of run 2229 is not a finite-size effect: it is the exact, undamped memory that the
tick carries of the last firing, read at the phase of the day.

### (1) Scaling [computed]

Repeat meetings at lags 1 to 5: $-31$ to $-35\,\%$ in EVERY run (K = 2 to 150, $\rho$ = 0.1 to 7.5), the free-flight
value. The pooled repeat and first departures are mixtures of lags:

| series | first | repeat | short-lag share of repeats |
|---|---|---|---|
| L = 8, K = 2, 4, 8, 16, 32, 64, 128 | $+5.4, +2.8, +1.4, +1.2, +0.66, +0.20, +0.61\,\%$ | $-7.2, -5.5, -4.2, -4.0, -5.0, -5.3, -8.6\,\%$ | 0.25 to 0.08 |
| $\rho = 0.94$: (L, K) = (6, 5), (8, 16), (10, 39), (12, 81), (14, 150) | $+1.34, +1.20, +1.07, +0.98, +0.96\,\%$ | $-1.6, -4.0, -8.9, -13.2, -16.7\,\%$ | 0.08, 0.17, 0.30, 0.43, 0.53 |
| K = 16, $\rho$ = 2.96, 1.6, 0.94, 0.38, 0.19, 0.10 | $+0.58, +0.66, +1.2, +2.2, +3.4, +3.3\,\%$ | $-1.0, -3.2, -4.0, -9.2, -13.7, -16.9\,\%$ | 0.07 to 0.57 |

Fits (weighted): at fixed $\rho$, $\varepsilon_{\rm first} = c + d/K$ with $c = +0.96 \pm 0.06\,\%$, $d$ consistent with
0 ($+2.5 \pm 1.8\,\%$), $\chi^2/{\rm dof} = 0.14$; power $b = -0.09 \pm 0.06$: **a floor, no $1/K$.** The repeat
departure at fixed $\rho$ GROWS with K, $|\varepsilon_{\rm rep}| \propto K^{+0.52 \pm 0.02}$ (a mixture, not a law):
long-lag repeats (torus recurrences, $\varepsilon \approx +1$ to $+3\,\%$) thin out as the torus grows and the local
short-lag repeats ($-32\,\%$) take over; the infinite-volume limit is the free-flight value, about $-22\,\%$ (exact
dilute, reading of the extrapolation). At fixed L = 8 the repeat departure is flat in K ($b = -0.04 \pm 0.06$; floor
$c = -4.2 \pm 0.3\,\%$) and the first-meeting excess falls ($b = -0.68 \pm 0.09$; $c + d/K$ with $c = +0.33 \pm 0.13\,\%$)
because the repeat share falls (0.37 to 0.006) and the density rises. Against density at K = 16: first $\propto
\rho^{-0.50 \pm 0.11}$, repeat $\propto \rho^{-0.54 \pm 0.06}$ (mixtures again). By intervening meetings $m$ (L = 8,
K = 16): $-31.6, -28.9, -24.7, -17.0, -11.0\,\%$ for $m = 0..4$, then within noise; by intervening firings $\varphi$:
$-27.4, -18.5, -10.7, -0.2\,\%$ for $\varphi = 0..3$. The memory is erased by firings, and $m$, $\varphi$ and lag are
correlated; at $\varphi = 0$ the lag law is the exact free flight.

**Answer to (1):** the repeat departure does not go to zero; it goes to the free-flight floor (about $-22\,\%$ pooled,
$-32\,\%$ at lags 1 to 5) as the crowd grows at fixed density. The first-meeting excess goes to a floor
($+0.96\,\%$ at $\rho \approx 0.94$, falling with density as about $\rho^{-1/2}$). Pooled readings stay at equal
weight ($|\varepsilon| \le 0.2\,\%$, $-0.12 \pm 0.07\,\%$ at K = 150).

### (2) What a reading is: a detector as a crowd [exact + computed]

A detector modelled as the crowd itself: the probe chronon's reading is its first meeting with a fresh crowd chronon.
In the crowd (L = 8, K = 16) the first meeting after a link-0 firing ($k = 0$) departs by $-2.6 \pm 0.5\,\%$, $k = 1$
by $-5.4\,\%$, then $+1.5$ to $+5.7\,\%$ for $k = 3..17$ (the lags in a crowd are short, $\ell \sim$ 1 to 5 ticks,
where the day law is mostly negative). For a chronon that flies to the detector meeting nobody (light, "one chronon
that meets nothing"), the first detector meeting departs by the day law at its flight time $\ell$: one of
$+86/1279, -29/224, -109/1279, +1/64, +33/32$, with day mean $+16/2623 = +0.61\,\%$ if the source fired. **The detector's
size does not enter**: the departure is carried by the probe from its source and read at the detector's first meeting,
whatever $K_{\rm det}$. A detector reading is indeed a first meeting with a fresh partner, but it is NOT at equal
weight: the coordinator's $\propto 1/K_{\rm det}$ fails.

### (3) Is the scale a modem quantity? [exact + computed]

- B made a variable: a reading counting fires over the B meetings after the source,
  $\bar\varepsilon_B = \sum_{j \le B}(f_j - p_j)/\sum_{j\le B} p_j$. L = 8, K = 16: $-2.9, -4.0, -2.8, -1.6, -0.49,
  +0.01, +0.20\,\%$ for B = 1, 2, 4, 8, 16, 32, 64 (sigma 0.5); L = 8, K = 64: $-3.2, -2.2, -1.0, -0.39, -0.06, +0.22,
  +0.38$; L = 12, K = 16: $+1.0, +0.5, +0.03, +0.6, +0.6, +0.8, +0.6$ (sigma 0.75). It changes sign and levels off at the
  unconditioned level (+0.2 to +0.6 %, within 1 to 2.4 sigma of 0): **neither $1/B$ nor $1/\sqrt B$**. Counting more
  meetings does not average the memory; the chronon's next firing replaces it (about one link-0 firing in 9 meetings).
  In free flight B does not enter at all.
- The day of 30: **yes.** The departure is an exact function of $\ell \bmod 30$, and through $\gcd(\ell, 30)$ only of the
  phases of the carriers 2, 3, 5 (3 and 5 interchangeable). Period exactly 30, not 120: link 0 alone carries it (arm L,
  each link its own stack), so the frame of 120 = 4 x 30 does not show in a single reading.
- E12's four links: enter only the repeat law (a pair meets again when all four displacements agree); the detector
  reading involves the reading's own link alone.
- Rapidity $e^{-2\varphi}$: the machine has no continuous variable at a meeting that could play it; not tested, no
  form fits (the law is a finite table of five values).
- K, $\rho$: no; they set only the mix of lags.

**Answer to (3):** the one quantity is the day: $\varepsilon = \varepsilon(\gcd(\ell, 30))$, sizes from E8's fibres
($86/1279$, $29/224$, $109/1279$, $1/64$, $33/32$), day mean $16/2623$. That is a modem quantity in the sense of
the working rules's modulation (thirty a day on three carriers of period 2, 3, 5), but it is NOT the coarse-graining count B
of CRY-1281 and not a $1/\sqrt B$ law.

### (4) Against the data [reading of bounds; experimental numbers from memory]

A Bell pair: the source is a meeting that fires ("passing the bit"); each chronon then flies meeting nobody; its reading
is its first meeting at a detector (a fresh partner). A lab does not control the flight time to within 30 ticks (it
does not control it to within one tick: whatever a tick is in seconds, no time on file fixes it; I do not invent one),
so each wing's reading averages the day: $\varepsilon = +16/2623 \approx 6.1\times10^{-3}$. K and B of a lab do not
enter (neither the detector's size nor the counting window matters). Run 2225's bounds:
$$|\Delta S| \le 1.17\,\varepsilon \approx 7.1\times10^{-3}, \qquad \text{one-way signalling} \le 0.71\,\varepsilon \approx 4.3\times10^{-3}.$$
Poh et al. 2015, $S = 2.82759 \pm 0.00051$ (from memory) against $2\sqrt2 = 2.82843$, allow $|\Delta S| \lesssim 1.5\times
10^{-3}$ (3 sigma); no-signalling tests about $10^{-3}$; Sorkin bounds $10^{-2}$ to $10^{-3}$ (from memory).
**Plainly: if the departure reaches the correlation (the bounds' worst case), it conflicts with Poh et al. by a factor
of about 5 and with no-signalling tests by about 4; with Sorkin it is at the edge.** If it is a rate factor the same
for every setting (the departure here is computed against equal weight with no setting at all: it is a change of the
rate of fires), it cancels in the normalised S and in Sorkin's ratio, and there is no conflict. Which of the two holds
is decided by the meeting's joint rule (QUA-089) and how a setting turns a root, which this run does not model.
A timed source would see more: the reading rate modulated with flight time at the day's period, with steps at the
carriers 2, 3, 5 ($+103\,\%$ at whole days) — a prediction whose observability rests on a tick's size in seconds,
which is not fixed.

## Predictions: held or failed

- Coordinator (1) $\varepsilon_{\rm rep} \propto 1/(1+m)$, falling with density: FAILED. At $m = 1, 2, 4$ the
  departure is $-29, -25, -11\,\%$ against $-16, -11, -6$ predicted from $m = 0$; it is set by the lag (free-flight
  law) and erased by firings; at fixed density it grows with K to a floor.
- Coordinator (2) detector reading $\propto 1/K_{\rm det}$, no conflict: FAILED. Independent of the detector's size;
  day mean $+0.61\,\%$; a conflict is possible (see (4)).
- Coordinator (3) $1/\sqrt B$ (40 %): FAILED. No B law; the day of 30.
- Q1 (erased by firings, not meetings; structure in lag mod 30): HELD in substance (by $\varphi$: $-27, -19, -11,
  0\,\%$; at $\varphi = 0$ the exact lag law); "roughly geometric" only roughly.
- Q2 (repeat to a floor, not zero, at fixed density): HELD, stronger: it grows with K toward about $-22\,\%$.
- Q3 (first to a floor, its $1/K$ is the density): HELD ($+0.96 \pm 0.06\,\%$; $\rho^{-0.5}$).
- Q4 (detector reading about a per cent at $k = 0$, decaying within a few meetings, $1/B$; the day does not set the
  size): HELD for the size ($-2.6\,\%$ in the crowd, $+0.61\,\%$ day mean in flight), FAILED for $1/B$ (no law, sign
  change) and FAILED for the day: the day sets it exactly.
- Q5 (conflict at the per-cent level for a single-meeting reading): HELD IN PART: a factor of about 5 above Poh et al.,
  but only in the bounds' worst case.

## Slips

- The first launch of `run.py exact` built the three-link AND distribution in one outer product and reached a 10 GB
  peak footprint (172 s) before finishing; I had promised 600 MB. Rewritten in chunks (160 MB), re-run, same numbers.
  It did not crash and did not touch run 2230's process, but it broke the memory rule for about three minutes.
- The B-reading code was first pasted into the wrong function (`exact_repeat`) by a text replacement; the B part ran
  without it; moved into `run()` and re-run (18 s). The other scans did not use it.
- The binomial sigmas ignore correlations between readings of the same pair; seed pairs agree within them.
- `first_l` at $\ell > 60$ in the crowd: $-0.70 \pm 0.63\,\%$ against the free-flight day mean $+0.61\,\%$ (2 sigma): in a
  crowd a chronon that has not fired for 60 ticks has had many non-firing meetings, each a condition; not the free
  flight.

## Limits

- Machine A only (arm L, run 2145's firing rule, run 2227's dictionary, random one-start sites); the hop plate not
  re-run. The exact laws assume the product measure: four renderings independent and uniform, partner uniform (the
  crowd agrees to a few points).
- The reading is link 0's fire at an exactly-two meeting against $P_{\rm eq}$; no settings, no joint rule: the CHSH
  numbers are run 2225's upper bounds, not a computed S.
- Tori up to 14 (n = 36,000), 3,000 ticks. Not Lean (the day law is an exact enumeration, small enough for
  `decide`-style Lean over the 240 roots: a candidate).

## What is put in

Run 2145's firing rule; arm L; run 2227's dictionary; random sites; the reading as link 0's fire at an exactly-two
meeting; for (2) and (4): that a lab source is a firing meeting, that the flying chronon meets nobody, that a detector
reading is the first meeting at the detector, that the flight time is uniform mod 30.

## What is new relative to which record

- CRY-2055 (run 2229): its history-conditioned departures are explained exactly: the tick carries the last firing's
  memory undamped, and the departure is a function of $\gcd(\ell, 30)$ (five exact values, day mean $16/2623$); the
  repeat departure at lags 1 to 5 is the exact free-flight law ($-30$ to $-36\,\%$) in every crowd; its "first
  meetings $\approx 1/K$" was density and repeat share (at fixed density a floor $+0.96\,\%$); its "repeat not shrinking
  with K" is confirmed and sharpened (it grows at fixed density to about $-22\,\%$).
- CRY-2046 (run 2225): its bounds applied to a modelled detector reading: $|\Delta S| \le 7.1\times10^{-3}$.
- CRY-1281: its B made a variable of a reading: no $1/\sqrt B$, no $1/B$.
- CRY-2050 (run 2226): its finite-size floor of setting-pair information has a counterpart here that is not finite-size:
  the day law does not wash out with size.
- BOT-146 / BOT-308: the stream forgets in the mean (pooled readings), but a single chronon's stream does not forget its
  last firing; what forgets it is the next firing.
