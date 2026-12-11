# run2233: does something the framework already prescribes, and run 2231 left out, take the day's departure away? (10 Dec)

We want "gravity and the quantum from E9, the modem between them" earned by experiment: The obstacle is run 2231 (CRY-2056, CRY-2057): a chronon whose
link-0 root fired at a meeting and then meets nobody carries $W^\ell s_\theta r$; its reading with a fresh partner at
equal weight departs from $P_{\rm eq}$ by an exact function of $\gcd(\ell, 30)$, day mean $+16/2623$ (fired),
$-16/20777$ (not fired), $0$ unconditioned. This run asks, candidate by candidate, whether something the framework
prescribes and 2231 fixed by hand makes the departure vanish exactly. Only `sims/run2233/` is written.

Words as in runs 2229 and 2231: chronon; a meeting (exactly two chronons on one pixel at one tick); a firing (run 2145's
"passing the bit": on link $i$, opposite bits $\pm1$ of the two rendering-$i$ roots, both reflected by $s_\theta$; arm L,
each link its own stack); the reading = the fire indicator on a link at a meeting; departure
$$\varepsilon = \frac{\sum f - \sum P_{\rm eq}}{\sum P_{\rm eq}},\qquad P_{\rm eq}(X,Y) = \frac{n^+_X n^-_Y + n^-_X n^+_Y}{|X|\,|Y|}$$
on the classes $X = (\sigma, f)$ (CRY-1829).

## Searched first

`registry.py find frame reading`, `find four links day sum` (1,738 hits on the first; none reads a departure over a
frame or over four links), `seen.py departure day channel`, `seen.py event of two weights fired`. Read in full:
`sims/run2231/lab_notes.md` and `run.py`; CRY-2054, 2055, 2056, 2057; CRY-1611, 1612, 1613, 1520 (frames: the turn of
four $C_4 = s_0 s_8 s_7$, `src/python/physics/tick.py: turn_of_four`, four renderings $C_4^i\alpha$; "light is one rendering on one
link ... its content is that a body needs four"); CRY-2041 (the event of two: outputs $s, d = (a \pm b)/\sqrt2$, weights
$|s|^2, |d|^2$); CRY-2045, 2049 (equal weight is the invariant measure; the one start is one copy of it); QUA-089,
QUA-096; run 2145's lab notes (the firing keeps the sum of the two roots: CRY-1824, CRY-1831). Nothing on file reads
2231's departure over the four links, over a frame, with a non-fresh partner, with the source's two outcomes weighted,
or with another reader root. New here: all of that.

Structural facts checked first (exact, `run.py`): $C_4$ does not commute with $W$; $\sigma(Wr) = -\sigma(r)$, $f(Wr)
= f(r)$; $-1$ commutes with $W$, $s_\theta$ and negates the bit; the group $\langle W, C_4\rangle$ is transitive on all
240 roots (so a reading that averaged a law over the whole group would be at equal weight; a frame is not that group).

## Tested

Two models of a chronon's four renderings at the source:
- **product** (2231's exact model; the crowd at equilibrium): the four rendering roots independent and uniform;
- **one start** (fresh from a pixel, CRY-2049): renderings $W^{t_0} C_4^i \alpha$, $\alpha$ uniform; the source at
  tick phase $t_0$; correlated across links through $W^{t_0} C_4^i W^{-t_0}$.

(A) Frame: (A1) source fired on link 0, reading pooled over the four links, product; (A2) the same with the condition
"fired on any link"; (A3) one start, fired on link 0, reading on link 0 and pooled over four links, for each $t_0$ and
averaged over $t_0$; (A4) the link turning with the tick (link $t \bmod 4$, run 2225's layout (ii)) for source and
reading, one start, period 60; (A5) the reading's root transported round the frame, $W^\ell C_4^i s_\theta r$ and
$C_4^i W^\ell s_\theta r$, averaged over $i$ (and over a 120-tick frame).
(B) The source's two outcomes (fire, no fire) weighted by their probabilities; fired $b = +1$ and $b = -1$ apart.
(C) Partner not fresh: both sides fired, lags $\ell_1, \ell_2$; the $30\times30$ table; averaged over the day on both
sides; with $\ell_2$ from run 2231's crowd lag distribution (L = 8, K = 16, `first_l`); partner fired against not fired.
(D) Fixed by hand in 2231: (D1) link 0 as the firing link; (D2) $\theta$ as the reader's root (reading with $\beta$, all
240, averaged; the $W$-orbit of $\theta$); (D3) the reading's phase relative to the day; (D4) equal weight of the
source's partner (partner itself fired $\ell_2$ ago).

## Predicted (written before any computation)

The coordinator's: (A) 40 % the frame-wide reading cancels exactly; (B) 30 % a source making a pair in both channels
gives exactly zero; (C) 25 % it cancels; at least one candidate kills it exactly: 60 %.

Mine:
- (A1) smaller by about a factor 4 (links 1 to 3 unconditioned add to $\sum P_{\rm eq}$ and nothing to $\sum f - \sum
  P_{\rm eq}$), not zero: 95 %. (A2) smaller, not zero: 90 %. (A3) one start pooled: not exactly zero for every $\ell$:
  75 %; zero on the day-and-phase average: 20 %. (A4) not zero: 80 %. (A5) not zero: 75 %.
- (B) the probability-weighted mixture is exactly 0 for every $\ell$ (it IS 2231's unconditioned check): 99 %; fired
  $b = +1$ and $b = -1$ give the same law (the $-1$ symmetry): 85 %; so a pair made in either outcome lands at equal
  weight on each wing, a pair made only by a firing does not.
- (C) both sides fired, day-averaged: not zero, 80 %; partner averaged over all its histories in a stationary crowd:
  unchanged (the departure is linear in the partner's law and the stationary law is uniform): 90 %.
- (D1) product: unchanged (every link is the same machine): 99 %. (D2) reader root averaged over all 240: not exactly
  zero: 60 %. (D3) no dependence on the source's tick phase in the product model: 95 %. (D4) smaller or unchanged, not
  zero: 80 %.
- At least one candidate other than the trivial unconditioned mixture kills it exactly for every $\ell$: 20 %.

## Runtime

`run.py` > `out.txt`, 3.6 s, 75 MB peak footprint (third pass; see slips); `results.json` the numbers.

## Results

Marks: [exact] = enumeration over all roots (and all $(\alpha,\alpha')$ for the one start, all source phases $t_0$)
in integer weights, departures as exact fractions; [computed] = a float iteration; [crowd] = weights taken from run
2231's crowd counts (L = 8, K = 16, `first_l`), then exact. "Day mean" = numerators and denominators summed over
$\ell = 1..30$ (flight time uniform mod 30), as in 2231. Fired-source day mean of 2231 for comparison:
$\bar\varepsilon = 16/2623 = +0.610\,\%$.

### 0. Run 2231 reproduced [exact]
Product model, link 0, fresh partner: $+\tfrac{86}{1279}, -\tfrac{29}{224}, -\tfrac{109}{1279}, +\tfrac1{64},
+\tfrac{33}{32}$ for $\gcd(\ell,30) = 1, 2, 3, 6, 30$; day means $+16/2623$ (fired), $-16/20777$ (not fired), $0$
(any). Fired with $b = +1$ and with $b = -1$: the same law at every $\ell$ (the $-1$ symmetry).

### (A) The frame: smaller, never zero [exact]

| variant | day mean | per $\ell$ |
|---|---|---|
| A1 product, fired on link 0, read pooled over four links | $16/10267 = +0.156\,\%$ | $\gcd$ 1, 2, 3, 6, 30: $+\tfrac{86}{5101}, -\tfrac{29}{861}, -\tfrac{109}{5101}, +\tfrac1{246}, +\tfrac{11}{41}$ |
| A2 product, "fired on any link", pooled (each link the same) | $+0.130\,\%$ (fraction in `out.txt`) | $+1.41, -2.82, -1.78, +0.34, +22.4\,\%$ |
| A2' fired on link $i$, read on link $i$ | $16/2623$ | unchanged |
| A3 one start, fired on link 0, read on link 0 | $16/2623$ | unchanged, independent of $t_0$ |
| A3 one start, fired on link 0, pooled over four links | $17984/8703911 = +0.207\,\%$ | links 1, 2, 3 alone $+0.061, +0.088, +0.061\,\%$; 0 of 900 cells $(t_0,\ell)$ zero |
| A3 one start, fired on any link, pooled | $6308/5483293 = +0.115\,\%$ | every link the same |
| A4 link turning with the tick ($t \bmod 4$), one start, $t_0, \ell \le 60$ | $8992/4381225 = +0.205\,\%$ | own link ($4 \mid \ell$) $1/168$; other links $+0.070\,\%$; product model $4/2583$ |
| A5 reading root $W^\ell C_4^i s_\theta r$ over a frame of 120 | $1/870 = +0.115\,\%$ | |
| A5 reading root $C_4^i W^\ell s_\theta r$ over a frame of 120 | $319/38876 = +0.821\,\%$ | |

Pooling the four links dilutes the departure (by about 4 in the product model, where links 1 to 3 carry no condition;
by about 3 at the one start, where the turn of four carries a small positive share to links 1 to 3); the day mean
never changes sign and no single cell is zero. One transport, $C_4^i W^\ell s_\theta r$, makes it LARGER ($+0.82\,\%$). A law averaged over the whole group $\langle W, C_4\rangle$ is uniform
([computed]: $\max|240p - 1| = 10^{-14}$ after 400 lazy rounds; the group is transitive on the 240 roots [exact]), so
a reading that averaged over that group would sit at equal weight; a frame is 120 elements of that group, not the group,
and does not.

### (B) The source's two outcomes [exact]

$P(\text{fire}) = 49/450$ at a uniform meeting. At every $\ell$ the numerators cancel exactly:
$$\Big(\sum f - \sum P_{\rm eq}\Big)_{\rm fired} + \Big(\sum f - \sum P_{\rm eq}\Big)_{\rm not\ fired} = 0
\quad(\ell = 1, \dots, 30),$$
e.g. $\pm 1{,}682{,}903{,}040$ at $\ell = 1$. So a source that makes a pair at every meeting, in either outcome, gives
each wing exactly equal weight at every $\ell$, not only on the day's average. New and stronger: the COINCIDENCE of the
two wings' readings (each with a fresh partner, lags $\ell_A, \ell_B$) is also exactly at equal weight in all 900
cells. The reason is one line: the firing is an involution on pair states, so a uniform pair stays a uniform pair, and
with no condition the two wings leave the source **independent and uniform**: they carry no correlation of any kind.
Conditioned on the firing, the coincidence departs ($+84192/6880129 = +1.22\,\%$ day by day; $+3.13$ at
$\ell_A = \ell_B = 30$), and the not-fired branch compensates ($-84192/52743071$). The correlation a Bell test needs and
the departure come in together with the firing; weighting both outcomes removes both.

### (C) The partner not fresh [exact; crowd]

Both sides fired, free flight, lags $\ell_1, \ell_2$: $\varepsilon(\ell,\ell) = +\tfrac{227384}{1635841},
-\tfrac{12151}{50176}, -\tfrac{266941}{1635841}, +\tfrac{129}{4096}, +\tfrac{3201}{1024}$ ($\gcd$ 1, 2, 3, 6, 30);
616 of 900 cells negative, none zero; day by day $84192/6880129 = +1.22\,\%$, twice the single value (the numerator is
bilinear). Reader fired, partner not fired: $+0.53\,\%$. With run 2231's crowd lags (geometric-like, $\ell = 1..60$)
[crowd]: reader on the day, partner at crowd lags $-0.60\,\%$; both at crowd lags $-2.38\,\%$; reader at crowd lags,
fresh partner $-1.20\,\%$ (the crowd's short lags sit where the day law is negative). A partner averaged over all its
histories in a stationary crowd has the uniform law (CRY-2045, CRY-2054) and the departure is linear in the partner's
law, so it returns exactly the fresh value $16/2623$. No cancellation; the sign depends on the lag mix.

### (D) What 2231 fixed by hand [exact]

- D1, the firing link: fired on link $i$, read on link $i$, over $t_0$ and the day: $16/2623$ for $i = 0, 1, 2, 3$ (one
  start too). Unchanged.
- D2, $\theta$ as the reader's root (the source still fires on $\theta$): per reader root $\beta$, day means from
  $-1.42\,\%$ to $+1.60\,\%$. Over the $W$-orbit of $\theta$ (the reader's phase on the day): $16/2623$ at EVERY $\ell$
  (unchanged; it is the day mean). Over all 240 reader roots: exactly 0, for every law and every $\ell$; trivially so,
  since every root has exactly 112 roots at product $\pm1$, so a reader drawn uniformly from all roots sees no history at
  all (it would erase every reading, not just this one). Exactly 0 also for the two reader roots with $W\beta = -\beta$
  (class $(\mp2, 0)$): their bit is a function of the visible class, so they have no hidden part to depart.
- D3, the reading's phase: no dependence on the source's tick phase $t_0$ in either model (exact, every $\ell$); the
  only phase is $\ell$, and averaging it is the day mean. Unchanged.
- D4, the source's partner not at equal weight (itself fired $\ell_2$ earlier, averaged over the day; or at crowd
  lags): day mean exactly $16/2623$. Unchanged.

## Predictions: held or failed

- Coordinator (A) 40 % exact cancellation over the frame: FAILED (diluted by 3 to 5 in seven variants, enlarged in one,
  never zero in any cell).
- Coordinator (B) 30 % zero with a pair made in both channels: HELD exactly, every $\ell$, coincidences too; but the
  zero comes with independent wings (no correlation), which neither of us foresaw.
- Coordinator (C) 25 % cancels: FAILED (doubles on the day; sign set by the lag mix; a stationary partner changes
  nothing).
- Coordinator: at least one candidate kills it exactly, 60 %: HELD only through (B), at the price above.
- Mine: A1 to A5 smaller not zero: HELD. B mixture zero and $b = \pm1$ equal: HELD. C: HELD. D1, D3: HELD. D2 "averaged
  over 240 not exactly zero" (60 %): FAILED; it is exactly zero, trivially. D4 "smaller or unchanged": HELD (unchanged
  exactly). "Some candidate other than the trivial mixture kills it exactly" (20 %): none that the framework prescribes.

## Prescribed or put in

- Four links a place and the turn of four (adopted 25 Nov; CRY-1611, CRY-1613): prescribed. That a detector's
  reading pools the four links of the probe ("a body needs four", CRY-1520) is a reading, not prescribed for a single
  meeting; which links the source's condition is on (link 0, any) is a choice. Either way: diluted, not zero.
- The event of two makes both outputs at every meeting (P3, CRY-2041): prescribed. That a pair is made only when the bit
  passes is 2231's put-in (with run 2145's firing rule, itself a put-in). Dropping it gives exactly zero, and
  uncorrelated wings.
- The partner's own history: prescribed by the machine; averaged, it changes nothing.
- $\theta$ as the reader's root: prescribed ($s_0 = s_\theta$ is the affine node; the bit is $\langle r, \theta\rangle$,
  CRY-1829, run 2145). A reader averaged over roots or over $\langle W, C_4\rangle$ would be a new put-in that erases all
  history. Link 0, the phase, the source partner's weight: no effect.

## Slips

- Second pass: keeping all 240 readers' $240\times240$ tables as Python-int object arrays reached a 1.34 GB peak
  footprint for about four minutes, against the 300 MB rule. Rewritten with int64 tables (entries at most
  $D = 152100$) and Python-int outer sums; third pass 75 MB, 3.6 s, every number identical (diff of `out.txt` empty
  except for section E, now per cell). The first pass also had a dilution slip in A1 (links 1 to 3 given the total weight
  57,600 instead of the fired law's 6,272); fixed before any number was read.

## Limits

- Exact laws under the product model (equilibrium crowd) and the one start (fresh pixels); free flight between source
  and reading; the reading is 2231's: one link's fire at a meeting against $P_{\rm eq}$ on $(\sigma, f)$, with no
  setting and no joint rule (QUA-089). The coincidence in (B) is the fire-rate statistic only; the end-to-end Bell S is
  run 2232's question and is not computed here.
- The crowd's lag weights are 2231's counted histogram, used as weights on free-flight laws (the crowd's non-firing
  meetings between are not modelled).
- Not Lean; no hostile read. All exact numbers are small enough for decide-style Lean.

## What is new relative to CRY-2056 (and CRY-2057)

- CRY-2056 said "the period is 30, not 120, because link 0 alone carries a reading". Read over the four links or a frame
  of 120 (eight variants), the departure is diluted by 3 to 5 (enlarged to $+0.82\,\%$ in one) and never zero; the turn of four does not cancel the day's
  carriers.
- CRY-2056's unconditioned zero holds per wing at every $\ell$ AND for the coincidence of both wings in every
  $(\ell_A, \ell_B)$; with no condition the wings are independent and uniform. So the choice is sharp: an unheralded
  source gives equal weight exactly and no source correlation; a firing source gives correlation and the day's
  departure. For CRY-2057: if a Bell source does not mark its outcome, each wing's marginal is exactly at equal weight,
  so run 2225's one-way signalling bound ($0.71\,\varepsilon$) is met with $\varepsilon = 0$; whether S survives is
  then a question about where the correlation comes from (run 2232).
- A non-fresh partner, another firing link, the source's phase, a non-uniform source partner: no prescribed choice
  removes the departure; a partner fired too doubles it; crowd lags flip its sign ($-1.2$ to $-2.4\,\%$).
