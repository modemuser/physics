# Run 1781: the steady count on the stack, carried by the tick: amounts on the Higgs-shaped roots that the day itself makes unequal

Exploration (the working rules, "Exploring"). Everything here is a lead or a question, never a result.
Measured mixing numbers are typed FROM MEMORY and used as a GUIDE only. Fields are sums of counts (memory note
`fields-are-sums-of-counts`): the "value" of the Higgs on a side is the steady count that builds up on that side's root
when matter is the source and the count is carried by the tick. This is the "single next computation" of run 1780's verdict.

## Searched first

- `registry.py find steady count stack frames`, `find Higgs side amount day shift`, `find steady counts carried by the
  tick on the stack`, `find Fourier frame momentum kappa family phase` (all 0 records at half the words);
  `seen.py steady count stack`, `seen.py frames a day Higgs mixing`, `seen.py balance stack Fourier`.
- Found and read: run 1780 (lab notes, `base.py`, `steady.py`, `numlib.py`, `familyB.py`, `reverse.py`, `familyB_1.json`),
  run 1779 (lab notes, `common.py`), run 1778 (lab notes); records CRY-842, 841, 839, 837, 830, 831, 835, 252, 127, 055,
  826, 829, 263, 269, 664, 731, 677; `notes/frame-dossier.md` sections 2 and 3; the header of
  `Physics/Stack/TurnHoldsOneHop.lean`. Also on the old map: CRY-121, CRY-208 (`Mixed/Bridge/NoStillCount.lean`: no still count on
  the stack's roots makes a field with a source, read off the moved frames) -- a different question (a field in space),
  noted, not used.
- Known and used, not re-derived:
  - one tick: $(\alpha,n)\mapsto(W\alpha,\,n+\langle\alpha,\varphi\rangle)$ (Lean CRY-252); thirty ticks: $(\alpha,n)\mapsto(\alpha,n+f(\alpha))$,
    $f=\langle\alpha,b\rangle$ (Lean CRY-053/252), ring lengths $30/\gcd(30,f)$ (Lean CRY-835).
  - CRY-263: two things add to a thing exactly when they meet, at the sum of their frames.
  - run 1780 `steady.py`: $c(a)=\frac1{56}\sum_{b\sim a}c(b)+s(a)-\bar s$ on the graph of roots that pair to $-1$ (56 each),
    mean nought; sector source on copies 1-3: $-1241/10800$ on the join root, $+359/10800$ on its opposite, on all three sides.
  - run 1779/1780: up sides (12),(13),(23) on $r^+_{12},r^+_{13},r^+_{23}$ with $F_u=(1,0,-1)$; down sides on
    $r^-_{34},r^-_{24},r^-_{14}$ with $F_d=(3,2,1)$ (hub order); P carries side to side.
  - CRY-677: the family phase is a third of the walker's frame momentum, $\delta=\kappa/3$; $\kappa=3\alpha\omega=2/3$ per frame
    (adopted there), which gives the lepton masses (Koide with $\delta=2/9$).
  - run 1780's machinery for tables from side amounts (hop and whole weightings), mixing, PMNS, its five exact inverse
    solutions (quark fits, real amounts, hop) and its chance level for the pattern test (cos > 0.9: 0.019 in 4 dimensions).
- Not found anywhere: a balance on the stack with the day's shift inside it; a count with frame momentum on E8's roots.

## What is tested: the balances, written down before computing

Counts $c(\alpha,n)$ on E9's stack roots, $\alpha$ one of the 240, $n$ the frame. Every operator below commutes with the shift
$n\to n+1$, so a source with frame momentum $\kappa$, $s(\alpha,n)=\sigma(\alpha)\,z^n$, $z=e^{i\kappa}$, gives $c(\alpha,n)=c_z(\alpha)z^n$
and each balance becomes a $240\times240$ problem in $z$. Operators on $c_z$:

- meeting spread $A$: $(Ac)(\gamma)=\frac1{56}\sum_{\beta\cdot\gamma=-1}c(\beta)$, the partner of the meeting read at frame nought, so the
  meeting $(\beta,n)+(\gamma-\ldots)$ keeps the frame of the count (CRY-263 with the partner in the frame of reference). $A$ commutes with P.
- one tick $T(z)$: the count at $(\alpha,n)$ goes to $(W\alpha,n+m_\alpha)$, $m_\alpha=\langle\alpha,\varphi\rangle$; so
  $(Tc)(W\alpha)=z^{-m_\alpha}c(\alpha)$.
- one day $D(z)=T(z)^{30}=\mathrm{diag}(z^{-f(\alpha)})$. Here is where the frames a day enter: a root and its opposite get
  $z^{-f}$ and $z^{+f}$; the up and down sides get different $f$; and $f(P\alpha)\ne f(\alpha)$, so $D$ does not commute with P.

Balances (steady states $c=\mathcal L c+s$):
- (i) tick: $c=A\,T(z)\,c+s$ (each tick the counts move with the turn, then each root takes the mean over its meetings);
- (ii-a) day: $c=A\,D(z)\,c+s$; (ii-b) $c=D(z)\,A\,c+s$ (one spread a day, before or after the day's shift);
- (iii) coil: $c=A\,\bar T(z)\,c+s$ with $\bar T=\frac1{30}\sum_{k=0}^{29}T(z)^k$, the mean over the day's ticks (a count spread
  along its coil). The strict form "$T(z)c=c$" allows a count only on roots with $z^{f/\gcd(30,f)}=1$: for generic $z$ only on the 28 at rest.

Sources: (S3) unit on all 48 members (M+) of copies 1-3; (S4) all 64 (copies 1-4); (Sx) one sector x of copies 1-3
(as run 1780). Each raw and mean-free ($\sigma-\bar\sigma$); at $z=1$ only mean-free works (the constant is the kernel), with
mean-nought solution as in run 1780.

Readings of the side amount $a_b=c_z(r_b)$ (complex): (A) complex, $\zeta_b=a_b/\bar a$ ($\bar a$ the complex mean of the
three; removes a common phase that would shift $\delta$), hop weighting; (B) modulus $|a_b|/\overline{|a|}$; (C) real part
$\mathrm{Re}\,a_b/\overline{\mathrm{Re}\,a}$; (B), (C) in hop and whole weighting. Bases: Koide both ($\sqrt2$, 2/9) and quark fits.

Values of $z$: $z=1$ (check), roots of unity $e^{2\pi i/N}$, $N=2,3,4,5,6,10,12,15,30,60,120$, and the one with no freedom:
$\kappa=2/3$, $z=e^{2i/3}$ (CRY-677). Hub order first; then all 256 orders for rule (ii) (which sees only $b$) and the others.

Exact where cheap: rule (ii) at $z=1$ over QQ (the check), at $z=-1$ over QQ ($D=\pm1$), at $z=i$ and $z=\omega$ as real
block systems over QQ. Everything else numeric (numpy double, mpmath 30 digits on the key point).

## Predictions (before computing)

- P0 (exact, by hand): $c_{\bar z}=\overline{c_z}$ (all operators real in structure), so $\kappa\to-\kappa$ conjugates the
  amounts and flips the sign of J; the sign convention of the day is the same freedom.
- P1 (exact): rule (ii-a) at $z=1$, mean-free sector source, gives back $-1241/10800$ and $+359/10800$. Rule (ii-b) too.
- P2: rules (i) and (iii) break P already at $z=1$, because the tick's $W$ does not commute with P ($W$ fixes $b$, P does not).
- P3 (rule ii): at $z\ne1$: (1) P broken: yes, the three sides differ; (2) up and down differ: yes; (3) root and opposite
  differ: yes (already at $z=1$). So all three properties: yes, for every rule, at every $z\ne1$.
- P4 size: for small $\kappa$ the side differences go as $\kappa$ (imaginary part) and $\kappa^2$ (real part) relative to the
  mean with a mean-free source; with a raw source a near-uniform pole $\sim1/(3.75\kappa^2)$ (from $\frac1{240}\sum f^2=7.5$)
  swamps them, so differences go as $\kappa^3$ relative. At $\kappa=2/3$ I expect differences of order 0.3 to 1: of order one.
  So: the size is set by one further number, $z$ (i.e. $\kappa$); at the value from the lepton masses it is too large.
- P5 mixing at $\kappa=2/3$ (no freedom): no hit; no construction within a factor two on all three of
  $|V_{us}|,|V_{cb}|,|V_{ub}|$. Chance of a hit: below 5 per cent.
- P6 pattern test: at chance level (best cosine near 0.9 to 0.95 in some hundreds of comparisons).
- P7 leptons: $\nu$ reads the up roots and $e$ the down roots, so at first order they take the same amounts; order-one
  amounts break the electron's Koide relation.

### Declared after the amounts were computed and before any mixing was computed

Headline construction, fixed now so that the look-elsewhere count is honest: rule (ii-a) $c=A\,D(z)\,c+s$, source S3 (all
48 members of copies 1-3), mean-free (the excess, as gravity's $U$ in CRY-826), reading (A) complex hop amounts normalised by
their complex mean, at $\kappa=2/3$; both bases reported. Everything else is the look-elsewhere set.

## Results

Scripts (this folder; `.venv/bin/python`): `stack.py` (objects and the four balances), `check0.py` (first checks),
`amounts.py` (side amounts for 4 rules x 4 sources x raw/mean-free x 13 values of z; `amounts_output.txt`, `amounts.json`),
`extra.py` (exact solutions over QQ at $z=\pm1$, conjugation, the small-$\kappa$ limit, rules i and iii at $z=1$, colour,
one-scale fit; `extra_output.txt`, `exact.json`), `mixlib.py` (numpy copy of run 1780's `numlib`, checked against it to
$2\times10^{-15}$), `mix.py` (headline, the 480 constructions at $\kappa=2/3$, the z scan, leptons; `mix_output.txt`,
`mix_kappa.json`, `mix_scan.json`), `orders.py` (all 256 orders, 10240 evaluations; `orders_output.txt`, `orders.json`),
`nearmiss.py` (the best near miss against $\kappa$, the frames-a-day pattern against run 1780's solutions, the limit law;
`nearmiss_output.txt`), `flinear.py` (the lead tested with one free size; `flinear_output.txt`).

Order used (hub order of `base.py`, the one whose day vector is Tvec): mirrors applied in node order 1, 2, 3, closing, 8, 7, 6,
5, 4 (first applied first). In this order one tick is $(\alpha,n)\mapsto(W\alpha,\,n+\langle\alpha,\theta\rangle)$ (so $\varphi=\theta$ here;
the Lean's `turnBack` form) and thirty ticks shift by $+f(\alpha)=+\langle\alpha,\mathrm{Tvec}\rangle$; one-tick steps $-2..2$ on
$1,56,126,56,1$ roots (exact, as CRY-252). Checked: $A$ commutes with P and with $W$ (exactly); $W$ does NOT commute with P;
$f(P\alpha)\ne f(\alpha)$. Then all 256 orders.

### A. The balance on the stack: checks and the three properties (exact where marked)

- **P1 held, exact (over QQ):** rule (ii-a) and (ii-b) at $z=1$, mean-free sector source: $-1241/10800$ on the join root and
  $+359/10800$ on its opposite, on all three sides; S3 (all matter of copies 1-3): $-478/2025$ on every join root (up and down
  alike) and $-278/2025$ on the opposites.
- **P0 held (exact in structure, checked to 0):** $c_{\bar z}=\overline{c_z}$ for all four rules. So $\kappa\to-\kappa$ conjugates the
  amounts and flips $J$: the sign of $J$ is the convention of which way the day runs, not a prediction.
- **P2 held:** rules (i) and (iii) break P already at $z=1$ (the tick's $W$ does not commute with P): rule (i), S3: up sides
  $(-0.068,-0.049,-0.135)$, down $(-0.289,-0.261,-0.312)$ (numeric); rule (iii), S3: up $(-0.202,-0.187,-0.192)$, down
  $(-0.229,-0.206,-0.202)$.
- **Exact at $z=-1$ (rule ii-a, S3 mean-free):** up sides $\left(-\tfrac{1033573}{30105712},\,-\tfrac{11}{155},\,-\tfrac{1033573}{30105712}\right)$,
  down $\left(-\tfrac{97908739}{270951408},\,-\tfrac{16742}{195615},\,-\tfrac{97908739}{270951408}\right)$; opposites
  $\left(-\tfrac{6429925}{30105712},-\tfrac{51}{155},\ldots\right)$, $\left(-\tfrac{46968707}{270951408},\tfrac{9938}{195615},\ldots\right)$.
  P broken, up $\ne$ down, root $\ne$ opposite, exactly. (At $z=-1$ sides (12) and (23) agree because $(-1)^f$ is the same for $f=\pm1$ and for $f=3,1$.)
- **P3 held: all three properties, every rule, every $z\ne1$ tried** (13 values x 4 sources x raw/mean-free; numeric, residuals
  $<10^{-13}$): the three sides differ (P broken), the up and down amounts differ, a root and its opposite differ. On the up triangle
  with $f=(1,0,-1)$ the sides (12) and (23) come out complex conjugate for sector sources (their $z^{\mp f}$), so the modulus reading
  makes them equal there.

Table at $\kappa=2/3$, source S3 mean-free (largest relative deviation of a side from the mean of three; numeric):

| rule | up sides | down sides | up vs down (means) | root vs opposite |
|---|---|---|---|---|
| (ii-a) $c=ADc+s$ (headline) | 0.057 | 0.037 | 0.074 | 0.16 |
| (ii-b) $c=DAc+s$ | 0.04 to 0.19 (readings) | 0.19 | 0.24 | 0.53 |
| (i) per tick $c=ATc+s$ | 0.13 to 0.20 | 0.09 to 0.11 | 0.15 | 0.49 |
| (iii) coil mean | 0.065 to 0.075 | 0.064 | 0.077 | 0.28 |

Raw (not mean-free) sources give larger relative spreads in the complex reading (0.3 to 0.6) but small ones in modulus, because a
near-uniform part dominates.

**The limit $z\to1$ (new; derived by hand, checked to $10^{-9}$ at $\kappa=10^{-4}$ for six sources):** for rule (ii-a), mean-free
source $s$, with $c_0$ the count at $z=1$ (run 1780's),
$$c_{e^{i\kappa}} = -\,\frac{i\,\langle f c_0\rangle}{\kappa\,\langle f^2\rangle/6} \;+\; c_0 \;+\; \mathrm{const} \;+\; \mu\, f \;+\; O(\kappa),\qquad
\mu=\frac{4}{3}\,\frac{\sum_{\rm source} f}{\sum_{240} f^2}=\frac{4}{3}\,\frac{\sum_{\rm source}f}{1800},$$
using $A f=-\tfrac12 f$ ($f$ is linear on the roots and $\sum_{\beta\cdot\alpha=-1}\beta=-28\alpha$) and $\langle f c_0\rangle=\tfrac23\langle f s\rangle$.
So the count carried by the day keeps, even as the frame momentum goes to nought, a term proportional to the frames a day of each root,
with a coefficient set by the source's own total frames a day: $\sum f=24$ for S3 ($\mu=4/225$), 18 for the down sector, 6 for the
electron's, **0 for the up sector, the neutrino's, and for all four copies** (the fourth copy cancels it). The step from $z=1$ is
discontinuous (the constant mode has a pole). Numeric check: fitted $\mu$ equals the law to 7 digits for all six sources.
(My first by-hand coefficient was a third of this: see Slips.)

### B. The amounts at $\kappa=2/3$ and the mixing (numeric)

**Headline (declared before):** rule (ii-a), S3 mean-free, $\kappa=2/3$:
up sides (12),(13),(23): $-0.2024-0.0258i,\ -0.2149-0.0277i,\ -0.2268-0.0244i$; down: $-0.1950-0.0356i,\ -0.2023-0.0352i,\ -0.2099-0.0372i$;
opposites up $-0.197-0.022i,\ -0.198-0.020i,\ -0.191-0.017i$. Relative amounts $\eta=h-1$:
$\eta_u\approx(-0.057,\,0.002,\,0.055)$, $\eta_d\approx(-0.036,\,-0.001,\,0.037)$, phases below 0.014: **a few per cent, and almost
exactly linear in the side root's frames a day** ($-F$, mean-free), as the limit law says.

| base, reading | $\lvert V_{us}\rvert$ | $\lvert V_{cb}\rvert$ | $\lvert V_{ub}\rvert$ | $J$ | masses |
|---|---|---|---|---|---|
| Koide both, complex hop | 0.027 | 0.0083 | 0.0041 | $-1.2\times10^{-7}$ | kept ($Q$ 0.667) |
| Koide both, modulus hop | 0.028 | 0.0059 | 0.0021 | $+3\times10^{-7}$ | kept |
| Koide both, modulus whole | 0.051 | 0.0081 | 0.0062 | $-2.3\times10^{-6}$ | kept |
| quark fits, complex hop | 0.121 | 0.0059 | 0.0049 | $+1.8\times10^{-6}$ | $m_u/m_t$ $1.4\times10^{-5}\to1.1\times10^{-6}$ |
| quark fits, modulus hop | 0.123 | 0.0035 | 0.0038 | $+1.6\times10^{-6}$ | |
| guide (memory) | 0.225 | 0.041 | 0.0037 | $3\times10^{-5}$ | |

With one free scale on the headline amounts no value up to 12 reaches $|V_{us}|=0.225$ (max 0.13 Koide, 0.20 quark fits).
**Negative.**

**Look-elsewhere at $\kappa=2/3$, hub order:** 4 rules x 6 sources x raw/mean-free x 5 readings x 2 bases = 480 evaluations: best
score (sum of $|\ln|$ ratios) 0.97, median 3.49; 7 within a factor two on all three angles. **All 256 orders** (4 rules x 5 readings x
2 bases, S3 mean-free): 10240 evaluations, 12 within a factor two on all three (0.12 per cent), all one construction: rule (i), S3
mean-free, quark fits, real-part hop, in the 12 orders that share the hub's tick data:
$(|V_{us}|,|V_{cb}|,|V_{ub}|,J)=(0.228,\,0.023,\,0.0054,\,+1.9\times10^{-5})$; amounts $\eta_u=(-0.061,-0.140,0.201)$,
$\eta_d=(-0.001,-0.111,0.113)$; it holds over $\kappa=0.6$ to $0.8$ (score 0.95 to 1.03), so $\kappa$ is not tuned to it; but
$|V_{cb}|$ is 0.56 and $|V_{ub}|$ 1.47 of the guide, the up masses move ($m_u/m_t$ $1.4\times10^{-5}\to1.1\times10^{-3}$, $m_c/m_t$
$0.0074\to0.0143$), and rule (i) breaks P by the tick's $W$ even at $z=1$ and breaks colour. A near miss inside a search of about
10,900 evaluations, not a lead of weight. Rules (ii-a), (ii-b), (iii): none within a factor two in any order.

**The z scan** (rule ii-a and ii-b, S3 mean-free, $N=2..240$): side spreads 0.02 to 0.12 for (ii-a) at $N\ge3$ (0.5 to 0.7 at
$N=2$), falling as $1/N$ at large $N$ in the complex reading but tending to the $\mu f$ term in the real reading (0.08 to 0.09);
mixing scores 1.4 to 22, the only ones below 1.0: (ii-b), $N=12$, complex hop: Koide $(0.141,0.048,0.0044)$, quark fits
$(0.217,0.042,0.0065)$, score 0.6 (a near miss in a scan of 204 evaluations; neighbouring $N=10,15$ score 1.1 to 1.8). Not a
forced value of $z$.

### C. The pattern test

Cosines of the mean-free side amounts against run 1780's exact solutions (quark fits, real, hop): headline 0.899. Hub order, 480
constructions: best 0.966, 11 of 576 comparisons above 0.9 (10.9 expected for random directions: chance level). All orders: (ii-a)
72 of 3072 above 0.9, (ii-b) 16, (i) 96, (iii) 348 (expected about 58 each for random directions). The excess for (iii) is not a
discovery: these candidates are not random, they cluster round one direction, the amount linear in the frames a day.

That direction, by itself (hub order, $\eta\propto-(F-\bar F)$ on both triangles), has cosine 0.948 with the best of run 1780's
solutions (0.964 with the down amounts 1.5 times the up), and $-0.93$ with another. Chance for one fixed direction to reach 0.948 with
one of three solution directions in four dimensions: about 0.02. **But the lead fails its own test** (`flinear.py`): amounts
$h_b=1-t(F_b-\bar F)$ with $t$ free reach at most $|V_{us}|=0.20$ (quark fits, hop, down 0.65 of up), 0.10 (equal), 0.11 (Koide);
never 0.225. The remaining five per cent of the direction is what carries the angles.

### D. Colour, quarks and leptons

- The amounts on the Higgs-shaped roots are colour-blind (exact: the colour mirrors fix those roots). Off them the day breaks colour:
  at $\kappa=2/3$ a root and its colour image carry counts differing by up to 0.13 (ii-a), 0.21 (ii-b), 0.08 (i), 0.05 (iii); at
  $z=1$ only (i) and (iii) do (0.21, 0.03). The reason: $f$ has a colour part (CRY-831). So at second order (through the triplet and
  leptoquark lines of the join root, run 1780) the three colours of one quark would get different tables: a defect of every rule
  here at $z\ne1$. Second-order tables not computed.
- First order: u and $\nu$ read the same roots, and so do d and e: identical amounts, so the quark-lepton difference can only come
  from the bases (the masses) or from second order.
- Leptons, headline: PMNS $\sin^2\theta=(0.0004,\,0.0004,\,5\times10^{-5})$ against 0.31, 0.55, 0.022; electron's Koide $Q$
  $0.66667\to0.66697$; $m_e/m_\tau$ $2.88\to2.66\times10^{-4}$. With the rule-(i) near miss: $(0.004,0.004,1.4\times10^{-4})$,
  $Q_e=0.6695$. Tiny lepton mixing, Koide nearly kept.

## Predictions scored

- P0 held (exact). P1 held (exact). P2 held. P3 held (all three properties at every $z\ne1$, all rules); in the limit $z\to1$ the
  P breaking survives exactly as $\mu f$ with $\mu\propto\sum_{\rm source}f$, which is nought for the up sector, the neutrinos and all
  four copies (not predicted).
- **P4 failed:** I expected side differences of order one at $\kappa=2/3$; they are a few per cent for (ii-a) and (iii) (4 to 8 per
  cent), 10 to 20 per cent for (i) and (ii-b). Nor do they grow like $\kappa$ from nought: the real part keeps a finite $\mu f$ term.
  The "set by one further number $z$" part held only weakly: across $N$ the sizes move between 2 and 12 per cent, not monotonically.
- P5 held for the headline (no hit; $|V_{us}|$ eight times small on Koide, half on the quark fits, $|V_{cb}|$ seven times small);
  over the 10,900-odd evaluations 12 + 1 near misses within a factor two, with spoilt light masses.
- P6 held (chance level), with the cluster round the frames-a-day direction explained.
- P7 held in part: identical first-order amounts for u and $\nu$, d and e; the electron's Koide is nearly kept (the amounts are small),
  not broken as I said.

## Verdict

1. **Does a steady count carried by the tick have all three properties? Yes, for every rule** ((ii-a), (ii-b), (i), (iii)), at every
   $z\ne1$: the day's $f$ is not kept by P, differs on the up and down sides, and is opposite on a root and its opposite. Rules (i) and
   (iii) break P even at $z=1$ (the tick's $W$ does not commute with the family cycle). Exact at $z=-1$, numeric elsewhere.
2. **Its size is wrong, and not repaired by one further number.** With the matter of three copies as source the amounts are almost
   exactly linear in the side root's frames a day (exact in the limit $z\to1$: $\mu f$, $\mu=\frac43\sum_{\rm source}f/1800$), 4 to 8
   per cent a side at $\kappa=2/3$ under (ii-a); run 1780 needs 25 to 29 per cent with a different detailed pattern. Scaling them freely
   does not reach $|V_{us}|$ (max 0.20), and the frames-a-day pattern itself with a free size cannot (max 0.20). On one common Koide
   form an amount linear in $f$ gives the locked ratios 0.209 and 0.070 of run 1780.
3. **With $\kappa=2/3$ from the lepton masses, no other freedom (headline):** Koide both $(0.027,\,0.008,\,0.004)$, $J\approx-10^{-7}$;
   quark fits $(0.12,\,0.006,\,0.005)$, $J\approx2\times10^{-6}$; leptons $\sin^2\theta\sim4\times10^{-4}$. Negative. Choices counted:
   4 rules, 6 sources, raw/mean-free, 5 readings, 2 bases, 256 orders, 13 to 17 values of $z$: about 10,900 evaluations, 13 within a
   factor two on all three angles, all with spoilt light masses; the best (rule (i), $(0.228,0.023,0.0054)$, $J=1.9\times10^{-5}$) is a
   near miss of the search, not a lead.
4. **Quarks and leptons:** at first order the count cannot tell them apart (same roots). A root and its opposite do differ, which is
   what run 1780 found needed at second order; but at $z\ne1$ the day also makes the count colour-dependent off the Higgs-shaped roots,
   which would split the three colours of a quark at second order. So the frame momentum that breaks P breaks colour too.
5. **Next computation.** The count's P breaking is, in the end, the one term $\mu f$; it vanishes for the up sector and for all four
   copies and is too small and of the wrong fine shape. What is left: (a) a balance in which the frame momentum enters colour-blind
   (a $z$ that couples to $f$ minus its colour part, i.e. to $-3Q$ plus the room rung only) so that colour survives, and see whether the
   room rung alone still breaks P (the copies' rung is in the room part, so it should); (b) solve run 1780's inverse problem with the
   masses held (the light masses fixed to the quark fits' values) and ask whether any $\eta$ near the $f$-linear direction does it;
   if none, side amounts of this kind are excluded and the missing piece is not an amount on the Higgs-shaped roots.

## Slips

- My by-hand coefficient for the $z\to1$ term was $\langle fc_0\rangle/11.25$; the numbers gave three times that. I had left out that the
  induced $\mu f$ term feeds back into the equation for the uniform part ($\langle f^2\rangle\mu$ enters at the same order); with it
  the uniform part is $-i\langle fc_0\rangle/(1.25\kappa)$ and $\mu=\langle fc_0\rangle/3.75$, as computed. Corrected above.
- A first `check0.py` used a name (`C8`) not imported; fixed before any number.
- The "within a factor two" rows printed in `mix_output.txt` carry numpy types; harmless.

## Limits

- Guides from memory (CKM, PMNS, the dossier's fits).
- The meeting rule puts the meeting partner in the frame of reference ($A$ frame-local); a rule in which both partners carry frames
  (CRY-263 taken literally) is not linear in one count and was not tried. Only these four ways of combining the spread with the tick.
- "Amount on a side" read as a weight on the hop (or the whole event), normalised to mean one, three readings of a complex amount;
  the common phase removed (it would shift $\delta$).
- Numeric (double precision, residuals below $10^{-13}$) except the exact solutions at $z=\pm1$; $z=i$ and $z=\omega$ were not done
  exactly.
- Second-order (colour) tables not computed; masses as squares of eigenvalues; left rotations only; no running.
- Names (u, d, e, $\nu$, copies as generations) put in (CRY-013).
