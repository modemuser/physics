# Run 1780: counts on the Higgs-shaped roots of the family triangle, and colour: can they make mixing?

Exploration (the working rules, "Exploring"). Everything here is a lead or a question, never a result.
Measured mixing numbers are typed FROM MEMORY and used as a GUIDE only. Fields are sums of counts
(memory note `fields-are-sums-of-counts`): no Higgs field, no potential; the question is what counts sit on
the Higgs-shaped roots and what the structure forces them to be.

## Searched first

- `registry.py find higgs mixing`, `find neutral root count vacuum`, `find steady count root source`,
  `find colour triplet path second order`; `seen.py higgs amounts family`, `seen.py colour mixing quark lepton`,
  `seen.py dwell ring amount`.
- Read in full: run 1778 (lab notes, `structure.py`, `mixing.py`, `one_event.py`), run 1779 (lab notes,
  `common.py`), the hostile read of batch 3 item B3, ATLAS 3(a) on the Higgs-shaped roots, the frame dossier
  section 3, records CRY-055, 127, 216, 231, 232, 644, 664, 725, 731, 824, 826, 827, 830, 831, 837, 838, 839.
- What is known and used, not re-derived:
  - CRY-664/731: $M = H_{01}+H_{12}+H_{20} = 1 + s(uP+\bar uP^{-1})$, $s = \sin\theta_B$, the event
    $H_{ij} = \cos\theta_B(E_{ii}-E_{jj}) + \sin\theta_B(\bar u E_{ij} + u E_{ji}) + E_{kk}$.
  - Run 1779 (exact): the up-type and neutrino join between copies $a, b$ is the neutral root $r^+_{ab}$ on the
    pair $\{a,b\}$; the down-type and electron join is $r^-_{cd}$ on the COMPLEMENTARY pair. So the up triangle's
    sides $\{12\},\{13\},\{23\}$ are carried by $r^+_{12}, r^+_{13}, r^+_{23}$; the down triangle's by
    $r^-_{34}, r^-_{24}, r^-_{14}$. P carries side to side. The atlas's "neutral" in the day's table is the charged member (a slip of the atlas, found in 1779).
  - Run 1778 (exact): $F_X(i,j) = K_X + g_i + g_j$, at Tvec $K_u = 2$, $K_d = 4$, $g = (0,-1,-2,-3)$; 48
    orientation classes $(K_u, K_d, g)$; the first-order rule $A_{mn} = X_F(m,n)/(\sigma_n - \sigma_m)$; the
    needed shape $1 : 0.63 : 0.067$ in the mass basis (rank two, 6 to 8 per cent).
  - Hostile read B3: P = s_7 s_8 keeps every charge; any table from P-invariant data commutes with P.
- Not found anywhere: amounts per side on the family triangle; dwell (ring length) as an amount; the steady
  count on E8's roots with matter sources; second-order (two-meeting) family tables by colour.

## Tested, and predictions written BEFORE computing

Conventions: run 1779's `common.py` (E8, labels, Tvec, the 256 orders `bvec`), run 1778's tick for rings.
Sides of the triangle in the order (12), (13), (23); copies 1, 2, 3.

A. Objects.
- PA1 (from 1779, to recheck): with Tvec, $f(r^+)$ = (1, 0, -1, -1, -2, -3) on {12,13,23,14,24,34}; so up sides
  read $F_u = (1, 0, -1)$ and down sides $F_d = f(r^-_{34}, r^-_{24}, r^-_{14}) = (3, 2, 1)$, as 1778's $F$ matrices.
- PA2: rings (ticks to come back) up: (30, 2 or 3 or 5, 30); down: (10, 15, 30). Only the up side {13} at rest.
  I guess the at-rest neutral pair is the A1 of CRY-831's $A_1+A_2+A_4$, so ring 2.
- PA3: all 12 neutral roots have hub level $\pm3$ and the same 28 lines by kind (16 with two matter roots, 4 with
  a carrier, 1 weak, 1 charged slab-5, 6 with triplets), by the room's mirrors.

B. The general table from side amounts.
- PB1 (exact, trivial): $M_X$ commutes with P only for equal amounts on the three sides (both weightings).
- PB2 (by hand, to be checked by sympy): weight the HOP of each event by its side amount, $h = 1+\eta$ (the root carries the hop;
  the stay in a copy uses no root). Then $X_F(m,n) = s(\bar u\,\omega^n + u\,\omega^{-m})\,\hat\eta(n-m)$ with
  $\hat\eta(k) = \frac13\sum_b \eta_b\omega^{kb}$. For REAL side amounts the three off-diagonal Fourier elements
  share one complex number $\hat\eta(1) = \overline{\hat\eta(2)}$, so their RATIOS are fixed by $\delta$ alone.
  If up and down have the same circulant, only $\eta_d - \eta_u$ enters, and the first-order angle ratios are
  fixed: I expect $|V_{cb}|/|V_{us}| \approx 0.09$ and $|V_{ub}|/|V_{us}| \approx 0.16$ at $\delta = 2/9$ (guide 0.18, 0.016).
  Prediction: real side amounts on a common Koide form CANNOT give the shape; phases on the sides are needed,
  or different circulants for up and down (the dossier's quark fits), which give four real numbers for four
  targets.
- PB3: with complex side amounts the guide is reachable; $|\eta|$ of order 0.1 to 0.3 (not a few per cent: the hop is
  only part of the triangle and the needed term is 6 to 8 per cent of the whole).
- PB4: weighting the WHOLE event by $h$ (the third copy's identity too) adds a copy-diagonal part locked to the
  same $\hat\eta$; still one complex number for real amounts, ratios fixed (different numbers).

C. Forced candidates.
- PC1 (exact, by symmetry): line counts through the root, steady counts with sources on the three copies (with or
  without the fourth), pairing with the hub's direction: all P-invariant, so equal on the three sides: V = 1 exactly.
  They may still give the up triangle and the down triangle different overall sizes (a ratio of scales).
- PC2: the dwell candidates ($r$, $1/r$, $1/|F|$) and $F^2$ give side differences of order one, not a few per
  cent: mixing of order one and spoiled spectra. No hit. Chance of a hit with no freedom: below 5 per cent.
- PC3: the reverse test (pattern of $\eta$) fails for all.

D. Colour.
- PD1: two-meeting paths from $X_L$ in copy $i$ to its partner in copy $j$ exist through a colour-triplet root for
  quarks AND leptons (for a lepton the middle walker is a quark and the second root a leptoquark carrier); paths
  through a gluon exist only for quarks. So the counts differ between quarks and leptons; with P-invariant amounts both
  tables commute with P (no mixing); with unequal amounts they differ.

## Results

Scripts (all in this folder): `base.py` (shared objects, exact), `objects.py` (A; `objects_output.txt`, `objects.json`),
`familyB.py` (B, sympy + mpmath; run as PART=0,1,2,3: `familyB_{0..3}_output.txt`), `complexB.py`, `complexB2.py` (B with
phases; floats, numpy/scipy, exploration), `numlib.py`, `candidates.py` (C; `candidates_output.txt`), `steady.py` (C3, C4,
exact rationals; `steady_output.txt`), `reverse.py` (C reverse test and leptons; `reverse_output.txt`), `colour.py`,
`colour2.py`, `colour3.py`, `colour4.py` (D; exact integer/rational counts; `colour*_output.txt`).

### A. The objects (exact, integer arithmetic on the 240 roots)

The hub order (the one whose day vector is Tvec) has edge signs (1, 1, -1, -1, -1, -1, -1, -1) in run 1778's convention;
$f(v)=\langle v,\mathrm{Tvec}\rangle$ checked on all 240. The 28 at rest have rings 2 (2 roots), 3 (6), 5 (20); every moving
root has ring $30/\gcd(30,|f|)$ (checked).

The 12 neutral Higgs-shaped roots, hub order (all have hub level $\pm3$; all have the same 28 lines by kind):

| pair | $r^+$ ($T_3=+\frac12$): $f$, ring, hub | $r^-$ ($T_3=-\frac12$): $f$, ring, hub | $r^+$ joins ($M^+$) | $r^-$ joins ($M^+$) |
|---|---|---|---|---|
| {1,2} | 1, 30, +3 | -1, 30, -3 | u, ν between copies 1-2 | d, e between copies 3-4 |
| {1,3} | **0, 2**, +3 | **0, 2**, -3 | u, ν 1-3 | d, e 2-4 |
| {2,3} | -1, 30, +3 | 1, 30, -3 | u, ν 2-3 | d, e 1-4 |
| {1,4} | -1, 30, -3 | 1, 30, +3 | u, ν 1-4 | d, e 2-3 |
| {2,4} | -2, 15, -3 | 2, 15, +3 | u, ν 2-4 | d, e 1-3 |
| {3,4} | -3, 10, -3 | 3, 10, +3 | u, ν 3-4 | d, e 1-2 |

Lines through each neutral root (28 = all pairs summing to it): 8 with two members of $M^+$ (6 of one quark sector, 3
colours both ways, and 2 of its lepton: (u, ν) or (d, e)), 8 with two of $M^-$, 4 a carrier between copies with another
neutral Higgs-shaped root, 6 a leptoquark gauge root with a colour-triplet root, 1 the weak root $W_L$ with a charged
Higgs-shaped root, 1 a colourless right-handed gauge root with the other charged one. The same for all 12. PA3 held.

Per sector and side (the root that carries the mass hop; $F$ its frames a day; ring):

| side | u, ν: root, $F$, ring | d, e: root, $F$, ring |
|---|---|---|
| (12) | $r^+_{12}$, 1, 30 | $r^-_{34}$, 3, 10 |
| (13) | $r^+_{13}$, **0, 2 (at rest)** | $r^-_{24}$, 2, 15 |
| (23) | $r^+_{23}$, -1, 30 | $r^-_{14}$, 1, 30 |
| (14) | $r^+_{14}$, -1, 30 | $r^-_{23}$, 1, 30 |
| (24) | $r^+_{24}$, -2, 15 | $r^-_{13}$, **0, 2 (at rest)** |
| (34) | $r^+_{34}$, -3, 10 | $r^-_{12}$, -1, 30 |

$f(\text{join root}) = K_X + g_i + g_j$ of run 1778 on every sector and side (checked): PA1 held, $F_u=(1,0,-1)$,
$F_d=(3,2,1)$ on (12),(13),(23). PA2 held: rings up (30, 2, 30), down (10, 15, 30); the at-rest neutral pair is the A1 of
CRY-831 with ring 2. Over the 256 orders: 48 patterns $(F_u, r_u, F_d, r_d)$ (the 48 classes of run 1778); in 96 orders one
up side is at rest, in 96 one down side, in 64 none; never two; a side at rest has ring 2 or 5.

### B. The table from side amounts

Weightings: **hop** (the amount $h$ multiplies the hop $s(\bar u E_{ij}+uE_{ji})$ of the event on side $ij$; the stay in a
copy uses no root) and **whole** (it multiplies the whole event $H_{ij}$, the third copy's identity included). Both give
back $1+(uP+\bar uP^{-1})/\sqrt2$ for equal $h=1$ (checked to 0); for equal $h\ne1$ the hop weighting changes $A$, the
whole weighting scales $M$ by $h$.

(i) Exact: $[M_X,P]=0$ only for equal amounts on the three sides (the entries $M_{b,b+1}=s\bar u\,h_b$ must be equal); both
weightings (PB1 held).

First order, exact (sympy): with complex side amounts $h_b = 1+\eta_b$ on edge $b$ (hop weighting) and
$v_n=(\omega^{na})/\sqrt3$,
$$X_F(m,n)=s\left[\bar u\,\omega^{n}\,\hat\eta(n-m)+u\,\omega^{-m}\,\tilde\eta(n-m)\right],\qquad
\hat\eta(k)=\tfrac13\sum_b\eta_b\,\omega^{kb},\ \ \tilde\eta(k)=\tfrac13\sum_b\bar\eta_b\,\omega^{kb}.$$
For REAL amounts $\tilde\eta=\hat\eta$, so all three off-diagonal elements carry the one complex number $\hat\eta(1)$, with
fixed weights $2s|\cos(\delta-\pi(m+n)/3)|$. With $\sigma_n = 1+A\cos(\delta-2\pi n/3)$ (lightest mode 2, middle 1,
heaviest 0 for $0<\delta<\pi/3$), when up and down share one circulant only $\eta_d-\eta_u$ enters and
$$\frac{|V_{cb}|}{|V_{us}|}=\tan\delta\,\cot\!\left(\tfrac\pi3-\delta\right),\qquad
\frac{|V_{ub}|}{|V_{us}|}=\tan\delta\,\cot\!\left(\tfrac\pi3+\delta\right)$$
whatever the amounts: $0.2087$ and $0.0702$ at $\delta = 2/9$ (full diagonalisation at $\eta\sim0.01$: 0.2089, 0.0704 for three
different patterns). Guide 0.182 and 0.0164. So $|V_{cb}|$ is within 15 per cent, $|V_{ub}|$ 4.3 times too large. Whole
weighting: locked at 0.137 and 0.117 (numeric). PB2's conclusion held (real amounts on a common circulant cannot give the
shape) but **its numbers were a slip** (0.09, 0.16, from a wrong mode labelling; corrected above; see Slips). These ratios
are better than any one-copy breaking of run 1778 (0.30, 0.23) but still fail $|V_{ub}|$.

Beyond first order (numeric, full diagonalisation): imposing $|V_{us}|=0.225$ with real amounts on a common Koide form needs
side sizes $t\approx0.19$ (hop) and then $|V_{cb}|\in[0.049,0.053]$, $|V_{ub}|\in[0.014,0.020]$ over all directions; no
solution of all four (0 of 12 starts, and the scan's range excludes the guide). Whole weighting: $|V_{cb}|\in[0.031,0.036]$,
$|V_{ub}|\in[0.026,0.031]$.

The inverse problems (guide 0.225, 0.041, 0.0037, $J=3\times10^{-5}$):

| base and amounts | solutions | size of $\eta$ | what happens to the spectrum |
|---|---|---|---|
| quark fits, real, hop | **yes**: 5 found (3 up to relabelling by $P$), all four numbers exact | 0.25 to 0.29 per side | $m_u/m_t$ from $1.4\times10^{-5}$ to $(0.6$ to $4.5)\times10^{-3}$; $m_d/m_b$ from $1.1\times10^{-3}$ to $(0.5$ to $2)\times10^{-4}$: the light masses move by factors 5 to 300 |
| quark fits, real, whole | none found (20 + 60 starts); least squares reaches the three moduli with $J=-1.1\times10^{-5}$ | | |
| Koide both, real | none (locked ratios) | | |
| Koide both, complex, down only | none; best $(0.184, 0.049, 0.0038)$ | | |
| Koide both, complex, up and down | **yes** (8 unknowns for 4 numbers); smallest: $\lvert\eta\rvert$ up (0.62, 0.08, 0.56), down (0.58, 0.15, 0.47), phases about $0.6\pi, -0.16\pi, -0.4\pi$ | 0.5 to 0.6 | Koide's $Q$ from $2/3$ to 0.715 in both sectors |

Solutions (quark fits, real, hop; sides (12),(13),(23)): e.g. $\eta_u=(-0.197, 0.079, 0.118)$, $\eta_d=(-0.211,-0.040,0.250)$;
$\eta_u=(0.264,0.024,-0.288)$, $\eta_d=(0.126,0.131,-0.257)$; $\eta_u=(0.193,0.083,-0.276)$, $\eta_d=(0.066,0.204,-0.270)$ (and
their cyclic relabellings). Pattern: up and down amounts nearly parallel, the difference $\eta_d-\eta_u$ about 0.1 to 0.2.
PB3 failed in its size: phases are not needed with the quark fits, and the amounts needed are 25 to 60 per cent, not "a few
per cent"; PB4 (whole weighting locked) held.

### C. Forced candidates (no fitted number), and the reverse test

Null exactly, by symmetry (P keeps them): (2) the number of lines through the root that join members of sector X (6 for a
quark sector, 2 for a lepton, on every side); (5b) the pairing with the hub's direction (hub level $\pm3$ on all 12);
(3), (4) the steady counts. Steady counts, exact (`steady.py`; balance $c = \frac1{56}\sum_{\rm nbrs}c + s - \bar s$ on the
graph of roots that meet, mean nought): with sources on one sector's members in copies 1-3, the join root of every side of
that sector's triangle carries $-1241/10800$ and its opposite $+359/10800$ (per source unit; leptons the same over 32400);
with the fourth copy also a source, $-113/675$ and $-13/675$ on all six sides. Equal on the three sides (V = 1 exactly), and
**identical for u and d**: the steady counts give neither mixing nor a different scale for up and down. They do give a
root and its opposite DIFFERENT counts (used in D). A source on one copy only: $(-337, -337, -567)/10800$ on (12),(13),(23)
(a one-copy breaking: excluded by run 1778's ratios).

Non-null candidates (functions of the root's own $F$ and ring): $r$, $1/r$, $1/|F|$ (at rest $\to 10^6$), $F^2$, and $|F|$
(added; said here), each normalised to mean one, two weightings, two bases (Koide both; quark fits): 20 constructions,
960 evaluations over the 48 patterns. Hub order: the side amounts differ by factors 2 to 30 ($r$: up (1.45, 0.10, 1.45),
down (0.55, 0.82, 1.64)); $|V_{us}|$ comes out 0.11 to 0.81, $|V_{cb}|$ 0.14 to 0.77, $|V_{ub}|$ 0.009 to 0.63, and the light
masses are spoilt ($m_d/m_b$ from $2.9\times10^{-4}$ to $0.006$ to $0.2$). Best of all 960 (summed $|\ln|$ ratio 2.47):
$1/r$, Koide both, hop: $(0.508, 0.193, 0.0033)$, $J=0$: $|V_{us}|$ and $|V_{cb}|$ two and five times too large.
**No evaluation within a factor two on all three.** Median score 5.4 to 8.5. PC2 held.

Reverse test with ONE free scale $t$, $h=1+t(h_{\rm cand}-1)$, solved for $|V_{us}|=0.225$ (a one-parameter fit), hub
order: Koide both, hop: $|V_{cb}|=0.045$ to $0.054$, $|V_{ub}|=0.011$ to $0.023$ (the locked ratios of B showing through);
quark fits, hop: $|V_{cb}|=0.011$ to $0.015$, $|V_{ub}|=0.007$ to $0.011$; whole weighting similar or worse. Every row
misses $|V_{cb}|$ or $|V_{ub}|$ by a factor 1.2 to 6; the nearest, $r$ Koide whole $t=0.104$: $(0.037, 0.029)$, misses
$|V_{ub}|$ eight-fold.

Pattern test (`reverse.py`): cosine between each candidate's mean-free 6-vector $(\eta_u,\eta_d)$ in each of the 48 patterns
and each exact solution of B (1200 comparisons): best 0.948 ($r$, order with $F_u=(1,-1,-2)$, $F_d=(3,1,0)$), 4 above 0.9,
none above 0.95. A random direction in that 4-dimensional space is above 0.9 with probability 0.019, so about 20 such
coincidences are expected by chance in 1200: **the best is at the level of chance; no lead** (not "a coincidence": only
these five functions were tried). PC3 held.

### D. Colour (exact counts; the weighted tables numeric)

Two-meeting paths from a left member X in copy $i$ to its partner in copy $j$: order A $e_1+e'=\rho_1$, $e_2-e'=\rho_2$;
order B $e''-e_1=\rho_2$, $e''+e_2=\rho_1$ ($e', e''$ in $M^+$). Per left member, every sector:

- between two copies: **12 paths**, exactly the 12 non-matter lines of the side's join root taken as pairs of $\chi$ (checked
  for every member, colour and side): 4 carrier + neutral Higgs-shaped, 6 colour triplet + leptoquark gauge root, 1 $W_L$ +
  charged Higgs-shaped, 1 right-handed colourless gauge root + charged Higgs-shaped;
- in one copy: 6 paths, all carrier + neutral Higgs-shaped (a same-copy mass appears at second order, where the first order
  has none);
- **no path through a gluon** for any sector (PD1 failed in this part: I expected gluon paths for quarks). Leptons have
  triplet-leptoquark paths too (the middle walker a quark), as predicted.

Consequences (exact over rationals, random trials and all 256 orders):

- With any amounts that are the same on a root and its opposite (amounts per $\chi$), the second-order table of every quark
  colour equals that of the lepton sharing its join (u with ν, d with e), entry by entry, for any amounts at all (3 random
  trials, plus random functions of $(|f|, \text{ring})$ in all 256 orders: 256 of 256). The first-order tables share the same
  roots too. So **through first and second order, amounts on $\chi$ cannot tell a quark from its lepton**; the five dwell
  candidates of C are all of this kind.
- Amounts that depend on the signed $f$ (e.g. $2^f$, $f+10$, a random function of $f$) make the three colours of one quark
  get different tables: they break colour, since $f$ has a colour part (CRY-831). Not acceptable.
- **Colour-blind amounts that differ between a root and its opposite** (3 random trials) give quark tables, colour-blind,
  that DIFFER from the lepton's (e.g. u(1→2) 3.36e12 against ν 2.90e12). This is the only kind found that separates them.
  The steady counts of C are of this kind (join root $-1241$, opposite $+359$), but they are P-invariant.

Leptons with the quark solutions of B (e on d's roots, ν on u's; e on the Koide form, ν on the dossier fit): PMNS
$\sin^2\theta = (0.025$ to $0.045,\ 0.003$ to $0.008,\ 2\times10^{-5}$ to $3\times10^{-4})$ against 0.31, 0.55, 0.022; and the
electron's Koide $Q$ moves from $0.666667$ to $0.657$ to $0.664$, $m_e/m_\tau$ by factors 2.5 to 7. The amounts that make
quark mixing spoil Koide for the charged leptons, which share the down quarks' roots.

## Predictions scored

- PA1, PA2, PA3 held.
- PB1 held. PB2: the conclusion held (real amounts on a common circulant lock the ratios), the numbers were wrong (slip;
  the locked ratios are 0.209 and 0.070). PB3 failed: with the quark fits no phases are needed; the sizes are 0.25 to 0.6,
  not 0.1 to 0.3 and not "a few per cent". PB4 held.
- PC1 held, and more: the steady counts are equal for up and down too. PC2 held (no hit). PC3 held (chance level).
- PD1 failed in part: no gluon paths at all; the triplet-leptoquark paths are shared by quarks and leptons, and for amounts
  per $\chi$ the tables are identical.

## Verdict

1. **Is mixing reachable from side amounts on the family triangle? Yes in principle, at a price.** With the dossier's
   two quark forms, three real side amounts per sector reach all four guide numbers exactly; the pattern is $\eta_u$ and
   $\eta_d$ nearly parallel, each 0.25 to 0.29 in size, their difference 0.1 to 0.2; but the light quark masses move by
   factors 5 to 300. On one common Koide form real amounts cannot: the first-order ratios are locked,
   $|V_{cb}|/|V_{us}|=\tan\delta\cot(\pi/3-\delta)$ and $|V_{ub}|/|V_{us}|=\tan\delta\cot(\pi/3+\delta)$ (0.209 and 0.070 at
   2/9, exact); with phases on both triangles it is reachable with amounts of 50 to 60 per cent, and Koide's 2/3 goes to 0.715.
   So run 1778's "6 to 8 per cent of the triangle" becomes 25 to 60 per cent of each hop when it must be made of side
   amounts. Numeric (the lock and the formula exact).
2. **Does any amount the structure forces give that pattern? No.** Line counts, the hub, and the steady counts (with or
   without the fourth copy) are equal on the three sides: no mixing, exactly. The dwell amounts ($r$, $1/r$, $1/|F|$, $F^2$,
   $|F|$) are the right kind (not exponential-linear in $F$, different for up and down), but they differ by factors 2 to 30
   between sides: order-one mixing, spoilt spectra, nothing within a factor two in 960 evaluations, and their patterns match
   the needed ones only at chance level (best cosine 0.95 of 1200, 20 expected above 0.9). Look-elsewhere: 5 non-null
   functions x 2 weightings x 2 bases x 48 patterns = 960, plus 40 one-scale fits and 1200 pattern comparisons.
3. **Does colour separate quarks from leptons? Not with amounts per $\chi$, at first or second order** (exact): the
   two-meeting paths of every quark colour and of its lepton are the same 12 lines of the join root; no path uses a gluon.
   What would separate them is found: a count on a root that differs from the count on its opposite while being
   colour-blind (the steady counts are like that). The side amounts that give quark mixing, carried to the leptons on the
   same roots, give small lepton mixing and break the electron's Koide relation: the leptons need their own amounts, which
   only a root-and-opposite difference can supply.
4. **The single next computation:** steady counts with the root and its opposite counted separately, on the graph of
   meetings, with a source that is not P-invariant but is forced: the day itself (each root's count weighted by the frames
   it is in, i.e. the balance run over one day of the tick, so that the frames a day enter the balance rather than being put
   on by hand). Read off (a) the six side amounts for up and down, (b) whether they differ for a quark colour and its
   lepton, (c) the mixing they give. It is the only construction left that has all three needed properties: P broken by
   the day, up and down different, root and opposite different.

## Slips

- `familyB.py` first used $\sigma_n=1+A\cos(\delta+2\pi n/3)$ with the mode labels of run 1778, but with $Pe_a=e_{a+1}$ and
  $v_n=(\omega^{na})$ one has $Pv_n=\omega^{-n}v_n$, so $\sigma_n=1+A\cos(\delta-2\pi n/3)$: modes 1 and 2 swap. The
  printed locked ratios 0.091, 0.161 (and my prediction) were wrong; the full diagonalisation in the same script showed
  0.209, 0.070, which the corrected formula gives to 0.1 per cent. Fixed; the corrected output is `familyB_0_output.txt`.
- `base.py` first tested the ring with the raw E8 coordinates; a root back in its E8 part is $\alpha+k\delta$, whose first
  eight coordinates are $\alpha+k\theta$. Fixed before any number was used.
- In `colour.py` order B's decomposition is $\rho_1-\rho_2$ = join root, not $\rho_1+\rho_2$; the counts are right, but it is
  why signed-$f$ amounts are not constant over paths. Found by `colour3.py`'s $2^f$ test, which I first misread.
- The first full run of `familyB.py` (30 digits) was too slow and was stopped after part 1; the parts were rerun at 20 digits
  in parallel (same part-1 solutions). The complex inverse problems were done in floats (`complexB*.py`), exploration only.

## Limits

- Guides from memory (CKM, PMNS; the dossier's quark and neutrino fits are fits, used as guides).
- "Amount on a side" is read as a weight on that side's event (two weightings tried); other readings (an amplitude, a
  phase, a weight on the meeting's probability) were not tried. Mass as the square of the triangle's eigenvalue; left
  rotations only; no running.
- Inverse solutions are found from random starts: "none found" is not a proof of none (except the locked first order).
- The steady balance is one choice (mean of 56 neighbours, excess); a different graph (pairing +1) or a decay would change
  numbers but not the P-invariance, which is exact for any P-invariant balance and source.
- Second order only for colour; third order not computed.
- Names (u, d, e, ν, copies as generations) are put in (CRY-013).
