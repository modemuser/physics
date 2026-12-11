# run2232: does the day's departure cancel in Bell's S, or conflict with the data? (10 Dec)

Written only inside `sims/run2232`. Words as in runs 2229 and 2231: chronon, fibre (class (sigma, f), CRY-1829),
the hidden part (which root of its fibre a chronon carries), a firing (run 2145's "passing the bit", arm L, link 0),
S112 = the 112 roots with $\langle r,\theta\rangle = \pm1$ (the only roots that can fire), the day law (CRY-2056).

## Searched first

`registry.py find` "Bell day law coincidence" (0), "fair sampling detection" (0), "setting turn" (6: QUA-089, QUA-091,
QUA-092, QUA-100, CRY-2051, CRY-2057), "CHSH departure" (0); `seen.py` "coincidence rate setting" (0), "Weyl element
setting turn root" (0), "Sorkin" (QUA-086, QUA-124, QUA-125 on the old map). Read in full: run 2231 (lab notes, run.py;
CRY-2056, CRY-2057), run 2225 (lab notes, B2's joint rule and C's tilts; CRY-2045, CRY-2046), run 2220 (lab notes;
CRY-2037: $P(x,y\mid a,b) = (1 - xy\,a\cdot b)/4$, section N: each wing turned, then met by ONE fresh detector chronon
whose controlled flip copies the $z_1|z_2$ label, so both outcomes are read at one meeting), QUA-089, QUA-092,
CRY-2051. Nothing on file computes S end to end with the day law, nor says how a setting turn acts on a root
(CRY-2046's open; CRY-2051's open "how a root becomes a setting turn").

## Tested (plan)

The Bell experiment on the machine, exactly (all sums over the 240 x 240 roots, integers / Fractions):

- **Source**: a link-0 firing meeting of two chronons, roots $(\rho_A, \rho_B)$ uniform over the firing pairs
  ($\langle\rho_A,\theta\rangle = -\langle\rho_B,\theta\rangle = \pm1$); after it $u = s_\theta\rho$ on each side
  (P3's singlet is the amplitude part, run 2220; the roots are the hidden part).
- **Flight**: each wing meets nobody for $\ell_A$, $\ell_B$ ticks: $W^{\ell}u$. Day average: $\ell_A, \ell_B$
  independent and uniform mod 30 (run 2231's lab model); also every fixed $(\ell_A, \ell_B)$ (a timed source).
- **Setting** (a far turn, QUA-089), two readings of what it does to the hidden part:
  (i) it turns the amplitude only; the root is untouched;
  (ii) it also permutes roots by an element $g$ of W(E8): (ii-c) the tick's centraliser $W^j$ (all $j$ for each of the
  four settings); (ii-n) the 8 elements of the tick's normaliser that keep the reading and fix $\theta$ (run 2225 A2);
  (ii-4) the turn of four $C_4$ (powers assigned to the four settings); (ii-g) random W(E8) elements (words of 40
  reflections), 40 random assignments.
- **Detector**: the first meeting with a fresh partner (uniform root); the reading happens iff it fires:
  $D(r) = [\,r \in S112\,]\cdot 56/240$.
- **Marks**, two models:
  (M1) the modem's marks (run 2220 D, N): given both detections, $(x,y)$ drawn from $(1 - xy\,a\cdot b)/4$; the hidden
  roots only gate whether the reading happens;
  (M2) CRY-2046's joint rule at the meeting: the hidden pair $\lambda = (r_A, r_B)$ (the detected, turned roots) is
  placed in its class pair's product $X_f \times Y_f$ ($X_f$ = fibre $\cap$ S112, the roots that can be read), index
  $i_A |Y_f| + i_B$, cells by index ranges with $n_{++} = n_{--} = \mathrm{round}(N(1-c)/4)$, $x = +$ iff index
  $< N/2$. The order inside a fibre is a put-in of that rule: natural (root index), 200 random orders, and an
  "aligned" order (sorted by the day-averaged tilt: the worst case of this family).
- CHSH at run 2220's optimum on axes/A3 roots: $a, a' = (y \pm z)/\sqrt2$, $b = -y$, $b' = -z$,
  $S = E(a,b) + E(a,b') + E(a',b) - E(a',b')$, every $E$ normalised by its own coincidence count. Reference: the same
  rule at equal weight (unconditioned source, which is uniform by Liouville, CRY-2045). Report $\Delta S = S_{\rm day} -
  S_{\rm eq}$, coincidence-normalised marginals $P(x\mid a,b)$, $P(y\mid a,b)$ against the far setting, singles and
  coincidence rates per setting pair.
- Sorkin (3): three paths with flight times $\ell + d_s$, the gate (S1) once at the detector after the paths merge,
  (S2) as an amplitude factor $\sqrt{R_s}$ per path, (S3) as a mixture over the open paths' gates times $|\sum\psi|^2$.

## Predicted (written before any computation)

Brief's (55 %): the departure multiplies the coincidence rate by a factor of $\ell_A, \ell_B$ only, cancels in
normalised S and Sorkin's $\kappa$, no signalling; risk (45 %): a turn that permutes roots makes the factor depend on
the setting and $\Delta S \sim \varepsilon$.

Mine:
- P1 (M1, 95 %): $\Delta S = 0$ exactly and normalised marginals exactly 1/2 under BOTH readings (i) and (ii): the marks
  come from the amplitude and the hidden part only gates whether a reading happens; a gate that does not see the
  outcome cancels in every normalised quantity, setting-dependent or not.
- P2 (M1 rates): (i) coincidence rate a function of $(\ell_A, \ell_B)$ only (certain); (ii-c) day-averaged rates exactly
  setting-independent ($g W^\ell = W^{\ell+j}$ is a shift of the day, which the average removes) (85 %); (ii-n) also
  exactly setting-independent day-averaged ($nW^\ell = W^{k\ell}n$, $n\theta = \theta$) (75 %); (ii-4), (ii-g):
  single-wing rates depend on the own setting by several to tens of per cent (65 %); singles never depend on the far
  setting (certain: the gate is local).
- P3 (M2, 60 %): here the departure DOES reach S even under reading (i), because the day law tilts the weight inside the
  fibres and this rule's marks use the position inside the fibre: random orders give mean $\Delta S \approx 0$ with a
  spread of $10^{-3}$ to $10^{-2}$ (day-averaged), the aligned order a few $10^{-2}$; signalling only at $b'$ under (i)
  (where $a\cdot b' \ne a'\cdot b'$). The tilt inside a fibre is NOT the 0.61 % (that is its shadow on the fire rate):
  I expect a TV of several per cent day-averaged and of order one at fixed $\ell$.
- P4 (Sorkin, 80 %): $\kappa = 0$ exactly under (S1) and (S2) for every $\ell$, and under (S3) after the day average;
  (S3) at fixed $\ell$ gives $\kappa \ne 0$ of order the day law's swing.

## Runtime

`run.py` -> `out.txt`, `results.json`: 11.7 s, one process, peak footprint 83 MB (`time.err`).

## Results

Marks: [exact] integer counts over all 240 x 240 root pairs, Fractions, or sympy; [computed] floats over the same
exact counts; [reading] interpretation.

### (0) Check and a new number: the raw reading rate [exact]

The law of the two wings' roots after a firing source and flights $\ell_A, \ell_B$ is, in closed form,
$$L_{\ell_A\ell_B}(v_A, v_B) \propto \big[\langle W^{-\ell_A}v_A,\theta\rangle\,\langle W^{-\ell_B}v_B,\theta\rangle = -1\big],$$
and over independent uniform flights $\bar L(v_A,v_B) = n_+(v_A)n_-(v_B) + n_-(v_A)n_+(v_B)$, $n_\pm(v)$ = ticks of
the day at which $v$'s bit is $\pm1$. Its single-wing marginal reproduces CRY-2056 exactly (the five values against
$P_{\rm eq}$ by $\gcd(\ell,30)$, day mean $16/2623$). New: the RAW reading rate (fires with a fresh partner, against
the unconditioned $112/240 \cdot 56/240$) takes only three values,
$$R(\ell) = \tfrac{15}{14}\ (\gcd = 1, 6, 10, 15),\qquad \tfrac{45}{49}\ (\gcd = 2, 3, 5),\qquad \tfrac{15}{7}\ (\gcd = 30),
\qquad \bar R = \tfrac{29}{28} = 1.0357 .$$
The $P_{\rm eq}$-relative departure of CRY-2056 separates 1 from 6 (and 2 from 3) only through the shift of classes;
the raw rate does not.

### (1) M1: the modem's marks, the hidden part gates the reading [exact]

For ANY gates $C_\ell(a,b) \ge 0$ (any reading of the turn, any flights), pooled:
$$E(a,b) = \frac{\sum_\ell C_\ell(a,b)\sum_{xy} xy\,(1 - xy\,a\cdot b)/4}{\sum_\ell C_\ell(a,b)\sum_{xy}(1 - xy\,a\cdot b)/4} = -a\cdot b,
\qquad P(x\mid a,b) = P(y\mid a,b) = \tfrac12,\qquad S = 2\sqrt2 \ \text{exactly.}$$
So $\Delta S = 0$ and coincidence-normalised signalling $= 0$, under (i) and under every (ii). Singles of a wing
never depend on the far setting (checked: 0 in every assignment): the gate is local.

Coincidence rates (against the unconditioned source):

| reading of the turn | coincidence factor | setting dependence |
|---|---|---|
| (i) amplitude only | fixed flights: $(\tfrac{15}{14})^2$ ... $(\tfrac{15}{7})^2$, product of the two wings' $R(\ell)$; day mean $\tfrac{841}{784} = (\tfrac{29}{28})^2$ | none [exact] |
| (i), fixed arm difference $d = \ell_B - \ell_A$ | $1.0636$ to $1.1206$ by $d$ | none |
| (ii-c) $W^j$ (50 assignments) | day mean $841/784$ | none in the day mean [exact]; at fixed flights a setting is a shift of the flight by $j$ (checked) |
| (ii-n) the 8 $\theta$-fixing normaliser elements (all $8^4$) | $841/784$ | none [exact] |
| (ii-4) $C_4^j$ (all $4^4$) | singles $1.0357$ ($j = 0, 2, 3$), $0.9949$ ($j = 1$) | coincidences up to 8.3 % apart between setting pairs |
| (ii-g) random W(E8) (40) | singles 0.949 to 1.071 | coincidences up to 14 % apart (median 5.1 %) |

So the brief's mechanism holds in M1, and more strongly: even where the rate depends on the settings it cancels,
because the gate does not see the outcome.

### (2) M2: CRY-2046's index-range rule on the hidden pair [exact / computed]

Readable fibres $X_f$ (fibre $\cap$ S112) have 1 to 14 roots; the rule on them, at EQUAL weight, already gives
$$S_{\rm eq} = 2.86990\quad(E = 0.72226 \text{ at } a\cdot b = -1/\sqrt2,\ -0.70313 \text{ at } +1/\sqrt2),$$
$0.042$ above Tsirelson: rounding $n_{++} = \mathrm{round}(N(1-c)/4)$ on small $N$ (CRY-2046 saw $N = 9$ give 3.33).
The day law's tilt inside class pairs (TV, given both readings) is $0.025$ in the day mean and $0.38$ to $0.85$ at fixed
flights; class-pair weights move by TV $0.062$. Under (i):

| order inside a fibre | $\Delta S$ (day mean) | signalling (max over the four) |
|---|---|---|
| natural (root index) | $+615/47096 = +0.01306$ | 0 |
| aligned (sorted by the tilt, either way) | $+0.02204$ | $0.0161$ at $b'$ |
| 200 random orders | mean $+0.0112$, sd $0.0154$, range $-0.028$ to $+0.035$ | mean $0.0056$, max $0.021$ |
| class-pair reweighting only (uniform inside) | $+0.0093$ (the rounding part) | — |

Fixed flights (timed source, natural order): $\Delta S$ from $-0.77$ to $+0.61$; fixed arm difference $d$: $-0.053$
to $+0.069$. Under (ii): $W^j$ and $\theta$-fixing normaliser elements give exactly the (i) value ($+0.01306$);
$C_4$'s 45-degree map $-0.0100$; six random W(E8) assignments $-0.046$ to $+0.044$, signalling $\le 1.2\times10^{-3}$.

### (3) Sorkin [computed, floats at $10^{-16}$]

(S1) one gate at the detector after the paths merge, (S2) a gate $\sqrt{R}$ on each path's amplitude: $\kappa = 0$ at
every $\ell$ (S1: a common factor; S2: squares of a sum, CRY-161's identity). (S3) a mixture of the open paths' gates
times $|\sum\psi|^2$: $|\kappa|$ up to $0.18$ at fixed $\ell$, and $\kappa = 0$ for the day-pooled counts (each
path's gate averages to $\bar R$ over the day, whatever its offset).

### (4) Verdict against the data [reading; experimental numbers from memory]

- **M1 (the modem's marks, run 2220's reading: one detector meeting reads both outcomes):** $\Delta S = 0$ exactly,
  signalling 0 exactly, under every reading of the turn. The departure is a gate on whether a reading happens: a rate
  factor $(29/28)^2$ on coincidences in the day mean, setting-independent under (i), (ii-c), (ii-n). No conflict with
  Poh et al. 2015 ($S = 2.82759 \pm 0.00051$), with no-signalling tests (about $10^{-3}$), or with Sorkin bounds
  ($10^{-2}$ to $10^{-3}$). CRY-2057's conflict was the bounds' worst case; the machine with the modem's marks does not
  reach it.
- **M2 (marks from the position inside the fibre):** excluded by the data before the day law enters ($S_{\rm eq} -
  2\sqrt2 = +0.042$, about 80 sigma from Poh); the day law adds $\Delta S \approx +0.013$ (natural order; $\pm 0.015$
  over orders) and up to $0.02$ of one-way signalling: about 9 times Poh's 3-sigma room and above no-signalling bounds.
  So a joint rule that reads the hidden position inside the readable fibre is ruled out twice; the hidden part may
  gate a reading, not mark it.
- **Neck-out (M1, if a turn permutes roots by a general W(E8) element, e.g. $C_4$):** the singles rate of a wing
  depends on its own setting by $-0.5$ to $+7$ per cent of the unconditioned rate ($C_4$: $0.9949$ against $1.0357$),
  never on the far one; normalised S untouched. Whether polariser-angle-flat singles in experiments bound this is not
  checked (no source at hand). Under (i), (ii-c), (ii-n): flat, exactly.

## Predictions: held or failed

- Brief's (55 %): HELD for M1, and stronger than stated: the rate factor depends on $(\ell_A,\ell_B)$ only under (i)
  and in the day mean under (ii-c, ii-n); under (ii-4, ii-g) it does depend on the settings and STILL cancels. The
  brief's risk (45 %, $\Delta S \sim \varepsilon$ when a turn permutes roots) did not occur in M1; it occurs in M2,
  and there under (i) as well: what decides is whether the marks read the hidden position, not how the turn acts.
- P1 (M1 exact cancellation under both readings): HELD.
- P2: (i) HELD; (ii-c) HELD (exactly 0 spread); (ii-n) HELD (0 over all $8^4$); (ii-4, ii-g) singles depend on the
  own setting by "several to tens of per cent": HELD in part (up to 7 per cent; coincidences up to 14 per cent apart);
  singles independent of the far setting: HELD.
- P3 (M2): departure reaches S under (i): HELD; random orders' mean $\approx 0$: FAILED ($+0.011$, carried by the
  class-pair reweighting on rounded small fibres, $+0.0093$); spread $10^{-3}$ to $10^{-2}$: HELD at the top
  ($0.015$); aligned "a few $10^{-2}$": $0.022$, HELD; signalling only at $b'$ under (i): HELD for the aligned order;
  TV inside fibres several per cent in the day mean (2.5 %) and of order one at fixed flights (0.38 to 0.85): HELD.
  NOT predicted: the rule on readable fibres overshoots Tsirelson by 0.042 at equal weight.
- P4 (Sorkin): HELD.

## Slips

- `positions(kind, tilt)` for the aligned orders sorts by A's marginal tilt only (a heuristic, not the true maximum
  over orders); both directions give the same $|\Delta S|$. The random orders' sampling is one seed (200 orders).
- The M2 per-flight scan prints the unweighted mean over 900 flight pairs ($+0.0114$); the pooled value is the day-mean
  row ($+0.0131$), weighted by coincidences. Labelled in `out.txt` in a clumsy way; no number misread.
- None in the machine; the check (0) reproduced CRY-2056's five values and $16/2623$ exactly.

## Limits

- The source, flight and detector are run 2231's lab model (put in): a firing meeting, flights meeting nobody,
  a reading = the first meeting fires, flights uniform mod 30 and independent (fixed arm differences reported too).
- The amplitude part (P3's singlet, run 2220) and the hidden part (roots) are joined by hand: nothing derives that
  the source's link-0 firing is the singlet's event, nor which W(E8) element a setting is. Reading (ii) is sampled
  ($W^j$, the 8 $\theta$-fixing normaliser elements, $C_4$, 40 random elements), not exhausted.
- M2 is CRY-2046's constructed rule on readable fibres only; on larger hidden sets (two days' ripples, CRY-2046's
  810,000) the equal-weight rounding vanishes, the within-fibre tilt of the day law there is not computed.
- M1 assumes both outcomes are read at ONE detector meeting (run 2220 N). If the two outcomes were two separate
  meetings whose roots differ by a Weyl element (two ports), the gate would see the outcome and S would move; not
  modelled (with the port flip $-1 \in W(E8)$ nothing changes, since $|\langle -r,\theta\rangle| = |\langle r,\theta\rangle|$).
- Sorkin: three gate readings, two phase choices; floats.
- Not Lean (the M1 identity is a two-line algebra; the rates are finite sums, candidates for `decide`); no hostile read.

## What is put in

Run 2231's lab model (source, flight, detector, uniform flights); the join of the amplitude chain (run 2220) to the
roots; reading (i) or a choice of W(E8) element per setting under (ii); for M2 the order inside a fibre (CRY-2046's
put-in); for Sorkin the gate reading.

## What is new relative to which record

- CRY-2057: answered for the machine with the modem's marks: the day law is a gate on readings, and it cancels
  EXACTLY in normalised S and in the marginals, whatever the turn does to the root; the worst-case conflict
  ($|\Delta S| \le 7.1\times10^{-3}$) is not reached. Coincidence factor $(29/28)^2$ day mean.
- CRY-2056: the raw reading rate takes three values ($15/14$, $45/49$, $15/7$; day mean $29/28$); coincidences
  factorise in the day mean.
- CRY-2046 / CRY-2045: its joint rule restricted to readable roots overshoots Tsirelson by 0.042 at equal weight and
  moves by $\sim 10^{-2}$ under the day law with up to $0.02$ signalling: the data exclude a rule that marks by the
  hidden position on these fibres; the bound $1.17\varepsilon$ is not the relevant scale there either (the within-fibre
  TV is 2.5 %, not 0.61 %).
- CRY-161 / QUA-086: Sorkin's $\kappa$ is 0 under the day law for a gate at the detector or on amplitudes, and for
  day-pooled counts in every reading tried.
- CRY-2051: the tick's centraliser and the $\theta$-fixing normaliser are the setting turns that keep every rate flat
  in the day mean (exactly); a general W(E8) setting would make singles depend on the own setting by per cents.