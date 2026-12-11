# Run 1998: the two light-cone numbers of a root above E8: the invariant mu^2 and the rapidity y (7 Dec 2026 wave)

Exact: integer matrices; elements of $\mathbb{Q}(\lambda_n)$ as integer vectors modulo the Salem factor (run 1996's code, with the
automorphism $\sigma:\lambda\to1/\lambda$ added); digits (mpmath, 70) for display and pre-screens only; every statement called exact
was tested in integers. `src/python/physics/` read-only. 45 s.
Files: `predictions.md` (closed before the computation), `run.py`, `out.txt` (1412 lines), `results.json`,
`predicted_ratios.json` (the 4040 predicted triples of section 4, written before the measured files are opened), `draft_record.json`.
Storeys 12, 13, 14, 38 (18 and 25 for the mirror reading). Orders: `c` (run 1996's $c_n$: the tick in the standard order, then
$s_{10}..s_n$), `c'` (tick, then $s_n..s_{10}$), `b` (links first), `lit` ($s_n$ first .. $s_1$ last), `bip` (bipartite); at E38 `c`, `c'`.
Labels: both, said at each statement. Side: mixed (a turn above the stack), a probe, as run 1996.

The hypothesis under test was written down by the coordinator before any numbers: $a = k_+u_+ + k_-u_- + a_\perp$;
$\mu^2(a) = 2k_+k_-\langle u_+,u_-\rangle = 2 - |a_\perp|^2$ (no turn changes it); $y(a) = \tfrac12\ln|k_+/k_-|$ (a turn adds $\ln\lambda_n$);
H: mass ratios are $e^{y_i - y_j}$.

## Searched first
`registry.py find` and `seen.py`: 'rapidity turn', 'light-cone root', 'k minus contracting', 'turns later frame': 0 records, 0 lines each.
'rapidity': 60 records, all on the old map (BOD-002, BOD-003, BOD-069 to 072, BOT-133: the rapidity of two amounts on a line), none on
the turn above E8. 'contracting eigenvector': 0 records, one line in run 1877's notes. 'boost invariant': EIN-131, CRY-078 (proper time
$-2lf$ on two null links is the boost's invariant, Lean), CRY-1052.
On file and built on: CRY-1760 ($k_+$, the bits formula, the $e^c$ ladder, the $\lambda^{n-3}$ steps), CRY-1206, 1242, 1277, CRY-295,
CRY-1759 (storeys; the five $e^c$ at storeys 4 to 8), CRY-1705, 1734, 1741, 1744 (frames, rapidities of frames), CRY-1755.
NOT on file: $k_-$, $\mu^2$, $y$ of the roots; the reversal; the state m turns later and its frame.

## Set-up
As run 1996: $u_\pm$ have coordinate 1 on the link $n_1$; $k_+(a) = (\Pi_\lambda a)_{n_1} = \mathrm{num}(a)/D$ in $\mathbb{Q}(\lambda_n)$.
With this normalisation $\langle u_+,u_-\rangle\neq1$ ($-12.2005$ at E12), so $\mu^2 = 2k_+k_-\langle u_+,u_-\rangle$ is used (free of the
normalisation). Sign: the form has signature $(n-1,1)$; $\mu^2<0$ is a time-like part in the plane of $u_\pm$.
$y$ is fixed up to one constant per storey; differences inside a storey are free of it.

## Results. STRUCTURE first; READING marked

### 1. k-, mu^2, y on the 240 roots
**k- is the conjugate of k+.** $k_-(a) = \sigma(k_+(a))$, so CRY-1760's formula holds at $1/\lambda$ (exact, 240 roots, every storey):
$$(\lambda^{-30}-1)\,k_-(a) = \sigma(\kappa)\sum_{t=1}^{30}\lambda^{-(30-t)}g_t(a).$$
As series (checked to $10^{-70}$): 
$$k_+(a) = \kappa\sum_{t\ge1}\lambda^{-t}g_t(a)\ \ \text{(the bits to come)},\qquad k_-(a) = -\sigma(\kappa)\sum_{s\ge0}\lambda^{-s}g_{-s}(a)\ \ \text{(the bits behind)}.$$
($\kappa$ = 0.198477, $\sigma(\kappa)$ = 0.315718 at E12.) So $y$ compares a root's future with its past, each discounted by $\lambda$ a tick.

**The reversal exists inside E8** (order `c`; NEW). The map $R$ on roots with $g_t(Ra) = \pm g_{1-t}(a)$ is a permutation of the 240
roots, an isometry of E8 and an involution (every one of the 60 pairs (shift, sign) gives a root map; only the shift 1 exchanges $k_+$ and $k_-$ exactly):
$$k_+(Ra) = c_0\,k_-(a)\ \text{with one } c_0 \text{ for all roots},\qquad \mu^2(Ra) = \mu^2(a),\qquad y(Ra) + y(a) = -(n-9)\ln\lambda_n$$
($-3, -4, -5, -29$ turns at n = 12, 13, 14, 38; exact). With the sign + it keeps the tick's kind (up to conjugation) on 240 of 240 roots
and the place set on 80; in the older labels it mixes the copies and matter with non-matter. $Ra = a$ on 8 roots, $Ra = -a$ on 8.
So $y$ has a natural zero: $y_{\rm sym} = y + \tfrac{n-9}{2}\ln\lambda_n$, with $y_{\rm sym}(Ra) = -y_{\rm sym}(a)$.
In all five orders the multiset of $y$ is symmetric about its middle (to $10^{-67}$).

**mu^2.** Exact: $\mu^2(a) = 2\langle a,\Pi_\lambda a\rangle$ is fixed by $\sigma$ (it lies in $\mathbb{Q}(\lambda+1/\lambda)$); never rational on a root.
What it is a function of (order `c`):
$$\mu^2(a) = C_n\sum_{l=-29}^{29}A_l(a)\,\lambda^{l},\qquad A_l(a) = \sum_t g_t(a)g_{t+l}(a),\qquad C_n = \frac{2\langle u_+,u_-\rangle\,\kappa\,\sigma(\kappa)}{(\lambda^{30}-1)(\lambda^{-30}-1)}$$
($C_{12}$ = 0.00145011786): **the autocorrelation of the day's thirty bits (cut at t = 1), read at $\lambda$**; on E8 it is the product of
two linear forms $\langle a,\ell\rangle\langle a,\sigma\ell\rangle$ (rank two). 36 distinct autocorrelations, 32 distinct $\mu^2$ at E12.
Numbers (the same in all five orders as a multiset; root by root the same in `c`, `c'`, `b` and different in `lit`, `bip`):

| storey | distinct | time-like | space-like | min | max | $y$ width |
|---|---|---|---|---|---|---|
| E12 | 32 | 112 | 128 | $-1.3773$ | $1.0162$ | 14 turns |
| E13 | 33 | 112 | 128 | $-1.5272$ | $0.9786$ | 15 |
| E14 | 35 | 112 | 128 | $-1.6165$ | $0.9486$ | 16 |
| E38 | 36 | 112 | 128 | $-1.7123$ | $0.8235$ | 40 |

$\sum_a\mu^2(a) = 120\times$(E8 share of $\langle u_+,u_-\rangle$) $= -8.903$ at E12 (by hand, agrees). $\mu^2$ is of order one, both signs, no zero.
It is NOT one value per kind, per generation or per (kind, generation) in the older labels (16 of 32 classes have one value), and not per
kind, per place or per (kind, place) in the tick's labels (15 of 74). Signs by older copy 1..4 (time-like, space-like) at E12:
(4,12), (7,9), (8,8), (12,4); by tick kind: W, gluons, the 20 singlets all time-like; $e^c$ and X all space-like; Q 20/10; L 6/14;
$d^c$ 14/16; $u^c$ 2/13. It depends on where the day is cut: $\mu^2(Wa) = \mu^2(a)$ exactly on 144 of 240 roots.

**The width of y is exactly n + 2 turns** (14, 15, 16, 40), in all five orders: $y_{\rm sym}\in[-\tfrac{n+2}{2},\tfrac{n+2}{2}]$ turns.
**y is an exact whole or half number of turns on most roots** (tested in $\mathbb{Q}(\lambda)$, relative to the symmetric zero): 164 of 240
at E12, 208 at E13, 156 at E14, 156 at E38; no quarter values. 16 roots at 0, 14 each at $\pm\tfrac12$. At E38 the spectrum splits:
180 roots in a central band $|y_{\rm sym}|\le3.31$ turns and 30 + 30 roots at $\pm(16..20)$ turns, around $\pm\tfrac{n-3}{2}$ = 17.5:
these are the 30 roots whose bit polynomial the plastic factor divides (CRY-1760) and their reversals; their $\mu^2$ goes to zero with
the storey ($e^c$ of the older labels: $1.4\times10^{-5}$ at E38).

### 2. y by kind and generation
**Older labels (order `c`).** $dy$ between copies is not the same for the 16 states (16 different triples). But, NOT predicted:
**six of the sixteen states step by exactly half a turn per copy over copies 1, 2, 3 (storeys 6, 7, 8)**:
$$y(\text{copy }2) - y(\text{copy }1) = y(\text{copy }3) - y(\text{copy }2) = -\tfrac12\ln\lambda_n\quad\text{for } e,\ e^c,\ \nu^c,\ u(1,0),\ u^c(-1,0),\ d(0,-1),$$
exact at n = 12, 13, 14, 38 (at E13 a seventh state, $u(-1,1)$, steps by a whole turn). $\mu^2$ changes along these ladders
(e: 1.0162, 0.7473, 0.5366), so $k_+$ itself is not a power of $\lambda$ there: run 1996's test on $k_+$ could not see it.
Copy 4 does not continue any of them. As a ratio it is $\lambda^{1/2}$ = 1.123 a generation.
Spread of $y$ over copies 1, 2, 3 of one state: 1.0 to 6.5 turns at E12 (median 2.5); E38: 0.8 to 19.5.
Order: `c'`, `b` identical; `lit`: six states with $+\tfrac12$ (a different six: $d(0,-1)$, $e^c$, $\nu$, $\nu^c$, $u(1,0)$, $u^c(0,1)$);
`bip`: none (E12, E14), one (E13). So the half-turn ladder is a property of orders that go up the chain node by node, not of the class.

**Tick's labels (order `c`).** Exact whole or half steps place -> next place: 104 of 220 at E12 (by turns: 1: 20, $-\tfrac32$: 20,
$n-3$ = 9: 20, $-\tfrac{11}2$: 8, $-3$: 8, $-4$: 6, others 22); CRY-1760 had 42 exact steps in $k_+$: the others are steps where the ratio
of the $k_+$ is $\lambda^r$ times a number of $\mathbb{Q}(\lambda+1/\lambda)$. Spread over the five places of one state: 2 to 12
turns, median 9 (E12); E38: median 19.5, max 38. Only 2 of 44 states ($e^c$ and its opposite) have one $\mu^2$ on all five places.

**$e^c$: exact relation of storey, place and power** (order `c`, every storey; joins CRY-1759 and CRY-1760):
the $e^c$ of storey s (s = 4, 5, 6, 7, 8; places 3, 2, 1, X, 4) has its one bit in five at $t_0 = s - 3$, so
$$k_+ = \varepsilon\,\frac{\kappa\,\lambda^{8-s}}{\lambda^5-1},\qquad y(s) = y(4) - (s-4)\ln\lambda_n,\qquad \mu^2(e^c) = \frac{2\langle u_+,u_-\rangle\kappa\,\sigma(\kappa)}{(\lambda^5-1)(\lambda^{-5}-1)}$$
= 1.01619, 0.97864, 0.94861, 0.82351 at n = 12, 13, 14, 38: **one turn down per storey up, one $\mu^2$, and it is the largest $\mu^2$ of all 240
roots: the five $e^c$ are the most space-like roots.** In `lit` and `bip` the five $e^c$ have five different $\mu^2$ and no ladder: the
ladder belongs to the orders whose E8 part is the standard tick (the tick's labels are that tick's).
Other kinds: the 20 singlets step by 1 and $-\tfrac32$ turns ($\mu^2$ in two values); $u^c$ by $-\tfrac32$, $-3$; no other kind has a
uniform step, and for no kind but $e^c$ is the storey a function of the place.
All roots by storey (E12, `c`, n_1 normalisation, turns): the largest $y$ at storeys 4, 5, 6, 7 is 5.5, 5.0, 4.5, 4.0 (half a turn a
storey) and the smallest at storeys 4 to 8 is $-4.5,\dots,-8.5$ (one turn a storey).

### 3. The same state m turns later
$v_m = c^m a$, integers, m = 0..60, all 240 roots, orders `c`, `c'`, `bip` at E12, E13, E14.
- **The E8 part of $v_m$ is $W^m a$ only at first**: on 240, 240, 126, 72, 40, 20 roots at m = 0..5 and on none from m = 10 (order `c`;
  126 = the roots with $g_1 = 0$): a fed link feeds E8 back. (`bip`: 2 roots at m = 1.) CRY-1760's reading 'the same root m turns later
  is $W^m a$ + link content' holds only while no bit has been fed.
- **Closed form of the link part** (four links at E12):
  $$l(m) = k_+\lambda^m\,(1,\lambda,\lambda^2,\lambda^3) + k_-\lambda^{-m}\,(1,\lambda^{-1},\lambda^{-2},\lambda^{-3}) + p(m),\qquad |p(m)|\le1.37\ (m\le60),$$
  $p$ quasi-periodic (the eight Salem conjugates on the unit circle and $\Phi_3$, period 3, at E12).
- **$m^2$ of the frame grows as $\lambda^{2m}$**; it is not $\mu^2$ plus oscillation:
  $$m^2_{\rm link}(m) = T^2 - \textstyle\sum l_i^2 \to k_+^2\,A\,\lambda^{2m},\qquad A = 2\sum_{i<j}\lambda^{i+j} = |(u_+)_{E_8}|^2 = 25.1722\ (E12,\ c),$$
  relative deviation $7.8\times10^{-5}$ at m = 60 over 240 roots (min 2.2e8, max 1.6e12 against $|\mu^2|\le1.38$). With the E8 part read through
  the day-sum frame (CRY-1512) and added: the same growth, $A_F$ = 1590.9, time-like. The link part is time-like on 0, 0, 58, 98, 128,
  198, 238, 240 roots at m = 0, 1, 2, 3, 5, 10, 20, 30; the whole frame on 182 at m = 0 and on all 240 from m = 30.
- **Ratios between two roots tend to $(k_+(a)/k_+(b))^2$, not to $e^{2(y_a-y_b)}$** (sample: 125.096 against 125.096 and 10.18).
- All frames tend to one direction $(1,\lambda,\lambda^2,\lambda^3)$: speed 0.1484 of light against the observer's time at E12
  (tanh$^2$ = 0.022009); 0.172 at E13, 0.192 at E14 (more links).
- What does not change: $\langle v_m,v_m\rangle = 2$, $\mu^2$; and $y(v_m) = y(a) + m\ln\lambda$ exactly.
So 'mass grows along the turn' is a FACT of the frame on the links (a factor $\lambda$ a turn in $m$), and what sets the size between two
states in that reading is $k_+$ alone (CRY-1760's quantity), not $y$.

### 4. H as a guide (after 1 to 3; nothing fitted)
Predicted first: for every storey (12, 13, 14, 38), order, labelling and state, the three generations sorted by $y$, $r_1 = e^{y_{mid}-y_{low}}$,
$r_2 = e^{y_{high}-y_{mid}}$: older labels copies (1,2,3) and the three other triples of the four copies; tick's labels all ten triples of
the five places; charged lepton (e, $e^c$; L($-\tfrac12$), $e^c$), up, down, left and right, each colour: 4040 triples
(`predicted_ratios.json`). Measured (`sims/run1926/pdg`, errors from the files; quark masses at their own scales):
$\mu/e$ = 206.768, $\tau/\mu$ = 16.8177(8); c/u = 589(19), t/c = 135.6(5); s/d = 19.77(33), b/s = 45.06(35).

**H FAILS: 0 of 4040 triples pass (both ratios within 3 errors).** At E12, E13, E14 no triple even reaches the measured whole spread:
E12 `c`, older, copies (1,2,3): lepton $(r_1,r_2)$ = (1.123, 1.123) for e and for $e^c$; up 1.12 to 3.19; down 1.12 to 2.84;
the largest heaviest/lightest of any triple at E12 is 25.8 (`bip`, up). At E38 the spreads are large enough (up to 4.4e4, through the
$\lambda^{n-3}$ satellites) but no triple matches: closest lepton (240.6, 78.1), down (78.1, 240.6), up (261.9, 71.8), distances 0.8 to 1.7
in ln. $y$ depends on the colour of a quark (three colours, three different pairs), so H is not even colour-blind.
Mirror reading (stated beforehand: copy 1 at E18, copy 2 at E25, copies 3, 4 at E38, n_1 normalisation): 0 of 28; e (7.21, 3.15), $e^c$
(1.148, 1.124). With the symmetric zero ($+\tfrac{N-9}{2}$ turns at each storey; NOT stated beforehand, so only noted) the mirror values of e
are 0, $-\tfrac12$, $-1$ turns: the half-turn ladder again, read at three storeys; the larger numbers of the n_1 normalisation were its constant.

**Which ingredient is missing.** (i) Inside one storey the E8 roots span only n + 2 turns of $y$, and three generations of one state a
few turns: the size is not there. (ii) $y$ needs a zero and a storey per state; the reversal gives the zero, nothing gives the storey.
(iii) H's analogy with the shedding rule $m_A/m_B = e^\eta$ (CRY-1705, CRY-1744) uses the rapidity BETWEEN two frames of one form; here
$e^{y_i-y_j}$ is a ratio of light-cone coordinates of two roots with different $\mu^2$, and section 3 shows the frame's size follows $k_+$,
not $y$. A mass rule would have to say how many turns apart two states sit (a count of turns, m), not which root they are.

## Predictions
Held: 1 ($k_-$ = conjugate, both series; $\mu^2$ order one, both signs, not a function of kind, generation or place, none rational; the
reversal exists for `c`); 2 ($e^c$ one turn a place with one $\mu^2$; the $\lambda^{n-3}$ steps exact in $y$); 3 (E8 part is $W^m a$ for all roots
only at m = 1; $\lambda^{2m}$ growth with the stated coefficient; ratios to $(k_+)^2$); 4 (H fails in every form).
**FAILED or missed:**
- 1: I guessed 60 to 120 distinct $\mu^2$; there are 32 to 36. I did not expect the multiset of $\mu^2$ to be the same in all five orders, nor
  the 112/128 split to be the same at every storey.
- 2: 'older labels: not whole or simple': wrong for 6 of 16 states, which step by exactly half a turn a copy. 'A handful more exact
  steps' in the tick's labels: wrong, 104 of 220 are exact, and most roots have $y$ itself an exact whole or half number of turns.
- 2: I guessed the $e^c$ power is not simple in the storey; it is exactly one turn a storey ($t_0 = s - 3$).
- Not predicted: the width n + 2; the split of the spectrum at E38 into a band and two satellites at $\pm\tfrac{n-3}2$; that $e^c$ has the
  largest $\mu^2$; that the mirror reading's numbers are the normalisation constant.

## Slips
- The line 'sum of mu^2 ... (= 60 x 2 x 2/8 ...)' in `out.txt` carries a wrong aside; the right statement is
  $\sum_a\mu^2(a) = 120\times$(E8 share of $\langle u_+,u_-\rangle$) (the printed ratio $-0.0742$ is that share).
- `run.py` was run twice: after the first run I added section 2b (the symmetric zero), the count of equal half steps and the mirror
  values in the symmetric zero. No number of the first run changed. The mirror values in the symmetric zero were therefore seen after the
  measured values and are not part of the test of H.
- In section 3 the remainder $p(m)$ is bounded by digits, not by a proof.

## Limits
- Orders: five, of which `c`, `c'`, `b` agree on E8 (they differ by maps of the links). What survives `lit` and `bip`: the multiset of
  $\mu^2$, the 112/128 split, the width n + 2, the symmetry of $y$, the $\lambda^{2m}$ growth. What does not: which root has which value,
  the $e^c$ ladder, the half-turn ladder (kept with the other sign in `lit`, lost in `bip`). The reversal was looked for through the bits
  and so only for `c`.
- Why six states step by half a turn, why the width is n + 2, and which sub-system the 16 roots with $Ra = \pm a$ are: not chased.
- 'Three generations' in the tick's labels: all triples of the five places; five minus two was not singled out.
- Nothing says a mass is $e^y$, $k_+$ or $\mu^2$. No Lean.

## New relative to which record
- CRY-1760 ($k_+$ only): $k_-$ and its series; the reversal $R$ in E8 and the symmetric zero; $\mu^2$ as the bits' autocorrelation and its
  table; $y$ whole or half on most roots; the half-turn ladder over the older copies (invisible in $k_+$); the width n + 2; the satellites;
  the correction that the E8 part of $c^m a$ is $W^m a$ only until a link is fed; the frame m turns later.
- CRY-1759 (the five $e^c$ at storeys 4 to 8): $t_0 = s - 3$, one turn a storey, one $\mu^2$, the largest.
- CRY-1705, CRY-1744 (rapidities of frames, $m_A/m_B = e^\eta$): the analogue for the turn above E8 tested and failed as a mass rule.
- CRY-295, CRY-1206: the multiset of $\mu^2$ is a class property of the five orders (they found order-dependent signs by copy).

## STRUCTURE and READING
STRUCTURE: sections 1 to 3. A root above E8 has a future ($k_+$) and a past ($k_-$); their product is the autocorrelation of its day and
no turn changes it; their ratio is a position along the turn, mostly whole or half turns, spanning n + 2 turns, mirrored by a reversal
that lives in E8; the frame of the turned state grows as $\lambda^m$ with coefficient $k_+$.
READING (mine, not claimed): $y$ is WHERE a root sits along the turn, not how heavy it is. The half turn a generation in six older
states and the turn a storey for $e^c$ say the generation is a position along the turn of about one step, as CRY-1759 said the storey is
the generation. $\mu^2$ is not a mass either: it is order one, of both signs, and a function of the day's cut. H in the form given is
ruled out as a guide by the sizes at E12 to E14, and at E38 by the pattern.

## Next (one computation)
The half-turn ladder: for the six states, the exact number $\rho = k_+(\text{copy }2)/k_+(\text{copy }1)$ with $\rho/\sigma(\rho) = \pm\lambda^{-1}$
(a factor of the form $(1+\lambda^{-1})\times$real is the guess): find it, and whether the carrier roots $\alpha_7$, $\alpha_8$ (storeys 7, 8) act
on $y$ by half a turn for a stated set of roots; that would be the first exact statement tying a generation to a step along the turn.
