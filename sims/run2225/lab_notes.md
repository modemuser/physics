# run2225: the hidden shapes test: can CRY-1829's hidden ripples leave Born's Z0 standing? (10 Dec)

Written only inside `sims/run2225`. Words: chronon (here one
root of E8 carried by the tick), fibre (the roots a coarse reader cannot tell apart: one class (sigma, f)),
ripple (p3, p5, the hidden period-3 and period-5 parts of a chronon's bits), the tick W (8 x 8 integer, in
W(E8)), theta the highest root, s_theta the meeting's reflection.

## Searched first

`registry.py find` and `seen.py`, twice with different words: "hidden variable equal weight", "invariant
measure fibre", "ergodic hidden phase", "local hidden Bell bound": 0 records, 0 lines each. Second round:
"Z0", "normaliser tick", "Sorkin", "equal weight", "Weyl group centraliser": Z0 is CRY-2026 (envariance chain
Z0-Z3), CRY-2034 (Z0L reduced to Z0 + QUA-089 + continuity), CRY-2029/2030/2031; Sorkin: QUA-086 (a small
departure in three slits, open), QUA-124, QUA-125, CRY-161 (Lean: third-order term nought with squares).
Nothing on the centraliser or normaliser of the tick. Read in full: CRY-1829 and run 2149 (lab notes,
run.py, analysis2.py), CRY-2037 and run 2220 (lab notes), CRY-2041 (run 2223), QUA-088, QUA-089, BOT-308,
CRY-170 (Hall's bound). The brief's list (CRY-1828, 1826, 1824, 1556, CRY-097, CRY-100, QUA-093, QUA-120,
BOT-146) taken as read from the brief.

What is on file nearest: CRY-1829 assumed equal weight and measured a gas departing by up to 4.8 %; nothing
says whether the machine's dynamics keeps, makes, or breaks equal weight; nothing attaches the ripples to the
Bell chain.

## Tested (plan)

(A) Averaging. A1: is the plate's whole step (hop, tick, firing) a bijection of the finite configuration
space on a torus? If so the counting measure is invariant (Liouville) and its conditional on any one-tick
snapshot of positions and classes is equal weight on fibres. A2: the centraliser and normaliser of the tick
in W(E8), exactly (each element is fixed by the image of one root of a 30-ring); which of them keep the
reading (sigma, f) and theta; their orbits on the 21 fibres. A3: an ensemble of gases from a uniform start
(many seeds): the mean departure of fires from the equal-weight value must be 0 if A1 holds; its spread
against binomial (memory); first meetings of a pair against repeat meetings. A4: a gas from a biased start
(all chronons at one phase of their rings): does the bias relax (mixing) or stay?
(B) Bell. B1: on the machine's directions (run 2220's 26: axes, A3 roots, null directions) the largest
visibility v such that v times the singlet's correlations (-a.b) has a local model: an LP over deterministic
local strategies with exact column generation (the separation max_{s,t} s^T M t by enumeration). Any local
rule on the ripples (hidden values drawn independently of the settings) is such a mixture, so CHSH <= 2.
B2: a joint rule at the meeting (QUA-089), deterministic in (root A, root B, a, b), equal weight over the
product of fibres: its CHSH at run 2220's optimal quadruples, its error (finite fibres), its marginals.
(C) Departures: what a weight off equal does to the joint rule: the Born error and the signalling it
predicts, scaled to the gas's departure; against Bell and Born tests (from memory).

## Predicted (before any computation)

Side chat's: (B) the local rule caps at 2 on the machine (Bell); the joint rule at the meeting reaches
2 sqrt2 without signalling (consistent with QUA-089). Then (A) or the joint rule carries Z0. Coordinator's
guess: the normaliser of the tick acts transitively on most fibres, so equal weight is the measure the
machine's symmetry preserves (A for the 114 one-ring roots); the 126 two-ring roots are where a departure (C)
could live.

Mine:
- M1 (A1): the step is a bijection (the firing is an involution on configurations: after it the two bits
  are still opposite and +-1); so the uniform measure is invariant, exactly. 90 %.
- M2 (A2): the centraliser of W in W(E8) is {+-W^j}, order 60 (W is cyclic on Q^8: blocks 1, -1, zeta3,
  zeta5 each once, so the commutant is Q[W] and its lattice units are roots of unity). The part keeping
  (sigma, f) is <W^2>, order 15: transitive on the 14 one-ring fibres, not on the 7 others. 75 %.
  The normaliser realises every k prime to 30 (W looks like a Coxeter element of A4 x A2 x A1; S5 conjugates
  its 5-cycle to its square): order 480. 60 %. With the normaliser, the two-ring fibres (0, +-2), (+-1, +-3)
  become one orbit; (0, 0) does not (its pure period-3 and pure period-5 roots cannot mix: blocks are kept).
  65 %. Whether the ring-swapping elements keep theta (and so the firing law): no prediction.
- M3 (A3): the ensemble mean departure is 0 within errors; single histories are overdispersed (spread above
  binomial by a factor 2 to 6); repeat meetings of one pair lean to not firing (co-moving pairs that passed
  once pass again). 70 %.
- M4 (A4): a biased start relaxes partly through firings but does not reach equal weight in a dilute gas.
  50 %.
- M5 (B1): axes alone: v = 1 (the singlet on three perpendicular axes is local: three hidden signs);
  axes + A3: v < 1/sqrt2 (more settings, tighter than CHSH alone), about 0.69. 60 %.
- M6 (B2): the joint rule reaches 2 sqrt2 to within about 4/N (N = size of the hidden product), exact
  marginals 1/2; so Z0 for this rule is exactly equal weight over the meeting's hidden pairs.
- M7 (C): a weight off equal by total variation d moves P by up to d and signals by up to 2d; a gas-sized
  d of a few per cent is excluded by Bell tests near Tsirelson (Poh et al. 2015, S = 2.8276 +- 0.0005, from
  memory) unless it averages out over pairs; the ensemble mean is 0 (M3), so the surviving prediction is
  over-dispersion, not a shift of Born's numbers.

## Runtime

`run.py` -> `out.txt`, 77 s, one process. Exact integer matrices and Fractions for A1, A2, B2's counts; the gases,
the LP (scipy HiGHS) and C in floats.

## Results

Marks: [exact] = enumerated in integers or fractions; [computed] = floats or samples; [by hand]; [reading].

### (A) Averaging

**A1. Liouville on the plate [exact on samples; by hand in general].** One tick is hop, tick, firing. The firing
is an involution on configurations: if two alone on a pixel have bits $g_a = -g_b = \pm1$, after $s_\theta$ the bits
are $\langle s_\theta a,\theta\rangle = -g_a$, still opposite and $\pm1$, so the rule fires again and
$s_\theta^2 = 1$. Hence the step has the inverse "fire, untick, unhop" and is a bijection of the finite torus
configurations (3,000 random dense configurations, 296 firings: 0 failures; two chronons on a 3 x 3 torus, all
518,400 states at each link phase: injective). So the counting measure is invariant:
$$\mu_{t+1} = \mu_t\circ \mathrm{step}^{-1},\qquad \mu_0 = \text{uniform}\ \Rightarrow\ \mu_t = \text{uniform for all } t .$$
Uniform on $(\text{pixels}\times\text{roots})^n$ is a product, so positions and roots are independent at every
tick: conditioned on ANY one-tick snapshot of positions and classes (in particular "these two are alone on a pixel,
classes X, Y"), the two hidden roots are independent and uniform on their fibres, and the chance of firing is
exactly CRY-1829's
$$P(\text{fire}\mid X,Y,t) = \tfrac12\,(\omega_X\omega_Y - m_Xm_Y)$$
(which depends on t only through its parity: 0 exceptions over 21 x 21 x 30 [exact]). This is the mechanism "an
invariant measure, uniform on fibres": derived, exactly. What it needs: the start is uniform.

**A2. The tick's symmetry in W(E8) [exact].** Every element normalising $\langle W\rangle$ is fixed by the image of
one root whose eight images $r, Wr, \dots, W^7r$ are a basis (det -1); all 8 x 240 candidates tested.
- Centraliser $C(W) = \{\pm W^j\}$, order 60 (as predicted: $\mathbb Q^8$ is cyclic for W, blocks $1, -1, \zeta_3,
  \zeta_5$ once each).
- Normaliser: order 480, $nWn^{-1} = W^k$ for every $k \in (\mathbb Z/30)^\times$ (60 each).
- Keeping the reading $(\sigma, f)$ on every root: 120 elements (15 for each k). Each acts on bit sequences as an
  affine relabelling of the day, $g_t(na) = g_{k^{-1}t + 2j}(a)$ (checked for k = 7 on all roots); 8 of them
  (one per k) fix $\theta$.
- Orbits on fibres: the reading-keeping centraliser $\langle W^2\rangle$ is transitive on 14 fibres (114 roots,
  the one-ring ones); the reading-keeping normaliser (order 120) on 20 of 21 fibres (214 roots): it joins the two
  rings of $(0,\pm2)$ and $(\pm1,\pm3)$ by the Galois turn $p_5(t)\to p_5(kt)$. The fibre $(0,0)$ (26 roots) splits
  6 + 20: its pure period-3 and pure period-5 roots are in different orbits (blocks are kept).
- Acting diagonally (the same element on both chronons, one tick for all) the 8 theta-fixing elements keep every
  pair's day count of firings (sampled 35 x 48 pairs, both parities). Applied to ONE chronon only, the pair's
  firing count changes in 4,538 of 11,760 sampled cases. $s_\theta$ neither commutes with W nor normalises
  $\langle W\rangle$.
So the symmetry makes equal weight the natural measure on each fibre for a chronon alone (except the 6/20 split of
(0, 0)), but between two chronons it is a symmetry only diagonally: the relative phase of two chronons is not moved
by it, and nothing in the group fixes its weight.

**A3. Gases from a uniform start [computed].** Torus 24 (150 histories x 1,000 ticks) and torus 48 (100 x 1,000),
72 chronons, exactly two on a pixel; fires against $\sum P_{\rm eq}$ over the meetings:

| gas | all meetings | first meeting of a pair | repeat meetings | per-history $\langle z^2\rangle$ (all) |
|---|---|---|---|---|
| 24, 1,000 ticks x 150 | +0.42 % (z +1.15) | +56.3 % | -19.0 % | 2.34 |
| 48, 1,000 ticks x 100 | -0.94 % (z -1.10) | +57.3 % | -23.8 % | 2.49 |
| 24, 20,000 ticks x 4 | +0.65 % | +61.7 % | -1.8 % | 3.07 |
| 48, 20,000 ticks x 4 | -1.56 % | +63.0 % | -5.2 % | 10.74 |

The ensemble mean departure is 0 within errors, as A1 requires (the z's are inflated by the over-dispersion). Each
history is over-dispersed (mean square z 2.3 to 11 against 1 for independent draws): CRY-1829's +2.3 % and -4.8 %
are fluctuations of single histories, not a bias. Split by history, the weight is far from equal: a pair meeting
for the first time fires 56 to 63 % more than equal weight, a pair that has met before 2 to 24 % less; they cancel
in the total. Conditioning on the pair's own past selects its relative phase.

**A4/A5. A biased start does not relax [computed].** All chronons at phase 0 of their $W^2$-ring: departure
-61.5 % in ticks 0-30, -58.8, -58.2, -60.4, and -63.2 % in ticks 1,000-3,000 (60 histories; about 390 firings per
chronon). Within-class entropy of the hidden root 0.70 -> 1.89 bits (uniform start: 3.86 -> 3.89, of about 3.9);
35.9 % of same-class pairs still have identical bit sequences after 3,000 ticks (uniform start: 5.5 %).
Phase-locked chronons stay locked: one tick for all, and a firing is a function of the present root. Equal weight
is invariant but not an attractor.

**Verdict on (A): half.** Derived, exactly: equal weight is the machine's invariant measure (Liouville), uniform on
every fibre for every one-tick snapshot, and the reading-keeping normaliser (order 120) acts transitively on 20 of
21 fibres. Not derived: that the machine is IN that measure. The dynamics does not carry other weights to it (no
mixing; A4), and the symmetry does not fix the weight of two chronons' relative phase. Equal weight at the start is
Boltzmann's equal a priori weight: a put-in, counted once.

### (B) Bell

**B1. Local rules [exact bound; LP in floats].** For each hidden value $\lambda$ (the roots of A and B, their
$p_3, p_5$, $\sigma$, f) and $\pm1$ outcomes $A(\lambda, a)$, $B(\lambda, b)$,
$A(a)B(b) + A(a)B(b') + A(a')B(b) - A(a')B(b') \le 2$ (16 deterministic pairs); a weight on $\lambda$
independent of the settings is a mixture, so CHSH <= 2 for any local rule on the ripples, on any weight. Sharper,
the largest visibility v for which $v\,(-a\cdot b)$ has a local model on the machine's directions (LP over
deterministic strategies, exact separation by enumerating all $2^{m-1}$ sign vectors; lower and upper bound agree to
$10^{-6}$):

| directions | $v^*$ | singlet's max CHSH there | CHSH alone would give |
|---|---|---|---|
| 3 axes | 1 (local: three hidden signs) | 2 | 1 |
| 4 null directions | 1 (local) | 2 | 1 |
| axes + null | 0.732051 ($=\sqrt3-1$?) | 2.4880 | 0.8038 |
| 6 A3 roots | 0.750000 (3/4?) | 2.5 | 0.8 |
| axes + A3 | 0.707107 ($1/\sqrt2$) | $2\sqrt2$ | $1/\sqrt2$ |
| all 13 (26 with signs) | 0.707107 | $2\sqrt2$ | $1/\sqrt2$ |

The singlet is local on the axes alone and on light's directions alone; on axes + null and on the A3 roots it
breaks an inequality tighter than CHSH (the local fraction is below 2/CHSH). Axes + null was not in run 2220's
table (max CHSH 2.488 there, new). The closed forms $\sqrt3-1$ and $3/4$ are guesses from digits.

**B2. A joint rule at the meeting [exact counts].** Hidden pairs $\lambda = (\text{root}_A, \text{root}_B)$, equal
weight on the product of fibres, $N = |X||Y|$. With $c = a\cdot b$:
$$n_{++} = n_{--} = \mathrm{round}\big(N(1-c)/4\big),\quad n_{+-} = n_{-+} = N/2 - n_{++},$$
outcomes by index ranges: $x = +$ iff the index $< N/2$ (A's mark local), y from both settings (run 2220's
Mercator form: after A's mark, B's shares along b are $(1 - x\,a\cdot b)/2$). Marginals exactly 1/2 (odd N: the
same $\lfloor N/2\rfloor/N$ for every far setting), so no signalling, exactly. At run 2220's optimal quadruple
($a, a' = (y \pm z)/\sqrt2$, $b = -y$, $b' = -z$):

| N | CHSH | $|S| - 2\sqrt2$ |
|---|---|---|
| 30 x 30 = 900 | 2.826667 | $-1.8\times10^{-3}$ |
| 26 x 30 = 780 | 2.830769 | $+2.3\times10^{-3}$ |
| 15 x 15 = 225 | 2.853333 | $+2.5\times10^{-2}$ |
| 3 x 3 = 9 | 3.333 | above Tsirelson |
| two days' ripples, 810,000 | 2.828425 | $-2.4\times10^{-6}$ |

So a rule at the meeting reaches 2 sqrt2 within $O(1/N)$ with no signalling; a finite fibre can overshoot Tsirelson
(no signalling holds, quantum form fails), because $(2\pm\sqrt2)/8$ is not a multiple of 1/N: the continuum premise
(CRY-2030, CRY-2041) again. 636 of 900 hidden pairs change B's mark with A's setting at b': the rule is not local,
as it must not be. **The rule is constructed, not derived from the firing rule**: QUA-089 gives its place; the
partition of hidden pairs into marks is a put-in.

### (C) Departures

For a weight $\mu = (1+\varepsilon(\lambda))/N$ with $|\varepsilon| \le \varepsilon_0$, on the N = 900 rule, worst tilts:

| $\varepsilon_0$ | CHSH moves by | B's marginal depends on A's setting by | $P(++\mid a,b)$ moves by |
|---|---|---|---|
| 0.001 | 0.0012 | 0.0007 | 0.10 % |
| 0.01 | 0.012 | 0.007 | 1.0 % |
| 0.023 | 0.027 | 0.016 | 2.3 % |
| 0.048 | 0.056 | 0.034 | 4.8 % |
| 0.2 | 0.23 | 0.14 | 20 % |
| 0.6 | 0.70 | 0.42 | 60 % |

In general $|\Delta P| \le TV$, signalling $\le 2\,TV$, $|\Delta S| \le 8\,TV$. With A's mark local, a tilted weight
signals one way, from A's setting to B's marginal. So any weight off equal makes the chance depend on $\mu$, not on
$\psi$ alone: **for this reading, Z0 holds if and only if the meeting's hidden weight is equal**.
The sizes the machine offers: (i) snapshot weight: departure 0 in the ensemble (A1, A3); (ii) single histories:
fluctuations with $\langle z^2\rangle$ 2.3 to 11, a variance above binomial, with Born's mean kept; (iii) history-selected
meetings: +56 % (first) and -2 to -24 % (repeat); (iv) a biased start: -60 %, lasting.
Against experiment (all from memory, to be checked against the sources): CHSH near Tsirelson, Poh et al. 2015,
$S = 2.82759 \pm 0.00051$; no-signalling in Bell tests at about $10^{-3}$; Sorkin three-path bounds
$\kappa \lesssim 10^{-2}$ to $10^{-3}$ (Sinha et al. 2010 and later). (iii) and (iv) are excluded by many orders of
magnitude if the reading's hidden weight were selected like that; (ii) leaves Born's numbers but predicts trial-to-trial
over-dispersion (a Fano factor above 1 in counts from one source over long runs); the N = 900 rounding
($-1.8\times10^{-3}$) is about 2 sigma from Poh's value and is gone with two days of ripples. **Neck out:** Born's
numbers hold in the mean whenever the meeting reads an equilibrium snapshot; the machine's signature is excess variance
in long single-source runs, and a strong departure for readings conditioned on a pair's own past (re-meetings).
Whether a Bell pair, born together at P3's event and meeting again at the reading, is a "first" or a "repeat"
meeting in the gas's sense is not modelled here.

## Predictions: held or failed

- Side chat's (B): HELD. Local <= 2 (and tighter: $v^* = 1/\sqrt2$ on the machine's directions); joint rule at
  the meeting reaches 2 sqrt2 within $O(1/N)$ without signalling. Neither (A) nor the joint rule alone carries Z0:
  the joint rule carries it only under equal weight, and (A) gives equal weight as invariant, not as forced.
- Coordinator's guess: HELD IN PART. The normaliser (order 480; reading-keeping part order 120) is transitive on 20
  of 21 fibres, more than the 114 one-ring roots: the two-ring fibres are joined by the Galois turn. FAILED in where
  the departure lives: not in the 126 two-ring roots (only (0, 0) is split, 6 + 20), but in the relative phase of
  two chronons, which no symmetry fixes, and in history-conditioning.
- M1 held. M2 held (60, 120 keeping the reading with all k, 480, (0,0) split); my "<W^2> keeps the reading" held.
- M3 held (mean 0; over-dispersion 2.3 to 11; repeat meetings lean to not firing). Not predicted: first meetings
  fire 56 to 63 % more.
- M4 FAILED: the biased start does not relax at all in 3,000 ticks (I said partly).
- M5 held for axes (v = 1); "about 0.69" for axes + A3 FAILED (exactly $1/\sqrt2$ in digits); not predicted:
  null directions local, axes + null and A3 below CHSH's bound.
- M6 held (error up to 8/N; overshoot above Tsirelson for small N not predicted).
- M7 held in form; the signalling is one-way, not predicted.

## Slips

- The first LP draft had the reduced cost's sign reversed and seeded only (s, -s) columns (infeasible diagonals);
  caught on a test of part B before the reported run; I killed my own run once.
- The first draft of B2 counted changes of B's mark and called them A's; reworded: in this rule A's mark is local.
- A first tilt in C (half the pairs up, half down) moved only A's marginal and showed no signalling; replaced by
  worst tilts per quantity. A wait loop of mine looked for bash's "real" line under zsh and never ended; killed.

## Limits

- The meeting rule 'passing the bit', layout (ii), exactly two on a pixel: run 2145's put-ins, as in run 2149.
- A1 is exact for the torus (finite); on an infinite plate the counting measure is not normalisable.
- Gas sizes small (72 chronons; tori 24, 48; up to 20,000 ticks); first/repeat split is by chronon pair index.
- B1's LP is in floats (HiGHS); the closed forms are guesses. B2's joint rule is constructed (index ranges), one
  of many; its departure under a tilt depends on that choice; C gives worst cases and bounds.
- The hidden ripples are attached to run 2220's chronons by hand: nothing here derives which E8 root classes the
  two chronons of P3's singlet carry, nor how a far turn (an SU(2) setting) acts on a root.
- Experimental numbers in C are from memory.
- Not Lean; no hostile read.

## What is put in

Equal weight at the start (typicality; Boltzmann's); the joint rule's partition (one per setting pair); that a
reading sees a snapshot, not a pair's history (a cousin of BOT-308's "forget each other in the mean"); the meeting
rule of run 2145; the continuum (for irrational chances, via larger hidden sets).

## What is new relative to which record

- CRY-1829: its equal-weight assumption is now the machine's invariant measure (Liouville, exact on the torus); its
  gas departures (+2.3 %, -4.8 %) are single-history fluctuations (ensemble mean 0, over-dispersion 2.3 to 11);
  new: first/repeat meeting split (+56 %, -2 to -24 %), no relaxation from a biased start, the tick's centraliser
  (60) and normaliser (480) in W(E8), and the reading-keeping normaliser (120) transitive on 20 of 21 fibres.
- CRY-2037 (run 2220): new: the local visibility on the machine's directions ($v^* = 1/\sqrt2$ on axes + A3; 1 on axes
  alone and on null directions alone; 0.7321 on axes + null, max CHSH 2.488 there; 0.75 on A3); a joint rule on the
  ripples reproduces its $(1 - xy\,a\cdot b)/4$ within $O(1/N)$, A local, B in Mercator's form (its section E).
- CRY-2026 / CRY-2034 (Z0, Z0L): Z0 for a ripple reading is exactly equal weight over the meeting's hidden pairs.
- QUA-088 / QUA-122: same bound, now on the ripples with the machine's settings; QUA-089: the joint rule sits at the
  meeting it names; BOT-308 / BOT-146: the history-conditioning numbers are a measured case of "forgetting in the mean"
  failing for re-meeting pairs; CRY-170 (Hall): untouched (settings here are independent of the ripples by assumption).

## Lean drafts (text only; not written)

```lean
-- the firing is an involution on configurations; hence the step is a bijection (Liouville)
theorem fire_involutive (L : ℕ) : Function.Involutive (fireRule L)
theorem step_bijective (L t : ℕ) : Function.Bijective (plateStep L t)
-- the tick's centraliser and normaliser in W(E8), by decide on explicit 8 × 8 integer matrices
theorem centraliser_tick : (Subgroup.centralizer {tick}).card = 60  -- = {±tick^j}
theorem normaliser_tick : (Subgroup.normalizer (Subgroup.zpowers tick)).card = 480
theorem reading_keeping_transitive :
    ∀ X ∈ fibres, X ≠ fibre00 → MulAction.IsPretransitive readingNormaliser X
theorem fibre00_split : orbitSizes readingNormaliser fibre00 = {6, 20}
-- Bell on the ripples: any ±1 rule, any weight independent of settings
theorem local_chsh_le_two (A A' B B' : Λ → ℤ) (h : ∀ λ, A λ ^ 2 = 1 ∧ ...) (μ : PMF Λ) :
    |𝔼 μ (A*B + A*B' + A'*B - A'*B')| ≤ 2
```
