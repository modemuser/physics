# run2226: the settings-freedom check: are the observer's settings free of the hidden ripples? (10 Dec)

Written only inside `sims/run2226`. Words: chronon (one
root of E8 carried by the tick, on a pixel of the plate), fibre (the roots a coarse reader cannot tell apart:
one class (sigma, f), CRY-1829), ripple (p3, p5, the hidden period-3 and period-5 parts of a chronon's bits),
the pair (two chronons that have just met: the singlet's source), the setting chronon (the observer's own
chronon whose state chooses the setting), contact (two chronons on one pixel on one tick, firing or not).

## Searched first

`registry.py find`: "measurement independence" (BOT-308, QUA-122, CRY-650), "superdetermin" (BOT-308, QUA-120,
CRY-170, CRY-473, CRY-475 parked, CRY-642), "settings free" (0), "Hall" (CRY-170 and unrelated hits).
`seen.py`: "settings independent hidden", "freedom of choice": 0 lines each. Read in full: CRY-170, BOT-308,
BOT-144, QUA-088, QUA-093, QUA-120, QUA-122 (from the find), CRY-650, CRY-1828, CRY-1829, CRY-2037; run 2149
(lab notes, run.py legs 2-3), run 2220 (lab notes), run 2225 (lab notes; its run is in progress).

Nearest on file. CRY-170: Hall's bound |S| <= 2 + 2 M_overlap stated in Lean on hand-written objects (a target,
demoted to open); nothing measures M in the machine. BOT-308: the weaker time-average form is asked, "not shown
for any net". QUA-093: one correlated choice breaks the meeting counter. QUA-122: far readouts out of reach give
at most 2, with the shared past "weighted the same for all four settings" PUT IN. Nobody has measured whether
the machine's own dynamics keeps the settings independent of the pair's hidden ripples.

## Tested (plan)

(A) The shared tick alone. Roots uniform on fibres, no contact, the tick count t either known or uniform over a
    whole number of days: exact I(current root of X; current root of Y) for all 21 x 21 class pairs.
(B) Closed tori (run 2149's machine, re-coded: the hop of run 2139, layout (ii), the tick W, 'passing the bit'
    at exactly two on a pixel). Ensemble = one visible start (classes and pixels), every hidden root of every
    chronon enumerated (exact product at t = 0, equal weight: the assumption run 2225 tests). Chronons: the pair
    P1, P2 (start on one pixel), the setting chronons A, B, and in some systems environment chronons. Tracked
    exactly per member: the influence sets (which starting chronons can have acted on each chronon, through
    contacts). Measured per tick (first 120) and per whole day to 1200 ticks:
    - I(O_AB; lambda) in bits, O_AB = the setting chronons' full states, lambda = the pair's hidden ripples
      (p3, p5 of both), the pair's roots, the pair's roots and pixels;
    - for binary settings a = f(O_A), b = g(O_B) (random balanced functions; the sign of the present bit; the
      drift sign): I(a, b; lambda), Hall's M_overlap = 1 - sum_lambda min_ab p(lambda | a, b), the pairwise
      total variation M_TV, and the best local deterministic rule's CHSH S_best (outcomes any functions of
      (a, lambda) and (b, lambda), chosen per lambda), with a shuffle null (the same marginals, coupling
      randomised) to separate the dynamics from finite-ensemble sparsity;
    - the share of members in which the setting chronons' influence sets meet the pair's.
(C) The thresholds, computed here: Hall's overlap bound derived (|S| <= 4 - 2 O); the least mutual information a
    local deterministic model needs for CHSH = 2 sqrt2 (rate-distortion, Blahut-Arimoto over the 16 strategies).

## Predicted (written before any computation)

Side chat: independence holds where the setting's chronons have never met the pair's; correlation, if any,
enters only through meetings and the shared tick.
Coordinator: MI is exactly 0 before the light cones (meeting histories) touch; after, nonzero but far below
Hall's thresholds; the shared tick carries none (it acts the same on every root).
Mine:
- P1 (exact, 99 %): before any member's influence sets meet, the joint law is an exact product: I = 0, M = 0,
  S_best = 2 exactly. This is a theorem (a product map on a product measure), checked numerically.
- P2 (A, 80 %): with t known, the shared tick carries exactly 0. With t uniform over days and raw (current)
  labels, it carries exactly the tick's parity: 1 bit when both chronons have sigma != 0, else 0; at whole-day
  readings (t = 0 mod 30) or in tick-0 labels, 0. So the shared tick's only channel is the clock's parity,
  which a frame-0 reader removes.
- P3 (B, 60 %): after contact on a closed 6 x 6 torus the fine-grained correlation is LARGE, not small: the
  dynamics is a bijection, so the full O_AB and the pair's full state become strongly dependent (several bits)
  once the setting chronons have fired with the pair or with a common environment chronon. Here I disagree
  with the coordinator: a small closed deterministic world is superdeterministic in the trivial sense.
- P4 (B, 55 %): for coarse binary settings (random balanced functions) the measurement dependence after contact
  is at the level of the shuffle null (finite-ensemble sparsity) within a factor 2, i.e. M_overlap well below
  sqrt2 - 1 and S_best below 2 sqrt2, except for settings read off the visible drift sign right after a firing
  with the pair, which can be strongly correlated.
- P5 (C, 85 %): the least mutual information for a local model at CHSH = 2 sqrt2 is about 0.046 bits (my hand
  estimate from the 8 best strategies: 0.0463).
- P6 (70 %): the influence share rises to 1 within about 100 ticks on the 6 x 6 torus; on 12 x 12 later.

## Runtime

`run.py` -> `out.txt` and `results.json` (1,153 s, one process, peak footprint 137 MB); `summarize.py` ->
`summary.txt` (tables only, no new computation). A first full run was stopped by me after S1 to add the coarse
hidden variable lambda_now (below); the reported files are from the second, complete run.

## Results

Marks: [exact] enumerated in integers or exact ensembles; [computed] floats on exact ensembles; [by hand]; [reading].

Notation. O_AB = the two setting chronons' full states (root in the frame of tick 0, pixel). The pair's hidden part
at three grains: lambda_hid = the two ripple functions (p3, p5) of the pair's roots (183 different ripple functions
among the 240 roots; within a fibre they tell the roots apart); lambda_full = the pair's roots and pixels;
lambda_now = the present VALUES 30 (p3 + p5)(t) of the two chronons, which with the visible class decide the next
meeting (CRY-1829): few cells (9 at t = 0, about 1,000 late). a, b binary settings read off O_A, O_B.

### (A) The shared tick alone [exact, all 21 x 21 class pairs]

Roots uniform on fibres, no contact:
- t known: the joint law is a product, I = 0 (a function of a product is a product).
- t uniform over 60 ticks, raw (current) roots: $I = 1$ bit exactly for the 196 class pairs with both
  $\sigma \neq 0$, and 0 for the other 245: the tick's parity, carried by the drift sign
  ($\sigma_{\rm current} = (-1)^t\sigma$). Present bits: nonzero (0.149 to 1 bit) exactly for the same 196 pairs.
- the present hidden values $(p_3 + p_5)(t)$: $I = 0$ for all 441 pairs, even with t unknown. Whole days only: 0
  for everything.

$$I\big((p_3+p_5)_X(t);\,(p_3+p_5)_Y(t)\big)=0\quad\text{for all }X,Y,\ t\sim U(\mathbb Z_{60}),$$

because the equal weight on a fibre is carried to itself by the tick (the reading-keeping part of the tick's
normaliser is transitive on 20 of 21 fibres, run 2225 A2; here only W's own powers are needed). So the shared tick
is a common clock for the visible parity and carries nothing of the hidden ripples. Prediction P2 held.

### (C) The thresholds

- Hall's overlap bound, by hand: write $p(\lambda|ab) = m(\lambda) + r_{ab}(\lambda)$, $m = \min_{ab}p(\lambda|ab)$,
  $O = \sum_\lambda m(\lambda)$. Then
  $$S=\sum_\lambda m(\lambda)\,S_\lambda+\sum_{ab}s_{ab}\sum_\lambda r_{ab}(\lambda)A_aB_b\le 2O+4(1-O)=2+2M_{\rm ov},\quad M_{\rm ov}=1-O,$$
  so a local deterministic model needs $M_{\rm ov}\ge\sqrt2-1 = 0.4142$ for $2\sqrt2$ (CRY-170's statement, derived
  here in three lines; 0 violations in 20,000 random measurement-dependent models; tight).
- The least mutual information [computed; Blahut-Arimoto on the 16 strategies, uniform settings, random starts,
  upper concave hull]: $I^*(2\sqrt2) = 0.0465$ bits; $I^*(2.5) = 0.016$, $I^*(3) = 0.070$, $I^*(3.9) = 0.34$, and
  $S = 4$ needs about 0.415 bits. By hand, the 8 best strategies with weights $\propto e^{\pm\beta}$ give
  $$I^*=3-H\!\left(6\times\tfrac{r}{6r+2},\,2\times\tfrac{1}{6r+2}\right),\quad \tfrac{6r-2}{6r+2}=\tfrac1{\sqrt2}\ \Rightarrow\ I^*=0.0463 .$$
  The brief's "about 0.046 bits" (Hall 2011, from memory) is reproduced; Hall's 2010 figure (about 1/15 bit, from
  memory) is for the singlet on all directions, not CHSH alone.

### (B) Closed tori [exact ensembles, computed statistics]

Four systems, every hidden root enumerated (164,025 or 202,500 members), 1,200 ticks (40 days):
S1 pair (0,2), (0,-2) + setting chronons (1,1), (-1,-1), torus 6; S2 the same pair + setting chronons (1,5), (-1,-5)
+ environment (0,6), (0,-6); S3 = S1 on torus 12; S4 pair (0,4), (0,-4) + setting chronons (1,5), (-1,-5) + six
environment chronons (four of fibre size 3, two light).

**B1. Before contact: an exact product.** In all four systems every I is 0 (to rounding) and every S_best is 2
exactly up to the first contact of any member (tick 3 in S1, S2, S4; tick 5 in S3), and stays 0 at that tick (a
contact that has not yet acted). This is a theorem, not a finding of the numbers: the step restricted to chronons
whose influence sets are disjoint is a product map, and a product map on a product measure gives a product.
$$\mathrm{infl}(A,B)\cap\mathrm{infl}(P_1,P_2)=\varnothing\ \text{for every member}\ \Rightarrow\ p(\lambda,a,b)=p(\lambda)\,p(a,b),\ M=0,\ |S|\le 2 .$$
In S3, 16.3 % of members never bring the setting chronons into the pair's influence within 1,200 ticks (co-moving
periodic orbits on the torus 12).

**B2. After contact: the fine-grained state is strongly dependent.** I(O_AB; lambda) in bits:

| t | S1 hid / now | S2 hid / now | S3 hid / now | S4 hid / now |
|---|---|---|---|---|
| 8 | 0.78 / 0.54 | 0.76 / 0.53 | 0.03 / 0.02 | 0.28 / 0.15 |
| 30 | 2.87 / 1.73 | 2.31 / 1.33 | 0.97 / 0.75 | 1.83 / 0.83 |
| 120 | 8.52 / 4.58 | 7.57 / 3.93 | 2.58 / 1.62 | 9.10 / 4.97 |
| 360 | 10.67 / 6.01 | 10.80 / 6.10 | 4.24 / 2.43 | 13.42 / 8.40 |
| 1200 | 11.19 / 6.68 | 12.43 / 7.72 | 5.42 / 3.05 | 14.57 / 9.30 |

It rises monotonically in the mean, flattens after about 360 to 600 ticks and does not decay (no forgetting in the
time average on these worlds: BOT-308's weaker form FAILS here at the fine grain). By data processing every setting
rule has $I(ab;\lambda)\le I(O_{AB};\lambda)$; these values are far above $I^* = 0.046$, so the fine-grained
information would allow a local model up to S = 4: in a small closed world, the machine is superdeterministic in the
trivial sense once the meeting histories touch. Prediction P3 held; the coordinator's "far below Hall's thresholds"
FAILED at the fine grain.

**B3. What binary settings can use.** Median over six random balanced setting functions of the setting chronons'
states, against a shuffle null (the same marginals, coupling randomised: the floor any finite scrambled ensemble
shows, about $3(|\lambda|-1)/(2E\ln 2)$ bits for I):

| system, t | lambda_now: I(ab;l), M_ov, S_best [null] | lambda_hid: I, M_ov, S_best [null] |
|---|---|---|
| S1, 60 | 0.018, 0.137, 2.275 [0.004, 0.047, 2.095] | 0.150, 0.375, 2.750 [0.086, 0.278, 2.556] |
| S1, 1170 | 0.019, 0.159, 2.317 [0.011, 0.090, 2.180] | 0.303, 0.538, 3.077 [0.286, 0.503, 3.005] |
| S2, 60 | 0.120, 0.515, 3.029 [0.003, 0.063, 2.125] | 0.516, 0.892, 3.784 [0.058, 0.345, 2.689] |
| S2, 1170 | 0.070, 0.295, 2.589 [0.011, 0.108, 2.216] | 0.467, 0.727, 3.454 [0.352, 0.596, 3.193] |
| S3, 1170 | 0.021, 0.133, 2.267 [0.005, 0.047, 2.094] | 0.199, 0.379, 2.759 [0.075, 0.257, 2.515] |
| S4, 60 | 0.033, 0.217, 2.433 [0.005, 0.068, 2.137] | 0.228, 0.505, 3.010 [0.076, 0.278, 2.555] |
| S4, 270 | 0.0128, 0.113, 2.225 [0.0122, 0.107, 2.213] | 0.274, 0.508, 3.016 [0.272, 0.500, 3.001] |
| S4, 1170 | 0.0153, 0.142, 2.284 [0.0149, 0.142, 2.283] | 0.483, 0.723, 3.446 [0.482, 0.722, 3.444] |

Settings read off the present bit's sign (a natural "own state" rule, skewed p(a,b)) are worse: lambda_now
S_best 2.61 to 2.96 in S1 (above $2\sqrt2$ at ticks 30, 60, 90, 720 and 1080, M_ov 0.44 to 0.48 there, above
$\sqrt2-1$), up to 3.92 in S2 and 4.00 in S3 (setting chronons that fire with the pair), 2.4 to 2.5 in S4 late
(null 2.38). A setting made by XOR over four chronons
(S4 'source_xor') is at the null from tick 180 on (lambda_now 2.283 against 2.278 at t = 1170).

What this says [computed; reading in the last sentence]:
- The excess of the dynamics over the null, $\Delta I = I - I_{\rm null}$ for lambda_now and random settings, in S4:
  0.030 (t = 8), 0.042 (30), 0.028 (60), 0.012 (90), 0.006 (120), 0.003 (180), 0.0006 (270), then 0.0002 to
  0.0008 (noise) to tick 1,200. With six environment chronons the coupling becomes generic within about 9 days: the
  setting rule then sees only the finite-size floor, which falls as $|\lambda|/E$. With no or two environment
  chronons (S1, S2, S3) the excess stays (S1: 0.008 bits, S_best 2.32 against 2.18) to tick 1,200.
- At the coarse grain the machine decides on (lambda_now), random settings stay below Tsirelson in every system
  except S2 (2.5 to 3.3: setting chronons of only 3 roots, which carry little of their own); at the fine grain
  (lambda_hid, 24,000 to 31,000 cells for 164,000 to 202,500 members) even the null passes $2\sqrt2$: that is
  finite-size, not dynamics.
- Reading: in a small closed world the settings are not free once their chronons share a meeting history with the
  pair; in a world with more chronons than the setting reads, the shared history washes into a generic coupling
  whose measurement dependence is a finite-size floor, about $3|\lambda|/(2E\ln2)$ bits, which vanishes as the number
  of hidden configurations E grows ($E\sim 240^n$, n chronons) at fixed $|\lambda|$.

### Where independence comes from

1. Exactly, from disjoint meeting histories (B1): the setting's chronons have shared no contact, direct or through
   others, with the pair's. A contact here includes a non-firing one (a third chronon on the pixel blocks a firing;
   two that do not fire still have an outcome that depends on both).
2. Exactly, at equilibrium: run 2225 (A1) showed the step is a bijection, so the uniform measure on all
   configurations is invariant; it is a product over chronons, so under it $p(\lambda|a,b) = p(\lambda)$ at every
   tick, contacts or not. What breaks it in this run is conditioning on one known visible start (the experimenter's
   situation); run 2225's first and repeat meetings (+56 %, -2 to -24 %) are the same effect on the firing law.
3. Not from the shared tick (A): it carries the parity only, never the ripples.
4. Approximately, by mixing in a larger world (B3, S4): the dynamical excess decays to the finite-size floor within
   about 270 ticks. Not in small worlds (S1 to S3). This is BOT-308's weaker, time-average form, seen once and only
   at the coarse grain; at the fine grain nothing is forgotten.
5. The tick's normaliser (transitivity on 20 of 21 fibres, run 2225) explains (A) and the invariance of equal weight
   on one chronon; it does not protect a joint law once two chronons have met.

## Predictions: held or failed

- Side chat's ("independence where the setting's chronons have never met the pair's; correlation only through
  meetings and the shared tick"): HELD for meetings (B1 exact); the shared tick carries the parity only, nothing of
  the ripples (A).
- Coordinator's: "exactly zero before the light cones touch": HELD. "After, nonzero but far below Hall's thresholds":
  FAILED at the fine grain (I up to 14.6 bits) and for natural settings in small worlds (M_ov up to 0.48 to 1.0,
  S_best 2.9 to 4); HELD only at the coarse grain, in the world with six environment chronons, after mixing.
  "The shared tick carries no correlation": held for the hidden part; failed for the raw labels (1 bit of parity).
- P1 held. P2 held (and sharper: the present hidden values carry exactly 0 even with t unknown). P3 held. P4 held in
  part: random settings are at the null within a factor 2 only in S4 late; in S1 to S3 the dynamics stays above
  the null; the present-bit-sign settings are strongly correlated, as I said, and not only right after a firing.
  P5 held (0.0465). P6: share 1 within about 100 ticks on torus 6 held; torus 12 saturates at 0.837, not 1 (failed).

## Slips

- The first Blahut-Arimoto curve started from the uniform weight, a symmetric saddle; it gave S < 2 at small I.
  Replaced by random starts and the upper concave hull through (0, 2) before the reported run.
- A first full run was stopped by me after S1 (my process) to add lambda_now; the first draft of the Hall check
  had a garbled line, fixed before any reported number.
- The shuffle null is a randomised coupling of this ensemble, not an exact product (which a finite equal-weight
  ensemble cannot generally realise after scrambling); it measures the finite-size floor, nothing else.

## Limits

- Torus 6 and 12, 4 to 10 chronons, one visible start per system, 1,200 ticks. Equal weight at the start is the
  assumption run 2225 tests (Liouville: invariant, not an attractor).
- The meeting rule ('passing the bit'), layout (ii), exactly two on a pixel: run 2145's put-ins.
- Settings: random functions of the setting chronon's state, its present bit's sign, an XOR over four chronons.
  A setting is not built as run 2220's reading chronon (a word in H, S, T acting on a chronon); how a root of E8
  becomes an SU(2) turn is not on file (run 2225's limit too). Data processing covers every setting rule for the
  fine-grained bound only.
- The best local rule is chosen per lambda given the exact finite law; with many cells per member this measures
  the ensemble's size as much as the dynamics (the null is reported beside it).
- The pair is two chronons started on one pixel, not P3's singlet; the outcome rule is any local function of
  (setting, lambda), not run 2225's joint rule. Not Lean; no hostile read; experimental numbers none.

## What is put in

Equal weight on fibres at the start (Boltzmann's equal a priori weight); one known visible start; the meeting rule;
the setting functions; lambda's grain.

## What is new relative to which record

- CRY-170: Hall's overlap bound was a Lean target on hand-written objects; here it is derived in three lines and the
  machine's own M is measured for the first time: 0 exactly before contact; after contact up to 0.48 (S1, natural
  settings, coarse lambda) and 1.0 (S2, S3), down to the finite-size floor 0.14 in S4 after mixing; the least
  mutual information for $2\sqrt2$, 0.0465 bits, computed. CRY-170 stays open (its Socket 2 is untouched); this run
  gives it the machine's numbers.
- BOT-308: first test on a net (the plate). Exact where meeting histories are disjoint; the time-average form fails
  at the fine grain on every system and holds at the coarse grain in the largest one after about 270 ticks.
- QUA-122: its put-in "a shared past weighted the same for all four settings" is now a consequence of disjoint
  influence sets (B1) or of the equilibrium measure (run 2225 A1), and fails after contact under a known visible
  start.
- QUA-093: its "one correlated choice breaks it" now has a mechanism in the machine: settings made by chronons that
  fired with the pair.
- Run 2225: its B1 (local rules cap at 2) assumes settings independent of the ripples; this run says when that
  holds. Its first/repeat-meeting split is the same conditioning effect as B2 here.
- CRY-1829: the ripples' present values are what the shared tick cannot correlate (A).

## Lean drafts (text only; not written)

```lean
/-- Hall's overlap bound: a local deterministic model with measurement dependence. -/
theorem chsh_le_two_add_two_overlap {Λ : Type} [Fintype Λ]
    (p : Fin 2 → Fin 2 → Λ → ℝ) (hp : ∀ a b l, 0 ≤ p a b l) (h1 : ∀ a b, ∑ l, p a b l = 1)
    (A B : Fin 2 → Λ → ℝ) (hA : ∀ a l, A a l = 1 ∨ A a l = -1) (hB : ∀ b l, B b l = 1 ∨ B b l = -1) :
    let E := fun a b => ∑ l, p a b l * A a l * B b l
    |E 0 0 + E 0 1 + E 1 0 - E 1 1| ≤
      2 + 2 * (1 - ∑ l, min (min (p 0 0 l) (p 0 1 l)) (min (p 1 0 l) (p 1 1 l)))

/-- The shared tick carries nothing of the hidden ripples: for every pair of fibres the joint count of present
hidden values over t : ZMod 60 factorises (a finite table; by decide). -/
theorem shared_tick_hidden_product (X Y : Fibre) (x y : ℤ) :
    jointCount X Y x y * 60 * card X * card Y = margCount X x * margCount Y y

/-- Disjoint influence: a product map on a product measure is a product (Mathlib: Measure.map_prod_map). -/
```
