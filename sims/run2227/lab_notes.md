# run2227: the horizon problem in the machine (10 Dec)

A reading, not a result. Target: diamond H-132
(registry/diamonds.json), listed before this run. Written only inside `sims/run2227`. Words: chronon (a root of E8
on the stack, carried by the tick), frame number / level (a chronon's coefficient of delta on a stack), the four
renderings (C4^i alpha, i = 0..3, one per link, CRY-1512), the start (tick 0, frame 0 on all four stacks).

## Searched first

`registry.py find horizon problem` (426 loose hits; on point only the H-132 listing itself, COS-024, BOT-118),
`registry.py find position charge one count`, `seen.py causal contact inflation`, `seen.py common past sky`.
Read in full or in their statements: CRY-022, CRY-034, CRY-123, CRY-185 (stack shifts), CRY-531, CRY-1511, CRY-1691
(E12's four links and the complement of E8), CRY-655, CRY-656, CRY-733 (the two cones), CRY-831 (a frame number is
a place: at E12 the frame number along link j is the walk's hop count; the day is a light-front boost), CRY-1502,
CRY-1512/1515/1520 via `src/python/physics/frame.py` (a body as four day sums on four links, v = sum f_i n_i), CRY-170, QUA-122,
CRY-1828, CRY-1829, CRY-2037; old map COS-024, COS-029, BOT-268; memory notes on the plate, four chronons one
frame, ticks below the hinge, position and charge one count. Run 2226's lab notes and out.txt (read only).

Nearest on file. COS-024 (sandbox, old map, from the time of gates): the sky is even because the observer's cone
grows from one node's descendants. CRY-022: a light cone needs space; the reach of a tick is open. CRY-831: frames
are places at E12. CRY-656: two cones on two spaces; the walk's (tick count, light 1/2, T = 0) is the physical one.
No new-map record compares the machine's reach with E12's cone or asks where two far chronons last met.

## Tested

(1) Exact lattice facts: E12 = E8 (+) M, M the complement (four links, Gram 1 - J); a frame's 240 roots project
    to one place of M; every element of one stack's group W(E9) changes the M-part of any E12 vector only by a
    multiple of delta = -n_1 (one null link). Stack shifts (CRY-022): the change of a chronon's frame number per
    root shift, its distribution, and the frames reachable in k shifts (k <= 3).
(2) The dictionary of `src/python/physics/frame.py` (CRY-1512) run tick by tick: each of the four renderings carries its own
    level, level_{t+1} = level_t - g_t(C4^i alpha) (parallel: four chronons, four calculations, one tick); place
    a(t) = (c_1..c_4), c_i = minus the level on stack i (CRY-831), x = sum c_i s_i with s_i the tetrahedral half
    cube diagonals, T = sum c_i. For all 240 roots: the day vectors v(alpha), their kind under E12's form
    Q_E = sum c^2 - T^2 (link cone, speed sqrt3/2 per unit T), the reach R(k) = max_alpha |x_alpha(k)| per tick
    count k, against the walk's light reach k/2 (if one tick were one step; CRY-831 says a day is not thirty steps,
    so this is a comparison of units, flagged) and against the link cone.
(3) Meetings: two chronons meet when they hold the same four frame numbers on the same tick (same E8 on all four
    stacks: one pixel); also the looser 'same x'. For all pairs over 100 days: last meeting, and the depth of the
    common past against their separation.
(4) No signalling: the influence front (max |x(t0 + s) - x(t0)| over all roots, t0 and s): a local change at p
    reaches q only through chronons that travel; the bound is the machine's own cone.

## Predicted (written before the computation; one slip: see Slips)

Brief (coordinator): within one frame all 240 roots are adjacent, so the machine's reach in a tick covers the
root system while the E12 projection of a step moves at most one link; two E12 points at any separation share a
common machine past within a bounded number of days (a few), independent of distance; no signalling because the
shared past fixes only correlations. Risk named: if E12 position IS the frame count, machine adjacency equals
E12 adjacency and the horizon problem returns.

Mine:
- P1 (exact, 97 %): E12 = E8 (+) M exactly (E8 unimodular); the 240 roots of a frame sit at one place of M; every
  element of W(E9) moves M-parts only along delta (null). One stack alone never reaches a space-like place.
- P2 (exact, 95 %): per root shift a chronon's frame number changes by <alpha, beta> in {-2..2}, distribution
  1, 56, 126, 56, 1; |change| <= 2k after k shifts.
- P3 (computed, 85 %): CRY-831 makes frames places, so the coordinator's 'bounded common past, independent of
  distance' FAILS: two chronons with different day vectors meet only near the start; their common past is the
  start and its depth is the whole age, growing linearly with separation: depth(days) ~ D / |v_a - v_b|. The
  risk is half right: machine adjacency equals E12 adjacency after the start. Pairs with equal day vectors meet
  every day and stay a bounded distance apart.
- P4 (computed, 75 %): the horizon problem still does not arise, for another reason: the start is ONE event (one
  E8, all 240 at one place), not a space-like surface; every chronon stays inside a cone of bounded speed from it
  (the walk's cone if a tick is a step), so every pair has the start in both pasts. This is COS-024's picture, now
  on E12's lattice with the new map's dictionary.
- P5 (computed, 70 %): measured against E12's own link cone Q_E (T as time), some chronons' day vectors are
  space-like (light has T = 0 in the walk's reading, CRY-656), so against that cone the machine's reach DOES
  exceed it, and those pairs share the start with no overlap of their Q_E pasts since the start.
- P6 (exact, 90 %): influence is bounded by the fastest chronon plus a bounded wobble; an operation at p does
  not change anything at q outside that cone (no signalling in E12, by locality of meetings, not by a trace).
- P7 (90 %): the 10^-5 evenness is not reached: H-132 stays undecided (a reading), not filled.

## Results

All numbers from `out.txt` (run.py, about 10 s, 222 MB). Exact unless said.

**(1a) One frame is one place [exact].** $E_{12} = E_8 \oplus M$ with $M = \bigoplus_i \mathbb Z n_i$,
$\langle n_i, n_j\rangle = \delta_{ij} - 1$: $\det E_8 \cdot \det(1 - J) = 1 \cdot (-3) = -3 = \det E_{12}$, index 1.
Every root of a frame has $M$-part $0$: the 240 roots of one E8 sit at one place of space-time. The coordinator's
"within one frame all 240 roots are adjacent" is right, and its E12 extent is zero.

**(1b) One stack moves along one null link [exact].** $\delta = -n_1$, and for every $w \in W(E_9)$ and every
$v \in E_{12}$: $w(v) - v \in E_8 \oplus \mathbb Z\delta$ (checked on the nine generators; closure is linear).
One stack alone never reaches a space-like place: it moves only along the null line of its own link.
A root shift $t_\beta$ changes a chronon's frame number by $-\langle\alpha,\beta\rangle$, distributed
$1, 56, 126, 56, 1$ over $\langle\alpha,\beta\rangle = -2..2$ for every $\alpha$; after $k$ shifts
$|\Delta n| \le 2k$, attained. Frames within $k$ shifts: $241, 9361, 131041$ for $k = 1, 2, 3$.

**(2) The four renderings on four links [exact, through the dictionary].** $c_i(t) = \sum_{s<t} g_s(C_4^i\alpha)$,
$T = \sum c_i$, $x = \sum c_i s_i$, $|x|^2 = \sum c_i^2 - T^2/4$, $c(30k + r) = k\,v + c(r)$, $v = (f(C_4^i\alpha))_i$.
- Day vectors under E12's form $Q_E = \sum c^2 - T^2$: 91 time-like future, 91 time-like past, **56 space-like**
  (24 with $T = 0$; 32 ladder roots with $T = \pm2$, where $-\tfrac34 T^2 + 5 = 2 > 0$), 2 zero.
  $|x_{\rm day}|^2 \in \{0, 4, 5, 8, 12, 16\}$ (40, 20, 128, 40, 8, 4 roots): at most 4 cube sides a day.
- One tick: $|\Delta x| \le \sqrt6$ cube sides, up to 8 hops ($\sum_i|\Delta c_i| \le 8$).
- The wobble: $\big|x(t_0+s) - x(t_0) - \tfrac{s}{30}x_{\rm day}\big| \le W$, $W^2 = \tfrac{1576}{225}$, $W \approx 2.647$,
  over all 240 roots, phases and $s$ (periodic in $s$, so exact for all time). Hence
  $$R(k) = \max_\alpha |x_\alpha(k)| \le \tfrac{2}{15}k + W ,\qquad R(k) = \tfrac{2}{15}k \ \text{at whole days}.$$
- Against the walk's light, $k/2$ cube sides if one tick were one step: exceeded only at $k = 1, 2$
  ($R(1) = \sqrt6$, $R(2) = \sqrt2$); from $k = 3$ on inside; asymptotically $R(k)/(k/2) \to 4/15$.
  (CRY-831: a day is not thirty steps, so this unit comparison is a guide only.)

**(3) Meetings: the common past [exact for all time].** At tick 0 all 240 chronons hold one pixel (the same four
frame numbers). Of the $28680$ pairs: 123 have equal day vectors and meet again every day (they never separate
beyond $2W$); the other $28557$ meet finitely often, **last at tick $\le 62$** (day 0: 28297, day 1: 256, day 2: 4),
and **22864 meet only at the start**. Same $x$ only (any $T$): 2010 co-moving pairs; the rest last share a place
by tick 14 (20980 only at the start). A non-co-moving pair at day $k$ is $D = k|\Delta x_{\rm day}| \pm 2W$ apart with
$|\Delta x_{\rm day}| \in [2, 8]$ cube sides a day, so its common past lies
$$\text{depth} = k - t_L/30 \ \text{days},\quad t_L \le 62,\qquad \text{depth} \ge \frac{D - 2W}{8}\ \text{days}.$$
The depth grows linearly with the separation. **The coordinator's prediction (a common past a few days back,
independent of distance) failed; P3 held: the risk named in the brief is realised**: after the start, machine
adjacency is E12 coincidence (frames are places, CRY-831), and far chronons last met at the start.

**(4) The start is one event.** Under the walk's cone in $(t, x)$ every chronon stays inside the start's cone
up to the fringe $W$ (bound above), so every pair of occupied places has the start in both pasts: **the horizon
problem does not arise, not because the machine outruns the cone but because the start is one place** (the One E8
at frame 0 on all four stacks), not a space-like surface. Under E12's link form with $T$ as time, only 93
chronons (91 + 2) have the start in their $Q_E$ past; for 24402 of 28680 pairs the $Q_E$ pasts since the start do
not both contain it, yet every pair shared the start's pixel: in that cone, and only there, machine adjacency
exceeds E12's (P5; the 56 are the two-times matter of CRY-656, where light has $T = 0$).

**(5) No signalling [exact bound + textbook argument].** Influence goes only with chronons and through meetings
at one pixel; each chronon moves at most $\sqrt6$ cube sides a tick, so nothing done at $p$ on tick $t_0$ changes
anything at $q$ before $t_0 + |p - q|/\sqrt6$ (a strict front; a single chronon also obeys $\tfrac{2}{15}s + W$).
The start fixes the joint law $p(\lambda)$ of what each chronon carries; an operation at $p$ afterwards acts as
$U_p \otimes 1_q$, so $\rho_q = \mathrm{Tr}_p\,\rho$ and $P(y \mid b) = \sum_\lambda p(\lambda)P(y\mid b,\lambda)$ are
unchanged (CRY-170's partial-trace invariance; QUA-122's factorising form from the cone). The shared start can set
correlations, not signals. Not shown: that the start leaves $p(\lambda \mid a, b) = p(\lambda)$, or that any
measurement dependence it leaves keeps $P(y\mid a,b)$ independent of $a$ (Hall-type models can; open).

**Bell (reading).** Cosmic Bell tests push a common cause of the settings back to the emission of the starlight or
quasar light, billions of years, not past the hot start. In this reading every pair of chronons, settings and
source alike, last shared a pixel at the start or within 62 ticks of it: the machine's common past sits exactly in
the window those tests leave open. Run 2226 (read only; its record not yet written): with a product start the
settings carry $I = 0$ exactly before contact and bits after contact; Hall's threshold $M \ge \sqrt2 - 1$, the least
$I \approx 0.046$ bits for CHSH $= 2\sqrt2$. The one start is a contact of all 240 chronons (one of each root, a fixed
state, no draw), so run 2226's product assumption at $t = 0$ is exactly what the one-start reading denies; how much
correlation of the "one of each" kind reaches settings and pair is not computed here.

**H-132 (reading).** The even sky needs no inflation if the start is one E8: every place's chronons are images of
the same 240 roots, all in one place at tick 0 (COS-024's picture and BOT-268's "the beginning is the whole sky",
now on E12's lattice with the new map's dictionary). Not reached: the $10^{-5}$, the expansion history, last
scattering. State: undecided.

## Slips

- Before writing the predictions I printed, as a quick look, the table of (T, <v,v>) of the 240 day vectors
  v = sum f_i n_i (src/python/physics/frame.py). So P5's 'some are space-like' was seen, not predicted. Said plainly.
- First run peaked at 1.26 GB (the ball of three shifts built in one array, then a 240 x 131041 pairing matrix):
  over the 400 MB rule. Chunked; the chunked version then overflowed its key (base 33, offset 16, while
  coefficients of three roots reach 18) and printed a wrong maximum 68; fixed (base 81, offset 40, decode check);
  final run 222 MB, maximum 6 = 2k as predicted.
- `2e_front_inside_walk_cone_every_s_le_90: false` and `4b_...: false` are both the k = 1, 2 fringe, not a growing
  excess (`2f_ticks_k_where_reach_exceeds_k/2: [1, 2]`).

## Limits

- The dictionary is put in, and two readings of the day are on file: src/python/physics/frame.py and CRY-1512 (four day sums
  are a body's displacement, used here), and CRY-831's "the day is a light-front boost, a change of viewpoint and
  not a motion". Under the second the drift is a shear of coordinates; chronons would then stay within the wobble
  W of the start, and the coordinator's bounded common past would come back with no space at all. Not decided here.
- Per-tick places inside a day are a reading (ticks below the hinge, clocks above); whole days are the sanctioned
  dictionary. The four renderings were run in parallel; in sequence (four days a frame) whole frames agree.
- No firings: CRY-1829's meetings change a chronon's drift class. Speeds stay in the same set, so the per-tick
  front $\sqrt6$ holds; the single-chronon bound would add W per firing.
- The plate reading (many E8 pixels present from the start, linked to four neighbours) is not tested: there the
  horizon problem returns in E12 terms, and evenness would come from every pixel being the same E8 under the same
  tick (identity of law and start), not from a meeting.
- Units: tick versus walk step (CRY-831) unsettled; the comparison with $k/2$ is a guide.
- Two cones (CRY-656): the verdict depends on which; both reported.

## What is put in

The four-rendering dictionary (v = sum f_i n_i, frame numbers as places); per-tick levels at E12 (a reading); the
paper's level g_t (not the stack level, one tick later); a meeting = same four frame numbers on one tick; the start
= all 240 roots at frame 0 on all four stacks; s_i the tetrahedral half-diagonals (fixed by the Gram up to O(3)).

## What is new

Relative to COS-024 (old map, sandbox, from gates): the same picture, the sky even because everything comes from
one start, now on E12's lattice with exact numbers: one frame is one place (index-1 splitting), one stack moves on
one null link, the machine's reach $\le \tfrac{2}{15}k + W$, last meetings by tick 62, depth linear in separation.
Relative to CRY-022 (the reach of a tick open): the reach is given, per shift ($\le 2$ frames) and per tick through
the dictionary. Relative to CRY-831: its "frames are places" is what brings the horizon problem's geometry back.
Relative to QUA-122 and CRY-170: no signalling rests on the strict per-tick front $\sqrt6$.

