# Run 1248: one thing a tick or an amount a tick (probe both)

For WAL-134 and our question of 25 Nov (late): does a link carry one thing a tick (a single 0 or 1) or an amount a tick? Our picture: with one thing a tick a heavy body is slow to move a cell, a light one fast; with an amount a tick "it wouldn't matter how heavy a body is". Probe both, compare with what is proven. One round, no tuning.

**Searched first.** `registry.py find`: copy (STA-026, WAL-134), hop (22: BOT-018, BOD-016, STA-002, STA-003, STA-016 ...), one thing (14: STA-001, BOT-067, STA-064, WAL-057, QUA-001 ...), heavy creeps (0), largest mass (7: BOD-052, BOD-053, QUA-081, WAL-090 ...), speed limit (0), inertia (13: BOD-026, QUA-014, BOD-053, BOD-027 ...), bounce every (BOD-005, BOD-006, BOD-012, BOD-052), walkers (STA-008, STA-009, STA-016, STA-024, STA-049 ...), removal (STA-006, STA-007, STA-024, STA-025, WAL-068), pair of bits (STA-006, WAL-068, MAT-006), creeps (BOD-052, QUA-081, WAL-100). `seen.py`: "one thing a tick" (WAL-134, OnesAndZeros line 14, BOXES 2777), "heavy body slow" (BOXES 2778 (run 1247 notes), "largest speed cos m" (nothing that states a speed limit of a body; WAL-099, BOD-034 near). Read: STA-001/003/006, BOD-005/012/016/026/052, QUA-080/081, WAL-134, TopDown/Body/BounceRate (m = pi/(2n), "the two ends agree"), TopDown/Quantum/InertiaFromMotion, TopDown/Horizon/OnesAndZeros, run 1247. No record states a body's largest speed cos m, and none sets out one thing a tick as a model of motion. Name 1248 checked free.

**Tested.** On one line (a net of one line, C = cos k; on any net the speed along a line is the same algebra with C).
- A (amount a tick, what the model has): the turned walk of run 1247 (f right, b left, turn by m, then each amount hops one link). Mass angle m = arccos(1/N) for N = 1, 2, 3, 5, 10 (N = 1 is m = 0, light). Measured: speed of a packet at k = pi/2 (the fastest), E''(0) from the tick's eigenvalues (one over inertia), the front of the packet, the packet's width against time.
- B1 (one thing a tick, in turn): a body of N things at one place; each tick one thing (the one that has waited longest) hops one link forward. Centre, front, impulse response (one extra hop).
- B2 (one thing a tick, by chance): each tick one of the N things, chosen by chance, hops forward with chance p, back with 1 - p; p = 1 (fastest) and p = 1/2 (rest). 4000 bodies, 400 ticks. Centre drift, centre spread, spread of the things about the centre.
- B3: the carry rule of OnesAndZeros on the amount 1/N a tick against B1's count of whole cells crossed; and A's packet centre at k = pi/2 against t/N.

**By hand (before running).**
A: cos E = cos m cos k (BOD-016, MassOnNet.turned_law). v = dE/dk = cos m sin k / sqrt(1 - cos^2 m cos^2 k). v^2 = c^2 s / (sin^2 m + c^2 s), s = sin^2 k, rising in s; largest at k = pi/2: v = cos m. Each amount still hops one link a tick, so the front of every body moves at one link a tick; the turn sends f into b by sin m a tick and the packet's speed is f share minus b share (run 1247). Inertia tan m (InertiaFromMotion). With cos m = 1/N: vmax = 1/N, inertia sqrt(N^2 - 1), rest phase arccos(1/N).
B1: the centre moves 1/N a tick exactly, the front one link every tick (the thing that hops) but the body is never spread over more than two places; one extra forward hop moves the centre 1/N: inertia N in the centre-of-mass sense. No phase, no law in k: as a walk it is light on a net with N sub-steps a cell (E = k/N, no curvature).
B2: centre drift (2p-1)/N a tick; centre variance t(1 - (2p-1)^2)/N^2; each thing's variance about its mean t(1/N - (2p-1)^2/N^2); the things drift apart as sqrt(t/N): nothing holds the body together.
B3: carry stream at 1/N is N-1 zeros and a one (body_ones): identical to B1's crossings, floor(t/N). A's centre at k = pi/2 goes as t/N.

**Predicted before** (nothing run yet).
1. A: measured speed at k = pi/2 equals cos m = 1/N to the packet's width (sd of k small): 1, .5, .333, .2, .1. Speed at other k below it.
2. A: 1/E''(0) = tan m: 0, 1.732, 2.828, 4.899, 9.950. A's front moves one link a tick for every N.
3. A: packet width grows linearly in t (a wave spreads), not as sqrt t.
4. B1: centre speed 1/N exactly; inertia N (1, 2, 3, 5, 10); against A's tan m it differs by N - sqrt(N^2-1) (1, .27, .17, .10, .05): not the same.
5. B2 p = 1: drift 1/N, centre sd sqrt(t)*0 = 0 (p = 1 is no chance in direction; chance only in which thing), spread of things about the centre grows as sqrt(t (1/N)(1 - 1/N)); p = 1/2: drift 0, centre sd sqrt(t)/N, things' spread sqrt(t/N). Spread as sqrt t, unlike A.
6. B3: carry stream and B1 crossings identical at every tick; differ from t/N by less than one.
7. Verdict expected: the match cos m = 1/N is the speed limit only (by identifying it); inertia, rest phase and the law in k do not match; at N = 2 A gives 60 degrees, while the bounce reading m = pi/(2n) never gives 60 degrees for whole n. Two ends agree, as in BounceRate: that tests nothing.

## Results
Log `log.txt`, numbers `results.json`. A few seconds.

**A (amount a tick), cos m = 1/N.**

| N | m (deg) | speed at k = pi/2 (law cos m) | 1/E''(0) (law tan m) | rest phase | front after 200 | width sd t = 0, 100, 200, 400 (k = .3) |
|---|---|---|---|---|---|---|
| 1 | 0 | 1.0000 (1) | 0 (light, E = abs k) | 0 | 200 | 10, 10, 10, 10 |
| 2 | 60 | .5000 (.5) | 1.7321 (1.7321) | 1.0472 | 200 | 10, 10.42, 11.49, 15.03 |
| 3 | 70.53 | .3333 (.3333) | 2.8284 (2.8284) | 1.2310 | 200 | 10, 10.18, 10.61, 12.22 |
| 5 | 78.46 | .2000 (.2) | 4.8990 (4.8990) | 1.3694 | 200 | 10, 10.07, 10.23, 10.81 |
| 10 | 84.26 | .1000 (.1) | 9.9499 (9.9499) | 1.4706 | 170 (see slips) | 10, 10.02, 10.06, 10.23 |

Speeds at k = .3, .8, 2.2 match the law to 4 places everywhere (one 1e-4 gap at N = 2, k = 2.2). Width: the added spread sqrt(sd^2 - 100) at N = 2 is 2.9, 5.7, 11.2 at t = 100, 200, 400: linear in t.

**B1 (one thing a tick, in turn).** Centre speed 1/N exactly (1, .5, .3333, .2, .1). One extra hop moves the centre 1/N: inertia N (1, 2, 3, 5, 10) against A's tan m (0, 1.732, 2.828, 4.899, 9.950).

**B2 (by chance which thing; forward with chance p).** p = 1: drift 1/N exactly, centre sd 0 (the centre is t/N whatever thing hops), things about the centre rms 9.91, 9.35, 8.08, 6.01 at t = 400 (pred sqrt(t (1/N)(1 - 1/N)): 10, 9.43, 8, 6). p = 1/2: drift 0 (to 4e-4), centre sd 19.96, 10.02, 6.62, 4.00, 1.96 (pred sqrt(t)/N: 20, 10, 6.67, 4, 2); things about the centre 10.0, 9.4, 8.0, 6.0. Spread as sqrt t; nothing holds the things together.

**B3.** The carry stream of the amount 1/N a tick equals B1's whole cells crossed at every tick, N = 1 to 10 (as `OnesAndZeros.body_ones` says). t/N minus the whole cells reaches (N-1)/N, never one. A's packet centre at k = pi/2 follows t/N to 0.011 or better.

**Bounce reading against 1/N.** m = pi/(2n) gives the largest speed cos(pi/(2n)): .707 (n = 2), .866 (3), .924 (4), .988 (10). 1/cos m = 1.41, 1.15, 1.08, 1.01: never a whole N >= 2. Proven in Lean (`TopDown/Body/SpeedLimit.bounce_never_one_over`).

## Predictions
1. A's largest speed cos m = 1/N, at k = pi/2: HELD (4 places; in Lean, `speed_le`, `speed_at_quarter`).
2. A's 1/E''(0) = tan m: HELD (5 places). Front one link a tick: HELD for N <= 5; N = 10 shows 170 (slip below).
3. A spreads linearly in t: HELD.
4. B1 speed 1/N, inertia N, not tan m: HELD (in Lean, `inertia_below`: tan(arccos x) < 1/x).
5. B2: HELD to the sampling error (largest gap 2% at N = 10, p = 1/2, 4000 bodies).
6. B3 identical streams: HELD.
7. The match cos m = 1/N is the speed limit only: HELD. Inertia differs by N - sqrt(N^2 - 1) (.27 at N = 2, .05 at N = 10), the rest phase is m in A and nothing in B, the spread is linear in A and sqrt t in B2, and B1 has no law in k (light slowed by N). Two ends agree (N = 1 light; N to infinity the quarter turn), as with BounceRate's k = 1/n.

## Slips
- N = 10 front: 170, not 200. The front amplitude is cos^t m = 0.1^t; its square at t = 200 is 1e-400, below what floating point holds; the run counts only squares above 1e-300, so the farthest counted place lags the true front. By hand the front is one link a tick for every m < pi/2 (the path that never turns has weight cos^t m, not nothing). Not a failure of the law.
- N = 1 "1/E''(0) = 0.0005": light has E = abs k, a kink at k = 0; the finite difference gives 2/h. Inertia nothing, as tan 0.
- B2 "inertia" not measured: chance gives no centre-of-mass response different from B1's.

## Limits
- One line. On a net of more lines the same algebra holds with C the mean of cos over the lines (MassOnNet); not run.
- B1 and B2 are the plainest models of our picture; not the only ones. A version where the hop carries a phase (a wave on N sub-steps a cell) would be A again on a finer net.
- Reading a body of N things as N things at one place is against P1 (the total count is the same at every place, adopted 25 Nov); N has to be the number of χ the body spans, or the share it sends. Said, not tested.
