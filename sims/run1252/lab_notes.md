# Run 1252: one meeting counter, settings switched from pair to pair (QUA-092, part one)

A probe, one round, no Lean. Folder: `sims/run1252/` (name was free).

## Searched first
`registry.py find` and `seen.py`: "counter kept pair", "switch settings" (nothing under those words;
the neighbours are QUA-088, QUA-089, QUA-090, QUA-091, QUA-092, WAL-134, WAL-141 and run 1250/1251
notes, read). What is there: QUA-090/QUA-092 state that the counter must be kept over all pairs of
a run and that a fresh counter per pair gives -2 at Bell's settings; QUA-088's Lean statement is for
four runs at FIXED settings; `GatherAndBell` NOT-shown: "with settings changed pair by pair the
carry rule's correlation per setting is not shown to tend to the grid's (run 1250: biased at N = 8)".

## The rule reused (sims/run1250/run.py, way (ii), and GatherAndBell way (ii))
* A's own mark: the carry stream of its own counter fed 1/2 for every pair, started at nothing,
  kept over all pairs. It is 0,1,0,1,... by the pair's number whatever any setting: blind to both
  settings by construction (this is the case QUA-092 calls "one end's mark does not change with any setting").
* The pair counter, fed cos^2(b - a) with both settings in hand at M; its carry says "same" (a one)
  or "different" (a zero).
* B's mark = A's mark if "same", its opposite if "different". So B's mark is made at M from both settings.
* Marks +1 for a one, -1 for a zero. Correlation of one setting pair = mean of A*B = mean of the "same" marks.
* Settings: a0 = 0, a1 = pi/4, b0 = pi/8, b1 = 3pi/8; setting pairs 0=(a0,b0), 1=(a0,b1), 2=(a1,b0),
  3=(a1,b1), feeds .8536, .1464, .8536, .8536. S = E0 - E1 + E2 + E3. Target cos 2(b-a) = .7071, -.7071, .7071, .7071.
* Counters: K one counter kept over all pairs; F4 four counters, one per setting pair, each kept over its
  own pairs; F a fresh pair counter for each pair, started at nothing (A's own counter stays kept).

## Tested
N = 8, 100, 1000, 10000, 100000. Switching: (i) four blocks of N/4 in the order 0,1,2,3 (K kept across
blocks; K reset at each block is QUA-088's case); (ii) cycling in three fixed orders (0123, 0213, 0321);
(iii) experimenter's random choice each pair, fixed seeds 0..9 (seeds only choose settings; no random
number inside the model); (iv) adversary: looks at K's counter and each step picks the setting pair whose
kept remainder pushes S down most (a gain of -sigma_k (one - feed_k), sigma = +,-,+,+), with each pair
used at least 1/8 of the time so far. Measured: E per setting pair, S, scatter dev_k = ones_k - sum of
feed_k over the pairs of setting pair k, single-place shares, order dependence (swap neighbours).

## Predicted before (written before the first real run)
Brief's: K random: means right, S above 2 for large N, scatter per setting pair about sqrt(N); K cycling:
may lock and be biased; F4: right means, scatter within one; F: -2; single places: one end's marks not a half or not blind.
Mine in addition:
1. F: each E = -1 except where feed = 1 (none here), so S = -2 exactly at every N; also for A fresh.
2. F4: dev_k in (-1, 0] exactly (carry_within_one per counter), so E_k within 2/n_k of target and S above 2 from
   about 8 pairs per setting pair on, for every pattern, adversary included.
3. K scatter: dev_k grows, exponent in N between 0.3 and 0.5 (like a chance, maybe slower since the counter is
   deterministic); in the blocks case small (within a few).
4. A's marks: by pair number alternate, so A's share is 1/2 over a whole run, but in a cycling order where a0 sits at
   even places only, A's share per setting is 0 or 1: a lock of A's index with the experimenter's order, a
   statistic, not a dependence on b. As a function A's mark never changes with b (and with a: it does not use it).
5. B's mark: a function of both settings, so as a function it changes with a. Its share per own setting b is near
   1/2 (A is independent of "same" in random switching).
6. Order dependence in K: swapping two neighbouring pairs of different settings changes many later marks; in F4 none by pair identity.

## Results (all computed by run.py, results.json; exact carry rule, no chance inside; settings choice seeded)
Class run: N = 8, 100, 1000, 10000, 100000; Bell's four settings only; patterns blocks, three cycling orders,
random seeds 0..9 (10 seeds a cell), one adversary (greedy on K's counter, each setting pair at least 1/8 of the
pairs); three counters K, F4, F. Adversary at N = 8 gives only two setting pairs with pairs (S undefined).

1. F: S = -2.000 in every cell (every pattern, every N, the adversary too), each E = -1 for these feeds. HELD.
2. F4: every setting pair's dev_k = ones - sum of feed is in (-1, 0] (largest |dev| seen 0.998, any pattern,
   adversary included); E within 2/n_k of cos 2(b-a); S 2.80 (blocks, N=100), 2.8284 at N = 1e5. For random
   switching S above 2 for all 10 seeds from N = 100 on (min 2.62 at N = 100); N = 8 is not above 2 (2 pairs a
   setting pair: blocks and cycles S = 1.0; random mean 0.33, two seeds with an empty setting pair). HELD
   (N = 8 is below 2, as for the fixed-setting case where 8 pairs a setting pair are needed, not 8 in all).
3. K, blocks (QUA-088's four runs but one counter carried over): dev_k within 0.9 at all N, S = 2.72 (N=100), 2.8284.
   K with a reset at each block gives the same streams as F4 exactly (checked): this is the QUA-088 case.
4. K, cycling (three orders): E right, dev_k within 2.83 at N = 1e5 (grows slowly: 1.3, 1.4, 1.9, 2.8 at N=100..1e5;
   not chased), S = 2.56 (0123, N=100), 2.8284 by N = 1e5. No bias in the correlations: "may lock and be biased"
   FAILED for the correlations. A lock appears in the single places (item 7).
5. K, random switching (10 seeds): the correlations come right, S mean 2.82 (N=100), 2.86, 2.84, 2.83 (N=1e5), every
   seed above 2 from N = 100 (min 2.41 at N = 100, 2.82 at N = 1e5); N = 8 min 1.33, max 3.60, 2 seeds undefined.
   Scatter (rms over 10 seeds x 4 setting pairs) 1.29, 5.80, 13.7, 44.2 at N = 100, 1e3, 1e4, 1e5: log-log slope
   0.497, i.e. like sqrt(N) (0.73, 1.04, 0.78, 0.79 of the plain chance scale sqrt(N f(1-f)/4) for its share of pairs at N = 100 to 1e5; 0.85, 0.98, 0.83 over 40 other seeds at N = 1e3 to 1e5, second reader; the growth is made by the switching, not by chance: K is within one at fixed settings, and a deterministic list of settings from two irrational carry streams gives 14 to 30 at N = 1e5, second reader; max over the
   course of one run to N=1e4: 23.2). Against F4: rms 0.50 to 0.60, slope 0.03 (within one). HELD. The error in the
   correlation still falls (maxerr 0.145, 0.062, 0.016, 0.005) since the scatter grows slower than n_k.
6. Adversary (it sees K's counter; K only): K's S = 0.16 (N=100), 0.38, 0.40, 0.41 (N=1e5), a correlation error up to 1.56 (N = 100) and 1.46 (N = 1e5),
   dev_k linear in N (-3976, +9155, -5494, +314 of 1e5 pairs at N = 1e5): the experimenter who knows the counter can
   break K totally; S stays at 0.41 for ever. F4 under the same pattern: S = 2.725 (N=100), 2.8284. F: -2.
   So "K gives above 2" is true for the patterns that do not look at the counter; any schedule that depends on K's
   remainder kills it. No reading is needed: K's remainder is a function of the settings so far, so the adversary's list can be written in advance by anyone who knows the rule (second reader: the list replayed gives the same S = 0.404 at N = 1e4). An experimenter who sees only the past "same" marks and otherwise chooses by a seeded chance (after a one, setting pair 1 with chance 1/2) moves K to S = 3.39, a correlation off by 0.16, at N = 1e5, while F4 on the same list gives 2.8282 (second reader). So K follows cos 2(b - a) only for lists of settings not correlated with its remainder, and choosing by past marks is such a correlation (put in: a condition on the list of settings).
7. Single places (before the meeting is: nothing from the other side can have arrived; here both marks are
   made at M, so "before" can only mean what the mark's rule takes as input).
   * A's mark: input is the pair's number only (counter fed 1/2: 0,1,0,1,...), so as a function it does not change
     with a or b (checked: same stream for every pattern). Its share of ones over a run is exactly 1/2 (N even).
     Per A's own setting: 1/2 in blocks, cycles 0123 and 0321 and random (0.499 to 0.501 at N >= 1e4), but 0 for a0 and 1
     for a1 in the cycle order 0213 (a0 at even pair numbers only): a lock of the pair's number with the experimenter's
     schedule, not a dependence on b. A holds the setting only through the schedule.
   * B's mark: a function of both settings. Flipping every a changes 510 of 1000 B marks (K, random), flipping every b
     479 of 1000. Its share per own b: 1/2 within scatter for random switching and blocks at N >= 1e3, and not 1/2 in the
     cycles: 0.147 (b0) and 0.500 (b1) for 0123 and 0321 (K and F4), 0.500 and 0.854 for 0213, 1.000 and 0.000 for F.
     Per (a, b) at random N = 1e5: 0.498 to 0.501 each: B's share over the run carries no sign of a. Split by the pair number's parity it does (second reader, seed 0, N = 1e5): at even pairs B's share is 0.145, 0.849, 0.146, 0.148 for setting pairs 0 to 3, so at b1 it is 0.849 with a0 and 0.148 with a1; with the pair number, B's own marks show a at b1. B's mark is made at M, so B's place has it only once M's output reaches it (the cone, QUA-090).
     This agrees with the guess that, as the rule stands, one end's marks are not a half in a locked schedule; for random
     switching both ends are a half.
8. Order (K, random pattern N = 1000, 40 swaps of neighbouring pairs of different settings): by pair identity,
   the "same" marks changed 0.55 on average (0 to 2), reach 0.3 pairs on; F4 and F 0. PREDICTION 6 FAILED: I expected
   many later marks to change. The counter after two pairs depends on the total fed minus the ones sent, so only the one
   at the swap can move; later marks re-agree. A's marks change 2 (the swapped pairs exchange pair-number parity).
   Yet the run's order matters at large (the adversary): small steps locally, a large effect over a whole schedule.

## Slips
* Prediction 6 (order dependence broad) was wrong, see 8.
* The brief's "K cycling: may lock and be biased for some settings": the correlations are not biased; lock is in the single-place shares.
* A dev slope for the K cycles (growing 1.3 to 2.8) is read off five points; not chased, nothing said beyond "slow".
* The adversary at N = 8 only reaches two setting pairs (S undefined). The adversary is one greedy rule, not the worst case.

## Limits
* Bell's four settings, two a side, N and patterns as listed; seeds 0..9 (10 per cell); one adversary.
* One counter feeding cos^2(b - a) with both settings in hand at M: that both settings reach M together and in the
  pair's order is put in (QUA-090). A's own counter is kept and fed 1/2 (put in, as in run 1250). The meaning of "same/different" by the carry is put in.
* The scatter slope 0.497 is a fit to four points of ten seeds; computed, not proven. Nothing here is Lean.
* Whether the meeting's counter is kept (our question one) is not decided by this: F (fresh each pair) gives -2 as QUA-092 says.

## What it is and is not
It is a computed answer: one counter kept over all pairs, settings switched pair by pair (random, cycling, blocks),
keeps every setting pair's correlation at cos 2(b-a) and Bell's sum above 2, with a scatter in each setting pair's count of ones
growing like sqrt(N); four counters, one per setting pair, hold within one; a fresh counter each pair gives -2.
It is not a proof, not a result for lists of settings correlated with the counter (a list written in advance by one who knows the rule, or a choice by past marks, breaks K), and not a
derivation of why the settings of one place would reach M or why one counter would serve every setting pair.
The point that K's per-setting scatter grows like a chance while its counting stays right is a reading from ten seeds.
