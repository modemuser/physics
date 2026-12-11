# Run 1256: the meeting place's counting with ones and zeros only (WAL-147, tested)

A probe, one round, no Lean. Folder name checked free (`ls sims/run1256`: no such folder).
numpy and the standard library only, `.venv/bin/python sims/run1256/run.py`.

Words: a tick is a 0, a bit is a 1 (P1). "Tick share" of a stream = its share of zeros. A NOR hands
on a bit only when two ticks meet. The set-up of the pair is 1252's: A's mark is its own counter
modulo 2 fed 1 each pair (0, 1, 0, 1, ... by the pair's number, whole numbers already); M makes
'same' (1) or 'different' (0); B's mark = A's if 'same', its opposite if 'different'. Bell's four
settings a0 = 0, a1 = π/4, b0 = π/8, b1 = 3π/8; setting pairs 0 = (a0, b0), 1 = (a0, b1),
2 = (a1, b0), 3 = (a1, b1); S = E0 − E1 + E2 + E3; target cos 2(b − a) = .7071, −.7071, .7071, .7071.
The 'same' share wanted is p = cos²(b − a): p+ = (2 + √2)/4 = 0.85355 for pairs 0, 2, 3 and
p− = (2 − √2)/4 = 0.14645 for pair 1.

## Searched first
`registry.py find`: "whole number counter", "modulo counter", "growing count", "ones and zeros
only", "adder NOR", "ratio counts", "share fraction denominator", "clock step rational",
"register", "Bresenham". `seen.py` with the same words. Found: nothing builds a counter of whole
numbers, an adder from NOR, or a counter whose size grows; "growing count" finds only COS-001 (is
the swelling P1's growing count, open, unchecked); "ones and zeros only" finds WAL-146 and WAL-147
(read in full). Read in full besides: WAL-142 to WAL-146, WAL-134, QUA-088, QUA-089, QUA-090,
QUA-092, QUA-093, QUA-095, BOT-002, BOD-011, BOT-062; runs 1252, 1254, 1255 (notes and run.py);
notes/gate-heat-second-read.json; GateHeat.lean and OnesAndZeros.lean (headers, statements).
WAL-147's own open note already says: nothing builds a counter of whole numbers from gates, and
nothing says an amount is a ratio of two counts kept at a place, though α and ω are that by P1.
Second reader's points kept in mind: a NOR fed a stream and its opposite does nothing; a list built
by appending tests nothing; a keep that is one-to-one on the inputs is the inputs relabelled;
QUA-095 already has "a fixed start gives 4".

## Tested
* A. M's real remainder replaced by a whole-number counter c in {0, ..., b − 1} fed a whole number
  a each pair; 'same' when c + a ≥ b (then c ← c + a − b), else c ← c + a. Put in: a = the whole
  number nearest b·p (the real number p = cos²(b − a) is put in to choose a; its digits are made by
  whole numbers only, with √2 as math.isqrt, so no float enters). b = 2, 3, 4, 8, 16, ..., 2^20 and
  the record b's (smallest miss so far) up to 2^20. Fixed settings (four runs) and mixed settings
  (the experimenter's choice by numpy default_rng(1256), and the three cycles and blocks of 1252),
  one counter kept over all pairs (K). Each E against cos 2(b − a), S, each end's own share.
* B. No size chosen; the size grows by itself. Two ways:
  - B1, size = the number of pairs so far: at pair n the counter's size is n and it is fed
    a_n = the whole number nearest n·p; the counter c is kept as it is when the size grows by one.
  - B2, size = 2^k with k the number of binary places of the pair's number (k = bit length of n,
    so the size is between n and 2n): fed a = floor(2^k p), the first k binary places of p; when k
    grows by one the counter is doubled (c ← 2c, shift left), so c/2^k is kept exactly. Also B2'
    with k = twice the bit length (size near n²), to see how the growth rate of the size matters.
  Fixed and mixed settings as in A, N up to 1e6. S, every E, each end's own share, the count of
  'same' against N·p.
* C. M's counter of part A for b = 2^k as a circuit of NOR gates only: k full adders of 9 NOR each
  (the first fed carry-in 0), the carry out of the top is 'same', the k sum wires are the register
  handed to the next pair. Each NOR keeps keep3 (GateHeat: nothing when a bit is handed on, one of
  three values when a tick is). Copies of a wire (fan-out) are put in and counted separately.
  Checked against the whole-number counter for every (c, a) at k = 1..6 and along 2000 pairs at
  k = 8, 12, 16, 20. Counted per pair: gates, fan-outs, register wires, keeps written. Then: run
  each pair backwards gate by gate with the keeps handed back; and with the keeps thrown away, ask
  of the whole step how many registers c give the same (register out, 'same') for the given feed a.
* D. The square made by one NOR. Two whole-number counters at M of sizes b1 = b and b2 = b + 1
  (coprime), fed so that their tick shares are t1 = a1/b1 and t2 = a2/b2, each the fraction nearest
  |cos(b − a)| with that denominator (put in); the NOR of their two carry bits is 'same', so its
  share should be t1·t2 near cos². D1 both counters kept, fixed settings, over one period b1·b2 and
  over N = 1e5; D2 kept, mixed settings; D3 fresh each pair; D4 the pair's number as the phase
  (no counter kept beyond the pair count); D5 one counter on both wires (linked); D6 a stream and
  its opposite (control, must do nothing); D7 (new device, named as new and put in) the second wire
  a window on the pair count: tick when (n mod b2) < a2. b = 4, 8, 16, 32, 64, 256, 1024.
* E. What the above says about WAL-146's questions one and two.

## Predicted before (written and saved before the first real run)
The lead's:
1. (A) The miss in Bell's sum falls about like 1/b; no finite b is exact, since cos² of the
   settings used is not a ratio of whole numbers; small b (2, 3, 4) give sums at or below 2 or far off.
2. (B) With a count that grows the sum goes to 2√2 with no size chosen, the miss falling about like
   one over the number of pairs; single ends stay fair. Not sure about switching settings while the
   count grows; leans that it still works for lists not tied to the counter (QUA-093).
3. (C) The register is handed on in time, like the answer; it is not heat. Throwing the heat away
   loses only the way back, not the count. Gates and heat a pair grow like log b.
4. (D) The square comes out of the gate for coprime streams and the table matches part A within the
   period; but something must still be kept from pair to pair (the two streams' places in their
   periods), so a kept count is still needed. Least sure.

Mine, by hand, where I differ or add:
* A. At fixed settings with the nearest whole number, a(p−) = b − a(p+) (p+ + p− = 1, no ties since
  b·p is never a half), so S = 4(2a/b − 1) = 8a/b − 4 exactly over a period, and the miss in S is
  8·|a/b − p+|, at most 4/b. Small b: b = 2 and 3 give a = b: every pair 'same' at p+ and
  'different' at p−: S = 4 (all four E = ±1), far off ABOVE, not below 2; b = 4 gives S = 2.0;
  b = 8 gives S = 3.0. So the lead's "at or below 2" FAILS for b = 2, 3 (by hand). The miss does not
  fall smoothly like 1/b: it scatters between 0 and 4/b, and at the denominators of √2's best
  fractions (Pell numbers) it falls like 1/b²; along b = 2^k it is about 1/b times a factor that
  wanders. No finite b is exact (p+ is not a fraction). At N pairs E differs from 2a/b − 1 by at
  most 2/N. Mixed settings: as 1252's K, every E within about 0.005 + 4/b at 1e5. Single ends: A is
  fair by construction (0101 by pair number); B's share is a half at fixed settings.
  What would count against "whole numbers can do A's counting": a b where S is not within 4/b of
  2√2 at full periods, or B's own share moving off a half at fixed settings.
* B1. Its feed a_n = nearest(n·p) is a whole number at each pair but needs the real p at every pair:
  and a_n − a_{n−1} is itself 0 or 1 with share p: the feed already carries the answer (by hand).
  Keeping c as the size grows leaks: c/n shrinks to c/(n+1); the loss is at most about Σ 1/(2n),
  so the count of 'same' is short of N·p by about (1/2)·ln N or less. Prediction: S → 2√2 with a
  miss of order ln N / N, not 1/N. B1 counts AGAINST the adoption in the sense that a real number
  is fed at every pair; it is not ones and zeros.
* B2. Fed the binary places of p, one more each time the pair's number doubles: a stream of ones
  and zeros per setting pair (the places of p), which is what WAL-147 allows ("feed it a stream of 0
  and 1s"), but it is put in: where the places come from is the turn by the settings, not shown.
  Per pair the fed share is short of p by less than 2^−k ≤ 1/n, so the count of 'same' is short of
  N·p by at most about log2 N (each doubling block adds less than one). Prediction: S → 2√2 with a
  miss of order (log N)/N; B2' (size near n²) gives order 1/N, as the real counter does. The lead's
  "about 1/N" holds for B2' and FAILS (by a log) for B1 and B2. The register kept at M grows by one
  wire each time the pair count doubles: it is the remainder written in binary, finite at every
  pair, never finished. Whether an endless register is "an amount under another name" is for us;
  I say so plainly as the main finding if it runs as predicted. Single ends fair. Switching: works
  for the seeded list and cycles (S above 2.8 at 1e5), as K in 1252; I do not expect the growth to
  break it.
* C. Per pair, k full adders: 9k NOR (or 9k − 4 with a half adder first; I use 9k with carry-in 0),
  fan-outs 9 per adder (a 2 uses, b 2, n1 3, cin 2, n4 2, n5 3: 8 extra copies... counted by code),
  k register wires handed on, one 'same' wire handed on, keeps written = the gates that hand on a
  tick, about 3/4 of 9k for fair inputs (inputs here are not fair; counted). All like log b. The
  register is an output of the step and the input of the next: handed on in time, not heat (by
  construction of an adder; the content is the count). Backwards with the keeps: every pair runs
  back exactly. Keeps thrown away: for every a and every (register out, 'same') exactly ONE register
  in fits (adding a fixed a modulo 2^k is one-to-one), so nothing of the count is lost and, given
  the feed a, not even the way back is lost: the heat is what NOR costs, not what counting costs.
  Against the lead's "throwing the heat away loses the way back": I predict it loses only the way
  back gate by gate; the step as a whole can be run back by subtracting a (another circuit with its
  own heat). What would count against: some register out with 0 or 2 registers in.
* D. Over one full period b1·b2 at fixed settings the NOR's share is t1·t2 exactly (coprime
  periods, as 1255). But t1 and t2 are both near |cos|, so the two counters step by nearly the same
  amount: their phase difference moves by only |t1 − t2|, of order 1/b, a pair. Over N much less
  than b², the two streams are LINKED (1255's overlap law), and the share is the overlap for the
  current phase difference, not the product. So I predict D1 matches t1·t2 at the full period for
  every b tried, but at N = 1e5 with b = 1024 (period about 1e6) it is far off cos² (by tenths);
  with small b (≤ 64) it matches t1·t2 at 1e5, which misses cos² by order 1/b. D2 (mixed) likewise,
  roughly. D3 fresh: neither counter ever carries (fed less than its size), both wires tick every
  pair, the NOR always says 'same': E = 1 for all four, S = 2. D4 (clock): the same as D1 at fixed
  settings (the pair's number is the phase); here the only thing kept is the pair count. D5
  (linked, one counter): share t, not t²: S far off. D6 (stream and opposite): NOR never hands on
  a bit (never two ticks), 'same' never: E = −1 all four, S = −2. D7 (window): product within
  about 1/b2 after a few b2 pairs, so it matches at 1e5 even for b = 1024. So the lead's "something
  must still be kept" HOLDS (the two counters or the pair count), and I add: the square comes only
  when the two streams are made unlinked, which a second carry counter near the same share does not
  do quickly. What would count against "the gate makes the square from first powers": D1 not equal
  to t1·t2 over a full period.
* Overall, what would count against "only ones and zeros can do M's counting": no scheme with no
  chosen size reaching cos 2(b − a); or every such scheme keeping a number of unbounded size that is
  the real remainder written out (B2's register is exactly that; I expect this to be the finding,
  and I will say plainly it is an amount under another name if it is).

## Results
All computed by run.py (results.json, 19 s) unless marked "by hand" or "reading". One round. The
script was run twice: the second run removed a line that wrote a hand-set number into results.json
(see Slips) and added two counts (keeps over every input; largest share error in D1); every number
already printed was the same in both runs (deterministic).

### A. A whole-number counter modulo b (size chosen)
* Fixed settings, the law over one period (S = 8a/b − 4, by hand, confirmed by the stream over N = b
  and N = 1e6 to 4e-6): b = 2: feeds (2, 0, 2, 2), S = 4.000; b = 3: S = 4.000; b = 4: S = 2.000;
  b = 8 and 16: 3.000; 32: 2.750; 64: 2.875; 128: 2.8125; 256: 2.84375; 512, 1024 and 4096 all
  2.828125 (the nearest fractions reduce to 437/512); 16384: 2.828613; 65536: 2.828369; 2^18 and
  2^20: 2.828430 (miss 3.05e-6). Every E within 1.22e-6 of cos 2(b − a) at 2^20.
  Lead's 1 "small b at or below 2 or far off": far off HELD; "at or below" FAILED for b = 2, 3 (S = 4,
  all four E = ±1, above). Mine HELD (by hand values exact).
* How the miss goes with b, over every b from 2 to 2^20: b·miss has, in each octave, a largest value
  near 4 (3.51 to 3.99998), a median near 2 (1.56 to 2.93 in the first octaves, 1.9997 to 2.0071 from
  b = 256 on) and a smallest value that falls (to 5.1e-6). The record b's (smallest miss so far) are
  ..., 1393, 3940, 5333, 6726, 8119, 31083, 39202, 47321, 141963, 181165, 228486, 275807, with b²·miss
  = 1.414, 11.31, 9.90, 5.66, 1.414, 9.90, 5.66, 1.414, 12.73, 9.90, 5.66, 1.414: the best b's fall
  like 1/b², with constant √2 at 1393, 8119, 47321, 275807. So: typical miss 2/b, at most 4/b, best
  √2/b². Lead's "about like 1/b": HELD as the typical scale, not as a law along any one list of b
  (along b = 2^k it stalls: 512 to 4096 the same). No finite b is exact (by hand: (2 + √2)/4 is not
  a fraction); none found (computed, b ≤ 2^20).
* Single ends at fixed settings (N = 1e5): A is 0101 by construction. B's own share is NOT a half
  for even b: 0.75 (b = 4), 0.625 (8, 16), 0.531 (32), 0.516 (64), 0.508 (128), 0.504 (256), 0.502
  (512 to 4096), 0.5001 (2^14, 2^16), 0.5000 (2^18, 2^20); the same in all four setting pairs, so it
  does not show the far setting; it is 1/(reduced period) (by hand: M's 'same' stream has an even
  period and locks with A's 0101). b = 2, 3: 0.5. My prediction "B's share a half at fixed settings"
  FAILED for even b; it goes to a half as b grows. The real counter of 1252 had no such lock.
* Mixed settings, one counter kept over all pairs (K), N = 1e6, seed 1256: S = 3.0003 (b = 8),
  2.8724 (64), 2.8283 (1024), 2.8317 (2^16), 2.8281 (2^20); largest E error 0.044, 0.013, 0.0014,
  0.0017, 0.0005; deviations of the 'same' count per setting pair of a few hundred at 1e6 (the √N
  straying of QUA-093). Blocks: as fixed settings. B's share per setting pair 0.499 to 0.504 at
  b ≥ 1024.
* Cycles of the four settings (0123, 0213, 0321) LOCK with a counter of size 2^k: b = 8: S = 2.5,
  3.5, 2.5 with every E off by 0.29; b = 64: 2.81, 2.94, 2.81 (E off 0.043); b = 1024: E off 0.004
  (the law's own miss is 8e-5); b = 2^16, 2^20: E off 1e-4, 4e-5. Not predicted. A cycle of four is
  a list tied to a counter whose size is a multiple of four.
* Clock form (no counter kept, the pair's number n as the phase: 'same' = floor((n+1)a/b) −
  floor(na/b)), seed list, N = 1e6: as K (S 2.9985, 2.8750, 2.8278, 2.8284, 2.8284; E error 0.045 to
  0.0008).

### B. The size grows by itself
* B1 (size = pairs so far, fed the whole number nearest n·p, counter kept as is when the size grows),
  fixed settings: 'same' count minus N·p = −1.36, −2.55, −3.53, −5.34, −6.39 at N = 1e2 .. 1e6 (k = 0;
  k = 1 alike): grows like about 0.55·ln N, as predicted (1/2 ln N, by hand). S miss −2.8e-2,
  −8.4e-3, −1.2e-3, −2.1e-4, −2.5e-5. The feed's own steps a_n − a_(n−1) are ones and zeros with
  share 0.853553 / 0.146447 at 1e6: the feed already is a stream with the wanted share (HELD, by
  hand and computed); B1's marks differ from it at 23 to 25 % of pairs (another phase). B1 needs the
  real p at every pair to make its feed: it is not ones and zeros only. Counts against B1.
* B2 (size 2^k, k = bit length of the pair number, register doubled when k grows, fed the first k
  binary places of p): deficit −2.36, −2.55, −2.53, −4.34, −5.39 (k = 0), −1.64 .. −5.61 (k = 1):
  grows slowly, about 0.23 per doubling of N, under log2 N as predicted. S miss −0.108, −8.4e-3,
  −6.3e-4, −1.5e-4, −2.1e-5 at 1e2 .. 1e6. Register 20 wires at 1e6.
* B2' (size near n², two places a doubling): deficit stays in −0.34 .. −0.66 (bounded); S miss
  −8.4e-3, −2.4e-3, −2.3e-4, −7.1e-6, −1.1e-6. Register 40 wires at 1e6.
* Lead's 2 "miss about 1/N": FAILED for B1 and B2 by a factor of order log N (the deficit grows),
  HELD for B2' (as I predicted). "Goes to 2√2 with no size chosen": HELD in all three.
* Switching while the size grows, N = 1e6: seed 1256: S = 2.8330 (B1), 2.8271 (B2), 2.8270 (B2'),
  largest E error 0.0023, 0.0015, 0.0031; per-setting 'same' count straying by up to 290, 190, 385
  (the √N straying of QUA-093; chance scale about 180). Blocks: S 2.82838, 2.82840, 2.82843. Cycle
  0123: S 2.82877, 2.82838, 2.82840, E error 2e-4 or less: the growing size does NOT lock with the
  cycle as fixed b = 2^k did. Lead's lean HELD for these three lists.
* Single ends under switching: B's share per setting pair 0.4994 to 0.5009 at 1e6 (seed list) and
  0.4999 to 0.5002 in blocks (fixed settings for a quarter each). Under cycle 0123 B's share per
  setting pair is 0.146 / 0.146 / 0.146 / 0.854: A's mark is fixed by the pair number and the cycle
  fixes the pair number mod 4, so B's share at b1 is 0.146 with a0 and 0.854 with a1: the far
  setting in B's share, as 1252 found for the real counter (B's mark is made at M, QUA-089). Not new.

### C. The counter of A (b = 2^k) as NOR gates
* k full adders of 9 NOR each; checked against the whole-number counter for every (c, a), k = 1..6
  (4 to 4096 cases, 0 wrong) and along 2000 pairs at k = 8, 12, 16, 20 (all agree; 'same' share
  0.855, 0.8535 ...).
* Per pair: gates 9k (180 at b = 2^20); copies of a wire 8k (put in); handed on: k register wires
  plus one 'same' wire; keeps written: exactly 6k at every input (computed over every (c, a), k =
  1..6, min = max; and along the runs): the 9-NOR adder hands on 3 bits and 6 ticks whatever goes in.
  Room for heat: 6k keeps of three values, 9.51k bits of slots a pair (190 at b = 2^20); what they hold is a function of (c, a), at most 2k bits, and at fixed settings nothing not already fixed by the start and the feed (second read). All like
  log b. Lead's 3, numbers like log b: HELD.
* From the circuit: the register is the k sum wires, outputs of gates that are the next pair's
  inputs; the keeps are written and never read by the forward run. So the register is handed on in
  time like the answer, not heat (HELD; by construction of an adder, so this part could not fail).
* Backwards with the keeps handed back: every gate run back, every input recovered: all (c, a) at
  k = 1..6 and all 2000 pairs at k = 8..20 (computed).
* Keeps thrown away: for every feed a and every (register out, 'same'), exactly one register in
  (k = 1..10, computed): the step loses nothing of the count, and given the feed a it can still be
  run back (subtract a; a lossless adder that passes a through needs no keeps at all, by hand, not built: the 6k keeps are what building with NOR costs, not what counting needs). With the feed also thrown away, 10.7
  (c, a) on average per output (k = 4; 1 to 16). So the step's own loss is at most the feed's k bits,
  while the NOR build writes 9.51k bits of heat. The lead's "throwing the heat away loses only the
  way back": HELD, and narrower: only the way back gate by gate; the step as a whole loses nothing
  that the feed does not give back (mine, HELD, but it could not fail: adding a fixed a modulo 2^k is one-to-one, and the check computes (c + a) mod b, not the NOR circuit; also 'same' = 1 exactly when the register out is below a, so the mark is the register handed on and the feed (second read). Not, as first written: could have failed with 0 or 2 registers
  in for some output).

### D. The square made by one NOR (sizes b and b + 1)
* Over one full period the NOR's 'same' share is t1·t2 exactly (largest error 1e-16, float division
  only) for b = 4, 8, 16, 32, 64, 256, 1024: the gate makes the product of two streams of coprime periods (the Chinese remainder count, WAL-144); HELD, but it could not fail. |cos(b − a)| is the square root of cos², a real no simpler: the square is not avoided, its root is put in.
  Fed as first powers: a1/b1 and a2/b2 nearest |cos(b − a)|, put in.
* The table is not part A's: S of the product = 3.600 (b = 4), 2.417 (8), 2.985 (16), 2.818 (32),
  2.817 (64), 2.830 (256), 2.8284 (1024), against A at the same b: 2.000, 3.000, 3.000, 2.750, 2.875,
  2.844, 2.8281. Both miss by order 1/b, with different numbers. Lead's "the table matches part A
  within the period": FAILED as said (same order, not the same table).
* Over N short of the period: at N = 1e5 the share is within 6.3e-4 of t1·t2 for every b (b = 1024:
  S = 2.8274); at N = 1e3 off by 1e-3 (b ≤ 256) and 0.054 (b = 1024). My prediction "at N = 1e5 with
  b = 1024 far off, by tenths" FAILED: the two phases sweep their difference about N·|t1 − t2| times,
  and |t1 − t2| (7e-5 at b = 1024) needs N of a few times 1/|t1 − t2|, not b² (by hand, after the
  fact: the overlap law averaged over a full sweep of the difference is a², so whole sweeps suffice).
  At N = 1e3, b = 1024, it is linked (0.07 of a sweep) and off by 0.05, as the overlap law says.
* Mixed, seed 1256, N = 1e5, kept counters (D2): S = 3.600, 2.424, 2.992, 2.823, 2.822, 2.839, 2.844;
  E error 0.29, 0.15, 0.064, 0.003, 0.007, 0.005, 0.010. B's share 0.38 to 0.46 at b = 8 (and 0.463
  at (a0, b1) against 0.392 at (a1, b1): the far setting in B's share at small b); 0.496 to 0.505
  from b = 16 on. Cycle 0123 at b = 8: S = 0.000, every E ±1 (a lock); from b = 16 on as the product.
* Fresh each pair (D3): neither counter carries, both wires tick, 'same' at every pair: E = 1 for
  all four, S = 2 (HELD). Linked, one counter on both wires (D5): share t1 not t1² (E 0.875 at
  b = 32 for 0.705), S 2.49 to 2.88, E off by 0.45 (HELD). A stream and its opposite (D6): never two
  ticks, 'same' never, S = −2 (HELD; control). The pair's number as the phase (D4, nothing kept but
  the pair count): S 3.587, 2.412, 2.995, 2.817, 2.819, 2.828, 2.830; but B's own share is off a half
  for small even b: 0.297 at (a0, b1) against 0.505 at (a1, b1) for b = 4; 0.437 to 0.452 at b = 16
  and 0.440 to 0.454 at b = 32 (unfair, same in all pairs); 0.493 to 0.504 at b = 1024. The window on
  the pair count as the second wire (D7, new, put in): as D1 at 1e5 (S 2.8294 at b = 1024).
* Lead's 4 "something must still be kept from pair to pair": HELD. Fresh counters give S = 2; what
  works keeps the two counters' places (D1, D2) or the pair count (D4, D7).

### E. WAL-146's questions, from the above (reading, on computed grounds)
* (1) Is the heat more than the inputs kept? In the NOR build each keep is its gate's inputs
  relabelled (WAL-143), and the number of keeps is 6k at every input: their count says nothing;
  their slots could hold 9.51k bits but they hold at most the inputs' 2k, while the step itself loses nothing of the count and needs back at
  most the feed (k bits). So in this build the heat is the gates' inputs kept, more than the counting
  needs; it does no counting.
* (2) Where does the remainder live? In the register: k wires handed on from pair to pair in time,
  like the answer; not in the heat. With a size that grows (B2), the register gains one wire each
  time the pair count doubles: it is the old real remainder written in binary, to k places, a whole
  number at every pair and never finished. In the clock forms (A clock, D4) no register is kept at
  M at all: the pair count n does its work (P1's count that grows), but small even sizes then make
  B's own share unfair.
* What still enters from outside in every working case: the amount cos²(b − a) itself (or
  |cos(b − a)| in D), as a whole number per pair (A, B1), or as its binary places one by one (B2), or
  as two fractions (D). Nothing here makes it from ticks and bits; the turn by a setting is put in.

## Slips
* run.py's first version wrote a hand-set number into results.json ("register_alone_preimages_k4":
  16, not computed). Removed; the script re-run; nothing else changed.
* D prediction: I took the time to unlink two nearby streams as the period b1·b2; it is about
  1/|t1 − t2|. Failed prediction, reported above.
* Part A's B share at fixed settings was measured at N = 1e5 (not 1e6); B's share at fixed settings
  in part B only through the blocks list (a quarter of 1e6 each).
* In A, "fed the nearest whole number" for p− is b − nearest(b·p+) (exact, no ties); stated.

## Limits
* Bell's four settings only. A: b = 2, 3, 4, 8 to 2^20 (powers of two plus 3) for the streams, every
  b ≤ 2^20 for the law; N = b and 1e6 fixed; mixed b = 8, 64, 1024, 2^16, 2^20, N = 1e5 and 1e6,
  lists seed 1256 (default_rng), blocks, three cycles.
* B: three growth rules (B1, B2, B2'), N to 1e6, fixed and three lists (seed 1256, blocks, cycle
  0123). The places of p are made by math.isqrt (exact); √2 is put in as "the side of a square of
  area 2".
* C: b = 2^k only (no adder for other b); a ripple adder of one 9-NOR form; copies of a wire put in
  and not made of gates; k = 1..6 every input, k = 8..20 along 2000 pairs.
* D: b1 = b, b2 = b + 1 only; |cos| fractions by float rounding (exact enough for b ≤ 1024); N = 1e3,
  1e5 and one period; mixed with seed 1256 and cycle 0123.
* A's mark (0101 by pair number) and B = A or its opposite by M's 'same' are 1252's, put in.
* No Lean here. The period-exactness of t1·t2 and the 1/b² records are by hand and computed, not
  proven.

## What it is and is not
It is: a computed check that the counting at the meeting place can be done with ones and zeros and
whole-number counts only: a counter of whole numbers modulo b (built from NOR gates with keeps, for
b = 2^k) gives Bell's sum within 4/b of 2√2 (typically 2/b, never exactly), and with a size that
grows with the pair count (B2, B2') it goes to 2√2 with no single size chosen (a growth rule is chosen instead; its exponent, 1 or 2, sets the miss: a dial), the miss (log N)/N or
1/N; single ends fair once the size is large at fixed settings and under the seeded list; under cyclic lists A's share per setting pair is 0 or 1 and B's 0.146 or 0.854 in every scheme (1252's, from A's 0101 mark), and 'works' means the joint numbers only. Part A is 1252's real counter fed the fraction a/b, and B2's register over its size is exactly 1252's real remainder fed p cut to k places (second read, exact fractions): the amount is kept, with more places as the pair count doubles.
In the gate build the remainder is the register, handed on in time; the heat is the gates' inputs
and does no counting; the step loses nothing of the count. One NOR makes the square of two
whole-number streams of coprime sizes exactly over a period, and the result is no better than A's.
It is not: the amount made from bits and ticks. In every case that works, cos²(b − a) (or |cos|)
enters from outside, as a whole number per pair, as two fractions, or as its binary places; and the
growing register of B2 is the real remainder written out place by place, so what the real number
did is now done by a whole number that grows without end. Whether that is "an amount under another
name" is our call; it is a whole number at every pair, and the number it stands for is only its
limit. Even sizes lock with A's 0101 and with cyclic lists (B's own share off a half by 1/period;
cycles off by up to 0.29 at b = 8): a finite whole-number counter carries visible traces of its size.
