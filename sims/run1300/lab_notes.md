# Run 1300: the box, the flush and the seam of the tower, redone (WAL-153 to WAL-157)

Redo of five gray circles. No Lean. Code: `run.py` (numpy, exact Fractions where counted); numbers in `results.json`.

## Searched first

- `registry.py find box flush refocus`: 13 records; the redone ones are BOT-224 to BOT-232 (run 1269, TopDown/Floor/HubAndBox,
  TopDown/Floor/BoxRefocus) and MAT-094/095/097 (the piano, gray). `find NAND skin NOR gates block`: BOT-062 (Lean: Critters block
  by NOR is a bijection; a wall bit is a NAND; every dyadic chance a/2^m is a reading of m cells), BOT-064, BOT-065, BOT-232.
  `find 2/9 cosine counts`: BOT-119, 125, 135, 147, 167. `seen.py lagged overlap ninths`: WAL-157 and the tower's wrap note only.
- `seen.py critters`, `seen.py "424 NOR"`: BOT-062 and WAL-155 only.
- Already redone and cited, not redone: run 1269 (BOT-224 to BOT-227: odds exactly p^2, p(1-p), p(1-p), (1-p)^2, p = cos^2(pi/8)
  from the clicks of two rounds; refocus every third round from (quarter turn, Hadamard) of order three, doubled by the ring's
  links, two ticks a round), run 1274 (BOT-237 to BOT-240).
- Old code found (notes/tower-code/runs): 833, 835, 836, 839, 840, 841, 842 (the box), 894, 895 (the seam day and the loop),
  913 (Critters block in NOR), 746 (lagged overlaps), 735 (but see below). No code for 834, 837, 838 (only the previous-turn
  placing, medium), 912 (the NAND wall), 904, 914 (Lean). Code of 735 is a sum of the E8 slabs 2, 2, 4, 12, 20, 32, 54, 114
  in two groups: it does NOT do what WAL-156 says of it ("open for a third of each day"); the third is not in that code.
- Notebook numbers (from the index lines): 833: all 256 frequencies distinct, box never repeats; 834: three groups 85/86/85,
  repeat after 6 cycles, cycle cubed = minus identity; 837: 12 beats, repeat every 12 ticks; 839: 24 beats, sixfold copies;
  841/842: refocus every third round, odds 73/12/12/2; 912: wall heat share 0.75; 913: 424 NOR gates per block step.

## Tested

A (WAL-153). The box W = H on every slot after (quarter-turn phase i^weight times a sign on every ring link). Order of W up to
   phase and its spectrum at n = 8; the same at ring sizes 2..10; the eighth turn on every slot instead (833); the box fed colour
   and latch (836, 839): beats and the shift by a sixth of a turn.
B (WAL-154). Where the odds 73/12/12/2 come from: the exact amplitudes behind them; whether any number of starts gives the odds
   as a count; best dyadic fits.
C (WAL-155). Run 913 recounted; the NAND from four NORs; one change of how the NOR circuit is built (shared NOTs); a NOR net whose
   counts over its starts give the box's odds (a threshold comparator) and what word length it needs.
D (WAL-156). The nine-slot one-way box of 894 and the loop of 895 without a random generator: the flush as exact transition
   chances, the set of states a particle can reach (exhaustive), for a day of 1 to 6 beats.
E (WAL-157). Run 746 in exact fractions, for every pattern of a three-tick cycle and for periods 2 to 8.

## Predicted before (saved before the first real run)

Lead's:
1. The odds 73, 12, 12, 2 are squared amounts of a small unitary (the square put in).
2. The 424-gate block computes the same table by fixed-point arithmetic chosen by hand: a compiled circuit, not a derivation.
3. 2, -1, -1 is exact arithmetic of three phases a third of a turn apart.

Mine, where it differs:
1'. Agrees with 1. The amplitude is a sum of two paths a quarter of an eighth turn apart: |1 + e^(i pi/4)|^2/4 = (2+sqrt2)/4,
    irrational. So no finite count over starts gives the odds exactly (the count gives a/2^m); only fits. Eighth turn is the only
    thing that makes the odds irrational; with quarter turns alone every odd is a power of 1/2 and a count over starts.
2'. Differs: the 424-gate block is the Critters block rule (a bijection on four bits, sum-of-products in NOR), not the box's
    odds at all. It does not compute the amplitudes' table. A NOR net that gives the box's odds is a different thing (threshold
    comparator on start bits) and needs a word length put in; the box's later rounds (interference) are not reproduced by a
    fixed net of counts, which I will not be able to settle in one round, only mark.
    The count 424 depends on the synthesis (shared NOT gates, one NOT per literal), so it is a property of the naive
    construction. Expect a smaller count with shared NOTs.
3'. Agrees in substance but the mechanism is the covariance of a one-hot period-three stream: (3 delta - 1)/9 per lag, which is a
    single cosine only because three has one frequency; correlation (cov / spread) = cos(2 pi k/3) exactly = angle 120 degrees
    between the stream and its shift as vectors of counts. For period 4, 5 one cosine is not enough. The NOR/NAND minus sign is
    the identity cov(x, 1 - y) = -cov(x, y), no gate content.
4. (A) W has a finite order up to phase at every ring size (it is Clifford); the 12-tick rhythm at n = 8 is that order or a divisor;
   with eighth turns on every slot there is no finite order seen (833 generic).
5. (D) With the latch off, a three-beat day returns every one of the six single particles to itself exactly; two or four
   beats does not; with the latch on, the chances are not 0 or 1 and the visited set of proton and neutron is as the tower says.
   The tower's single random seed is a put-in; the exact reachable set does not need it.

## Results (all computed in `run.py`, floats for the amplitudes (checked to 6e-15 against exact forms), Fractions for counts; `results.json`, `log.txt`)

A (WAL-153), the box W = H on every slot after (quarter turn per excited slot, sign per ring link):
- Rerun of the old numbers: with an eighth turn on every slot and the 16-tick counter on slots 0,2,4,6: 256 different beats, no repeat (833: same). With quarter turns: 3 beats, groups 85/86/85, U^3 = -I (so repeat after 3 days up to phase, 6 exactly) (834: same, from its index line).
- W alone with quarter turns is Clifford: order up to phase 6, 6, 15, 12, 9, 12, 42, 30 at n = 3..10; exactly 24, 6, 120, 12, 72, 12, 168, 60. So "12" is the order at n = 6 and n = 8 (not at 7, 9, 10): the ring size is a put-in number. With an eighth turn on every slot there is no finite order at n = 3..10 (up to 400).
- The box fed colour and latch with a BARE latch (plain flip, quarter-turn box): the pair (two ticks) has order 6 pairs up to phase = 12 ticks at n = 8, for all 8 colours (exact: 6 or 12 pairs). That is the tower's 12-tick rhythm whatever the input (837, no code, found as the Clifford order). At n = 6: 12 pairs; n = 10: 15 pairs. With the latch an eighth turn (838/839): no finite order up to 120 pairs.
- 839 reproduced: 24 beats, multiplicities 4 (x6), 6 (x2), 7 (x4), 16 (x12). The 12 groups of 16 (192 of 256 states) are exactly the six-fold repeat of one split pair (shift by 1/6 of a turn); the 64 other states have beat positions that repeat under the shift (and under 1/3, 1/2) but their multiplicities do not (4, 6, 7). Not invariant under 1/4 or 1/12. Spectrum of W alone at n = 8: phases at multiples of 1/12, multiplicities 22, 20, 23, 20, 22, 20, 24, 20, 22, 20, 23, 20: the 1/6 positions carry 22 to 24, the odd twelfths 20: not an exact sixfold copy of one sector. (840: the beat list agrees with the code; the "no level at zero" reading is not tested.)
- 836 (withdrawal): bare latch, colour triangle: 2 beats. The thirds were the counter's: agrees.
- Varied: latch slot 6 -> 7 or 3 at n = 8: same 24 beats and multiplicities (the sixfold set repeat survives). Ring n = 6 (latch slot 5): 48 beats, repeat of the set by 1/6 fails; n = 10: 80 beats, fails. So the sixfold repeat of the beats is a property of the eight-ring.

B (WAL-154), cites run 1269:
- Round 3, colour (1,0,0): four outputs, odds 0.728553, 0.125, 0.125, 0.021447 = p^2, p(1-p), p(1-p), (1-p)^2 with p = cos^2(pi/8) = (2+sqrt2)/4, error 6e-15; 16 x odds = (6 -+ 4 sqrt2), 2, 2. The amplitudes (not only the squares): moduli 0.853553 = p, 0.353553 (twice) = sqrt(p(1-p)) = sqrt2/4, 0.146447 = 1-p, phases at multiples of an eighth of a turn. So every amplitude is itself in Q(sqrt2) and the odds are their squares: Born is put in by squaring; it is the amplitudes' sum of two paths 1 and e^(i pi/4): |1 + e^(i pi/4)|^2/4.
- Later foci: at rounds 6, 9, 12 there are also four outputs but with other odds (0.5, 0.4268, 0.0366, 0.0366 at 6; ...): the 73/12/12/2 odds are those of the first focus (round 3) only. The record's "at the focus it writes ... 73, 12, 12, 2" is the first focus.
- Latch angle (a turn of theta on the latch): round-3 odds p^2.. with p = cos^2(theta/2) exactly, for the eighth, sixth, quarter, twelfth, twenty-fourth turn. At a sixth of a turn: 9/16, 3/16, 3/16, 1/16; quarter turn: 1/4 each.
- Counts over starts: p is rational only at latch turns 1/3, 1/4, 1/6 (and their negatives) among all m/N, N <= 96 (scan; Niven's theorem by hand says only these), giving p = 1/4, 1/2, 3/4: every one dyadic. Every other latch turn, among them the eighth, gives an irrational p: no finite count over starts equals the odds. Best dyadic fits of cos^2(pi/8): 3/4 (error 0.10), 7/8 (0.021), 27/32 (0.0098), 55/64 (0.0058), 109/128 (0.0020), 219/256 (0.0019), 437/512 (3.8e-5).
- Quarter turns only (bare latch): readout flat on all 256 outputs at rounds 1, 2, 4, 5, 7, 8, 10, 11 and on ONE output at rounds 3, 6, 9, 12: the refocus is exact and every odd is a power of 1/2 (counts over starts).

C (WAL-155):
- 913 recounted: Critters is a bijection on 16 block states; the sum-of-products NOR circuit matches the rule on all 16; 424 NOR gates. Varied: with the four NOTs shared and the complement literals used directly: 220 NOR gates for the same function (matches all 16). So 424 is a property of how the circuit is written. NAND from four NORs: exhaustive, 4 inputs, correct.
- A NOR net whose counts over its starts give the box's odds, built here: a comparator "start < t" on m start bits by naive sum of products in NOR; two disjoint copies give p^2, p(1-p), p(1-p), (1-p)^2 with p = t/2^m exactly (counts over 2^(2m) starts; the joint counts are products since the bits are disjoint). m = 2 (t = 3): p = 3/4, 17 NOR gates: exactly the box's round-3 odds at a latch of a sixth of a turn (9/16, 3/16, 3/16, 1/16). Second read: at m = 2, t = 3 the comparator is a NAND of two fair start bits, and the two copies are independent because their bits are disjoint; this is BOT-062 (TopDown/Floor/RegionChance.every_dyadic, readings_indep), already proven. A look-up of the answer, not a piece of the bridge. For the eighth turn: m = 7, t = 109, 2589 NOR gates, joint error 3.4e-3, m = 5: 451 gates, error 0.017. The error falls with m but never reaches 0.
- Not tested: a fixed net of NOR gates whose counts over starts give the box's odds at EVERY round (the interference of later rounds). Not settled.

D (WAL-156), nine-slot one-way box of 894/895 (code read), no random generator:
- Uf is unitary, keeps charge exactly (commutes with Q), has no finite order up to phase on all 512 states (up to 60).
- Latch off: after 3 (and 6) beats u, d, e, nu return to themselves with chance 1 (2, 4, 5, 7, 8 beats: u and nu split 1/2, 1/2); proton and neutron do NOT refocus (5 and 4 outputs, chance to return 0.066 and 0.195 at 3 beats). So "every particle refocuses perfectly to itself" holds for the four singles, not for proton and neutron.
- Latch after beat 1 of a 3-beat day (895): quarter latch: u -> u_r 1/2, d_r+W+ 1/2; eighth latch: 0.8536, 0.1464 (again p and 1-p). nu, d, e unchanged. Latch last before the readout or first in the day: no effect on the four singles (they stay themselves). Charge is kept in every variant; reachable sets: u 2 states, proton 6, neutron 4.
- Exact long-run occupation (2000 days average of exact transition chances): u: 1/2, 1/2 for both latches; proton: four of its six states at about 1/6 each. The tower's 13/17 and 16/14 of 30 days are draws of a random generator (seed 7) from these chances, a sample and not a result.
- Varied (day length 1 to 6, quarter latch after beat 1): u splits at 1, 3, 4, 6 beats; at 2 and 5 beats u has one output but two reachable states over days. nu behaves the other way. The three-beat day is not special for u.
- Run 735 (the seam open a third of the day) has no code that does this: its code sums the E8 slabs in two groups. Not redone.

E (WAL-157):
- 746 in exact fractions: NOR with NOR 2, -1, -1 ninths; NOR with NAND -2, +1, +1. Every nonconstant pattern of a 3-cycle (6 of 8): correlation (covariance over spread) 1, -1/2, -1/2 exactly; spread 2/9 (the product of shares, BOT-135) for 100, 010, 001, 011, 101, 110. The NAND sign: cov(x, 1 - shifted x) = -cov(x, shifted x) for all 8 patterns (an identity).
- A lag covariance that is ONE cosine of the period: period 2: 2 of 2 patterns; 3: 6 of 6; 4: 6 of 14; 5: 0 of 30; 6: 8 of 62; 7: 0 of 126; 8: 6 of 254. So a single cosine is not special to period 3: periods 4, 6 and 8 have such patterns too (0011 and the repeats of 01, 001, 011). Among least periods they are 01, 001, 011, 0011, which is BOT-167's 'all the spread in the fundamental' (run 1299) in another form: lag covariance and harmonic power are a Fourier pair (second read).
- The angle between a stream and its shift, as vectors of counts, is arccos(-1/2) = 120 degrees. 2/9 as radians inside the cosine: not a count; not tested.

## Slips

- First scan for rational p counted latch turn 0 (m = 0) as a hit; fixed (m >= 1) and rerun.
- Prediction 5 wrong in part: the three-beat day refocuses u, d, e, nu but not proton and neutron.
- WAL-154 text says the odds hold at the focus; they hold at the first focus; later foci have other odds.
- My first reading of "12-tick rhythm" as the order of W itself was wrong for the fed box: the pair box with a bare latch has order 6 pairs (12 ticks) up to phase, and W alone has 12 at n = 6 and 8.

## Limits

- Floats for the amplitudes and eigenphases, tolerances 1e-8; exact forms of the odds checked as numbers (a + b sqrt2 with integer fit), not by Lean.
- Eigenphase groupings rounded to 4 decimals (as the tower did).
- Only n = 3..10 rings, latch slots 3, 6, 7 at n = 8.
- No test of a fixed net of NOR gates over all rounds; no code for 834, 837, 838, 912, 904, 914; 735's code does not match.

## What it is and is not

A rerun and one varied thing each. Proven: nothing here (no Lean). Computed: all of the above. By hand: Niven (rational values of cos at rational turns), the NAND identity. Readings: "the box holds no photon", "the box is the horizon", "the flush is the only source of chance".
