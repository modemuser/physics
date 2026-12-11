# Run 1255: the gate's heat as the mark (WAL-142, tested)

A probe, one round, no Lean here (the Lean side is `TopDown/Horizon/GateHeat.lean`). Folder name
checked free before creating it. numpy only, `.venv/bin/python sims/run1255/run.py`.

Words: a tick is a 0, a bit is a 1 (P1). "Tick share" of a stream = its share of zeros. A NOR hands
on a bit only when two ticks meet. "The keep" (heat) is what the gate does not hand on: nothing when
it hands on a bit, one of three values when it hands on a tick (`GateHeat.keep3`; forced up to a
relabelling on the tick side by `GateHeat.keep_lossless_iff`; 'nothing' on the bit side is keep3's
choice, and keep3 is one-to-one on the four inputs, so it holds what the inputs hold).

## Searched first
`registry.py find`: "gate heat", "NOR keep reversible", "heat mark wall" (no record holds half of
those words), then single words "heat", "NOR", "reversible" (49 records under "heat"; the ones that
bear: WAL-142 itself, BOT-062 the box behind the wall from NOR, BOT-057 withdrawn NOR of three,
BOT-058 the tick as events of two, BOT-061 NOR to NAND lead, BOT-066 NAND valve, BOT-085 NOR in the
tick is a pattern of signs, WAL-009 "ticks lost are bits gained" read off the steady counts, WAL-016
a bit swapped for a tick). `seen.py`: "gate heat" (nothing), "reversible NOR garbage" (nothing),
"NOR gate" (TopDown/Floor/RegionBehindHorizon, TopDown/Floor/NandLoop, notes/lab_notes.md line 273: "a plain
overwriting NOR erases"), "heat wall bit" (nothing). Read in full: WAL-142, QUA-100, QUA-096,
QUA-089, QUA-092, QUA-093, QUA-095, BOT-062, BOT-058, BOT-061, BOT-085, WAL-124, WAL-131, WAL-134,
WAL-139, WAL-141; TopDown/Floor/RegionBehindHorizon (norB, norx, Bennett, nandCirc), TopDown/Floor/HorizonFairness
(nandW, wall_prob 3/4), TopDown/Horizon/OnesAndZeros (carry rule); runs 1252 and 1254 (notes and run.py).
Found before any test: WAL-142's own open note already says by hand that no lossless 2-in 2-out gate
makes a NOR and that unlinked streams give the square and one stream on both wires does not.
Nothing on the map gives a bridge from gates to amounts on links.

## Tested
* R1. Two amounts x, y (bit shares; tick shares a = 1 − x, b = 1 − y) made into streams by the carry
  rule (ones up to t = floor(c0 + t·x), `carry_is_floor`), fed tick by tick to one NOR. Share of bits
  handed on against a·b. Cases: same amount, starts equal / shifted by a rational / shifted by an
  irrational; different amounts (rational, irrational and rationally independent). Single streams too.
* R2. Per tick: heat made exactly when a tick is handed on? Counts of ticks in, bits in, bits out,
  ticks out, heat; which identities hold.
* R3. Layers of NOR. (T) a tree: 2^K carry streams of one amount at the leaves with starts spread by
  the golden part (c_i = frac(i·g)), each layer NORs neighbours; (T') the same with leaf amounts all
  different (x_i = frac(x + i·√2/100), rationally independent); (D) one stream NOR'd with itself
  delayed by d ticks (d = 1, 7), layer after layer. Tick share per layer against the unlinked map
  a → 1 − a².
* R4. The pair runs of 1252/1254 (Bell's four settings a0 = 0, a1 = π/4, b0 = π/8, b1 = 3π/8; S =
  E00 − E01 + E10 + E11) with a NOR at the meeting place M in place of the bare counter. How the gate
  is fed is a choice, put in; two ways:
  - Feed E (event's two wires): at M the pair's amount arrives as two parts, the 'same' share p =
    cos²(b − a) and the 'different' share 1 − p (sum and difference of the event of two); each part
    goes through a carry counter at M; the two carry bits (u, v) go into one NOR. The keep (u, v) =
    (1, 0) reads 'same', (0, 1) 'different', (1, 1) and no keep are no mark.
  - Feed H (as 1252): the NOR's two inputs are A's own half-counter bit and M's 'same' carry bit.
    (answer, keep) gives back both, so marks as in 1252 when the keep is there.
  Cases: (C1) carry remainders kept over pairs, heat written each pair (marks read from the keep);
  (C2) remainders kept, heat thrown away (marks from the answer alone); (C3) remainders fresh each
  pair, heat thrown away; (C4) remainders fresh, heat kept and handed back into the next pair: (a)
  the norx way, the kept inputs xored onto the next pair's inputs; (b) put in: the keep's index k
  (0, 1, 2) sets the next start of M's counter to (k + 1)/4, none to nothing (as run.py does;
  k/3 was the plan and gives S = −2, second reader).
  Fixed settings (four runs, N pairs each) and mixed settings (experimenter's choice each pair by
  numpy default_rng(1255), fixed seed; no random number inside the model). N = 8, 100, 1000, 1e4, 1e5.
  Each end's own share of ones per own and far setting.

## Predicted before (written and saved before the first real run)
The lead's:
* P1 (L1 to L3): hold; they are counts.
* P2 (L4): the 3/4 is the floor's 3/4 mirrored under ticks and bits swapped, not the same object.
* P3 (R1): the product fails when the two remainders are linked (equal starts give no square) and
  holds in the long run for an irrational shift.
* P4 (R2): heat is made exactly when a tick is handed on; so marks go with ticks handed on, not with
  bits handed on. Does not know what adds up.
* P5 (R3): linked streams do not follow a → 1 − a²; expect them to lock early.
* P6 (R4): the NOR's heat alone does NOT do the counter's job; Bell's sum stays at most 2 unless the
  carry's remainder is kept from pair to pair. The least sure.

Mine, where I differ or add (by hand, before running):
* L1 to L5 are now proven (GateHeat.lean passed before this run was written), so P1, P2 are
  settled there: the keep event is OR(x, y) = NAND(¬x, ¬y): the floor's heat with ticks and bits
  swapped on the inputs; under the full swap the floor's NAND becomes the NOR and its heat becomes
  "a tick handed on". Not the same object: the floor's heat is the wall bit itself (an answer that
  is written); the gate's heat is what is not handed on, three values, not one bit.
* R1, same amount: I differ from P3. Two carry streams of ONE amount x are codings of one rotation
  by x seen from two phases θ and θ + δ; a tick falls when the phase is in [0, a). Both tick when
  θ is in the overlap of [0, a) and [0, a) − δ, so for x irrational the share of bits handed on
  tends to L(d) = max(0, a − d) + max(0, a + d − 1), d = δ mod 1, NOT a². Equal starts: L = a (no
  square, exactly, `same_wire`). An irrational shift does not help: the product holds only at the
  special d where L(d) = a². So P3's second half fails, I predict.
* R1, different amounts with 1, x, y rationally independent: the two phases fill the square evenly,
  so the share tends to a·b for every pair of starts. Rational amounts: periodic, the share is an
  exact fraction set by the starts, a·b only by accident. Single streams: tick share within 1/n of
  a at every n (carry_within_one).
* R2: heat iff a tick handed on, exactly (Lean `heat_count`). Identities by hand: B + H = n; ticks
  in = 2B + M, bits in = 2·N11 + M, H = M + N11 (M = mixed inputs, N11 = two bits in). So "ticks in
  = bits out + heat" holds iff B = N11 (as many tick-tick meetings as bit-bit ones); it fails in
  general and holds only on average for tick shares 1/2 unlinked. Nothing else adds up.
* R3: even for unlinked streams the map a → 1 − a² has its resting share at the golden part 0.618,
  and it is unstable (slope −1.24), so unlinked layers end in a flip between all ticks and all bits.
  Linked carry streams (one amount) follow the overlap rule, not 1 − a²; I expect them also to end
  in the flip 0/1, possibly faster (P5's "lock early"), and in (D) with d = 1 a short cycle.
  Leaves of different amounts (T'): close to the unlinked map for the first layers, then drift.
* R4: by hand. Feed E, C1: after the first pair the two counters' remainders add to one, so exactly
  one of u, v fires each pair: the NOR always hands on a tick and the keep is 'same' or 'different';
  this is the kept counter K of 1252 shifted by nothing: S → 2√2, the first pair unmarked. So the
  heat is where the mark is read, and the remainder does the counting. C2: the answer is a tick at
  every pair after the first: no mark can be read; S not defined (any rule from the answer alone
  gives E independent of the settings, |S| ≤ 2). C3 and C4(a): both counters start at nothing and
  p < 1, so neither fires: the NOR hands on a bit every pair, no heat ever, no mark ever. C4(b): the
  same (the first keep is none, so the start stays at nothing).
  Feed H: C1 is 1252's K (S → 2√2). C3: 'same' is 0 at every pair (fresh, p < 1), B = −A: S = −2.
  C4(b): a finite set of kept values at M; at fixed settings any M that keeps only finitely many
  values is eventually periodic, so each E is a fraction, never ±1/√2; but S can exceed 2 (a fixed
  start gave 4 in 1254). So P6's "at most 2" I expect to FAIL for some heat-only variant, while
  "heat alone does not give cos 2(b − a)" holds.

## Results
All computed by run.py (results.json), one round, 14 s. "By hand" and "reading" are marked.
Lean: `TopDown/Horizon/GateHeat.lean` passed `lake env lean` (exit 0, no sorry, axioms propext,
Classical.choice, Quot.sound only) before this run.

### R1: carry streams into one NOR (n = 100 to 1e6; amounts and starts as listed)
* Same amount, equal starts (x = 1 − g, √2 − 1, 0.5 + √2/10): bits handed on = the tick share a
  (0.61803, 0.58579, 0.35858 at 1e6), not a² (0.382, 0.343, 0.129). HELD (lead and mine; proven
  exactly in Lean, `same_wire`, `carry_same_start`).
* Same amount, shifted start: the share is the overlap L(d) = max(0, a − d) + max(0, a + d − 1)
  to 5 digits at 1e6 for every shift tried (1/2, 1/3, 1/10, g, √2 − 1, 0.05·g), rational or
  irrational alike. E.g. x = 1 − g: shift g gives 0.23607 against a² = 0.38197; x = 0.5 + √2/10:
  shifts 1/2, g and √2 − 1 give 0 (two such streams never tick together). The product does NOT
  come for an irrational shift. Lead's P3, second half, FAILED; my overlap rule HELD (computed).
* Different amounts, 1, x, y rationally independent (three pairs), three starts each: share within
  4e-5 of a·b at 1e6 for every start. HELD (mine). The lead's "holds for an irrational shift" is
  true when what differs is the amount, not the start.
* Amounts close: Δx = 1.4e-3 gives 0.38111 against 0.38109 at 1e6; Δx = 1.4e-5 gives 0.38361
  against 0.38196 at 1e6 (0.612 at 1e3, still the linked value): the product comes only after
  many times 1/Δx ticks. A reading: "unlinked" is a matter of how long one looks.
* Rational amounts (exact integers, 1000 periods): same amount: a set by the starts, not a²
  (1/3,1/3: 0.667 or 0.333 against 0.444; 1/2,1/2: 0.5 or 0 against 0.25). Different amounts with
  denominators 3 and 5: exactly a·b = 0.4 for all four starts tried. 3/7 and 2/7 (one
  denominator): 0.429 or 0.286 against 0.408. So for rationals the product is exact when the two
  periods are coprime (by hand: the pair of phases then runs over the whole grid of joint values),
  otherwise not. Not predicted by me; found.
* Single streams: each stream's count of ticks within one of n·a at every n checked (largest
  error 0.83). HELD.

### R2: heat against what is handed on (n = 1e5, five pairs of streams)
* Heat is made at exactly the ticks where a tick is handed on, in all five (computed; proven in
  Lean, `heat_count`). Lead's P4 first half HELD: marks go with ticks handed on.
* Identities that hold in all five (and by hand for every stream): B + H = n; ticks in = 2B + M;
  bits in = 2·N11 + M; H = M + N11 (B bits handed on, H heat, M mixed inputs, N11 two bits in).
* "Ticks in = bits out + heat" FAILS: the excess is B − N11 exactly (20383, 23607, 10000, 14013;
  0 only for x = y = 1/2 linked, where N00 = N11). "Ticks lost = bits gained" (WAL-009's reading)
  is not tested by this: ticks lost minus bits gained is n for ANY two streams, an identity, since
  2n counts go in and n come out (WAL-009 is a statement about a fixed total; here the total halves; one wire
  a tick is gone from the handed-on side). It is all there only when the heat is counted as the
  kept wires: with the floor's `norx` the two inputs pass through, and then every count is
  conserved trivially. So nothing adds up beyond the counting by input type; the one exact relation
  is "heat plus bits handed on = ticks of the gate".

### R3: layers of NOR (n = 2e5 ticks, 10 layers, tick share per layer)
* Unlinked map a → 1 − a²: its resting share is the golden part 0.618, unstable (by hand: slope
  −1.24); from any other start it ends in the flip all ticks / all bits. HELD (by hand, computed
  for the map).
* (T) one amount at all 1024 leaves, starts spread by g: does not follow the map. x = 0.5: 0.879,
  0.242, then 1, 0, 1, 0 from layer 3 (the map is still at 0.81). x = 1 − g (a = 0.618, the map's
  resting share): 0.764, 0.472, then the flip from layer 3, while the map stays at 0.618 for ever.
  x = 0.7: flip from layer 1. x = 0.3: no flip in 10 layers, wandering 0.30 to 0.90. Lead's P5
  ("lock early") HELD for three of four amounts; for x = 0.3 it did not lock in 10 layers.
* (D) one stream NOR'd with itself delayed by d (on a ring of n ticks): a cycle of two from layer
  1, at values set by the amount and d: 0.764/0.472 (a = 0.618, d = 1), 0.708/0.584 (d = 7),
  0.7/0.6 and 0.7/0.4 (a = 0.7), the flip 1/0 (a = 0.5, 0.3 with d = 1). Not the map; a
  resting cycle that is not 0/1. My "ends in the flip" FAILED for (D) in four of eight.
* (T'') leaf amounts within 1e-3 of each other: close to the map for the first layers (x = 0.5:
  0.751, 0.425, 0.819, 0.316 against 0.750, 0.437, 0.809, 0.345), then slower than the map;
  a = 0.618 stays near 0.618 for four layers and then drifts down (0.53 at layer 10), as an
  unstable resting share would. Nearly unlinked streams follow the map, roughly.
* (T') leaf amounts spread over the whole circle: SLIP in the design: neighbouring leaves have
  nearly equal amounts but the leaves differ among themselves, so the mean share is not the map of
  the mean share (by hand: layer 1 should be near 1 − mean of a², 0.667; got 0.682). It stays in
  0.36 to 0.86 for 10 layers with no flip. Not read further.

### R4: gates at the meeting place (Bell's four settings; fixed: four runs of N; mixed: seed 1255)
Feed E (the event's two parts p and 1 − p, each through a carry counter at M, into one NOR):
* C1, remainders kept, heat written and read as the mark: the NOR hands on a tick at every pair
  but the first (pair one: both counters below one, a bit handed on, no heat, no mark). The keep
  is (1, 0) 'same' or (0, 1) 'different'. Fixed: S = 2.857 (N = 8), 2.869, 2.831, 2.8287, 2.8285
  (1e5), every E within 1.1e-5 of cos 2(b − a) at 1e5. Mixed: S = 2.89 (1e3), 2.841 (1e5), E within
  0.0063. Single places: A's share 0.5 for each own and far setting; B's 0.494 to 0.506 at 1e5.
  The 'same' bits are 1252's kept counter K's bits exactly (by hand: the u counter is K's counter;
  the v counter is its mirror, their remainders add to one after the first pair). HELD (mine).
  Second reader: so v = 1 − u at every pair after the first, the NOR's input is (u, not u), it hands
  on a tick whatever the settings, and the keep is u itself: the gate does nothing; the mark is K's
  bit renamed heat. The second counter adds nothing. In feed H C1, too, (answer, keep) is the input
  read back. p = cos²(b − a) at M is put in (as in 1252 and QUA-090), so 2√2 is the law fed in.
* C2, remainders kept, heat thrown away: the answer is a tick at every pair but the first; no
  mark can be read; S not defined; nothing of the settings is in the answers. HELD (mine).
* C3 (fresh, heat thrown) and C4a (fresh, heat handed back by xor onto the next inputs) and C4b
  (fresh, keep's index sets the next start, put in): neither counter ever reaches one (p < 1), the
  NOR hands on a bit at every pair, no heat is ever made, no mark ever. HELD (mine).
Feed H (as 1252: the NOR's inputs are A's half-counter bit and M's 'same' carry bit):
* C1: (answer, keep) gives back both inputs, so the marks are 1252's K bit for bit: S = 2.25,
  2.82, 2.826, 2.8282, 2.8284 (fixed), 2.84 mixed at 1e5. HELD.
* C2: no keep, no mark: the answer alone (a bit when A = 0 and 'different') does not give the
  pair's 'same'. S not defined.
* C3, C4a: 'same' is 0 at every pair: S = −2 at every N, fixed and mixed. HELD (mine).
* C4b, put in (a counter at M fresh each pair, started at (index + 1)/4 of the last pair's keep,
  at nothing when none): a finite set of kept values. Fixed: S = 2.5, 3.88, 3.988, 3.9988, 3.9999,
  correlations +1, −1, +1, +1 (not cos 2(b − a)). Mixed: S = 3.25 (1e3), 3.26 (1e5), every E off
  by up to 0.29. And B's own share changes with the far setting: at b0 0.374 (a0) and 0.378 (a1),
  at b1 0.499 (a0) against 0.376 (a1), at 1e5. Lead's P6 "Bell's sum stays at most 2 unless the
  remainder is kept": FAILED for C4b (S near 4). P6 "the heat alone does not do the counter's job":
  HELD in every case: no case without a kept remainder gives cos 2(b − a). By hand: an M that keeps
  only finitely many values is, at fixed settings, eventually periodic, so each E is a fraction,
  never ±1/√2. (Second reader: right for a fixed rule of finitely many states with the settings
  fixed, or drawn with rational chances; it rules out exactness only: a big enough finite M comes as
  near as wished, and floats are finitely many values too. Every finite N gives fractions anyway.)
* So the lead's P6 is right in substance and wrong in its bound. Second reader: the bound was
  already contradicted on the map (QUA-095: one fixed start, nothing kept, gives 4); any M that
  holds both settings can give 4 with no memory at all. C4b's S is set by the put-in map from keep
  to start (k/3 gives −2; a fixed start 1/2 gives 4), not by the heat. At fixed settings B's share is
  0.5 in every case; the far setting shows in B's share only in the mixed run, and B's mark is made
  at M (QUA-089): a far setting in a mark's share, not a mark ahead of the cone (QUA-090).

## Slips
* Mixed runs, feed E C1: 5 of 1e5 pairs with no keep and 4 with keep (1, 1): floating point
  (the two remainders should add to exactly one; in floats they drift and near ties split both
  ways). Not chased; 9 pairs of 1e5, the S above is with them counted as unmarked.
* R3 (T'): compared a mean against the map of the mean; not the right test (see R3).
* In run.py a leftover empty loop in r1 (does nothing).
* My R3 prediction "even linked streams end in the flip" failed for (D) and for (T) at x = 0.3.

## Limits
* R1: three irrational amounts, seven shifts, three pairs of different amounts, five rational
  pairs with four starts each; n up to 1e6 (rational: 1000 periods). Floats for irrationals.
* R2: five pairs of streams at n = 1e5.
* R3: four amounts, three trees of 1024 leaves, two delays, 10 layers, n = 2e5 on a ring for (D).
* R4: Bell's four settings only; N = 8 to 1e5 fixed, 1e3 and 1e5 mixed with one seed (1255).
  Feed E and feed H are put in (two ways of feeding the gate); C4b's quarter starts are put in.
  How a far place's turned amount reaches M as p and 1 − p (two parts of the event of two) is a
  reading of QUA-089, not derived; the half-counter at A is put in as in 1250 to 1254.
* No Lean in this folder; the gate statements are in `GateHeat.lean`.

## What it is and is not
It is: a computed check that the gate's heat can be the mark at the meeting place, and only where
the amount has first been turned into ones and zeros by a carry counter whose remainder is kept
from pair to pair: then the keep says 'same' or 'different' at every pair and the joint numbers
follow cos 2(b − a) (as 1252's K, bit for bit). Without the kept remainder the gate never makes
heat at Bell's settings (feed E) or makes heat that carries no setting (feed H); a finite kept heat
put back as a start gives wrong correlations and S near 4. And: two carry streams of one amount are
linked for every start; the square comes only for amounts that are rationally independent (or
rational with coprime periods); layers of such streams do not follow 1 − a².
It is not: a derivation of the gate from the model (no bridge from gates to the amounts and the
event of two), nor of why the meeting place has a counter, nor of where the kept remainder lives.
In every case that marks, the keep is the gate's input read back (feed E: the NOR hands on a tick at
every pair and the keep is K's bit; feed H: (answer, keep) gives back the inputs). So the run does
not show the heat doing anything that keeping the inputs would not; all the counting is the kept
remainder's, and WAL-142 does not name it (second reader).
