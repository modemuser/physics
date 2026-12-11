# Run 1284: the wall's complex turn built from gates (26 Nov, late)

Exploration: findings go on the map as leads until a second read. One round, exact, small,
exhaustive where it can be. numpy only; no random numbers inside the model. Lean beside it: `TopDown/Floor/GateTurn.lean`.

## Searched first

- `registry.py find`: "quarter turn gate wires", "conjugation relabel wire", "multiply by i gate", "two wires complex",
  "imaginary wire", "complex amount bits", "means of streams", "mix weights": nothing. "signed permutation": only
  BOT-238 (the box's 384 signed permutations of four slots; another question). "quarter turn": 35 records (BOD-008,
  BOT-126, BOT-129, BOT-226, BOT-227, ...); none reads an amount as wires. "dyadic": BOT-062 (box behind the wall
  from NOR).
- `seen.py` with the same words: nothing beyond MAP.md lines for BOT-238, BOT-226, BOT-227; `TopDown/Floor/RegionChance`
  (`every_dyadic`).
- Read: `TopDown/Floor/Twist.lean` (Part A: ring of one-wire gates, relabelling, parity), `TopDown/Floor/GateSeam.lean` (headers),
  `TopDown/Horizon/QuarterTurn.lean`, `TopDown/Horizon/QuarterCircle.lean` (coin at a quarter turn is −i·swap, `shift_pair` is
  +i·swap), `TopDown/Horizon/MirrorIsSignFlip.lean` (line walk `step`, D = diag(1, −1), G and E), `TopDown/Horizon/MirrorFourLinks.lean`
  (conjugation), records WAL-147, WAL-168, WAL-077, BOT-116, BOT-125, BOT-131, BOT-246.
- So no earlier record or run reads a complex amount as two wires of ones and noughts. New here (named as new): the
  reading "an amount = a real wire and an imaginary wire, a bit read as +1 (nought) or −1 (one)". It is the lead's
  reading, put in, not derived.

## Tested

(1) The eight signed permutations of two wires as maps on a + ib, each checked on the four states (exhaustive), and
which of them are Twist's rings of two (swap plus flips) and which are relabellings (flips only).
(2) The gate machine of the quarter-turn body on a ring of L places (L = 2..5): each place two amounts A, B, each two
wires; coin = signed permutation, move = shift. Every start (4^(2L) starts) against the map's walk
(MirrorIsSignFlip.step, θ = π/2 at every place, periodic), tick for tick, 8 ticks.
(3) The same with a horizon: θ = −π/2 on a stretch S (every stretch of a ring with L up to 6). The wire loops of the
machine, their lengths, their flip parities, inside, outside, at the edges.
(4) Means: streams of length n up to 4 (all of them), pair means, the eight operations; the machine of (2) run on
means (amounts with parts in [−1, 1]) against the complex walk.
(5) Turns by other angles: the largest size k at which k·e^{iθ} sends every pair of means into the square; a gate
construction for the eighth (pick by a clock of two, at half rate) and whether it reaches that size; the third.

## Predicted before (lead's guesses and mine)

- T1 (held, predicted): (x, y) -> (not y, x) is i·z on all four states; it is twistStep with flips (1, 0) at N = 2; order
  four; square = flip both = −z.
- T2: flip both = −z; flip imaginary = conj z; flip real = −conj z; swap = i·conj z; swap and flip the new real = i z;
  swap and flip the new imaginary = −i z; swap and flip both = −i conj z. My addition: the four rings of two (swap plus
  flips) are the turns ±i when their parity is odd and the mirrors ±i·conj when even; the four relabellings are 1, −1,
  conj, −conj. Relabelling by conj (one wire) turns the i ring into the −i ring (moves the flip; parity kept).
  Horizon results: WAL-160's D flips BOTH wires of B (−1 on one amount of the pair), not conj; WAL-168 is conj (flip the
  imaginary wire of every amount inside); the coin −i·swap is a signed permutation of four wires; time reversal is
  conj with links reversed (a relabelling plus a rewiring).
- T3 (predicted held, and stronger than asked; second read: finite streams, a function of the start, exact with no loss): ANY machine whose outputs are streams of ones and noughts, gates or
  not, that turns pair means by e^{iθ} must have e^{iθ} in {1, i, −1, −i}: the constant start (1, 1) has means of size
  √2 and the only points of the square of that size are its corners. The largest size for another angle is
  k = 1/(|cos θ| + |sin θ|): an eighth 1/√2 (size squared half kept, half lost), a third √3 − 1 (4 − 2√3 ≈ 0.536 kept).
  A third cannot be done at ANY size on means of finite streams (they are fractions, and k·cos, k·sin both fractions
  would make √3 a fraction). The eighth at its largest size: (a, b) -> ((a − b)/2, (a + b)/2), reached by a pick
  clocked by a ring of two at half rate.
- T4: the gate machine equals the walk on every start (prediction: exact, it is a signed permutation per tick). The
  quarter-turn body does not move: B at x−1 and A at x hand to each other; so the wires fall into loops of length two,
  each with ONE flip (odd): each loop is T1's ring. With the horizon: a mirrored coin adds a flip on every output wire
  of its place; a loop gets one flip per place of S among its two places: deep inside two (parity kept, removable by
  relabelling: WAL-160's G), outside none, at each edge ONE: the edge loops turn from odd to even, which no relabelling
  undoes (Twist.parity_moved). So the seam of the gate machine is exactly WAL-160's E, and at the edge the turn becomes
  a mirror with still states. Answer, in this one case: the part of the horizon no relabelling removes is one flip on each wire ring of an edge link, against the body's rule. (Second read: in Twist's own terms this makes the edge ring EVEN, untwisted; the body's rings off the edge are the twisted ones.)
- T5 (undecided predicted): the rapidity shift multiplies e^φ by i (same map as T1's ring), and sends (cosh, sinh) to
  +i·swap, the MIRRORED coin; on wires +i·swap is the coin relabelled by D (flip B's wires): same loop parities. But it
  acts on a place's shares, not on a passing amount, and nothing iterates it a tick. Related, not the same.

## Results

Run: `run.py` (2.5 min), output `run.log`, `results.json`. Lean: `TopDown/Floor/GateTurn.lean`, 48 theorems, checked
with `lake env lean -DautoImplicit=false` (no errors, no sorry). Every prediction held. Nothing failed. Missed (second read): the edge loops' still states are WAL-173's states at 0 and π on two adjacent places, already on the map; the even edge ring is untwisted in BOT-218's sense.

(1) The eight signed permutations of two wires, on the four states (counted, exhaustive; and proven in Lean):

| wires | acts as | order | still states | as Twist |
|---|---|---|---|---|
| nothing | z | 1 | all | relabelling (0,0) |
| flip imaginary | conj z | 2 | none | relabelling (0,1) |
| flip real | −conj z | 2 | none | relabelling (1,0) |
| flip both | −z | 2 | none | relabelling (1,1) |
| swap | i·conj z | 2 | (0,0), (1,1) | ring of two, flips (0,0), parity 0 |
| swap, flip new imaginary | −i z | 4 | none | ring, flips (0,1), parity 1 |
| swap, flip new real | i z | 4 | none | ring, flips (1,0), parity 1 |
| swap, flip both | −i·conj z | 2 | (0,1), (1,0) | ring, flips (1,1), parity 0 |

So a ring of two of odd parity is a turn (±i), of even parity a mirror (±i·conj): proven for every flip pattern
(`ring_odd_turn`, `ring_even_mirror`). Relabelling the imaginary wire (conj) carries the i ring into the −i ring
(counted; `conj_moves_flip`).

(2) The gate machine of the quarter-turn body equals the map's walk (θ = π/2, MirrorIsSignFlip.step) on every start, every
tick of 8, rings of L = 2, 3, 4, 5 places (every start, 4^(2L) of them, for every stretch S: 256·4, 4096·8, 65536·16, 1048576·32 runs): largest
difference 1.3e-15 (rounding of cos π/2 in numpy). Proven exactly on the line ℤ for every start and stretch
(`gate_is_walk`).

(3) Wire loops: on every ring and every S, all loops have length two (the quarter-turn body does not move: B at x−1 and A at
x hand to each other). Loops with neither or both places in S have parity 1 (odd: a turn by ±i, no still state); loops
with exactly one place in S (the horizon's edges) have parity 0 (even: a mirror, with still states). Counted on all S for
L up to 5; proven on ℤ (`loop1_step`, `loop2_step`, `loop1_parity`, `loop2_parity`, `loop_parity_edge`,
`plain_loop_never_still`, `edge_loop_still`). On a ring of 8 with S = {2, 3, 4}: the loops at (1,2) and (4,5) are even
(flips 0 and 2), all others odd. Relabelling B's two wires on S (WAL-160's G): the flips left over, against the plain
machine, are exactly the four wires into B at places 1 and 4, i.e. B at x where exactly one of x, x+1 is in S: WAL-160's E
(counted). One place's mirrored coin is the plain coin relabelled by flipping B's wires (`mirrored_coin_is_relabelled`).

(4) Means: the eight operations act exactly on the means of every stream of length 1 to 4 (2720 cases, difference 0;
proven `mean_turn`, `mean_mirror`). The machine run as two separate machines, their decoded amounts averaged, plain rule only (S empty) (8658 pairs, a fixed stride through the starts
chosen by the experimenter, L = 3, 6 ticks) gives the walk on the mean amounts, difference 9e-16.

(5) Other angles: k_max = 1/(|cos θ| + |sin θ|) (proven `scaled_turn_iff`): eighth 1/√2 (size squared kept 1/2, lost 1/2;
`eighth_size`), third √3 − 1 = 0.732 (kept 4 − 2√3 = 0.536, lost 2√3 − 3 = 0.464; `third_size`). The eighth at its
largest size, (a, b) -> ((a − b)/2, (a + b)/2), is reached by a pick clocked by a ring of two at half rate (output a_t, not
b_t on the real wire, a_t, b_t on the imaginary wire): exact on all 84 streams of length 1 to 3 (counted, not in Lean).
It doubles the output's length and copies bits: not one to one. A third cannot be done exactly at any size by any machine
on finite streams (`no_third_turn`: means are fractions, √3 is not). Any machine at all that turns means by a unit turn
turns by a whole number of quarter turns (`only_quarter_turns`).

T5: the mirrored coin at a quarter turn does to (cosh φ, sinh φ) exactly what the rapidity's quarter turn does
(`neg_quarter_coin_is_shift`). The plain coin does minus that (QuarterCircle.coin_is_minus_shift). Multiplying an amount by
i is T1's ring. Related, not the same: the shift acts on the place's shares (they become −α/u and ω/u, not counts), and
nothing in the machine iterates it a tick.

## Slips

- First version of run.py looped in plain Python over 1M starts (too slow); stopped and vectorised over starts. Same rules.
- In Lean: `decide` cannot decide equalities of reals; `Fin.sum_univ_two` does not fire on `Fin (1 + 1)`. Fixed.

## Limits

- Amounts as two wires read as ±1 is a reading put in (new), not derived. Amounts of other sizes enter only as means.
- Only the quarter turn (θ = ±π/2). General angles: only the bounds of (5). Where the squares rule comes from (BOT-125):
  not reached. Four links: not reached (WAL-167 says no table at a place does the mirror there).
- The empty amount (nought) has no single-tick state; it is a mean (a stream half ones). So (2) and (3) hold for starts with every amount at every place in ±1±i only: the body is everywhere. A packet is reached only as a mean of separate machines (second reader, exact by linearity, with the horizon on). The net is wires and NOT gates in disjoint rings of two: no NOR, nothing lost; light (θ = 0) is such a net too.
- That the horizon of the machine sits where S changes is assumed (S is put in).

## What it is and is not

It is BOT-131's bridge in one special case, on states with every amount ±1±i: at a quarter turn the map's body walk IS a net of wires and NOT gates, exactly, and
the horizon's mirror IS a relabelling deep inside plus one flip per edge loop that no relabelling removes (it untwists that loop), which turns that loop from a turn
into a mirror. It is not a bridge for any other angle, and it does not derive the two-wire reading.
