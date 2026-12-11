# Run 1253: the record as the amount itself, the meeting as the event of two (QUA-092, third question)

Probe, one round, no Lean. Question (QUA-092, three): what carries a record from a reading place to
the meeting place (QUA-089)? Candidate tried: only parts the map has. The record is the amount
itself, turned at the reading place by its setting (a turn on single wires, nothing written),
sent on one link a tick; the meeting is the event of two (BOT-008, BOT-009, BOT-010) or the
meeting of two χ (BOT-102).

## Searched first

`registry.py find`: "record carry meeting", "event of two Bell", "amount turned phase meeting",
"shared grid two places", "record reading place": no record holds half of the words (the finder
asks for half). `seen.py` with the same words: nothing. Read by id: QUA-089, QUA-088, QUA-090,
QUA-091, QUA-092, WAL-134, WAL-141, QUA-035, QUA-028, QUA-076, BOT-008, BOT-009, BOT-010,
BOT-092, BOT-102, BOT-103; Lean `TopDown/Horizon/HorizonShows` (`shows_is_sum`,
`own_turns_keep_sharing`), `TopDown/Chi/ChiFromQuaternion.meet_is_re_mul` (the meeting is
t_a t_b − x_a·x_b = Re(q_a q_b) for the four numbers as a real quaternion; Re(q_a q̄_b) is the
plain sum t_a t_b + x_a·x_b), `TopDown/Rule/SquaresForced`; run 1250 (`run.py`: carry counter, Bell's
sum), run 1251 notes. Nothing on the map sends an amount through two turns and meets it again;
QUA-091 already says an amount whose phase the setting turns passes its test, untested further.

## Tested

(1) A net S → A → M and S → B → M (arm lengths equal, 3 and 3, and unequal, 3 and 5), one link
a tick. S splits one amount by an event of two (1 → 1/√2, 1/√2). Amount complex (one wire with
a phase): a turn on a single real wire can only flip a sign, so a setting angle on one wire needs
a phase; the same with two real wires per arm turned by a rotation (that is an event of two with
an angle, not the forced one; shown equal). A multiplies its arriving amount by e^{ia}, B by
e^{ib}; nothing kept or written there. At M one event of two on what arrives that tick. Squares
on the two outputs against a, b. Pulse (one amount, one tick) and steady stream (S sends each
tick, with no phase per tick and with a phase w per tick).
(2) The meeting of two χ: (2a) the four numbers (t; x) of two light-like χ, the setting turning
x by a in space; Re(q_a q_b) and Re(q_a q̄_b). (2b) a χ as a quaternion amount q (BOT-103), the
setting turning the amount (q → u_a q, u_a = cos a + j sin a); Re(q_a q̄_b) of the amounts,
squared or not; and the meeting of their squares (|q|²; q i q̄).
(3) The grid: Ψ = I/√2 on four wires, one wire per joint possibility, A turns index i, B index j
(R_a Ψ R_bᵀ). (3a) the four wires pass A and then B: squares at M. (3b) two arms (A's two
wires turned only at A, B's two only at B) and any linear step at M (200 random orthogonal 4×4
maps, fixed seed, standing for any arrangement of events of two and turns): do any squares at M
hold the part cos 2(b − a) of the cells? Fourier coefficient at (2, −2) in (a, b).
For shares at M: QUA-088's carry counter at M kept over N pairs (N = 8, 16, 100, 1000), four runs
at fixed settings; correlation; Bell's sum; best settings by a search over a grid of 48 steps a
side (analytic correlation). Single places: A's square at every tick against b; with M's outputs
sent back to A, the first tick at which A changes with b; total of squares each tick.

## Predicted before (ours, written before the run)

(1) shares cos²((b − a)/2) and sin²((b − a)/2); correlation cos(b − a); Bell's sum up to 2√2 at
settings twice as wide as Bell's for cos 2(b − a). Unequal arms: the amounts miss each other
unless something waits. (2) cos(b − a) before squaring. (3) unknown; suspect the grid's joint
amount is not carried by amounts on the links of one net as a product of two arms.

Mine, where they add or differ:
- (1) holds as we say for a pulse. For a steady stream with no phase per tick the arms meet at
  any lengths and give the same shares (each meeting then pairs amounts sent at different ticks:
  not one pair). With a phase w per tick, the share shifts by w times the difference of lengths.
- (1) The event of two gives a share LINEAR in the overlap of the two amounts: ½(1 + cos θ) =
  cos²(θ/2), θ the difference of the turns. So the half angle is forced by the event, whatever
  the turn; cos²(b − a) at M needs the amounts turned by 2a and 2b.
- (2a) Re(q_a q_b)/2 of two light-like χ turned in space = sin²((b − a)/2) (or cos² for χ sent
  opposite ways); same half angle as (1). (2b) Re(q_a q̄_b) = cos(b − a); squared, cos²(b − a):
  the cells' form, but fourth order in the amounts, which no event of two on the amounts gives;
  the meeting of the SQUARES gives it at second order in the squares, which needs each reading
  place to form the square (a step that is not linear: put in).
- (3a) four wires through A then B give the cells exactly at M. (3b) no: from two arms every
  square at M has no part at (2, −2) in (a, b), so the cells are out of reach with turns by a, b;
  that part is (1, −1) only. So the grid's joint amount is not two arms.
- Bell: at M with one kept counter, sum above 2 from about eight pairs, 2√2 as N grows.
- The objection: with nothing written at A or B, this is one amount going two ways and read once
  at M (an interferometer with a turn in each arm). A local wave does it; Bell's argument is not
  tested, because no mark is made at either end. To be a pair, each end must make a mark of its
  own at reading (then QUA-088 bounds the sum by 2 unless the end marks are not functions of
  local things), which QUA-089 forbids.

## Results

All numbers computed by `run.py` (5 s) unless marked by hand. Settings a, b on a grid of 24 steps
of 2π/24 each (576 pairs of settings) for the forms; nets: two arms of 3 and 3 links, 3 and 5 links.

(1) Event of two at M, complex amount, turn e^{ia} at A and e^{ib} at B. HELD (our prediction).
- Equal arms, a pulse: the two outputs hold cos²((b − a)/2) and sin²((b − a)/2) (largest gap
  8e-16 over the 576 pairs); not cos²(b − a) (gap 1). Total of the two outputs 1.
- Unequal arms (3, 5), a pulse: the two amounts arrive at ticks 3 and 5 and each meets nothing:
  ¼, ¼ at each tick, ½ and ½ in all, for every a, b. They miss each other, as predicted. Nothing
  in the model waits; a place that holds an amount for two ticks would be new.
- Unequal arms, steady stream (S sends each tick, no phase per tick): from tick 5 on, each tick
  the shares are again cos²((b − a)/2), sin²; but each meeting joins an amount sent at tick t − 3
  with one sent at t − 5: two different sendings, not one pair.
- With a phase w = 0.3 per tick at S: the share is cos²((b − a − w(LB − LA))/2) (by hand at
  a = 0.3, b = 1.1: cos²(0.1) = 0.990, computed 0.99). My written form had the sign of the shift
  wrong (slip). Equal arms: no shift, gap 2e-16.
- Two real wires per arm turned by a rotation, M pairing wire with wire: the two sum wires
  together hold cos²((b − a)/2) (gap 7e-16); each single wire depends on a and b apart (at
  a = 0.3, b = 1.1: 0.496, 0.352; at 0.8, 1.6, same b − a: 0.111, 0.737). Only the sum is a share
  of b − a. The real form is the complex one written on two wires; nothing gained.
- Why the half angle (by hand): the event's sum wire holds |u + v|²/2 = ½(|u|² + |v|²) + Re(u v̄),
  linear in the overlap of the two arriving amounts; with |u|² = |v|² = ½ it is ½(1 + cos θ) =
  cos²(θ/2), θ the difference of the two turns. So the event forces the half of whatever angle the
  amounts are turned by. cos²(b − a) at M needs the amounts turned by 2a and 2b.

Single places in (1) (arms 3,3 and 3,5; a = 0.4; b over 23 values against b = 0):
- A's square, on the link just past A, is ½ at the tick the amount passes and nothing at every
  other tick; it never changes with b (largest change 0). Nothing is kept or written at A or B:
  the amount passes on, and A's own count of it goes back to nothing next tick (a taking back, said
  from A's side, in the words of P4; moved, not copied). Same at B.
- With M's output sent back to A: the first tick at which anything arriving at A changes with b
  is tick 5 (arms 3,3) and 7 (arms 3,5): B's turn at tick 1, then 4 and 6 links B → M → A. The
  cone, as in QUA-090; never sooner.
- Total of squares: 1 at every tick while the amount is on the net (the event of two and the
  turns keep it); my log counts M's outputs only at the tick made, so it reads 0 after they leave.

(2) The meeting of two χ.
- (2a) The four numbers of two light-like χ, (1; x), the setting turning x by a in space:
  Re(q_a q_b)/2 = sin²((b − a)/2) (sent the same way) or cos²((b − a)/2) (sent opposite ways);
  Re(q_a q̄_b)/2 + Re(q_a q_b)/2 = 1 exactly. So the meeting and the plain sum, halved, are a pair of
  shares; the same half angle as (1).
- (2b) A χ as a quaternion amount (BOT-103), the setting turning the amount, q → (cos a + j sin a) q:
  Re(q_a q_b) = cos(a + b) (the two turns add: a matter of which way each side counts its angle);
  Re(q_a q̄_b) = cos(b − a): our (2) HELD, before squaring. Squared: cos²(b − a), the cells' form;
  but that is fourth order in the amounts and no event of two on the amounts gives it: the event of
  two on the amounts' four wires gives cos²((b − a)/2) again (gap 7e-16).
- The meeting of the SQUARES (|q|²; q i q̄), each turned by 2a since the square turns twice as fast
  as the amount: Re(Q_a Q̄_b)/2 = cos²(b − a), Re(Q_a Q_b)/2 = sin²(b − a) (gaps 4e-16, 6e-16).
  Events of two on the squares' four numbers sent as amounts: the sum wires hold ½ + ½cos²(b − a),
  the difference wires ½ sin²(b − a) (by hand; the run's fit to cos² alone shows gap ½, the
  constant from the time wire). Forming the square at A is a step that is not linear in the amounts:
  put in, and it is a reading of a kind at A.

(3) The grid.
- (3a) Four wires, one per joint possibility, start I/√2; at A each pair of wires (0,j), (1,j) is
  turned by a; then at B each pair (i,0), (i,1) by b. Squares at M: the cells ½cos²(b − a),
  ½sin², ½sin², ½cos² exactly (gap 3e-16). A's own (row summed) ½ for every a, b. But every wire
  passes BOTH A and B: the reading places are on one path, one after the other, not two arms.
- (3b) Two arms (A's two wires turned only at A, B's two only at B), and any orthogonal map at M
  (200 maps, fixed seed 1253, 4 outputs each, 32 × 32 settings): the part of any output square at
  frequency (2, −2) in (a, b) is at most 8e-18; the cell has 0.125 there. By hand: each output
  amount is linear in (cos a, sin a, cos b, sin b), so its square has parts only at (0,0), (±2,0),
  (0,±2) and (±1,±1); the cell's joint part is at (±2,∓2). So with turns by a and b, no squares at M
  are the cells; with turns by 2a, 2b the (1,−1) part does it, which is (1) again with the angle
  doubled. Plainly: with each amount turned once by its own setting and every step at M linear (any map,
  complex or not; the 200 drawn maps add nothing to the argument by hand, which covers them all),
  the cells as functions of a and b need wires that pass both reading places. Two arms do give
  products of A's and B's amounts in the squares, but only at first degree in each angle. With
  turns by 2a and 2b two arms give the four cells exactly (second reader: one event of two at M,
  each output halved by an event with nothing, gap 4e-16). Our suspicion (3) HELD for turns by
  the setting angle and FAILS for turns by twice it; which the setting is stays open (Limits).

Bell, with QUA-088's counter at M kept over N pairs, four runs at fixed settings:
- Share cos²((b − a)/2) (from (1)): correlation cos(b − a); largest sum 2√2 (search of 48 steps a
  side); best settings found a = π/8, a' = −3π/8, b = −π/8, b' = −5π/8: the differences step by
  π/4, twice Bell's π/8 for cos 2(b − a). HELD. With the counter: S = 2.25 (N = 8), 2.625 (16),
  2.82 (100), 2.826 (1000).
- Share cos²(b − a) (from (3a), or (1) with turns doubled, or (2b) squares): the same sums at
  Bell's settings (differences π/8). Bell's sum does not tell the two forms apart; only what the
  setting angle is does, which is a reading.

The objection (weighed). In (1) and (2) nothing is written at A or B; one amount from S goes two
ways, is turned on each, and is met and read once, at M. That is an interferometer with a turn in
each arm. Its squares are those of one local wave: every step is a local step on amounts (the cone
holds, single places are blind), and the share at M is a function of both settings only because
both amounts physically reach M. So Bell's argument is not what is tested: Bell's bound is on
marks made at the two far places; here there are none, and QUA-089 says there are none. The sum
above 2 at M is QUA-088's counter with both settings in hand, now with the settings brought by the
amounts. (3a) is the same, with the two turns on one path. So the answer to our objection is:
it is one thing going two ways and read once.
What would have to be added, named as new, for it to be a pair read at two far places: a mark (a
one or a zero, settled) made at each reading place at reading, from what it holds alone, and
then sent on. But then each place's mark is a function of its own setting and what was fixed
before (QUA-088, each_place_gathers) and Bell's sum is at most 2, unless the two end marks are
NOT settled at the ends, which is QUA-089 again. So within the candidate, a pair read at two far
places with a sum above 2 is not on offer; what is on offer is a sum above 2 from one meeting.
This is QUA-088 with QUA-089, by hand, not a finding of the run. And the meeting makes one bit a
pair (same or different); the pair's two marks still need a rule for one end (A's half-counter,
runs 1252 and 1254), which this run does not give.

## Slips

- My written form for the shift with a phase per tick had the wrong sign (cos²((b − a + w ΔL)/2));
  it is cos²((b − a − w ΔL)/2), checked by hand at one point. Not rerun (one round).
- The fit of the events of two on the squares (2b, last line) compared the sum wires with cos²
  alone and so shows gap ½; the right reading, ½ + ½cos², is by hand.
- The total-of-squares log counts M's outputs only at the tick made; its minimum 0 is the amount
  having left the net, not a loss.

## Limits

- Ran: two arms of 3,3 and 3,5 links, one source, one meeting place; a pulse and steady streams
  with w = 0 and 0.3; settings on 24 steps of a full turn; Bell's settings searched on 48 steps;
  N = 8, 16, 100, 1000. (3b) tested 200 maps at M drawn with seed 1253 plus the frequency argument by
  hand; nothing else.
- The complex amount (a phase on one wire) is the χ's phase of BOT-103; a turn by an angle on a
  real pair of wires is an event of two with an angle, not the forced one (BOT-010): either way a
  setting enters as a turn not derived here.
- The 2a factor between a χ's amount and its square is computed, but which angle a setting is
  (the amount's turn or its square's direction) is not decided; it fixes cos²(θ/2) against cos²θ.
- One pair at a time; no three records; where M is and why the amounts go there is not said.

## What it is and is not

It is: a computed check that the parts the map has (amounts on links, turns on single wires, the
event of two, squares as shares, the carry counter at M) give at M the shares cos²((b − a)/2),
sin² of one amount turned by a and b, with the half angle forced by the event of two (by hand),
and Bell's sum 2√2 with the counter kept; that two arms with turns by a and b cannot give the grid's cells as functions of a and b (by hand;
200 maps illustrate), while with turns by 2a and 2b they do (second reader); that unequal arms miss with a pulse.
It is not: a record in the sense of QUA-092 that makes a pair: nothing is read or written at A or
B, so this is one wave read once and Bell's argument is not tested. Nothing is proven; no Lean.
For decision: the candidate "the record is the amount" turns QUA-089 into one interferometer; is that
what he means by a pair, or must each reading place do something (write, square, keep) of its own?
