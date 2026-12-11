# run2149: question 7, the feedback loop: what a reading loses, and whether the lost part decides the next meeting (7 Dec)

Plan: `notes/PLATE-PLAN.md`, "The feedback loop".
Written only inside `sims/run2149`. Words: chronon (here one root), pixel, the plate, the hop (run 2139, layout (ii)),
ring (the roots a tick's powers carry one root through), sigma = <a0, u2> the drift class, f = <a0, b> the day sum,
a0 = W^(-t) a the root named in the frame of tick 0.

## Searched first
`registry.py find` and `seen.py`, for: hidden phase; observer probability from phase; chance from a deterministic
machine; forgets in the mean; information lost observer; correlation of bit sequences; where chance comes from; Born
rule frequency.
- hidden phase, observer probability from phase, chance from a deterministic machine, information lost observer,
  correlation of bit sequences, where chance comes from, Born rule frequency: 0 records, 0 lines each.
- forgets in the mean: 6 records. **BOT-146** (open, old map): on 26 Nov we on whether a machine with no chance in it
  can make a stream that strays like chance: the weakest form needed is
  that a place's stream has spread alpha omega per tick in the long run (agreement with itself at lag k tends to
  nothing); not solved for gate nets. **BOT-145** (settled as a named hypothesis): the same assumption stated.
  BOT-139 (a place's shares are long-run counts of a deterministic stream; "draws" are counts and ways, not chance),
  BOT-152, BOT-364 (a unit share is the spread sqrt W of W wires), **QUA-117** (run 1301: carry clocks with spread
  starts race by a first-fire law, not Born).
- Read: CRY-1556 (thirty bits = steady + periods 2, 3, 5), CRY-1812, CRY-1814 (the hop, the five drift classes),
  CRY-1823 and run 2148 (radar; its section (E)), run 2145 (the meeting rule and the drift table), CRY-973, WAL-122
  (the wall from both sides, adopted), QUA-096 (a mark needs a meeting, adopted).
Nothing on file says where chance comes from on the plate, counts what a reading hides, or gives the form of the
firing frequencies. BOT-146 is the nearest: it asks for the property; this run shows one finite, exact case of a
deterministic machine whose coarse reading has frequencies.

## Tested
Leg 1: fibres of four readings of one chronon. Leg 2: one meeting under 'passing the bit', conditioned on each reading.
Leg 3: the map on the hidden part at a firing; small closed systems on a torus, the visible record against the hidden
state. Leg 4 (exploratory): the form of the frequencies.
The machine state of one chronon at tick t: (current root a, pixel); the machine also has the link phase t mod 4, the
same for all. Equivalently (a0, pixel at tick 0, t).
Readings (my definitions; the task named them):
- R0 = (sigma, f).
- R1 = R0 plus the steady line: the mean over 60 ticks of y + (t/4) sigma and of the other plate coordinate.
- R2 = run 2148's radar reading (t1, t2) of the chronon's event, by one observer; one ping, and a track of pings.
- R3 = pixel and old label of the CURRENT root at one tick, tick count unknown.
PUT IN: the meeting rule (run 2145's convention = `src/python/physics/engine.py`, `meet = 'pass'`, exactly two on a pixel;
re-coded, not imported); the layout (ii); old labels. ASSUMED: equal weight for every hidden value (roots within a
visible class, phases).

## Predicted
`predictions_before_run.md`, written before `run.py` ran. Coordinator's, verbatim: "What an observer's reading cannot
tell apart is exactly the phase of the ripples: two machine states give the same reading if and only if they differ in
the periodic part. Given only what an observer sees (drift classes and coarse positions), the outcome of a meeting is
not determined. Given the phase as well, it is. The observer's frequencies reproduce run 2145's firing shares. I do
not predict whether those frequencies have the form of a square of an amplitude." Mine: P1 to P7 in that file.

## Runtime
`run.py` 30 s; `analysis2.py` 2.5 s (same round: how rings of one class are related, the square-of-a-sum test without
zeros, the gas on three more seeds). `dashboard.html` (rewritten at each stage from `progress.json`'s content),
`run.out`, `results.json`, `analysis2.out`, `results2.json`.

## Results
Marks: [exact] every case enumerated in integers or fractions; [computed]; [by hand]; [reading].

### Leg 1: what a reading loses
**The parts [exact, all 240 roots].**

    g_t(a) = f/30 + (sigma/2) (-1)^t + p3(t mod 3) + p5(t mod 5),   remainder 0

So the drift class IS the period-2 part (amplitude sigma/2, sign included) and f the steady part. R0 reads two of the
four parts whole. What it does not read is p3 and p5. (sigma, f, p3, p5) fixes the root; the thirty bits fix the root;
8 successive hops fix it (7 do not). There are 13 different p3 and 51 different p5 among the roots.
Wobble: c along the drift axis has parts of period 10, 6, 10/3, 2 ticks; the other plate coordinate 20, 12, 20/3, 4,
20/7, 12/5, 20/9; lattice time's periodic part 5, 3, 5/2, 2 [computed: a float transform of exact integers].

**R0 and R1 [exact].** 21 classes (sigma, f). The steady line adds nothing about the root: all roots of one class have
the same mean offset of the line modulo the pixel lattice (a shift of phase moves the mean by whole pixels). So for
one steady line the fibre of R1 = the fibre of R0 = all the roots of the class:

| class (sigma, f) | roots = fibre | bits lost | rings in it (shifts that keep sigma) | counts (E, Q) |
|---|---|---|---|---|
| (+-2, 0) light | 1 | 0 | 1 | (0,30) |
| (+-1, +-5) | 3 | 1.58 | one of 3 | (15,15) |
| (+-1, +-3) | 10 | 3.32 | two of 5 | (15,15) |
| (+-1, +-1) | 15 | 3.91 | one of 15 | (14,16) |
| (0, +-6) | 5 | 2.32 | one of 5 | (24,6) |
| (0, +-4) | 15 | 3.91 | one of 15 | (18,12) |
| (0, +-2) | 30 | 4.91 | two of 15 | (16,14) |
| (0, 0) | 26 | 4.70 | two of 3, four of 5 | (10,20), (18,12) |

Mean over the 240 roots: 3.93 bits lost of log2 240 = 7.91. Plus, for R0, the place.
**The statement tested**: "same reading R1 if and only if they agree in (sigma, f, steady line) and differ only in the
phase of the periodic parts":
- exact for 14 of the 21 classes (114 roots): the fibre is one ring, its points are the phases, and the fibre size is
  the root's return time among roots of the same drift: 15 = 3 x 5 (it feels both clocks), 5, 3, 1;
- false as worded for 7 classes (126 roots): (0, +-2), (+-1, +-3) and (0, 0). There the fibre is (which ring) x
  (phase). The two rings of (0, +-2) and of (+-1, +-3) carry the same p3 and the period-5 part run at twice the
  step, p5(t) -> p5(2t): the other of the two forms of the fifth turn (phi against -1/phi), not a shift, not time
  reversed, not negated [exact, `results2.json`]. In (0, 0): the six pure period-3 roots, the twenty pure period-5
  roots, signs and the same doubling.
- sharper than worded: the period-2 part is not hidden (it is the drift). What is hidden is p3 and p5: their phase
  (up to 15 values) and, for 126 roots, which form of p5.
- the number is never 60 and never the ring length 30 of a mover (the tick's parity is in the sign of the drift).

**R2 [computed; three observers: resting f = 2, resting pure period 5, mover (1, 1)].** One ping: the reading is the
event's (t, y) at best, so the fibre is all 240 roots x the events sharing a reading (1 or 2 at rest, up to 3 for the
mover) x every place across: 7.9 to 9.5 bits and the transverse place. A track of pings on one chronon: all 2,153
tested states (240 roots x 9 offsets) give different tracks; 10 ticks of track tell them all apart (8 do not). So
run 2148's "not injective" is a statement about single events; a radar that follows the wobble loses nothing of
the root along y.
**R3 [exact].** Fibre = roots with that label x 4 link phases. Kind only: classes of 2 to 56 roots, mean 5.90 bits
lost; kind and generation: 4.83; the full old label (kind, generation, colour, T3, Y, charge): 168 roots are alone in
their label, 2.83 bits (2 of them the link phase).
**Plainly.** What is lost depends on how coarse the reading is. The coarse reading (drift, day sum, steady line) loses
exactly the period-3 and period-5 parts of the bits. A reading that follows the place tick by tick loses nothing.

### Leg 2: the hidden part decides the visible outcome [exact; weights assumed uniform]
All 57,600 ordered pairs x 60 phases, as run 2145 (a = b counted as cases). Run 2145's shares by relative drift are
reproduced as conditional frequencies: 783/11075, 757/7112, 28/121, 27/56, 1 (7.1, 10.6, 23.1, 48.2, 100 per cent).
- R0 (the two (sigma, f)): 441 ordered class pairs. Determined: 54 (light head on always fires; 52 never fire: movers
  of |f| = 3, 5 with the same drift among themselves and with light going their way, (0, +-6) with itself, light with
  itself). Not determined: 387, carrying 5609/5760 = 97.4 % of the weight.
- Entropies in bits: H(fire) = 0.497; H(fire | R0) = 0.469; with the tick's parity 0.460; with the day's phase t mod 30
  but not the roots 0.460 (no gain); with which rings but not the phases 0.459. H(fire, outgoing classes | R0) = 0.601;
  with parity 0.491.
- Given R0, the parity and the two present bits: H = 0 for the firing and for the outgoing (sigma, f):

      fires iff g_a = -g_b = +-1;   sigma' = sigma - g (-1)^t,  f' = f - g       (run 2145's rule, re-checked)

  and the present bit is f/30 + (sigma/2)(-1)^t + p3 + p5, so given the reading the firing and the next visible
  classes are fixed by the present VALUE of the hidden part p3 + p5 of each chronon, and by nothing else.
- Phase alone is not enough where a class has several rings: given R0, the tick and each chronon's position on its
  ring (counted from the ring's lowest root, an arbitrary origin) but not which ring, 0.126 bits remain.
- The outgoing KINDS need the whole root: 6.54 bits remain for the pair's kinds given R0, parity and the two bits.
- R3 (kinds of the current roots): kind only H(fire) = 0.463; kind and generation 0.244, 4,971 of 5,184 kind pairs
  determined (weight 209/320); full label: weight 3/4 determined, 0.216 bits left for the whole outcome.
- A random gas [computed]: torus 24, 72 chronons, 40,000 ticks, 152,094 meetings of exactly two: shares by relative
  drift 7.36, 10.74, 23.37, 44.6 (632 meetings), 100 against 7.1, 10.6, 23.1, 48.2, 100. Fires against the uniform
  weight applied to the class pairs that met: 16,922 against 16,538 (+2.3 %, 3.2 binomial sigma); three more seeds:
  +0.5 %, +0.2 % (torus 24), -4.8 % (torus 48, 3.6 sigma). So the uniform weight is right to a few per cent in a gas
  and is not exact: the gas keeps some memory.

### Leg 3: closing the loop
**The map at a firing [exact].** 56 roots have bit +1 and 56 have bit -1; a -> s_theta a = a - g theta exchanges the
two sets one to one, and (a, b) -> (s_theta a, s_theta b) is an involution of the 6,272 firing ordered pairs. So the
map on hidden states is a bijection. The new visible class follows from the old visible class, the parity and the bit.
The new hidden part follows from the old hidden part, not from anything visible: given the class before and after,
1 to 8 roots remain possible (mean 2.32 bits), often in two or more rings.
**Small closed systems [computed; torus 6 x 6, layout (ii); one visible start, every hidden root (two chronons) or
3,000 sampled (four, six); records compared by a 64-bit running code].** Visible record at the level of R0/R1: each
chronon's (sigma, f) at every tick (a firing shows as a change; the steady lines follow from it).

| system | hidden bits | learnt from the record | last tick anything new is learnt | states never told apart |
|---|---|---|---|---|
| two resting (0,2), (0,-2) | 9.81 (900) | 0.35 | 93 | all 900; 868 never fire |
| two movers (1,1), (-1,-1) | 7.81 (225) | 1.32 | 72 | all 225; 187 never fire |
| two resting f = 0 | 9.40 (676) | 0.26 | 87 | all 676; 658 never fire |
| mover and rester (1,1), (0,2) | 8.81 (450) | 2.75 | 233 | 405; 305 never fire |
| four | 11.54 (2,970 of 202,500) | 9.52 | 642 | 905; 566 never fire |
| six | 11.55 (3,000 of 45,562,500) | 11.31 | 337 | 133; 101 never fire |

Run for 16,000 (two), 8,000 (four), 4,000 (six) ticks: nothing new after the tick in the table.
Paragraph: the visible record alone is not a deterministic process while it is being learnt: on 9 to 282 ticks
(two to four chronons) two hidden states with the same record so far have different next visible events. A member
that fires is usually told apart after 2 firings (median; 53 to 101 ticks). But the members that never fire leave an
empty record and are never told apart: with two chronons 68 to 97 % of the hidden states (the two return to the same
pixels at the same phases every 60 or 120 ticks and pass each time; the period by hand), with four 19 %, with six 3.4 %. So from the
coarse record the hidden part is recovered only as far as it has acted: fully for almost all states once meetings are
frequent (11.31 of 11.55 bits with six), hardly at all for a dilute pair (0.3 of 9.8 bits). For comparison, an
observer who reads exact pixels learns every hidden state within 6 ticks, and with kinds within 2; with places read
in cells of 3 x 3 pixels all or nearly all of it (e.g. 9.54 of 9.81 bits) within 13 to 113 ticks (the wobble shows when it crosses a cell's edge, so
this level is finer than R1).

### Leg 4: the form of the frequencies (exploratory)
**Class level [exact].** With p+, p- the shares of roots of class X (at the tick's parity) whose present bit is +1, -1,
omega = p+ + p-, m = p+ - p-:

    P(fire | X, Y, parity) = p+_X p-_Y + p-_X p+_Y = (omega_X omega_Y - m_X m_Y) / 2      (all 882 cases)
    mean bit = (f + (-1)^t 15 sigma)/30      (= m, except in theta's own classes (+-1, +-1), where 1/15 of the bits are +-2)
    omega = m^2 + <p3^2> + <p5^2>            (mean squares of the hidden parts; e.g. (0,2): 1/225 + 2/9 + 6/25 = 7/15)

A sum of two products of independent shares. As a table over classes it has rank 2 and signature (1, 1): the product
of the vectors (omega, m) of the two chronons with one sign reversed. Only the steady and period-2 parts enter through
m; the hidden parts enter only through their mean squares, their phases drop out.
- Fractions: 45 different values; denominators 3, 5, 9, 13, 15, 25, 45, 65, 75, 169, 225 (13 from the 26 roots of
  (0, 0)). Not thirtieths.
- cos^2 of a multiple of 2 pi/30, pi/5 or pi/3: only the rational values 0, 1/4, 1/2, 3/4, 1 are possible; apart from
  0 and 1 none occurs (0 of 882).
- Square of a sum, one number per class (psi_X = +-sqrt(P_XX)/2, P_XY = (psi_X + psi_Y)^2): 0 of the 336 pairs of
  different classes with P not 0 fit. Not a Born form.
- Against omega_a omega_b: P = (omega_X omega_Y)/2 exactly when one mean bit is 0 (e.g. (0,0) with (0,0): 18/169 =
  (6/13)^2 / 2); otherwise less or more by m_X m_Y / 2.
**One fixed pair at a common phase [exact, all 57,600].**

    P_ab = (1/30) #{t : g_t(a) = -g_t(b) = +-1} = (N_ab - C_ab)/2,   N_ab = <|g_a||g_b|>,  C_ab = <g_a g_b>
    <g_a g_b> = (1/30)<P_1 a, P_1 b> + (1/2)<P_2 a, P_2 b> + (1/3)<P_3 a, P_3 b> + (1/5)<P_5 a, P_5 b>
              = f_a f_b / 900 + sigma_a sigma_b / 4 + (1/3)<P_3 a, P_3 b> + (1/5)<P_5 a, P_5 b>

P_k the projections on the tick's blocks (ranks 1, 1, 2, 4; exact, by sympy; the period-5 block has ONE weight, 1/5;
no sqrt 5 appears); cross terms vanish. All four parts contribute. Values of P_ab: k/30, k = 0..10, 12, 14, 15, 20, 30.
For an opposite pair P = omega = Q/30 (1/5, 2/5, 7/15, 1/2, 2/3, 1). Against the independent-phase formula the common
phase differs by up to 1/2 (rms 0.09): the difference is the period-3 and period-5 terms.

## Predictions: held or failed
Coordinator's:
1. "cannot tell apart ... exactly the phase of the ripples ... if and only if they differ in the periodic part":
   HELD IN PART. For the coarse reading the fibre is exactly the roots that share the steady and period-2 parts and
   differ in the period-3 and period-5 parts; it is the phase alone for 114 roots, the phase and which of two forms of
   the period-5 part for 126. The period-2 part is not lost (it is the drift). For a reading that follows the place
   nothing is lost.
2. "Given only ... drift classes and coarse positions, the outcome of a meeting is not determined": HELD (387 of 441
   class pairs, 97.4 % of the weight; exceptions: light head on, and 52 pairs that never fire).
3. "Given the phase as well, it is": HELD (0 bits left given the present value of the hidden part; with the phase but
   not the ring 0.126 bits remain).
4. "reproduce run 2145's firing shares": HELD exactly.
5. No prediction on the form: it is not a square of an amplitude.
Mine: P1 held. P2: the classes and sizes held, the seven classes with several rings held; my guess that the steady
line gives some phase away FAILED (it gives none). P3 held. P4 held. P5 held. P6: the bijection held; "within about
one day" with pixels was loose (6 ticks); "not learnt in full from classes and firings" held for two and four
chronons, nearly fails for six (11.31 of 11.55). P7: the form, rank and signature held; "denominators divide 15^2 or
30^2" FAILED (13, 65, 169 occur); the weights 1/30, 1/2, 1/3, 1/5 were not predicted.

## Slips
- `run.py`'s square-of-a-sum count (84 of 420) includes pairs with P = 0, which fit trivially; the count without them
  (0 of 336) is in `analysis2.py`.
- `run.py`'s first look at how rings of a class are related tried only shift, reversal and negation of the whole bit
  sequence (none); the relation p5(t) -> p5(2t) was found in `analysis2.py`.
- The level "classes and coarse place" in leg 3 is not R1: a fixed grid of cells leaks the wobble. The R1-level
  record is "classes only".
- `analysis2.py` failed once on a string split before computing anything.
- H(fire | phase without ring) depends on the arbitrary origin chosen on each ring.

## Limits
- The meeting rule is a put-in; layout (ii) and old labels are put-ins. Equal weight over hidden values is an
  assumption; the gas shows it holds to a few per cent only.
- The reading levels are definitions of this run. R1 uses the mean line over 60 ticks. R2: three observers, target
  offsets 20 to 28 half-pixels, 1 + 1 only.
- Leg 2 tables every pair on one pixel at every phase; whether two chronons can arrive there at that phase is not
  asked (as in run 2145). Exactly two on a pixel.
- Leg 3: one torus size, one start per system, sampled hidden states for four and six, finite horizons; "never told
  apart" means not within the horizon (nothing new after tick 642 at the latest). Records compared by a 64-bit code.
- Not Lean; no hostile read; no comparison with measurements.

## What is new relative to which record
- CRY-1556: used. New beside it: the period-2 part is the drift class (g_t = f/30 + (sigma/2)(-1)^t + p3 + p5; run
  2139 had it as A - B = -15 sigma); the correlation of two roots' bits splits over the tick's blocks with weights
  1/30, 1/2, 1/3, 1/5; the 21 classes (sigma, f) and their rings; rings of one class differ by p5(t) -> p5(2t).
- CRY-1823 / run 2148 (E): its "the radar reading is not injective" is now counted: per reading level, the fibre and
  the bits lost; and corrected in scope: a radar track of 10 ticks is injective on (root, offset).
- CRY-1819 / run 2145: the drift table reproduced and refined to class pairs and parity, with the closed formula
  P = (omega omega - m m)/2; determined and undetermined class pairs; the gas check.
- CRY-1812, CRY-1814: used unchanged (paths re-checked); new: the steady line's offset is the same for a whole class.
- BOT-146 / BOT-145 / BOT-139 (old map): not settled. New: one finite exact case where frequencies come from a
  deterministic machine by not reading the period-3 and period-5 parts; the weight is assumed, and tested in a gas.
- QUA-117: another first-fire-like law that is not Born; here the form is a product of shares of signature (1, 1).
- WAL-122, QUA-096 (adopted): not tested as such; see the reading.

## Reading (not a result)
On our loop: the part of the bits a coarse observer does not read (periods 3 and 5) is what decides whether a
meeting fires; a firing changes what the observer does read (drift and day sum, one step each) and maps the hidden
part one to one onto a new hidden part. So hidden -> visible event -> new hidden closes, and the visible record alone
does not run by itself. What the run does not show is a "screen": the hidden part stays in the chronon's own root;
nothing here writes it anywhere else.
