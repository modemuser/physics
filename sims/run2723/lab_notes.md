# Run 2723: the machine holds no state: the chronons carry it

Test-driven physics: the targets come first as tests (src/python/physics/tests/machine/test_stateless.py), seen red,
then what the package does. No package module is edited in this run (three other agents edit machine.plate tonight);
the fixes are described below for the coordinator. No scripts here; the tests are the run.

The owner, 16 Dec: "The whole machine must be ... not absolutely stateless ... it's the chronons flowing through the
machine. So the chronons provide the state and it just gets reflected."

## Searched first

The coordinator's search (brief, two sets of words, registry.py find and seen.py):

- `plate state step`: 1189 records hold half of the words; none is on statelessness. The nearest: CRY-1812 (the plate
  with the hop as its coupling: keeps counts, reversible, knows the root), CRY-1832 (the ninth reflection's root made
  where two chronons combine), CRY-1835 (chronons on E8's lattice as the raster), CRY-065 (the light cone).
- `Markov property time translation`: 89 records hold half; WAL-180 (proven: from the reversed state the body replays
  its run place for place: the walk's time reversal), CRY-121, CRY-123 (a hop a frame up adds one to the frame count);
  no record states the Markov property or time-translation invariance of the plate's step.
- Mine, in the package (read whole): machine/plate.py (Plate, Mirror, FullHop, BothWaysPlate, reverse, reverse_both),
  machine/world.py (World, Chronon), machine/loop.py (Loop, Roots, readers), machine/holons.py (HolonNet),
  modem/links.py (the link order: 't mod 4' "realigns with the day after 60 ticks"; the default 'forward then mirror'
  after 120), machine/reflect.py (sides: a chronon's day of squared bits, E = E_even + E_odd, "its energy"),
  runs 2718, 2719, 2721 (CRY-NEW-512, 513; the CPT and arrow tests, read for the plates they build).

What is new relative to them: no record asks which of the machine's fields are state; CRY-NEW-512/513 ask whether the
step runs back under a reversal, not what the step needs to run at all.

## The rule tested, and the targets

The machine (the tick w: nine reflections; the plate's hop; the meeting rules) holds no state of its own; every bit of
state is carried by the chronons (place c and origin, root, hidden root, on/off, what each carries of its partners),
and the machine only reflects it. Targets (rule 22):

(a) Markov: the next state is a function of the present state alone. On the plate: a FRESH plate built from the
    chronons' arrays alone plus the clock, stepped n ticks, gives the same chronons as the original stepped n ticks.
(b) Time-translation invariance (Noether 1918): the rule is the same at every tick up to the tick's own cycle, the day
    of thirty: the step depends on t only through t mod 30. Its conserved quantity: the package's energy of a chronon,
    E(alpha) = sum over a day of <w^s alpha, theta>^2 (machine.reflect.sides, E_even + E_odd), summed over the
    chronons shown.
(c) Guard (rule 21): the observer's record (met, log, hist, nmeet, track, and _sgn which only signs nmeet) never feeds
    back: stepped with it cleared or garbled, the chronons are the same.

The fresh plate takes, per chronon: origin, c, root, hid, on, off_t, mate, under_mate, under_own (and top, below on
BothWaysPlate); per plate: L, layout and meet (the rule itself and the stage, not state that changes); and the clock.
Nothing else: no met, log, hist, nmeet, _sgn, past.

## Predictions (by hand, written before any computation of this run)

1. The clock is t mod 60, not the day. Every plate rule reads t through j = t mod 4 (the link the hop lands on) and
   through t mod 30 (TICK_POW, the hidden roots kept in the tick-0 frame); lcm(4, 30) = 60. So:
   - Markov with clock t mod 60, forward: PASSES for hop, turn, pass, light, fuse, pass_both, fuse_both, Mirror (its
     pairing k = t mod 4) and FullHop (j = t mod 4).
   - Noether with clock t mod 30: FAILS (an expected failure) for every plate rule, Mirror and FullHop: at t = 30 the
     link is 2, at t = 0 it is 0. It passes for World, Roots (machine.loop) and HolonNet, whose step reads no t at all.
2. Backward (the plates that run back, clock t mod 60): PASSES for hop, turn, pass, light, pass_both, fuse_both
   (involutions read from the chronons; fuse_both's stack is threaded by partner pointers, which are chronon indices,
   and the index is the chronon's identity: add only appends). FAILS for 'fuse': _unfuse wakes the chronons with
   off_t == t, an absolute tick; off by a multiple of 60, no chronon wakes. Carried as an age (t - off_t, the ticks
   since the fusion) it PASSES. FAILS for FullHop: unstep pops `past`; a fresh FullHop has none and does not move.
   (By hand, the full hop is invertible from its state: <a', theta> = 2 S - <L a, theta> with S = sum_(k != j) x_k, so
   p = <a', theta> - S, L a = a' - p theta, x_j = x'_j - p; `past` is not needed.) FAILS for World: unstep undoes a
   meeting from `events` (the roots before); a fresh world has none.
3. The observer's record never feeds back: PASSES on every rule (met, log, hist, nmeet are only written; _sgn is set
   at the start of every step and unstep and only signs nmeet).
4. Noether's energy: conserved by the hop (each root walks its own ring of thirty, E is a function of the ring) and by
   the turn ((a, b) -> (-b, -a): E(-x) = E(x); (b, a) keeps it). NOT conserved by pass (s_theta moves a root to another
   ring), light (e -> u2), fuse and fuse_both (a + b replaces two), pass_both: expected failures. Not sure for pass and
   pass_both: s_v keeps a + b, and E is quadratic, so a cross term must cancel; I predict it does not.
5. machine.loop: readers never feed back into the engine: PASSES. HolonNet forward from (x, roots) alone with t = 0:
   PASSES. World forward from its chronons (roots, died, born, id) with t mod 30: PASSES (born carried as an age).

## Results (computed; tests/machine/test_stateless.py: 9 ok, 5 expected failures)

Seen red first: the five targets' bodies fail, run bare before the marks (and at the first cut, T0 = 37 < 60, the
fusion target passed trivially, because t mod 60 = t there; the cut was moved to T0 = 97 = 60 + 30 + 4 + 3, past one
clock, where t mod 30 = 7 and t mod 60 = 37 lay the hop on other links).

The fields, by class, as the tests show:

| field | where | class | test |
|---|---|---|---|
| origin, c | Plate | the chronon's place | carried |
| root, hid, on | Plate | the chronon's root, hidden root, shown or not | carried |
| mate, under_mate, under_own | Plate ('fuse') | what a chronon carries of its partner; mate a pointer by index, and the index is the chronon's identity (add only appends) | carried |
| top, below | BothWaysPlate | the fusion stack's partner pointers | carried (fuse_both runs back from the chronons alone) |
| off_t | Plate ('fuse') | MACHINE STATE: the absolute tick of a fusion | expected failure; carried as an age t - off_t it passes forward and back |
| t | all | the clock, read mod 60, NOT mod 30 | expected failure from the day; passes from t mod 60 |
| _sgn | Plate | the observer's: set at the start of every step and unstep, only signs nmeet | never feeds back |
| met, log, hist, nmeet, track, axes, fused, split | Plate, BothWaysPlate | the observer's record | never feed back (cleared or garbled: same chronons, every rule, both ways) |
| L, layout, meet | Plate | the stage and the law, not state that changes | given to the fresh plate |
| S | Mirror | the pixels' roots (one a pixel) | carried; clock t mod 60 (its pairing k = t mod 4) |
| twin | Mirror | a second plate carried beside, for comparison | the observer's |
| past | FullHop | MACHINE STATE: a stack a tick, popped by unstep | expected failure |
| root, tag, id, born, died, log | world.Chronon | carried (born and died as ages; log the chronon's bits, the observer's) | forward passes on t mod 30 |
| events | World | MACHINE STATE: the roots before each meeting, popped by unstep | expected failure |
| t, readers | machine.loop.Loop | the loop's count and the observers | readers never feed back |
| x, roots | HolonNet | carried; its step reads no tick at all | passes from t = 0 (Noether's premise reached) |

Expected failures (each states the target):
1. The step depends on t only through the day (Noether's premise): every plate rule, Mirror and the full hop read the
   link j = t mod 4; lcm(4, 30) = 60. From the day alone 357 of 400 chronons of the free gas land elsewhere after 13
   ticks; Mirror 196 of 256 pixels differ; the full hop 4 of 4. From t mod 60 all are the same.
2. Fusion runs from the chronons alone: off_t is an absolute tick. Forward from t mod 60 the 312 fusions held at the cut
   carry the wrong age; back, the fresh plate wakes none of them (1241 shown against 1215 after 13 ticks back).
   Carried as an age, it passes. Found on the way: the absolute tick collides with off_t's mark -1 for "not fused": a
   fusing plate stepped 2 ticks and run back 4 wakes, at t = -1, every chronon shown and fails (ValueError in
   Plate._count). Folded into the same target.
3. The full hop runs back from its state: unstep pops `past`. By hand and computed: the step is invertible from the
   state, <a', theta> = 2 S - <L a, theta> with S = sum_(k != j) x_k, so p = <a', theta> - S, L a = a' - p theta,
   x_j = x'_j - p; 40 ticks back by this formula give the start exactly (a check in this run, not in the package).
4. The world runs back from its chronons: World.unstep undoes a meeting from `events`; a fresh world leaves the fused
   pair fused (the partner stays dead).
5. Noether's energy E (machine.reflect.sides, E_even + E_odd; values 6, 12, 14, 15, 19, 20, 30, one value a ring) summed
   over the chronons shown is kept by the hop and by turning only. In 13 ticks after the cut: passing the bit -2 to +58,
   passing at the boundary -58 to -6, annihilation to light +36 an event, fusion down to -250, fusion both ways -276 to
   +10.

Predictions: 1 (clock t mod 60 forward for all; the day failing for every plate engine, passing for World, Roots,
HolonNet): HELD. 2: HELD for the involutions, fusion (off_t; the age passes), the full hop (past) and the world
(events); the sentinel collision of off_t at t = -1 was not predicted. Fusion FORWARD from the clock was predicted to
pass and FAILED: the forward step does not read off_t, but the fusions held at the cut carry the wrong tick, so the
state stepped is not the same state (the test compares off_t as an age). 3: HELD. 4: HELD, including pass and
pass_both not keeping E (a + b kept, E quadratic). 5: HELD.

## What the coordinator could do (no package module edited here)

- Plate 'fuse': carry the fusion's age, not its tick (a count per held chronon, +1 a step, -1 a step back, woken at 0),
  or drop off_t as 'fuse_both' does (split by position and partner pointers). Either removes the -1 collision.
- FullHop.unstep: invert from the state by the formula above; `past` then only for `track` (the observer's).
- World: a fused or reflected chronon carries its partner's id and the roots before (a stack threaded as the plate's
  hid, under_mate, under_own); `events` stays as the observer's log, not the source of the undo.
- The clock: the plate's shared clock is t mod 60, two cycles (the day, 30; the four links, 4). No link order can have
  a period dividing 30 and give the four links equal shares (4 does not divide 30): the day alone cannot lay the bits
  evenly on four links. modem.links' default order ('forward then mirror') needs t mod 120, a year. So the target "the
  day is the clock" needs either a link order read from the day (unequal shares, which run 2435 ties to a drift) or the
  year as the machine's clock. Not decided here; the expected failure states the day.

## Slips

- The first cut was T0 = 37 < 60: by_clock(T0) = T0, so the fusion target passed (TargetReached) for no reason. Moved
  past one clock.
- The first comparison of off_t read it as an age for every chronon with off_t >= 0; 'fuse_both' never writes off_t,
  and a shifted off_t may be negative; the comparison now reads off_t under 'fuse' only, by `on`.
- The first energy reason in the test was written before computing and said passing keeps E; corrected to the result.

## Limits

One gas a rule (fixed seeds, 32 x 32, 13 ticks after a cut at 97); the world on one fusing pair; the holon net on six
roots. Labels not used. No Lean.
