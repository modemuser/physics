# Run 1259: taking the wrap of 2/9 as given, and seeing where it leads (exploration, not a result)

We, 26 Nov evening (BOT-118, BOT-119, BOT-125): the machine is a causal graph of NOR gates grown
in layers from one NOR to an end with no distinctions left, and "this hyperbolic space does contain a
loop. It's just the age of the universe loop"; the view is "the same tower just wrapped around a
circle ... the radius becomes the one. And this is how the 2/9 become the angle"; and our conjecture that wrapped gate outputs "might
look like real angles", so the bits and ticks show "maybe only in the extremes like black holes".
Builds on run 1258 (do not redo it). Everything here is a lead, a weak lead, a dead end or numerology,
never a result (the working rules, "Exploring").

## Searched first

- `registry.py find`: "three gap" 0; "equidistribution" 0; "hyperbolic tiling" 0; "continued
  fraction" 2 (BOT-115, BOT-116: a repeating stream read as a continued fraction stands for √2;
  nothing on π); "irrational rotation" 0.
- `seen.py`: "three gap" 0; "equidistribution" 1 (a Lean lemma in TopDown/Quantum/RaceSteering, measure
  preserving maps; not this); "hyperbolic tiling" 0; "continued fraction" 6 lines (MAP lines of
  BOT-115, BOT-116); "irrational rotation" 0.
- Read: BOT-114 to BOT-119, BOT-121, BOT-125, BOD-069, BOD-002, BOD-008, BOT-004, WAL-034, WAL-042,
  WAL-055, COS-004, WAL-004; notes/tower-wrap-2026-11-26.md, notes/angles-on-the-map-2026-11-26.md
  (head), sims/run1258/lab_notes.md.
- So: no record or run on how an irrational turn a tick fills a circle, on the three-gap rule, on
  regular hyperbolic tilings, or on π as a ratio of two counts. Nearest: BOT-116/117 (a box that
  never repeats needs infinitely many states), run 1258 M2 (turns for what closes, radians for what
  adds up; Niven), M3 (layers of a growing graph, curvature radius 1/ln λ), M4 (ln 2 = 2 atanh(1/3)).

## Taken as given (our instruction; not derived)

- The wrap exists; the angle a tick is exactly 2/9 of a radian, the radius being the one.
- The observer's clock: one full turn a tick, three readings a third of a turn apart (tower; BOT-004).
- The machine: a graph grown in layers from one NOR, with one loop, its whole age.
- Where a later step needs more (for example that the wrap a tick is the product of the shares αω at
  any shares, not only at thirds), it is marked NEW and taken as a further guess, not as given.

## Guesses before (written and saved before running anything)

The lead's guesses:
1. E1: yes: an angle of 2/9 of a radius a tick spreads three states evenly over the whole circle and
   never repeats, so a finite machine looks continuous; the gaps after n ticks go like 1/n; a wrap by
   any fraction of a turn would show the grid after finitely many ticks. So the radius as the one is
   exactly what hides the bits.
2. E2: the grid shows where something closes; the quarter turn and the horizon are such places.
3. E3: the loop cannot close exactly; π then appears as a ratio of two growing whole counts, better
   the older the graph. I do not expect a clean link to 500 doublings.
4. E4: layers are circles with curvature radius 1/ln λ; I expect ninths to appear in some tiling only
   as numerology.
5. E6: I expect ln 2 = 2·atanh(1/3) to be the only exact link.

Mine (the explorer's):
- G1 (E1). The readings are n·(1/3 + 1/(9π)) of a turn: a rotation by a number that is not a
  fraction (π irrational, cited), so they never repeat and fill the circle evenly (Weyl, cited); at
  most three gap sizes at every n (three-gap theorem, cited, checked). But I expect the lead's
  guess 1 to be too strong in one place: at finite time and finite grain an observer cannot tell
  2/9 radian from a nearby fraction of a turn with a large denominator, so "the radius as the one" is
  not what hides the grid at any finite precision; any fine enough wrap does. What the radius buys is
  only the ideal: no grid at ANY grain, which by BOT-117 needs the reading's state to grow without
  end. Also: the three states show for the first few tens of ticks (three arms spreading at
  3/(9π) of a turn per three ticks), and near-returns come at the continued fraction denominators of
  1/3 + 1/(9π) (first one near 28 ticks, since 9π = 28.27).
- G2 (E2). Whole-number steps close only at 1, 1/2, 1/3, 1/4, 1/6 of a turn (crystallographic
  restriction; Niven for rational cosines: cos in {0, ±1/2, ±1}). The observer's three readings sit
  on that list. If (NEW guess) the wrap a tick is αω radians at any shares, then it closes only where
  αω = 0, that is at the two ends of the line of shares (all ticks, all bits): the grid would show at
  a horizon's inside and at the end (WAL-004, COS-004) and nowhere in between. Clean, if the NEW guess
  is granted.
- G3 (E3). 9π = 28.274...; convergents 28, 85/3, 113/4, ... ; given both "age one turn" and "2/9 rad
  a tick" the age is 9π ≈ 28.3 ticks, which clashes with hundreds of layers: the two givens can only
  both stand if the wrap per tick is not per layer, or the age loop is many turns. With a doubling
  the last layer's grain 2^-T falls far faster than the best misclosure (about 1/T), so the loop
  never closes within one gate of the last layer past small T.
- G4 (E4). Regular tilings' layer counts obey a whole-number linear recurrence, so their growth is
  an algebraic integer: never 3/2; whether 2 occurs I do not know. {3,9} has corners 2π/9 and
  triangle area π/3: numerology.
- G5 (E6). Exact: ln 2 = 2 atanh(1/3), e^(2φ) = ω/α = 2 (a doubling is the inverse clock ratio at the
  thirds), proper time 2√(2/9). No exact relation joining ln 2 and π (Baker, cited); a near miss
  9 ln 2 ≈ 2π (2^9 = 512 against e^(2π) = 535.5, under 1%): numerology.

## Explored

`wrap_given.py` (fractions, numpy for the gaps in double precision, mpmath at 60 digits for reading
off reals) writes `results.json`; `tiling_deep.py` writes `tiling_deep.json` (deeper layer counts of
four tilings); the recurrences were fitted by sympy from those counts (exact whole numbers). One round.
A first slow version of the gap count (mpmath sorts) was stopped and replaced by numpy; no result
came from it.

## Found

E1. Hiding the discreteness (computed; Weyl, three-gap theorem, irrationality of π cited).
- Readings: n·ρ of a turn, ρ = 1/3 + 1/(9π) = 0.368701 (a third from the ring, 2/9 rad = 0.035368
  turn from the wrap). ρ is not a fraction, so the readings never repeat and fill the circle evenly.
  Continued fraction of ρ: [0; 2, 1, 2, 2, 9, 2, 7, 1, 31, 1, 2, 1, 4]; near-returns at
  2, 3, 8, 19, 179, 377, 2818, 3195, 101863 ticks.
- Three-gap rule checked: at every N tried (3 to 5000) at most three gap sizes (two at N = 3, 84).
  N times the largest gap stays between 1.06 and 3.44; it swells before a large partial quotient
  (the 31). Ticks until every gap is below a grain g: g = 1/10: 19; 1/100: 179; 1/1000: 2441;
  1/10000: 76303. So the gaps go like 1/n only on average; the constant wanders with the digits of ρ.
- AGAINST the lead's guess 1, in two places. (a) The three machine states hide almost at once:
  2/9 rad is a large step (a 28th of a turn), so after 6 ticks the readings already sit up to
  0.156 turn from the three positions (the most possible is 1/6). The ring of three is visible for
  one or two cycles, not more. (b) A wrap by a fraction of a turn hides the grid just as well over
  any finite watch: p/q of a turn shows its period only after q ticks, and is told from 2/9 rad at
  grain g only after g/|p/q − 1/(9π)| ticks. Examples: 1/27 turn has period 27 and is told from
  2/9 rad within one tick at grain 1/1000; 3/85 (the nearest fraction with denominator ≤ 100) has
  period 255 and is told in 14 ticks; a fraction with denominator beyond the watch is not told at
  all. So "the radius as the one" is NOT needed to make a finite machine look continuous at any
  finite precision; what it alone gives is the ideal: no repeat ever, at any grain. By BOT-116/117
  (proven) a reading that never repeats needs a state that visits infinitely many values: the
  observer's phase must grow. That fits BOT-118 (growth by design), and is the exact content here.
- (c) What stays visible: the readings jump by 2/9 rad every tick. The SET of readings looks like
  the whole circle; the SEQUENCE is still a jump a tick. The wrap hides which of three states the
  machine is in, not that it ticks. So our conjecture, as far as this toy goes: the wrap hides the
  machine's positions (the bits), not its steps (the ticks).

E2. Where the grid would still show (computed; Niven and the crystallographic restriction cited).
- Whole-number steps of determinant one close only for trace −1, 0, 1 (orders 3, 4, 6) and ±1:
  turns of 1, 1/2, 1/3, 1/4, 1/6. Fractions of a turn with a fraction for cosine, denominators up to
  60: exactly 0, 1/6, 1/4, 1/3, 1/2 and mirrors (cos 1, 1/2, 0, −1/2, −1).
- The observer's own clock, three readings a third of a turn apart, is ON this list: the three
  positions are a grid that closes. The quarter turn of the heaviest body (BOD-008, WAL-077) is on
  it. A full turn (WAL-034, the horizon's 2π) is on it.
- NEW guess (not given, mine): the wrap a tick is αω radians at any shares, 2/9 being its value at
  the thirds. Then the wrap is a fraction of a turn only where αω = 0 (π irrational): at the two ends
  of the line of shares, all ticks or all bits. All bits is a horizon's inside (WAL-004) and the end
  (COS-004). There, and only there, the wrap stops and the readings fall back on the clock's three
  positions: the grid shows. With the root, √(αω) (half the proper time a tick, BOD-069), the same
  two ends. This fits, given the NEW guess.
- "The grid shows exactly where something closes" is clean but nearly a definition (a turn's orbit is
  finite exactly when the turn is a fraction). The content is the short list (1, 2, 3, 4, 6) and, with
  the NEW guess, that between the two ends of the share line nothing closes.

E3. The loop and π (arithmetic; readings marked).
- Taking both givens together (the whole age is one turn; 2/9 rad a tick) the age is 9π = 28.27 ticks:
  not whole, and far short of a graph of hundreds of layers. So either the wrap's tick is not a layer,
  or the age loop is many turns, or the angle a tick shrinks as the graph grows. A clash in the
  givens, by arithmetic.
- Closing after W turns needs (2/9)T = 2πW. Continued fraction 9π = [28; 3, 1, 1, 1, 4, 1, 1, 32, 14, 5, ...];
  best (T, W): (28, 1), (85, 3), (113, 4), (198, 7), (311, 11), (1442, 51), (1753, 62), (3195, 113),
  (103993, 3678), ... "π" as T/(9W): 3.111, 3.148, 3.139, 22/7, 3.1414, ..., 355/113, ... The ones
  with T a multiple of 9 are π's own convergents times 9 (198 = 9·22, 3195 = 9·355); they also bring
  the ring of three back (T a multiple of 3). Reading (not derived): at a finite age "π" is a fraction
  of two counts and improves as the graph ages.
- (b) Closing within one gate of the last layer: with a doubling only T = 1, 2, 3 (of T ≤ 4000); with
  3/2 only T ≤ 4. The last layer's grain falls like λ^−T, the best misclosure only like 1/T (π is not
  that well approximable, cited). Dead end: the loop never closes to the grain of its last layer.
- (c), redone for 300 to 340 doublings (our later recollection, "more like 300 and a bit", a guess;
  `e3c_300.py`, `e3c_300.json`); 500 kept as a second case. Two readings of T.
  (i) T = layers, one wrap of 2/9 rad a layer. Over 300..340 the misclosure walks in steps of
  0.0354 turn; it is small only at T = 311 (6.25e−4 turn) and T = 339 (0.0103 turn). 311 is itself a
  convergent of 9π (311/11; π ≈ 311/99), the best closing of all T ≤ 340. The last layer's grain there
  is 2^−311 (or (3/2)^−311) turn, about 10^−94: the loop misses one gate of the last layer by 90 orders.
  Numerology warning: the convergents near this size are 198, 311, 1442, so a window of 41 layers
  catches one by chance with odds of a few tens of percent.
  (ii) T = a count near 2^n or (3/2)^n (for example the gates of the last layer). The best closing with
  any T up to 2^n misses by 2^−(n+1) to 2^−(n+3) turn (n = 300, 310, 320, 330, 340, 500): about one gate
  of the last layer. That is Dirichlet's rule (misclosure about 1/T for the best T), true for every
  number that is not a fraction, not a mark of π or of 2/9. No convergent of 9π lies within 1% of 2^n for
  n in 300..340; one lies within 0.17% of (3/2)^322; with 82 tries about 1.4 such hits are expected by
  chance (convergents come about one per factor 3.3). Numerology.
  Second case: at T = 500 layers the misclosure is 0.316 turn; the best T ≤ 500 is 311 (6.3e−4 turn); the
  grain of a 2^500 layer is 3e−151 turn. Some convergent T sit within 5% of a power of 3/2 (85, 198,
  1442, 3195, ...) and one of 2^24: numerology, since powers of 3/2 lie within 20% of any number.

E4. Hyperbolic layers as circles (computed; growth theorem cited).
- Curvature radius 1/ln λ: 1.4427 layers for a doubling, 2.4663 for 3/2. "One layer" and "one
  curvature radius" coincide only for λ = e, not a fraction. Circumference over radius: 2π·sinh 1 =
  7.384 at r = R; 6.80 (λ = 2) and 6.46 (λ = 3/2) at r = one layer. Nothing in thirds.
- A gate subtends 2/9 rad only at width 9π = 28.27: never whole. No width 28 or 29 in the doubling or
  in BOT-121's sequences (the fed one has 27 = 3^3, a gate of 2π/27 = 0.233 rad, 4.7% over 2/9:
  numerology). By hand: a third of ANY layer subtends a third of a turn, at every depth; the clock's
  three readings are the one division of a layer that does not depend on depth.
- Tilings: {3,9}: corners 1/9 turn, triangle area π/3; {7,3} (the usual picture): heptagon area also
  π/3. Numerology unless something makes the tile's area count.
- Layer growth of regular tilings, counted: {7,3} 1, 3, 6, 12, 18, 30, 45, 72, 111, 174, 270, ...,
  9282, growth 1.55603, root of t^6 − t^5 − t^4 + t^3 − t^2 − t + 1; {8,3} 1.72208 (t^4 − t^3 − t^2 − t + 1);
  {9,3} 1.83 (no recurrence of order ≤ 6 fitted from 15 layers); {5,4} 2.29663 (t^4 − 2t^3 − 2t + 1);
  {3,7} and {4,5} and {6,4} φ² = 2.618; {3,8}, {4,6} 2 + √3. The polynomials are palindromic: the
  growth λ comes with 1/λ, so it is a unit (cited: Cannon, Floyd–Plotnick for all cocompact cases).
  Exact consequence: no regular hyperbolic tiling grows by 2 or by 3/2 a layer. The gate graphs of
  BOT-121 (towards 3/2) and a doubling are not the layers of any regular tiling. {7,3} is the nearest
  to 3/2 (3.7% over), the picture we saw.

E5. The end that looks like the beginning (a picture, by hand).
- In the disc all layers pile up at the rim, a circle; seen from inside each gate is alike, seen from
  outside the whole rim is one thing. "The end looks like the beginning" would be: the last layer, all
  alike (no distinctions, all bits: COS-004, WAL-004), reads as one thing, like the one NOR.
- With the NEW guess of E2 the wrap a tick is αω: zero at the start (one NOR, if it is all ticks) and
  zero at the end (all bits). Both ends are the two places where nothing is wrapped. A picture only.
- A tiling's growth λ comes with 1/λ (E4): a layer count read backwards shrinks by the same law. Reading
  only; not a return.

E6. What 2/9 gives back (exact unless marked).
- Exact: ln 2 = 2 atanh(1/3); ω/α = e^(2φ) = 2, so the clock ratio at the thirds is α/ω = 1/2 and a
  doubling a layer IS the inverse clock ratio at the thirds (BOD-069's e^(−2φ)); proper time a tick
  2√(2/9); Bondi factor √2. The doubling as a boost has fraction entries cosh = 5/4, sinh = 3/4, speed
  3/5; the thirds' own boost (rapidity ½ ln 2) does not (3/(2√2), 1/(2√2)).
- No exact relation joins ln 2 and π with algebraic coefficients (ln 2/π is not algebraic; Baker,
  cited). Near misses: ln 2/π = 0.22064 against 2/9, 0.71% short; equivalently 9 ln 2 ≈ 2π, 2^9 = 512
  against e^(2π) = 535.5; the rapidity of a doubling over the wrap of a layer, (9/2) ln 2 = 3.1192 against
  π. √2/(2π) against 2/9: 1.3%. All numerology.

## Dead ends

- The loop closing within one gate of its last layer (E3 b): only for the first 3 or 4 layers.
- A link between 300 to 340 (or 500) doublings and the good closings (E3 c): none beyond chance; T = 311
  in the window is a convergent of 9π, chance-level.
- A regular tiling with the gate graph's growth (E4): impossible for 2 and 3/2 (units only).
- A layer width at which one gate subtends 2/9 rad (E4): 9π is never whole.
- "The radius as the one is what hides the bits" in the strong form (E1): any wrap with a period
  longer than the watch hides them as well; the irrational wrap is needed only for "never, at any grain".
- Ninths in {3,9} and the π/3 tiles: numerology.

## What each lead would need

- L1 (E1, never repeats needs growth): a short Lean lemma: a rotation by ρ visits finitely many
  readings iff ρ is a fraction; with BOT-117 the observer's phase then needs a growing state. Needs:
  what in the gate graph holds the observer's phase.
- L2 (E2, the grid at the ends of the share line): the NEW guess that the wrap a tick is αω (or its
  root) at any shares, not only 2/9 at thirds. Would join the wrap to BOD-069 (4αω = 1 − u²) and make
  the horizon (u → 1) where the wrap stops. Needs our word on the guess, then a count of what a
  horizon's reader sees.
- L3 (E6, doubling = inverse clock ratio at thirds): exact already; to be more it needs the gate
  graph to double, which BOT-121 says is never forced.
- L4 (E3, π as T/9W): arithmetic; a reading only unless the age is a count of the wrap's ticks.
- L5 (E4, {7,3}): a gate graph whose layers follow a palindromic whole-number recurrence would be a
  tiling; none of BOT-121's rules does (they round, so no linear recurrence with a unit).

## Limits

One round; small exact counts and readings, not proofs. Cited, not proven here: π irrational, Weyl,
the three-gap theorem, Niven, the crystallographic restriction, Baker, the growth theorem for tilings,
π's irrationality measure. The tiling counts come from a breadth-first walk in the Poincaré disc with
points told apart at 1e−12; checked against the known {3,7} counts (7, 21, 56, 147, 385). The E1 toy
takes the observer's reading to be a plain turn by ρ each tick; a reader of three positions with a
wrap on top is the simplest reading of the given, others may differ. The NEW guess of E2 is mine and is
not part of what we gave. No comparison with measurements; no count turned into any physical unit.

## How the guesses fared

- Lead 1 (E1): half right. Never repeats, fills evenly, three gaps: yes. "Gaps like 1/n": on average,
  the constant wanders (1.06 to 3.44). "The radius as the one is exactly what hides the bits": no;
  any wrap with a period longer than the watch hides them too; the radius gives only "never". And the
  ticks are not hidden, only the positions.
- Lead 2 (E2): right as far as it goes; the list is 1, 1/2, 1/3, 1/4, 1/6 of a turn, and the
  observer's own thirds are on it. The horizon only with my NEW guess (wrap = αω).
- Lead 3 (E3): right. Also found: the two givens together make the age 9π ≈ 28 ticks.
- Lead 4 (E4): right, and sharper: no regular tiling grows by 2 or 3/2 at all.
- Lead 5 (E6): nearly; besides ln 2 = 2 atanh(1/3) the exact ones are ω/α = 2 (doubling = inverse
  clock ratio) and the doubling boost 5/4, 3/4, 3/5.
- Mine: G1 right (the fraction wrap point, the fast hiding of three arms); G2 right; G3 right; G4
  right (and 2 excluded too); G5 right.
