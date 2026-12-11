# Run 1258: what could wrap the tower round a circle (exploration, not a result)

Our picture (26 Nov, liked, not adopted, BOT-119): the machine lays a count along a straight
line; we see the same count laid round a circle whose radius is the one; so the machine's
2/9 = 1/3 × 2/3 becomes 2/9 radians. Question: by what mechanism, using only what a machine of
counts can do, does a count become an angle with the radius as the one, and does any mechanism
single out 2/9 from thirds? Everything here is a lead or a dead end, never a result
(the working rules, "Exploring"). Numbers from the tower are used as a guide only, said each time.

## Searched first

- `registry.py find`: "angle radians" 0; "2/9" 1 (BOT-119 only); "wrap circle" 0; "rapidity" 15
  (BOD-002 speed = tanh of half the log ratio; BOD-003; BOD-069 1 − u² = 4αω; BOD-070/071/072;
  STA-010; WAL-034 full turn given; WAL-055 horizon as a cell of rapidity π); "full turn unit" 0;
  "radius one" 0; "exchange small steps limit" 0; "Cayley rational turn" 0; "Pythagorean" 0;
  "quarter turn" 12 (BOD-008, WAL-077 nothing passes at a quarter turn, STA-064/WAL-057 the
  heaviest body); "thirds" 15 (BOT-003/004/005, BOT-059 the tick in thirds, BOT-060 parked,
  WAL-043..045).
- `seen.py`: "angle radians" 0; "2/9" 12 lines (MAP, ThreeChi's (2/9)·Σ(s_a − s_b)², BOXES 2887-2888
  the machine/view diary of 26 Nov); "wrap circle" 0; "rapidity" 210 lines (all of the kinds above);
  "full turn unit", "radius one", "rational angle", "Pythagorean" 0.
- So: no earlier run or record turns a count into radians, uses a rational (Cayley or Pythagorean)
  turn, a sequential exchange, or the square-root map of shares onto a circle. The nearest map
  facts: the mass angle (π/2)/n (BOD-008/010), the full turn as unit (WAL-034, the working rules), the
  rapidity as half a log ratio (BOD-002), 1 − u² = 4αω (BOD-069), three readings a turn (BOT-004).

## Guesses before (written and saved before any computation)

G1 (M1). n plain exchanges of δ/n: the angle falls short of δ by about δ³/(3n²), the size squared
  is (1 + δ²/n²)^n, about 1 + δ²/n. The Cayley step (1 + iδ/2n)/(1 − iδ/2n) keeps size exactly one
  with fraction entries; its angle 2n·atan(δ/2n) is short by δ³/(12n²). No finite n gives exactly
  δ radians: atan of a nonzero fraction is never a fraction (Lindemann, a citation). So δ radians
  is reached only in the limit: it needs n to grow without end (ties to BOT-117).
G2 (M1, mine). A step done one after the other (x first, then y uses the new x), the old
  "Minsky circle", has determinant exactly one and keeps a quadratic form exactly, and the share
  exchanged is exactly the CHORD of its angle: 2 sin(θ/2) = ε. Expect: this is the cleanest
  machine-side turn (fractions only, nothing grows), and the chord/arc pair is the M6 root.
G3 (M2). Closing forces turns (a root of unity: the count of steps is what is whole); only
  accumulating forces radians (the first-order share of a step is the angle). Both are one step
  e^{iθ}; their ratio is 2π. Expect a clean sentence, nothing that picks 2/9.
G4 (M3). On a regular net the ring at depth d has a whole number of places times d (6d on the
  triangular net), so the net's "π" is a whole number (3) and the angle by counted arc/radius is a
  fraction of a turn. True radians need a round, fine limit. With geometric growth there is no
  circle: width ~ λ^d, a hyperbolic plane whose radius of curvature 1/ln λ is the only natural
  "one"; for a doubling ln 2 per layer, which is 2·atanh(1/3): the thirds as a rapidity.
G5 (M4). No circular or hyperbolic function of a fraction (or a square root of one) equals 2/9
  exactly (transcendence). Near hits exist (atan(2/9), asin(2/9), 2 atan(1/9) ...), all within a
  few per cent, none exact. Speed 1/3 gives rapidity ½ ln 2 and proper time per tick 2√2/3 =
  2√(2/9): the tower's √(2/9) is exactly half the clock rate of a thing at field 1/3 (BOD-069).
G6 (M5, guide). For the wheel (1 + √2 cos(δ + 2πk/3))², Σ and Σ of squares of the roots are fixed;
  every δ-dependence goes through cos 3δ only (the product of the three cosines). At δ = 2/9,
  3δ = 2/3 (= ω for α = 1/3). Expect no exact identity that picks 2/9; nearest special point
  δ = π/12 (one root zero).
G7 (M6). Square root enters as: shares α + ω = 1 (a straight segment) become amplitudes
  √α² + √ω² = 1 (a quarter circle of radius one): the square root IS a wrap of the straight line of
  counts onto a circle whose radius is the One. Expect this to be the best lead for "the radius
  becomes the one", but its angle for thirds is atan(1/√2) = 0.6155, not 2/9.
G8 overall. The wrap (a count becoming radians) will come out generic: every share becomes the
  same number of radians in the fine limit, so the wrap cannot single out 2/9; if 2/9 is special,
  it is special on the machine's side (thirds), not through the wrap.

## Explored

`wrap.py` (plain python, fractions, sympy, mpmath at 50 digits for reading off angles), writes
`results.json`. One round. Everything below is computed unless marked by hand or cited.

M1. Three steps that exchange a share e = δ/n between two wires x, y, δ = 2/9, n = 1, 2, 3, 9,
27, 81, 243: (a) the plain exchange (x − e y, y + e x); (b) the Cayley step with half-tangent
δ/2n, entries fractions, size exactly one; (c) a step done one after the other: x ← x − e y, then
y ← y + e·(new x), matrix [[1, −e], [e, 1 − e²]], entries fractions. Shortfalls against δ checked
against the hand forms. M2. Closing against accumulating; the off-uniform part I − J/N of a ring of
N. M3. Rings on flat nets (4, 6, 8 links); layer widths of a doubling and of run 1257's carried
sequence 1, 1, 2, 3, 4, 6, 9, 14, 21. M4. Speed 1/3 in the map's terms (BOD-002, BOD-069); a scan
of atan, asin, acos, atanh, asinh, ln, 2 atan, 2 asin of fractions p/q (q ≤ 9, ≤ 3) and their
square roots, times 1, 1/π, π, for values within 1% of 2/9. M5 (guide, from a fit in the tower):
the wheel x_k = (1 + √2 cos(δ + 2πk/3))², symbolic sums and product; a scan of δ in steps of 1/180.
M6. Shares onto amplitudes; the step's chord against its arc.

## Found

M1 (computed, exact where fractions).
- Plain exchange: angle n·atan(δ/n), short of δ by δ³/(3n²) to four figures at every n; size
  squared exactly (1 + δ²/n²)^n (85/81 at n = 1), so the size grows by about δ²/(2n). Radius is
  one only in the limit.
- Cayley: size exactly one at every n (77/85, 36/85 at half-tangent 2/9; 40/41, 9/41 at 1/9;
  half-tangent 1/3 is the 3-4-5 turn 4/5, 3/5). Angle 2n·atan(δ/2n), short by δ³/(12n²).
- One after the other (new, as far as the search shows; the old "Minsky circle"): determinant
  exactly 1, the form x² + y² − e·x·y kept exactly (= 1 at every n, checked in fractions), trace
  2 − e², so cos θ = 1 − e²/2 and **the share exchanged is exactly the chord of the step's turn,
  2 sin(θ/2) = e** (sympy: 2/9). Total turn 2n·asin(δ/2n), OVER δ by δ³/(24n²) (to 7 figures at
  n = 243). Only whole e: e = 1 closes after exactly 6 steps (a sixth of a turn; its square a third),
  e = 2 after 2. Nothing grows, nothing is irrational in the step.
- At no finite n is the turn exactly δ radians: atan, asin of a nonzero fraction is never a
  fraction (Lindemann–Weierstrass, cited, not proven here). The count δ IS the angle with the radius
  as the one only in the limit of ever finer exchange: it needs n without end, which by BOT-117 needs
  growth. And it does so for EVERY δ: the limit takes any share to the same number of radians.
- A step that keeps the size exactly with exchange share exactly 2/9 needs cos = √77/9 (not a
  fraction); no Cayley half-tangent that is a fraction gives sin = 2/9.

M2 (by hand, with the computed ring projector).
- Turns are the unit of what must close: a step taken n times must give back the start (or the
  bounce), so the angle per step is (whole count)/n of a turn; matrices of whole counts close only
  at turns 1/N (a permutation of N wires has phases 2πk/N). Niven (cited): a turn with cos and sin
  both fractions is a fraction of a turn only at 0, 1/4, 1/2, 3/4; so the map's quarter turn over n
  (BOD-008) and the heaviest body at a quarter turn (WAL-077) are where the two meet.
- Radians are the unit of what only accumulates: the angle of a step is its first-order share of
  exchange, e = dθ, the radius (the size of the amount, kept one, BOD-007) as the one.
- One step e^{iθ}, two readings: the count of steps to close (turns) and the share exchanged a step
  (radians); the ratio is 2π, the first of e^{2πi} = 1. So the two rules do not fight: the working rules's
  "a full turn is the unit" is the rule for what closes, a radian for what accumulates. A body
  turning 2/9 rad a tick never bounces: it would need n = 9π/4 = 7.07 ticks.
- Ring of N, off-uniform part I − J/N, row over N: for N = 3 it is (2/9, −1/9, −1/9) =
  (2/9)·cos(2πk/3) exactly; the tower's overlaps are (1/N)(I − J/N) at N = 3. N = 2 and 3 are the only
  rings whose off-uniform part is ONE cosine (computed to N = 6; true for all N > 3 by hand: there
  are then two or more pairs of modes). So on the ring of three the variance of one-on-in-three,
  2/9 = (1/3)(2/3), is the size of a single pure turning mode whose angle is a third of a TURN.

M3 (computed and by hand).
- On a flat net a ring at depth d has a whole number of places times d (4d, 6d, 8d), so the net's
  own "π" is 2, 3, 4 and a counted arc/radius is a fraction of a turn: 2/9 net-radians would be 1/18,
  1/27, 1/36 of a turn. Hangs on the net; no reason to prefer one. True radians need a round,
  fine limit.
- Geometric growth: width over depth is not fixed (doubling: 2, 2, 2.7, 4, 6.4, 10.7, ...; run 1257's
  sequence goes to a ratio 3/2). The layers then are a hyperbolic plane, not a circle: the only
  natural "one" is the curvature radius 1/ln λ (1.443 layers for doubling, 2.466 for 3/2), there is
  no full turn round the growth. ln 2 = 2·atanh(1/3) exactly: a doubling a layer is, read as a ratio
  of two counts, the shares 1/3 : 2/3 (BOD-002). In this picture the radius is the one with nothing
  chosen, but what it measures is a rapidity, not a circular angle.

M4 (exact, BOD-002, BOD-069).
- Shares α = 1/3, ω = 2/3: field u = ω − α = 1/3, αω = 2/9 = (1 − u²)/4, rapidity
  ½ ln(ω/α) = ½ ln 2 = 0.3466, Bondi factor √2, γ = 3/(2√2), proper time a tick √(8/9) = 2√(2/9).
  So **the tower's "the observer reads √(2/9), proper time" is exactly the map's own 1 − u² = 4αω:
  the root of the product of the shares is half the clock rate of a thing at field u = ω − α.** At
  thirds, and only there, α = ω − α (the smaller share equals the field), so 2/9 is also 2u².
- Scan: 12 forms within 1% of 2/9; closest asinh(√(4/7))/π (3.6e-4), 2 asin(1/9) (2.1e-3), 2 atan(1/9)
  (4.1e-3), ln(5/4) (4.1e-3). None exact and none can be: no circular or hyperbolic angle of an
  algebraic share is a nonzero fraction (Lindemann–Weierstrass, cited). Rechecked the tower: no frame
  angle at v = 1/3 is 2/9 (rapidity 0.3466, Gudermann angle asin(1/3) = 0.3398, acos(1/3) = 1.231).

M5 (guide only: the wheel comes from a fit in the tower).
- Exact (sympy): Σ roots = 3, Σ x = 6, Σx/(Σ roots)² = 2/3 for every δ; with a general coefficient a
  it is 1/3 + a²/6, and = 2/3 forces a = √2. So the √2 is forced by the share 2/3 (the roots' spread
  equals their mean); √2/3 = √(2/9). Product of roots = −1/2 + (√2/2) cos 3δ; Σ x² = 51/2 + 6√2 cos 3δ.
  **Every dependence on δ goes through cos 3δ alone.** At δ = 2/9, 3δ = 2/3 rad (= ω; by hand,
  3αω = ω since 3α = 1). The nearest special point is δ = π/12 (a root is zero), then π/6.
- Scan of δ for ratios close to fractions (denominators ≤ 30): 2/9 is not special (its best is the
  tiny ratio's closeness to 0, 2.9e-4, same as its neighbours). Nothing exact picks 2/9; by
  transcendence (cited) cos(2/3) is not algebraic, so no algebraic identity in thirds can.

M6 (by hand, checked numerically).
- Shares on the straight segment α + ω = 1 go, by the square root, to amplitudes (√α, √ω) on the
  quarter circle √α² + √ω² = 1: **the square root wraps the straight line of counts onto a circle
  whose radius is the One.** A step dα of count is an arc dα/(2√(αω)); at thirds 3/(2√2) = 1.0607 =
  γ at u = 1/3 (same identity as M4). The thirds sit at atan(1/√2) = 0.6155 on that circle; the
  angle between (1/3, 2/3) and (2/3, 1/3) is acos(2√(2/9)) = asin(1/3) = 0.3398. Not 2/9.
- In M1 (c) the share is the chord and the angle the arc; their gap is cubic, closes only in the limit.
  A step of chord 2/3 has versine exactly 2/9 (1 − cos θ = e²/2) and turn 2 asin(1/3) = 0.6797: 2/9
  here is a count (the sag of a chord of 2/3), with an angle that is not a fraction. By construction;
  a curiosity.

## Dead ends

- Any exact identity that makes a circular or hyperbolic angle of a fraction (or a root of one) equal
  to 2/9: impossible (Lindemann–Weierstrass, cited). The 12 near hits are numerology.
- A body that turns 2/9 rad a tick as a split bounce: n = 9π/4 is not whole; it never closes.
- The flat net's whole-number "π" (2, 3, 4): the turn it gives 2/9 hangs on the net (1/18, 1/27, 1/36).
- The wheel singling out 2/9 (M5): nothing found; δ only enters through cos 3δ, and 2/9 is not special
  in any combination tried.
- "The wrap picks 2/9": every wrap found (M1 limit, M6 roots) takes every share to its own number of
  radians alike. A wrap cannot single out a number; the machine has to.
- Slip, corrected in the run: I first read the one-after-the-other step's angle from the image of
  (1, 0); for a step that is not a pure turn that is wrong. Read from the trace it agrees with
  δ + δ³/(24n²) to 7 figures.

## What each lead would need

- L1 (shares to amplitudes, M6, with M1): that the view's amounts on links are the roots of the
  machine's shares (the Born rule read backwards); then a share exchanged a tick, in ever finer steps,
  is that many radians. Needs: growth for the fine limit (BOT-117, BOT-118), and a derivation that
  amounts are roots of shares (open on the map; QUA records).
- L2 (one-after-the-other step, M1 c): a gate that updates two wires in order with a share e of the
  whole; it keeps a form exactly with fractions and its share is the chord. Needs: a reason in the
  gate graph for the order (a causal order is natural, BOT-100), and a rule for refining e = δ/n as
  the graph grows. Would sit with BOD-007 (squares kept) as a fraction-only version.
- L3 (two units, M2): a short Lean file: for a step e^{iθ}, closing after n gives θ = 2πk/n (turns);
  the first-order exchange share is θ (radians); with Niven for the quarter turn. Mathematics only.
- L4 (√(2/9) as half the clock rate, M4): already on the map (BOD-069); a record joining the tower's
  reading to it; and a step from "thing on a third of the time" to "field u = 1/3".
- L5 (the ring of three, M2): that 2/9·cos(2πk/3) is (1/3)(I − J/3), and N = 3 the only ring past two
  with a single turning mode: a small Lean lemma. To make 2/9 an exchange rate a tick, a NOR of the
  1/3 and 2/3 streams will NOT do it: by WAL-144 two streams of one period hand on a share set by
  their starts, not the product; the product needs coprime periods.
- L6 (hyperbolic growth, M3): a count of how the gate graph's widths grow (run 1257 left four
  choices open); if λ = 2, the layer step is ln 2 = ln(ω/α) at thirds.

## Limits

One round; small exact computations, not a proof. Lindemann–Weierstrass and Niven are cited, not
proven here. The wheel form and the number 2/9 as an angle come from the tower's fit and are used only
as a guide to where to look. No comparison with measurements. Three exchange steps were tried; there
may be others (a turn read on more than two wires, e.g. a ring of three's own permutation, gives turns
of a third only). The M5 scan measures closeness to fractions only, one crude test.
