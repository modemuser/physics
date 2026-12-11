# run2154: pixels on E8's own lattice, a step between neighbours a root (9 Dec)

One exploratory run to a brief. The way E8 pixels connect is itself E8 ("Sierpinski E8", the holon).
Run 2153 found the rule inside the pixel and not on the plate's four null links. Here the pixel positions are vectors of
E8's own lattice Λ (simple-root coordinates, Λ = Z^8, form C = the Cartan matrix) and a step is a root. Nothing new was
meant to be put in; where a choice could not be avoided every variant was run.

Words: chronon (a root with its opposite; in the scripts one root), pixel, the plate, tick, day, holon; "raster" only
in quotation. W = the tick on roots (standard order of `src/python/physics/`, W = s_θ c), θ = (2,3,4,6,5,4,3,2),
b = (3,6,8,15,10,6,3,1) the day vector, u2 = (1,2,2,3,2,2,1,1), f = <a, b>, σ = <a, u2>, g_t = <W^(t+1) a, θ> the bit
of tick t (run 2139's convention). Kinds: **[exact]** integers or rationals, every case enumerated or an exact
identity; **[by hand]**; **[reading]**; **[computed]** a seeded sample.
Nothing outside `sims/run2154/` was edited; no record filed; nothing committed. Compute: about 45 s in all.

## Searched first (before any script)
`registry.py find` and `seen.py`: "tick eigenspaces"; "projector tick"; "affine translation day"; "two fives";
"A4 A2 index"; "displacement per day"; "fixed point affine"; "movers lattice". Records read: CRY-975, 978, 981, 252,
053, 973, 1017, 1030, 1812, 1829, 1834; lab notes of runs 2153, 2149, 2139, 2142, 2152.
- **The tick's eigenspaces are on file.** CRY-973 (run 1819, all 256 orders): R^8 = b (1) + V_2 (1) + V_3 (2) + V_5 (4),
  W = W_2 W_3 W_5, roots in them 2, 6, 20 (A1, A2, A4); CRY-975 / CRY-1017 (Lean): the still A4 and the turning A4,
  index 5, b = (2,2,2,-3,-3) on the still five; CRY-1030: (b ± u2)/2 are lattice vectors of norm 8. So L1 was
  already known; the exact projectors, the operator K and what each class of run 2153 has on each eigenspace are not
  on file.
- **The day's shift of a root's frame** is on file (CRY-053, CRY-252 in Lean: (α, n) → (W α, n + <α, φ>), thirty turns
  shift by <α, T>). The same thing read as a map on POINTS of R^8 (x → W x + θ), its axis, and its action on the layers
  of run 2153: nothing found ("affine translation day", "fixed point affine": 0 records, 0 lines).
- "displacement per day", "movers lattice", "projector tick": nothing. No record has a chronon hopping on E8's own
  lattice.

## Tested
Parts A to G of the brief. Scripts `common.py`, `partABC.py`, `partDEG.py`, `partF.py`, `make_dashboard.py`; outputs
`*.out`, `results.json`, `paths_D2after.npy` (240 roots × 31 ticks × 8), `dashboard.html`.

## Predicted
`predictions.md`, before any script: the coordinator's L1 to L7 (verbatim) and mine N1 to N11 (worked by hand first).

## Results

### A. The tick as a linear map [exact]
Characteristic polynomial (x - 1)(x + 1)(x² + x + 1)(x⁴ + x³ + x² + x + 1). With c_p(t) = p - 1 if p | t, else -1:

    P_1 = (1/30) Σ_t W^t = b bᵀC / 30          P_2 = (1/30) Σ_t (-1)^t W^t = u2 u2ᵀC / 2
    P_3 = (1/30) Σ_t c_3(t) W^t                 P_5 = (1/30) Σ_t c_5(t) W^t
    K   = (1/30) Σ_t 5 (t|5) W^t   ((t|5) = +1 for t = ±1, -1 for t = ±2, 0 for 5 | t mod 5),   K² = 5 P_5

All rational, orthogonal projectors, commuting with W, P_1 + P_2 + P_3 + P_5 = 1, ranks 1, 1, 2, 4; denominators 30,
2, 3, 5; K is an INTEGER matrix: it is √5 on the four-space (the difference of the two planes turned by 1/5 and by 2/5,
times √5; in our letters √5 = 2φ - 1), so no √5 is needed anywhere below. The matrices are in `results.json`.
- Lattices cut out, Λ ∩ V: Z b (norm 30, no root); Z u2 (A1); the A2 of the 6 period-3 roots (det 3); the A4 of the 20
  period-5 roots (det 5). Their sum has index **30** in Λ, quotient Z/30. Λ ∩ (b + u2 + thirds) is the still A4
  of CRY-975 (det 5, 20 roots); Zb + A1 + A2 has index 6 in it.
- Every root: f²/30 + σ²/2 + |a_3|² + |a_5|² = 2. Types (f, σ, |a_3|², |a_5|², <a, K a>): 29 with signs, **12 up to
  the signs of f and σ**. Over the eight places of set 0 (set 1: σ reversed):

      places, the five (5)        (-6, 0, 0, 4/5, 0)          places, the three (3)     (-5, -1, 2/3, 0, 0)
      movers within the five (20) (0, 0, 0, 2, ±2)   10 + 10   movers within the three (6) (0, 0, 2, 0, 0)
      movers between (30)         (∓1, ±1, 2/3, 4/5, 0)  15 + 15
      fill three (56)             (-1,-1, 2/3, 4/5, 0): 15;  (-2, 0, 2/3, 6/5, ±2): 15 + 15;  (-3, 1, 0, 6/5, ±2): 5 + 5;  (0,-2, 0,0,0): 1 (= -u2)
      fill six (28)               (-3,-1, 0, 6/5, ±2): 5 + 5;  (-4, 0, 2/3, 4/5, 0): 15;  (-5, 1, 2/3, 0, 0): 3
      (against three, against six, opposites of places: f and σ reversed)

  The movers within the five lie wholly in the four-space, those within the three wholly in the plane (P a = a).
- θ itself: (f, σ, |θ_3|², |θ_5|², <θ, Kθ>) = (1, 1, 2/3, 4/5, 0): |θ_p|² = (p - 1)/p for p = 2, 3, 5 and 1/30 on b.
- The grade of run 2153 reads only P_1 and P_2:
  grade_s(x) = (1/3) Σ_k <x, h_k> = -<x, w_s>, w_s = (b ± u2)/2, i.e. -(f ± σ)/2 with P_1 x = (f/30) b, P_2 x = (σ/2) u2.

### B. The lattices of movers [exact]
- Movers within the five: A4, det 5, 20 roots, = Λ ∩ V_5. Within the three: A2, det 3, 6 roots, = Λ ∩ V_3, the same
  lattice for both sets of eight. All 56: **A7, det 8, 56 roots; it is exactly the grade-0 layer of Λ** (all lattice
  vectors orthogonal to w_s), and Λ / (A7 + Z w_s) = Z/8: Λ is the layers g ∈ Z, layer g = a coset of A7 shifted by
  g w/8; roots sit on layers -3..3 as 8, 28, 56, 56, 56, 28, 8. The two sets give two different A7's.
- Four of the five places: A3, det 4, **12 roots: the twelve neighbours of close packing**. Λ / (A4 + still A4) = Z/5.
- Kept by the tick: A4 and A2 yes (W turns the five in one ring of 5; the six joiners in one ring of 6, σ alternating);
  an A7 no: **W carries the A7 of one set onto the A7 of the other; two ticks keep each**. An A3 on four of the five:
  not kept by W nor W^6; kept by W^5 (which fixes each of the five places).

### C. The affine tick on points [exact; convention by hand, checked]
`src/python/physics/` has s_0 (α, n) = (s_θ α, n + <α, θ>). Read α + nδ as the function x → <α, x> + n, the group acting by
(gφ)(x) = φ(g⁻¹x). Then s_0 on points is the mirror <x, θ> = 1, x → s_θ x + θ, and one tick in the standard order
(the eight first, the ninth last) is

    A x = W x + θ,        level of core after k ticks = <α, A^(-k) 0>   (checked against `tick.stack_level_after`).

(The other reading, points pulled the other way, is A⁻¹: every sign of time below reverses, nothing else.)
- **A^30 x = x + b for every x**: a day is the translation by the day vector, b = -(sum of the five places).
  (Σ_t W^t θ = b; so f(θ) = 1.)
- No fixed point (<A x, b> = <x, b> + 1). A is a screw: it keeps one line, x_0 + s b,
  x_0 = (91/60, 13/6, 29/10, 49/12, 7/2, 83/30, 23/12, 59/60), |x_0|² = 269/360, not a lattice point; its parts:
  u2/4 on the reversed line, (2/3,2/3,1,4/3,1,2/3,2/3,1/3) in the plane, (3/5,1,7/5,2,2,8/5,1,2/5) in the four-space. Along b every point
  advances b/30 a tick; across, it turns about the axis by W.
- **Layers: the grade is a clock common to all pixels, with a beat of two.**
  grade_0(A x) = grade_1(x) - 1, grade_1(A x) = grade_0(x): a tick carries a layer of one set of eight onto a layer of
  the other, stepping by 1 and 0 in turn (σ(θ) = 1 decides which); two ticks: every layer of either set advances by
  exactly 1; a day: 15, for every x. Within a layer a day shifts by the part of b in A7's space, b - (15/8) w, norm 15/8.
- A² x = W² x + (θ + Wθ), and θ + Wθ = (2,3,4,6,5,4,3,1) is a root (f = 2, σ = 0).

### D. A chronon, state (x, a) [exact, all 240 roots]
- **D1** (x by A, a by W): every pixel goes to x + b in a day; relative positions are only turned by W and are back
  after thirty ticks. Nothing travels relative to anything. [trivial]
- **D3** (the root α + nδ, layer n the one coordinate) is the same as "hop by the bit along the mirror's root θ, which
  does not turn": x → x + g_t θ, x_30 = x_0 + f(a) θ. A one-dimensional row Z θ; CRY-252 restated, nothing added.
- **D2** (hop along the chronon's own root, x → x + g_t a_(t+1), 'after'; the 'before' variant x + g_t a_t gives
  W⁻¹ D exactly). **Not linear.** D(a) = Σ_t <W^t a, θ> W^t a = 30 E(a aᵀC) θ, E the mean over the tick's powers:

      D(a) = (f²/30) b + (15/2) σ² u2 + 15 |a_3|² θ_3 + (15/2) |a_5|² θ_5 + (3/2) <a, K a> K θ

  checked on all 240. θ_3 = (1,1,4/3,2,5/3,1,1,2/3), θ_5 = (2/5,4/5,7/5,2,2,9/5,7/5,4/5), Kθ = (0,0,-1,0,0,1,1,0)
  (norm 4, orthogonal to θ_5). So:
  - D(-a) = D(a) and D(W a) = D(a): the displacement belongs to the chronon (the root with its opposite) and to its
    ring; **the signs of f and σ are lost**: the part along b is f²/30 (<D, b> = f² ≥ 0), the part along u2 is
    (15/2)σ² u2, always the same way. It is run 2139's law with f → f² and σ → σ².
  - The direction of motion in every eigenspace is θ's, the same for all roots; a root only sets five weights. All D
    lie in the 5-space spanned by b, u2, θ_3, θ_5, Kθ. The mean of D over the roots is (15/2) θ.
  - **Twelve values of D** (12 classes = the 12 types of A up to sign), none nought: **no root is back on its pixel
    after a day.**

        roots  |f| |σ|  |a_3|² |a_5|²  q    |D|²   (speed/light)²   <D,b>  <D,u2>
          2     0   2    0      0      0   1800      1                0     60     D = 30 u2
          6     0   0    2      0      0    600      1/3              0      0     D = 30 θ_3 = 10 (3,3,4,6,5,3,3,2)
         10+10  0   0    0      2     ±2    216      3/25             0      0     D = 15 θ_5 ± 3 Kθ
         20+20  3   1    0      6/5   ±2    216      3/25             9     15
         60     1   1    2/3    4/5    0    208      26/225           1     15
         12     5   1    2/3    0      0    200      1/9             25     15
         30+30  2   0    2/3    6/5   ±2    168      7/75             4      0
         30     4   0    2/3    4/5    0    104      13/225          16      0
         10     6   0    0      4/5    0     72      1/25            36      0     D = 6 (1,2,3,5,4,3,2,1)

  - **Light (±u2) steps one whole root every tick, always +u2**: the only chronon whose thirty steps are parallel, so
    the unique fastest, 30 u2 a day. **A place of the five goes in a straight line too**, one root every fifth tick,
    D = -6 χ*, χ* = (-1,-2,-3,-5,-4,-3,-2,-1) the one place with <χ*, θ> = -1 (θ_5 = -(χ*)_5): a fifth of light.
    The three joiners: a third of light. Everything else zigzags.
  - Parts in the plane of thirds and the four-space of fifths: nought only where a_3 = 0 (72 roots) or a_5 = 0 (20).
    **The 26 movers do not return: those within the three travel only in the plane of thirds (30 θ_3 a day), those
    within the five only in the four-space (15 θ_5 ± 3 Kθ).** A coarse observer reading b and u2 sees them at rest.
  - No relation between |D|², f and σ of Minkowski's kind was found (|D|² is not monotone in |f|). [reading]
- **D12** (my addition: pixels turned by A as in D1 AND the hop along the own root): exactly

      x_30 = x_0 + b + f(a) a          ('before': b + f(a) W⁻¹ a)

  the common shift plus the root times its day sum. The 28 roots with f = 0 (20 + 6 movers, ±u2) ride the common shift
  and are back; light does not travel in this variant. Image of the 240: nought and 106 points f a.
- **D4** (my addition: hop by the bit along the mirror's root as the chronon's own frame sees it, W^(-t-1) θ): linear,
  symmetric, commutes with W, an integer matrix:

      D4 = Σ_(r in θ's ring) r rᵀC = P_1 + 15 P_2 + 10 P_3 + 6 P_5 = 30 (P_1/30 + P_2/2 + P_3/3 + P_5/5)
      D4(a) = (f/30) b + (15/2) σ u2 + 10 a_3 + 6 a_5,     det 1,944,000,   Λ / D4 Λ = Z/2 + (Z/6)² + (Z/30)³

  This is the form L2 expected (l = 1, 15, 10, 6 = 30 over the period). With θ turned forward instead (W^(t+1) θ) the
  10 and 6 become 10 and 6 times an isometry of the plane and of the four-space (checked; by hand a reflection), and D(W a) = W⁻¹ D(a).
- Paths tick by tick for eleven roots: `results.json`, `D_paths`; the dashboard shows the squared distances.

### E. Space and time
- The four-space b + u2 + plane of thirds is kept by the tick; **it is the space of CRY-975's still five** (its
  lattice points are the still A4). Gram on (b, u2, two roots of the plane): diag(30, 2) + [[2, -3], [-3, 6]]: positive
  definite. Nothing here supplies a sign: time's minus would have to come from outside E8 (as E12's form does). [exact]
- Against run 2139 (re-run here: per 60 ticks D_60 = (f/2) τ - (15σ/2) δ', τ = n_1+n_2+n_3+n_4 of norm -12,
  δ' = n_1-n_2+n_3-n_4 of norm 4; rank 2 for all 24 link orders). Per 60 ticks on (b, u2):

      plate      (f/2) τ  - (15σ/2) δ'
      D4         (f/15) b + 15σ u2          linear:   Φ(τ) = 2b/15, Φ(δ') = -2 u2 carries one into the other, all 240
      D2         (f²/15) b + 15σ² u2        even in the root: no linear map from M, any link order (the plate's hop is odd)

  Light: plate 1/2 a tick with T = 0; D4 u2/2 a tick with no b part; D2 a whole u2 a tick with no b part.
  The plane of thirds has no image on the plate; in D4 it carries 10 a_3 a day (nought for 72 roots), in D2 15|a_3|² θ_3.
  The map Φ sends norm -12 to +8/15: the sign of time is not carried. [exact]
- The other candidate, A3 on four places (twelve neighbours): a lattice of rank 3 inside the four-space of FIFTHS, not
  kept by the tick (only by W^5). Only identified; not run.

### F. Bodies
**Step 1, D2 and no meeting rule [exact].** After n days x_a - x_b = n (D(a) - D(b)) + a bounded part: together for
ever exactly when D is equal [trivial]. 3,672 of 28,680 pairs: the 120 opposite pairs (on one pixel at every tick),
and pairs on one ring or on a ring and its opposite, which are on one pixel on 1 to 24 ticks of a day and at most
squared distance 26 apart. Pairs with unequal D share a pixel on at most 5 ticks of the first day and part.
- **Run 2150's two triangles stay together**: one D for all six period-3 roots; the three are on one pixel every third
  tick and never more than one root apart.
- Run 2153's closed threes of movers on eight places (112 with senses): only those 2 have one D. The others part.
- **A closed four (30 of them, each summing to twice a place) does not stay together**: its four roots have two values
  of D, 15θ-parts equal and ±3 Kθ apart (the sign of <a, K a>; it does not sort protons from neutrons: 5 + 5 each); they
  part by 6 Kθ a day and are never all four on one pixel.
- D12: together only opposite pairs and the 28 at rest. D4: invertible, no two roots stay together.

**Step 2, with run 2152's either/or meeting [exact for one pixel; computed for the sample]. This carries put-ins.**
Free: D2. Exactly the two on a pixel with product ∓1 get, instead, c and the mirror ρ = c a ± c b in θ's place:
(a, b) → (-c b, -c a) for -1, (c b, c a) for +1; the hop is <a', ρ> times a' ('own') or times ρ ('mirror').
- 'mirror': **all 6,720 pairs of product -1 are bound for ever**: on one pixel every tick, back on the pixel after 15
  ticks with roots exchanged, after 30 with roots back. Product +1: meet once and part. Started one root apart
  (300,000 random starts, 120 ticks): 976 ever meet, 486 of them bind and none breaks. So pairs form and rest; they
  do not break (run 2152 had them break).
- 'own': nothing binds: every pair meets once (148 twice) and parts.

### G. Self-similarity, stated so it could fail: it fails for these hops [exact]
- D2 sends the 240 roots to **12 points**, in a 5-space, norms 72 to 1800: not a root system, not a copy of E8.
- D12 sends them to nought and 106 points f(a) a: the roots drawn out along themselves by their day sum; not a root
  system (norms 2f²).
- D4 is linear and invertible: the image is 240 points of norms 30, 72, 96, 110, 156, 180, 200, 208, 450: **not a
  multiple of an isometry on R^8** (1, 15, 10, 6), so not a scaled E8; it IS a multiple of an isometry on each
  eigenspace alone and on no sum of two: the A4 of the five comes back 6 times as large, the A2 of the three 10 times,
  ±u2 15 times, each turned copy an honest scaled root system of its own eigenspace.
- What does hold of "the part is the whole": the affine tick. A day moves every pixel by b, which is minus the sum of
  the five places, and E8's lattice is its own lattice of translations. That is the affine group's definition
  [trivial], not a finding.

### H. Odd things, kept
- **D4 = 30 (P_1/30 + P_2/2 + P_3/3 + P_5/5)**: summing <a, r> r over the thirty roots of θ's ring weighs each clock by
  thirty over its period; θ's shares are (p - 1)/p.
- **The first six points of the origin's path under A are roots**: A^k 0 = Σ_(t<k) W^t θ has norm 2 for k = 1..6, then
  4, 4, 4, 4, 6, 6, 8, ... up to 30 at b.
- Under D2 light and the five places are the only chronons that go straight; speeds squared against light:
  1, 1/3, 3/25, 26/225, 1/9, 7/75, 13/225, 1/25.
- K, the integer matrix that is √5 on the four-space, splits the period-5 movers 10 + 10 and the f = ±3 and f = ±2
  roots by the sign of <a, K a> = ±2: possibly the label run 2149 found as "p5(t) → p5(2t)" between rings: a guess, not checked.
- The four-space time + u2 + thirds is the STILL five's space: the candidate for 1 + 3 is the half of E8 the clock of
  five leaves alone.

## Predictions: held or failed
- **L1 held** (and was on file: CRY-973, CRY-975).
- **L2 FAILED for D2**: D2 is quadratic and even, not linear; it does not commute with W as a map (D(W a) = D(a));
  its b part goes as f², its u2 part as σ². L2 holds word for word for D4 (l = 1, 15, 10, 6), a variant I added.
- **L3 held**; of the two: the 26 movers do NOT return under D2, they travel only in the hidden directions.
  (Under D12 they return.)
- **L4 held**, sharper: per day all points shift by b; the grade steps 1, 0, 1, 0 and passes between the two sets.
- **L5 held for D4** (time and one drift axis match the plate by a linear map; the plane of thirds is new);
  **for D2 it fails**: no linear map at all.
- **L6 held.** On single eigenspaces D4 is a multiple of an isometry.
- **L7 held** [trivial].
- Mine: N1 held (x_0 not a lattice point: held). N2 held. N3 held. N4 held. N5 held (σ(θ) = 1; l_3 = 10, l_5 = 6,
  the K term nought, which I had not foreseen). N6 held. N7 held. N8 held. N9 held. N10 held (two classes of ten;
  a closed four parts) but my reason was wrong: its roots differ in <a, K a>, not in ring type. N11 held (12 points).

## What is trivial, plainly
- L4 and all of C: any element of the affine Weyl group is x → W x + v with v in the lattice, and W^30 = 1 gives a
  translation after thirty ticks. Only the vector (b), the axis and the beat of two on the layers are content.
- D1, D3: restatements (D3 is CRY-252). L7: linearity in time. A7 = the grade-0 layer, Z/8: any A7 in E8.
- D2's formula: averaging a aᵀC over a cyclic group leaves its parts on the eigenspaces (Schur). The content is θ's
  shares, the 12 values, who goes straight, and that the motion is even in the root.
- That D4 is a multiple of an isometry on each eigenspace: any symmetric map commuting with W is, on the line, the
  line and the plane; on the four-space only because <θ, Kθ> = 0.

## Slips
- First draft of `partDEG.py` had a garbled first formula function and two placeholder strings in part E; removed
  and the script rerun whole; the notes quote the rerun.
- `partF.out` prints the table "largest squared distance" as (kind, distance): pairs; some keys in `results.json`
  under `F1.closed_fours` carry numpy's type names. Harmless.
- N10's reason (above).

## Limits
- Standard order of the nine only (all 256 are conjugate, CRY-258; θ's shares could differ by order: not checked).
- Step 2 of F: one pair at a time, two hop forms, one sample of starts one root apart; no gas, no three on a pixel.
- E: the A3 alternative was only identified, not run.
- No comparison with measured values of any kind.

## Put-ins
- D2: that the hop is along the chronon's OWN root, and 'after' against 'before' (they differ by W⁻¹ only).
- D12: that pixels are also turned by the affine tick. D4: that the hop is along θ as the chronon's frame sees it.
- Convention: points pushed by A (not A⁻¹); the bit read after the tick (run 2139's).
- F step 2: run 2152's either/or meeting, the form of its hop on this raster ('own' or 'mirror'), 'exactly two'.
- Inherited: the standard order of the nine. Not used: the link order j = 1 + (t mod 4) (only in the re-run of the plate).

## What is new, against what
- Against **CRY-1834 (run 2153)**: the classes over the eight places by their parts on the tick's four eigenspaces;
  A7 = the grade-0 layer and Λ as its layers (Z/8); the tick carries one A7 onto the other and the grade steps 1, 0;
  the grade reads P_1 and P_2 only; the movers as the lattice's own A4, A2. And the test it asked for one level on:
  with steps along roots the day's image of the 240 is not E8 again for any hop tried.
- Against **CRY-1812 (run 2139)**: on E8's own lattice no link order is needed. D4 reproduces the plate's time and
  drift (Φ(τ) = 2b/15, Φ(δ') = -2u2) and adds motion in the thirds and fifths (10 a_3 + 6 a_5); D2 gives the same law
  squared (f², σ²), light a whole root a tick, the five places straight at a fifth of it, and no root at rest (the
  plate had 26 not drifting; here they move in the hidden directions).
- Against **CRY-1829 (run 2149)**: the four parts of the bits (steady, 2, 3, 5) are the four projectors; under D2 each
  part moves the chronon along θ's own part with weight |a_p|²: the parts a coarse observer loses are motion in the
  plane of thirds and the four-space.
- Against **CRY-975 / 978 / 1017 / 973**: exact projectors and the integer K; the four-space time + u2 + thirds is the
  still five's space; index 30 of Zb + A1 + A2 + A4.
- Against **CRY-252 / CRY-053**: the same turn as a map on points, A x = W x + θ, its axis x_0, A^30 = translation by b,
  the first six points of the origin's path being roots; D3 is CRY-252 itself.
