# run2147: the full hop on W_12's eigenvectors: what the 28 pure roots do (question 3) and what the stretch is (question 5) (7 Dec)

Questions 3 and 5 of `notes/PLATE-PLAN.md` ("The question marks"); records CRY-1820, CRY-1822. Words: pixel, the plate,
the hop, chronon, M (the four null links, Gram 1 - J). Kinds: [exact] integers or rationals, every case enumerated;
[digits] mpmath, 50 digits; [computed] floats; [by hand]; [reading]. Nothing is put in beyond run 2142 arm A (the
records' full hop) and run 2139's plate layouts (a put-in of that run). No comparison with measured values of any
expansion.

## Searched first
`registry.py find` and `seen.py` for: expanding eigenvector; recession proportional to distance; Hubble; stretch above
the stack; rho_12; centre of the cloud.
- "recession proportional to distance", "centre of the cloud": no record, no line.
- "Hubble": only the old map's swelling rule (COS-008, COS-059: put in) and top-down templates (CRY-081, CRY-136);
  nothing about the stretch.
- **CRY-1206** (run 1890): the expanding eigenvector is null, half in E8 and half on the links; link part
  (1, rho, rho^2, rho^3); a boost of velocity (rho^2-1)/(rho^2+1); space cosines 0.887, 0.449, 0.103; c_+ != 0 for all
  240; the first turn's link part is the bit on n_4. All reproduced here.
- **CRY-1347** (Lean): y'' + kappa y = 0 beside three facts; above nine rho is any real > 1; no root enters. Not used.
- **CRY-1436** (Lean, E10): every root's lift grows as c_+ rho^t with c_+ != 0 and a bounded remainder. Here the same
  at E12, exactly, by a different argument (below), and for every integer state, not only roots at x = 0.
- **CRY-1508**: c_+ linear in the root, not a function of the counts; 120 distinct |c_+|. Reproduced (120 distinct).
- **CRY-1572** (run 1946): W_12 = turn . hop . loop; "after four ticks every pixel offset is on the time axis"; "then
  all separations grow as rho^t along the one line"; the cloud settles on one line, 120 forward and 120 backward,
  speed 0.148. Reproduced. **CRY-1577**: the remainder is a ball that never grows; c_+ = <chi, k>; five turning planes;
  the third of a turn is an A2 triangle, 3/4 in E8. Reproduced. **CRY-1760**: k_+ reads the thirty bits as a polynomial
  in lambda. Reproduced (to 2e-51). **CRY-1815** (run 2142): the plate has a centre; square spiral.
- The spine section "The stretch above the stack" (HL-88) and "What the stretch is not": the turn is an isometry, a
  boost changes no distance between places; "Not shown: that the stretch is observable from inside ... any expansion of
  space". Its `open` line asks whether the stretch is observable from inside. This run answers that for the plate's tick.

## Tested
One tick (run 2142 arm A): a_1 = L a, p = -<x, n_j> - <a_1, theta>, a <- a_1 + p theta, x_j <- x_j + p, j = 1 + (t mod 4);
the product of t ticks is M_t = P^t W_12^t (re-checked to t = 240 against core's E12 turn). Everything is decomposed on
W_12's eigenvectors:

    s(t) = P^t [ c_+ rho^t v_+  +  c_- rho^(-t) v_-  +  R^t u ],   c_+(s) = <s, v_->/<v_+, v_->,  c_-(s) = <s, v_+>/<v_+, v_->,

u the part in the ten directions on the unit circle (eight Salem conjugates and the plane of the third of a turn).
Q3: the 240 roots at x = 0 (classes recomputed from the thirty bits g_t = <W^t a, theta>), and at twelve other start
pixels: null (n_1, n_3, 2 n_2), time-like ((1,1,0,0), +-(1,1,1,1), (5,5,5,5)), space-like (the x, y, z axes
(1,1,-1,-1), (1,-1,1,-1), (1,-1,-1,1); (1,-1,0,0); (7,7,-7,-7)) for M's form q(x) = sum x_k^2 - (sum x_k)^2.
Q5: two sources (400 random pairs, exact), fifteen named separations, a ball of 625 sources, the centre, frames.

## Predicted
`predictions.md`, written before the scripts: the coordinator's (verbatim) and mine, P1 to P10.

## Runtime
`run.py` 2.4 s, three starts (a syntax error, a division by zero, then whole; the last block was added after seeing
the first output: the plane of the third of a turn exactly; no rule changed). `results.json`, `progress.json`,
`dashboard.html` (reads both), `run.out`.

## Results

### The eigen-decomposition
- [exact] characteristic polynomial (x^2 + x + 1)(x^10 - x^8 - x^5 - x^2 + 1); the second factor is irreducible over Q.
- [digits] rho = 1.2612309611371388519, ln rho = 0.2320882; 1/rho; ten eigenvalues on the unit circle, angles 0.138272,
  0.239926, 1/3, 0.391191, 0.455289 of a turn. v_+ has link part (1, rho, rho^2, rho^3), v_- has (1, 1/rho, 1/rho^2,
  1/rho^3); both are null for E12's form (1e-48); <v_+, v_-> = -12.2005.
- **The growing line** [digits]: null for E12's form; its link part is TIME-LIKE for M's form, q = -25.1722, and its E8
  part has norm +25.1722 (half and half, CRY-1206). Lattice time T = 5.8582, space (-0.6679, -0.3384, 0.0772), cosines
  0.887, 0.450, 0.103; speed |s|/T = 0.12848 (0.2570 of light's 1/2; 0.1484 of a link's sqrt3/2). One line for every
  root and every start pixel; in the frame that turns with the links it is P^t v_+ (four lines, visited in turn).
- [exact] **Who does not grow.** For an integer (or rational) state s: c_+(s) = 0 <=> c_-(s) = 0 <=> (W_12^2 + W_12 + 1) s = 0.
  [By hand: c_+ is a Q(rho)-linear form; if it vanishes on a rational vector so do its Galois conjugates, which are
  the coefficients on all ten Salem eigenvectors.] The integer states that do not grow are therefore one lattice of
  rank 2, the plane of the third of a turn: basis (0,0,1,0,-1,0,0,-1; 0,-1,1,0), (3,3,5,6,4,3,3,1; 1,-1,0,1), Gram
  ((8,4),(4,8)) = 4 x A2, of which the E8 part is ((6,3),(3,6)) (3/4) and the link part ((2,1),(1,2)) (1/4). Its six
  shortest vectors have E8 norm 6 and a space-like pixel part (q = 2). It contains no pure pixel offset and no pure E8
  vector. **No state whose E8 part is a root lies in it, at any pixel** (enumerated; the form is positive definite, the
  next shell has E8 norm 18).
- Over the reals the non-growing states are the hyperplane <s, v_-> = 0 (11 dimensions); bounded both ways in time are
  the 10 dimensions orthogonal to v_+ and v_-, on which the form is positive (eigenvalues 0.64 to 4.61). For any pixel x
  there are real a with a.a = 2 - q(x) on it (the condition is one linear equation, <a, k> = -c_+(0, x), |k|^2 =
  0.0420), but none is a root.
- **Nothing travels at a constant speed without growing** [exact for the structure, computed for sizes]: W_12 has
  twelve distinct eigenvalues, so the non-growing part only turns. The bounded parts of the 240 roots stay within
  1.52 links, |T| <= 2.08, 1.67 in space over 20,000 ticks. The Salem part has no period (not roots of unity): miss
  max|e^(i n theta) - 1| = 1.76, 1.99, 1.92 at n = 30, 60, 120; best return to 10^6 ticks: 0.147 at n = 391,734. Only
  the plane of the third of a turn is periodic: 3 ticks in the fixed frame, 12 with the links' turn.

### Question 3: the pure-tone roots under the full hop
- [exact] Classes from the bits: 2 with only period 2 (+-u2, counts (0, 30)), 6 with only period 3 ((10, 20)), 20 with
  only period 5 (all in the class (18, 12)), 212 mixed. CRY-1556 A2 reproduced.
- [exact] **c_+ != 0 for all 240 roots at x = 0** for this lift ((W_12^2 + W_12 + 1)(a, 0) != 0 for 240 of 240), and for
  all 240 at each of the twelve other start pixels. |c_+| from 0.00265 to 0.2292, 120 distinct values, 120 forward and
  120 backward at x = 0.
- **All 28 pure roots move and end on the one growing line.** [exact] First moved: period 2 at tick 1; period 3 at
  ticks 1, 1, 1, 1, 2, 2; period 5 at ticks 1 to 4 (8, 6, 4, 2 roots). [digits] At tick 200 every one of the 240 exact
  states equals c_+ rho^200 P^200 v_+ to 2.5e-16 of its size; late speed |s|/T = 0.128480 for all 240.
  Paths of the 28 in (T; 2x, 2y, 2z), on the plate and the E8 norm, ticks 0..16, 20, 24, 30, 40, 60: `results.json`,
  `Q3_paths_28`. Example, a period-3 root (bits 1, 0, -1, ...): T = 0, 1, 2, 2, 3, 3, 2, 3, 4, 5, 8, 10, 11 at ticks 0..12,
  E8 norm 2, 2, 4, 4, 8, 8, 4, 8, 12, 18, 48, 76, 92; mean |T| at tick 30: 543 (period 2), 480 (period 3), 426 (period 5),
  534 (mixed).
- **The closed form** [digits, 1e-51; the general formula is CRY-1760's]: W_12 (a, 0) = (W a, g_1 n_4), so

      c_+(a) = kappa * sum_(t >= 1) g_t rho^(-t),      kappa = c_+(0, n_4) = <n_4, u_->_M / <v_+, v_-> = 0.1984772.

  A pure root of period m (m = 2, 3, 5) has bits +1 at one phase i and -1 at another phase j of the m, zero elsewhere,
  and there are m(m - 1) of them (2, 6, 20: the shape of the roots e_i - e_j of A1, A2, A4 [reading]):

      c_+ = kappa (rho^i - rho^j) / (rho^m - 1),     0 <= i != j < m.

  Period 2: +-kappa/(rho + 1) = +-0.08777. Period 3: +-0.05153, +-0.06499, +-0.11651. Period 5: ten values from
  +-0.02366 to +-0.13861.
- **Do they differ from the rest in an exact way?**
  - Speed and direction: no. The same line, the same speed, half forward and half backward in each class.
  - Size of c_+: not extremal. Period 2 is at rank 136, 137 of 240; period 3 at ranks 80 to 175; period 5 at 40 to 197.
    The smallest |c_+| (0.00265) is in the class (14, 16), the largest (0.2292) in (24, 6).
  - How long the E8 part stays a root (last tick, x = 0): period 2: tick 2 (both); period 3: 1, 1, 6, 6, 7, 7 (mean 4.7);
    period 5: mean 5.9; mixed: mean 5.9, the longest 20. Not longer.
  - [exact] **The one exact difference: the part in the plane of the third of a turn.** Its squared length is 3/2 for
    the 6 period-3 roots, 1/2 for 162 mixed roots, 0 for 50 mixed roots and for all 22 roots of period 2 and 5; it
    equals 3/400 of the period-3 power of the thirty bits for every root, and is zero exactly when the bits have no
    period-3 part. So the period-3 wave of a root is the part of it that never grows.
  - [exact] **Twelve ordered pairs never part** (not predicted). Two sources whose separation lies in that plane keep
    it for ever: the separation turns with period 3 (12 on the turning links) and has no growing part. All twelve
    are pairs of period-3 roots a, b with <a, b> = -1 (every such pair of the six), B at one fixed space-like pixel
    offset from A (q = 2; the six offsets are +-(0,1,-1,0), +-(1,0,-1,1), +-(1,-1,0,1)); e.g.
    a = (-1,-1,-1,-2,-2,-1,-1,-1) at x, b = (-1,-1,-2,-2,-1,-1,-1,0) at x + (0,1,-1,0): the link separation runs
    (0,1,-1,0), (1,1,-1,0), (1,-1,-1,0), (1,-1,0,0), ... and is back after 12 ticks. Both still ride the growing line,
    with the same amplitude. No other pair of root states has this (shells up to E8 norm 8 enumerated).
- Other start pixels [digits]: c_+(a, x0) = c_+(a) + c_+(0, x0). The pixel's own term (next section) is 0.157 to 0.198
  for one null link, +-0.718 for +-(1,1,1,1), -0.055, -0.028, -0.006 for the x, y, z axes. So at (1,1,1,1), (5,5,5,5),
  2 n_2 and (1,1,0,0) all 240 go forward; at -(1,1,1,1) and (7,7,-7,-7) all 240 go backward; at n_1: 224 forward. The
  split 120 / 120 (CRY-1577's Weyl chamber) belongs to x = 0. The smallest |c_+| over the 240: 0.0003 to 0.0013 at the
  space-like and null single-link starts (always a mixed root); never zero [exact]. Away from x = 0 the E8 parts stop
  being roots at once or within three ticks (a.a = 2 + q(x0) - q(x)).

### Question 5: what the stretch is
**(a) Separations.** [exact, 400 random pairs of sources, ticks 1 to 120] d(t) = M_t d(0), d = (a_B - a_A, x_B - x_A): the
separation obeys the same linear map, whatever A is. [exact] <d(t), d(t)> for E12's form is constant: **the E12
interval between two sources never changes.** What grows are the coordinates:

    d(t) = c_+(d(0)) rho^t P^t v_+  +  c_-(d(0)) rho^(-t) P^t v_-  +  bounded,
    c_+(d) = <a_B - a_A, k> + <x_B - x_A, u_->_M / <v_+, v_->,     u_- = (1, 1/rho, 1/rho^2, 1/rho^3),
    c_+(0, k) = 0.15737 k_1 + 0.17434 k_2 + 0.18780 k_3 + 0.19848 k_4 = 0.17950 T - 0.02728 x - 0.01382 y - 0.00315 z   [digits]

(T = sum k, (x, y, z) the space part). So every separation ends on the ONE line, growing by rho a tick (1.2612309611 on
all fifteen named separations, ticks 160 to 240), with a size set by ONE linear functional of the initial separation,
not by its length:
- one link: 0.157 to 0.198; lattice time (1,1,1,1): 0.718; the space axes: -0.055 (x), -0.028 (y), -0.006 (z);
  layout (i)'s dropped coordinates (1,0,1,0), (0,1,0,1): 0.345, 0.373; its kept ones (1,0,-1,0), (0,1,0,-1): -0.030, -0.024.
  Recession is proportional to the separation in lattice time, and 7 to 57 times weaker per unit of space, by axis.
- Different roots at one pixel: c_+ = c_+(b) - c_+(a) (five pairs, 1e-40).
- **What does not recede.** Real pixel separations M-orthogonal to u_-: a hyperplane of three dimensions, space-like
  (form eigenvalues 0.971, 1, 1). [exact] No integer pixel offset is on it (the map has rank 4 on offsets), but some
  come close: (-3,-4,2,4) has c_+ = 3.7e-5. With different roots: only the twelve pairs above.
- After four ticks every same-root pixel separation k is on the time axis, at (sum k)(1,1,1,1): the space part is
  exactly zero for all 625 offsets of the ball (CRY-1572's P_4, reproduced); the E8 part carries the rest.
- As the line is time-like for M, q(x_B - x_A) -> -25.17 c_+^2 rho^(2t): the two sources end time-like separated on
  the pixels (one in the other's future at speed 0.257 of light), while the E8 parts grow by the same amount with
  the other sign.

**(b) Is there a centre visible from inside?** [exact]
- From differences alone: no. Moving every source by the same pixel offset changes no difference at any tick (50
  sets of six sources, random offsets). Each source is the fixed point of its own picture of the others; the map for
  differences is M_t for every A, and the growing line P^t v_+ is the same everywhere and is visible.
- From a source's own root: yes. a(t) = W a(t-1) + m_t theta with m_t = sum_(k != j) x_k(t-1), so the E8 parts of
  ticks 0 to 4 give x(0) itself (40 of 40 random starts read back); already a.a = <s, s> - q(x) says how far the
  pixel is from the null cone of x = 0. The root on the pixel knows where x = 0 is; positions relative to others do not.

**(c) A ball of sources around A** (625 sources, one root, offsets in {-2..2}^4; rms axes) [computed from exact paths]:

    tick     0                1                2             3            4           8               16               30              60
    space    1.41 1.41 1.41   1.87 1.41 1.41   2.24 1.41 0   2.12 0 0     0 0 0       3.71 0.85 0     17.3 0.84 0.49   406 1.14 0.06   428,025 0.58 0.52
    plate(i) 2.0 2.0          2.45 2.0         3.16 1.41     2.45 0       0 0         5.02 0.89       21.3 0.89        514 1.55        540,693 0.80

A needle: one growing axis, on the growing line's space direction (cosine 0.969, 0.999, 1.000 at ticks 8, 16, 30), and
two bounded axes of about one link. Not isotropic. The first four ticks flatten the ball one direction a tick onto
the time axis. With random roots on the sources the same (space axes 415, 1.18, 0.48 at tick 30). With the growing
part taken out: axes 1.68, 1.22, 0.33 at tick 30, never growing (CRY-1577's ball). On the plate in layout (i) the
long axis turns a quarter turn a tick (CRY-1815's square spiral); in the frame turned back it is one fixed line.

**(d) A Hubble-type statement.** Along the line, with D(t) = c_+ rho^t the separation's coordinate on v_+:

    D(t+1) - D(t) = (rho - 1) D(t),    rho - 1 = 0.2612310 a tick,   ln rho = 0.2320882 a tick,   doubling in 2.9866 ticks;
    four ticks: rho^4 = 2.530338;   a day: rho^30 = 1056.425 (ln = 6.9626);   60 ticks: 1.116e6;   120 ticks: 1.2455e12.

This is exact but by construction (c_+ is the left eigenvector); what it says: velocity is proportional to the PRESENT
separation along the one line. Across it: no trend; the transverse part stays within 0.03 to 2.2 links and its change
a tick within 0.01 to 2.8 links at ticks 4 to 120 (six separations). In the turning frame the same holds per four
ticks (ratio 1.530338 = rho^4 - 1). A day is not a frame's return: P^30 = P^2 swaps links 1, 3 and 2, 4; 60 ticks is.

**(e) Frames.** P does not commute with W_12. In the frame turned back by P^t (CRY-1572's fixed frame) the motion is
W_12^t: steady growth on one fixed line, steady shrinking on another, and five turns by fixed angles; the turning
part is quasi-periodic (four irrational angles) with the third of a turn as its only period. Per four ticks the
angles are 0.0403, 0.1788, 1/3, 0.4352, 0.4469; per day 0, 0.1482, 0.1978, 0.2643, 0.3413 (the third of a turn closes).
No period 30, 60 or 120.

## The coordinator's predictions
1. "The 26 pure roots do move under the full hop, on the same growing line as everything else." **Held** (exact:
   c_+ != 0; all have moved by tick 4; on the line to 2.5e-16 at tick 200).
2. "Seen from one source, another recedes in proportion to its separation, at ln 1.2612 = 0.232 a tick." **Held in
   part.** The rate held (1.2612309611). "In proportion to its separation" holds only for the present separation
   along the one line; it **failed** as proportional to distance: the size is one linear functional of the initial
   separation (lattice time mostly), a space-like hyperplane of separations does not recede, and twelve pairs never part.
3. "The centre is not visible from inside." **Held** for positions relative to other sources; **failed** for a source
   that reads its own root (its pixel is read back from five ticks of its E8 part).

## Failed predictions (mine)
- P5's guess (period 2 large |c_+|, period 5 small): failed. Period 2 is in the middle; period 5 spans ranks 40 to 197.
- Not predicted: the twelve pairs that never part; that the part in the plane of the third of a turn is exactly the
  period-3 part of the bits (3/2 for the six, 0 for periods 2 and 5); that the forward and backward split depends on
  the start pixel; the ball flat on the time axis at tick 4 (on file in CRY-1572; I should have said it).
- Held: P1, P2 (no root state in the plane), P3, P4, P5's closed forms, P6, P7, P8, P9, P10.

## Slips
- A keyword with '+' and '-' in its name (syntax error); a division by zero at tick 4, which was the real zero above.
- The bounded part iterated 20,000 ticks in floats leaked onto v_+ and overflowed; now re-projected every tick.
- The 'Hubble ratio' along the line is exact by construction; the first output could be read as a test. It is not.

## Limits
- The Galois step (c_+ = 0 only in the plane) is by hand, on an exact factorisation; the eigenvectors are 50 digits,
  not exact elements of Q(rho). Shapes and the bounded part are floats.
- The plane's enumeration covers coefficients up to 12 (complete for E8 norm below 648); pairs were searched among
  separations of E8 norm up to 8, which is every difference of two roots.
- Space is read by the four space parts s_i and the plate by run 2139's layout (i) (a put-in of that run).
- The whole run is W_12 on single sources; nothing acts between sources. Whether this tick is the walk's step is not
  decided (the spine's limit stands). No comparison with any measured expansion.

## What is new relative to which record
- Relative to CRY-1206, CRY-1436, CRY-1508 (c_+ != 0 for the 240): the exact characterisation of ALL integer states
  without growth (one rank-2 lattice, 4 x A2, 3/4 in E8), that it holds no root state at any pixel, and the pairs.
- Relative to CRY-1556 and CRY-1760: the pure tones' c_+ = kappa (rho^i - rho^j)/(rho^m - 1); the period-3 part of the
  bits is exactly the non-growing part (ratio 3/400).
- Relative to CRY-1572, CRY-1577 ("all separations grow along the one line"; a ball that never grows): the functional
  that sets a separation's size, in (T; x, y, z); the space-like hyperplane that does not recede; the constant E12
  interval; the forward and backward split by start pixel; the ball's axes tick by tick.
- Relative to CRY-1815 ("the plate has a centre"): the centre is invisible in differences and readable from a
  source's own root, with the reading formula.
- Relative to the spine section "The stretch above the stack" (open: "whether the stretch is observable from
  inside"): it is observable as one growing line, the same from every source; it is not isotropic, and it is not
  proportional to distance.
- Reproduced, not new: rho, the null line and its link part, the half and half, cosines, speed 0.148, 120 and 120 at
  x = 0, the time axis after four ticks, the five angles, CRY-1556's 2, 6, 20.
