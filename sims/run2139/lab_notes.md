# run2139: the plate, phase 1: a Z^2 plate of E8 pixels with a four-link coupling from the records (7 Dec)

Plan: `notes/PLATE-PLAN.md`, phase 1. Words: pixel (one E8 on the plate), the plate, the hop, chronon (a root with its
opposite; here one root index), M (the lattice of the four null links of E12, Gram 1 - J, signature (3,1)).

## Searched first
The coordinator searched before the brief (`registry.py find` / `seen.py` for plate, hologram, parallax, pixel, Mercator,
screen): nothing under plate or hologram; nearest CRY-1572, 1656, 1657, 1057, 1805, 1807, 1579. Looked up in this run:
- **CRY-1811 (run 2138, 7 Dec): an earlier first probe of the plate is already on file.** Four chronons a pixel, the tick
  at every pixel, X2 / X2 with exchange / the event of two on amplitudes; it found X2 not reversible (26,880 meeting pairs
  to 480 outcomes) and that no record coupling is count-keeping, reversible and root-aware at once; it names "a coupling
  tying each plate link to something in E8" as what is needed. The hop (H) below is such a coupling. Run 2138 did not run
  the hop, one root a pixel, a synchronous partition, or damage spreading.
- CRY-1057 (Lean, `Physics/SpaceTime/FourTicksOnTheRoots`): T_j a = W a + g(a) n_j, g(a) = <W a, theta>, counts 1, 56, 126, 56, 1.
- CRY-1657 (Lean, `Physics/SpaceTime/TheHop`): node 9's reflection on (a, x): (a + p theta, x - p delta), p = <x, delta> - <a, theta>.
- CRY-1572 (run 1946, `play_c_map.py`, arm (S) "dots only"): loop, hop g_(t+1) along link 1, then the links turn
  (content of link 1 to 4, 4 to 3, 3 to 2, 2 to 1); its M1: per 60 ticks the link content is (A, B, A, B), uniform motion
  along one space axis; 114 of 240 drifts space-like. So the 60-tick law on M is run 1946's, re-derived here.
- CRY-1635 (Lean): u_2 = (1, 2, 2, 3, 2, 2, 1, 1) is a root, W u_2 = -u_2, W^15 is the reflection in it.
- CRY-531 / CRY-532: the four null links, Gram 1 - J; space parts s_i = (1/2)(+-1, +-1, +-1), even number of minus signs.
- `registry.py find` "u_2 W reverses minus alternating sum bits even odd ticks", "u_2 opposite tick"; `seen.py` "even and
  odd ticks alternating sum u_2": no record of the alternating sum of the bits as a product with u_2.

## Tested
(H) the hop on M = Z^4 (link coordinates) and on a torus plate L x L, L = 8, 16, 32, 64, three layouts pi: Z^4 -> Z^2
(the layout is a PUT-IN of this run): (i) n1 -> +1, n2 -> +2, n3 -> -1, n4 -> -2; (ii) n1 -> +1, n2 -> -1, n3 -> +2, n4 -> -2;
(iii) n1 -> +1, n2 -> +2, n3 -> -2, n4 -> -1. Convention TAKEN from run 1946 (S) and CRY-1057, and checked (below):

    one tick t -> t+1:  a chronon with root a at x  goes to  root W a  at  x + g(a) n_j,
    g(a) = <W a, theta>,   j = 1 + (t mod 4)   (links 1, 2, 3, 4 in turn; the frame that turns with the links),
    psi_(t+1)(x + g(a) pi(n_j))_(W a) = psi_t(x)_a.

Standard order (4,2,3,5,1,6,7,8,0) of src/python/physics/; bits g_s = <W^s a, theta> (core's indexing), so the hop of tick t is g_(t+1).
This is run 1946's arm (S): the pixel does not act back on the tower (node 9's full reflection has p = <x, delta> - <a, theta>;
the term <x, delta> is dropped, which is CRY-1657's case <x, delta> = 0 applied at every pixel). That is a choice inherited
from run 1946, not derived.
(X2) one root a pixel; partition (a choice of this run), k = t mod 4: k = 0: x meets x + e_1 for x_1 even; k = 1: x meets
x + e_2 for x_2 even; k = 2: x meets x + e_1 for x_1 odd; k = 3: x meets x + e_2 for x_2 odd (L even; every pixel in exactly
one pair a tick, each of its four links used once in four ticks). A pair meets iff <a, b> = +-1; then a -> a - <a,b> b,
b -> b - <a,b> a, both from the old values.

## Predicted (written BEFORE run.py was written or run)

### The coordinator's predictions (verbatim)
- (H) "over 60 ticks D = f_even (n_1+n_3) + f_odd (n_2+n_4) where f_even, f_odd are the sums of the bits g_t over even and
  odd t in a day; so in layout (i) every root is back at its pixel after 60 ticks (plate exactly periodic, nothing travels),
  and in layouts (ii),(iii) the drift is (f_even - f_odd) times one diagonal."
- (X2) "not reversible (many-to-one); no freeze for L >= 8; damage spreads within a cone of at most 1 pixel a tick and
  fills it."

### Mine (by hand, before running)
H:
1. Convention (to be checked against run 1946's code): hop at tick t (t = 0, 1, ..) is g_(t+1) = <W^(t+1) a, theta> steps
   along link 1 + (t mod 4) in the frame that turns with the links. Then with core's bits g_s (s = 0..29) the 60-tick
   displacement is D_60 = A (n_1 + n_3) + B (n_2 + n_4), A = sum of g_s over ODD s, B = over EVEN s (the coordinator's formula
   with even and odd swapped by the shift of one tick; A + B = f, the day sum).
2. Counts: total and per W-ring kept (a chronon only moves along its ring). Reversible, inverse
   psi_t(x)_a = psi_(t+1)(x + g n_j)_(Wa). The hop event alone, (x, a) -> (x - <a,theta> n_j, s_theta a), is its own inverse.
3. The plan's nearest-neighbour form holds for 238 of the 240 roots at each tick: T carries the 126 roots with g = 0,
   M_(+e), M_(-e) the 56 + 56 with g = -+1, only along the tick's own link; the two roots with W a = +-theta (g = +-2)
   jump two pixels and need a term M_(2e). Over a day the roots that ever do this are the rings of theta and -theta.
4. Layout (i): plate state of the point source has exact period 60 (not 30, not less). Layouts (ii), (iii): drift
   (A - B)(1, +-1) per 60 ticks; on the torus the period is 60 L / gcd(L, all drifts).
5. W shifts the bits by one, so A - B changes sign from a to W a: |A - B| is one number per ring (at most 8 values), the
   distribution of A - B is symmetric. Guess: fewer than 60 of 240 have A - B = 0.
6. Guess: largest excursion on the plate in layout (i) at most 6 pixels (L1). Second moment: bounded and 60-periodic in
   (i); in (ii), (iii) it grows as t^2 along one diagonal only (rank one).
X2 (one root a pixel, partition below):
7. The pair map: a meeting pair (product -1) goes to (a+b, a+b), (product +1) to (a-b, b-a): equal or opposite, which
   do not meet. So 26,880 meeting ordered pairs go to 480 images (as run 2138 found for its four-chronon plate), the
   30,720 others are fixed; on all 57,600 the map has 30,720 distinct images; applied twice it equals itself once
   (idempotent, not an involution): "done twice gives back what went in" FAILS for X2.
8. Freeze: I lean with the coordinator (no freeze for L >= 8 in 400 ticks), not sure; fraction of pairs that meet below
   the random 112/240 = 0.467 (guess 0.3 to 0.45), i.e. 0.15 to 0.23 meetings a pixel a tick.
9. Damage: with this partition each axis is used on two ticks of four, so the front is a square, half a pixel a tick
   along each axis (1 a tick in L1 along a diagonal); a one-pixel difference cannot heal in its first meeting; filled
   densely (more than half of the square differs).
10. The tick W drops out exactly (W is an isometry and commutes with the pair map).

## Runtime
`run.py`, 25 s in all (one round; a second identical round after fixing a wrong label, see Slips). Dashboard:
`dashboard.html` (rewritten at each stage, refreshes itself while running), `progress.json`, `run.out`.

## Results
Kinds: [exact] = exact integers, every case enumerated; [computed] = a simulation with seeds; [by hand]; [reading].

### H: the hop
**Conventions [exact].** (1) The step above reproduces run 1946's arm (S) on 240 roots x 120 ticks (its fixed-frame link
content at tick t is ours with the slots turned t times). (2) CRY-1057 on core's E12: s_(beta_j) c_8 (a, 0) = (W a, g(a) n_j),
beta_j = -n_j - theta, all 240 roots x 4 links. (3) CRY-1657's formula on 2000 random integer vectors of E12; node 9's
reflection twice is the identity. The plate's hop event (x, a) -> (x - <a,theta> n_j, s_theta a) twice is the identity
(s_theta^2 = 1 and <s_theta a, theta> = -<a, theta>, 240 roots).

**(a) Counts [exact].** Total count and the count on each of W's 23 rings (lengths 30, 15, 10, 15, 6, 30, 15, 15, 3, 10,
5, 5, 10, 15, 5, 2, 15, 10, 5, 3, 6, 5, 5) are kept at every one of 240 ticks, counts stay >= 0; every L, every layout,
point source and a random start (counts 0..3 at every pixel and root).

**(b) Reversible [exact].** Inverse of tick t: psi_t(x)_a = psi_(t+1)(x + g(a) pi(n_j))_(W a). Undoing single ticks
(t = 0, 1, 2, 3, 7, 29, 59, 119, 239) and running all the way back from t = 1, 7, 60, 240 return the start exactly; all
L, layouts, both starts. "An event done twice gives back what went in" holds for the hop event (above).

**(c) The plan's form [exact]: holds with one more pair of terms, and only one axis couples at a tick.**

    psi_(t+1)(x) = T psi_t(x) + M_(+1) psi_t(x - d_j) + M_(-1) psi_t(x + d_j) + M_(+2) psi_t(x - 2 d_j) + M_(-2) psi_t(x + 2 d_j),
    d_j = pi(n_j), j = 1 + (t mod 4);   (T)_(W a, a) = 1 if g(a) = 0;   (M_s)_(W a, a) = 1 if g(a) = s;   else 0.

T + M_(+1) + M_(-1) + M_(+2) + M_(-2) = the permutation matrix of W: 126 + 56 + 56 + 1 + 1 ones. The five 240 x 240
matrices are the SAME at every tick; only the direction d_j turns (so in the plan's notation M_e depends on the tick
phase: M_(e) = M_(-1) for e = +d_j, M_(+1) for e = -d_j, zero for the other axis). Checked against the step on L = 8, 16
(8 ticks, both starts). Nearest neighbours only: NO. The roots with g = +-2 jump two pixels: at a given tick exactly two
of them, a with W a = theta (a = (-2,-3,-4,-5,-4,-3,-2,-1), index 5) and its opposite (W a = -theta, index 234). Over a
day the 60 roots on the rings of theta and -theta (rings 0 and 5 of `tick.rings()`, length 30 each) each do it once; some
root does it on every tick of the day. The matrices are in `hop_paths.npz`.

**(d) Point source of all 240 roots [exact].**
- On M: D(a, 60) = A (n_1 + n_3) + B (n_2 + n_4) for all 240 roots, A = sum of g_s over odd s, B = over even s (core's
  g_s), A + B = f(a) the day sum; D(a, t + 60) - D(a, t) is the same for every t = 0..180; D_120 = 2 D_60, D_240 = 4 D_60.
  Time T = sum of link coordinates = 2f; space part = (A - B)(0, 1, 0) with s_1..s_4 = (1/2)(+++), (+--), (-+-), (--+);
  <D_60, D_60> = (A - B)^2 - 3 (A + B)^2.
- **A - B = -15 <a, u_2>**, u_2 = (1, 2, 2, 3, 2, 2, 1, 1) (CRY-1635's root with W u_2 = -u_2), because
  sum_(s<30) (-1)^s W^(-s) theta = 15 u_2 (exact; <u_2, theta> = 1). So A - B takes the values -30, -15, 0, 15, 30 on
  1, 56, 126, 56, 1 roots: **nonzero for 114, zero for 126**. W changes its sign (A - B at W a is minus that at a); it is
  0 on 14 rings, 15 on 8 rings and 30 on the ring of two (u_2 itself). (A, B) pairs: (0,0) 26 roots; (k,k), k = +-1, +-2,
  +-3: 60, 30, 10 roots (pure time, T = 4k); the 114 others have A - B = +-15 or +-30. Kinds of D_60: zero 26, time-like
  100, space-like 114, null none (run 1946 had the 114). [By hand, after the fact: only W's eigenvalue -1 survives the
  alternating sum, and that eigenspace is the line of u_2.]
- Layout (i): every root is back at its pixel after 60 ticks, not after 30; the plate state has period exactly 60 for
  L = 8, 16, 32, 64 (trajectories, and the field for the point source AND a random start: 60 is the period of the whole
  step, any state). Largest excursion 5 pixels (L1), 3 (L-inf). Second moment sum_a p p^T (over the 240): 0 at t = 0, 60,
  120, ..; (xx, xy, yy) = (240, 0, 240) at t = 15 and 45, (480, -60, 480) at t = 30; largest trace 960 (mean square
  distance 4 pixels^2). Nothing travels.
- Layouts (ii), (iii): the drift per 60 ticks is (A - B)(1, 1) in (ii) and (A - B)(1, -1) in (iii): 0 for 126 roots,
  +-15 pixels along the diagonal for 112, +-30 for 2; twice that per 120. Period on the torus 60 L (480, 960, 1920, 3840).
  Second moment at t = 60 k: 27000 k^2 (1, +-1; +-1, 1): rank one, growing as t^2 (ballistic along one diagonal); the mean
  stays 0. Largest excursion 240 pixels (L1) by t = 240.
- On M, 4 x the space second moment at t = 60 k: yy = 108000 k^2, all else 0; sum of T^2 = 7200 k^2.
- Speed of a drifting chronon on M: |A - B| / (sqrt 3 |A + B|) relative to w: every drifting one has |A + B| <= 5 and
  |A - B| >= 15, so all 114 are faster than 1 (space-like), as in run 1946.

**(e) Saved:** `hop_paths.npz` (below).

### X2: the reflection meeting on fixed links
- **Not reversible [exact].** On the 240 x 240 ordered pairs: 26,880 meet, 30,720 do not (fixed). A meeting pair goes
  to (a + b, a + b) (product -1) or (a - b, b - a) (product +1): after a meeting the product is +2 (13,440) or -2 (13,440),
  so the 26,880 go to 480 images, 56 to 1, and each image is itself a fixed pair (57 pre-images). All pairs: 30,720
  distinct images of 57,600: not injective. Applied twice it equals itself applied once (idempotent); it is not the
  identity. "Done twice gives back what went in" FAILS for X2.
- **The tick drops out [exact]**: W keeps all products and commutes with the pair map (57,600 pairs); L = 8, 120 ticks:
  the run with W at every pixel is W^t of the run without.
- **No freeze [computed]**: L = 8, 16, 32, 64, 3 seeds, 400 ticks: 0.248 to 0.262 meetings a pixel a tick in ticks 300..400
  (0.25 = half of the pairs meet; the random start has 0.233 = 112/480); none froze, also none on to 20,000 ticks (L = 8,
  16), 4000 (L = 32), 1500 (L = 64). Roots in use at tick 400: L = 8: 36 to 41 (22 to 28 lines); L = 16: 124 to 132 (78 to
  84 lines); L = 32: 223 to 228; L = 64: all 240.
- **Damage [computed]**: one pixel changed in a running state (after 40 ticks), L = 32, 64, 3 seeds: never healed. Front:
  0.45 to 0.50 pixel a tick along each axis (L-inf; the partition allows 1/2), 0.68 to 0.82 a tick in L1; the differing
  pixels are 58 to 78 % of the square reached just before the front wraps, rising with time; once the front has wrapped
  99.3 to 99.8 % of the plate differs (ticks 100 to 400): the two runs are unrelated.
- **Why CRY-1579's X1 does not fit one root a pixel [by hand, not run]**: X1 keeps both parents and adds a child with
  root a - <a,b> b: three chronons where there were two. With one root a pixel there is no place for the third; putting
  it on a pixel overwrites a parent (which is then X2 or X1m, not X1). With counts psi(x)_a at a pixel it can be written,
  but the count then grows (x 3/2 a tick in run 2133), so counts are not kept and the step has no inverse.

## Failed predictions (plainly)
- Coordinator, H: **held**, with one relabelling: with core's bit index the links (n_1 + n_3) take the ODD-s sum and
  (n_2 + n_4) the EVEN-s sum (the hop of tick t is g_(t+1)); layout (i) exactly periodic (60), nothing travels; layouts
  (ii), (iii) drift (A - B) times one diagonal.
- Coordinator, X2: not reversible: **held**; no freeze for L >= 8: **held**; damage within a cone of at most 1 pixel a
  tick: **held** (1/2 along each axis); "fills it": **held in part** (58 to 78 % of the square before wrapping, 99.3 to 99.8 % of the plate later).
- Mine 1, 2, 3, 4, 7, 9, 10: held. Mine 6: held (5 pixels; rank one, t^2).
- **Mine 5 failed twice**: "fewer than 60 of 240 have A - B = 0": it is 126; and "at most 8 values, one per ring": I
  assumed 8 rings of 30; W has 23 rings (the sign flip under W and one |A - B| per ring did hold).
- **Mine 8 failed in the number**: I guessed 0.15 to 0.23 meetings a pixel a tick (below random); it is 0.25, ABOVE the
  random 0.233. No freeze held.
- Not predicted: A - B = -15 <a, u_2>; that 60 is the period of the whole step in layout (i), for any state.

## Slips
- First round: the result key said the space drift is along x; with the s_i in the order used it is along y. Label
  fixed, script rerun whole. No number changed.
- A leftover no-op assert and a garbled string in the first round, removed.

## Limits
- H is run 1946's arm (S): the term <x, delta> of node 9's reflection is dropped, so pixels never act on each other:
  the plate under H is 240 free streams (a permutation of (pixel, root) states). It runs, keeps counts and is reversible,
  but there is no meeting in it. H and X2 were not combined.
- The layout pi and (for X2) the partition are put-ins of this run. Standard order of the nine reflections only.
- X2: 3 seeds, 400 ticks (longer only for the freeze check); the front is measured only until it wraps.
- A reading, not a result: layout (i) is the one in which opposite plate directions are links 1, 3 and 2, 4, the pairs
  that share a parity of tick; then space drift on M (114 chronons faster than 1) is invisible on the plate.

## What is new relative to which record
- Relative to CRY-1811 (run 2138): a plate coupling that IS count-keeping, reversible and root-aware (the hop), with its
  explicit T, M_(+-1), M_(+-2); X2 with one root a pixel and a synchronous partition: idempotent pair map, no freeze,
  damage front 1/2 pixel a tick an axis.
- Relative to CRY-1572 (run 1946, (S)): the same 60-tick law (A, B, A, B) re-derived; new: **A - B = -15 <a, u_2>**
  (values 0, +-15, +-30 on 126, 112, 2 roots), the three plate layouts, period 60 in layout (i), the saved paths.
- Relative to CRY-1057 / CRY-1657 (Lean): nothing new in the formulas; they are checked on core's E12 and used as the step.
- Relative to CRY-1805 (run 2133): X2 on fixed links instead of a random matching; there it gave a strip without
  locality, here a finite front speed.
- Relative to CRY-1635: u_2 appears as the vector that decides which chronons drift in space.

## Files
- `run.py`, `run.out`, `results.json`, `progress.json`, `dashboard.html`.
- `hop_paths.npz` (t = 0..240, root index i = position in `roots`, which is src/python/physics/e8.py's ROOTS order):
  `roots` (240, 8) simple-root coordinates; `D` (240, 241, 4) displacement on n_1..n_4; `root_index` (240, 241) index of
  W^t a; `bit` (240, 241) g_t = <W^t a, theta>; `hop` (240, 241) the hop of tick t -> t+1 (= g_(t+1)); `link_of_tick`
  (241,) 0-based link of that hop; `space_parts_times_2` (4, 3): 2 s_i, so (x, y, z) = D @ space_parts_times_2 / 2 and
  T = D.sum(-1), <D, D> = |x|^2 - (3/4) T^2; `layouts` (3, 4, 2) pi for (i), (ii), (iii): plate p = D @ layouts[k];
  `wperm`, `g_hop`, `ring_of`, `A_odd`, `B_even` (240,); `T_matrix`, `M_plus1`, `M_minus1`, `M_plus2`, `M_minus2` (240, 240).
