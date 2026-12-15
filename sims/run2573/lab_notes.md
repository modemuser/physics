# Run 2573: the walk's spin, a root's map to the walk, and where the families' spin one half sits

Code: `src/python/physics/modem/walk_spin.py`; tests: `src/python/physics/tests/modem/test_walk_spin.py`.
Exploring: guides are marked as guides.

## The question

Run 2571 (CRY-NEW-385): no su(2) inside E8 gives the families' 200 roots spin one half (the half-whole sets of any
su(2) have 0, 112 or 128 roots); E9's node theta gives j = 1/2 on the 112 roots with b_8 = +-1; through the modem a
root's screen loop closes over a year with internal angular momentum sigma(a) = sum_c kappa_c |a_c|^2/|a|^2. Owed
there: a map from roots to the walk's sixteen components, to compare sigma with the walk's spin. So: (1) bring the
sixteen-component pair step of run 2186 (CRY-1975, g = 2) into the package; (2) build the map from a root (its bits on
the screen's links) to the walk's components and compare sigma with the walk's S; (3) test where the families' spin
one half comes from: a root with E9's theta, or E12's complement so(3) acting on the screen.

## Searched first

`registry.py find`: "walk spin" (0), "Gordon" (21), "spin one half" (7), "spin half families" (0), "complement so(3)"
(0), "screen rotation" (0), "theta doublet", "112 roots". What bears on this run:
- CRY-1975 (run 2186): the pair step's link current has Gordon's spin curl, sum x x j = 2S/tan m, g = 2 to 1e-6.
  Its code is in sims/run2186 (lib2186.py, kmoment.py) on top of run 1803's lib03 and run 1659's lib1659 (the spin
  generators JL, T1 read from a pickle); not in the package.
- The package's walk: `quantum/walk.py` (quaternion turns L_a, R_a, S8, Rev, T1, the tick V*) and
  `quantum/spin.py::_spin_generators_16` (run 2265). Both are application side: the modem may not import them
  (physics.sides), so the step is rebuilt here from the quaternion turns.
- CRY-088 (Lean): K and three Gamma_a generate Cl(1,3) on the walk's spin-1/2 octet. CRY-611: the combined tick has
  spin one half. CRY-1979: the pair step has a square prism's symmetry, not the cube's.
- CRY-1715 (Lean), CRY-1625: with the tick's-frame labels the 112 roots with odd day sum are Q, L, X and their
  conjugates (weak isospin one half). CRY-1034 (Lean): the 112 roots with <r, a_2> odd were the old weak doublets.
- CRY-1005, CRY-1041: the tick lifted to the 248 has order 60, w^30 = (-1)^f, fixed algebra E7 + A1.
- CRY-1138: the 112 odd roots and the 128 of the conjugator's defect are two characters of E8/2E8.
- run 2435 (`modem/links.py`): 212 roots move along time only, the 28 roots of the tick's clocks not at all.
- `seen.py` with "walk spin", "Gordon", "theta doublet", "copy = link": an old headline line (old map) has
  exp(pi L_a) = exp(pi R_a) = -1 on the walk's wires equal to exp(pi X) for a Higgs direction under copy = link;
  CRY-279: an order-2 torus element puts -1 on the 128 matter roots of the old labels. Nothing maps a root's bits to
  the walk's components.

## Predictions (written before computing)

P1. Port. The pair step rebuilt from the quaternion turns (W = M(m) Rev diag(F_z F_y F_x, F_x F_y F_z) S8 on each
    hand, M(m) = cos m - i sin m X16, X16 = [[0, T1^T], [T1, 0]]) gives, for a positive-energy spin-1/2 state at
    rest, sum_x x x j = 2S/tan m at m = 0.3 and 0.8 to 1e-5 (g = 2), and the sub-step link fluxes keep continuity
    exactly on a small box.
P2. Rest sector. At k = 0 the walk's spin generators, restricted to the rest sector (u, -u) of one hand, are left
    quaternion multiplication, J_a = +-(i/2) L_a on u; Casimir 3/4 on all four dimensions.
P3. Map and sigma. Identify the walk's four forward components with the screen's four links (the bit of tick t on
    link l(t)). The screen's rotation generators on the link space, C_a[i][j] = (s_i x s_j)_a / 4, split in
    so(4) = su(2)_L + su(2)_R into a left and a right half of equal size; so sigma = sigma_L + sigma_R, and the walk's
    spin of one hand is one half. Guess: sigma_L(a) = sigma_R(a) = sigma(a)/2 for every root.
P4. E9's theta. theta is itself a family root (Qbar, checked before the predictions). The 112 theta-doublet roots
    are not the families (run 2571's theorem: any half-whole set misses the 200 by at least 88). Guess: the doublet
    partner b - theta of a family root is not always a family root; the 112 hold force roots.
P5. No involution. No involution of E8 on the 248 has the families' 200 root vectors as its -1 space: the -1 spaces
    of E8's involutions have dimension 112 or 128.
P6. E12's so(3). The rotations of the three space axes of E12's (3, 1), acting on a root's screen loop, give every
    root's loop spin 1 (or 0 if it has no spatial part): no root, family or force, carries j = 1/2 under it. An exact
    miss.
P7. The chronon's half. A root's year of bits on the four links, u(a) = sum_t g_t e_l(t), is non-zero exactly on the
    212 that move (families and X) and zero on the 28 that do not (W, gluons, ring); a non-zero u is a quaternion,
    and under the left su(2) (the walk's spin) it spans spin one half, while under the screen's so(3) it is spin 0
    (pure time). So the families' spin one half sits in the chronon (one half of the link's pair), with the 12 X as
    the miss.

## What is new

1. The pair step and its link current in the package (modem side, from the quaternion turns), with Gordon's g = 2.
2. The walk's spin on the rest sector is the left (right) quaternion turn of one chronon.
3. The map root -> walk: a root's link counts x_t and steps p_t as the chronon x + i p; the screen spin sigma of run
   2571 is the mean of the two hands' walk spins, exactly, for every root.
4. The theta doublets by name; the dimension argument over all involutions of E8 (run 2571 had su(2)s and torus
   classes); E12's so(3) on the links; the year's link amplitude u(a) = f(a)(1, 1, 1, 1).

## Results

P1, hit (computed in digits). With W(q, m) = (cos m - i sin m X16) diag(V_L(q), V_R(q)) rebuilt from L_a, R_a, S8,
Rev and T1 = -S8 diag(L_wbar C, L_wbar C): T1 V_L T1^T = V_R^T and W W^dag = 1 to 1e-12; the real-space step with
the sub-step fluxes f_a(x + e_a/2) = |P+ phi(x)|^2 - |P- phi(x + e_a)|^2 keeps rho(t+1) - rho(t) = -div j to 1e-14
and equals the momentum step to 1e-12 (box 4^3). The wide-packet moment for the spin-up w-type state at rest,

$$ \frac{(\sum_x x\times j)_z\,\tan m}{2 S_z} = 1 - 1.5\cdot10^{-6},\ 1 - 4\cdot10^{-8},\ 1 - 4\cdot10^{-9},\ 1 - 10^{-9}
   \quad (m = 0.05,\ 0.3,\ 0.8,\ 1.2), $$

so g = 2 (run 2186's numbers, now from the package's T1 rather than run 1659's pickle).

P2, hit (exact up to float). On one hand's rest sector (u, -u)/sqrt2 the walk's spin generators are
J_a = s (i/2) L_a (left hand, s = +1) and s (i/2) R_a (right hand, s = -1), sum J_a^2 = 3/4 on all four dimensions.

P3, the split holds; the guess failed. K_a[i][j] = (s_i x s_j)_a splits as K_a = sum_b alpha_ab L_b + beta_ab R_b with
alpha = -2 (x <- z, y <- x, z <- y), beta = +2 (x <- y, y <- z, z <- x): equal sizes. For the chronon
psi_t = x_t + i p_t the hands' walk spins S^L_b = -sum_t x_t^T L_b p_t / YEAR, S^R_b = +sum_t x_t^T R_b p_t / YEAR,
carried to the screen's axes (S~L = (S^L_z, S^L_x, S^L_y), S~R = (S^R_y, S^R_z, S^R_x)), give for every root

$$ \sigma_a = \tfrac12\,(\tilde S^L_a + \tilde S^R_a),\qquad \tilde S^L_y = -\tilde S^R_y,\quad \tilde S^L_z = -\tilde S^R_z . $$

So sigma is the mean of the two chronons' spins and their parts across the screen's axis cancel. My guess
sigma_L = sigma_R failed: the two are equal on 32 roots only, the 28 of the tick's clocks and 2 u + 2 u^c. On the
clocks' roots both chronons point along the screen's axis with S~ = +1/2 (gluons), -1/2 (W), -2/5 and -1/10 (ring);
on every family root and X the two chronons tilt off the axis in opposite senses (e: S~L = (0, 1/5, 0),
S~R = (-1/5, -1/5, 0) and the like).
Lead (a guide, said so): the gluons and the W carry +-1/2 in each hand and +-1 together, the gauge bosons' spin; the
ring's -2/5, -1/10 and the families' values are not halves, and the state x + i p is not normalised, so the units are
the per-tick link units of run 2571 and the halves are not yet spins in units of hbar.

P4, miss as predicted, with counts. theta is a Qbar root. The 112 theta doublets: Q 15, Qbar 15, d 14, d^c 14, L 10,
Lbar 10, ring 8, X 6, u 6, u^c 6, gluon 4, W 2, e 1, e^c 1: 92 family roots and 20 force and ring roots; they miss
the families' 200 by 128 (the best class of E8/2E8 by 88). Of the 56 doublets {b, b - theta}, 36 pair two family
roots (Q-d^c 8, d-Qbar 8, d^c-Lbar 6, L-d 6, Lbar-u 4, u^c-L 4) and 20 pair a family root with a force or ring root
(ring-Q 4, Qbar-ring 4, u-X 2, Qbar-gluon 2, gluon-Q 2, X-u^c 2, X-e^c, Qbar-W, W-Q, e-X). E9's node gives spin 1/2
to roots that meet theta, not to the families.

P5, hit. The -1 spaces on the 248 of the 256 torus involutions exp(i pi h), h in E8/2E8, have dimension 0 (1),
112 (120), 128 (135). Every involution of E8 is conjugate into the torus (textbook, cited from memory: E8 has only
inner automorphisms, and an element of finite order of a compact connected group lies in a maximal torus), so the -1
space of any involution has dimension 112 or 128, never 200: a sign of the families alone under a full turn is no
element of E8 (this widens run 2571's su(2) theorem to every element of order two).

P6, miss as predicted (exact). The rotations of E12's space axes on link coordinates, G_a = M^-1 E_a M
(M = the screen's links), keep E12's link Gram (<n_i, n_j> = -1, from spacetime.null_links(12)) and w = (1,1,1,1);
-sum G_a^2 has eigenvalues 0, 2, 2, 2: j = 0 (time) and j = 1 (space). Every root's year loop has both a time and a
space part: j in {0, 1} for all 240 roots, family or force. No j = 1/2 under E12's so(3).

P7, hit with the predicted miss (exact). The year's link amplitude is the day sum on every link,

$$ u(a) = \sum_t g_t(a)\, e_{l(t)} = f(a)\,(1,1,1,1) = 2 f(a)\, w,\qquad w = \tfrac12(1 + e_x + e_y + e_z),\quad f = -6Y . $$

f = -6 (e^c), -5 (X), -4 (u), -3 (Lbar), -2 (d^c), -1 (Q), 0 (W, gluon, ring), and the opposites. u is non-zero on
the 212 roots with hypercharge (the families' 200 and the 12 X) and zero on the 28 of the clocks. For the screen's
so(3) a non-zero u is pure time (j = 0); for the left turn (the walk's spin) it is a chronon with Casimir 3/4,
exp(pi L_a) u = -u: spin one half. So: a family root carries a chronon (one quaternion, w times its hypercharge) over
its year, and the turn that gives it spin one half is the left half of E12's rotation, the walk's spin; the clocks'
roots carry no chronon of their own over a year, only their loop (j = 0 + 1) and the two aligned chronon spins of P3.
The miss: the 12 X carry hypercharge (f = +-5) and so a chronon too.

## Where the families' spin one half comes from (the answer of this run)

Not from E8 (no su(2), run 2571; no involution, P5); not from E9's theta (its doublets are the 112 that meet theta,
P4); not from E12's so(3) acting on the screen (j = 0, 1 only, P6). It comes from the double cover of E12's rotation:
each rotation of space is a left turn plus a right turn of the link quaternion (P3's split), each of spin one half,
and a root with hypercharge lays a non-zero quaternion u = 2 f w on the links over its year (P7). Exact miss: 212
roots, the families and the X; the 28 without hypercharge (W, gluons, ring) carry none.

## Put-ins

None new. Read: the link order (config `link_order`'s default in `modem.links`); the identification of the walk's
four forward components with the screen's four links in their order (the frame: which link is which quaternion unit;
another order permutes the axes of A and B and the signs). The pair step's own put-ins stay those of CRY-947 (two
hands, T1, the free mass angle m).

## Slips

- The tests were written first and seen red (ImportError). Two assertions were written as guesses before computing
  and failed: sigma_L = sigma_R (P3; rewritten as the miss test) and the count of family-family theta doublets
  (written as 40 from a misread tally; it is 36).
- The first module draft had two bare numbers (a slice bound and sqrt(14)); rewritten from LINKS and a norm.

## Limits

- One link order (the default) and one identification of components with links.
- The walk's spin of a root uses the chronon x + i p over a year, not normalised: the values are in run 2571's
  per-tick link units; magnitudes are compared within this run only.
- g = 2 is computed to 1e-6 (finite differences), as in run 2186; the exact proof stays a Lean target.
- That every involution of E8 lies in a torus is textbook, cited and not computed here.
- test_sides fails today on ('physics.particles.composites', 'physics.particles.quark_angle'), a new untracked file
  of another line of work; walk_spin itself reads math, machine, modem and space-time only.

## Tests

`PYTHONPATH=. python -m physics.tests.modem.test_walk_spin`: 12 ok (3 s). test_numbers, test_config: ok.
test_sides: walk_spin clean; the suite fails on the composites read above.

- Driver removed from the package on 15 Dec, last in commit 1facc051: modem.walk_spin.spin_halves_by_name.
