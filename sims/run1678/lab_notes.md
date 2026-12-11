# run 1678: what puts a phase on the family coupling? (link pairs, E12's diagram, the A6 chain, fluxes, masses)

Exploration; every finding is a lead. Koide's numbers (Q = 2/3, delta = 2/9, mu/e = 206.77, tau/mu = 16.818) are a GUIDE from measurement, never fitted.
Code: `lib.py` (E12 in simple-root coordinates, matter roots n_i + e), `b.py` (the twelve nodes on matter), `c.py` and `d.py` (A6 orbits, family and link hops),
`e.py` (E8 and E12 coupling magnitudes per mate pair), `f.py` (Lambda^2 of the links under T_d), `g.py` (mass tables), `h.py` (Q ceiling, symmetric hop), `run.py` merges `?_results.json` into `results.json`.
Run from the repo root: `.venv/bin/python sims/run1678/run.py`. Exact integer root arithmetic for b, c, d, e, f; floating point for g, h.

## Searched first
`registry.py find` ("two ninths", "circulation frozen bands", "holonomy phase links": 0 records) and `seen.py` ("two ninths angle": hits only the old map's BOT-119, BOT-125, WAL-157, BOT-126).
Read: CRY-644, 647, 648, 652, 587, 590, 596, 608, 614, 217, 058, 253, 244, 635; BOT-126, 339, 343; QUA-127 (BOT-119, 125 through the old map's text).
Lab notes and code of runs 1673, 1674 (and lib70 of 1670). Name sims/run1678 was free. Found on the map: the diagonal coupling is link-antisymmetric (CRY-647), E8's is skew (CRY-644, 648),
the fixed order of the thirds gives no hand or curl at the old tick (CRY-596), the frozen sector is a circulation of edges (CRY-587). Nothing on the map carries a holonomy or a phase for the copies.

## Predictions (before any probe)
1. Lambda^2(4 links) = T1 + T2 under T_d (3 + 3), and 3 + 3 (isomorphic) under T. A 3-cycle of links fixing one link has a 2-dimensional invariant space (star e_f ^ sum e_o and triangle), one vector in each triple.
2. In E12's diagram the family A3 and the link A3 are adjacent, and exactly one node, the affine node alpha = n_1 - theta, mixes a copy label with a link label.
3. Any phase that comes from a Weyl element is 2 pi k / N; 2/9 rad cannot come from a symmetry. Frame counts are additive, so they give no flux round a loop.
4. A real skew E8 part plus a diagonal with ANY relative phase will not reach Q = 2/3 with positive masses (the shape is pinned by skewness). (Guess from CRY-648; not sure it holds for the whole (a, phi) plane.)
5. Nothing in the counts gives |b|/a = 1/sqrt2.

## Results

### 1. The link-pair channel (f.py)
- chi of Lambda^2(perm 4) by class (E, 3-cycles, double transp., 4-cycles, transp.) = (6, 0, -2, 0, 0) = T1 + T2 (checked: projectors rank 3 + 3, orthogonal, sum 1). Under T (rotations) both are the 3 of T: an isotypic 2 x 3, a mixing angle between the triples is free ("E + iB" plane).
- 3-cycle (1 2 3) fixing link 4: invariant space exactly 2-dim: star S = e_4 ^ (e_1+e_2+e_3) lies wholly in T2 (even under transposition: polar triple, "electric", along the axis of link 4); triangle T = e_12 + e_23 + e_31 lies wholly in T1 (odd under transposition: axial, "magnetic"; it carries the cyclic orientation 1 -> 2 -> 3). S and T are orthogonal. So a vacuum invariant under the cyclic step of three links has two numbers (s, t): an electric and a magnetic part along the special link. Reversing the order of the three (a transposition) flips t only.
- The sign pattern of the same-copy coupling in the Frenkel-Kac gauge of the simple-root order (E12's own chain order) is EXACTLY D_ij = sgn(j - i) * Delta for all 12 ordered pairs, all four copies and all 16 members (Delta fixed symmetric label matrix, 64 entries, one mate per member). So the coupling is the single ordered 2-form Omega0 = sum_{i<j} e_i ^ e_j: a = <v, Omega0> * (label matrix Delta, magnitude 1 per mate pair). Caveat: link-dependent sign rephasings of the fermions switch the tournament (D_ij -> r_i r_j D_ij); the gauge-free content is: ONE linear functional of the six-component v, nonzero on T1 (norm^2 1) and on T2 (norm^2 5) of |Omega0|^2 = 6.
- Pairings: Omega0.S (fixed link f): +3, +1, -1, -3 for f = 1, 2, 3, 4 (the diagram's order shows: the star's coherence depends on where in the chain the special link sits); Omega0.T = +1 for every f. Chain-order forms: reversal of the chain (1 <-> 4, 2 <-> 3) sends Omega0 -> -Omega0 (a -> -a); stabiliser of Omega0 in S4 is trivial (the order is imprinted fully), of Omega0 up to sign is the reversal. The consecutive-pairs form e12 + e23 + e34 behaves the same way (trivial stabiliser, reversal sign).
- (i) Which vacua the diagram singles out: Omega0-aligned (all six pairs coherent, a = 6 v), consecutive chain form (a = 3 v), and with a special link f: star (a = 3, 1, -1, -3) and triangle (a = 1). (ii) The tick's reversal acts as a -> -a on all of them (plain perm rep; the lifted S4 signs not computed).
- The special link of the three thirds: conjugation by w (CRY-608) fixes link 0 (the uniform direction); the 3-cycle invariants are then S and T. Which link is that in E12 is not fixed by anything computed here (the diagram's n_1 is the affine/frame link, see 2).

### 2. THE KEY TABLE: the twelve nodes of E12 on matter roots n_i + e (b.py; 960 roots = 4 links x 240 E8 roots; M+ = 4 links x 64)
E12 nodes (index: name): t1, t3, t4 (hub), t5, t6, t7, t8 (E8's seven chain/spur nodes plus t2), alpha = n_1 - theta (affine), beta_1 = n_2 - n_1, beta_2 = n_3 - n_2, beta_3 = n_4 - n_3.
| node | acts on link | acts on copy | acts on member | notes |
|---|---|---|---|---|
| t1, t2, t3, t4, t5 (D5) | fixes | fixes (all 960 stay in matter class) | permutes the 16 members (128 of 960 moved) | the D5 gauge nodes |
| t6 | fixes | takes matter roots of M+ out of M+ into Higgs-shaped/gauge E8 roots (456 of 960) | | the node joining D5 to the family A3 |
| t7, t8 | fixes | permutes copies (128 of 960 moved): t7 = (1 2), t8 = (2 3) | keeps member | the A2 whose Coxeter element is P (CRY-648) |
| alpha = n_1 - theta | MIXES | (3 4) on copies | | see below: leaves the one-link class |
| beta_1, beta_2, beta_3 | swap links (1 2), (2 3), (3 4) | fix | fix | W(A3) = S4 on the four links, fix all of E8 (CRY-652) |
alpha in detail (theta . e = coefficient on node 8 = 0, 0, +1, -1 for copies 1..4): alpha(n_i + e) = n_i + e - c(n_1 - theta), c = n_i.n_1 - e.theta.
- link 1: copies 1, 2 fixed (stay (n_1, c1), (n_1, c2)); copy 3 -> 2 n_1 + (copy 4 shape): link content +1; copy 4 -> the PURE E8 root of copy 3 (no link): link content -1.
- links 2, 3, 4: copy 4 fixed; copies 1, 2 -> n_1 + n_i + (e - theta); copy 3 -> 2 n_1 + n_i + ...: two-link and three-link states (outside the one-link class).
- on pure E8 roots: alpha = s_theta composed with an emission of (e.theta) n_1: pure copy 3 <-> n_1 + (copy 4). The frame step of CRY-253 (the fourth copy sits one frame on) is literally the null link n_1 (the affine null direction delta).
- So ONE node couples a copy step to a link step: the (3 4) hop of the family A3 (E8's a0) is accompanied by a step of one null link n_1. The hops (1 2) and (2 3) (P is the Coxeter element of nodes t7, t8) carry no link. No node turns a copy label into another link label directly.
- Diagram position: the last six nodes t7 - t8 - alpha - beta_1 - beta_2 - beta_3 are ONE A6 chain: the family A3 (t7, t8, alpha; family S4) and the link A3 (beta_1..beta_3; link S4) are ADJACENT through the edge alpha - beta_1, not the same A3 and not sharing a node; together they generate S7 (seven objects). (E8's own family A3 uses theta instead of alpha: the E8-internal S4 commutes with the link S4; the E12 one does not.)
- The A6 = S7 on matter (c.py, d.py): the 7-dim orbit (the vector of S7, 7 elements, member fixed) is {pure copy 1, pure copy 2, pure copy 3} + {n_i + (copy 4 root), i = 1..4}: three copies and four links on the fourth copy. The Coxeter element t7 t8 alpha beta_1 beta_2 beta_3 (order 7) walks it as a 7-cycle: c1 -> (n_4,c4) -> (n_3,c4) -> (n_2,c4) -> (n_1,c4) -> c3 -> c2 -> c1 (reverse order: c1 -> c2 -> c3 -> (n_1,c4) -> (n_2,c4) -> (n_3,c4) -> (n_4,c4) -> c1): three copy hops then four link hops, passing through the shared object (fourth copy = link n_1 = the frame). The pure fourth copy lies in a 35 (Lambda^3 of 7); (n_i + copy 1..3) lie in 140s. P = t7 t8 alone is the 3-cycle of the first three objects with no link step; the 4-cycle t7 t8 alpha acts pure c1 -> (n_1 + c4) [frame +1], c2 -> c1, c3 -> c2, pure c4 -> c3 shifted by -n_1 [frame -1].
- Direct answer: yes, an element of W(E12) acting as a cyclic step on copies together with a step along a link exists (alpha, the 4-cycle, the 7-cycle). The exact 3-cycle P of copies 1, 2, 3 alone does NOT: it has no link component and commutes with the link S4. The frame total around any closed loop of these hops is 0 (+1 and -1).
- The eigenphases of these elements are 2 pi k/3 (P), 2 pi k/4, 2 pi k/7 (A6 Coxeter): all rational turns.

### 3. The flux through the three-cycle of copies (what is the invariant): Phi = 3 delta mod 2 pi
For a circulant a + bP + b'P^-1 the rephasing-invariant loop products are Phi_b = 3(arg a - arg b) and Phi_b' = 3(arg a - arg b'); for the Hermitian (Brannen) case b' = conj(b), Phi = 3 delta.
Candidates, no fit:
- Any phase LINEAR in the weight (frame counts, the day's mean frames -3/2, -1/2, 1/2, 3/2 of CRY-244, charges, the label n_1-content) is a Cartan rotation: a diagonal unitary on copies. Round a closed loop of copies its sum is zero (+1, +1, -2; the 4-cycle +1 - 1; ...). FLUX 0: frame counts are an exact coboundary. (Exact, by additivity.)
- Weyl eigenphases: 2 pi k/N, N = 3, 4, 7 (A6), 24, 30 (E8 Coxeter): rational turns; 2/9 rad is never one (pi transcendental), so a forced 2/9 would be a COUNT read as an angle (BOT-126), not a symmetry: as run 1674 said.
- Counts read as angle (adopted BOT-126, alpha omega = 2/9 rad a tick, not derived): one tick per copy hop: delta = 2/9, Phi = 2/3 (the one reading that hits the guide); rotor reading (the three thirds are one tick, one cycle of three copies): Phi = 2/9, delta = 2/27 (mu/e = 3.56: far); P is TWO simple reflections (t7 t8): two ticks a hop gives delta = 4/9 (off); eight steps of the 24-turn per hop: 16/9 (off). A 7-hop Coxeter loop with one tick a hop: 14/9 rad (not 2 pi).
- The 6th-order potential invariant: the loop products Phi_b, Phi_b' are torus-invariant (the weights telescope to zero), so the flux is a real vacuum invariant, set by a potential term (a sixth-order loop in the six vev types). A real coefficient gives Phi in {0, pi}; with the i of an antisymmetric structure constant, Phi in (pi/2) Z, i.e. delta in (pi/6) Z mod 2 pi/3: this is the quantised family (not derived, no potential computed).
- Hence: a phase on the family coupling is NOT forced. Quantised values available; 2/9 is a count, not available from a symmetry.

### 4. THE ORIGINAL LEAD, tested hostilely: a phase on the DIAGONAL does not do it (h.py, g.py)
M = a e^{i phi} + c (P - P^-1) (E12 diagonal with a vacuum phase, plus E8's skew cyclic part): eigenvalues a e^{i phi} + 2 i c sin(2 pi n/3); amplitudes |lambda_n| = (a, sqrt(a^2 + 3c^2 + 2 sqrt3 a c sin phi), sqrt(a^2 + 3c^2 - 2 sqrt3 a c sin phi)).
- phi = 0 (real vacuum): (a, s, s): two equal (degenerate pair), Q (sqrt m = amplitude) between 1/3 and 1/2.
- phi = pi/2: amplitudes a, |a + sqrt3 c|, |a - sqrt3 c|: an arithmetic progression, the Brannen trio at delta = pi/6 mod 2 pi/3 (E8's own phase pi/2 is the same point). At a = sqrt2 c the signed Q is 2/3 but with moduli Q = 0.504 (negative eigenvalue 1 - ...), masses 1 : 0.0505 : 4.949.
- Scan over a/c in [0, 200] and phi in [0, 2 pi]: MAX Q = 0.5535 (at a/c = 1.74, phi = 3 pi/2) with sqrt m = amplitude, and max 0.5 with m = amplitude: Q = 2/3 is NEVER reached. So no relative phase on the diagonal can give Koide's shape: skewness pins the flux at pi/2. PREDICTION 4 held, and the coordinator's lead as stated (a phase on the diagonal) is FALSIFIED for the P-circulant case. The missing ingredient is a SYMMETRIC copy hop (the P + P^-1 coefficient): b = sym + i skew, delta = atan(skew/sym): tan(2/9) = 0.2260 means sym/skew = 4.43 (symmetric hop 0.690, skew hop 0.156 per unit a; checked to give mu/e = 206.770, tau/mu = 16.818). CRY-647: no neutral E12 sum joins different copies, so the off-diagonal symmetric hop is not in the channels built (the 3875-type weights are not built).
- Without the P-circulant (three independent complex diagonals + generic real skew), Q = 2/3 is reached in 0.07% of 200000 random draws (Q range 0.334 to 0.835): possible, not natural.

### 5. The modulus |b|/a = 1/sqrt2, i.e. a^2 = 2 c^2 (e.py, f.py)
Counts (per mate pair, all vevs of unit magnitude): the E12 diagonal has magnitude 1 per link pair (one nonzero per row, copy-independent), E8 has magnitude 1 per root to each of the three other copies (including copy 4): c = 1 per hop. Coherent sums with Omega0 (a in units of c): triangle 1; star 3, 1, -1, -3 (f = 1..4); triangle plus star: 1 + 3 = 4 (f = 1), 1 + 1 = 2 (f = 2), 1 - 1 = 0 (f = 3), 1 - 3 = -2 (f = 4) (relative sign reversed: 2, 0, 2, 4); consecutive chain form 3; all six 6; normalised vev in the invariant plane (unit total norm, three pairs each) sqrt(10/3) = 1.826. Earlier records: 6 : 10 democratic sqrt(3/5); W(E12) orbit 1; dimension ratio (6,10) : (10,6) = 1.
- sqrt2 appears from no count. a/c = sqrt2 only via the "row of weight one-half stays" (1/sqrt2, 1/2, 1/2) of two events of two (BOT-008, run 1674): not a coherent count here.
- Special points seen: a/c = sqrt3 with phi = pi/2: amplitudes (0, 1.732, 3.464): the lightest mass exactly zero; a/c = 2 with phi = pi/2: amplitudes 2 - sqrt3, 2, 2 + sqrt3 (product of the outer two is 1); in the 'a' table a/c = 2 arises as triangle + star, a/c = 4 as the other sign.
- Verdict for the modulus: NOT FORCED, nothing gives sqrt2; it is the second free number besides the phase.

### 6. Mass patterns (g.py). Brannen trio sqrt m_n = 1 + sqrt2 cos(delta + 2 pi n/3) at r = 1/sqrt2 (Q signed = 2/3); masses = squares; ratios sorted; positivity window |delta - 2 pi j/3| <= pi/12.
| delta source | delta | eigenvalues 1 + sqrt2 cos | all >= 0 | Q (moduli) | m_mid/m_low | m_high/m_mid |
|---|---|---|---|---|---|---|
| 0 | 0 | 2.414, 0.293, 0.293 | yes | 0.667 | 1.0 | 67.9 (degenerate pair) |
| pi/12 = 2pi/24 (edge) | 0.2618 | 2.366, 0, 0.634 | yes | 0.667 | m_low = 0 | 13.9 |
| 2pi/30 (E8 Coxeter) | 0.2094 | 2.383, 0.0537, 0.563 | yes | 0.667 | 109.9 | 17.9 |
| 2/9 (guide, a count) | 0.2222 | 2.379, 0.0403, 0.580 | yes | 0.667 | 206.77 | 16.82 |
| 2/27 (rotor, flux 2/9) | 0.0741 | 2.410, 0.204, 0.386 | yes | 0.667 | 3.56 | 39.1 |
| pi/6 (= E8's pi/2 mod 2 pi/3) | 0.5236 | 2.225, -0.225, 1.0 | no | 0.504 | 19.8 | 4.95 |
| pi/3 (2 pi/6) | 1.047 | 1.707, -0.414, 1.707 | no | 0.409 | 17.0 | 1.0 |
| 2 pi/4 | = pi/2 ~ pi/6 | same as pi/6 | no | 0.504 | 19.8 | 4.95 |
| 2 pi/7 | 0.898 | 1.882, -0.398, 1.517 | no | 0.416 | 14.5 | 1.54 |
| 4 pi/7 | 1.795 ~ 0.299 | 0.685, -0.037, 2.351 | no | 0.635 | 348.8 | 11.8 |
| 6 pi/7 | 2.693 ~ 0.598 | -0.274, 1.106, 2.169 | no | 0.477 | 16.3 | 3.85 |
| 2 pi/8 | 0.785 | 2.0, -0.366, 1.366 | no | 0.431 | 13.9 | 2.14 |
| 2 pi/9 | 0.698 | 2.083, -0.329, 1.246 | no | 0.448 | 14.3 | 2.80 |
| 2 pi/12 | 0.524 | = pi/6 row | no | 0.504 | 19.8 | 4.95 |
| 2 pi/18 | 0.349 | 2.329, -0.083, 0.754 | no | 0.598 | 81.9 | 9.53 |
| 2 pi/21 | 0.299 | = 4 pi/7 row | no | 0.635 | 348.8 | 11.8 |
Guide only (mu/e 206.77, tau/mu 16.818): far: 0, pi/6, pi/3, 2pi/7, 2pi/8, 2pi/9, 2pi/12, 2/27; nearish: 2pi/30 (factor 1.9 and 1.07, inside the window, the nearest symmetric value), 4pi/7 (factor 1.7 and 0.7, outside the window); 2/9 is the guide itself. The delta that gives mu/e = 206.77 exactly is 0.22222222 (solved), tau/mu then 16.818. Symmetric values inside the window: 0, pi/15 (E8's 30), 2pi/24 (edge). Everything is conditional on |b|/a = 1/sqrt2 and on a symmetric hop (section 4).
Convention note: masses are taken here as the squares of the circulant's amplitudes (brief); with mass = amplitude the E8 + diagonal family has Q at most 0.5.

### 7. The fourth copy
- Under the A6: the fourth copy WITH a link (n_i + copy-4 root) is in the 7 with pure copies 1-3: the E12 family S4 acts on {c1, c2, c3, n_1 + c4}: its fourth object is the root one frame (n_1) on. Pure copy 4 (no link) is in a 35, fixed by P. Frame +1 (n_1) for the copy-4-with-link, -1 for pure copy 4 under alpha (the day's mean frames are linear in the weight: no flux, section 3).
- Coupling (e.py): the same-copy diagonal has the same magnitude on all four copies (64 entries); E8's coupling reaches copy 4 with magnitude 1 (pattern 1,1,0,1 etc.) but through the second vacuum (node-6 coefficient -2, run 1674). P-invariance: copy 4 mixes with the Fourier mode n = 0 only: block a e^{i phi} I + sqrt3 d J, amplitudes |a e^{i phi} +- i sqrt3 d| (two different if phi != 0): so (n = 1, 2) pair |a e^{i phi} +- i sqrt3 c| and (4, 0) pair |a e^{i phi} +- i sqrt3 d|: four masses, not three: the fourth copy does not complete a trio; at phi = 0 pairs. Computed by hand from run 1674's block, not run.

## Verdict
**A PHASE IS AVAILABLE, not forced; and the lead "a phase on the diagonal" does not by itself deliver Koide.**
| item | status |
|---|---|
| Lambda^2(4 links) = T1 + T2; star in T2, triangle in T1 | forced (exact) |
| the coupling is the single ordered 2-form Omega0 (E12's chain order, in the Frenkel-Kac gauge of the simple-root order) | computed, gauge-dependent form; a functional on v with T1/T2 weights 1 : 5 |
| diagram: family A3 and link A3 adjacent, one A6 chain; alpha couples copy step (3 4) to link n_1 step; fourth copy = copy 4 one frame (n_1) on = object shared by the chain | forced (exact) |
| P (3-cycle of copies 1, 2, 3) carries no link step | forced |
| flux from frame counts / weights | forced ZERO |
| flux from Weyl eigenphases | quantised 2 pi k/N (N = 3, 4, 7, 24, 30); never 2/9 |
| flux 2/9 or 2/3 | only as a count read as an angle (BOT-126), reading "one tick a copy hop" |
| a relative phase on the diagonal | free vev phase (6th-order loop invariant; real or i-valued potential would quantise to (pi/6) Z); cannot give Q = 2/3 (max 0.5535) |
| a symmetric copy hop (sym/skew = 4.43 for delta = 2/9) | MISSING: not in the neutral channels built; the actual lever |
| modulus 1/sqrt2 | free; no count gives it |

## Failed predictions, slips, limits
- Failed: none of the five; but the lead of the brief (a diagonal phase, "a phase that is a count") is falsified in the P-circulant case (section 4); I had guessed it only partly (prediction 4 held).
- Slip: the first classification printed 'X, E8root' for node moves out of M+; I read it correctly only after the alpha detail (matter images are classified by link content). The general-table Q=2/3 locus printed empty (as it should: the maximum is 0.5535).
- Limits: the S4 signs of the Lie-algebra lift (which would give the true Lambda^2 representation on the link-pair vevs) were not computed; the sign pattern sgn(j - i) is gauge-dependent in form. No potential computed (the six vev types, the sixth-order loop). The day's frame values (-3/2..3/2) are quoted from CRY-244, not recomputed; the "frame" identification with n_1 comes from alpha's action. The mass tables assume |b|/a = 1/sqrt2 and the Hermitian form. The full coupling with all of E12's channels (null channel e1.e2 = -1 on different links; the 3875) not built. Q ceiling from a scan, not a proof. Not Lean.
- Sharpest next computation: build the symmetric different-copy hop in E12 (the null fusion channel e1.e2 = -1 on different links, and the 3875 weights) and ask whether it is a circulant P + P^-1 with the ratio to E8's skew part forced by the A6 chain (alpha's step n_1 ties the (3 4) copy hop to a link step; compute the lifted S4 x copy action with Tits signs and the symmetric/skew split of the combined hop).
