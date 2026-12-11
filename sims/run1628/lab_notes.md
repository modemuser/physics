# run 1628: are the old crystal's eight links the forward and backward links of M? (lattice time kept)

## Searched first
registry.py find "backward links mirror" (94 hits, BOT-246 etc.: mirror/turn, nothing on links of M traversed both ways);
"lattice time momentum conjugate Euclidean" (33; CRY-269 etc., nothing); "charge conjugation parity time reversal root" (nothing on
root-set symmetries). seen.py "eight links scattering BCC", "proper time fifth Euclidean": nothing in this form.
Read: runs 1613, 1615, 1617, 1619, 1621, 1625; Lean TopDown/Rule/Bottom (m, corner, line, corners_are_two_fours), TopDown/Rule/FourLinks (tick8, tick8_is_rule,
eight_is_two_fours_exchanged), Physics/SpaceTime/MirrorLinks, TopDown/Dynamics/Body/DiracWalk (weylMove, latticeStep).

## Predictions (before running)
1. Old Lean: `line (b, a) = (+-1) m a`, `corner` = the 8 sign triples; the 8 links of a place are the four lines each with two ends. Reading (b).
   The old rule is the Grover walk (S8 = J/4 - 1 on the 8 incident directed edges, arrival on the reverse link) on the BCC nearest-neighbour graph
   with edges {x, x+s_i}. Run 1615's numbers (cos w = C) are its spectrum.
2. G_M = Cayley graph of M with generators +-n_i; since the Gram form of the n_i is not what the walk sees, G_M is combinatorially the hypercubic
   graph Z^4 (n_i = unit vectors). M -> A3* kills exactly Z w. BCC graph = G_M / Zw. Torus check: BCC torus spectrum = G_M torus spectrum on the
   w-invariant momenta (sum j = 0 mod L). YES to "old dynamics lives on M, no mirror lattice".
3. cos w = (1/4) sum_i cos(p_i), p_i = k.s_i - nu = C cos nu - S sin nu. Small p: w^2 = nu^2 + |k|^2/4 (Euclidean ellipsoids). Lorentzian Q_M
   not in the dispersion for real p; Euclid form sum k_i^2 = Q_M + (sum k)^2 = Q_M + t^2. The alternating W (forward then backward, 4 labels) does not see nu at all.
4. Root-set symmetries (block-diagonal maps on M (+) E8): -1, -1_E8 (in W(E8): -1 is in W(E8)), -1_M preserve R; P and T do not (n_i -> m_i, -m_i not in Q);
   CP, CT fail with them; PT=-1_M, CPT=-1 hold. E8 hand flip works only with D5 spinor swap.
5. Verdict: the second hand is NOT the backward links in the sense of a mirror: the backward links -n_i are a different thing from m_i; the old eight
   links = +-n_i projected to space. Tick count is the walk length; t = (#forward - #backward), |t| <= tick count.

(Run results below, appended after running.)

## Results (run.py -> results.json; exact sympy where stated, else numeric with residuals; not Lean)
1. Old Lean (TopDown/Rule/Bottom): `m` = four sign triples with product +1, `corner s` = the 8 sign triples, `line (b,a) = (+-1) m a`; `corners_are_two_fours`
   (decide): each corner = exactly one line, forward or backward. FourLinks.tick8_is_rule: tick8 = (a-b)(total x + total y) + 8 b (own) on all 8 wires
   = scatter8 = J/4 - 1 for a=1,b=-1. Reading (b) holds: a line = two ends of one undirected edge; geometry brute force: BCC shell at |d|^2=3/4 has 8 points
   and equals {+-s_i} exactly. In the old units hop = 2 s_i. The old rule is the Grover walk on the BCC nn graph (edges {x,x+s_i}); both hands = the two directions
   of the same four edges. Caveat: tick8 itself (Lean) carries only labels, no hop vectors; the geometry sits in `corner`/`line`/GreenFunction.steps.
2. Kernel of M -> A3* (space part) is exactly Z w (w = sum n_i, 4 ticks): checked on k in [-3,3]^4; image = all-same-parity half-integer triples = BCC.
   G_M = Cayley graph of M, generators +-n_i; in the n-basis it IS the hypercubic graph Z^4 (8-regular). BCC graph = G_M / Zw. Grover walk on G_M on a
   torus L=3,4 (L^4*8 states): full spectrum = union of Bloch spectra over p = 2 pi j / L (max diff 1.5e-5, the noise of eigenvalue 0); restricted to sum j = 0 mod L
   equals the BCC-torus walk built directly from the geometric corner vectors (same 1.5e-5). YES: the old dynamics lives on M itself, no mirror lattice.
3. Exact charpoly (sympy, z_i = e^{i p_i}): det(lam - Pi D S8) = (lam-1)^3 (lam+1)^3 (lam^2 - 2 cos w lam + 1), cos w = (1/4) sum cos p_i, p_i = k.s_i - nu.
   = C cos nu - S sin nu (sympy simplify 0), C = cos(kx/2)cos(ky/2)cos(kz/2), S = sin sin sin. Small p: w^2 = (1/4) sum p_i^2 = nu^2 + |k|^2/4 (sum s_i s_i^T = 1).
   Exact in k at fixed nu in (0,pi): w^2 = nu^2 + nu cot(nu) k^2/4 + O(k^4): the body's law E^2 = th^2 + th cot th k^2/4 (run 1621) with th -> nu.
   Dual Lorentz form: N^-1 = 1 - J/3, p^T N^-1 p = |k|^2 - (4/3) nu^2 (sympy) vs Euclid sum p^2 = |k|^2 + 4 nu^2 = Q* + (sum p)^2/3.
   W (alternating, 4 labels) is independent of nu (1.6e-16): t returns after two ticks.
4. Symmetry table, on 1970 real roots (+- all positive roots height <= 30, 985 of them), 1730 with nonzero M part:
   -1, -1_M, -1_E8, S4 on n_i, PT = -1_M, CPT = -1: all images are real roots (1970/1970). P, T, CP, CT: n_1 -> m_1 leaves Q (not integral) for 970 of 1970 (all
   with M part not fixed); where integral still only 760/1730 of the roots with M part map to roots. E8: D5 swap + A3 flip: 240/240 roots to roots; each alone 112/240.
Failed/corrected: first torus comparison "failed" (diff ~1): artefact of my comparison (eigenvalue phase 4.7e-6 vs 0 and rounding); fixed by rounding at 1e-4.
First root generation at height <= 22 gave 224 of 240 E8 roots (E8 height 29): raised to 30. Predictions 1-4 held; item 5 as predicted (see report).
Limits: symmetry table is on a truncated root set (height <= 30) and for block-diagonal maps only; the exact statements for -1_E8 (in W(E8)) and -1_M are by group argument.
P and T failing is exact for the images n_1+e (not in Q); that no mixed map gives P is NOT shown. Nothing registered.
