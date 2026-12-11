# Run 1717: the fixed order of the thirds as the direction of the complex tick

Exploration (1 Dec 2026). Floating point (1e-15 for exact identities, 1e-9 to 1e-10 for "found"), sympy (exact rational `t_a = tan(k_a/4)`) for characteristic polynomials and for the k = 0 family step. Not Lean; no hostile read. Nothing in registry/, MAP, map.html, the working rules, PREMISES.md edited; no git; nothing published. Folder `sims/run1717/` was free (ls). Code: `lib17.py` (builders, reuses `sims/run1714/lib14.py` and `sims/run1708/lib8.py`), `t0.py` (sanity), `tA1..tA8.py` (bands), `tB1..tB4.py` (commutants), `tC1.py`, `tC2.py` (phases, holonomy), `tD1..tD7.py` (family step, mass pair), `s1.py` to `s3.py` (sympy). Result files `t*_results.json`.

## Searched first
`registry.py find thirds order` (545 half-hits; BOT-126 the angle by share of ticks times share of bits, BOT-339 the thirds in one fixed order, QUA-127 the hand, QUA-144, CRY-608 ...), `find cyclic product` (no record of a cyclic product of complex ticks), `seen.py three ticks`. Read: `sims/run1714/lab_notes.md` and `lib14.py`, `t7b.py`; `lib8.py`; headers of `CombinedTick.lean`, `FamilyHelix.lean`; `sims/run1704` (family phase, the 1.7, 3.5, 6.8 percent), `sims/run1708` (no constant J on V*). Nothing found that builds version I or II below; 1714 A7 is the only earlier product (I xyz at k = 0 and first order).

## What was built (exactly)
Notation as run 1714: R^8 = H (+) H (forward, backward), `F_a = cos(k_a/2) - sin(k_a/2) L_a` (left products), `D = diag(A, B)`, `A = F_z F_y F_x`, `B = F_x F_y F_z`, `Rev` swaps the blocks, `w = (u,u)/sqrt2`, `u = (1,1,1,1)/2`, `R_n` right product by the unit imaginary n, `S'_n = 2P_n - 1`, `P_n` the projector on `span{w, R_n w}` (so the meeting `1 - 2P_-` has rank 2 and leaves out direction n of the triplet `u Im H`). `C = c_x c_y c_z`, `S = s_x s_y s_z`. Labels: the third a uses `n_a = e_a` in the u-frame ("O frame", n_orig of 1714); the 1714 frame-1 label n'' = a is the same tick as O with n = a - 1 (checked, 6e-16): so "delta" below is the offset n = a + delta (mod 3) and delta = 0, 1, 2 cover every cyclic relation of meeting to hop.
* **Version I** (`TI`): `T_I = V'_{n3} V'_{n2} V'_{n1}`, `V'_n = Rev D S'_n`, order (x,y,z) (x acts first) and the other hand (z,y,x). Three ticks, three meetings, three Rev, three full D.
* **Version II, two readings** (the brief says "one tick A = F_z F_y F_x"; the backward block was not fixed, so both were built):
  * **IIa** (`TII`): hop of third j is `G_a = 1 (x) F_a` (the SAME F_a on both blocks); `T_IIa = Rev S'_{n3} G_{a3} S'_{n2} G_{a2} S'_{n1} G_{a1}`, `n_j = a_j + delta`. Hop first, then its meeting; one Rev at the end. With S = 1 it is NOT V*'s hop part (it is diag(A,A)).
  * **IIb** (`TIIb`, the faithful one): third j hops `diag(F_{a_j}, F_{b_j})` with forward order (x,y,z) and backward order (z,y,x); with the meetings removed the hop part is exactly `diag(A,B)` of V* (3e-16). Meeting after third j leaves out `n_j = a_j + delta` (label from the forward block; the backward-label variant is the same family shifted, checked).
* Hands: forward hop order (x,y,z) or (z,y,x), the backward block the reverse. All ticks orthogonal to 1e-15; `T(0) = 1` exactly for I, IIa, IIb (hand argument: in the u-frame `S'_n` on the symmetric sector is conjugation by `e_n`, on the antisymmetric sector -1; the product over x,y,z is `Ad(+-1) = 1`; checked sympy-free 3e-16).

## Predictions (written before the probes)
P1 (coordinator's guess, mine too): the fixed order removes the put-in direction in both versions, at the price of the U(1) in I (the three R_a do not commute) and of isotropy at higher order.
P2 version I: cone isotropic at first order (1714 A7: 3/2 x2, 1/2 x2 per |k|), cubic anisotropy of the slow bands larger than the plain tick's.
P3 version II: a single tick keeps the complex line (some J), with the cone of the complex tick back to 4 fast + 4 slow bands.
P4 leftover phase: identity at k = 0; the family phase (2/9) sits in the holonomy round x -> y -> z -> x (octant, pi/2) or in the hand difference. Expected a miss on 2/9, a hit on pi/2 for the octant.
P5 family step: a cyclic relabelling acts as P with P^3 = translation by one tick.

## Results

### A. Bands
**Version I** (product of three complex ticks), numerics at |k| = 1e-4 over 100 random directions: phases per product |w|/|k| = 1/2 x4 and 3/2 x4 (spread 4e-5 and 0): isotropic at first order for both hands. Per tick that is 1/6 (four slow bands) and 1/2 (four fast). Characteristic polynomial: palindromic real degree 8, i.e. a quartic in cos w; exact over Q at two rational points (t = (1/3,1/2,1/5) and (2/7,-1/3,3/4)): IRREDUCIBLE (degree 8, sympy `s1.py`). No closed form found. No frozen band (phase 0 or pi) at generic k (200 k), eight simple bands, no band at cos w = cos(k_a/2). Second and fourth order: spread over 24 directions of the sorted phases / |k|: fast bands 0.01, 0.04, 0.17 percent at |k| = 0.05, 0.1, 0.2 (grows like k^2: no linear-in-k cubic xyz term in the fast bands); slow bands 3.6, 7.2, 14.4 percent (grows like k: the cubic xyz term), i.e. about twice the plain tick's 1.7, 3.5, 6.8 percent. (Careful: the plain tick's numbers are run 1704's "rest band phi(k)-phi(0)" of the family walk; as control I computed V*'s own light band cos w = C with the same spread rule: 0.00, 0.01, 0.05 percent. The two numbers are different quantities: compare with care.) Hand difference of the slow pair, same k: `w_xyz - w_zyx = -2 k_x k_y k_z / |k|` (fits 3 digits along (1,1,1) and (1,2,3); fast bands 0 at this order). Helicity of each band at k along x, |k| = 0.3: +-1/2 in all four bands.

**Version IIa** (same hop on both blocks), EXACT: `T_IIa` is block diagonal in the symmetric (f = b) and antisymmetric sectors; antisymmetric block `= F_z F_y F_x` (3e-16), symmetric block = left multiplication by a unit quaternion (commutes with all right turns, 7e-16), real parts `C -+ S`. So the eight bands are exactly `cos w = C + S` and `cos w = C - S` (Weyl / Dirac dispersion of the published walk), counts over 300 random k, 1e-10:

| hands, delta | #bands with cos w = C+S, C-S |
|---|---|
| xyz, 0 | 4, 4 |
| xyz, 1 | 0, 8 (single chirality) |
| xyz, 2 | 4, 4 |
| zyx, 0 | 8, 0 (single chirality) |
| zyx, 1 and 2 | 4, 4 |

Sympy: char poly = (quadratic)^4 for xyz delta 1; (quadratic)^2 (quadratic)^2 for delta 0. Cone: all EIGHT bands at speed 1/2 in every direction (spread 0.0), no slow band, no frozen band. Second order: `w = acos(C -+ S) = |k|/2 -+ k_x k_y k_z/(4|k|) + ...`, so w/|k| = 1/2 +- (|k|/4) k^_x k^_y k^_z, relative spread 0.19|k| (0.96, 1.9, 3.8 percent at 0.05, 0.1, 0.2: measured 0.9, 1.8, 3.6) for a single chirality: about half the plain tick's 1.7, 3.5, 6.8 (different quantity, guide only). Hand difference `w_xyz(single C-S) - w_zyx(single C+S) = + k_x k_y k_z/(2|k|)` (0.0962 and 0.0573 per K^2 along (1,1,1), (1,2,3), matches 1e-5). Helicity +-1/2 on all bands at k along x.

**Version IIb** (faithful): NOT isotropic. First-order |w|/|k| for the four distinct positive bands (xyz, delta 0): along x 0, 1/2, 1/2, 1; along y 1/2 x4; along z 0, 0, 1/sqrt2, 1/sqrt2; (1,1,1) 0.346, 0.346, 0.681, 0.681; (1,2,3) 0.22, 0.32, 0.61, 0.72. Max group speed over 400 random k: 0.9994 (delta 0), 0.776 (delta 1): above the plain tick's 1/2 (three hops of a tick relay along an axis). Spread >90 percent. No frozen band at generic k; bands in degenerate pairs (J, below). Exact: char poly irreducible (deg 8) for delta 0; for delta 1 it factors (2)(6) over Q and the quadratic is `cos w = cos(k_y/2)` (a band w = +-k_y/2 depending on k_y alone, 60 random k, 1e-9; for the variants shifted by relabelling it is the middle axis again). The cos w = C +- S dispersion does NOT appear in IIb (counts 0).

### B. J
* **I: NOT FOUND.** The k-independent real commutant of {T_I(k)} (8 random k) has dimension 1 (scalars), both hands. Hence no J with J^2 = -1, no quaternionic structure, and (complexified commutant also scalar) no antiunitary U K with U Ubar = -1. Nothing remains of the U(1) or of three anticommuting turns on T_I as a whole: each R_a commutes with V'_a only (0.68 with the others, 1714). What remains: each factor keeps its own R_n; the R_a are the three anticommuting turns of the factors.
* **IIa: yes, and more.** Commutant dimension 8 (xyz delta 0, 2; zyx delta 1, 2: H + H, centre 2) or 16 (single-chirality cases xyz delta 1, zyx delta 0: M_2(H), centre 1): the tick is left multiplication by a unit quaternion q(k) on H^2: J with J^2 = -1 exists in abundance (min |J^2+1| 1e-15), an S^2 of them and a quaternionic structure. The coin is gone from the dynamics: S'_n is conjugation by e_n on the symmetric sector, which the hops (same F on both blocks) never couple. This is the quaternionic line of 1714 A6 reached through the order of the thirds, not a new coupled tick.
* **IIb: yes, exactly one U(1).** Commutant dimension 2 (1 and J), J^2 = -1 (1e-15) for every delta and hand; J = `1 (x) R_m` with m = n_3, the direction left out by the LAST third (xyz delta 0: m = z; delta 1: x; delta 2: y; zyx delta 0: x; overlaps with 1 (x) R_a are exactly +-1 and 0). By hand: on the symmetric sector `R_m S'_n R_m^-1 = -S'_n` for n != m, on the antisymmetric sector S' = -1, so the sign operator is `-Rev`; passing R_m through the three thirds inserts Rev before each third with n_j != m; for m = n_3 these are thirds 1 and 2, and the pair of Rev sandwiches only third 2, whose hop `diag(F_y,F_y)` is block symmetric: the tick is invariant. (Any other m sandwiches an unsymmetric hop.) So the put-in direction is replaced by the choice delta (Z3) and the hand (Z2), and the surviving axis is the direction the last third leaves out; a cyclic shift of the starting third moves the axis x -> y -> z (the three U(1)s are not simultaneous).
* Twisted constant J (J T(k) = eps T(sigma k) J, sigma = 120 degrees about (1,1,1), both types, eps = +-1): none for I, IIa, IIb (null dim 0).

### C. Leftover phase
* k = 0: identity exactly, all 8 eigenphases 0 (I, IIa, IIb).
* First order: eigenphases of the product at small k are 1/2, 3/2 (I, per product) or 1/2 (IIa) times |k|; the two hands agree at this order.
* Hands at O(k^2): see A (I: -2 k_x k_y k_z/|k| on the slow pair; IIa: +k_x k_y k_z/(2|k|) between the two single-chirality hands). In IIb the hands differ already at first order.
* Holonomy of the meeting plane (the tangent plane of the triplet sphere, = triplet minus n) carried round x -> y -> z -> x along geodesic arcs: rotation by exactly pi/2 (matrix [[0,-1],[1,0]], det 1), already with the midpoints of the arcs; at N = 4096 per edge the same. This is the octant's solid angle 4 pi / 8. With the three vertex planes only the Wilson product is 0 (the planes meet at right angles). The coin plane `span{w, R_n w}` itself is transported without holonomy (identity matrix): the frame (w, R_n w) = (constant, the point) has nothing to rotate.
* Guides, as plain misses: 2/9 rad = 0.2222, 2/9 turn = 4 pi/9 = 1.396, pi/4 = 0.785: NONE found among 0, pi/2, the O(k^2) hand terms (which are k-dependent, not numbers). 2 pi/3 appears only as the cube root of unity of the family step (D); that is forced by order three, not by 2/9. pi/2 is the octant, no match to a candidate.

### D. Family step
* **IIa: yes (exact).** With `Phi` = conjugation by q = (1+i+j+k)/2 on H (x -> y -> z -> x; `Phi w = w`, `Phi R_a w = R_{sigma a} w`, `Phi L_a Phi^-1 = L_{sigma a}`, all exact) and `theta_1(k) = S'_{n_1} G_{a_1}(k)` the first third, `P(k) = theta_1(sigma k)^-1 Phi` satisfies `P T(k) = T(sigma k) P` (4e-16, all six variants). Three steps around the orbit: `P(sigma^2 k) P(sigma k) P(k) = (Rev T(k))^-1`. With `P~ = Rev P` (Rev commutes): `P~^3 = T^-1` exactly: THREE FAMILY STEPS = ONE TICK BACK, a helix of pitch one tick (as FamilyHelix: three steps return advanced by a translation). On the axis k = kappa (1,1,1): `[P~, T] = 2e-16`, `P~^3 = T^-1` 4e-16; the sectors are the cube roots: `rho = exp(-i (w + 2 pi m)/3)`, m in Z3.
  At k = 0 (sympy exact, all three delta): `P~(0)^3 = 1`, trace 2, char poly `(lambda - 1)^4 (lambda^2 + lambda + 1)^2`: eigenphases 0 x4, +2 pi/3 x2, -2 pi/3 x2.
  Sectors at kappa > 0: for delta = 1 (single chirality) all sectors have the same |w| (m = 0 at +-w, m = +1 only at +w, m = -1 only at -w): equal masses, identical dispersion. For delta = 0 the two chiralities carry different sector: m = +1 at one of the two light bands, m = -1 at the other, with `w_a - w_b` the cubic xyz term (0.027 at kappa = 0.3, 0 at rest): masses equal at rest, different only at O(k^3).
* **Mass meeting** (pair T1(k), T2(-k), orthogonal involution X with X U X = U^-1): IIa: intertwiner exists for the opposite-hand partner (null dim 8 or 16; with a polar element that intertwines, cos w = cos m cos phi to 1e-16 for xyz delta 1 / zyx delta 0); IIb: exists for xyz delta d with zyx delta (d + 2) (null dim 2, polar X inverts the pair 1.3e-15, cos w = cos m cos phi 5.6e-16); I: NONE (min singular value 2.1 for every hand pairing, direct or inverse type). Since the law holds for any such X, all family sectors of IIa get the same m: a sector-dependent mass needs a sector-dependent coupling (put in). Not found here: any mechanism that splits the three sectors at rest.
* **I and IIb: no family step.** Constant twisted J: none (above). Spectrum of T(k) vs T(sigma k): max deviation 0.34 (I), 1.0 to 1.4 (IIb); so no P of any k-dependence exists (spectra differ). Only IIa (and its isotropic quaternionic structure) is invariant under the cyclic relabelling.

### E. Put-ins and price
Put in (counted): (1) a two-dimensional coin (meeting of rank 2) as in 1714; (2) the offset delta in Z3 (which direction the meeting leaves out relative to the hop) and the hand (Z2), instead of a direction n on S^2: a drop from two real numbers to a discrete choice of six (guide: this IS what the fixed order buys); (3) for II: one meeting per third (three meetings in one tick), their position after the hop, one Rev per tick; (4) for IIa the choice that both blocks hop alike (that choice is what decouples the sectors and gives the Weyl bands); in IIb the faithful D = diag(A,B) is kept. Price: I costs three ticks (three Rev, three D); II costs one tick. Kept / lost:
* I: direction removed; U(1) lost entirely (commutant scalars); no family step; no mass-meeting intertwiner; fast bands isotropic to 0.17 percent at |k| = 0.2, slow bands twice as anisotropic as the plain tick.
* IIa: direction removed; exact `cos w = C +- S`; all eight bands light, isotropic at first order; quaternionic commutant (many J, family step with P~^3 = T^-1, cube-root sectors with 4, 2, 2 states at rest); but the coin does nothing (sectors decoupled): it is the quaternionic line, not a new coupled tick.
* IIb: faithful and coupled; keeps exactly one U(1), axis = direction left out by the last third; mass meeting exists; but the cone is not isotropic (speeds 0 to 1), no family step, no `C +- S`.

## Failed predictions and slips
* P1 FAILED in part: the direction is removed only where the coupling is removed (IIa) or the isotropy is lost (IIb, whose U(1) axis is set by delta and the last third); I removes it and loses the U(1).
* P2 HELD for the fast bands (isotropic first order, 0.17 percent), FAILED for the slow ones (twice the plain tick's cubic term).
* P3 FAILED both ways: IIa keeps far more than a U(1) (quaternionic) and has no slow band; IIb keeps exactly a U(1) but has no 4 + 4 cone.
* P4: identity at k = 0 and pi/2 for the octant HELD; no 2/9 anywhere (as predicted).
* P5 HELD in IIa only; in IIb and I there is no family step.
* Slip: in the mass-pair test the polar intertwiner needs X = [[0,W],[W^T,0]] for W T2(-k) = T1(k)^T W; my first X was the transpose (failed for IIa, 0.30), fixed in `tD6.py`. A first mass test of IIa xyz delta 0 with zyx delta 0 (null dim 8, random polar element) did not give an inverting X (0.13): the null space is large and a random element's polar part need not square to 1 on the pair; not pursued.
* Slip: a first "R_a V'_n R_a^-1 = -(hand-swapped V'_n)" guess (tA7) was wrong as written (0.8 residual); dropped, not used.
* The 1.7, 3.5, 6.8 percent of run 1704 are for the family walk's rest band; my plain control (V*'s own light band) gives 0.00 to 0.05 percent. The two are not the same quantity, so "half of the plain tick's" is a rough guide only.

## Limits
Floats; IIb exact structure only through sympy at two rational points and the hand derivation of J = R_{n3}; the family step P is exact for IIa only (hand derivation plus 4e-16); sector tables at four kappa; the offset delta and hand cover cyclic relations only (no other order of meetings, no meeting before the hop, no Rev in every third, no k/3 per third); no spin content beyond helicity at |k| = 0.3 along x and (1,1,1); the holonomy is of the meeting (tangent) plane, the one that has a nontrivial transport; no phase of a band's eigenvector was Berry-integrated; the pair of hands for the mass meeting only constant W; no Lean; no hostile read.

## Put-ins (ledger)
Beyond 1714's rank-2 meeting: a Z3 offset and a Z2 hand (versus a direction on S^2), one meeting per third, alike or mirrored hops on the two blocks (IIa vs IIb). Nothing fitted; the numbers 2/9, 2 pi/3, pi/4 were used only as labelled guides.

## Checklist
- [x] orthogonality 1e-15; T(0) = 1 (I, IIa, IIb) 3e-16 (t0)
- [x] Phi: w = w, L_a -> L_{sigma a}, R_a w -> R_{sigma a} w exact; F frame = O frame with n = a - 1, 6e-16 (t0)
- [x] IIa bands `C +- S` over 300 k, 1e-10; sympy factorisation at 2 points (tA4, s1)
- [x] IIb: char poly deg 8 irreducible (delta 0), (2)(6) for delta 1; band cos(k_y/2) (s2, tA6)
- [x] commutants I (1), IIa (8, 16), IIb (2; J = R_{n3}) (tB1, tB2, tB3, tB4)
- [x] speeds, spreads at 0.05, 0.1, 0.2 (tA1, tA2, tA5, tA7)
- [x] hand differences (tC1), octant holonomy pi/2 (tC2)
- [x] family step IIa, P~^3 = T^-1, k = 0 char poly exact (tD1, tD2, s3); spectra and twists for I, IIb (tD5, tD7)
- [x] mass pair (tD4, tD5, tD6)
- [ ] hostile read; [ ] Lean; [ ] other orders of the meeting; [ ] position-space form of the IIa quaternionic structure
