# run2129: the true geodesic in the time-dependent field (7 Dec, discussion; debt CRY-1798 item 1)

## Searched first
`registry.py find` / `seen.py` (gravitomagnetic acceleration; source factor periastron; time-dependent metric geodesic; Doppler link boosted). Found: CRY-1797 (run 2128: with the explicit leading-order term -d_t h_0i = +4 U_j A_j the source factor matching EIH is c* = 2.000 +- 0.002 at every e, q), CRY-1798 (the debt: the rule of motion is put in; item 1, write the geodesic in the full time-dependent metric), CRY-1795/1796 and runs 2125 to 2128 (the Doppler-link field, the source factor scan, c* = 10 without the acceleration term), and on the old map EIN-068 (two bodies let go close the six equations if "the flow changes by -4R": the same -4 U V gravitomagnetic flow, first order). Nothing found that does the geodesic in the full time-dependent metric. New relative to CRY-1797: the explicit term is replaced by all Christoffel symbols of g(t, x), including d_t g.

## Tested
Body i follows the coordinate-time geodesic of source j's metric g(t, x) = eta + h(x - x_j(t), V(t), m_j'):

  d^2 x^k/dt^2 = -Gamma^k_ab w^a w^b + v^k Gamma^0_ab w^a w^b,   w = (1, v_i),
  Gamma^c_ab w^a w^b = g^{cd} [ w^a d_a h_db w^b - (1/2) d_d h_ab w^a w^b ],
  d_t h = -V . grad_x h + A_j . d_V h,   A_j = m_i (x_i - x_j)/r^3  (Newtonian; enough at 1PN: the d_V part first enters at 1PN through h_0i).

Source strength m_j' = m_j (1 - c m_i/(2r)) evaluated per step and not differentiated (as run 2128's batch.py; its time and space derivatives enter at 2PN).
Christoffels by central differences of h (not g), spatial step 1e-4 r, velocity step 1e-4; checked against the halved step. Motion in the plane z = 0, where by z -> -z symmetry the (t, x, y) block is exact.
Arms (h as a function of (x - x_j, V, m_j')):
- A: exact static modem metric, isotropic, ds^2 = -N^2 dt^2 + psi^4 dx^2, N = (1-u)/(1+u), psi = 1+u, u = m/(2 r_rest), Lorentz-boosted: h_lab = L^T h_rest L, the field point mapped to the source's rest frame at lab-simultaneous time.
- B1: h_A + U [h_links(D = gamma(1 + V.s)) - h_linboost]/U, U = m_j'/r_rest; h_links = U eta + (3U/8) sum_s D_s^4 n_s n_s (8 BCC links, n = (-1, s)); h_linboost = 2U(eta + 2 u u), u = gamma(-1, V).
- B2: the same with the exact Doppler factor D = 1/(gamma(1 - V.s)).
Code: `geo.py` (metric, Christoffels, integrator), `probe.py`, `sweep.py`; `batch2128.py` is a verbatim copy of run 2128's `batch.py` (for B_acc, EIH, boostmat).

## Predicted (sent to us before the run; verbatim)
- A: c* -> 2.00 +- 0.01 at every e, q (the explicit term was the whole 1PN content; finite-M/a values may shift at the next order).
- B1: fails at 1PN: the extra +8 U V^2 in h_00 gives an extra force proportional to v_j^2, not absorbable in a single c; c* depends on e (or no crossing).
- B2: same as A at 1PN, c* -> 2.00.

## Probe results (no orbits; `probe.py`, `probe.out`, `probe.json`)
400 random two-body states per eps, separation r = M/eps, q in [0.2, 1], each velocity of random direction and size (0.3 to 1.3) sqrt(eps); c = 2 everywhere. Quantity: max over states and bodies of |a_1 - a_2| / (m_j/r^2). Slope = log2 of the ratio between successive eps (2 = eps^2, 1 = eps).

| comparison | eps = 0.01 | 0.005 | 0.0025 | slopes |
|---|---|---|---|---|
| A with V held (A_j = 0) vs run2128 B_acc(gm_dot = False) | 1.06e-8 | 9.98e-9 | 1.00e-8 | flat: the finite-difference floor |
| A (true d_t g) vs D = B_acc(gm_dot = True) | 9.01e-4 | 2.69e-4 | 5.88e-5 | 1.75, 2.19: eps^2, A = D at 1PN |
| B1 vs D | 6.76e-2 | 3.37e-2 | 1.68e-2 | 1.00, 1.00: eps, a 1PN mismatch |
| B2 vs D | 3.33e-3 | 9.82e-4 | 2.41e-4 | 1.76, 2.03: eps^2 |
| B2 vs A | 3.31e-3 | 1.07e-3 | 2.12e-4 | 1.62, 2.34: eps^2 |
| A: step 1e-4 vs halved | 7.5e-9 | 7.6e-9 | 7.5e-9 | step error = (3/4) hrel^2, as for a 1/r field |
| B1: step 1e-4 vs halved | 8.0e-9 | 7.7e-9 | 7.6e-9 | same |

- The Christoffels are right: with V held, the lab-frame geodesic in the uniformly moving metric reproduces run 2128's rest-frame geodesic transformed back, to 1e-8 of Newton's force, which is the central-difference error hrel^2 (halving the step changes the force by 3/4 of that).
- A and D agree at first post-Newtonian order: the whole 1PN content of the source's acceleration is the term run 2128 put in by hand, +4 U_j A_j. Computed.
- B1 - A is, to 1%, the radial force -4 V_j^2 m_j/r^2 (radial component / (-4 V_j^2 m_j/r^2) has median 0.992 / 0.993 on the two bodies; the vector misfit median 0.9%): the gradient of the extra +8 U V^2 in h_00, a = (1/2) grad h_00. It depends on v_j^2, not on m_i/r, so no single c can absorb it. Computed.
- Link-sum check at V = (0.03, -0.02): B1 Delta_00/V^2 = 8.02 (the +8 U V^2), B2 Delta_00/V^2 = 0.0008 (O(V^4)); B2's Delta_0i is O(V^3); both keep an O(V^2) anisotropy in h_ij (4.0 V^2 for B1, 1.4 V^2 for B2), which enters motion as Gamma^k_ij v^i v^j ~ U V^2 v^2, 2PN.

## Runtime (said before launch)
1000 RK4 steps take 2.1 s at 12 binaries, 3.2 s at 24, 9.5 s at 72 (one core). Full grid at norb = 8, spo = 20000 (160 000 steps): one process per arm with 24 binaries (12 grid points x c in {0, 4}), about 520 s each; four processes (EIH, A, B1, B2) in parallel, expected about 9 to 10 min wall. Full grid for all three arms, no reduction of spo needed.
## Orbit results (`sweep.py`, `analyse.py`, `cstar.json`, `res_*.npy`; dashboard `dashboard.html`, `progress.json`)
Grid as run 2128: M/a in {0.01, 0.005, 0.0025}, e in {0.1, 0.5}, q = m2/m1 in {0.25, 1}; norb = 8, spo = 20000, RK4; models EIH, arm(c = 0), arm(c = 4); c* = 4 (P_0 - P_EIH)/(P_0 - P_4) (precession linear in c); extrapolated to M/a -> 0 by a quadratic through the three points and by a line through the two smallest. Wall time: EIH 35 s, A 577 s, B1 672 s, B2 673 s, in parallel (about 11 min).

| arm | e | q | c* at M/a = 0.01 | 0.005 | 0.0025 | -> 0 quadratic | -> 0 linear | arm(c=0)/EIH at the three M/a |
|---|---|---|---|---|---|---|---|---|
| A | 0.1 | 0.25 | 2.638 | 2.331 | 2.168 | **2.001** | 2.006 | 1.087, 1.069, 1.061 |
| A | 0.1 | 1 | 2.365 | 2.189 | 2.096 | **2.000** | 2.003 | 1.122, 1.102, 1.092 |
| A | 0.5 | 0.25 | 2.863 | 2.441 | 2.223 | **2.001** | 2.006 | 1.102, 1.075, 1.064 |
| A | 0.5 | 1 | 2.499 | 2.254 | 2.129 | **2.001** | 2.003 | 1.140, 1.109, 1.096 |
| B1 | 0.1 | 0.25 | 9.625 | 9.787 | 9.888 | **10.001** | 9.988 | 1.340, 1.302, 1.284 |
| B1 | 0.1 | 1 | 9.313 | 9.628 | 9.806 | **9.996** | 9.983 | 1.521, 1.466, 1.441 |
| B1 | 0.5 | 0.25 | 9.516 | 9.754 | 9.871 | **9.986** | 9.988 | 1.380, 1.317, 1.291 |
| B1 | 0.5 | 1 | 9.121 | 9.547 | 9.764 | **9.985** | 9.982 | 1.579, 1.489, 1.451 |
| B2 | 0.1 | 0.25 | 2.593 | 2.282 | 2.138 | **2.000** | 1.993 | 1.085, 1.068, 1.060 |
| B2 | 0.1 | 1 | 2.318 | 2.148 | 2.070 | **1.997** | 1.992 | 1.119, 1.100, 1.091 |
| B2 | 0.5 | 0.25 | 2.725 | 2.380 | 2.178 | **1.958** | 1.977 | 1.097, 1.074, 1.063 |
| B2 | 0.5 | 1 | 2.387 | 2.203 | 2.091 | **1.966** | 1.979 | 1.133, 1.107, 1.094 |

Against run 2128 (explicit term, model D): A's c* at finite M/a is higher by 0.215, 0.108, 0.054 (e = 0.1, q = 0.25) and 0.274, 0.139, 0.070 (e = 0.5, q = 1): exactly proportional to M/a, a next-order shift, gone in the limit (D gave 2.001, 2.000, 2.001, 2.001; A gives 2.001, 2.000, 2.001, 2.001).

Against the predictions:
- **A: held.** c* -> 2.000 to 2.001 (quadratic), 2.003 to 2.006 (linear), at every e and q. The true geodesic in the boosted modem metric, with d_t g carried through x_j(t) and V(t), reproduces run 2128 at first post-Newtonian order: the explicit term +4 U_j A_j was the whole 1PN content of the source's acceleration. Computed.
- **B1: failed as worded.** I predicted c* would depend on e (or not cross). It crosses at c* -> 10.00 (9.985 to 10.001) at every e and q: universal, shifted by exactly +8 from A. Why, by hand (known Kepler algebra, our reading): the probe shows B1 - A = -4 V_j^2 m_j/r^2 n (radial, attractive), the gradient of the extra +8 U V^2 in h_00. In the centre-of-mass frame V_j = (m_i/M) v, so the relative acceleration gains -4 (m_1 m_2/M) v^2/r^2 n. On a Kepler orbit v^2 = M (2/r - 1/a): the 1/r^2 piece only renormalises Newton's strength by a constant (no advance at first order), and the rest is -8 m_1 m_2/r^3 n. A change of the source factor by Delta c gives +Delta c m_1 m_2/r^3 n in the relative acceleration. So the extra force is worth exactly Delta c = 8 in the periastron advance, for every e and q. The force law is still not EIH's: the probe shows B1's acceleration differing from D's at relative order eps (slopes 1.00, 1.00), and the absorbed piece carries the orbit's 1/a, so other observables (period against energy, the field of an unbound pass) would tell B1 from EIH. The periastron advance alone cannot. Also noted, not read further: c* = 10 is run 2127's number for the exact boosted field WITHOUT the acceleration term; B1's extra 8 U V^2 and the acceleration term are worth +8 and -8 in the advance.
- **B2: held at e = 0.1, missed the +-0.01 band at e = 0.5.** Quadratic 2.000, 1.997 at e = 0.1; 1.958, 1.966 at e = 0.5 (linear 1.977, 1.979). In the force, B2 - A is second post-Newtonian (probe slopes 1.62, 2.34), so at 1PN B2 = A; but the c* difference B2 - A at e = 0.5, q = 0.25 runs -0.138, -0.061, -0.045 over the three M/a, which does not halve at the last step as a next-order shift would (A - D does halve exactly). So the e = 0.5 extrapolations carry a remainder of about 0.02 to 0.04 that is either a higher-order term from B2's O(V^2) cubic anisotropy in h_ij not removed by three points, or noise in the smallest-M/a precession. Not chased (one round).

Labels: the coordinate-time geodesic equation and the Kepler identity v^2 = M(2/r - 1/a) are textbook; that the 1PN two-body motion follows from each body riding the other's boosted (time-dependent) field with the gravitomagnetic part changing as the source accelerates is known (the test-body limit of EIH, gravitomagnetism) but our reading for finite mass ratio with the source factor 1 - 2u; that the Doppler-link field with the exact D = 1/(gamma(1 - V.s)) gives the same 1PN motion, and that the link sum with D = gamma(1 + V.s) is worth exactly +8 in c (c* = 10) through a v^2 force, are new to us.

## Slips
- First launch: the four processes wrote the merged progress through one shared temporary file name; B2 crashed at once on the race (FileNotFoundError on os.replace). Fixed (temporary names carry the process id) and B2 relaunched; A and B1 were killed at about 20% and relaunched too, since they still held the old writer. No result was affected; EIH (finished in about 30 s) was kept.

## Limits
- The rule of motion is still put in (each body rides the other's field; CRY-1798's other items stand: derive it from the links, why D^4, conservation of momentum and centre of mass). This run removes only the explicit leading-order term: the geodesic now has every Christoffel of the time-dependent metric.
- d_t g through V uses the Newtonian A_j; the source factor m_j(1 - c m_i/(2r)) is a number per step, not differentiated in space or time; the field is the instantaneous (lab-simultaneous) boosted field, no retardation. All three enter at 2PN, so the 1PN statements stand, but the finite-M/a numbers are not 2PN-correct.
- EIH stands in for Einstein at 1PN. The test is the periastron advance only; B1 shows it is blind to a v^2 force that a single c absorbs.
- Christoffels by central differences: force error 1e-8 of Newton (checked by halving the step), far below the 1PN signal.
- The B2 remainder at e = 0.5 (c* 1.96 to 1.98) is not explained.
