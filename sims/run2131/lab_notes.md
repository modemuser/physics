# run2131: the body machine, step 1: integer slides on eight links (7 Dec, discussion; brief in BRIEF.md)

Abbreviations: 1PN / 2PN = first / second post-Newtonian order; EIH = the 1PN Einstein-Infeld-Hoffmann equations (sims/run2128/batch.py 'eih'); eps = M/a or M/r;
D2 = run2128's rule B(c = 2, gm_dot = True): each body rides the other's static modem field Lorentz-boosted with the other's velocity, source m_j (1 - m_i/r), plus +4 m_i m_j/r^3 from the source's acceleration.
Modem metric: ds^2 = -N^2 dt^2 + psi^4 dx^2, u = m/(2r), N = (1-u)/(1+u) = e^{-2 phi}, psi = 1 + u, phi = artanh u.

## Searched first
`registry.py find slide rule rapidity integer counts`, `find "field adds" rapidity two bodies`, `seen.py rapidity adds two bodies`, `seen.py eight links Doppler body counts`; read BOD-002, BOD-003, BOD-069, BOD-070, BOD-071, BOD-072, STA-049, STA-069, CRY-1795, CRY-1796, CRY-1797, CRY-1799, and runs 2128, 2129, 2130.
- BOD-069 (proven): one mark a bounce keeps momentum exactly iff the marks add in the rapidity. BOD-070/071 (old map, settled on the lattice): the field u adds, u and phi cannot both add on plain links; BOD-072 (proven): both add on two nets (the field on plain links iff the rapidity on links weighted by 1 - u v). STA-049: two static bodies, the ruler adds potentials, the clock has the cross term +4 u1 u2 (walkers by 25 sigma).
- CRY-1797 (run 2128): D2 matches EIH's periastron advance at 1PN, c* = 2.000 +- 0.002. CRY-1799 (open): does a source write 1/psi^2 or N inside the other's excess; both 1 - 2u at 1PN.
- Run 2129: the eight-link field with the exact Doppler factor D = 1/(gamma(1 - V.s)) (arm B2) is the boosted field at 1PN; the true time-dependent geodesic reproduces the +4 U_j A_j term (arm A). arm(c = 0)/EIH = 1.06 to 1.14.
- Run 2130: D2's acceleration equals EIH's at 1PN (difference ~ eps^2 along orbits) and D2 keeps EIH's 1PN momentum to 2PN; B0 (no source factor, no acceleration term) and the static rule break it at 1PN.
- Nothing on file runs a body on integer counts in phi on eight links. New relative to runs 2128 to 2130: the integer reading (Part A), the phi-harmonic field and phi-composition (Part B), the source written count slid by -2 in phi (B-phi-N).

## By hand, before the run (the coordinator's corrections 1 and 2, checked)
- artanh(a+b) - (artanh a + artanh b) = ab(a+b) + O(u^5). Symbolically (sympy, this run): with u1 = t a, u2 = t b,
  N^2(u1 + u2) - N^2(tanh(phi1 + phi2)) = -4ab(a+b) t^3 (1 - 4(a+b)t); psi^4: +4ab(a+b) t^3 (1 + 3(a+b)t). Both start at u^3.
  The cross term of N^2 is +16 u1 u2 under both laws, which is GR's -2U^2 cross term in g_00 (U = 2u). 1PN motion uses g_00 to O(u^2) and g_ij to O(u): **the two composition laws agree at 1PN; they part at 2PN. I agree with correction 1.**
- The source factor c multiplies u_i evaluated AT THE SOURCE x_j (m_j' = m_j (1 - c u_i(x_j))); a composition law acts at the field point, and the cross terms it makes are u_i(x) u_j(x) (quadratic, already GR's) or cubic. Neither law can produce a term in u_i(x_j) u_j(x). So with each body riding the other's field (self-field left out, as in every rule so far) **both laws give c = 0 at 1PN.** I agree.
- Correction 2 (I agree): if the count a source writes is slid by -2 in the background where it sits, its strength is m_j e^{-2 phi_i(x_j)} = m_j (1 - 2u_i + O(u^2)): c = 2, the clock 'N' answer of CRY-1799 (STA-069's mu/psi^2 is also 1 - 2u at this order).
- For two bodies, with self-fields left out, B-u and B-phi then differ ONLY in the one-body field: u = m/(2r) (counts harmonic in u) against u = tanh(m/(2r)) (counts harmonic in phi), a difference of u^3/3: 2PN. The composition of two external fields enters only with three or more bodies (checked at acceleration level below, two sources at rest).

## Tested
### Part A: the integer reading (definition written before running)
One source of mass m at rest at the origin; a test body (a light body, mass -> 0) at continuous position x with continuous coordinate velocity v.
- The field is held as integer counts on the test body's eight links s_k = (+-1, +-1, +-1)/sqrt3 of length ell: n_k = round(K phi(x + ell s_k)), phi = artanh(m/(2|x + ell s_k|)). K = counts per unit rapidity (the brief's phi = n/K), K = inf means no rounding.
- The place reads its level phi_hat = (1/8) sum_k n_k/K (its clock N = e^{-2 phi_hat}: slide -2) and its slope g_hat = (3/(8 ell)) sum_k (n_k/K) s_k (exact for a linear field, since sum_k s_k s_k = (8/3) I).
- It moves on the coordinate-time geodesic of the modem metric built from (phi_hat, g_hat): u = tanh phi_hat, grad u = (1 - u^2) g_hat, a = -(N/psi^4) grad N - (2/psi)(2 v (v.grad u) - v^2 grad u) + 2 v (v.grad N)/N.
- The D^4 link weights of the brief are 1 here (the source is at rest; D^4 weighs the SOURCE's velocity, CRY-1795); the reader's own velocity enters through the geodesic's velocity terms. Run 2129 showed the eight-link exact-Doppler reading equals this at 1PN.
- Put in: K, the link length ell (a ruler; here ell = 0.02 a, and 0.005 a at K = inf to see the link-length bias), rounding to nearest, the geodesic as the rule of motion, Newtonian initial data at apastron.
- Expected scales (by hand): a rounding error of at most 1/(2K) per link gives a slope error up to ~ (sqrt3/2)/(K ell), relative to Newton |grad phi| = eps/(2r): ~ sqrt3 (r/ell)/(K eps). The field itself at the orbit is phi ~ eps/2, i.e. K eps/2 counts. At the brief's K = 64 and eps = 0.01, every link reads n = 0 (phi < 1/(2K)): no field at all. A 1PN effect (relative eps) is resolved only when K >> 2 (r/ell)/eps^2 ~ 1e6 at eps = 0.01, ell = 0.02 a, unless the rounding errors average out along the orbit. The link length gives a pure cubic (l = 4) anisotropy, relative (2/3)(ell/r)^2 for a harmonic field (cube corners are a 3-design, not a 4-design).
- Measured: (i) acceleration at random places (r in [a(1-e), a(1+e)], random v ~ Kepler) against K = inf at the same ell (pure resolution) and against the smooth point field; (ii) orbits at M/a = 0.01, 0.005, e = 0.3: periastron advance per orbit against 6 pi M/(a(1-e^2)) and against K = inf; (iii) Newton's fall: time to fall from rest at r0 = a to r = a/2 against the smooth rule; (iv) the test body's energy E = N^2 dt/dtau and angular momentum L = psi^4 (x cross v) dt/dtau per orbit.

### Part B: the fork
Two bodies, each riding the other's static modem field Lorentz-boosted with the other's velocity, plus the source-acceleration term +4 m_i m_j/r^3 (run 2128's gm_dot; run 2129 arm A showed it is the whole 1PN content of d_t g). Self-fields left out. Rules:
- B-u: counts harmonic in u: u = m_j'/(2 r_rest); source factor 1 (c = 0). Same as run2128's B(c = 0, gm_dot = True).
- B-phi: counts harmonic in phi: phi = m_j'/(2 r_rest), u = tanh phi; source factor 1.
- B-phi-N: as B-phi, the source's written count slid by -2 in the other's background: m_j' = m_j e^{-2 phi_i(x_j)} = m_j e^{-m_i/r}.
- D2 (reference): u-harmonic, m_j' = m_j (1 - m_i/r). EIH (reference).
Measured: (a) acceleration level, 400 random states per eps = M/r = 0.01, 0.005, 0.0025 (q in [0.2, 1], velocities random, size (0.3 to 1.3) sqrt(eps)): max |a_X - a_Y| / (m_j/r^2) for pairs; slope in eps. Three bodies: a test body in the field of a heavy and a light source at rest, u-adding against phi-adding. (b) orbits: M/a in {0.01, 0.005}, e = 0.3, q in {0.25, 1}, 8 orbits, 20000 steps an orbit, RK4: periastron advance against EIH and D2, effective source factor c_eff = 2 (P_X - P_Bu)/(P_D2 - P_Bu); (c) the 1PN momentum P (run 2130's EIH integral) per orbit, D_P in units of mu v_N.
Part B uses the smooth field (no rounding): the fork is a question of order (1PN against 2PN); rounding would only add Part A's noise.

## Predicted (verbatim, as sent by the coordinator)
- A: Newton's fall and the 1PN perihelion 6 pi M/(a(1-e^2)) reached, errors falling as 1/K, no fitted number.
- Momentum/energy as counts: as in BRIEF.md (exact under phi-adding by BOD-069, first order under u-adding); keep this but note the coordinator expects the u/phi difference to be 2PN-small at these separations.
- B: B-u and B-phi agree at 1PN (difference scaling as (M/a)^2 relative to Newton, not M/a); neither matches EIH's precession without a source slide; B-phi-N (source written count slid by -2 in the background) matches EIH, c = 2.
From BRIEF.md (verbatim): "1. A: Newton and the 1PN perihelion reached, errors falling as 1/K (pure resolution), no fitted number. 2. Energy and momentum: exactly constant as integer counts under the φ-adding rule (BOD-069); under u-adding, constant only to first order in u. 3. B: the fork shows at 1PN for comparable masses. Which wins is NOT predicted with confidence"
My own addition before the run (from the scales above): at the brief's K = 64, 256, 1024 Part A has no usable field at eps = 0.01 (K = 64: none at all); the 1/K regime sets in only once K eps (ell/r) >> 1, and the 1PN perihelion needs K of order 1e6 or more at ell = 0.02 a unless rounding errors average along the orbit.

## Probe and runtime (before any sweep)
- Part A probe, K = 64, eps = 0.01, ell = 0.02 a, 1.2 orbits (24 000 steps): **4.1 s, 0.17 ms a step**; no periastron found: every link reads n = 0 (phi(a) K = 0.32 < 1/2), the body feels nothing and leaves on a straight line. As predicted by hand.
- Acceleration evaluation: 0.032 ms (1 case), 0.041 ms (32 cases): batching is almost free.
- Estimate, Part A orbits: 24 cases (2 eps x (10 K + K = inf at two ell + the point field)), 8 orbits x 20 000 steps = 160 000 RK4 steps at ~0.3 ms: **about 1 min**. Part B: 16 binaries (4 grid x 4 rules, B_acc ~ 0.8 ms a step batched, run 2130's timing) x 160 000 steps: **about 2 to 3 min**, EIH 30 s. Total under 5 min; run in the background anyway.

## Results A (computed; partA_acc.py -> partA_acc.out/.json; sweepA.py -> resA.json; analyse.py -> analyse.out). Wall time: orbits 48 s, fall 16 s (estimate was about 1 min).
### A1. Acceleration at 2000 random places (r in [0.7a, 1.3a], v ~ Kepler, random direction), ell = 0.02 a
Error from rounding alone, |a_K - a_(K = inf, same ell)| / (M/r^2); bound by hand sqrt3 (r/ell)/(K eps):

| K | K phi(a), eps = 0.01 | max | rms | mean radial | bound | eps = 0.005: max | rms |
|---|---|---|---|---|---|---|---|
| 64 | 0.3 | 0.98 | 0.95 | +0.95 (no field) | 135 | 0.99 | 0.97 |
| 256 | 1.3 | 23 | 4.1 | +0.12 | 34 | 110 | 20 |
| 1024 | 5.1 | 9.9 | 2.3 | +0.16 | 8.5 | 17 | 3.3 |
| 4096 | 20.5 | 2.5 | 0.92 | +0.06 | 2.1 | 5.3 | 1.6 |
| 2^14 | 82 | 0.75 | 0.22 | -4.6e-3 | 0.53 | 1.2 | 0.45 |
| 2^16 | 328 | 0.165 | 0.056 | +6.8e-4 | 0.13 | 0.39 | 0.11 |
| 2^18 | 1311 | 0.041 | 0.014 | -2.7e-4 | 0.033 | 0.084 | 0.028 |
| 2^20 | 5243 | 0.0101 | 0.0035 | +3.8e-5 | 0.0083 | 0.023 | 0.0072 |
| 2^22 | 20972 | 2.5e-3 | 8.7e-4 | -1.6e-5 | 2.1e-3 | 5.2e-3 | 1.7e-3 |
| 2^24 | 83886 | 6.8e-4 | 2.2e-4 | -5.0e-6 | 5.2e-4 | 1.3e-3 | 4.5e-4 |

- **The force error from integer counts falls exactly as 1/K** (a factor 4.0 per factor 4 in K from K = 4096 on), at the size of the hand bound; the mean radial error (a change of Newton's strength) falls faster. For comparison the 1PN part of the smooth acceleration is 5.0e-2 (eps = 0.01) and 2.6e-2 (eps = 0.005) of Newton: rounding is below it (rms) only from K ~ 2^18.
- Link-length bias (K = inf, ell against the point field): max 5.1e-4, rms 2.1e-4 of Newton at ell = 0.02 a; 3.2e-5 at ell = 0.005 a: scales as ell^2, size (2/3)(ell/r)^2 as said by hand (cubic anisotropy, independent of eps).

### A2. Orbits, e = 0.3, 8 orbits, 20 000 steps an orbit; adv = periastron advance per orbit (rad) over 6 pi M/(a(1 - e^2))

| K | eps = 0.01: adv/6pi | (adv - adv_inf)/6pi | sd per orbit /6pi | eps = 0.005: adv/6pi | (adv - adv_inf)/6pi |
|---|---|---|---|---|---|
| 256 | -22.8 (11 periastra in 8 orbits) | | | no periastron (no field) | |
| 1024 | -10.1 | | 13 | -45.5 | |
| 4096 | -28.6 (69 periastra: a different orbit) | | | -54.6 | |
| 2^14 | 1.52 | +0.49 | 0.32 | 0.27 | -0.74 |
| 2^16 | 1.064 | +3.6e-2 | 0.14 | 0.989 | -2.0e-2 |
| 2^18 | 1.0276 | -1.3e-3 | 1.5e-2 | 0.985 | -2.3e-2 |
| 2^20 | 1.0291 | +2.3e-4 | 2.1e-3 | 1.0098 | +1.3e-3 |
| 2^22 | 1.0289 | +4.4e-5 | 1.6e-3 | 1.0090 | +5.4e-4 |
| 2^24 | 1.0289 | +4.5e-5 | 1.4e-3 | 1.0082 | -2.7e-4 |
| inf, ell = 0.02 a | 1.0289 | 0 | 1.3e-3 | 1.0085 | 0 |
| inf, ell = 0.005 a | 1.0328 | +3.9e-3 | 8e-5 | 1.0158 | +7.3e-3 |
| point field (no links) | 1.0331 | +4.2e-3 | 5e-12 | 1.0163 | +7.8e-3 |

- The smooth point field gives 6 pi M/(a(1-e^2)) x (1 + 3.3 eps): 1.0331, 1.0163, linear extrapolation to eps -> 0: 0.9995 (the 3.3 eps is the next order with Newtonian initial data; textbook).
- **The integer reading reaches the 1PN perihelion once K phi(a) >~ 10^3 counts at the orbit** (K >~ 2^18 at eps = 0.01, 2^20 at 0.005). Below K phi(a) ~ 300 the orbit is wrong (K <= 4096: retrograde advances of -10 to -55 times 6 pi, or no field at all).
- Resolution error in the advance: 3.6e-2, 1.3e-3, 2.3e-4, 4.4e-5 of 6 pi (K = 2^16 ... 2^22, eps = 0.01): faster than 1/K at first, then about K^-1.2, down to a floor of ~5e-5 (eps = 0.01) and ~5e-4 (eps = 0.005). The floor is not rounding: with links of finite length the advance itself changes from orbit to orbit by 1.3e-3 of 6 pi (sd per orbit at K = inf; 5e-12 for the point field): the cubic anisotropy makes the advance depend on the ellipse's orientation, so two runs that drift apart in orientation differ at that level. Not chased.
- The link length gives a systematic -4.2e-3 (eps = 0.01) and -7.8e-3 (eps = 0.005) of 6 pi at ell = 0.02 a, i.e. an absolute -8.7e-4 and -8.1e-4 rad an orbit, independent of eps and 16 times smaller at ell = 0.005 a (-5.6e-5, -5.1e-5 rad): a Newtonian-order (ell/a)^2 anisotropy, about 2.1 (ell/a)^2 rad an orbit, not a 1PN effect. It is a debt of the finite link, not of the counts: relative to the 1PN advance it grows as 1/eps.

### A3. Newton's fall from rest, r0 = a to a/2 (t_N = Newton's time; the 1PN coordinate-time fall is slower)
eps = 0.01: point field 1.025843; ell = 0.02 a, K = inf 1.026014; K = 2^14 1.022307, 2^16 1.025326, 2^18 1.026222, 2^20 1.026005, 2^22 and 2^24 1.026014 (= K = inf to 7 digits); K = 1024 never reached a/2 (all links read 5 until r ~ 93: no force); 4096 0.9617.
eps = 0.005: point 1.012848; K = inf 1.013018; 2^14 1.058, 2^16 1.00997, 2^18 1.013261, 2^20 1.012936, 2^22, 2^24 1.013018-1.013019; K = 1024, 4096 never reached a/2.
Relative to the 1PN part of the fall (0.026 at eps = 0.01) the resolution error is -2.7% (2^16), +0.8% (2^18), -0.03% (2^20), 1e-5 (2^22). Newton's fall is reached to 2% from K = 2^14 (K phi ~ 80).

### A4. Energy E = N^2 dt/dtau and angular momentum L of the test body (8 orbits; in units of the binding eps/2 and of L)
- Point field: constant to 1e-13 (the integrator).
- Link reading with ell = 0.02 a, K = inf: E drifts by -2.2e-4 (eps = 0.01), +2e-6 (0.005) of the binding and swings by 5e-4; L drifts 4e-5, 5e-6. 16 times smaller at ell = 0.005 a. The eight-link slope (3/(8 ell)) sum phi_k s_k is not the gradient of the level (1/8) sum phi_k, so the read force is not conservative at O(ell^2), and the cube breaks rotations: E and L are kept only to O((ell/r)^2).
- With rounding the drifts reach that floor from K ~ 2^20 (E drift 1.4e-4 / 5.7e-4 of the binding at 2^20, eps = 0.01 / 0.005; 2.6e-2 ... 1e-1 at K <= 2^16).
- "Exactly constant as integer counts" was not testable as stated: positions and velocities are continuous here, only the field is in counts; nothing in this rule writes energy or momentum as counts.

## Results B (computed; partB_acc.py -> partB_acc.out/.json; sweepB.py -> resB_*.json; analyse.py -> analyseB.out)
### B1. Acceleration level: 400 random two-body states per eps = M/r (q in [0.2, 1], velocities (0.3 to 1.3) sqrt(eps), random directions); max |a_X - a_Y| / (m_j/r^2); slope = log2 of successive ratios (2 = eps^2 = 2PN, 1 = eps = 1PN). Rules X8 = the eight-link exact-Doppler field (run 2129 arm B2, true time-dependent geodesic) with the same field and source rule.

| pair | eps = 0.01 | 0.005 | 0.0025 | slopes |
|---|---|---|---|---|
| B-u vs B-phi | 1.69e-5 | 4.25e-6 | 1.07e-6 | 2.00, 1.99 |
| B-u vs D2 | 8.44e-3 | 4.16e-3 | 2.07e-3 | 1.02, 1.01 |
| B-phi vs D2 | 8.44e-3 | 4.16e-3 | 2.07e-3 | 1.02, 1.01 |
| B-u vs EIH | 8.44e-3 | 4.19e-3 | 2.10e-3 | 1.01, 1.00 |
| B-phi vs EIH | 8.44e-3 | 4.19e-3 | 2.10e-3 | 1.01, 1.00 |
| B-phi-N vs D2 | 3.38e-5 | 8.45e-6 | 2.11e-6 | 2.00, 2.00 |
| B-phi-N vs EIH | 3.13e-3 | 7.46e-4 | 1.73e-4 | 2.07, 2.11 |
| D2 vs EIH | 3.13e-3 | 7.45e-4 | 1.73e-4 | 2.07, 2.11 |
| B-phi-N (eight links) vs D2 | 3.43e-3 | 7.84e-4 | 1.94e-4 | 2.13, 2.02 |
| B-phi-N (eight links) vs EIH | 4.05e-3 | 1.02e-3 | 2.49e-4 | 1.98, 2.04 |
| B-phi (eight links) vs B-u (eight links) | 1.69e-5 | 4.24e-6 | 1.07e-6 | 1.99, 1.99 |

Three bodies (a test body in the static field of a heavy source m = 1 and a light one m_L, both at rest, all distances ~ 1/eps, test velocity sqrt(eps)): max |a(u adds) - a(phi adds)| / (sum of Newton's pulls):
m_L = 0.1: 5.13e-5, 1.30e-5, 3.40e-6 (slopes 1.98, 1.93); m_L = 0.5: 7.41e-5, 2.00e-5, 4.98e-6 (slopes 1.89, 2.01).
- **The fork u-adding / phi-adding is second post-Newtonian, for two bodies (through the one-body field u = m/2r against tanh(m/2r)) and for three (through the composition).** Its size is tiny: 1.7e-5 of Newton at eps = 0.01, about 0.2% of the 1PN terms.
- B-u and B-phi both miss EIH (and D2) at 1PN by the same amount: the missing source factor (8.4e-3 ~ 0.84 eps of Newton).
- B-phi-N agrees with D2 to eps^2 (3.4e-5 at eps = 0.01, the difference e^{-m_i/r} - (1 - m_i/r) plus tanh) and with EIH exactly as D2 does (3.13e-3 against 3.13e-3): **the slide -2 of the written count is the 1PN source factor.** The same holds with the eight-link exact-Doppler reading.

### B2. Orbits: M/a in {0.01, 0.005}, e = 0.3, q in {0.25, 1}, 8 orbits, 20 000 steps an orbit, RK4. Wall time: EIH 35 s, the two rule batches 140 s each in parallel (about 3 min estimated; on time).
adv = periastron advance per orbit (rad). c_eff = 2 (adv_X - adv_Bu)/(adv_D2 - adv_Bu): the source factor c that the rule acts as (advance linear in c, run 2126). D_P = secular change of EIH's 1PN momentum per orbit in units of mu v_N (run 2130's measure; 0 at q = 1 by symmetry).

| M/a | q | rule | adv | adv/EIH | adv/D2 | c_eff | D_P |
|---|---|---|---|---|---|---|---|
| 0.01 | 0.25 | EIH | 0.206441 | 1 | 0.9842 | 2.455 | 5.5e-4 |
| 0.01 | 0.25 | D2 | 0.209749 | 1.0160 | 1 | 2 | 1.23e-3 |
| 0.01 | 0.25 | B-u | 0.224284 | 1.0864 | 1.0693 | 0 | 6.02e-3 |
| 0.01 | 0.25 | B-phi | 0.224165 | 1.0859 | 1.0687 | 0.016 | 6.06e-3 |
| 0.01 | 0.25 | B-phi-N | 0.209708 | 1.0158 | 0.9998 | 2.006 | 1.12e-3 |
| 0.01 | 1 | EIH | 0.205773 | 1 | 0.9912 | 2.162 | 0 |
| 0.01 | 1 | D2 | 0.207607 | 1.0089 | 1 | 2 | 0 |
| 0.01 | 1 | B-u | 0.230310 | 1.1192 | 1.1094 | 0 | 0 |
| 0.01 | 1 | B-phi | 0.230251 | 1.1190 | 1.1091 | 0.005 | 0 |
| 0.01 | 1 | B-phi-N | 0.207664 | 1.0092 | 1.0003 | 1.995 | 0 |
| 0.005 | 0.25 | EIH | 0.103511 | 1 | 0.9927 | 2.240 | 1.40e-4 |
| 0.005 | 0.25 | D2 | 0.104273 | 1.0074 | 1 | 2 | 3.05e-4 |
| 0.005 | 0.25 | B-u | 0.110630 | 1.0688 | 1.0610 | 0 | 3.14e-3 |
| 0.005 | 0.25 | B-phi | 0.110603 | 1.0685 | 1.0607 | 0.009 | 3.15e-3 |
| 0.005 | 0.25 | B-phi-N | 0.104263 | 1.0073 | 0.9999 | 2.003 | 2.78e-4 |
| 0.005 | 1 | EIH | 0.103352 | 1 | 0.9959 | 2.085 | 0 |
| 0.005 | 1 | D2 | 0.103776 | 1.0041 | 1 | 2 | 0 |
| 0.005 | 1 | B-u | 0.113712 | 1.1002 | 1.0957 | 0 | 0 |
| 0.005 | 1 | B-phi | 0.113699 | 1.1001 | 1.0956 | 0.003 | 0 |
| 0.005 | 1 | B-phi-N | 0.103789 | 1.0042 | 1.0001 | 1.997 | 0 |

- **B-u and B-phi agree at 1PN**: their advances differ by 5e-4 (relative) at M/a = 0.01 and 2.4e-4 at 0.005 (c_eff of B-phi 0.016 -> 0.009, 0.005 -> 0.003: halving with M/a, a next-order difference, -> 0).
- **Neither matches EIH**: 1.086, 1.119 of EIH at M/a = 0.01 and 1.069, 1.100 at 0.005 (q = 0.25, 1), the size of run 2129's c = 0 cases (1.06 to 1.14), falling toward 1.06 to 1.09, not to 1.
- **B-phi-N matches D2 and so EIH at 1PN: c_eff = 2.006, 1.995 (M/a = 0.01), 2.003, 1.997 (0.005), -> 2.** Its ratio to EIH (1.016, 1.009 -> 1.007, 1.004) is D2's own, halving with M/a: the next order (EIH's own c_eff at finite M/a is 2.455 -> 2.240 and 2.162 -> 2.085, extrapolating linearly to 2.03, 2.01; run 2128 found the same at e = 0.1 and 0.5).
- **Momentum:** under B-u and under B-phi alike, EIH's 1PN momentum changes secularly at 1PN (D_P 6.0e-3 -> 3.1e-3, ~ eps^0.94): **phi-adding by itself does not keep momentum**. Under B-phi-N (and D2) the change is 2PN (1.12e-3 -> 2.8e-4, ~ eps^2.0, about 2x EIH's own 2PN truncation, as run 2130 found for D2). What keeps the 1PN momentum is the source slide, not the composition law.

## Against the predictions
- **A (coordinator): held only with a large K, and with a qualification on "1/K".** The force error from integer counts falls exactly as 1/K (A1). Newton's fall and the 1PN perihelion are reached with no fitted number once the orbit holds K phi(a) >~ 10^3 counts (K >~ 2^18 per unit rapidity at M/a = 0.01, 2^20 at 0.005), to within the link-length bias (about 2.1 (ell/a)^2 rad an orbit; -0.4% and -0.8% of 6 pi at ell = 0.02 a) and the next PN order (+3.3 eps, textbook). The resolution error in the advance falls about as K^-1.2 down to a floor set by the cube's orientation dependence. Put in: K, ell, rounding to nearest, the geodesic.
- **A at the brief's K (BRIEF.md prediction 1): failed.** At K = 64, 256, 1024 there is no usable field at M/a = 0.01 or 0.005 (K = 64: every link reads 0; 256 and 1024: a few counts, a staircase, orbits with retrograde advances of -10 to -55 times 6 pi or no periastron). As I predicted by hand before the run.
- **Momentum and energy "exactly constant as integer counts under phi-adding" (BRIEF.md 2): not testable as stated, and its physical content failed.** Nothing in these rules writes momentum as counts (positions and velocities are continuous). What was measured: the 1PN momentum is not kept at 1PN under phi-adding (B-phi = B-u to 2PN); it is kept to 2PN under B-phi-N and D2. The coordinator's expectation (the u/phi difference is 2PN-small) held: B-phi minus B-u in D_P is under 1%. In Part A the test body's E and L are kept to O((ell/r)^2), set by the link reading, not by the rounding (from K ~ 2^20).
- **B (coordinator): held in every part.** B-u and B-phi agree at 1PN (acceleration difference ~ eps^2, slopes 2.00, 1.99; three bodies 1.9 to 2.0; orbits c_eff -> 0); neither matches EIH (~ eps^1, 8.4e-3 at eps = 0.01; advance 1.07 to 1.12 of EIH); B-phi-N matches EIH, c = 2 (acceleration = D2 to eps^2; c_eff = 2.00 +- 0.006).
- **B (BRIEF.md 3, "the fork shows at 1PN for comparable masses"): failed.** It shows at 2PN only, for q = 0.25 and 1 alike. BOD-070/071's fork (which of u or phi adds) does not decide the 1PN two-body motion; the source factor does, and phi-adding does not supply it. The slide rule supplies it only through what the source writes: m_j e^{-2 phi_i(x_j)}, the clock N of CRY-1799.

## Reading (labels)
- Textbook: the 1PN periastron advance 6 pi M/(a(1-e^2)); EIH; that 1PN motion uses g_00 to O(u^2) and g_ij to O(u); the -2U^2 cross term of g_00; the series artanh(a+b) - artanh a - artanh b = ab(a+b) + ...
- Known, our reading: that u-adding and phi-adding (superposed potential against multiplied clocks N = N1 N2) are the same at 1PN and differ at 2PN; that the 1PN source factor 1 - 2u_i(x_j) is a statement about the source, not about how fields combine.
- New to us (computed): a test body reading only integer counts on eight links reaches Newton and Einstein's perihelion with force errors exactly 1/K, needing about 10^3 counts at the orbit; the finite link leaves an (ell/a)^2 Newtonian anisotropy that makes the advance depend on the ellipse's orientation (sd 1.3e-3 of 6 pi at ell = 0.02 a). The slide -2 of the written count (B-phi-N) is CRY-1797's source factor at 1PN, also on the eight-link exact-Doppler field; phi-adding alone gives c = 0.
- What this means for BOD-070/071: on this net the fork u-adding / phi-adding is a 2PN question; nothing at 1PN (motion, precession, momentum) chooses between them. It is not settled here.

## Slips
- dash.py's elapsed time is per process (each process starts its own clock); the dashboard's times are not wall times of the whole run. No result affected.
- First draft of the by-hand line on the sympy check had the sign of the N^2 difference written wrong; corrected before any run (now: N^2(u1 + u2) - N^2(tanh(phi1 + phi2)) = -4ab(a+b) t^3 (1 - 4(a+b) t)).

## Limits
- Part A: the source is at rest (test-body limit); the D^4 link weights are 1 there; the reader's velocity enters through the geodesic, not through a link weight. The counts are rounded field values at the far ends of the test body's links; how a source "writes outward" and how counts spread was not modelled (the field is evaluated, then rounded): a count field that spreads on a net (HL-65's Green function) is a further step. Only the field is in integers; positions, velocities, time are continuous. The link length ell is put in and is the larger systematic once K >~ 2^20.
- Part B: smooth field (no rounding). Self-fields left out (each body rides the others' fields), as in every rule so far; with self-fields the level N of a body's own field would renormalise its coupling at O(m/ell), which neither composition law handles. Instantaneous boosted field, no retardation; the source-acceleration term at leading order (run 2128's form; run 2129 showed it is the whole 1PN content of d_t g). Three bodies only at acceleration level, sources at rest.
- One round; e = 0.3 only for orbits; two M/a, so no extrapolation beyond "halves with M/a".
