# Run 1813: the direction of the lepton masses in the generations' three-space, and its image in space

Exploration; a lead, not a result. Exact (sympy) and mpmath arithmetic; not Lean. `.venv/bin/python sims/run1813/run.py` -> results.json, output.txt.
Masses (already in the repo, run 1728 and spine/lepton-masses.md; no network): m_e = 0.51099895069(16), m_mu = 105.6583755(23), m_tau = 1776.93(9) MeV.
Measured values are used only as a GUIDE to where to look, never as a result.

## Searched first
`registry.py find` / `seen.py`, three word sets ("Koide direction generations space", "two ninths azimuth body diagonal", "fourth copy mass prediction"):
0 records, 0 lines each. Read: spine/lepton-masses.md, dossier (sections 1, 2), row-of-seven, what-a-mass-keeps, runs 1804, 1807, 1808, 1809.
On record: the form M = 1 + (uP + conj(u)P^-1)/sqrt2 on the three copies, eigenvalues sigma_n = 1 + sqrt2 cos(delta + 2 pi n/3), Koide's Q = 2/3 for every delta (Lean, CRY-664);
the triangle's sides are the roots tau_j + tau_4 for charged leptons (CRY-853, CRY-841); 2/9 as share product (CRY-708). NOT on record: the masses as ONE direction in the
three seats' space, its image under g, the azimuth on one circle with the day and the orders, a fourth-seat value.
Reading of "triangle": the TRIANGLE IS THE THREE COPIES (seats tau_1,tau_2,tau_3 cycled by P = s_7 s_8), with sides to the fourth seat; not the storey E3.
The cos(delta + 2 pi n/3) is the eigenvalue of a circulant on the FOURIER vectors of the copies. Mode n is not seat n: the identification "sqrt m_n = component on seat n" is a put-in of this run.

## Predictions (before computing)
P1 (0.95) Measured Q - 2/3 is within errors of 0 (polar angle 45 deg to ~0.001 deg); azimuth = 2/9 rad to ~4e-4 deg.
P2 (0.9) With the tetrahedron parts, Koide's 45 deg becomes exactly arctan 2 = 63.43 deg between M_s and the line of s_1 (|M_t|^2 = |M|^2 - S^2/4, <M_t,t_4> = -S/4).
P3 (0.9) The azimuth of M_s about s_1, from the projection of s_(5-k), is exactly delta; projections of the three other body diagonals and of the cube axes fall on multiples of 60 deg, of face diagonals on 30 + 60 k.
P4 (0.6) M_s is not within 2 deg of any of the 13 special directions.
P5 (0.8) Natural angles within 2 deg of 12.73 deg are plentiful (arctan 1/4 = 14.04 etc.); none within a few sigma; the count says near misses carry no weight.
P6 (0.85) The day D = (1,0,-1) sits at 30 deg from a seat's projection; the six orders as rank vectors (permutations of (1,0,-1)) are the six face diagonals perpendicular to the axis, at 30 + 60 k; M's azimuth is 12.73 deg from a seat, 17.27 deg (or 42.73) from the nearest order/D.
P7 (0.7) x orthogonal to u gives <x,tau_4> = -S lambda, i.e. m_4 = (sum sqrt m)^2 = (3/2) sum m, about 2.67 GeV.
P8 (0.5) The equal-weight (u against t) condition gives no simple ratio.

## Results (output.txt, results.json)
- Measured (guide): polar angle of M from (1,1,1) = 44.99991 +- 0.00022 deg (Q - 2/3 = -2.2e-6 +- 5.1e-6); azimuth delta = 2/9 + (2.5 +- 6.3)e-6 rad = 12.73254 +- 0.00036 deg; amplitude 1.414209 +- 1.1e-5. Reproduces the dossier's numbers.
- Seats (exact, from the form): M = a[(1,1,1) + sqrt2 (cos(delta + 2 pi n/3))_n] makes exactly 45 deg with the cycle axis; its perpendicular part is at azimuth delta from the projection of the n = 0 seat (tau's); seat projections at 0, +-120 deg. 
  Mode order (n = 0,1,2) = (tau, e, mu). Orientation (sign of delta) is a convention.
- Tetrahedron/space (exact): with t_k (not orthonormal) |M_t|^2 = |M|^2 - S^2/4, <M_t,t_4> = -S/4: the angle to the line of s_1 is exactly arctan 2 = 63.4349 deg. g is an isometry, g(M) = M_s + (S/4) w - S tau_4: norm^2 = 15/4 (space) - 27/4 (time) + 9 (tau_4) = 6 for a = 1. So 45 deg belongs to the orthonormal seats (and to g(M) in E12); space alone sees arctan 2.
- Azimuth of M_s about s_1 from the projection of s_(5-k) (a body diagonal): exactly delta (the three t_k projections are a 120 deg triple). Projections about s_1: other body diagonals at +-120, a cube axis on each of them (0, +-120 or 60 multiples), the face diagonals perpendicular to s_1 at 30 + 60 k. So 2/9 rad = 12.732 deg sits between the 0 and 30 deg lines; not on any of the 13 special directions' azimuths. Nearest of the 13 lines to M_s itself: body diagonal s_4 at 13.69 deg (a polar angle of a different quantity; shows how cheap a near miss is), next face diagonal at 29.7 deg. No low-index direction (components <= 4) within 2 deg of M_s.
- Circle (seat frame, deg): seats 0, +120, -120; D = (1,0,-1) at 30; the six orders as rank vectors (permutations of (-1,0,1)) at +-30, +-90, +-150 (they are the six face diagonals perpendicular to the axis; xyz at -150, zyx at +30, cyclic orders at -150, -30, 90 and reversals at 30, 150, -90); M at -+12.73 from the tau seat. With generations in order (e, mu, tau) on seats 1, 2, 3 (day 1, 0, -1): M - D = -162.73 deg, i.e. 17.27 deg from -D (D.M = sqrt m_e - sqrt m_tau = -41.44); other cyclic assignments: -42.73 and +77.27. 17.27 = 30 - 12.73; 15 deg (the positivity edge pi/12, electron massless) is 2.27 deg away from 2/9 rad.
- x in span(tau_1..4) with <x,tau_k> = lambda sqrt m_k (k = 1..3): one free number c = <x,tau_4>. Without c: x = M normalised: u-weight exactly 3/8, t-weight 5/8 (Koide), not equal. 
  (a) x orthogonal to u (x in the tetrahedron space): sum_k <x,tau_k> = 0 so M_4 = -(sum sqrt m): m_4 = (sum sqrt m)^2 = (3/2) sum m = 2824.7 MeV (guide, 1.59 m_tau); x at 39.23 deg = arccos sqrt(3/5) from tau_4 and arccos(2/sqrt5) = 26.57 deg from -t_4 (exact, with Q = 2/3). 
  (b) equal weight on u and t (|<x,u>|^2 = 1/2): M_4/S = 1 +- sqrt(2/3): m_4 = 9320 MeV or 95.1 MeV (guide, same sign as the others; overall sign of x free). 95.1 vs m_mu 105.7: no match.
- Natural angles within 2 deg of 12.7324: arctan(2/9) = 12.529 (0.20 deg, 570 sigma; same number in disguise, not independent), arctan(1/4) = 14.036 (1.30), arctan(1/5) = 11.310 (1.42). Angles between index <= 2 directions: none within 2 deg. Best is 570 sigma away: no near miss is a match; delta = 2/9 rad is not algebraic (CRY-784).
- Walk (not done properly): q . grad e = 4e (e = sum q_a^2 q_b^2) so the angle of the splitting direction from q runs 0..90 deg, nothing special at 12.73; axis to body diagonal 54.74, between diagonals 109.47.

## Predictions scored
P1 held. P2 held (116.565 = 180 - 63.435). P3 held. P4 held (nearest 13.69, a different quantity). P5 held (3 arctan hits, best 570 sigma). P6 held (and D is an order: the day vector is the rank vector). P7 FAILED in the number: formula m_4 = (3/2) sum m held, my hand value 2.67 GeV was an arithmetic slip, it is 2.82 GeV. P8 FAILED: equal weight gives M_4/S = 1 +- sqrt(2/3), simple.
## Slips
Hand estimate of m_4 (above). First idea that M "lives in the seats' frame" is wrong in the exact record: sigma_n are eigenvalues on Fourier vectors, so seat = mode is an identification put in here.
## Limits
Floating point plus hand-exact angles; seat-to-mode identification put in (dihedral ambiguity: sign of delta, which seat is tau); chirality of g(t_j) = s_(5-j) in the cube frame is a convention (both tried, mirror images); fourth-seat numbers are guides from conditions chosen by me (x orthogonal to u; equal weight), not derived, and a charged lepton of 2.8 or 9.3 GeV is far below direct-search limits (from memory); the walk's natural angles were not enumerated; Lean none.
