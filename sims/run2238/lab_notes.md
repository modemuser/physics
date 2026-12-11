# Run 2238: do the machine's atom's states sit on Fock's sphere?

Written 10 Dec 2026 by a sub-agent to a brief from the coordinator. Folder `sims/run2238/` (did not exist before; `ls`
checked). Uses run 2230's code (`sims/run2230/atomlib.py`, read only; its kernel table `kinf.npz`); writes only here.

## 1. Searched first

- `registry.py find Fock sphere` (145 records at half the words), `registry.py find Runge Lenz` (3),
  `registry.py find momentum space atom wavefunction` (106 at half), `seen.py Fock hyperspherical` (0 lines),
  `seen.py Runge Lenz SO4 hydrogen` (6), `seen.py momentum amplitude atom`.
- Read: CRY-1989 (run 2195: Pauli's algebra, Fock's xi_4 = tanh(ln(p0/p)) = the modem's u, a reading), CRY-1995
  (run 2197: Fock's point is a chronon's plain square read as (p0; p); u = omega - alpha = xi_4 for every direction;
  the Hopf square only gives the planar section), CRY-1990 (run 2196: KS map, Coulomb to the 4D oscillator), CRY-1997
  (the phase a square forgets is half rotation, half Runge-Lenz on Fock's sphere), CRY-1986 (one E8 under the four's
  SO(4): only n = 1, 2), CRY-1569 (run 1933: the first atom on the net, shells), CRY-2070 / CRY-2071 (run 2230:
  Schrodinger with a potential on the walk; the atom's levels to 1, 1/4, 1/9 with n^2 states); CRY-083 (Runge-Lenz
  only for the classical orbit, Reached/NewtonAndRedshift.lean); CRY-442 (parked archive, no net states).
- Found NOTHING that Fourier transforms the net's own bound states, maps them to Fock's S^3, or builds a Runge-Lenz
  operator on the net. Every Fock / SO(4) record so far is continuum algebra (sympy) plus a reading. NEW here: the
  machine's states themselves, place by place in momentum, and the SO(4) mixing of 2s and 2p on the net.

## 2. What is tested and why

Fock (1935): with p0^2 = -2ME and the stereographic point
  xi = ((p0^2 - p^2), 2 p0 p) / (p0^2 + p^2)  in S^3,
hydrogen's momentum amplitudes are phi_nlm(p) = c_n p0^{5/2} (p0^2 + p^2)^{-2} Y_{n-1,l,m}(xi). For n = 2 the four
harmonics are the four coordinates: Y(2s) prop. to -xi_4, Y(2p_i) prop. to xi_i. So the n = 2 level is the vector of
SO(4), and a turn in the (xi_4, xi_z) plane carries 2s into 2p_z. The question: do the states the machine builds
(run 2230: H = [omega(k) - m] - g K on the body-centred net, m = pi/4, M = 1, g = pi/a_B) have these amplitudes,
and does the net's 2s / 2p_z pair behave as one SO(4) multiplet (Runge-Lenz)?

## 3. Predictions (written before computing)

Coordinator's:
- C1. 1s, 2s, 2p momentum amplitudes, Fourier transformed on the net, match Fock's (p0^2 + p^2)^-2 Y forms within the
  net's grain at small p; overlaps above 0.99 at a_B = 8.
- C2. Within n = 2, 2s and 2p mix into one SO(4) multiplet: a Runge-Lenz operator built on the net connects them.
- C3. The modem's u = xi_4 at the state's momenta has the distribution Fock's harmonics give; for 1s, |Y_000|^2 on
  S^3, flat.

Mine, before computing:
- M1. C3 as stated FAILS already in the continuum, by hand: d^3p = ((p0^2 + p^2)/(2 p0))^3 dOmega_3, so
  |phi|^2 d^3p prop. to |Y|^2 (1 + xi_4) dOmega_3. Fock's harmonics are orthonormal on S^3, but hydrogen's L^2 norm
  carries the weight 1 + xi_4 = 2 p0^2/(p0^2 + p^2). On the modem 1 + u = 1 + omega - alpha = 2 omega: the probability
  on Fock's sphere is the flat measure times |Y|^2 times 2 omega. For 1s the density of chi (xi_4 = cos chi) is
  prop. to sin^2 chi (1 + cos chi), so <u> = <xi_4> = 1/4 (flat S^3 would give 0). For any n l, <xi_4> equals the
  flat-S^3 mean of xi_4^2 under |Y|^2. I predict the net reproduces the weighted law, <u>_1s = 0.25 minus the
  graininess; using p0 = 1/a_B for the net's (deeper, smaller) 1s, <u> lower by a few per cent; using the net's own
  p0 = sqrt(-2ME), within 1 per cent of 1/4.
- M2. Overlaps at a_B = 8 (L = 256): 1s with p0 = 1/a_B: 0.995 to 0.999 (the net's 1s is 6.5 per cent deeper, <r> 1.40
  a_B against 1.5; a scale mismatch of 7 per cent alone gives 0.998); with the net's own p0, above 0.999. 2p_z: above
  0.999 (level within 0.4 per cent). 2s: 0.99 to 0.997 (the box touches it: weight 8e-3 beyond 0.8 of the half box).
  The momentum-space overlap equals the position-space one (Parseval) to 1e-4.
- M3. Place by place: the ratio phi_net/phi_Fock - 1 is small at p a << 1 and grows like (p a)^2 with a cubic
  (direction-dependent) part from the net's sum p_i^4: different along 100, 110, 111 at p a ~ 0.3 and above. For 1s
  the overall scale mismatch shows as a slope in xi_4 near the poles.
- M4 (C2). On Fock's sphere the net's 2s is -xi_4 and 2p_z is xi_z to the same accuracy as M2, with the same
  coefficient (|c_2s/c_2p| = 1 within 2 per cent): a 90-degree turn in the (xi_4, xi_z) plane takes one to the other.
  A Runge-Lenz operator A_z built on the net from its own difference operators, K_z = A_z / p0: <2p_z|K_z|2s> = 1
  within 5 per cent at a_B = 8, ||K_z 1s|| below 0.1 (zero in the continuum). The net's 2s-2p split (0.0085 E_1 at
  a_B = 8, box-limited) is the measure of how far SO(4) is broken; it falls with a_B.

## 4. Method
- `solve.py aB L par k`: run 2230's sector solver (atomlib.Sector, read from `../run2230`), vectors kept in `vec/`.
  Solved: a_B = 4, 6, 8 at L = 256, sectors eee (1s, 2s) and eeo (2p_z). One solve 0.33 GB, 20 to 55 s.
  Levels reproduce run 2230: a_B = 8: 1s 1.064959, 2s 0.25945 (box-limited), 2p 0.250886 (E/E_1c).
- `fock.py aB [sampled]`: phi_net(q) = sum_x f(x) e^{-iq.x} by contracting the octant grid axis by axis (exact on the
  net; the factor (-i)^#odd dropped). Quadrature on |p| < 2 (well inside the zone; the body-centred net's reciprocal
  net is face-centred, nearest vector pi sqrt2): p = P tan(chi/2) with 96 Gauss-Legendre nodes in chi (chi is Fock's
  polar angle on S^3) times 400 Fibonacci directions. Overlaps with Fock's forms for three choices of p0: the
  continuum 1/(n a_B) ("cont"), the net's own sqrt(-2ME) ("net"), and a scan 0.90 to 1.15 times the continuum
  ("best"). On S^3: Phi = phi (p0^2 + p^2)^2 projected, with the flat measure dOmega_3 = (2p0/(p0^2+p^2))^3 d^3p, on
  the constant (n = 1) or the four coordinates xi_4, xi_x, xi_y, xi_z (n = 2). <u> = <xi_4> under |phi|^2 d^3p.
  Place by place: phi_net/phi_Fock - 1 along 100, 110, 111, 012, 001, 101 at p a = 0.02 to 1.
  CONTROL ("sampled"): hydrogen's own states sampled on the same sites through the same code: overlaps 0.99999
  (1s), 0.9999 (2s), 0.99996 (2p) at a_B = 8, S^3 shares 0.9992 to 0.9998, c_2s/c_2p = 1.0008, <u> = 0.2498, 0.4991,
  0.1663. So every departure below is the machine's state, not the transform or the quadrature.
- `tail.py`: the 1s at large momentum against the net's own prediction phi(q) -> g f(0) / (2 lam(q) (T(q) - E))
  (eigen-equation; K's symbol 1/(2 lam); T the walk's kinetic phase), and against hydrogen absolutely (phi_c = 2 phi_net,
  cell volume 4).
- `rl.py aB [sampled]`: Pauli's Runge-Lenz A_z = (p x L - L x p)_z/(2M) - alpha z/r on the full L = 256 box, every
  derivative the net's own D_i (symbol i sin q_i prod_{j != i} cos q_j: 1/8 sum over the eight hops of e_i f(x+e)),
  products symmetrised, alpha = 1/a_B; K_z = A_z/p0. 2.5 GB peak, one process at a time.

## 5. Results

### 5.1 Overlaps with Fock's forms (C1, M2)
| a_B | state | p0 = 1/(n a_B) | p0 = sqrt(-2ME_net) | best p0 (/ cont) | position-space overlap |
|---|---|---|---|---|---|
| 8 | 1s | 0.99784 | 0.99909 | 0.99963 (1.07) | 0.99786 |
| 8 | 2s | 0.99778 | 0.99908 | 0.99963 (1.04) | 0.99786 |
| 8 | 2p_z | 0.99988 | 0.99990 | 0.99992 (1.01) | 0.99993 |
| 6 | 1s | 0.99113 | 0.99622 | >= 0.99846 (scan edge 1.15) | 0.99120 |
| 6 | 2s | 0.99080 | 0.99646 | 0.99923 (1.09) | 0.99081 |
| 6 | 2p_z | 0.99993 | 0.99996 | 0.99999 (1.01) | 0.99993 |
| 4 | 1s | 0.92309 | 0.96691 | (scan edge) | |
| 4 | 2s | 0.91280 | 0.96595 | 0.97143 (1.15, edge) | |
| 4 | 2p_z | 0.99963 | 0.99981 | 0.99995 (1.02) | |
C1 HELD: above 0.99 at a_B = 8 for all three. M2 HELD for 1s (0.9978 with the continuum p0, 0.9991 with the net's own),
for 2p_z (0.9999); 2s better than I predicted (0.9978, not 0.99 to 0.997). Momentum and position overlaps agree to
3e-5 (Parseval). 1 - overlap for s states falls as a_B^-4.9 (6 -> 8), i.e. as the square of the level's a_B^-2 shift:
a scale mismatch. The best p0 of the 1s is 1.07/a_B, which is the ratio of radii <r>_H/<r>_net = 1.5/1.397 = 1.074,
not the energy's sqrt(1.065) = 1.032: the net's 1s is more compact than its own energy says (below).

### 5.2 Place by place, against p a (M3)
1s, absolutely against hydrogen (no fitted scale; out_tail.txt): phi_net/phi_H at a_B = 8:
| p a | p/p0 | 100 | 111 |
|---|---|---|---|
| 0.1 | 0.8 | 0.990 | 0.991 |
| 0.2 | 1.6 | 1.086 | 1.091 |
| 0.3 | 2.4 | 1.174 | 1.188 |
| 0.5 | 4.0 | 1.360 | 1.412 |
| 1.0 | 8.0 | 2.02 | 2.37 |
The departure is not (p a)^2 with a small coefficient: the net's 1s carries too much high momentum. Its source is one
place: the amplitude at the source site is f(0)/f_H(0) = 2.71, 1.74, 1.44 at a_B = 4, 6, 8 (hydrogen 1), the s
states' contact spike (CRY-2071's contact constant at work). Its image in momentum is the net's own tail
phi -> g f(0)/(2 lam (T - E)): net/tail = 0.96 to 1.00 at p a = 1 (a_B = 8), 0.93 to 0.99 (a_B = 6). So the
high-momentum residual is DERIVED: the contact value times the kernel's symbol 1/(2 lam) over the walk's kinetic
phase T. The cubic part (100 against 111) is 0.5 per cent at p a = 0.2, 4 per cent at 0.5, 17 per cent at 1: the
sum p_i^4 of the net's Laplacian and walk, as M3 said; M3's "(p a)^2 overall" FAILED for s states (the contact tail
dominates). 2p_z (no contact): ratio - 1 along 111 = +0.009, +0.035, +0.069, +0.158 at p a = 0.1, 0.2, 0.3, 0.5
(scale fixed by least squares), about 0.6 to 0.9 times (p a)^2.
Box: along the axes (100 for 2s, 001 for 2p_z) at a_B = 6 and 8 the ratio runs away (-26 at p a = 1): the box face
of a box-limited state, seen in momentum only along the face's normal. At a_B = 4, where the 2s is inside its box
(edge 8e-9), 100 agrees with the other directions. An artefact of the box, not of the net.
On Fock's sphere: the excess sits at p >> p0, i.e. at the south pole xi_4 = u -> -1.

### 5.3 The distribution of the modem's u (C3, M1)
By hand (exact, continuum): |phi|^2 d^3p = |Y|^2 (1 + xi_4) dOmega_3 x const, so <xi_4> = flat-S^3 mean of xi_4^2
under |Y|^2: 1/4 (1s), 1/2 (2s), 1/6 (2p). On the modem 1 + u = 2 omega. Fock's forms through the code: 0.25000,
0.50000, 0.16667. C3 as stated (flat on S^3, which would give <u> = 0) FAILED; M1's restatement HELD in the
continuum and on the control. The machine's states (a_B = 8; p0 cont / net / best):
1s 0.197 / 0.220 / 0.247; 2s 0.490 / 0.499 / 0.509; 2p_z 0.160 / 0.162 / 0.169 (a_B = 6: 1s 0.139 / 0.188 / 0.244).
M1's "within 1 per cent of 1/4 with the net's own p0" FAILED for 1s (0.220, 12 per cent low; the contact tail at
u -> -1 pulls the mean down); it holds within 1 per cent with the best p0 and for 2s, and within 3 per cent for 2p.
S^3 shares (the part of the S^3 norm, which weights |phi|^2 by p0^2 + p^2, in the level's harmonics), a_B = 8:
1s 0.973 / 0.979 / 0.983; 2s 0.980 / 0.984 / 0.987; 2p_z 0.9996 / 0.9996 / 0.9997 (control 0.9992 to 0.9998).

### 5.4 One SO(4) multiplet: Runge-Lenz on the net (C2, M4)
| a_B | <2p_z|K_z|2s> (p0 cont) | (p0 net) | share of K_z 2s in 2p_z | ||K_z 1s||^2 | <1s|K_z|2p_z> |
|---|---|---|---|---|---|
| 4 | 0.916 | 0.856 | 0.861 | 0.057 | 0.125 |
| 6 | 0.989 | 0.969 | 0.984 | 0.0072 | 0.051 |
| 8 | 0.997 | 0.987 | 0.992 | 0.0019 | 0.026 |
| control 4 / 6 / 8 | 0.994 / 0.997 / 0.9986 | | 0.994 / 0.998 / 0.996 | 0.010 / 0.0041 / 0.0020 | -0.014 / -0.007 / -0.004 |
(hydrogen: 1, 1, 0, 0; signs are the eigenvectors' arbitrary signs, given as magnitudes for <2p|K|2s>.) C2 HELD and
M4's operator part HELD: the net's own Runge-Lenz turns the machine's 2s into its 2p_z with 0.997 of hydrogen's
element at a_B = 8, 99.2 per cent of the image inside 2p_z; the 1s is annihilated as well as sampled hydrogen is
(0.0019 against 0.0020): at a_B = 8 the 1s is an SO(4) singlet to the operator's own grain. Hermiticity: <2s|K|2p> =
<2p|K|2s> to all digits. The net's own breaking, 1 - |<2p|K|2s>| minus the control's: 0.078, 0.0078, 0.0017 at
a_B = 4, 6, 8 (falls as a_B^-5.7 then a_B^-5.3, faster than the 2s-2p split: roughly its square).
On S^3 (M4's sphere part): with one p0 = 1/(2 a_B) for both, the 2s is -xi_4 and 2p_z is xi_z (shares 0.980,
0.9996), coefficients equal to 2.4 per cent at a_B = 8 (4.5 per cent at 6, 4.2 at 4; control 0.08 per cent).
M4's "within 2 per cent" FAILED narrowly at a_B = 8; with each state's own p0 the coefficients differ more (6 to 9
per cent): one multiplet needs one sphere, and the net's 2s and 2p have slightly different radii (2s-2p split).

## 6. Slips
- `fock.py` was first run from the run folder with a relative `.venv` path: the outputs were empty error files,
  rerun with the absolute path. The 1s and 2s position overlaps at a_B = 8 agree to 6 digits (0.997863 and
  0.997863): checked by hand, a coincidence (they differ in the 7th digit and at a_B = 6).
- The p0 scan stops at 1.15: at a_B = 4 and the 1s at 6 the best sits on the edge; those "best" values are bounds.

## 7. Limits
- Two parity sectors only (s, p_z); the 2p_x, 2p_y follow by the cube's turns; n = 3 not done (3s box-limited).
- a_B <= 8 at L = 256 (the 2s, 2p at a_B = 6, 8 are box-limited; their axis directions carry the box face).
- The Runge-Lenz operator is the continuum form written with the net's differences and the continuum 1/r tail
  (alpha = g/pi), not derived from the net's kernel; its own grain is measured by the control.
- What is NOT shown: that the machine forces SO(4) beyond the limit, or that the modem's sphere is Fock's sphere
  as one object; here the net's states are shown to sit on Fock's sphere, read by the map CRY-1995 gives the modem.

## 8. What is new relative to earlier records
CRY-1989 / CRY-1995 had u = xi_4 for continuum hydrogen as an identity plus a reading; CRY-2071 had the machine's
levels. NEW: the machine's own states, Fourier transformed on the net, are Fock's forms on S^3 (overlaps 0.998 to
0.9999 at a_B = 8, the residual derived as the contact spike times the net's symbols), the net's Runge-Lenz joins
its 2s and 2p_z into one SO(4) multiplet (0.997), and hydrogen's probability on Fock's sphere is |Y|^2 times 2 omega
(by hand; on the net within 1 to 3 per cent at the best sphere).

## 9. A sentence for the papers' atom paragraphs (lab notes only)
"Fourier transformed on the net, the machine's own 1s, 2s and 2p states are Fock's hyperspherical harmonics on the
three-sphere to overlaps of 0.998 to 0.9999 at a Bohr radius of eight links, and the net's own Runge-Lenz operator
turns its 2s into its 2p with 0.997 of hydrogen's matrix element: the n^2 multiplets are SO(4) multiplets on Fock's
sphere, whose fourth coordinate is the modem's u = omega - alpha; the probability on that sphere is |Y|^2 times
2 omega."
