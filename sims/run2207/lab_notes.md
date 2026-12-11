# Run 2207: one dial for the atom and the nucleus: the price of a trace, W = omega_r/omega_phi (9 Dec)

The coordinator's observation: hydrogen, the oscillator and Madelung grade one (n_r, l) lattice by n_r + l, 2n_r + l,
n_r + 2l, i.e. a radial node (a trace) costs W = 1, 2, 1/2 units of l; Bertrand's near-circular ratio sqrt(p + 2) is
1, 2, 1/2 at p = -1, 2, -7/4. Kholodenko and Kauffman (arXiv:1906.05278, title and abstract only) tie Madelung to a
modified Bertrand theorem. Tested: is there one dial W, where do the atom and the nucleus sit on it, and does the
chronon's square move along it?

Files: `predictions.md` (before computing), `run.py`, `out.txt` (32 checks, all PASS; 7 s, 178 MB peak). Exact parts
in sympy and Fractions; the Thomas-Fermi field re-solved as in run 2199; small 1D radial solves.

## Searched first
`registry.py find Bertrand` 0; `find radial angular frequency ratio` (CRY-752, gravity's
Omega_r^2/Omega_phi^2 = 1 - 6M/R; nothing on atoms); `find Woods-Saxon` (CRY-1993, CRY-1994, CRY-2011, CRY-493
parked); `find power law well exponent` (nothing on gradings); `seen.py Bertrand` 0, `Kholodenko` (only
notes/hostile-read-2026-12-09-night.md, naming Demkov-Ostrovsky, Kitagawara-Barut, Kholodenko-Kauffman),
`Thomas-Fermi` (CRY-2000, CRY-2001), `Kustaanheimo` (CRY-1986, 1987, 1990). Read: runs 2198, 2199 (notes, solver),
2200 (notes, level files), 2205 (notes, out); records CRY-1995, 1998, 1999, 2000, 2015, 2016. No record has a dial,
Bertrand's ratio, a frequency ratio for the atom or nucleus, or the zero-energy radial problem in Mercator's
coordinate as a 1D well.

## Results

### (1) R^4 = R^3 + R (proven by hand; characters checked N <= 8, dims N < 60)
$$\mathrm{Sym}^N(\mathbb R\oplus\mathbb R^3)=\bigoplus_{m=0}^{N} t^{\,N-m}\,\mathrm{Sym}^m(\mathbb R^3),\qquad \binom{N+3}{3}=\sum_{m\le N}\binom{m+2}{2}.$$
So the oscillator closure through shell N, 2 C(N+3,3) = 2, 8, 20, 40, 70, 112, 168, 240, is N holons with N - m time
quanta in shell m. **The time part of a holon** (exact): the holon is chi1 chi2^dagger; its trace is <chi2, chi1>,
the contraction of the holon's OWN two chronons, invariant under the diagonal SU(2) (l = 0); on the real form
(quaternion as 2x2) tr/2 = t = Re q, CRY-1995's time; the plain square has time part t^2 - |x|^2, space 2tx. A time
quantum is a holon whose two chronons are contracted with each other; it is not the SO(4) trace |q|^2 between two
holons (that one is t^2 + |x|^2).

Index bookkeeping (computed for k <= 5): in hydrogen's harmonic (k/2,k/2) the SO(3) part l is
|q|^k C^(l+1)_(k-l)(t/|q|) (|x|/|q|)^l Y_l, harmonic in R^4, of degree exactly n_r = k - l in t. So

| grading | a radial node is | a unit of l is | W |
|---|---|---|---|
| hydrogen n_r + l | one time index (traces removed) | one space index | 1 |
| oscillator 2 n_r + l | one space trace \|x\|^2 (two space indices); time outside the shell | one space index | 2 |
| Madelung n_r + 2l | one degree of the S^4's fifth coordinate (run 2198) | two chronon indices (x is quadratic in q) | 1/2 |

### (2) The dial (by hand, checked numerically to 1e-7)
Define $W=\omega_r/\omega_\varphi=2\pi/\Delta\varphi$ on the classical torus. EBK: near a torus E (or, at zero energy,
the coupling) depends on $W(n_r+\tfrac12)+(l+\tfrac12)$. Near circular orbits

$$W^2 = 3 + \frac{rV''}{V'} = p_F + 2,\qquad p_F = 1+\frac{d\ln|V'|}{d\ln r}$$

(Bertrand's sqrt(p + 2) with p the FORCE exponent). The brief's local exponent r d ln|V|/d ln r cannot be the dial:
on every zero-energy circular orbit it is exactly -2 (proven).

**Zero energy in Mercator's coordinate** t = ln r, u = r^(1/2) w (exact in any d with L = l + (d-2)/2):
$$w'' + \big[g\,Q(t) - L^2\big]w = 0,\quad Q = r^2U,\qquad W = \frac{\pi}{\int L\,dt/\sqrt{gQ-L^2}},\qquad W_{\rm circ}^2 = -\frac{Q''}{2Q}\Big|_{\max Q}.$$
The threshold grading of the coupling (which orbital binds first at E = 0, the neutral atom's question) is governed by
the W of the zero-energy orbits. Exact families (W the same on every orbit):
- Poschl-Teller in t, Q = (lambda/4) sech^2(mu t) (the fish-eye family): **W = mu** (Maxwell 1, the lens 1/2).
- Q = A e^{at} - B e^{2at}: **W = a** (Coulomb a = 1, the oscillator a = 2, at any E).
- Radial limit for tails e^{k1 t} inside, e^{-k2 t} outside: **W -> k1 k2/(k1 + k2)** (lens 1/2; Thomas-Fermi 2/3).

**Madelung's exact window** (Fractions): the order n + l, then n, through groups with l <= l_max, is the linear grading
W n_r + l exactly for
$$\tfrac12 < W < \frac{l_{\max}}{2l_{\max}-1}:\quad (\tfrac12,\tfrac35)\ \text{for the real table } (l\le3),\ (\tfrac12,\tfrac47)\ (l\le4),\ \to \tfrac12^{+}.$$
The lens (W = 1/2 exactly) is the degenerate edge; Madelung's "then by n" is W pushed infinitesimally above 1/2.

**Where the atom sits (Thomas-Fermi, computed in digits).** Q = x chi(x) peaks at x = 2.104, Q_max = 0.4863:
W_circ = 0.516 (p_F = -1.734, against the lens's -7/4). W rises from 0.516 (circular) to 0.662 at L^2/gQ_max = 1e-5,
toward the predicted 2/3. On each threshold torus (g_c, L = l + 1/2): 1s 0.535, 2s 0.564, ... 5s 0.601; 2p 0.524;
3d 0.521; 4f 0.520; 5g 0.519. Finite differences of sqrt(g_c): 0.521 to 0.583 (control: the lens gives 0.500 to
0.505). The thresholds' order (30 subshells, groups k <= 10) is Madelung's (run 2199), so its linear window is
Madelung's, (1/2, 4/7); that is a restatement, not a new test. **The atom sits at W = 0.52 to 0.60, just above the
lens's 1/2, high l nearest 1/2.**

**Where the nucleus sits (computed in digits).** Woods-Saxon, Pb-208-like (V0 = 50 MeV, R = 1.25 A^(1/3), a = 0.65,
no spin-orbit), 17 bound levels, order 1s 1p 1d 2s 1f 2p 1g 2d 3s 1h 2f 3p 1i 2g 3d 4s 1k: exact linear window
(2, 7/3), 0 inversions throughout; finite differences 2.0 to 2.74; classical torus W 2.05 to 2.79. Ca-40-like:
window (2, 3). Run 2200's walk (model B, R = 24, a = 2.4, D = 0.10, r_v = 0; cubic multiplets merged to 2j + 1, j
pairs spin-averaged): order 1s 1p 1d 2s 1f 2p 1g 2d 3s 1h 2f 3p, the same as Pb's; window (2, 5/2); finite
differences 2.14 to 2.60; 1d below 2s. Circular orbits of the Woods-Saxon (proven):
$$W^2 = 3 - \frac{r}{a}\tanh\frac{r-R}{2a}:\quad \sqrt3 \text{ at } r\to0 \text{ and at } r=R,\ 3.26 \text{ at } r = 5.5 \text{ fm (Pb)}.$$
**The nucleus sits at W = 2.0 to 2.7, just above the oscillator's 2; its order is the linear grading for 2 < W < 7/3.**

So both sit on one dial, each just above an exact point: the atom above the lens (1/2), the nucleus above the
oscillator (2), hydrogen at 1 between them. In the trace language: an atom's trace costs a little more than half a
unit of l, a nucleus's a little more than two.

### (3) The square (the key test; proven by hand, checked in sympy)
Zero energy, r = rho^gamma, t = gamma tau: the radial equation keeps its form with
$$Q(t)\ \to\ \gamma^2 Q(\gamma\tau),\qquad L\ \to\ \gamma L .$$
For the KS square gamma = 2 the 3D Langer value 2(l + 1/2) = 2l + 1 is exactly the 4D Langer value L4 + 1 with
L4 = 2l, for every potential; the 4D potential is U4(rho) = 4 rho^2 U(rho^2) (lens -> 4R/(rho^2 + R)^2, Maxwell's
4D fish-eye; Coulomb -> the constant 4, the coupling becomes the energy; Coulomb at E: Q4 = 4g e^{2 tau} +
4E e^{4 tau}, the 4D oscillator). Poschl-Teller mu -> 2mu. In the plane, Maxwell's index pulled back by z -> z^mu is
the mu-fish-eye exactly: **a power map z -> z^gamma multiplies W by gamma; the square doubles it, measured in each
problem's own angular unit.**

The ladder: lens (1/2) = 4D Maxwell (K = n_r + L4) on L4 = 2l, W 1/2 -> 1; hydrogen (n - 1 = n_r + l) -> 4D oscillator
(N4 = 2n_r + L4 = 2(n - 1)), W 1 -> 2. **The ladder of values 1/2 -> 1 -> 2 holds, each step one square. The chain of
maps does not compose:** the middle rung W = 1 is held by two different problems, 4D Maxwell at E = 0 (levels of
S^4 harmonics, 1, 5, 14, 30, 55 with all L4) and 3D hydrogen/3D Maxwell (n^2 = 1, 4, 9, 16, 25), joined only by
sharing W and by Fock's identification (3D Maxwell = Fock's S^3, CRY-1999); and each KS square goes 4D -> 3D, so two
of them cannot be stacked in 3D. In the plane (Levi-Civita) the squares do stack, but the same gap sits at W = 1:
Maxwell's circles and Kepler's ellipses are different problems with the same W.

### (4) The modem's two wells (by hand; numbers in digits)
- Atom: Q(t) = lambda alpha omega(phi), phi = mu t (4 alpha omega = sech^2 phi): W = mu on every orbit. phi = ln|q| =
  t/2 (run 2198's S^4 coordinate) gives 1/2; phi = t (Maxwell) gives 1. The dial is the slope of the modem's phi
  against Mercator's coordinate. GUIDE: the best sech^2 fit to TF's x chi(x) has mu_eff = 0.541 (4.6 % deviation).
- Nucleus: V = -V0 alpha((r - R)/2a) on the linear radius, bound at E < 0. In Mercator's t, Q_E = r^2 (E - V)/kappa
  is not a Poschl-Teller well; W_circ = 3.18, 3.19, 3.02 at E = -45.8, -20, -1.7 MeV (Pb). Near the edge the
  share in t is alpha((R/2a) t): slope 5.7 (Pb), 5.0 (run 2200), ten times the atom's 1/2.
- **The step from the nucleus to the atom is not the Mercator map applied to the share.** Mercator is how both are
  read: in t = ln r every radial problem is a 1D well Q_E(t) with L^2 as its energy, and W is that well's inverse
  width in units of L. The atom puts alpha omega = -(1/2) d alpha/d phi times r^-2 on ln r at E = 0 (a wide well,
  W small); the nucleus puts alpha itself on r at E < 0 (a flat bottom and a sharp edge, W large).

## Predictions: held and failed
- P1 held (all three parts).
- P2: Bertrand, the zero-energy formula, Poschl-Teller, the radial limit (0.662 at 1e-5, still rising to 2/3),
  Madelung's window, the WS circular formula, "atom just above 1/2, nucleus just above 2": held. TF circular
  W 0.516: inside 0.53 to 0.60? **MISSED** (just below; 55 % stated). TF finite differences 0.52 to 0.58, inside
  0.5 to 0.62: held. WS W_eff 2 to 3 and window about (2, 2.5): held ((2, 7/3) Pb, (2, 3) Ca, (2, 5/2) walk). The
  walk's 1d below 2s: held.
- P3 held as predicted, including the break of the chain at the middle rung.
- P4 held.
- Not predicted: the exponential-pair family W = a for every orbit (Coulomb and Hooke as one formula in Mercator's
  t); TF's threshold-torus W ordering by l (high l nearest 1/2).

## Slips
- First run: one sympy identity failed through an unsimplified Derivative; redone with a Taylor form (same claim, PASS).
- First run: the walk's levels were assigned n_r per cubic multiplet (the net splits j = 5/2 into 2 + 4); merged
  to 2j + 1, order and W came out clean. The first TF order list stopped at n_r = 6 and dropped 8s, 9s; rerun with
  complete groups to k = 10.

## Limits
- W is a semiclassical (EBK) quantity; it gives gradings, not degeneracies. Quantum gradings are exactly linear only
  for Coulomb, the oscillator and Poschl-Teller (and their squares).
- The atom is Thomas-Fermi (no exchange, run 2199's put-ins); the nucleus a Woods-Saxon without spin-orbit, its
  parameters textbook (from memory); run 2200's levels were read, not recomputed.
- Nothing here says why the atom's well has its width in ln r or the nucleus its sharp edge; the dial places them,
  it does not derive them. The holon reading (time quanta, traces) is a reading.
- Kholodenko and Kauffman, Demkov and Ostrovsky, Kitagawara and Barut: not opened. The semiclassical dial and
  Bertrand's frequency ratio are textbook; what is ours is the reading.

## NEW relative to
- CRY-1998 (the three gradings): they are the three exact values W = 1/2, 1, 2 of one classical frequency ratio, with
  Madelung's full rule the window 1/2 < W < l_max/(2 l_max - 1).
- CRY-2000 (TF gives Madelung's order): the TF atom's dial measured, W = 0.52 to 0.60.
- CRY-1993, CRY-1994, run 2200: the nucleus's dial measured, W = 2.0 to 2.7, order window (2, 7/3) (Pb), (2, 5/2) (walk).
- CRY-1990, CRY-1999 (KS square, lens -> 4D Maxwell): every zero-energy problem, not only the lens, maps by the square
  with L -> 2L, Q -> 4Q(2 tau); the square doubles W; the ladder 1/2, 1, 2 holds as values, not as one chain.
- CRY-1992, CRY-2016 (Sym^N, traces): Sym^N(R^4) = sum Sym^m(R^3) t^(N-m); the time part of a holon is the contraction
  of its own two chronons; hydrogen's n_r counts time indices, the oscillator's counts space traces.
- CRY-1995 (the time|space split): used, not changed.
