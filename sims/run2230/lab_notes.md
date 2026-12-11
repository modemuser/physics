# Run 2230: Schrödinger with a potential on the walk, and the atom built by the machine (H-133, H-134)

Written 10 Dec 2026 by a sub-agent to a brief. Folder `sims/run2230/` (empty before). Nothing outside it touched.

## 1. Searched first

- `registry.py find schrodinger potential walk` (69 hits at half the words), `registry.py find hydrogen fine structure`
  (63), `seen.py Schrodinger potential envelope`, `seen.py Lyman Balmer ratio`.
- Read in full: CRY-090 / CRY-741 (the free equation on the E12 four-link walk in Lean, mass 4 nu, remainder
  |p|^4/(8 nu^3) + ...; no potential), CRY-168 (the walk's departure from Lorentz's shell, omega^2 = nu^2 + |p|^2 +
  Delta_4), CRY-1569 (run 1933: the first atom, H = [omega(k) - m] - g K on the body-centred net, levels, shells),
  CRY-1706 (run 1971: states sorted by the mirrors, <2p_z|z|1s> = 0.412 a_B), CRY-1978 (run 2187: 16-component step,
  p split by spin), CRY-1583 (the step's identities N = (1-u)/(1+u), psi^2 = (1+u)^2), CRY-1990 (KS map), CRY-1204
  (kernel 1/(pi r) on the body-centred net). Old map, citable, not copied: QUA-011 to QUA-014 (Schrödinger in any field
  with a remainder; slope -(2 tan m - m)), BOD-026 (inertial mass tan m), BOD-053 (weight over inertia 2 - m cot m),
  QUA-079 (two dictionaries of the mass angle).
- Found nothing on the new map that states Schrödinger WITH a potential on the body-centred walk, nor any continuum
  extrapolation of the atom's level and line ratios, nor any dipole element against the textbook value, nor fine
  structure against Dirac's alpha^2 R / 16.

## 2. What is tested and why

(1) The walk's own one-tick step on the body-centred net, cos(omega) = cos m * cx cy cz (CRY-623/726; the step used by
CRY-1569), with a potential applied as a phase per tick (way V of CRY-1978) or as a clock N = (1-u)/(1+u) (CRY-1583): is
the slow envelope's equation exactly Schrödinger's with the net's own Laplacian, and what is the remainder, bounded in
the state's own differences? Exact algebra in sympy; numbers to confirm on the atom's own states.

(2) The atom: the continuum limit (Bohr radius a_B -> infinity in links) of the level ratios E_n/E_1 for n = 1..4 and of
the Lyman and Balmer ratios, with the error and its scaling; the dipole <2p|z|1s> against 128 sqrt2/243 a_B.

(3) Fine structure (H-134): as far as memory and time allow.

## 3. Predictions (written before computing)

From the brief (the coordinator's):
- P1. M = tan m (at m = pi/4, M = 1), V = -g K exactly at leading order, remainder of order (the state's second
  difference)^2 and the mass angle's change.
- P2. Level ratios converge to 1/n^2 with error ~ 1/a_B^2 for l > 0 and slower for s states (contact term: K(0) finite);
  degeneracies exact only in the limit (d splits E_g + T_2g).
- P3. Line ratios 3/4 and 5/9 to better than 0.1 per cent by a_B = 12.
- P4. Fine structure scales as g^2 (relative to the level) with j = 1/2 below j = 3/2; ratio to Dirac's of order one
  but not one.

Mine, added before computing:
- P5. The kinetic part is EXACTLY a function of the net's own Laplacian, T = F(-Delta_net/2), F(l) = arccos(cos m (1 -
  l)) - m, and the second-order term of F is exactly the relativistic -p^4/(8 M^3) with M = tan m and c = 1 (one link a
  tick); a global bound |F(l) - l cot m| <= (cot^3 m / 2) l^2 for all l in [0, 2].
- P6. The kernel K is (-Delta_net)^-1 of the same Laplacian (so K(0) - K(nn) = 1/2 is Poisson at the origin, exactly).
- P7. In the clock reading V = m (N - 1) = -2 m u/(1 + u): the weight is the rest phase m, the inertia tan m; equal fall
  only to order m^2 (ratio m cot m). This differs from the old map's 2 - m cot m (BOD-053) because the dictionary
  differs (QUA-079).
- P8. The 1s ratio is the slowest to converge (CRY-1569: +50, 14, 6.5 per cent); extrapolated in 1/a_B^2 it reaches 1
  within ~1 per cent; 2p, 3d within 0.1 per cent.
- P9. <2p_z|z|1s> -> 0.7449 a_B (textbook, normalised states). CRY-1706's 0.412 a_B at a_B = 4: a deeper, smaller 1s
  (shifted by 50 per cent) shrinks the overlap; it is the same normalisation (unit vectors on the sites), only grainy.
  I predict 0.6 to 0.7 at a_B = 8 and the limit within 2 per cent of 0.7449.

Added during the run, before the computations they score (written after part 1 and after re-reading CRY-1978's numbers):
- P10. Re-reading CRY-1978's ten splittings against Dirac's EXACT levels (M = tan m, alpha = 1/(a_B tan m)) gave, for
  way V, walk/Dirac = 2.20, 2.29, 2.20 (m = pi/4, a_B = 2, 3, 4), 1.47 (m = 0.5), 5.68 (m = 1.1), i.e.
  (walk/Dirac) cos^2 m = 1.10 to 1.17 in all five. Prediction for the new run at m = 0.4, a_B = 6: walk/Dirac = 1.1 to
  1.2 times sec^2(0.4) = 1.18, so 1.30 to 1.40.
- P11. The 3p split over the 2p split at a_B = 2, m = pi/4: Dirac's exact ratio at alpha = 0.5 is 0.2977 (8/27 =
  0.2963); I predict the walk within 15 per cent of it (0.25 to 0.34), the box and the cut permitting.
- P12. The contact constant C of the net (contact.py) gives the s states' first-order deepening
  delta_ns ~ [kinetic + 2C/n] / a_B^2; the fitted 1s coefficient should match it within 30 per cent.

## 4. Part 1: Schrödinger's equation with a potential on the walk (part1_schrodinger.py, out_part1.txt)

### 4.1 Set-up
The walk of CRY-623/726 on the body-centred net (sites $x\in\mathbb Z^3$, $x_1\equiv x_2\equiv x_3 \pmod 2$, eight
hops $e\in\{\pm1\}^3$): one tick multiplies the positive band by $e^{-i\omega(q)}$ with
$$\cos\omega(q) = \cos m\;\cos q_x\cos q_y\cos q_z .$$
The net's own Laplacian and its symbol (exact, sympy):
$$(\Delta_{\rm net} f)(x)=\tfrac14\sum_{e\in\{\pm1\}^3}\big(f(x+e)-f(x)\big),\qquad
\widehat{\Delta_{\rm net}}(q) = -2\lambda(q),\quad \lambda = 1-\cos q_x\cos q_y\cos q_z\in[0,2].$$
Small $q$: $-2\lambda = -q^2 + \tfrac1{12}\sum_i q_i^4 + \tfrac12\sum_{i<j}q_i^2q_j^2 + O(q^6)$, so
$\Delta_{\rm net} = \Delta + \tfrac1{12}\sum_i\partial_i^4 + \tfrac12\sum_{i<j}\partial_i^2\partial_j^2 + \dots$ (the net's graininess).
The envelope $\varphi(t) = e^{imt}\psi(t)$, with a potential $V$ applied as a phase per tick (way V of CRY-1978):
$$\varphi(t+1) = U\varphi(t),\qquad U = e^{-iV}\,e^{-iT},\qquad T = \omega - m .$$
Assumed: the state lies in the walk's positive band (one sign of $\omega$; no pairs), as in CRY-1569.

### 4.2 The kinetic term is exactly a function of the net's Laplacian (by hand, checked in sympy)
$$T = F(\lambda),\qquad F(\ell) = \arccos\!\big(\cos m\,(1-\ell)\big) - m,$$
$$F(\ell) = \cot m\;\ell \;-\; \tfrac12\cot^3\! m\;\ell^2 \;+\; \frac{(\cos 2m+2)\cos^3 m}{6\sin^5 m}\,\ell^3+\dots$$
With $p^2 \leftrightarrow 2\lambda = -\Delta_{\rm net}$ and $M=\tan m$ this is
$$T = \frac{p^2}{2M} - \frac{p^4}{8M^3} + \Big(\frac1{16M^5}+\frac1{48M^3}\Big)p^6+\dots,\qquad
\sqrt{M^2+p^2}-M = \frac{p^2}{2M} - \frac{p^4}{8M^3} + \frac{p^6}{16M^5}-\dots$$
The first two terms are EXACTLY those of a relativistic particle of mass $M=\tan m$ with $c=1$ (one link a tick); the
walk leaves Lorentz's shell first at $p^6$, by $p^6/(48M^3)$. The rest phase per tick is $m$, the inertia $\tan m$
(BOD-026 on the old map; here on the body-centred walk, as a function of the net's Laplacian, with a global bound).
Global bounds, for every $\ell\in[0,2]$ and $0<m<\pi/2$: $F'(\ell)=\cos m/\sin(m+F)$,
$F''(\ell) = -\cos^2 m\cos(m+F)/\sin^3(m+F)$, and $m+F$ runs over $[m,\pi-m]$, so
$$0\le F(\ell)\le \ell\cot m,\qquad |F(\ell)-\ell\cot m|\le \tfrac12\cot^3 m\;\ell^2 ,$$
equality in the limit $\ell\to0$ (checked on a grid $m\in[0.05,1.5]$, $\ell\in[0,2]$: worst ratio 0.99983).

### 4.3 The potential: the same Laplacian's Green's function
CRY-1569's kernel is $K = (-\Delta_{\rm net})^{-1}\delta_0$ (symbol $1/(2\lambda)$). Poisson at the origin:
$(-\Delta_{\rm net}K)(0) = \tfrac14\cdot 8\,(K(0)-K(nn)) = 1$, so $K(0)-K(nn)=\tfrac12$ EXACTLY (the eight neighbours are
equal by the net's symmetry); recomputed: $K(0)=0.6966027$ against $G_0/2 = 0.6966020$, $K(nn)=0.1966027$.
Far away $K\to 1/(\pi r)$ (CRY-1204), so $V=-gK \to -\alpha/r$ with $\alpha = g/\pi$. One Laplacian supplies the
kinetic term and the potential: $-\Delta_{\rm net}V = -g\,\delta_0$, harmonic off the source in the net's own sense.

### 4.4 The theorem (proven by hand; Lean draft in section 8; numbers in 4.6)
$$i\big(\varphi(t+1)-\varphi(t)\big) = -\frac{1}{2M}\Delta_{\rm net}\varphi + V\varphi + R,\qquad M=\tan m,$$
for every state $\varphi$ and every $\chi$ (norms over the net, $D=\Delta_{\rm net}$, $V$ any real potential):
$$\text{strong:}\quad \|R\| \le \frac{\|D^2\varphi\|}{8M^3} + \frac{\|D^2\varphi\|}{8M^2} + \frac{\sup|V|\,\|D\varphi\|}{2M} + \frac{\|V^2\varphi\|}{2},$$
$$\text{weak:}\quad |\langle\chi,R\rangle| \le \|D\chi\|\,\|D\varphi\|\Big(\frac1{8M^3}+\frac1{8M^2}\Big) + \frac{\|V\chi\|\,\|D\varphi\|}{2M} + \frac{\|V\chi\|\,\|V\varphi\|}{2}.$$
Proof: $e^{-iV}e^{-iT}-1+i(T+V) = (e^{-iV}-1)(e^{-iT}-1) + (e^{-iV}-1+iV) + (e^{-iT}-1+iT)$; then
$|e^{-ix}-1|\le|x|$, $|e^{-ix}-1+ix|\le x^2/2$, $0\le T\le \lambda\cot m = -D/(2M)$, and $T + D/(2M) = F(\lambda)-\lambda\cot m$
bounded by 4.2; every piece is a function of $\lambda$ (diagonal in Fourier) or of the site (diagonal in space);
Cauchy–Schwarz for the weak form. The $1/(8M^3)$ term is the relativistic $p^4/8M^3$; the $1/(8M^2)$ term is the second
difference in time (the tick); the two $V$ terms are the tick's ordering of $V$ and $T$ (Trotter).
For the atom $V=-gK$: $\sup|V| = gK(0)$ is finite because the net's kernel is finite at the source.

What this means for the atom:
- Hydrogen's s and p states carry the $1/r$ cusp ($\Delta^2\varphi\sim r^{l-3}$ near the source), so $\|D^2\varphi\|$ is
  set by the net's cut-off and the STRONG remainder shrinks only slowly for them. The WEAK form needs only $\|D\varphi\|$
  and $\|V\varphi\|$, both of hydrogen's size, so the levels (matrix elements) carry a remainder of relative order
  $1/a_B^2 = (M\alpha)^2$.
- The strong form's Trotter term $\sup|V|\,\|D\varphi\|/2M$ is of relative order $g\sim\alpha$ (the well is $gK(0)$ deep
  at one site): even smooth packets see $|R|/|{\rm lead}|$ fall only like $a_B^{-1}$ to $a_B^{-2}$.

### 4.5 The clock reading (CRY-1583), exact algebra
If the field acts as the modem's clock $N=(1-u)/(1+u)$, the phase per tick is $N\omega$ and the envelope's generator is
$N\omega - m = m(N-1) + NT$ with
$$m(N-1) = -\frac{2mu}{1+u} = -2mu + 2mu^2 - \dots,\qquad N-1 = -2u+O(u^2)\quad(\text{Newton's }\Phi\text{, the lapse}).$$
So $V = m\,\Phi$ to first order; $(N-1)T$ and $2mu^2$ go into $R$ ($\|(N-1)T\varphi\|\le \sup|N-1|\,\|D\varphi\|/2M$).
The WEIGHT is the rest phase $m$, the INERTIA $\tan m$: free fall at $m\cot m = 1 - m^2/3 - m^4/45-\dots$ of Newton's.
A reading: which dictionary the clock uses is not forced (QUA-079); the old map's gave $2 - m\cot m$ (BOD-053, QUA-014).
With $u=\kappa K$ (harmonic, a point source) $V = -2m\kappa K + O(K^2)$: the atom's kernel again, with $g = 2m\kappa$.

### 4.6 Numbers (L = 256 periodic box, sector solver; m = pi/4, M = 1; V = -gK, g = pi/a_B; out_part1.txt)
The one-tick step applied by DCT to hydrogen-shaped states sampled on the net (a Gaussian of width a_B; 1s, 2s, 2p_z
shapes of Bohr radius a_B); R computed directly and compared with the two bounds.

| state | a_B | strong \|R\| / bound | \|R\|/\|lead\| | weak \|<phi,R>\| / bound | \|<phi,R>\|/\|<phi,lead>\| |
|---|---|---|---|---|---|
| Gaussian | 4, 6, 8 | 0.21, 0.21, 0.20 | 0.202, 0.126, 0.088 | 0.16, 0.17, 0.17 | 8.3e-2, 4.0e-2, 2.3e-2 |
| 1s | 4, 6, 8 | 0.14, 0.17, 0.19 | 0.330, 0.318, 0.304 | 0.10, 0.10, 0.11 | 4.4e-2, 2.1e-2, 1.3e-2 |
| 2s | 4, 6, 8 | 0.13, 0.16, 0.18 | 0.396, 0.399, 0.392 | 0.10, 0.12, 0.13 | 2.7e-2, 1.4e-2, 8.9e-3 |
| 2p_z | 4, 6, 8 | 0.14, 0.16, 0.33* | 0.059, 0.043, 0.25* | 0.14, 0.14, 0.15 | 9.1e-3, 4.2e-3, 2.8e-3 |

Scaling 6 -> 8: weak relative remainder $a_B^{-1.88}$ (Gaussian), $a_B^{-1.69}$ (1s), $a_B^{-1.65}$ (2s), $a_B^{-1.40}$ (2p,
box-touched; 4 -> 6: $a_B^{-1.89}$); strong: $a_B^{-1.25}$ (Gaussian), $a_B^{-0.15}$ (1s), $a_B^{-0.06}$ (2s).
*2p_z at a_B = 8 on L = 256 touches the box (z e^{-r/2a_B} is 4 per cent of its peak at the wall; the odd sector forces
a node there): box-limited, not the walk. Every bound holds, with room 3 to 10.

## 5. Part 2: the atom built by the machine (H-133)

### 5.1 How (part2_atom.py, atomlib.py, analyse.py; out_batch1-3.txt, res/, out_levels.txt, levels.json)
CRY-1569's atom unchanged: $H = [\omega(k) - m] - gK$ on the body-centred net, $m=\pi/4$ ($M=\tan m=1$),
$g = \pi/(M a_B)$, $K$ the net's kernel (rebuilt: kinf.npz, $K(0)=0.6966027$, $K(0)-K(nn)=1/2$). Continuum hydrogen with
these: $V\to-\alpha/r$, $\alpha=g/\pi=1/(Ma_B)$, $E_n^{\rm hyd} = -M\alpha^2/(2n^2) = -1/(2Ma_B^2n^2)$; every level is given
as $E/E_{1c}$, $E_{1c}=-1/(2Ma_B^2)$. NEW in method: the three mirrors of the net (CRY-1706) commute with $H$, so each
parity sector (eee: s, d_Eg; eeo: p_z, f; ooe: d_xy; ooo: f_xyz) is solved alone on the octant with DCT-I/DST-I along
each axis: exact for that sector, eight times less memory; checked against the full box (run 1933's code path) to
1e-15 at a_B = 4, L = 48 (test_sector.py), and it reproduces run 1933's 1s 1.50131, 2s 0.31900, 2p 0.25369 at a_B = 4.
Boxes up to L = 448 (2.85 million sites per sector). A level is trusted where its weight beyond 0.8 of the half box is
below 5e-3 (at a_B = 4 a weight of 3.4e-3 moved the 2p by 1.4e-4 of itself, L = 128 against 256).

### 5.2 Levels ($E/E_{1c}$; hydrogen 1, 1/4, 1/9, 1/16)
| a_B | L | 1s | 2s | 2p | 3s | 3p | 3d E_g | 3d T_2g |
|---|---|---|---|---|---|---|---|---|
| 3 | 256 | 2.26974 | 0.41993 | 0.25670 | 0.15765 | 0.11397 | 0.11199 | 0.11221 |
| 4 | 320 | 1.50131 | 0.31899 | 0.25372 | 0.13132 | 0.11269 | 0.11161 | 0.11172 |
| 5 | 384 | 1.23689 | 0.28311 | 0.25237 | 0.12107 | 0.11211 | 0.11144 | 0.11150 |
| 6 | 192 | 1.13783 | 0.2696 (box) | 0.25161 | | | | |
| 8 | 256 | 1.06496 | 0.2595 (box) | 0.25089 | | | | |
| 10 | 320 | 1.03827 | 0.2557 (box) | 0.25055 | | | | |
| 12 | 384 | 1.02538 | 0.2538 (box) | 0.25037 | | | | |
| 16 | 448 | 1.01362 | 0.2526 (box) | 0.25004 (box) | | | | |
| 24 | 384 | 1.00586 | | | | | | |
| 32 | 448 | 1.00332 | | | | | | |
n = 4 (box-limited at every a_B reached; best boxes a_B = 3, L = 256 and a_B = 5, L = 384): 4p 0.0628 to 0.0638,
4d (E_g) 0.0632, 4d (T_2g) 0.0626 to 0.0631, 4f 0.0624 to 0.0628 (three cubic pieces A_2u + T_1u + T_2u), 4s 0.0671
(a_B = 5, s-shifted): all l > 0 states of n = 4 within 1.1 per cent of 1/16, the box moving them by up to 3e-3 of
themselves.

Counts: every level of hydrogen found with its full count, split only by the net: n = 1: 1; n = 2: 1 + 3; n = 3:
1 + 3 + (2 + 3) = 9; n = 4: 1 + 3 + (2 + 3) + (1 + 3 + 3) = 16 (sectors and their multiplicities). The splittings
(2s-2p, E_g-T_2g, the three f pieces) all fall with a_B: the d split is (0.088 - 0.072)/a_B^2 of the level.

### 5.3 The continuum limit, and the graininess DERIVED (contact.py, out_contact.txt)
Fits $E/E_{1c} = r_\infty + c/a_B^2\,(+d/a_B^3)$ (spread over fit forms = error):
$$1s:\ 0.9998\pm0.0011\ (a_B\ 10\text{–}32),\qquad 2p:\ 0.25000\pm0.00010,\qquad 3p:\ 0.11106\pm0.00009,$$
$$3d\,(E_g):\ 0.111122\pm0.00001,\qquad 3d\,(T_{2g}):\ 0.11109\pm0.00001\qquad(\text{hydrogen }1,\ 1/4,\ 1/9).$$
The deviation from hydrogen falls as $a_B^{-2}$ for every state once $a_B$ is large enough: 2p $a_B^{-2.02}$ (4 -> 5),
3p $a_B^{-2.04}$, 3d $a_B^{-1.94}$ and $a_B^{-2.07}$, 1s $a_B^{-1.97}$ (24 -> 32). The s states are pre-asymptotic
below $a_B\approx10$ (effective exponent 3.2 to 3.4 at $a_B=4$ -> 5) because their graininess coefficient is large.

The coefficient is derived to first order from part 1, with no fit: the walk's $T = p^2/2M - p^4/8M^3$ and the net's
$-\Delta_{\rm net} = p^2 - \frac1{12}\sum p_i^4 - \frac12\sum_{i<j}p_i^2p_j^2$ (angle-averaged $p^2 - \frac3{20}p^4$) give
$\delta T = -(\frac{3}{40M}+\frac1{8M^3})\,p^4$, and for s states the net's kernel adds a contact term
$\delta V = -gC\,|\psi(0)|^2$ with the net's contact constant
$$C = \lim_{\Lambda\to\infty}\Big[4\sum_{\rm sites}K(x)\,e^{-r^2/\Lambda^2} - 2\Lambda^2\Big] = 0.607\pm0.005 .$$
With hydrogen's $\langle p^4\rangle = (4n/(l+\frac12)-3)/(n^4a_B^4)$ and $|\psi(0)|^2 = 1/(\pi n^3 a_B^3)$, the relative
deepening is $\delta_{nl} = c_{nl}/a_B^2$ with
| state | first order $c_{nl}$ | measured $\delta\,a_B^2$ |
|---|---|---|
| 1s | $2 + 2C = 3.21$ | 3.83, 3.65, 3.49, 3.38, 3.40 at a_B = 10, 12, 16, 24, 32 (fit $c=2.96$, $d=8.6$) |
| 2p | $7/30 = 0.233$ | 0.241, 0.238, 0.237 at a_B = 3, 4, 5 (larger a_B: box-biased low) |
| 3p | $2/9 = 0.222$ | 0.232, 0.227, 0.226 |
| 3d | $0.080$ (average) | E_g 0.071 to 0.073, T_2g 0.087 to 0.089; weighted mean 0.082 |
| 2s | $1.3 + C = 1.91$ | 4.4, 3.3 at a_B = 4, 5; 2.4 to 2.7 at 8 to 16 (box-limited, an under-estimate) |
So the net's graininess is the walk's own relativistic $p^4$ term plus the net's Laplacian plus, for s states, the
kernel's finite value at the source: all three are the machine's, none is fitted. (The cubic split of d is the
$\sum p_i^4$ anisotropy, not averaged.)

### 5.4 Lines
| a_B | Lyman alpha / Lyman limit $= 1 - E_{2p}/E_{1s}$ | Balmer alpha / Balmer limit $= 1 - E_{3d}/E_{2p}$ |
|---|---|---|
| 3 | 0.88690 | 0.56372 |
| 4 | 0.83100 | 0.56011 |
| 5 | 0.79596 | 0.55845 |
| 6 | 0.77887 | |
| 8 | 0.76442 | |
| 10 | 0.75868 | |
| 12 | 0.75583 | (0.5560 from the first-order coefficients) |
| limit | $0.7500\pm0.0003$ | $0.5554\pm0.0002$ |
| hydrogen | 3/4 | 5/9 = 0.55556 |
The Lyman ratio is slow because the 1s carries the large s-state graininess: $1 - E_{2p}/E_{1s} - \frac34 \approx
\frac14(c_{1s}-c_{2p})/a_B^2 = 0.75/a_B^2$ at first order (0.0052 at a_B = 12; measured 0.0058). Balmer alpha (3d -> 2p)
touches no s state and is within 0.5 per cent already at a_B = 5. Other ratios in the limit: $E_{2p}/E_{1s} =
0.25000$, $E_{3d}/E_{1s} = 0.11114$, $E_{3d}/E_{2p} = 0.44456$ (4/9 = 0.44444).

### 5.5 The dipole (part2_dipole.py, res/dip_*.json)
$\langle 2p_z|z|1s\rangle$, both states unit vectors over the sites of the whole box (the same normalisation as
CRY-1706):
| a_B | L | links | in a_B | / textbook | <r>_1s / a_B (1.5) |
|---|---|---|---|---|---|
| 4 | 128 | 1.531 | 0.3828 | 0.514 | 0.902 |
| 6 | 192 | 3.663 | 0.6105 | 0.820 | 1.294 |
| 8 | 256 | 5.419 | 0.6774 | 0.909 | 1.397 |
| 12 | 384 | 8.614 | 0.7178 | 0.964 | 1.459 |
The deficit from $128\sqrt2/243 = 0.74494$ falls as $a_B^{-2.4}$, $a_B^{-2.25}$; extrapolated $0.743$ (fit
$r+c/a^2+d/a^3$ on 6, 8, 12; 0.750 from 8, 12 alone): $0.743\pm0.007$ against $0.7449$. CRY-1706's 0.412 a_B is the
same normalisation at a_B = 4 on a box of 64, where the 2p is not converged (run 1933: 2p 0.2417 at L = 64 against
0.2537): its value is the box's; on L = 128 it is 0.383. Both are small because the 1s at a_B = 4 is shrunk by the
graininess (<r> 0.90 a_B against 1.5), not because of a different normalisation.

## 6. Fine structure (H-134): how far it got (h134.py, out_h134.txt)

NEW computation: not reached. Run 2187's solver was copied here (fs_run.py, fs_bands.py, run2185_copy.py; output
paths changed, an option to skip the symmetry completion) to get the n = 3 splitting (the 1/n^3 law) at a_B = 2.
Two attempts were stopped at the memory cap: k = 60, L = 96 reached 1.9 GB (stopped by hand), k = 44, L = 80 reached
1.54 GB (stopped by the guard capped.sh). Nothing from them is used.

RE-ANALYSIS of CRY-1978's ten splittings (run 2187's numbers and results files, read only) against Dirac's EXACT
levels $E_{nj} = M\,[1+(\alpha/(n-\delta_j))^2]^{-1/2}$, $\delta_j = j+\frac12-\sqrt{(j+\frac12)^2-\alpha^2}$, with the walk's
inertial mass $M=\tan m$ and $\alpha = 1/(a_B\tan m)$:
| way | a_B | m | alpha | walk / Dirac | control / Dirac | (walk / Dirac) cos^2 m |
|---|---|---|---|---|---|---|
| V | 2 | pi/4 | 0.500 | +2.20 | +2.03 | +1.10 |
| V | 3 | pi/4 | 0.333 | +2.29 | +2.18 | +1.14 |
| V | 4 | pi/4 | 0.250 | +2.20 | +2.17 | +1.10 |
| V | 3 | 0.5 | 0.610 | +1.47 | +1.40 | +1.13 |
| V | 3 | 1.1 | 0.170 | +5.68 | +5.27 | +1.17 |
| S | 2, 3, 4 | pi/4 | | -0.93, -1.37, -1.61 | -0.86, -1.29, -1.57 | -0.47, -0.69, -0.81 |
| S | 3 | 0.5, 1.1 | | -0.55, -4.07 | -0.53, -3.71 | -0.42, -0.84 |
- Order: j = 1/2 below j = 3/2 in way V (Dirac's order, CRY-1978); reversed in way S, which is what a Dirac particle
  does in a SCALAR potential (the spin-orbit term goes with $V' - S'$).
- Scaling: the split goes as $a_B^{-4.16}$ (2 -> 3) and $a_B^{-4.25}$ (3 -> 4) at fixed m; Dirac's exact split at the
  same alphas goes as $a_B^{-4.25}$ and $a_B^{-4.11}$. Relative to the level, $\alpha^2$ ($g^2$): held.
- Size: in way V the split is Dirac's times $1.10$ to $1.17\,\sec^2 m$ at all five settings (three mass angles):
  2.2 at $m=\pi/4$, NOT one. Reading (a lead, not shown): $\sec^2 m = 1 + M^2$ in link units, so the walk's spin-orbit
  sees $\sin m$ where Dirac's sees $M$; the factor goes to one when the mass is small against a link ($m\to0$), which is
  the true continuum limit; the remaining 1.10 to 1.17 is the cut and the graininess (the control step shows the same).
  Way S tends towards $-\sec^2 m$ as $a_B$ grows (-0.47, -0.69, -0.81 times it at 2, 3, 4) without reaching it.
- 2s against 2p_1/2 (Dirac: degenerate): way V, $E(2s)-E(2p_{1/2})$ = +0.894, +0.411, +0.027 of the p split at
  a_B = 2, 3, 4 (box 128). At a_B = 4 they nearly meet, but as a crossing: the scalar atom's 2s is deepened by the net's
  contact term (5.3: $c_{2s}=1.91$) while the spin-orbit pulls the 2p_1/2 down. Both are of order $\alpha^2$ of the level
  at fixed m, because $a_B = 1/(M\alpha)$ in links: at fixed mass angle the net's graininess and the relativistic
  corrections are the SAME order, and Dirac's degeneracy can only be tested where $M\cdot{\rm link}\to0$.
- 1/n^3: not tested (the n = 3 run was stopped). Dirac's exact 3p/2p ratio at alpha = 0.5 is 0.2977 (8/27 = 0.2963).

## 7. Scored, slips, limits, put-ins, what is new

### Predictions scored
- P1 (coordinator): M = tan m: HELD exactly (M = 1 at pi/4), and more: T is a function of the net's Laplacian with the
  relativistic $p^4/8M^3$ exactly. V = -gK at leading order: HELD (exactly, for any real V; no expansion of V needed).
  Remainder "of order (second difference)^2": PARTLY: the remainder is linear in $\|\Delta^2\varphi\|$ (strong) or
  bilinear in $\|\Delta\chi\|\|\Delta\varphi\|$ (weak), plus the tick's ordering terms in V; the mass angle's change
  does not enter way V (it enters way S and the clock).
- P2: l > 0 converge as $1/a_B^2$: HELD (exponents 1.94 to 2.07). s states "slower": AS STATED, FAILED asymptotically
  (they also go as $a_B^{-2}$, exponent 1.97 for 1s at 24 -> 32), held only in the sense of a 14 times larger
  coefficient and a long pre-asymptotic stretch (exponent 3.2 to 3.4 below a_B = 6). Degeneracies only in the limit:
  HELD (E_g/T_2g, 2s/2p, the three f pieces all split by $1/a_B^2$ terms).
- P3: Lyman 3/4 to 0.1 per cent by a_B = 12: FAILED (0.7558, +0.78 per cent; 0.1 per cent needs a_B near 30).
  Balmer 5/9 by a_B = 12: held by the first-order coefficients (+0.09 per cent), not computed at 12.
- P4: g^2 scaling HELD; j = 1/2 below j = 3/2 HELD (way V); ratio of order one but not one: HELD (2.2).
- P5, P6: HELD (exact). P7: a reading, written down. P8: 1s to 1 within 1 per cent: HELD (0.9998 +- 0.0011); 2p, 3d
  within 0.1 per cent: HELD. P9: 0.6 to 0.7 at a_B = 8: HELD (0.677); limit within 2 per cent: HELD (0.743 +- 0.007);
  normalisation: same as CRY-1706, its 0.412 is box and graininess. P10: not tested (the m = 0.4 run was not started
  after the n = 3 run failed on memory). P11: not tested. P12: HELD (3.21 against a fitted 3.0 to 3.4).

### Slips
- An edit of atomlib.py (dropping arrays to save memory) deleted index arrays before their last use; two solves of
  batch 1 failed with UnboundLocalError and were rerun in batch 2 after the fix. No result used the broken code.
- A remainder test of part 1 first used complex FFTs on L = 128 with 2p states whose tails touched the box; it showed
  |R|/|lead| constant and led to the strong/weak distinction (5.4): the strong form is honest but slow for cusped
  states. The 2p at a_B = 8 on L = 256 still touches the box (marked).
- The contact constant C drifts from 0.607 (Lambda = 8 to 10) to 0.640 (Lambda = 28): the tabulated kernel's fitted
  background carries an offset of order 3e-7 that the volume sum multiplies; 0.607 +- 0.005 is the plateau.
- Two fine-structure runs exceeded the 1.5 GB cap (section 6) and were stopped; a waiting loop of mine used pgrep with
  a pattern that matched itself and was stopped and replaced by a wait on a log line.
- The first sympy print showed Abs(sin m) (the sign of sin m unknown to sympy); fixed by 0 < m < pi/2.

### Limits
- Part 1 is proven by hand for the scalar band of the walk (one sign of omega), with V a phase per tick; the
  16-component step's Schrödinger limit (with spin, the Pauli equation) is not done. Way S (V through the mass angle)
  is not written as a theorem.
- n = 4 is box-limited at every Bohr radius reached (1 per cent); the 2s and 3s were not converged to the limit with
  converged boxes (a_B <= 5); their limit 1/4, 1/9 is supported by the box-limited 2s (0.2526 at a_B = 16) and by the
  first-order coefficient, not pinned to 0.1 per cent.
- One fixed heavy site; no recoil (the reduced mass), no proton structure.

### What is put in, and what the machine supplies
Supplied by the machine: the dispersion $\cos\omega = \cos m\,\prod\cos q_i$ and with it $M=\tan m$ and the relativistic
$p^4$ term; the net's Laplacian; the kernel $K = (-\Delta_{\rm net})^{-1}\delta$ (the same 1/r that, as the modem's
harmonic u, gives Schwarzschild), with $K(0)-K(nn)=1/2$ and the contact constant $C = 0.607$; the counts and order of
the levels; the graininess coefficients. Put in: the coupling $g = \pi\alpha$ (the fine-structure constant is not
derived), the mass angle m, the heavy body as a fixed site, the way the field enters the walk (a phase per tick; or
the mass angle; or the clock: a dictionary, QUA-079), and for H-134 the no-pair projection and the momentum cut of
run 2187.

### New relative to the earlier records
- Relative to CRY-090 / CRY-741 (free Schrödinger on the E12 four-link walk, Lean): the equation WITH an arbitrary real
  potential, on the body-centred walk of the atom, with explicit strong and weak remainders; the kinetic term as an
  exact function of the net's own Laplacian; the relativistic $p^4/8M^3$ exactly (c = 1), the first departure from
  Lorentz at $p^6/48M^3$. Relative to QUA-011 to QUA-014 (old map, any field, old dictionary): new crystal, new walk,
  global bound $|F-\ell\cot m|\le\frac12\cot^3 m\,\ell^2$; the clock's weight-to-inertia ratio is $m\cot m$, not the old
  map's $2-m\cot m$ (different dictionary). Relative to BOD-026: the inertial mass $\tan m$ now as an operator statement.
- Relative to CRY-1569 / CRY-1706 (levels at a_B = 4, 6, 8; ratio-free lines): the continuum limit of every level
  n <= 3 and of the lines (Lyman 0.7500 +- 0.0003, Balmer 0.5554 +- 0.0002); n = 4 complete with 16 states; the
  graininess derived to first order (with the contact constant); the dipole's limit 0.743 +- 0.007 against 0.7449
  and the reading of CRY-1706's 0.412.
- Relative to CRY-1978: the split against Dirac's exact levels: 2.2 at m = pi/4, $\approx1.1\sec^2 m$ at three mass
  angles; way S as the scalar-potential sign; the 2s / 2p_1/2 crossing near a_B = 4, and why Dirac's degeneracy needs
  $M\cdot{\rm link}\to0$.

## 8. Lean statement, as a text draft (for a later queue; not written as a .lean file here)

Proposed file `Physics/Attach/SchrodingerWithPotential.lean` (name to be checked free; Attach because it states the
textbook law on the tower's walk). Rests on: the walk law cos ω = cos m · cx cy cz (CRY-726, Physics/Matter/RealMeeting) and
MATH. Setting on a finite periodic box so that everything is a finite sum (the infinite net is the limit; the
theorem's constants do not depend on the box):

```lean
/-- The body-centred net in a periodic box of side `L` (even): sites x : ZMod L ^ 3 with x₀ ≡ x₁ ≡ x₂ (mod 2). -/
abbrev Site (L : ℕ) := {x : Fin 3 → ZMod L // BCC x}
/-- The net's own Laplacian: (Δ f) x = 1/4 ∑_{e ∈ {±1}³} (f (x + e) - f x). -/
def lapNet (f : Site L → ℂ) : Site L → ℂ
/-- λ = -Δ/2 has Fourier symbol 1 - cos q₀ cos q₁ cos q₂ ∈ [0, 2]  (lemma `lapNet_symbol`). -/
/-- The walk's kinetic phase per tick, as a Fourier multiplier: T = F(λ), F ℓ = arccos (cos m * (1 - ℓ)) - m. -/
def kin (m : ℝ) : (Site L → ℂ) →ₗ[ℂ] (Site L → ℂ)
/-- One tick of the envelope with a potential applied as a phase: U = exp(-iV) ∘ exp(-iT). -/
def tick (m : ℝ) (V : Site L → ℝ) (φ : Site L → ℂ) : Site L → ℂ :=
  fun x => Complex.exp (-Complex.I * V x) * (expKin m φ) x

theorem schrodinger_with_potential_on_the_walk
    (m : ℝ) (hm0 : 0 < m) (hm1 : m < π / 2) (V : Site L → ℝ) (φ χ : Site L → ℂ) :
    let M := Real.tan m
    let R := fun x => Complex.I * (tick m V φ x - φ x) - ( -(1 / (2 * M)) * lapNet φ x + V x * φ x )
    -- strong form
    ‖R‖ ≤ ‖lapNet (lapNet φ)‖ / (8 * M ^ 3) + ‖lapNet (lapNet φ)‖ / (8 * M ^ 2)
          + (⨆ x, |V x|) * ‖lapNet φ‖ / (2 * M) + ‖fun x => (V x) ^ 2 * φ x‖ / 2
    -- weak form (what the levels need)
    ∧ ‖inner χ R‖ ≤ ‖lapNet χ‖ * ‖lapNet φ‖ * (1 / (8 * M ^ 3) + 1 / (8 * M ^ 2))
          + ‖fun x => V x * χ x‖ * ‖lapNet φ‖ / (2 * M) + ‖fun x => V x * χ x‖ * ‖fun x => V x * φ x‖ / 2
```
Supporting lemmas (each small): (i) `F_bounds`: for 0 < m < π/2 and 0 ≤ ℓ ≤ 2, 0 ≤ F ℓ ≤ ℓ cot m and
|F ℓ - ℓ cot m| ≤ (cot m)^3 ℓ^2 / 2 (real analysis: F' = cos m / sin(m + F), |F''| ≤ cot³ m since m + F ∈ [m, π - m]);
(ii) `kin_symbol`: the walk law makes T the multiplier F(λ(q)) (from CRY-726); (iii) Parseval on the box, so a
pointwise bound on a symbol is an operator-norm bound; (iv) |e^{-ix} - 1| ≤ |x|, |e^{-ix} - 1 + ix| ≤ x²/2;
(v) the algebraic split e^{-iV}e^{-iT} - 1 + i(T+V) = (e^{-iV}-1)(e^{-iT}-1) + (e^{-iV}-1+iV) + (e^{-iT}-1+iT).
And for the atom: (vi) `kernel_poisson`: if (-Δ_net) K = δ₀ and K is invariant under the eight hops' sign changes,
then K 0 - K e = 1/2 for every hop e. NOT in the statement (said in its header): that V is the net's kernel times g
(any real V is allowed; g is put in), that the state lies in the positive band of the two-handed walk (the envelope is
defined on that band), the clock reading (V = m(N - 1), a dictionary, QUA-079), the continuum Laplacian (the statement
uses the net's own; Δ_net - Δ = (1/12)Σ∂⁴ + (1/2)Σ∂²∂² + … is graininess).
Is it the named law and not a neighbour? It is i∂_tφ = -Δφ/2M + Vφ with ∂_t the tick's forward difference and Δ the
net's Laplacian, with an explicit remainder, for an arbitrary real potential: the textbook equation in the form a
lattice states it. The free part reduces to CRY-090's kind of statement on the body-centred walk.
