# Run 2210: the inverse dial: does W -> 1/W carry the atom (1/2) to the nucleus (2)? (9 Dec)

Tested: is there an exact
transformation of the zero-energy radial problem that sends the dial $W=\omega_r/\omega_\varphi$ to $1/W$, and does
it carry the atom to the nucleus?

Files: `predictions.md` (before computing), `run.py`, `out.txt` (35 checks, all PASS; 6 s, 140 MB peak). Exact parts
in sympy and Fractions; Poschl-Teller thresholds from a Sturm-count bisection on a 1D grid; run 2207's TF and
Woods-Saxon tori read from its out.txt, not recomputed.

## Searched first
`registry.py find`: Bertrand dual, inverse dial, Newton Hooke duality, conformal map z^gamma, Kasner Arnold,
Mercator line circle, modem inverse: 0 each; `find Gudermannian`: BOT-245, CRY-1281, CRY-1312, CRY-1314, CRY-1923,
CRY-1956 (the modem's dictionary, no dial). `seen.py` Bohlin, Arnold duality, Newton-Hooke, dual force law, radial
angular swap: 0 lines. Read run 2207 (notes, out.txt), CRY-2017, CRY-2018, CRY-1989, CRY-2012. No record inverts the dial.

## Results

Setting (run 2207): at zero energy in $t=\ln r$, $w''+[gQ(t)-L^2]w=0$, $Q=r^2U$, $L=l+\tfrac12$; grading
$W(n_r+\tfrac12)+(l+\tfrac12)$.

### (1) Which exact map inverts W? Five candidates; none does it for central problems in general

| map | exact? | effect on W | status |
|---|---|---|---|
| power map $r=\rho^\gamma$ ($z\to z^\gamma$) | yes, at E = 0 | $W\to\gamma W$ | by hand (run 2207) |
| Newton-Hooke (energy $\leftrightarrow$ coupling) | yes | $WW'=2$ | proven by hand, sympy |
| Kelvin inversion $r\to R^2/r$ (circles $\leftrightarrow$ lines) | yes, at E = 0 | $W\to W$ | sympy |
| Gudermannian / Liouville (line $\to$ circle of the modem) | yes | $W\to W$ | sympy |
| swap $t\leftrightarrow\varphi$ ($z\to z^i$) | locally only | not central | by hand |
| label swap $n_r\leftrightarrow l$ | on gradings | $W\to 1/W$ | exact for Poschl-Teller |

**Newton-Hooke (proven).** Pull $(E-kr^a)|dz|^2$ back by $z=w^\gamma$; the coupling term turns into the new energy
iff $\gamma=2/(a+2)$, and then
$$(a+2)(b+2)=4,\qquad E'=-\gamma^2k,\quad k'=-\gamma^2E,\qquad W^2=a+2\ \Rightarrow\ WW'=2 .$$
So the physical duality pairs hydrogen (1) with the oscillator (2), the lens (1/2, near-circular $r^{-7/4}$) with
$r^{14}$ (4), and fixes $\sqrt2$ (the log potential). **It does not pair 1/2 with 2.** In Mercator's language: for
$Q=Ae^{pt}-Be^{qt}$, $W_{\rm circ}^2=pq/2$; $t=\gamma\tau$ scales $(p,q)$ by $\gamma$; Newton-Hooke is the $\gamma$
that brings $q$ to the energy's exponent 2. $W\to1/W$ is $(p,q)\to(2/q,2/p)$, an involution on pairs but a
different $\gamma=2/(pq)$ for every problem: not one map.

**Kelvin inversion is our literal "circles become lines", and it keeps W (sympy).** $v(r)=(r/R)\,u(R^2/r)$ solves
the zero-energy equation with $\tilde U(r)=(R/r)^4U(R^2/r)$, same $l$; in $t$ it is $\tilde Q(t)=Q(-t)$. With
$\varphi=\mu t$ it is the modem's flip $\varphi\to-\varphi$, $\alpha\leftrightarrow\omega$. $W(L)$ is the same on
every orbit (checked to 1e-8 on an asymmetric well). The fish-eyes ($Q\propto\alpha\omega$) are self-dual under it.

**The Gudermannian swaps coupling and eigenvalue, and keeps W (sympy, exact).** With $\theta=\mathrm{gd}(\mu t)$,
$w=\cosh^{1/2}(\mu t)\,v$:
$$-v_{\theta\theta}+\Big(\frac{L^2}{\mu^2}-\frac14\Big)\sec^2\theta\;v=\Big(\frac{g}{4\mu^2}+\frac14\Big)v,\qquad \theta\in(-\tfrac\pi2,\tfrac\pi2):$$
the hyperbolic Poschl-Teller well on the modem's line becomes the trigonometric one on its circle; $-L^2$ (eigenvalue)
becomes the coupling and $g$ the eigenvalue. Both give $g=4\mu^2\lambda(\lambda+1)$, $\lambda=n_r+L/\mu$: $W=\mu$
unchanged.

**The label swap is the only exact W -> 1/W, and it acts on gradings, not on wells.** For the fish-eye family exactly
$$\sqrt{g+\mu^2}=2\big[\mu(n_r+\tfrac12)+(l+\tfrac12)\big]$$
(sympy; thresholds from a 1D solve agree to 5e-5 at $\mu=\tfrac12,1,2$): in 3D the radial Maslov $\tfrac12$ and
Langer's $\tfrac12$ are equal, so $n_r\leftrightarrow l$ gives exactly $\mu\times$ the spectrum of the $1/\mu$
fish-eye. On the action torus this is the exchange of the two cycles, which is also all that the cylinder swap
$t\leftrightarrow\varphi$ ($z\to z^i$) can do: as a map of the plane it sends $Q(t)$ to $Q(\varphi)$ (not central) and
moves the $2\pi$ period from the angle to $t$. The swap does not carry multiplicities: $2l+1$ rides on $l$.

**Within the fish-eye family the inverse is exact: the KS square read either way.** $W=\mu=d\varphi/d\ln r$. The lens
is Maxwell on $\rho=r^{1/2}$ ($r=|q|^2$, run 2198), $W=\tfrac12$; Maxwell on $\rho=r^2$ ($|q|=r^2$) is the $\mu=2$
fish-eye
$$U=\frac{g\,r^2}{(1+r^4)^2},\qquad \frac{\sqrt{g+4}}{2}=2n_r+l+\tfrac32,$$
the oscillator's grading, zero point and multiplicities exactly (shells 2, 8, 20, 40, 70), at zero energy. Maxwell
($W=1$, the modem's own sphere) is the fixed point. But this well is a ring (peak at $r=3^{-1/4}$), not a flat bottom.

### (2) The numbers: the nucleus is not the inverse atom
- Exact (Fractions): $(\tfrac12,\tfrac35)\to(\tfrac53,2)$, $(\tfrac12,\tfrac47)\to(\tfrac74,2)$; the nucleus
  $(2,\tfrac73)$ (Pb), $(2,\tfrac52)$ (walk), $(2,3)$ (Ca). Disjoint, touching at 2.
- Madelung's order with $n_r\leftrightarrow l$: 1s 1p 2s 1d 2p 1f 3s 2d 1g 3p 2f 1h 4s 3d 2g 1i 1k, against Pb's
  1s 1p 1d 2s 1f 2p 1g 2d 3s 1h 2f 3p 1i 2g 3d 4s 1k. 14 of 136 pairs inverted, and (exact) **these are exactly all
  pairs inside the oscillator shells $N=2n_r+l$**: the inverse atom has the nucleus's shells, each shell's order
  reversed. The window of the swapped order is $(5/3,2)$.
- Spin-orbit cannot repair it: $\langle\mathbf l\cdot\mathbf s\rangle$ averages to zero with weights $2j+1$ (Fractions,
  l = 1..6), so the centroids keep their order.
- Run 2207's tori by $l$ ($n_r=0$): $1/W_{\rm atom}$ = 1.870, 1.909, 1.919, 1.924, 1.927 (TF; rising toward 2 from
  below; circular limit 1/0.516 = 1.94); $W_{\rm nuc}$ = 2.215, 2.481, 2.639, 2.735, 2.789 (Pb; rising away from 2);
  $W_{\rm atom}W_{\rm nuc}$ = 1.19 to 1.45, never 1. s waves: $1/W_{\rm atom}$ 1.87 down to 1.66 with $n_r$;
  $W_{\rm nuc}$ 2.215 down to 2.052. Both sit **above** their exact points in $W$, so on opposite sides of 2 once one
  is inverted.
- **Radial limit, by hand + sympy:** $\int_0^\infty ds/\sqrt{e^{ks}-1}=\pi/k$, so
  $$\frac1{W_{\rm rad}}=\frac1{k_1}+\frac1{k_2}$$
  (tails $e^{k_1t}$ inside, $e^{-k_2t}$ outside; a hard turning point adds 0): **the inverse dial is additive over the
  two ends.** Lens $1+1=2$; TF atom $1+\tfrac12=\tfrac32$; Coulomb at $E<0$: $1+0$; flat bottom with a hard wall
  (free motion inside, $Q=Er^2$, $k=2$): $\tfrac12+0$, $W=2$. The nucleus's 2 is the 2 of $r^2$ in $Q=r^2(E-V)$
  (the straight line through the centre, $\Delta\varphi=\pi$); the atom's $1/W=2$ is two Coulomb ends, $1+1$
  ($\Delta\varphi=4\pi$, two full turns). Disk billiard (checked): $W=\pi/\arccos(b/R)\in[2,\infty)$.

### (3) The modem
- $\alpha\omega=-\tfrac12\,d\alpha/d\varphi$ (sympy): the atom's profile is the derivative of the nucleus's: the
  nucleus's surface, where its spin-orbit term lives. Near $r=R$, $\varphi_{\rm atom}=\mu\ln(r/R)\approx\mu(r-R)/R$:
  the lens is a share with diffuseness $a_{\rm eff}=R/(2\mu)=R$ (all surface); Pb $a/R=0.088$.
- The flip $\alpha\leftrightarrow\omega$ leaves the atom's lens fixed and sends the nucleus $-V_0\alpha$ to
  $-V_0\omega=-V_0+V_0\alpha$: a bubble on a floor reaching infinity, not a bound well.
- No exact map carries the lens to Woods-Saxon: each map in (1) multiplies $W$ by one constant or keeps it, so it
  keeps "W the same on every orbit" (the lens's property); Woods-Saxon's circular $W$ runs $\sqrt3$ to 3.26. **Fails.**

## Predictions: held and failed
- P1: all held (Newton-Hooke $WW'=2$; Kelvin and Gudermannian keep $W$; power maps scale it; $z\to z^i$ not central;
  label swap exact on gradings, not counts; $\mu=2$ fish-eye has the oscillator's shells exactly).
- P2: windows held; "2s below 1d in the inverse" held; TF 1/W predicted 1.66 to 1.93: held; WS 2.05 to 2.79: held;
  product predicted 1.05 to 1.6: held (1.19 to 1.45 on the $n_r=0$ row); spin-orbit centroid held; radial-limit
  additivity held. Not predicted: that the 14 inversions are exactly all within-shell pairs (each shell reversed).
- P3 held.
- The coordinator's reading (the nucleus is the atom seen through the inverse dial) **fails** as an exact statement: no
  map of central problems does it, the known duality has $WW'=2$, and the inverse of the real atom has each nuclear
  shell's order reversed. It holds for the exact points and for the shells.

## Slips
- First run: four sympy checks failed through unsimplified forms (solving for the max with symbols, sqrt of cos);
  redone with an auxiliary $y$ and $C=\cos\theta>0$ (same claims, PASS). The first threshold solve used a dense
  generalized eigenproblem with $Q\sim e^{-60}$ at the edges (errors 1e13, 400 MB): replaced by Sturm-count bisection.
- One exponential pair (2, 3) prints nan on its first orbit: the chosen $L^2$ was above $Q_{\max}$ (no orbit); a
  printed guide only.

## Limits
- $W$ is semiclassical; the label swap is exact only for the Poschl-Teller family's spectrum; multiplicities do not swap.
- Run 2207's TF and Woods-Saxon tori are reused, not recomputed; Woods-Saxon parameters textbook (from memory).
- Newton-Hooke / Bohlin / Arnold, Kelvin, Liouville, coupling-constant metamorphosis, Poschl-Teller spectra: textbook,
  from memory; derived here, not read.

## NEW relative to
- CRY-2017 (the dial): the inverse dial. The physical duality has $WW'=2$ (pairs 1 and 2, not 1/2 and 2); the
  geometric inversion and the Gudermannian keep $W$; only the label swap inverts it; in the radial limit
  $1/W=1/k_1+1/k_2$ (new: additive form of run 2207's $k_1k_2/(k_1+k_2)$, with hard walls at $k=\infty$).
- CRY-2018 (the square doubles W): read backwards it halves; the lens and the $\mu=2$ fish-eye ($U=gr^2/(1+r^4)^2$,
  oscillator shells exactly at E = 0) are exact inverses about Maxwell.
- CRY-1989, CRY-1281 (the Gudermannian): it is the Liouville change turning hyperbolic into trigonometric
  Poschl-Teller, coupling and eigenvalue swapped, $W$ fixed.
- CRY-2012 (nucleus = share on the linear radius): the flip sends it to a bubble; the atom's lens is its derivative,
  self-dual.
