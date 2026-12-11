# Run 1768: is the force the stress carries Newton's?

## Searched first
- `registry.py find stress two bodies force` (385 records; best: STA-050, EIN-021, CRY-069 "Einstein's equations at rest": G_ij second order in U, not nought);
  `find Maxwell stress plane flux` (26; EIN-044 Maxwell stress divergence = 4 x force, CRY-659, MAT-030).
- `seen.py stress two bodies force`, `seen.py Maxwell stress plane flux`: only old-map lines and paper/overview.tex (the leftover of Einstein at rest); no earlier flux of G_zz through a plane.
- notes/batch2/review/B.md, StressOfTwoBodiesAtRest: PART; only the midpoint value is computed; "the flux of G_ij/8pi through the mid plane equal to M1M2/d^2 at leading order" is exactly the owed statement.

## Tested
Flux of G_zz-type integrands through planes z=c between two bodies on the z axis, and over a sphere around one body, in four measures; independence of the surface checked.

## Predicted (before computing)
1. Leading order is O(M1 M2/d^2) with an order-one coefficient; guess: Newton's 1 is NOT exactly what comes out for the flat measure because G_ij contains the gauge-like piece U U_ij; I expect the coefficient to be 1/2 or 1 or 2 (no strong view), sign: tension needed to hold? (attraction => the plane must push apart => pressure, G_nn>0 at the midpoint suggests stress positive along the axis).
2. The flat integral will NOT be plane-independent beyond leading order; at leading order it is (flat divergence of G_ij is O(M^3)).
3. No exactly conserved integrand, since g has no translation Killing vector along z; the combination sqrt(-g) G^z_z = N psi^2 G_zz is conserved only up to the volume term (1/2) sqrt(-g) G^{mu nu} d_z g_{mu nu}, which is O(M^3).

## Results
(E = exact by sympy, N = numeric mpmath, H = by hand, L = Lean.)

Notation: $U=M_1/r_1+M_2/r_2$ harmonic, bodies on the z axis (body 1 at 0, body 2 at $d$), $N=(1-U/2)/(1+U/2)$, $\psi=1+U/2$, $F_w[\Sigma]=\frac1{8\pi}\int_\Sigma w\,G_{zz}\,dA_{\rm flat}$.

1. **A polynomial identity (E, pointwise; by hand also).** $N\psi^2=(4-U^2)/4$, so the denominator of $G_{ij}$ cancels:
$$N\psi^2\,G_{ij}=\tfrac12\big[U(U_{ij}-\delta_{ij}\Delta U)-3U_iU_j+\delta_{ij}|\nabla U|^2\big]=:J_{ij}.$$
For harmonic $U$: $\partial_iJ_{ij}=\tfrac12(\tfrac12-\tfrac32+1)\partial_j|\nabla U|^2=0$ (H; sympy residual $10^{-15}$ at a random point), and $J_{ii}=0$ (E/N).
2. **Which integrand is surface independent.** The Bianchi identity gives $\partial_i(\sqrt{-g}\,G^i{}_z)=\tfrac12\sqrt{-g}\,G^{\mu\nu}\partial_z g_{\mu\nu}$. Here $G_{00}=0$ and $\partial_zg_{ij}\propto\delta_{ij}$ with $\sum G_{ii}=0$, so the right side is zero (H). With $\sqrt{-g}=N\psi^6$, $G^i{}_z=\psi^{-4}G_{iz}$: the conserved vector is $\sqrt{-g}\,G^i{}_z=N\psi^2G_{iz}=J_{iz}$, with the flat divergence, flux in the FLAT measure $dx\,dy$. So the right measure is (iii'): $N\psi^2$ weighting with flat area (equivalently $\sqrt{-g}\,T^z{}_z$ with coordinate area). Not $\psi^4dxdy$, not $N\psi^4$. No translation Killing vector exists; the conservation is the exact identity above.
3. **The force is exactly Newton's (N to 20 digits, and E for the equal-mass mid plane).**
$$F=\frac1{8\pi}\int N\psi^2\,G_{zz}\,dA=\frac{M_1M_2}{d^2}\quad\text{for every plane and every sphere around one body.}$$
Numbers ($F\,d^2/(M_1M_2)=1$ in every case): $M_1=M_2=1$, $d=10,20,50$: $0.01,\ 0.0025,\ 0.0004$ on planes $c=0.2d,0.5d,0.8d$ and spheres $R=d/3,\,d/2$; $M_1=1,M_2=3,d=10$: $0.03$; $M_1=2,M_2=3,d=7$ ($M_1+M_2<d$ and planes/spheres): $0.12244897959183673469$ = $6/49$ on planes $c=0.5,3.5,6$ and spheres $R=1.5,3$.
It holds to all orders in $M/d$, with no dark-hole condition (the integrand is polynomial in $U$).
4. **By hand, why the leading coefficient is 1 (H, checked N).** Flux over a small sphere $r\to0$ round body 1: $U_1=M_1/r$, $\nabla U_2(0)=g=(M_2/d^2)\hat z$; the $O(r^{-2})$ part of $J_{zi}n_i$ is $\tfrac{M_1}{2r^2}[3n_z(n\cdot g)+3g_z]$, whose angular integral is $\tfrac{M_1}{2}\cdot 16\pi g_z=8\pi M_1M_2/d^2$; dividing by $8\pi$ gives $M_1M_2/d^2$. Mid plane, equal masses (E and H): $J_{zz}=M^2\cdot4a^2/(\rho^2+a^2)^3$, $a=d/2$, so
$$F=\tfrac14\int_0^\infty\rho\,\frac{4a^2M^2}{(\rho^2+a^2)^3}d\rho=\frac{M^2}{4a^2}=\frac{M^2}{d^2}.$$
5. **Sign.** $G_{zz}>0$ at the midpoint ($64M_1M_2/(d^2(d^2-(M_1+M_2)^2))$) and $F>0$: a positive $T_{zz}=G_{zz}/8\pi$ with the convention $T_{ij}=p\,\delta_{ij}$ is a pressure, i.e. the stress that holds the bodies up is compressive, a strut pushing them apart, as attraction requires. Compressive force $=M_1M_2/d^2$ (G=1), exactly.
6. **The other measures (E for equal masses, mid plane; $a=d/2$).**
 - flat $dxdy$: $F=\dfrac{-\ln(1-u)}{2u}-\dfrac12$, $u=4M^2/d^2$; series $\dfrac{M^2}{d^2}+\dfrac{8M^4}{3d^4}+\dfrac{8M^6}{d^6}+\dots$, i.e. $\frac{M^2}{d^2}\sum_k\frac{u^{k-1}}{2(k+1)}\cdot4$. Next correction is $+\frac83(M/d)^4$ relative to $(M/d)^2$ (relative size $\frac83M^2/d^2$): NOT plane independent (c=0.2d gives 0.0106134 vs 0.0102749 at $d=10$; sphere values differ again).
 - $\psi^4$ (proper area): series $\frac{M^2}{d^2}+\frac{32M^3}{5d^3}+\frac{56M^4}{3d^4}+\frac{256M^5}{7d^5}+\frac{64M^6}{d^6}$; plane dependent (0.0187 mid, 0.0248 at c=0.2d, d=10).
 - $N\psi^4$: $\frac{M^2}{d^2}+\frac{16M^3}{5d^3}+\frac{8M^4}{3d^4}$ exactly (closed form $\frac{M^2(10M^2+24Ma+15a^2)}{60a^4}$); plane dependent.
 - $N\psi^2$: exactly $M^2/d^2$, no corrections.
 Numbers at $M_1=M_2=1$, $d=10,20,50$, mid plane, flat: $0.0102749, 0.00251679, 0.000400427$; $\psi^4$: $0.0187103, 0.00342919, 0.000454308$; $N\psi^4$: $0.0134667, 0.00291667, 0.000426027$; $N\psi^2$: $0.01, 0.0025, 0.0004$. Unequal $(1,3)$, $d=10$, mid plane (c=5): flat $0.0336408$, $\psi^4$ $0.104361$, $N\psi^4$ $0.0524$, $N\psi^2$ $0.03$.
7. **Lean (L).** `Physics/Gravity/ForceFromTheStress.lean`, built with `lake build Physics.Attach.ForceFromTheStress`, no sorry/axiom: `radial_integral`: $\int_0^\infty\rho/(\rho^2+a^2)^3d\rho=1/(4a^4)$; `force_is_newton`: $\frac14\int_0^\infty\rho\cdot 4a^2/(\rho^2+a^2)^3d\rho=1/(2a)^2$. Not registered in Physics.lean or premises.py (not my remit).

## Predictions against results
1. Predicted order-one coefficient "1/2, 1 or 2", sign pressure: coefficient is 1 exactly, pressure: OK (loose).
2. Predicted: flat integral not plane independent beyond leading order: right. Predicted leading order plane independent: right.
3. FAILED: I predicted no exactly conserved integrand and the $N\psi^2$ flux conserved only up to an $O(M^3)$ volume term. In fact the volume term vanishes identically (trace-free $G_{ij}$, conformally flat space part), so $N\psi^2G_{iz}$ is exactly divergence-free and its flux is exactly $M_1M_2/d^2$.

## Slips
- First sympy series run (flux.py) was too slow (unequal general form) and was killed; closed forms came from the equal-mass mid plane (closed.py) instead.
- At $M_1=2$, plane $c=1$ is inside the region $U\ge2$ (dark hole); flat and other measures there are not meaningful (they gave negative numbers). The $N\psi^2$ flux is unaffected since the integrand is polynomial; not checked there.
- Initial Lean statement had $1/(4a^2)$ for the radial integral; correct is $1/(4a^4)$ (the flux still $1/d^2$ with the factor $4a^2$).

## Limits
- Plane independence and sphere equality checked numerically (mpmath, 20 digits) at the listed masses, not for all configurations; exactness for all planes follows from the divergence-free identity (H) plus the small-sphere limit (H); the full-plane exactness for unequal masses is not a Lean theorem.
- Equal-mass closed forms are exact (sympy), for the mid plane only. Bodies are point masses with the harmonic superposition (CRY-775 put-in); the metric ansatz diag(-N^2, psi^4 delta) is a put-in. G=1. Whether a real strut stress has this form is not shown: this only says the stress the shares ask for carries Newton's force.
- Lean statement still owed: for harmonic $U$ with $U=M_1/r_1+M_2/r_2$, $\partial_i J_{iz}=0$ on $\mathbb R^3\setminus\{a,b\}$ and $\frac1{8\pi}\int_{z=c}J_{zz}\,dA=M_1M_2/d^2$ for all $0<c<d$ (needs the plane integral of the cross terms; the mid-plane equal-mass radial case is what is proven).
