# Run 1770: band table of the combined tick Vs(k); where is light, helicity

## Searched first
- `registry.py find` / `seen.py` with "photon helicity polarisation", "spin one sector three-vector band",
  "light cone rev sector", "combined tick Vs": 0 records / 0 lines (words too specific; the registry
  uses other words). Read by id instead:
  - CRY-621 (proven, Lean CombinedTick): Vs = Rev diag(A,B) S8, c_a=cos(k_a/2), s_a=sin(k_a/2); annihilator
    (V^2-n)(W-2C)(W^2-2(n+Pi))=0, W=V+V^T, C=cx cy cz, Pi=prod(c_a^2-s_a^2)=prod cos k_a; spectrum
    0, pi, +-omega (cos omega = C), +-theta, +-(pi-theta) with cos 2theta = Pi. No multiplicities proven.
  - CRY-622 (run 1659, computed): light as L with antiparticle of R, helicity -+1 (a different construction:
    a PAIR of ticks, not one Vs); triplet phases {-Omega,0,Omega}, E = c|K| exactly on a cube axis.
  - CRY-151 "the photon", CRY-106 "Maxwell": open, demoted; their Lean is Targets (FCC12 templates), not
    this tick. The night-2 files are the bottom-up attempts.
- Lean files read: CombinedTick (Vs, A, B, S8, Rev, D2), ComplexTick (Rx,Ry,Rz, v8, Cn), RightHandIsBackward
  (right-turn tick VsR), HomogeneousAndIsotropic (Klein-4 link permutations; Vs covariant under
  perm8 sigma only for sigma in V4, which flip two signs of k), PhotonOnTheTick, MaxwellFromTheTick headers,
  review D.md.

## Predictions (written BEFORE computing)
Guide only (not a result): reader suspects Maxwell sector = spin one (light), Rev=-1 pair = spin-half-like.
1. Generic k: spectrum {+1,-1, e^{+-i w}, e^{+-i th}, -e^{+-i th}}, all simple; cos w = C, cos 2th = Pi.
   On an axis w = th = p so e^{+-ip} become doubly degenerate. On face diagonal / body diagonal further
   degeneracies from the Klein symmetry (expect some). Rev commutes with Vs only on axes (and maybe planes).
2. The Rev=-1 pair: R_a commute with Vs on it only for a = the axis (S8 does not commute with R_a
   since R_a moves the all-ones vector). So I predict NOT a clean SU(2)_R doublet off-axis; on axis the
   JRmov label is internal. Half turn about the axis: eigenvalue +-1 can only tell integer parity
   (g^2 = 1 on links), so "helicity +-1" cannot be told from 0 by it; I predict the Rev=-1 pair's
   half-turn eigenvalues are not (-1,-1) ... i.e. at least one state has +1 there.
3. Maxwell band: two transverse (g_axis = -1, two states, helicities +-1 by L.k) and the third state
   longitudinal along k; the band -e^{-i th} carries all three at small k with the longitudinal one
   moving (not static) with omega = theta of the same law (cos 2 omega = prod cos k_a), degenerate with
   the transverse ones on an axis? I predict it is NOT degenerate off-axis.
4. Both sectors: speed 1/2 cube side per tick (omega = |k|/2) at small k, anisotropy only at fourth order
   (cubic harmonic sum k_a^4 / |k|^4). I predict the Maxwell sector is the one with two transverse states
   of helicity +-1; Rev=-1 pair is spin-1/2-like OR also a vector; uncertain.
5. Vs^2 removes the carrier (-1)^t: -e^{-i th} -> e^{-2i th}; the spin-one band then sits at e^{+-2i th}
   with the same states; the band table of Vs^2 has the squared eigenvalues; static pair merges to 1 (2-dim).

## Tested (scripts in this folder: tick.py builds Vs; t1..t10)
Vs(k) = Rev diag(A,B) S8 with c_a=cos(k_a/2), s_a=sin(k_a/2), F_a=c_a-s_a L_a, A=F_zF_yF_x, B=F_xF_yF_z,
S8=J/4-1, Rev = block swap, entries copied from CombinedTick.lean. Checked: V V^T=1 (1e-16) and the Lean annihilator
(V^2-1)(W-2C)(W^2-2(1+Pi))=0 (6e-16), also exactly at rational points. Right turns Rx,Ry,Rz from ComplexTick.
Labels: Rev; S8; total spin S_a=(L_a-R'_a)/2 (diagonal / conjugation rotation, fixes the scalar), Casimir -S.S in {0,2};
left helicity iL_a/2, right helicity -iR'_a/2; half turns K_a (the Klein link permutations of
HomogeneousAndIsotropic, perm8 sigma, sigma in V4). Helicity h = i S.k_hat (eigenvalues 0,+-1).
Exactness: sympy exact = rational arithmetic at rational (c,s) points (3/5,4/5),(5/13,12/13),(8/17,15/17) and Q(i)
on the axis; numeric = floating point (1e-15) for expectation values at generic k.

## Results

### 0. Two facts about the labels (exact unless noted)
- The link vector (1,...,1) (the scalar of the three-vector basis phi_a = L_a w1) is NOT fixed by (L_a - R_a)/2. The
  right turns that pair with L_a under the conjugation (rotation) group are the cyclic shift
  $R'_x = R_z,\; R'_y = R_x,\; R'_z = R_y$ (solved from $R'_a w_1 = L_a w_1$, entries exactly 0/1; numeric lstsq then rounded).
  With $S_a=(L_a-R'_a)/2$: $[S_x,S_y]=S_z$, $-\sum S_a^2$ has eigenvalues 0 (x2) and 2 (x6), $S_a$ commutes with $S_8$ and $\mathrm{Rev}$ (1e-16, numeric).
- The Klein half turn about axis $a$ is exactly the pi rotation of this spin: $K_a=\exp(\pi S_a)$ (numeric 2e-16), and $K_x R_x K_x^{T}=-R_x$,
  $K_xR_yK_x^T=-R_y$, $K_xR_zK_x^T=+R_z$ (exact entrywise), $K_x L_x K_x^T=+L_x$, $L_y,L_z\to-$. So the right turn "about the same axis", $R_x$ for axis x, is the y-component of the rotation group's right spin, not the x one;
  $R_z$ is the partner of $L_x$. (Matters for Q2.) Also $K_a=\pm L_aR'_a$: the half turns are products of a left and a right half turn;
  neither alone is a symmetry of $V$ (S8 does not commute with $D_2(L_a)$ or $D_2(R_a)$).

### 1. Band table of Vs(k)
Eigenvalues (exact: Lean annihilator, plus ranks below): $\{+1,\,-1,\,e^{\pm i\omega},\,e^{\pm i\theta},\,-e^{\pm i\theta}\}$ with
$\cos\omega=\prod_a\cos\frac{k_a}{2}$ (the $W=2C$ band), $\cos2\theta=\prod_a\cos k_a$ (the $W^2=2(1+\Pi)$ bands).
Exact kernel dimensions at rational points (generic, face diagonals, body diagonal: all the same; axis different):

| k | $\dim\ker(V-1)$ | $\ker(V+1)$ | $\ker(W-2C)$ [$e^{\pm i\omega}$] | $\ker(W^2-2(1+\Pi))$ [$\pm e^{\pm i\theta}$] |
|---|---|---|---|---|
| generic, $(k_x,k_y,0)$, $(p,p,p)$ | 1 | 1 | 2 (1+1) | 4 (1 each) |
| axis | 1 | 1 | 4 | 6 |
So off axis all eight eigenvalues are simple (no degeneracy on a face or body diagonal beyond the $\pm$ pairing). On an axis $\omega=\theta=k/2=p$:
$e^{\pm ip}$ twice each, $-e^{\pm ip}$ once each, $\pm1$ once each.
Labels (numeric, k=(0.9,0.5,1.3) etc.; "leak" = norm of the commutator with the band projector):
- $\pm1$ (static): exact eigenvalues at all k. Mixtures of the scalar and the longitudinal vector (see 3); h=0.
- $\theta$-bands $e^{\pm i\theta}$ and $-e^{\pm i\theta}$: $S_8=-1$ EXACTLY (exact check: $(S_8+1)$ kills the whole 4-dim kernel at the rational generic, face and body points). $\mathrm{Rev}$ is only approximately $\mp1$ off axis (e.g. $-0.9$ ... $+0.9$ at k~1).
- $\omega$-band $e^{\pm i\omega}$: $S_8\ne-1$ off axis (exact: $(S_8+1)$ does not kill the kernel), $\mathrm{Rev}\approx-1$.
- Axis x (exact at $\cos p=3/5$, $\sin p=4/5$; sympy over Q(i)):

| eigenvalue | dim | Rev | S8 | $K_x$ | helicity $h=iS_x$ | $iL_x/2$ | $-iR'_x/2$ (=$-iR_z/2$) | total spin |
|---|---|---|---|---|---|---|---|---|
| $e^{+ip}$ | 2 | $-1,-1$ | $-1$ | $-1,+1$ | $+1,\ 0$ | $+\tfrac12,+\tfrac12$ | $-\tfrac12,+\tfrac12$ | mixed 4-vector (scalar+vector) |
| $e^{-ip}$ | 2 | $-1,-1$ | $-1$ | $-1,+1$ | $-1,\ 0$ | $-\tfrac12,-\tfrac12$ | $-\tfrac12,+\tfrac12$ | same |
| $-e^{+ip}$ | 1 | $+1$ | $-1$ | $-1$ | $+1$ | $+\tfrac12$ | $+\tfrac12$ | spin 1 (Casimir 2) |
| $-e^{-ip}$ | 1 | $+1$ | $-1$ | $-1$ | $-1$ | $-\tfrac12$ | $-\tfrac12$ | spin 1 |
| $+1$ | 1 | $+1$ | not sharp ($\langle S_8\rangle$) | $+1$ | 0 | | | scalar $\cos^2\frac p2$ + longitudinal $\sin^2\frac p2$ (numeric, p=0.45: 0.9502/0.0498) |
| $-1$ | 1 | $+1$ | not sharp | $+1$ | 0 | | | the other mixture |
  Only the half turn about the axis of $k$ commutes ($K_y,K_z$ reverse $k_x$).
- Light-like ($\omega=|p|$ exactly with p=k/2, no dispersion): on an axis all four moving bands, in both sectors. Off axis none is exactly $|k|/2$: the stated laws are $\cos2\theta=\prod\cos k_a$ and $\cos\omega=\prod\cos(k_a/2)$ (exact), see 4.

### 2. The Rev = -1 pair
- Exact: at an axis $\mathrm{Rev}=-1$ is the 4-dim space $\ker(W-2C)=\{e^{\pm ip}\}\times2$, invariant under $V$ and under ALL THREE right turns $D_2(R_x),D_2(R_y),D_2(R_z)$ (exact, rank test at three rational p); on it $S_8=-1$, so $V=-(c\,\mathrm{Rev}-sJ_0)=$ a rotation built from L only, which commutes with every $R_b$.
  So on the axis the two states at $e^{ip}$ are a doublet of the right-hand SU(2): the reader's claim holds at the axis.
- NOT at all k: off axis $\mathrm{Rev}$ does not commute with $V$ (exact at the generic, face, (p,q,0) and body points) and the $\omega$-band kernel is invariant under none of $R_x,R_y,R_z$ (exact, same points). What stays true at all k (exact, all five test points): $[D_2(R_b),V]\,P_{\mathrm{Rev}=-1}=0$, i.e. as a map out of the Rev=-1 space the tick commutes with the right turns (because $S_8=-1$ there); the space itself is not carried into itself.
- Not purely internal: the doublet members are NOT equivalent under the symmetry the tick has. With the rotation group's own pairing the half turn $K_x$ takes the values $+1$ and $-1$ on the two states at $e^{ip}$ (exact), $K_x$ anticommutes with $R_x,R_y$ and commutes with $R_z$. The helicity (= $iS_x$, commutes with V on the axis) is $+1$ and $0$ at $e^{ip}$, $0$ and $-1$ at $e^{-ip}$. The $K_x=+1,h=0$ state is half scalar, half longitudinal vector (numeric: scalar weight 0.5, vector weight 0.5, all of it on the x-component), the $K_x=-1,h=\pm1$ state is a pure transverse vector.
- What "helicity" can mean: the only proven rotations are the $K_a=\exp(\pi S_a)$; their eigenvalue about the momentum axis, $e^{i\pi h}=\pm1$, separates $h=0$ (+1) from $h=\pm1$ ($-1$) but not $h=+1$ from $-1$ (that needs the sign of $iS\cdot\hat k$, a continuous rotation generator the tick does not have as a symmetry; it is only an operator that happens to commute with V on the axis). The JRmov label of PhotonOnTheTick (eigenvalue of $R_a$ about the same axis) anticommutes with $K_a$: it exchanges the two members that $K_a$ tells apart, so it is not a helicity. Left helicity $iL_a/2=\pm\frac12$ is locked to the sign of the phase ($+\frac12$ for $e^{+ip}$) and is exact on the axis, but $D_2(L_a)$ is not a symmetry of the tick, so it is a label, not a spin of the rotation group.

### 3. The three-vector band (Rev=+1, S8=-1)
- Three states at momentum k: two moving, $-e^{\mp i\theta}$, $\cos2\theta=\prod\cos k_a$ (confirmed exactly: the Lean-annihilator root, and symbolic series in 4), and one static, eigenvalue $-1$, which after the carrier $(-1)^t$ is stripped has $\omega=0$ (its mixing partner, the scalar-like eigenvalue $+1$ state, is also static but is in the unstaggered carrier).
- Transverse: the two moving states. Numeric at directions (1,0,0),(1,1,0),(1,1,1),(1,2,3), kappa from 0.02 to 2.4: vector weight $1-O(\kappa^4)$, longitudinal fraction $O(\kappa^4)$ (0 on an axis), helicity $h=iS\cdot\hat k=+1$ for $-e^{+i\theta}$ and $-1$ for $-e^{-i\theta}$, variance of h $O(\kappa^4)$: deviations from 1 shrink by 16 for each halving... i.e. $\propto\kappa^4$ (probabilities; amplitudes $O(\kappa^2)$), Rev $=+1-O(\kappa^4)$. Exact on the axis.
- Longitudinal: the static state, $h=0$, not moving: eigenvalue $-1$ with the carrier, i.e. $\omega=0$, for all k (exact: $-1$ is a simple root). It is the vector component along $\hat k$ at small k (weight 1 at kappa 0.02); at larger k it mixes with the scalar of the $+1$ state with angle $k/4$ on the axis (numeric).
So the Maxwell sector has exactly the electromagnetic content: two transverse $h=\pm1$ at $\omega=\pm\theta$ (one per sign of frequency at fixed k, complex-conjugate states, as for the Riemann-Silberstein field), plus a static longitudinal part.

### 4. Where is light; isotropy
Expansions (exact, sympy, K=|k|, $\hat n=k/K$, $Q(\hat n)=\sum_{a<b}n_a^2n_b^2\in[0,1/3]$, zero on an axis, 1/3 on the body diagonal):
$$\theta=\frac K2\Bigl(1-\frac{K^2Q}{6}+O(K^4)\Bigr),\qquad \omega=\frac K2\Bigl(1-\frac{K^2Q}{24}+O(K^4)\Bigr).$$
Both sectors: speed $1/2$ cube side a tick at small k, isotropic at leading order, anisotropy at relative order $K^2Q$ (cubic-harmonic): radial group speed $\frac12(1-\frac{K^2Q}{2})$ for the Maxwell/$\theta$ law and $\frac12(1-\frac{K^2Q}{8})$ for the $\omega$ law. (Numeric check: $(\theta-K/2)/K^3\to-Q/12=-0.020833$ at Q=1/4; printed $-0.02084$.)
- Maxwell sector (carrier $(-1)^t$, Rev=+1, S8=-1, Casimir 2): two transverse states with exact-to-$O(\kappa^2)$ helicity $\pm1$ at $\omega=\theta$, pure vector, plus a static longitudinal one.
- Rev=-1 sector: its $\omega$-band states ($e^{\pm i\omega}$) are mixtures of $h=\pm1$ and $h=0$ with direction-dependent weights that do not tend to 1 as $\kappa\to0$: weight of $h=0$ is $p_0(\hat n)=n_x^2n_y^2n_z^2/Q(\hat n)$ (checked numerically to 5 digits on 5 directions; 1/9 on the body diagonal; 0 in every coordinate plane, where the $\omega$-band state is $h=\pm1$ exactly and the $\theta$-band state of Rev=-1 is $h=0$ (half scalar, half longitudinal)); the $\theta$-band Rev=-1 states ($e^{\pm i\theta}$) carry the complement: mostly $h=0$, scalar+longitudinal. At the axis the two bands are degenerate and mix freely. So this sector is a moving $(h=\pm1$-ish, $h=0)$ set, spin content scalar $\oplus$ vector (a (1/2,1/2) 4-vector), speed $1/2$, with left-spin $\pm\frac12$ locked to the frequency sign. Described by labels only: scalar-plus-vector, moving at the same speed, doubled by a right doublet on the axis.
- Same $|\omega|=\theta$ appears in both sectors ($e^{i\theta}$ in Rev=-1 and $-e^{i\theta}$ in Rev=+1, exactly degenerate after the carrier is removed).

### 5. Vs^2
$V^2$ strips the carrier: $(-e^{\mp i\theta})^2=e^{\mp2i\theta}$. Band table (exact kernel ranks at the rational points; labels numeric):
| k | $e^{\pm2i\theta}$ | $e^{\pm2i\omega}$ | $1$ |
|---|---|---|---|
| generic, face diagonal, body diagonal | dim 2 each (Maxwell state with the Rev=-1 $\theta$-band state; they are exactly degenerate for all k) | dim 1 each | dim 2 (the $\pm1$ pair merges; $S_8$ and Rev mixed) |
| axis ($\omega=\theta=p$) | dim 3 each (Rev $-1,-1,+1$; helicities $+1,0,+1$ at $e^{+2ip}$ and $-1,0,-1$ at $e^{-2ip}$) | (merged in the dim 3) | dim 2 ($h=0$, Casimir 1: scalar+longitudinal) |
Rev and $S_8$ are then no longer labels of single bands (eigenspaces mix Rev=±1), as expected: Vs^2 is the plain two-tick map. The carrier is removed; no new states appear.

## Predictions checked
1. Spectrum: right. "Some" extra degeneracy on face/body diagonals: WRONG (none beyond the $\pm$ pairing). Rev commutes only on axes: right at all tested points.
2. R_b not all commuting off axis: right; the statement $[R_b,V]P_{\mathrm{Rev}=-1}=0$ at all k (map level) was not foreseen. Half-turn eigenvalues not both -1: right ($+1,-1$).
3. WRONG: I predicted the longitudinal state moves and is not degenerate with the transverse ones; it is static ($\omega=0$ after the carrier), mixing with the scalar. Transverse $h=\pm1$: right.
4. Isotropic leading speed in both sectors: right. Maxwell sector is the helicity $\pm1$ one: right. Rev=-1 sector "spin-half-like": NOT supported in the sense of the rotation group (it is scalar plus vector, integer helicities $0,\pm1$); it carries left-spin $\pm\frac12$ only as a label of a non-symmetry.
5. Carrier removed, static pair merges: right. WRONG/unforeseen: in $V^2$ the Maxwell pair and the Rev=-1 $\theta$-band pair become exactly degenerate (dim 2 each off axis, 3 on axis).

## Slips
- First helicity attempt used $(L_a-R_a)/2$ with the same label: not a rotation generator on the scalar (Casimir of the all-ones vector came out 2); fixed by pairing through the scalar ($R'_a$ = cyclic shift). An exact run with nsimplify on float matrices gave garbage radicals; fixed by using exact integer matrices.
- t7 imports t5, so t5's printout appears in its output (harmless).

## Limits
- Labels off the axis are expectation values (numeric); sharp statements (kernel dimensions, $S_8=-1$ on the $\theta$ bands, invariance under R) are exact only at three rational p and the chosen k points, not symbolic in p; the identities themselves come from the Lean annihilator. Axis labels (h, K, Rev, S8) are exact at $\cos p=3/5$ only; the 0.5/0.5 scalar-vector weights, the mixing angle $k/4$ and the formula $p_0(\hat n)=n_x^2n_y^2n_z^2/Q$ are numeric (5 digits), not proven.
- The diagonal spin $S_a$ (pairing $R'_a$ via the scalar all-ones vector) is my reading of "the rotation"; the tick proves only the Klein half turns, which agree with it ($K_a=\exp(\pi S_a)$).
- No packets; ω read as eigenphase with the carrier $(-1)^t$ stripped (CRY-780 reading). Units: cube side 1, $p=k/2$, speed $1/2$.
