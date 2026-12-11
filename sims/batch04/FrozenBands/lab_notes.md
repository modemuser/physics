# FrozenBands (`I2`): Frozen bands at frequency $0$ and $\pi$ on $V^*$ and the scattering walk

## Searched first

Ran `.venv/bin/python scripts/registry.py find` and `.venv/bin/python scripts/seen.py` twice with different queries, plus targeted queries:
1. `"flat bands frozen zero pi"` -> 0 hits in `registry.py find`, 0 hits in `seen.py`.
2. `"scattering walk current density"` -> 0 hits in `registry.py find`, 0 hits in `seen.py`.
3. `"Grover walk"` -> `registry.py find` hit `CRY-543`, `CRY-561`, `CRY-632`, `CRY-636`, `CRY-642`; `seen.py` hit `notes/hollow-diamonds-2026-12-01.md`, `notes/diamonds-sweep-2026-12-02.md`, `notes/literature-check-2026-12-01.md`, `sims/run1618/lab_notes.md`, `sims/run1628/lab_notes.md`, `sims/run1661/lab_notes.md`, `sims/run1662/lab_notes.md`, `sims/run1669/lab_notes.md`.
4. `ls -la sims/batch4/FrozenBands notes/batch4/FrozenBands.md` -> both free (neither existed).

Read:
- `notes/batch4/QUEUE.md` (item I2)
- `spine/quantum-equations.md`, `spine/light.md`, `spine/two-walks.md`
- `CRY-561`, `CRY-575`, `CRY-603`, `CRY-613`, `CRY-616`, `CRY-621`, `CRY-632`, `CRY-636`, `CRY-642`, `CRY-796`, `CRY-805`, `CRY-820`, `CRY-860`
- `Physics/SpaceTime/CombinedTick.lean`, `Physics/SpaceTime/DiracOnThePair.lean`, `Physics/SpaceTime/MirrorLinks.lean`, `Physics/SpaceTime/WalkOnLinksLaw.lean`
- `Physics/SpaceTime/RuleInTimeOnLinks.lean`, `Physics/Matter/LightFromSpinOne.lean`, `Physics/Matter/MaxwellFromTheTick.lean`, `Physics/SpaceTime/ContinuityOnTheTick.lean`
- `sims/run1793/lab_notes.md`, `sims/run1793/partA1.py`, `sims/run1793/partA3.py`, `sims/run1696/lib96.py`, `sims/run1654/lib54.py`, `sims/run1628/run.py`, `sims/run1669/d_grover.py`

## What is tested and why

Exact symbolic (`sympy`) and numerical (`numpy`, float64 at $\le 10^{-15}$) analysis of the $\omega = 0$ ($\lambda = +1$) and $\omega = \pi$ ($\lambda = -1$) eigenspaces of:
1. **The scattering walk** $W(p) = \mathrm{Rev}\,D(p)\,S_8$ on the 8-link $\mathbb{Z}^4$ / BCC net (and its $\mathrm{Rev}$-conjugate leaving-link form $S_8\,D(p)\,\mathrm{Rev}$ from `RuleInTimeOnLinks.lean`), with $p_j = \vec{k}\cdot\vec{s}_j - \nu$ (BCC case $\nu = 0$).
2. **The combined walk** $V^*(\vec{k}) = \mathrm{Rev}\,\mathrm{diag}(A(\vec{k}), B(\vec{k}))\,S_8$ on $W_8 = \mathbb{R}^4 \oplus \mathbb{R}^4$, where $A = F_z F_y F_x$, $B = F_x F_y F_z$, $F_a = \cos(k_a/2) I_4 - \sin(k_a/2) L_a$.

For each walk:
- Exact dimensions of $\ker(U - I)$ and $\ker(U + I)$ at generic momentum and at all band-touching / high-symmetry momenta.
- Explicit momentum-space and real-space (compactly supported!) bases and their link patterns.
- Group velocity $\partial\omega/\partial k$, Bloch unitary current operator $J_a(k) = i U(k)^\dagger \partial_{k_a} U(k)$, link-by-link square flux (`squareFlux`), and vertex/scalar/vector densities.
- Standard mathematical/physical identification (flat bands / compact localized states of Grover / line-graph / split-step walks; static closed loops vs non-propagating longitudinal / doubler modes).
- Explicit audit of `spine/quantum-equations.md`, `spine/light.md`, `Batch2/MaxwellFromTheTick.lean`, `Physics/Matter/LightFromSpinOne.lean`, and `Physics/SpaceTime/DiracOnThePair.lean` to determine whether any plane wave, light band, or spin-1/2 state puts weight on $\omega = 0, \pi$.

## Predictions (written BEFORE running any code)

- **P1 (Dimensions — scattering walk):**
  For $W(p) = \mathrm{Rev}\,D(p)\,S_8$ with $F(p) = \frac{1}{4}\sum_{j=1}^4 \cos p_j$:
  - Generic $p$ ($F(p) \neq \pm 1$): $\dim\ker(W(p) - I) = 3$, $\dim\ker(W(p) + I) = 3$.
  - When $F(p) = +1$ ($p_j \equiv 0 \pmod{2\pi}$): $\dim\ker(W - I) = 5$, $\dim\ker(W + I) = 3$.
  - When $F(p) = -1$ ($p_j \equiv \pi \pmod{2\pi}$): $\dim\ker(W - I) = 3$, $\dim\ker(W + I) = 5$.
  - For a finite BCC torus $L^3$ (bipartite, $2|E| = 8|V|$), total flat-band multiplicity at $+1$ and $-1$ matches $|E| - |V| + 2 = 3|V| + 2$ for each sign (when $p=(\pi,\pi,\pi,\pi)$ is on the torus, i.e. $L$ even; Wait: let's check BCC torus in `d_grover.py` — `M = 2L` always even, so $p=(\pi,\pi,\pi,\pi)$ corresponds to $k=(2\pi,0,0)$ which is always allowed!).

- **P2 (Dimensions — $V^*(k)$):**
  With $\cos w = \cos(k_x/2)\cos(k_y/2)\cos(k_z/2)$ and $\cos 2\vartheta = \cos k_x \cos k_y \cos k_z$:
  - Generic $k$ ($w \notin \{0,\pi\}$, $\vartheta \notin \{0, \pi/2, \pi\}$): $\dim\ker(V^*(k) - I) = 1$, $\dim\ker(V^*(k) + I) = 1$.
  - At $k = (0,0,0)$ (and mod $4\pi$): $w = 0, \vartheta = 0 \implies \dim\ker(V^* - I) = 5$, $\dim\ker(V^* + I) = 3$ (since $V^*(0) = W(0) = \mathrm{Rev}\,S_8$).
  - At $k = (2\pi, 0, 0)$ (and permutations): $\cos w = 0$? No, $\cos(\pi) = -1$, so $\cos w = -1 \implies w = \pi$, $\cos 2\vartheta = 1 \implies \vartheta = 0 \implies V^* = -\mathrm{Rev}\,S_8 \implies \dim\ker(V^* - I) = 3$, $\dim\ker(V^* + I) = 5$.
  - At $k = (\pi, \pi, 0)$ (etc.): $\cos w = 0 \implies w = \pi/2$, $\cos 2\vartheta = 1 \implies \vartheta = 0$ (or $\pi$), so $e^{\pm i\vartheta} = +1, -e^{\pm i\vartheta} = -1 \implies \dim\ker(V^* - I) = 3$, $\dim\ker(V^* + I) = 3$.
  - At $k = (\pi, \pi, \pi)$: $\cos w = 0, \cos 2\vartheta = -1 \implies \dim(+1) = 1, \dim(-1) = 1$.
  - Note: on the axes $k = (k_x, 0, 0)$ with $0 < |k_x| < \pi$, $\vartheta = w = |k_x|/2 \in (0, \pi/2)$, so $\dim(+1) = 1, \dim(-1) = 1$.

- **P3 (Explicit bases and real-space localization):**
  - Scattering walk: both $\ker(W(p) - I)$ and $\ker(W(p) + I)$ lie in $\ker(J_8) = \{v : \sum_l v_l = 0\}$ (so $S_8 v = -v$). Explicitly, $v_{j+4} = \mp e^{-i p_j} v_j$ with $\sum_{j=1}^4 (1 \mp e^{-i p_j}) v_j = 0$. The 6 pairwise vectors $v^{(jl)}_\pm$ supported on link pairs $\{j, l, j+4, l+4\}$ are trigonometric polynomials in $e^{\pm i p_a}$, corresponding in real space to **compactly supported closed 4-cycles (plaquette loops)** on $\mathbb{Z}^4$ / BCC: static loops ($\lambda = +1$, alternating $+1, -1$ around the 4-cycle) and staggered $\pi$-oscillating loops ($\lambda = -1$).
  - $V^*(k)$: $V^*(k)$ has polynomial eigenvectors in $(c_a, s_a) = (\cos(k_a/2), \sin(k_a/2))$ for both $\lambda = +1$ and $\lambda = -1$, so they ALSO yield **compactly supported localized states (CLSs)** in real space on a small cluster of half-cube / BCC neighbours! In particular, in the Walsh basis `(1_+, 1_-, phi_0, phi_1, phi_2, phi_0^-, phi_1^-, phi_2^-)` of `MaxwellFromTheTick.lean`:
    - At $k=0$, $\ker(V^*(0)-I) = \mathrm{span}\{1_+, \phi_0^-, \phi_1^-, \phi_2^-\}$ (plus Wait: at $k=0$, $V^*(0) = \mathrm{Rev}\,S_8$! Wait: $S_8(1_+) = +1_+$, $\mathrm{Rev}(1_+) = +1_+$, so $1_+ \mapsto +1_+$. For $\phi_a^-$: $S_8 = -1, \mathrm{Rev} = -1 \implies +1$. What is the 5th $+1$ state?! Wait: $1_-$ has $S_8 = -1, \mathrm{Rev} = -1 \implies +1$!! And $\phi_a$ have $S_8 = -1, \mathrm{Rev} = +1 \implies -1$! So at $k=0$, $\dim(+1) = 1 + 1 + 3 = 5$ (`1_+`, `1_-`, `phi_a^-`) and $\dim(-1) = 3$ (`phi_a`)!! Let me keep this prediction written plainly and verify!).
    - At generic $k$, the $\lambda = -1$ state lies in the $(1_-, \phi_0, \phi_1, \phi_2)$ sector or mixes with $\phi_a^-$? Wait: `CRY-616` says on an axis $v_0 = \cos(k/4) e_{\text{axis}} + \sin(k/4) \text{scalar}$ — wait: `CRY-616` says `v0 = cos(k/4) e_axis + sin(k/4) scalar` where `scalar` is `1_-` (since at $k=0$ it reduces to `e_axis`, which is `phi_x` in `Rev=+1, S_8=-1`!). And what about $\lambda = +1$? Probably a state in $(1_+, \phi_a^-)$ or mixing all 8 components. Let's compute the exact polynomial vectors!

- **P4 (Group velocity, current, and density):**
  - Both walks: $\partial\omega/\partial k \equiv 0$ everywhere on the frozen bands.
  - Bloch unitary current $J_a(k) = i U(k)^\dagger \partial_{k_a} U(k)$: its entire matrix projection $P_\pm(k) J_a(k) P_\pm(k) \equiv 0$ identically (diagonal AND off-diagonal matrix elements vanish inside the degenerate flat subspaces).
  - Link square flux `squareFlux` on a single plane wave is $0$ link-by-link ($|v_{j+4}|^2 = |v_j|^2$ for scattering walk; let's check $|(V^* v)_e|^2$ vs $|(V^* v)_{rev e}|^2$ for $V^*$!).
  - Vertex density $p(v) = \sum_l v_l \equiv 0$ on all 6 generic flat bands of the scattering walk (invisible to the vertex sum / `RuleInTime`), whereas link square density $\sum_l |v_l|^2 > 0$. On $V^*$, we predict the $\lambda = -1$ state has zero `1_+` (`psiScalarPlus`) weight on an axis (let's check generically!), while having non-zero `1_-` and longitudinal `phi` weight (and non-zero link-square density).

- **P5 (Spine audit):**
  - `spine/quantum-equations.md`:
    - Klein-Gordon / Schrödinger / de Broglie (`CRY-089, 090, 574, 743`): vertex-sum plane waves with $\cos\omega = F(p) \neq \pm 1$ have **zero weight** on the 6 flat bands ($\omega = 0, \pi$) because $1^T v = 0$ on all 6 flat bands; only at $p = 0$ ($\nu = 0, k = 0$) does the moving band itself hit $\omega = 0$.
    - Superposition & slits (`CRY-169, 817`): single-link impulse puts $3/4$ of its squared norm on the frozen bands ($3/8$ on $+1$, $3/8$ on $-1$) and $1/4$ on the moving bands.
    - Dirac (`CRY-088, 734`, `DiracOnThePair.lean`): the 8D spinor octet $Q = \mathrm{diag}(q, q)$ with $q = (1 - \mathrm{Rev})/2$ projects onto $\mathrm{Rev} = -1$. At $k = 0$ it sits 100% inside the $\omega = 0$ ($+1$) eigenspace; at generic $k \neq 0$, $Q$ has non-zero overlap with the $\omega = 0$ (and possibly $\omega = \pi$) frozen bands! (This is why `DiracOnThePair.lean` only gets the exact quartet dispersion $\cos 2\varphi = \prod \cos k_a$ as a hypothesis or via the moving band, whereas $U_0(k) Q$ mixes bands off $k = 0$? Wait: let's compute the exact overlap $\|P_{\omega=0} q\|_F^2$ and $\|P_{\omega=\pi} q\|_F^2$ as functions of $k$!).
  - `spine/light.md` & `Batch2/MaxwellFromTheTick.lean`:
    - `maxwell_from_the_tick` requires $0 < |\omega| < \pi/2$ with eigenvalue $-e^{-i\omega}$, which strictly excludes $\pm 1$ ($\omega = 0, \pi$): **zero weight** on the frozen bands.
    - At $k \neq 0$, the longitudinal mode of the 3-vector `phiVec` sits in the $\omega = \pi$ ($\lambda = -1$) frozen band (orthogonal to the two transverse Maxwell polarizations), and at $k = 0$ all 3 `phiVec` modes sit at $\omega = \pi$.

## Results (verified by `scattering_walk.py` [8.3s] and `combined_walk.py` [9.3s])

- **Scattering walk (`scattering_results.json`):**
  - Exact charpoly $(\lambda - 1)^3 (\lambda + 1)^3 (\lambda^2 - 2F\lambda + 1)$ verified symbolically; $W_{\text{leave}} = S_8 W S_8$.
  - Generic $p$: $\dim(+1) = \dim(-1) = 3$; $p \equiv 0 \pmod{2\pi}$: $(5, 3)$; $p \equiv (\pi,\pi,\pi,\pi) \pmod{2\pi}$: $(3, 5)$ with $W(\pi) = -W(0)$.
  - Real-space CLSs: all 6 pairwise plaquette 4-cycles verified on $\mathbb{Z}_4^4$ and BCC $L=4$ ($0.0$ residual, $8$ nonzero links per plaquette, $0$ link-by-link square flux, $u_8^T v = 0$).
  - Finite boxes: BCC $L=4$ ($V=128$) gives $\dim(+1) = \dim(-1) = 386 = |E|-|V|+2$; $\mathbb{Z}_4^4$ ($V=256$) gives $(770, 770)$; non-bipartite $\mathbb{Z}_3^4$ ($V=81$) gives $\dim(+1) = 245 = |E|-|V|+2$ and $\dim(-1) = 243 = |E|-|V|$.
  - Projected Bloch current $P_\pm J_a P_\pm \equiv 0$ identically (verified symbolically over Laurent polynomials in $z_j = e^{i p_j}$).
  - Single-link impulse weights: $386/1024 = 0.376953125$ each on $\pm 1$ on BCC $L=4$ ($3/8$ each in the infinite-lattice limit; $1/4$ moving). In the `CRY-817` two-slit setup on $\mathbb{Z}_4^4$, each single-link slit has $770/1024 = 0.751953125$ of its squared norm on the frozen bands, which carry $-0.026576$ out of $A_1 = -3/64 = -0.046875$ at the destructive link.
- **Combined walk $V^*(k)$ (`combined_results.json`):**
  - Exact charpoly $(\lambda-1)(\lambda+1)(\lambda^2-2C\lambda+1)(\lambda^4-2\Pi\lambda^2+1)$ verified via `DomainMatrix` over $\mathbb{Z}[t_x,t_y,t_z]$.
  - Exact dimensions across the full $4\pi$-periodic zone: $(1,1)$ whenever $\Pi \neq 1$ (generic $k$, generic axes, generic face diagonals, generic body diagonals, $(\pi,0,0)$, $(\pi,\pi,\pi)$); $(3,3)$ when $\Pi = 1, C = 0$ (e.g. $(\pi,\pi,0)$); $(5,3)$ when $\Pi = 1, C = +1$ (e.g. $(0,0,0), (2\pi,2\pi,0)$); $(3,5)$ when $\Pi = 1, C = -1$ (e.g. $(2\pi,0,0), (2\pi,2\pi,2\pi)$).
  - Exact polynomial eigenvectors $v_+(c, s)$ and $v_-(c, s)$ in `(1_+, 1_-, phi_0, phi_1, phi_2, phi_0^-, phi_1^-, phi_2^-)` verified modulo $c_a^2+s_a^2=1$ with norms $\|v_\pm\|^2 = (1 \mp C)(1 - \Pi)$.
  - Real-space CLSs on the half-step lattice $\frac{1}{2}\mathbb{Z}_8^3$: 29 active sites inside a $5\times 5\times 5$ half-step box (160 nonzero link amplitudes), residual $\le 1.18 \times 10^{-16}$.
  - Bloch current $\langle \hat v_\pm | J_a | \hat v_\pm \rangle \le 1.04 \times 10^{-16}$ (analytically $0$). Cross-band current $\langle \hat v_+ | J_a | \hat v_- \rangle$ up to $0.492$.
  - Spine audit: Maxwell witness overlap $\le 5.8 \times 10^{-16}$ (identically $0$); Dirac octet projector $q = (1 - \mathrm{Rev})/2$ has exact weight $\langle \hat v_\pm | q | \hat v_\pm \rangle = \frac{2 - \cos k_x - \cos k_y - \cos k_z + \Pi}{8(1 \mp C)}$ ($100\%$ of $q$ in $\omega=0$ at $k=0$, $0$ on cube axes, $75\%$ of $q$ in $\omega \in \{0,\pi\}$ at $(\pi,\pi,0)$).

## Failed predictions / slips (reported plainly)

1. **P3 axis guess for $V^*(k)$:** The tentative guess in P3 (from reading `CRY-616`) that the $\lambda = -1$ mode on a cube axis lies in `1_-` was **false**. On the $x$-axis $k=(k_x,0,0)$, BOTH $\lambda = +1$ and $\lambda = -1$ lie purely in the $(\mathbf{1}_+, \phi_0)$ plane ($\mathrm{Rev} = +1$), with unit vectors $\cos(k_x/4)\,\mathbf{1}_+ + \sin(k_x/4)\,\phi_0$ and $-\sin(k_x/4)\,\mathbf{1}_+ + \cos(k_x/4)\,\phi_0$.
2. **P4 link-pair balance on $V^*(k)$:** Unlike the scattering walk ($|v_j|^2 = |v_{j+4}|^2$ identically), $V^*(k)$ mixes $\mathrm{Rev} = +1$ and $\mathrm{Rev} = -1$ off the axes, giving link-pair imbalance $|v_j|^2 - |v_{j+4}|^2$ up to $0.4977$ (while true Bloch current $J_a(k) = i V^{*\mathsf T}\partial_{k_a} V^*$ vanishes identically). Also, unlike $W(p)$, $V^*(k)$'s frozen bands carry nonzero vertex-sum amplitude $u_8^T v_\pm \propto 1 - \Pi$.
3. **Numerical solver slip (caught and fixed):** `np.linalg.eig` on the $2048 \times 2048$ matrix $U_{\mathbb{Z}_4^4}$ produced non-orthogonal eigenvectors within the 770-fold degenerate $\pm 1$ eigenspaces (`|U Q_+ - Q_+| = 0.65`, giving an unphysical `1.993` norm fraction). Replaced by `np.linalg.eigh((U + U^T)/2)`, which uses the symmetric cosine operator $\cos\omega$ and achieves machine-precision orthonormality ($10^{-16}$).

## Limits

- Results are exact symbolically (SymPy / `DomainMatrix` over $\mathbb{Z}[t_x,t_y,t_z]$ and polynomial reduction mod $c_a^2+s_a^2=1$) and verified numerically on finite tori ($L=3, 4$ on $\mathbb{Z}^4$/BCC, $M=8$ on $\frac{1}{2}\mathbb{Z}^3$) at float64 precision; no Lean file was requested or written for I2.
- The coupled two-hand Dirac step $W_R(k,m) = (\cos m - \sin m\,K)\,\mathrm{diag}(V^*, V_R)$ rotates the $\pm 1$ frozen subspaces into $e^{\pm i m}$ ($\omega = \pm m$) and $-e^{\pm i m}$ ($\omega = \pi \pm m$) by the relation $T_1 V_L T_1^{-1} = V_R^{-1}$; this is inferred algebraically from `DiracOnThePair.lean` / `spine/quantum-equations.md` and was not separately diagonalized in `combined_walk.py`.
