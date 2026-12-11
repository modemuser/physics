# run2251: Screen dynamics on E8: golden cat map Sigma vs bracket triangle

## Search summary (before predictions)

- `registry.py find "I + W"` and `seen.py`: `CRY-NEW-5` (`run2247`) is the only record mentioning `I + W`, where $\Sigma = I + W + W^{-1}$ is used statically as an inflation matrix on $V_5$ ($\det = 1$, eigenvalues $\varphi$ on $V_{(5,1)}$ and $-1/\varphi$ on $V_{(5,2)}$). Nothing iterates $\Sigma$ dynamically on a lattice cloud or folds it as a hyperbolic torus automorphism (golden cat map) on $V_5 / A_4$.
- `registry.py find bracket triangle sum dynamics` and `seen.py`: `CRY-1888` proves that paths of two roots close a triangle on $\Lambda_{E_8}$ exactly when the $E_8$ bracket $[e_\alpha, e_\beta]$ is nonzero (2240 triangles at a point); `CRY-2015` traces two chronon pairs through the bracket. No run iterates bracket-triangle fusion as a dynamical map on a cloud or compares its correlation decay and 3D shape evolution against $\Sigma$.
- `CRY-080` and `CRY-1287` contrast $E_8$'s period-30 tick $W$ with hyperbolic escape above $E_9$; `BOT-146` tracks forgetting/mixing streams.

What is new: direct comparison of dynamical Rule 1 ($\Sigma = I + W + W^{-1}$, unfolded on $\Lambda_{E_8}$ and folded as the golden cat map on $\mathbb{T}^4 = V_5 / A_4$) and control Rule 2 (the $E_8$ bracket triangle $\alpha + \beta \to \gamma$, both as exact bilinear root-cloud convolution and as a lattice walk) across (a) hidden-plane $V_{(5,2)}$ correlation decay, (b) 3D shape evolution under $\Pi_5$ and $v_{C_4}$, and (c) return/periodicity structure.

## What is tested and why

1. **Exact algebra of Rule 1 ($\Sigma = I + W + W^{-1}$):** Verify $\Sigma \in M_8(\mathbb{Z})$, $\Sigma^T C_8 = C_8 \Sigma$, eigenvalues $3$ on $b$, $-1$ on $u_2$ (which is an $E_8$ root, $|u_2|^2 = 2$), $0$ on $V_3$, $\varphi = (1+\sqrt{5})/2$ on $V_{(5,1)}$, and $-1/\varphi$ on $V_{(5,2)}$, with $(\Sigma^2 - \Sigma - I)P_5 = 0$. On $A_4 \subset V_5$, $\Sigma_{A_4} \in \mathrm{SL}_4(\mathbb{Z})$ ($\det = 1$) defines a hyperbolic torus automorphism (4D golden cat map) on $\mathbb{T}^4 = V_5 / A_4$.
2. **Rule 1A (Unfolded $\Sigma$ on $\Lambda_{E_8}$ clouds, $t = 0..15$) and $W$ baseline ($t = 0..30$):** Track hidden-plane $V_{(5,2)}$ variance ratio and autocorrelation, 3D inertia ratios under $\Pi_5$ and $v_{C_4}$, and exact point-return classes across all 240 roots and the 2401-point $E_8$ ball $|x|^2 \le 4$.
3. **Rule 1B (Folded golden cat map $\Sigma_{A_4}$ on $\mathbb{T}^4 = V_5 / A_4$, $t = 0..15$):** Iterate a localized cloud of 4000 points and a uniform 20000-point torus ensemble, measuring (a) hidden-plane autocorrelation of smooth trigonometric vs discontinuous/piecewise hidden-plane observables and exact dual Fourier-mode growth $\|(\Sigma_{A_4}^T)^t k\|$, (b) 3D inertia ratios under $v_{C_4}$ relative to the fundamental cell $[-1/2, 1/2)^4$ and the $A_4$ Voronoi cell, and (c) exact Pisano periods $\pi(N)$ on torsion grids $\frac{1}{N} A_4 / A_4$ plus the glue-coset orbit on $E_8 / (A_4^{\text{still}} \oplus A_4)$.
4. **Rule 2 (Control: $E_8$ bracket triangle $\langle \alpha, \beta \rangle = -1$, $\alpha + \beta = \gamma$):**
   - **Rule 2A (Exact bilinear root-cloud convolution, $t = 0..30$):** Precompute exact 56 ordered bracket pairs per root and iterate $p_{t+1}(\gamma) \propto \sum_{\alpha+\beta=\gamma} p_t(\alpha) p_t(\beta)$ on: (i) a symmetric (zero-dipole) anisotropic $V_{(5,2)}$ root cloud, (ii) an off-center 57-root cap ($\langle \alpha, \alpha_0 \rangle \ge 1$), (iii) the 72-edge $A_8$ nine-cell root cloud vs the 8 single-direction nine-cell roots, and (iv) small quadrupole vs dipole perturbations around uniform $u = 1/240$. Verify linearized adjacency eigenvalues $\{56^1, 28^8, 8^{35}, (-2)^{112}, (-4)^{84}\}$ (giving zero-sum linearized factors $1, 2/7, -1/14, -1/7$).
   - **Rule 2B (Multi-step bracket lattice walk, $t = 0..20$):** Evolve 4000 walkers by $x_{t+1} = x_t + (\alpha_t + \beta_t)$ starting from the isotropic $|x|^2 \le 4$ ball and from an anisotropic initial set, tracking 3D inertia ratios under $\Pi_5$ and $v_{C_4}$, variance diffusion, and returns to the origin.

## Predictions (written before running)

- **D1 (Hidden-plane correlation decay):**
  - Unfolded Rule 1 decays identically as $\varphi^{-2t} \approx 0.381966^t$ for hidden-plane variance $\langle |x_{(5,2)}(t)|^2 \rangle / \langle |x_{(5,2)}(0)|^2 \rangle$ and $(-\varphi)^{-t}$ for linear autocorrelation.
  - On the 4-torus $\mathbb{T}^4 = V_5 / A_4$, dual wavevectors grow as $\|(\Sigma_{A_4}^T)^t k\| \sim \varphi^t$, so a non-smooth / discontinuous hidden-plane observable whose Fourier coefficients decay as $\|k\|^{-2}$ decays as $O(\varphi^{-2t})$ (or algebraic/exponential envelope near $\varphi^{-2t}$), while a smooth trigonometric observable $\cos(2\pi c_0)$ decays super-exponentially once stretched beyond the coarse scale.
- **D2 (3D shape under $\Pi_5$ and $v_{C_4}$: does the $4:1:1$ cigar round off?):**
  - **No, under Rule 1.** Under $\Pi_5$, $\Sigma|_{V_3} = 0$ annihilates $V_3$ on the first step, collapsing the static $4:1:1$ cigar (`0.25:0.25:1`) directly to a 1D line (`0:0:1`) along $(1, 1, -1)$ for all $t \ge 1$. Under $v_{C_4}$, an unfolded full-$E_8$ cloud collapses to a 1D line along $(4, 2, 4)$ at rate $(\varphi/3)^{2t} \approx 0.2909^t$, and an unfolded zero-$b$ ($V_5$) cloud collapses to a 2D ellipse (`0 : 0.5136 : 1`). On the torus $V_5 / A_4$, a localized patch mixes rapidly into the fundamental cell, whose 3D $v_{C_4}$ inertia ratios settle to a non-spherical 3D triaxial shape (`~0.199 : 0.705 : 1` for the Euclidean $V_5$ tensor, weighted by the lattice basis), not `1:1:1`.
- **D3 (Returns):**
  - On unfolded $\Lambda_{E_8}$, $W$ alone has exact period 30; under $\Sigma$, every point with nonzero $b$ or $V_{(5,1)}$ escapes to infinity; $V_3$ collapses to $0$ in 1 step; $V_2 = \mathbb{Z} u_2$ (including roots $\pm u_2$) has exact period 2 ($\Sigma u_2 = -u_2$); $V_2 \oplus V_3$ is pre-periodic with period 2.
  - On $\mathbb{T}^4 = V_5 / A_4$, generic continuous points are aperiodic/mixing, rational torsion grids $\frac{1}{N} A_4 / A_4$ return with exact Pisano periods $\pi(N)$ ($3, 8, 6, 20, 24, 16, 12, 60, \dots$), and the 5 glue cosets of $E_8 / (A_4^{\text{still}} \oplus A_4)$ return with exact period 4 ($\Sigma \equiv 3 \pmod 5$).
- **D4 (Rule 2 control: bracket triangle):**
  - Linearized zero-sum spectrum around uniform $1/240$ is $\{1^8, (2/7)^{35}, (-1/14)^{112}, (-1/7)^{84}\}$.
  - For a symmetric (zero-dipole) anisotropic root cloud, hidden-plane quadrupole deviation decays exponentially at rate $(2/7)^t \approx 0.2857^t$ (faster than $\varphi^{-2t}$), and the 3D shape restores the static isotropic $4:1:1$ cigar (`0.25:0.25:1`) under $\Pi_5$ and `0.5:1:1` under $v_{C_4}$ (so it does not round off either).
  - For an off-center (nonzero dipole) cloud, the marginal $+1$ eigenvalue prevents exponential relaxation to uniform $1/240$ and instead drives a persistent dipole fixed profile (or very slow $1/t$ algebraic drift; test and report plainly).
  - Proper root subsystems ($A_8$: 72 nine-cell edges, $A_4$: 20 movers) remain closed; the 8 single-direction nine-cell roots have 0 internal bracket pairs and die at $t = 1$.
  - The lattice bracket walk diffuses isotropically in $\mathbb{R}^8$ ($\langle |x_t|^2 \rangle \approx \langle |x_0|^2 \rangle + 2t$), maintaining the `0.25:0.25:1` $\Pi_5$ cigar and `0.5:1:1` $v_{C_4}$ shape while return probability drops toward 0.

## Results (verified by rerun diff against out.txt)

1. **Exact algebra:**
   - $\Sigma = I + W + W^{-1} \in M_8(\mathbb{Z})$ is $C_8$-symmetric ($\Sigma^T C_8 = C_8 \Sigma$), sends $b \mapsto 3b$, $u_2 \mapsto -u_2$ (with $u_2 = (1,2,2,3,2,2,1,1)$ a root of $|u_2|^2 = 2$), kills $V_3$ ($\Sigma P_3 = 0$), and satisfies $(\Sigma^2 - \Sigma - I)P_5 = 0$.
   - Restricted to $A_4 \subset V_5$, $\Sigma_{A_4}$ is unimodular integer ($\det = 1$) and acts on the 5 glue cosets of $E_8 / (A_4^{\text{still}} \oplus A_4)$ as multiplication by $3 \pmod 5$ (period $4$).
   - Static isotropic $E_8$ 3D covariance eigenvalues are exact: $[1, 1, 4]$ under $\Pi_5$ (`0.25:0.25:1`, sphericity $0.39685$) and $[4, 8, 8]$ under $v_{C_4}$ (`0.5:1:1`, sphericity $0.79370$).
   - Zero-$b$ roots in $\Phi_{E_8}$ count $28$. Adjacency $A_{+1}$ ($\langle \alpha, \beta \rangle = +1$) has exact spectrum $\{-4^{84}, -2^{112}, 8^{35}, 28^8, 56^1\}$.

2. **(a) Hidden-plane $V_{(5,2)}$ correlation decay:**
   - **Rule 1A (unfolded):** Step-1 hidden-plane variance ratio on the 240 roots is $0.38196601 = \varphi^{-2}$ identically for all $t$, and linear autocorrelation follows $(-\varphi)^{-t}$.
   - **Rule 1B (golden cat map on $\mathbb{T}^4 = V_5 / A_4$):** Dual wavevector RMS norm grows as $1.00 \to 1.58 \to 2.12 \to 3.61 \to 5.70 \to 9.30 \to 15.00$ ($\sim \varphi^t$). On the $12^4$ ensemble ($20736$ points), single cosine harmonic $\cos(2\pi c_0)$ drops to $0.00000$ at $t=1$ (exact dual-mode orthogonality); non-smooth hidden-plane observables drop quickly at $t=1, 2$: cone $|x_{(5,2)}|$ goes $1.0 \to 0.14491 \to 0.02348 \to 0.01430$ and disc indicator $\mathbf{1}_{|x_{(5,2)}| \le 0.45}$ goes $1.0 \to 0.16786 \to -0.02026 \to 0.00807$ before hitting the Monte Carlo sampling floor ($\sim 0.007$) by $t \ge 3$ (notice these decay even faster than $\varphi^{-2t} = 0.38197, 0.14590$ at $t=1,2$ because the 4-torus stretches $V_{(5,1)}$ by $\varphi^t$ simultaneously). The localized torus patch's Voronoi hidden-plane variance ratio rises from $0.0525$ ($t=0$) through $0.0200$ ($t=1$), $0.0077$ ($t=2$), $0.0678$ ($t=4$) to $1.0131$ ($t=8$) and $0.9945$ ($t=15$) as it wraps around $\mathbb{T}^4$.
   - **Rule 2A (bracket control):** For `sym40` (zero dipole), hidden-plane variance deviation decays exponentially with ratio $0.251322$ at $t=3/t=2$ ($L_2$ norm $0.111803 \to 0.028422 \to 0.005488 \to 0.000120$ at $t=5$ and $0$ by $t=10$), while the pure linearized quadrupole perturbation `pert_quad` matches $(2/7)^t$ with $t=3/t=2$ ratio $0.285828$ (vs $2/7 = 0.285714$). By contrast:
     - `cap57` ($\langle \alpha, \alpha_0 \rangle \ge 1$) collapses to the single root $\{\alpha_0\}$ at $t=1$ (`max_p = 1.0`, `supp = 1`, `hid_dip = 1.20300`) and **extinguishes at $t=2$** (`alive = False`).
     - `hemi` ($\langle \alpha, \alpha_0 \rangle \ge 0$, `supp = 183`) focuses nonlinearly onto $\alpha_0$ instead of relaxing (`max_p = 0.00546 \to 0.00787 \to 0.11423 \to 0.67003 \to 0.99741 \to 0.99999$ at $t=0,1,5,10,20,30$; `hid_dip = 0.19064 \to 1.20299`).
     - Small dipole perturbation `pdip` ($\epsilon = 0.05$) stays virtually frozen at `l2_unif = 0.001222`, `hid_dip = 0.00416` across $t = 0..30$.

3. **(b) 3D shape evolution (does the $4:1:1$ cigar round off?):**
   - **Rule 1A (unfolded $\Sigma$ on 240 roots):**
     - $\Pi_5$: `0.25 : 0.25 : 1.0` at $t=0$ collapses immediately to `0.0 : 0.0 : 1.0` (1D line) for all $t \ge 1$ because $\Sigma|_{V_3} = 0$.
     - $v_{C_4}$: `0.5 : 1.0 : 1.0` at $t=0 \to$ `0.09851 : 0.31386 : 1.0` ($t=1$) $\to$ `0.00031 : 0.00498 : 1.0` ($t=5$) $\to$ `0.0 : 1e-5 : 1.0` ($t=10$), collapsing to a 1D line along $b$ (sphericity $0.7937 \to 0.00019$).
     - On zero-$b$ roots (`28` roots), $\Pi_5$ collapses to `0:0:1` at $t=1$ and $v_{C_4}$ collapses to the 2D ellipse `1e-5 : 0.51355 : 1.0` by $t=10$.
   - **Rule 1B (golden cat map on $\mathbb{T}^4 = V_5 / A_4$):** Under $v_{C_4}$, the uniform $A_4$ Voronoi cell has intrinsic ratios `0.19903 : 0.70367 : 1.0` (sphericity `0.51932`; coordinate cube `[-1/2, 1/2)^4` is basis-skewed `0.5 : 1.0 : 1.0`). A localized torus patch (`0.48232 : 0.93740 : 1.0` at $t=0$) stretches into a thin filament (`0.01051 : 0.36842 : 1.0` at $t=4$) and mixes by $t = 8$ to `0.20039 : 0.74476 : 1.0` (`0.19789 : 0.67989 : 1.0` at $t=15$). Under $\Pi_5$, all of $V_5 / A_4$ maps identically to $0$.
   - **Rule 2A & 2B (bracket control):**
     - `sym40`: $\Pi_5$ stays fixed at `[0.25, 0.25, 1.0]` and $v_{C_4}$ relaxes from `[0.54882, 0.78452, 1.0]` to `[0.5, 1.0, 1.0]` by $t=10$.
     - `hemi`: $\Pi_5$ stays `[0.25, 0.25, 1.0]` while $v_{C_4}$ narrows to `[0.40036, 0.73062, 1.0]` by $t=30$.
     - Lattice bracket walk (4000 walkers, $t=0..20$): isotropic walk diffuses linearly ($\langle r^2 \rangle = 3.79 \to 43.79$, $\Delta = 2.0$ per step) while preserving $\Pi_5 = [0.2427, 0.24606, 1.0]$ and $v_{C_4} = [0.51127, 0.94242, 1.0]$; `sym40`-coupled walk ($\langle r^2 \rangle = 2.00 \to 42.07$) evolves from $\Pi_5 = [0.17691, 0.28796, 1.0]$ back to $[0.24032, 0.24943, 1.0]$ and $v_{C_4}$ to $[0.53313, 0.94640, 1.0]$.
   - **Neither Rule 1 nor Rule 2 rounds off the $4:1:1$ cigar.**

4. **(c) Returns and periodic orbits:**
   - $W$ baseline: $W^{30} = I$ on all 240 roots; the 57-root anisotropic cap returns identically at $t=30$ (`var ratio = 1.0`).
   - Rule 1A on 240 roots: `0` fixed at $0$, `6` killed at $t=1$ ($V_3$), `2` period-2 ($\pm u_2$), `0` preperiodic, `232` escape.
   - Rule 1A on 2401 ball points $|x|^2 \le 4$: `1` fixed at $0$, `6` killed at $t=1$, `2` period-2, `12` pre-periodic of period 2 (in $V_2 \oplus V_3$), `2380` escape.
   - Rule 1B on $\mathbb{T}^4$: exact Pisano periods on $\frac{1}{N} A_4 / A_4$ for $N = 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 20$ are `3, 8, 6, 20, 24, 16, 12, 60, 24, 40, 60`.
   - Rule 2A: isolated 8-root nine-cell directions extinguish at $t=1$ (`alive = False`); the 72-edge $A_8$ nine-cell root system stays closed on its 72 roots for $t=0..10$ (`l2_unif(10) = 0.098601`). Rule 2B walk return fraction drops from `0.00100` (`t=0`) to `0.00025` (`t=1`) and `0.00000` by $t=10$.

5. **Artifacts produced:** `out.txt`, `results.json`, `correlation_decay.svg`, `shape_evolution_3d.svg`.

## Verdicts on Predictions

- **D1 (Hidden-plane decay): Confirmed with nuance.** Unfolded $\Sigma$ decays identically as $\varphi^{-2t}$. On the torus $\mathbb{T}^4$, smooth cosine harmonics orthogonalize in 1 step ($C(1)=0$), and non-smooth hidden-plane observables drop at least as fast as $\varphi^{-2t}$ at $t=1, 2$ before reaching the $12^4$ Monte Carlo noise floor ($\sim 0.007$).
- **D2 (3D shape / cigar test): Confirmed completely.** The $4:1:1$ cigar never rounds off under either rule: unfolded $\Sigma$ collapses $\Pi_5$ to a 1D line (`0:0:1`) at $t=1$ and $v_{C_4}$ to a 1D line along $b$, the $\mathbb{T}^4$ Voronoi cell settles at `0.199:0.704:1` under $v_{C_4}$ (and $0$ under $\Pi_5$), and the bracket restores the static `0.25:0.25:1` ($\Pi_5$) cigar and `0.5:1:1` ($v_{C_4}$) ellipsoid. Rounding off the cigar requires fixing $\Pi_5$'s non-isometric $q_5$ metric (`CRY-NEW-4`, `CRY-NEW-6`), not dynamical mixing inside $E_8$.
- **D3 (Returns): Confirmed.** Exact return counts on 240 roots and 2401 ball points plus Pisano periods $\pi(N)$ and mod-5 glue period $4$ all match prediction.
- **D4 (Rule 2 bracket control): Confirmed with sharper off-center behavior.** Zero-dipole clouds relax at $(2/7)^t$ (linearized) and $(2/7)^{t} \sim 0.251$ nonlinearly, faster than $\varphi^{-2t}$. The off-center surprise is sharp: an isolated cap $\langle \alpha, \alpha_0 \rangle \ge 1$ (`cap57`) collapses to $\{\alpha_0\}$ at $t=1$ and dies at $t=2$, and a full hemisphere $\langle \alpha, \alpha_0 \rangle \ge 0$ (`hemi`) undergoes nonlinear runaway concentration onto $\alpha_0$ (`max_p = 0.99999` at $t=30$), whereas a $5\%$ pure dipole perturbation (`pdip`) stays frozen at $0.001222$ across 30 steps.

## Limits

- Classical density / trajectory and bilinear root-convolution tests only (no unitary quantum walk on $\Lambda_{E_8}$ or $\mathbb{T}^4$).
- Monte Carlo torus autocorrelation on $12^4 = 20736$ points resolves decay down to sampling noise $\sim 0.007$ ($t \le 3$); higher-precision Fourier-series integration was not implemented.
- Standard reflection order only.

