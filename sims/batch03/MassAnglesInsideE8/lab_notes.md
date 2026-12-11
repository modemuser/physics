# Lab Notes: MassAnglesInsideE8 (Queue Item B6)

## Searched first

Ran two distinct pairs of searches before computing:
1. `.venv/bin/python scripts/registry.py find mass angle Theta E8` (455 records, including `CRY-576`, `CRY-632`, `CRY-350`, `BOD-015`) and `.venv/bin/python scripts/seen.py hierarchy Planck electron mass angle` (9 lines, including `MAP.md`, `notes/two-ninths-dossier.md`, `CRY-658`, `CRY-670`, `sims/run1744/lab_notes.md`).
2. `.venv/bin/python scripts/registry.py find stretch E10 Coxeter growth` (65 records, including `CRY-330`, `CRY-583`, `CRY-781`, `CRY-265`) and `.venv/bin/python scripts/seen.py alpha_G gravitation Planck step` (11 lines, including `CRY-582`, `CRY-604`, `sims/run1641/lab_notes.md`, `sims/run1650/lab_notes.md`).

Read records: `CRY-576`, `CRY-632`, `CRY-582`, `CRY-604`, `CRY-781`, `CRY-265`, `CRY-710`, plus `CRY-704`, `CRY-330`, `CRY-337`, `CRY-353`, `CRY-354`, `CRY-568`, `CRY-386`, and `tower/e8.py`.

Key facts found in the registry before computing:
- `CRY-576` & `CRY-632`: On the 1920-root walk of $E_{12}$ and the 240-root inner walk $A(\xi) = \operatorname{Rev}_{240}\operatorname{diag}(e^{i\xi\cdot e})(2J/240 - I)$, the mass angle $\theta(\xi) = \mu(\xi)$ satisfies $\cos\theta = \Theta(\xi) = \frac{1}{240}\sum_{e \in \Phi(E_8)} \cos(\xi \cdot e)$, with root moments $\sum_e (\xi\cdot e)^2 = 60|\xi|^2$, $\sum_e (\xi\cdot e)^4 = 36|\xi|^4$, $\sum_e (\xi\cdot e)^6 = 30|\xi|^6$, and $\Theta$ values computed for $Q(E_8)/N Q(E_8)$ at $N = 2..7$ (min $\Theta = -1/15$, never $-1$; $\Theta = 0$ on 17280 classes at $N = 4$).
- `CRY-582` & `CRY-604`: With action = reaction and the heaviest body ($\nu_{\max} = \pi/2$) marking every tick, $G = 24/(\pi^2(3G_0 - 1)) = 0.7648\text{ axis-steps}^2$ ($\ell_P = 0.8745\text{ steps}$, $1\text{ step} = 1.1435\,\ell_P$, $1\text{ tick} = 1.1435\, t_P$); `CRY-604` shows this is an upper bound for $G$ ($T \ge 6.359 W$), with open parameter $T/W$.
- `CRY-781`, `CRY-330`, `CRY-265`, `CRY-583`: The Coxeter turn $T_N$ above $E_9$ is a boost of rapidity $\ln\lambda_N$ on a $(1,1)$ null plane $(v_+, v_-)$ plus orthogonal rotations on the remaining $N-2$ dimensions, with $\lambda_{10} = 1.1762808183...$ (Lehmer's number), $\lambda_{11} \approx 1.230391$, $\lambda_{12} \approx 1.261231$, $\lambda_{13} \approx 1.28064$, approaching the Plastic number $\rho \approx 1.324718$.
- `CRY-710` & `CRY-704`: The day's zonotope volume $Vp_k$ of the first $k$ links grows as $k^8 / (3^4 5^6) + O(k^6)$ on each residue class mod 15; the charged-lepton lead at $(11, 20, 28)$ sits inside the first 30 links and has no derivation for the window lengths.

## Tested

We will compute (using `.venv/bin/python` with `tower/e8.py`, `fractions`, `sympy`, and `mpmath` at `mp.dps = 30`):
1. **Exact root-sum moments and Taylor expansion**:
   Verify over all 240 roots in `tower/e8.py` that $\frac{1}{240}\sum_{e\in\Phi(E_8)}(\xi\cdot e)^2 = \frac{1}{4}|\xi|^2$ identically as a polynomial in $\xi_1,\dots,\xi_8$, plus the quartic and sextic isotropic moments, giving $\Theta(\xi) = 1 - \frac{1}{8}|\xi|^2 + O(|\xi|^4)$ and $\theta(\xi) = \frac{1}{2}|\xi| + O(|\xi|^3)$.
2. **Exact/30-digit spectrum of $\Theta(\xi)$ and $\theta(\xi)$ at special inner momenta**:
   - $\xi = 2\pi\alpha/N$ for roots $\alpha$ (all 240 roots have $|\alpha|^2=2$, and by $W(E_8)$-invariance of $\Theta(\xi)$ give a single value at each $N$) and all 8 fundamental weights $\omega_1,\dots,\omega_8$ (computed from $C^{-1}$ in `tower/e8.py`), for $N = 1..20$ and $N = 30, 60, 120, 240$.
   - Full coset enumeration on $Q(E_8)/N Q(E_8)$ for $N = 1..7$ (and orbit/minimal-norm search for $N = 8..20, 30, 60, 120, 240$) to determine the exact smallest nonzero mass angle $\theta_{\min}(N)$ at each $N$ and its asymptotic scaling as $N \to \infty$.
   - Direct check of `CRY-632`'s $240\times 240$ matrix $A(\xi) = \operatorname{Rev}_{240}\operatorname{diag}(e^{i\xi\cdot e})(2J/240 - I)$ eigenvalues $e^{\pm i\mu}$ against $\theta(\xi)$ and $\Theta(\xi)$.
3. **Suppression mechanisms vs hierarchy / $\alpha_G$ targets**:
   Compare against measured targets `'from memory, to be checked'`:
   $m_e / M_{\text{Pl}} \approx 4.185 \times 10^{-23}$ (and tick-scaled $\theta_e \approx 1.1435 \, m_e / M_{\text{Pl}} \approx 4.786 \times 10^{-23}$),
   $m_p / M_{\text{Pl}} \approx 7.685 \times 10^{-20}$,
   $\alpha_G = G m_p^2 / (\hbar c) \approx 5.906 \times 10^{-39}$,
   $\alpha_G^{(e)} = G m_e^2 / (\hbar c) \approx 1.751 \times 10^{-45}$.
   Compute:
   - Exact rational denominator $N$ needed for $\theta_{\min}(N) \approx 4.185 \times 10^{-23}$ (and $4.786 \times 10^{-23}$).
   - Exact Coxeter eigenvalues $\lambda_N$ for $E_{10}, E_{11}, E_{12}, E_{13}$ and Plastic limit $\rho$, and exact step counts $k$ for $\lambda_N^{-k}$ to reach $m_e/M_{\text{Pl}}$ and $\alpha_G$.
   - Day-volume scaling $Vp_k \sim k^8 / (3^4 5^6)$ (`CRY-710`/`CRY-704`): exact $k$ needed for $Vp_k \sim 10^{22}$ or $1/Vp_k \sim 4.185\times 10^{-23}$.
   - Check whether any framework quantity fixes $N \sim 10^{23}$, $k \sim 318$ (or $k \sim 208..318$), or $k \sim 3600$ without putting a large number in.

## Predicted (written before computing)

1. **Taylor expansion**: Because $E_8$ has 240 roots of norm-squared $2$ and $W(E_8)$ acts irreducibly on $\mathbb{R}^8$, the quadratic moment tensor is isotropic: $\sum_{e\in\Phi(E_8)} e_i e_j = \frac{240 \cdot 2}{8} \delta_{ij} = 60\delta_{ij}$, so $\frac{1}{240}\sum_e (\xi\cdot e)^2 = \frac{1}{4}|\xi|^2$. Therefore $\Theta(\xi) = 1 - \frac{1}{8}|\xi|^2 + \frac{1}{160}|\xi|^4 - \dots$ and $\theta(\xi) = \frac{1}{2}|\xi| + O(|\xi|^3)$ (specifically $\theta(\xi) = \frac{1}{2}|\xi|(1 - \frac{1}{240}|\xi|^2 + O(|\xi|^4))$, wait: let's check the $|\xi|^3$ term: $\cos\theta = 1 - \theta^2/2 + \theta^4/24 = 1 - r/8 + r^2/160 \implies \theta^2/2 = r/8 - r^2/160 + r^2/384$ since $\theta^4/24 = (r/4)^2/24 = r^2/384$, wait $1/384 - 1/160 = (5-12)/1920 = -7/1920$, so $\theta^2 = r/4 - 7r^2/960$, hence $\theta = \frac{1}{2}\sqrt{r}(1 - \frac{7}{480}r + O(r^2))$! We will verify this exact $|\xi|^3$ coefficient $-7/960 |\xi|^3$).
2. **Smallest nonzero mass angle $\theta_{\min}(N)$ and scaling**:
   Since $Q(E_8)$ is even and self-dual ($P(E_8) = Q(E_8)$), $\Theta(\xi) = 1$ iff $\xi \in 2\pi Q(E_8)$, and the shortest nonzero vectors in $Q(E_8)$ are the 240 roots with $|\alpha|^2 = 2$. Hence for $\xi = 2\pi v/N$ ($v \in Q(E_8)\setminus N Q(E_8)$) at large $N$, the minimum distance to $2\pi Q(E_8)$ is $\frac{2\pi\sqrt{2}}{N}$, attained when $v$ is a root $\alpha$. Thus $\theta_{\min}(N)$ decays as a **power law** $1/N$ (NOT exponentially small!):
   $$\theta_{\min}(N) = \frac{\pi\sqrt{2}}{N} + O(N^{-3}) \approx \frac{4.4428829...}{N}.$$
   For fundamental weights $\omega_i$: since $E_8$ is self-dual, all $\omega_i \in Q(E_8)$ with even norm-squares $|\omega_i|^2 \ge 2$ (with $\omega_8 = \theta_{\text{top}}$ having $|\omega_8|^2 = 2$, and the other $\omega_i$ having larger even norm-squares, so giving larger $\theta \approx \pi|\omega_i|/N$ at large $N$, or aliasing into smaller-norm coset representatives at small $N$).
   Wait: at very small $N$ ($N=2, 3$), $\theta_{\min}(N)$ is strictly smaller than $\pi\sqrt{2}/N$ because $\Theta(\xi)$ bends down slower than $1 - r/8$ when $r$ is large ($\Theta = 1/15 \implies \theta \approx 1.504$ at $N=2$ vs $\pi\sqrt{2}/2 \approx 2.221$).
3. **Suppression mechanisms**:
   - Rational $N$ in $Q(E_8)/N Q(E_8)$: reaching $\theta \approx 4.185 \times 10^{-23}$ requires $N \approx \pi\sqrt{2}/(4.185\times 10^{-23}) \approx 1.06 \times 10^{23}$ (a huge integer put in by hand).
   - Coxeter stretch $\lambda_{10} = 1.1762808183...$: reaching $\lambda_{10}^{-k} \approx 4.185 \times 10^{-23}$ requires $k = \ln(4.185\times 10^{-23})/\ln(\lambda_{10}^{-1}) \approx 317.4$ turns (317 or 318 turns); for $E_{12}$ ($\lambda_{12} \approx 1.261231$) it requires $k \approx 222$ turns; for $\alpha_G \approx 5.9 \times 10^{-39}$, $k \approx 542$ turns of $T_{10}$. Nothing in the framework selects $k \approx 318$, and moreover $T_{10}$ acts on $Q(E_{10})$ by growing $v_+$ at $\lambda^k$ while shrinking $v_-$ at $\lambda^{-k}$, not producing a small inner momentum inside $E_8$.
   - Day-volume polynomial $Vp_k \sim k^8 / (3^4 5^6)$: reaching $10^{22}$ requires $k \sim (1.2656\times 10^{28})^{1/8} \approx 3258$ (or $\sim 3900$ for $2.4\times 10^{22}$), again with no mechanism selecting $k$ (and the day has period 30 while `CRY-710` only used $k \le 28$).
   - **Overall prediction**: Inside $E_8$'s inner-momentum mechanism (`CRY-576`, `CRY-632`), a tiny mass angle of $10^{-22}$ is **not natural** (it requires either an unmotivated $N \sim 10^{23}$ or a huge step count $k \sim 318$..$3600$ put in by hand; for small natural $N$, $\theta_{\min}(N) \sim O(1/N)$ is $O(0.1..1.5)$). Thus the hierarchy / $\alpha_G$ cannot fall out of `Theta(xi)` at small $N$ and remains `OUT OF REACH` without a separate dynamical/dimensional-transmutation scale-generation mechanism (`CRY-353`, `CRY-354`, `CRY-582`).

## Results

Script: `sims/batch3/MassAnglesInsideE8/analyze_e8_mass_angles.py` (`.venv/bin/python`, `sympy` exact + `mpmath` at `mp.dps = 30`, `numpy`/`scipy` for $240\times 240$ checks and $N = 1..7$ full quotient enumeration). Outputs saved to `sims/batch3/MassAnglesInsideE8/results.txt` and `results.json`.

1. **Exact root-sum identities & Taylor series (Prediction 1 confirmed)**:
   - Over all 240 roots of `tower/e8.py` ($|e|^2 = 2$), exact symbolic expansion verifies:
     $$\frac{1}{240}\sum_e (\xi\cdot e)^2 = \frac{1}{4}|\xi|^2, \qquad \frac{1}{240}\sum_e (\xi\cdot e)^4 = \frac{3}{20}|\xi|^4, \qquad \frac{1}{240}\sum_e (\xi\cdot e)^6 = \frac{1}{8}|\xi|^6.$$
   - Anisotropy enters at degree 8 (`S8 / (240 |xi|^8)` $= 13/80$ along a root vs $19/160$ along a norm-4 vector).
   - Consequently $\Theta(\xi) = 1 - \frac{1}{8}|\xi|^2 + \frac{1}{160}|\xi|^4 - \frac{1}{5760}|\xi|^6 + O(|\xi|^8)$ and
     $$\theta(\xi) = \arccos(\Theta(\xi)) = \frac{1}{2}|\xi| - \frac{7}{960}|\xi|^3 - \frac{49}{921600}|\xi|^5 + O(|\xi|^7).$$
   - `CRY-632` $240\times 240$ matrix $A(\xi) = \operatorname{Rev}_{240}\operatorname{diag}(e^{i\xi\cdot e})(2J/240 - I)$ verified unitary to $7.1\times 10^{-15}$ with 119 eigenvalues at $+1$, 119 at $-1$, and 2 moving eigenvalues $e^{\pm i\mu}$ matching $\theta(\xi)$ to $1.3\times 10^{-15}$.

2. **Exact/30-digit spectrum on special inner momenta and scaling of $\theta_{\min}(N)$ (Prediction 2 confirmed)**:
   - Full $N^8$ quotient enumeration on $Q(E_8)/N Q(E_8)$ for $N = 1..7$ reproduces `CRY-576` and `CRY-632` exactly:
     - $N = 1$ (1 class): $\Theta = 1$ ($\theta = 0$).
     - $N = 2$ (256 classes, 3 values): $\Theta = 1$ ($\times 1$), $1/15$ ($\times 120$, $\theta_{\min} = 1.504080178385$), $-1/15$ ($\times 135$).
     - $N = 3$ (6561 classes, 5 values): $\Theta = 1$ ($\times 1$), $23/80$ ($\times 240$, $\theta_{\min} = 1.279180716402$), $1/40$ ($\times 2160$), $-1/80$ ($\times 2240$), $-1/20$ ($\times 1920$).
     - $N = 4$ (65536 classes, 10 values): $\max(\Theta < 1) = 31/60$ ($\times 240$, $\theta_{\min} = 1.027843202238$); $\Theta = 0 \iff \theta = \pi/2$ on 17280 classes.
     - $N = 5$ (390625 classes, 14 values): $\max(\Theta < 1) = 0.662466122422$ ($\times 240$, $\theta_{\min} = 0.846690189090$).
     - $N = 6$ (1679616 classes, 24 values): $\max(\Theta < 1) = 181/240 = 0.754166666667$ ($\times 240$, $\theta_{\min} = 0.716412137553$).
     - $N = 7$ (5764801 classes, 39 values): $\max(\Theta < 1) = 0.814107566418$ ($\times 240$, $\theta_{\min} = 0.619605577969$).
   - Across all $N \ge 2$, the smallest nonzero mass angle is attained at the 240 roots $\alpha$ ($|\alpha|^2 = 2$; closed form $\Theta(2\pi\alpha/N) = (63 + 56\cos(2\pi/N) + \cos(4\pi/N))/120$), checked on $N = 1..7$ by exhaustive $N^8$ enumeration and on $N \ge 8$ via Voronoi-cell check (5000 random Voronoi points with $|\xi| \ge 2.0$ give $\Theta \le 0.5741$; 200 SLSQP optimizations with $|\xi| \ge 2.2$ give $\Theta \le 0.5235$, whereas $\Theta_{\text{root}}(N=7) = 0.8141$).
   - Fundamental weights $\omega_1..\omega_8$ (columns of $C^{-1}$) all lie in $Q(E_8)$ with norm-squares $(4, 8, 14, 30, 20, 12, 6, 2)$; $\omega_8 = \theta_{\text{top}}$ gives $\theta_{\min}(N)$, while $\omega_1..\omega_7$ give larger angles ($\approx \pi|\omega_i|/N$ at large $N$, e.g. at $N=240$: $\theta = 0.01851..0.07168$).
   - **Scaling**: Power law $\propto 1/N$ (NOT exponentially small):
     $$\theta_{\min}(N) = \frac{\pi\sqrt{2}}{N} - \frac{7\sqrt{2}\pi^3}{60 N^3} + O(N^{-5}) \approx \frac{4.442882938...}{N}.$$
     At $N = 240$, $\theta_{\min}(240) = 0.018511642173910$, matching the $O(N^{-3})$ asymptotic to $-3.70\times 10^{-12}$.

3. **Suppression mechanisms vs targets (Prediction 3 confirmed; targets `'from memory, to be checked'`)**:
   - Measured guide values (`from memory, to be checked`): $m_e/M_{\text{Pl}} \approx 4.185\times 10^{-23}$ (with `CRY-582` $1\text{ tick} = 1.14349\,t_P$: $\theta_e \approx 4.786\times 10^{-23}$), $m_p/M_{\text{Pl}} \approx 7.685\times 10^{-20}$, $\alpha_G = (m_p/M_{\text{Pl}})^2 \approx 5.906\times 10^{-39}$, $\alpha_G^{(e)} \approx 1.751\times 10^{-45}$.
   - **Rational $Q(E_8)/N Q(E_8)$**: $\theta_{\min}(N) = 4.185\times 10^{-23}$ requires $N = 1.062 \times 10^{23}$ ($9.284 \times 10^{22}$ with `CRY-582` tick scaling); $\alpha_G$ as a mass angle would need $N \sim 7.52\times 10^{38}$.
   - **Coxeter stretches $\lambda_n^{-k}$ (`CRY-265`, `CRY-330`, `CRY-781`)**:
     - $E_{10}$ ($\lambda_{10} = 1.1762808183...$): $k = 317.37$ turns for $m_e/M_{\text{Pl}}$ ($316.55$ for $\theta_e$; $271.08$ for $m_p/M_{\text{Pl}}$; $542.17$ for $\alpha_G$).
     - $E_{11}$ ($\lambda_{11} = 1.2303914344...$): $k = 248.53$ turns ($424.56$ for $\alpha_G$).
     - $E_{12}$ ($\lambda_{12} = 1.2612309611...$): $k = 222.02$ turns ($379.27$ for $\alpha_G$).
     - $E_{13}$ ($\lambda_{13} = 1.2806381563...$): $k = 208.31$ turns ($355.86$ for $\alpha_G$).
     - Plastic limit $E_\infty$ ($\rho = 1.3247179572...$): $k = 183.24$ turns ($313.03$ for $\alpha_G$).
     - Two structural barriers: (i) nothing fixes $k \sim 208..318$ without putting a large number in (`CRY-582`'s $\sim 202$ doublings is an observational age target from $\Lambda$, not derived); (ii) `CRY-781` proves $T_n$ is a $(1,1)$ boost on $Q(E_n)$ (growing $v_+$ as $\lambda_n^k$ while shrinking $v_-$ as $\lambda_n^{-k}$), not a map contracting inner $E_8$ momentum $\xi$.
   - **Poincaré word-growth (`CRY-330`)**: $\gamma_{E_{10}} = 1.1380787434$ needs $k = 398.39$; $\gamma_{E_{12}} = 1.2096320168$ needs $k = 270.75$ (also unfixed and not an inner momentum).
   - **Day-volume polynomial (`CRY-704`, `CRY-710`)**: $Vp_k \sim k^8/(3^4 5^6)$ reaches $10^{22}$ at $k \approx 3257$ links ($3631$ for $1/Vp_k = 4.185\times 10^{-23}$; $3.48\times 10^5$ for $\alpha_G$), whereas the day repeats every 30 links and `CRY-710` only used $k \le 28$.
   - **Dimensional transmutation (`CRY-582`, `CRY-353`)**: $\exp(-2\pi/(7\alpha_0)) = 4.185\times 10^{-23}$ needs $\alpha_0 = 0.01742$ ($1/\alpha_0 = 57.41$), which is unfixed (`CRY-582` notes lattice couplings appear $O(1)$).
   - **Vacuum walker count (`CRY-604`)**: Putting $m \sim O(1)$ and getting $\alpha_G \sim 6\times 10^{-39}$ from $G = (48/\pi^2)(W/T)$ would need $T/W \sim 10^{38}$, pushing the lattice step to $\sim 10^{19}\,\ell_P$, contradicting the Planck-scale step reading.

4. **Answer to QUESTION**:
   Inside $E_8$ (`CRY-576`, `CRY-632`), a tiny mass angle $\sim 10^{-23}$ is **impossible at small $N$** ($\theta_{\min} \ge 0.0185$ for $N \le 240$; power-law $1/N$ scaling) and **tuned / unforced** under exponential boost constructions ($k \sim 208..318$ turns of $T_{10..13}$ have no selector and do not contract $\xi \in \mathbb{R}^8$). **Verdict for $\alpha_G$ and the hierarchy: `OUT OF REACH`** without a large put-in integer ($N \sim 10^{23}$ or $k \sim 208..318$) or an external scale-generation mechanism (e.g., fixed $\alpha_0$ in `CRY-353`/`CRY-582`).

## Slips

- In the first draft of `analyze_e8_mass_angles.py`, string slicing `[:22]` on `mp.nstr` truncated `'2.398...e-31'` at $N=1$ to `'2.398...'`, masking the fact that $N=1$ gives exact $\theta = 0$ (and floating-point residual $O(10^{-31})$). Fixed immediately by reducing `d % N` in exact integers so $N \mid d$ gives exact $0$, and never truncating `mp.nstr` strings.
- The first version of `check_voronoi_secondary_max()` used unconstrained BFGS on $-\Theta$, so all 400 starts walked back to $2\pi Q(E_8)$ ($\Theta = 1$). Replaced with explicit Voronoi-reduced sampling (5000 points) and SLSQP constrained to $|\xi| \ge 2.2$ inside the Voronoi cell of $2\pi Q(E_8)$.

## Limits

- Full exhaustive enumeration of all $N^8$ cosets in $Q(E_8)/N Q(E_8)$ was run for $N = 1..7$ (up to $7^8 = 5,764,801$ classes); for $N \ge 8$, minimality of the root coset is backed by the analytic Taylor/Voronoi structure plus 5000 Voronoi-cell random samples and 200 constrained SLSQP runs ($\Theta \le 0.5741$ for $|\xi| \ge 2.0$, well below $\Theta_{\text{root}}(7) = 0.8141$), not an exhaustive $N^8$ proof at $N \ge 8$.
- Measured values ($m_e/M_{\text{Pl}}$, $m_p/M_{\text{Pl}}$, $\alpha_G$) are quoted `'from memory, to be checked'` with remembered uncertainty only as target scales; nothing was tuned to them.
- Nothing in Lean.
