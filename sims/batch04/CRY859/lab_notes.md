# CRY859 (Batch 4, Part D1): Independent Second Read of CRY-859

Target: `CRY-859` (`sims/run1791/`), following `notes/batch4/QUEUE.md` item D1.
Independent verification scripts in `<local-path>` (no imports from `sims/run1791/`).

## Searched first (before any computation)

1. `.venv/bin/python scripts/registry.py find Reissner Nordstrom charge turns` -> 52 records; top hits: `CRY-859` (4/4, run 1791), `CRY-104` (3/4, clean-crystal RN target).
2. `.venv/bin/python scripts/seen.py Reissner Nordstrom charge turns` -> matched across `MAP.md`, `notes/BOXES.md`, `registry/results/crystal.jsonl`, `sims/run1791/lab_notes.md`, etc.
3. `.venv/bin/python scripts/registry.py find Maxwell stress Landau level` -> matched `CRY-859`, `CRY-619`, `CRY-818`, `CRY-820`, `CRY-069`, `CRY-636`, etc.
4. `.venv/bin/python scripts/seen.py Maxwell stress Landau level` -> matched `MAP.md` L1709, `notes/BOXES.md` L3564, `registry/results/crystal.jsonl` L832, `sims/run1791/lab_notes.md` L26, `notes/lab_notes.md` L4908.
5. `ls` confirmed `sims/batch4/CRY859`, `notes/batch4/CRY859.md`, and `notes/batch4/review/CRY859.md` did not exist before starting.
6. Read `notes/batch4/QUEUE.md` (D1), `CRY-859` in `registry/results/crystal.jsonl`, and all scripts/outputs/`lab_notes.md` in `sims/run1791/`, plus `CRY-069`, `CRY-619`, `CRY-818`, `CRY-820` in `crystal.jsonl`.

## What is tested

Four independent checks corresponding to D1 (a)–(d):
- **(a) One-body Reissner–Nordström**: Symbolic 4D and 3+1 verification (not only numeric points) of all 16 components of $G_{\mu\nu} - 8\pi T^{\mathrm{EM}}_{\mu\nu}$ and all 4 components of $\nabla_\mu F^{\mu\nu}$ for $\psi^2 = (1 + u)^2 - \tau^2$, $N\psi^2 = 1 - u^2 + \tau^2$, $A_t = 2\tau/\psi^2$ ($u = M/(2\rho)$, $\tau = Q/(2\rho)$), plus $R = \rho\psi^2$, $N^2 = 1 - 2M/R + Q^2/R^2$, $A_t = Q/R$, and $(1+N)\psi^2 = 4\omega = 2(1+u)$. Also check normalization ($8\pi T$ vs $2T$ in Gaussian vs Heaviside-Lorentz units).
- **(b) Flat-space Maxwell stress flux**: Analytic + 30-digit numeric verification of $\frac{1}{8\pi}\int_{z=z_0} (8\pi T_{zz})\,dx\,dy$ (i.e. $\int_{z=z_0} T_{zz}\,dx\,dy$) for $\phi = Q_1/r_1 + Q_2/r_2$ with charges at $(0,0,-a), (0,0,+a)$ ($d = 2a$). Check sign convention (repulsion vs attraction), convergence with cutoff $R_{\max} \to \infty$, plane independence for $z_0 \in (-a, +a)$, and vanishing for exterior planes $|z_0| > a$. Also check $J_{zz}$ and its split $-4 S_{zz}(u) + 2(u u_{zz} - u_z^2)$.
- **(c) Two-body Einstein–Maxwell**: Symbolic + 30-digit check for $u = M_1/(2r_1) + M_2/(2r_2)$, $\tau = Q_1/(2r_1) + Q_2/(2r_2)$:
  1. $Q_i = \pm M_i$ (same sign, Majumdar–Papapetrou): all 16 components and 4 Maxwell components.
  2. Common ratio $Q_i = \lambda M_i$ ($\tau = \lambda u$, $\Delta u = 0$): exact check of $G_{00} - 8\pi T_{00}$, $G_{0i} - 8\pi T_{0i}$, Maxwell, and symbolic formula for $N\psi^2(G_{ij} - 8\pi T_{ij})$.
  3. Unequal ratios $Q_1/M_1 \neq Q_2/M_2$ (including $Q_1 = M_1, Q_2 = -M_2$): identify every non-vanishing component of $G_{\mu\nu} - 8\pi T_{\mu\nu}$ and $\nabla_\mu F^{\mu\nu}$, check plane dependence of the weighted stress flux, and check order in $1/r$ or $u, \tau$.
- **(d) Landau levels of $V^*$ (`half-integer ladder` and split zeroth level)**: Build $V^*$ in real space and magnetic Bloch space from scratch (following `CRY-820` / `lib91` definition of $V^* = \mathrm{Rev}\,\mathrm{diag}(A,B)\,S_8$ on half-step grid). Test:
  1. Different gauges at identical flux $\beta$ per half-step plaquette: Landau-y ($A_y = \beta X$), Landau-x ($A_x = -\beta Y$), and symmetric gauge ($A_x = -\beta Y/2, A_y = \beta X/2$) on compatible periodic tori with magnetic translation boundary conditions.
  2. Multiple lattice sizes $L \times L$ at fixed $\beta$ (e.g. $L = Q_p, 2Q_p, 3Q_p$), plus multiple $\beta = 2\pi/Q_p$ ($Q_p = 24, 48, 60, 120, 240, 480$).
  3. Zero-field band structure and cone decomposition at $k_z = 0$: map all Dirac cones in $p = (k_x/2, k_y/2) \in [-\pi,\pi)^2$, project magnetic eigenstates onto zero-field bands ($1, -1, e^{\pm i w}, e^{\pm i\theta}, -e^{\pm i\theta}$) and cone neighborhoods to determine which bands/cones produce the integer ladder (mult 4), the half-integer ladder (mult 6), and the split zero mode $\pm E_0 \approx \pm\beta/2$ (mult 2+2), and test whether "light's band is charged" is an accurate reading of the $E=0$ vs $E=\pi$ cones.

## Predictions (written BEFORE running any code)

- **P(a)**: In Gaussian units ($G=1$, $A_t = Q/R$, $T_{\mu\nu} = (F_{\mu\alpha} F_\nu{}^\alpha - \frac{1}{4} g_{\mu\nu} F_{\alpha\beta} F^{\alpha\beta})/(4\pi)$), all 16 components of $G_{\mu\nu} - 8\pi T_{\mu\nu}$ and all 4 components of $\nabla_\mu F^{\mu\nu}$ vanish **identically** (symbolically $0$) away from $\rho = 0$ and the horizon. Notice $8\pi T_{\mu\nu} = 2(F_{\mu\alpha}F_\nu{}^\alpha - \frac{1}{4}g_{\mu\nu}F^2)$, so $8\pi T$ with the $1/(4\pi)$ Gaussian factor equals $2T$ in Heaviside-Lorentz units (where $A_t = Q/(4\pi R)$ would be used instead). The identities $R = \rho\psi^2$, $N^2 = 1 - 2M/R + Q^2/R^2$, $A_t = Q/R$, and $(1+N)\psi^2 = 2(1+u) = 4\omega$ will all hold symbolically.
- **P(b)**: For $\phi = Q_1/r_1 + Q_2/r_2$ and $T_{zz} = (E_x^2 + E_y^2 - E_z^2)/(8\pi)$, the integral $\int_{z=z_0} T_{zz}\,dx\,dy$ converges as $O(1/R_{\max}^2)$ to $+Q_1 Q_2 / d^2$ for every $z_0 \in (-a, +a)$ (and to $0$ for $|z_0| > a$). Sign check: $T_{zz} > 0$ on the midplane for $Q_1 = Q_2$ represents a positive flux of $+z$-momentum in the $+z$ direction, so the Lorentz force on charge 1 ($z < z_0$) is $-\int T_{zz}\,dx\,dy = -Q_1 Q_2/d^2$ (away from charge 2, i.e., repulsion for like charges, attraction for opposite charges). For $J_{zz}$, the flux is $+M_1 M_2/d^2$ with equal halves $\frac{1}{2}M_1 M_2/d^2$ from $-4S_{zz}(u)$ and $2(u u_{zz} - u_z^2)$ for every $z_0 \in (-a, +a)$.
- **P(c)**:
  1. For $Q_i = \pm M_i$ (same sign, $\tau = \pm u$): $\psi^2 = 1 + 2u$, $N = 1/(1+2u)$, $A_t = \pm 2u/(1+2u)$, which is Majumdar–Papapetrou; all 16 components of $G_{\mu\nu} - 8\pi T_{\mu\nu}$ and all 4 Maxwell components vanish symbolically for any harmonic $u$ ($\Delta u = 0$).
  2. For common ratio $\tau = \lambda u$ ($\Delta u = 0$, $|\lambda| \neq 1$): $G_{00} - 8\pi T_{00}$, $G_{0i} - 8\pi T_{0i}$, and $\nabla_\mu F^{\mu\nu}$ vanish **identically** (symbolically). Moreover, I predict $N\psi^2 (G_{ij} - 8\pi T_{ij}) = (1 - \lambda^2) J_{ij}(u)$ identically (where $J_{ij}(u) = 2[u u_{ij} - 3 u_i u_j + \delta_{ij}|\nabla u|^2]$), which is divergence-free and explains why the weighted flux is exactly $(1-\lambda^2)M_1 M_2/d^2 = (M_1 M_2 - Q_1 Q_2)/d^2$ on every separating plane.
  3. For unequal ratios $Q_1/M_1 \neq Q_2/M_2$: $G_{0i} - 8\pi T_{0i} = 0$ still holds identically (staticity), while $G_{00} - 8\pi T_{00}$, $\nabla_\mu F^{\mu 0}$, and all spatial components $G_{ij} - 8\pi T_{ij}$ fail at second order ($\propto (u_1 \tau_2 - u_2 \tau_1)$ / cross-terms of order $1/r^4$ in $\nabla u \cdot \nabla \tau$); the weighted $zz$-flux depends on $z_0$ and differs from $(M_1 M_2 - Q_1 Q_2)/d^2$.
- **P(d)**:
  1. **Gauge & lattice-size independence**: At fixed flux $\beta = 2\pi/Q_p$ per half-step plaquette, Landau-y, Landau-x, and symmetric gauges on periodic tori of size $L = Q_p, 2Q_p, 3Q_p$ will give the **exact same** quasi-energy spectrum (to $\sim 10^{-13}$): both the half-integer ladder $\sqrt{2\beta(n+1/2)}$ and the split zeroth level $\pm E_0 \approx \pm\beta/2$ are **real intrinsic properties of the lattice walk $V^*$ with Peierls link phases**, NOT gauge artefacts and NOT finite-$L$ artefacts.
  2. **Origin & overstatement check**: Counting Dirac cones of $V^*(2p_x, 2p_y, 0)$ at $E = 0$ in $[-\pi,\pi)^2$:
     - $e^{\pm i w}$ ($\cos w = \cos p_x \cos p_y$) has 2 cones: $(0,0)$ and $(\pi,\pi)$.
     - $e^{\pm i \theta}$ ($\cos 2\theta = \cos 2p_x \cos 2p_y$) has 8 cones: $(0,0), (\pi,\pi), (\pi,0), (0,\pi)$, and $(\pm\pi/2, \pm\pi/2)$.
     Total 10 Dirac cones near $E = 0$ (and 10 near $E = \pi$). Since the integer ladder has multiplicity 4 ($2+2$ at $n \ge 1$, and $2+2$ at $\pm E_0$) and the half-integer ladder has multiplicity 6 ($4+2$ at $Q_p=240$), I predict the 6 states of the half-integer ladder and the 4 states of the integer ladder come from splitting these 10 cones (specifically testing whether the $w$-cones vs $\theta$-cones, or $(0,0)/(\pi,\pi)$ vs the remaining 6 cones, have Berry phase $\pi$ vs $0$, and whether the $\pm\beta/2$ zero-mode shift comes from the $O(\beta)$ non-commutativity / orbital magnetic moment of $F_z F_y F_x$ vs $F_x F_y F_z$ rather than tunneling between doubled cones). In particular, if the half-integer ladder lives on $\theta$-cones (or $e^{\pm i\theta}$ at $E=0$ vs $-e^{\pm i\theta}$ at $E=\pi$ where CRY-820 places light), we will check directly by eigenstate projection whether the "light" band ($S_8=-1, \mathrm{Rev}=+1$) is actually in the half-integer ladder or whether that identification in CRY-859 is overstated/shifted.

## Results (all independent scripts in `<local-path>`)

### (a) One-body Reissner–Nordström (`verify_abc.py` -> `verify_abc.json`)
- Full 4D symbolic calculation in isotropic spherical coordinates $(t,\rho,\theta,\varphi)$ with $ds^2 = -N^2 dt^2 + \psi^4(d\rho^2 + \rho^2 d\Omega^2)$, $\psi^2 = (1 + u)^2 - \tau^2$, $N\psi^2 = 1 - u^2 + \tau^2$, $A_t = 2\tau/\psi^2$, $u = M/(2\rho)$, $\tau = Q/(2\rho)$:
  - **All 16 components** of $G_{\mu\nu} - 8\pi T^{\mathrm{EM}}_{\mu\nu}$ vanish **identically** (symbolically $0$), with Gaussian normalization $8\pi T_{\mu\nu} = 2(F_{\mu\alpha} F_\nu{}^\alpha - \frac{1}{4}g_{\mu\nu} F_{\alpha\beta} F^{\alpha\beta})$ ($G=1$, $A_t = Q/R$). (In Heaviside–Lorentz units where $A_t = Q_{\mathrm{HL}}/(4\pi R)$, $T_{\mu\nu}$ omits the $1/(4\pi)$ so $G_{\mu\nu} = 8\pi T_{\mu\nu}$ is unchanged up to $Q_{\mathrm{HL}} = \sqrt{4\pi} Q$.)
  - **All 4 Maxwell equations** $\nabla_\mu F^{\mu\nu} = 0$ vanish **identically** (symbolically $0$).
  - Ricci scalar $R = 0$; $N^2 - (1 - 2M/R + Q^2/R^2) = 0$ and $A_t - Q/R = 0$ with $R = \rho\psi^2$; $(1+N)\psi^2 - 2(1+u) = 0$.
- **Verdict on P(a):** Confirmed identically (strengthened from `run1791`'s 2-point numeric check to full 4D symbolic identity).

### (b) Flat-space Maxwell stress tensor flux (`verify_abc.py` -> `verify_abc.json`)
- For $\phi = Q_1/r_1 + Q_2/r_2$ with charges at $(0,0,-a), (0,0,+a)$ ($d = 2a$) and $T_{zz} = (E_x^2 + E_y^2 - E_z^2)/(8\pi)$:
  - Verified an exact closed-form antiderivative of $2\pi s\, T_{zz}(s, z_0)$:
    $$F(s) = -\frac{Q_1^2 s^2}{8 r_1^4} - \frac{Q_2^2 s^2}{8 r_2^4} + \frac{Q_1 Q_2 (s^2 + \Delta z_1 \Delta z_2)}{2 d^2 r_1 r_2}, \quad \Delta z_{1,2} = z_0 \pm a.$$
  - Since $\Delta z_1 \Delta z_2 < 0$ for $z_0 \in (-a, +a)$ and $> 0$ for $|z_0| > a$, $F(\infty) - F(0) = +Q_1 Q_2 / d^2$ identically for every separating plane $z_0 \in (-a,+a)$ and $0$ for every exterior plane $|z_0| > a$.
  - 35-digit `mpmath` checks for like charges $(0.3, 0.7)$ and opposite charges $(0.3, -0.7)$ at $z_0 \in \{0, -0.5, 0.4, 0.99, 2.0\}$ match $+Q_1 Q_2/d^2$ (and $0$ at $z_0 = 2.0$) to $< 10^{-34}$.
  - Finite-cutoff expansion as $R_{\max} \to \infty$ at $z_0 = 0, d=2$: $\frac{Q_1 Q_2}{4} - \frac{Q_1^2 + 2 Q_1 Q_2 + Q_2^2}{8 R_{\max}^2} + O(R_{\max}^{-4})$; for $(0.3, 0.7)$, $\mathrm{err}\cdot R_{\max}^2 \to -0.125$.
  - Sign check: $T_{zz} = -\sigma_{zz}$, so positive flux $+Q_1 Q_2/d^2$ across $z = z_0$ gives force $F_{1,z} = \int \sigma_{zz}\,dx\,dy = -Q_1 Q_2/d^2$ on charge 1 ($z < z_0$), i.e. repulsion for like charges and attraction for opposite charges.
  - Also verified exact antiderivatives for the gravitational $J_{zz}$ split: $S_{\text{part}}$ and $R_{\text{part}}$ each carry exactly $M_1 M_2/(2 d^2)$.
- **Verdict on P(b):** Confirmed.

### (c) Two-body Einstein–Maxwell (`verify_abc.py` -> `verify_abc.json`, plus perturbative check)
- Full 4D symbolic jet calculation for arbitrary harmonic $u, \tau$ ($\Delta u = \Delta\tau = 0$):
  1. **General static identities:** $G_{0i} - 8\pi T_{0i} = 0$ ($6$ components) and $\nabla_\mu F^{\mu i} = 0$ ($3$ spatial components) vanish **identically** for any $N, \psi^2, A_t$.
  2. **Majumdar–Papapetrou ($Q_i = \pm M_i$, $\tau = \pm u$):** All 16 components of $G_{\mu\nu} - 8\pi T_{\mu\nu}$ and all 4 Maxwell components vanish **symbolically** (35-digit residuals $= 0.0$ for both $Q_i = +M_i$ and $Q_i = -M_i$).
  3. **Common ratio ($Q_i = \lambda M_i$, $\tau = \lambda u$):** $G_{00} - 8\pi T_{00} = 0$, $G_{0i} - 8\pi T_{0i} = 0$, and $\nabla_\mu F^{\mu\nu} = 0$ vanish **symbolically**. All 6 spatial components satisfy the exact symbolic identity
     $$N\psi^2 \big(G_{ij} - 8\pi T_{ij}\big) = (1 - \lambda^2)\, J_{ij}(u) = 2(1 - \lambda^2)\big[u u_{ij} - 3 u_i u_j + \delta_{ij}|\nabla u|^2\big],$$
     which is divergence-free and proves why the weighted flux is $(M_1 M_2 - Q_1 Q_2)/d^2$ through every separating plane.
  4. **Unequal ratios ($Q_1/M_1 \neq Q_2/M_2$):**
     - **Which exact components fail:** $G_{00} - 8\pi T_{00}$, all 6 spatial components $G_{ij} - 8\pi T_{ij}$, and $\nabla_\mu F^{\mu 0}$ fail; $G_{0i} - 8\pi T_{0i}$ and $\nabla_\mu F^{\mu i}$ still vanish identically.
     - **Perturbative order (Surprise / Correction to CRY-859):** Expanding in $\varepsilon$ with $(u, \tau) \to (\varepsilon u, \varepsilon\tau)$:
       - $G_{00} - 8\pi T_{00}$ vanishes at $O(\varepsilon^1)$ **and $O(\varepsilon^2)$**, failing at **$O(\varepsilon^3)$**: $+8\,\nabla\tau \cdot (\tau\nabla u - u\nabla\tau) + O(\varepsilon^4)$.
       - $\partial_i(\sqrt{-g}\,F^{i0}) = \sqrt{-g}\,\nabla_\mu F^{\mu 0} = -\partial_i\!\left(\frac{\psi^2}{N}\partial_i A_t\right)$ vanishes at $O(\varepsilon^1)$ **and $O(\varepsilon^2)$**, failing at **$O(\varepsilon^3)$**: $+4\,\nabla u \cdot (\tau\nabla u - u\nabla\tau) + O(\varepsilon^4)$ (so $+\partial_i((\psi^2/N)\partial_i A_t) = -4\,\nabla u\cdot(\tau\nabla u - u\nabla\tau) + O(\varepsilon^4)$, consistent with `run1791/d_rn2.out`'s `-0.0243915` vs `verify_abc.json`'s `+0.0243915`).
       - All 6 weighted spatial components $W_{ij} = N\psi^2(G_{ij} - 8\pi T_{ij})$ have **zero $O(\varepsilon^3)$ term identically** ($O(\varepsilon^1)=0$, $O(\varepsilon^2) = J_{ij}(u) - J_{ij}(\tau)$, $O(\varepsilon^3)=0$), and first deviate from the $O(\varepsilon^2)$ divergence-free strut stress at **$O(\varepsilon^4)$** via $8(v_i v_j - \frac{1}{2}\delta_{ij}|v|^2)$ where $v = u\nabla\tau - \tau\nabla u$. Scaling `mixed_MP_signs` ($Q_1=M_1, Q_2=-M_2$) by $\varepsilon \in \{1, 0.1, 0.01\}$ confirms both `flux(0) - lead` (`6.28364e-4, 6.0027e-8, 6.00003e-12`) and `flux(0.35) - flux(0)` (`5.63375e-5, 4.93897e-9, 4.93261e-13`) scale strictly as **$O(\varepsilon^4)$**.
     - Thus CRY-859's statement *"with unequal ratios they fail at second order"* is **wrong** for $G_{00}$ and Maxwell (which fail at **third** order in $(u, \tau)$), while the plane-dependent stress-flux deviation enters at **fourth** order.

### (d) Landau levels of $V^*$ (`verify_d_landau.py`, `verify_d_origin.py`, `verify_d_cones.py`, `verify_d_continuum.py`, `verify_d_commutator.py`)
1. **Gauge invariance (`verify_d_landau.py`):** On full 2D periodic $L \times L$ tori at $(L, Q_p) \in \{(12,12), (16,16), (18,9), (18,18)\}$, Landau-$y$, Landau-$x$, and symmetric gauge (with exact magnetic transition functions) have identical spectra to $6.5\times 10^{-15} - 1.7\times 10^{-14}$.
2. **Lattice-size independence (`verify_d_landau.py`):** At fixed $\beta = 2\pi/Q_p$ for $Q_p \in \{60, 120, 240\}$, changing magnetic supercell length $L_x = Q_p, 2Q_p, 3Q_p$ leaves all low Landau levels unchanged to $2.0\times 10^{-10}$ ($Q_p=60$) and $\le 5.3\times 10^{-15}$ ($Q_p=120, 240$), with degeneracies scaling exactly as $1\times, 2\times, 3\times$. Small-$\beta$ scaling gives $E_0/\beta \to 0.5 - 0.18\beta$. (On a small 2D torus at huge flux $\beta = 2\pi/9$, $L=9$ vs $L=18$ shows Bloch dispersion because $L=9$ samples only $K_x=0$ while $L=18$ adds $K_x=\pi$.)
3. **Single-cone continuum oscillator (`verify_d_continuum.py`):** Replacing lattice links with $[p_x, p_y] = i\beta$ around a single cone reproduces the full lattice spectrum at $Q_p = 240, 480$ to all 7 printed digits:
   - $(0,0)$ and $(\pi,\pi)$ ($2$ cones): give $E_0 = 0.0129655$ ($Q_p=240$) / $0.0065142$ ($Q_p=480$) and the doublet integer ladder $(0.161576, 0.1618358)$ at $Q_p=480$.
   - $(\pi,0)$ and $(0,\pi)$ ($2$ cones): give $0.1608744$ ($Q_p=240$) / $0.1140916$ ($Q_p=480$), i.e. $\sqrt{2\beta(n+1/2)}$; near $\pi$ at $(0,0)$ and $(\pi,\pi)$ they give $\pi \pm 0.1140916$.
   - $(\pm\pi/2, \pm\pi/2)$ ($4$ cones): give $0.1603463$ ($Q_p=240$) / $0.1139046$ ($Q_p=480$), also $\sqrt{2\beta(n+1/2)}$ ($4+2=6$ states merged at $Q_p=480$ in `c2_landau_480.out` because $0.11409 - 0.11390 < 2\times 10^{-4}$).
4. **Origin of the half-integer ladder (`verify_d_origin.py`, `verify_d_cones.py`, `verify_d_commutator.py`):**
   - At $(\pi,0), (0,\pi), (\pm\pi/2, \pm\pi/2)$, the $E=0$ zero-field subspace has dimension **3** with linear slopes $[-1, 0, +1]$ (a **pseudospin-1 cone** of the $\theta$ band) and Berry phase **$0 \pmod{2\pi}$** ($\sim 10^{-15}$), giving Onsager quantization $E_n = \sqrt{2\beta(n+1/2)}$.
   - Only 2 of these 6 cones ($(\pi,0)$ and $(0,\pi)$) have $\mathrm{Rev}=+1, S_8=-1$ (the $E=\pi$ Maxwell triplet of `CRY-820` shifted by $(\pi,0)/(0,\pi)$); the other 4 at $(\pm\pi/2, \pm\pi/2)$ have $\mathrm{Rev}=0, S_8=-1$ (lattice doublers).
   - At $(0,0)$ (and $(\pi,\pi)$), the single-band overlap tracker in `verify_d_origin.py` saw `~1e-9` only because $w$ and $\theta$ cross on the axes at $r=0.02$; the $2\times 2$ non-Abelian Wilson loop in `verify_d_commutator.py` gives eigenvalues `(-1, -1)` (Berry phases $\pm\pi$), consistent with their integer Dirac ladder.
5. **Origin of $\pm E_0 \approx \pm\beta/2$ (`verify_d_continuum.py`, `verify_d_commutator.py`):**
   - Because $E_0 = 0.0129655$ occurs inside a single $(0,0)$ continuum oscillator, it is **NOT** caused by doubled cones of opposite chirality meeting in the field (contradicting `CRY-859` / `run1791`'s explanation).
   - Fock-space decomposition (`verify_d_commutator.py` -> `verify_d_commutator.json`) shows $\pm E_0$ is a hybridization of $n=0$ ($50.00\%$ weight, $S_8=-1, \mathrm{Rev}=-1$) with $n=2$ ($47.78\%$ weight, $S_8=+1, \mathrm{Rev}=+1$) driven by the $A = F_y F_x \neq F_x F_y = B$ operator ordering.
   - When $A, B$ are replaced by the symmetric ordering $A = B = F_x^{1/2} F_y F_x^{1/2}$ (which preserves the linearized $O(p^1)$ cones at $(0,0), (\pi,\pi), (\pi,0), (0,\pi)$ while altering $O(p^3)$ dispersion to turn $\theta$ into a second copy of $w$ and gapping $(\pm\pi/2,\pm\pi/2)$ to $\pm\pi/2$), **$\pm E_0$ collapses completely to exact $0$** (`n_zero` jumps from 70 to 74 at $M=70$), and the $n \ge 1$ doublet collapses onto `Onsager_w` ($0.1617132$).

## Failed predictions, surprises, and slips
- **Failed prediction in P(c)(3):** I predicted unequal ratios would fail at second order in $(u,\tau)$ (order $1/r^4$); in fact $G_{00} - 8\pi T_{00}$ and $\nabla_\mu F^{\mu 0}$ both vanish through **second** order and fail only at **third** order ($O(\varepsilon^3)$), while $W_{ij} = N\psi^2(G_{ij} - 8\pi T_{ij})$ has zero $O(\varepsilon^3)$ term and deviates from its $O(\varepsilon^2)$ divergence-free strut stress only at **fourth** order ($O(\varepsilon^4)$).
- **Surprise in (d):** While the half-integer ladder and $\pm E_0$ are confirmed real (gauge- and $L$-independent), `CRY-859`'s physical interpretation of $\pm E_0$ ("zero modes of the doubled cones meeting") is wrong: it is a single-cone $n=0 / n=2$ hybridization caused by the asymmetric step ordering $F_y F_x \neq F_x F_y$. Also `run1791`'s tentative identification of the $(0.161576, 0.161836)$ doublet with $\{w, \theta\}$ is wrong: both belong to the hybridized $(0,0)$ and $(\pi,\pi)$ cones split by $A \neq B$.
- **Slips:**
  1. Initial `verify_abc.py` stalled calling `sp.integrate` on a two-square-root integrand and `sp.simplify` on full two-body spatial tensors; replaced with verified closed-form antiderivatives and jet-polynomial substitution.
  2. Initial `verify_d_landau.py` used `L=24` ($4608\times 4608$) dense diagonalizations; reduced to $L \in \{9,12,16,18\}$ for full 2D tori plus $L_x \le 720$ for 1D magnetic Bloch supercells.
  3. Initial `verify_d_commutator.py` formed an anti-Hermitian $O(\beta)$ commutator block `Hz_comm` (missing the $-\frac{1}{2}H_1^2$ unitary logarithm terms and $n=0 \leftrightarrow n=2$ coupling) and called `eigvalsh` on it, giving spurious eigenvalues (`0.0022093`, `E0/beta = 0.013186`); replaced cleanly with the exact unitary $U_{\mathrm{osc}}$ $n=0/n=2$ Fock-hybridization and $2\times 2$ non-Abelian Berry Wilson-loop script (`verify_d_commutator.py` -> `verify_d_commutator.json`).

## Limits
- Analytic continuum-oscillator checks truncate Fock space at $M=60, 70$ (lowest 6–8 levels unaffected by truncation).
- Only $k_z = 0$ and the 2D $xy$-plane magnetic field of `run1791` were tested.
- Nothing in Lean (as instructed).
