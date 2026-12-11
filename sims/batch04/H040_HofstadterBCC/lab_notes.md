# Lab notes: H040_HofstadterBCC (Diamond H-040: Hofstadter bands and Landau levels on the BCC walk)

Folder: `<local-path>` (checked free with `ls`).
Note target: `<local-path>` (checked free with `ls`).
Python: `<local-path>` (numpy, scipy).
Units: cube side $= 1$ (half-step axis unit $= 1/2$ cube side), one step per update, speed of light $c = 1/2$ cube side per step.

## Searched first (before any prediction or code)

1. `.venv/bin/python scripts/registry.py find "Hofstadter bands flux"` -> 0 records.
2. `.venv/bin/python scripts/registry.py find "link phases magnetic BCC"` -> 0 records.
3. `.venv/bin/python scripts/seen.py "Hofstadter bands flux"` -> 0 lines.
4. `.venv/bin/python scripts/seen.py "link phases magnetic BCC"` -> 0 lines.
5. Additional searches:
   - `registry.py find "Hofstadter"` -> 0 records.
   - `registry.py find "Landau"` -> 29 records (including `CRY-859` from `sims/run1791/`, `CRY-619`, `CRY-642`, etc.).
   - `seen.py "Hofstadter"` -> 11 lines (`MAP.md`, `notes/HOLLOW-DIAMONDS.md`, `notes/diamonds-sweep-2026-12-02.md`, `notes/hollow-diamonds-2026-12-01.md`, `sims/run1791/lab_notes.md`).
   - `registry/diamonds.json` entry `H-040`: hollow, Tier 2, source Cedzich-Geib-Werner-Alberti ("Quantum walks in external gauge fields", JMP 60 (2019) 012107, arXiv:1808.10850; and Cedzich-Fillman-Geib-Werner, LMP 110 (2020), arXiv:1908.09924).
   - Existing walk & link-phase records read: `CRY-611`, `CRY-613`, `CRY-617`, `CRY-618`, `CRY-619`, `CRY-636`, `CRY-642`, `CRY-805`, `CRY-820`, `CRY-859` (and `sims/run1791/c2_landau.py`, `sims/run1658/lib58.py`, `spine/two-walks.md`, `spine/null-links.md`).

What already exists and distinguishes this study from `run1791` (`CRY-859`):
- `CRY-636`: the forward block $A(\vec{k}) = 1_2 \otimes W(\vec{k})$ of $V^*$ is the published 2-component BCC Weyl walk $W(\vec{k}) = e^{i k_z \sigma_z/2} e^{i k_y \sigma_y/2} e^{i k_x \sigma_x/2}$ (with $\cos\omega = c_x c_y c_z - s_x s_y s_z$, $c_a = \cos(k_a/2), s_a = \sin(k_a/2)$).
- `CRY-619`: Peierls link phases on the half-step axes $F_a$ are exactly gauge covariant for $V^*$.
- `CRY-859` (`run1791/c2_landau.py`): computed Landau levels of $V^*$ at $k_z = 0$ on the half-step cubic grid of $Q_p$ columns ($\beta = 2\pi/Q_p$ per half-step square, $q B = 4\beta$) for $Q_p = 60, 120, 240, 480$, finding the Dirac $\sqrt{n\Phi}$ series, a spin-1 $\sqrt{(n+1/2)\Phi}$ series, and a split zeroth level $\pm E_0 \approx \pm q B c^2/2$.
- **What has NOT been done**:
  1. Constructing the magnetic translation group and magnetic unit cell directly on the BCC lattice $\Lambda_{\mathrm{BCC}}$ of the four links $\vec{s}_1, \dots, \vec{s}_4$ (not the half-step cubic supercell with half-step $k_y$ Bloch periodicity).
  2. Checking gauge invariance between distinct gauges (Landau-$y$, Landau-$x$, symmetric) on $\Lambda_{\mathrm{BCC}}$.
  3. Determining the exact band count formula $N_{\mathrm{bands}}(p, q)$ across rational fluxes $\Phi = 2\pi p/q$ (both $q$ odd and $q$ even) across ALL FOUR walks of the framework:
     - (i) 2-component Weyl walk $\widetilde{W}_{\mathrm{Weyl}} = F_z F_y F_x$,
     - (ii) 4-component Dirac walk $\widetilde{W}_{\mathrm{Dirac}}(m) = \begin{pmatrix} \cos m\,\widetilde{W}_L & i\sin m\, I \\ i\sin m\, I & \cos m\,\widetilde{W}_L^\dagger \end{pmatrix}$ (and 16-component $\widetilde{U}_m$),
     - (iii) 8-link combined walk $\widetilde{V}^* = \mathrm{Rev}\,\mathrm{diag}(A, B)\,S_8$,
     - (iv) 8-link scattering (Grover) walk $\widetilde{W}_{\mathrm{scat}} = T(\theta)\,S_8$ with direct BCC-link phases.
  4. Computing the full Hofstadter spectra across $p/q$ ($q = 2, 3, 4, 5, 6, 8, 12$ and finer $q$) and checking quantitative Landau-level scaling $\omega_n \propto \sqrt{n B}$ near $\vec{k} = 0$.

## Tested and Predictions (written BEFORE writing or running any code)

### Definition of the BCC lattice and Peierls flux
- Four forward links (cube-side units): $\vec{s}_1 = \frac{1}{2}(1,1,1)$, $\vec{s}_2 = \frac{1}{2}(1,-1,-1)$, $\vec{s}_3 = \frac{1}{2}(-1,1,-1)$, $\vec{s}_4 = \frac{1}{2}(-1,-1,1)$.
- BCC vertex lattice: $\Lambda_{\mathrm{BCC}} = \mathrm{span}_{\mathbb{Z}}\{\vec{s}_1,\dots,\vec{s}_4\} = \mathbb{Z}^3 \cup (\mathbb{Z}^3 + (\frac{1}{2},\frac{1}{2},\frac{1}{2}))$, with primitive Bravais basis $\vec{a}_1 = (1,0,0)$, $\vec{a}_2 = (0,1,0)$, $\vec{a}_3 = (\frac{1}{2},\frac{1}{2},\frac{1}{2})$ (primitive volume $1/2$).
- Elementary BCC plaquettes: 4-cycles (rhombi) $x \to x+\vec{u} \to x+\vec{u}+\vec{v} \to x+\vec{v} \to x$ with $\vec{u},\vec{v} \in \{\pm\vec{s}_j\}$, $\vec{v} \neq \pm\vec{u}$. In $\vec{B} = (0,0,B)$, $(\vec{u}\times\vec{v})_z \in \{0, +\frac{1}{2}, -\frac{1}{2}\}$, so the flux through each non-vertical BCC rhombus is $\pm \Phi$ where $\Phi = B/2 = 2\pi p/q$ ($\gcd(p,q)=1$).
- Split-step vs direct Peierls phases:
  - In the split-step walks ($\widetilde{W}_{\mathrm{Weyl}}$, $\widetilde{W}_{\mathrm{Dirac}}$, $\widetilde{V}^*$), link phases live on the half-step cube edges of length $1/2$, so a half-step square of area $1/4$ carries flux $\beta = B/4 = \Phi/2 = \pi p/q$.
  - In the scattering walk $\widetilde{W}_{\mathrm{scat}}$, link phases live directly on the 8 BCC links $x \to x+\vec{u}$, so a BCC rhombus carries flux $\Phi = B/2 = 2\pi p/q$.

### Predictions (written before any run)
- **P1 (Unitarity and Gauge Invariance)**:
  1. Direct BCC-bond Peierls phases $\sum_\sigma e^{i\theta(x,x+\sigma/2)} P_\sigma T_{\sigma/2}$ on the 2-component Weyl walk are **not unitary** ($\|W^\dagger W - I\| = O(\Phi) > 0$) because the $P_\sigma$ factors fail to decouple across intermediate non-commuting $\Pi_\pm^a$ projectors when $\theta$ is not factorized along half-step axes.
  2. The split-step Weyl ($\widetilde{W}_{\mathrm{Weyl}}$), Dirac ($\widetilde{W}_{\mathrm{Dirac}}$), combined ($\widetilde{V}^*$, $\widetilde{U}_m$), and direct-link scattering ($\widetilde{W}_{\mathrm{scat}}$) walks are all **exact unitaries** ($\|U^\dagger U - I\| < 10^{-14}$).
  3. On a commensurate BCC torus (e.g. $L_1 \times L_2 \times L_3$ with $q \mid L_1, L_2$ or symmetric gauge periodicity), Landau-$y$ ($\vec{A}=(0,Bx,0)$), Landau-$x$ ($\vec{A}=(-By,0,0)$), and symmetric ($\vec{A}=\frac{B}{2}(-y,x,0)$) gauges produce **identical quasi-energy spectra** to $< 10^{-13}$.

- **P2 (Magnetic Translation Group, Cell Size, and Band Counts)**:
  1. On $\Lambda_{\mathrm{BCC}}$, magnetic translations $T_1, T_2, T_3$ along $\vec{a}_1, \vec{a}_2, \vec{a}_3$ satisfy $T_1 T_2 = \omega^2 T_2 T_1$, $T_1 T_3 = \omega T_3 T_1$, $T_2 T_3 = \omega^{-1} T_3 T_2$ with $\omega = e^{i\Phi} = e^{2\pi i p/q}$. Setting $U_1 = T_1$, $U_2 = T_1 T_2$, $U_3 = T_3$ gives $U_2 U_3 = U_3 U_2$, so $\langle U_1^q, U_2, U_3 \rangle$ is a maximal abelian subgroup of index **$q$** for **both $q$ odd and $q$ even**. Thus the magnetic unit cell always contains **$q$ BCC vertices** (regardless of parity of $q$).
  2. **2-component Weyl walk $\widetilde{W}_{\mathrm{Weyl}}$**: magnetic Bloch matrix has dimension **$2q \times 2q$**, giving **$2q$ eigenvalue branches** for all $p/q$ (both $q$ odd and $q$ even). Because $F_a(k_a + 2\pi) = -F_a(k_a)$, shifting the magnetic Bloch momentum by $\pi$ maps $\widetilde{W}_{\mathrm{Weyl}} \to -\widetilde{W}_{\mathrm{Weyl}}$, so the spectrum is $\pi$-periodic ($\omega \leftrightarrow \omega \pm \pi$) and $\pm \omega$ symmetric. At $k_z = 0$ (where $F_z = I_2$), I predict $2q$ Hofstadter bands (analogous to Theorem II.3 of Cedzich-Geib-Werner), and I will test whether any two bands touch at $\omega = 0, \pm \pi/2, \pi$ when $q$ is even vs $q$ odd!
  3. **4-component Dirac walk $\widetilde{W}_{\mathrm{Dirac}}(m)$**: matrix dimension **$4q \times 4q$**. Because $\widetilde{W}_R(A) = \widetilde{W}_L(A)^\dagger$ in any magnetic field, the exact mass shell $\cos\omega = \cos m \cos\phi_j(K)$ holds identically for every flux $p/q$, giving **$4q$ eigenvalue branches** ($\pm \arccos(\cos m \cos\phi_j)$) with gaps of width $2m$ opened around $\omega = 0$ and $\omega = \pi$ whenever $\phi_j$ reaches $0$ or $\pi$.
  4. **8-link combined walk $\widetilde{V}^*$**: matrix dimension **$8q \times 8q$**, with **$2q$ flat states** ($q$ at $\omega = 0$ and $q$ at $\omega = \pi$) and **$6q$ dispersive Hofstadter branches** ($2q$ from the $\omega_s$ scalar/spin-$\frac{1}{2}$ sector and $4q$ from the $\pm\vartheta, \pm(\pi-\vartheta)$ spin-$1$ sectors). Moreover, for the 16-component Dirac walk $\widetilde{U}_m = e^{-i m X}(\widetilde{V}_L \oplus \widetilde{V}_R)$, $T_1 \widetilde{V}_L(A) T_1^{-1} = \widetilde{V}_R(A)^{-1}$ holds in any link-phase field, so $\cos\omega = \cos m \cos\varphi_j$ holds for all $16q$ eigenvalues.
  5. **8-link scattering walk $\widetilde{W}_{\mathrm{scat}}$**: matrix dimension **$8q \times 8q$**, with **$6q$ flat states** at $\omega \in \{0, \pi\}$ and **$2q$ dispersive bands** obeying $\cos\omega = \lambda_{\mathrm{BCC}}(K)/8$ from the $q$-band BCC Harper-Hofstadter adjacency operator.

- **P3 (Hofstadter Spectrum and Landau-Level Scaling)**:
  1. Sweeping $\Phi/(2\pi) = p/q$ for $q = 2, 3, 4, 5, 6, 8, 12$ (and up to $q = 24$ for the butterfly) produces a self-similar Hofstadter butterfly with Cantor-like gap structure as $q$ increases.
  2. Near $\vec{k} = 0$ ($k_z = 0$) at small flux $\Phi = 2\pi/q$ ($q = 40, 80, 160, 320$), the 2-component Weyl walk $\widetilde{W}_{\mathrm{Weyl}}$ exhibits flat Landau levels at $\omega_n = c\sqrt{2 n B} = \sqrt{n\Phi} = \sqrt{n B / 2}$ for $n \ge 1$ (with lattice corrections of order $O(\Phi)$ / Onsager area quantization) AND an unsplit $n = 0$ chiral level at $\omega_0 = 0$ (and its mirror at $\omega = \pi$), in contrast to $\widetilde{V}^*$ where the coupled opposite-hand cones split $n = 0$ to $\pm E_0 \approx \pm \Phi/4$.
  3. On a log-log fit of $\omega_n(B)$ against $n B$ (at small $B$), the slope is $0.500 \pm 0.005$ and the ratio $\omega_n / \sqrt{n\Phi} \to 1$ as $\Phi \to 0$ (and $\omega_n^2 / (n B) \to 1/2 = 2 c^2$).

---

## Results

Scripts in `<local-path>`:
- `lib_bcc_mag.py`: BCC four-link geometry, magnetic Bloch decompositions on the exact $q$-vertex magnetic unit cell for 2-component Weyl, 4-component Dirac, 8-link combined $V^*$, and 8-link scattering walks.
- `part1_gauge_and_cells.py` -> `part1_results.json`: plaquette flux audit, direct-BCC-Peierls non-unitarity, full BCC torus vs $q$-cell Bloch match, gauge invariance across 4 gauges, and $T_1$ intertwiner check.
- `part2_bands_and_butterfly.py` -> `part2_results.json`, `part2b_verify_bands.py` -> `part2b_results.json`, `part2c_check_odd_q_and_Vstar.py` -> `part2c_results.json`, `part2d_scat_2d.py` -> `part2d_results.json`: exact band counts in 2D and 3D across $q$ odd and $q$ even, Dirac touching verification, $V^*$ 2D vs 3D flat-band diagnosis, and $H_{\mathrm{BCC},2D}$ parity check.
- `part3_landau_and_butterfly.py` -> `part3_results.json`, `part3b_check_mismatches.py` -> `part3b_results.json`, `part3c_3d_exact.py` -> `part3c_results.json`: Landau-level scaling $\omega_n \propto \sqrt{n B}$, Onsager quantization, 137-flux Hofstadter butterfly verification, and 3D global gap analysis.

### 1. Lattice, Plaquettes, Unitarity, and Gauge Invariance (`part1_gauge_and_cells.py`)
- **BCC plaquettes**: Among the $\binom{8}{2} - 4 = 24$ unordered non-collinear pairs $\{\vec{u}, \vec{v}\} \subset \{\pm \vec{s}_1, \dots, \pm \vec{s}_4\}$, 8 vertical rhombi have $(\vec{u} \times \vec{v})_z = 0$ ($\Phi = 0$), 8 have $(\vec{u} \times \vec{v})_z = +1/2$ ($+\Phi$), and 8 have $(\vec{u} \times \vec{v})_z = -1/2$ ($-\Phi$), where $\Phi = B/2 = 2\pi p/q$ (cube-side units).
- **P1.1 confirmed**: Naive direct-BCC-bond Peierls phases $\sum_\sigma e^{i \theta(x, x+\sigma/2)} P_\sigma T_{\sigma/2}$ on the 2-component Weyl walk are **not unitary**: at $p/q = 1/3$ on a $6\times 6\times 2$ BCC torus ($N = 432$ sites), $\|W^\dagger W - I\|_{\max} = 0.433013$ ($\sqrt{3}/4$).
- **P1.2 confirmed**: Split-step half-step Peierls phases on $\widetilde{W}_{\mathrm{Weyl}}$, $\widetilde{W}_{\mathrm{Dirac}}$, $\widetilde{V}^*$, and direct BCC-link phases on $\widetilde{W}_{\mathrm{scat}}$ are all unitary to $2.2\times 10^{-16}$ – $3.5\times 10^{-15}$ (both on the full $6\times 6\times 2$ torus and on the $q$-vertex magnetic Bloch cells for $q = 2, 3, 4, 5, 6, 8, 12$).
- **P1.3 confirmed**: On the $6\times 6\times 2$ BCC torus at $p/q = 1/3$, changing from Landau-$y$ gauge to Landau-$x$-equivalent, symmetric-equivalent, and a random local gauge $\chi(X,Y,Z)$ keeps the spectrum invariant to circle Hausdorff distance $1.78\times 10^{-15}$ (Weyl) and $5.97\times 10^{-15}$ – $9.40\times 10^{-15}$ ($V^*$).
- **Exact torus vs magnetic cell equivalence**: The $q$-vertex magnetic Bloch matrix spectrum matches the full $6\times 6\times 2$ BCC torus at $p/q = 1/3$ to $2.041\times 10^{-15}$ (Weyl) and $7.635\times 10^{-15}$ ($V^*$). The 2D $F_z = I_2$ reduction matches the 3D Weyl walk at $k_z = 0$ ($K_3 = K_{2,\text{2d}}, K_{2,\text{3d}} = 2 K_{2,\text{2d}} - \beta$) at $q = 5$ to $8.882\times 10^{-16}$.
- **Intertwiner $T_1$ in a magnetic field**: $T_1 \widetilde{V}_L(A) T_1^{-1} = \widetilde{V}_R(A)^{-1}$ holds to $1.67\times 10^{-16}$ – $3.04\times 10^{-16}$ across $q = 2, 3, 4, 5, 6, 8, 12$, so $X \widetilde{U}_0(A) X = \widetilde{U}_0(A)^{-1}$ and $\cos\omega = \cos m \cos\varphi_j$ hold identically in any magnetic field.

### 2. Magnetic Translation Group and Exact Band Counts (`part2`, `part2b`, `part2c`, `part2d`, `part3`, `part3b`, `part3c`)
- **Magnetic cell size (P2.1 confirmed)**: For both odd and even $q$, $\langle U_1^q, U_2, U_3 \rangle$ with $U_1 = T_{(1,0,0)}^{\mathrm{mag}}$, $U_2 = T_{(1,1,0)}^{\mathrm{mag}}$, $U_3 = T_{(1/2,1/2,1/2)}^{\mathrm{mag}}$ has index $q$ in $\Lambda_{\mathrm{BCC}}$, giving $q$ BCC vertices per magnetic unit cell (matrix sizes $2q$ for Weyl, $4q$ for Dirac4, $8q$ for $V^*$ and $\widetilde{W}_{\mathrm{scat}}$, $16q$ for $\widetilde{U}_m$).
  - Comparing with `run1791/c2_landau.py`: `run1791` used $Q_p$ half-step columns on $\mathbb{Z}^2$, so $Q_p = 2q$ (even) enclosed 2 decoupled BCC sublattices of $q$ sites each. At $q = 120$ ($\Phi = 2\pi/120$, $\beta = 2\pi/240$), `V*_2D` reproduces `c2_landau_120_240.out` ($Q_p = 240$) to every printed digit with all multiplicities halved (`(0.0129655, 1)` vs `(0.0129655, 2)`).
- **2D Weyl walk ($k_z = 0$, $F_z = I_2$) — exact band-count law across all 137 fluxes ($q \le 20$ and $q = 24$, `part3_results.json` & `part3b_results.json`, `part2c_results.json`)**:
  - Eigenvalue sheets: $2q$ for all $p/q$.
  - Connected gapped bands:
    $$N_{\mathrm{bands}}^{\mathrm{Weyl,2D}}(p, q) = \begin{cases} 1 & p/q = 0/1,\ 1/1, \\ 2q & q \text{ even}, \\ 2q - 2 & q \ge 3 \text{ odd}. \end{cases}$$
  - **$4\pi$-periodicity in BCC flux $\Phi$ and odd-$q$ mechanism (odd $p$ vs even $p$)**: Because the split step uses half-step edge flux $\beta = B/4 = \Phi/2 = \pi p/q$, shifting $\Phi \mapsto \Phi + 2\pi$ ($p \mapsto p + q$) shifts $\beta \mapsto \beta + \pi$, shifting the quasi-energy spectrum by $\pi/2$ (`1/3` vs `2/3 + pi/2` in 2D matches to $1.57\times 10^{-15}$; `1/3` vs `4/3 + pi/2` in 3D matches to $2.04\times 10^{-15}$). Consequently, for odd $q \ge 3$:
    - **Odd $p$** (`1/3, 1/5, 3/5, 1/7, 1/9, 1/11`): $1$ band straddles $\omega = 0$ and $1$ straddles $\omega = \pi$, leaving even $q - 1$ sheets in $(0, \pi)$ whose middle two sheets form exact Dirac touchings at $\omega = \pm\pi/2$ (gap $= 0.000\times 10^0$ by Nelder-Mead).
    - **Even $p$** (`2/3, 2/5, 4/5, 2/7, 2/9, 2/11, 2/19`): $1$ band straddles $+\pi/2$ and $1$ straddles $-\pi/2$, while the Dirac touchings move to $\omega = 0$ and $\omega = \pi$ (gap $= 0.000\times 10^0$ at $K = (0, 0)$).
    - For $q$ even, $p$ is necessarily odd and $q - 1$ is odd, so all $2q$ gaps remain strictly open (smallest nonzero gap at even $q \le 24$ is $1.12\times 10^{-4}$ at $11/24$ and $13/24$; at odd $q = 19$, the four smallest nonzero gaps outside the touchings at $2/19$ and $17/19$ are $1.92\times 10^{-7}$, verified on `76x76` with zero remaining mismatches at `tol=1e-7`).
- **2D 4-component Dirac walk $\widetilde{W}_{\mathrm{Dirac,2D}}(m)$ at $m = 0.35$ (`part2c_results.json`, `nk=96` / `80`)**:
  - Eigenvalue sheets: $4q$; connected gapped bands: $2q + 2$ for $q$ even ($6, 10, 14, 18, 26$ for $q = 2, 4, 6, 8, 12$) and $2q$ for $q \ge 3$ odd ($6, 10$ for $q = 3, 5, 2/5$), from $\cos\omega = \cos m \cos\phi_j$ (for both odd-$p$ and even-$p$, folding $-\phi$ onto $+\phi$ and opening $2m$ gaps at $0$ and $\pi$).
- **2D BCC scattering walk Harper operator $H_{\mathrm{BCC},2D}$ (`part2d_results.json`)**:
  - Opposite parity rule (standard square-lattice Hofstadter rotated $45^\circ$, $2\pi$-periodic in $\Phi$): $q$ gapped bands for $q$ odd ($3$ at $1/3$, $5$ at $1/5$) and $q - 1$ for $q$ even ($1, 3, 5, 7, 11$ at $q = 2, 4, 6, 8, 12$) with central Dirac touchings at $E = 0$.
- **8-link combined walk $\widetilde{V}^*$ (`part2c_results.json`, `part3c_results.json`)**:
  - **2D ($k_z = 0$) on $16$-divisible / $q$-commensurate grids (`nk=96`, `nk=80` for $q=5$)**: retains $2q$ strictly flat bands ($q$ at $\omega = 0$, $q$ at $\omega = \pi$) and $6q$ dispersive sheets, forming **$2, 12, 8, 28, 20, 28, 60$** gapped bands for $1/2, 1/3, 1/4, 1/5, 1/6, 1/8, 1/12$ (and $24$ for $2/5$).
  - **Exact symmetry mechanism $R_8 = S_8 (O \oplus O)$ for 2D vs 3D flat bands**:
    - Define $O \in O(4)$ in the orthonormal basis $\{w_4, L_x w_4, L_y w_4, L_z w_4\}$ ($w_4 = \frac{1}{2}(1,1,1,1)^T$) with eigenvalues $(+1, -1, -1, +1)$ so $O w_4 = w_4$, $O L_x O = -L_x$, $O L_y O = -L_y$, $O L_z O = +L_z$. Then $O_8 = O \oplus O$ commutes with $S_8$, and $R_8 = S_8 O_8$ is a symmetric involution ($R_8^2 = I_8$, $\mathrm{Tr}(R_8) = +2$).
    - In 2D ($F_z = I_4$, $k_z = 0$), $O F_x(A) O = F_x(A)^\dagger$ and $O F_y(A) O = F_y(A)^\dagger$ hold for arbitrary $(A_x, A_y)$, giving $R V^*_{\mathrm{2D}}(K) R = V^*_{\mathrm{2D}}(K)^\dagger$ at **fixed** $K$ (error $\le 3.00\times 10^{-16}$ for $q = 2..8$) and $\mathrm{Tr}(R V^*_{\mathrm{2D}}) = 0$ ($< 2.0\times 10^{-16}$). Since $\mathrm{Tr}(R) = 2q$, this forces $\mathrm{Tr}(R|_{E_{+1}}) = \mathrm{Tr}(R|_{E_{-1}}) = q$ (verified to $10^{-15}$), guaranteeing $\dim E_{+1}, \dim E_{-1} \ge q$.
    - In 3D ($k_z \neq 0$, $B \neq 0$), $O L_z O = +L_z$ leaves $F_z$ un-conjugated ($O F_z O = F_z \neq F_z^\dagger$), breaking $R V^* R = V^{*\dagger}$ (`err = 0.1108` at $k_z = 0.2$, `1.1101` at $k_z = \pi$ at $q = 2$) and splitting all $2q$ flat bands into dispersive modes (`flat(0, pi) = (0, 0)`). (Note: the old $k$-reversing $S_8 V^*(-K) S_8 = V^*(K)^\dagger$ fails in *both* 2D and 3D whenever $B \neq 0$.)
- **3D BCC walks on dense-$K_3$ / $8$-divisible grids (`part3c_results.json`, `part2b_results.json`)**:
  - Varying $K_3$ over $[0, 2\pi)$ on `6x6x720` (`q=2,3,5,6`) and `8x8x720` (`q=4,8`) closes all subband gaps across $K_3$:
    - **3D Weyl**: **`1`** global connected band across all $q \in \{2, 3, 4, 5, 6, 8\}$ (largest spacing on $S^1$ is $0.006171$ – $0.007576 < 2\pi/720$), and local sheet touchings also occur (e.g. `min_local = 0.000` at `1/3` (`nk=24`) and `1/5` (`nk=20`)).
    - **3D Dirac4 ($m = 0.35$)**: **`2`** global bands (`[m, pi-m]` and `[pi+m, 2pi-m]`, separated by the two $2m = 0.70$ mass gaps; next largest spacing $\le 0.006255$).
    - **3D $\widetilde{V}^*$ (`8x8x360`)**: **`1`** global band across all $q \in \{2, 3, 4, 5, 6, 8\}$ (largest spacing $\le 0.002595$).
    - **3D $H_{\mathrm{BCC},3D}$ (`6x6x360` / `8x8x360`)**: **`1`** global band across all $q \in \{2, 3, 4, 5, 6, 8\}$ (`min|E| = 4.29\times 10^{-20}` at $1/8$ on `8x8x360`, closing the spurious `nk=18` gap).
    - **3D scattering $\widetilde{W}_{\mathrm{scat}}$**: retains ALL **$6q$ flat states** ($3q$ at $\omega = 0$, $3q$ at $\omega = \pi$) at every $(K_1, K_2, K_3)$, protected by $T(A)^\dagger = T(A)$, $T(A)^2 = I_{8q}$, $\mathrm{Tr}(T(A)) = 0$ (verified to $\le 9.93\times 10^{-16}$ across $q = 2..8$).

### 3. Landau-Level Scaling $\omega_n \propto \sqrt{n B}$ (`part3_landau_and_butterfly.py`)
- **P3.2 confirmed (2D Weyl at $k_z = 0$)**:
  - Exact unsplit $n = 0$ chiral zero mode at $\omega_0 = 0$ ($|\omega_0| \le 2.1\times 10^{-15}$ for $q = 20..320$; contrast with $\widetilde{V}^*$ where $n = 0$ splits to $\pm 0.0129655$ at $q = 120$).
  - Landau levels are exponentially flat across $(K_1, K_2)$: max variation $1.61\times 10^{-6}$ at $q = 20$, $4.64\times 10^{-11}$ at $q = 40$, $\le 8\times 10^{-15}$ for $q \ge 80$.
  - Quantitative comparison at $q = 320$ ($\Phi = 0.0196350$, $B = 0.0392699$):
    - $n = 1$: $\omega_1 = 0.14006711$ vs $\sqrt{\Phi} = 0.14012478$ (rel $-4.115\times 10^{-4}$) vs Onsager $0.14006733$ (rel $-1.516\times 10^{-6}$).
    - $n = 2$: $\omega_2 = 0.19800318$ vs $\sqrt{2\Phi} = 0.19816636$ (rel $-8.235\times 10^{-4}$) vs Onsager $0.19800348$ (rel $-1.526\times 10^{-6}$).
    - $n = 3$: $\omega_3 = 0.24240293$ vs $\sqrt{3\Phi} = 0.24270324$ (rel $-1.237\times 10^{-3}$) vs Onsager $0.24240330$ (rel $-1.536\times 10^{-6}$).
    - $n = 6$: $\omega_6 = 0.34237928$ vs $\sqrt{6\Phi} = 0.34323421$ (rel $-2.491\times 10^{-3}$) vs Onsager $0.34237982$ (rel $-1.567\times 10^{-6}$).
- **P3.3 confirmed (Log-log fit of $\omega_n$ vs $n B$)**:
  - Over $q \in \{40, 80, 160, 320\}$ and $n \in \{1..5\}$: slope $= 0.495663$, prefactor $= 0.699875$.
  - Asymptotic regime $q \in \{160, 320\}$, $n \in \{1, 2, 3\}$: **slope $= 0.498853$** (continuum $0.5$), **prefactor $= 0.704374$** (continuum $1/\sqrt{2} = 0.707107$, within $0.39\%$).
- **4-component Dirac Landau levels ($q = 160, m = 0.20$)**:
  - $n = 0$ (mult 1) sits at $\omega_0 = 0.20000000 = m$; $n = 1..5$ (mult 2 each) match $\arccos(\cos m \cos \omega_n^{\mathrm{Weyl}})$ to $1.5\times 10^{-15}$ – $2.4\times 10^{-15}$ and $\sqrt{m^2 + n\Phi}$ to $< 1\%$.

---

## Failed predictions, slips, and limits

- **Failed predictions**:
  1. **P2.2 (2D Weyl band count for odd $q$)**: I left open whether odd-$q$ bands touch or stay separated. Computed result: for odd $q \ge 3$, two sheets form exact Dirac touchings (at $\omega = \pm \pi/2$ for odd $p$, and at $\omega = 0, \pi$ for even $p$ due to the $4\pi$-periodicity in $\Phi$), reducing the gapped band count from $2q$ to $2q - 2$.
  2. **P2.4 (flat bands of 3D $\widetilde{V}^*$ and 3D subband gaps)**: Predicted $2q$ flat bands ($q$ at $0$, $q$ at $\pi$) in $\widetilde{V}^*$ for all $p/q$. In 2D ($k_z = 0$) this holds, protected by $R_8 = S_8(O \oplus O)$ ($R V^*_{\mathrm{2D}} R = V^{*\dagger}_{\mathrm{2D}}$), but in 3D ($k_z \neq 0$) it FAILS because $O L_z O = +L_z$ breaks $R V^* R = V^{*\dagger}$ and all $2q$ flat bands become dispersive. Likewise, on dense-$K_3$ grids, 3D Weyl, 3D $V^*$, and $H_{\mathrm{BCC},3D}$ close all global subband gaps (`1` global band; `2` mass-gapped bands for 3D Dirac4).
- **Slips (fixed, including post-review fixes)**:
  1. Initial `part2_bands_and_butterfly.py` sorted eigenvalues modulo $2\pi$ with a fixed branch cut at $0$ and used a naive spacing threshold `gap_tol=0.01`; fixed in `part2b`/`part2c`/`part3` via global-gap branch cuts and direct flat-band checks.
  2. In `part2_bands_and_butterfly.py`, `1/7` at $100 \times 100$ missed the Dirac touching at $\pi/2$; resolved with $q$-commensurate meshes and Nelder-Mead minimization.
  3. In `part3_landau_and_butterfly.py`, `|ang| < 0.8` excluded $n=5$ at $q=40$; fixed to `|ang| < 1.1` and explicit `fit_pts`.
  4. In `part3b_check_mismatches.py`, `tol = 1e-6` left `2/19` and `17/19` as residual mismatches; resolved on `nk=76` at `tol = 1e-7` (open gaps $1.92\times 10^{-7}$, `still_diff = []`).
  5. Post-review fixes (from hostile review of C3): (a) distinguished odd-$p$ ($\pm\pi/2$ touchings) from even-$p$ ($0,\pi$ touchings) under $4\pi$ $\Phi$-periodicity; (b) updated `part2c` 2D $\widetilde{V}^*$ to $16$-divisible meshes (`nk=96`/`80`, fixing `1/6, 1/8, 1/12` from `26, 30, 62` to `20, 28, 60`); (c) updated `part2b` (`H_BCC_3D`) and `part3c` to dense-$K_3$ / $8$-divisible grids (`6x6x720`, `8x8x720`, `8x8x360`), eliminating spurious coarse-mesh 3D gaps; (d) replaced the incomplete $S_8 V^*(-K) S_8 = V^*(K)^\dagger$ discussion with the exact $R_8 = S_8(O \oplus O)$ symmetry theorem.
- **Limits**:
  - Uniform static $\vec{B} = (0, 0, B)$ only (no $\vec{B}$ along $(1,1,1)$ or $(1,1,0)$, and no dynamical electromagnetic field).
  - Rational fluxes $p/q$ with $q \le 24$ for the full butterfly and $q \le 320$ for Landau levels; irrational $\Phi/(2\pi)$ (Cantor measure-zero spectrum) is inferred from the $q \to \infty$ fragmentation trend, not proved analytically here.
  - Band Chern numbers (TKNN integers) were not computed.
  - Nothing is in Lean.

