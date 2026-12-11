# GravityByStorey (Batch 4, Part J4) — Lab Notes

**Status:** Exploration: leads, not results (`notes/batch4/QUEUE.md` line 200).

## Searched first

Ran `.venv/bin/python scripts/registry.py find` and `.venv/bin/python scripts/seen.py` twice with distinct keyword sets:
1. `CRY-826 lattice Green function`:
   - `CRY-826` (`sims/run1772/`, computed): exact reduction of the $E_{12}$ net at rest to the 3D body-centred cubic (BCC) lattice with 8 links $\pm s_i$, $s_i = \frac{1}{2}(\pm 1, \pm 1, \pm 1)$ (even signs), symbol $1 - \cos k_1 \cos k_2 \cos k_3$ in doubled coordinates $n = 2x$, and asymptotic expansion
     $$G_3(x) = \frac{1}{\pi \rho}\left[1 - \frac{5}{16}\frac{K_4(\hat{x})}{\rho^2} + O(\rho^{-4})\right], \qquad \rho = |x| = \frac{|n|}{2},$$
     with origin value $G_3(0) = \Gamma(1/4)^4/(4\pi^3) = 1.393203929685676859184246\dots$ (`CRY-582`).
   - `Physics/Gravity/SteadyCountsOnTheNet.lean` and `Physics/Gravity/FarFieldOfTheCounts.lean`: Lean formalization of the $d=3$ BCC reduction, summability, balance equation, and axis limit $|n| G(n) \to 2/\pi$.
   - `STA-026`, `STA-031`, `CRY-184`, `CRY-795`, `CRY-829`.
2. `steady counts balance E16 sub-stage`:
   - `CRY-531` and `CRY-532` (`sims/run1612/`): $M_d = E_8^\perp \subset E_{9+d}$ ($d = 1\dots 8$) has rank $d+1$, signature $(d,1)$, determinant $-d$, and $2(d+1)$ shortest null vectors $\pm n_0, \dots, \pm n_d$ with forward Gram matrix $1 - J$ and time vector $w = \sum_{i=0}^d n_i$, $\langle w, w \rangle = -d(d+1)$. Space projections $s_i$ are the weights of the fundamental representation of $A_d$ (regular $d$-simplex of squared norm $d/(d+1)$).
   - `CRY-859` (`sims/run1791/`): turns/charge on links feeding the same balance on BCC.
   - No prior run or record addresses the $d=4$ or $d=7$ lattice Green function leading constant, nor steady counts on glued quaternion sub-stages of $E_{16}$.
3. Directory check: `ls sims/batch4/ notes/batch4/` confirmed `GravityByStorey` does not yet exist in either directory.

## What is tested and why

1. **Lattice Green function leading term and constant for $d = 4$ ($E_{13}$, 10 links) and $d = 7$ ($E_{16}$, 16 links), checked against $d = 3$ ($E_{12}$, 8 links):**
   - Establish the exact $E_{9+d}$ simplex normalization for $s_0, \dots, s_d \in \mathbb{R}^d$ matching `CRY-826` at $d=3$.
   - Derive analytically the leading asymptotic $G_d(x) \sim C_d / |x|^{d-2}$ (and the subleading $O(|x|^{-d})$ anisotropy term) and verify numerically to $< 0.1\%$ at large $|x|$ using the exact Bessel-Laplace representation.
   - Clarify the exponent in `QUEUE.md` line 196: in $d = 7$ spatial dimensions, the potential / steady-count excess falls as $1/r^{d-2} = 1/r^5$ and the force ($-\nabla \phi$) falls as $1/r^6$ (not $1/r^7$).
2. **Steady counts on two quaternion sub-stages $S_1 = \{1, e_a, e_b, e_c\}$ and $S_2 = \{1, e_c, e_d, e_e\}$ of $E_{16}$ glued along their shared $1 + 1$ stage $\{1, e_c\}$:**
   - Determine the exact lattice geometry of $S_1$, $S_2$, $S_1 \cap S_2$, and $S_1 \cup S_2$ both inside $M_7$ ($E_{16}$'s complement) and in each sub-stage's own rest projection.
   - Solve exactly (Fourier transform + Schur complement on the junction, verified against direct finite/FFT lattice solutions) for a unit source in $S_1$ (both on the junction and $h$ steps off the junction), across all consistent glued interpretations:
     - (A) Two 3D lattices glued along a 1D spatial spine (codimension 2 in 3D);
     - (B) Two 3D BCC lattices glued along the exact 2D spatial span of $\{\pm s_0, \pm s_c\}$ (codimension 1 in 3D);
     - (C) The exact 4D + 4D spacetime sub-lattices $L_1 \cup_\Sigma L_2 \subset M_7$ glued along $\Sigma = \text{span}(\pm n_0, \pm n_c) \cong \mathbb{Z}^2$ (codimension 2 in 4D), for both a 4D point source and a static $S_1$-body line source along $w_1 = n_0 + n_a + n_b + n_c$;
     - (D) Comparison with the full 6-link $5+1$ sub-lattice $\text{span}(S_1 \cup S_2) \cong \mathbb{Z}^6$.

## Predictions (written BEFORE running any code)

- **P1 (Simplex normalization & leading Green function constant $C_d$):**
  From $n_i = \frac{1}{d+1} w + s_i$ with Gram $1 - J$ and $\langle w, w \rangle = -d(d+1)$, the space vectors $s_0, \dots, s_d \in \mathbb{R}^d$ satisfy $\sum_{i=0}^d s_i = 0$, $s_i \cdot s_j = \delta_{ij} - \frac{1}{d+1}$, $\sum_{i=0}^d s_i s_i^T = I_d$, and generate the $A_d^*$ lattice $\Lambda_d$ with fundamental cell volume $\text{vol}(\mathbb{R}^d / \Lambda_d) = \frac{1}{\sqrt{d+1}}$ (at $d=3$: $1/2$, matching cube side $\rho = |x| = 1$).
  Near $k = 0$, $1 - \lambda_d(k) = \frac{|k|^2}{2(d+1)} + O(|k|^4)$, which is the unique zero in the Brillouin zone $B_d^*$ of volume $(2\pi)^d \sqrt{d+1}$.
  Therefore, for $d \ge 3$ in canonical normalization ($\sum s_i s_i^T = I_d$):
  $$G_d(x) \sim \frac{C_d}{|x|^{d-2}}, \qquad C_d = \frac{\sqrt{d+1}\, \Gamma(d/2 - 1)}{2 \pi^{d/2}}.$$
  Specifically:
  - $d = 3$: $C_3 = \frac{1}{\pi} \approx 0.3183098862$.
  - $d = 4$: $C_4 = \frac{\sqrt{5}}{2 \pi^2} \approx 0.1132833443$, decaying as $1/|x|^2$.
  - $d = 7$: $C_7 = \frac{3 \sqrt{2}}{4 \pi^3} \approx 0.0342073772$, decaying as $1/|x|^5$ (force $1/|x|^6$).
- **P2 (Subleading correction for $d=4, 7$):**
  Because $\lambda_d(-k) = \lambda_d(k)$, there is no relative $O(|x|^{-1})$ correction. The first correction is relative $O(|x|^{-2})$ (absolute $O(|x|^{-d})$), coming from the quartic term $\frac{1}{24(d+1)} \sum_{i=0}^d (k \cdot s_i)^4$, which we expect to be anisotropic (proportional to a quartic simplex harmonic) for $d=4$ and $d=7$ as it is for $d=3$.
- **P3 (Bessel-Laplace verification):**
  The exact identity
  $$G_d(x) = \int_0^\infty dt\, e^{-t} \sum_{r \in \mathbb{Z}} \prod_{j=0}^d I_{|a_j + r|}\!\left(\frac{t}{d+1}\right) \qquad \left(x = \sum_{j=0}^d a_j s_j\right)$$
  will reproduce `CRY-826`'s $G_3(0) = \Gamma(1/4)^4/(4\pi^3)$ to $> 20$ digits and match $C_d / |x|^{d-2}$ to $< 0.1\%$ at sufficiently large $|x|$ (checking along multiple directions in $d=4$ and $d=7$).
- **P4 (Exact geometry of $S_1 \cup S_2$ in $E_{16}$):**
  In $M_7$, $S_1 \cup S_2$ spans a 6D lattice of signature $(5,1)$ and determinant $-5$; in $M_7$'s 7D space slice $W_7^\perp$, $s_0^{(7)}+s_a^{(7)}+s_b^{(7)}+s_c^{(7)}$ has squared norm $2 \neq 0$, so $S_1$ spans a 4D subspace of $\mathbb{R}^7$ and $S_1 \cup S_2$ spans a 6D subspace of $\mathbb{R}^7$. Only after quotienting by $S_1$'s own time $w_1$ does $S_1$ become 3D BCC, in which $\{n_0, n_c\}$ projects to a 2D sublattice $\Sigma_{2D}$ (while its intrinsic $1+1$ quotient by $w_{12} = n_0 + n_c$ is 1D).
- **P5 (Leakage between glued quaternion sub-stages):**
  Counts **do leak** from $S_1$ into $S_2$ with a **long-range power law** (no exponential shielding):
  - **Model A (3D glued along 1D spine, codim 2):** because the 2D transverse random walk is recurrent, counts hit the spine with probability $1$, and the leaked field in $S_2$ decays as $\frac{1}{2} G_3(x, z) \sim \frac{C_3}{2 r}$ ($1/r$), with a slow $O(1/\ln r)$ pre-asymptotic correction when the source is off-spine ($h > 0$).
  - **Model B (3D BCC glued along 2D plane $\Sigma_{2D}$, codim 1):** exact Schur complement gives $u_2(x, z) \sim \frac{1}{2} G_3(x, z) \sim \frac{1}{2\pi r}$ for an off-junction source (and $\frac{3}{4} G_3(x, z)$ for a degree-12 on-junction source).
  - **Model C (4D + 4D glued along 2D $1+1$ stage $\Sigma \cong \mathbb{Z}^2$, codim 2):** a 4D point source leaks as $\frac{1}{2} G_4 \sim \frac{C_4}{2 R^2}$; a static $S_1$-body (line source along $w_1$) induces $1/|x_\parallel|$ on $\Sigma$ and leaks into the bulk of $S_2$ as $1/(R \ln R)$ (localized in $S_2$'s proper time, not static in $S_2$).
  - **Model D (Full 6-link $5+1$ lattice):** static source falls off as $1/\rho^3$ (5D).

## Addition to J4: Stack of Parallel Copies & Bridging Sub-Stages — Predictions (written BEFORE running any code)

- **P6 (Stack structure along link 5, `CRY-831`):**
  In $M_7$ ($E_{16}$'s complement, basis $n_1, \dots, n_8$ with Gram $1 - J_8$), taking $S_1 = \{n_1, n_2, n_3, n_4\}$ and displacing by $a_5 = n \in \mathbb{Z}$ along the fifth null link $n_5$ (with $a_6 = a_7 = a_8 = 0$) gives parallel copies $S_1^{(n)} = \{ \sum_{j=1}^4 a_j n_j + n\, n_5 \}$, each an exact copy of $E_{12}$'s complement. By `CRY-831`, the frame number along link $j$ is $-a_j$, which is unmixed by $S_1$'s own links $\pm n_1, \dots, \pm n_4$ (the direct $E_{16}$ analogue of $E_9$'s frame coordinate $v_9 = n$ along $\delta$ unmixed by $E_8$'s roots). Thus the copies $S_1^{(n)}$ form a 1D ordered stack along link 5 ($n = \pm 1$ nearest neighbours of $n = 0$).
- **P7 (Enumeration of Fano bridges):**
  Labeling the 8 links $\{0, 1, \dots, 7\} \leftrightarrow \{1, e_1, \dots, e_7\}$ with $S_1 = \{0, 1, 2, 3\}$ and fifth link $e_4$:
  - **1** sub-stage is $S_1$ itself ($a_4 = 0$).
  - **3** sub-stages contain $e_4$: $B_1 = \{0, 1, 4, 5\}$, $B_2 = \{0, 2, 4, 6\}$, $B_3 = \{0, 3, 4, 7\}$. Each $B_i$ intersects every copy $S_1^{(n)}$ along a parallel $(1+1)$ line/plane $\{0, i\}$ at $a_4 = n$, one step apart along $e_4$ between $n = 0$ and $n = 1$, bridging all consecutive neighbours $n \leftrightarrow n+1$ along link 5 (one per axis $\{0, i\}$ of $S_1$). By $S_4$ symmetry across $\{e_4, e_5, e_6, e_7\}$, every outside link 5..8 has the same 3-bridge structure.
  - **3** sub-stages lack $e_4$ ($\{0,1,6,7\}$, $\{0,2,5,7\}$, $\{0,3,5,6\}$) and stay at $a_4 = 0$.
- **P8 (The leak across $a_5 = n$ and observer signature in $a_5 = 1$):**
  1. Counts **do leak** through the bridging sub-stages $B_i$ into $a_5 = 1, 2, 3, \dots$ (neither zero nor a flat $n$-independent fraction).
  2. **Observer signature in $a_5 = 1$:** Because the bridge injects flux into $S_1^{(1)}$ all along the crossing $(1+1)$ line/plane $\Sigma^{(1)}$ with transverse width $\sim n$ inside $B_i$, an observer in copy $a_5 = 1$ sees a **smooth, cored halo** around $\Sigma^{(1)}$ (with core scale $\sim n$ near the origin, rather than a point-source singularity or sharp line cusp), transitioning to a power-law tail at $r \gg n$.
  3. **Scaling in $n$ and $r$:**
     - In a **finite 2-copy** bridged pair ($n = 0, 1$ only), the leaked potential in copy $1$ falls off at large $r$ with the same $1/r$ (3D) or $1/R^2$ (4D point) law as a single glued pair.
     - In an **infinite stack** ($n \in \mathbb{Z}$) where every copy $S_1^{(m)}$ drains flux out of $B_1$, the Schur complement in $(k_\parallel, k_n)$ predicts screening along the stack:
       - For 3D BCC copies bridged along 2D $\Sigma^{(n)}$ (codim 1): $\mu(k_\parallel) \sim c_1 |k_\parallel|$ and $\beta(k_\parallel, k_n) \sim c_2(|k_\parallel|^2 + k_n^2)$ give $\hat{u}(k_\parallel, n) \sim |k_\parallel|^{-1/2} \exp(-n \sqrt{c_1 |k_\parallel| / c_2})$, yielding **$1/n^3$** falloff across $n$ at fixed small $r$ and **$1/r^{3/2}$** falloff in $r$ inside copy $n$.
       - For 1D-glued 3D copies or 4D copies bridged along 2D $\Sigma^{(n)}$ (codim 2): $\mu(k_\parallel) \sim c/\ln(1/|k_\parallel|)$ and $\beta \sim 2\sqrt{|k_\parallel|^2 + k_n^2}$ give a $|k_n|$ cusp yielding **$1/n^2$** at large $n$.
  4. **Coupling-rule invariance:** All three natural vertex-coupling rules (unweighted equal-probability average on crossing vertices, unit-conductance union $L_{S_1} + L_B - L_\Sigma$, and equal sub-stage flux sharing $L_{S_1} + L_B$) will give the **same** asymptotic power laws in $n$ and $r$, differing only by $O(1)$ prefactors (e.g. degree ratio $\deg(x_0)/\deg_{\text{bulk}}$ when the source sits on a crossing vertex).

---

## Results (after running scripts)

Marks: `[exact]` = sympy / closed form; `[num]` = `mpmath` / `scipy` / `numpy` quadrature & sparse solve.

### 1. Lattice Green function on $E_{9+d}$ for $d = 3, 4, 7$ (`part1_simplex_green.py`, `extra_checks.py`)

- **Exact simplex geometry `[exact]`:** Verified for $d = 3, 4, 7$ that $s_i = n_i - \frac{1}{d+1} w \in \mathbb{R}^d$ satisfy $\sum_{i=0}^d s_i = 0$, $s_i \cdot s_j = \delta_{ij} - \frac{1}{d+1}$ ($|s_i|^2 = \frac{d}{d+1}$), $\sum_{i=0}^d s_i s_i^T = I_d$, and $\det(\text{Gram}(s_1,\dots,s_d)) = \frac{1}{d+1}$, giving fundamental covolume $\text{vol}(\mathbb{R}^d / \Lambda_d) = \frac{1}{\sqrt{d+1}}$ (and Brillouin zone volume $(2\pi)^d \sqrt{d+1}$).
- **Leading asymptotic `[exact]`:** Near $k = 0$, $1 - \lambda_d(k) = \frac{|k|^2}{2(d+1)} + O(|k|^4)$ gives:
  $$G_d(x) \sim \frac{C_d}{|x|^{d-2}}, \qquad C_d = \frac{\sqrt{d+1}\,\Gamma(d/2 - 1)}{2\pi^{d/2}} \quad (\text{canonical } \sum s_i s_i^T = I_d):$$
  - $d = 3$ ($E_{12}$, 8 links): $C_3 = \frac{1}{\pi} \approx 0.31830988618$, $G_3 \sim \frac{1}{\pi |x|}$ (`CRY-826`). Link-length units: $C_3^{\text{link}} = \frac{2}{\sqrt{3}\pi}$.
  - $d = 4$ ($E_{13}$, 10 links): $C_4 = \frac{\sqrt{5}}{2\pi^2} \approx 0.11328052709$, $G_4 \sim \frac{\sqrt{5}}{2\pi^2 |x|^2}$ (force $\propto 1/|x|^3$). Link-length units: $C_4^{\text{link}} = \frac{5\sqrt{5}}{8\pi^2}$.
  - $d = 7$ ($E_{16}$, 16 links): $C_7 = \frac{3\sqrt{2}}{4\pi^3} \approx 0.03420791805$, $G_7 \sim \frac{3\sqrt{2}}{4\pi^3 |x|^5}$ (potential $\propto 1/r^5$, force $\propto 1/r^6$; `QUEUE.md` line 196 wrote $1/r^7$ in prose). Link-length units: $C_7^{\text{link}} = \frac{192}{49\sqrt{7}\pi^3}$.
- **Subleading $O(|x|^{-d})$ anisotropy `[exact]`:** For $d = 3, 4, 7$, $Q_4(k) = \sum_{i=0}^d (k \cdot s_i)^4$ has a non-vanishing harmonic quartic component $H_4(k)$ (`Q4_iso = False`). Its Fourier transform gives an exact relative $O(|x|^{-2})$ correction: for $d=3$, $-\frac{5}{16}\frac{K_4}{|x|^2}$ (`CRY-826`); for $d=4$ and $d=7$, explicit quartic simplex harmonics stored in `part1_results.json`.
- **Numerical verification via Bessel-Laplace `[num]`:**
  - Sanity check $d=3$: $G_3(0) = 1.3932039173$ vs Watson exact $1.3932039297$ (diff $1.24 \times 10^{-8}$, tail gap at $T_0=800$: $3.44 \times 10^{-6}$); at $x=(10,0,0)$, $G_3 = 0.0317914655$ (`CRY-826`: $0.0317914683$).
  - $d = 4$: all 3 directions converge to $C_4/|x|^2$ well below $0.1\%$ at $|x| \approx 31$ (`link_a1` $|x|=31.305$: $+5.113\times 10^{-4}$, predicted $O(|x|^{-2})$ term $+5.102\times 10^{-4}$, residual $+1.14\times 10^{-6}$; `pair_a11` $|x|=30.672$: $-3.540\times 10^{-4}$ vs $-3.543\times 10^{-4}$, residual $+2.89\times 10^{-7}$; `skew_a21` $|x|=35.777$: $+2.40\times 10^{-5}$ vs $+2.44\times 10^{-5}$, residual $-4.27\times 10^{-7}$).
  - $d = 7$: `pair_a11` has vanishing quartic harmonic ($H_4 = 0$ on that direction!) and matches $C_7/|x|^5$ to $+1.19\times 10^{-5}$ already at $|x|=30.619$; `link_a1` ($|x|=84.187$) matches to $+8.83\times 10^{-4}$ ($0.088\%$) and `half_a1111` ($|x|=84.853$) to $-3.04\times 10^{-4}$ ($0.030\%$), while at $|x| \sim 30$ subtracting our exact analytic $O(|x|^{-2})$ harmonic leaves residuals $+4.47\times 10^{-5}$ and $-1.50\times 10^{-6}$.

### 2. Two quaternion sub-stages glued along their shared $1 + 1$ stage (`part2_glued_substages.py`)

- **Geometry `[exact]`:** Inside $M_7$ (det $-7$), $S_1 = \{0,1,2,3\}$ and $S_2 = \{0,3,4,5\}$ have det $-3$ each; $S_1 \cap S_2 = \{0,3\}$ has det $-1$ (a $1+1$ stage); $S_1 \cup S_2$ has det $-5$ (a $5+1$ stage). In $W_7^\perp \cong \mathbb{R}^7$, $|s_0^{(7)}+s_1^{(7)}+s_2^{(7)}+s_3^{(7)}|^2 = 2 \neq 0$, so $S_1$ spans a 4D subspace and $S_1 \cup S_2$ a 6D subspace of $\mathbb{R}^7$. Only in $S_1$'s own rest frame ($w_1$ quotiented out) does $S_1$ become 3D BCC, where $\{0,3\}$ spans a 2D sublattice $\Sigma_{2D}$ (rank 2, Gram det $1/2$).
- **Leakage `[exact + num]`:** Counts leak into $S_2$ with a long-range power law in every glued model:
  - **Model A (3D SC glued along 1D spine, codim 2):** for $h=0$ (on spine), $u_2 / (0.5\, G_{\text{asym}}) = 0.99926$ at $r = 40$ and $1.00011$ at $r = 80$ ($1/r$ Newton law with factor $1/2$); for $h=3$ (off spine), approaches $0.5\, G_3$ slowly via $1 - c/\ln r$ ($0.9967$ along spine at $r=40$, $0.5765$ transverse at $r=40$, $0.6190$ at $r=80$).
  - **Model B (3D BCC glued along exact 2D $\Sigma_{2D}$, codim 1):** $u_2 / (0.5\, G_{\text{lead}}) = 1.00352$ ($y_0 = 0$, $r = 24$) and $u_2 / (0.5\, G_{\text{lead, img}}) = 1.00333$ at $(24,24,0)$ and $1.00595$ at $(0,0,24)$ ($y_0 = 3$, using exact skew BCC reflection image $[x_1+y_0, x_2+y_0, |z|+y_0]$); verified against $L=14$ ($47{,}937$ vertices) and $L=24$ ($232{,}897$ vertices) sparse box solves (where `y0=3` converges cleanly to `inf_fourier`: `(2,2,0): 0.02729 -> 0.03228 -> 0.03993`, `(0,0,2): 0.03389 -> 0.03887 -> 0.04652`, `(0,0,4): 0.02053 -> 0.02535 -> 0.03294` with uniform $O(1/L)$ Dirichlet shift).
  - **Model C1 (4D + 4D glued along 2D $\Sigma \cong \mathbb{Z}^2$, point source):** $u_2 / (0.5\, G_4) = 1.0008$ at $R=14.14$ ($h=0$, $1/R^2$ law), slow $1/\ln R$ climb for off-junction $h=(2,0)$ ($0.5017$ at $R=14.14$).
  - **Model C2 (4D + 4D glued along 2D $\Sigma$, static $S_1$-body line source along $w_1$):** on $\Sigma$, $u_\Sigma$ converges to $\frac{1}{\pi\sqrt{3x_0^2 - 2x_0 x_c + 3x_c^2}}$ (`ratio = 0.99988` at $(32,32,0,0)$); into the bulk of $L_2$, falls as $1/(R \ln R)$ (`R * u2 = 0.04815` at $R=32$).
  - **Model D (Full 6-link $5+1$ lattice):** $d=5$ static potential falls as $C_5 / |x|^3$ ($C_5 = \frac{\sqrt{6}\,\Gamma(3/2)}{2\pi^{5/2}} = \frac{\sqrt{6}}{4\pi^2}$).

### 3. Addition to J4: Stack of parallel copies & bridging sub-stages (`part3_stack_bridges.py`, `extra_checks.py`)

- **(i) Stack identification `[exact]`:** Copies $S_1^{(n)}$ displaced by $a_5 = n$ along the null vector $n_5$ ($\langle n_5, n_5 \rangle = 0$) carry `CRY-831` frame number $f_5 = -n$, unmixed by $S_1$'s links $\pm n_1..\pm n_4$ (analogous to $E_9$'s frame $n$ along $\delta$).
- **(ii) Fano bridges `[exact]`:** For $S_1 = \{0,1,2,3\}$ and outside link $e_4$, exactly 3 sub-stages contain $e_4$: $B_1 = \{0,1,4,5\}$, $B_2 = \{0,2,4,6\}$, $B_3 = \{0,3,4,7\}$, bridging consecutive copies $n \leftrightarrow n+1$ along parallel $1+1$ lines/planes $\{0,1\}$, $\{0,2\}$, $\{0,3\}$ one step apart; the other 3 sub-stages lack $e_4$ and stay at $a_4 = 0$. The same 3+3 split holds symmetrically for each outside link $e_4..e_7$.
- **(iii) The leak across $a_5 = n$ and observer signature in $a_5 = 1$ `[exact + num]`:**
  - **Infinite 3D BCC stack bridged by $B_1$:** Closed-form $k_n$-residue gives $\hat{u}_\Sigma(k_\parallel, n) \sim |k_\parallel|^{-1/2} \exp(-n \cdot 2^{+1/4}|k_\parallel|^{1/2})$, which falls off as **$1/n^3$** across copies ($n^3 u(n) \to \frac{\sqrt{2}}{\pi} \approx 0.45016$; at $n=24$: $0.4410$ for `union`, $0.4365$ for `flux_share`, $0.2242 \to \frac{1}{\sqrt{2}\pi}$ for `half_bridge`) and as **$1/r^{3/2}$** inside copy $n=1$ ($r^{1.5} u \to \frac{\Gamma(3/4)}{2^{1/4}\pi\Gamma(1/4)} \approx 0.09048$; $0.0922$ at $r=24$). Near the origin of copy $n=1$, $(0,0,0)$ and $(1,1,0)$ share the same peak plateau $u = 0.1158$ (a **smooth, cored halo**, not a point source).
  - **Finite $N$-copy 3D BCC stack ($N = 2, 4$):** For finite $N$, flux cannot escape to $n \to \infty$, so at $r \gg N^2$ inside copy $1$ it reverts to **$1/(N\pi r)$** ($r u \to 0.1630 \approx 1/(2\pi)$ for $N=2$; $r u \to 0.0800 \approx 1/(4\pi)$ for $N=4$).
  - **Infinite 4D spacetime stack bridged by $B_1$:** Because $\beta(k_\parallel, k_n) \sim 2\sqrt{|k_\parallel|^2 + k_n^2}$ is smooth for $|k_\parallel| > 0$, phase space at $|k_\parallel| \lesssim 1/n$ suppresses the tail to **$c (\ln n)^2 / n^4$** for a 4D point source ($n^4 u / (\ln n)^2 \approx 0.067$ at $n=64$) and **$c (\ln n) / n^3$** for a static $S_1$-body line source ($n^3 u / \ln n \approx 0.088$ at $n=64$).
  - **All 3 vertex-coupling rules & sparse 3-bridge check:** `union`, `flux_share`, and `half_bridge` all yield identical asymptotic power laws in $n$ and $r$ (only shifting $O(1)$ prefactors); the $13{,}500$-vertex sparse solve with all 3 bridges $B_1, B_2, B_3$ confirms a smooth halo in copy $n=1$ enhanced along the 3 crossing planes (`0.1648` at $(0,0,0)$ vs `0.7046` in copy $0$).

## Predictions: held / failed

- **P1–P4:** Held completely (exact leading constants $C_4, C_7$, subleading $O(|x|^{-2})$ harmonic, $< 0.1\%$ match at large $|x|$, exact lattice geometry).
- **P5:** Held completely across Models A, B, C1, C2, D.
- **P6, P7:** Held completely.
- **P8:** Partially held, **one explicit failure**:
  - P8(1), P8(2), P8(3a) (infinite 3D BCC stack $1/n^3$ and $1/r^{3/2}$, finite-$N$ $1/(N\pi r)$, smooth cored halo in copy 1), and P8(4) (coupling-rule invariance) all **held**.
  - **FAILED prediction in P8(3b):** We predicted $1/n^2$ for the 4D infinite stack by keeping only the $k_\parallel = 0$ cusp of $\sqrt{|k_\parallel|^2 + k_n^2}$. Numerically and by re-deriving the $|k_\parallel| \lesssim 1/n$ phase-space integral, the 4D infinite stack falls faster: **$1/n^4$** (up to $(\ln n)^2$) for a 4D point source and **$1/n^3$** (up to $\ln n$) for a static $S_1$-body line source.

## Slips and limits

- **Slips fixed during run & after review:** (1) Initial `K0` prefactor in `part1_simplex_green.py` had $\sqrt{d+1}$ instead of $1/\sqrt{d+1}$, caught immediately by the `d=3` Watson $G_3(0)$ sanity check (`gap_T0 = 3.00`); (2) `exact_subleading_formula` divided by `r2**2` instead of `r2**3` initially, caught at `d=4, k=10`; (3) `G2D_massive_bessel` using `scipy.integrate.quad(..., np.inf)` hit `nan` on small $m^2$, replaced by exact closed-form-in-$k_2$ + `sinh` quadrature `G2D_massive_vec`; (4) `4 - cos k0 - cos kc` cancelled to `0` at $k \sim 10^{-8}$ in `Model C2` when `Nu=144`, fixed by half-angle formulas `2 sin^2(k/2)`; (5) in `Model A` at `site=[0, 80, 0]`, the inner `G2D_massive_vec(m2, 80, 0)` evaluated oscillatory `cos(80 k_1)` on `_GL_N=64` nodes instead of sorting `|y1| <= |y2|` to use analytic `xi**80` (initially misdiagnosed here as outer `N_quad` resolution; fixed by sorting `ay1, ay2 = sorted((abs(int(y1)), abs(int(y2))))`, restoring `u2/(0.5*asym) = 1.00011` at `[0, 80, 0]`); (6) in `Model B` (`y0 = 3`), `solve_model_B` originally had `np.exp(-1j * y0 * phi)` (evaluating `y0 = -3` instead of `+3`) and unskewed `r_img` (`[x1, x2, |z|+|y0|]`), fixed to `+1j * y0 * phi` (and in `part3_stack_bridges.py` L137) and skew BCC image `[x1+y0, x2+y0, |z|+y0]`, now matching `L=14` and `L=24` sparse solves cleanly.
- **Limits:** All results here are **exploration: leads, not results** (`QUEUE.md` lines 200, 212). No Lean proofs; steady additive source is put in (`CRY-775`); in `sparse_all_three_bridges_check`, the 3 bridges share link $n_4$ on the 1D intersection line $y_1=y_2=y_3$ with multiplicity 3 rather than 1 (affecting only the degree on that 1D spine, not the qualitative halo).


