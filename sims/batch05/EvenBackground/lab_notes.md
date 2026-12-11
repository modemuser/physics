# Lab Notes: A4 `EvenBackground`

**Status:** Exploration (leads, not results).

## Searched first
- `.venv/bin/python scripts/registry.py find "cosmological constant uniform tension"` -> 0 hits; `"even background steady density clock ruler"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "cosmological constant"` -> 55 lines (old-map `WAL-069`, `COS-006`, new-map open lead `CRY-356`, hollow diamond `H-050`).
- `.venv/bin/python scripts/seen.py "uniform density clock"` -> 0 hits.
- Inspected `spine/schwarzschild.md` for the exact clock/ruler metric and Einstein tensor `CRY-069`.
- `ls -la sims/batch5/EvenBackground notes/batch5/EvenBackground.md` -> both free.

## Predictions (written BEFORE running any script)
1. **Ill-posedness of steady state:** The uniform-source steady-count equation $(I - P) u = \rho_0 \mathbf{1}$ ($\rho_0 > 0$ at every place in every copy of every kind) has **no finite steady-state solution**:
   - $\mathbf{1} \in \ker(I - P)$, so on any finite/periodic net $\mathbf{1}^T (I - P) u = 0 \neq \rho_0 N$;
   - On the infinite net, summing the Green function $G_d(r) \sim C_d / r^{d-2}$ over a ball of radius $R$ diverges as $\int^R r^{d-1} r^{-(d-2)}\,dr \propto R^2 \to \infty$ in **every** dimension $d \ge 3$ ($d=3, 7$, and in all leak models of A3). Thus the unregularized steady count in our copy is **infinite / ill-posed**.
2. **Regularized even background $u_{\text{bg}} = \text{const} \in (0, 1)$:**
   - Under an IR regulator (e.g. uniform sink $\mu^2 > 0$, $u_{\text{bg}} = \rho_0/\mu^2$), the steady count is **even** across our copy, and gives constant clock $N = (1 - u_{\text{bg}})/(1 + u_{\text{bg}})$ and constant ruler $L = (1 + u_{\text{bg}})^2$.
   - This is a pure constant rescaling of Minkowski coordinates: $R_{\mu\nu\rho\sigma} = 0$, $G_{\mu\nu} = 0$ ($\rho = 0, p = 0$): **neither** a uniform density **nor** a uniform tension ($p = -\rho$).
   - Moreover, adding $u_{\text{bg}} \neq 0$ to a localized harmonic mass $u_0 = M/(2r)$ breaks vacuum $G_{ij} = 0$ at $O(u_{\text{bg}} M / r^3)$.
3. **Static ball vs de Sitter ($u(r)$):**
   - A finite uniform-density ball solving $\Delta u = -2\pi\varepsilon \psi^5$ gives $\rho > 0$ with $O(u)$ radial/tangential stress, NOT $p = -\rho$.
   - Static isotropic de Sitter has $N = (1 - \frac{1}{4}H^2 r^2)/(1 + \frac{1}{4}H^2 r^2)$ and $\psi^2 = (1 + \frac{1}{4}H^2 r^2)^{-1}$; the tower's clock forces $u = +\frac{1}{4}H^2 r^2$, while the tower's ruler $\psi = 1 + u$ then curves with the **opposite sign** to de Sitter ($\psi_{\text{tower}} = 1 + \frac{1}{4}H^2 r^2$ vs $(1 + \frac{1}{4}H^2 r^2)^{-1/2}$), giving $G_{\mu\nu} \neq -\Lambda g_{\mu\nu}$ (non-isotropic pressure, $p \neq -\rho$).
4. **Time-dependent homogeneous $u(t)$ (FLRW):**
   - For $u = u(t)$, $ds^2 = -N(t)^2 dt^2 + \psi(t)^4 d\vec{x}^2$ has Hubble rate $H = \frac{2 \dot{u}}{1 - u}$ in cosmic time $d\tau = N dt$.
   - To act as a cosmological constant ($p = -\rho = -\frac{3 H_0^2}{8\pi}$, $H = H_0 = \text{const}$), $u(t)$ must satisfy $\dot{u} = \frac{H_0}{2}(1 - u)$, i.e., $1 - u(t) = (1 - u_0) e^{-H_0 t / 2}$ (growing shares $u \to 1$ in finite proper time $\tau_* = \frac{2}{H_0}\ln\frac{2}{1 + u_0}$ where $N \to 0$). A linear-in-step growth $u(t) = u_0 + \gamma t$ gives $w < -1$ (phantom), not $w = -1$, and a constant ratio of growing counts ($u = \text{const}$) gives $\rho = p = 0$.

## Results (computed via `analyze.py`, saved in `results.json`)
1. **Ill-posedness of steady-state background:**
   - On periodic $\text{BCC}_3$ ($2^3=8$ sites): $\mathbf{1} \in \ker(L)$ ($\operatorname{rank} L = 7 < 8 = \operatorname{rank}[L \mid \mathbf{1}]$), so $L u = \rho_0 \mathbf{1}$ has no solution.
   - Infinite-lattice continuum ball integrals diverge quadratically in $R$: $S_{d=3}(R) = 2\pi C R^2$, $S_{d=7}(R) = \frac{8}{15}\pi^3 C R^2$. Thus unregularized uniform steady sources across all copies/kinds have **no finite steady state**.
2. **Regularized even background $u_{\text{bg}} = \text{const}$:**
   - $G^\mu_\nu = 0$ identically (flat Minkowski rescaling): **neither** a uniform density **nor** a uniform tension ($p = -\rho$).
   - Adding $u_{\text{bg}} \neq 0$ to a point mass $M/(2r)$ preserves $G^0_0 = 0$ but generates nonzero traceless anisotropic shear $G^r_r = -2 G^\theta_\theta \propto u_{\text{bg}} M / r^3$.
3. **Static quadratic $u(r) = \pm \frac{1}{4} H^2 r^2$ vs static de Sitter:**
   - Static isotropic de Sitter ($G^\mu_\nu = -3H^2 \delta^\mu_\nu$) has $N = (1 - \frac{1}{4}H^2 r^2)/(1 + \frac{1}{4}H^2 r^2)$ and $\psi^2 = (1 + \frac{1}{4}H^2 r^2)^{-1}$.
   - Under the tower's $\psi = 1 + u$: $u = -\frac{1}{4} H^2 r^2$ (uniform positive source $\Delta u = -\frac{3}{2}H^2$) gives $\rho = \frac{3H^2}{4\pi} + O(H^4 r^2)$, $p_\theta = 0$, $p_r = -\frac{3 H^4 r^2}{16\pi} + O(H^5)$ — i.e., **dust ($\rho > 0, p \approx 0$)** at leading order, NOT $p = -\rho$. ($u = +\frac{1}{4}H^2 r^2$ gives $\rho < 0$ and $p_\theta = 0$.)
4. **Homogeneous time-dependent $u(t)$ (FLRW):**
   - $G^0_0 = -3 H_{\text{cos}}^2$ with $H_{\text{cos}} = \frac{2\dot{u}}{1 - u}$.
   - Cosmological constant ($w = p/\rho = -1 \iff \dot{H}_{\text{cos}} = 0$) holds **if and only if** $u(t) = 1 - (1 - u_0) e^{-H_0 t / 2}$ (exponentially driving $\alpha \to 0$ and reaching $N = 0$ at finite cosmic proper time $\tau_* = \frac{2}{H_0}\ln\frac{2}{1 + u_0}$).
   - Linear share drift $u(t) = u_0 + \gamma t$ gives $w = -\frac{2(2 - u)}{3(1 - u)} \to -\frac{4}{3}$ as $u \to 0$ (phantom, not $-1$).

## Slips and limits
- **Status:** Exploration: leads, not results.
- First draft of `analyze.py` had a coefficient slip in the hand-typed $d=7$ sphere-area check ($\pi^3/(15/4)$ instead of $\frac{8}{15}\pi^3$) and used 3D Cartesian `simplify` on a 64-site matrix; fixed to spherical coordinates and exact $\frac{8}{15}\pi^3 C R^2$.
- All four physics predictions held.
