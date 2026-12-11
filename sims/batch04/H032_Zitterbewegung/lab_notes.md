# H032_Zitterbewegung: Exact Zitterbewegung Amplitude of the Tower's 3+1D Dirac Walk vs `arXiv:1305.0461`

Files (all in `<local-path>`): `derive_sympy.py`, `verify_packets.py`, `results.json`.
Units: cube side $a_{\text{cube}} = 1$, tick $\Delta t = 1$, speed $c = 1/2$ cube/tick $= 1$ site/tick ($1$ site $= 1/2$ cube side), momentum $k = (k_x, k_y, k_z)$ in radians per cube side, site momentum $\kappa = k / 2$ in radians per site.

## Searched first

- `.venv/bin/python scripts/registry.py find Zitterbewegung amplitude`: 97 records (half-hits on `amplitude`), including `CRY-409`, `MAT-134`, `COS-025`, etc.
- `.venv/bin/python scripts/registry.py find trembling motion Dirac walk`: 119 records (3/4 hits `CRY-075`, `CRY-089`, `CRY-174`, `CRY-417`; 2/4 hits `QUA-001`, `QUA-005`, `BOD-032`, `BOD-040`..`BOD-046`).
- `.venv/bin/python scripts/seen.py Zitterbewegung amplitude`: 16 lines (`CRY-636`, `CRY-643`, `notes/HOLLOW-DIAMONDS.md`, `notes/diamonds-sweep-2026-12-02.md`, `notes/hollow-diamonds-2026-12-01.md`, `notes/map-audit-2026-12-01-night.md`, `sims/run1662/lab_notes.md`).
- `.venv/bin/python scripts/seen.py trembling motion Dirac walk`: 14 lines (`CRY-676`, `CRY-417`, `CRY-418`, `sims/run1075/lab_notes.md`, `sims/run949/lab_notes.md`, `paper/`).
- `ls -la sims/batch4/ notes/batch4/`: confirmed `sims/batch4/H032_Zitterbewegung` and `notes/batch4/H032_Zitterbewegung.md` are free.
- Read in full / inspected:
  - `notes/batch4/QUEUE.md` (item C2)
  - `notes/diamonds-sweep-2026-12-02.md` (H-032) and `registry/diamonds.json` (`H-032`)
  - `CRY-617`, `CRY-623`, `CRY-636`, `CRY-643`, `CRY-726`, `CRY-734` in `registry/results/crystal.jsonl`
  - `notes/literature-check-2026-12-01.md`, `notes/hollow-diamonds-2026-12-01.md`, `notes/papers/walk-papers-read-2026-12-01.md` (Section 5: Bisio-D'Ariano-Tosini `arXiv:1305.0461`; Sections 1-3: `1306.1934`, `1601.04842`, `1703.05890`)
  - `sims/run1662/` (`lab_notes.md`, `lib62.py`, `t3.py`, `t3b.py`, `t3c.py`), `sims/run1657/` (`lab_notes.md`, `lib.py`, `lib2.py`), `sims/run1658/` (`lab_notes.md`, `lib58.py`)
  - `Physics/SpaceTime/CombinedTick.lean`, `Physics/Matter/RightHandIsBackward.lean`, `Physics/Matter/RealMeeting.lean`, `Physics/SpaceTime/DiracOnThePair.lean`

## What is tested and why

Diamond H-032 is currently `part`: `CRY-636` (run 1662) matched the frequency $2\omega(0) = 2m$ per tick and the bound $2/m + 2/m^2$, while finding numerically an oscillation amplitude $1/(2\sin m)$ sites at $k = 0$ against the published `arXiv:1305.0461` value $z(0) = \cos m/(2\sin m)$ (with $n = \cos m$, $m_{\text{pub}} = \sin m$) and noting an unexplained factor of 2 between the main text and Appendix A of `1305.0461`.

We test from scratch:
1. **Exact symbolic derivation (`sympy`)** of the Heisenberg position operator $X_a(t) = U^{-t} X_a U^t$ and its oscillating Zitterbewegung term $Z_a(t)$ for:
   - **(i) Tower's combined 3+1D Dirac walk** (`CRY-617`, `CRY-623`, `CRY-726`):
     - Complex step $U_m(k) = M_m U_0(k)$ with $M_m = e^{-i m X_1} = \cos m \, I - i \sin m \, X_1$, $U_0(k) = \operatorname{diag}(V_L(k), V_R(k))$, $V_L = \operatorname{Rev} \operatorname{diag}(A(k), A(-k)^T) S_8$, $A = F_z F_y F_x$, $F_a = \cos(k_a/2) - \sin(k_a/2) L_a$ (link length $1/2$ cube $= 1$ site).
     - Real step $W_R(k) = (\cos m - \sin m \, K) U_0(k)$ with $K = X_1 Z$ (`CRY-726`, `RealMeeting.lean`).
     - Step-order variants along a cube axis ($k = (k_x, 0, 0)$, $\kappa = k_x/2$): coin-after-shift $C S = M_m U_0$, shift-after-coin $S C = U_0 M_m$, split-coin $C^{1/2} S C^{1/2} = M_{m/2} U_0 M_{m/2}$, and symmetric split-shift $S^{1/2} C S^{1/2} = U_0^{1/2} M_m U_0^{1/2}$.
     - Full 3D momentum $k = (k_x, k_y, k_z)$ behaviour on the 8D spin-1/2 octet $Q = \operatorname{diag}(q, q)$, $q = (1 - \operatorname{Rev})/2$ (comparing $k = 0$, on-axis, and off-axis $\omega_s$ vs $\theta$ bands) and on the complement $1 - Q$.
   - **(ii) Published 1D / 3D Dirac walk** (`arXiv:1305.0461` P5 and `arXiv:1601.04842` P2):
     - $U_{\text{P5}}(\kappa) = \begin{pmatrix} n e^{i\kappa} & -i m_{\text{pub}} \\ -i m_{\text{pub}} & n e^{-i\kappa} \end{pmatrix}$ with $n = \sqrt{1 - m_{\text{pub}}^2} = \cos m$, $m_{\text{pub}} = \sin m$, $c = 1$ site/tick.
     - Its factorisation as symmetric split-step $S^{1/2} C S^{1/2}$, vs $C S$, $S C$, $C^{1/2} S C^{1/2}$, and the 3D published walk along an axis.
     - Resolution of the factor of 2 between `1305.0461` main text $z_{\text{main}}(k) = m_{\text{pub}} \cos\omega/\sin^2\omega$ and Appendix A $z_{\text{app}}(k) = m_{\text{pub}} \cos\omega/(2\sin^2\omega)$.
     - Explicit comparison of $1/(2\sin m)$, $\cos m/(2\sin m)$, and continuum $1/(2m)$ as functions of $m$, $k$, and lattice spacing.
2. **Wavepacket numerical propagation (`numpy`)** over $t$ ticks for localized Gaussian packets at $k_0 = 0$ and at $k_x = \pi$ ($\kappa_0 = \pi/2$), plus 3D packets, verifying $\langle x(t) \rangle$, oscillation frequency, amplitude, and phase for both the tower walk and `1305.0461` and its $C S$ / $S C$ variants.

## Predictions (written BEFORE running any code)

- **P1 (General Heisenberg decomposition):** For any $k$-space unitary $U(k) = \sum_\mu e^{-i\omega_\mu(k)} P_\mu(k)$, $X_a(t) = X_a^{\text{intra}}(0) + t V_a + Z_a(t)$ with $Z_a(t) = \sum_{\mu \ne \lambda} e^{i(\omega_\mu - \omega_\lambda)t} P_\mu (i\partial_a P_\lambda) P_\lambda$. For a 2-band unitary $e^{-i\omega(k)\hat{h}(k)\cdot\vec{\sigma}}$, the maximum oscillation amplitude of $\langle x_a(t) \rangle$ at fixed $k$ (coefficient of $\cos(2\omega t + \phi)$ for an equal-weight superposition $|c_+| = |c_-| = 1/\sqrt{2}$) is $|\langle + | Z_a(0) | - \rangle| = \frac{1}{2} \|\partial_a \hat{h}(k)\|$.
- **P2 (Tower walk along an axis, $M_m U_0$):** On the 8D spin-1/2 octet $Q$, along $k = (k_x, 0, 0)$ with $\kappa = k_x/2$, $U_m(\kappa)$ acts on four $2\times 2$ blocks as $e^{-i m \sigma_1} e^{-i \kappa \sigma_3}$ ($C S$ order), with $\cos\omega(\kappa) = \cos m \cos\kappa$ and exact Zitterbewegung amplitude
  $$z_{\text{tower}}(\kappa) = \frac{\sin m}{2 \sin^2\omega(\kappa)} \text{ sites} = \frac{\sin m}{4 \sin^2\omega(\kappa)} \text{ cubes}.$$
  At $k = 0$: $z_{\text{tower}}(0) = \frac{1}{2\sin m}$ sites $= \frac{1}{4\sin m}$ cubes.
  At $k_x = \pi$ ($\kappa = \pi/2$): $z_{\text{tower}}(\pi/2) = \frac{\sin m}{2}$ sites (nonzero!).
- **P3 (Real walk $W_R$ and step-order variants):**
  - $W_R = (\cos m - \sin m K) U_0$, $S C = U_0 M_m$, and $C^{1/2} S C^{1/2} = M_{m/2} U_0 M_{m/2}$ all have the exact same amplitude $z(\kappa) = \frac{\sin m}{2\sin^2\omega(\kappa)}$ sites ($\frac{1}{2\sin m}$ at $k = 0$, $\frac{\sin m}{2}$ at $\kappa = \pi/2$).
  - Only the symmetric split-shift $S^{1/2} C S^{1/2} = U_0^{1/2} M_m U_0^{1/2}$ (conjugate to $C S$ by the $k$-dependent half-step $e^{\pm i (\kappa/2) \tilde{\sigma}_3}$, shifting the position operator by $\pm \frac{1}{2}\tilde{\sigma}_3$) removes the $\sigma_3$ off-diagonal piece of $Z(0)$ and gives $z_{\text{split}}(\kappa) = \frac{\sin m \cos\omega(\kappa)}{2\sin^2\omega(\kappa)}$ sites ($\frac{\cos m}{2\sin m}$ at $k = 0$, $0$ at $\kappa = \pi/2$).
- **P4 (Published 1D walk `1305.0461` and the factor of 2):**
  $U_{\text{P5}}(\kappa)$ is a symmetric split-step walk $S^{1/2} C S^{1/2}$ (with $S f(x) = f(x+1)$, $n = \cos m$, $m_{\text{pub}} = \sin m$). Its exact Zitterbewegung operator is $Z_X(\kappa, t) = e^{2 i H(\kappa) t} z_{\text{app}}(\kappa) \sigma_2$ with $z_{\text{app}}(\kappa) = \frac{m_{\text{pub}} \cos\omega(\kappa)}{2\sin^2\omega(\kappa)} = \frac{\sin m \cos\omega(\kappa)}{2\sin^2\omega(\kappa)}$ cells (Appendix A), giving max oscillation amplitude $\frac{\cos m}{2\sin m}$ cells at $\kappa = 0$ and $0$ at $\kappa = \pi/2$. The main text's $z_{\text{main}}(\kappa) = \frac{m_{\text{pub}} \cos\omega(\kappa)}{\sin^2\omega(\kappa)}$ differs by a factor of $2$ because the main-text shift formula drops the factor of $2$ from $2\operatorname{Re}\langle \psi_+ | Z_X | \psi_- \rangle = -2\operatorname{Im}(c_+^* c_-) z_{\text{app}}$ (absorbing $2$ into $z_{\text{main}}$); both yield the exact same mean-position oscillation amplitude $\frac{\cos m}{2\sin m}$ (since $\max |c_+^* c_-| = 1/2$, while $\max 2|c_+^* c_-| = 1$), whereas the main text's verbal bound "$1/m_{\text{pub}}$" corresponds to the peak-to-peak excursion $2 z_{\text{app}}(0) = \frac{\cos m}{\sin m} < \frac{1}{m_{\text{pub}}}$. Along a coordinate axis, the 3D published walk (`1601.04842`) reduces to two copies of $U_{\text{P5}}$ and also has amplitude $\frac{\cos m}{2\sin m}$ in its $c = 1$ step units.
- **P5 (Full 3D tower walk and complement $1 - Q$):**
  At $k = 0$, for a state in the 8D spin-1/2 octet $Q$ polarized along spin axis $a$, the 3D Zitterbewegung amplitude along axis $a$ is $\frac{1}{2\sin m}$ sites ($\frac{1}{4\sin m}$ cubes), with $0$ transverse oscillation. At general 3D $k \ne 0$ off-axis, the two doublets $\omega_s$ and $\theta$ split at $O(k^3)$ and have distinct $z(k)$. On the complement $1 - Q$ (flat + triplet bands), $\partial_{k_a} U_0(0)$ couples the flat state ($\pm m$) to the triplet state ($\pi \mp m$), producing frequencies $\pi$ and $\pi \pm 2m$ rather than $2m$.
- **P6 (Wavepacket propagation verification):**
  Gaussian wavepackets ($\sigma = 32, 64$ sites) propagated in position/$k$ space at $m = 0.2, 0.5$ will match:
  - Tower $M_m U_0$ at $k_0 = 0$: frequency $2m$, amplitude $\to \frac{1}{2\sin m}$ sites ($2.5167$ at $m=0.2$, $1.0429$ at $m=0.5$); at $k_x = \pi$ ($\kappa_0 = \pi/2$): frequency $\pi$, amplitude $\to \frac{\sin m}{2}$ sites ($0.09933$ at $m=0.2$, $0.23971$ at $m=0.5$).
  - `1305.0461` $U_{\text{P5}}$ at $\kappa_0 = 0$: frequency $2m$, amplitude $\to \frac{\cos m}{2\sin m}$ sites ($2.4666$ at $m=0.2$, $0.9152$ at $m=0.5$); at $\kappa_0 = \pi/2$: oscillation vanishes to $O(1/\sigma^2)$.
  - Ratio $z_{\text{tower}}(0) / z_{\text{P5}}(0) = 1/\cos m = 1 + m^2/2 + O(m^4)$ ($2.03\%$ excess at $m=0.2$, $13.94\%$ at $m=0.5$), and small-$m$ expansions $\frac{1}{2\sin m} = \frac{1}{2m} + \frac{m}{12} + O(m^3)$ vs $\frac{\cos m}{2\sin m} = \frac{1}{2m} - \frac{m}{6} + O(m^3)$.

## Results

### 1. Exact `sympy` derivation (`derive_sympy.py`, `sympy_results.json`)

1. **General Heisenberg position decomposition (exact):**
   For any momentum-space unitary $U(k) = \sum_\mu e^{-i\omega_\mu(k)} P_\mu(k)$, $X_a(t) = U(k)^{-t}(i\partial_{k_a})U(k)^t$ decomposes identically as
   $$X_a(t) = \sum_\mu P_\mu X_a(0) P_\mu + t \sum_\mu (\partial_a \omega_\mu) P_\mu + Z_a(t), \qquad Z_a(t) = \sum_{\mu \ne \lambda} e^{i(\omega_\mu - \omega_\lambda)t} P_\mu (i\partial_a P_\lambda) P_\lambda.$$
   For any 2-band unitary $U(k) = \cos\omega(k)\,I - i\sin\omega(k)\,(\hat{h}(k)\cdot\vec{\sigma}) = \cos\omega\,I - i\vec{v}(k)\cdot\vec{\sigma}$ (with $|\vec{v}| = \sin\omega$), `sympy` verified identically:
   $$Z_a(k, 0) = \frac{1}{2}(\hat{h}\times \partial_a \hat{h})\cdot\vec{\sigma} = \frac{1}{2\sin^2\omega}(\vec{v}\times \partial_a \vec{v})\cdot\vec{\sigma}, \qquad \left|\langle + | Z_a(k, 0) | - \rangle\right| = \frac{1}{2}\|\partial_a \hat{h}(k)\| = \frac{\|\vec{v}\times \partial_a \vec{v}\|}{2\sin^2\omega}.$$

2. **Published 1D Dirac walk `arXiv:1305.0461` and step-order classification (site units $c = 1$):**
   - $U_{\text{P5}}(\kappa) = \begin{pmatrix} n e^{i\kappa} & -i m_{\text{pub}} \\ -i m_{\text{pub}} & n e^{-i\kappa} \end{pmatrix}$ with $n = \cos m$, $m_{\text{pub}} = \sin m$, $\cos\omega(\kappa) = \cos m \cos\kappa$, factors **identically** as the symmetric split-shift step
     $$U_{\text{P5}}(\kappa) = e^{+i(\kappa/2)\sigma_3} e^{-i m \sigma_1} e^{+i(\kappa/2)\sigma_3} = S_{\text{P5}}^{1/2} C S_{\text{P5}}^{1/2}.$$
   - `sympy` verified $Z_{\text{P5}}(\kappa, t) = e^{2 i H(\kappa) t} z_{\text{app}}(\kappa) \sigma_2$, with exact Appendix-A function
     $$z_{\text{app}}(\kappa) = \frac{m_{\text{pub}} \cos\omega(\kappa)}{2\sin^2\omega(\kappa)} = \frac{\sin m \cos m \cos\kappa}{2(1 - \cos^2 m \cos^2\kappa)}, \qquad z_{\text{app}}(0) = \frac{\cos m}{2\sin m}, \qquad z_{\text{app}}(\pi/2) = 0.$$
   - **Resolution of the factor of 2 in `1305.0461`:** Appendix A defines $Z_X(\kappa) = z_{\text{app}}(\kappa)\sigma_2$, matching Eq. (10) and $Z_X = -\frac{1}{4}H^{-2} A$. For $|\psi\rangle = c_+|\psi_+\rangle + c_-|\psi_-\rangle$ at $\kappa_0 = 0$, $\langle + | Z_X(0) | - \rangle = i\, z_{\text{app}}(0)$, so $2\operatorname{Re}\langle \psi_+ | Z_X(t) | \psi_- \rangle = -2\operatorname{Im}(c_+^* c_- e^{2imt}) z_{\text{app}}(0)$, whose maximum oscillation amplitude over $|c_+|^2 + |c_-|^2 = 1$ is $2|c_+ c_-|_{\max} z_{\text{app}}(0) = z_{\text{app}}(0) = \frac{\cos m}{2\sin m}$ (peak-to-peak excursion $2 z_{\text{app}}(0) = \frac{\cos m}{\sin m} < \frac{1}{m_{\text{pub}}}$, the main text's verbal bound "$1/m$"). The main text omits the factor $2$ in its shift formula $\operatorname{Im}(c_+^* c_-) z_{\text{main}}(k)$ and absorbs that $2$ into $z_{\text{main}}(k) = 2 z_{\text{app}}(k) = \frac{m_{\text{pub}}\cos\omega}{\sin^2\omega}$, giving the identical mean-position oscillation amplitude $\frac{1}{2} z_{\text{main}}(0) = \frac{\cos m}{2\sin m}$.
   - **Other 1D step orders:**
     - $C S = e^{-im\sigma_1} e^{-i\kappa\sigma_3}$ and $S C = e^{-i\kappa\sigma_3} e^{-im\sigma_1}$ satisfy $U_{CS}(\kappa) = G(\kappa) U_{\text{sym}}(\kappa) G(\kappa)^{-1}$ with $G(\kappa) = e^{+i(\kappa/2)\sigma_3}$, shifting $X \mapsto G^{-1} X G = X - \frac{1}{2}\sigma_3$. That adds $\mp\frac{1}{2}\sigma_3$ perpendicular to $-\frac{\cos m}{2\sin m}\sigma_2$, yielding
       $$Z_{CS}(0) = -\frac{1}{2}\sigma_3 - \frac{\cos m}{2\sin m}\sigma_2, \qquad |Z_{CS}(\kappa)| = |Z_{SC}(\kappa)| = \frac{\sin m}{2\sin^2\omega(\kappa)} \xrightarrow{\kappa=0} \frac{1}{2\sin m}, \quad \xrightarrow{\kappa=\pi/2} \frac{\sin m}{2}.$$
     - $C^{1/2} S C^{1/2} = e^{-i(m/2)\sigma_1} e^{-i\kappa\sigma_3} e^{-i(m/2)\sigma_1} = C^{-1/2}(CS)C^{1/2}$ differs from $CS$ by a $\kappa$-independent conjugation, so its amplitude is also $\frac{\sin m}{2\sin^2\omega(\kappa)}$ ($\frac{1}{2\sin m}$ at $\kappa=0$, $\frac{\sin m}{2}$ at $\kappa=\pi/2$).

3. **Tower's 16x16 combined 3+1D Dirac walk (`CRY-617`, `CRY-623`, `CRY-726`):**
   - Verified symbolically for all 3D $(c_x, s_x, c_y, s_y, c_z, s_z)$ with $c_a^2 + s_a^2 = 1$: $X_1 U_0 X_1 = U_0^T$ and $K U_0 = U_0^T K$.
   - $X_1$ preserves the 8D spin-1/2 octet $Q = \operatorname{diag}(q, q)$, $q = (1 - \operatorname{Rev})/2$, for all $k$. $U_0(k)$ preserves $Q$ identically along every cube axis ($s_y = s_z = 0$ etc.), and $B_{Q^\perp}^T U_0(k) B_Q = \operatorname{diag}((B_L - A_L)/2, (B_R - A_R)/2)$ is $O(k^2)$ (all three first derivatives $\partial_{k_a} U_0(0)$ preserve $Q$). Off-axis, $q V_L(k) q = \frac{1}{2}(A(k) + B(k))$, which ceases to be unitary alone because of the $O(k^2)$ coupling to $1 - Q$.
   - Along the $x$-axis $k = (k_x, 0, 0)$ ($\kappa = k_x/2$, 1 site $= 1/2$ cube): on $Q$, $(X_1|_Q,\ -X_1|_Q \Gamma_x|_Q,\ i\Gamma_x|_Q) = (\tilde{\sigma}_1, \tilde{\sigma}_2, \tilde{\sigma}_3)$ obeys the exact SU(2) Pauli algebra, and
     $$U_m(k_x, 0, 0)\big|_Q = e^{-im \tilde{\sigma}_1} e^{-i(k_x/2)\tilde{\sigma}_3} \quad (CS), \qquad W_R(k_x, 0, 0)\big|_Q = e^{+im \tau_1} e^{-i(k_x/2)\tau_3} \quad (\tau_1 = i K|_Q).$$
   - Hence `sympy` verified identically on the 8D octet $Q$ that for $M_m U_0$ (`CRY-617`/`CRY-623`), $W_R = (\cos m - \sin m K) U_0$ (`CRY-726`), $U_0 M_m$ ($SC$), and $M_{m/2} U_0 M_{m/2}$ ($C^{1/2} S C^{1/2}$):
     $$z_{\text{tower}}(\kappa) = \frac{\sin m}{2\sin^2\omega(\kappa)} \text{ sites} = \frac{\sin m}{4\sin^2\omega(\kappa)} \text{ cubes}, \qquad z_{\text{tower}}(0) = \frac{1}{2\sin m} \text{ sites} = \frac{1}{4\sin m} \text{ cubes}, \qquad z_{\text{tower}}(\pi/2) = \frac{\sin m}{2} \text{ sites}.$$
     Only the symmetric axis split-shift $U_0(k/2) M_m U_0(k/2)$ gives $\frac{\sin m \cos\omega(\kappa)}{2\sin^2\omega(\kappa)}$ sites ($\frac{\cos m}{2\sin m}$ at $k=0$, $0$ at $\kappa=\pi/2$).
   - On the 8D complement $1 - Q$ at $k = 0$: $U_0(0)|_{1-Q}$ has eigenvalues $+1$ (2 flat states) and $-1$ (6 triplet states). $\partial_{k_x} U_0(0)$ vanishes inside the flat subspace ($P_{\text{flat}} \partial_{k_x} U_0(0) P_{\text{flat}} = 0$), is **nonzero** inside the triplet subspace ($P_{\text{trip}} \partial_{k_x} U_0(0) P_{\text{trip}} \ne 0$, giving dispersive triplet modes and intra-triplet Zitterbewegung at frequency $2(\pi - m)$ with singular value $\frac{1}{2\sin m}$ sites), and couples flat $\leftrightarrow$ triplet with frequency $\pi$ and singular value $\frac{1}{2}$ sites ($\operatorname{Tr}(Z_{\text{ft}} Z_{\text{ft}}^\dagger) = 1/4$).

### 2. Wavepacket numerical cross-check (`verify_packets.py`, `packet_results.json`)

- **Real-space vs $k$-space stepper consistency:** `1.57e-15` (tower 1D real-space stepper vs $U_m(k_x, 0, 0)$) and `8.08e-16` (`1305.0461` real-space stepper vs $U_{\text{P5}}(\kappa)$).
- **Test A ($k_0 = 0$, 1D real-space propagation, $\sigma = 64$ sites/cells):**
  - $m = 0.2$: Tower `CS` gives $\omega_{\text{fit}}/(2m) = 1.00038$, $A = 2.510618$ sites (exact $1/(2\sin 0.2) = 2.516745$, $-0.24\%$), $x(1) = 1.00000$; `1305.0461` gives $A = 2.460481$ cells (exact $\cos 0.2/(2\sin 0.2) = 2.466577$, $-0.25\%$), $x(1) = -0.96053$.
  - $m = 0.5$: Tower `CS` gives $\omega_{\text{fit}}/(2m) = 1.00038$, $A = 1.042469$ sites (exact $1.042915$, $-0.043\%$), $x(1) = 1.00000$; `1305.0461` gives $A = 0.914854$ cells (exact $0.915244$, $-0.043\%$), $x(1) = -0.77015$.
- **Test B ($\kappa_0 = \pi/2$, $k_x = \pi$, $\sigma = 64$):**
  - `1305.0461` $(-1)^t$ oscillation vanishes: $4.21\times 10^{-5}$ ($m=0.2$) and $2.00\times 10^{-4}$ ($m=0.5$).
  - Tower `CS` exhibits nonzero $(-1)^t$ Zitterbewegung: for optimal spinor `pol_opt` ($\cos m\,\tilde{\sigma}_2 + \sin m\,\tilde{\sigma}_3 = +1$), $0.093343$ sites ($m=0.2$, exact $\sin(0.2)/2 = 0.099335$) and $0.227963$ sites ($m=0.5$, exact $0.239713$; slight reduction at $\sigma=64, T=40$ is $O(T/(2\sigma))$ dispersion dephasing around $\kappa = \pi/2$); for `pol_L`, $0.018586$ ($m=0.2$, exact $\sin^2(0.2)/2 = 0.019735$) and $0.109492$ ($m=0.5$, exact $0.114924$); for `pol_X1` (phase $\pi/2$), $1.16\times 10^{-15}$ (zero at integer $t$).
- **Test C (Step-order variants at $m=0.5, \sigma=64$):**
  `CS` $1.042469$, `SC` $1.042592$, `CSC` $1.042470$, `WR` $1.042469$ (all $\to 1.042915 = 1/(2\sin 0.5)$); `SCS_axis` $0.914854$ ($\to 0.915244 = \cos 0.5/(2\sin 0.5)$).
- **Test D (`1305.0461` Eq. (15) general $(c_+, c_-)$ check at $m=0.5, \sigma=64$):**
  - $c_+ = 1/\sqrt{2}, c_- = 1/\sqrt{2}$: $A = 0.914854$ (pred $0.915244$), shift $-0.00053$ (pred $0$).
  - $c_+ = 1/\sqrt{2}, c_- = i/\sqrt{2}$ (`1305.0461` Fig. 2): $A = 0.915056$ (pred $0.915244$), shift $0.915429$ (pred $0.915244$).
  - $c_+ = \sqrt{0.8}, c_- = \sqrt{0.2}\,e^{i\pi/3}$: $A = 0.732048$ (pred $0.732195$), shift $0.634015$ (pred $0.634100$).
- **Test E & F (3D wavepacket & off-axis $k$):**
  - 3D Gaussian at $k_0 = (0,0,0)$, $\sigma = 16$ cubes ($= 32$ sites): $m = 0.2$ gives $A_x = 2.45640$ sites (exact $2.51674$), $A_y = 2.53\times 10^{-5}$, $A_z = 1.10\times 10^{-16}$; $m = 0.5$ gives $A_x = 1.03494$ sites (exact $1.04291$), $A_y = 1.51\times 10^{-6}$, $A_z = 1.38\times 10^{-17}$.
  - At off-axis $k = (0.5, 0.4, 0.3)$, $m = 0.3$: the two Dirac doublets split ($0.45266$ vs $0.457862$), with distinct $\pm\omega$ interband singular values (`0.512883` vs `0.526906` sites), plus cross-doublet beats (`0.00520` and `0.91052`) and $O(k^2)$ leakage into $1 - Q$.

## Predictions scored and slips

- **P1–P4, P6:** Confirmed cleanly.
- **P5 (complement $1 - Q$ and off-axis 3D):** **Partially wrong.** On $1 - Q$ at $k = 0$, $P_{\text{trip}} \partial_{k_x} U_0(0) P_{\text{trip}}$ is **not** zero (because the triplet bands are dispersive at $k = 0$), so $1 - Q$ has BOTH a flat$\leftrightarrow$triplet Zitterbewegung at frequency $\pi$ (singular value $1/2$ site) AND an intra-triplet Zitterbewegung at frequency $2(\pi - m)$ (singular value $\frac{1}{2\sin m}$ sites). Furthermore, off-axis in 3D, $Q$ is not invariant under $U_0(k)$ because $(B - A)/2$ couples $Q$ to $1 - Q$ at $O(k^2)$.
- **Slips during script authoring:**
  1. Initial `verify_packets.py` Test B used `pol_X1` ($X_1 = +1$) at $\kappa_0 = \pi/2$, which gives $\phi = \pi/2$ in $\cos(\pi t + \phi)$ and therefore vanishes at all integer $t$; replaced by `pol_opt` (eigenstate $+1$ of $\cos m\,\tilde{\sigma}_2 + \sin m\,\tilde{\sigma}_3$) while keeping `pol_L` and `pol_X1` as checks.
  2. Initial `derive_sympy.py` had a sign typo `diag(-Lx, Lx)` in the manual `1-Q` derivative (fixed by differentiating `U0_poly` directly) and needed `expand_trig` / `subs(kx, 2*k)` to match half-angle trig expressions.

## Limits

- The 3D published walk `arXiv:1601.04842` is checked along a coordinate axis by analytical reduction to `1305.0461`, not propagated in full 3D.
- The continuum-limit comparison at off-axis 3D $k$ is evaluated numerically at representative points ($k = (0.5, 0.4, 0.3)$, $(0.6, 0.6, 0.6)$) rather than as a closed-form 3D polynomial in $(k_x, k_y, k_z)$.
- At $\kappa_0 = \pi/2$ with finite packet width $\sigma = 64$, $O(T/(2\sigma))$ dispersion dephasing over $T = 40$ leaves a $\sim 5\%$ finite-packet shortfall relative to the infinite-plane-wave limit $\sin(m)/2$.

