# Lab notes — B6 `WhatStopsWhere`

**Spine section:** `Weight equals inertia`  
**Frame:** neutral  
**Put-ins (count: 3):** (1) 1D walk Hamiltonian $H = \frac{1}{2}\{N(y), W\}$ with `cos w = cos m cos q` (`CRY-1205`); (2) harmonic profile $u = M/(2\rho)$ with $N = (1-u)/(1+u)$, $\psi = 1+u$ (`CRY-640`, `CRY-775`); (3) innermost non-full place radius $\rho_1 = (M/2)B/(B-2)$ (`N_1 = 1/(B-1)`), and reflective boundary condition at $\rho_1$ for light echo test.

## Searched first
- `.venv/bin/python scripts/registry.py find "turn-back" "echo"`: returned `CRY-1241` (Batch 17 `A8`, `TheFallOnTheWalk`), `CRY-1254` (Batch 17 `B11`, `TheTurnBackOfAFallingBody`: 1D & 3D-axis Bloch reflection at $N_0/N = (\pi - m)/m$), `BOT-152`, `BOT-186`.
- `.venv/bin/python scripts/seen.py "Brillouin reflection" "echo delay"`: 0 hits.
- `SPINE-INDEX.md` block `Weight equals inertia`: `CRY-160`, `CRY-174`, `CRY-737`, `CRY-745`, `CRY-769`, `CRY-771`, `CRY-1205`.
- Checked `ls sims/batch18/WhatStopsWhere` and `notes/batch18/WhatStopsWhere.md` free.

## What is tested and why
Batch 17 B11 (`CRY-1254`) showed that a falling massive wave packet Bloch-reflects at $N_0/N = (\pi - m)/m$, whereas massless light ($m = 0$) has no band-edge turn-back. Tonight we compute:
- **(a)** Exact turn-back radius $u_{\text{turn}}$, $\rho_{\text{turn}}$, and proper distance $s_{\text{turn}}(M, m)$ from the limit $\rho = M/2$ in lattice links $\ell = \sqrt{3}a/2$, finding the threshold $m^*(M/a)$ above which the turn-back lies more than one place outside the limit.
- **(b)** Full round-trip evolution of a 1D massive packet ($m = 0.6, 1.0$) returning to its release radius $y_0$, testing whether it is an elastic bounce (and what that means for dark-object growth).
- **(c)** Exact light ($m = 0$) infall time $t_{\text{in}}(\rho_0 \to \rho_1)$ and phase, plus 1D massless wave-packet ($m = 0$) propagation toward $\rho_1$ comparing (i) smooth $N \to 0$ (no reflection wall: stalls logarithmically) against (ii) a reflective cap/wall at $\rho_1$ ($N_1 = 1/(B-1)$), measuring reflection, transmission, and echo delay $\Delta t_{\text{echo}}(M, B)$.
- **(d)** Echo delay in units of $M$ for $B = 30, 120$, and $B = \beta M/a$ up to astrophysical $M/a = 10^{38}$ (comparing with `echoes of exotic compact objects`, `known, from memory`).

## Predictions (written BEFORE running)
- **P1 (Turn-back proper distance):** At $N_0 = 1$, $u_{\text{turn}} = (\pi - 2m)/\pi$, $\rho_{\text{turn}} = \frac{M}{2}\frac{\pi}{\pi - 2m}$, and for small $m$ the proper distance from $M/2$ is $s_{\text{turn}} \approx \frac{4 M m}{\pi}$, exceeding one BCC link $\ell = \frac{\sqrt{3}}{2}a$ whenever $m > m^* \approx \frac{\pi \sqrt{3}}{8 (M/a)} \approx \frac{0.6802}{M/a}$. For astrophysical $M/a \sim 10^{38}$, $m_e \approx 4.2\times 10^{-23} \gg m^* \sim 10^{-38}$ (vastly outside 1 place).
- **P2 (Elastic bounce):** Under the unitary steady Hamiltonian $H = \frac{1}{2}\{N, W\}$, a falling massive packet bounces **elastically** back to $y_{\text{peak}} \approx y_0$ with period $T_{\text{bounce}} \approx 2 T_{\text{infall}}$ and norm $1.0000$. Thus nothing massive is swallowed by the dark object; growth requires either light/field-walker capture or an irreversible marking channel.
- **P3 (Light & echo delay):** Without a reflective wall at $\rho_1$, a smooth $m = 0$ wave packet simply slows as $dy/dt = -N(y)$ and stalls asymptotically near $\rho = M/2$ (zero reflection!). With a cap/reflective boundary at $\rho_1$ ($N_1 = 1/(B-1)$), light reflects cleanly with round-trip echo delay $\Delta t_{\text{echo}} = 2 \int_{\rho_1}^{\rho_{\text{ref}}} (\psi^2/N)\,d\rho \approx 8 M \ln B + O(M)$ (`~ 27 M` at $B=30$, `~ 38 M` at $B=120$, `~ 712 M` at $M/a = 10^{38}$ with $B = (8/\sqrt{3})M/a$).
