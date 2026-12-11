# Lab notes — B10 `ASmallDarkObjectInABody`

**Spine section:** `The limit u to 1`  
**Frame:** neutral  
**Put-ins (count: 3):** (1) BCC lattice step bound $s \ge 1.1435\,\ell_P$, $a = 2s \ge 2.287\,\ell_P$ (`CRY-582`); (2) central-excess profile $u(r) = m_{\text{bh}}/(2r) + u_{\text{body}}(r)$ and `CRY-1205`/`B6` turn-back; (3) Earth & physical constants (`known, from memory`) for the Earth scale estimate.

## Searched first
- `.venv/bin/python scripts/registry.py find "Lane-Emden" "Planck mass"`: returned `BOD-055`, `WAL-058` (old map: heaviest body ~1.20 Planck masses), `QUA-081`, `MAT-114`, `CRY-584`.
- `.venv/bin/python scripts/seen.py "primordial black hole" "central excess"`: 0 hits.
- `SPINE-INDEX.md` block `The limit u to 1`: `CRY-739`, `CRY-791`, `CRY-1232`, `CRY-1233`.
- Checked `ls sims/batch18/ASmallDarkObjectInABody` and `notes/batch18/ASmallDarkObjectInABody.md` free.

## What is tested and why
Testing Seed 3 (`notes/batch18/SEEDS.md`):
- **(a)** The smallest dark object the BCC lattice allows: $\rho_{\lim} = M/2$ (and areal radius $2M$) against 1 place ($\ell/4$ at $\psi = 2$), 1 axis step ($s = a/2$), 1 BCC link ($\ell = \sqrt{3}a/2$), and 1 cube side $a$, converted to Planck masses using `CRY-582`'s bound and compared with `B5(c)`'s $M_{12}$.
- **(b)** A small dark object $m_{\text{bh}}$ at the centre of a uniform body $(M, R)$: exact profile, shell radius $r_{\text{shell}}$, accretion rate and growth time $\tau_{\text{grow}}$ as a formula and for Earth (`known, from memory`), and the explicit effect of `B6`'s massive-matter reflection.
- **(c)** Self-gravity limit $u(0) = \frac{1}{2}\int dm/r$ for a uniform sphere ($n=0$) and Lane-Emden polytropes $n = 1.5, 3$.

Known relatives (`known, from memory`): primordial black holes captured by stars ("Hawking stars") and Lane-Emden polytropes; the tower adds the discrete lattice lower mass bound, the `B6` reflection blockade on coherent massive matter, and the finite-count shell radius $r_{\text{shell}}$.

## Predictions (written BEFORE running)
- **P1 (Smallest dark object):** Setting $\rho_{\lim} = M/2$ equal to 1 axis step ($s = a/2$) gives $M_{\min} = a \ge 2.287\,M_{\text{Pl}}$; setting $M/2$ equal to 1 coordinate place ($\ell/4 = \frac{\sqrt{3}}{8}a$) gives $M_{\min} = \frac{\sqrt{3}}{4} a \ge 0.990\,M_{\text{Pl}}$ (about 1 Planck mass, matching `B5(c)`'s $M_{12} = 1.077\,a$).
- **P2 (Growth at centre of Earth):** Under `B6`'s Brillouin reflection, coherent massive matter turns back outside $\rho_1$ whenever $m_{\text{bh}} \gtrsim 0.68\,a / m$ (so for any macroscopic $m_{\text{bh}}$ and electron/proton mass angles, **nothing massive is swallowed and the object does not grow at all**). Under hypothetical maximal geometric capture ($\sigma = 16\pi m_{\text{bh}}^2$ at $c$), $\tau_{\text{grow}} = \frac{c^3}{16\pi G^2 \rho_0 m_{\text{bh}}}$, which for $m_{\text{bh}} = 1\,\text{kg}$ is $\sim 10^{30}\,\text{s}$ ($\sim 10^{73}$ ticks) and for $m_{\text{bh}} \sim 10^{12}\,\text{kg}$ is $\sim 10^{18}\,\text{s}$ (order Hubble time).
- **P3 (Polytrope self-gravity):** Because central concentration $\rho_c / \bar\rho$ increases with polytropic index $n$ ($1.0$ for $n=0$, $5.99$ for $n=1.5$, $54.18$ for $n=3$), $u(0)/(M/R)$ grows strongly with $n$, lowering $(M/R)_{\text{crit}}$ from $4/3 = 1.333$ ($n=0$) down toward $\sim 0.77$ ($n=1.5$) and $\sim 0.37$ ($n=3$).
