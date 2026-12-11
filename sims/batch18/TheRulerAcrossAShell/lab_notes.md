# Lab notes — B2 `TheRulerAcrossAShell`

**Spine section:** `Schwarzschild's metric`  
**Frame:** neutral  
**Put-ins (count: 3):** (1) the BCC lattice of cube side $a$ ($2$ vertices per cube, $8$ undirected links per cube of coordinate length $\ell = \sqrt{3}a/2$ along $\frac12(\pm 1, \pm 1, \pm 1)$), (2) the ruler rule "a link holds $\psi^2 = (2\omega)^2$ places" (`CRY-634`, `CRY-662`), (3) the harmonic profile $u = M/(2\rho)$ (`CRY-775`).

## Searched first
- `.venv/bin/python scripts/registry.py find "links per cube" "ruler"`: returned `CRY-1233` (`run 1894`, which guessed $8$ links per cube and left open whether places per coordinate volume go as $\psi^2$, $\psi^4$, or $\psi^6$).
- `.venv/bin/python scripts/seen.py "proper area" "BCC shell"`: 0 hits.
- `SPINE-INDEX.md` block `Schwarzschild's metric`: `CRY-069`, `CRY-188`, `CRY-651`, `CRY-736`, `CRY-758`, `CRY-793`, `CRY-916`, `CRY-640`.
- Checked `ls sims/batch18/TheRulerAcrossAShell` and `notes/batch18/TheRulerAcrossAShell.md` free.

## What is tested and why
Run 1894 (`CRY-1233`) left two numerical choices open as guides: whether a BCC cube has $8$ (or $16$) undirected links, and whether places per coordinate volume scale as $\psi^2$ ($p=2$), $\psi^4$ ($p=4$), or $\psi^6$ ($p=6$). That exponent $p$ decides whether the implied cube side $a_{\text{eq}}$ for Hawking's $1/(8\pi M)$ (`1.316`, `2.632`, or `5.264` $\ell_P$) passes or fails `CRY-582`'s bound ($a \ge 2.287\,\ell_P$ if $a=2s$). Here we enumerate **exact** BCC vertices and undirected links in thin spherical shells $[\rho, \rho + \Delta\rho]$ and crossing spheres of radius $\rho \in \{20, 40, 80, 120, 200, 300, 400\}$ cube sides, weight each link by $\psi^2$ at its midpoint, and test:
1. Exact links per cube (undirected vs directed) and exact links crossing a unit coordinate sphere.
2. Whether the link-weighted place count reproduces the isotropic metric's proper volume $\psi^6\,d^3\rho$ or proper area $4\pi\rho^2\psi^4$, or instead sees only $\psi^2$ ($p=2$).
3. The resulting exact constant $c$ in $S = c A / a^2$ (with $B = (8/\sqrt{3})M/a$ from B1) and implied $a_{\text{eq}}$ against `CRY-582`.

## Predictions (written BEFORE running)
- **P1 (Lattice constants):** Exactly $2$ vertices and $8$ undirected links ($16$ directed half-links) per cube $a^3$. By Cauchy's surface formula on the 4 link directions $\frac12(\pm 1, \pm 1, \pm 1)$, the number of undirected links crossing a sphere of radius $\rho$ per unit coordinate area $4\pi\rho^2$ converges as $\rho \to \infty$ to $\frac{8}{a^3}\cdot\frac{\ell}{2} = \frac{2\sqrt{3}}{a^2} = 3.4641016/a^2$.
- **P2 (Does the count of places know the metric?):** **No — it knows only $p = 2$, NOT $p = 4$ or $p = 6$.** Weighting each undirected link in a coordinate shell $[\rho, \rho + \Delta\rho]$ by $\psi^2(\rho_{\text{mid}})$ gives $P_{\text{shell}} \to (8/a^3)\cdot 4\pi\rho^2 \psi^2 \Delta\rho$ ($p = 2$), NOT $\psi^4$ or $\psi^6$. The reason is geometric: the ruler rule puts $\psi^2$ places *along each link*, while the lattice's transverse link density remains $2\sqrt{3}/a^2$ per unit coordinate area. In a shell of proper thickness $\Delta s = \psi^2 \Delta\rho = \ell$ (one place thick radially), $\psi^2$ cancels against $\Delta\rho = \ell/\psi^2$, giving $P_0 \to \frac{4\sqrt{3}}{a^2}(4\pi\rho^2) = \frac{\sqrt{3}}{4}\frac{A_{\text{proper}}}{a^2}$ at the limit ($\psi = 2$). (For links *crossing* the sphere, one place per crossing link gives $c_{\text{cross}} = \sqrt{3}/8$ at $\psi=2$; weighting each crossing link by $\psi^2$ gives $c_{\text{cross},\psi^2} = \sqrt{3}/2$.)
- **P3 (Constant $c$ and `CRY-582` bound):** For $p = 2$ with nothing guessed ($8$ links/cube, one-place-thick shell $\beta = 8/\sqrt{3}$), $c = \sqrt{3}/4 = 0.43301$, giving $a_{\text{eq}} = 2\sqrt{c}\,\ell_P = 1.3161\,\ell_P$, which **fails** `CRY-582`'s cube-side bound $2.287\,\ell_P$ (though it passes $1.1435\,\ell_P$ if identified with the axis step). Transverse metric area $4\pi\rho^2\psi^4$ would require an extra transverse dilation factor $\psi^2$ per transverse direction (turning $p=2$ into $p=6$ in volume, $p=4$ in shell area) that is NOT in the "$\psi^2$ places per link" rule.
