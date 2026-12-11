# Lab notes — B13 `TwoCrowdsOnTheLattice`

**Spine section:** `no section yet: the lattice box`  
**Frame:** neutral  
**Put-ins (count: 6):** (1) 3D BCC box ($2 \times 40^3 = 128{,}000$ vertices, absorbing outer shell) read from `rules.toml`; (2) `CRY-775` 8-channel link-step scattering (1 link/step, retarded); (3) universal Batch 17 rule `(f)` marking rate `rate_q = 2.0` per crowd walker (subcritical single crowd $u_{\max} < 1$, merged $> 1$); (4) `B4` cap `pass_on` at $Q \le B$ ($u \le 1$); (5) crowd motion via `CRY-1205` Hamiltonian $H = N(\mathbf{r})\,w(\mathbf{p}/\psi^2)$ with mass angle $m = 0.05$; (6) self-field subtraction ($u_{\text{ext}} = u_{\text{cur}} - u_{\text{self}}$) when evaluating each crowd's own acceleration so a crowd does not freeze in its own field.

## Searched first
- `.venv/bin/python scripts/registry.py find "lattice box" "retarded"`: returned `STA-060`, `EIN-059`, `EIN-062`, `EIN-084` (top-down continuum GR linearized multipoles, not carried across), `MAT-027`.
- `.venv/bin/python scripts/seen.py "two crowds" "quadrupole radiation"`: 0 hits.
- Read `notes/lattice-box/SCOPE.md` in full.
- Checked `ls sims/batch18/TwoCrowdsOnTheLattice` and `notes/batch18/TwoCrowdsOnTheLattice.md` free.

## What is tested and why
Dynamic exploration of Seed 2, Step 3 (`notes/batch18/SEEDS.md`, `SCOPE.md`): two localized crowds of walkers marking by Batch 17 rule `(f)` in a retarded 3D BCC field (walkers advancing 1 link per step), with each crowd moving by `CRY-1205`'s walk Hamiltonian in the local field $u(\mathbf{x})$ and capped by `B4`'s `pass_on` rule at $u \le 1$.
Before running the two-crowd merger:
1. Conservation check with marking off (`total walkers conserved` to float precision).
2. One stationary crowd check verifying $u(\rho) = M/(2\rho)$ far field and isotropy.
3. Retardation check confirming a central mark pulse reaches radial shells at 1 link per step.
Then the two-crowd run records $d(t)$, common nearly-full region ($u \ge 0.9$), multipole radiation ($\ell = 0, 1, 2$) at $r = 14$, and raw `float32` 3D volumes in `frames/`.

## Predictions (written BEFORE running)
- **P1 (Pre-checks):** With marking off, total link-walker count is conserved to `1e-12`; a single stationary crowd settles to $u(\rho) = M/(2\rho)$ outside its core with radial spread $< 5\%$; a turned-on source reaches $r = 10$ at $t \approx 12$ steps ($10 / (\sqrt{3}/2) \approx 11.5$ steps along link hops, exact 1 link/step along `[1,1,1]`).
- **P2 (Two-crowd fall & merger):** Because $u$ falls as $M/(2r)$, the two crowds accelerate toward each other ($d(t)$ shrinks from $10.0$ down toward overlap), forming a common high-$u$ / nearly-full region at the midpoint once $d \lesssim 3$. Wait: with `CRY-1205` Hamiltonian $H = N w(p/\psi^2)$ and $m = 0.05$, at $u \approx 0.9$ we have $N = 0.0526$, so if $N_0/N > (\pi - m)/m \approx 62$ ($N < 0.016$, i.e. $u > 0.968$) the packets turn back; otherwise they cross/coalesce or oscillate!
- **P3 (Radiation & angular pattern):** As the two crowds accelerate and merge, the time-varying separation modulates the retarded field at $r = 14$ with a **quadrupole ($\ell = 2$)** pattern (`P_2(cos theta)` along the collision axis $z$) alongside an $\ell = 0$ monopole transient from the cap / retarded infall, whereas **dipole ($\ell = 1$) vanishes** by symmetry! Note carefully: because Batch 17 rule `(f)` feeds a **scalar** count on the 8 links, any $\ell = 2$ radiation comes from the *orbital/separation quadrupole of the two scalar sources* in the retarded diffusive field (exponentially/diffusively damped on `CRY-775` link walk unless a wave step is used!), NOT from a rank-2 tensor stress `CRY-1204`.
