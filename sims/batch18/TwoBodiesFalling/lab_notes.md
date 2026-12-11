# Lab notes — B9 `TwoBodiesFalling`

**Spine section:** `Beyond rest`  
**Frame:** neutral  
**Put-ins (count: 3):** (1) mutual-field Hamiltonian $H_i = N_{\text{other}}(\mathbf{r}_i)\,w(\mathbf{p}_i/\psi_{\text{other}}^2(\mathbf{r}_i))$ from `CRY-1205`'s two rules; (2) uniform-sphere (`CRY-1232`) and point-mass profiles $u_{\text{other}}$; (3) no self-force on a body's own center (`EIN-068..072` consulted top-down, NOT carried across).

## Searched first
- `.venv/bin/python scripts/registry.py find "EIN-068" "EIN-072"`: returned `EIN-067` (failed), `EIN-068` (`TwoBodiesLetGo`: 1PN EIH / flow repair, top-down), `EIN-069`, `EIN-072` (old lattice fall), `EIN-096`, `EIN-098`, `BOD-076`.
- `.venv/bin/python scripts/seen.py "two bodies falling" "turn-back"`: 0 hits.
- `SPINE-INDEX.md` block `Beyond rest`: `CRY-759`, `CRY-792`, `CRY-653`, `CRY-659`, `CRY-667`, `CRY-669`, `CRY-693`, `CRY-712`.
- Checked `ls sims/batch18/TwoBodiesFalling` and `notes/batch18/TwoBodiesFalling.md` free.

## What is tested and why
Step 2 of Seed 2 (`notes/batch18/SEEDS.md`): two equal bodies of active mass $M$ and mass angle $m$ released from rest at separation $d_0$, each moving under `CRY-1205`'s walk Hamiltonian in the other's field. We test:
1. Extreme mass ratio $M_1 \ll M_2$ against `CRY-1205`'s exact closed-form speed $v^2 = 1 - \sin^2 m / \sin^2(m N_0/N)$.
2. Far coordinate time $t(d_0 \to d_{\text{crit}})$ to reach `B8`/`CRY-1232`'s common $u = 1$ surface threshold $d_{\text{crit}}$ for both extended uniform stars ($M/R = 0.8, 0.98$) and point bodies ($R \to 0$).
3. Whether `B6`'s Brillouin turn-back $N_0/N = (\pi - m)/m$ makes the two bodies bounce off each other *before* a common limit forms (as a function of $m$ and $M/R$).
4. Old-map contrast: `EIN-068`..`EIN-072` put in the continuum 1PN Einstein flow repair (`alpha_1 = 0`) top-down; here only the two-body mutual walk Hamiltonian is used.

## Predictions (written BEFORE running)
- **P1 (EMRI check):** At $M_1 = 10^{-4}, M_2 = 1.0$, the light body matches `CRY-1205`'s $v^2 = 1 - \sin^2 m / \sin^2(m N_0/N)$ to `< 1e-4`.
- **P2 (Finite vs infinite time to $d_{\text{crit}}$):** Because the common $u = 1$ region (`d_crit = 2M` for point bodies, `d_crit = 2R` for $M/R = 0.98$, `d_crit ~ 1.43 R` for $M/R = 0.8$) appears while each body still sees $u_{\text{other}} < 1$ ($N_{\text{other}} > 0$), **the far time to reach $d_{\text{crit}}$ is FINITE** in all three cases! Only the point-body approach to $d \to M/2$ (where one point sits on the other's limit sphere $u_{\text{other}} \to 1$) diverges logarithmically ($t \sim 2M\ln(1/(d - M/2))$).
- **P3 (Turn-back bounce vs common limit):** Released from $N_0 \approx 1$, turn-back occurs at $u_{\text{turn}} = 1 - 2m/\pi$. For point bodies ($d_{\text{crit}} = 2M$, where $u_{\text{other}} = 1/4$), bodies bounce **before** $d_{\text{crit}}$ only when $m > 3\pi/8 \approx 1.178$; for $M/R = 0.98$ ($d_{\text{crit}} = 2R$, $u_{\text{other}} = 0.245$), only when $m > 1.186$; for $M/R = 0.8$ ($d_{\text{crit}} \approx 1.43 R$, $u_{\text{other}} \approx 0.50$), when $m > \sim 0.785$. For all light particle mass angles ($m \ll 1$), a common limit forms **before** turn-back!
