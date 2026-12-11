# B6 `TheEvenBlur` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "even blur u_bg shear PPN"` -> 0 hits.
- `.venv/bin/python scripts/registry.py find "Cassini Shapiro perihelion"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "u_bg"` -> 1 hit (`sims/run1586/lab_notes.md`).
- `.venv/bin/python scripts/seen.py "gamma - 1"` -> 13 lines (`CRY-634`, `notes/HOLLOW-DIAMONDS.md`, `sims/run1664`, `run1672`, `run1738`).
- Inspected `notes/batch5/EvenBackground.md` (`CRY-904`) and `notes/HOLLOW-DIAMONDS.md` (`H-014`: Cassini $\gamma - 1 = (2.1 \pm 2.3)\times 10^{-5}$, LLR $\beta - 1 = (0.9 \pm 1.1)\times 10^{-4}$, Mercury perihelion $\beta - 1 \sim 3\times 10^{-3}$).
- `ls sims/batch6/TheEvenBlur notes/batch6/TheEvenBlur.md`: both free.

## Tested, and why
Compute exactly in SymPy what an even background $u_{\rm bg}$ from the 54 non-still kinds superimposed on a central mass $u(\rho) = u_{\rm bg} + M/(2\rho)$ does to the isotropic metric $N = (1 - u)/(1 + u)$, $\psi = 1 + u$:
(a) Exact Einstein tensor shear and exact PPN parameters $\gamma(u_{\rm bg})$ and $\beta(u_{\rm bg})$ governing light bending, Shapiro delay, and perihelion precession;
(b) Bounds on $|u_{\rm bg}|$ from solar-system tests (from memory / `HOLLOW-DIAMONDS.md`);
(c) Whether $u_{\rm bg}$ is fixed by the model (mean density of the 54 kinds times a divergent sum) or removable by units, and whether requiring a large dark shadow ($W = 5.4$) contradicts the solar-system bounds.

## Predictions (written BEFORE computing)
1. **Exact shear and PPN parameters (a):** Rescaling to asymptotic physical coordinates $t_{\rm phys} = N_{\rm bg} t$ and $r_{\rm phys} = \psi_{\rm bg}^2 \rho$ (where $N_{\rm bg} = \frac{1-u_{\rm bg}}{1+u_{\rm bg}}$, $\psi_{\rm bg} = 1 + u_{\rm bg}$) and defining physical mass $G M_{\rm phys} = M \frac{1+u_{\rm bg}}{1-u_{\rm bg}}$ from the $1/r_{\rm phys}$ term in $g_{00}$, I predict:
   $$\gamma(u_{\rm bg}) = 1 - u_{\rm bg}, \qquad \beta(u_{\rm bg}) = 1 - \frac{u_{\rm bg}}{2}$$
   exact to all orders in $u_{\rm bg}$! Consequently:
   - Light bending deflection factor: $\frac{1+\gamma}{2} = 1 - \frac{u_{\rm bg}}{2}$.
   - Shapiro delay factor: $\frac{1+\gamma}{2} = 1 - \frac{u_{\rm bg}}{2}$.
   - Perihelion precession factor: $\frac{2 + 2\gamma - \beta}{3} = 1 - \frac{u_{\rm bg}}{2}$.
   - Exact Einstein shear: $G^r_r = -2 G^\theta_\theta \propto u_{\rm bg} M / \rho^3$ (`CRY-904`).
2. **Bounds on $|u_{\rm bg}|$ (b):**
   - Cassini Shapiro delay ($|\gamma - 1| < 4.4\times 10^{-5}$, `HOLLOW-DIAMONDS.md` / from memory): $|u_{\rm bg}| < 4.4\times 10^{-5}$.
   - VLBI light bending ($|\gamma - 1| \lesssim 2\times 10^{-4}$, from memory): $|u_{\rm bg}| \lesssim 2\times 10^{-4}$.
   - Perihelion precession of Mercury ($\sim 10^{-4}$ precision from MESSENGER, from memory; `HOLLOW-DIAMONDS.md` notes $\beta - 1 \sim 3\times 10^{-3}$ older bound): $|u_{\rm bg}| \lesssim 2\times 10^{-4}$ (from $10^{-4}$ precession precision).
3. **Removability & magnitude of $u_{\rm bg}$ (c):** Because $\gamma = 1 - u_{\rm bg}$ is a dimensionless ratio of spatial curvature to time lapse, **$u_{\rm bg}$ CANNOT be removed by a choice of units** once $M/(2\rho)$ is present. On the lattice (`CRY-904`), an infinite uniform density $\rho_{54}$ gives a **divergent** $u_{\rm bg} \propto R^2$. Even cut off at the Hubble scale $R_H$ with $\Omega_{54} \sim (54/15)\times 5.4\,\Omega_b \approx 0.9$, $u_{\rm bg} \sim \Phi_{54} \sim O(0.1\text{--}1)$, violating Cassini by $10^4\times$! Even cut off locally at our own galaxy/cluster halo ($\Phi_{\rm gal} \sim 10^{-6}$, $\Phi_{\rm cluster} \sim 10^{-4}$, from memory) with weight $W_{54} \sim 19$, $u_{\rm bg} \sim 2\times 10^{-5}$ to $2\times 10^{-3}$ (marginal in galaxies, excluded in clusters/Hubble volume). That is a contradiction between an unsuppressed $O(1)$ blur and solar-system tests unless the 54 streaming kinds are decoupled ($\epsilon \ll 10^{-5}$) or have zero net mean source (e.g. regularized relative to the cosmic mean $\delta\rho_{54}$).

## Results, slips, and limits
- Exact SymPy result: `G00 = 0`, `Grr = -2 Gtt = -128 M rho^3 u_bg / ((M + 2 rho u_bg - 2 rho)(M + 2 rho u_bg + 2 rho)^5)`, `gamma(u_bg) = 1 - u_bg`, `beta(u_bg) = 1 - u_bg/2`, and all three solar-system PPN factors (light bending, Shapiro delay, perihelion precession) equal `1 - u_bg/2` identically.
- Slip: none; all pre-run formulas held identically.
- Limits: static background `u_bg` only; potential estimates for the 54 kinds use scales from memory.
