# B5 `ReadingAndReaction` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "equivalence weight inertia two bodies conserved"` -> 0 hits.
- `.venv/bin/python scripts/registry.py find "stress Newton force second order light bending"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "equivalence.md"` -> 0 hits; `"newtons-force.md"` -> 1 hit (`notes/diamonds-sweep-2026-12-02.md`).
- Inspected `spine/equivalence.md`, `spine/newtons-force.md`, `CRY-634`, `CRY-818`, `CRY-822`, `CRY-825`, `CRY-833`, `CRY-918`, `CRY-919`.
- `ls sims/batch6/ReadingAndReaction notes/batch6/ReadingAndReaction.md`: both free.

## Tested, and why
Test analytically and with exact SymPy algebra whether mutual reading of steady counts across two kinds $A, B$ of a pairing family conserves energy/momentum, preserves the paper's existing gravity results (`equivalence.md`, `newtons-force.md`, two-body motion), and bends light at twice Newton (`CRY-634`).

## Predictions (written BEFORE computing)
1. **Conserved quantities (a):** Let body 1 (in kind $A$) and body 2 (in kind $B$) of a pairing family read each other's counts with weights $w_{AB}$ ($B$'s count acting on $A$) and $w_{BA}$ ($A$'s count acting on $B$), sharing the object's proper-time parameter $\lambda$ along $w_A$ and $w_B$ (`CRY-919`).
   - Total unweighted momentum $P_A + P_B$ is conserved **iff $w_{AB} = w_{BA}$** (reciprocal reading weights). For general $w_{AB}, w_{BA} > 0$, only the **weighted** momentum $w_{BA} P_A + w_{AB} P_B$ and weighted energy $w_{BA} E_A + w_{AB} E_B - w_{AB} w_{BA} \frac{M_A M_B}{|x_A - x_B|}$ are conserved in the shared pairing time!
   - By `CRY-918`, localized point bodies in $A$ and $B$ (not extended along $V_\sigma$) move at $v_{\rm rel} \ge 1/\sqrt{10}\,c$, have no common rest time, and transfer only a single-tick impulse.
2. **Compatibility with paper's gravity chapter (b):**
   - *Equivalence (`spine/equivalence.md`):* Because $H_m = m\,N(u_{\rm tot})\sqrt{1 + |p/m|^2/\psi(u_{\rm tot})^4}$ scales linearly in $m$ for ANY static $u_{\rm tot} = u_A + w_{AB} u_B$, universality of free fall holds for our matter whenever $w_{AB}$ is independent of species in $A$ (active = passive mass requires $w_{AB} = w_{BA}$).
   - *Newton's force stress (`spine/newtons-force.md`, `CRY-818`, `CRY-822`):* With $u_A = \frac{M_A}{2 r_A} + w_{AB} \frac{M_B}{2 r_B}$, the weighted stress $J_{ij} = N\psi^2 G_{ij}$ has zero flat divergence away from the two bodies and midplane flux $\frac{1}{8\pi}\int J_{zz}\,dx\,dy = w_{AB}\frac{M_A M_B}{d^2}$ identically. However, our matter alone does not conserve momentum: the shadow count enters as an external source unless $B$ is included in the combined stress budget.
   - *First-order two-body motion:* Preserved at Newtonian/leading order when $w_{AB} = w_{BA}$ and static $u_{\rm bg} = 0$.
3. **Light bending vs orbits (c):** In the tower's rules (`CRY-634`, `CRY-649`, `CRY-662`), light speed is $c_{\rm loc} = N/\psi^2 = \frac{1-u}{(1+u)^3} = 1 - 2u + O(u^2)$, giving $n_{\rm eff} = 1 + 2u$ (deflection $2\times$ Newton, $\gamma = 1$) **only when $u$ shifts BOTH the clock $N$ and the ruler $\psi^2 = (2\omega)^2$**.
   - If another kind's count is read into the place shares $(\alpha, \omega)$ directly (so $u_{\rm tot} = u_{\rm own} + \sum w_B u_B$ enters both $N$ and $\psi^2$), then **light and bodies feel the shadow with the exact same weight**, giving $\gamma_{\rm shadow} = 1$ (lensing mass = dynamical mass, matching observation from memory).
   - If another kind's count entered ONLY the clock $N$ (without shifting the ruler $\psi^2$) or only the body mass phase $\nu N$, then light would bend by $1\times$ Newton ($\gamma_{\rm shadow} = 0$) or $0$, violating lensing-vs-dynamics equality by $2\times$ (excluded, from memory).

## Results, slips, and limits
- Exact SymPy result: weighted momentum $w_{BA} P_A + w_{AB} P_B$ and weighted energy $w_{BA} E_A + w_{AB} E_B - w_{AB} w_{BA} M_A M_B / r$ are conserved identically (unweighted $P_A + P_B$ and $E_A + E_B$ conserved iff $w_{AB} = w_{BA}$); midplane stress flux $\frac{1}{8\pi}\int J_{zz}\,dx\,dy = \frac{w M_A M_B}{(2a)^2}$ exact; shared-place clock+ruler gives $n_{\rm eff} = 1 + 4u_s$ ($\gamma_{\rm shadow} = 1$, $2\times$ Newton), clock-only gives $1 + 2u_s$ ($\gamma_{\rm shadow} = 0$, $1\times$ Newton), rest-phase-only gives $0$.
- **Slip in prediction 3 above:** Line 23 wrote $c_{\rm loc} = (1-u)/(1+u)^3 = 1 - 2u + O(u^2)$ instead of $1 - 4u + O(u^2)$ (`n_eff = 1 + 4u = 1 + 2 Phi` since $\Phi = -2u$, so Case I has coefficient `4` on `u` and Case II has coefficient `2`). Also note `CRY-634` itself found `K = 0` for the framework's `theta = nu N(x)` rule and obtained `K = 2` (`gamma = 1`) only in the `H^2 = (nu N)^2 + N^4 c^2 k^2` control, while `CRY-649` / `CRY-662` set out the `(N, psi)` working rules.
- Limits: point-body Newtonian/1PN regime; 1PN cross-terms for separate dynamic bodies in distinct kinds are not treated beyond the static pairing cut.
