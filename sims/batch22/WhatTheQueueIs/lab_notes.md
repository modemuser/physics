# Lab Notes — Q1: WhatTheQueueIs

- **Searched first:** `registry.py find "places per link" "omega"` (`CRY-649`, `CRY-660`, `CRY-662`), `seen.py "places per link" "omega"` (`sims/run1667`, `1672`, `1675`, `1737`, `1889`).
- **Tested:** Decomposition of light's far crossing time $\psi^2/N = (2\omega)^2(\omega/\alpha) = 4\omega^3/\alpha$ into:
  1. Ruler only (`1a` coin everywhere, `1b` coin at unit-`x` joins only),
  2. Wait only (`2`, uniform links, Sturmian wait `scale/N`),
  3. Decomposed Ruler × Wait (`3a` `S*psi^2` places per unit `x` × `scale/N` waits per place, `3b` lumped `scale*psi^2/N` queue on uniform links).
  Plus scale convergence table (`scale = 4, 8, 16, 32`) to diagnose Batch 21 W1's `9.85%` gap (`0.1711` vs `0.1898`).
- **Predictions:**
  - `1a`: light speed `1/psi^2`, massive fall `v^2 = 0`.
  - `1b`: light speed `1/psi^2`, massive particle falls at wrong rate (`N_eff = 1/psi^2`).
  - `2`: light speed `N`, massive fall matches `CRY-1205`.
  - `3a`: light speed `N/psi^2` AND massive fall matches `CRY-1205`.
  - Scale table `scale = 4..32`: if the 9.85% gap is integer Sturmian rounding/reflection, it will shrink monotonically with `scale`.
