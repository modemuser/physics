# Lab Notes — B4 `RingDown`

**Goal:** Compute the damped ringing (QNM) of a massless perturbation (`l = 2` Regge-Wheeler `s = 2`, `s = 0` scalar, and discrete massless walk `H = {N, W}/2` with `l = 2` centrifugal barrier) in T2's flat tortoise chart `r_*` for:
1. **Stalling / absorbing surface (`r_* -> -inf`):** extract dominant QNM `omega_R M - i omega_I M` against known lowest modes (`s = 2: ~ 0.3737 - 0.0890 i`; `s = 0: ~ 0.4836 - 0.0968 i`, marked `from memory`).
2. **Reflecting surface at `rho_1 = (M/2) B / (B - 2)` (`N_1 = 1/(B - 1)`):** measure echo train period `Delta t_echo` across `B in {30, 120, 1000}` against T2's chart `2 * (r_*(3M) - r_*(rho_1)) ~ 8 M ln B` and compare with null echo observations (`from memory`).

**Predictions (written BEFORE running):**
- **P1 (Stalling/absorbing surface):** Because the `N -> 0` stalling horizon acts as a pure outgoing/absorbing one-way membrane in `r_*` (`r_* -> -inf`), a `l = 2` wavepacket initialized outside `R_ph = 3M` triggers a clean damped sinusoid governed by the `3M` photon-sphere peak (`V_eff(r)`), matching `s = 2` QNM `omega M ~ 0.374 - 0.089 i` and `s = 0` QNM `omega M ~ 0.484 - 0.097 i` to within numerical grid/fit accuracy (`< 5%`), with zero late-time echoes.
- **P2 (Discrete walk `H = {N, W}/2`):** On the 1D lattice walk in `y` (`dy = psi^2 drho`, `N` smooth) with an `l = 2` centrifugal potential at `m = 0`, an absorbing/stalling tail reproduces a similar damped `3M` barrier ringdown with tiny discrete lattice dispersion shifts.
- **P3 (Reflecting wall at `rho_1`):** Adding a specular reflection cap at `rho_1` (`r_*(rho_1)`) produces repeating secondary echo bursts separated by `Delta t_echo ~ 2 (r_*(3M) - r_*(rho_1)) ~ 26.2 M` (`B=30`), `37.5 M` (`B=120`), `54.5 M` (`B=1000`), matching `8 M ln B` up to the photon-sphere `O(1)` constant offset (`-1.05 M`). Null echo searches in gravitational-wave ringdowns exclude an un-damped reflecting cap at `rho_1`.
