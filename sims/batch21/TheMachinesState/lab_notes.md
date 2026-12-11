# T1 `TheMachinesState`: Lab Notes

**New relative to:** `CRY-1289` (`batch19/WhatTheObserverSees`), Batch 20 `S2`, `W1 NoClockInTheStep`, `W3 TheStepOnTheChart`.
**Spine section:** `The temperature: machine's state and observer's clock`.

## Predictions (Written Before Running)
1. **Stationarity on the flat chart (`|0_flat⟩` under uniform step $U_e$):**
   - For the uniform step $U_e$ on the flat chart ($L \in \{400, 800, 1600\}$), the lower-band projector $\Pi_{\text{flat}}$ commutes with $U_e$ identically: $\|[\Pi_{\text{flat}}, U_e]\|_F / \|\Pi_{\text{flat}}\|_F < 10^{-14}$.
   - On W1-B1's inhomogeneous physical delay line $D(x)$, $|0_{\text{flat}}\rangle$ on the coordinate index is NOT stationary ($\sim 10^{-2}$ commutator) because time-dilation waits sit in the physical ruler coordinate, confirming that machine stationarity lives on the **uniform chart**.
2. **Wedge Rindler Hamiltonian $H_R = \frac{1}{2}\{N, W\}$ (`N = kappa y`) across $L \in \{400, 800, 1600\}$ (`kappa = 0.08`, Wilson `r = 0.5`, $m = 0.004$):**
   - With Wilson nearest-neighbor generator $W_{\text{wil}}$ (and local $W_{\text{loc}}$), decoupling error $\|H_{RL}\|/\|H_R\| = 0$ identically; with walk's sawtooth $W_{\text{walk}} = i \log U_e$, decoupling fails ($\|H_{RL}\|/\|H_R\| \sim 1.5\times 10^{-2}$).
   - Fitted Fermi-Dirac temperature $T_{\text{fit}} / T_{\text{exact}}$ ($T_{\text{exact}} = \kappa/(2\pi)$) from mode occupations $n(E) = \langle E | \Pi_{\text{flat}} | E \rangle$ will sit a few percent above $1$ and **shrink monotonically** with $L = 400 \to 800 \to 1600$ (slowly, ~1/ln L), whereas the **exact-thermal control** $\rho_{\text{th}} = (e^{\beta H_R} + 1)^{-1}$ gives `T_fit / T_exact = 1.000000` identically.
   - Observer's two-point function $G_R(\tau)$ vs exact-thermal control $G_{\text{th}}(\tau)$ along $y_0$: relative $L^2$ error shrinks monotonically with $L$ (`~3-5%` -> `~1.5-3%`), while static 1-sided vacuum $|0_B\rangle$ has $n = 0$ and fails completely (`rel_err ~ 1`).
3. **Hyperbolic worldline on the actual flat-chart walk `U_e^t`:**
   - Sampling $G_{\text{flat}}(x_*(\tau), t(\tau))$ with boost spinor factor $S(-a\tau) = \operatorname{diag}(e^{-a\tau/2}, e^{+a\tau/2})$ along $x_*(\tau) = a^{-1}\cosh(a\tau),\, t(\tau) = a^{-1}\sinh(a\tau)$ reproduces the KMS anti-periodic 2-point function $\propto 1/\sinh(a\Delta\tau/2)$ (giving $T_{\text{KMS}} / (a/2\pi) \to 1$ as lattice discretization `a` decreases / $L$ grows), while unboosted/static trajectory gives $T = 0$.

## Actual Outcomes (Plain Report)
- **Stationarity:** `||[Pi_flat, U_e]||_F / ||Pi_flat||_F = 1.08e-13` (`L=400`), `2.18e-13` (`800`), `4.40e-13` (`1600`).
- **Right-wedge Rindler observer (`kappa=0.08, m=0.004, r_wilson=0.5`, near horizon `y_0 = 2.5`):**
  - Wilson `W_wil`: decoupling `1.83e-14` (`400`), `3.71e-14` (`800`), `7.50e-14` (`1600`). Fitted FD `T / T_exact = 1.0050 ± 0.0716` (`400`) -> `1.0000 ± 0.0392` (`800`) -> `1.0009 ± 0.0125` (`1600`) (`Ctrl = 1.000000`). Near-horizon observer two-point function `G_R(tau)` matches exact thermal control to `G_err = 0.0003 -> 0.0000 -> 0.0000`, whereas static Boulware `G_boul` stays stuck at `0.0172 -> 0.0171 -> 0.0171`.
  - Walk's own sawtooth log `W_walk = i log U_e`: fails decoupling (`1.92e-2 -> 1.02e-2 -> 4.25e-3`) and `T/T_ex = 2.3169 -> 1.8489 -> 1.4355`.
- **Direct flat-chart walk `U_e^t` hyperbolic worldline (`a=0.08`, UV regulator `eps=0.8`):** `T_hyp / T_exact = 0.9549 -> 0.9590 -> 0.9611` (`G_rel_err = 0.0613 -> 0.0609 -> 0.0608`), clearly distinguishing hyperbolic thermal decay from the `1/tau` inertial static decay (`static_end/KMS = 1.20`, growing exponentially at larger `a*tau`). Without UV smoothing (`eps=0`), non-integer lattice sampling picks up Brillouin-zone edge (`k = pi`) aliasing, distorting bare fits.
