# Lab Notes — K5 `TheSkyAgain`

## Registry & Seen Searches (run BEFORE computation)
1. `.venv/bin/python scripts/registry.py find WAL-194 conformal Koide boost latitude horizon` + `Batch 19 U7 TheSkyAsTheOtherPole` (`sims/batch19/TheSameMapOnTheStack/results.json`).

## Goal
Apply Part S (`S1`: pair-across-the-wall reduced state `diag(alpha, omega)` and binary entanglement entropy `H(omega)`) to the `E10..E13` cosmological boost wall `phi_stack(t) = t ln rho_n + phi_0` (`u_stack = tanh(phi_stack)` from `T8` / `H11`), computing:
1. Exact Hinge coordinates `(lambda_n(t), theta_n(t), phi_n(t), N_n(t))`, binary entropy `H(omega_n(t))` (`S1`), and reduced purity `1 - 2 alpha_n omega_n` vs Coxeter step `t` for `n = 10, 11, 12, 13`.
2. Explicit test of whether **S1's wall entropy** gives the de Sitter/cosmological horizon temperature dynamically or ONLY formally, AND resolve the **factor-of-2 convention** flagged in `notes/batch19-draft-notes.md` (`U7`, `T8`, `CRY-1270`): under `u_stack = tanh(t ln rho_n + phi_0)` (`H11`), `N_stack = exp(-2 phi_stack) = rho_n^{-2 t}` gives analogue surface gravity `kappa = 2 ln rho_n` (`phi` period `i pi` -> `Delta t = i pi / ln rho_n`, so `T_n = ln(rho_n) / pi` per Coxeter step; OR with `2 pi` Euclidean period on spherical `2 phi_stack`, `T_n = ln(rho_n) / pi` vs `CRY-1270`'s `kappa = ln rho_n` -> `T_n = ln(rho_n) / (2 pi)`).

## Predictions (written BEFORE running `run.py`)
- **P1 (Rapid exponential purity & entropy decay across Coxeter steps):** Starting at `phi_0 = 0` (`u = 0, omega = 1/2, H = ln 2 = 0.69315 nats`), under `phi(t) = t ln rho_n` (`rho_{12} = 1.261231`), `u_n(t) = tanh(t ln rho_n)` approaches `+1` exponentially (`1 - u ~ 2 rho_n^{-2t}`), so `H(omega_n(t))` drops exponentially (`~ (2 t ln rho_n) rho_n^{-2t}`) to `~ 1e-4` by `t = 25` Coxeter steps (`rho_{12}^{-50} ~ 9.2e-6`) — **every single mode freezes to pure `(alpha=0, omega=1)` in `~10–25` Coxeter steps**.
- **P2 (Factor-of-2 convention & pair-across-wall status):** Tabulate BOTH `T_n = ln(rho_n) / pi` (`phi`-period `i pi` on `u_stack = tanh(t ln rho_n)`, giving `M_n = 1/(8 ln rho_n)` and removing the `1%` `M_11 = 15/(4 pi)` coincidence!) and `T_n = ln(rho_n) / (2 pi)` (`CRY-1270`'s `kappa = ln rho_n`). Exactly as in `S1`/`S2`, `H11` proves the `E10..E13` boost wall maps identically to the Hinge, giving kinematics **only**, NOT dynamical Bunch–Davies state selection (`T_n` stays `[reading]`).
