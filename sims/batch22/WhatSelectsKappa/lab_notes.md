# Lab Notes — T8: WhatSelectsKappa

- **Searched first:** `registry.py find "Unruh" "Rindler"`, `CRY-790`, `CRY-640`.
- **Tested:** Queue-wait gradient `kappa_loc = |dN/ds| = N |d(ln D)/ds|` and T1's UDW detector across three profiles:
  1. Linear Rindler `N(s) = 0.08 s`,
  2. Two-rules isotropic Schwarzschild `N(rho) = (1 - M/(2 rho))/(1 + M/(2 rho))` (`M = 3.125 -> kappa_H = 1/(4M) = 0.08`, evaluated at `s = 0.5` near horizon and `s = 4.0` further out),
  3. Hyperbolic `N(s) = tanh(0.08 s)` (at `s = 1` and `s = 6`).
- **Predictions:**
  - `T_cal / T_grad` follows the local wait gradient `kappa_loc / (2 pi N)` closely across all three profiles.
  - Near the horizon (`s -> 0`), `kappa_loc -> kappa_H = 0.08`; further out on curved profiles (`2_Schwarzschild` at `s = 4`, `3_Tanh` at `s = 6`), `kappa_loc = |dN/ds| < kappa_H` (specifically `sech^2(0.08 * 6) = 0.799 * 0.08`), demonstrating plainly that the local wait gradient `|dN/ds|` equals `kappa_H` only in the near-horizon Rindler zone (`s << 1/kappa_H`), while global equilibrium Tolman requires `kappa_H` rather than local `|dN/ds|`!
