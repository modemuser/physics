# Lab Notes — K7: GravityChapterAtFirstOrderInC

- **Tested:** First-order `O(c)` corrections to the static gravity chapter (`omega_inf = 1/2`) from K1's cosmic drift `phi_inf = c t / 2` under both (A) additive Hinge height `phi = c t / 2 + artanh(u_0)` and (B) additive share `u = tanh(c t / 2) + u_0`.
- **Predictions:** Under (A), `N` factors cleanly (`e^{-c t} N_0(rho)`), keeping `rho_H = M/2` and `d(ln N)/d rho` exact while `psi^2` acquires a `O(c)` factor `(1 + c t (1 - u_0))`; under (B), `u = 1` shifts the horizon `rho_H(t)` and alters `d(ln N)/d rho` at `O(c)`.
