# Run 2085 Lab Notes — 5p_A Anatomy, Sum-Zero Error Bar & Matrix-Intrinsic xi_u (1e16 GeV)
- Setup: float64, single-thread, 0.59s; (A) Standard `M1 = phi^2 M2^2` (`chi2=2.7139`, `max17=1.01251x`) vs (B) `E18` `M1 = M2^(1+lam18)` (`lam18=1.3159144319`, `chi2=3.7392`, `max17=1.01397x`).
- 1. Sum-zero phase law (`6p_A`, unit-sigma `inv(J^T J)`): (A) `au+ad+al = -0.013020 +/- 0.014151 pi` (`-2.344 +/- 2.547 deg`, `0.920s`, `Dchi2=0.7356`); (B) `-0.021222 +/- 0.013583 pi` (`-3.820 +/- 2.445 deg`, `1.562s`, `Dchi2=2.0571`).
- 2. Zero-param `xi_u` (`4p`, dynamic in `c25`): `||U_sch||_F/|U_sch[2,2]|` gives `chi2=7.634` (`max17=1.0294x`, `Dchi2=+4.920`) for (A) and `8.495` (`1.0279x`, `+4.756`) for (B); spectral norm `||U_sch||_2/|U_sch[2,2]|` gives `chi2=4.609` (`1.0184x`, `+1.895`) for (A) and `5.562` (`1.0185x`, `+1.823`) for (B).
- `||U_33||_F/|U_sch[2,2]|` (`chi2~3.3e4`) and `||U_33||_F/||U_sch||_F` (`chi2~3.3e5`) fail completely.
- 3. `5p_A` rigidity `(A)`: `M2=21.1927+/-0.0137 (0.065%)`, `c25=0.53554+/-0.00395 (0.737%)`, `xi_u=13.9796+/-0.1689 (1.208%)`, `au/pi=-0.52074+/-0.00170 (0.327%)`, `ad/pi=0.30300+/-0.00278 (0.918%)`; derived `al/pi=0.21774+/-0.00353`, `ad/al=1.3915+/-0.0343`, `M2/B=2.1004+/-0.0165`.
- Strongest correlation: `corr(c25, xi_u) = +0.8776` (A) / `+0.8786` (B); fractional-param `J` SVD `cond = 43.82` (A) / `49.53` (B), `s_min = 65.93` (`1/s = 1.52%`) — all 5 directions rigid, zero sloppy modes.
- Failed prediction: predicted `Dchi2(5p-6p) < 2.0` and `< 1.5s` for both (A) and (B); (B) came in slightly above at `Dchi2 = 2.0571` and `1.562s` (still `< 2s`).
