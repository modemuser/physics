# Lab Notes — K4: ParticlesFromTheTicking

- **Searched first:** `sims/run1896/lab_notes.md` (Bogoliubov pair-creation method).
- **Tested:** Homogeneous 1D Dirac walk (`m_0 = 0.10`) evolved from negative-band vacuum across K1's history (`ct in [-4, +4]`, `omega: 0.018 -> 0.982`) for `c in [0.02, 0.05, 0.10, 0.20, 0.40]`.
- **Predictions:**
  - Non-adiabatic pair creation `n_tot` grows monotonically with expansion rate `c` (`~ c^2` adiabatically at small `c`, then larger at fast `c`).
  - Creation concentrates around the epoch when `H(t) ~ m_0` or early/midpoint (`ct ~ -2..0`) where `d(p_loc)/d tau / E^2` is largest, and freezes out at late times (`ct -> +4`) as `psi^2 -> 4` stabilizes!
