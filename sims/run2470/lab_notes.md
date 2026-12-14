# Run 2470: fix thermo.kinematics.maxwell_boltzmann_moments and run full suite

Searched first:
- `python3 scripts/registry.py find "Maxwell-Boltzmann"` (`CRY-133`, `CRY-NEW-267`, `CRY-NEW-268`, `CRY-NEW-269`).
- `python3 scripts/seen.py maxent` (`CRY-177`, `CRY-NEW-16`).

Predictions written before running:
- Computing `maxwell_boltzmann_moments(m, T)` directly via SymPy Gaussian integration over `p in (-oo, oo)` of `w(p) = exp(-(m + p^2/(2m))/T)` and via `discrete_boltzmann_moments(m, T)` (`information.maxent_at_eps` on a uniform momentum grid `[-8 sqrt(mT), 8 sqrt(mT)]`) will both give `<p> = 0`, `<p^2> = mT`, `<E> = m + T/2`, `<v> = 0`, `<v^2> = T/m` (the discrete ensemble agreeing to `< 1e-10`).
- `test_CRY_NEW_267..269` will fail before the fix (missing `maxwell_boltzmann_moments_symbolic` and `discrete_boltzmann_moments`) and pass once `thermo.kinematics` integrates the weight directly.

Results:
- Observed initial `AttributeError` in `test_CRY_NEW_267_momentum_statistical` before updating `thermo/kinematics.py`.
- After replacing the hard-coded stub in `thermo/kinematics.py` with SymPy integration (`maxwell_boltzmann_moments_symbolic`, `maxwell_boltzmann_moments`) and `information.maxent_at_eps` (`discrete_boltzmann_moments`), all 3 tests in `tests/thermo/test_kinematics_stat.py` pass.
- Full suite log saved to `sims/run2470/suite.txt` at the end of batch 2.
