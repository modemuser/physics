# O5 Three-eighths through the hinge: lab notes

Prediction before run:
- Putting `omega = 3/8, alpha = 5/8` into the Hinge gives `sin theta = -1/4`, `phi = (1/2) ln(3/5)`, `N = 5/3`, `sin^2 lambda = 3/8`, and `alpha * omega = 15/64 = 0.234375`.
- No local PDG JSON cache exists for `sin^2 theta_W` (unlike fermion masses in `sims/run1884/pdg/*.json`) and network is disabled; repo benchmark is `0.23122` (`CRY-402`, `notes/hostile-read-2026-12-02-batch3.md`).
- Standard 1-loop SM running coefficients `(b1, b2, b3)` are completely standard QFT with nothing added by the Hinge.

Observed output (`run.py`, exit 0):
- Exact Hinge check: `sin theta = -1/4` (`-14.478 deg`), `phi = -0.255413`, `N = 5/3`, `sin^2(lam) = 0.375`, `alpha*omega = 0.234375`.
- Reading B copy-1 Weyl root counts (`15` charged states, excluding singlet `nu^c`) give `(b1, b2, b3)_fermion = (4/3, 4/3, 4/3)` per generation (`(4, 4, 4)` for 3 generations), plus standard gauge + Higgs loops `(b1, b2, b3) = (41/10, -19/6, -7)`.
- 1-loop SM prediction from `3/8` at `M_U`: `s(M_Z) = 0.20756`, `alpha_U^{-1} = 41.495`, `ln(M_U/M_Z) = 29.639`.
- `ds/d(ln E)` at `M_U` is `(15/64)*(b2 - b1)/(2 pi alpha_U^{-1}) = -0.006532`.
- `15/64` sits at `81.93%` of the 1-loop running range from `M_U` down to `M_Z` (`ln(E/M_U) = -24.285`), or as a Hinge parameter at `phi = -0.591885` (`d_lam = -8.806 deg` vs `-9.020 deg` for `0.23122`).
- Hinge contributes nothing to the running slope or `M_U / M_Z` ratio.
