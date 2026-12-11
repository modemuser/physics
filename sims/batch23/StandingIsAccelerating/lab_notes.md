# Lab Notes — E1 `StandingIsAccelerating`

- **Ran before 7 Dec stop/update:** Yes (all E1 runs completed prior to the queue revision; labelled `[two-rule comparison]` per updated prompt rule).
- **Searched first:**
  - `.venv/bin/python scripts/registry.py find Unruh Rindler detector` -> `CRY-113` (parked target), `CRY-445` (Wave 9 target), `CRY-1328`, `CRY-1366` (Batch 21/22 Rindler detector on `U_e`), `CRY-1311` (run 1897).
  - `.venv/bin/python scripts/seen.py Tolman queue vacuum` -> `CRY-082`, `CRY-660`, `CRY-1311`, `CRY-1368`, `notes/batch21-draft-notes.md`.
- **Tested & Predicted:**
  - Compare `Run A` (Batch 22 `T1` `1C`: uniformly accelerated UDW detector at `a = 1/s_obs` on plain `U_e` in `|0_flat>`) against `Run B` (`[two-rule comparison]` static detector at `s_obs = 10, 20` on `U_queue` with `N(x) = clip(kappa * |x|, 0.02, 1.0)`, `kappa = 0.02`, `scale = 4`, `m = 0.004`) across `L = 800, 1600, 3200`.
  - Predicted: `all_k` on `U_queue` would suffer UV Bragg/Floquet floor from integer `D[j]` steps, whereas low-momentum `dirac_k_le_0.6` would closely track `1C` and the KMS thermal control (`T_q / Ctrl ~ 1.03–1.08`).
- **Results:**
  - `unitarity_err = 4.42e-17..4.96e-17`.
  - On `all_k` (`L = 3200`): `1C` gives `T_1c/ex = 1.7258` (`s=10`) and `2.2506` (`s=20`); `U_queue` gives `T_q/ex = 7.0595` (`s=10`) and `5.7227` (`s=20`), `max_rel_up = 56.24` (`s=10`), `9.01` (`s=20`), due to a UV `W_up` floor `0.67–1.03` from high-`k` scattering off integer `D[j]` jumps and `D`-slot Floquet mixing.
  - On `dirac_k_le_0.6` (`L = 3200`): `1C` gives `T_1c/ex = 1.3346` (`s=10`), `1.3083` (`s=20`); `U_queue` gives `T_q/ex = 1.3841` (`s=10`), `1.4091` (`s=20`); KMS control gives `Ctrl/ex = 1.3301`, `1.3312` -> `T_q/T_1c = 1.0371` (`s=10`), `1.0770` (`s=20`), `T_q/Ctrl = 1.0406`, `1.0584`; `W_dn` agrees within `6.3%` (`s=10`) and `15.6%` (`s=20`), `W_up` within `87%` / `53%`.
  - Scale check (`L=1600, s=20`): `scale = 4` (`1.3928`) vs `scale = 8` (`1.3925`) shows the residual is integer-`D[j]` discrete Rindler dispersion, not `scale`.
- **Slips & Limits:** Both `1C` and `U_queue` carry Gaussian switching bias `Ctrl/ex = 1.33` (`sig_tau = 2.2/a`). Equivalence holds only after hand-filtering `|k| <= 0.6` and fails badly across the full lattice zone (`all_k`).
