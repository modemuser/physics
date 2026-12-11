# Lab Notes — Q7: TheChiGap

- **Searched first:** `registry.py find "CRY-1208"`, `sims/batch21/SquareWavesOnTheRings/run.py` (`G2`).
- **Tested:** On all 23 E8 `W`-rings (`240` roots = `120` root pairs `{v, -v}`), construct the 2x2 table `M = [[omega, c], [conj(c), alpha]]` using ring shares `(alpha, omega)` and first harmonic `c_1 = (1/L) sum b_t exp(-2 pi i t / L)` (plus `sqrt(2) c_1` and dominant harmonic `sqrt(2) c_d`), and test `det(M) = alpha*omega - |c|^2` and ring-position phase shift.
- **Predictions:**
  - By Parseval's identity for real binary sequences (`sum_{k=1}^{L-1} |c_k|^2 = alpha * omega` with `c_{L-k} = conj(c_k)`), for raw `c = c_1`: `2|c_1|^2 <= alpha * omega`, so `det(M) >= alpha * omega / 2 > 0` strictly on ALL 22 interior rings (`det = 0` ONLY on `Ring 0` `L = 2` where `alpha = 0, c_1 = 0`)!
  - Under the analytic-signal amplitude `c = sqrt(2) c_1` (doubling power into positive frequency), `det(M) = 0` holds EXACTLY on `L = 3` rings (where `k = 1, 2` are the only non-DC harmonics!), and stays `> 0` whenever higher harmonics (`d = 5`, etc.) carry power!
  - Shifting start position along a ring rotates `c_1` by exact `exp(2 pi i / L)`.
