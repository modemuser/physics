# Lab Notes — E2 `TheStateCarriedThroughTheMap`

- **Ran before 7 Dec stop/update:** Yes (completed prior to the queue revision; queue chain runs labelled `[two-rule comparison]`).
- **Searched first:** Same Part E searches (`CRY-113`, `CRY-445`, `CRY-1311`, `CRY-1366`, `notes/batch22-draft-notes.md`).
- **Tested & Predicted:**
  - Define carried state `P_flat` (exact orthogonal lower-band projector of `U_e`, uniform across `D[j]` slots) on `U_queue` (`[two-rule comparison]`, `L = 120` for exact commutator, `L = 1600` for packet fall and detector).
  - Predicted: `[P_flat, U_e] = 0`, `[P_flat, U_queue] != 0` with density accumulating toward `x = 0`; packet falls near `s_0 / cosh(kappa t / scale)`; freely falling detector in `|0_flat>` sees `W_up / W_dn << 1` (no thermal clicks) compared to a static detector near the limit.
- **Results:**
  - `ortho_err = 9.60e-14`; `rel_comm_1tick_uniform = 0.00e+00`; `rel_comm_1tick_queue = 0.94642`, `rel_comm_20tick_queue = 0.52947`. Horizon density climbs `1.00000 -> 1.52914 (t=40) -> 5.66226 (t=120)`.
  - Free-fall packet (`m = 0.15, s_0 = 35`): `x_packet = 35.00, 34.43, 31.74, 29.26, 25.49, 21.96` vs `s_0/cosh(kappa*t/scale) = 35.00, 33.93, 31.04, 27.03, 22.68, 18.53` (`+0.5` to `+3.4` sites lag from `D[j]` reflections / finite `m`).
  - Detector (`L=1600, kappa=0.01, scale=8`, falling from `s_init=80, tau in [-72,72], sig_tau=24` vs static at `s=6, N=0.06, sig_tau=13.2`): in `dirac_k_le_0.6`, `FlatFF W_up/W_dn = 5.16e-4 -> 3.66e-6`; `QueueFF = 1.47e-3 -> 6.54e-4` (empty to `~1e-3`); `QueueStatic = 9.96e-2 -> 7.78e-2`. On `all_k`, `QueueFF` has UV floor `3.73e-2 -> 3.19e-2` (vs `QueueStatic 0.50–0.53`).
- **Slips & Limits:** Note that `QueueStatic` at `s = 6` used `sig_tau = 13.2` (`2.2 / a_loc`, matching its own `a_loc`) while `QueueFF` used `sig_tau = 24.0`; and `s = 6` lies close to the `N_min = 0.02` floor (`x = 2`), flattening `QueueStatic` above `E = 0.15`. (Controlled same-`sig_tau` comparison is performed in `E3`.)
