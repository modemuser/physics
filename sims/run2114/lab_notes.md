# Run 2114: Precision SM Matching/Running Ruler (PDG 2026) & E_8 Pinpointing of mu_*

Date: 2026-12-07 | Runtime: 7.33s (`OMP/OPENBLAS/MKL/VECLIB/NUMEXPR_NUM_THREADS=1`, pure float64) | Output: `sims/run2114/out.txt`, `results.json`. Zero changes to the 4-stage 0p identity (`rho`, `kappa_0=3/5`, `tanb=pi`, `delta=(g2^2+g3^2)/8`).

## Pre-Run Predictions Verdict
- **P1 (4L QCD + 3L decoupling on `m_b/m_c`, `m_b/m_s`) — PASSED:** On PDG26 central values (`4.186, 1.2729, 92.9 MeV`), `m_b/m_c(m_b)` rises from `4.5126` (3L QCD) to **`4.5500` (5f) / `4.5424` (4f)** vs lattice `4.58+-0.01` (>50% gap closed); `m_b/m_s(m_b)` rises from `53.298` to **`53.600` (5f, `n_f=3` `m_s`) / `53.469` (`n_f=4` `m_s`)** vs `53.88+-0.12`. 0p `m_b/m_c` improves `-2.10% -> -1.75%` (`4.500`), `m_b/m_s` `-2.37% -> -2.15%` (`52.72`).
- **P2 (1L EW + 4L QCD at `M_t` & `-0.7%` lepton offset) — MIXED / PARTIALLY FAILED:** Benchmarks PASSED (`y_t(M_t)=0.93367` vs Buttazzo `0.93558` [`-0.204%`]; PDG26 `y_t=0.93119`, `y_b=0.015518`, `y_tau=0.009990`, `v_MS(M_t)=247.39 GeV`), `m_b(m_b)` improved to **`4.194 GeV` (`+0.19%`)** at `10^16` (**`4.1817 GeV`, `-0.10%`, `-0.14s` comb** at `mu_*`), and `tanb_opt(10^16)` improved 9x to **`3.13969` (`-0.061%` from `pi`)**. **FAILED on leptons:** fixing the `run2057`/`run2113` bug that ran color-singlet leptons `M_Z -> M_t` with QCD gluons raises `y_tau(M_t)` by `+4.8%` (`0.00953 -> 0.00999`), exposing a real **`-5.34%` (`-10.97s`) `tau/b` deficit** (`1.5724` vs `1.6611`) and shifting `m_e, m_mu, m_tau` from `-0.7%` to **`-5.17%..-5.41%`**.
- **P3 (3L SM RGE `M_t -> 10^16`) — PARTIALLY PASSED / FAILED on `chi2_17`:** 3L RGE shifts `yt` by `-0.26%` (`-0.12%` with `g_3^4 y_t^2`) and ratios by `<0.15%`, but `chi2_17` shifts `+4.98` (`142.47 -> 147.45`) because `tau/b` at `-11s` amplifies tiny shifts.
- **P4 (`mu_*` & structural `E_8`/Planck anchors) — PARTIALLY PASSED (`mu_*` slightly lower, `M_cell/mu_*` HIT):** `mu_{3/5} = 7.92402e15 GeV` (`log10=15.899`, 20% below `10^16`), `mu_delta = 7.280e15`, `mu_tanb = 1.263e16`, `mu_23 = 2.556e16`. **Striking anchor hit:** **`M_cell / mu_* = 1175.25` vs `M_1 = 1175.45` (`+0.02%` miss)** (`M_P / mu_* = 1540.75` vs `rho*M_1 = 1557.13`, `+1.06%`).

## Key Precision Scorecard (`run2113` vs `run2114`)
- 37-obs tally (`z_exp` / `z_comb` <= 1/2/3s): `run2113` `19,29,30 / 21,30,31`; `run2114 @ 10^16`: `16,27,30 / 19,29,30`; `run2114 @ mu_*`: `18,27,30 / 19,29,30`.
- `m_mu/m_e`: exact integrated 2L QED gives `m_mu(M_Z)/m_e(M_Z) = 210.656` (vs XZZ linearized `211.11`), making model `211.00` `+0.16%` (`+3.22s` floor).
