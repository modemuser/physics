# Lab Notes: A1 — CensusOfDimensionlessNumbers

## Searched first

1. Registry searches run before any script:
   - `.venv/bin/python scripts/registry.py find "alpha fine structure Weinberg"` -> 0 records holding half of all 5 words; `.venv/bin/python scripts/registry.py find alpha` -> 198 records (`BOT-103`, `BOT-106`, `CRY-152`, `CRY-402`, `CRY-506`, `CRY-582`, etc.).
   - `.venv/bin/python scripts/registry.py find mass` -> matched `CRY-346`, `CRY-347`, `CRY-348`, `CRY-349`, `CRY-352`, `CRY-403`, `CRY-406`, `CRY-581`, `CRY-648`, `CRY-664`, `CRY-703`, `CRY-706`, `CRY-725`, `CRY-731`, etc.
   - `.venv/bin/python scripts/registry.py find Weinberg`, `find Planck`, `find cosmological`, `find neutrino`, `find Higgs` -> matched `CRY-010`, `CRY-344..358`, `CRY-435..438`, `CRY-457`, `CRY-461`, `CRY-467`, `CRY-470`, `CRY-509`, `CRY-521`, `CRY-582`, `CRY-583`, `MAT-055`, `MAT-056`, `MAT-081`, `MAT-093`, `MAT-103`, `MAT-114`, `STA-064..066`, `WAL-036`, `WAL-058`.
   - `.venv/bin/python scripts/seen.py CKM`, `seen.py Weinberg`, `seen.py baryon` -> matched `CRY-350`, `CRY-351`, `CRY-357`, `CRY-403`, `CRY-435`, `CRY-438`, `CRY-470`, `CRY-138`, etc.
2. Read `registry/headlines.json` (`HL-01`..`HL-39`, notably `HL-06`..`HL-09`, `HL-14`, `HL-26`, `HL-27`, `HL-37`, `HL-39`) and inspected `registry/results/crystal.jsonl` (including `CRY-010`, `CRY-013`, `CRY-131`..`CRY-141`, `CRY-151`..`CRY-157`, `CRY-205`, `CRY-206`, `CRY-212`, `CRY-213`, `CRY-216`, `CRY-344`..`CRY-358`, `CRY-360`, `CRY-402`, `CRY-403`, `CRY-406`, `CRY-408`, `CRY-435`..`CRY-438`, `CRY-457`, `CRY-461`, `CRY-464`, `CRY-467`, `CRY-470`, `CRY-506`, `CRY-509`, `CRY-521`, `CRY-581`, `CRY-582`, `CRY-583`, `CRY-624`, `CRY-625`, `CRY-633`, `CRY-648`, `CRY-664`, `CRY-702`..`CRY-710`, `CRY-716`, `CRY-719`, `CRY-723`, `CRY-725`, `CRY-727`, `CRY-728`, `CRY-731`, `CRY-809`, `CRY-824`, `CRY-827`) as well as `cosmology.jsonl`, `matter.jsonl`, `statics.jsonl`, and `wall.jsonl`.

## Tested

We will write a pure-census verification script `census.py` (no new physics calculations) that:
1. Parses all `registry/results/*.jsonl` files and `registry/headlines.json`.
2. Verifies that every cited record ID and headline ID exists, records its exact `status`, `kind`, `title`, and `lean` / `target_lean` presence, and checks whether any record in the registry was missed for the 35 dimensionless constants of physics:
   - Gauge couplings (3): $\alpha_{\text{EM}}$, $\sin^2\theta_W$, $\alpha_s$
   - Quark mass ratios (6): $m_u, m_d, m_s, m_c, m_b, m_t$ (as dimensionless ratios)
   - Charged-lepton mass ratios (3): $m_e/m_p$, $m_\mu/m_e$, $m_\tau/m_e$
   - Higgs & electroweak boson ratios (3): $m_W/m_Z$, $m_H/m_Z$, $\lambda_H$
   - CKM parameters (4): $\theta_{12}^{\text{CKM}}, \theta_{23}^{\text{CKM}}, \theta_{13}^{\text{CKM}}, \delta_{\text{CP}}^{\text{CKM}}$
   - Strong CP angle (1): $\theta_{\text{QCD}}$
   - Neutrino masses & PMNS parameters (6): $\Delta m^2_{21}/\Delta m^2_{31}$, $m_\nu/m_e$ (absolute scale), $\theta_{12}^{\text{PMNS}}, \theta_{23}^{\text{PMNS}}, \theta_{13}^{\text{PMNS}}, \delta_{\text{CP}}^{\text{PMNS}}$
   - Discrete SM structure (2): $N_{\text{gen}}$, charges in thirds ($Q \in \{0, \pm 1/3, \pm 2/3, \pm 1\}$)
   - Gravity (3): $\alpha_G = G m_p^2/(\hbar c)$, $m_e/M_{\text{Pl}}$, $v_{\text{EW}}/M_{\text{Pl}}$
   - Cosmology (4): $\Lambda \ell_{\text{Pl}}^2$, $\eta_B$, $\Omega_{\text{DM}}/\Omega_b$, $n_s$
3. Outputs the verified structured table to `sims/batch3/CensusOfDimensionlessNumbers/results.txt` and `sims/batch3/CensusOfDimensionlessNumbers/results.json`.

## Predicted (written before computing)

Before running `census.py`, from inspecting the registry records we predict the census will show:
1. All 15 physical-constant summits `CRY-344`..`CRY-358` and `CRY-152` carry `status: "open"` in `registry/results/crystal.jsonl`.
2. Out of the 35 distinct dimensionless constants:
   - **1** (`charges in thirds`) has a Lean theorem (`CRY-013`, `CRY-625`, `CRY-764`) and falls out given `CRY-013 (names assumed)` (plus E8/node order and Q = T3 + Y scale).
   - **2** (`m_mu/m_e`, `m_tau/m_e`) have a Lean Koide triangle identity (`CRY-664`, `CRY-731`) and E8 share product `2/9` (`CRY-708`), and fall out numerically **given** the stated reading `delta = 2/9 and amplitude sqrt2` (`CRY-703`, `CRY-706`, `HL-37`), while bare E8 Yukawas without that reading give `(0, M, M)` (`DIFFERENT`, `CRY-403`).
   - **2** (`N_gen = 3`, `theta_QCD`) are `LEAD` with Lean structural theorems (`3+1` split in `CRY-809`/`CRY-436`, orbifolds in `CRY-461`; Chevalley reality, $U(1)_{v_5}$ PQ, discrete Vafa-Witten in `CRY-436`/`CRY-521`), while dynamical selection remains open.
   - **3** (`sin^2 theta_W`, `m_W/m_Z`, `m_H/m_Z`) have Lean tree-level E8/EW values (`3/8`, `sqrt(5/8)`, `sqrt(5/2)` or `1`) that are **DIFFERENT** from measured low-energy values (`0.23122`, `0.88145`, `1.3736`), and low-energy running / dynamical EWSB is **OUT OF REACH** (`CRY-402`, `CRY-457`).
   - **26** ($\alpha$, $\alpha_s$, 6 quark mass ratios, $\lambda_H$, 4 CKM, 2 neutrino mass ratios, 4 PMNS, $m_e/m_p$, $\alpha_G$, $m_e/M_{\text{Pl}}$, $v_{\text{EW}}/M_{\text{Pl}}$, $\Lambda \ell_{\text{Pl}}^2$, $\eta_B$, $\Omega_{\text{DM}}/\Omega_b$) are **OUT OF REACH** (with only texture shapes, RG beta functions, or lattice-$G$ candidates in steps).
   - **1** ($n_s$, scalar spectral index) is **NOT DONE** (explicitly uncomputed in `CRY-509` limits; `CRY-141` open and `CRY-583` negative on inflation exit).
3. Zero cited record IDs will fail existence checks, and any parked (`status: "parked"`) Target-archive record (`CRY-156`, `CRY-157`, `CRY-470`, `CRY-506`, `CRY-509`, etc.) will be explicitly distinguished from non-parked clean-crystal Lean (`Storeys/`, `Physics/`, `Attach/`).

## Results

Running `.venv/bin/python sims/batch3/CensusOfDimensionlessNumbers/census.py` parsed all `2,126` records across the 10 files in `registry/results/*.jsonl` and all `39` headlines in `registry/headlines.json`, verified every cited record ID and headline ID exists (`0` missing), and produced the 35-row table in `results.txt` and `results.json`.

All predictions held:
1. Every physical-constant summit (`CRY-152`, `CRY-344`..`CRY-358`) has `status: "open"`, `kind: "lead"`.
2. Per-row verdict breakdown across the `k = 35` dimensionless constants:
   - `1` `FALLS OUT GIVEN CRY-013 (names assumed)`: electric charges in thirds `Q in {0, +-1/3, +-2/3, +-1}` (`CRY-013`, `CRY-625`, `CRY-764`, Lean).
   - `2` `FALLS OUT GIVEN delta = 2/9 and amplitude sqrt2 (a reading)`: `m_mu / m_e = 206.7703` (`+1.0e-5` vs measured) and `m_tau / m_e = 3477.47` (`m_tau = 1776.969 MeV`, within `0.4-0.9 sigma` of measured tau); bare E8 without that reading gives `(0, M, M)` (`DIFFERENT`, `CRY-403`).
   - `2` `LEAD`: `N_gen = 3` (Lean 3+1 structural split `CRY-809`/`CRY-436` and `Z_5`/`Z_6` orbifolds `CRY-461`, while bare E8 retains 4 copies + mirrors) and `theta_QCD` (Lean Chevalley reality, `U(1)_{v5}` PQ anomaly `E/N = 8/3`, and discrete Vafa-Witten `Z(theta) < Z(0)` in `CRY-436`/`CRY-521`).
   - `3` `DIFFERENT` at tree/1-step level (`OUT OF REACH` at low energy): `sin^2(theta_W)` (`3/8` tree, `0.20756` 1-step SM vs `0.23122`), `m_W / m_Z` (`sqrt(5/8) = 0.79057` vs `0.88145`), `m_H / m_Z` (`sqrt(5/2) = 1.5811` or `1.0` vs `1.3736`).
   - `26` `OUT OF REACH`: `alpha_EM`, `alpha_s`, all 6 quark mass ratios (`m_u, m_d, m_s, m_c, m_b, m_t`), `m_e / m_p`, `lambda_H`, all 4 CKM parameters, both neutrino mass ratios (`Delta m^2_21 / |Delta m^2_31|`, `m_nu / m_e`; note Koide at `delta = 2/9` gives `0.0035`, `DIFFERENT`), all 4 PMNS parameters, `alpha_G`, `m_e / M_Pl`, `v_EW / M_Pl`, `Lambda l_Pl^2`, `eta_B`, `Omega_DM / Omega_b`.
   - `1` `NOT DONE`: `n_s` (explicitly uncomputed in `CRY-509` limits; `CRY-141` open and `CRY-583` negative on inflation exit).
3. Keyword cross-checks caught `CRY-308`, `CRY-635`, and `CRY-642`, which were added to `census.py` and re-verified cleanly.

## Slips

- Initial `scripts/registry.py find` and `scripts/seen.py` queries with 4-5 words returned `0` hits because the scripts require at least half/most of the query words in a single record; re-queried with 1-2 targeted words per call.
- Initial `census.py` draft omitted `CRY-308` (`Physics/Particles/EdgeAxes.ew_geometry_and_sin2`), `CRY-642` (`H-020`), and `CRY-635` (early Koide/2/9 guide); caught by the script's own keyword cross-check, added, and re-run cleanly.

## Limits

- Strictly a verified census of existing `registry/results/*.jsonl` and `registry/headlines.json` records; no new calculations or derivations were run, and `spine/*.md` was not read as a source.
- All remembered measured comparison values are marked `'from memory, to be checked'` with remembered uncertainty and were never used for tuning.
- Several Lean results cited in the records (`CRY-135`, `CRY-138`, `CRY-141`, `CRY-156`, `CRY-157`, `CRY-470`, `CRY-503`, `CRY-506`, `CRY-509`) live in quarantined `Physics/Targets/` (`status: "parked"` or `"open"` with `target_lean`) rather than bottom-up `Storeys/` or `Physics/`, and are flagged accordingly.

