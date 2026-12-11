# C1 `SmashHarder`: lab notes

## Searched first
- `.venv/bin/python scripts/registry.py find "muon pair threshold room wires"` and `"three fifths room wire"`: 0 records.
- `.venv/bin/python scripts/seen.py "muon antimuon threshold"` and `"e+e- mu+mu-"`: 0 lines holding most words.
- Prior records read: `CRY-945`, `CRY-644`, `spine/lepton-masses.md`.
- Free name check (`ls`): `sims/batch7/SmashHarder` and `notes/batch7/SmashHarder.md` did not exist.

## What is tested and why
Simulate $e^-[1] + e^+[1] \to \mu^-[2] + \mu^+[2]$ (and $s$-channel $e^-e^+$ reference) in $\mathcal{F}_1(\text{wires}) \oplus \mathcal{F}_2$ ($N = 64$, $P = 0$, $\sigma = 5.5$, $g = 0.12$), typing in $m_e = 0.15, m_\mu = 0.45$ (threshold $2m_\mu = 0.90$) since A3 gives only degenerate mass pairs $(\sigma_1,\sigma_1,\sigma_2,\sigma_2)$. Compare photon-only (`H_Q`), all 8 massless wires, and A3-massive $Z$/room wires, plus B4's $2\gamma$ rate at $q_0 = 0.85, g = 0.12$.

## Predictions (written BEFORE running)
- **P1 (Threshold):** Below $2m_\mu = 0.90$, separated outgoing $\mu^-\mu^+$ is suppressed near zero; above $0.90$ it turns on sharply.
- **P2 (Photon vs 8-wire ratios):** Photon-only gives asymptotic ratio $\sigma_{\mu\mu}/\sigma_{ee,\text{s-ch}} \to 1.00$ far above threshold (named target from memory). All 8 massless wires give exact amplitude ratio $1/2$ and rate ratio $1/4$ for $LL \to LL$, with $3/5$ of $e_L$'s wire squared coupling in the 4 room wires (a defect if massless, contradicted by LEP and fifth-force limits from memory).

## Results (`sims/batch7/SmashHarder/run.py`, `results.json`)
- **Threshold turn-on (photon-only, $2m_\mu = 0.90$, separated $|r| \ge 6$):**
  - $q_0=0.25$ ($E=0.5815 < 0.90$): `P_mumu = 9.11e-7`, `ratio = 0.0040`.
  - $q_0=0.38$ ($E=0.8144 < 0.90$): `P_mumu = 2.11e-5`, `ratio = 0.3626` (Gaussian packet tail overlaps $0.90$).
  - $q_0=0.44$ ($E=0.9266 > 0.90$): `P_mumu = 3.54e-5`, `ratio = 0.9956`.
  - $q_0=0.50$ ($E=1.0404$): `P_mumu = 4.20e-5`, `ratio = 1.7857` (1D threshold $1/v_\mu$ DOS enhancement).
  - $q_0=0.65$ ($E=1.3293$): `P_mumu = 2.11e-5`, `ratio = 2.0722`.
  - $q_0=0.85$ ($E=1.7196$): `P_mumu = 5.86e-6`, `ratio = 1.4535` (vs $2\gamma$ at $q_0=0.85, g=0.12$: `P_2gamma = 1.329e-4`).
  - $q_0=1.15$ ($E=2.3100 \gg 0.90$): `P_mumu = 1.105e-6`, `ratio = 1.0466` ($\to 1.00$!).
- **All 8 massless wires ($q_0 = 1.15, E = 2.31$):** `P_mumu = 2.00e-6`, `P_ee_sch = 7.03e-6`, `ratio = 0.2840` ($\to 0.25 = 1/4$).
- **Exact E8 chiral ratios (`Fraction`):** For all four chiralities `LL->LL, LL->RR, RR->RR, RR->LL`, photon-only gives ratio `1`, all-8 massless gives `1/4` (`0.25`), and room share of $e$'s wire is `3/5` (`e_L`) and `2/5` (`e^c`).

## Slips and fixes
- First run used $N=48, \sigma=3.2$ and integrated total `P_mumu` including $r=0$ virtual overlap, leaving `P_mumu = 1.03e-4` at $E = 0.5815$. Upgraded to $N=64, \sigma=5.5$ and measured separated $|r| \ge 6$, cleanly showing the below-threshold drop (`9.1e-7`, ratio `0.004`).

## Limits
- Exploration only (lead, not a result).
- Masses $m_e = 0.15, m_\mu = 0.45$ are typed in because A3 gives only two degenerate mass pairs $(\sigma_1,\sigma_1,\sigma_2,\sigma_2)$.
- 1D scattering has $1/v_g$ threshold enhancement near $E \approx 2m_\mu$ before approaching the asymptotic $1.00$ / $0.25$ ratios at high $E$.
