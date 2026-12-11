# C2 `ElectronMeetsOtherCopy`: lab notes

## Searched first
- `.venv/bin/python scripts/registry.py find "electron antimuon neutral carrier"` and `"copy carrier flavour"`: 0 records.
- `.venv/bin/python scripts/seen.py "muon electron gamma decay"` and `"antimuon neutral root"`: 0 lines holding most words.
- Prior records read: `CRY-945` (`e_L[1] + (-e_L[2])` = neutral room carrier), `CRY-253`.
- Free name check (`ls`): `sims/batch7/ElectronMeetsOtherCopy` and `notes/batch7/ElectronMeetsOtherCopy.md` did not exist.

## What is tested and why
1. Inspect $c_{12} = e_L[1] + (-e_L[2])$: verify its charges and its mass/mixing under A3's Higgs background $\mathrm{ad}(h)$.
2. Simulate $e_L[1] + (-e_L[2]) \leftrightarrow c_{12} \leftrightarrow \nu_L[1] + (-\nu_L[2])$ on a 1D line ($N = 48$, $P = 0$, $m_e = 0.15, m_\mu = 0.45$, $g = 0.10$–$0.12$), testing both resonant collision fusion and reverse decay of $c_{12}$ at rest ($M_{c_{12}} = 0.80 > m_e + m_\mu$).
3. Assess what keeps $\mu \to e\gamma$ (and $\mu \to e + c_{21}$) suppressed against measured physics ($\mathrm{BR}(\mu \to e\gamma) < 4.2\times 10^{-13}$, from memory).

## Predictions (written BEFORE running)
- **P1 ($c_{12}$ properties & A3 mass):** $c_{12}$ has $Q = T_3 = Y = B-L = \text{colour} = 0$. Under a single Higgs pair on $\{1,2\}\&\{3,4\}$, $\mathrm{ad}(h) c_{12} = 0$ (massless!), whereas pairs on $\{1,4\}\&\{2,3\}$ or all 6 pairs give nonzero mass mixing.
- **P2 (Fusion & reverse decay):** On resonance $E \approx M_{c_{12}}$, colliding $e^-[1] + \mu^+[2]$ forms $c_{12}$ and converts amplitude into $\nu_e[1] + \bar\nu_\mu[2]$. A prepared $c_{12}$ at rest with $M_{c_{12}} > m_e + m_\mu$ decays into both $e^- \mu^+$ and $\nu_e \bar\nu_\mu$.
- **P3 ($\mu \to e\gamma$):** Tree-level photon emission preserves copy, so tree-level $\mu \to e\gamma$ is zero; however $\mu^- \to e^- + c_{21}$ (if light), $c_{12}$-mediated $\mu \to 3e$, and 1-loop $\mu \to e\gamma$ are allowed unless $M_{c_{ij}} \gg m_\mu$.

## Results (`sims/batch7/ElectronMeetsOtherCopy/run.py`, `results.json`)
- **$c_{12}$ exact properties:** `root = (0,0,0,0,0,0,-1,0)` ($-\alpha_7$), `kind = room_carrier`, $Q = 2T_3 = Y = B-L = 0$, `colour = [0, 0]`, $N(e_L[1], -e_L[2]) = -1$, $N(\nu_L[1], -\nu_L[2]) = -1$.
- **$\mathrm{ad}(h)$ norm on $c_{12}$:** `0.0` for `pair0_{12,34}`, `0.25` for `pair2_{14,23}`, `0.3864` for generic 6 pairs.
- **Resonant collision ($E = 1.0186$, $M_{c_{12}} = 1.03$, $g = 0.12$):** `peak_c12_weight = 0.07035`, `outgoing_nu_numu_from_c12 = 0.00709` (`norm_err = 5.55e-16`).
- **Reverse decay from rest ($M_{c_{12}} = 0.80 > 0.60$, $g = 0.10$):** Over $t = 1, 5, 10, 15, 20$, $P_{c_{12}}$ decays monotonically `0.9801 -> 0.9056 -> 0.8197 -> 0.7295 -> 0.6546`, producing `P_{e mu} = 0.1808` and `P_{nu numu} = 0.1646` (`norm_err = 0.0`).

## Slips and fixes
- None; first run clean.

## Limits
- Exploration only (lead, not a result).
- Uses typed-in $m_e, m_\mu, M_{c_{12}}$ and active-channel truncation (`e-, mu+, nu, numu_bar, c12`).
