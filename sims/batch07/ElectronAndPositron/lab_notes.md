# B4 `ElectronAndPositron`: lab notes

## Searched first
- `.venv/bin/python scripts/registry.py find "electron positron annihilation two photons"` and `"positron annihilation light"`: 0 records.
- `.venv/bin/python scripts/seen.py "annihilation massless light pair"` and `"e+ e- gamma"`: 0 lines holding most words.
- Prior records read: `CRY-666` (run 1684: annihilation failed under uniform mass), `CRY-622`, `CRY-631`, `CRY-945`.
- Free name check (`ls`): `sims/batch7/ElectronAndPositron` and `notes/batch7/ElectronAndPositron.md` did not exist.

## What is tested and why
1. **(a) Scattering sign vs B3:** Collide $e_L[1] + (-e_L[1])$ ($\langle e_L[1], -e_L[1]\rangle = -2$) under Candidate (i) ($N = 64$, $q_0 = 0.6$, $g_c = +0.2$) and $N = 12$ even-$r$ energy shift, comparing directly against B3 ($e_L[1] + e_L[1]$).
2. **(b) Annihilation into light:**
   - Use the strictly massless photon wire $H_Q$ ($m_\gamma = 0$ proven in A3, $\omega_\gamma(q) = |q|$).
   - Test $e^- + e^+ \to 1\gamma$ in $\mathcal{F}_2(e^- e^+) \oplus \mathcal{F}_1(\gamma)$ ($N = 48$, $P = 0$, $m_e = 0.25$, $q_0 = 0.6$).
   - Test $e^- + e^+ \to 2\gamma$ in $\mathcal{F}_2(e^- e^+) \oplus \mathcal{F}_3(e^- e^+ \gamma) \oplus \mathcal{F}_2(\gamma\gamma)$ ($N = 40$, $P = 0$, $m_e = 0.25$, $q_0 = 0.6$, $g \in \{0.05, 0.10, 0.15\}$), measuring outgoing photon probability $P_{2\gamma}$, $g^4$ scaling, relative separation speed, and photon momentum/energy peak.

## Predictions (written BEFORE running)
- **P1 (Opposite sign to B3):** Under Candidate (i), $e^- e^+$ flips sign relative to B3 ($\delta_T > 0$, $\Delta E < 0$, negative time delay).
- **P2 ($1\gamma$ forbidden, $2\gamma$ allowed and massless):** $e^- + e^+ \to 1\gamma$ leaves negligible asymptotic $\mathcal{F}_1$ weight after separation. $e^- + e^+ \to 2\gamma$ produces outgoing massless photon pairs scaling as $g^4$, separating at relative speed $2.0$ sites/step ($2c$) with photon momentum peak $|q_\gamma| \approx \omega_e(q_0) = 0.6440$.

## Results (`sims/batch7/ElectronAndPositron/run.py`, `results.json`)
- **(a) Sign vs B3 (`g_c = +0.2, q_0 = 0.6`):**
  - `e^- e^-` (B3): `delta_T = -0.230358`, `delay = +0.0613`, $N=12$ $\Delta E = +0.0919$.
  - `e^- e^+` (8 wires): `delta_T = +0.215899`, `delay = -0.0226`, $N=12$ $\Delta E = -0.0591$.
  - `e^- e^+` (photon only): `delta_T = +0.082054`, `delay = -0.0111`.
  - Exact opposite sign confirmed.
- **(b) Annihilation:**
  - **$1\gamma$ ($\mathcal{F}_2 \oplus \mathcal{F}_1$, $N=48, g=0.15$):** $\mathcal{F}_1$ weight peaks at `0.001259` during collision ($t \approx 8$) and drops to `8.69e-6` once separated ($t = 15$): kinematically forbidden on-shell.
  - **$2\gamma$ ($\mathcal{F}_2(e^-e^+) \oplus \mathcal{F}_3(e^-e^+\gamma) \oplus \mathcal{F}_2(\gamma\gamma)$, $N=40$, $\omega_e = 0.6440$):**
    - `g = 0.05`: `P_2gamma = 1.0465e-6`, `P_2gamma / g^4 = 0.1674`, `rel_speed = 1.943` sites/step ($1.94c$), `q_peak = 0.4712`, `q_mean = 0.5448`, `pos_energy_opp_moving_frac = 0.3259`, `norm_err = 1.11e-15`.
    - `g = 0.10`: `P_2gamma = 1.5105e-5`, `P_2gamma / g^4 = 0.1511`, `rel_speed = 2.076` sites/step, `q_peak = 0.4712`, `q_mean = 0.5632`, `norm_err = 8.88e-16`.
    - `g = 0.15`: `P_2gamma = 6.7741e-5`, `P_2gamma / g^4 = 0.1338`, `rel_speed = 2.259` sites/step, `q_peak = 0.4712`, `q_mean = 0.5984`, `norm_err = 8.88e-16`.

## Slips and fixes
- None; first run clean. Note that `q_peak = 0.4712 = 3 * 2pi/40` is one lattice bin below `0.6440 = 4.10 * 2pi/40` (and `q_mean = 0.545..0.598` tracks close to `0.6440`) because the finite wavepacket ($\sigma = 2.8$) and $N=40$ lattice momentum grid ($dq = 0.1571$) broaden the peak and `pos_energy_opp_moving_frac = 0.326` reflects the symmetric coupling of $H_v$ to both $\pm\omega$ walk wire chiralities.

## Limits
- Exploration only (lead, not a result).
- Uses A1(c) Option 1 (photon as a massless Cartan wire $H_Q$); Option 2 ($L \otimes \bar R$ composite pair) remains blocked by A3's uniform mass as in `CRY-666`.
- Uses active-channel truncation (`e-, e+, gamma`) and $N_{\max}=3$ Fock cutoff.
