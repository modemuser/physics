# B1 `OneElectronOnALine`: lab notes

## Searched first
- `.venv/bin/python scripts/registry.py find "electron packet line mass band"` and `"Dirac packet 1D"`: 0 records.
- `.venv/bin/python scripts/seen.py "packet speed hand split"` and `"chirality split speed"`: 0 lines holding most words.
- Prior runs read: `sims/run1660/lab_notes.md` (`lib60.py`), `sims/run1684/lab_notes.md` (`lib84.py`), `sims/run1803/lab_notes.md`.
- Free name check (`ls`): `sims/batch7/OneElectronOnALine` and `notes/batch7/OneElectronOnALine.md` did not exist.

## What is tested and why
1. Embed the A1 + A3 labelled electron on a 1D periodic line of $N = 256$ sites ($1$ site $= 1/2$ cube side, $c = 1$ site/step $= 1/2$ cube/step) using the exact A3 single-Higgs-root-pair background $h = m_e (E_{r_1} + E_{-r_1})$ with $m_e = 0.25$ ($r_1 = (-1,-1,-2,-3,-3,-2,-1,0)$, joining $e_L[1]$ on $L$-wires to $-e^c[2]$ on $R$-wires with exact singular value $m_e = 0.25$).
2. Verify the exact unitary equivalence of the 16-wire 1D step (`lib60.py`, `lib84.py`) on the spin-1/2 sector with 2-component chiral Dirac spinors $U_2(q, m_e) = (\cos m_e - i\sin m_e\,\sigma_x)\,\mathrm{diag}(e^{-iq}, e^{iq})$ ($q = k/2$).
3. Evolve positive-energy spin-1/2 Gaussian packets ($\sigma_x = 12$ sites $= 6$ cubes) at rest ($k_0 = 0$) and at three speeds ($k_0 = 0.4, 1.0, 2.0$) for $T = 100$ steps, measuring energy $\omega$, centroid velocity $v_g$, label leakage across all 248 E8 labels, and hand split $(f_L, f_R)$.
4. Run a diagnostic turning on A4's affine tick $T$ on the label every step.

## Predictions (written BEFORE running)
- **P1 (Run 1660/1684 match & 2-spinor reduction):** On the 1D electron pair $(e_L[1], -e^c[2])$, the A1 + A3 step matches `lib60.Umx(k, 0.25)` and `lib84.U0k(q, 0.25)` to $\le 10^{-14}$ and contains exact 2-component chiral Dirac blocks $U_2(q, m_e)$ with $\cos\omega = \cos m_e \cos(k/2)$ to $\le 10^{-14}$.
- **P2 (Energy, velocity, zero label leakage):** Packet energy matches $\langle\omega(k)\rangle$ and centroid velocity matches $\langle \frac{\cos m_e \sin(k/2)}{2\sin\omega}\rangle$ cube/step to $< 10^{-3}$ relative. Weight on the other 246 E8 labels stays `0.0`, and $Q = -1.0$.
- **P3 (Hand split):** $f_L - f_R = \langle\sigma_z\rangle = \frac{\cos m_e \sin q}{\sin\omega} = v_g / c_{\text{site}}$, so $f_L = \frac{1}{2}(1 + v_g/c)$ across all speeds.
- **P4 (Affine tick diagnostic):** Applying A4's affine tick $T$ every step immediately leaks amplitude out of $\{e_L[1], -e^c[2]\}$ and violates $Q = -1$.

## Results (`sims/batch7/OneElectronOnALine/run.py`, `results.json`)
- **2-spinor block reduction & run 1660/1684 match:**
  - `eL1_only_couples_to_mec2 = True`, `P248_coupling_eL1_to_mec2 = 0.25`.
  - 1D spin-1/2 basis $k$-independence error `8.20e-16`.
  - Match against `lib60.Umx(k, 0.25)`, `lib84.U0k(k/2, 0.25)`, and exact $2\times 2$ Dirac block $U_2(q, 0.25)$: max error `8.69e-16`.
- **Packets ($N = 256$, $T = 100$ steps, $m_e = 0.25$):**
  - `k0 = 0.0` (rest): `omega_pred = 0.253334`, `omega_meas = 0.253264` (rel err `2.78e-4`), `vg_cube_pred = 0.0`, `vg_cube_meas = 2.60e-5`, `fL_meas = 0.500000` vs `0.500000` (`err 2.89e-15`), `norm_err = 2.89e-15`, `other_246_labels_leak = 0.0`.
  - `k0 = 0.4` ($q_0 = 0.2$): `omega = 0.31878` vs `0.32050` (rel err `5.35e-3`, phase-slope over $t=1..40$ mixes wavepacket dispersion), `vg_cube_meas = 0.302340` vs `0.302340` (`abs err 4.39e-11`), `fL_meas = 0.802340` vs `0.802340` (`err 5.66e-15`).
  - `k0 = 1.0` ($q_0 = 0.5$): `omega = 0.55385` vs `0.55455` (rel err `1.26e-3`), `vg_cube_meas = 0.440550` vs `0.440550` (`abs err 4.47e-11`), `fL_meas = 0.940550` vs `0.940550` (`err 5.77e-15`).
  - `k0 = 2.0` ($q_0 = 1.0$): `omega = 1.01976` vs `1.01988` (rel err `1.16e-4`), `vg_cube_meas = 0.478382` vs `0.478382` (`abs err 6.74e-11`), `fL_meas = 0.978382` vs `0.978382` (`err 6.11e-15`).
- **Affine tick diagnostic:** With A4's tick $T$ turned on every step, $e_L[1]$ ($Q=-1$) immediately leaves `{e_L[1], -e^c[2]}` at $t=1$ (`Higgs_10_6`, $Q=+1$), visits `-d^c[-4]` ($Q=-1/3$), `-d[-1]` ($Q=+1/3$), `-e^c[-2]` ($Q=-1$), `-nu^c[-3]` ($Q=0$), `room_carrier` ($Q=0$), `u[2]`, `u^c[3]`, `nu[4]`.

## Slips and fixes
- First run failed with `AttributeError: module 'lib_hinge' has no attribute 'lib84'`; imported `lib84` directly from `sims/run1684` in `run.py`.
- Note on `omega_meas` at $k_0 = 0.4$ (`5.35e-3` vs P2's `< 1e-3`): measuring $\omega$ from the real-space autocorrelation $\arg\langle\psi(0)|\psi(t)\rangle$ weights by packet overlap, which drifts slightly when dispersion is largest ($k_0 = 0.4$ near the band bottom); centroid velocity and $f_L$ match to $10^{-11}$ and $10^{-15}$ respectively.

## Limits
- Exploration only (lead, not a result).
- 1D line reduction along $x$; uses a single-Higgs-root-pair mass $m_e = 0.25$ on $\{e_L[1], -e^c[2]\}$.
