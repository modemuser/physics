# B3 `TwoElectrons`: lab notes

## Searched first
- `.venv/bin/python scripts/registry.py find "two electrons scatter repel phase delay"` and `"Coulomb scattering exchange"`: 0 records.
- `.venv/bin/python scripts/seen.py "repel attract scattering phase"` and `"phase shift time delay"`: 0 lines holding most words.
- Prior records read: `CRY-859` (run 1791, $i^2 = -1$ sign in electrostatic turn), `CRY-666` (run 1684, contact vertex).
- Free name check (`ls`): `sims/batch7/TwoElectrons` and `notes/batch7/TwoElectrons.md` did not exist.

## What is tested and why
Collide two approaching electrons on a 1D line (no Coulomb potential or external field put in!) using BOTH B2 rules in exact fixed-$P=0$ evolution:
1. **Candidate (i) (contact on $\mathcal{F}_2$, $N = 64$):** Compare `g_c > 0` vs `g_c < 0`, measuring reflection $R$, transmission $T$, transmitted phase shift $\delta_T = \arg\langle\phi_{\text{free}}|\phi_{\text{trans}}\rangle$, time delay $\Delta t$, and exact two-body energy shift $\Delta E$ on an $N = 12$ even-$r$ ring.
   - Controls: same-copy $e_L[1] + e_L[1]$ (distinguishable and antisymmetrized); different-copy $e_L[1] + e_L[2]$ ($\langle e_L[1], e_L[2]\rangle = 1$ vs $2$); $e_L[1] + \nu_L[1]$ (photon-only vs full 8-wire).
2. **Candidate (ii) (dynamical emission/absorption of traveling wire in $\mathcal{F}_2 \oplus \mathcal{F}_3$, $N = 40$, $g = 0.03, 0.08, 0.15$):** Test BOTH the full two-band walk wire (`walk_full`) and positive-energy-projected wire (`pos_energy_proj`), subtracting $2\delta_T(e_1\nu_1)$ to cancel single-particle self-energy dressing and comparing against $e^- e^+_t$ ($Q_2 = +1$).

## Predictions (written BEFORE running)
- **P1 (Candidate (i) sign & controls):** With $g_c > 0$ on $\langle e_L, e_L\rangle = +2$, contact scattering is repulsive ($\Delta E > 0$, $\delta_T < 0$, $R > 0$), flipping sign for $g_c < 0$. $e_L[1] + e_L[2]$ halves the coupling ($1$ vs $2$). $e_L[1] + \nu_L[1]$ gives **exact zero** under photon-only and nonzero under full 8-wire.
- **P2 (Candidate (ii) dynamical wire):** Positive-energy wire exchange via Hermitian $H_v$ has second-order attraction for like charges ($\delta_{T,\text{exch}} > 0$) and repulsion for unlike charges ($\delta_{T,\text{exch}} < 0$), opposite to Coulomb; on the full $\pm\omega$ walk wire, negative-energy wire branches cancel or mask the static exchange.
- **P3 (Control $e + \nu$):** Photon-only gives `0` 2-body exchange for $e_L + \nu_L$ (only leg-1 self-dressing of $e^-$).

## Results (`sims/batch7/TwoElectrons/run.py`, `results.json`)
- **Candidate (i) ($N = 64$, $q_0 = 0.6$, $m_e = 0.25$, free leak $R_{\text{free}} = 5.44\times 10^{-4}$):**
  - `e1 + e1` (8 wires, $g_c = +0.2$): `R = 0.004657`, `T = 0.992916`, `delta_T = -0.230358` rad, `delay = +0.0613` steps; $N=12$ exact even-$r$ energy shift $\Delta E = +0.0919$ (`1st order = +0.0667`).
  - `e1 + e1` (8 wires, $g_c = -0.2$): `R = 0.001456`, `delta_T = +0.215899` rad, `delay = -0.0226` steps; $N=12$ $\Delta E = -0.0591$ (`1st order = -0.0667`).
  - `e1 + e1` ($g_c = +0.4, q_0=0.6$): `R = 0.048646`, `delta_T = -0.490851` rad, `delay = +0.2258`.
  - Energy scan ($g_c = +0.2$): $q_0 = 0.3$ ($E = 0.776$): `R = 0.11556`, `delta_T = -0.3020`; $q_0 = 1.0$ ($E = 2.040$): `R = 0.000614`, `delta_T = -0.2109`.
  - Antisymmetrized `e1 + e1` ($g_c = +0.2, q_0=0.6$): `R = 0.49823`, `T = 0.49909`, `delta_T = -0.1897` (Pauli exchange baseline $R_{\text{free}} = 0.49824$).
  - Photon-only `e1 + e1` ($g_c = +0.2$): `R = 0.000900`, `delta_T = -0.08396` ($3/8$ of `-0.2304`).
  - Different-copy `e1 + e2` (8 wires, $g_c = +0.2$): `R = 0.001236`, `delta_T = -0.11250` (half coupling, $\langle e_1, e_2\rangle = 1$ vs $2$).
  - Control `e1 + nu1`: photon-only gives `delta_T = 0.0`, `delay = 0.0`, `R = 0.000544 == R_free` (exact zero); 8-wire gives `R = 0.001236`, `delta_T = -0.11250` ($\langle e_1, \nu_1\rangle = 1$).
- **Candidate (ii) ($N = 40$, $q_0 = 0.6$, $g = 0.03$, photon wire):**
  - `e1 + nu1` (pure leg-1 self-energy control): `delta_T = -0.003659` (`F3_weight = 0.0519`), so $2\,\delta_T(e_1\nu_1) = -0.007318$.
  - `pos_energy_proj`: `e1 + e1` has `delta_T = -0.004960` $\implies \delta_{T,\text{exch}} = +0.002358 > 0$ (**attractive**); `e1 + e+_t` has `delta_T = -0.009961` $\implies \delta_{T,\text{exch}} = -0.002643 < 0$ (**repulsive**).
  - `walk_full` ($\pm q$ wire): `e1 + e1` has `delta_T = -0.007500` ($\delta_{T,\text{exch}} = -0.000182$), `e1 + e+_t` has `delta_T = -0.007443` ($\delta_{T,\text{exch}} = -0.000125$) — $+q$ and $-q$ wire branches nearly cancel the 2-body phase shift ($13\times$ smaller, same sign).

## Slips and fixes
- First run of `small_ring_energy_shift_cand_i` initialized `psi_ref` on all $r \in \{0,\dots,11\}$; because $\Delta r \in \{0, \pm 2\}$, odd $r$ decouple from $r = 0$ and stay unshifted ($\Delta E = 0$). Fixed to even-$r$ states, yielding exact $\Delta E = +0.0919$ vs $-0.0591$.
- First Candidate (ii) run used $g = 0.15$ (`97.6%` $\mathcal{F}_3$ self-dressing); added weak-coupling $g = 0.03$ (`11%` $\mathcal{F}_3$) and `e1 + nu1` self-energy baseline to extract clean 2-body exchange shifts.

## Limits
- Exploration only (lead, not a result).
- Candidate (i) requires putting in the sign of $g_c > 0$ and has zero range ($x_1 = x_2$ only).
- Candidate (ii) with positive-energy Hermitian $1\leftrightarrow 2$ wire exchange produces like-charge **attraction**, not Coulomb repulsion (missing the negative-metric temporal $A_0$ / Gauss constraint of `CRY-859`); with the full $\pm q$ walk wire, the two branches largely cancel.
