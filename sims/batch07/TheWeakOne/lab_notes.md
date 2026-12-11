# C3 `TheWeakOne`: lab notes

## Searched first
- `.venv/bin/python scripts/registry.py find "weak exchange W neutrino right-handed"` and `"W root inert e^c"`: 0 records.
- `.venv/bin/python scripts/seen.py "e_L + n_2 = nu_L"`: 2 lines (`CRY-945` / `MAP.md`).
- `.venv/bin/python scripts/seen.py "W boson exchange chiral"`: 0 lines holding most words.
- Free name check (`ls`): `sims/batch7/TheWeakOne` and `notes/batch7/TheWeakOne.md` did not exist.

## What is tested and why
Simulate $e_L[1] + \nu_L[1] \to \nu_L[1] + e_L[1]$ via the $W = \pm n_2$ root in $\mathcal{F}_2 \oplus \mathcal{F}_3$ ($N = 40, P = 0, M_W = 0.40, q_0 = 0.6$):
1. Left-handed approaching spin-singlet collision ($e_L$ moving $+x$ on spin-up $L$, $\nu_L$ moving $-x$ on spin-down $L$) at $m_e = m_\nu = 0$ ($g = 0.06, 0.12$) and $m_e = 0.25, m_\nu = 0$ ($g = 0.12$).
2. Right-handed control ($e_R, \nu_R$ on $R$-wires where $N(\pm e^c, \pm n_2) = N(\pm \nu^c, \pm n_2) = 0$) at $m_e = 0$ and at $m_e = 0.25$ ($q_0 = 0.6, 1.0$).

## Predictions (written BEFORE running)
- **P1 (Left-handed label flip in flight):** Intermediate $\mathcal{F}_3(W)$ populates and converts incoming $(e_L, \nu_L)$ into outgoing transmitted $(\nu_L, e_L)$ (right-moving $\nu_L$, left-moving $e_L$).
- **P2 (Right-handed inert control):** At $m_e = m_\nu = 0$, right-handed $(e_R, \nu_R)$ passes through completely untouched ($P_{\text{flip}} = 0$, $\mathcal{F}_3(W) = 0$ up to tiny Gaussian $q$-tail). With $m_e = 0.25$ turned on, $e_R$ mixes with $e_L$ by $f_L = \frac{1}{2}(1 - v_g/c)$, while $\nu_R$ ($m_\nu = 0$) stays inert so full $\nu_L$ transfer remains blocked.

## Results (`sims/batch7/TheWeakOne/run.py`, `results.json`)
- `L_massless_g0.06`: `f_L_initial = 1.000`, `F3_W_peak = 0.2790`, `P_flipped_nu_e = 2.679e-4` (`98.60%` transmitted forward), `norm_err = 0.0`.
- `L_massless_g0.12`: `f_L_initial = 1.000`, `F3_W_peak = 0.7692`, `P_flipped_nu_e = 2.731e-3` (`98.58%` transmitted forward), `norm_err = 0.0`.
- `R_massless_g0.12_control`: `f_L_initial = 5.81e-10` (wrap tail), `F3_W_peak = 4.48e-10`, **`P_flipped_nu_e = 8.22e-13`**, `P_unflipped = 0.99999999955` (`norm_err = 1.11e-16`).
- `L_massive_m0.25_q0.6_g0.12`: `f_L_initial = 0.9517`, `F3_W_peak = 0.7450`, `P_flipped_nu_e = 2.672e-3` (`98.08%` transmitted).
- `R_massive_m0.25_q0.6_g0.12`: `f_L_initial = 0.0483`, `F3_W_peak = 0.0697` (mass-induced $e_R \to e_L \to \nu_L + W^-$), `P_flipped_nu_e = 2.54e-13` (blocked because $\nu_R$ has $m_\nu=0$).
- `R_massive_m0.25_q1.0_g0.12`: `f_L_initial = 0.0222`, `F3_W_peak = 0.0157`, `P_flipped_nu_e = 2.68e-25`.

## Slips and fixes
- First draft of `run.py` put the left-moving $\nu_L$ on the same spin-up $U_2$ block as $e_L$, which placed left-moving $\nu$ on $w=1$ ($R$-wire) instead of $w=0$ ($L$-wire), blocking $L$ scattering and giving false $W$ emission in the $R$ control. Rebuilt using the exact spin-singlet $L/R$ kinematics of the 16-wire 1D walk (`WeakF23FixedP`: leg 1 spin-up `Qm`, leg 2 spin-down `Qp`); second run confirmed `P_flipped = 2.73e-3` for `L` vs `8.22e-13` for `R` (`3.3e9` suppression).

## Limits
- Exploration only (lead, not a result).
- Uses $M_W = 0.40$ typed in (A3 gives nonzero $W$ mass, exact value depends on $h$), $m_\nu = 0$, and active-channel truncation (`e, nu, W+, W-`).
