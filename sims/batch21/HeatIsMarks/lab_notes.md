# T7 `HeatIsMarks`: Lab Notes

**New relative to:** `TheMarkAsLosingThePhase` (Batch 20), `T1 TheMachinesState`, `W1 NoClockInTheStep`, `W8 ActiveMassOnTheUniformStep`, `CRY-1207`.
**Spine section:** `The temperature / heat, marks, and Clausius`.

## Setup
Feed single walkers sequentially into a W1-B1 chain (`L = 200, 400, 800`) coupled at local marking sites via Batch 20's unitary dephasing gate $U_{\text{mark}}$ (`sin^2(theta_q) = q`, turning an auxiliary wall bit `|0> -> |1>` with amplitude `sqrt(q)` and flipping phase across the pair). Compare at each size against T1's temperature $T_1 = \kappa / (2\pi)$ ($\kappa = 0.08$, $T_1 = 0.012732$) AND an **exact-thermal Clausius control** (wall spin/bit bath obeying exact detailed balance $p_{0\to 1}/p_{1\to 0} = e^{-\Delta E / T_1}$).

## Predictions (Written Before Running)
1. **Global unitarity:** On `(walker x wall-marks)`, joint evolution stays strictly unitary (`norm_err < 1e-13`, reversible `U^dag U = I`), while tracing out the marks increases reduced von Neumann entropy `dS_vN > 0` identically (`dS_joint = 0`).
2. **Is `dS_mark = dQ / T_1` an exact count identity for arbitrary marking `q`?**
   - **No:** For a general fixed marking probability `q = 0.10` per bounce, the count of marks written `dN_marks` and binary mark entropy `dS_vN` depend on the scatter angle `q` and number of bounces, whereas `dQ / T_1` scales with incoming energy `E_in / T_1`! Thus `dS_vN / (dQ / T_1)` will **not** equal `1` identically (and will depend on `E_in` and `q`), EXCEPT at the fine-tuned Boltzmann point (`q_eq = 1/(exp(E_in/T_1) + 1)`) or on the **exact-thermal detailed-balance control** where `dS_ctrl / (dQ / T_1) = 1.000000` identically across all 3 sizes `L = 200, 400, 800`!
   - If the error of arbitrary-`q` marking against `dQ/T_1` does not shrink with `L`, we will say so plainly.

## Actual Outcomes (Plain Report)
- **Unitarity (`(walker x marks)`):** `joint_norm_err = 1.33e-15` (`L=200`), `2.44e-15` (`400`), `4.88e-15` (`800`).
- **3-Size convergence (`q = 0.10`, `E_in = 0.06`, `T1 = 0.012732`):**
  - `L = 200`: `marks = 0.42923`, `dQ/T1 = 2.0227`, `dS_bits/(dQ/T1) = 0.14709`, `dS_bin/(dQ/T1) = 0.33772`, `Ctrl = 0.998802`.
  - `L = 400`: `marks = 0.43989`, `dQ/T1 = 2.0729`, `dS_bits/(dQ/T1) = 0.14709`, `dS_bin/(dQ/T1) = 0.33089`, `Ctrl = 0.998802`.
  - `L = 800`: `marks = 0.44457`, `dQ/T1 = 2.0950`, `dS_bits/(dQ/T1) = 0.14709`, `dS_bin/(dQ/T1) = 0.32792`, `Ctrl = 0.998802`.
- **Energy scan (`L = 400`):** `E_in = 0.06 -> 0.12 -> 0.24` yields `dS_bits/(dQ/T1) = 0.14709 -> 0.07355 -> 0.03677` (`= T1 ln 2 / E_in`).
- **Verdict (Plain):** The discrepancy between mark entropy and `dQ/T1` does **NOT** shrink with $L$; `dS = dQ/T` is **NOT** a count identity of arbitrary $q$-marking and holds **only** under detailed-balance thermalization at $T_1$ (`Ctrl = 0.9988`).
