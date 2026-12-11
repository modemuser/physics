# A5 `WhatIsConserved`: lab notes

## Searched first
- `.venv/bin/python scripts/registry.py find "conserved charges Higgs background T3 hypercharge"` and `"electric charge survives"`: 0 records.
- `.venv/bin/python scripts/seen.py "commutes with mass background"` and `"Cartan conserved Higgs"`: 0 lines holding most words.
- Prior records read: `CRY-827`, `CRY-824`, `CRY-812`, `CRY-945`.
- Free name check (`ls`): `sims/batch7/WhatIsConserved` and `notes/batch7/WhatIsConserved.md` did not exist.

## What is tested and why
Audit all conserved quantities of the full hinge rule (free walk step $U_0$, A3 mass coupling $\exp(-i X_h)$, and E8-bracket meetings):
1. Total norm ($L^2$ unitarity).
2. All 8 Cartan charges under $U_0$ and under E8-bracket meetings.
3. Surviving Cartan charges under the A3 Higgs background $h$ (1 pair, 3 pairs, and all 6 neutral Higgs root pairs $\mathcal{H}_0$) and explicit commutators on the 1024-dim matter walk step $W_h = \exp(-i X_h) U_0$.

## Predictions (written BEFORE running)
- **P1 (Norm & bracket):** Norm is conserved to $\le 10^{-14}$. All 8 Cartan charges are conserved identically (`0` violation) by $U_0$ and by every E8-bracket meeting.
- **P2 (Surviving charges under Higgs background):** All 12 neutral colourless Higgs roots in $\mathcal{H}_0$ are orthogonal to $Q$, colour ($N_1, N_3$), and $B-L$, while having nonzero pairing $\pm 1/2$ with $T_3$ and $Y$. $\mathrm{rank}(\mathcal{H}_0) = 4$, so for a generic background on all 6 pairs the exact conserved Cartan subalgebra has dimension **4**, spanned by $\{Q, N_1, N_3, B - L\}$.
- **P3 (Walk commutators):** On the 1024-dim matter walk step $W_h$, $Q$, $N_1$, $N_3$, and $B-L$ commute to $\le 10^{-14}$, whereas $T_3$ and $Y$ fail to commute with $O(1)$ norm.

## Results (`sims/batch7/WhatIsConserved/run.py`, `results.json`)
- **E8-bracket exact charge conservation:** Across all $240 \times 240$ pairs and all 8 Cartan charges, max violation $= 0$ (exact).
- **Higgs background $\mathcal{H}_0$ exact orthogonal subspace:**
  - `1 pair`: rank `1`, conserved Cartan dim `7`.
  - `3 pairs`: rank `3`, conserved Cartan dim `5`.
  - `all 6 pairs (12 roots)`: rank `4`, conserved Cartan dim `4`.
  - Pairings across all 12 roots of $\mathcal{H}_0$: `Q: ["0"]`, `col1: ["0"]`, `col3: ["0"]`, `BL: ["0"]`, `T3: ["-1/2", "1/2"]`, `Y: ["-1/2", "1/2"]`.
  - `conserved_4_basis_rank = 4`, `conserved_4_orth_to_all_H0 = True`: $\{Q, N_1, N_3, B-L\}$ spans the exact 4-dim conserved Cartan subalgebra.
- **1024-dim matter walk step $W_h = \exp(-i X_h) U_0$:**
  - Norm error `0.0`.
  - Commutators `[W_h, O]`: `Q = 0.0`, `col1 = 0.0`, `col3 = 0.0`, `BL = 0.0`, `T3 = 0.171321`, `Y = 0.171321`, `room_0 = 0.294393`.
  - Counterexample on $e_L[1]$ (L wire 0): $Q$ stays `-1.0 -> -1.0`, while $T_3$ changes `-0.5 -> -0.272189` ($\Delta T_3 = +0.227811$).

## Slips and fixes
- **Failed initial assumption / slip:** First run used `tower/charges.py`'s `bl3 = 3 v[4] - 2 v[3]`, which failed (`BL` took values `{-1, 0, +1}` on $\mathcal{H}_0$, and `[W_h, BL] = 0.3048`). Checking `Physics/Matter/MassKeepsCharge.lean` and solving directly over $M_+ \cup \text{SU}(4)$ revealed that `charges.bl3` is for storey 5 ($v_5=0$) only, whereas the true `SO(10)` $B - L$ across all four copies is $v_5 - \frac{2}{3} v_3$, corresponding to Cartan vector `(-2/3, -1, -4/3, -2, -1, 0, 0, 0)`. Fixed `BLv` in `lib_hinge.py`; second run confirmed `BL = 0` on all 12 neutral Higgs roots and `[W_h, BL] = 0.0`.

## Limits
- Exploration only (lead, not a result).
- Walk commutator test covers the 1024-dim matter sector; non-matter mixing (e.g. $Z \leftrightarrow$ room) lives in the 120-dim non-matter sector analysed in A3.
