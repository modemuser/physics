# A4 `TheFrameTicks`: lab notes

## Searched first
- `.venv/bin/python scripts/registry.py find "affine turn thirty ticks orbit electron"` and `"affine Coxeter day"`: 0 records.
- `.venv/bin/python scripts/seen.py "thirty ticks day orbit"` and `"light-front boost frame"`: 0 lines holding most words.
- Prior records read: `CRY-252`, `CRY-253`, `CRY-831`, `spine/day-of-thirty.md`, `spine/frames-stack.md`, `tower/stack.py`, `tower/days.py`.
- Free name check (`ls`): `sims/batch7/TheFrameTicks` and `notes/batch7/TheFrameTicks.md` did not exist.

## What is tested and why
1. Implement the affine E8 tick $T(\alpha + n\delta) = W\alpha + (n + \langle\alpha, \varphi\rangle)\delta$ in exact integer coordinates via the 9 reflections of `C9` (`tower/stack.py`), checking both the reverse order `[8,7,6,5,4,3,2,1,0]` (`s_8` applied first, `CRY-252`) and the bipartite order `[8, 0,3,5,7, 1,2,4,6]`.
2. **(a)** Follow $e_L[1]$, $-e_L[1]$, $e^c[1]$, $-e^c[1]$, $\nu_L[1]$, $u_L[1]$ tick by tick through one full day ($t = 0 \dots 30$), recording root, SM classification, charges $(Q, 2T_3, Y, B-L, \text{colour})$, and frame number $n(t)$, plus coil return period $30/\gcd(30, f)$.
3. **(b)** Check which labels are kept tick-by-tick, day-by-day, and on the 30-tick orbit average $\frac{1}{30}\sum_{t=0}^{29} W^t \alpha$.
4. **(c)** Compare the affine tick $T$ against one spatial step of the walk (`CRY-831`).

## Predictions (written BEFORE running)
- **P1 (Order 30 & coil periods):** $W^{30} = I$, $\langle b, b\rangle = 30$, and $f(\alpha) = \langle\alpha, b\rangle$ takes the 13 integer values $0, \pm 1, \dots, \pm 6$ with multiplicities $(28, 30, 30, 20, 15, 6, 5)$ (`CRY-053`). Under $T$, $e_L[1]$ visits non-electron roots (other charges, colours, mirrors, and non-matter multiplets) tick by tick.
- **P2 (Conserved labels & orbit average):** Neither electric charge $Q$, colour, $B-L$, nor copy is kept tick-by-tick; only $f(\alpha) = \langle\alpha, b\rangle$ is invariant at every tick. Day-by-day ($t \equiv 0 \pmod{30}$), all E8 charges return identically. On the 30-tick orbit average, $\frac{1}{30}\sum_{t=0}^{29} W^t\alpha = \frac{f(\alpha)}{30} b$, so orbit-averaged charges do NOT match $q_w(\alpha)$.
- **P3 (Tick vs walk step):** $T$ is NOT the spatial walk step: (i) $T$ scrambles the E8 root label at every tick whereas $U_0$ keeps the E8 label fixed; (ii) $T^{30}$ shifts 112 of the 240 roots by an odd frame number, whereas 30 steps on the E12 walk always shift the coordinate sum by an even number (`CRY-831`); (iii) $T^{30}$ on the web is a light-front coordinate shear, not motion through space.

## Results (`sims/batch7/TheFrameTicks/run.py`, `results.json`)
- **Invariants across both orders (reverse and bipartite):** $W^{30} = I$ (`True`), $|b|^2 = 30$, $f(\alpha) = \langle \alpha, b\rangle$ (`True`), histogram `{-6: 5, -5: 6, -4: 15, -3: 20, -2: 30, -1: 30, 0: 28, 1: 30, 2: 30, 3: 20, 4: 15, 5: 6, 6: 5}`, `112` roots with odd $f(\alpha)$ and `128` with even $f(\alpha)$.
- **(a) Reverse-order orbits:**
  - `e_L[1]`: $f = +3$, projection return period `10` ticks (`frames_on = +1`), visits in 10 ticks: `e[1] -> Higgs_10_6 -> -d^c[-4] -> -d[-1] -> -e^c[-2] -> -nu^c[-3] -> room_carrier -> u[2] -> u^c[3] -> nu[4] -> e[1]`.
  - `-e_L[1]`: $f = -3$, period `10`, `frames_on = -1`.
  - `e^c[1]`: $f = -2$, period `15`, `frames_on = -1`.
  - `-e^c[1]`: $f = +2$, period `15`, `frames_on = +1`.
  - `nu_L[1]`: $f = +6$, period `5`, `frames_on = +1`.
  - `u_L[1]`: $f = 0$, period `5`, `frames_on = 0`.
  - Bipartite order shifts which ring a root sits on (`e_L[1]` has $f=-3$, period `10`; `e^c[1]` has $f=+1$, period `30`; `nu_L[1]` has $f=0$, period `5`; `u_L[1]` has $f=-2$, period `15`).
- **(b) Conserved labels & orbit averages:**
  - Tick-by-tick: `Q`, `colour`, `B-L` are all `False` (scrambled at every tick); ONLY `f(alpha)` is `True`.
  - Day-by-day ($t = 30$): every root returns identically to its starting root (`day_return_identical_projection = True`), shifted by $f(\alpha)$ frames.
  - 30-tick orbit average: $\frac{1}{30}\sum_{t=0}^{29} W^t \alpha = \frac{f(\alpha)}{30} b$ holds identically (`True`) for all 6 probes in both orders. In reverse order, $Q_0 = -1$ on $e_L[1]$ averages to $-1/10$ (bipartite: $-2/5$); $Q_0 = 0$ on $\nu_L[1]$ averages to $-1/5$ (reverse order)!
- **(c) Tick vs walk step:** $T$ cannot be the spatial walk step: (i) $T$ mixes $e_L[1]$ across quarks, Higgs roots, room carriers, and mirror copies on a 10-tick ring, whereas $U_0$ keeps the E8 label fixed; (ii) $T^{30}$ shifts 112 of 240 roots by an odd frame number, whereas 30 E12 walk hops always shift the coordinate sum by an even number (`CRY-831`).

## Slips and fixes
- First run used `tower/charges.py`'s `bl3` (`3 v[4] - 2 v[3]`), which only matches $B-L$ at storey 5 ($v_5=0$) and printed `BL=0` for `e_L[1]`. Fixed `BLv` in `lib_hinge.py` to true `SO(10)` $B - L = v_5 - \frac{2}{3} v_3$; rerun prints `BL=-1` for `e_L[1]` and confirms `BL` still varies tick by tick (`kept['BL'] = False`).

## Limits
- Exploration only (lead, not a result).
- Only 2 of the 256 reflection orders were traced in full; `CRY-246` establishes $W^{30} = I$ and $|b|^2 = 30$ across all 256.
