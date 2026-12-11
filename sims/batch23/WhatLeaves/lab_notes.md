# Lab Notes — E4 `WhatLeaves`

- **Ran before 7 Dec stop/update:** An initial `L = 320` run included a `WaitWire` variant. After the 7 Dec update, `WaitWire` was removed entirely and replaced by `[two-rule comparison]` `Static U_queue (L=600)` and `Static vs Forming Dynamic H_queue(t) (L=280)`.
- **Searched first:** Same Part E searches (`CRY-113`, `CRY-445`, `CRY-1311`, `CRY-1366`).
- **Tested & Predicted:**
  - Measure far outward number flux `jN` and energy flux `jE` in `|0_flat>` for (i) static `U_queue` (`L=600, t=0..320`, far window `[70, 90]`) and static `H_queue` (`L=280, t=0..180`, `[50, 75]`), vs (ii) dynamically forming `H_queue(t)` (`N(x, 0)=1` ramping via `tanh(t/60)` to `N_target`).
  - Predicted: static profiles emit a `t = 0` quench transient that decays toward `0` once it passes the far window, whereas a forming limit emits a growing flux during collapse.
- **Results:**
  - `Static H_queue (L=280)`: `Dirac jE` peaks at `+2.7035e-2` (`t = 100`) as the `t = 0` quench passes `[50, 75]`, then drops sharply to `+2.2291e-3` by `t = 163` (`all_k` `jE` stays `O(1e-5)`).
  - `Forming Dynamic H_queue(t) (L=280)`: `Dirac jE` starts at `-1.5e-10` and ramps monotonically during formation to `+2.4056e-2` at `t = 180` (`Late mean = +2.3403e-2`), with inward number pull `jN = -5.9398e-2`.
  - `Static U_queue (L=600)`: quench front arrives at `[70, 90]` around `t = 130` and reaches `+2.7919e-2` at `t = 272` (still crossing `[70, 90]` at `t = 320` due to `scale = 2` speed `0.5`).
- **Slips & Limits:** Both `U_queue` and `H_queue(t)` are `[two-rule comparison]` backgrounds; sustained steady Hawking radiation after collapse stops was not run past `t = 180`.
