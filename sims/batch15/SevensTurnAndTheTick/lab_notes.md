# Lab notes — B4 `SevensTurnAndTheTick`

**Date:** 2026-12-04  
**Question:** Relationship between `E_7`'s turn `W_7` (order 12; clocks 2, 3, 4) and `E_8`'s tick `W` (order 30; clocks 2, 3, 5): (a) `<W, W_7>`, `W W_7`, `[W, W_7]`, and the `3 × 3` clock table; (b) order-60 elements vs lifted tick's Weyl image; (c) `W_7`-rings & closing-root bits on the 81-root chiral set and action of `W`; (d) `W_7^4` vs `W_7^3` inside a 12-ring of matter roots; (e) `H_7` + Reading B.

**Searches run first:**
1. `scripts/registry.py find W7 clock group order 60` -> `CRY-1108`, `CRY-1144`, `CRY-1154` (WhatBreaksTheClockOfFive: `W_7 W^5` has order 12, `W_7^4` commutes with `W^5`), `CRY-1164`.
2. `scripts/seen.py braid W7 W5 day lift` -> no full `<W, W_7>` or lifted-tick comparison on the 81 roots recorded.

**Pre-registered predictions (before running):**
1. `<W, W_7>` grows huge and hits the `5,000,000` cap (or spans `W(E_8)`), while `W W_7` and `[W, W_7]` have moderate orders (`≤ 60`). In the `3 × 3` clock table, same-order pairs (`W^15` & `W_7^6`, `W^10` & `W_7^4`) do not commute (`W^10` and `W_7^4` may braid), and `W^15` with `W_7^6` generates a dihedral group.
2. There exist products of `W` and `W_7` powers of order `60`, distinct in cycle type / characteristic polynomial from the lifted E12 tick's Weyl projection (which projects to `W` of order `30` on `E_8`, wait: let's check both `E_{12}` and `E_8`!).
3. Under `W_7` alone, the 81 roots (`48 + 30 + 3`) split into rings of lengths dividing `12` (`12, 6, 4, 3`), `W` does NOT preserve `set81` tick-by-tick, and `W^5` (`k = 5`) returns `set81` to itself (since `set81` was built from `<W_7, W^5>` orbits!).
4. Inside a 12-ring of `set81`, `W_7^4` (3 positions) cycles the three copies of the same `(kind, T_3, colour)` or shifts colour while keeping kind/generation, whereas `W_7^3` (4 positions) mixes distinct particle kinds (`Q ↔ d^c` etc.).
5. `H_7` with Reading B mirrors `W_7`'s orbit sizes `{3, 3, 3, 3, 16, 16, 30, 30, 40, 48, 48}` (or conjugates via `g8`?).
