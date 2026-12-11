# L1: The Storeys' Weyl Groups (Machine side, E8 only)

- **Searched first:** `.venv/bin/python scripts/registry.py find latch`, `find "storeys Weyl"`, `seen.py latch`, `seen.py "four renderings"`. Found `E8Storeys.lean` (`type_E1`..`type_E8`, `towerSet_card`), `sims/run1908/` (`CRY-1435`), `sims/run1909/`.
- **Tested:** Exact root counts and Weyl group structure/orders of storeys `E1`..`E8` in Bourbaki node order (`edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]`), both in Python (`run.py`) and in Lean (`Physics/Stack/TheStoreysWeylGroups.lean`).
- **Predictions (before running):**
  1. Storey root counts for `E0`..`E8`: `0, 2, 4, 8, 20, 40, 72, 126, 240`.
  2. Weyl group orders: `2, 4, 12, 120, 1920, 51840, 2903040, 696729600`.
  3. Orbit sizes of `α₆` under `W(E5)`, `α₇` under `W(E6)`, `α₈` under `W(E7)`, and `θ` under `W(E8)`: `16, 27, 56, 240`.
- **Results:** All three predictions held identically:
  - `E1 = A1` (`2` roots, `2` elements), `E2 = A1 × A1` (`E8 0 1 = 0`, `s₀ s₁ = s₁ s₀`, `4` roots, `4` elements), `E3 = A2 × A1` (`8` roots, `12` elements), `E4 = A4` (`20` roots, `120` elements), `E5 = D5` (`40` roots, `1920` elements), `E6` (`72`, `51840`), `E7` (`126`, `2903040`), `E8` (`240`, `696729600`).
  - Orbit sizes `16, 27, 56, 240`; for `E5`, `Stab_{W(E5)}(α₆) == W(E4)` verified exhaustively in Python (`120` elements).
- **Slips & limits:** In Lean, `E1..E4` are proved by full matrix closure enumeration; for `E5..E8` the orbit sizes (`16, 27, 56, 240`) and `W(E_{n-1}) ≤ Stab_{W(E_n)}(v)` are proved in Lean, while the reverse parabolic inclusion `Stab_{W(E_n)}(v) ≤ W(E_{n-1})` is standard Coxeter theory (checked exhaustively in Python only for `E5`).
