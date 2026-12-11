# Lab Notes: A9 — The 256 orders as a source of spread

## Searched first
- `.venv/bin/python -B scripts/registry.py find "256 orders" orbit fixed` -> `CRY-1615`, `CRY-1643`, `CRY-1560`, `CRY-1683`.
- `.venv/bin/python -B scripts/seen.py "128 distinct" "entries256"` -> `CRY-1576`, `CRY-1615`, `notes/batch26-draft-notes.md`.

## Tested and predicted
Over all 256 orders (`physics.tick.all_orders()`), computed for each of the 240 roots its order-relative `(kind_ord, f_ord, r_ord)` and grouped the 240 roots into exact distribution orbits. Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Predictions 1 & 2 (Confirmed):** There are `128` distinct `b_ord` (and `128` distinct 5-sets `χ_ord`), each shared by `2` orders. `Orbit 1` (`-θ`, `⟨r, θ⟩ = -2`) has `('Q', -1)` in ALL `256` orders; `Orbit 2` (`+θ`, `⟨r, θ⟩ = +2`) has `('Qbar', +1)` in ALL `256` orders (`100%` locked!). The remaining `238` roots split into `63` more signed orbits (sizes `2, 4, 6, 8, 12`), for **`65` signed orbits** total (`63` unsigned orbits). Wait: `Orbit 3` (size 2) visits only `('L', 3): 128, ('Lbar', -3): 128`! Notice that most other roots visit 4 to 14 distinct `(kind, f)` pairs across the 256 orders (even switching between `W`, `gluon`, `mover`, `e^c`, `Q`, `L`!).
- **Prediction 3 (Confirmed):** Generations CANNOT be classes of orders of one fixed root because different roots in a standard-order multiplet fall into completely different orbit sizes (`1, 2, 4, 6, 8, 12`) and visit wildly different mixtures of gauge and matter kinds.

## Slips and limits
Initial `classify_in_order` swapped `Q/d^c` vs `L/u^c` signs relative to `b = -Σ χ`; fixed to match `physics.labels.tick_frame_label` (`f = -6Y`) and verified against standard order (`TL[THETA].kind = Qbar, f = +1`).
