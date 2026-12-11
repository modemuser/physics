# Lab Notes: A3 — The three roots of a mass term as one object

## Searched first
- `.venv/bin/python -B scripts/registry.py find "A2" "plane" "triple" "a + b + h"` -> `CRY-1622`, `CRY-1626`, `CRY-1664`, `CRY-1693`.
- `.venv/bin/python -B scripts/seen.py "mass term"` -> `CRY-1114`, `CRY-1622`, `CRY-1626`.

## Tested and predicted
For all 180 mass triples `a + b + h = 0` (`30 e, 90 d, 60 u`), computed exact `W`-action on the `A_2` plane `Π = span(a, b)`: rank of `Π + W(Π)`, return ticks `t` with `W^t(Π) = Π`, exact `G_t = [[⟨a, W^t a⟩, ⟨a, W^t b⟩], [⟨b, W^t a⟩, ⟨b, W^t b⟩]]`, `det(M_t) = det(G_t)/3 = cos θ_1 cos θ_2`, `tr(M_t) = (⟨a,W^ta⟩+⟨b,W^tb⟩+⟨h,W^th⟩)/3`, skew part `skew_1 = ⟨a, Wb⟩ - ⟨b, Wa⟩`, `tr(M_1^T M_1)`, and day sums `Σ det(M_t)`, `Σ tr(M_t)`. Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Predictions 1, 2, 5 (Confirmed):** `Π` is an `A_2` plane (`area √3`), `W(Π) ≠ Π` (rank of `Π + W(Π)` is `3` for 10 triples of `e`, `4` for the other 20 of `e` and all 90 of `d` and 60 of `u`), and `f_a + f_b + f_h = 0` identically (`(3,-6,3)` for `e`, `(-1,-2,3)` for `d`, `(-1,4,-3)` for `u`).
- **Predictions 3 & 4 (Confirmed, with crisp detail):**
  - On `h = {4, X}`, `skew_1 = ⟨a, W b⟩ - ⟨b, W a⟩` takes **three** values `(-1, 0, +1)` across the 3 generations `(1,2;3), (1,3;2), (2,3;1)` in BOTH `e` and `d`!
  - However, `(-1)` and `(+1)` are mirror-conjugate under reversing the ring (`1 ↔ 3` around `2` and `{4, X}`), so unsigned geometric invariants (`det_1`, `tr_1`, `tr(M_1^T M_1)`, principal angles `cos^2 θ_i`, `sum_det`, `sum_tr`) take **only 2 values** across the 3 generations (`((1,2),3)` and `((2,3),1)` tie at `det_1=0, tr_1=1/3, cos^2={0,4/9}, sum_det=4` in `e`; and in `d`, `det_1=0, tr_1=-1/3, cos^2={0,4/9}, sum_det=4` vs `det_1=0, tr_1=-2/3, sum_det=0`).
  - Across ALL 30 triples of `e`, there are 5 classes (split into `10 + 10 + 10` by unsigned invariants: `rk=3, ret=(0,10,20)` for `{13;4;2X}` etc., `det_1=-1/3, tr_1=-1/3` vs `0` vs `1/3`); across 90 of `d`, 6 classes (`3` unsigned); across 60 of `u`, 4 classes (`2` unsigned).

## Slips and limits
`ret = (0, 10, 20)` for `e` means `W^{10}(Π) = Π` for EVERY lepton mass triple (because `e` triples have no `P_3` colour component, and `W^{10}` acts on `P_3` only — fixing `P_1, P_2, P_5`!). Standard order only.
