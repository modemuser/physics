# Lab Notes: A4 — Zamolodchikov's eight masses against the five

## Searched first
- `.venv/bin/python -B scripts/registry.py find Zamolodchikov Perron-Frobenius height orders` -> `CRY-563`, `CRY-568`, `CRY-571`, `CRY-890`.
- `.venv/bin/python -B scripts/seen.py "Perron-Frobenius" "marks"` -> `CRY-568`, `CRY-691`, `sims/run1707/lab_notes.md`.

## Tested and predicted
Exact eigenvalues/eigenvector of `CARTAN` (`v_PF`), `CRY-568`'s `M^2 = 30 - Σ n_i s_i`, minimal polynomials over `ℚ` of all 8 Zamolodchikov ratios, products of `v_PF` and `THETA` with `χ_k`, `b`, and `P1, P2, P3, P5`, and comparison with `ℚ(√5)` ring-of-five amplitude ratios (`CRY-1556`). Predictions saved in `predictions.md` before `run.py`.

## Results (`out.txt`)
- **Prediction 1 (Confirmed):** `v_PF` eigenvalues match `2 - 2 cos(m π/30)` (`m ∈ {1,7,11,13,17,19,23,29}`), and `CRY-568` `M^2` reproduces `[1, 1.61803399, 1.98904379, 2.40486717, 2.9562952, 3.21834046, 3.89115682, 4.78338612]`. Minimal polynomial degrees over `ℚ` of the 8 ratios are `1, 2, 8, 8, 4, 8, 8, 4` — so ONLY `m_1 = 1` and `m_2 = (1+√5)/2` belong to `ℚ(√5)`.
- **Prediction 2 (Confirmed):** All projections `||P_j v_PF||_C^2` are nonzero (`0.168637, 0.149790, 0.274315, 0.407259` for `P1, P2, P3, P5`), and `<v_PF, χ_k>_C` are all distinct negative numbers (`-0.4432, -0.2379, -0.0596, -0.8654, -0.6430`). `THETA = (2,3,4,6,5,4,3,2)` is a `Qbar` root (`f = 1`) meeting `χ_4` with `-1` (`[0, 0, 0, -1, 0]`) and projections `(1/30, 1/2, 2/3, 4/5)`. (Also checked Dynkin-weighted `C^{-1} THETA`.)
- **Prediction 3 (Refined / Slip caught in `CRY-1556`):** Computed directly from the DFT in `A5`, the ring-of-five amplitude ratios `a_{max}/a_{min}` are: `1` for `e^c, u^c, Q` (`|f| ∈ {6, 4, 1}`, where `a_{5,1} = a_{5,2} = 2/5`), `(3 + √5)/2 = φ^2` for `d^c, L` (`|f| ∈ {2, 3}`, where `{a_{5,1}, a_{5,2}} = {(√5 ± 1)/5}` and `√(a_max/a_min) = φ`), and `√((5+√5)/(5-√5)) = (1+√5)/2 = φ` for the 20 movers (`f = 0`, where `a_{5,k}^2 = (10 ± 2√5)/25`). Thus the movers' amplitude ratio reproduces Zamolodchikov's `m_2/m_1 = φ` directly (while `d^c, L` give `φ^2` as amplitude ratio and `φ` as `√(a_max/a_min)`), and `CRY-1556` / `paper/article.tex` line 227 slip in listing `|f| = 6` alongside `|f| = 2, 3` for `(√5 ± 1)/5`. None of `m_3..m_8` belongs to `ℚ(√5)`.

## Slips and limits
In `A4/run.py`, `M2_cry568` and `v_PF` match `CRY-568` numerically to machine precision; minimal polynomials and exact trig forms of `v_PF` are exact via `sympy`. Note `m_aff` on E9 has mark `1` on node `0` and `(2,3,4,6,5,4,3,2)` on nodes `1..8`, which restricts on E8 to `THETA`.
