# Predictions for Run 2009 (Multi-storey mirror nexus & RG check)

Closed BEFORE writing or running `sims/run2009/run.py`.

## Prior Searches
1. `.venv/bin/python scripts/registry.py find "mirror multi-storey class C"` -> 0 records.
2. `.venv/bin/python scripts/registry.py find "running quark M_Z Salem product"` -> 0 records.
3. `.venv/bin/python scripts/seen.py "mirror multi-storey"` -> 0 lines; `.venv/bin/python scripts/seen.py "M_Z running quark"` -> 0 lines.
4. Checked `SPINE-INDEX.md` (`HL-47: The turn above E8`, `HL-76: A mass joins left to right`, `HL-88: The stretch above the stack`), `CRY-330`, `CRY-1759` (`sims/run1997/lab_notes.md`), `CRY-1766` (`sims/run2004/lab_notes.md`), `CRY-1767` (`sims/run2003/lab_notes.md`, `sims/run2003/run.py`), `sims/run1987/lab_notes.md`, and `sims/run1875/run.py` (`MZ_MEM` common-scale reference).

## Pre-committed Reference Values (External to crystal; guide/test only)
- **PDG values (in repo):** `sims/run1926/pdg/*.json` (`d = 4.70`, `s = 92.9`, `b = 4186.0`; `u = 2.16`, `c = 1272.9`, `t = 172600`; `e = 0.51099895`, `mu = 105.6583755`, `tau = 1776.93` MeV).
- **Common-scale $M_Z$ values (in repo `sims/run1875/run.py:207`, Xing-Zhang-Zhou $\overline{\text{MS}}$ at $\mu = M_Z$, marked from memory there):**
  - Quarks at $M_Z$ (MeV): $u = 1.27$, $c = 619.0$, $t = 171700.0$; $d = 2.90$, $s = 55.0$, $b = 2890.0$.
  - Leptons at $M_Z$ (MeV, QED running): $e = 0.48657$, $\mu = 102.718$, $\tau = 1746.24$.
  - Ratios at $M_Z$: $s/d = 18.966$, $b/s = 52.545$, $b/d = 996.55$; $\mu/e = 211.11$, $\tau/\mu = 17.000$; $m_e/m_d = 0.16778$, $m_\mu/m_s = 1.8676$, $m_\tau/m_b = 0.60424$ (vs pole leptons: $0.17621, 1.9211, 0.61485$).
- **Tolerances (`run1987`):** `pred/meas` within factor `2.0` (`[0.5, 2.0]`) for all 3 leptons AND both within-kind generation ratios within factor `1.3` (`<= 1.3`).

## Predictions

### 1. Mirror-distance growth factors (order-free)
- **P1a (Order invariance & values):** All $\lambda_n$ ($n = 10..38$) are invariant across reflection orders `c`, `lit`, `bip`, governed by $(x - 1)\chi_{E_n}(x) = x^{n-2}(x^3 - x - 1) + (x^3 + x^2 - 1)$ (`CRY-330`). $\prod_{n=13}^N \lambda_n$ for $N = 13, 18, 25, 38$ will match `run1997`'s `1.2271, 4.88, 34.3, 1325`, while $\prod_{n=10}^N \lambda_n$ scales all four by the constant $\lambda_{10}\lambda_{11}\lambda_{12} \approx 1.72$, leaving all mirror-to-mirror ratios invariant.
- **P1b (Step ratios vs PDG guide):** Because $\lambda_n$ increases strictly toward $\rho \approx 1.324718$ and the gaps between `(E13, E18, E25, E38)` strictly widen ($5 < 7 < 13$), EVERY mirror-distance sequence ($\prod \lambda_n$, $(\prod \lambda_n)^2$, $\lambda_N^{N-12}$, $\lambda_N^{N-9}$, $\kappa_{\max}(N) \prod \lambda_n$) will have strictly increasing log-steps ($s_2 > s_1$). This agrees qualitatively with down quarks ($s/d = 19.8 < b/s = 45.1$) and opposes charged leptons ($206.8 > 16.8$) and up quarks ($589 > 135.6$). We predict **no** `<= 1.3` match on both step ratios for `(E18, E25, E38)` against any PDG fermion triple (`E25/E18 ~ 7.0`, `E38/E25 ~ 38.6` one-way is ~2.8x short on `s/d`; squared `~49, 1489` overshoots `b/s`; $\kappa_{\max}$ widens `E38/E25` further by ~2.34x). Unknown beforehand: whether any 3-mirror subset of `(E13, E18, E25, E38)` using $\lambda_N^{N-12}$, $\lambda_N^{N-9}$, or $\kappa_{\max}(N) \prod \lambda_n$ lands within `1.3` of `(s/d, b/s)` or `(c/u, t/c)`.

### 2. Multi-storey Class C (`run2003`'s next computation)
- **P2a (Block pattern):** Assigning places `(3, 2, 1, X, 4) -> (E12 [or 1], E13, E18, E25, E38)` assigns distinct storeys to the two places inside each Class C mirror pair `P1, P2` (e.g. `1 -> E18`, `4 -> E38`), breaking the cancellation that keeps the 7 off-pattern entries of the `3x4` Class C matrix zero on variants that weight the two places differently. We predict `pattern_broken` will be substantially higher than `run2003`'s `4/3330`, requiring full `3x3` numerical checks alongside the `1+2` solver.
- **P2b (Order `c` without `sqrt(3)` ambiguity):** We predict **0** multi-storey Class C literal-trace (`sum_c M_c M_c^+`) passes under `run1987` tolerances in order `c` (and very few or 0 in `lit` and `bip`), because replacing a uniform storey by `(E12/1, E13, E18, E25, E38)` does not supply the missing `~3x` lepton/down scale in order `c` and mixes different normalisations across rows/columns. Unknown beforehand: whether `sym`-normalised (`kp_sym, km_sym`), `place 3 -> 1` vs `place 3 -> E12`, two-place root rules (`max_place`, `min_place`, `root_storey`), or distance-rescaled (`prod lambda_n`) weights produce any unexpected pass under literal trace or colour mean.

### 3. Common-scale RG check on `run2003`'s passes
- **P3a (Scale shift):** Using $m_q(M_Z)$ (`MZ_MEM`) shrinks $(d, s, b)$ by factors $(0.617, 0.592, 0.690)$ while $(e, \mu, \tau)$ shrink by only $(0.952, 0.972, 0.983)$ (or $1.0$ if pole). Thus predicted lepton masses drop by $\sim 30\text{--}40\%$ relative to measured leptons.
- **P3b (Verdict on `run2003`'s 3 key passes):**
  - `E12 c km(left) run1968 12,34 J=1X`: **FAILS** at $M_Z$ even under colour mean `(1/3) sum_c` (`pred/meas` drops from `[0.567, 0.622, 0.670]` to `~[0.37, 0.39, 0.47]`, violating `[0.5, 2.0]`), and fails literal trace even further (`~[0.21..0.27]`).
  - `E12 lit kp_L*kp_R` (`frame 14,23 J=1X,4X`) and `E12 bip y_sym(ten)` (`frame 14,23 J=1X`): **FAIL** literal trace at $M_Z$ (`pred/meas` on $e, \mu$ drops below `0.5`), while remaining passes **only** under colour mean `(1/3) sum_c` (dropping from `1.06..1.40` into `~0.68..0.95`). Unknown beforehand: whether the $15\%$ increase in $b/s$ ($45.1 \to 52.5$) pushes any within-kind ratio above `1.3`.
