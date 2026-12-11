# Run 2003: predictions (written and closed before run.py)

Question (Lead E, `notes/batch31/QUEUE.md`):
- **E1:** Take `CRY-1755`'s split `a + b = -h` into legs for charged lepton and each colour of down quark, every generation, at storeys `n = 12, 13, 14` and at each copy's mirror (`E18, E25, E38`), in at least two reflection orders (`c`, `lit`, `bip`). Compute `k+`, `k-`, `y_sym`, `mu^2` of each leg. Does `y(a_L) - y(a_D)` (or a leg weight built from `k+` or `y`) depend on generation in any order-free form? State the exact formula FIRST; only then place it beside the three measured ratios `m_e/m_d`, `m_mu/m_s`, `m_tau/m_b` from `sims/run1995/lab_notes.md` (and `sims/run1926/pdg`) as a guide only (never fit).
- **E2:** Compute the colour trace `sum_c M_c M_c^+` with each colour on its own leg (`run1995`'s next computation), replacing periodic weights by E1's growth weights. Derive exact relations free of the amounts first; then run `run1987`'s test against measured masses with tolerances fixed beforehand here.

## Searched first
- `.venv/bin/python scripts/registry.py find "lepton down growth"` (0 records), `"k_+ k_- rapidity leg"` (0 records), `"class C"` (16 records), `"Salem"` (records).
- `.venv/bin/python scripts/seen.py "lepton down growth leg"` (0 lines), `"colour trace rapidity mirror"` (0 lines), `"k+"`, `"joining root"`.
- Read `SPINE-INDEX.md` sections `A mass joins left to right`, `Three is five minus two`, `Higgs and neutrinos: one slot`, `The up type`, `Two places as one`, `The stretch above the stack`.
- Read `sims/run1993/lab_notes.md` (`CRY-1755`), `sims/run1995/lab_notes.md` (`CRY-1758`), `sims/run1987/lab_notes.md` (`CRY-1751`), `sims/run1996/lab_notes.md` (`CRY-1760`), `sims/run1997/lab_notes.md` (`CRY-1759`), `sims/run1998/lab_notes.md` (`CRY-1761`).

On file:
- `CRY-1755`: `h` is the same root for lepton and all three colours of down; `a_L - a_D = -(b_L - b_D)` is pure time `16 + 8(p_1 + p_3)` in older labels and `-(2/3)V_Y - w_0 V_w0 - w_1 V_w1 + V_S - V_k` in tick's labels.
- `CRY-1760`: `k_+(a_L) - k_+(a_D)` in older labels (order `c`) is independent of generation (`a_L - a_D` lies in `D5`).
- `CRY-1761`: `k_- = sigma(k_+)`, `mu^2 = 2 k_+ k_- <u_+, u_-> = 2 - |a_perp|^2`, `y_sym = y + ((n-9)/2) ln lambda_n` (order `c`), half-turn ladder on 6 older states (`e, e^c, d(0,-1), ...`) in `c` and `lit` (lost in `bip`), `e^c` one turn per storey `4..8` in `c` (lost in `lit`, `bip`).
- `CRY-1758`: periodic leg weights in Class C break `lepton = down` (angle by one factor; frame moves lepton UP generation by generation); 0 of 190 pass; colour trace flagged as next computation.

Not on file:
- `k+`, `k-`, `y_sym`, `mu^2` of both legs `(a, b)` for lepton and all three colours of down across all generations at `n = 12, 13, 14` and mirrors `E18, E25, E38` in orders `c`, `lit`, `bip`;
- Whether `y(a_L) - y(a_D)` or a leg weight has an order-free generation dependence;
- The colour trace `sum_c M_c M_c^+` with E1's growth weights, its amount-free relations, and its `run1987` test.

## Tolerances for E2, fixed beforehand (following `sims/run1987/predictions.md` and `sims/run1995/lab_notes.md`)
- Measured values taken solely from `sims/run1926/pdg/*.json` (`Q001` d, `Q002` u, `Q003` s, `Q004` c, `Q005` b, `Q007` t, `S003` e, `S004` mu, `S035` tau), never fitted.
- **Within one kind** (e.g. `mu/e`, `tau/mu`; `s/d`, `b/s`): PASS if predicted/measured lies in `[1/1.3, 1.3]`.
- **Across kinds** (`down -> lepton`, or tied `up -> down`): PASS if each of the three predicted masses lies within a factor of **2.0** (`[0.5, 2.0]`) of the measured value AND both within-kind ratios lie within **1.3** (`[1/1.3, 1.3]`).
- **Predicted zero mass**: FAIL if measured value is more than 5 of its own errors from zero.
- **Predicted equal pair**: FAIL if the measured ratio exceeds 1.3.
- Note on colour-trace normalisation: we will evaluate both the literal colour trace `G_D = sum_{c=1}^3 M_c M_c^+` (singular values `sqrt(3)` times colour-RMS when colour-blind) and the colour-averaged trace `(1/3) sum_{c=1}^3 M_c M_c^+` (matching `run1995`'s RMS remark `sqrt(140/3)`), reporting both separately under the same tolerances.

## Predictions (closed before writing or running `run.py`)

### E1 predictions
- **P1 (linear leg difference `k_+`, `k_-`):**
  - In **older labels** (`12` lepton, `36` down triangles), at EVERY storey (`12, 13, 14, 18, 25, 38`) and in ALL THREE orders (`c`, `lit`, `bip`), `k_+(a_L) - k_+(a_D)` and `k_-(a_L) - k_-(a_D)` are strictly independent of copy `i` and pair `(i, j)` (only 3 values, one per colour), because `a_L - a_D` is a vector in `D5` independent of copy `i` and `k_+`, `k_-` are linear forms on `E8`. However, the 3 values themselves depend on the reflection order (`c` vs `lit` vs `bip`).
  - In **tick's labels** (`30` lepton, `90` down triangles), `k_+(a_L) - k_+(a_D)` depends on `(S, k)` (hence on generation) in all orders because `a_L - a_D` carries the place term `V_S - V_k`.
- **P2 (`y(a_L) - y(a_D)` and order-free question):**
  - Because `y(a) = (1/2) ln|k_+(a)/k_-(a)|` is nonlinear, in **older labels** `y(a_L) - y(a_D)` WILL depend on copy `i` (generation) even though `k_+(a_L) - k_+(a_D)` does not — except in order `c` (and possibly `lit`) over copies `1, 2, 3` for the single colour `d(0, -1)`, which shares the `-1/2 ln lambda_n` half-turn ladder with `e` (`CRY-1761`), so `y(e) - y(d(0,-1))` is constant over copies `1, 2, 3` there. For `b_L - b_D` (`e^c` vs `d^c`), `d^c` is not on that ladder, so `y(b_L) - y(b_D)` varies across copies `1..4` for all three colours.
  - Across reflection orders (`c`, `lit`, `bip`), I predict **no** exact formula for `y(a_L) - y(a_D)` as a function of generation survives all orders (`c`, `lit`, `bip`), because `lit` and `bip` alter `l_n` in `E8` coordinates and break the half-turn and `e^c` ladders (`CRY-1761`). What I **do not know** is whether any colour-averaged or order-invariant qualitative trend (e.g. ordering or spread across copies or at the mirrors `E18, E25, E38`) holds across `c`, `lit`, `bip`.
  - At each copy's **own mirror (`E18, E25, E38`)**, `y_sym(a_L) - y_sym(a_D)` (normalisation-free at each storey) will vary with copy, and I expect it not to follow a single clean geometric law across copies `1..4`.
- **P3 (guide comparison with `m_e/m_d, m_mu/m_s, m_tau/m_b`):**
  - The measured ratios `0.109, 1.14, 0.424` are non-monotonic (`light < heavy < middle`) with a factor `10.5` jump between generations 1 and 2. I predict `exp(y(a_L) - y(a_D))` (or `|k_+(a_L)/k_+(a_D)|`, or its colour mean) will NOT match `(0.109, 1.14, 0.424)` within a factor of 2 across all 3 generations at `n = 12, 13, 14`; I do not know whether at `E38` or under the mirror reading `E18, E25, E38` any triple happens to fall close by chance.

### E2 predictions
- **P4 (exact amount-free relations of `G_D = sum_c M_c M_c^+`):**
  - In **tick's labels (Class C, 5 placements)**:
    - Where the 5-entry zero pattern of `M_c` is kept (expected for positive weights `exp(y_sym)`, `exp(2 y_sym)`, and most signed weights `k_+, k_-, mu^2`, though signed weights can in principle cancel in the two-pair entries `(1~4)x(1X~4X)` or `(2~3)x(2X~3X)`!), `G_D = sum_c M_c M_c^+` is block-diagonal `(1 + 2)`:
      - `m_{D1}^2 = a^2 S_{33}` (factors cleanly),
      - `m_{D2}^2 + m_{D3}^2 = b^2 (S_{11} + S_{44}) + (v^2/2) S_{22} + a^2 S_{55}`,
      - `m_{D2}^2 m_{D3}^2 = (b^2 S_{11} + (v^2/2) S_{22})(b^2 S_{44} + a^2 S_{55}) - a^2 (v^2/2) |S_{25}|^2`,
      where `S_{ij} = sum_c w_{i,c} w_{j,c}^*` (with entries `2, 5` being the two entries sharing a column; indices adapted per placement).
    - Because `S_{22} S_{55} - |S_{25}|^2 >= 0` (strictly positive whenever the colour vectors `(w_{2,c})` and `(w_{5,c})` are not proportional), a new `+ a^2 (v^2/2) (S_{22} S_{55} - |S_{25}|^2)` term appears in `m_{D2}^2 m_{D3}^2` that was absent in `run1995`!
    - Eliminating `(a^2, b^2, v^2/2)` leaves **3 exact algebraic relations** tying `(m_e, m_mu, m_tau)` to `(m_d, m_s, m_b)` (specifically `a^2 = m_{D1}^2 / S_{33}`, `b^2` solving the exact quadratic in `(m_{D1}^2, S_D, P_D)`, and `v^2/2 = (S_D - b^2(S_{11}+S_{44}) - a^2 S_{55})/S_{22}`), plus positivity inequalities `a^2, b^2, v^2/2 >= 0` and real discriminant on `(m_d, m_s, m_b)` alone.
  - In **older labels (`4 x 4` and `3 x 3`)**:
    - On `3 x 3` copy subtables with single-leg weights (`w_c(row)` or `w_c(col)`), `M_L` still has `det = 0` (one zero lepton mass), while `sum_c M_c M_c^+` becomes **rank 3** (all 3 down masses nonzero!) whenever the 3 colours have non-proportional weight vectors across the 3 copies, because the three rank-2 terms `M_c M_c^+` have distinct kernels. On `4 x 4`, the equal-pair degeneracy is broken. Two-leg non-factorizable weights (`k_+(L)-k_+(R)`, `y_sym(L)-y_sym(R)`, `k_+ k_- + k_- k_+`) give rank 3 to `M_L` as well.
- **P5 (`run1987` test against measured masses):**
  - Taking `sum_c M_c M_c^+` stops the colour cancellation that pushed the lepton up by `5..200x` in `run1995` (`sum_c w_c^2` does not cancel!). Thus predicted `lepton/down` overall scales will move down toward `O(1)` (or below 1 for `sum_c` without `1/3`).
  - However, I predict **very few or zero** passes (I expect **0 passes** at `E12, E13, E14`, and I do **not know** whether any variant at `E38` or the mirror reading `E18, E25, E38` passes by chance): inside one storey (`E12..E14`), growth weights across places vary gently or monotonically and are unlikely to hit both the `10.5x` jump in `m_e/m_d` vs `m_mu/m_s` and the reversal to `m_tau/m_b = 0.424` simultaneously within `1.3` on both within-kind ratios. For tied `up -> down`, I predict **0 passes** (different scales and no mechanism tying up to down).
