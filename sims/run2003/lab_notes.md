# Run 2003 — Lead E (E1 & E2): Lepton against down with the growth

**Question (`notes/batch31/QUEUE.md`, Lead E):**
1. **E1:** Take `CRY-1755`'s split `a + b = -h` into legs for charged lepton (`e`) and each colour of down quark (`d`), every generation, at storeys `n = 12, 13, 14` and at each copy's mirror (`E18, E25, E38`), in three reflection orders (`c`, `lit`, `bip`). Compute `k_+`, `k_-`, `y_sym`, `mu^2` of each leg. Does `y(a_L) - y(a_D)` (or a leg weight built from `k_+` or `y`) depend on generation in any order-free form? State exact formulas first; only then compare with `m_e/m_d, m_mu/m_s, m_tau/m_b` as a guide only (never fit).
2. **E2:** Compute the colour trace `G_D = sum_c M_c M_c^+` with each colour on its own leg (`sims/run1995/lab_notes.md` next computation), replacing periodic weights by E1's growth weights. Derive exact amount-free relations first; then run `run1987`'s test against measured masses (`sims/run1926/pdg/*.json`) with tolerances fixed beforehand in `sims/run2003/predictions.md`.

## Searched first
- `.venv/bin/python scripts/registry.py find "lepton down growth"` (0), `"k_+ k_- rapidity leg"` (0), `"class C"` (16 records), `"Salem"` (records).
- `.venv/bin/python scripts/seen.py "lepton down growth leg"` (0), `"colour trace rapidity mirror"` (0), `"k+"`, `"joining root"`.
- Checked `SPINE-INDEX.md` (`A mass joins left to right`, `Three is five minus two`, `The turn above E8`, `The stretch above the stack`) and read `sims/run1993/lab_notes.md` (`CRY-1755`), `sims/run1995/lab_notes.md` (`CRY-1758`), `sims/run1987/lab_notes.md` (`CRY-1751`), `sims/run1996/lab_notes.md` (`CRY-1760`), `sims/run1997/lab_notes.md` (`CRY-1759`), `sims/run1998/lab_notes.md` (`CRY-1761`).

## Tested
- `sims/run2003/run.py` (`import sys; sys.dont_write_bytecode = True`, keeping `src/python/physics/` read-only), executed with `PYTHONPATH=. .venv/bin/python sims/run2003/run.py` -> exit 0 in `44.1s`, writing `sims/run2003/out.txt` and `sims/run2003/results.json`.
- Storeys `n = 12, 13, 14, 18, 25, 38`, reflection orders `c` (`y_mid/ln(lam_n) = -(n-9)/2`), `lit` (`+(n-9)/2`), `bip` (`+(n-9)/2`).
- Exact arithmetic in `Q(lambda_n)` polynomials modulo the minimal Salem factor (`d = 10, 8, 10, 12, 18, 30`), `Fraction`, and `sympy`; `mpmath` 70 dps for display and nonlinear SVD/least-squares checks; cross-checked `solve_classC_down_exact` against 20-start `least_squares` on 10 variants (`0` discrepancies).
- Both labellings carried separately:
  - **Older labels:** `12` lepton (`a_L = e`, `b_L = e^c`) and `36` down (`a_D = d`, `b_D = d^c`) triangles across copies `1..4` and three `SU(3)` colours `(-1, 1), (0, -1), (1, 0)`; fixed storeys plus mirror map (`1->E18, 2->E25, 3,4->E38`). E2 tests `4x4` and all `4` `3x3` copy subtables across `21` (`24` at mirror) growth weights.
  - **Tick's labels (`1, 2, 3, 4, X`):** `30` lepton (`L(-1)` on pair `S`, `e^c` at place `k`) and `90` down (`Q(-1/3)` at `k`, `d^c` on `S`) triangles across `10` five-minus-two sets `P = {1,2,3,4,X} \ (S \cup {k})`, plus `e^c` mirror storeys `(3, 2, 1, X, 4) -> (E9 [no Salem], E13, E18, E25, E38)`. E2 tests all `5` Class C placements (`frame 14,23 J=1X,4X,2X,3X` and `run1968 12,34 J=1X`) x `37` growth weights x `6` storeys x `3` orders = `3330` cases, under both literal trace `G_D = sum_c M_c M_c^+` and colour mean `(1/3) sum_c M_c M_c^+`, plus tied `up -> down`.

## Predicted vs Actual — Failed Predictions First
1. **P5 failed in part (`E2` passes at `E12, E13, E14`):** We predicted `0` passes at `E12, E13, E14` (expecting very few or zero anywhere) under `run1987`'s pre-committed tolerances (`pred/meas in [0.5, 2.0]` for all 3 leptons AND both within-kind ratios `<= 1.3`). In fact, **8 of 3330** Class C cases pass under literal trace `sum_c M_c M_c^+` — all 8 at `E12..E14` in `lit` (`kp_L*kp_R` on `frame 14,23 J=1X,4X` at `E12,E13,E14`, 6 cases) and `bip` (`y_sym(ten)` on `frame 14,23 J=1X` at `E12,E13`, 2 cases) — and **19 of 3330** pass under colour mean `(1/3) sum_c M_c M_c^+`, including **1 in standard order `c` at `E12`** (`km(left)` on `run1968 12,34 J=1X`, pred/meas `[0.5669, 0.6218, 0.6699]`, within-kind ratios `[1.0969, 1.0774]`). *(Meanwhile the negative parts of P5 held: `0` passes in order `c` under literal trace, `0/3330` for tied `up -> down`, and `0/305` for older `3x3` subtables.)*
2. **P3 failed in part (`E1` guide hits):** We predicted `0` triples of `exp(y(a_L)-y(a_D))` or `|k_+(a_L)/k_+(a_D)|` colour-RMS ratios would match `(m_e/m_d, m_mu/m_s, m_tau/m_b) = (0.10872, 1.1373, 0.42449)` within `[0.5, 2.0]` and within-ratios `<= 1.3` at `E12..E14`. Over `6840` ordered triples, **10 triples hit** (though `0` in order `c`, and `0` for `exp(dy_a)` anywhere): all 10 are `|k_+|` RMS ratios at `E12, E13` in `lit` and `bip` (including older `E13 bip left_kp_rms` on copies `(1, 2, 3)` giving `(0.1282, 1.4273, 0.3503)`).
3. **Held predictions (P1, P2, P4):** Exact generation-independence of older `k_+(a_L) - k_+(a_D)` in all 3 orders and storeys (P1); failure of `y(a_L) - y(a_D)` to retain any order-free generation law or ordering across `(c, lit, bip)` despite `d(0,-1)` staying `-1` turn across copies `1, 2, 3` in order `c` (P2); SymPy exact Class C `sum_c M_c M_c^+` polynomials with `Delta = S_{22} S_{55} - |S_{25}|^2 >= 0` across all 5 placements and older `3x3` colour-trace breaking `zero_L = zero_D` on left-leg/mixed weights while preserving `zero_D` on all right-leg-only weights (P4).

## Results (STRUCTURE — exact formulas and counts)

### E1: Exact formulas first, order comparison, then guide
1. **Older labels — exact generation-independent linear difference (`Q(lambda_n)`, all 6 storeys, all 3 orders `c, lit, bip`):**
   Because `a_L - a_D` lies in `D_5` independent of copy `i = 1..4` (`dY = -2/3, dT_3 = 0, d(B-L) = -4/3, dp_1 = -p_1(d), dp_3 = -p_3(d)`, `CRY-1755`/`1760`):
   $$k_+(a_L) - k_+(a_D) = -\tfrac{2}{3} w_Y - \tfrac{4}{3} w_{B-L} - p_1(d) w_{p_1} - p_3(d) w_{p_3},$$
   strictly independent of copy `i` in `Q(\lambda_n)` (`gen-indep EXACT: True` for both `k_+` and `k_- = \sigma(k_+)` at all 6 storeys and all 3 orders), while the linear coefficients `(w_Y, w_{B-L}, w_{p_1}, w_{p_3})` change with both `n` and order (`c` vs `lit` vs `bip`).
2. **Older labels — nonlinear rapidity shift `y(a_L) - y(a_D)` depends on copy `i` and order:**
   `y(a_L) - y(a_D) = \tfrac{1}{2} \ln\left|\frac{k_+(a_D) + \Delta k_+}{k_+(a_D)} \cdot \frac{k_-(a_D)}{k_-(a_D) + \Delta k_-}\right|`.
   - In order `c`, the single colour `d(0, -1)` has `(y(a_L) - y(a_D)) / \ln \lambda_n = -1` (exact) on copies `1, 2, 3` at `E12, E13, E14, E38` (and at mirrors `1->E18, 2->E25, 3->E38`, where `exp(dy_a) = 0.759928, 0.755529, 0.754894`), while copy `4` jumps to `1.40632` (`E12`) and `0.802067` (`E38`). On the other colours `dy_a` varies with copy (e.g. `E12 c` `(-1, 1)` gives `[1, 11/2, 1/2, 3.06692]`, `(1, 0)` gives `[-1/2, -2.81135, -4.68865, 5.81135]`), and on the right leg `dy_b / \ln \lambda_n` varies on all three colours across all 4 copies (`E12 c` `(0,-1)`: `[4.5, 3.0492, 1.78612, 1.0]`).
   - Mirror `RMS_col exp(dy_a)` across copies `1..4` changes completely with reflection order:
     - `c`:   `[1.01144, 16.6978, 0.832579, 2.06646]`
     - `lit`: `[47.3601, 29.506, 120.696, 0.613567]`
     - `bip`: `[0.769436, 12.6232, 0.764732, 1.05275]`
     Mirror `|kp_L|/RMS(kp_D)` (normalisation-invariant `n1 == sym` at each copy's mirror):
     - `c`:   `[1.62451, 1.38546, 1.02418, 1.47191]`
     - `lit`: `[3.53767, 3.50908, 3.49886, 0.62870]`
     - `bip`: `[0.02568, 1.50320, 0.52085, 0.71707]`.
3. **Tick's labels (`1, 2, 3, 4, X`, indexed `0..4`) — exact CS5/CSB5 formula (`Q(lambda_n)`, all 90 triples, all 6 storeys, all 3 orders):**
   With `k_+(r) = \sum_{i=0}^4 m_i y_i(r) + \sum_{p=0}^4 q_p y'_p(r)` (`m_i = \langle \ell_n, c_i \rangle`, `q_p = \langle \ell_n, c'_p \rangle`, `\sum_i m_i = \sum_p q_p = 0`, verified `< 10^{-55}` on 240 roots), every pair `(a_L, a_D)` with `L(-1)` on pair `S \subset \{1..X\}` and `Q(-1/3)` of colour `col \in \{0,1,2\}` (still-part `-2/3` on place `1, 2`, or `3`) at place `k` satisfies:
   - Still difference `y(a_L) - y(a_D)` (independent of `P` and `k`, 3 colour vectors): `e_{col} + e_{\text{place }4} + e_{\text{place }X} - \tfrac{3}{5}(1,1,1,1,1)` (e.g. `(2/5, -3/5, -3/5, 2/5, 2/5)` for colour `(-2/3, 1/3, 1/3)`).
   - Ring difference `y'(a_L) - y'(a_D) = e_k - e_S + \tfrac{1}{5}(1,1,1,1,1)`.
   - Exact in `Q(\lambda_n)` (all 90 triples, all 6 storeys, all 3 orders):
     $$k_+(a_L) - k_+(a_D) = (m_{\text{place }4} + m_{\text{place }X} + m_{col}) + \left(q_k - \sum_{p \in S} q_p\right),$$
     and `k_-(a_L) - k_-(a_D)` by `\sigma`. The `q_k - \sum_{p \in S} q_p` term drives a 10-P-triple `RMS_col exp(dy_a)` max/min spread up to `26.4x` (`E12 c`), `41.5x` (`E14 c`), and `6.3e5 x` (`E38 c`), yet the ordering across the 3 places of `P` agrees across all three orders `(c, lit, bip)` on **0 of 10** sets `P` at `E12, E13, E14`, and `E38`.
   - **E1 main answer:** No order-free generation dependence exists in `y(a_L) - y(a_D)` or `|k_+(a_L)/k_+(a_D)|` across `(c, lit, bip)`. What IS order-free is strictly structural: exact copy-independence of `k_+(a_L) - k_+(a_D)` in older labels, and the exact `CS5 + CSB5` decomposition above in tick's labels.
4. **E1 Guide comparison (PDG values from `sims/run1926/pdg`):**
   Measured ratios `m_e/m_d = 0.10872`, `m_mu/m_s = 1.1373`, `m_tau/m_b = 0.42449` (`(mu/s)/(e/d) = 10.46`, `(tau/b)/(mu/s) = 0.3732`). Direct-ratio hits over `6840` triples: `10` (`0` in order `c`, `0` for `exp(dy_a)`), all `|k_+|` RMS ratios in `lit`/`bip` at `E12, E13`.

### E2: Exact amount-free relations and `run1987` test
1. **Exact Class C colour-trace relations (SymPy verified; identical across all 5 placements up to row/col permutation):**
   Writing `y = a^2, z = b^2, u = v^2/2` and `S_{ij} = \sum_{c=1}^3 w_{i,c} w_{j,c}^*` over the 5 Class C nonzero entries (`1, 4` carrying `b`; `3, 5` carrying `a`; `2` carrying `v/\sqrt{2}`, sharing a column with `5`), `G_D = \sum_c M_c M_c^+` remains `1 + 2` block-diagonal whenever the 5-entry zero pattern holds:
   $$m_{D1}^2 = y\, S_{33}, \qquad S_D := m_{D2}^2 + m_{D3}^2 = z\,(S_{11} + S_{44}) + u\,S_{22} + y\,S_{55},$$
   $$P_D := m_{D2}^2 m_{D3}^2 = z^2 S_{11} S_{44} + y z\, S_{11} S_{55} + z u\, S_{22} S_{44} + y u\,\Delta, \qquad \Delta := S_{22} S_{55} - |S_{25}|^2 \ge 0.$$
   When `\Delta = 0` (single colour or proportional colour weights), `\Delta` drops out and the equations reduce identically to `run1995`. For general three-colour weights (`\Delta > 0` in `3233/3330` cases), eliminating `y = m_{D1}^2 / S_{33}` and `u = (S_D - z(S_{11}+S_{44}) - y S_{55})/S_{22}` gives the exact quadratic for `z = b^2`:
   $$S_{22} S_{44}^2\, z^2 - \bigl[S_{22} S_{44} S_D + y\bigl(|S_{25}|^2(S_{11}+S_{44}) - 2 S_{22} S_{44} S_{55}\bigr)\bigr]\, z + S_{22} P_D - y(S_D - y S_{55})\Delta = 0.$$
   For up-type `G_U = \sum_c U_c U_c^+` (shared column carries `a` and `v/\sqrt{2}`), `m_{U1}^2 = z S_{33}`, `S_U = y S_{11} + u(S_{22}+S_{44})`, `P_U = u^2 S_{22} S_{44} + y u\,\Delta_U` (`\Delta_U = S_{11} S_{44} - |S_{14}|^2 \ge 0`), yielding a quadratic in `u`. Three exact algebraic relations tie `(m_e, m_mu, m_tau)` to `(m_d, m_s, m_b)` once `(a^2, b^2, v^2/2)` are solved cleanly (`pattern_broken_down`: only `4/3330`, all `kp_L*kp_R`; `zero_lep`: `38/3330`; `no_sol_down`: `67/3330`).
2. **Class C mass test (`run1987` tolerances, `3330` cases):**
   Removing colour cancellation brings lepton/down scales from `run1995`'s `5..200x` down to `O(1)`:
   - **Literal trace `sum_c M_c M_c^+`:** `8 of 3330` pass (`0` in order `c`): `6x` `lit kp_L*kp_R` (`frame 14,23 J=1X,4X` at `E12, E13, E14`, e.g. `E12 lit frame 14,23 J=1X` pred/meas `[0.6366, 0.7705, 0.8058]`, within `[1.2104, 1.0458]`), and `2x` `bip y_sym(ten)` (`frame 14,23 J=1X` at `E12, E13`, e.g. `E12`: `[0.7029, 0.6804, 0.6136]`, within `[1.0331, 1.1089]`).
   - **Colour mean `(1/3) sum_c M_c M_c^+`:** `19 of 3330` pass, including **1 in order `c`**: `E12 c km(left) run1968 12,34 J=1X` with pred/meas `[0.5669, 0.6218, 0.6699]` and within-kind ratios `[1.0969, 1.0774]` (literal trace there has pred/meas `[0.327, 0.359, 0.387]`). However, stepping that same variant to `E13..E38` degrades `pred/meas` to `[1.055, 0.5987, 0.4449]` (`E13`), `[1.3466, 0.5851, 0.3064]` (`E14`), ..., `[1.9668, 0.1198, 0.0331]` (`E38`).
   - **Within-kind ratios `<= 1.3` (any scale):** `22 of 3330` (only `1` in order `c`).
   - **Tied `up -> down`:** `0 of 3330` pass.
3. **Older labels (`4x4` and `3x3` copy tables, `1296` `3x3` subtables):**
   - On `4x4`, growth weights break the equal-pair degeneracy completely (`4x4_eq_pair_L = 0`, `4x4_eq_pair_D = 0`).
   - On `3x3`, right-leg-only weights (`M_c = A R_c`) keep `rank(sum_c A R_c R_c^+ A^+) <= rank(A) = 2`, so **all `372`** `3x3_zeroL_zeroD` cases are strictly the right-leg-only weights (`60` each for `kp, km, exp_y, exp_2y, y_sym, mu2` + `12` `kp_sym(right)` at mirrors). Left-leg-only and two-leg weights break `zero_D` (`619` `zeroL_nonzeroD`, `305` `both_rank3`). Yet **0 of 305** `both_rank3` cases pass (`trace`: `0`, `mean`: `0`, within-kind `<= 1.3`: `0`).

## Slips
1. First SymPy run failed `assert` on `cp_GD` because `S25_re**2 + S25_im**2` was not simplified by `.subs(S25_sq, ...)`; fixed by substituting `S25_im**2 -> S25_sq - S25_re**2`.
2. Initial up-type `U_c U_c^+` SymPy block assumed col 2 held the shared entries; inspecting `CFG_C` showed shared column holds `a` (`uA`) and `v/\sqrt{2}` (`uB`) while `v/\sqrt{2}` sits solo in `uA`'s private col; fixed and re-verified against `charpoly`.
3. Initial `1e-10` absolute rank cutoff misclassified `E38` older `3x3` matrices (`|k_+| ~ 10^-5`) as zero-rank; changed to relative cutoff `1e-6 * max(s[-1], 1e-12)`.
4. Initial `json.dump` hit `TypeError` on tuple keys in `old_zero_reasons`; converted keys to strings.

## Limits & STRUCTURE vs READING
- **Limits:** Measured PDG values (`d=4.7, s=92.9, b=4186.0, e=0.510999, mu=105.658, tau=1776.93` MeV, from `sims/run1926/pdg`) are running quark vs pole lepton masses; no Clebsch factors or running are applied. In Class C (`E12 c km(left) run1968 12,34 J=1X`), using `(1/3) sum_c M_c M_c^+` relies on a `sqrt(3)` normalisation choice and holds only at `E12` in order `c`, failing at `E13..E38`, and every literal-trace pass (`8/3330`) sits in `lit` or `bip` rather than `c`.
- **STRUCTURE:** Exact `Q(\lambda_n)` difference formulas for `k_+(a_L) - k_+(a_D)` in both labellings; loss of any order-free generation law for `y(a_L) - y(a_D)` across `(c, lit, bip)`; exact `1 + 2` block polynomials of `G_D = sum_c M_c M_c^+` across all 5 Class C placements with the new colour-incoherence term `\Delta = S_{22} S_{55} - |S_{25}|^2 >= 0` (`> 0` in `3233/3330` cases); and `rank(A R_c) <= 2` preserving `m_1 = 0` on right-leg-only older `3x3` weights.
- **READING:** Killing colour cancellation moves the predicted lepton scale from `5..200x` down to `O(1)` (`19/3330` under colour mean, `8/3330` under literal trace), showing that summing incoherent colour channels (`sum_c M_c M_c^+`) fixes the gross `CRY-1758` scale overshoot, **but** no pass survives across reflection orders `(c, lit, bip)` and the single order-`c` pass (`km(left)` under colour mean at `E12`) vanishes at `E13..E38` — so either the physical reflection order `c` requires multi-storey/up-down selection rather than single-storey `km(left)`, or lepton/down mass splitting uses a different mechanism than single-storey Class C leg weights.

## New relative to existing records
- Relative to `CRY-1755` & `CRY-1760`: extends `a + b = -h` into exact `Q(\lambda_n)` leg formulas across both labellings, all 3 orders `c, lit, bip`, and mirrors `E18, E25, E38`, proving **no** order-free generation formula exists for `y(a_L) - y(a_D)`.
- Relative to `CRY-1758` (`run1995`): performs its stated next computation (`sum_c M_c M_c^+` with E1 growth weights), derives the exact `Delta = S_{22} S_{55} - |S_{25}|^2` `1+2` quadratic, shows scale drops from `5..200x` (`0/190`) to `8/3330` trace (`19/3330` mean), and maps older `3x3`/`4x4` rank behaviour.

## Next computation
- Test `E12 c km(left) run1968 12,34 J=1X` (and `lit kp_L*kp_R`, `bip y_sym(ten)`) under: (a) RG running of `(d, s, b)` to a common scale and/or `(3/4, 1)` Clebsch / normalisation choices between `(1/3) sum_c` and `sum_c`, and (b) multi-storey combinations where each Class C place carries its own mirror storey (`places 2, 1, X, 4 -> E13, E18, E25, E38`) as in `CRY-1759`, checking whether any cross-storey assignment survives `run1987` tolerances in order `c` without `sqrt(3)` ambiguity.

## Claim status summary
- **Computed, verified in `Q(lambda_n)` / SymPy:** All E1 exact formulas (`gen-indep` in older labels; `CS5+CSB5` on all 90 tick triples), order-comparison counts, Class C `1+2` polynomial + `Delta` across all 5 placements (`0` discrepancies vs `least_squares`), Class C (`3330` cases) and older (`1296` `3x3` subtables) structural and mass-test counts (`results.json`, `out.txt`).
- **Open / unproved:** Whether the `E12 c km(left) run1968` mean pass survives common-scale RG quark running or reflects an accidental `sqrt(3)`/`c`-only coincidence, and what multi-storey mirror assignment does to Class C.
