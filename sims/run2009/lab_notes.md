# Run 2009 — Multi-storey mirror nexus (`E9/E12, E13, E18, E25, E38`) & common-scale RG check

**Question:**
1. **Mirror-distance growth factors (order-free):** Compute exact $\prod_{n=13}^N \lambda_n$, $\prod_{n=10}^N \lambda_n$, $\lambda_N^{N-12}$, $\lambda_N^{N-9}$, and $\kappa_{\max}(N)\prod \lambda_n$ for $N = 13, 18, 25, 38$, and compare mirror-to-mirror ratios against PDG masses (`sims/run1926/pdg/*.json`) as a guide after computing.
2. **Multi-storey Class C (`run2003` next computation):** Assign tick's five places `(3, 2, 1, X, 4)` their mirrors `(E12 or 1, E13, E18, E25, E38)` inside `run2003`'s exact Class C colour-trace solver $\sum_c M_c M_c^+$ (both literal trace and colour mean $\frac{1}{3}\sum_c$, orders `c, lit, bip`, all 5 Class C placements), checking whether any multi-storey assignment passes `run1987` tolerances cleanly in order `c` without $\sqrt{3}$ ambiguity.
3. **Common-scale RG check on `run2003`'s passes:** Check `E12 c km(left) run1968 12,34 J=1X`, `lit kp_L*kp_R`, and `bip y_sym(ten)` (plus all 3330 single-storey Class C cases) against common-scale $M_Z$ quark and lepton ratios (`MZ_MEM` in `sims/run1875/run.py`, stated beforehand in `predictions.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "mirror multi-storey class C"` (0), `"running quark M_Z Salem product"` (0).
- `.venv/bin/python scripts/seen.py "mirror multi-storey"` (0), `"M_Z running quark"` (0).
- Checked `SPINE-INDEX.md` (`HL-47`, `HL-76`, `HL-88`), `CRY-330`, `CRY-1759` (`sims/run1997/lab_notes.md`), `CRY-1766` (`sims/run2004/lab_notes.md`), `CRY-1767` (`sims/run2003/lab_notes.md`, `sims/run2003/run.py`), `sims/run1987/lab_notes.md`, and `sims/run1875/run.py` (`MZ_MEM`).

## Tested
- `sims/run2009/run.py` (`sys.dont_write_bytecode = True`, `src/python/physics/` read-only), `PYTHONPATH=. .venv/bin/python sims/run2009/run.py` -> exit `0` in `58.7s`, writing `sims/run2009/out.txt` (235 lines) and `sims/run2009/results.json`.
- **Part 1:** Exact Coxeter characteristic polynomials of $E_n$ ($n = 10..38$) verified across orders `c, lit, bip`, Salem polynomials $S_n(x)$ factored in `sympy`, $\lambda_n$ computed to 70 dps in `mpmath`, and exact $\kappa_{\max}(N)$ from `CRY-1766` checked against minimal polynomials to $10^{-60}$.
- **Part 2 (tick's five places `1, 2, 3, 4, X`):** `8880` core multi-storey Class C cases (`3` orders `c, lit, bip` $\times$ `5` Class C placements $\times$ `37` weight variants $\times$ `2` place-`3` choices `p3 in {E12, 1}` $\times$ `2` normalisations `n1, sym` $\times$ `4` two-place root rules `{ten_mirror, max_place, min_place, root_storey}`) plus `3330` distance-rescaled (`dist`: $\times \prod_{j=13}^N \lambda_j$) cases (`7395` unique matrix pairs solved), tested against both PDG and $M_Z$ under literal trace and colour mean.
- **Part 3:** `run2003`'s named passes plus all `3330` single-storey Class C cases (`n = 12, 13, 14, 18, 25, 38`, orders `c, lit, bip`) re-solved against `MZ_MEM` (`d = 2.90, s = 55.0, b = 2890` MeV; `e = 0.48657, mu = 102.718, tau = 1746.24` MeV) and `MZ_quarks_pole_lep`.
- **Labels:** Part 1 is diagram/order-free (`E_n` Coxeter polynomials). Parts 2 and 3 use **tick's five places `(1, 2, 3, 4, X)`** (`physics.labels.tick_frame_label`), mapped via `e^c` root storeys (`3->E9 [E12 or 1], 2->E13, 1->E18, X->E25, 4->E38`; `CRY-1759`). Older-label copy mirror results (`0/305`) were already established in `run2003`.

## Predicted vs Actual — Failed Predictions First
1. **P2a FAILED (`pattern_broken_down = 0/12210`):** We predicted multi-storey weights would break the Class C `1+2` block-diagonal zero pattern on a substantial fraction of cases. In fact, `pattern_broken_any = 0` and `pattern_broken_down = 0` across all `8880` core and `3330` `dist` multi-storey cases. *Reason (STRUCTURE):* the `5` nonzero `(p, q)` slots of Class C come from the unweighted `sector_basis` projectors; multiplying each `(x, y)` term inside `t_lep` and `t_down` by `w(L, Rr, x, y)` rescales/mixes terms only *within* those 5 `(p, q)` slots and can never populate the 7 zero slots (at worst a slot cancels to zero: `zero_lep = 4`, `no_sol_down = 487` in core).
2. **P2b FAILED (literal-trace order-`c` passes exist):** We predicted `0` multi-storey literal-trace (`sum_c M_c M_c^+`) passes in order `c`. In fact:
   - At **PDG**, **3** core multi-storey cases pass literal trace cleanly in order `c` without $\sqrt{3}$ ambiguity (`pat_ok = True`), all `p3=1, sym, kp(right), frame 14,23 J=4X`: `ten_mirror` (`[0.9238, 0.8155, 1.0357]`, within `[1.1327, 1.2700]`), `min_place` (`[0.6632, 0.8187, 0.9016]`, within `[1.2346, 1.1012]`), and `root_storey` (`[0.6541, 0.8159, 1.0433]`, within `[1.2474, 1.2787]`). Total PDG literal-trace passes: `36` (`3` `c`, `33` `lit`, `0` `bip`; `29` core, `7` `dist`).
   - At **$M_Z$**, **3** `dist` multi-storey cases pass literal trace in order `c` (`p3=1/E12, dist, ten_mirror, kp_L*km_R+km_L*kp_R, frame 14,23 J=2X, 3X`, e.g. `J=2X`: `[1.2749, 1.1694, 0.9555]`, within `[1.0903, 1.2238]`), whereas `p3=1 sym kp(right)` drops under $M_Z$ running to `~[0.43, 0.50, 0.63]` (passing only under colour mean `(1/3) sum_c`: `4` order-`c` $M_Z$ mean passes).
3. **P1b FAILED in part (`(E13, E18, E25)` hit):** While `(E18, E25, E38)` indeed gave `0` hits (`<= 1.3x` on both step ratios) across all 11 sequences, `(E13, E18, E25)` with squared single-mirror powers $\lambda_N^{2(N-12)}$ and $\lambda_N^{2(N-9)}$ landed within `1.3x` of down-quark step ratios both at PDG (`(16.44, 54.29)` and `(19.35, 56.22)` vs `(19.77, 45.06)`, max factor `1.205, 1.248`) and even tighter at $M_Z$ (`(18.97, 52.55)`, max factor `1.154, 1.070`).
4. **Held predictions (P1a, P3a, P3b):** Order-free $\lambda_n$ identity and ratios held identically; under $M_Z$ RG running, `E12 c km(left) run1968 12,34 J=1X` failed both literal trace (`[0.2121, 0.2186, 0.2717]`) and colour mean (`[0.3673, 0.3786, 0.4706]`), while `E12 lit kp_L*kp_R` (`J=1X, 4X`) and `E12 bip y_sym(ten)` (`J=1X`) failed literal trace (`[0.4125..0.5659]` and `[0.4555, 0.4144, 0.4303]`) and survived only under colour mean (`[0.7145..0.9802]` and `[0.7890, 0.7177, 0.7454]`).

## Results (STRUCTURE first, READING marked)

### 1. Mirror-distance growth factors (STRUCTURE — 100% order-free)
Universal Coxeter polynomial $(x - 1)\chi_{E_n}(x) = x^{n-2}(x^3 - x - 1) + (x^3 + x^2 - 1)$ (`CRY-330`) verified across `c, lit, bip` for $n = 10..38$, with $\lambda_{10}\lambda_{11}\lambda_{12} = 1.825361715115465$ and $\rho_{\text{plastic}} = 1.324717957244746$:

| $N$ | $\lambda_N$ | $\kappa_{\max}(N)$ (exact, `CRY-1766`, $\varphi = \frac{1+\sqrt{5}}{2}$) | $\prod_{13}^N \lambda_n$ | $\prod_{10}^N \lambda_n$ | $\lambda_N^{N-12}$ | $\lambda_N^{N-9}$ | $\kappa_{\max}\prod_{13}^N \lambda_n$ |
|---|---|---|---|---|---|---|---|
| 13 | `1.280638156268` | $3 + \sqrt{2} = 4.414214$ | `1.280638156` | `2.337627861` | `1.280638156` | `2.689711807` | `5.653010318` |
| 18 | `1.315914431926` | $4 + \sqrt{3} = 5.732051$ | `4.875842647` | `8.900176496` | `5.192373201` | `11.83174632` | `27.94857778` |
| 25 | `1.323576201647` | $5 + 4\cos(\pi/9) = 8.758770$ | `34.32150836` | `62.64916737` | `38.25924076` | `88.71216878` | `300.6142144` |
| 38 | `1.324688951068` | $3\varphi + 7 + \varphi^2\sqrt{3(\varphi+2)} = 20.479363$ | `1324.518463` | `2417.725293` | `1496.103929` | `3477.791209` | `27125.29392` |

- **Step ratios `(18/13, 25/18, 38/25)`:**
  - $\prod_{13}^N \lambda_n$ and $\prod_{10}^N \lambda_n$: `(3.807, 7.039, 38.59)` (`18..38` total `271.6`; squared `(14.50, 49.55, 1489)`).
  - $\lambda_N^{N-12}$: `(4.055, 7.368, 39.10)` (squared `(16.44, 54.29, 1529)`).
  - $\lambda_N^{N-9}$: `(4.399, 7.498, 39.20)` (squared `(19.35, 56.22, 1537)`).
  - $\kappa_{\max}\prod_{13}^N \lambda_n$ and $\kappa_{\max}\prod_{10}^N \lambda_n$: `(4.944, 10.76, 90.23)`.
- **Guide comparison (`sims/run1926/pdg/*.json` & `MZ_MEM`):** `(E18, E25, E38)` yields `0` `<= 1.3x` hits on both step ratios across all 11 sequences. Every sequence has strictly increasing steps ($s_2 > s_1$), matching the down-quark direction (`s/d = 19.77 < b/s = 45.06` PDG; `18.97 < 52.55` $M_Z$) and opposing charged leptons (`206.8 > 16.8`) and up quarks (`589 > 135.6`). On `(E13, E18, E25)`, $\lambda_N^{2(N-12)}$ gives `(16.44, 54.29)` and $\lambda_N^{2(N-9)}$ gives `(19.35, 56.22)`, within `1.02..1.25x` of down quarks (and `1.02..1.15x` at $M_Z$). Notice $\lambda_{38}^{29} = 3477.79$ vs $m_\tau/m_e = 3477.4$, while its intermediate steps `(4.40, 7.50, 39.20)` do not match leptons.

### 2. Multi-storey Class C (STRUCTURE + `run1987` test, tick's labels)
- **Root storeys (`s(r)`):** `e^c` sits 1 each at `{4..8}`; `Q(-1/3)` at `{4:1, 5:1, 6:2, 7:4, 8:7}`; `L(-1)` at `{2:1, 5:1, 6:1, 7:3, 8:4}`; `d^c` at `{1:1, 3:1, 4:1, 5:3, 6:3, 7:7, 8:14}`.
- **Exact block preservation:** `pattern_broken_down = 0/12210` across all core (`8880`) and `dist` (`3330`) multi-storey assignments (`run2003`'s exact $1+2$ quadratic holds everywhere).
- **PDG test (`run1987` tolerances):** `36/12210` literal-trace passes (`3` `c`, `33` `lit`, `0` `bip`; `29/8880` core, `7/3330` `dist`) and `33/12210` colour-mean passes (`3` `c`, `24` `lit`, `6` `bip`). The 3 order-`c` literal-trace passes are all `p3=1, sym, kp(right), frame 14,23 J=4X` (best within-kind: `min_place`, `pred/meas = [0.6632, 0.8187, 0.9016]`, within `[1.2346, 1.1012]`; `ten_mirror`, `[0.9238, 0.8155, 1.0357]`, within `[1.1327, 1.2700]`).
- **$M_Z$ test (`run1987` tolerances):** `14/12210` literal-trace passes (`3` `c`, `11` `lit`, `0` `bip`), where the 3 order-`c` passes are `dist ten_mirror kp_L*km_R+km_L*kp_R` (`frame 14,23 J=2X` `p3=1`: `[1.2749, 1.1694, 0.9555]`, within `[1.0903, 1.2238]`; `J=3X` `p3=1,E12`: `[1.2749, 1.1694, 1.4158]`), while `p3=1 sym kp(right) frame 14,23 J=4X` drops below `0.5` on literal trace and passes only under colour mean (`4` order-`c` $M_Z$ mean passes, including `J=1X` and `J=4X`).

### 3. Common-scale $M_Z$ RG check on `run2003`'s passes
- **`E12 c km(left) run1968 12,34 J=1X`:** Fails at $M_Z$ even under colour mean: PDG mean `[0.5669, 0.6218, 0.6699]` (within `[1.0969, 1.0774]`) $\to$ `MZ_all` mean `[0.3673, 0.3786, 0.4706]` (within `[1.0308, 1.2429]`), literal trace `[0.2121, 0.2186, 0.2717]`; `MZ_quarks_pole_lep` mean `[0.3498, 0.3681, 0.4625]`.
- **`lit kp_L*kp_R` (`E12..E14, frame 14,23 J=1X,4X`) and `bip y_sym(ten)` (`E12..E13, J=1X`):** All 8 literal-trace passes from `run2003` fail literal trace at $M_Z$ (e.g. `E12 lit J=4X`: `[0.4125, 0.4692, 0.5182]`; `E12 bip J=1X`: `[0.4555, 0.4144, 0.4303]`), surviving only under colour mean (`[0.7145, 0.8127, 0.8975]` and `[0.7890, 0.7177, 0.7454]`).
- **Full `3330` single-storey scan at $M_Z$:** Only `3/3330` pass literal trace (`0` in order `c`: `E12 lit kp_L*km_R+km_L*kp_R J=2X` and `E25/E38 lit mu2(left) J=2X`), and `15/3330` pass colour mean (`0` in order `c`).

## Slips & Limits
- **Slips:** None in the final clean run (`0` failed assertions; `out.txt` and `results.json` match). Note `SOL_CACHE_PDG` keyed on `hash(sig_bytes)` of 12-decimal rounded matrices; all exact `solve_classC_down_exact` eigenvalues were verified to `rtol=1e-6`.
- **Limits:** `MZ_MEM` in `sims/run1875/run.py` is an external $\overline{\text{MS}}(M_Z)$ reference marked from memory there (not derived from `sims/run1926/pdg/*.json` by in-repo 4-loop QCD+QED integration). No Clebsch factors (`3/4`, `1`) are derived or applied, and `p3 = 1` vs `p3 = E12` is an unforced choice necessitated by `E9` lacking a Salem factor.

## STRUCTURE vs READING
- **STRUCTURE:** Exact order-free $\lambda_n$ products, powers, and $\kappa_{\max}(N)\prod \lambda_n$ through `E38`; exact preservation (`0/12210` broken) of Class C's $1+2$ block structure under arbitrary multi-storey `(x, y)` root weights; exact `run1987`-tolerance pass counts at PDG (`36/12210` multi-storey literal trace, `3` in `c`) and $M_Z$ (`14/12210` multi-storey literal trace, `3` in `c`; `3/3330` single-storey literal trace, `0` in `c`).
- **READING:**
  1. `run2003`'s lone order-`c` colour-mean pass (`E12 c km(left)`) is **not** robust to common-scale $M_Z$ running (`[0.37, 0.38, 0.47] < 0.5`), and all `8` of `run2003`'s literal-trace passes (`lit kp_L*kp_R`, `bip y_sym(ten)`) fail literal trace at $M_Z$ (`< 0.5`).
  2. Multi-storey mirror assignment `(3, 2, 1, X, 4) -> (1/E12, E13, E18, E25, E38)` **does** produce clean order-`c` literal-trace passes without $\sqrt{3}$ ambiguity — `p3=1 sym kp(right) frame 14,23 J=4X` at PDG and `dist ten_mirror kp_L*km_R+km_L*kp_R frame 14,23 J=2X, 3X` at $M_Z$ — though neither survives both PDG and $M_Z$ literal trace simultaneously, and `p3=1` relies on setting the `E9` place `3` weight to `1` rather than `E12`.
  3. On mirror distances alone (guide), `(E18, E25, E38)` does not match any PDG fermion step pair, whereas `(E13, E18, E25)` with $\lambda_N^{2(N-12)}$ / $\lambda_N^{2(N-9)}$ matches down-quark step ratios within `1.02..1.25x` (`1.02..1.15x` at $M_Z$).

## New relative to existing records
- Relative to `CRY-1767` (`run2003`): executes both halves of its open question — shows `E12 c km(left)` fails $M_Z$ running even under colour mean (and all 8 `run2003` literal-trace passes fail literal trace at $M_Z$), proves Class C's `1+2` block holds across all `12210` multi-storey assignments (`0` broken), and finds the first order-`c` literal-trace passes (`3` at PDG with `p3=1 sym kp(right)`, `3` at $M_Z$ with `dist kp_L*km_R+km_L*kp_R`).
- Relative to `CRY-1759` & `CRY-1766`: combines `E13..E38` $\lambda_n$ products with exact $\kappa_{\max}(N)$ algebraic factors (`kmax*prod_13`) and tests `(E13, E18, E25)` vs `(E18, E25, E38)` step ratios against PDG and $M_Z$.

## Next computation
Test the two order-`c` multi-storey literal-trace candidates (`p3=1 sym kp(right) frame 14,23 J=4X` and `dist ten_mirror kp_L*km_R+km_L*kp_R frame 14,23 J=2X, 3X`) for **up-type quark masses** and **CKM mixing** (`V = U_L^+ D_L`) under both tied and free `(a, b, v)` amounts, and verify whether `E9`'s exact $E_3/E_4$ projection (`CRY-1759`) fixes place `3`'s weight without choosing `1` vs `E12` by hand.
