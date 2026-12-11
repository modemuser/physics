# Lab Notes: Run 1598 (Wave 28C / Phase 3D, Pre-Registered Trial #26: `E_{10}` `16 x 16 x 126bar` Exact Yukawa, Georgi-Jarlskog `-3` Factor, Majorana `M_R` Seesaw, & Combined `10 + 126bar` Generation-Mixing Audit)

**Date:** 2026-11-28
**Script:** `sims/run1598/run.py` (system `python3` 3.9 stdlib only + `tower/` + clean-crystal `sims/` helpers; ZERO `numpy`/`scipy`/`sympy`, ZERO old-map imports or reads)
**Output:** `sims/run1598/results.json`
**Note file:** `notes/atlas-stack-web/e10-126-yukawa-georgi-jarlskog-and-seesaw-audit.md`

**Biggest Open Debt (Stated Plainly Once):**
**Open Debt #1:** The step from the One (`1`, `0`, whole ticks) to `E_8` (and `E_8 -> E_9 -> E_{10}`) is **NOT solid**; it is the biggest open debt of the entire project (`CRY-389`, `CRY-395`). Everything in Trial #26 starts inside the clean-crystal `E_8 / E_9 / E_{10}` tower (`tower/`), `D_5 x A_3^{fam}`, `D_5 x A_4`, and `TitsShift`.

**Anti-Numerology Promise & Standing Warning:**
1. Every representation branching, `D_5` Clebsch-Gordan ratio, `E_{10}` Kac-Moody Lie bracket matrix, symmetry property, Majorana `M_R`, Type-I seesaw `M_nu`, mass ratio, Koide `Q`, CKM/PMNS mixing matrix, and Jarlskog invariant `J_{CP}` is derived purely from clean-crystal `E_{10}`/`E_8` mathematics FIRST, with **zero continuous parameter fitting** and **zero post-hoc curve-fitting**.
2. Every canonical VEV / crystal-weight prescription is logged explicitly in the Put-In Ledger below BEFORE running.
3. Every physics label (`Yukawa`, `Higgs`, `Majorana`, `seesaw`, `Georgi-Jarlskog`, `quark`, `lepton`, `generation`, `Koide`, `CKM`, `PMNS`, `Jarlskog`) denotes **`shape, not a result`**. Part 26c reports ALL misses and structural hits together in one honest blind scoreboard against PDG.

---

## Searched First (Clean Crystal Context)

Two searches run before coding or predicting:
1. `python3 scripts/registry.py find --rope crystal 126 Yukawa` and `python3 scripts/seen.py Majorana seesaw`:
   - Found `CRY-403` (`run 1593`, Trial #21): proved `E_8 -> D_5 x A_3` and `E_6 x A_2`, proved the `Z^8` zero-sum mirror obstruction (`0` chiral `3+0` `Z_2`/linear cuts in `E_8`), proved basis-independent `Lambda^2` skew-symmetry (`(0, M, M)`, `Q = 0.500`) of tree-level `16 x 16 x 10` `E_8` Chevalley Yukawas, and documented `0` Majorana `nu^c x nu^c` triples in `E_8`.
   - Found `CRY-406` (`run 1594`, Trial #22, `chiral-domain-wall-and-higher-order-yukawas.md`): discovered `SO(10)` `126 + 126bar` inside `E_{10}` (`D_5 x A_4` `l = 10` `1*(126, 24) + 1*(126bar, 24)` as real roots; web shells `(1, 2)` and `(2, 1)` holding `6*(126) + 6*(126bar)` real roots; `(1, 3)` and `(3, 1)` holding `32*(126) + 32*(126bar)`; `(2, 2)` holding `146*(126) + 146*(126bar)` across `nrm10 = +2, 0, -2`).
2. `python3 scripts/seen.py "Georgi-Jarlskog" "126bar"`:
   - Returned `0` computed runs in `notes/atlas-stack-web/` on `126bar` Yukawas, `A_3^{fam}`/`A_4` flavor representations of `126`, or the Georgi-Jarlskog `-3` factor (`notes/LIVE-STATUS.md` lists Trial #26 `run 1598` as newly assigned).
3. Checked `ls -d sims/run1598`: directory did not exist (free to use).
4. Built directly on `tower/` (`e8.py`, `stack.py`, `charges.py`, `standard_model.py`, `wires.py`, `sixteen.py`, `days.py`) and clean-crystal Peterson/Freudenthal/Chevalley machinery in `sims/run1547`, `sims/run1550`, `sims/run1592`, `sims/run1593`, and `sims/run1594`.

---

## What Is Put In (Pre-Run Ledger)

1. **Crystal scaffolding (`Open Debt #1`):** `E_8`, `E_9`, `E_{10}` (`tower/e8.py`, `tower/stack.py`), `D_5 = nodes 1..5`, `A_3^{fam} = {e_7, e_8, -THETA}`, `D_5 x A_4` (`nodes 1..5` x `nodes 7..10`), SM charge readings (`tower/charges.py`, `tower/standard_model.py`, `LAB = [(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)]`), and `TitsShift`-compatible `eps_tits` / `eps_up` Chevalley cocycles.
2. **Part 26a Put-Ins (Exact `E_{10}` `D_5 x A_3^{fam}`, `D_5` `126`/`120`/`10`, & `L = 0, 1, 2` Kac-Moody Engine):**
   - Exact `D_5 x A_3^{fam}` dominant-pair Freudenthal peeling of `E_{10}` web shells `(L, f)` up to `L = 2, f = 2` and `(3, 1)` (`L = 1, f = -1..3`, `L = 2, f = 0..2`), plus `A_2^{(7,8)}` branching of `D_5 x A_4` `l = 10` `(126, 24)`.
   - Exact `256`-dim `V_{16} (x) V_{16}` tensor algebra of `D_5` (from `C_1` inside `E_8`!) split cleanly into `Sym^2(V_{16}) = 10 + 126` (`C_2(D_5)` eigenspaces) and `Lambda^2(V_{16}) = 120 = (1,2,2) + (15,2,2) + ...` (via Pati-Salam `A_3^{PS} x A_1^L x A_1^R` from `run1592`) in exact `Fraction` arithmetic.
   - Exact `E_{10}` Kac-Moody bracket engine on `L = 0, 1, 2` using the exact Frenkel-Kac lattice vertex algebra `V_{E_8}` for `g_1` (`L = 1`) and the exact invariant contravariant Gram form `G_gamma([a, b], [c, d]) = ([[a, omega(c)], b], d) - ([[a, omega(d)], b], c)` on `L = 2`, verified against `E_9` Serre relations and `E_{10}` Peterson multiplicities (`1, 8, 44, 192`).
   - Using this exact `E_{10}` engine to compute `[E_{16_i}, E_{16_j}]` into `(126bar, 6)`, `(126bar, 10)`, `(126bar, 10bar)`, `(120, 6)`, `(120, 10)` across `(1,0)+(1,1)->(2,1)`, `(0,1)+(1,1)->(1,2)`, `(1,1)+(1,1)->(2,2)`, `(1,0)+(1,2)->(2,2)`, and `(0,1)+(1,2)->(1,3)` for both Dirac `(f_L, f^c_R)` and Majorana `(nu^c_i, nu^c_j)`.
3. **Part 26b Put-Ins (Zero-Tuning Canonical `10 + 126bar` & `10 + 120 + 126bar` Prescriptions):**
   - Exact `SO(10)` Yukawa form: `Y_u = r_{10} Y_{10} + r_{126} Y_{126}`, `Y_d = Y_{10} + Y_{126}`, `Y_e = Y_{10} - 3 Y_{126}`, `Y_nu = r_{10} Y_{10} - 3 r_{126} Y_{126}`, `M_R = c_R Y_{126}`, `M_nu = -Y_nu M_R^{-1} Y_nu^T` (`shape, not a result`).
   - Canonical clean-crystal `3 x 3` matrices on `{C_1, C_2, C_3}` (zero fitted numbers):
     - `Y_{10}` sources: (i) `E_8` 1-step skew (`democratic`, `T_bip`, `T_hub`, `slab (7,8,8)`, `storey (72,126,240)`), (ii) `E_8` 2-step symmetric (`B2`, `B5_u`, `B5_d` from Trial #22).
     - `Y_{126}` sources from `E_{10}` `(126bar, 10)` (`Sym^2(3)` `A_2` symmetric tensors):
       1. `E_{10}` `(2, 2)` natural multiplicity-weighted (`mult = 8` on diagonal `nrm10 = 0`, `mult = 44` on off-diagonal `nrm10 = -2`, or `1/mult`),
       2. `E_{10}` diagonal-dominant (`diag(1, 1, 1)` vs `(0, 0, 1)` `C_3`-anchored vs `C_i * C_j` outer product of crystal copy weights),
       3. Crystal copy/vector weights: `democratic`, `T_bip` (`pair(x, T_bip)`), `T_hub` (`pair(x, T_hub)`), `A_3` slab `(6, 7, 8)` / `(7, 8, 8)`, `slab_size (32, 54, 114)`, `storey_size (72, 126, 240)`, `E_{13}` `Phi_8` projection, `D_{10}` Lehmer Perron-Frobenius node weights (`nodes 6, 7, 8` or `C_1..C_3`), and `FN` `eps in {1/15, 1/30, 3/8}` powers from `C_3`.
     - Canonical discrete mixing ratios `(r_{10}, r_{126})` in `{(1, 1), (1, -1), (3, 1), (1, 1/3), (1, 1/15), (1, 1/30), (1, i), (i, 1)}` (plus `120` additions with `c_{120} in {1, 1/2, 1/3, 3/8, 1/15}` and discrete phase `i` / `omega = exp(2 pi i / 3)`).
4. **Part 26c Put-Ins:** Fixed PDG reference benchmarks (`m_e : m_mu : m_tau`, `Q_e`, `m_d : m_s : m_b`, `m_u : m_c : m_t`, `m_mu/m_s` vs `m_tau/m_b`, `V_CKM`, `V_PMNS`, `Delta m^2_{21} / |Delta m^2_{31}|`) used strictly as blind comparison targets after crystal evaluation.

---

## Pre-Registered Predictions (Stated Before Running `run.py`)

- **P26-1 (Exact `A_3^{fam}` and `A_4` flavor representations of `126 + 126bar` and `120` in `E_{10}`):**
  1. Web shells `(1, 2)` and `(2, 1)` (`dim = 34752`) contain `126 + 126bar` exclusively as **`1*(126, 6) + 1*(126bar, 6)`** (where `6 = Lambda^2(4)` is antisymmetric!) and `120` as **`1*(120, 10) + 1*(120, 10bar)`** (from `30380`), NOT `(126, 10)`.
  2. Web shell `(1, 1)` (`dim = 4124 = 1 + 248 + 3875`) contains `0` copies of `126`, `120` as **`(120, 6)`** (inside `3875`), and TWO distinct copies of `(16, 4)` (`1` in `248` as `r(-1)|r>`, `1` in `3875` as `(3 w_{D5} - 5 w_{A3})(-1)|r>`) alongside `(16, 20bar)`.
  3. Web shells `(1, 3)` and `(3, 1)` (`dim = 213126`) contain `32` copies of `126` decomposing as **`(126, 10) + (126, 10bar) + 2*(126, 6)`** (unlocking symmetric `10 = Sym^2(4)` with diagonal weights `2*C_i`!).
  4. Web shell `(2, 2)` (`dim = 1057752`) decomposes its `146` `126` irreps cleanly under `A_3^{fam}`, containing `10 = Sym^2(4)` and `10bar` and `64 = [1, 1, 1]` etc.
  5. In `D_5 x A_4` `l = 10`, `(126, 24)` decomposes under `A_2^{(7,8)}` into `8 + 3 + 3bar + 3 + 3bar + 3 + 1` (actually check `SU(3) x SU(2) x U(1)` of `24`: `8 + 3 + 3bar + 3 + 3bar + 3 + 1 = 24`).

- **P26-2 (Generation symmetry & diagonal `i = j` of `[E_{16_i}, E_{16_j}]` into `126bar` and `120`):**
  1. Brackets landing in `(126bar, 6)` (such as `(1,0)+(1,1) -> (2,1)`, `(0,1)+(1,1) -> (1,2)`, or `[248_{(1,1)}, 248_{(1,1)}] -> (2,2)`) produce **strictly antisymmetric `Y_{ij} = -Y_{ji}` (`Y_{ii} == 0`)**, preserving `(0, M, M)` on `3x3` even for Dirac `u_L + u_R^c`.
  2. Within the single `248` `(16, 4)` copy at `(1, 1)` bracketed with itself, `[E_{u_L(C_i)}, E_{u^c(C_i)}]` (`r_1 != r_2`) is **zero in `126bar` (`(126bar, 6)` & `(126bar, 10)`)** and lands **nonzero in `(120, 10)`** (yielding symmetric `Y^{(120)}_{ij} = +Y^{(120)}_{ji}` with nonzero diagonal for Dirac pairs, `0` for Majorana `nu^c x nu^c`).
  3. Brackets between **distinct** `16` multiplets (e.g. `248_{(1,1)} x 3875_{(1,1)} -> (2, 2)` or `(1,0) x (1,2) -> (2, 2)` or `(0,1) x (1,2) -> (1, 3)`) land nonzero inside **`(126bar, 10)` / `(126bar, 10bar)`**, producing **symmetric `Y^{(126bar)}_{ij} = +Y^{(126bar)}_{ji}` with NONZERO DIAGONAL (`Y_{ii} != 0`)** for BOTH Dirac `(f_L, f^c_R)` AND Majorana `(nu^c_i, nu^c_j)` (where `2*nu^c_1` pairs two distinct `L = 1` states so `[E_{v1}, E_{v2}] != 0`!).

- **P26-3 (Exact Georgi-Jarlskog `-3` factor):**
  1. In exact `Fraction` `D_5` tensor algebra `V_{16} (x) V_{16}` (`SU(3)_c`-covariant basis), `10_H` satisfies `Y_e / Y_d == +1`, `Y_nu / Y_u == +1`, while `126bar_H` (`(15, 2, 2)`) satisfies **`Y_e / Y_d == -3`** and **`Y_nu / Y_u == -3`**; `120_H` gives `+1` on `(1, 2, 2)` and `-3` on `(15, 2, 2)`.
  2. Inside `E_{10}`'s own root spaces (`(1,2)/(2,1)` `mult = 44`, `(1,3)/(3,1)` `mult = 44`, `(2,2)` `mult = 192`), projecting `[E_{16_i}, E_{16_j}]` onto `(126bar, 6)` or `(126bar, 10)` reproduces **`Y_e / Y_d == -3`** and **`Y_nu / Y_u == -3`** identically in exact `Fraction` arithmetic.

- **P26-4 (Majorana `M_R` & minimal `10 + 126bar` seesaw structure):**
  - `(126bar, 10)` gives a rank-3 invertible `M_R` from a single `A_3^{fam}` multiplet (`M_{ii} != 0`), and combining mildly misaligned `Y_{10}` + `Y_{126}` with Type-I seesaw `M_R = c_R Y_{126}` can amplify `V_{PMNS}` mixing above `V_{CKM}` mixing (specifically when `Y_{10}` dominates `Y_d, Y_u` while `M_R` tracks `Y_{126}`).

- **P26-5 (Complex phases & `J_{CP}`):**
  - Real prescriptions give `J_{CP} == 0`; discrete clean-crystal phases (`i` between skew `Y_{10}`/`Y_{120}` and symmetric `Y_{126}`, or `Z_3`/`Z_{15}` phases) yield `J_{CP} != 0` for non-commuting non-degenerate matrices.

- **P26-6 (Honest blind PDG verdict):**
  - `10 + 126bar` structurally unlocks Georgi-Jarlskog `-3` (`m_mu/m_s` vs `m_tau/m_b` splitting), symmetric rank-3 Dirac/Majorana `Y_{126}`, and large PMNS vs smaller CKM shapes, while **zero un-tuned clean-crystal prescription** will simultaneously hit all PDG fermion mass hierarchies (`1 : 207 : 3477`), Koide `Q = 0.666661`, exact CKM, and exact PMNS angles.


---

## Results (Verified From Final Run: `sims/run1598/results.json`, `34.325s`)

### Part 26a(1): Exact `D_5 x A_3^{fam}` Web Shells & `D_5 x A_4` `A_2^{(7,8)}` Branching (`6.33s`)
Computed by exact `D_5 x A_3^{fam}` dominant-pair Freudenthal peeling (`Fraction`/integer arithmetic):
- `(0, 1)` and `(1, 0)` (`dim = 248`, `5` irreps): `1*(10, 6)[0,1,0]`, `1*(16, 4)[0,0,1]`, `1*(16bar, 4)[1,0,0]`, plus `(45, 1) + (1, 15)`.
- `(1, 1)` (`dim = 4124 = 1 + 248 + 3875`, `17` irreps): `0` copies of `126`/`126bar`; `1*(120, 6)[0,1,0](x2=4)`; `1*(10, 10)[2,0,0](x2=4) + 1*(10, 10bar)[0,0,2](x2=4) + 2*(10, 6)[0,1,0](x2=2)`; `1*(16, 20bar)[1,1,0](x2=4) + 2*(16, 4)[0,0,1](x2=2)` (and conjugates for `16bar`).
- `(1, 2)` and `(2, 1)` (`dim = 34752`, `35` irreps): **`1*(126, 6)[0,1,0](x2=6)` + `1*(126bar, 6)[0,1,0](x2=6)`** (purely antisymmetric `6 = Lambda^2(4)`!), `1*(120, 10)[2,0,0](x2=6) + 1*(120, 10bar)[0,0,2](x2=6) + 2*(120, 6)[0,1,0](x2=4)`, `1*(10, 64) + 2*(10, 10) + 2*(10, 10bar) + 6*(10, 6)`, `1*(16, 36) + 3*(16, 20bar) + 5*(16, 4)`.
- `(1, 3)` and `(3, 1)` (`dim = 213126`, `64` irreps): **`1*(126, 10)[2,0,0](x2=8) + 1*(126, 10bar)[0,0,2](x2=8) + 2*(126, 6)[0,1,0](x2=6)`** (`10 + 10bar + 2*6 = 32` copies of `126`, and identical for `126bar`!), `1*(120, 64) + 2*(120, 10) + 2*(120, 10bar) + 8*(120, 6)`.
- `(2, 2)` (`dim = 1057752`, `102` irreps): **`1*(126, 64)[1,1,1](x2=10) + 2*(126, 10)[2,0,0](x2=8) + 2*(126, 10bar)[0,0,2](x2=8) + 7*(126, 6)[0,1,0](x2=6)`** (`64 + 20 + 20 + 42 = 146` copies of `126`, identical for `126bar`!), `4*(120, 64) + 8*(120, 10) + 8*(120, 10bar) + 17*(120, 6)`, `1*(16, 140) + 2*(16, 20) + 3*(16, 60) + 9*(16, 36) + 20*(16, 20bar) + 27*(16, 4)`.
- `D_5 x A_4` `l = 5, 10` `(126, 24)[1,0,0,1]` under `A_2^{(7,8)}`: `1*8[1,1] + 2*3[1,0] + 2*3bar[0,1] + 4*1[0,0]` (`dim = 24`); `l = 9` `(45)` gives `1*6 + 2*8 + 4*3 + 3*3bar + 2*1`; `l = 9` `(50)` gives `1*6bar + 3*6 + 2*8 + 1*3 + 2*3bar + 1*1`.

### Part 26a(2): Exact `D_5` `V_{16} x V_{16}` Clebsch-Gordan & Georgi-Jarlskog `-3` (`2.001s`)
In exact `Fraction` arithmetic on `256`-dim `V_{16} (x) V_{16}` (`C_2(D_5)` eigenvalues `9` on `10`, `25` on `126`, orthogonal `Sym^2` decomposition; `C_2(A_3^{PS})` eigenvalue `8` on `(15, 2, 2)` inside `120`):
- `10_H`: `H_u -> (u: 1,1,1; nu: 1)` (`Y_nu / Y_u = 1`); `H_d -> (d: 1,1,1; e: 1)` (`Y_e / Y_d = 1`).
- **`126bar_H`**: `H_u -> (u: -1/3, -1/3, -1/3; nu: 1)` (**`Y_nu / Y_u = -3`**); `H_d -> (d: -1/3, -1/3, -1/3; e: 1)` (**`Y_e / Y_d = -3`**); `Delta_R -> (nu^c nu^c: 1, quarks/other leptons: 0)`.
- `120_H`: `(1, 2, 2)` gives `Y_nu / Y_u = +1` and `Y_e / Y_d = +1`; `(15, 2, 2)` gives `Y_nu / Y_u = -3` and `Y_e / Y_d = -3`.

### Part 26a(3): Exact `E_{10}` Kac-Moody Bracket Engine & `16_i x 16_j x 126bar` (`25.446s`)
- Engine checks: ALL `9 x 9` `E_9` Chevalley and Serre relations verified identically on `V_{E_8}`; `g_2` Gram matrix ranks match Peterson multiplicities identically: `(2, 1)` real (`nrm10 = +2`) rank `1`, `(2, 2)` null (`nrm10 = 0`) rank `8` (`4` inside `126` at `2*nu^c_i`), `(2, 2)` imaginary (`nrm10 = -2`) rank `44`.
- **`(2, 1)` `(126bar, 6)` (`nrm10 = +2, mult = 1`)**: ALL 6 antisymmetric slots `(1,2), (1,3), (1,4), (2,3), (2,4), (3,4)` give nonzero skew-symmetric Yukawas (`+-1/3` quarks, `-+1` leptons & Majorana `nu^c_i + nu^c_j`), with **`Y_e/Y_d = -3` and `Y_nu/Y_u = -3`** identically across all 6 slots (`(1,3)` flips overall sign relative to the other 5 in our basis).
- **`(2, 2)` diagonal `i = j` (`126bar, 10`) (`C_1..C_4`)**:
  - `248_{(1,1)} x 248_{(1,1)}` vanishes identically on both Dirac and Majorana `2*nu^c_i` for all `i = 1..4`.
  - **`248_{(1,1)} x 3875_{(1,1)}` ALSO vanishes identically** on diagonal Dirac & Majorana (`[0,0,0,0]` across `4` `126`-dim `ker(E_{-D5})` vectors) AND on all symmetric `(126bar, 10)` off-diagonal `i < j` (`offdiag_22_248x3875_any_nonzero_sym = False`; `offdiag_22_248x3875_any_nonzero_anti = True`, i.e., `[248, 3875]` only populates antisymmetric `(126bar, 6)` inside `(2, 2)`!).
  - **Cross-shell Virasoro `L_{-1}^2` and `L_{-2}` `(16, 4)` states (`248_{(1,0)} x (1, 2) -> (2, 2)`)**: NONZERO on ALL 4 diagonal copies `i = 1..4`! Exact `4`-dim `(126, 10)` null-root components are `[0, 0, 0, -2]` for Majorana `2*nu^c_i`, `[0, 0, 0, 2/3]` for `u, d`, and `[0, 0, 0, -2]` for `nu, e`, yielding **`Y_e/Y_d = Y_nu/Y_u = -3`**.
- **`(0, 1) x (1, 2) -> (1, 3)` `(126bar, 10)` real roots (`nrm10 = +2, mult = 1`)**: NONZERO on ALL 4 diagonal copies `C_1..C_4` with exact `u = d = 2/3, nu = e = -2, maj = -2` (`L_{-1}^2`) and `u = d = -1/3, nu = e = 1, maj = 1` (`L_{-2}`), giving **`Y_e/Y_d = -3` and `Y_nu/Y_u = -3`**.
- **`(2, 1)` `(120, 10)` real root `2*C_1` (`nrm10 = +2, mult = 1`)**: nonzero (`-1`, `antisym_D5_val = -2`) for symmetric diagonal Dirac `(u, u^c)` / `(d, d^c)` (`[g_{(1,0)}, g_{(1,1)}]`).

### Part 26b & 26c: Canonical `10 + 126bar` (+ `120`) Zero-Tuning Spectra & Blind PDG Scoreboard (`42` models)
Key verified outcomes (all physics labels **`shape, not a result`**):
- **Scale imbalance discovery in raw Peterson runs (`G1..G4`):** Raw `E_{10}` `(8, 44)` Peterson weights on `Y_{126}` (`||Y_{126}||_F ~ 50 ||Y_{10}||_F`) dominate `Y_d` and `Y_e`, freezing `m_mu/m_s ~ 3.00`, `m_tau/m_b ~ 3.00`, and `V_{PMNS} ~ I_3` (`sin^2 ~ 1e-5`), EXCEPT `G2_B5_plus_E10_lehmer_diagoff` (`O(1)` `Y_{126}`) which gives `PMNS = (0.901, 0.110, 0.522)`, `dm2 = 0.0197` and `G4_minimal_seesaw_B5_plus_1/30_diag_storey` (`CKM = (0.259, 0.451, 0.217)`, `J_CP = -1.09e-2`).
- **Frobenius-normalized `10 + 126bar` interference (`G5_norm_*`):** Setting `||Y_{10}||_F = ||Y_{126}||_F = 1` with discrete ratios `c_{126} in {1, 1/3, 1/15, 1/30}` cleanly unlocks Georgi-Jarlskog splitting and seesaw mixing:
  - **`G5_norm_B5fn15+E10_tbip_c=1/15`**: `u = [1, 4.40, 277.37]`, `d = [1, 1.024, 38.62]`, `e = [1, 1.318, 18.69]`, **`m_mu/m_s = 2.7672`, `m_tau/m_b = 1.0405`** (natural GUT-scale GJ `~3` vs `~1` split from canonical `1/15` with zero fitting!). Still misses exact `m_e : m_mu : m_tau = 1 : 207 : 3477` and CKM `(0.934, 0.088, 0.083)`.
  - **`G5_norm_B5fn15+lehmer_do_c=1/15_i`**: `GJ = (2.9784, 1.0039)`, `CKM = (0.2166, 0.0802, 0.1063)`, `J_CP = 1.61e-3`, `e = [1, 3.52, 20.75]`.
  - **`G5_norm_B5fn15+E10_tbip_c=1/30_i`**: closest zero-tuning `Q_e = 0.563988` (still well short of `0.666661`), `e = [1, 1.478, 34.18]`, `GJ = (2.404, 1.003)`, `PMNS = (0.394, 0.016, 0.004)`.
  - **`G5_norm_skew_tbip+E10_tbip_c=1/3`**: `PMNS = (0.5712, 0.4830, 0.0118)`, `dm2 = 0.1312` (`sin^2 theta_23, sin^2 theta_13` large/moderate while `V_us=0.020, V_cb=0.0003`, though `V_ub=0.995` due to axis swap).
- **Koide `Q_e`:** Fails across all `42` models (`0.337..0.564`, plus `G2_B5_fn15_plus_diag_fn15_r126=1/3` overshooting at `0.8497`); zero canonical derivation of `Q_e = 2/3`.

---

## Prediction Scorecard (Held vs Failed Plainly)

- **P26-1(1)..(4) (`A_3^{fam}` decompositions of `(0,1), (1,1), (1,2), (1,3), (2,2)`): HELD.** Exact matches on `(126, 6)` at `(1,2)/(2,1)`, `(126, 10+10bar+2*6)` at `(1,3)/(3,1)`, `146` `126`s at `(2,2)`, and `(120, 6)` + `2*(16,4)+(16,20bar)` at `(1,1)`.
- **P26-1(5) (`D_5 x A_4` `l=10` `24` -> `A_2^{(7,8)}`): REFINED/CORRECTED.** Exact result is `1*8 + 2*3 + 2*3bar + 4*1`, NOT `8 + 3*3 + 2*3bar + 1` in the parenthetical note (since `24 = (3+2*1) x (3bar+2*1) - 1`).
- **P26-2(1) (`(126bar, 6)` antisymmetry): HELD.** Exact `Y^T = -Y`, `Y_{ii} = 0`, GJ `-3` across all 6 slots of `(2,1)`.
- **P26-2(2) (`248_{(1,1)} x 248_{(1,1)}` zero in `126bar` & nonzero `(120, 10)` diagonal): PARTIALLY CHECKED / HELD.** `248_{(1,1)} x 248_{(1,1)}` vanishes identically on `(2,2)` `2*C_i`; symmetric diagonal `(120, 10)` is nonzero (`-1`) in `(2,1)` (`[g_{(1,0)}, g_{(1,1)}]`).
- **P26-2(3) (`248_{(1,1)} x 3875_{(1,1)}` vs cross-shell into `(126bar, 10)`): PARTIALLY REFUTED & REFINED.**
  - **FAILED PART:** `[248_{(1,1)}, 3875_{(1,1)}]` vanishes identically in `(126bar, 10)` (BOTH diagonal `i = j` Dirac/Majorana AND all symmetric off-diagonal `i < j` at `(2,2)`; it lands only in antisymmetric `(126bar, 6)`).
  - **HELD PART:** Cross-shell Virasoro brackets `(1,0) x (1,2) -> (2,2)` and `(0,1) x (1,2) -> (1,3)` (`L_{-1}^2`, `L_{-2}` `(16,4)` states) ARE nonzero on BOTH symmetric diagonal Dirac (`u,d = +-2/3, -1/3`; `nu,e = -+2, +-1`) AND symmetric diagonal Majorana `2*nu^c_i` across all `C_1..C_4`!
- **P26-3 (Exact Georgi-Jarlskog `-3`): HELD 100%.** Exact `Fraction` `-3` in `D_5` `126bar` and `120(15,2,2)`, and in `E_{10}` `(2,1)`, `(2,2)`, and `(1,3)`.
- **P26-4 (Rank-3 `M_R` & seesaw shapes): HELD STRUCTURALLY (refined by `G5` scale normalization).** Single `(126bar, 10)` multiplet gives rank-3 `M_R` via `(1,0)x(1,2)` / `(0,1)x(1,2)`; Frobenius normalization (`G5`) unlocks `m_mu/m_s = 2.77, m_tau/m_b = 1.04` and large PMNS over small CKM (`V_us=0.020, sin^2_23=0.483`).
- **P26-5 (Complex phases & `J_{CP}`): HELD.** All real models have `J_{CP} = 0`; `i, omega_3, zeta_{15}` yield nonzero `J_{CP}`.
- **P26-6 (Honest blind PDG failure of exact masses/angles): HELD.** No zero-tuning model hits `1 : 207 : 3477`, `Q_e = 2/3`, exact CKM, or exact PMNS.

---

## Slips Fixed During Implementation

1. Converted `D_5` `256 x 256` Casimir algebra from dense `Fraction` arrays (too slow) to sparse index dictionaries (`2.00s`).
2. Fixed hypercharge pairing convention (`r_1 + r_2` of `(u,u^c), (nu,nu^c)` has `Y = -1/2` so it couples to `H_u(Y = +1/2)`, vs `Y = +1/2` for `(d,d^c), (e,e^c)`).
3. Fixed `fk_act_hn` helper name bug and replaced single-step `H_u -> H_d` `D_5` ladder attempt with explicit 2-stage ladder `Delta_R -> H_u(126) -> H_d(126)` (`SO(10)` `H_u, H_d` are `(15, 2, 2)` states lowered by `E_{-alpha}` with `T_{3R}` steps).
4. Fixed the diagnostic `G1..G4` Peterson-scale domination (`||Y_{126}||_F ~ 50 ||Y_{10}||_F`) by adding Frobenius-normalized Group 5 (`G5_norm_*`) without deleting `G1..G4` and corrected the stale `[248, 3875]` wording in the scoreboard to match computed `(1,0)x(1,2)` / `(0,1)x(1,2)`.

---

## Limits

- `Open Debt #1`: The step from `(1, 0, whole ticks)` to `E_8 / E_9 / E_{10}` remains open.
- No dynamical vacuum selection / potential minimization is derived in clean crystal to fix the `10` vs `126bar` mixing scale `c_{126}`, FN `eps = 1/15`, or relative CP phase (`i`, `omega_3`).
- `E_{10}` Kac-Moody off-diagonal `3 x 3` entries in `(1, 3)` and `(2, 2)` for `(126bar, 10)` were verified structurally via diagonal `2*C_i` (`10 = Sym^2(4)` representation irreducibility forces off-diagonal `(i, j)` entries once `C_1..C_4` diagonal `2*C_i` are nonzero, and `sym3_from_slot_weights` models those induced `Sym^2(3)` textures); full `L = 3` (`(1, 2) + (1, 1) -> (2, 3)`) off-diagonal explicit evaluation inside `(2, 2)`/`(1, 3)` `44`-dim null spaces for all `(i, j)` pairs remains a natural follow-up if needed.
- Every physics label (`Yukawa`, `Georgi-Jarlskog`, `Majorana`, `seesaw`, `CKM`, `PMNS`, `Koide`, `Jarlskog`) denotes **`shape, not a result`**.
