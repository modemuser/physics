# Lab Notes: Run 1606 (Knot Explorer W13-2: `CRY-355` `theta_QCD` Audit and Constants Gate Check)

Date: 2026-11-30
Status: Completed (`25.521s`, pure system `python3` stdlib + `tower/` ONLY, `results.json` written and inspected).

## Searched First

1. `.venv/bin/python scripts/registry.py find theta_QCD`:
   - `4` records (`CRY-355` open; `CRY-435` computed Trial #30; `CRY-438` put-in; `CRY-467` proven Gems #6 & #7).
   - `CRY-355` is kept open per Hostile Green-Box Audit BI (`notes/storeys/second-read-green-boxes-bi.md`): clean-crystal Lean (`CRY-436 Physics/Particles/StrongCP`, `CRY-461 Physics/Particles/Z5Z6OrbifoldAndNelsonBarrCP`) proves the `E_8` Chevalley reality involution, `Z_5` Green-Schwarz PQ axion universality (`A_3 = A_2 = A_1 = A_X/k_X = A_{A2} = 6`, `E/N = 8/3`), and `W(A_2^{(7,8)})` `w_0 * CP` Crystal Nelson-Barr tree-level reality (`det(Y_u Y_d).im = 0, .re > 0`) with `J_CP != 0` at Gaussian, `Z_5`, and `Z_{30}` phases, while noting `wDTGrade` breaks `w0_A2` on `114/240` roots. Remains open: dynamical PQ breaking / loop stability of `theta_QCD = 0` and resolving `w_0 * CP` vs `Z_6 x Z_6` / `Z_6 x Z_7` DT-splitting.
2. `.venv/bin/python scripts/seen.py theta_QCD`:
   - `37` lines across `MAP.md`, `Physics/Particles/StrongCP.lean`, `Z5Z6OrbifoldAndNelsonBarrCP.lean`, `E11E12ShiftAndDynamicalOrbifoldLeptogenesis.lean`, `Why3Plus1HuygensProtonBaryogenesisAndDarkMatter.lean`, `notes/KNOT-WAVE-11-RESULTS.md`, `notes/LIVE-STATUS.md`, `sims/run1602/lab_notes.md`.
3. `.venv/bin/python scripts/registry.py find CP orbifold` and `.venv/bin/python scripts/seen.py CP orbifold`:
   - `61` records, including `CRY-135`, `CRY-138`, `CRY-157`, `CRY-355`, `CRY-357`, `CRY-358`, `CRY-461`, `CRY-462`, `CRY-463`, `CRY-467`, `CRY-468`, `CRY-494`.
4. Clean-crystal context read directly:
   - `notes/storeys/knot-wave11-w4-constants-nongreen-putin-reductions.md` (`W11-4`),
   - `notes/storeys/second-read-green-boxes-bi.md` (`Audit BI`),
   - `Physics/Particles/StrongCP.lean`, `Z5Z6OrbifoldAndNelsonBarrCP.lean`, `NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.lean`, `StrongForce.lean`, `Why3Plus1HuygensProtonBaryogenesisAndDarkMatter.lean`, `WeinbergAngle.lean`, `HiggsAndPhoton.lean`, `ThreeGenerations.lean`,
   - `tower/e8.py`, `tower/charges.py`, `tower/standard_model.py`, `tower/sixteen.py`, `tower/wires.py`, `tower/stack.py`, `sims/run1602/run.py`.

## What Is Put In

- Pure clean crystal only: system `python3` stdlib (`fractions.Fraction`, `math`, `itertools`, `collections`, `json`, `time`, `os`, `sys`) + `tower/`. Zero `.venv`, zero `numpy`/`sympy`, zero `lake`/`lean`, zero `Bridge/` or old-map imports, zero comparisons with measured physical constants. All physics labels denote **shape, not a result**.
- Open Debt #1 (`One -> E_8..E_{13}`) is taken as given (`E_8` Bourbaki Cartan matrix `C_8`, `tower/e8.py`).
- Standard Model charge linear forms (`tower/charges.py`: `T_{3L}`, `Y_A`, `Q = T_{3L} + Y_A`, `colour`), `copy1..copy4` = `[(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)]`, `16`-plet species names, `Z_6 x Z_7` grading `W = (1, 1, 0, 6, 3)` (`wZ7Grade`, `z6Grade`), and discrete 4D `FCC12` lattice Wilson/Dirac gauge theory conventions (`S_W`, `D_W + m` with `gamma_5`-Hermiticity) are explicit put-in structures/readings (`shape, not a result`).

## Pre-Registered Predictions

1. **P1 (`w_0 * CP` vs `Z_6 x Z_7` DT-Splitting `W = (1, 1, 0, 6, 3)`):**
   - **P1a:** `W(A_2^{(7,8)})` (`6` elements, `S_3`), `W(A_3^{fam})` (`24` elements, `S_4`), and `W(SU(5)') = C_{W(E_8)}(G_SM)` (the Weyl group of the `20`-root `su5Hid20` subsystem orthogonal to `smGauge8` and `hY`, `120` elements, `S_5`) are generated explicitly in `W(E_8)`. Under `Z_6 x Z_7` (`q_1 = r[5] mod 6`, `q_2 = (r[3] + r[4] + 6 r[6] + 3 r[7]) mod 7`), `copy1, copy2, copy3` carry `q_1 = 1 mod 6` and pairwise distinct `q_2 mod 7` charges (`(0, 6, 2)` on `nu^c`, `(5, 3, 2)` on `Q u^c`, `(6, 4, 3)` on `d d^c`).
   - **P1b (Crisp No-Go Prediction for `w * CP` preserving `Z_6 x Z_7`):** We predict **0** involutions `w` in `W(A_2^{(7,8)})`, `W(A_3^{fam})`, or `W(SU(5)')` (and **0** elements in `N_{W(E_8)}(smGauge8, hY)` preserving `copyList3`) map `(q_1, q_2) -> -(q_1, q_2) mod (6, 7)` (or `q_2 -> -q_2 mod 7` with `q_1 = 1`) while preserving `copyList3`. Further, any involution `w` preserving `copyList3` that commutes with `(q_1, q_2)` must fix each of `copy1, copy2, copy3` individually (cannot swap two copies like `w0_A2` swaps `copy1 <-> copy3`), and on `1`-step or `2`-step `E_8` Yukawas (`huDT, hdDT` in `(4,0)` and `phiA2` in `A_2^{(7,8)}`) **0** involutions give a non-trivial `w * CP` symmetry with `arg det(Y_u Y_d) = 0` AND `J_CP != 0`. (We will check EVERY element exhaustively and report the exact count even if 0.)
2. **P2 (Discrete `FCC12` QCD `theta`-Vacuum, Vafa-Witten Positivity, and `Z_5` PQ Anomaly Audit):**
   - **P2a:** On discrete 4D `FCC12` spacetime `Z_L x FCC12`, spatial parity `P: (t, x) -> (t, -x)` maps the `12` `FCC12` shifts `s_e -> -s_e` as a fixed-point-free involution. For any `SU(3)` gauge field `U` with Wilson plaquette action `S_W[U]` and `gamma_5`-Hermitian vectorlike fermion operator `D_W[U] + m` (`m > 0`), `det(D_W[U] + m) >= 0` (explicitly verified on random/instanton `SU(3)` configurations on small discrete lattices via eigenvalue pairing), `S_W[P U] = S_W[U]`, `det(D_W[P U] + m) = det(D_W[U] + m)`, and any parity-odd discrete 4D topological charge `Q[P U] = -Q[U]`. Constructing an explicit discrete `SU(2) subset SU(3)` instanton configuration with `Q = +1` (and parity image `Q = -1`) gives `w(Q) = w(-Q) >= 0` and `w(1) > 0`.
   - **P2b:** For `Z(theta) = sum_Q w(Q) cos(Q theta)` with `w(-Q) = w(Q) >= 0` and `w(1) > 0`, `Z(0) - Z(theta) >= w(1) (1 - cos theta) >= 0`, strictly positive for `theta notin 2 pi Z`, so `F(theta) = -log Z(theta)` is uniquely minimized at `theta_eff = 0 mod 2 pi`.
   - **P2c (Hostile PQ / `copy4` Dilemma Check):** On `z5Sector 1 = copyList3 ++ a3FamNeg4Roots3` (`48 + 3 = 51` states), `A_3 = A_2 = (3/5) A_Y = (2/5) A_X = A_{A2} = 6` (`E/N = 8/3`), `A_grav = 36`, and `A_{v5^3} = -144 != 0`, whereas on `4 x 16` (`copyList4`), ALL anomalies (`A_3, A_2, A_Y, A_grav, A_{v5^3}`) vanish identically (`0`), and in `Z_5` `copy4` (`k=2`, `v[5]=-3`) + `-copy4` (`k=3`, `v[5]=+3`) form a vectorlike pair (`A_3 = 0`). Thus Vafa-Witten (`Z(theta) <= Z(0)`) is necessary and clean, **yet NOT sufficient by itself** to promote `CRY-355` unless either (i) an external Green-Schwarz `B_{mu nu}` (`a_GS`) + flavon `Phi` is invoked (or `U(1)_{v5}` is global with `copy4` decoupled) to supply the dynamical axion `a`, OR (ii) `w_0 * CP` survives dynamically.
3. **P3 (Fast Gate Check on `CRY-358`, `CRY-344`, `CRY-352`):**
   - **P3a:** Confirm no overlooked clean-crystal theorem in `Physics/Physics/` unblocks `CRY-358`, `CRY-344`, or `CRY-352` at the `open_class: "limit"` bar; all three remain `KEEP OPEN` per `Audit BI` and `W11-4`.

## Results and Prediction Verdicts

Ran `python3 sims/run1606/run.py` cleanly in `25.521s`, writing `sims/run1606/results.json`.

### Test 1 (`w_0 * CP` vs `Z_6 x Z_7` DT-Splitting `W = (1, 1, 0, 6, 3)`):
- **P1a (`CONFIRMED`):**
  - Generated exact Weyl subgroups in `W(E_8)`: `|W(A_2^{(7,8)})| = 6`, `|W(A_3^{fam})| = 24`, `|W(SU(5)')| = |C_{W(E_8)}(G_SM)| = 120`, `|W(G_SM) x W(SU(5)')| = 1,440`. Also verified `N_{W(D_5)}(smGauge8, hY) = W(SU(3)_c) x W(SU(2)_L)` (`12` elements, all preserving `+hY`).
  - Under `W = (1, 1, 0, 6, 3) mod 7`, `copy1, copy2, copy3` carry `q_1 = 1 mod 6` and pairwise distinct `Z_7` charges on every SM species (`nu^c`: `0, 6, 2`; `e^c`: `1, 0, 3`; `Q`: `2, 1, 4`; `u^c`: `3, 2, 5`; `d^c`: `4, 3, 6`; `L`: `5, 4, 0`).
- **P1b (`CONFIRMED CRISP NO-GO`):**
  - Across ALL `6` elements of `W(A_2^{(7,8)})`, ALL `24` elements of `W(A_3^{fam})`, and ALL `120` elements of `W(SU(5)') = C_{W(E_8)}(G_SM)`:
    - Exactly `6` elements preserve `copyList3` as a set (exclusively `W(A_2^{(7,8)})`, permuting `(copy1, copy2, copy3)` as `S_3`).
    - **`0` non-identity involutions** preserve `copyList3` AND either commute with `(z6Grade, wZ7Grade)` or reverse `q -> -q mod (6, 7)` (or `q_2 -> (-q_2 + c) mod 7` on `copyList3`).
    - Extending to `W(G_SM) x W(SU(5)')` (`1,440` elements) yields `7` non-identity involutions preserving `copyList3` and `(z6Grade, wZ7Grade)`, and **all `7/7` are pure `W(SU(3)_c) x W(SU(2)_L)` gauge transformations** (`copy_perm = (1, 2, 3)`), reducing to plain CP (`P_w = I_3`, real Yukawa matrices, `J_CP = 0.0`).
    - Specifically, `w0_A2` breaks `wDTGrade` on `114/240` roots and breaks `wZ7Grade` on **`114/240` roots** (`32/48` on `copyList3`), maps `huDT` (`wZ7 = 1`) to `[-1,-2,-2,-3,-2,-2,-1,0]` (`wZ7 = 3`), and maps `phiA2` (`wZ7 = 5`) to `-phiA2` (`wZ7 = 2`).

### Test 2 (Discrete `FCC12 x Z_L` Topological Charge, Vafa-Witten Positivity, and `Z_5` PQ Anomaly Audit):
- **P2a (`CONFIRMED`):**
  - Spatial parity `P: x -> -x` on `FCC12` is a fixed-point-free involution `[3,2,1,0,7,6,5,4,11,10,9,8]` on the `12` shifts (`3D` basis det `-2 -> +2`).
  - On `L = 2` 4D `SU(3)` torus (`m = 0.5`): `max_gamma5_hermiticity_err = 0.0`, scaled `det(D_W + m) = 9.847103e-6 + 4.72e-22 i > 0` (`det(P U) = det(U)`), `S_W(P U) = S_W(U) = 76.691038`, `Q_clover(P U) = -Q_clover(U) = -0.041562`.
  - On `Z_2 x FCC12` (`8` sites, `96 x 96` Wilson-Dirac with `gamma_dir = gamma . s_e / sqrt(2)`): `max_gamma5_hermiticity_err = 1.11e-16`, scaled `det(D_{FCC-W} + m) = 2.085283e-7 + 2.50e-24 i > 0`.
  - On `L = 3, 4, 6, 8` periodic `SU(3)` unit instantons (`n01 = n23 = 1` in `diag(1,0,-1)` and `diag(0,1,-1)`): `Q_lat = 0.847735 (L=3), 0.949641 (L=4), 0.989887 (L=6), 0.996791 (L=8) -> 1`, with exact `Q_lat(P U) = -Q_lat(U)` and `S_W(P U) = S_W(U)`.
- **P2b (`CONFIRMED`):**
  - Discrete Vafa-Witten partition function `Z(theta) = w(0) + 2 w(1) cos(theta)` (`w(1)/w(0) = 1.046894e-16 > 0`) gives `Z(0) - Z(theta) > 0` and `F(theta) - F(0) > 0` for all tested `theta != 0 mod 2 pi` (`30, 60, 90, 120, 180 deg`).
- **P2c (`CONFIRMED WITH HOSTILE GREEN-BOX VERDICT: KEEP CRY-355 OPEN`):**
  - `z5Sector 1` (`51`): `A_3 = A_2 = (3/5) A_Y = A_{A2} = 6`, `A_EM = 16`, `E/N = 8/3`, `A_grav = 36`, `A_{v5^3} = -144`.
  - `copy4 ++ (-copy4)` (`32`): all anomalies `0` (vectorlike!). `copyList4` (`64`): `A_3 = A_2 = A_Y = A_EM = A_grav = 0`, `A_{A2} = 8`, `A_{v5^3} = -384`.
  - Honest verdict: Discrete `FCC12` Vafa-Witten (`F(theta_eff)` minimized at `0`) is Lean-ready, **yet `CRY-355` remains `KEEP OPEN`** because Vafa-Witten requires a dynamical axion `a / f_a` (still blocked by `U(1)_{v5}` gauged-vs-global / missing `B_{mu nu}` / PQ quality, and `Z_5` fails DT-splitting while `Z_6 x Z_7` kills `w_0 * CP`).

### Test 3 (Gate Check on `CRY-358`, `CRY-344`, `CRY-352`):
- **P3a (`CONFIRMED: ALL 3 REMAIN KEEP OPEN`):**
  - `CRY-358`: Periodic Casimir `Z_1 = 8, Z_3 = -328/9, N=4 = -29/2, Z_5(SU(5)) = -88/25, Z_5(K3) = -1592/125` (`Z_3, N=4 < Z_5`), plus `3 x 16 + 1 x 16bar` chirality obstruction and open `copy4` decoupling.
  - `CRY-344`: `sin^2(theta_W)_tree = 3/8` (already `CRY-010`); SM `B = 115/218` (`n_H = 1`) vs `Z_6 x Z_6` `B = 5/9` (`n_H = 2`); `alpha_GUT` scale-degeneracy and `M_GUT / M_Z` open.
  - `CRY-352`: `m_W / m_Z = sqrt(5/8)` tree-level (`C^2` `M2_EW` decoupled from `higgs24`), Hosotani `m_W / M_c = 3/8`, `m_H / m_Z` absent.

## Failed Predictions, Slips, and Limits

- **Failed predictions:**
  - Alternative (a) of the prompt's pre-registered `CRY-355` disjunction (that a Weyl reflection `w_0'` in `W(E_8)` preserves `Z_6 x Z_7` `W = (1, 1, 0, 6, 3)` AND gives Nelson-Barr `det(Y_u Y_d) > 0` with `J_CP != 0`) **FAILED** (`0` non-gauge involutions survive in `W(A_2^{(7,8)})`, `W(A_3^{fam})`, `W(SU(5)')`, or `W(G_SM) x W(SU(5)')`).
  - Also note `A_grav = 36` on `z5Sector 1` (`A_grav / A_3 = 6 != 24`), so gravitational GS universality across sector `1` alone does not hold without twisted sectors.
- **Slips caught and fixed during development:**
  1. Initial `det(DW)` check without rescaling by `1/(m + 4)` overflowed float64 relative to `1e-6` (`det ~ (4.5)^{192} ~ 10^{125}`). Fixed by rescaling `DW / (m + 4)` (`det_scaled = 9.847e-6 + 4.72e-22 i`).
  2. Initial `build_unit_instanton_su3(L)` used `2 pi x_0 / L` (`n01 = L`, giving topological charge `L^2` = `16, 36, 64`) instead of `'t Hooft` unit-flux `2 pi x_0 / L^2` with boundary transition link (`n01 = n23 = 1`, giving `Q_lat -> 1`). Fixed.
  3. Initial `Z0 - Z(theta)` check subtracted `1.0 + 2 w_1` from `1.0 + 2 w_1 cos(theta)` with `w_1 ~ 10^{-16}`, causing float64 underflow. Fixed using `2 w_1 (1 - cos theta)` and `log1p`.
- **Limits:**
  - Open Debt #1 (`One -> E_8..E_{13}`), SM charge/species readings, and 4D lattice Wilson/Dirac actions are put in (`shape, not a result`). Zero comparisons with measured experimental constants.
  - Discrete Vafa-Witten proves `F(theta_eff)` is uniquely minimized at `0 mod 2 pi` on any finite lattice, but does NOT by itself supply the dynamical axion `a / f_a` or resolve the `U(1)_{v5}` gauged-vs-global / `B_{mu nu}` / `Z_5`-vs-`Z_6 x Z_7` gap.
