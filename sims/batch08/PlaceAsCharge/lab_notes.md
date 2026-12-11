# B1 PlaceAsCharge: twelve Cartan charges of E12 and re-sorting under the 35 cuts

Exploration; a lead, not a result. Exact rational arithmetic (`fractions`, `sympy`); not Lean.

## Searched first
- `.venv/bin/python scripts/registry.py find Cartan wires charge link place` and `seen.py`: 107 records, 14 lines (`CRY-590`, `CRY-969`/run 1818 on `<., w> = -3 T`, `<., n_i - n_j> = c_i - c_j`, and E8 wires; `CRY-645`, `CRY-959`).
- `.venv/bin/python scripts/registry.py find basis twelve charges cuts sigma` and `seen.py`: 3 records (`CRY-298`, `CRY-435`, `CRY-958`), 0 lines. Also read `CRY-948`, `CRY-951`, `CRY-952`.
- Free check: `ls sims/batch8/PlaceAsCharge notes/batch8/PlaceAsCharge.md` — both free.
- New here: explicit orthogonal 12-wire bases (SM-aligned and seat-aligned), full 12-charge vectors for `20` sample representatives across the real-root classes of E12, and the exact `12 × 12` rational matrices re-sorting our 12 charges into cut `S`'s 8 + 4 for classes `k = 3, 2, 1`.

## Put-ins (count: 3)
1. E12 Cartan matrix and Bourbaki node order (`tower/e8.py`, `FourNullLinks`).
2. Standard Model charge/wire assignment in E8 (`CRY-213`: colour `nodes 1, 3`, `T_3`, `Y`, `Q`, `Z`, room, and copy labels `COPYLAB`).
3. Choice of our cut `S_0 = {4, 5, 6, 7}` (seats `4..7` as links, `1..3` as generations).

## Tested
1. Orthogonal 12-wire Cartan basis of `E12 ⊗ Q`:
   - SM basis: 8 orthogonal E8 wires `(Q, Z, col_1, col_2, room_1..4)` + 4 orthogonal link wires `(w, q_1, q_2, q_3)` with `w = ∑ n_j` (`<w, w> = -12`) and `q_a` orthonormal (`<q_a, q_b> = δ_{ab}`).
   - Seat-aligned basis: 4D common `D_4` (`Z_D4 = span(tau_1..4)^⊥` in E8), `u = (1/2) ∑ tau_j`, 3D copies' tetrahedron (`t_orth`: `t_1+t_2-t_3-t_4`, `t_1-t_2+t_3-t_4`, `t_1-t_2-t_3+t_4`), plus `(w, q_1, q_2, q_3)`.
2. Reconstruct `a_1..a_4` from `(<., w>, <., q_1..q_3>)` and list exact 12-charge vectors for all real-root classes: `alpha + m n_j` (SM species), steps `n_i - n_j`, and norm-4 labels at `±(n_i + n_j)`.
3. Exact `12 × 12` transformation matrices `M_S` (`c_S = M_S c_{ours}`) for `S = {1,4,5,6}` (`k = 3`), `{1,2,4,5}` (`k = 2`), `{1,2,3,4}` (`k = 1`).
4. Check which wires are invariant across all 35 cuts (`Z_D4`, `u`) and whether anything other than the cut + signature distinguishes the 4 from the 8.

## Predictions (written BEFORE computing)
- **P1 (0.95)**: In the SM basis, `u = -e_4` (`CRY-950`) has `<u, Q> = 0` (`Q` is shared across copies, `e_4` has `T3 = -1/2, Y = +1/2` -> `Q = 0`? Wait: check `e_4 = eps_4`: `<e_4, Q> = 0` and `<e_4, Z> != 0` because `T_3` has `v_2` and `Y` has `v_5`; specifically `<u, T_3> = +1/2`? Wait: `<tau_j, T_3>` is the same for all `j`, let's predict `<u, Q> = 0`, `<u, Z> != 0`, so `u` is NOT purely in the 4D room—it mixes `Z` and the room!).
- **P2 (0.99)**: The 4 link wires `(w, q_1, q_2, q_3)` reconstruct `T = ∑ a_j = -<., w>/3` and the 3 space coordinates `x_a = <., q_a>` identically, so `a_j = (<., w>/(-12)) + ...` linearly; a root of E12 is literally a 12-tuple of wire pairings `(8 E8 charges, -3 T, x_1, x_2, x_3)`.
- **P3 (0.95)**: Under `M_S` (for `S` of class `k = 3, 2, 1`), the `Z_D4` (4D) and `u` (1D) blocks are the identity `I_5`! Only the 3D copies' tetrahedron (`t_orth`, which lies in `Z + room`) mixes with the 4 link wires `(w, q_1..q_3)` as a `7 × 7` Lorentzian transformation preserving `diag(1,1,1, -12, 1,1,1)` (wait: `u` is fixed, and `t_orth` has 3 directions plus 4 links = 7D!).
- **P4 (0.95)**: `Q` and colour `(col_1, col_2)` are NOT purely inside `Z_D4`: `Q` sits in `Z_D4` + `u`? Wait: if `<u, Q> = 0` AND `<tau_j - tau_k, Q> = 0`, then `Q` IS orthogonal to ALL `tau_j`, so `Q` lies completely in `Z_D4`! Wait: `CRY-952` said the 24 common roots in `Z_D4` are "6 gluons + 18 coloured roots, NO W". Wait: `H_Q` is a Cartan vector in `Z_D4` (or `Z_D4 + u`), let's predict `Q` and `col_1, col_2` lie strictly in `Z_D4` (invariant under ALL 35 `M_S`), while `Z` has nonzero projection on `u` and `t_orth`? Wait: `Z` pairs `0` with carriers `tau_j - tau_k`! So `Z` is orthogonal to `t_orth` too, and sits in `Z_D4 ⊕ span(u)`! Let's predict: ALL four SM gauge Cartan wires `(Q, Z, col_1, col_2)` are orthogonal to `t_orth`, hence invariant under ALL 35 cuts `M_S`, and ONLY the 3 tetrahedron directions inside the 4D room mix with the 4 link wires!
- **P5 (0.95)**: On the lattice alone (`Λ_{E12}` with its form `<., .>`), nothing distinguishes the 4 "where and when" charges from the 8 "internal" charges except (a) the choice of cut `S` (1 of 35), and (b) the Lorentzian signature `(3, 1)` on the 4-subspace vs positive-definite `(8, 0)` on the 8-subspace (with `rho` and `u` common to all 35 cuts).

## Results (exact rational arithmetic; `run.py` -> `output.txt`, `results.json`)
1. **Orthogonal 12-wire bases**:
   - `SM12`: `(Q, Z, col1, col2, room1..4, w, q1, q2, q3)` with squared norms `(4/3, 5/16, 2, 3/2, 2, 3/2, 2, 5/6, -12, 1, 1, 1)`.
   - `SEAT12`: `(D4_1..4, u, t1, t2, t3, w, q1, q2, q3)` with squared norms `(2, 3/2, 4/3, 1, 1, 1, 1, 1, -12, 1, 1, 1)`.
   - `u` has `<u, Q> = <u, col1> = <u, col2> = 0` and `<u, Z> = 1/2` (`Z = (1/2) u - (1/4) D4_4`), whereas all three copy-tetrahedron axes `t1, t2, t3` lie strictly in the 4D room (`0` on `Q, Z, col1, col2`).
2. **Place reconstruction**: `<n_j, (w, q1, q2, q3)> = (-3, ±1/2, ±1/2, ±1/2)`; hence `T = ∑ a_j = -<., w>/3` and `a_1..4` invert linearly from `(<., w>, <., q1..q3>)`.
3. **12-charge table**: Every real root of E12 (`alpha + m n_j` for all SM species, `W+`, `gluon`, Higgs, carrier, mixed `(tau_1 - tau_4) + n_1`, step `n_1 - n_2`, norm-4 pair `(e_L[1] - e^c[1]) + n_1 + n_2`) is uniquely specified by its 12 pairings `(8 E8 charges, -3 T, x_1, x_2, x_3)`.
4. **35 cuts (`M_S`)**: Across ALL 35 cuts, `(Q, Z, col1, col2)` in `SM12` and `(D4_1..4, u)` in `SEAT12` are strictly invariant (`I_4` / `I_5`), while ONLY `(t1, t2, t3, w, q1, q2, q3)` (equivalently `(room1..4, w, q1..3)` fixing `u`) mix via `7 × 7` Lorentzian matrices (`det = ±1`).

## Predictions scored
- **P1 HELD**: `<u, Q> = 0`, `<u, Z> = 1/2 != 0` (`u` mixes `Z` and room).
- **P2 HELD**: exact reconstruction of `a_1..4` from `(<., w>, <., q1..q3>)` verified.
- **P3 HELD**: `D4_1..4` and `u` are fixed (`I_5`), while `(t1..t3, w, q1..q3)` mix as a `7 × 7` Lorentzian transformation.
- **P4 HELD**: ALL four SM gauge Cartan wires `(Q, Z, col1, col2)` are invariant across all 35 cuts `M_S`; only the room / copy-tetrahedron mixes with space-time.
- **P5 HELD**: on the lattice alone, "place" is four of the twelve Cartan charges, distinguished only by the choice of cut `S` (1 of 35) and the Lorentzian signature `(3, 1)` vs `(8, 0)` (with `rho` and `u` common to all 35 cuts).

## Slips and limits
- Slip in initial `run.py`: forgot `1/2` factor on `t_orth` (so norm was `4` instead of `1`), and called non-existent `lh.name`/`lh.kind` instead of `lh.copy_member`/`lh.classify_root`. Fixed before clean run.
- Limits: exploration, not Lean (`A3` and `A4` prove pieces of the cut conjugation); SM charge naming is put in (`CRY-213`).

