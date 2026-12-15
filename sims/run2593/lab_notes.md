# Run 2593: the shake on spin (the two-chirality 1s)

Scope: `quantum/spin.py`, its tests `tests/quantum/test_spin.py`, and the test that called it hardest,
`tests/atoms/test_coulomb_from_the_net.py::test_with_two_chiralities_the_1s_is_brown_and_ravenhalls_not_klein_gordons`
(run 2537; through `atoms/coulomb_from_the_net.spin_walk_1s`). Times are solo, one process, same machine.

Searched first: earlier shakes (runs 2567, 2588, 2589: orbits of the cube's 48, root pairs by orbits, the nuclei's
shapes of the slots); `spin.solve_walk_fine_structure` already works by mirror sectors (runs 2230, 2265: the octant
DCT-I / DST-I solver, `all_sectors=False` solves (+,+,+) and (+,+,-) only). What is new is relative to those.

Test runner: the project's virtual environment has no pytest (pip list: numpy, scipy, sympy, mpmath, pyright only), so the
test functions were timed one by one by a small harness (import the module, call each `test_*`, time it): the same
asserts, no pytest. Nothing was installed.

## Before: what dominated

- The two-chirality test, 92.4 s: four calls `solve_walk_fine_structure(0.3, m, L, n_max)` (m = 0.2, 0.1; n_max = 19,
  22; L = 230, 466), 18 to 29 s each, of which only `e_1s` is used. In one call (n_max = 19): 315 Lanczos matvecs,
  125 in the even sector (1s, 2s; k = 2) and 190 in the odd sector (2p pair; k = 3) plus the <J^2> labelling; each
  matvec 48 real-to-real transforms (8 mirror-parity groups x 3 axes x forward and back): 12 of 16 s in DCT/DST.
- `_get_mirror_context`, once a process, 3.6 s: `_solve_intertwiner` ran `np.linalg.svd(mat)` with full matrices on a
  2048 x 256 stack, building a 2048 x 2048 U that is thrown away (1.2 s a mirror, three mirrors). The same SVD made
  `test_CRY_NEW_33_quarter_turn_sign_and_eigenvalues` 3.3 s.

## The structure

1. The 1s sector. H = T + B^+ K B commutes with the three mirrors M_a: q_a -> -q_a (D_a U(q, m) D_a^T = U(M_a q, m),
   K even in each component), and their product is inversion:

       M_x M_y M_z = P,    s_x s_y s_z = (-1)^l.

   The 1s has four copies (two spin states in each of the two chiralities: the four positive-energy bands); they fall
   one each into the four sectors with s_x s_y s_z = +1, (+,+,+), (-,+,-), (+,-,-), (-,-,+) (the even sectors of the
   `all_sectors` check). So (+,+,+) holds one 1s, its lowest root: the odd sector, the second even root and the
   <J^2> labelling are not needed for E_1s. Lanczos with k = 1 on (+,+,+): 61 matvecs, 2.8 s (from 315, 16 s).
2. The free resolvent. The bound state solves the walk's momentum-space Schroedinger equation (Fock's form of hydrogen):

       (T(q) + E_b) a(q) = -(B^+ K B a)(q),    T(q) = omega(q) - m,    E = -E_b,    E_b = alpha^2 tan m / 2,

   a = (T + E_b)^{-1} (-V a). The free resolvent (T + E_b)^{-1} is diagonal in the band basis and positive (T >= 0),
   and damps every q where T >> |V|. As LOBPCG's preconditioner it leaves only the Coulomb part to resolve: 11 to 13
   matvecs, 0.6 to 1.0 s, against Lanczos's 61, which must span the whole kinetic width up to q_c^2 / (2 tan m).
   E_1s agrees with Lanczos to 1e-14 (absolute) at (0.3, 0.2, n_max 19 and 22) and (0.3, 0.1, n_max 22).
3. The reduced SVD. D is the null right singular vector; `svd(mat, full_matrices=False)` gives the same singular
   values and the same right vectors bit for bit (checked on the three mirrors), 0.13 s a call in place of 1.2 s. The
   mirror context, the quarter-turn audit and three full solves (way V, way S, all sectors) were compared with the old
   module: identical, every field.

## The code

- `spin._ball` (bands and kernel on the octant), `spin._sector` (the sector's matrix-free H, docstring with the mirror
  formula), `spin._start_vector`: the old body of `solve_walk_fine_structure` split into three, unchanged; the full
  solve uses them and gives the same bits as before (checked).
- `spin.solve_walk_1s(alpha, m, L, n_max, way, tol, kernel)`: (+,+,+) alone, LOBPCG preconditioned by the free
  resolvent; if its residual stays above tol, Lanczos k = 1 on the sector finishes (never taken in the cases tried).
- `solve_walk_fine_structure` kept as is: the full solve, still the one for the 2p and the check of the fast one.
- `atoms/coulomb_from_the_net.spin_walk_1s` calls `solve_walk_1s`.
- New test `test_spin.py::test_the_1s_alone_in_its_mirror_sector_is_the_full_solves_1s`: fast == full to 1e-9
  relative, way V (0.3, pi/4, L 74) and way S (0.3, 0.3, L 238), n_max = 8 (measured: 9e-13 and 2e-11 at n_max = 10).

## Times (solo)

| test | before | after |
|---|---|---|
| coulomb_from_the_net: with two chiralities the 1s is Brown and Ravenhall's | 92.4 s | 5.3 s |
| spin: CRY-NEW-32 small-m fine structure and way S | 7.9 s | 5.1 s |
| spin: CRY-NEW-33 quarter-turn sign | 3.3 s | 0.4 s |
| spin: the 1s alone is the full solve's 1s (new) | | 1.5 s |
| one solve, (0.3, 0.2, L 230, n_max 19) | 16.6 s | 0.9 s |

The test's numbers after: delta_1s = 0.037682 (m = 0.2), 0.033054 (m = 0.1), delta_0 = 0.031553 against Brown and
Ravenhall's 0.031722 (d0/BR - 1 = -0.5 per cent), C = K/alpha^2 = 1.657: the docstring's 0.0377, 0.0331, 0.0316,
0.0317, 1.65.

## Tests run (only the touched ones and the importers of quantum.spin)

- `tests/quantum/test_spin.py`: 5 of 5 ok.
- `tests/atoms/test_coulomb_from_the_net.py`: 7 of 7 ok (the slow one included).
- `tests/atoms/test_binding.py` (imports spin for dirac_level): 15 of 15 ok.
- `tests/test_numbers.py`: 4 of 4 ok (after the slip below). `tests/test_sides.py`: 3 of 3 ok.
- `test_pipeline`, `laws/test_laws`, `laws/test_established` name `quantum.spin` only in record text; not run.
- pyright on `quantum/spin.py`, `tests/quantum/test_spin.py`: clean. `coulomb_from_the_net.py` keeps its one
  earlier complaint (`spin._choose_box` is private).

## Slips

- The brief's pytest command fails: no pytest in the project's virtual environment. Timed by the harness above instead.
- The brief placed the 100 s test in `test_spin.py`; it is in `tests/atoms/test_coulomb_from_the_net.py` (test_spin
  was 11 s in all).
- `solve_walk_1s` first had `n_max: int = 18` as a default: one new bare number, `test_numbers` red (spin.py 114 for
  113). The default was dropped (every caller passes n_max); green.

## Limits

- What is left in the slow test is the four balls' band set-up (`_ball`, 16 x 16 eigh at every octant point, about
  1 s each) and about 13 matvecs a solve. The 2p solve (`solve_walk_fine_structure`'s odd sector, CRY-NEW-32) is
  unchanged: the same resolvent preconditioner with block size 3 would serve it, but the <J^2> labelling and the
  near-degenerate 2p_1/2, 2p_3/2 were not tried here.
- C4y (the one quarter turn that commutes with the walk, CRY-NEW-33) maps (+,+,+) to itself and would halve the
  sector again; it was not used: it halves the vector, not the transform grid, and the matvec cost is the grid.
