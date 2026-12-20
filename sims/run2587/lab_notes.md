# Run 2587: shaking the atom on the net and hydrogen from the light kernel

Scope: `tests/atoms/test_coulomb_from_the_net.py`, `tests/light/test_kernel.py` and the modules they call in
`physics/atoms/` (`coulomb_from_the_net`, `on_the_net`) and `physics/light/` (`kernel`). No config change, no put-in.

## Before (each test alone, cProfile, machine shared with other runs)

| test | before | what dominates |
|---|---|---|
| coulomb: ground lies deeper by C/a_B^2 | 209.6 s | 4 whole-box Lanczos solves (L = 48, 80, 120, 160), 3203 FFT matvecs on L^3, k = 2 |
| coulomb: relativity five quarters alpha^2 | 328.6 s (old path through `core_shift_by_places`, run alongside other timings) | the same whole-box solve at (12, 16) x (pi/4, pi/8) |
| coulomb: two chiralities, Brown and Ravenhall | 101.7 s | `quantum.spin.solve_walk_fine_structure`, 8 sector solves, 1340 matvecs |
| light kernel: hydrogen levels and lines | 143.9 s | 6 parity-sector Lanczos solves, 2762 matvecs; the DCT over the whole half box 106 s |

## What dissolved

1. The cube's 48 symmetries (`on_the_net.net_ground`). The walk's dispersion and -g K(r) about the heavy place are
   invariant under O_h (eight sign flips, six orders of the axes). The 1s is the trivial representation, so its
   amplitude is one number an orbit, an orbit one place 0 <= x <= y <= z <= L/2, and

       sum over the orbits of w(x) w(y) w(z) s(x, y, z) = L^3/4,   w(0) = w(L/2) = 1, w = 2 else, s = 1, 3, 6,

   (`net_orbit_count`, tested at L = 32, 48, 50). The flips turn the periodic FFT into DCT-I on the half box, the orders
   leave one place in six: at L = 160 the vector has 23,821 orbit sums against 1,024,000 places (1/43; 1/48 in the
   limit of a large box). Lanczos asks k = 1 in the sector (its next level is the 2s), not k = 2 over the 2s, 2p cluster.
   Check kept: `core_shift_by_places` (the old whole-box `net_atom` solve) equals `core_shift` to 1e-10 at
   (a_B, m, L) = (4, pi/4, 48) and (3, pi/8, 32); agreement seen 1e-14 at (8, pi/8, 80).

2. The walk's kinetic energy is a constant and an odd function of the hop (`light.kernel.ParitySector.matvec`):

       arccos(cos m P) - m = (pi/2 - m) - arcsin(cos m P),   arcsin(cos m P) = B(P^2) P,   B(s^2) = arcsin(cos m s)/s,

   P the hop (mean over the eight links, cos qx cos qy cos qz). P takes the walker from one sublattice of the net to the
   other, P^2 keeps it: apart from the constant the kinetic energy only crosses between the sublattices, and B(P^2)
   acts on the even sublattice alone, a grid of step 2 whose type-I transform is 1/8 of the half box's. Per matvec:
   four transforms on (L/4 + 1)^3 against two on (L/2 + 1)^3. Check kept: `matvec_by_cosines` (the old transform)
   equals `matvec` to 1e-12 in all eight parity sectors at L = 32, 48 (seen 2e-15).

3. The axis orders each parity sector keeps (`light.kernel.solve_sector`, by_orbits): eee keeps all six, eeo and ooe
   keep x <-> y. The 1s and 2s, the 2p_z and 3p_z, the 3d_xy are all symmetric under them, and the lowest levels of the
   other symmetry types lie higher (eee: the 3d e_g; eeo: z(x^2 - y^2), n >= 4; ooe: xy(x^2 - y^2), n >= 5). So eee
   asks k = 2 (1s, 2s) instead of k = 3 (whose third member was the n = 3 cluster), on about n/6 orbit sums. Check
   kept: orbit solve equals whole-sector solve to 1e-10 at L = 64, a_B = 3 for eee, eeo, ooe.

## After (each test alone)

| test | after |
|---|---|
| coulomb: ground lies deeper | 7.6 s (from 209.6 s) |
| coulomb: relativity | 13.6 s (from 328.6 s) |
| coulomb: two chiralities | unchanged, about 100 s: all in `quantum.spin`, outside this scope |
| light kernel: hydrogen | 47.6 s (from 143.9 s) |
| new: the 1s needs one place an orbit | 1.0 s |
| new: the kinetic energy only crosses between the sublattices | 1.2 s |

Modules: `test_coulomb_from_the_net` with CORE_SLOW=1 125 s (of which about 100 s the two-chirality test; the rest
25 s, the (16, pi/4), (16, pi/8) solves shared by three tests through the cache of `net_ground`);
`test_kernel` 50 s. All assertions unchanged and green; the values are those of the whole box to round-off
(a_B^2 delta = 8.023, 4.294, 4.025, 4.116 at a_B = 4, 8, 12, 16; C_lat = 2.866 at pi/4, 3.047 at pi/8).
`test_numbers` and `test_config` green; no new bare number.

## Pure numerics left

- Light kernel: after the split, 1700 Lanczos steps over the six sectors (eeo 631 and ooe 521 at L = 256); the gaps
  between the 3p, 3d and the next level are about 1e-3 of a spectrum about pi wide. Tried once: a larger Krylov space
  (ncv 40: 528 steps, 80: 468, no gain in time) and LOBPCG with the kinetic energy as preconditioner (ooe at L = 256:
  11.1 s against 12.9 s): neither kept.
- Two chiralities: the eight sector solves of `quantum.spin.solve_walk_fine_structure` (outside this scope). The test
  reads only e_1s from each of its four solves; the other sectors are solved and not read. A `quantum.spin` pass could
  ask for the 1s sector alone.

## Slips

- The first edit of the light kernel left a dead expression and a tuple field holding m; both removed before any test
  ran on them. A background timing ran while two private functions were renamed (`build_sector`, `solve_sector`);
  the module run after the rename is green.
