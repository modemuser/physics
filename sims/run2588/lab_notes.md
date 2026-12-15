# Run 2588: the shake on the nuclear spin and drip tests (nuclei.spin_isospin, nuclei.measured)

Targets: `tests/nuclei/test_established_nuclei.py` (H-118 even-even spins, H-110 drip line) and
`tests/nuclei/test_seesaws.py` (lithium-7 and the gap at five, the deuteron crystal). Times below are one test alone,
under cProfile, one process (the brief's figures were with ten processes in parallel, about twice these).

## Before (profiled alone)

| test | before | what dominated |
|---|---|---|
| test_H118_even_even_ground_spin_is_zero_on_touching_slots | 88.6 s | 555 sparse eigensolves (eigsh, complex) in `spin_isospin.touching`, one for every choice of A slots of ten, A = 4, 6, 8 |
| test_lithium7_and_the_gap_at_five | 66.4 s | 330 eigsh and 462 dense eigh in `touching` for A = 4, 5, 6, 7 |
| test_the_deuteron_crystal_alternates_in_spin | 19.9 s | 210 eigsh in `touching` for A = 2, 4, 6 |
| test_H110_the_drip_line_misses_the_light_edge | 40.2 s | 34.7 s in `nuclei.measured.binding`: 2941 calls, each a scan of the whole IAEA file (5 million csv rows read); `lru_cache` keeps no KeyError, so every unmeasured neighbour read the file again |

## What dissolved

1. The slots are the ten pairs of five places, so a choice of A slots is a graph with A edges on the five places. The
   Hamiltonian of a choice depends only on the places each pair of nucleons shares, b_ij = |k_i & k_j|, and a
   relabelling sigma of the five places gives H(sigma C) = P_pi H(C) P_pi^-1, P_pi a permutation of the nucleons, which
   keeps the T3 sector, the spectrum and S^2. So the loop over choices runs over the shapes (S5 orbits):

       solves = g(A) instead of C(10, A),   g(A) = 1, 1, 2, 4, 6, 6, 6, 4, 2, 1, 1  (graphs on five vertices, A edges)

   A = 4: 6 for 210; A = 5: 6 for 252; A = 6: 6 for 210; A = 7: 4 for 120; A = 8: 2 for 45. `spin_isospin.shape`
   names the orbit (min over the 120 relabellings). The best is still taken in the order of the choices, so the
   relations returned are those of the same first choice as before, and its eigenvector is computed on its own matrix
   (the first choice holding the maximum is always the first of its shape).
2. The isospin mirror: t.t' = t3 t3' + (t+ t-' + t- t+')/2 and the spin exchange do not change when proton and
   neutron trade places, so

       touching(A, Z) = touching(A, A - Z)

   (H-118's carbon-8 is helium-8's mirror, Z = 6 against Z = 2; beryllium-7 lithium-7's).
3. Pure numerics, not physics: `nuclei.measured.binding` reads the file once into the first row for each (z, n) as
   written (`_first_rows`), the same test of blank binding and me_systematics, the same KeyError. Its outputs are
   unchanged: 605 (Z, N) drawn from the file and its neighbours, old scan against new lookup, 0 differ.

The old loops stay as checks: `touching_by_choices(A, Z)` and `ground_pull_by_choices(A, Z)` solve every choice at Z
itself; `test_seesaws.test_one_solve_a_shape_of_the_slots` asserts the shape counts g(A) and equality with the loops for
(A, Z) = (2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3) (the last is the mirror of (4, 1)). Once, outside the tests, the
large cases were checked the same way, every one equal (dict for dict: pull, total, relations, spin, degeneracy),
the mirror included:

| (A, Z) | by shape | every choice |
|---|---|---|
| (5, 2) | 0.44 s | 11.2 s |
| (6, 2) | 0.34 s | 4.7 s |
| (6, 3) | 0.53 s | 12.5 s |
| (6, 4) mirror of (6, 2) | 0 s | 4.4 s |
| (7, 3) | 1.07 s | 23.7 s |
| (8, 2) | 1.2 s | 14.3 s |
| (8, 4) | 2.0 s | 28.7 s |
| (8, 6) mirror of (8, 2) | 0 s | 16.3 s |

## After (profiled alone)

| test | before | after |
|---|---|---|
| test_H118_even_even_ground_spin_is_zero_on_touching_slots | 88.6 s | 5.1 s (half of it building SpinIsospin(8, Z)) |
| test_lithium7_and_the_gap_at_five | 66.4 s | 3.4 s |
| test_the_deuteron_crystal_alternates_in_spin | 19.9 s | 1.2 s |
| test_H110_the_drip_line_misses_the_light_edge | 40.2 s | 5.1 s |

No assertion of the four tests was changed; all green. Whole modules, one process, wall time with imports:
`test_established_nuclei` 5.8 s (163 s in the brief's parallel run), `test_seesaws` 4.4 s with the new check test
(91 s). test_numbers and test_config green.

## Pure numerics, left as they are

- H-110's remaining 5 s is the cluster chart itself: `chart_border` evaluates `payout_less_cost` at 74 thousand
  nuclides, each reading its dozen settings from config (1.9 million `config.get`). Every evaluation is needed (the
  border is the heaviest held N, and held need not be monotonic in N); helium-4's own cost, `cost(2, 2)`, is recomputed
  in each, but it follows config overrides (`chart_shake`), so it was not cached here. `nuclei/chart.py` untouched.
- H-118's remaining time: building the spin-isospin operators of eight nucleons (4^8 states, then the T3 sector) and two
  eigensolves a sector.

## Slips

- A first check test also compared (A, Z) = (5, 3) against the loop over every choice: 15 s (252 dense solves of 320
  states). Cut to A <= 4, which still covers six shapes against 210 choices and the mirror.

No setting added, no put-in, no tolerance or grid changed.
