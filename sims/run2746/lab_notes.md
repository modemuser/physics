# Run 2746: NIST atomic levels, Z = 1 to 36, as targets

Test-driven physics: the targets come first as tests (src/python/physics/tests/atoms/test_nist_levels.py), seen red,
then the physics goes into the package (physics.atoms.levels, new). Data: physics.data.nist, extended. Record
CRY-NEW-541.

## Searched first

The coordinator searched (registry.py find and seen.py, this repository and the private tree) with "NIST levels
atoms" and "ionization energy table". I read the hits and the package:

- CRY-NEW-534 (run 2738, atoms.many_electron): ground terms H to Ca are NIST's; first ionization H to Ca to 1 per cent
  an expected failure (14 outside); helium and lithium from correlated Gaussians.
- CRY-NEW-537 (run 2741, atoms.spin_orbit): the one-body spin-orbit term from the package's Dirac; every ground level
  H to Ca is NIST's; carbon's interval ratio 1.986 against 1.645 and the sodium D doublet 12.62 against 17.196 cm^-1
  expected failures. One open subshell only.
- CRY-NEW-258, 259, 443, 444, 504: hydrogen-like levels (H I, D I, He II, Li III) from the lens with the QED orders.
  Not redone here.
- CRY-NEW-442: the nuclear chart against IAEA (the mirror for nuclei).
- Private tree: CRY-1986 (hydrogen's SO(4) inside one E8), CRY-1992 (oscillator closures): structure leads, not
  levels.

New here: NIST's level tables for every neutral atom and singly charged ion H to Kr (71 spectra; 64 fetched today,
C I and Na I first, for run 2745), each file's source URL, query date and citation in nist_sources.csv; the levels of
any configuration with any number of open subshells (the excited configurations, the transition metals' two open
subshells); targets beyond Ca; ion ground levels; the first excited level of each multiplicity; Lande's ratio for
every ground term with three levels.

## Tested, and why (the targets, each a test)

Values only through physics.data.nist (NIST ASD ver. 5.12; Kramida, Ralchenko, Reader and NIST ASD Team 2024,
DOI 10.18434/T4W30F). Each sweep is one test over its whole list; it is green when every atom reaches NIST.

1. Ground level of every neutral atom H to Kr: term 2S+1 L and J (36).
2. Ground level of every singly charged ion He+ to Kr+: term and J (35).
3. For every multiplicity NIST gives below the limit in LS coupling, the lowest level of that multiplicity outside
   the ground term: the package's term equal to NIST's and its energy above the ground level to 1 per cent.
4. The ground multiplet's first interval E_1 - E_0 to 1 per cent (every ground term with two levels or more).
5. Lande's interval ratio (E_2 - E_1)/(E_1 - E_0) to 1 per cent (every ground term with three levels or more).
6. The first ionization energy H to Kr to 1 per cent.

The package's levels (physics.atoms.levels): each configuration's Hartree-Fock field (atoms.field.hartree_fock, open
subshells one spin first) gives E_HF, the average over the determinants of its spins. On the configuration's
determinants the repulsion of the open subshells,

    <a m1, b m2 | 1/r12 | c m3, d m4> = sum_k c^k(l_a m1, l_c m3) c^k(l_d m4, l_b m2) R^k(ab; cd),

and sum_a zeta_a l_a.s_a (zeta_a = 2 s alpha^2 int P_a^2 (Z - N_others)/r^3, s = 1/4 from the package's Dirac, run 2741)
are diagonalized; a level is E = E_HF + e - <H>_ref. Candidates: the ground configuration (atoms.valence's; the ion's
loses the outermost electron) and every configuration one electron away (from an open subshell, the outermost n or
the d below; to an open subshell or an empty s, p, d of the outermost n, the next n, or the d below).

Guards: one open subshell gives atoms.spin_orbit's levels (C 2p2, N 2p3, Fe 3d6) to 1e-9 E_h; beside every sweep the
atoms reached today are pinned.

## Predicted (before running)

1. Neutral ground levels: 33 to 35 of 36. H to Ca all (run 2741); misses where atoms.valence's configuration or the
   one-configuration levels put the wrong configuration lowest among the 3d metals (Cr 3d5 4s 7S3 and Cu 3d10 4s 2S1/2
   if valence builds 4s2; Ni's 3F4 against 3D3 of 3d9 4s nearly degenerate, but the ground configuration is taken
   from valence, so the term follows the configuration).
2. Ion ground levels: about 29 of 35: misses where NIST's ion drops the 4s to 3d^n (V+ 3d4 5D0, Cr+ 3d5 6S5/2,
   Co+ 3d8 3F4, Ni+ 3d9 2D5/2) and where valence's neutral configuration is off.
3. First level of each multiplicity (about 85 rows): few within 1 per cent, about 5 (one configuration, frozen
   orbitals; single-configuration excitation energies carry 5 to 20 per cent errors; the within-configuration terms
   of p^2, p^3, p^4 overestimate the term spacings by 20 to 40 per cent without correlation). Terms right for most.
4. First interval of the ground term (about 22 rows): 0 to 2 within 1 per cent; one-body spin-orbit overshoots by
   10 to 40 per cent (C: 21.85 against 16.42, run 2741).
5. Lande ratio (about 13 rows): 0 to 2 within 1 per cent (one-body spin-orbit gives near Lande's J_2/J_1; the
   measured ratios depart by 5 to 20 per cent).
6. First ionization H to Kr: about 18 of 36 within 1 per cent (H to Ca: 6 of 20 per run 2738's 14 outside; Sc to Kr
   second order on the open 3d about half within).

## Red first

tests/atoms/test_nist_levels.py before any physics: 6 FAIL (ImportError: no physics.atoms.levels: the guard and the
sweeps 1 to 5), 1 ok (the data fact: 71 tables, each with its source); the ionization sweep (6) did not finish in
300 s on the loaded machine (no verdict line; it reads atoms.many_electron, which existed).

## Results

Green now: 7 ok, 5 expected failures. Computed, no Lean. Equations of the levels: module docstring of
physics.atoms.levels and "Tested" above. Units: 1 E_h = 219474.63 cm^-1 (physics.si).

| quantity | rows | reached (1%) | within NIST's error | largest misses (package vs NIST) |
|---|---|---|---|---|
| 1. ground level, atoms H..Kr (term, J) | 36 | **36** (REACHED) | (exact labels) | none |
| 2. ground level, ions He+..Kr+ | 35 | 32 | (exact labels) | V+ 5F1 vs 5D0; Co+ 5F5 vs 3F4; Ni+ 4F9/2 vs 2D5/2 |
| 3. first level of each multiplicity | 77 | 2 (H 2p, Li 2p); terms right 66 | 0 | Ni 3D3 11476 vs 204.8 cm^-1; Ni 1D2 15318 vs 3410; Co 4F 13271 vs 3483; Co 2F 18048 vs 7442; Fe 5F5 14783 vs 6928; Cu 2D5/2 1984 vs 11203 |
| 4. ground term, first interval | 18 | 1 (Cl 880.37 vs 882.35 cm^-1, -0.22%) | 0 | B +52%; Sc +43%; C +33%; Ti +32%; V +30%; Fe +22% |
| 5. Lande interval ratio | 11 | 0 | 0 | Se 0.341 vs 0.274 (+24%); C 1.986 vs 1.644 (+21%); O 0.489 vs 0.434 (+13%); Ge +8%; S +4%; Ni +2% |
| 6. first ionization energy | 36 | 7 (H, He, Li, O, Na, K, Se) | 0 | Ni 10.90 vs 7.64 eV (+43%); Al 8.19 vs 5.99 (+37%); As +16%; V +14%; Cr +14%; Cu +13% |

Spread: excitation energies (3) median |E/E_NIST - 1| = 0.26, 9 of 77 within 5 per cent, 21 within 10; intervals (4)
median 0.17, 5 of 18 within 10 per cent; Lande ratios (5) median 0.022, 7 of 11 within 5 per cent; ionization (6)
median 0.045, 19 of 36 within 5 per cent. Within NIST's error: nothing (the error bars are 1e-3 to 1e-6 relative).

1. Ground levels of the atoms, 36 of 36. The ground level is the lowest level over atoms.valence's configuration and
   the configurations one electron away. With valence's configuration alone 34 (Cr 3d4 4s2 5D0, Cu 3d9 4s2 2D5/2); the
   package's own energies put Cr's 3d5 4s 7S3 9372 cm^-1 below 3d4 4s2 5D0 and Cu's 3d10 4s 2S1/2 1984 cm^-1 below
   3d9 4s2 2D5/2, both NIST's, and move no other atom H to Kr (levels.lowest_level). Run 2741's H to Ca held; Sc to Kr new
   (Sc 2D3/2, Ti 3F2, V 4F3/2, Mn 6S5/2, Fe 5D4, Co 4F9/2, Ni 3F4, Zn 1S0, Ga 2P1/2, Ge 3P0, As 4S3/2, Se 3P2, Br 2P3/2,
   Kr 1S0). REACHED: the sweep has no mark.
2. Ions, 32 of 35. Cr+ (3d5 6S5/2) and Cu+ (3d10 1S0) by the same choice (8883 and 9368 cm^-1 below valence's ion).
   Missed: V+, Co+, Ni+, where NIST's ion is 3d^n and the package keeps 3d^(n-1) 4s lowest.
3. First level of each multiplicity: E = E_HF(cfg) + e - <H>_ref, one configuration a level. Reached: H 2p
   82302.7 vs 82258.9 (+0.053%: the nucleus is infinitely heavy here; the reduced mass is the rest), Li 2p 14851.9 vs
   14903.7 (-0.35%). The triplets and quintets below the singlets come too low (He 1s2s 3S 150873 vs 159856, -5.6%;
   C 5S 19957 vs 33735, -41%; Mg 3P 14866 vs 21850, -32%): frozen orbitals of the high-spin field favour high spin;
   the singlet terms of p^2, p^4 come high (C 1D +27%, O 1D +15%, Si 1D +41%), the textbook Hartree-Fock pattern
   without correlation. The 3d metals' configuration order is off (Ni 3d9 4s 3D at 11476 against 205 cm^-1).
4. First interval: (E_1 - E_0) from zeta l.s with the repulsion; C 21.85 vs 16.42 (+33%, run 2741's number),
   O 188.6 vs 158.3, Fe 505.6 vs 415.9, Br 3430 vs 3685 (-7%), Ga 711 vs 826 (-14%); Cl 880.4 vs 882.4 reached.
5. Lande ratio: the one-body term gives J_2/J_1 moved by the mixing: C 1.986 (Lande 2), O 0.489 (Lande 1/2),
   Fe 0.706 (Lande 3/4) against 1.644, 0.434, 0.693.
6. Ionization: H, He, Li (correlated Gaussians, run 2738), O, Na, K, Se reached; beyond Li second order on the
   exact-exchange field. Kr 14.98 vs 14.00 (+7%); Zn 8.85 vs 9.39 (-6%); Ni +43%.

New in the package: physics.atoms.levels (configuration_levels for any number of open subshells; ground_level,
ground_intervals, first_excited_by_multiplicity, lowest_level; kept per configuration on disk under the hash of its own
sources and settings); physics.data.nist: table, ground, ground_multiplet, first_excited_by_multiplicity, ls_term,
spectrum, spectra_z36, sources. Data: 66 new NIST tables (C I, Na I first, for run 2745) and nist_sources.csv.

Shake: atoms.spin_orbit.levels and atoms.many_electron.repulsion put a subshell on the sixteens' modes, 16 states a
place: a d subshell is 16^5 = 1048576 states (3.7 GB, over 20 min for Fe's 3d6); the configuration's determinants are
C(10, k) (210 for 3d6). atoms.levels takes the modes' sign on the determinants alone; the guard checks it equal to
atoms.spin_orbit on C, N, O 2p (1e-9 E_h).

## Predictions against results

1. Ground levels of atoms: predicted 33 to 35, with Cr and Cu missed if valence builds 4s2. FAILED, on the good side:
   36; valence does build 4s2, but the package's own energies, once the neighbours are computed, choose NIST's
   configuration for both.
2. Ions: predicted about 29 with V+, Cr+, Co+, Ni+ missed. Result 32: V+, Co+, Ni+ missed as predicted; Cr+ (and Cu+,
   not predicted as a miss but a miss with valence alone) reached by the choice. Prediction partly failed (better).
3. Excited: predicted about 5 within 1 per cent, terms right for most. 2 within, terms right 66 of 77. Held in kind,
   the count lower.
4. Intervals: predicted 0 to 2: 1. Held.
5. Lande ratio: predicted 0 to 2: 0. Held.
6. Ionization: predicted about 18 of 36 within 1 per cent. 7. FAILED (the 3d metals and the p^1 atoms overshoot; 19
   are within 5 per cent).

## Slips

- Killing the first two warm-ups by their script name left their pool workers running (a spawned worker's command
  line does not carry the script's name): twelve orphans kept computing and wrote into the next log; found by their
  open file and killed. Now the workers are stopped by their parent's pid.
- The first warm-up ran six processes with multithreaded BLAS on a machine at load 100+: restarted with one thread each.
- S and J were rounded to the nearest half-whole number whatever the electron count: Kr's 4p5 5s read '2P, J = 1'.
  Now half-whole only for an odd count.
- The term letters stopped at K (L = 7): Mn, Fe, Co's three-open-subshell configurations raised IndexError. Extended.
- NIST's Se I '4F' (4p3(4S*)6f, pair coupling) was read as a quartet of an even atom: data.nist now skips a
  multiplicity the electron count cannot have.
- The guard was first written on Fe's 3d6 through atoms.spin_orbit: 16^5 states (above); now C, N, O.
- physics.cache.disk_cache keys on the whole package's hash: every other run's edit recomputes. atoms.levels keeps its
  levels under the hash of its own sources and settings; levels.py itself changed four times during the run, so the
  sweep was computed five times (about an hour each at load 150 to 330).

- atoms.levels' disk key first hashed its sources' text: a docstring change recomputed every atom. It now hashes the
  code alone (ast.dump without docstrings; comments never enter the tree); the sweep was computed a sixth time for it.

## Scripts kept here, and why

- warm.py: fills atoms.levels' disk store for every atom H to Kr in six processes (the tests read the store; computed
  cold, one atom's configurations take minutes). It is a driver, no physics.
- summary.py: prints the table under Results from the test module's own row helpers. No physics.

## Limits

- One configuration a level (no configuration mixing, no correlation in the excitations), frozen Hartree-Fock orbitals
  of each configuration's high-spin field; candidates one electron away only.
- Spin-orbit one-body (zeta l.s); the two-body Breit-Pauli terms are atoms.breit's (run 2745, helium and carbon only):
  carried into every atom they are the next step for targets 4 and 5. No core polarization; nonrelativistic field
  (no mass-velocity or Darwin shift of the 3d/4s order).
- Infinite nuclear mass in the levels (hydrogen's 2p +0.053%).
- Ions: only the ground level is a target; their tables (II) are fetched, their excited levels and fine structure are
  not tested yet. Levels in jK or jj coupling (the noble gases' excited levels) are not targets.
- 1 per cent is the targets' band; NIST's own errors (1e-3 to 1e-9 relative) are reached nowhere.
- Computed, no Lean, no hostile read.
