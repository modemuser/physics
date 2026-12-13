# run2359: the walk's cost of confinement in the four lightest

## Searched first
registry: 'nucleus kinetic confinement', 'walk nucleon motion', 'zero point nucleus', 'deuteron hop walk', 'uncertainty
confined nucleon', 'Schrodinger lattice', 'nonrelativistic walk', 'Laplacian raster', 'bound state walk': nothing on
motion in a nucleus. Nearest: CRY-090 (Lean): the walk's slow envelope obeys i d_t psi = -(1/(8 nu)) Laplace psi, mass
4 nu; QUA-007 (the step's kinetic term). New relative to CRY-NEW-141 (run 2357, static nucleons): nucleons move.

## Built
Each nucleon keeps its root (its day V) and walks over the holons of a region of the raster (fcc points with |x|^2 <= R2:
13, 19, 43, 55 sites), amplitude psi(x_1, ..., x_A). Hamiltonian, in counts:
    H = kappa sum_i (1 - Hop_i/12) + D(x_1..x_A),
    D = sum over holons |sum of the days held|^2 + sum_{i<j, x_i != x_j} 2 [c c K_charge + a a K_nu + rest K_rest](x_i - x_j).
1 - Hop/12 is the raster's 1 - lambda, whose inverse is the charge's free spread g: the same operator; slow, kappa k^2/3,
so kappa = 3/(2m) with m the nucleon's mass in raster units (CRY-090). kappa is the one put-in, scanned.
Gain B = A (15 + E_1) - E_A, E_1 the lowest one-nucleon energy in the region. Every choice of roots, deduplicated by
the matrix of pair parts; the lowest kept. Forms: A (all parts spread free), B (neutrino part and rest taken in at
mu = 1/2, 8 Dec). Nothing measured enters; ratios compared with 3.81, 3.47, 12.72.

## Predictions
M1. At kappa = 0 the static gains of run 2357 come back (d 24 in one holon).
M2. As kappa grows the deuteron loses its gain first and fastest; helium-4 holds longest: He-4/d passes 6 and grows
    without bound near the deuteron's threshold (the pair cap does not hold once nucleons move).
M3. The real test: at the kappa where He-4/d = 12.72, t/d and He-3/d come within 30 per cent of 3.81 and 3.47, and
    He-3 < t (the push of two protons). Guess: they come out too high (t/d near 6).
M4. Bound states do not change with the region's size; unbound ones do.

## Results, first arm (folds allowed: two nucleons may share a holon) (out.txt, ratios.txt; 62 s)
M1 HELD: kappa = 0 gives 24, 30, 30, 48.
M2 FAILED: He-4/d stays 2.00 to 2.22 at every kappa (13 sites; forms A and B). The fold of p + n in one holon (24) is
the deepest piece; helium-4 holds at most two folds; motion lowers both alike. Form A: t and He-3 equal to four
decimals at every kappa (all parts spread by one kernel: only whole-day products enter, and they are the same for two
neutrons as for two protons). Form B: He-3 below t, as measured. Deuteron at large kappa depends on the region (form A
at kappa 96: 7.74, 6.65, 5.25, 4.82 on 13, 19, 43, 55 sites): the free spread's 1/r tail keeps p and n bound like a
small atom in form A; in form B the pull is short range and the gain falls to 1.4.
Second arm, added in the same round (not a second chase): one nucleon a holon (no two nucleons share a holon), the arm
of run 2357's singles.

## Results, second arm (one nucleon a holon) (out_singles.txt; 277 s, helium-4 226 s of it)
Static (kappa 0) form A: d 6.15, t = He-3 10.02, He-4 15.37 (ratios 1.63, 1.63, 2.50); four p-n pairs would give 24.61,
so the two like pairs cost 9.23. Form B: d 1.25, t 2.45, He-3 2.16, He-4 3.67 (1.95, 1.72, 2.92).
Motion makes the ratios FALL: form A He-4/d 2.50 -> 1.44 at kappa 8 -> 0.31 at kappa 16; form B helium-4 unbinds first
(near kappa 2.7), then helium-3 (near 3), the triton (near 4), the deuteron last (near 7 to 8 on 13 sites; the
deuteron's threshold moves with the region, 19 and 43 sites at about 8). Exactly the opposite order to nature.
M2 FAILED in both arms; M3 not testable (He-4/d never reaches 12.72: at most 2.22 with folds, 2.92 without).
M4: bound states with folds converge slowly with the region at large kappa (the deuteron of form A keeps a 1/r tail).

## Reading
- Motion is not the missing piece by itself. It multiplies whatever sign the pairs have. With folds, helium-4 is two
  deuterons at every kappa. With one nucleon a holon, like pairs push (helium-4's two like pairs cost 9.2 of 24.6), and
  each extra nucleon pays the cost of confinement while adding pushes: the heavier the nucleus, the sooner it unbinds.
- In nature like nucleons attract almost as much as p and n (two neutrons, or two protons less their push, are a pair
  just short of binding). What makes the difference there is spin: the deuteron is p and n with spins parallel, and
  in helium-4 every pair can choose its spins. The bottom has no spin for a nucleon: a nucleon is one root with one
  day. That is the next missing piece the run points to, before motion can help.
- The hop is the raster's own 1 - lambda (the operator whose inverse is the free spread g); its scale kappa = 3/(2m)
  is the one put-in, and no value of it rescues the shape.

## Slips
- Launched the first arm with '&' inside a background shell: the launcher finished at once and the run went on
  detached, its log flushed to out.txt and watched. No output lost.
- Helium-4 on one nucleon a holon took 226 s against my estimate of a few minutes for the whole run (estimate low by
  about a factor two, but logged throughout).

Ported 13 Dec: the walkers moved into physics.matter.few_body (region, walkers, pool, day_force, root_choices, binding; tests in tests/test_few_body.py) in the form of run 2360, where the fold is the place walking as one ('h'). This run's own fold model (two nucleons on one place) is not ported: run 2360 replaced it.
