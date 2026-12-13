# run2360: electrons that cannot merge: they swap places with a nucleon like a seesaw

## Searched first
registry: 'electron nucleus balance', 'electron swap nucleon', 'seesaw' (only the neutrino seesaw, unrelated),
'electron cannot merge', 'atom closed electron place': nothing. New relative to CRY-NEW-143 (run 2359: nucleons that
walk, no electrons). Roots (computed 13 Dec): e_R = -h (minus a place), e_L = -p, p + e_L = 0 = n + nu, h + e_L = n.

## The rule (the picture of 13 Dec)
An electron cannot merge with a nucleon: no holon holds both. When the walk would carry an electron onto a nucleon's
holon (or a nucleon onto an electron's), the two exchange holons: the seesaw. Nothing else is added.
Built: every particle one a holon (hard core); hop kappa_i (1 - Hop/12) as in run 2359; a hop onto a holon of the
other kind (electron / nucleon) is a swap with the same amplitude, a hop onto the same kind is blocked;
D = sum |V_i|^2 + sum_{i<j} 2 [c c K_c + a a K_nu + rest K_rest](x_i - x_j). kappa_e = r kappa with r = 1 (the
framework says nothing yet) and r = 1836 (the measured mass ratio, read in as a guide only).
Arms: F, a deuteron is one holon (a place): deuterium [h, e], triton [h, n, e], helium-3 [h, p, e, e], helium-4
[h, h, e, e]. S, one nucleon a holon: [p, n, e], [p, n, n, e], [p, p, n, e, e]; helium-4 in S is 6 particles,
13*12*11*10*9*8 = 1.2 million states: left out of this round (counted, not run).
Electron roots: all 15 (e_L, 10, day 15; e_R, 5, day 6). Root classes deduplicated by the pair-part matrix; the 5 best
by the static gain are kept (a limit: at kappa > 0 another class could win).
Gain of an atom: B = sum_i (|V_i|^2 + E1_i) - E. Ratios compared with the nuclei's 3.81, 3.47, 12.72 (the electrons'
own binding is negligible in nature).
Cost counted: largest case S helium-3, 154,440 states, about 80 eigenvalues of 1 to 2 s; whole run under 10 min.

## Predictions
E1. Arm F: helium-4 is two deuterium atoms: He-4/d near 2, electrons do not help.
E2. The electron pulls hardest (e_L . p = -15 against the p-n fold's -12): the electrons' pull dominates the gains,
    and helium-3 (two electrons) comes out above the triton (one), opposite to nature.
E3. A light electron (r = 1836) spreads over the region and its pull fades at large kappa, giving back run 2359.

## Results (out.txt, out_seesaws.txt; 1025 s)
Gains with the folds counted (24 a deuteron holon), r = 1, 13 sites:
  F form A kappa 0: d 27.08, t 27.85, He-3 36.22, He-4 54.15 -> ratios 1.03, 1.34, 2.00; form B: 1.01, 1.12, 2.01.
  S form A kappa 0: d 10.79, t 12.22, He-3 20.55 -> 1.13, 1.90; form B: 1.30, 1.98.
  With motion all ratios fall, as in run 2359; everything unbinds by kappa 16 to 64.
E1 HELD exactly: the helium-4 atom (2h + 2e) gains 6.1518 = 2 x 3.0759, twice the deuterium atom (h + e), at kappa 0.
E2 HELD: the electrons' pulls are the largest between-holon gains, and helium-3 (two electrons) comes out above the
triton (one) in every form and arm: 1.34 against 1.03, 1.90 against 1.13. Nature has helium-3 below the triton.
E3 FAILED: the light electron (r = 1836) does not give back run 2359. With one electron the gains fall faster; with two
electrons B goes to -190 to -13000: see slips.
Seesaw tower (the picture of 13 Dec): for all 30 linked p + n = h, e_L + nu = -h = e_R: the two seesaws (p, e_L) and
(n, nu) add to a third (h, e_R). Exact.

## Reading
- The rule holds as stated and needs nothing else: one particle a holon, a swap where they would merge. The electron
  does not fall in; the walk's cost keeps it spread, as in the atom (CRY-1246, CRY-1631: a 1s state from the walk's
  cost against the pull, no rule).
- Squeezed into the nucleus's region, electrons hurt: they pull hardest, favour the proton-rich side and give helium-3
  above the triton. At their own distance (the walk's balance puts a light electron far out; in nature about 10^5 times
  the nucleus, and helium's two electrons hold 79 eV against 28.3 MeV) they cannot change the nuclear ratios. So in
  this balance the electrons are not the missing piece inside the nucleus; whether the framework puts the electron at
  the measured distance is a separate question.

## Slips
- The gain's reference counted each electron alone (E1 each); two electrons that cannot share a holon cost more than
  2 E1 together, and with r = 1836 that difference (kappa_e times the region's level gap) swamps everything: the
  two-electron r = 1836 numbers are a wrong reference on a region far too small for a light electron, not a result.
- Cost: helium-3 with one nucleon a holon took 17 min (estimate: under 10 for the whole run); computing the balance
  for 455 root classes on 154,440 states was the slow part. Logged throughout.
- The 5 best root classes by the static gain were kept at each kappa (a limit, stated before the run).

Ported 13 Dec: the logic now lives in physics.matter.few_body (region, walkers, pool, day_force, root_choices, binding; tests in tests/test_few_body.py reproduce this run's deuterium numbers exactly).
