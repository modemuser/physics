# Run 2344: the electrons' correlation, second order on the exact-exchange field
## Searched
registry 'correlation energy', 'Moller Plesset', 'second order perturbation electrons', 'helium exact walkers',
'electron gas correlation', 'configuration interaction', 'correlation' (atoms), 'helium': nothing on correlation in
atoms. Closest: matter.feynman_kac.helium_exact_grid (two electrons exactly on the net, by walkers). Before:
CRY-NEW-124 (exact exchange), CRY-NEW-126 (Dirac's equation: 17 of 22; misses V -0.20 stays, Cu +0.07 moves,
W -1.29 stays, Tb -3.54 stays, Bk -1.41 stays).
## What is tested
The next term of the same Hamiltonian, no new put-in: second order in the electrons' repulsion on the field of run
2340 (run 2342 for heavy atoms),
    E2 = - sum_(i<j occupied) sum_(a<b empty) |<ij||ab>|^2 / (e_a + e_b - e_i - e_j),
with spin-orbitals built from the field's radial functions and the m of each subshell (the reference: Hund's filling,
largest M_L), <ij|ab> = delta(m_i + m_j, m_a + m_b) sum_k c^k(a, i) c^k(j, b) R^k(ia, jb). The empty orbitals are the
Fock operator's other states, l up to l_max, below an energy cut; the empty m of an open subshell are left out (moving
electrons inside their own subshell is the term's business, not correlation). Electrons bound by more than 5 Ha are
held (frozen core). Choices stated: l_max, the energy cut, the frozen core, the reference's m; their effect is checked.
## Predicted
C1. Helium: E2 -> -0.0374 Ha with l_max large (the known second-order limit); ionization 23.45 -> about 24.4 eV
    (measured 24.587). Neon (all electrons, l_max 4): about -0.37 Ha.
C2. Correlation favours the configuration with more compact electrons: moving s into d gets cheaper (Delta down,
    0.3 to 1.5 eV in 3d, less in 4d and 5d), moving f into d dearer (Delta up). So Cu (+0.07) turns right, Tb and Bk
    turn right; V and W go further wrong (they need Delta up). Second order is known to overdo the d shells.
## Slip (found during the run, fixed, run once more)
The first pass (out_slip.txt, results_slip.json) built each channel's Fock operator afresh, without the engine's
average over same-spin pairs in an open subshell (run 2340): the occupied open d and f levels came out near zero
(+0.002 Ha), the denominators collapsed, and Ce (+25 eV) and U (-78 eV) were nonsense. The fix uses the engine's own
final operator (exchange_field.solve now returns it). out.txt and results.json are the corrected run.
## Results (out.txt, results.json)
- C1 HELD: helium E2 -0.035517, -0.036666, -0.036825 for l_max 2, 4, 6 (limit -0.0374); ionization 23.447 -> 24.449 eV
  (measured 24.587); lithium 5.343 -> 5.383 (5.392). Neon all electrons -0.3213 (about -0.38 expected: the 40 Ha cut and
  l_max 4 lose core correlation; C1's -0.37 missed).
- C2 HELD IN SIGN, NOT IN SIZE: s to d gets cheaper in every d row (3d -1.3 to -4.8 eV except Mn +0.7; 4d -0.3 to -3.6
  except Tc +2.1; 5d -0.2 to -1.1), f to d dearer in most f cases (+2.7 to +10.5; La -2.7, Th -0.5, Cm -0.6 the other
  way). Cu turns right (+0.07 -> -3.46), Tb and Bk turn right; but Ni (-3.80) and Gd (+0.29), Ce (+7.60), U (+3.36) turn
  wrong. 16 of 22.
| row | separates movers from stayers? |
|---|---|
| 3d | no: Ni -3.80 below Cr -2.41 |
| 4d | yes (movers <= -1.50, stayers >= +2.95) |
| 5d | yes (movers <= -1.85, W -1.49) |
| 4f | no: Ce +7.60 |
| 5f | yes (movers <= +3.36, Bk +9.08) |
- The known measure: Cu's 3d9 4s2 lies about 1.49 eV above 3d10 4s (the J-average of 2D), so Delta should be about -1.5;
  second order gives -3.46, twice the needed correlation, as second order is known to do for d shells.
## What this says
Second order gets the light atoms (He, Li) and the sign of correlation everywhere it is not near-degenerate. It fails
where the outliers live: two configurations of nearly the same energy (4f and 5d in Ce, 3d and 4s in Ni) make its
denominators small, and the result is too large and erratic. That is the textbook limit of second order, not a fault
in the code. Three rows (4d, 5d, 5f) now separate exactly, each needing only its zero moved.
## Next (not done)
Correlation summed to all orders for pairs (coupled pairs), or the near-degenerate configurations allowed to mix
before correlating, or the package's walkers on the valence electrons. One round here; no second chase of a remainder.
Ported 13 Dec: the logic now lives in physics.matter.valence (configs, outlier_move, OUTLIER_STUDY), physics.matter.field.move_energy, physics.matter.exchange_field (move_energy, ionization, first_ionization, one_electron_1s) and physics.matter.correlation (ionization, move_energy) (tests in tests/test_field.py).
