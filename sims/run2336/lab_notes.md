# Run 2336: the list goes; the filling order builds itself
Tom: "the list needs to go, and the list needs to build itself." matter.valence filled levels from a typed list
(FILL_ORDER, Madelung's), put in.
## Searched
registry 'Madelung order', 'aufbau fill order', 'screened atom levels' (none by those words); CRY-2000 (run 2199): the
neutral atom's own screened field (Thomas-Fermi: the density from the phase-space count, the field from Poisson, the
nucleus's 1/r the net's kernel) makes each subshell first bind at a threshold Z_c(n, l), and the thresholds fall in
Madelung's order with 0 inversions to 8s. Run 2199 also found the opposite for filling by level energies at a given Z
in that same field: 48 of 103 ground configurations wrong (3d left empty, 4p filled first, Sc to Fe): the mean field
alone does not place the d levels. That code lives only in sims/run2199 (a record, not rewritten).
## Done here
The Thomas-Fermi field and the thresholds move into the package (matter.screened, copied from run 2199 and tidied);
valence's order becomes screened.fill_order(): subshells in the order their thresholds are crossed as Z grows.
## Predicted
F1. The order built by the thresholds equals the old list through 4p, and Madelung's through 8s (0 inversions, as run
    2199).
F2. So nothing in run 2333's comparison moves: H to Kr all right but Cr. The list is gone; the Cr miss stays, because
    the threshold order is still one order for every atom, and Cr's choice is made by its own energies and exchange.
F3. chi'(0) = -1.58807 (Thomas-Fermi's constant).
F4 (written after F1 was seen, before the comparison past Kr): with the built order and no f levels needed, Z = 1..56.
   Misses predicted exactly where a measured ground state moves an s electron into d AND that changes 2S + 1:
   Cr (24), Nb (41), Mo (42), Pd (46). Cu, Ru, Rh, Ag move an electron but keep the multiplicity.
## Results (matter.screened; valence.fill_order; test_valence.test_the_order_builds_itself)
- F3 HELD: chi'(0) = -1.588071.
- F1 HELD: thresholds 1s 0.46 | 2s 2.58 | 2p 6.62 < 3s 7.66 | 3p 14.71 < 4s 17.03 | 3d 25.97 < 4p 27.86 < 5s 31.99 |
  4d 43.92 < 5p 47.34 < 6s 53.85 | 4f 66.04 < 5d 69.00 < 6p 74.46 | 5f 97.71 ...: Madelung's order, built; equal to the
  old list through 4p. The list is gone from the package.
- F2 HELD: H to Kr unchanged, Cr the only miss.
- F4 HELD exactly: Z = 1..56, misses Cr (5 against 7), Nb (4 against 6), Mo (5 against 7), Pd (3 against 1), and no
  others. Cu, Ru, Rh, Ag move an electron and keep their multiplicity.
## What is left, and why
One order serves every atom; the four misses are atoms that leave it. Each is decided by its own energies: the s and d
levels nearly level, and exchange paying for same-spin pairs (Cr: 15 pairs in 3d5 4s1 against 10 in 3d4 4s2; Pd: a
whole 4d shell). Run 2199 showed the mean field alone places the d levels badly (energy filling wrong for 48 of 103).
So the next step needs exchange in the field (Slater's or Hartree-Fock's), and then the choice per atom: the order
built by each atom, not one order for all.
