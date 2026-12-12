# Run 2333: hydrogen place by place, and the open modes that make an atom reactive
Run 2332 found the screen's image of a thing is its summed charges, the far view: a neutral atom arrives as nothing.
What the sum throws away, close up: places (the cloud) and the modes at a place (run 2323).
## Searched
registry 'unpaired valence', 'open shell radical', 'Hund', 'multiplicity ground term', 'enclosed charge cloud' (none on
point). Package: matter.atom.net_atom_states (the net's 1s, 2s, 2p, CRY-NEW-22), quantum.born (run 2328),
quantum.fermions.place_spin / net_spin (run 2323), manybody's CRY-NEW-30 (two signed walkers: singlet above triplet in
1s2s and 1s2p, that is the exchange sign behind Hund's first rule) and CRY-NEW-31 (lithium's third electron in 2s).
Data already local: registry/data/nist_ionization_energies.csv, column 'Ground Level' (e.g. 2S<1/2>, 1S0).
## Put in
- The order the places of an atom fill: 1s, 2s, 2p, 3s, 3p, 4s, 3d, 4p (Madelung's; CRY-2000 read it from the
  Thomas-Fermi atom; here taken as given).
- Hund's first rule as a reading of the exchange sign (CRY-NEW-30): within a level of several places, open modes take
  the same spin.
## Predicted
V1. Hydrogen on the net, by the Born rule: the charge inside radius r, Q(r) = 1 - sum_{|x| < r} |psi_1s(x)|^2, is 1 at
    the centre and falls to 0 beyond the cloud, close to the continuum (1 + 2 rho + 2 rho^2) e^(-2 rho), rho = r/a_B,
    away from the first few sites; the field Q(r)/r^2 lives within a few a_B. The link image per place: the proton's
    (0, 0, 0, -1) at the centre, the electron's (0, 0, 0, 1) |psi|^2 around it; the sum is zero, the near view is not.
V2. Open modes: a place with 0, 1, 2 of its modes filled has S^2 = 0, 3/4, 0 (run 2323). Filling Z electrons in the
    order above, with Hund within a level, gives unpaired counts H 1, He 0, Li 1, Be 0, B 1, C 2, N 3, O 2, F 1, Ne 0,
    Na 1, Mg 0, Al 1, Si 2, P 3, S 2, Cl 1, Ar 0, and S^2 from the modes = (n/2)(n/2 + 1). Their 2S + 1 equals NIST's
    ground-level multiplicity for all 18; continued to Kr (36), it misses exactly Cr and Cu (whose measured ground
    states take an s electron into d).
V3. H2: the two atoms' open modes close one place, the bonding level, as the singlet (S^2 = 0), whose space sign is +1
    (fermions.space_sign): even in space, so both electrons may sit between the protons. A reading here; the bond's
    energy is not computed in this run.
## Results (matter.valence; tests/test_valence.py, 3 of 3)
- V1 HELD IN SHAPE, MISSED IN SCALE. The net's 1s is smaller than the nominal a_B = 4 sites: <r> = 3.61 sites, so its
  own a = <r>/(3/2) = 2.40 sites. On the nominal a_B the enclosed charge is far below the continuum (Q(a_B) = 0.39
  against 0.68): my prediction took the wrong ruler. On the state's own a:
      rho    0.5     1       2       3       4       6
      net    0.854   0.613   0.280   0.097   0.033   0.0032
      cont.  0.920   0.677   0.238   0.062   0.014   0.0005
  The charge reaches out over a few radii and is gone by 6 a; the net's tail is heavier than the continuum's (the
  kernel potential is not 1/r near the centre). The near view: a positive centre in a negative haze; the far view (run
  2332): nothing.
- V2 HELD, one miss fewer than predicted. S^2 read off the modes: one place 0, 3/4, 0; a p level 0, 3/4, 2, 15/4, 2,
  3/4, 0; a d level 0, 3/4, 2, 15/4, 6, 35/4, 6, 15/4, 2, 3/4, 0 (Hund's maximum, S = n/2 up to half filling). 2S + 1
  equals NIST's ground multiplicity for every element from H to Ar, and to Kr misses only Cr (5 against 7). Cu was
  predicted to miss and does not: 3d10 4s1 and 3d9 4s2 both leave one open place, a doublet either way.
- V3 HELD AS A READING: hydrogen's 1s open (S^2 = 3/4); two electrons close it only as the singlet, space sign +1.
  No bond energy computed.
## What this says
What makes hydrogen reactive and helium inert is not in the screen's sum of labels; it is in the modes at a place:
H, Li, Na, B, Al, F, Cl, open by one; C, Si, O, S by two; N, P by three; the noble gases and Be, Mg closed. That is the
valence column of the table's first three rows, read off the sixteen's two modes with nothing fitted. Put in: the fill
order and Hund's rule (read from the exchange sign of CRY-NEW-30, not derived from it here).
## Slip
I predicted V1 against the nominal a_B; the net's 1s has its own, smaller size. Recorded, not chased.
## Next
The bond: two protons on the net, two electrons in the singlet against the triplet, the energy against the distance
(manybody's signed walkers). H2 bound in the singlet and not in the triplet would be the first molecule from the net.
