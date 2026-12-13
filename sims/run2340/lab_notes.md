# Run 2340: exact exchange from the fermion sign (Hartree-Fock), and the outliers again
## Searched
registry 'Hartree Fock' (none, run 2338), 'exact exchange', 'self-interaction' (searched now: none on point). Before:
CRY-NEW-122 (matter.field, local exchange), CRY-NEW-123 (the outliers: ranked right in every row, one zero per row off;
windows 3d (-2.18, -1.70), 4d (-2.02, -0.29), 5d (-3.44, -2.95), 4f (+2.77, +3.90), 5f (+6.12, +7.51) eV).
The package's found law pauli_antisymmetry (the exchange sign) is what exact exchange is: for electrons of one spin the
pair amplitude is a determinant, and its energy carries -<ab|ba> for every pair, an electron's own term cancelling its
own Hartree term exactly.
## The engine (matter.exchange_field)
Spin by spin, subshells averaged over m, each subshell's radial function expanded in even-tempered r^(l+1) e^(-zeta r)
functions, integrals on run 2338's radial grid. Energy
    E = sum_a q_a h_aa + (1/2) sum_ab q_a q_b F0(a, b) - (1/2) sum_s sum_ab q_as q_bs sum_k (l_a k l_b; 0 0 0)^2 G^k(a, b)
and the Fock operator of each (l, spin) from its derivative. Self-interaction: one electron in an s subshell cancels
exactly (hydrogen -0.5). Put in (standard physics used): the central field averaged over m, nonrelativistic, no
correlation.
## Predicted
X1. Closed shells at the Hartree-Fock limit to 1e-4 Ha: He -2.86168, Be -14.57302, Ne -128.54710, Ar -526.81751;
    hydrogen -0.5 exactly (to 1e-6).
X2. He ionization 23.45 eV (measured 24.587; the missing 1.14 eV is correlation), He 1s2s 3S 18.7 eV (19.820), the
    singlet above; Li ionization 5.34 eV (5.392), 2s to 2p within 10 per cent of 1.848.
X3. The outliers: exact exchange has no self-part, so tight d and f are no longer placed too low; without correlation
    they sit too high instead. Every row's zero moves the other way past its window: too few moves (Cu, Pd, Ag, Au
    stay), the ranking within each row kept.
X4. So neither engine alone decides the outliers; what lies between them (correlation) does. If the windows sit between
    the two engines' zeros in every row, the size and sign of what correlation must supply is read off row by row.
## Slips (during the build)
- The spherical ensemble let a lone p electron repel itself (Li 2s to 2p 3.20 eV). Fixed with Slater's average over
  pairs of distinct same-spin spin-orbitals inside a partly filled subshell; my first version of that correction left
  out the ensemble's k = 0 exchange (C 0.39 Ha too low); fixed. After: Li 2P -7.365074 (HF -7.365069).
## Results (out.txt, results.json)
- X1 HELD: H -0.5 (5e-12), He -2.8616774 (HF limit -2.8616800), Be -14.5730153 (-14.5730232), Ne -128.54702
  (-128.54710), Ar -526.81725 (-526.81751). Open shells: B, C, N, O 0.2 to 4 mHa below the restricted HF values, as a
  spin-unrestricted field is (N equals its unrestricted -54.4045).
- X2 HELD: He ionization 23.447 eV (predicted 23.45; measured 24.587), 1s2s 3S 18.706 (19.820), 1S 19.853 (20.616),
  splitting 1.147 (0.796); Li ionization 5.343 (5.392), 2s to 2p 1.841 (1.848).
- The outliers, exact exchange against local (eV, Delta = E(moved) - E(built)):
| row | atom | exact | local | measured | exact right? |
|---|---|---|---|---|---|
| 3d | V | -0.376 | -1.697 | stays | no (by 0.38) |
| 3d | Cr | -1.217 | -2.596 | moves | yes |
| 3d | Mn | +3.298 | +1.384 | stays | yes |
| 3d | Ni | +0.626 | -1.299 | stays | yes |
| 3d | Cu | -0.362 | -2.182 | moves | yes |
| 4d | Nb, Mo, Pd, Ag | -1.62, -2.86, -4.24, -4.92 | | move | yes |
| 4d | Tc | +0.288 | -0.287 | stays | yes |
| 5d | W | -2.943 | -2.952 | stays | no |
| 5d | Pt, Au | -3.71, -5.13 | | move | yes |
| 4f | La, Gd | -0.084, -1.076 | +1.45, +2.77 | move | yes |
| 4f | Ce | +1.176 | +2.759 | moves | no (singlet) |
| 4f | Eu, Tb | +6.25, +0.106 | | stay | yes |
| 5f | Th, U, Cm | +4.21, +3.96, +3.60 | | move | no |
| 5f | Bk | +5.398 | +7.511 | stays | yes |
  16 of 22 (local: 12). X3 FAILED: exact exchange moves the zeros toward the measured, not past them (3d, 4d, 4f now
  nearly or wholly right). Rows still separating: 4d, 5d, 5f; 3d overlaps by 0.014 eV (V against Cu), 4f by Ce.
- X4: between the two engines lies the right answer in 3d, 4d and 4f (local moves too many, exact about right); in 5d
  and 5f neither is right: both leave W moving and Th, U, Cm staying.
## What this says
The fermion sign itself, used exactly, sorts the table's exceptions far better than its local stand-in. What is left
is where physics not yet in the engine is known to matter: relativity in the 5d and 5f rows (the 6s and 7s contract,
5f and 6d spread), Ce's singlet (two open subshells coupled to S = 0, which a Hund field cannot form), and V by 0.38 eV
(correlation: the pairs avoiding each other beyond the sign).
## Next
Relativity is in the package's reach (the Dirac walk); correlation is the walkers' (manybody). Either is a run of its
own.
Ported 13 Dec: the logic now lives in physics.matter.valence (configs, outlier_move, OUTLIER_STUDY), physics.matter.field.move_energy, physics.matter.exchange_field (move_energy, ionization, first_ionization, one_electron_1s) and physics.matter.correlation (ionization, move_energy) (tests in tests/test_field.py).
