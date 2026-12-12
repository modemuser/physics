# Run 2338: the outlier pattern as code, and the energy engine on hydrogen, helium and lithium
## Searched
registry 'self-consistent field exchange', 'Hartree Fock', 'local density exchange', 'configuration energy', 'helium
singlet triplet splitting': none. Before: CRY-2000 and CRY-NEW-119 (matter.screened: the Thomas-Fermi field, the
thresholds Z_c), CRY-NEW-120 (the spin rule; misses Cr, Nb, Mo, Pd, Ce, Gd, Cm), CRY-NEW-30, 31 (the net's signed
walkers: helium's singlet above its triplet, lithium's 2s). Local data: nist_levels_He_I.csv, nist_levels_Li_I.csv,
nist_ionization_energies.csv (with each atom's measured ground configuration).
## Part A: the outlier pattern (a lead, seen before it was written: not a prediction)
Set the measured ground configurations beside the built ones. Early in a row, the atoms that leave the built order
all lie below the Z_c of the level being filled (that level not yet bound in the screened field), and each run of them
ends at the first regular atom below or at Z_c: 3d Cr (Z_c 25.97, Mn regular), 4d Nb, Mo (43.92, Tc), 4f La, Ce, Gd
(66.04, Tb), 5f Ac to Np and Cm (97.71, Bk). The 5d row starts above its Z_c (69.00) and has no early outlier (W
regular, unlike Cr, Mo). Late in a row a second kind: the d shell closed or nearly by taking an s electron (Cu, Ag,
Au, Pd, Pt; Ru, Rh in 4d). Lr's 7p is relativistic, outside this. Recorded as code (valence.measured_configuration,
outliers); a lead for the engine.
## Part B: the engine
Each atom's own field, self-consistent: one electron in the nucleus's -Z/r (the net's kernel far out, CRY-1246), the
electrons' mean field from Poisson (Hartree), and exchange from the count of each spin's Fermi sea, Dirac's local
v_x,s = -(6 n_s / pi)^(1/3) (the exchange hole the fermion sign makes; spin by spin, so same-spin electrons gain:
Hund's rule is in the energy, not put in by hand). Subshells averaged over m (spherical). Total energy
    E = sum occ e - E_H - sum_s integral v_x,s n_s + E_x,   E_x = -(3/4)(6/pi)^(1/3) sum_s integral n_s^(4/3).
Energies of a configuration by its own self-consistent field; differences between configurations (Delta SCF); an
open-shell singlet by the sum rule E(S=0) = 2 E(M_S=0) - E(triplet).
Put in (standard physics used): the central-field mean field, Dirac's local exchange (no correlation), the continuum
radial equation, nonrelativistic. Hartree atomic units; eV from the Hartree 27.211386 eV, cm^-1 from 219474.63.
## Predicted (before running)
E1. Hydrogen: E = -0.457 Ha, not -0.5 (local exchange does not cancel one electron's own Hartree field exactly; a known
    error of this approximation, about 9 per cent).
E2. Helium's ionization energy (He - He+) within 5 per cent of 24.587 eV.
E3. Helium 1s2s: triplet excitation within 5 per cent of 19.82 eV; the singlet above the triplet; the splitting
    (measured 0.796 eV) right in sign and within 40 per cent.
E4. Lithium: ionization energy within 5 per cent of 5.392 eV; 2s to 2p within 10 per cent of 1.848 eV.
E5. Part A coded: the early outliers all below their level's Z_c; none in 5d.
## Results
Part A (valence.measured_configuration, outliers; test_field): 20 atoms leave the built configuration to Lr. Early (below
the Z_c of the level filling): Cr; Nb, Mo; La, Ce, Gd; Ac, Th, Pa, U, Np, Cm, each moving one electron (Th two) from s
or f into d. Late: Cu; Ru, Rh, Pd, Ag; Pt, Au (into d from s), Lr (6d to 7p). None early in 5d. E5 HELD.
Part B (matter.field; Hartree units; eV with 27.2114):
| | engine | measured | miss |
|---|---|---|---|
| H, total | -0.4571 Ha | -0.5 | -9 % (E1 HELD) |
| He, total | -2.7236 Ha | -2.9037 | |
| He ionization | 22.07 eV | 24.587 | -10 % (E2 MISSED, 5 % predicted) |
| He 1s2s 3S | 17.59 eV | 19.820 | -11 % (E3 MISSED) |
| He 1s2s 1S (sum rule) | 18.69 eV | 20.616 | -9 % |
| He 1S - 3S | 1.10 eV | 0.796 | +38 %, right sign (E3's 40 % HELD) |
| Li ionization | 5.03 eV | 5.392 | -7 % (E4 MISSED) |
| Li 2s - 2p | 1.757 eV | 1.848 | -5 % (E4 HELD) |
## Slip
The radial solver: a tridiagonal (and a dense) solver on the pencil (A, r^2) gave levels off by 2 to 30 per cent and
unstable with the grid, as in run 2199; replaced by run 2199's fix (Sturm count, bisection) and inverse iteration;
bare hydrogen then 1e-5 exact. Grid moved to r_min = 1e-7/Z (at 1e-4/Z the 1s was 2e-4 high).
## What this says
The misses share one cause: local exchange leaves part of each electron's field acting on itself (hydrogen's 9 per
cent). It hurts most where an electron is alone in a tight place (He+, the 1s of an excited He), and least where the
electrons are alike (Li's 2s against 2p: 5 per cent). The fermion sign itself gives exchange exactly, orbital by orbital,
with no self-part (Hartree-Fock): that is the engine's next step, using what the package found (pauli_antisymmetry), not
Dirac's local stand-in. For the outliers the misses matter as they differ between s, d and f: d and f are tight, so
local exchange will push them too high; predicted in run 2339 before computing.
