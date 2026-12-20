# run2400: the water molecule on the net (13 Dec)

## Searched first
registry: no water or oxygen-molecule record; matter.molecule has H2+ and H2 on the BCC net (run 2334) with the walk's
dispersion, the found kernel (1/r from the four links' walks, law_coulomb_1_over_r) and the signs from the roots
(light.exchange); matter.atom closes the many-electron atoms. Lead noted 13 Dec: water and pH (notes/claims-2026-12-13.md).
## Tested and why
Asked: water into the code, then the hydrogen bond (a follow-up brief): covalent and hydrogen bonds, chemistry.
Water on the same net as H2: ten electrons in five doubly occupied orbitals, closed-shell Hartree-Fock (the Coulomb
kernel and Pauli, both found laws; the orbitals' antisymmetry gives the exchange term), oxygen (+8) and two protons on
net sites, the protons' repulsion by the same kernel. No pseudopotential: the net softens the kernel at its own scale
(a_B = 4 net units), so oxygen's 1s is a deep state on a few sites; its energy is not to be read, only differences.
Nuclei sit on BCC sites, so at |b|^2 = 52 (1.80 a0, near the measured 1.81) the available angles are 90, 107.9,
112.6, 117.5, 133.8, 157.4, 180 degrees.
## Predictions
W1: water is bent: the energy at 180 degrees is above every bent angle.
W2: the lowest of the available angles is 107.9 (the nearest to the measured 104.5); 112.6 second.
W3: the SCF converges in minutes a geometry on the laptop (L = 64).
## Slip (before any result)
The hydrogen atom in this box has size a = 2.405 net units (molecule.atom_reference), not config's a_B = 4: the
predictions' |b|^2 = 52 is an O-H bond of 3.0 a0, stretched (measured 1.81 a0). Kept as the stretched scan; the
bond-length scan is |b|^2 = 19 (all-odd sites, 1.81 a0), angles 87, 93, 99.1, 118.3, 153.4, 180. W2 restated for
it: the lowest available angle is 99.1 or 118.3 (the two around 104.5), 99.1 first.

## Acceleration note (exact same functional)
The original `eigsh`-in-SCF loop took ~111–176s per monomer geometry at L = 64 and hit the 40-iteration cap with `mix = 0.5` at stretched geometries (`|b|^2 = 52`), leaving non-variational intermediate energies (e.g. `107.9°` at `-8.089116`, `112.6°` at `-8.065335`). Replacing the inner loop with preconditioned Grassmann conjugate gradient (`hartree_fock` in `physics.matter.water`) directly minimizes the exact same closed-shell Hartree-Fock energy functional and reproduces all converged `eigsh` monomer energies (`87.0°`, `93.0°`, `99.1°`, `118.3°` at `|b|^2 = 19`; `90.0°`, `117.5°` at `|b|^2 = 52`) to `1–4e-6` net units in 3–13s per geometry (~25x faster). An Aufbau check (`eigsh` k = 6) on the converged `87.0°` Fock operator confirmed the five occupied orbitals are the five lowest eigenstates (`[-2.540465, -0.164539, -0.057143, -0.050343, -0.027282]`, LUMO `+0.000248`).

## Results
Reference in the same box (L = 64): `e_1s = -0.0469182` net units, `a = 2.4049` net units (`1 Ha = 2|e_1s| = 0.0938365` net units; `1 net unit = 289.987 eV` using `1 Ha = 27.2114 eV`).

### Bond-length scan: `|b|^2 = 19` (`R_OH = 4.3589` net = `1.8125 a`)
| Angle (deg) | b1 | b2 | E (net) | E (Ha) | dE above min (eV) | it | time |
|---|---|---|---|---|---|---|---|
| 87.0 | (3, 3, 1) | (-3, 3, 1) | -8.077368 | -86.0792 | +0.0719 | 42 | 4s |
| **93.0** | **(3, 3, 1)** | **(-3, 3, -1)** | **-8.077616** | **-86.0818** | **0.0000** | 43 | 4s |
| 99.1 | (3, 3, 1) | (-3, 1, 3) | -8.077410 | -86.0796 | +0.0597 | 44 | 4s |
| 118.3 | (3, 3, 1) | (-3, -1, 3) | -8.075004 | -86.0540 | +0.7574 | 53 | 5s |
| 142.1 | (3, 3, 1) | (-3, -1, -3) | -8.068329 | -85.9829 | +2.6931 | 70 | 6s |
| 153.5 | (3, 3, 1) | (-3, -3, 1) | -8.064741 | -85.9446 | +3.7336 | 80 | 7s |
| 180.0 | (3, 3, 1) | (-3, -3, -1) | -8.058704 | -85.8803 | +5.4842 | 33 | 3s |

### Stretched scan: `|b|^2 = 52` (`R_OH = 7.2111` net = `2.9986 a`)
| Angle (deg) | b1 | b2 | E (net) | E (Ha) | dE above min (eV) | it | time |
|---|---|---|---|---|---|---|---|
| **90.0** | **(6, 4, 0)** | **(-4, 6, 0)** | **-8.083901** | **-86.1488** | **0.0000** | 74 | 6s |
| 107.9 | (6, 4, 0) | (0, -4, -6) | -8.082465 | -86.1335 | +0.4164 | 85 | 7s |
| 112.6 | (6, 4, 0) | (-6, 4, 0) | -8.082898 | -86.1381 | +0.2909 | 91 | 8s |
| 117.5 | (6, 4, 0) | (-4, 0, -6) | -8.081630 | -86.1246 | +0.6586 | 99 | 8s |
| 133.8 | (6, 4, 0) | (-6, 0, -4) | -8.079052 | -86.0971 | +1.4061 | 109 | 9s |
| 157.4 | (6, 4, 0) | (-4, -6, 0) | -8.074865 | -86.0525 | +2.6203 | 168 | 13s |
| 180.0 | (6, 4, 0) | (-6, -4, 0) | -8.060203 | -85.8963 | +6.8721 | 64 | 5s |

## Scoring W1 to W3
- **W1 (water is bent: 180° is above every bent angle)**: **PASSED** at both bond lengths. At `|b|^2 = 19` (`1.81 a`), linear 180° lies `0.018912` net (`0.2015 Ha` = `5.48 eV`) above `93.0°`; at `|b|^2 = 52` (`3.00 a`), `180°` lies `0.023698` net (`0.2525 Ha` = `6.87 eV`) above `90.0°`.
- **W2 (lowest angle)**: **FAILED** in both scans:
  - At `|b|^2 = 19`, `93.0°` (`-8.077616`) beats the predicted `99.1°` (`-8.077410`, second by `+0.060 eV`) and `118.3°` (`-8.075004`, `+0.757 eV`), with `87.0°` third (`+0.072 eV`). The minimum lies near ~93°–99° rather than 104.5° (within ~11°; discrete BCC angles give no points between 99.1° and 118.3°).
  - At `|b|^2 = 52` (stretched), `90.0°` (`-8.083901`) beats `112.6°` (`-8.082898`, second) and `107.9°` (`-8.082465`, third).
- **W3 (SCF converges in minutes a geometry on laptop at L = 64)**: **PASSED** (originally ~2.5 min/geometry with `eigsh` SCF; 3–13s/geometry with Grassmann PCG).

## Limits
- No pseudopotential: oxygen's 1s sits deep (`-2.54` net = `-27.1 Ha`), and the net softens the kernel at `a = 2.405` net units, so absolute energies (`-86.1 Ha` vs real `-76.0 Ha`) are not physical and only differences are read.
- At `|b|^2 = 52` (`3.00 a`), the total energy (`-8.0839`) is lower than at `|b|^2 = 19` (`-8.0776`): because the BCC kernel softens at short distance and protons sit on discrete sites without core-valence separation, the O-H bond length itself prefers a larger site distance (`3.0 a` vs real `1.81 a`). For the dimer we fix O-H at `|b|^2 = 19` (`1.81 a`), using `93.0°` (the lowest-energy `|b|^2 = 19` geometry).
- Closed-shell Hartree-Fock omits electron correlation, and BCC site discretization leaves an ~11° gap around the measured H-O-H angle (104.5°).

- Driver removed from the package on 15 Dec, last in commit 1facc051: molecules.water.bent_pairs.
