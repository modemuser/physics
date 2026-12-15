# run2401: the hydrogen bond in the water dimer on the net (13 Dec)

## Searched first
- `python3 scripts/registry.py find hydrogen bond` -> 91 records match at least one word; only `CRY-NEW-117` (run 2334, `matter.molecule`: H2+ and H2 on the BCC net) is a molecule on the net. No water or hydrogen-bond record exists.
- `python3 scripts/registry.py find dimer` -> `CRY-444` (parked top-down target archive, SG kick dimer only). No water dimer.
- `python3 scripts/seen.py hydrogen bond` and `python3 scripts/seen.py water dimer` -> `CRY-NEW-117`, `sims/run2334/lab_notes.md`, `sims/run2400/lab_notes.md`, and `notes/claims-2026-12-13.md` line 195 (the note listing water and the water dimer as next steps).

## Tested and why
After run 2400 (`physics.matter.water`, water bent at `93.0°` for `|b|^2 = 19` = `1.812 a`), we test the hydrogen bond in the water dimer `(H2O)_2`: 20 electrons in 10 doubly occupied orbitals, closed-shell Hartree-Fock on the same BCC net (`physics.matter.molecule.Net`, walk dispersion + 4-link kernel + root exchange signs).
- **Monomer geometry**: `|b|^2 = 19`, `93.0°` (the lowest-energy `|b|^2 = 19` geometry from run 2400).
  - Donor A: `O_A = (0, 0, 0)`, donor proton `b1_a = (3, 3, 1)`, free proton `b2_a = (-3, 3, -1)`.
  - Acceptor B at BCC site `shift = O_B`: `(b1_b, b2_b) = ((3, 1, 3), (3, -1, -3))`, an exact cubic symmetry rotation of `(b1_a, b2_a)` (`93.0°` H-O-H), with both protons pointing away from `O_A` (`b1_b · b1_a = +15 > 0`, `b2_b · b1_a = +3 > 0`) and bisector `(6, 0, 0)` tilted `46.5°` from `b1_a` and trans to `b2_a` (`(6, 0, 0) · b2_a = -18 < 0`).
- **Binding energy**: `E(dimer) - E(monomer A) - E(monomer B)`, with each monomer computed alone in the same box at the exact same BCC sites so lattice discretization and self-interaction errors cancel.
- **Distance scale**: the net's own Bohr radius `a = 2.405` net units (from `molecule.atom_reference(L)`, not `config`'s `a_B = 4`); `1 Ha = 2|e_1s|` in the same box. `5.6 a0` is `13.5` net units.
- **Box size**: check `L = 64, 80, 96` at the exact collinear site `shift = (9, 9, 3)` (`R_OO = 13.077` net = `5.44 a`, `O-H...O = 180.0°`) before scanning `O...O` distances on near-collinear BCC sites (`min_angle >= 168°`).
- **Bent control (H4)**: at `shift = (9, 9, 3)` with the same acceptor B, rotate donor A by cubic symmetry to `b1_a = (3, 1, 3)`, `b2_a = (-3, -1, 3)` (`93.0°` H-O-H, `∠ O_A-H_A1...O_B = 126.62°`).

## Predictions (written before any dimer run)
- **H1**: The dimer is bound: `binding = E(dimer) - E(monomer A) - E(monomer B) < 0` at the best `O...O` distance.
- **H2**: The best `O...O` distance lies between `5.2` and `6.2 a` (measured `5.6 a0`, `2.98 Å`; BCC near-collinear sites in this window are `(9,9,1)` `5.31 a`, `(8,10,2)` `5.39 a`, `(9,9,3)` `5.44 a`, `(8,10,4)` `5.58 a`, `(9,9,5)` `5.69 a`, `(10,10,2)` `5.94 a`, `(9,11,3)` `6.04 a`, `(10,10,4)` `6.11 a`).
- **H3**: The binding (`-binding`) at the best distance lies between `0.10` and `0.25 eV` (Hartree-Fock without correlation gets roughly three quarters of the measured `0.21 eV` / `5.0 kcal/mol`).
- **H4**: The linear arrangement (`O-H...O = 180.0°`) is lower in energy than the bent arrangement (`126.62°`) at `shift = (9, 9, 3)`.

## Results

### Box convergence at `shift = (9, 9, 3)` (`R_OO = 13.0767` net = `5.438 a`, `O-H...O = 180.00°`)
| L | a (net) | e_1s (net) | E_A (net) | |E_A - E_B| | E_dimer (net) | binding (net) | binding (eV) | it (A, B, AB) | time |
|---|---|---|---|---|---|---|---|---|---|
| 64 | 2.404856 | -0.046918 | -8.07761661 | 1.07e-14 | -16.15112819 | +0.00410502 | +1.1904 | (53, 53, 42) | 17.2s |
| 80 | 2.404841 | -0.046918 | -8.07761706 | 2.49e-14 | -16.15113061 | +0.00410352 | +1.1900 | (53, 53, 42) | 32.9s |
| 96 | 2.404841 | -0.046918 | -8.07761708 | 2.72e-13 | -16.15113067 | +0.00410349 | +1.1900 | (53, 53, 42) | 62.2s |

`L = 80` agrees with `L = 96` to `3.3e-8` net units (`0.00001 eV`) and runs nearly twice as fast, so `L = 80` was used for the full scan (`1 Ha = 0.09383647` net units; `1 net unit = 289.9873 eV`).
Aufbau check (`eigsh`, `k = 11`) on the converged `L = 80` Fock operator at `(9, 9, 3)` (`42.8s`): the 10 occupied dimer eigenvalues `[-2.540756, -2.540017, -0.166309, -0.163798, -0.063034, -0.058812, -0.052242, -0.044541, -0.027954, -0.026629]` match the Grassmann CG canonical eigenvalues to `< 7e-9`, and the 11th state (LUMO) sits above zero at `+0.000252`.

### O...O distance scan at `L = 80`
| shift | R_OO (net) | R_OO (a) | O-H...O (deg) | |E_A - E_B| | binding (net) | binding (Ha) | binding (eV) | binding (kcal/mol) | it | time |
|---|---|---|---|---|---|---|---|---|---|---|
| (7, 7, 3) | 10.344 | 4.301 | 173.79 | 1.8e-15 | +0.019157 | +0.20415 | +5.5552 | +128.105 | 59 | 40.8s |
| (8, 8, 2) | 11.489 | 4.777 | 174.79 | 1.2e-14 | +0.009993 | +0.10649 | +2.8978 | +66.824 | 51 | 37.8s |
| (8, 8, 4) | 12.000 | 4.990 | 170.27 | 5.3e-15 | +0.007416 | +0.07903 | +2.1505 | +49.591 | 47 | 35.5s |
| (9, 9, 1) | 12.767 | 5.309 | 166.74 | 1.8e-15 | +0.004867 | +0.05187 | +1.4114 | +32.548 | 45 | 35.9s |
| (9, 9, 3) | 13.077 | 5.438 | 180.00 | 2.0e-13 | +0.004104 | +0.04373 | +1.1900 | +27.441 | 42 | 34.5s |
| (8, 10, 4) | 13.416 | 5.579 | 169.14 | 0.0e+00 | +0.003499 | +0.03729 | +1.0147 | +23.399 | 42 | 33.9s |
| (9, 9, 5) | 13.675 | 5.686 | 168.02 | 4.8e-14 | +0.002865 | +0.03053 | +0.8307 | +19.158 | 39 | 32.5s |
| (10, 10, 2) | 14.283 | 5.939 | 172.51 | 2.7e-14 | +0.002109 | +0.02248 | +0.6116 | +14.104 | 38 | 32.8s |
| (10, 10, 4) | 14.697 | 6.111 | 176.40 | 3.6e-15 | +0.001656 | +0.01765 | +0.4802 | +11.074 | 36 | 31.8s |
| (11, 11, 3) | 15.843 | 6.588 | 176.76 | 1.8e-15 | +0.000885 | +0.00943 | +0.2566 | +5.916 | 32 | 29.6s |
| (12, 12, 4) | 17.436 | 7.250 | 180.00 | 4.1e-14 | +0.000363 | +0.00387 | +0.1053 | +2.429 | 28 | 28.7s |
| (15, 15, 5) | 21.794 | 9.063 | 180.00 | 3.6e-15 | +0.000026 | +0.00028 | +0.0075 | +0.174 | 20 | 25.9s |

### Bent donor control (`L = 80`)
Donor rotated by cubic symmetry to `b1_a = (3, 1, 3), b2_a = (-3, -1, 3)` (`93.0°` H-O-H), same acceptor:
- `shift = (9, 9, 3)` (`5.438 a`): `O-H...O = 126.62°` gives `binding = +0.003060` net (`+0.8874 eV`, `+20.463 kcal/mol`, `33.7s`), which is `-0.3026 eV` **lower** than linear `180.00°` (`+1.1900 eV`).
- `shift = (15, 15, 5)` (`9.063 a`): `O-H...O = 133.84°` gives `binding = +0.000016` net (`+0.0045 eV`, `25.6s`), `-0.0030 eV` lower than linear (`+0.0075 eV`).

## Scoring H1 to H4
- **H1 (dimer is bound, `binding < 0`)**: **FAILED**. Every tested separation from `4.301 a` to `9.063 a` is strictly repulsive (`binding > 0`).
- **H2 (best O...O in `[5.2, 6.2] a`)**: **FAILED**. The curve decreases monotonically with separation; the lowest energy in the scan is the largest separation `(15, 15, 5)` (`9.063 a`, `+0.0075 eV`).
- **H3 (binding between `0.10` and `0.25 eV`)**: **FAILED**. At `5.438 a` the interaction is `+1.1900 eV` repulsive; there is no bound minimum.
- **H4 (linear lower than bent at `(9, 9, 3)`)**: **FAILED**. The bent arrangement (`126.62°`, `+0.8874 eV`) is `0.3026 eV` lower than the linear arrangement (`180.00°`, `+1.1900 eV`) because tilting `H_A1` away from `O_B` increases `d(H_A1, O_B)` from `8.72` to `10.00` net units (`3.63 a` to `4.16 a`) and reduces Pauli overlap repulsion.

## Physical diagnosis (why it failed)
Diagnostic inspection of the `L = 64, 80` monomer (`93.0°`, `b1 = (3,3,1)`, `b2 = (-3,3,-1)` at `a_B = 4.0`, `a = 2.405`) shows the exact mechanism of failure:
1. **Collapsed `1s` core**: On the BCC net at `a_B = 4.0`, the kinetic bandwidth is `max(eq) = pi/2 = 1.5708` (`16.7 Ha`), while the softened nuclear well at `r = 0` is `v_8(0) = -8 * (pi/4) * K(0) = -4.3769` (`-46.6 Ha`, `K(0) = 0.69661`). Oxygen's `1s` orbital collapses onto the single origin site (`rho(0,0,0) = 1.9894` of `2.0` electrons; `<r_0> = 0.007 a`, `e_0 = -2.5407` net = `-27.08 Ha`).
2. **No `2s` radial node and weak valence binding**: Because `1s` is a single-site spike, `2s` (`e_1 = -0.1646` net = `-1.754 Ha`, `<r_1> = 1.244 a`) cannot form a proper continuum inner orthogonal lobe and sits deeper than real O `2s` (`~-1.24 Ha`), over-screening the core for `2p` (`e_2..4 = -0.0594, -0.0485, -0.0273` net = `-0.633, -0.517, -0.291 Ha`, `<r> = 1.81, 1.80, 2.045 a`, `sqrt(<r^2>) = 2.00–2.43 a`). The HOMO (`-0.291 Ha`) is much looser than real HF water (`~-0.51 Ha`) and sits above hydrogen's `1s` (`-0.500 Ha`).
3. **Collapsed dipole moment**: Because the valence cloud extends past the protons (`1.812 a`), the electronic dipole `-5.838` net almost cancels the nuclear dipole `+6.000` net (`(0, 6, 0)`), leaving `mu = 0.162` net = `0.0674 e*a = 0.171 D` (more than 11x smaller than real HF water's `~1.98 D`), with Voronoi charges `O = +1.432`, `H1 = -0.742`, `H2 = -0.690` (`rho(H1) = 0.223`). The electrostatic potential `Phi` is positive on both the proton side (`+0.0018` at `3*b1`) and behind oxygen (`+0.0087` at `-(b1+b2)`).
4. **Why enlarging `a_B` alone does not cure it**: Probing finer `a_B = 6.0` (`a = 5.213`, `R_OH = 1.748 a`) and `a_B = 8.0` (`a = 7.573`, `R_OH = 1.806 a`) reduces `a/a_B` toward 1, yet `|v_8(0)| / Ha` grows linearly with `a_B` (`46.6 Ha` at `a_B = 4` -> `131.3 Ha` at `a_B = 8`), collapsing `1s` (`-62.65 Ha`) and `2s` (`-4.19 Ha`, `<r_2s> = 0.530 a`) even deeper inside the molecule (`O` charge `+1.224`, `H` charges `-0.615, -0.609`), **reversing** the monomer dipole to `-0.679 e*a = -1.73 D` (pointing from O toward H instead of H toward O, `Phi(3*b1) = -0.00076 < 0`, `Phi(-(b1+b2)) = +0.00877 > 0`).
5. **Consequence for the dimer**: At `a_B = 4.0`, dipole-dipole electrostatic attraction is ~130x weaker than real water while the diffuse HOMO (`sqrt(<r^2>) = 2.43 a`) produces strong Pauli overlap repulsion out to `7–9 a`. Rotating `H_A1` away from `O_B` reduces overlap repulsion, so bent beats linear and no hydrogen bond forms.

## Slips and limits
- **No numerical chasing**: Kept the unmodified `Net` (`a_B = 4.0`) and reported all four failed predictions plainly.
- **Root cause**: A bare-nucleus `Z = 8` on the BCC net requires `a_B / Z` of order a few lattice units (`a_B >= 24`, boxes `L >= 200+`) to resolve the `1s` radius without lattice-spike collapse, or else a frozen-core / pseudopotential representation of oxygen's `[He]` `1s^2` core so the valence `2s`/`2p` shells see the proper `Z_eff = +6` core and orthogonalization node.
- **Kept out of the papers**: Per the brief, since the hydrogen bond did not form within the time box, this stays out of the papers and registry claims.


- Driver removed from the package on 15 Dec, last in commit 1facc051: molecules.water.linear_shifts.
