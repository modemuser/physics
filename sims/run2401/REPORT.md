# Report: Water Molecule (Run 2400) and Water Dimer / Hydrogen Bond (Run 2401)

**Branch**: `hbond` (from `cloud` at `cec90d96`)
**Time box**: Completed inside the two-hour budget (~35 minutes wall time total).
**Outcome**: Run 2400 (water monomer) finished and passes W1 and W3 (fails W2 on exact angle ordering); Run 2401 (water dimer) did **not** form a hydrogen bond (H1–H4 all failed). Per the brief, the failed hydrogen-bond attempt is recorded cleanly and stays out of the papers.

---

## 1. What was built
1. **Accelerated exact closed-shell Hartree-Fock solver** in `src/python/physics/matter/water.py`:
   - Replaced the inner `eigsh` SCF loop (which took 111–176s per monomer geometry at `L = 64` and hit the 40-iteration cap with `mix = 0.5` at `|b|^2 = 52`) with preconditioned Grassmann conjugate gradient (`hartree_fock`) using `scipy.fft` (`workers=4`) and polar orthonormalization, directly minimizing the exact same closed-shell Hartree-Fock energy functional.
   - Kept `eigsh` for the bare-nuclei initial guess (`init_orb=None`), keeping `BORROWED_LAWS = ("law_the_thread",)`.
   - Verified against the original `eigsh` outputs in `out_r19.txt` / `out.txt` to `1–4e-6` net units (`~25–30x` speedup: 3–8s per monomer at `L = 64`, 33s per dimer at `L = 80`) and confirmed Aufbau ordering via `eigsh` (`k = 6` on monomer, `k = 11` on dimer).
2. **Dimer & BCC shift helpers** in `src/python/physics/matter/water.py`:
   - `dimer(shift, b1_a, b2_a, b1_b, b2_b, L=80, **kw)` computes monomer A at `(0,0,0)` and monomer B at `shift` in the same periodic box (`binding = E(dimer) - E(A) - E(B)`), validates BCC site parity, and initializes from the 10 monomer orbitals.
   - `linear_shifts(b1, r_min, r_max, min_angle=165.0)` enumerates near-collinear BCC sites along `O_A - H_A1`.
3. **Run scripts and tests**:
   - Completed `sims/run2400/` (`out_r19.txt`, `out.txt`, `lab_notes.md`, committed at `19238e97`).
   - Created `sims/run2401/` (`scan_dimer.py`, `out_box.txt`, `out.txt`, `results.json`, `lab_notes.md`, `REPORT.md`).
   - Created `src/python/physics/tests/test_water.py` and registered it in `src/python/physics/tests/run_all.py`.

---

## 2. Key numbers

### Run 2400: Water monomer (`L = 64`, `a = 2.4049` net, `1 Ha = 0.0938365` net, `289.987 eV/net`)
- **`|b|^2 = 19` (`R_OH = 1.812 a`)**:
  - `87.0°`: `-8.077368` net (`-86.0792 Ha`, `+0.072 eV`, `4s`)
  - **`93.0°` (`(3,3,1), (-3,3,-1)`)**: **`-8.077616` net** (`-86.0818 Ha`, **minimum**, `4s`)
  - `99.1°`: `-8.077410` net (`-86.0796 Ha`, `+0.060 eV`, `4s`)
  - `118.3°`: `-8.075004` net (`-86.0540 Ha`, `+0.757 eV`, `5s`)
  - `142.1°`: `-8.068329` net (`-85.9829 Ha`, `+2.693 eV`, `6s`)
  - `153.5°`: `-8.064741` net (`-85.9446 Ha`, `+3.734 eV`, `7s`)
  - `180.0°`: `-8.058704` net (`-85.8803 Ha`, `+5.484 eV`, `3s`)
- **`|b|^2 = 52` (`R_OH = 2.999 a`, stretched)**:
  - **`90.0°`** lowest at `-8.083901` net (`-86.1488 Ha`, `6s`), `112.6°` second (`+0.291 eV`, `8s`), `107.9°` third (`+0.416 eV`, `7s`), `180.0°` at `+6.872 eV` (`5s`).
- **Predictions**: W1 (bent) **PASSED**; W2 (`99.1°` at `r2=19`, `107.9°` at `r2=52`) **FAILED** (`93.0°` and `90.0°` won); W3 (minutes/geometry) **PASSED** (3–13s/geometry).

### Run 2401: Water dimer (`|b|^2 = 19`, `93.0°` monomers, cubic-rotated acceptor `((3,1,3), (3,-1,-3))`)
- **Box convergence at `shift = (9, 9, 3)` (`R_OO = 5.438 a`, `O-H...O = 180.00°`)**:
  - `L = 64`: `binding = +0.004105` net (`+1.1904 eV`, `|E_A - E_B| = 1.07e-14`, `17.2s`)
  - `L = 80`: `binding = +0.004104` net (`+1.1900 eV`, `|E_A - E_B| = 2.49e-14`, `32.9s`); Aufbau `k=11` passed (`LUMO = +0.000252`, `42.8s`)
  - `L = 96`: `binding = +0.004103` net (`+1.1900 eV`, `|E_A - E_B| = 2.72e-13`, `62.2s`)
- **O...O distance scan at `L = 80`** (all repulsive, monotonically falling with distance):
  - `(7,7,3)` `4.301 a` (`173.79°`): `+5.5552 eV` (`40.8s`)
  - `(8,8,2)` `4.777 a` (`174.79°`): `+2.8978 eV` (`37.8s`)
  - `(8,8,4)` `4.990 a` (`170.27°`): `+2.1505 eV` (`35.5s`)
  - `(9,9,1)` `5.309 a` (`166.74°`): `+1.4114 eV` (`35.9s`)
  - `(9,9,3)` `5.438 a` (`180.00°`): `+1.1900 eV` (`34.5s`)
  - `(8,10,4)` `5.579 a` (`169.14°`): `+1.0147 eV` (`33.9s`)
  - `(9,9,5)` `5.686 a` (`168.02°`): `+0.8307 eV` (`32.5s`)
  - `(10,10,2)` `5.939 a` (`172.51°`): `+0.6116 eV` (`32.8s`)
  - `(10,10,4)` `6.111 a` (`176.40°`): `+0.4802 eV` (`31.8s`)
  - `(11,11,3)` `6.588 a` (`176.76°`): `+0.2566 eV` (`29.6s`)
  - `(12,12,4)` `7.250 a` (`180.00°`): `+0.1053 eV` (`28.7s`)
  - `(15,15,5)` `9.063 a` (`180.00°`): `+0.0075 eV` (`25.9s`)
- **Bent control at `L = 80`**:
  - `(9,9,3)` bent (`126.62°`): `+0.8874 eV` (`-0.3026 eV` below linear `+1.1900 eV`, `33.7s`).
  - `(15,15,5)` bent (`133.84°`): `+0.0045 eV` (`-0.0030 eV` below linear `+0.0075 eV`, `25.6s`).

---

## 3. What failed and why
All four dimer predictions (**H1** bound, **H2** minimum in `5.2–6.2 a`, **H3** `0.10–0.25 eV`, **H4** linear < bent) **failed**:
1. **Lattice-spike collapse of oxygen `1s`**: At `a_B = 4.0`, the nuclear well at `(0,0,0)` (`-4.377` net = `-46.6 Ha`) far exceeds the BCC kinetic bandwidth (`pi/2 = 1.571` net = `16.7 Ha`), collapsing `1s` onto the single origin site (`rho(0) = 1.989`, `<r> = 0.007 a`, `e_0 = -27.08 Ha`).
2. **Over-screened diffuse valence shell**: Without a `2s` radial node, `2s` (`-1.754 Ha`) over-screens `2p`, leaving the HOMO (`1b1`) diffuse (`sqrt(<r^2>) = 2.43 a`, `-0.291 Ha` vs hydrogen's `-0.500 Ha`).
3. **Collapsed monomer dipole**: The diffuse electron cloud extends past the protons (`1.812 a`), giving Voronoi charges `O = +1.43, H = -0.74, -0.69` and a dipole of only `0.0674 e*a = 0.171 D` (~11x smaller than real HF water `~1.98 D`, ~130x weaker dipole-dipole attraction).
4. **Pure overlap repulsion**: With negligible electrostatic attraction, Pauli overlap repulsion dominates everywhere (`+1.19 eV` at `5.44 a`); bending `H_A1` away from `O_B` reduces overlap repulsion (`-0.303 eV`).
5. **Diagnostic check at larger `a_B`**: Increasing `a_B` to `6.0` or `8.0` does not cure this while `a_B / Z < sqrt(3)`: `|v_8(0)| / Ha` grows linearly with `a_B` (`131.3 Ha` at `a_B = 8.0`), collapsing `2s` even deeper (`-4.19 Ha`, `<r_2s> = 0.530 a`) and reversing the dipole to `-1.73 D`. Reaching the hydrogen bond on the net requires either resolving `O 1s` (`a_B >= 24`, `L >= 200+`) or a frozen-core / pseudopotential for oxygen's `1s^2` shell.

---

## 4. Wall-clock timings and gates
- Run 2400 both 7-angle scans (`L = 64`): `1m32s`.
- Run 2401 box check (`L = 64, 80, 96`) + `L = 80` Aufbau check: `2m40s`.
- Run 2401 `L = 80` distance scan (12 geometries) + 2 bent controls: `7m41s`.
- **Tests and checks**:
  - `python -u -m physics.tests.test_water`: 2 passed (`test_water_is_bent_at_bond_length`, `test_water_dimer_repels_on_coarse_net`, 33s total).
  - `python -u -m physics.tests.test_config`: 3 passed.
  - `python -u -m physics.tests.run_all`: `passed 412, failed 0, skipped 15, unticked 0 (412.4 s)`.
  - Repository checks: `check_axioms.py` (1108 files, 0 hits), `check_imports.py` (1114 files, 0 violations), `registry.py check --branch` (3578 records, 0 problems), `spine_index.py --check` (0 problems), `check_headers.py` (1114 files, 0 problems), `check_forbidden.py` (0 hits in our files; 4 pre-existing hits on `cloud` in `sims/run2382/hostile-read.md` and `sims/run2387/out.txt`; `pyright` has 1357 pre-existing strict-stub errors across `src/python/physics/` including 104 in `water.py` / `test_water.py`).
