# Run 2477: water in holons, waves, projection, screen, lens, relativistic, statistical and Newtonian views

Searched first:
- `python3 scripts/registry.py find water dimer dipole` (`CRY-NEW-118`, `CRY-1552`, `GreenBoxBridgesPart5`).
- `python3 scripts/seen.py "water_dimer" "dipole"` (checked `molecules/water.py`, `tests/molecules/test_water.py`).

Predictions written before running:
1. Owed in holons (`THINGS["water"]["holons"]`, `CRY-NEW-313`, stays grey; Rule 8):
   - Water (`10p + 8n + 10e`, 28 holons per molecule; or `10 x 4-holon + 8n` = 48 holons) is neutral (`Q = 0`) with `B = 420` (`28 x 15`), yet `World.bonds` and `Places` have no bent H-O-H geometry (`~104.5 deg`), no O-H covalent bond, and no intermolecular hydrogen bond.
   - Size here: 28-holon root composition audit; size needed: multi-holon dynamics with `28 N` holons (`N >= 2` for H-bond dimer, `N >= 64` for liquid water).
2. Water in the waves (`THINGS["water"]["waves"]`, `CRY-NEW-314`):
   - `10p + 8n + 10e` (`28 n_mol` holons): `Q = 0`, steady wave `f = -24 n_mol`, period-2 wave `s2 = -120 n_mol` (from the 8 neutrons).
3. Water in projection (`THINGS["water"]["projection"]`, `CRY-NEW-315`):
   - `10p + 8n + 10e` (`28 n_mol` holons): `E_e = 192 n_mol`, `E_o = 228 n_mol`, `B = 420 n_mol`, `Bu = -36 n_mol`, `u = -3/35`, `m^2 = 175104 n_mol^2`.
4. Owed on the screen (`THINGS["water"]["screen"]`, `CRY-NEW-316`, stays grey; Rule 8):
   - From `molecules.water.water((3, 3, 1), (-3, 3, -1), L=64, return_orb=True)` at `a_B = 4`, oxygen 1s collapses onto the origin (`rho(0) > 1.9` electrons on one BCC site) and the monomer dipole collapses (`|d|/a < 0.15`, vs physical `~0.73 e*a_0`), killing the H-bond attraction.
   - Size here: `a_B = 4, L = 64` (131,072 BCC sites, 10 electrons / 5 orbitals); size needed: `a_B >= 24..32, L >= 256..384` (`8.4e6..2.8e7` BCC sites) to resolve oxygen 1s without collapse and recover the monomer dipole and H-bond.
5. Owed at the lens (`THINGS["water"]["lens"]`, `CRY-NEW-317`, stays grey; Rule 8):
   - Single-root lens weights at `y = artanh(-3/35)` (`sech^2 y = 1216/1225`) carry no bent geometry, dipole, or H-bond; needs multi-centre molecular lens plus fine net (`a_B >= 24, L >= 256`).
6. Water, relativistic view (`THINGS["water"]["einstein"]`, `CRY-NEW-318`):
   - From PDG (`particles.measured`) + IAEA (`nuclei.measured`), `M(16O) = 8 m_p + 8 m_n - B_IAEA(8, 8)` gives fractional nuclear binding defect `B_IAEA(8,8)/(8 m_p + 8 m_n + 2 m_p + 10 m_e) ~ 7.5e-3` (`~0.75%`), while `hartree_fock.one_electron_1s(8)` gives oxygen 1s Dirac shift `(E_Dirac(Z=8) - E_NR(Z=8)) / E_NR(Z=8) ~ (8 alpha)^2 / 4 ~ 8.5e-4`.
7. Owed in statistical and Newtonian views (`THINGS["water"]["statistical"]`, `THINGS["water"]["newton"]`, `CRY-NEW-319`, stays grey; Rule 8):
   - At `L = 64, a_B = 4`, the monomer is bent (`E(93 deg) < E(180 deg)`) while the dimer at `(9, 9, 3)` repels (`binding > +0.04 Ha`) because of the collapsed dipole, so neither a bound H-bond thermal/Boltzmann ensemble nor a classical two-molecule bound trajectory exists on the coarse net.
   - Size here: `L = 64, a_B = 4`, 2 molecules / 20 electrons; size needed: `a_B >= 24, L >= 256` for bound dimer PES/vibration, and `N >= 64..256` molecules (`640..2560` electrons) for statistical/MD liquid water.

Results:
- Observed initial `ImportError` before creating `molecules/water_views.py`.
- All 7 tests in `tests/molecules/test_water_views.py` pass in 26.1s.

