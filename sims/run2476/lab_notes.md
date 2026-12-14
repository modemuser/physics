# Run 2476: molecule in holons, waves, projection, lens, relativistic and statistical views

Searched first:
- `python3 scripts/registry.py find H2 singlet vibrational` (`CRY-NEW-118`, `CRY-1552`, `CRY-1575`).
- `python3 scripts/seen.py "let_go" "bound"` (checked `molecules/hydrogen.py`, `tests/molecules/test_hydrogen.py`).

Predictions written before running:
1. Owed in holons (`THINGS["molecule"]["holons"]`, `CRY-NEW-307`, stays grey):
   - Two 4-holon hydrogen quartets `(p(k), e(l), n(l), nu(k))` sum to `0` with total energy `E = 120` and `Q = 0` at rest, yet `World.bonds` and `Places` have no covalent singlet-vs-triplet orbital sharing or equilibrium bond length `R_e`.
2. Molecule in the waves (`THINGS["molecule"]["waves"]`, `CRY-NEW-308`):
   - H2 (`2p + 2e`) has exact `Q = 0, f = 0, s2 = 0`; H2+ (`2p + 1e`) has `Q = +1, f = -3, s2 = +15` (same waves as a single proton); as two 4-holon H quartets (`2 x (p, e, n, nu)`), `nu = -n` cancels `n`, so `Q = 0, f = 0, s2 = 0`.
3. Molecule in projection (`THINGS["molecule"]["projection"]`, `CRY-NEW-309`):
   - H2 (`2p + 2e`) has `(E_e, E_o) = (24, 36)`, `B = 60`, `Bu = -12`, `u = -1/5`, `m^2 = 3456`; H2+ (`2p + 1e`) has `(18, 27)`, `B = 45`, `Bu = -9`, `u = -1/5`, `m^2 = 1944`; two 4-holon H quartets (`4 x (p,e,n,nu)`) are at rest `B = 120, Bu = 0, u = 0, m = 120`.
4. Owed at the lens (`THINGS["molecule"]["lens"]`, `CRY-NEW-310`, stays grey):
   - Single-root lens weights `focus_weight(d, y)` carry no inter-nuclear bond distance `R` or covalent well.
5. Molecule, relativistic view (`THINGS["molecule"]["einstein"]`, `CRY-NEW-311`):
   - From `molecules.hydrogen.let_go` on run 2334's singlet curve, `D_0` converted to MeV via `|e_1s| = (1/2) alpha^2 mu_H c^2` gives fractional molecular mass defect `D_0 / (2 m_H) = 1.27e-9`, and the leading Dirac 1-electron shift `(E_Dirac - (-0.5))/(-0.5)` from `hartree_fock.one_electron_1s(1)` is `1.00003 * alpha^2 / 4`.
6. Molecule, statistical view (`THINGS["molecule"]["statistical"]`, `CRY-NEW-312`):
   - Passing the 9 bound vibrational levels `bound_energies_ha` of `let_go` to `thermo.information.maxent_at_eps` (`e^{-E/T}` put in): at low `T` (`1e-4` Ha), `p_0 = 1.0`, `H -> 0`; at `T = 0.02` Ha, `H = 2.058 > 1.5` bits, `C_v = 0.999 > 0`; ortho:para `3:1`.

Results:
- Observed initial `ImportError` before creating `molecules/molecule_views.py`, and corrected `2 x 4-holon` wave sum `(0, 0, 0)` since `nu = -n` cancels `n`.
- All 6 tests in `tests/molecules/test_molecule_views.py` pass.

