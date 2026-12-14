# Run 2472: quark and electron in the relativistic and Newtonian views

Searched first:
- `python3 scripts/registry.py find "quark" mass ratio PDG` (`CRY-348`, `CRY-403`).
- `python3 scripts/seen.py "check_confined" "quark"` (`particles/invariants.py`, `tests/particles/test_particles.py`).

Predictions written before running:
1. Relativistic view (`THINGS["quark, electron"]["einstein"]`, `CRY-NEW-285`):
   - Over all 200 matter roots (`e, e^c, u, u^c, d, d^c, L, Lbar, Q, Qbar`), `E^2 - p^2 = m^2 = 4 E_e E_o` exact: rest singlets (`T3 = 0`: `e` `m=6`, `u` `m=12`, `d` `m=14` at `u=0`), moving doublets (`T3 = +-1/2`: `L` `m^2=216` at `|u|=1/5`, `Q` `m^2=360` at `|u|=1/19`), with exact conjugate symmetry (`m(a) = m(-a)`).
   - Walk dispersion `cos(omega) = cos(m) cos(phi)` reduces to `omega^2 = m^2 + |k|^2/4 + O(eps^4)` (`CRY-089` mass shell).
2. Newtonian view (`THINGS["quark, electron"]["newton"]`, `CRY-NEW-286`):
   - SymPy slow limit of `E = m cosh(phi)` gives `E = m + m v^2/2 + O(v^4)` and `arccos(cos m cos(k/2)) - m = k^2 / (8 tan m) + O(k^4)` (inertia `m_walk = tan m`).
   - Colour confinement (`particles.invariants.check_confined`): every electron root (`e, e^c`) has `b_3 = 0` and passes `check_confined([e])`, whereas every single quark root (`Q, u, d, u^c, d^c, Qbar`) has `b_3 = 2/3` and fails `check_confined([q])` (`AssertionError`): isolated quarks cannot reach the Newtonian screen.
3. Mass ratios owed vs PDG (`CRY-NEW-287`, `test_owed_quark_electron_mass_ratios_vs_pdg`):
   - Bare holon mass ratios are O(1) (`m_u/m_e = 2`, `m_d/m_e = 7/3`, `m_Q/m_e = sqrt(10)`) and constant across the three ring families for `e` (`(6,6,6)`), whereas PDG (`particles.measured`) ratios span five orders of magnitude (`m_mu/m_e > 100`, `m_t/m_e > 10^5`).

Results:
- Observed initial `ImportError` before creating `particles/kinematics.py`, and initial `AssertionError` on SymPy branch `acos(cos(m))` / `sqrt(1 - cos(m)^2)` for symbolic `m` until simplified for `m in (0, pi)`.
- All 3 tests in `tests/particles/test_kinematics.py` pass (`particles/kinematics.py` stays pure machine-side per `test_sides.py`, while `tests/particles/test_kinematics.py` checks `walk.law_omega` and `modulation.brightness`).

