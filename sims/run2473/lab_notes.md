# Run 2473: nucleon in the projection, lens, relativistic, quantum, statistical and Newtonian views

Searched first:
- `python3 scripts/registry.py find nucleon proton neutron mass` (`CRY-NEW-167`, `CRY-1873`, `CRY-1891`).
- `python3 scripts/seen.py "own_light_by_roots" "baryon"` (`CRY-NEW-167`, `particles/hadrons.py`).

Predictions written before running:
1. Nucleon in projection (`THINGS["nucleon"]["projection"]`, `CRY-NEW-288`):
   - All 10 `seesaws.proton(k)` have `(E_e, E_o) = (6, 9)`, `B = 15`, `p = -3`, `u = -1/5`, `N = 3/2`, `psi^2 = 16/25`, `m^2 = 216`.
   - All 10 `seesaws.neutron(k)` have `(E_e, E_o) = (9, 6)`, `B = 15`, `p = +3`, `u = +1/5`, `N = 2/3`, `psi^2 = 36/25`, `m^2 = 216`.
   - For all 90 proton quark triples (`seesaws.quark_triples(k, "p")`) and 84 neutron quark triples, the sum of the three quark roots equals the nucleon root, while individual quark sides do not add linearly to the nucleon sides (quadratic in roots).
2. Nucleon at the lens (`THINGS["nucleon"]["lens"]`, `CRY-NEW-289`):
   - Proton depth `y = artanh(-1/5) = -(1/2) ln(3/2)` (`< 0`), neutron `y = +artanh(1/5) = +(1/2) ln(3/2)` (`> 0`), both with `sech^2 y = 24/25`, and `focus_weight(d, y)` identical for `p` and `n` (`(24/25)^(m_d/2)`).
   - Every constituent quark has `b_3 = 2/3`, while the confined nucleon root has `b_3 = 0` (`b_1 + b_2 + b_5 = 2`, zero colour).
3. Nucleon, relativistic view (`THINGS["nucleon"]["einstein"]`, `CRY-NEW-290`):
   - Bare holon gives `m_p = m_n = 6 sqrt(6)` at `|u| = 1/5`, `E^2 - p^2 = 216`.
   - Against PDG (`particles.measured`): `m_p / (2 m_u + m_d) > 50` (confinement/binding energy dominates over current quark masses), `m_n - m_p > m_e` (beta-decay threshold `Q = m_n - m_p - m_e > 0`), and `hadrons.own_light_by_roots(uud) - hadrons.own_light_by_roots(udd) = +1/(3 sqrt 2) > 0` (EM self-energy lifts `p` over `n`; `d - u` quark step outweighs it).
4. Nucleon, quantum view (`THINGS["nucleon"]["quantum"]`, `CRY-NEW-291`):
   - `hadrons.baryon` is colourless (3 quarks, 1 per colour) with charges `Q(uud) = 1, Q(udd) = 0` matching `light.light_charge` on all 20 nucleon roots; `seesaws.w()` trades `p <-> n` with `loop_sign = {-1}`; `hadrons.pi0_count() == 1`; `few_body.walk_scale(m_N) = (m_N/30, sqrt(45))` (units of `m_N` from PDG).
5. Nucleon, statistical view (`THINGS["nucleon"]["statistical"]`, `CRY-NEW-292`):
   - Exact degeneracies: 10 slots each (`log2 10` bits), 90 proton quark triples (`log2 90` bits), 84 neutron quark triples (`log2 84` bits).
   - With PDG `dm = m_n - m_p`, `information.maxent_at_eps([0.0, dm], eps=T ln 2)` reproduces thermal equilibrium `n/p = exp(-dm/T)` (`e^{-E/T}` put in).
6. Nucleon, Newtonian view (`THINGS["nucleon"]["newton"]`, `CRY-NEW-293`):
   - SymPy slow limit `E = m_N + p^2/(2 m_N)` with PDG `m_p, m_n` and reduced mass `mu_np = m_p m_n / (m_p + m_n)`.
   - On the FCC raster (`few_body` + `spin_isospin`), `pn` binds at `x_d = 0.88 > x_c = 0.706` (`scattering_length ~ 4.30 u`), while spin-0 `pp` and `nn` stay unbound (`pull_per_pair(2,2)/pull_per_pair(2,1) * 0.88 < x_c`) and `pp` additionally repels by `light.exchange.interaction(+1, +1) = +1`.
7. Owed (`CRY-NEW-294`, `test_owed_nucleon_mass_and_splitting_vs_pdg`):
   - Bare holon gives `m_n - m_p = 0` and `m_p / m_e_L = 1` (`15/15`), whereas PDG gives `m_n - m_p > 0` and `m_p / m_e > 1800`.

Results:
- Observed initial `ImportError` before creating `nuclei/nucleon_views.py`.
- All 7 tests in `tests/nuclei/test_nucleon_views.py` pass on first implementation run.

