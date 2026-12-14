# Run 2474: nucleus in the projection, screen, lens, relativistic and Newtonian views

Searched first:
- `python3 scripts/registry.py find "valley of stability" isobar beta` (0 records; checked `nuclei/chart.py` and `tests/nuclei/test_chart.py`).
- `python3 scripts/seen.py "over_four_frames" "deuteron"` (`CRY-NEW-189`, `CRY-NEW-190`, `tests/nuclei/test_seesaws.py`).

Predictions written before running:
1. Nucleus in projection (`THINGS["nucleus"]["projection"]`, `CRY-NEW-295`):
   - From `Z` proton roots `(6, 9)` and `N` neutron roots `(9, 6)`: `E_e = 6Z + 9N`, `E_o = 9Z + 6N`, `B = 15A`, `Bu = 3(N - Z)`, `u = (N - Z)/(5A)` (`u = 0` on `N = Z` such as `He-4`, `O-16`, `Ca-40`; `u > 0` on neutron-rich `Pb-208`, `U-238`), `m^2 = B^2 - (Bu)^2`.
   - 1-root deuteron `seesaws.place(k, l)` has sides `(3, 3)`, `B = 6`, `u = 0`, `m = 6`.
2. Nucleus on the screen (`THINGS["nucleus"]["screen"]`, `CRY-NEW-296`):
   - All 30 deuteron places `seesaws.place(k, l)` are `"body"` in `screen.over_four_frames` (12 at rest `(-6, -6, -6, -6)`), and `Places` moves a resting place along time only (`(-6, -6, -6, -6)` per year); `spin_isospin.touching(4, 2)` gives spin 0 on the BCC raster, while `World.bonds` does not bind `p(k)` and `n(l)` directly.
3. Nucleus at the lens (`THINGS["nucleus"]["lens"]`, `CRY-NEW-297`):
   - Depth `y = artanh((N - Z)/(5A))` (`y = 0` for `N = Z`), `sech^2 y = 1 - u^2`; 1-root deuterons have `b_2 = 0` and `b_3 = 0` (only steady `b_1` and clock-5 `b_5` nonzero).
4. Nucleus, relativistic view (`THINGS["nucleus"]["einstein"]`, `CRY-NEW-298`):
   - Across all 2540 measured IAEA ground states (`nuclei.measured.ground_states()`), `B > 0` (`M = Z m_p + N m_n - B < Z m_p + N m_n`), peak `B/A` sits in the iron-nickel region (`A in [56, 62]`, `< 0.01 m_N`).
   - Beta-minus decay Q-value `B(Z+1, N-1) - B(Z, N) + (m_n - m_p - m_e)` (PDG + IAEA) agrees in sign with `nuclei.chart` on `> 95.8%` of pairs; alpha Q-value `B(Z-2, N-2) + B_IAEA(2, 2) - B(Z, N)` is positive for `U-238` and negative for `Fe-56`.
5. Nucleus, Newtonian view (`THINGS["nucleus"]["newton"]`, `CRY-NEW-299`):
   - Along fixed-`A` IAEA isobars, the minimum-mass `(Z, N)` valley tilts from `N/Z = 1.0` (`O-16`, `Ca-40`) to `N/Z > 1.5` (`Pb-208`, `U-238`) as `chart.push(Z, N) = Z^2 S(A/2) - Z` grows; `chart.push(Z, N)` correlates `> 0.999` with `Z(Z-1)/A^(1/3)` over `A >= 16`, and `Z^2 / A` rises along the valley.
6. Owed (`CRY-NEW-300`, `test_owed_nucleus_binding_from_lens_and_places`):
   - Bare projection gives no nuclear binding defect (`B_A = 15A` additive at `N=Z`), single-root lens weights give no MeV scale, and `World.bonds` does not bind two deuteron `place(k, l)` roots (nor `2p + 2n` in `one_holon.nucleon_sets(2, 2)`).

Results:
- Observed initial `ImportError` before creating `nuclei/nucleus_views.py`, and caught that a single disjoint `(p(k), n(l))` pair IS a deuteron root `place(k, l)` whereas two deuteron places never bond (`world_bonds_dd == False`, `nucleon_sets(2, 2)[0] == 0`).
- All 6 tests in `tests/nuclei/test_nucleus_views.py` pass.

