# Run 2566: the package against the PDG, one list (`physics.particles.pdg_views`)

The site's status page "PDG particles, couplings, and masses" is an empty slot (coverage 0, pending). The NIST page
works because the atoms' code writes its comparisons as data. For the particles the comparisons with the PDG were
spread over seven test modules, each reading `particles.measured` and typing its own tolerance. This run gathers them
into ONE list, `src/python/physics/particles/pdg_views.py`, which the tests now assert through and which writes
`sheets/pdg.json` for the site. A PDG comparison exists in exactly one place: the list.

## Searched first
- `registry.py find PDG comparison`: 304 records hold half the words; the nearest are CRY-1155 (the mass ladder on the
  triple, "the PDG comparison is a guide only"), CRY-1695, CRY-1751, CRY-1758, CRY-1779 (computed runs that compare one
  quantity each). None gathers the package's comparisons into one table.
- `registry.py find Koide tau`: 308 records; CRY-347 (the charged-lepton ratios, open), CRY-364, CRY-635 to CRY-706 (the
  Koide and delta = 2/9 line). The package's Koide tau is H-096 in `tests/laws/test_established.py`.
- In the package: `tests/test_site_status.py::test_pdg_and_open_problems_match_registry` pins the PDG slot as pending;
  `tools/build_status.py::build_pdg_data` returns the empty slot; `tools/build_status.py::build_nist_data` is the shape
  to match (chart, title, measured_count, covered_count, coverage, median_rel_err, rows).
- New here: one place for all PDG comparisons; three comparisons no test made before (6 pi^5, m_W/m_Z = 7/8, the top's
  charge 2/3); the coverage counted on a stated list of headline PDG quantities.

## The design
Each comparison is (key, name, law in LaTeX, a callable into the package that gives the prediction, the PDG ids read
from `particles.measured` and how the measured side is made of them, a tolerance, the tests that assert through it,
the headline ids it covers). The tolerance is one of: within n sigma, a relative bound, above a lower limit, or off on
purpose with its reason and, where its test pinned it, the band the miss stays in. `rows()` evaluates them:
$$ \text{pull} = \frac{x_{\rm pred} - x_{\rm PDG}}{\sigma_{\rm PDG}}, \qquad
   \text{rel} = \frac{x_{\rm pred} - x_{\rm PDG}}{x_{\rm PDG}}, $$
with $\sigma$ of a ratio or difference propagated linearly from the PDG errors of its inputs (independent, symmetric
errors as the mean of the two sides). Status: within error when $|\text{pull}| \le 1$; within 1% when
$|\text{rel}| \le 1/100$; within limit when a prediction lies above a lower limit; else off. Off rows are kept and
shown. The predictions' own dependence on PDG inputs (Koide's tau from $m_e$, $m_\mu$; the proton's lifetime from
$M_Z$, $m_p$) is not propagated: the inputs' errors are far below the targets'.

The headline list (22 ids of `registry/data/pdg_summaries.csv`): $m_e, m_\mu, m_\tau$; the six quark masses; $m_W$,
$m_Z$, $m_H$, $m_W/m_Z$; $\sin^2\theta_{\rm eff}$; the top's charge; $m_p, m_n, m_{\pi^\pm}, m_{\pi^0}$; the three
$\sin^2\theta_{ij}$ of the neutrinos. $\alpha_s(M_Z)$, $\alpha(M_Z)$ and the CKM matrix are headline quantities too but
the table has no row for them; the package's predictions of the couplings are listed apart (`no_pdg_value()`).

## Predictions
Written after a scratch evaluation of the candidate values (a slip: the order asks for predictions first, and the
values were already on screen). Stated anyway, for the count: 16 rows; within error 4 (Koide's tau, Koide's Q,
tau/mu, the top's charge); within 1% 4 (mu/e, 6 pi^5, m_W/m_Z, m_W from G_F); within limit 1; off 7 (sin^2 theta_eff
by 1.25 per cent, the three bare quark ratios, the bare n - p splitting, the bare m_p/m_e, the proton's lifetime at the
alpha_1 = alpha_2 meeting). Coverage 11 of 22 by any row, 6 of 22 by a row not off.

## Results (`python -m physics.particles.pdg_views`, then the tests)

| key | law | predicted | PDG (id) | pull | rel | status |
|---|---|---|---|---|---|---|
| koide_tau | $Q = 2/3$ solved for $m_\tau$ | 1776.969 MeV | 1776.932 +- 0.085 (S035M) | +0.42 | +2.1e-5 | within error |
| koide_Q | $\sum m/(\sum\sqrt m)^2 = 2/3$ | 0.666667 | 0.666665 +- 0.000005 (S003M, S004M, S035M) | +0.42 | +3.1e-6 | within error |
| tau_muon_ratio | $\sqrt{m_k}\propto 1+\sqrt2\cos(\delta+2\pi k/3)$, $\delta=\alpha\omega$ | 16.81805 | 16.81772 +- 0.00082 | +0.41 | +2.0e-5 | within error |
| top_charge | $Q_u = T_3 + Y = 2/3$ | 2/3 | 0.64 +- 0.08 (Q007TQ) | +0.32 | +4.2e-2 | within error |
| muon_electron_ratio | the same, $m_\mu/m_e$ | 206.77032 | 206.768283 +- 0.0000045 | +452 | +9.8e-6 | within 1% |
| proton_electron_ratio | $m_p/m_e = 6\pi^5$ | 1836.1181 | 1836.15267 (S016M, S003M) | -4.3e4 | -1.9e-5 | within 1% |
| w_z_mass_ratio | $m_W/m_Z = \sqrt{1-15/64} = 7/8$ | 0.875 | 0.88136 +- 0.00015 (S043MR) | -42 | -7.2e-3 | within 1% |
| w_mass_from_fermi | $m_W = \sqrt{\pi\alpha_W/(\sqrt2 G_F)}$, $\alpha_W = 1/30$ | 79.678 GeV | 80.3625 +- 0.0077 (S043M) | -89 | -8.5e-3 | within 1% |
| sin2_theta_eff | $\sin^2\theta_W = \alpha\omega = 15/64$ at the hinge | 0.234375 | 0.231483 +- 0.000121 (S044SEF) | +24 | +1.25e-2 | off (pinned 1.2 to 1.3 per cent) |
| up_electron_bare | bare seesaw $m_u/m_e = 2$ | 2 | 4.23 +- 0.14 (Q002M, S003M) | -16 | -0.53 | off |
| down_electron_bare | bare seesaw $m_d/m_e = 7/3$ | 2.333 | 9.20 +- 0.14 (Q001M, S003M) | -50 | -0.75 | off |
| top_electron_bare | bare seesaw $m_t/m_e = \sqrt{10}$ | 3.162 | 337777 +- 533 (Q007TP, S003M) | -634 | -1.0 | off |
| neutron_proton_bare | bare holon $m_n - m_p = 0$ | 0 | 1.29333 MeV (S017M, S016M) | -2.3e6 | -1 | off |
| proton_electron_bare | bare holon $m_p/m_e = E_p/E_e = 1$ | 1 | 1836.15 | -2.3e9 | -1.0 | off |
| proton_lifetime_x12 | $\tau_p \sim M_X^4/(\alpha_X^2 m_p^5)$, $M_X$ at $\alpha_1=\alpha_2$ | 6.5e22 yr | > 9e29 yr (S016T) | | 7.1 orders below | off (pinned 6 to 8 orders) |
| proton_lifetime_x23 | the same, $M_X$ at $\alpha_2=\alpha_3$ | 3.8e36 yr | > 9e29 yr (S016T) | | | within limit |

Counts: 16 rows; within error 4, within 1% 4, within limit 1, off 7: the prediction held. Median |rel| over the 14
value rows 1.05e-2; over the 7 value rows not off 2.0e-5.

Coverage: 11 of the 22 headline ids have a row (0.50); 6 have a row that is not off ($m_\mu$, $m_\tau$, $m_p$, $m_W$,
$m_W/m_Z$, the top's charge). Missing: $m_e$ (the unit: the package gives ratios), $m_s$, $m_c$, $m_b$, $m_Z$, $m_H$,
$m_{\pi^\pm}$, $m_{\pi^0}$, the three neutrino $\sin^2\theta_{ij}$; not in the table: $\alpha_s(M_Z)$, $\alpha(M_Z)$, the
CKM matrix. Predicted with no PDG row to meet: $\alpha_s = 1/10$ and $\alpha = 1/128$ at the hinge, $\alpha_3(M_Z) =
109/1614$ from the $\alpha_1 = \alpha_2$ meeting.

The 1/128 against $1/\alpha(M_Z) = 127.951$ in `tests/modem/test_modem.py::test_the_fine_structure_constant_through_the_modem`
uses a typed measured value (from memory; rule 3); the PDG table has no $\alpha(M_Z)$ row, so it could not move onto
the list. It stays as it was and is listed here as owed: a measured $\alpha(M_Z)$ has to come into `particles.measured`
(or `codata`) first.

## Tests moved onto the list (their names kept, so the cheat sheet's pointers still resolve)
- `laws/test_established.py::test_H_096_koide_tau_prediction_2026` -> `koide_tau` (one sigma)
- `laws/test_established.py::test_H_089_koide_Q_two_thirds_alone` -> `koide_Q` (the typed 1e-5 on Q became a relative
  bound 1e-5, slightly stricter; it holds at 3.1e-6)
- `laws/test_established.py::test_H_082_three_different_lepton_masses_with_two_ninths` and
  `modem/test_modem.py::test_the_screenings_weights_and_the_leptons_places` -> `muon_electron_ratio` (3e-5),
  `tau_muon_ratio` (the stricter of the two tests' bounds, 2e-4; it holds at 2.0e-5); both tests now check that their
  own law (Koide's form at 2/9; the lepton places on the Mercator) gives the row's prediction
- `test_layers_sheet.py::test_rates_and_couplings_through_the_six_layers` -> `sin2_theta_eff` (off, pinned 1.2 to 1.3
  per cent); its CODATA part stays
- `laws/test_views_of_the_basics.py::test_alpha_W_in_einstein_is_fermis_constant_over_the_w_mass` -> `w_mass_from_fermi`
  (G_F within 3 per cent became m_W within 1.5 per cent, the same bound halved by the square root); its second line,
  the textbook law with measured alpha, sin^2 theta_W and m_W, reads m_W through the row
- `particles/test_kinematics.py::test_owed_quark_electron_mass_ratios_vs_pdg` -> the three bare quark rows (off)
- `nuclei/test_nucleon_views.py::test_owed_nucleon_mass_and_splitting_vs_pdg` -> `neutron_proton_bare`,
  `proton_electron_bare` (off)
- `modem/test_unification.py::test_owed_the_proton_outlives_the_measured_limit` -> `proton_lifetime_x12` (off, pinned
  6 to 8 orders), `proton_lifetime_x23` (within limit)
- `test_paper.py::test_charges_anomalies_and_weak_mixing_on_a_family_CRY_012_109_010` was not touched: its 3/8 is the
  weak angle at full symmetry and it reads no PDG value.

Left where they are, since they use PDG values as inputs or compare measured with measured, not a prediction with the
PDG: the screening at M_Z and the hadrons' place (test_modem, the PDG masses are inputs), the ball grammar's no-hit for
the muon and the pion (test_modem), alpha(0) from the hinge (test_alpha_from_the_hinge, against CODATA), hydrogen and
the Lamb shift (test_binding, against NIST), the nucleons' CODATA mean against the PDG (test_nucleon_views
CRY-NEW-291), CODATA against the PDG (test_codata). `particles/kinematics.py::pdg_matter_ratio_gaps` and
`nuclei/nucleon_views.py::nucleon_relativistic_vs_pdg` still read the PDG themselves for their own dicts; the list takes
only their bare predictions.

## Slips
- Predictions after a scratch look at the values (above).
- `test_sides` fails on the new module: `physics.particles` is the machine's side, and the list reads the modem, the
  observer, codata and the nucleon views. The module is an application (like `particles.masses`); it needs the one
  line `"physics.particles.pdg_views": "application"` in `physics/sides.py`'s SIDES, outside this run's files.
  Checked in memory: with that line the test passes.

## Limits
- The status page builder (`tools/build_status.py::build_pdg_data`) still returns the empty slot, and
  `tests/test_site_status.py` pins it as pending; both have to read `sheets/pdg.json` (outside this run's files).
- `run_all.py` does not list `particles/test_pdg_views` yet.
- Errors of the predictions' own PDG inputs are not propagated; the pull is the PDG error alone.

## Coordinator, at review

The row proton_electron_ratio (m_p/m_e = 6 pi^5) is taken off the list: the package itself calls it a count match (CRY-NEW-164, chance 1.7 per cent in the alphabet) and its ten-ball reading was withdrawn (CRY-NEW-165). Under rule 10 a number on the list must be the output of a law. m_p now stands only as the bare holon row (off). Counts after: 15 rows, 4 within error, 3 within 1 per cent, 1 within limit, 7 off; 10 of 22 headline ids covered, 5 not off.
