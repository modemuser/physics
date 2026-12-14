# Run 2568: where the package stands on the PDG quantities that had no row (`physics.particles.pdg_views`)

Run 2566 (CRY-NEW-380) gathered the package's comparisons with the PDG into one list, 15 rows, covering 10 of the 22
headline ids (5 by a row not off). Missing were $m_e$, $m_s$, $m_c$, $m_b$, $m_Z$, $m_H$, $m_{\pi^\pm}$, $m_{\pi^0}$ and
the three $\sin^2\theta_{ij}$ of the neutrinos; the CKM matrix and $\alpha(M_Z)$ had no row in the table; $m_n - m_p$ had
only the bare row. This run asks the package, with the current settings and no new put-in and no fit, which of them it
can compute, and writes the answer into the list: a row where a law computes it, a stated reason where none does.

## Searched first
- `registry.py find`: "Higgs mass" 1 record (CRY-2091, the E6 x SU(3) lead; no mass); "Z mass" 4 (CRY-352 open: $m_W/m_Z$
  and $m_H/m_Z$ as a target; CRY-154, CRY-1674, CRY-1778 do not compute $m_Z$); "pion mass" 0; "neutrino mixing" 1
  (CRY-351 open: the PMNS angles as a target); "quark mass" 28 (CRY-348 open; CRY-846, CRY-847, CRY-917, CRY-996 to
  CRY-999, CRY-1112, CRY-1155, CRY-1626 to CRY-1632, CRY-1704, CRY-1732, CRY-1742, CRY-1747, CRY-1751, CRY-1767: mass
  tables and ladders tried in runs; the last word, CRY-1751, "measured, all fail"); "CKM" 24 (CRY-350 open; CRY-1007
  reading B gives the tri-bimaximal pattern; CRY-1193 one zero-mass row with $|V_{0j}| = 1/\sqrt3$; CRY-1770 to
  CRY-1787 multi-storey scans, fits of many choices by their own second read, CRY-1837). `seen.py` on "neutron proton
  step" and "Z mass Fermi": CRY-NEW-166 to CRY-NEW-171, CRY-NEW-183, CRY-NEW-184, CRY-NEW-290, CRY-NEW-294 (the neutron
  step), nothing on $m_Z$ from Fermi's constant.
- In the package (`particles/`, `modem/`, `nuclei/`, `quantum/`, `light/`): no function gives a Higgs mass (the doublet
  is a pair of roots, `unification.higgs_doublet`, `masses.standing_higgs`; no potential, no quartic), a pion mass
  (`hadrons.meson` builds the colourless pairs, `hadrons.pi0_count` the anomaly count; no meson mass law), a mixing
  matrix of the neutrinos or the quarks (`masses.seesaw_spectrum` gives the neutral seesaw's masses only), or a mass of
  the second and third quark families (`kinematics.matter_seesaw_table` is one mass per name, the same for all three
  families; `masses.masses_by_mode` under the standing doublets gives lepton = down with three masses by ring mode,
  47.43, 46.17 (twice), 10.90 (twice), and names no generation by a mode).
- What the package does have for the rest: $m_W$ from Fermi's constant with $\alpha_W = 1/30$ (row `w_mass_from_fermi`)
  and $\cos\theta_W = 7/8$ at the hinge (row `w_z_mass_ratio`): together $m_Z$, with no measured mass on the predicted
  side, only CODATA's $G_F$. For the neutron step, `hadrons.neutron_proton_step` (run 2382, its factor of three withdrawn
  in CRY-NEW-171), the down-up step of the standing doublets at ring mode 0 (`masses`, test
  `test_particles::test_the_down_up_step_in_the_machine`) and the raster's unit $u = 3\sqrt5\,\hbar/(m_N c)$
  (`tick_laws.walk_scale`, the current setting; run 2382 used $6\hbar/(m c)$).
- $\alpha(M_Z)$ at the PDG's REST service: `summaries/S043` (W) and `summaries/S044` (Z) carry the masses, widths,
  couplings $g_V$, $g_A$, asymmetries and $\sin^2\theta_{\rm eff}$, no $\alpha(M_Z)$; the ids past the fetch's ranges
  (S141 to S160, Q131 to Q140) and the other first letters (A, C, D, E, F, G, H, K, L, N, P, R, T, U, V, W, X, Z at 001)
  answer 500. The table `registry/data/pdg_summaries.csv` has no $\alpha_s$ or $\alpha(M_Z)$ row either; for the CKM it
  has only S052 ($|V_{cb}|$ from three channels).
- New here relative to CRY-NEW-380: the $m_Z$ row, the neutron step through the machine as a row, the reasons for what
  stays missing in `sheets/pdg.json`.

## Predictions (before the code ran; the two values estimated by hand from the existing rows' numbers)
- Of the 11 missing headline quantities, 1 gets a row ($m_Z$), and it is not off: $m_Z = m_W^{\rm Fermi}/\cos\theta_W
  \approx 79.68/0.875 = 91.06$ GeV against 91.19, about $-0.14$ per cent, within 1 per cent (far outside the PDG's
  error). The other 10 stay missing, each with its reason.
- $m_n - m_p$ through the machine: $m_e - \alpha m_N/(3\sqrt2\cdot 3\sqrt5) \approx 0.511 - 0.241 = 0.27$ MeV against
  1.293, off by about $-79$ per cent.
- Coverage: 11 of 22 headline ids with a row (0.50), 6 not off. Rows: 17; within error 4, within 1% 4, within limit 1,
  off 8.
- $\alpha(M_Z)$: no node at the service (seen in the search), so test_modem stays as it is.

## Results (`python -m physics.particles.pdg_views`, then `physics.tests.particles.test_pdg_views`)

Two new rows:

| key | law | predicted | PDG (id) | pull | rel | status |
|---|---|---|---|---|---|---|
| z_mass_from_fermi | $m_Z = \dfrac{m_W}{\cos\theta_W} = \sqrt{\dfrac{\pi\alpha_W}{\sqrt2\,G_F}}\Big/\sqrt{1-\tfrac{15}{64}}$, $\alpha_W = 1/30$ | 91.0603 GeV | 91.18787 +- 0.00197 (S044M) | -65 | -1.40e-3 | within 1% |
| neutron_proton_step | $m_n - m_p = (m_d - m_u) - \dfrac{\alpha\hbar c}{3\sqrt2\,u}$, $m_d - m_u = m_e$ at ring mode 0, $u = \dfrac{3\sqrt5\,\hbar}{m_N c}$ | 0.27026 MeV | 1.29333 (S017M, S016M) | -1.8e6 | -0.791 | off (pinned -0.80 to -0.78) |

The $m_Z$ row needs one measured input on the predicted side, Fermi's constant (CODATA), as the $m_W$ row already does;
no measured mass enters. Its miss is the $m_W$ row's ($-0.85$ per cent) less the $m_W/m_Z$ row's ($-0.72$ per cent).
The neutron step reads the PDG's $m_e$ as the unit of the machine's down-up step (the package works in ratios), CODATA's
$\alpha(0)$ and CODATA's nucleon mean $m_N$: $m_e - \alpha m_N/(3\sqrt2\cdot3\sqrt5) = 0.51100 - 0.24074 = 0.27026$ MeV.
With run 2382's unit $u = 6\hbar/(m c)$ it was 0.242 MeV (CRY-NEW-171); the current setting $u = 3\sqrt5\,\hbar/(m_N c)$
moves it to 0.270: still a fifth of the measured step.

A fix found on the way: since 6 pi^5 was taken off (run 2566, coordinator), no row covered the proton's mass S016M; the
bare holon row `proton_electron_bare` ($m_p/m_e = 1$, off) is the package's one prediction of $m_p/m_e$ and now covers
it, as the bare quark rows cover theirs.

Counts: 17 rows; within error 4, within 1% 4 (now with $m_Z$), within limit 1, off 8. Median |rel| over the 15 value rows
1.25e-2; over the 8 value rows not off 7.1e-4.

Coverage: 12 of 22 headline ids have a row (0.545), 6 by a row not off ($m_\mu$, $m_\tau$, $m_W$, $m_Z$, $m_W/m_Z$, the
top's charge). Missing, each with its reason in `MISSING_REASON` and as `missing_reason` in `sheets/pdg.json`:
- $m_e$ (S003M): the unit; the package gives ratios.
- $m_s$, $m_c$, $m_b$ (Q003M, Q004M, Q005M): the bare seesaw is one mass per name, the same for all three families; the
  standing doublets give lepton = down with three masses by ring mode, $47.434$, $46.165$ (twice), $10.898$ (twice) in
  the table's unit, the up type $0$ at mode 0, and the package names no family by a mode; no quark angle like Koide's 2/9.
- $m_H$ (S126M): no Higgs potential; the doublet is two roots, with no quartic and no mass law (CRY-352 open).
- $m_{\pi^\pm}$, $m_{\pi^0}$ (S008M, S009M): no meson mass law; the light quarks at mode 0 are $m_u = 0$, $m_d = m_e$, no
  confinement scale is computed; the pions' charge splitting would need a meson's own light, coded for baryons only.
- $\sin^2\theta_{12}$, $\sin^2\theta_{23}$, $\sin^2\theta_{13}$ (S067P12, P23, P13): no mixing law in the package; the
  neutral seesaw gives masses only; the run-side patterns (CRY-1007 tri-bimaximal in one labelling, $\sin^2\theta_{13} =
  0$ against 0.0217) are not in the code.
- The CKM: the table holds only S052 ($|V_{cb}|$ by channel) and the package has no mixing law (CRY-847: no parameter-free
  candidate; CRY-1751: the mass tables on file fail). No row, no headline id.

$\alpha(M_Z)$: the PDG's REST service has no node for it (S043 and S044 checked, and the ids past the fetch's ranges);
`tests/modem/test_modem.py::test_the_fine_structure_constant_through_the_modem` stays as it was, with its typed 127.951
listed as owed under rule 3. `no_pdg_value()` now says the service was checked. `measured.py`, `registry/data/` and
test_modem were not touched.

Tests: `test_pdg_views` 11 of 11 (two new: `test_the_neutron_step_is_the_machines_down_up_step_less_the_light`,
`test_what_stays_missing_says_why`; seen red first: the off list and the missing set failed before the rows existed),
`test_sides`, `test_config`, `test_numbers` (814 bare numbers in 90 modules, unchanged: the tolerances are keywords),
and the two tests the rows name outside this file
(`nuclei/test_nucleon_views.py::test_owed_nucleon_mass_and_splitting_vs_pdg`,
`particles/test_particles.py::test_the_down_up_step_in_the_machine`).

Against the predictions: $m_Z$ as predicted (one new headline row, within 1 per cent, $-0.14$ per cent); the neutron step
as predicted ($-79$ per cent, off); the row counts as predicted (17; 4, 4, 1, 8). Coverage came out 12, not 11, of 22:
the prediction missed that $m_p$ had no covering row (above).

## Slips
- The two predicted values were estimated by hand from the existing rows' numbers before the code ran; they are not
  blind.
- The prediction of coverage miscounted the starting point: run 2566's coordinator note gives 10 covered, which already
  lacked $m_p$, and the task's list of missing quantities did not name it either.

## Limits
- The $m_Z$ row is tree level: no running from the hinge to the Z, like the $m_W$ and $m_W/m_Z$ rows; its miss is far
  outside the PDG's error and inside 1 per cent.
- The neutron step takes the nucleon's quarks at ring mode 0 and the light at one raster step; neither is seen through
  the modem here (CRY-NEW-169 found the modem's angle moves the light).
- `tools/build_status.py` still returns the empty PDG slot and does not read `sheets/pdg.json`; `run_all.py` does not list
  `test_pdg_views` (both outside this run's files).
