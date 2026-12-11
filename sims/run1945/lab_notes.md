# Run 1945: the yearly wobble of the lepton masses, worked out exactly and set against published measurements

5 Dec 2026. Exploration; measured values are GUIDES, each with its source. No git, no Lean, nothing written outside this folder. Network used for two things only (the Particle Data Group's service; published literature), generic queries.

new: (against CRY-709, CRY-717, CRY-723 and the notes of 1 Dec, which already hold the swing of the ratios, the dates 12 June and 13 December and an undecided look-up of muon data) (1) the clock limits on a yearly term in m_e/m_p read at source and set against the electron's share: with the scale A fixed against the proton the reading is excluded by a factor of about 1e10; (2) the storage ring's frequency ratio per run read at source (spring 2019 against winter 2019-20): the one escape (m_e/m_p fixed, the muon moving) is 5.6 standard deviations from the data; (3) the eccentric orbit and a laboratory at 40 degrees north; the two muonium lines at 1.7 T worked out for the daily term against the published sidereal fit; the exact dependence of each observable in two cases.
reproduced: CRY-709's range 340.65 to 399.08 km/s (circular orbit), the shortfall 7.88e-7 and the needed 376.4 km/s; CRY-717's derivatives 56.144, 51.227, -4.917, its amplitudes and its dates; CRY-723's shares 11.44, 1.03, 0.06 (the electron moves); CRY-717's statement that the sum of the masses and of their roots is fixed.

## Searched first
- `registry.py find yearly wobble annual modulation mass ratio`: three records: CRY-709 (the reading and the shortfall), CRY-717 (run 1736: the yearly swing already predicted: mu/e +-1.50e-6, largest about 12 June, smallest about 13 December; the look-ups of 1 Dec in its open note: not excluded, mostly not addressed), CRY-723 (run 1742: no consistent mechanism; with the scale fixed it is the ELECTRON that moves: d ln m_e/d Phi = +11.44, mu -1.03, tau +0.06).
- `registry.py find observer speed cosmic background shortfall`: 11 records, the relevant ones the same three plus CRY-843, CRY-703, CRY-710.
- `registry.py find sidereal Lorentz violation clock proton electron`: nothing on clocks.
- `seen.py yearly wobble`, `seen.py muonium hyperfine`: notes/literature-check-2026-12-01-mass-ratio-variation.md, notes/lookup-2026-12-01-muon-data-by-season.md, notes/prediction-yearly-swing-of-the-muon-mass-2026-12-01.md, notes/hostile-read-2026-12-01-evening.md (item 17).
- Read: CRY-709, CRY-843, CRY-664, CRY-1513, CRY-1517, CRY-703, CRY-710, CRY-717, CRY-723; sims/run1728 (lab notes, speeds.py).
- So this run is NOT the first statement of the wobble. What is on file: the amplitudes for ratios, the dates, a look-up of muon data by season (not decided). What is not on file: the clock limits on a yearly variation of m_e/m_p read at source and set against the electron's share; the eccentric orbit and a laboratory's latitude; the exact dependence of each observable; run-by-run muon data read for the test.
- `ls sims/ | grep run1945`: free.

## Tested
The reading sqrt(m_k) = A (1 + sqrt2 cos(delta + 2 pi k/3)), delta = (2/9)/gamma, gamma from the LABORATORY's speed against the frame where the cosmic background has no dipole. (Stated once: delta = (2/9)(1 - beta^2/2) agrees to this order, the difference is (2/9)(beta^4/8) about 6e-14 relative; a particle's own speed does not enter: CRY-723 shows that reading is excluded by kinematics.) Part A: the prediction (velocity through the year; exact derivatives; amplitudes and dates; each observable). Part B: against published limits.

## Predicted (before computing and before reading the literature)
- P1. Circular orbit reproduces CRY-709's 340.65 to 399.08 km/s; with eccentricity the extremes move by under 0.6 km/s (CRY-717: 341.1 and 399.5); fastest about 13 December, slowest about 12 June; yearly amplitude of beta^2/2 about 1.20e-7; daily amplitude at 40 degrees north about 1.4e-9.
- P2. d ln m_k/d delta at 2/9: electron about -51.5, muon about +4.6, tau about -0.3 (from CRY-723's 11.44, 1.03, 0.06 divided by 2/9, signs reversed since Phi lowers delta there). The electron moves most, by a factor of about eleven over the muon. d ln(mu/e)/d delta = 56.144.
- P3. The three cases (A fixed; sum of sqrt masses fixed; sum of masses fixed) are ONE case: sum sqrt(m) = 3A and sum m = 6A^2 for every delta at amplitude sqrt2.
- P4. Yearly amplitudes: mu/e 1.50e-6, tau/mu 1.3e-7, tau/e 1.37e-6; daily about 1.8e-8 in mu/e.
- P5. Clocks: with A fixed against the proton the electron's mass moves by about 1.4e-6 a year; I expect published limits on a yearly term in m_e/m_p near 1e-16 to 1e-17, so excluded by a factor of 1e10 or more. The only escape: A follows so that m_e/m_p is fixed and only the muon and tau move.
- P6. For that escape the muon data decide. Guess: the storage-ring frequency ratio from a winter run and a spring run agree to about 0.5 parts per million against a predicted difference near 2: about 4 sigma against. No published search at the yearly period for muons; sidereal searches only.
- P7. The mean over a year leaves the 2.8 per cent gap, over 10 sigma if the form is exact.

(The predictions above were written before `run.py` existed and before any page was read; the two leading lines `new:` and `reproduced:` were filled in afterwards.)

## Results (`run.py`, output `out.txt`, `results.json`; mpmath 40 digits for the masses, numpy for the orbit)

### Sources actually opened in this run (generic queries; nothing of the project sent)
| # | Source | What was read | Number read |
|---|---|---|---|
| S1 | Planck Collaboration (Y. Akrami and others), "Planck 2018 results. I. Overview and the cosmological legacy of Planck", A&A 641, A1 (2020), arXiv 1807.06205 (abstract page and full text, first 100 000 characters) | Sect. 2.1, Table 2 | v = 369.82 +- 0.11 km/s, beta = (1.23357 +- 0.00036)e-3, (l, b) = (264.021 +- 0.011, 48.253 +- 0.005) degrees, amplitude 3362.08 +- 0.99 microkelvin. The values given in the brief are verified. |
| S2 | Particle Data Group service, edition 2026, plain GET of summaries S003, S004, S035, S016 (cached in `pdg/`) | masses | m_e = 0.51099895069(16) MeV, m_mu = 105.6583755(23) MeV, m_tau = 1776.93(8) MeV, m_p = 938.27208943(29) MeV, muon mean life 2.1969811(22)e-6 s |
| S3 | R. Lange, N. Huntemann, J. M. Rahm, C. Sanner, H. Shao, B. Lipphardt, Chr. Tamm, S. Weyers, E. Peik, "Improved limits for violations of local position invariance from atomic clock comparisons", Phys. Rev. Lett. 126, 011102 (2021), arXiv 2010.06620 (abstract and full text) | yearly fit A cos(2 pi (t - t_p)/T_a) + B, t_p the perihelion, T_a the anomalistic year | potential's amplitude 1.65e-10 c^2; fitted yearly amplitude of nu(Yb+ E3)/nu(Cs): A/nu = -7(72)e-18 (data October 2010 to December 2019); of the ratio E3/E2: -16(13)e-18 (May 2016 to August 2020); (c^2/mu) d mu/d Phi = 7(45)e-8; (c^2/alpha) d alpha/d Phi = 14(11)e-9; drift of mu: -8(36)e-18 a year; sensitivity of every magnetic hyperfine line to mu: -1 |
| S4 | W. F. McGrew and 15 others, "Towards Adoption of an Optical Second: Verifying Optical Clocks at the SI Limit", arXiv 1811.05885 (2018) (abstract only) | Yb against Cs, 79 runs over eight months | k_mu = (-1.9 +- 9.4)e-7 |
| S5 | V. W. Hughes, M. Grosse Perdekamp, D. Kawall, W. Liu, K. Jungmann, G. zu Putlitz, "Test of CPT and Lorentz invariance from muonium spectroscopy", Phys. Rev. Lett. 87, 111804 (2001), arXiv hep-ex/0106103 (abstract and full text) | sidereal fit of the two lines at 1.7 T; data of 1995 and 1996 ("two years of data"), grouped by sidereal time only | fitted sidereal terms: nu12: -4 +- 13 Hz, nu34: -13 +- 15 Hz; nu12 - nu34: no variation within +-20 Hz (68 per cent); nu12 = 1 897 539 800(35) Hz, nu34 = 2 565 762 965(43) Hz at a proton frequency of 72.320 000 MHz; limit 2e-23 GeV. No yearly or run-to-run test reported. |
| S6 | Muon g-2 Collaboration (G. W. Bennett and others), "Search for Lorentz and CPT Violation Effects in Muon Spin Precession", Phys. Rev. Lett. 100, 091602 (2008), arXiv 0709.4670 (abstract and full text) | sidereal search in omega_a/omega_p, data of 1999, 2000 (mu+), 2001 (mu-); months not given | 95 per cent limits on a sidereal amplitude of the ratio: 2.2 ppm (mu+, 1999 and 2000), 4.2 ppm (mu-); b_Z = -(1.0 +- 1.1)e-23 GeV; no yearly analysis; the lowest frequency scanned is the inverse of each year's span |
| S7 | Muon g-2 Collaboration (D. P. Aguillard and others), "Measurement of the Positive Muon Anomalous Magnetic Moment to 0.20 ppm", Phys. Rev. Lett. 131, 161802 (2023), arXiv 2308.06230 (full text) | Table II, the ratio per run | R' x 1000: Run-2 3.7073016(13), Run-3a 3.7072996(11), Run-3b 3.7073029(18); combined 3.70730088(79) |
| S8 | Muon g-2 Collaboration (D. P. Aguillard and others), "Detailed Report on the Measurement of the Positive Muon Anomalous Magnetic Moment to 0.20 ppm", arXiv 2402.15410 (2024) (full text in two parts) | dates, subsets, consistency | Run-2 "acquired from March to July 2019", Run-3 "November 2019 to March 2020"; Run-3a = subsets 3B to 3G, 3I to 3M, Run-3b = 3N, 3O after a kicker cable upgrade; positrons 24.7, 33.1, 11.9 (1e9); the three ratios "statistically consistent", fit probability "about 20%"; a slicing over datasets and time chi2/ndf = 19.31/19 (p = 44 per cent); systematics correlated 51 ppb, uncorrelated 11 to 16 ppb; correlations between runs 0.03 to 0.05. No calendar dates by subset; no fit against the date. |
| S9 | search summaries only, pages not opened: day dates of the runs (23 March to 5 July 2019; 25 November 2019 to 19 March 2020, from a thesis listing); a Fermilab sidereal analysis of Runs 2 and 3 described in a talk and a thesis (no published number found); the two lifetime periods' values (on file since 1 Dec) | not cited as read | used only for the day-level window of the runs; the month-level statement of S8 gives the same answer |
Not found in this run: any published search at the YEARLY period in a muon observable; the months of the two lifetime periods; the calendar dates of the muonium runs of 1995 and 1996; a published final sidereal number from Fermilab.

### 1. The laboratory's velocity through a year
Apex of the Sun's motion: right ascension 167.942, declination -6.944 degrees; ecliptic longitude 171.668, latitude -11.152 degrees. Orbit: n a = 29.7847 km/s, eccentricity 0.0167086, perihelion 3 January (longitude of perihelion 102.947 degrees); rotation 0.4651 km/s at the equator, 0.3563 at 40 N (the laboratory put on the Greenwich meridian; the longitude only shifts the clock time of the daily term).
| case | slowest | fastest | mean speed | root mean square | beta^2/2 range | mean |
|---|---|---|---|---|---|---|
| circular orbit, no rotation (CRY-709) | 340.65 km/s, 13 June | 399.08, 13 December | 370.44 | 371.02 | 6.456e-7 to 8.861e-7 | 7.6580e-7 |
| eccentric orbit | 341.10, 13 June | 399.54, 14 December | 370.44 | 371.02 | 6.473e-7 to 8.881e-7 | 7.6580e-7 |
| eccentric, laboratory at 40 N | 340.74, 12 June | 399.90, 13 December | 370.44 | 371.02 | 6.459e-7 to 8.897e-7 | 7.6581e-7 |
CRY-709's range is reproduced (340.65, 399.08). beta^2/2 = 7.6580e-7 + 1.2038e-7 cos(2 pi (t - 13 December)/year) + 2.0e-9 (half-yearly); half the peak-to-peak 1.2041e-7. Daily term at 40 N: amplitude 1.34e-9 to 1.58e-9 through the year, mean 1.457e-9 (= V cos(dec) v_rot/c^2 = 1.455e-9), largest at 5.20 h local sidereal time. The yearly cosine is 0.932 in phase with the perihelion (it leads it by 21 days).

### 2. The masses: exact derivatives at delta = 2/9, amplitude sqrt2
With theta_k = delta + 2 pi k/3: d ln m_k/d delta = -2 sqrt2 sin(theta_k)/(1 + sqrt2 cos(theta_k)); the electron is k = 1, the muon k = 2, the tau k = 0.
| | d ln m/d delta | d ln m/d ln delta |
|---|---|---|
| electron | -51.4887793541 | -11.4419509676 |
| muon | +4.65510339118 | +1.03446742026 |
| tau | -0.261985775994 | -0.0582190613319 |
| mu/e | +56.1438827453 | +12.4764183878 |
| tau/mu | -4.91708916717 | -1.09268648159 |
| tau/e | +51.2267935781 | +11.3837319062 |
The electron moves most: eleven times the muon, two hundred times the tau (it sits next to the zero of 1 + sqrt2 cos). The three cases are one: sum of sqrt(m) = 3A and sum of m = 6A^2 for every delta (checked to 1e-35 at three angles), so holding A, the sum of the roots or the sum of the masses fixed is the same statement, and the mass-weighted mean of d ln m/d delta is zero. In that one case (call it case A): m_e +1.377e-6, m_mu -1.245e-7, m_tau +7.0e-9 (yearly amplitude; + means largest on 13 December). What a laboratory can see is only ratios against something else; the something else is the proton (the strong scale), so two extreme assignments: case A (A fixed against the proton; the electron moves against the proton) and case E (A moves by -6.89e-7 cos so that m_e/m_p is fixed; then the muon moves by 1.502e-6 and the tau by 1.370e-6 against both). Any mixture leaves a share of the 1.377e-6 on m_e/m_p.

### 3. The predicted modulation (delta = (2/9)(1 - beta^2/2); 1/gamma differs by 2.9e-13)
| ratio | yearly amplitude (half peak-to-peak) | largest | smallest | half-yearly | daily at 40 N |
|---|---|---|---|---|---|
| m_mu/m_e | 1.502e-6 (1.50 ppm) | 13 June | 13 December | 2.5e-8 | 1.82e-8 (18 ppb), phase: smallest at 5.2 h local sidereal time |
| m_tau/m_mu | 1.32e-7 (0.13 ppm) | 13 December | 13 June | 2.2e-9 | 1.6e-9 |
| m_tau/m_e | 1.370e-6 | 13 June | 13 December | 2.3e-8 | 1.66e-8 |

### 4. Observables and their exact dependence
| observable | dependence | case E (m_e/m_p fixed) | case A (A/m_p fixed) |
|---|---|---|---|
| (a) muonium hyperfine interval, nu ~ alpha^2 R_inf (m_e/m_mu)(1 + m_e/m_mu)^-3 | d ln nu/d ln m_mu = -1 + 3x/(1+x) = -0.98556, x = m_e/m_mu | 1.480e-6: +-6.61 kHz on 4 463 302 765 Hz; daily +-80 Hz. The two lines at 1.7 T (Breit-Rabi, field held by proton resonance): d nu12/d ln m_mu = -1.765e9 Hz, d nu34/d ln m_mu = -2.634e9 Hz: yearly +-2.65 kHz and +-3.96 kHz; daily at Los Alamos +-34 Hz and +-51 Hz, same sign, their difference +-17 Hz | against a caesium clock the hyperfine ratio follows m_p/m_mu: 1.2e-7; against an optical clock m_e^2/m_mu: 2.9e-6 |
| (b) muonium 1S-2S, nu ~ R_inf/(1 + m_e/m_mu) | d ln nu/d ln m_mu = x/(1+x) = 0.004813 | 7.2e-9: +-17.8 MHz on 2 455 528 941 MHz | dominated by R_inf ~ m_e: 1.4e-6 against any standard not made of the electron's mass |
| (c) omega_a/omega_p ~ a_mu (m_p/m_mu) x constants | -1 (+0.0015 from the electron loop in a_mu) | 1.500e-6 (1.50 ppm), smallest in June; daily 18 ppb | 1.24e-7 |
| (d) muon lifetime ~ 1/(G_F^2 m_mu^5) | -5, ASSUMING the Fermi constant fixed (nothing on file ties it to delta: `registry.py find Fermi constant muon lifetime` gives no such record) | 7.51e-6: +-16.5 ps | 6.2e-7: +-1.4 ps |
| (e) muonic atoms, E ~ reduced mass | m_p/(m_mu + m_p) = 0.899 (gross structure); the Lamb shift of muonic hydrogen roughly three times that | 1.35e-6 (about 4e-6 for the Lamb shift) | 1.1e-7 |
| (f) m_e/m_p | 1 | 0 | 1.377e-6, largest 13 December; daily 1.67e-8 |

### 5, 6. Against what is published
- **(f) and item 6: clocks.** A caesium hyperfine line carries m_e/m_p to the first power, an optical line does not (S3: sensitivity -1 for every magnetic hyperfine line). Case A predicts a yearly term of 1.377e-6 in nu(optical)/nu(Cs), of which 1.284e-6 is in phase with the perihelion (cos 0.932). Read at source (S3): fitted yearly amplitude at the perihelion's phase (-7 +- 72)e-18 over nine years of data; equivalently 7(45)e-8 x 1.65e-10 = (1.2 +- 7.4)e-17. The prediction is 1.8e10 times the one-sigma error (8.5e9 times |A| + 2 sigma; 8e9 against S4). The daily term (1.7e-8) is excluded as well by any day's comparison. **Case A is dead, by ten orders.** For any mixture the share left on m_e/m_p must be below about 1e-10 of the full swing; so only case E to that accuracy.
- **(c) the storage ring (case E).** omega_a = a_mu e B/m_mu holds for the stored muons with their rest mass; omega_p is the proton's; the ratio is measured, not derived. Read at source (S7, S8): Run-2 (March to July 2019) 3.7073016(13)e-3, Run-3a 3.7072996(11)e-3, Run-3b 3.7073029(18)e-3 (November 2019 to March 2020); statistics dominate and the systematics are almost fully shared. Mean of the yearly cosine over Run-2: +0.751; over Run-3 (uniform over the window): -0.663. Predicted R'(Run-3) - R'(Run-2) = +2.12 ppm; observed -0.30 +- 0.43 ppm: **5.6 standard deviations apart**. Run-3a alone against Run-2: predicted +2.3 to +2.5 ppm (for an end of Run-3a between 1 February and 1 March), observed -0.54 +- 0.46: 6.2 to 6.6. Fitted amplitude of a yearly term with the predicted phase: (-0.21 +- 0.31) ppm against 1.50 predicted; two-sigma upper limit 0.83 ppm, a factor 1.8 below the prediction. The collaboration's own slicing over datasets and time gives chi2/ndf = 19.31/19; the predicted swing would add about 30. This is my re-reading of published run values, not a published search; the day dates of the runs are from a search summary, the months from S8; how the data are spread inside Run-3 is not known to me (if Run-3a's mean cosine were only -0.6 the distance is still 5.6; if all of Run-3 had been taken in March, which the subsets' order rules out, 3.3).
- **Published sidereal searches.** Brookhaven (S6): limit 2.2 ppm on a sidereal amplitude of the ratio; predicted daily term 0.018 ppm: 120 times below the limit: not tested. Muonium (S5): predicted daily terms 34 Hz (nu12) and 51 Hz (nu34), same sign; the published fit gives -4 +- 13 and -13 +- 15 Hz: 2.6 and 3.4 standard deviations from the predicted sizes if the fitted numbers are amplitudes of a free-phase term on each line (I read them so; the fit was designed for an anti-correlated signal, and the published statement "within +-20 Hz" is for the difference, where the prediction is 17 Hz): disfavoured, not excluded. No yearly analysis in either. Fermilab's sidereal analysis: no published number found.
- **(a) muonium, yearly (case E).** Not tested as published. The lines were measured to 35 and 43 Hz from data of two years (S5); a swing of +-2.7 and +-4.0 kHz would spread line centres taken a month apart by hundreds of Hz to kHz unless every run sat at the same date; the run dates were not read. A re-analysis by date would decide at once.
- **(b) 1S-2S.** Published error 9.8 MHz (value read on 1 Dec, notes/lookup-2026-12-01-muon-data-by-season.md; not re-opened here); full swing +-17.8 MHz: 1.8 sigma of one measurement at an unknown date: not tested.
- **(d) lifetime.** Two periods agree to 1.3 +- 4.5 ps (on file, 1 Dec) against a swing of +-16.5 ps; months not found again: not decided; and it rests on the Fermi constant being fixed.
- **(e) muonic atoms.** Published precision of the muonic-hydrogen Lamb shift about 1e-5 (from memory, not opened): above the predicted 4e-6: not tested.
- **The tau.** 0.13 ppm on tau/mu against 48 ppm on the tau's mass: not testable.

### 7. The 3.5 per cent
With the service's masses: mu/e = 206.7682827(45), delta = 0.22222204707 +- 3.9e-10, shortfall 7.8817e-7 +- 1.7e-9 (reproduced). Needed speed 376.40 km/s. Sun: 7.6087e-7 (3.5 per cent low). Year's mean: 7.6580e-7 (rotation adds 1e-11): 2.84 per cent low; the error from the masses is 1.7e-9 and from the dipole 4.5e-10, so the gap 2.24e-8 is 12.8 standard deviations IF the amplitude is exactly sqrt2 and the form exact. With the amplitude free the shortfall itself is not detected (CRY-843: delta = 2/9 + (2.5 +- 6.3)e-6). No other piece of speed belongs in the reading: the frame is defined by the dipole itself; the Galaxy's and the Local Group's motions are already inside it. The needed speed is met on 2 March and 24 September. The tabulated mu/e is not a year's mean: it rests mostly on the muonium runs of 1995 and 1996, dates not read. Lepton masses in the tables are pole masses.

### 8. Verdict
(i) As stated (the laboratory's instantaneous speed) the reading is excluded: if the electron's mass carries any of the swing against the proton, by the clock comparison of S3, a factor of about 1e10; if only the muon and tau move, by the storage ring's own run values (S7, S8) at 5.6 standard deviations (two-sigma limit 0.83 ppm against 1.50 ppm), a re-reading by me and not a published search. (ii) The data sets that would turn (i) into a published-grade statement exist: the ring's ratio by subset against the calendar date for all six runs (a slicing over datasets and time is already in S8, without dates), and the muonium line centres of 1995 and 1996 by date. (iii) The cleanest new measurement is the muonium hyperfine interval or 1S-2S taken in June and again in December (+-6.6 kHz against tens of Hz).
What survives: 2/9 with no dependence on the laboratory's speed (then the 7.9e-7 is something else or nothing: it exists only with the amplitude exactly sqrt2), or an angle set by a speed that does not change through the year (the Sun's: 3.5 per cent short, 16 sigma on the exact form; no mechanism on file, CRY-723).

## Predictions against results
- P1 held (340.65, 399.08; eccentric 341.10, 399.54; dates 13 June, 13 to 14 December; 1.204e-7; daily 1.46e-9).
- P2 held (-51.49, +4.655, -0.262; 56.144).
- P3 held exactly.
- P4 held (1.502e-6, 1.32e-7, 1.370e-6; daily 1.82e-8).
- P5 held: the limit read is 7e-17, the factor 1.8e10.
- P6 held in substance, and the numbers I guessed were not the ones found: the runs differ by -0.30 +- 0.43 ppm against +2.12 predicted (5.6 sigma; I guessed about 4). No yearly search for muons found.
- P7 held (12.8 sigma).
- FAILED or not predicted: I did not predict that the published muonium sidereal fit already sits 2.6 to 3.4 sigma from the daily term; I expected the Brookhaven sidereal limit to be nearer the prediction than a factor 120.

## Slips
- First run of the script stopped on a summary entry without values in the service's file (fixed by skipping such entries).
- I first wrote the daily maximum as 17.2 h sidereal time by hand; it is 5.2 h (the east direction points at the apex), as CRY-717 has it.
- The perihelion time of 2026 is from memory to the hour; it moves the dates by hours only.

## Limits
- The storage-ring test is my arithmetic on three published run values with month-level dates read at source and day-level dates from a search summary; the spread of data inside Run-3 and the 3a/3b boundary are unknown; no published fit against the date exists. The stored muons move at gamma = 29.3; the reading is taken to mean the laboratory's speed only (CRY-723: the body's own speed is excluded by kinematics).
- The muonium sidereal comparison assumes the published fitted terms are free-phase amplitudes on each line.
- The lifetime rests on a fixed Fermi constant; muonic atoms and the 1S-2S precision are from memory or from the notes of 1 Dec.
- The clock argument takes the proton's mass (the strong scale) and the nuclear moments as not moving with delta.
- No hostile read by another reader; no Lean; nothing registered.
