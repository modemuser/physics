# Run 1736: the yearly swing of m_mu/m_e if delta = (2/9)/gamma with the laboratory's speed against the background

1 Dec 2026. A PREDICTION from a hypothesis that is NOT established (CRY-709, run 1728). Nothing in registry/, MAP.md, map.html, the working rules, PREMISES.md, git touched; nothing published; no web. All measured values from memory.

## Read first
the working rules; sims/run1728/lab_notes.md (and its masses.py, speeds.py); notes/literature-check-2026-12-01-mass-ratio-variation.md; CRY-709. Searched (find/seen) not repeated: run 1728 did it for this exact subject; this run only computes consequences. Names free (ls).

## Predictions held BEFORE computing
- Apex at ecliptic (171.67, -11.15) (from run 1728). Earth moves toward (lambda_sun - 90). Speed max when lambda_sun ~ 261.7, i.e. mid-December (about 12-13 Dec); min near 12-13 June. Eccentricity shifts by a day or two at most.
- beta^2/2 range 6.46e-7 to 8.86e-7 (run 1728); ln(mu/e) swing +-1.5e-6; mu/e LOWEST at maximum speed (delta falls, d ln r/d delta = +56).
- Semi-annual term small: ~ (v_E^2/ (2 V^2)) ~ 0.3 percent of mean, below 5 percent of the annual term.
- Daily term in beta^2/2: ~ V_perp v_rot/c^2 ~ 1e-9..1e-10 -> ln(mu/e) ~ 1e-8 at most.
- Sum of square roots fixed and sum of masses fixed give the SAME individual masses (Sum m = 6M for exact Koide form); electron-fixed differs.
- Law (c) 1-beta^2 doubles the swing and the shortfall (so it can not match the measured 7.88e-7 with the Sun: it would give 1.5e-6): recorded as a variant only.
- Existing precise muon data spread over months probably already exclude +-1.5 ppm, IF they have 0.1-0.2 ppm seasonal consistency, from memory unverified.

## Run
`.venv/bin/python sims/run1736/swing.py` (outputs `results.json`, table printed). Own rotation matrices: galactic -> equatorial J2000 (Hipparcos matrix, from memory, reproduces RA 167.94, Dec -6.95), equatorial -> ecliptic (rotation about x by obliquity 23.4392911 deg). Earth: Kepler orbit, n a = 29.78 km/s, e = 0.0167, varpi = 102.94 deg + 0.323 deg/century, mean longitude 100.46 deg + 0.98565 deg/day from J2000, 15-minute steps through 2027; heliocentric velocity added to the Sun's 369.82 km/s toward the apex.

## Results (all matched or sharpened the predictions)
- Apex ecliptic (lon, lat) = (171.667, -11.155) deg (run 1728's value reproduced).
- |v| max 399.54 km/s on 13 Dec 2027 (22:30 UT); min 341.10 km/s on 12 Jun 2027 (21:45). Predicted 12-13 Dec / 12-13 Jun: right.
- beta^2/2: mean 7.657e-7 (the mean uses rms speed 371.00, not the Sun's 369.82; run 1728 gave 7.609e-7 for the Sun alone), max 8.881e-7, min 6.473e-7, half-range 1.204e-7 (15.7 percent of the mean).
- Fourier of beta^2/2: annual 1.2032e-7 (max at day 346.1 = 13 Dec); semi-annual 2.07e-9 (1.7 percent of annual; max day 174 and 357); third 6.4e-11.
- Daily term (beta^2/2): 1.4e-9 to 1.7e-9 depending on date and latitude, maximum at local sidereal time 4.9-5.5 h (the apex RA 168 deg minus 90 deg is 5.2 h, as predicted).
- Koide derivatives at 2/9: d ln(mu/e)/d delta = 56.1439, tau/mu -4.9171, tau/e 51.2268; fixed M: d ln m_e = -51.4888, m_mu +4.6551, m_tau -0.2620. Sum of masses = 6M and sum of square roots = 3 sqrt(M) for every delta (exact): cases (ii) and (iii) are the same.
- Law (a) and (b) identical: ln(mu/e) half-range 1.502e-6; tau/mu 1.316e-7; tau/e 1.371e-6. Law (c): twice.
- HFS: d ln nu/d ln r = -0.98556; amplitude 6.61 kHz (13.2 kHz peak to peak).

## Slips and limits
- Prediction slip: none on dates; the shortfall mean 7.657e-7 differs from run 1728's Sun-only 7.609e-7 (I had quoted the Sun's figure as the mean in my head); with the proper mean the miss to the measured 7.881e-7 is 2.8 percent, not 3.5.
- Earth orbit constants and Hipparcos matrix from memory; the date of the extremes may be off by about a day (apex and eccentricity inputs), not by more.
- Experiment dates and uncertainties of muon measurements are from memory, unverified. No look-ups done. Not decided whether existing data exclude the swing: that needs the look-ups listed in the note.
- No hostile read; no Lean; no registry changes (not allowed).
