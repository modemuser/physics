# Run 2270: the atom's shape from the walkers, as a 3D cloud

Explore mode (AGENTS.md rule 2). New relative to run 2264 (CRY-NEW-29..31), which read each state's shape as three
mean radii from one final snapshot of the walkers (the mixed density psi_T psi): here every walker's electron positions
are recorded over the measurement, and forward walking (descendant counts after a fixed time) gives the pure density
|psi|^2 within the guide's fixed nodes. Code: `physics.cloud` (new), a recorder callback in `physics.manybody`.

## Tested
Lithium 1s^2 2s (^2S) and the same three walkers without the swap sign ("boson"), at alpha = 0.10, L = 192;
helium 1s2s ^3S and 1s2p ^3P at alpha = 0.10, L = 256. Radial density D(r) = 4 pi r^2 rho(r) in Bohr radii, mixed and
pure; the clouds go to a turnable 3D page (`cloud.html`).

## Predictions (written before the run)
1. Lithium ^2S: D(r) has two maxima with a dip between: an inner peak near 0.3-0.4 a_0 (1s with Z_eff about 2.7) and an
   outer one near 3-4 a_0 (2s), dip near 1-1.5 a_0. The bosonic three: one peak only, near 0.4-0.5 a_0, nothing beyond
   about 2 a_0.
2. Helium 1s2p ^3P: the outer electron in two lobes along x with an empty plane at x = 0, its D(r) peaked near 4 a_0
   (hydrogen's 2p, the 1s screening the nucleus to Z_eff about 1). 1s2s ^3S: a spherical outer shell near 4-5 a_0.
3. Pure versus mixed: the same shells; the pure outer peak may move by tenths of a_0 from the guide's. The energies
   match run 2264 within its errors (Li ^2S -20.25 +/- 0.02 Ry at alpha = 0.10).

## Results (out.txt; 1,600 walkers, forward walking over 1.5 Ry^-1, 83,200 recorded walkers a state; 3.5 minutes in all)
| State | E (Ry) | mean ranked radii (a_0) | D(r) outer peak, true / guided | ESS true |
|---|---|---|---|---|
| Li 1s^2 2s ^2S | -20.238 +/- 0.009 (run 2264: -20.251 +/- 0.016) | 0.23, 0.53, 3.63 | 2.9 / 2.6 a_0 | 22,368 |
| Li without the swap sign | -23.330 +/- 0.023 | 0.24, 0.49, 0.87 | none (one shell) | 13,331 |
| He 1s2s ^3S | -4.863 +/- 0.002 | 0.64, 4.72 | 3.9 / 3.1-3.6 a_0 | 61,308 |
| He 1s2p ^3P | -4.738 +/- 0.001 | 0.67, 5.72 | 5.1 / 5.4 a_0 | 65,576 |
He 1s2p: the outer electron's |x|/r averages 0.71 (a pure p_x lobe gives 0.75, a sphere 0.50): two lobes along x.

## Verdicts
1. Lithium: two shells with a dip between, confirmed; the bosonic three share one shell (outermost at 0.87 a_0),
   confirmed. The outer peak at 2.6-2.9 a_0 is a little inside the predicted 3-4 a_0 (missed, low). The inner peak
   is not resolved by the histogram (bins 0.25 a_0, smoothed over five; the 0.62 a_0 printed for it is the smoothing);
   the ranked mean radii 0.23 and 0.53 a_0 carry it.
2. Helium: 1s2s's outer shell at 3.9 a_0, at the low end of the predicted 4-5 a_0. 1s2p's lobes along x confirmed, but
   the outer peak at 5.1 a_0 and mean 5.7 a_0 are further out than hydrogen's 2p (peak 4, mean 5 a_0) predicted:
   missed by about 25 % on the peak. Not tested here whether this is the lattice (alpha = 0.10), the guide's fixed nodes
   or the forward-walking time; it fits the 1s2p splitting being half of NIST's in run 2264 (an outer electron too far
   out overlaps the core too little).
3. Energies match run 2264 within its errors (lithium 0.7 standard errors apart).

## Slips and limits
- The radial histogram's resolution hides the 1s peak; the mean ranked radii are the better number for the core.
- Forward walking over 1.5 Ry^-1 only; a longer time would weight the true state more fully (fewer effective samples).
- Swap sign put in (law_pauli_antisymmetry, borrowed), as in run 2264. All claims here are computed; "shell" is a
  reading of the radial density.
- The page `cloud.html` spreads each dot by up to half a link for display ("smooth sites"); the data are on sites.

- Driver removed from the package on 15 Dec, last in commit 1facc051: atoms.walkers.cloud.write_json.
