# Run 2532: 1920 put in; tested against Planck 2018 VI Table 2 with its errors (cells: area x holons; the cosmos)

Searched first: CRY-NEW-346..349 (alpha_G = 2^-127 put in; Hubble sphere a hole; N alpha_G^2 = 1919.80).
Data new: registry/data/planck2018_table2.csv (fetch_planck_table2.py: the paper's source from arXiv 1807.06209,
14 MB, only ms.tex read, Table 2 parsed: 27 parameters x 6 data combinations, 68 per cent limits).
Put in (asked for: 1920 into the code): the universe's count is 1920 machine combinations of Dirac's count,
N alpha_G^2 = 1920 (spacetime.cosmos.COMBINATIONS). It was READ FROM H0 (run 2531): predicting H0 back is circular.
What the table can decide, predicted before running:
- the pin: N alpha_G^2 = 1919.8 +- 11.9 from H0's +-0.42 (0.62 per cent): every integer 1908..1932 fits at 1 sigma;
- with the machine's alpha_G = 2^-127 (no modem shift on gravity) H0 = 66.99, 1.6 sigma low; with CODATA's 67.653,
  0.02 sigma;
- across the six data combinations N alpha_G^2 moves with 1/H0: TT+lowE (66.88) about 1942, TE+lowE about 1898;
- the Hubble tension: 1920 sides with the CMB (the distance ladder's H0 near 73 would give about 1780; that value is
  not in the data);
- fractions (leads, many fit): Omega_m = 5/16 = 0.3125 against 0.3111 +- 0.0056 (0.25 sigma), Omega_Lambda = 11/16
  (0.25 sigma), Omega_b = 1/20 against 0.0490 (about 1.4 sigma). Other fractions with small denominators fit as well
  (4/13, 6/19 for Omega_m): the test lists them, it does not pick one.

Results (tests/spacetime/test_cosmos.py; module new, so red first):
- Pin: 1919.8 +- 11.9; every integer 1908..1931 fits at one sigma: the data alone do not single out 1920.
- H0 from 1920: 67.653 with CODATA's alpha_G (0.02 sigma; circular); 66.99 with the machine's 2^-127 (1.6 sigma low):
  the modem's 0.49 per cent on gravity is needed.
- The six data combinations: 1858 (EE), 1898 (TE), 1920 (all+BAO), 1928, 1931, 1942 (TT): each within its own one
  sigma of 1920 (0.55 to 0.9). Prediction right.
- Fractions within one sigma of Omega_m: 4/13, 5/16, 6/19; 5/16 at +0.25 sigma, Omega_Lambda = 11/16 at -0.25.
- Not tested (not in the data): the distance ladder's H0 (about 73) would give about 1780; 1920 sides with the CMB.
