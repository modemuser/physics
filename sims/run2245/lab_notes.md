# run 2245: the other 69 stages at E16 as dark matter, a lead

**Asked for:** a lead from a side discussion (11 Dec), to be checked and recorded: the light of the stages next to ours
lands in ours as weight at rest, and the weight of the 69 other stages, counted by how much of each overlaps ours, is
16/3 of ours, near the measured ratio of dark to ordinary matter.

## Searched first

`registry.py find` and `seen.py` for dark matter, the 70 stages, four links, 16/3. Found:
- CRY-899, CRY-901, CRY-1609 (Lean): eight null links with Gram 1 - J, 70 four-link stages, split 1, 16, 36, 16, 1.
- CRY-918: no body of another stage is at rest in our space (slowest 1/sqrt10 of light's speed).
- CRY-1518 (run 1927): a body at rest in another stage projects into ours time-like, (M/m)^2 = 10/9 ... 16/9, seen
  speed 3/13 ... 0; five weights and two splitting rules gave the others 9.5 to 47 times ours, the six other quaternion
  stages 0.75 to 4.08, none near 5.4. Its open note: anything of another stage seen here is fast, which haloes are not.
- CRY-1903 (run 2166): single roots projected on the 70 stages.
- The book's section on other link sets and the failures under it: CRY-930 (the others' light, at the weight 5.4,
  is 6 to 33 extra neutrino kinds; their matter, tied to their light, oscillates with ours), CRY-931 and CRY-941
  (colliding clusters), CRY-935 (averaging), CRY-936 (175 galaxies), CRY-900, CRY-903, CRY-904 (leaks and backgrounds).

New here relative to CRY-1518: the overlap of whole stages (product of principal cosines) as the weight, which stops
after the 16 sheet neighbours; where an outside link lands (at rest); the direction dependence of a neighbour's light.

## Tested, predicted

Predicted (the side discussion's numbers, to be reproduced exactly): shared span of k links is (k-1)+1; an outside
link projects to T_A/3; product of cosines 1, 1/3, 0, 0, 0; total 19/3; sheet drift 1/3; a body from a sheet at 3/13
with (M/m)^2 = 10/9; the sum of all eight links lands on every stage as (7/3) T. My own prediction for light in an
arbitrary direction of a neighbour: time-like in ours, but not at rest.

## Results (exact unless said)

All predictions reproduced, asserted in `run.py`:

$$P_A(n_j) = \tfrac13 T_A \ (j \notin A),\qquad \prod \cos\theta_i(A,B) = \frac{|\det G_{AB}|}{\sqrt{|\det G_{AA}\det G_{BB}|}} = 1,\ \tfrac13,\ 0,\ 0,\ 0 \ \ (k = 4,3,2,1,0),$$

$$\sum_B \prod\cos\theta_i(A,B) = 1 + 16\cdot\tfrac13 = \tfrac{19}{3},\qquad \frac{\text{others}}{\text{ours}} = \frac{16}{3} = 5.333.$$

Guide only (Planck 2018 VI, arXiv:1807.06209, Table 2, TT,TE,EE+lowE+lensing): Omega_c h^2 / Omega_b h^2 =
0.1200(12) / 0.02237(15) = 5.364 +- 0.065; 16/3 is 0.48 sigma below. Ordinary share 3/19 = 0.1579 against 0.1571.

In digits (numpy, 20,000 directions): light moving in any direction of a sheet neighbour lands time-like in ours
(all directions), with speed 0 along the unshared link, up to 1 along the shared links, mean 0.80 over an even spread
of directions; mean m^2 = 0.44 E_B^2. By hand: the only null vectors that are sums of a stage's links with
non-negative coefficients are the links themselves (|sum c_i n_i|^2 = sum c_i^2 - (sum c_i)^2).

## Failed or partial

- My own guess that only the unshared link's light would be at rest held; but the lead's "cold" holds only for light
  along that link. Light of a neighbour spread evenly over directions lands hot (mean 0.80 c). Which describes the
  neighbours' light is open and decisive.
- Bodies of a neighbour land moving at 3/13 (CRY-1518): not cold.

## Limits and what is a reading

- That gravity reads another stage through its overlap with ours is a reading (CRY-905: no walker crosses).
- The weight is the product of the cosines, linear. The squared weight gives 16/9 = 1.78. CRY-1518 tried five other
  weights with other results; this one is chosen after them. Equal content in every stage is assumed.
- CRY-930's first failure (extra radiation) assumed the others' light reads as radiation in ours; where it lands at
  rest it does not. Its second failure (their matter oscillating with their light before atoms form), CRY-936
  (galaxies), CRY-931 and CRY-941 (cluster collisions) are not answered here.
- No comparison was forced; the Planck numbers are a guide.
