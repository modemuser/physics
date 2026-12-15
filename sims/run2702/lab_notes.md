# Run 2702: does the package make an overlap a weight? The other link sets at E16 against Planck's dark-to-ordinary ratio

The target (already a test, red): `tests/spacetime/test_higher.py::test_target_the_dark_to_ordinary_ratio_is_plancks`,
Planck 2018 VI Table 2 (spacetime.measured), Omega_c h^2 / Omega_b h^2. The lead (CRY-2095, ported as CRY-NEW-439):
the product of the principal cosines between our four-link set A and the other 69 sets of E16 sums to 16/3.
The question: does a law the package already has read another set's content in ours with that weight?

## Searched first

registry.py find "dark matter", "link set overlap", "other link sets", "E16 weight", "principal cosines"; seen.py
"dark matter weight", "stages E16 others"; grep of registry/results for CRY-2095, CRY-1518, CRY-899, CRY-1609, CRY-930,
CRY-905, CRY-900, CRY-918, CRY-NEW-439; the book's other-link-sets.tex (read only).

- CRY-1518 (computed): a body at rest in another set, projected onto ours: time-like, mass sqrt10/3, sqrt(23/18),
  sqrt(3/2), 4/3 of m for k = 3, 2, 1, 0 shared links; energy (16 - k)/12 m. Two splitting rules x five weights give
  9.5 to 47 times ours; none near the measured ratio. Failed.
- CRY-2095 (computed, lead): product of principal cosines 1, 1/3, 0, 0, 0; others 16/3. Chosen AFTER CRY-1518's five
  missed. Open: linear vs squared (16/9), equal content, cold vs hot.
- CRY-905: nothing of ours crosses (four-link walk has zero amplitude off its links). So any weight is a reading.
- CRY-900, CRY-903: a leak of counts across sets does not survive with all 70 present (1/r^5).
- CRY-930: the others' light read as radiation fails the early universe twice.
- CRY-918: no body of another set is at rest in ours.
- Package: gravity takes M linearly (spacetime.gravity, u = M/(2 rho)); the mass of a thing on links is
  m^2 = -<v, v> (spacetime.link_reading, higher.link_kinematics): homogeneous of degree one in the counts.

## Tested, with predictions (written before computing)

Content of a set: equal in every set. A = links 0..3 of k = 8, m = 4. Candidates:

1. Mass of the projected body (the package's mass law, link_reading, on P_A(T_B)): ratio sum
   sum_B sqrt(<P_A T_B, P_A T_B> / <T_A, T_A>). Prediction: CRY-1518's numbers, irrational, near 78, not 16/3.
2. Energy along our time of the projected body: <T_B, T_A>/<T_A, T_A> = (16 - k)/12; sum 242/3. Prediction: 242/3.
3. Squared length of the projection (quadratic in the vector): 10/9, 23/18, 3/2, 16/9; sum 806/9.
4. The others' light on their own links: each unshared link lands as T/3; sum (4 - k)/3 over sets, 140/3.
5. The overlap of the whole sets (4-blades, product of principal cosines), linear: 16/3. General k links, m a set:
   a link outside lands as T_A/(m - 1); only sets sharing m - 1 links have a non-zero overlap, 1/(m - 1), and there are
   m (k - m) of them, so the sum is m (k - m)/(m - 1).
6. The same squared (Born's rule on the blade overlap as an amplitude): m (k - m)/(m - 1)^2 = 16/9.
7. The signed blade product det G_AB / |det G_AA| summed: prediction 16/3 up to an overall sign (one sign for all 16).

Prediction for the question: no vector reading (1-4) kills the sets sharing two or fewer links, so none gives 16/3; the
package's mass law is a vector reading; so the package does NOT force overlap = weight, and the target stays red.

## Results

Code: `spacetime/higher.py` (landing_share, blade_overlap_sum, signed_blade_sum, projected_mass_squared_by_shared,
projected_mass_squared_of_the_others, projected_mass_of_the_others, projected_energy_of_the_others,
projected_light_of_the_others, unshared_mass_by_shared; Gram cached once a storey); tests in
`tests/spacetime/test_higher.py` (three new fact tests, written first and seen red). Planck (spacetime.measured, BEST):
5.3225 +- 0.0525.

| candidate (E16, sets of four, equal content) | law | sum over the other 69 | errors from Planck |
|---|---|---|---|
| 1 body at rest T_B projected, mass (link_reading) | m = sqrt(-<v,v>) | 78.489 (irrational) | +1395 |
| 2 its energy along our time | <T_B,T_A>/<T_A,T_A> = (16-s)/12 | 242/3 | +1436 |
| 3 its squared mass | 10/9, 23/18, 3/2, 16/9 | 806/9 | +1606 |
| 4 their links outside ours, mass | (4-s)/3 each set | 140/3 | +788 |
| 5 whole sets, product of principal cosines | abs det G_AB / abs det G_AA | 16/3 | +0.2 |
| 6 the same squared (Born on the four-volume) | | 16/9 | -68 |
| 7 signed det, links' own order | | 0 | -101 |

All predictions 1-6 held. Prediction 7 FAILED: the signed products are +1/3 for 8 sheet neighbours and -1/3 for the
other 8 (the sign is the orientation of the set in the links' order) and cancel; for odd m they do not cancel.

The crux (cosines vs squares): the package's mass law is of degree one in the counts (m^2 = -<v,v>), and gravity takes M
linearly, so a weight read through a projection is LINEAR: an outside link lands as T/3 and weighs 1/3 of our body,
not 1/9. On the 16 sheet neighbours (three shared links) the mass law on what is new in B (its one unshared link) gives
exactly the overlap 1/3: 16 x 1/3 = 16/3. The two readings part only on the 53 sets sharing two links or fewer: their
overlap as whole sets is 0 (two or more of their links land on the same T/3, so their four-volume collapses to three),
while the mass law gives them 2/3, 1, 4/3 each (124/3 in all). So the 16/3 is the mass law PLUS one rule the package
does not have: a set whose four links land on fewer than four directions of ours has no place here and weighs nothing.

Storey and size (Gram 1 - J, forced on every E_n, checked n = 10..20): an outside link lands as T/(m - 1); only the
m (k - m) sets sharing m - 1 links overlap, each by 1/(m - 1); the others overlap ours by m (k - m)/(m - 1):

| storey | k | m = 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| E12 | 4 | 4 | 3/2 | 0 | - | - |
| E13 | 5 | 6 | 3 | 4/3 | - | - |
| E14 | 6 | 8 | 9/2 | 8/3 | 5/4 | - |
| E15 | 7 | 10 | 6 | 4 | 5/2 | 6/5 |
| E16 | 8 | 12 | 15/2 | 16/3 | 15/4 | 12/5 |
| E17 | 9 | 14 | 9 | 20/3 | 5 | 18/5 |
| E18 | 10 | 16 | 21/2 | 8 | 25/4 | 24/5 |

16/3 needs E16 and sets of four (m (k - m)/(m - 1) = 16/3 has the solutions (k, m) = (8, 4) and (21, 16) only).
Both are the package's own: four links is our set (E12), eight links is E16 = RANK + RANK. Not a choice among storeys
made here, but the question "why E16" is the lead's.

Verdict: no law in the package forces overlap = weight. The target stays an expected failure; its reason now says what
the package's own mass law gives (46.7 to 80.7) and what the 16/3 would cost.

## What it would take (not added)

One put-in reading, price one law: "another set's content weighs in ours by the four-volume it keeps here (the product
of the principal cosines), linear", or equivalently "only a set whose links land on four independent directions of ours
has a place here; what is new in it weighs by the package's mass law". Plus a second presumption already in CRY-2095:
equal content in every set. Not added to config: no Setting, the target red.

## Slips

- Signed-sum prediction (one sign) wrong; see above.
- First version recomputed spacetime.link_gram in every call (tests > 2 min); cached once a storey.

## Limits

- Cold vs hot, CRY-930's second failure, CRY-936, CRY-931, CRY-941: untouched.
- Only orthogonal projection with the Gram 1 - J tried as the reading (as CRY-1518, CRY-2095).
- Tests run: tests/spacetime/test_higher, test_targets, test_config, test_numbers, test_sides: all pass (target xfail).
