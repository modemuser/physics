# Run 2803: where another link set's places land on ours

Package: `physics/observer/spacetime/higher.py` (`landing_matrix`, `landing_rank`, `share_of_its_places_on_ours`,
`every_place_of_ours_is_reached`, `space_dimensions_reached`, `landings_on_a_box`); test
`tests/observer/spacetime/test_higher.py::test_only_the_sets_sharing_three_links_land_on_every_place_of_ours`
(written first, seen red, then green). Branch `machine-use`.

## Why

16/3 needs the 53 sets sharing two links or fewer to weigh nothing; ONE-426 priced that as one put-in rule and did
not add it. Candidate said before the run: content crosses only where two sets share a wall (three links).

## Searched first

ONE-426 ("a set whose links land on fewer than four independent directions of ours has no place here"), ONE-424,
CRY-2095, ONE-535. New relative to them: the places are counted. ONE-426 had the directions; it did not have that a
set sharing three links lands one to one with exactly one place on each place of ours, nor where the others pile up.

## Predicted

Rank 4 only for three shared links; the others land on fewer directions. Not predicted: the pile-up.

## Results (exact)

A place of B is a whole-number sum of its links; landed, it is M c, M the landing matrix.

| shared links | sets | directions of ours reached | of space | one in ... of its places is ours | every place of ours reached |
|---|---|---|---|---|---|
| 3 | 16 | 4 | all of space | 3 (|det M| = 1/3, the overlap) | yes, each exactly once |
| 2 | 36 | 3 | a plane | many to one | no |
| 1 | 16 | 2 | a line | many to one | no |
| 0 | 1 | 1 | a point | many to one | no |

Counted on a box (coefficients -3..3, 2401 places): three shared: 1029 land on places of ours, on 1029 different
places, at most one on each. Two shared: 833 on 245 places, up to 7 on one. One: 805 on 49, up to 37. None: 801 on 9,
up to 231.

So the overlap 1/3 is a count: one in three of a neighbour's places is a place of ours, and each of ours gets one.
And the 53 are not weightless: all of their places land on 36 planes, 16 lines and one point through the common
origin, piled up without bound as the box grows. A content that is everywhere in ours comes from the 16 alone.

## Slip

I first said the mean over our places would cut the 53. It does not: over a box the 53 land as many places as the 16
(a third each); they are concentrated, not absent. What is derived is 'everywhere', not 'weightless'.

## Limits and what is still a reading

- That Planck's ratio counts only content that is everywhere (the smooth mean), so that 16 x 1/3 is the number to
  compare: a reading, not in the package. The target stays an expected failure.
- The planes, lines and point pass through the origin all sets share. What a pile-up there is, and whether it is
  seen, is open.
- Equal content in every set: assumed (20 Dec).

## Added: are the 53 the rest of the budget? (a guide, not a result)

Planck's Omega_Lambda / Omega_m = 2.214 (data.planck, Table 2). With the smooth matter 1 + 16/3 = 19/3 in units of
ours, the rest would have to weigh 14.0 +- 0.3. Thirteen natural weights of the 53 sets (what is new by the mass law
124/3, body mass, body mass squared, energy 190/3, one each 53, directions reached, shared and unshared links, a
third each 53/3, speed squared, ...) give 2.8 to 72; none gives 14. Tried once, not chased.

## A weakness to keep in view

The counting takes each link set as ONE stage through the origin all sets share. If instead every place of the
eight-link lattice carries a parallel stage of every kind, the landings of the 53 fill our places like the 16 do,
nothing tells the kinds apart, and the mass law gives 140/3. So 16/3 rests on: one stage per set, one common origin.
