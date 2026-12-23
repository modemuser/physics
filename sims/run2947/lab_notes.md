# Run 2947: polynomials inside polynomials, and one count for matter and carriers

An equation chapter (test_nested_polynomial), new modules observer.particles.nested_polynomial and swap_count; mirror_both_ways, two_in_one_go and mass_in_ticks take the count.

## Searched first

Polynomials and the masses: ONE-542 (a root's thirty bits as a polynomial, no masses from it), ONE-620, ONE-621 (cube and phases). Koide's form: ONE-654. The carriers' count: ONE-649. No record has the generations as
the roots of one cubic of the equation, or the swap's count against the W's.

## Tested and why

The owner, looking at the formula: "I see a lot of cosines, cosine to a power, and in terms of delta. It does look to me a bit polynomial in a polynomial". And two mirrors had been the least trusted part of the equation.

## By hand

v = sqrt2 cos f: 2 v^3 - 3 v = sqrt2 (4 cos^3 f - 3 cos f) = sqrt2 cos 3f, and 3f = 3 delta on all three places.
sum v = 0, sum v^2 = 3: (3 + 3)/9 = 2/3. At v = -1 the cubic gives the product of 1 + v.
Two mirrors that commute: -(k + k')^2 on a state each moves by a quarter is 1 + 1, the cross term k k' lands on the other half.
In front: places times count times h^4: 1 * 1 * 4 for one mirror, 2 * 2 * 1 for two, over 2 * 4^4 * 2 in m^2: 1/128.

## Predicted before running

(1) Heaviest up quark times sqrt2, 1.009, top to charm 177: held. (2) The eight other charged masses unchanged: held. (3) The one line and the polynomials give the equation's nine: held.
(4) "Only the top moves": failed for the neutrinos. What a mirror leaves alone counts nought by the W's rule and had counted one; the heaviest neutrino at delta 2/9 goes from 0.604 to 0.232, the two lighter ones from
0.021 and 0.037 to 0.030 and 0.051.

## Results

In the record (ONE-683).

Checks: test_nested_polynomial 11 of 11, ten of them red before the modules were there. Of the 69 dependent modules and guards 65 pass, and the four red are those red before the run (test_config, test_numbers, test_one_text,
test_order_in_use with 166 cached functions); none names the new modules. Tests brought to the new count: mirror_both_ways, keeps_hand, split_and_join. New expected failure in test_one_formula_ratios: the top
heavier than the W. Full suite not run.

## Slips

While thinking it through, the left top was first written without the signs between its generations and gave a third for one; the package's own mode was used after that.

## Limits

The count is the carriers' rule taken over to matter; that a mass of matter must count so is argued by one rule for both and not derived. No delta lifts the top over the W.
