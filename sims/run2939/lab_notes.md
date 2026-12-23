# Run 2939: two turns that commute act as one, and every up quark has a mass

An equation chapter (test_two_in_one_go), new module observer.particles.two_in_one_go, built into one_formula. Masses at A = 1: electrons
and down quarks as before; up quarks 0.0016, 0.337, 6.864 (before: nought, 0.0016, 0.337).

## Searched first

The up-type table is antisymmetric in the places, masses (r, r, 0): CRY-1114, CRY-1156, CRY-1626 ("at every order", for amounts on roots),
ONE-623. With mirrors one up-type mass appears at second order: CRY-1749. The eight still turns: ONE-671 and test_still_turns (run
2935). An up quark's halves are two mirrors apart: run 2937. Half the second loop takes an up quark to its own right half: run 2936.

## Tested and why

The owner asked for the strengths of the kinds. The W bounds what the up quarks' own three mirrors can give, and the heaviest of the measured lies above
it, so no strength helps: the join lacks the heaviest mode. Why, and what of the equation's own turns has it?

## By hand

The join is M x = h x x with h = (1, 1, 1)/sqrt3, the direction the generation step leaves still; h x h = 0. By roots Q_i has +e_i, its own
right half -e_i. A step i -> a to an empty place and the weak mirror on {i, a} give e_i -> e_a -> -e_i; the two roots are perpendicular, so the two
commute. A lepton ends on -e_0 - e_4 (the two empty places): out to one, back from the other, roots at 120 degrees, an order is
needed and the bracket is the mirror on {0, 4}, its own. Two turns that commute are one turn k + k', so S and C are the equation's.

## Predicted before running

(1) Electron, down quark, W and Z unchanged: held. (2) All three up modes, halves of one mass: held. (3) No carrier is moved by both turns
of a pair: FAILED, the W is, by two weak turns; but the cross term is nought and the quarter turns squared add, so no carrier mass changes.
(4) The two empty places could differ (said the day before in talk): FAILED, E8's own mirror exchanges them. Neutrinos: no prediction.

## Results

In the record (ONE-675). test_target_every_up_quark_has_a_mass, an expected failure since run 2936, is reached.

Checks: test_two_in_one_go 10 of 10; the 54 dependent modules and guards pass but for the four red as before the run: test_numbers,
test_one_text, test_order_in_use (166 cached functions), test_config; none names the new module. Full suite not run.

## Slips

In talk the W's bound on the heaviest up quark was first given with the weight of a single turn (455 GeV); the one turn k + k' has 4.854, so
390 GeV.

## Limits

That two turns that commute act as one is put in, the fifth sentence of the list. The generation step's own turn commutes with the
electron's mirror too; it is in C and is not counted again. If it were, muon and electron would shift. Said for the eight still turns;
single mirrors of a lepton's kind commute in 12 cases, with a generation changed.

Ratios, not judged here (test_one_formula_ratios, expected failures): at one strength for all, charm to up 206.8 (measured 507 to 577), top to charm
20.4 (222 to 225; before the run this ratio came out as 206.8, nearer). The heaviest up is 1.21 times the tau. The heaviest neutrino at one A is
as before, 0.53 at least (put right in run 2940; first noted as 4.72, see that run's slips). What strength the pair has against one turn is open.
