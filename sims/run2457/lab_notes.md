# Run 2457: the four holons through the projection (cell: atom x projection)

Searched first: CRY-NEW-247/248 (sides, the projection from_counts(E_odd, E_even): B = E, Bu = p, m^2 = 4 E_e E_o),
tests/modem/test_views.py (the projection reads the sides as clock, ruler, depth), CRY-NEW-254/256 (the quartet,
sides 30 and 30, held at rest on the screen).
Facts used: e = -p flips every bit, so e has p's sides; nu has n's sides.
Predictions (tests/atoms/test_binding.py, before running):
1. p and e have the same sides (E_e, E_o) on every slot, n and nu the same; n's sides are p's mirrored.
2. Hydrogen as two holons is not at rest in the projection: u_H = (E_e - E_o)/(E_e + E_o) != 0, depth
   y_H = (1/2) ln(E_e/E_o); the n, nu pair has -u_H; the quartet u = 0, y = 0, m = B = 60.
3. Mass of the pair p, e: m^2 = B^2 - (Bu)^2 with B = 30; m < 30 if u != 0.

Slip: reflect.sides returns (E_even, E_odd); the first run named them the other way, so Bu came out with the
opposite sign. Read right, all three predictions hold.
Results (test_the_four_holons_through_the_projection, passes):
1. p and e have sides (6, 9), n and nu (9, 6) on every slot: the seesaws mirror each other's sides.
2. The pair p, e: B = 30, Bu = -6, u = -1/5, m^2 = 864 = (2 x 6 sqrt6)^2, exactly its two rest masses. The pair
   n, nu: u = +1/5. The four: B = 60, u = 0, m = 60, all 90 placements.
3. The four weigh more than their four rest masses (24 sqrt6 = 58.79) by 1/sqrt(1 - u^2) = 5/(2 sqrt6) = 1.0206:
   the two pairs' opposite motion is mass of the whole.
Against measurement: hydrogen weighs less than p + e (13.6 eV). In the projection hydrogen alone has no binding (the
pair weighs its two rest masses) and the four weigh more than their parts. Where the observer's binding comes from
is not in the projection: next, the lens.
