# Run 1368: can a walk be built from the stack's two-axis hop pairs? (exploring)

## Searched first
- registry find: "two-axis hop pairs" (CRY-196, the refutation along an axis, and the lead left open), "arm shifts net" (CRY-190), "walk split coin shift" (BOD-041 Dirac's law, EIN-126, BOD-008), "edge vectors arm shifts net".
- seen: "anticommute first order symbol", "old walk dispersion" (BOD-041, BOT-396 asks what would force anticommuting).
- Read: run 1367 (run.py, lab_notes), CRY-196, CRY-190, notes/nuts/a-body-on-the-clean-crystal.md (W1 to W10), TopDown/Dynamics/Body/DiracWalk.lean (the old walk: a move along each axis by the split chi -> q chi i, the part with one sign from behind, the other from ahead; the three moves in the fixed order z, y, x; hand two moves by hand one's move undone; then a flip between the hands by an angle).

## Tested (exploring, nothing here is a result on the map yet)
1. The table of the twelve edge vectors from the 64 pairs of hops (setup copied from run 1367).
2. The old walk's form copied: per tick, hand 1 gets the product of moves, hand 2 the inverse product, then a flip by an angle a. Replace its three axis splits by the splits of the edge vectors. A move along e with split S (S an involution of the four numbers): the part with S = +1 comes from behind (factor e^{-i p.e}), the part with S = -1 from ahead. Symbol of one move: exp(-i (p.e) S) (complex amplitudes; put in, because the stack's splits are real signed permutations and carry no complex unit).
3. Exact (integers): the first-order term of the symbol, H(p) = sum over moves of (p.e) S_e, for all 46656 choices (orientation of each of six directions, and for each direction: pair type 1 only, type 2 only, or both in turn); is H(p)^2 a multiple of the identity (a light-like law, same in every direction)? Floats only for the eigenphases of the full step (marked).
4. Compared with the old walk's symbol (floats, marked).

## Predicted before (saved before the first run)
1. The splits for e = s a + t b are sigma a x b and sigma b x a (run 1367); the set is a function of e; opposite vectors give the same set; the two pairs of one e differ by which of the two units is taken from which half; I expect their frame change at the place to be the same (2).
2. Since every move is exp(-i theta S) the symbol's energy is first order in p for every choice at flip angle 0 (no gap, no square). I predict NOT light-like in the full sense: the two vectors e = a+b and a-b have splits of opposite sign (sigma flips), so their first-order terms (p.e)S combine to 2 p_b S or 2 p_a S: each plane gives one component of p times one split. Splits of different planes may commute (L_i R_j and L_j R_i commute), so I expect that for most choices H^2 is not a multiple of the identity (energy depends on direction, with flat directions), and that few or no choices anticommute with equal squares.
3. The fair mix (average of moves) is not unitary: yes.
4. If a choice gives H^2 = c|p|^2 I, I expect the speed c to differ from the old walk's by a whole-number factor (two or four from the 2 p_b form), the same law after a change of units; not tested before.
5. If none: REFUTED as tested.

## Results (run.py, results.json; exact integers unless marked floats)
1. Table (computed): the 24 pairs are the twelve edge vectors e = s a + t b, two each; the two maps are sigma a x b and sigma b x a, sigma = + when s t > 0, else -. The set is a function of e and the same for e and -e. Every map is a signed permutation of the four lines of each half block (in all 8 copies, the same signed permutation per block; the four lines are an orthogonal frame in the quaternion coordinates). The frame change at the place is 2 for all 24. The two pairs of one e differ by which halves are taken first (listed in results.json "pairs_told_apart_by_halves"): the one pair's halves differ in one sign of the pair (n, n') against the other's; nothing in the frame change or the copy tells them apart.
2. Walk (computed): copied form: hand 1 the product of moves, hand 2 its inverse, then the flip. Exact test over all 46656 choices (orientation of each of the six directions, type 1, type 2 or both): the first-order symbol H(p) = p_x C_x + p_y C_y + p_z C_z is never zero, and H^2 is a multiple of the identity in NO choice (0 of 46656). Over all subsets of the six directions (262080 choices with H non-zero), 4608 have H^2 scalar, every one of rank 1 (1248) or rank 2 (3360) in p, none isotropic. Reason (by hand, checked): e = a+b and a-b carry splits of opposite sign, so their terms combine to 2 p_b S (or 2 p_a S): one component of p per plane, and 42 of the 66 pairs among the twelve maps commute (24 anticommute).
3. Full step (floats): unitary (checked). Energy at flip angle 0 is first order in |p| except along the flat direction (x for type 1, type 2, both with all orientations +), where it is second order in p over all 720 orders of the moves (max phase 2e-4 at |p| = 0.01, 8e-4 at 0.02: a square law) and is exactly 0 when the order is one that cancels. Speeds in the chosen examples: type 1: 2 along y, 2.83 along z, 1.41 along (1,1,0): not the same in every direction. The old walk at the same order: phases exactly +-|p| in every tested direction (x), mass gap a, E^2 = a^2 + |p|^2 (floats at 0.01, 0.02).
4. Fair mix of the six moves (floats): not unitary (singular values 0.959, 0.955).

## Failed predictions
None failed outright. Prediction 2 ("few or no choices") was right for the full 46656 (none) but I did not foresee that subsets give 4608 scalar ones, all of rank at most 2. Prediction 4 was not reached (no isotropic choice).

## Slips
None.

## Limits
The first four's place only; complex amplitudes put in; one fixed orientation convention (S = +1 from behind) per direction tried both ways; order of moves affects only second order (checked on 720 orders in direction x, not for the full law); the flip angle one value 0.2 (floats); no coupling of hand 1 to the half blocks' own two-block structure beyond hands = the two half blocks as an assumption; only twelve (six pairs of opposite) vectors; walks that use the splits without the shifts, or shifts of the whole 4-block net, not tried.

## What it is and is not
Exploring. VERDICT: REFUTED for "the two-axis hop pairs are the walk's step" as tested (the old walk's form copied, all orientation and pair choices, all subsets): no choice gives a law E^2 = c|p|^2 in three directions. Not excluded: other forms of the walk (a different coin, a step that is not the product of these moves, hands not equal to the two half blocks, different places).
