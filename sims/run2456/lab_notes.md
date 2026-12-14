# Run 2456: the four holons as places (cell: atom x holons, atom x screen)

Searched first: CRY-NEW-225 (blocks held by E8's bond: places in one block move together when their summed roots add
to a root or to zero; hydrogen as QQQ + e held on the six ring slots and on K0, the other 24 part at level 1),
CRY-NEW-229 (lone roots move along time only, c_j = f a year), CRY-NEW-254 (the quartet p(k), e(l), n(l), nu(k) sums
to zero), test_places.py (_hydrogen_held, test_a_proton_and_an_antiproton_are_bonded_and_frozen).

The bond is pairwise: p(k) + nu(k) = p(k) - n(k) = -w and e(l) + n(l) = w are roots on every slot, and the two pairs
sum to zero. Predictions (tests/atoms/test_binding.py, written before running):
1. The four places, started half a block apart (level 1, overlapping blocks), are one body by the bond at every
   tick for two years in all 90 placements k != l; hydrogen as two places (p(k), e(l), lone roots) only where the
   slots share one index (60) or never (lone roots, not QQQ).
2. Summed bit zero: the bound quartet does not move, its places stay within one block, and no meeting happens.

Results (test_the_four_holons_hold_as_one_body_at_rest, passes; both predictions right):
1. The four places are one body at every tick for two years in all 90 placements, never more than one step apart,
   with no meeting. Hydrogen as two places (lone roots) holds where the slots share one index (60) and parts on the
   30 disjoint placements (13 or 14 steps in two years).
2. Every held body ends where it started: at rest (summed bit zero for the quartet; a ring root for the pair).
So the neutron and the neutrino hold hydrogen where the proton and the electron alone part: the 2x2 body is held on
every slot pair, by p + nu = -w and e + n = w. Still owed: the 13.6 eV (the modem's), and what the observer sees of
the n, nu pair (the atom's lens cell).
