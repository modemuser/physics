# Run 2455: hydrogen as four holons, the 2x2 body (cell: atom x holons)

Asked: hydrogen is two places, but a body is four holons in a year (the 2x2); which two are missing? The seesaw
neutron-neutrino "in some neutral position".
Searched first: CRY-NEW-212 / run 2415 (p(k), e(l) are (p, e) on even ticks and (n, nu) on odd, all 90 placements;
test_hydrogen_as_its_seesaw_pair_...), CRY-1873 (W^5 n(k) = p(k), W^5 nu(k) = e(k)), CRY-NEW-213 (a body needs four
ticks), tick.py (the year = four days, one in each frame), run 2405 (hydrogen as one root over four frames).
Package facts: e = -p, nu = -n, w = n(k) - p(k) the same on every slot.

Tested (tests/atoms/test_binding.py, written before running):
1. Quartets of slots (k, l, m, j) for p(k), e(l), n(m), nu(j), all 10^4: which sum to zero.
   Prediction: exactly m = l, j = k, i.e. p(k) + e(l) + n(l) + nu(k) = 0, so 90 with k != l (k = l is p + e = 0,
   the electron on the proton's own slot, not an atom) and 10 more with k = l; possibly others.
2. Under the tick the quartet keeps its form: on each tick it is again {p, e, n, nu} of slots (p and n swap roles
   with e and nu, the two seesaws in opposition), and its sum stays zero (W is linear).
3. Energy: E(p) = E(e) = 15; E(n) = E(nu) predicted different from 15 (the seesaw's other side); the quartet's
   energy is their sum, nonzero although the root sum is zero: a neutral body with weight.

Results (tests/atoms/test_binding.py, all pass):
1. 310 of 10^4 quartets sum to zero: the predicted 100 (k = j, l = m), 90 that are two zeros (p + e on one slot,
   n + nu on one slot), and 120 not predicted, where two pairs of proton roots share a sum, p(k) + p(m) = p(l) + p(j).
2. Right: under the tick all 210 with k != l are (p, e, n, nu) on even ticks and (n, nu, p, e) on odd, for 30 ticks:
   the two seesaws stand in opposition, one pair hydrogen while the other is neutron and neutrino.
3. Wrong: n and nu weigh E = 15, like p and e. The quartet weighs 60 with root sum zero, and its sides are 30 and 30
   in all 90 placements: a neutral body at rest.
4. The mean of the two seesaws (asked): in the holon the mean, (15 + 15 + 15 + 15)/2 = 30, equals p + e, so there the
   two cannot be told apart. On the screen they can: the mean puts hydrogen (m_n - m_p - m_e)/2 = 0.391 MeV above
   p + e, measured hydrogen is alpha^2 mu / 2 = 13.6 eV below it; a mix would need the weight x = -1.74e-5, negative,
   so no mix: hydrogen weighs its proton seesaw.
Data: the measured masses now come from registry/data/pdg_summaries.csv (PDG 2026, 450 particles, 4382 properties,
registry/data/fetch_pdg.py), read by physics.particles.measured; the Koide tests read the same table.
