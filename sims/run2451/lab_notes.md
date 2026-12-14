# Run 2451: the break: the seesaw of the ring modes (families)

Searched first: CRY-NEW-248 (the seesaw is the quantum numbers: family-blind), particles.masses (field masses as ring
modes k of the day's tables, run 2311), CRY-NEW-247 (the seesaw).

Tested: a particle is not one chronon; a family is a mode psi_k = sum_j w^{jk} a_j over the five ring places of a name
(a_j = W^{6j} a_0). The seesaw forms Q_even, Q_odd (squared bits on even / odd ticks of a day) are kept by W^6, so a
mode's sides are a circulant in the ring.
Predictions: not family-blind: k = 0 gets the steady, two and three clocks, k = +-1, +-2 only the clock of five; the
families split by the clocks. Unknown: by how much, and whether the split has the ring masses' order.

Results (tests/modem/test_families_seesaw.py, passes):
- Not family-blind, as predicted, except the electron. Energies of the modes k = 0 | +-1 | +-2:
  d, d^c 34 | 6 phi^2 | 6/phi^2;  L, Lbar 39 | 6 phi^2 | 6/phi^2;  u, u^c 36 | 6 | 6;  Q, Qbar 71 | 6 | 6;
  e, e^c 6 | 6 | 6;  ring 0 | 15 - 3 sqrt5 | 15 + 3 sqrt5.  (6 phi^2 = 9 + 3 sqrt5 = 15.71, 6/phi^2 = 2.29.)
- Sum rule: a name's five modes add to 5 x its single chronon's energy (shared, not lost).
- Momentum only in k = 0 (L -15, Q +5); the families k != 0 are at rest: their seesaw energy is their mass.
- d and L split in three levels, ratio phi^4 = 6.85 between the two lighter ones. u and Q split in two (k = 0
  against a degenerate four). The electron does not split at all: the clearest break now.
Slip in my prediction: I expected the clock of five alone to split k != 0 from each other; for u, Q and e it does not.
Limits: a mode is a sum over the five ring places of one name; whether a particle is such a mode is the ring-mode
reading of particles.masses (run 2311), taken over, not derived here. No comparison with measured masses.
