# Run 2857: the W's seesaw laid on the walk

**Searched first.** ONE-589, ONE-590 (this branch), ONE-580, ONE-145 (the seesaws' isospin), CRY-636 and CRY-2093
(the doubling), observer.quantum.spin (the walk's spin generators).

**Tested, and why.** The owner: lay the seesaw on. Whether a fixed T_3 on the walk (a seesaw is one fixed axis) puts
the two massive doublets of ONE-589 at +1/2 and -1/2, so that one is the electron and the other the neutrino.

**Predicted before running.** No: the doublets split by a k^4 term that turned with the direction of motion in run
2856, so their split axis turns with the momentum. Held: no fixed index operator separates them.

**Results.** In the record (ONE-591).

**Failed prediction, and a test replaced.** The chapter first asserted that each massive doublet commutes with the
spin at rest and is spin times one index state (rank one). It is not: the commutator stays 0.196 as k falls; each
doublet is a helicity pair whose two helicities sit in different index states. That test was replaced, before any
commit, by the helicity-pair test and the far-view count of fixed index operators. It also corrects the evidence of
ONE-589: J^2 = 3/4 holds on all eight states, so it did not show a doublet.

**Slips.** The seesaw's T_3 first used a plain dot product on roots in simple-root coordinates; fixed with E8's form
(modem.stack.both_hands.product). Below k = 0.003 the k^4 split falls under the eigenvalue tolerance and the doublet
projectors come out empty; the far view is read from k = 0.03 and 0.01 by the residuals' fall as k.

**Limits.** Seven directions; the far view by extrapolation of residuals linear in k, not at k = 0.
