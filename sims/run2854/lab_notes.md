# Run 2854: the atom in levels, with no gap

**Searched first.** ONE-258, ONE-259 (Dirac through the lens), ONE-433, ONE-438 (Birge 1.72), ONE-415 and
observer/light/fock.py (Fock, with the 1/r field and Schrodinger's motion borrowed and the momentum a reading),
ONE-034 (the kernel |1 - e^(iw)|^-2, a reading), CRY-2071 and CRY-2077 (the net's atom in the limit), ONE-579 (the
stack's open ladder), CRY-611 and CRY-623 (the walk's spectrum, Lean).

**Tested, and why.** The owner: build the atom, at least one bunch of numbers exactly with no gap. The alpha-free
pattern first: 1/n^2, n^2, Ritz's ratios, Bohr's light.

**Predicted before running.** The chain closes at leading order in the far view; the spin factor does not.
Held.

**Results.** In the record (ONE-588).

**Slips.** The chapter first asked for states(n, hands=2), which would have passed the 2 in; split into its own
expected failure (states(n, with_spin=True)) before any code. A first green had two thin links (the kernel as the
force, ONE-034's reading; the tick to the level equation) and the motion's formula typed, not read from the walk;
found in the own hostile read, closed and tested before the commit.

**Limits.** Leading order in the far view; why g is small is not derived; the electron's two states are not here.
