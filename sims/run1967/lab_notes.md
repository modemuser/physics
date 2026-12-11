# Run 1967: why five χ? Sets of k roots with all mutual products +1, k = 1 to 8

Files: `run.py`, `out.txt`. Exact (integers), `src/python/physics/`, tick's own labels, standard order. 6 Dec. Asked.

## Searched first
`registry.py find mutual products +1 six seven eight chi storeys` (nearest: CRY-1624, CRY-1625 the five; CRY-1619 k χ with products -1;
CRY-1108 the storeys' clocks on the ring of five), `seen.py "mutually +1"` (nothing). Not on file: sets of other sizes; what meets none
of k χ; the storeys as a count of χ.

## Predicted
Not written to a file before the run (a slip of process). What I expected, by hand: k roots with mutual products +1 span an A_k-shaped
piece, so the roots meeting none are E_(8-k)'s; the sum has norm k(k+1), 30 only at five; at most eight. Not expected: that NO set of
any other size has a sum the tick keeps.

## Results (computed exactly; not Lean)
STRUCTURE
- Sets of k roots with all mutual products +1 exist for k = 1..8 and no further: 240, 6720, 60480, 241920, 483840, 483840, 207360,
  17280 sets. Sum of squared length k(k+1): 2, 6, 12, 20, 30, 42, 56, 72.
- Roots with product 0 with all k (first k of the five, then extended): 126, 72, 40, 20, 8, 2, 0, 0: the root counts of E7, E6, E5,
  E4, E3, E2 (one A1), then none. At four: 6 gluons, 2 W and 12 more (labelled Q, Qbar): an A4. At five: the 6 gluons and the 2 W,
  nothing else. A sixth χ (6 candidates, all of kind X) leaves 2 gluons: colour is broken. A seventh: 3 candidates; an eighth: 1.
- The tick: a set is carried into itself, and its sum is fixed, for exactly 2 of the 483,840 sets of five (the five and their
  opposites) and for NO set of any other size, 2 to 8.
- Roots by how many of the k they meet (product -1): k = 5: 114, 50, 30, 20, 20, 6; patterns of products: 5, 13, 27, 51, 93, 169, 240,
  240 classes: from seven χ on every root has its own pattern.
READING
- Each χ added takes the structure one storey down; five is the count at which what meets none is exactly colour and weak isospin,
  and the only count the tick keeps.

## Slips, limits
Predictions not saved first. The extension beyond five takes the first candidate at each step (the candidates were not shown to be
alike). Standard order only. 'E7, E6, ...' is read off the root counts and kinds; the diagrams were not checked.

## New relative to
CRY-1624, CRY-1625 (five only; uniqueness among quintuples). New: all sizes; the storeys; that no other size is kept by the tick.
