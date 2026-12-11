# Run 1965: shapes of χ beyond the ring of five



## Searched first
`registry.py find` (ring cross connection chord shape), `seen.py` (hyperbolic diagram ring chord): nothing on shapes sorted by the
form. Related: CRY-1619 (k χ that all meet: Gram 3I - J, none of four in E8, four at E12), CRY-1624 (the five, mutual products +1),
BOT-067, 076 to 078 (five χ a cell), CRY-1616 (the tick is a ring of nine and one flip).

## Tested
A shape is a connected graph on k roots: joined roots have product -1 (they meet), unjoined 0; its form is G = 2I - A. All connected
shapes for k = 2..6 (1, 2, 6, 21, 112), and rings, rings with a cross connection (near and far), wheels and 'all meet' for k up to
10, sorted by the signs of G (exact, by Descartes' rule on the characteristic polynomial). Counts of rings in E8. Existence of shapes
with a negative direction among the roots (α, a, b) of E10 = E8 + U with |a|, |b| <= 2 (6482 roots).

## Predicted (before the run came back)
P1 plain rings of 3 to 9 exist in E8 and each sums to zero. P2 a ring with a cross connection has a negative direction at every
size, so none exists in E8. P3 those shapes exist among the roots of E10.

## Results (out.txt): all three held
- k <= 6: positive shapes 1, 1, 2, 2, 3 (the chains and forks: the diagrams A, D, E themselves); with one direction of no length and
  none negative 0, 1, 1, 2, 2: the ring of three, of four, of five, of six, and a centre with four arms (k = 5) and a chain with a fork
  at each end (k = 6); every other shape has EXACTLY ONE negative direction (0, 0, 3, 17, 107); none has two or more.
- Rings of 3..10: (k - 1, 1, 0). A ring with a cross connection, near or far, a wheel, and 'all meet' for k >= 4: (k - 1, 0, 1).
- In E8: rings of 3..9: 2240, 45360, 580608, 4838400, 24883200, 65318400, 38707200 sets; the ordered count of rings of nine is
  696,729,600, the order of E8's Weyl group. Every ring through a fixed root sums to zero (k = 3..6 checked). Shapes with a negative
  direction: none (ring of 4 or 5 with a cross connection, four that all meet, wheel of 5: 0).
- In E10 (the window): ring of 4, 5, 6, 7 with a cross connection, wheels of 5 and 6, all meet of 4, 5, 6: all found.

## Slips
None found. The window in E10 is a search, so 'found' is exact and 'not found' would not have been a proof (there was none).

## Limits
Joined = -1 and unjoined = 0 only; shapes with products +1 (as the five places have) are these with some roots replaced by their
opposites only when the signs can be switched consistently. k = 7 and above only for the named families. E11, E12 not searched
(E10's roots are among theirs). Not in Lean.
