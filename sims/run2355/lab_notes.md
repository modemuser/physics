# run2355: a free filling: all 240 roots compete; the swap's binding decides; closures from the drops (the scale)

## Searched first
Runs 2348-2354 (CRY-NEW-131 to 138). Put in there: two a slot; the order of filling (one place at a time, which
builds the shells and the ends 40, 70, 112, 168); a rule selected 3 of 30; the sign 'fewer links lower'. Run 2353's
swap binding needs no sign. CRY-1935 (wound chains: exchange pairs minus links; the fixed part (3/20)k^2), CRY-1977
(capacity of frames), CRY-2016 (closures from holon representations). None fills without an order put in.

## Computed
g(a, b): the bracket's swap between two neighbouring holons holding a and b, |a, b> -> |a - v, b + v>, v = +-r,
summed over the 240 directions r, gain of each path 2 cos(pi/(L+1)); contents: any root (no shell restriction).
Fill: start from a linked deuteron (p, n with p + n a place); at each step every root not yet in has binding
E(a) = sum over filled b of g(a, b); all roots tied at the largest binding go in together (a tie class is a level).
Read: the level sizes, the running counts, and the drop in binding from one level to the next. A closure is a large
drop. Nothing measured enters; no order of places, no sign.

## Predictions (before computing)
F1. With contents unrestricted, g depends only on the pairing <a, b> (by symmetry): one number each for -2, -1, 0, 1, 2.
F2. The fill grows outward by pairing -1 (meetings) first and the levels are large orbits; the running counts do NOT
    show 2, 8, 20 (no places in the rule): 70 per cent.
F3. At least four of the eight measured numbers among the running counts: 20 per cent.

## Results (out.txt; exact; 1 s)
F1 HELD: g depends only on the pairing: -2 (a root with its opposite) 112, -1 (a meeting) 54, 0: 24, +1: 2, the same
  root 0. A root and its opposite bind most.
Free fill from a linked deuteron: +2 (the opposites of p and n, binding 57 per partner) -> 4; +56 -> 60 (28 per
  partner); +108 -> 168 (25.73); +72 -> 240 (25.71).
F2 HELD: running counts 2, 4, 60, 168, 240; no 8, no 20. F3 FAILED: only the 2.

## Reading
With every root allowed as content, the swap's binding depends on the pairing alone, so the free filling falls into
four large classes and has no shells. The shells of runs 2350-2354 are made by the places, through the order in which
they are added (contents named within the first n places): the order of places is the put-in that carries the shell
structure, and the swap alone cannot replace it. A scale across shells therefore needs what orders the places (the
tick cycles the five, run 2157; the added three come round under two ticks), or contents limited by the nucleus itself.
Ported 13 Dec: the logic now lives in physics.matter.slots.swap_gain, gain_by_pairing, free_filling (tests in tests/test_slots.py).
