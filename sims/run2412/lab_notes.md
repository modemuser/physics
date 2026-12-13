# Run 2412: does going backward in time leak into the other stages at E16? (13 Dec 2026, a quick look)

**Asked in the session:** forward in time is matter; backward, what we see as antimatter, spreads out through the
overlaps into the other stages (other worlds) of E16.
**Searched.** CRY-2095 (run 2245: E16's eight null links, Gram 1 - J; 70 stages of four links; two stages share
exactly the span of their common links, a 1+1 plane when they share two), CRY-1922, CRY-1909, CRY-899 (stages
counted), CRY-NEW-58 and CRY-NEW-94 (E16's turn stretches by lambda_16 = 1.3084; the boost plane). In the package:
`spacetime.null_links`, `link_gram`, `stages_of_our_kind`; the overlaps only in run 2245's script; nothing runs time
across stages.
**Slip of procedure:** run as a quick look before predictions were written. Exploration, not a result.

**Tested.** E16's turn c = (the tick in the standard order, node 0 = node 9) then s_10..s_16, in E16's simple-root
coordinates; its stretching eigenvector v+ (eigenvalue lambda, grows going forward) and v- (1/lambda, grows going
backward); each projected on the complement of E8 and written on the eight links, n_1 = -delta, .., n_8; our stage
= n_1..n_4 (E12's links).

**Found (digits).**
- v+ and v- are null and span a 1+1 plane (the boost plane). On the links they are mirror images falling by exactly
  1/lambda a link: v+ ~ (lambda^-7, .., lambda^-1, 1), v- ~ (1, lambda^-1, .., lambda^-7). Forward growth piles on one
  end of the chain of links, backward growth on the other.
- Which end is ours depends on the order of the reflections above the stack (not forced; the tick's own order is):
  share of the forward-growing direction on our four links: 0.254 (tick, then s10..s16), 0.667 (tick, then
  s16..s10), 0.430 (s10..s16, then tick), 0.746 (s16..s10, then tick); the tick reversed changes nothing.
- The plane of v+ and v- is not one of the planes two stages share (those are spans of two links; v+- spread over all
  eight).
**By hand.** A fixed overlap cannot tell forward from backward: projection is linear, so -v lands in another stage
exactly as much as v. Only the turn can make backward leak more than forward.
**Reading.** With the order s16..s10 then the tick (the turn coming down from the top before ticking), forward growth
sits three quarters on our stage and backward growth three quarters on the others: the hunch. With the order used
elsewhere (tick, then s10..s16) it is the reverse. The hunch would fix a choice the machine leaves open.
**Owed.** As a function with a test in the package once the restructure lands (`spacetime`), and a record.

## In the package (after the restructure)
`spacetime.stretch` (`turn`, `stretch_on_links`, `share_on_stage`), test `tests/spacetime/test_stretch.py`: the mirror
(lambda^-7 .. 1 and back) and the four shares are asserted. Record CRY-NEW-206 (a lead).
