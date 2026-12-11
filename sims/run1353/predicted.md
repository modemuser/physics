# Run 1353, predicted before the first run (28 Nov: "slightly different to the one before")

Tested: for each kind of step (a node's mirror, the place rule, E8's turn of 30, a shift by a root in
the stack), how much of a frame's content changes, for a dot, for amounts on the eight wires and for
amounts on the 240. And one exact statement on the stack: the place rule done at one frame count and
then at the next.

Predicted (by hand, before running):
1. A mirror in a root moves 114 of the 240 dots (57 swaps) and leaves 126; on a vector of eight it
   changes one direction only.
2. E8's turn (HubArms.eightTurn's word) leaves no dot where it was: 8 rings of 30.
3. A shift by a root b in the stack (Nine.shiftBy) leaves 126 dots in their frame, sends 56 one frame
   on, 56 one back, one two on, one two back (as Nine proves for theta), for every root b.
4. The mirror in b at frame count 0, then the mirror in b at count 1 (the root b + delta of E9), is
   the shift by b: every dot keeps its root and moves frames by its pairing with b. For the place
   rule (minus the mirror, the minus turning the E8 part round and keeping the count): the rule at
   count 0 then at count 1 gives back every root and moves its frame count by minus its pairing with
   the rule's root, that is by minus half its total amount on the eight true wires. Both orders the
   same. Checked on all 240 roots at counts -3..3.

## Added before part c (28 Nov, after parts a and b; a new question, not a second chase)
Part c tests the grain as "frame 0 moved by shifts". Predicted by hand:
5. The shift by the top root theta leaves in their frame exactly the 126 roots of storey 7 and moves
   exactly the 114 roots of the roof's slab (Nine.frame_move and E8Storeys.grade_zero say so already).
6. Frame 0 moved by the shift by a root b is the set of roots a + (a, b) delta. It shares exactly 126
   of its 240 roots with frame 0, for each of the 240 b. For x a doubled wire (square 4, 2160 of
   them) frame 0 moved by x shares fewer: my guess 84 (the roots pairing to nought with a wire:
   the two-wire roots not on that wire, 2 * 2 * 21 = 84).
7. Nine's frame 1 (all roots at count 1) is not frame 0 moved by any shift.
8. Each ring of E8's turn holds a root together with its opposite, and its 30 roots add to nought.
   So a pattern that the turn keeps is 8 numbers, one a ring, and its first moment is nought.
