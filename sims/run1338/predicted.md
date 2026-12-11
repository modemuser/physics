# Run 1338 predictions (saved before the first run, 28 Nov)

Tested: replace the put-in tag of run 1334 by a ring of three NOTs beside the wires (BOT-164, BOT-354, TopDown/Floor/RotorSixth,
Mixed/Quantum/FixedOrderHand). Each bundle member carries a 3-bit latch copy of the ring's state, loaded (a mux of NOT/AND/OR) when it
arrives as the B side of an event; the ring steps once per round. Everything is ones and noughts. Searched first: registry find
(rotor ring three; ring NOT six states; tag wire round bag), seen.py (rotor ring; six states NOT ring): BOT-164, BOT-190, BOT-354,
run 1334, run 1299 are what is there; nothing builds the tag from gates.

Predictions:
1. Gate level: the tag built from NOT/AND/OR on bits reproduces the abstract rule exactly (a check, not a discovery).
2. Part 1, tag = full ring state (6 values): for K <= 5 rounds it is run 1334's roundB (all rounds distinct; the wrap needs K = 6),
   so it keeps MORE than the square (17 at K=3, 193 at K=4; 1 below the top), NOT only the square.
3. Tag = which gate is the odd one out (ring state up to a flip, 3 values; also = 'three of the six', even or odd class identified
   with its flip): identical to run 1334's rotor up to renaming: the square is the only kept share from K=3 (W0=1).
4. Tag = ring state kept only when it is one of the three even states (others collapsed to one value), or only the three odd ones:
   a 4-valued tag; I predict more than the square (it sees round 1..3 only half the time): not unique.
5. Wrap: with 'never arrived' given a value of its own (not a ring state), the 3-valued tag keeps more than the square at K=3
   (like roundB: 17). So uniqueness rests on the collision, not an accident of names but not forced either.
   With 'never' = the ring's state at round j for j = 0,1,2: the square unique whichever j (by symmetry of the three).
6. Part 2: tagged counts of the six orders on eight links: six classes with the full ring state, two (the cyclic orders) after
   turning the axes, also with tag names free; same for the odd-one-out tag.
7. Direction: with names free the class is the same for either ring direction (a renaming of the tag). With names exact, the reversed
   ring gives the mirror: D_rev(o) matches D_fwd of a reversed order up to an axis turn, i.e. the class swaps. If the ring gates are
   not tied to the axes this is the only way the direction shows (BOT-354: reversing wires is renaming two gates).
