# run1408: a read-off: what is kept and what persists (atlas of the stack and the web)

28 Nov. An atlas read-off, not a hunt and not a proof. Exact whole numbers and fractions, seconds.
From the clean crystal only: `tower/e8.py`, `tower/stack.py`, `tower/charges.py`, the three atlas sheets
(`notes/atlas-stack-web/the-stack.md`, `the-web.md`, `what-moves.md`), CRY-263, CRY-264, CRY-265, CRY-246.

## Searched first
`registry.py find` twice ("kept adds meeting Noether"; "inertia rest persists keeps row"; also "frequency
frames day energy kept", "level momentum Galileo tilt") and `seen.py` twice ("kept amounts Noether";
"inertia level frames a day"). On the new map: CRY-263 (a thing keeps its row unless it meets something;
the frame number kept in every meeting), CRY-265 (Galileo's form with the level in the place of mass;
kept under the nine: level, form, three radii, frames a day), CRY-246 (frames a day = minus three times
the charge plus a colour rung plus a copy's rung, out from the hub), CRY-053, CRY-049, CRY-241. The hits
on the old map (a Noether record there, among others) are not read and not used: clean crystal only.
The name `sims/run1408` and `notes/atlas-stack-web/kept-and-persisting.*` were free (`ls`).

## What is tested, and why
The brief asks what the atlas already shows on six pieces. Most is read off the three sheets. The run
only checks the few exact facts the read-off leans on that the sheets do not state outright.

## Predictions, written before the first run
- P1. The eight E8 numbers split into the forces' four (colour's two, weak, hypercharge) and the room's
  four (pairings with nodes 6, 7, 8 and the closing node), the two fours at right angles.
- P2. For one thing, a label is kept by exactly those of the nine mirrors whose root is at right angles to
  the label's direction. The closing node's mirror keeps all four of the forces' labels. The charge is
  kept by nodes 1, 3, 6, 7, 8 and the closing node, changed by nodes 2, 4, 5.
- P3. The count of heavy particles and the count of light ones, each alone, are NOT a direction among the
  eight (no whole or fractional combination reads them on the copies); their difference is one.
- P4. The web's shift by u is (x, level, frame) to (x + level u, level, frame + x.u + level u.u/2), up to
  one sign; two shifts commute and add; the tenth mirror turns it into the same with level and frame
  exchanged.
- P5. For every one of the 240 names, thirty times its frames a turn (drift of its ring over the ring's
  length, the-stack 2.4) is its pairing with the day's vector: frequency is a pairing with one fixed vector.
- P6. The half-steps' day vector T (F first) is minus three times the put-in charge's direction plus a
  colour part plus a room part, nothing left over (nodes 2 and 5 are on the same side of the hub in the
  two halves). For the tower's numbering the same holds only with the other charge-shaped direction.
- P7. A thing of level L that meets a stack thing has its tilt (E8 part over level) changed by that
  thing's root over L. Number of the 240 roots that can meet a given thing at some frame: all 240 at
  level one; a guess of about half (112 to 128) at level two.
- P8. A day adds the same T to every tilt, at every level; the difference of two tilts is kept.

## Results (one round; `results.json`)
- P1 held. The eight labels are independent; the forces' four and the room's four are at right angles.
- P2 held. A label is kept by a mirror exactly when the mirror's root is at right angles to its
  direction (checked against the mirrors on 93 sample things of levels -1 to 2). The charge: changed by
  nodes 2, 4, 5 only. The frame: changed by the closing mirror only (plus x paired with the top root,
  plus the level) and by the tenth. The level: by the tenth only. The tenth swaps level and frame, keeps x.
- All ten coordinates add in all 13,440 ordered meetings of a frame pair on the stack and in 3546
  meetings among sample web things. A mirror in a thing g changes v by (pairing) times g.
- P3 held. On one copy, three copies and four: neither the heavy count nor the light count alone is a
  linear form on the eight; their difference is, and uniquely (the four copies have rank 8): count on
  node 6 less two thirds of the count on the hub; square 4/3; changed by the mirrors of nodes 4 and 6.
  A count of members is a form on three copies (the count on node 6), not on four.
- P4 held. Shift by u: (x + L u, L, n + x.u + L u.u/2), sign plus with the mirror at frame 0 first.
  Shifts commute and add; keep the level and the frame step; the swapped shift is the same with level and
  frame exchanged. Level = minus pairing with the frame step; frame = minus pairing with the level step.
  One frame on for all keeps stack pairings and not web pairings.
- P5 held, in three orders (tower numbering, out from the hub, the half-steps F first): 30 times frames a
  turn = frames a day = pairing with the day's vector, all 240; the ring table is the same in all three;
  frames a day adds in every meeting and is opposite on the opposite.
- P6 held. Half-steps F first: frames a day = -3 charge + colour rung + room rung, nothing left. Out
  from the hub: +3 (this run's sign of forward). Tower numbering: 3 times the other charge-shaped
  direction, nothing left; with the put-in charge 45/4 is left. Squares 12, 8, 10.
- P7 held. Tilt changes by root over level in every meeting with a stack thing. Roots that can meet:
  240 (level 1), 112 (level 2), 57 and 84 (level 3), 56 (level 5).
- P8 held. A day is the shift by T; it adds T to every tilt; x along T grows by 30 L a day.

## Slips
- I assumed `charges.bl3` reads heavy less light on the copies. It does not (1, -1, 2 on quarks and
  conjugates). Part 6 was added to the run to solve for the direction that does; that was the only rerun.
- The first table print cut long lines; nothing changed.

## Limits
- One round, no second read. The web's meetings and the mirror table are checked on samples, not a box.
- The labels' names and which members are heavy or light are put in (`tower/charges.py`).
- The day's push on the labels at level L is for the half-steps' T only; the order hangs loose.
- Nothing here is a result for the map; no record, no Lean, no issue run: the brief names three outputs.
