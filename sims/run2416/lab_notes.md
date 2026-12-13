# Run 2416: the universe on E12's tick

**Searched first.** CRY-1057 (Lean: E12's four ticks T_j = s_(beta_j) s8 s7 s6 s1 s5 s3 s2 s4, T_j alpha = W alpha +
<W alpha, theta> n_j on all 240 roots), CRY-1656, CRY-1657 (E12 = E8 plus the links; node 9's reflection moves a root
along a link by its bit), CRY-1812 (the plate's hop, run 2139), CRY-1829 (a root's bits: steady part f/30, period-2
part from sigma = <alpha, u2>, carriers of period 3 and 5), CRY-1814 (parallax by sigma), CRY-973 (fuse), CRY-NEW-212
(run 2415, hydrogen on the plate), runs 2413, 2414 (the four-frame screen).

**Why.** Two engines read the same chronons differently: the plate (one bit a tick onto one link, E12's tick) and the
world of runs 2411 to 2414 (a walk inside E8 every tick, read on the screen through four turned frames at once). On
hydrogen they differ (60 one-index pairs: 12 meet on the plate, 6 in the four-frame window). The four-frame window
was a shortcut of run 1941 (four frames in parallel instead of 120 chained ticks), not a tick of E12. Unified on E12's
tick, the one proven in Lean.

**What was built.**
- `machine/world.py`: the world on E12's tick. A chronon is a root (what it is) at a place on the four links (where it
  is). The tick: alpha -> W alpha, c -> c + g n_j, g = <W alpha, theta>, j = t mod 4 (put in: `link_order`). The way
  back is a meeting, an event of the tick: two chronons alone at one place; 'annihilate' or 'fuse' (put in:
  `world_meeting`). Every step and every meeting can be undone (`unstep`). Each tick writes each chronon's (bit, link)
  into its log; `bits` hands the log on.
- `machine/walk_in_e8.py`: the old world, kept by name (`WalkInE8`); its tests stand.
- `modem/modem.py`: one bit a tick in; places rebuilt from the starting place and the steps; names from eight bits.
- `observer.py`: `look` reads each tick's step and each four ticks over the four links (`seen_over_four`).
- `universe.py`: `run` goes forward or back.
- Tests: `tests/test_universe.py` (12, rewritten as experiments on E12's tick); `tests/modem/test_four_frame_window.py`
  (8, the window's mathematics, kept).

**Predictions (written after the first hydrogen count, before the tests).**
1. The world's places equal the plate's chronon by chronon.
2. Eight ticks of single bits fix a root.
3. Running back restores everything, through meetings.
4. Hydrogen meets as on the plate: 12 of 60 at tick 1.

**Results.**
1. Confirmed: over a year, all 240 roots, the world's places are the plate's.
2. Confirmed: the rank of one bit a tick is 1, 2, ..., 8 over the first eight ticks; a day of bits tells all 240
   roots apart. The modem names an electron '?' after seven ticks and 'L' after eight.
3. Confirmed: a gas of 400 chronons with 'fuse', a year forward and back, with fusions and annihilations: every root,
   place and meeting comes back.
4. Confirmed once meetings are events of the tick: 12 of 60 fuse at tick 1 into one ring root, 48 never meet in a
   year (the plate's wrap-around is gone). With a meeting also on sending, all 60 fused at tick 0 at once: a slip of
   the first version, withdrawn: two bodies sent to one place do not meet before a tick passes.
5. New: on one tick every step is g n_j, along one null link, so a body's step at one tick reads only as light or
   nothing. Over four ticks, one on each link: the 240 roots over the fifteen fours of sixty ticks give body 30, light
   900, space 2370, nothing 300. A body needs four ticks.
6. New: over sixty ticks (the period of tick and link order together) a chronon's place is c_j = (f - 15 sigma
   (-1)^j)/2. sigma = 0 exactly for the weak singlets u, d, e and their opposites, the gluons and the ring: the
   singlets come back at rest in space, moved along time only by f/2 = -3Y on every link; the gluons and ring stand
   still. sigma != 0 (L, Q, W, X and opposites) drift space-like. The time step is a hypercharge reading (f = -6Y),
   like the day's step withdrawn as a clock in run 2414: not a mass.
7. New: an electron and a positron sent to one place annihilate at tick 1 in 4 of 10 slots (first bit 0); in the
   other 6 they part at once and never meet in a year.

**Slips.** Tests that put all 240 roots at one place met and annihilated among themselves; the roots are now sent
a thousand steps apart where they are read alone. The drift term's sign was first written + (the bit of tick t is
f/30 - (sigma/2)(-1)^t with this tick's convention).

**Limits.** Which link a tick takes (t mod 4) and the meeting are put in. The screen's C4 (the shift of the links)
and the four-frame window's results (time from the four the turn fixes, the day's beat) are not yet asked of the
E12 tick. Nothing yet holds hydrogen beyond the 12 placements, and a fused pair has no inside. The observer writes
nothing yet (the mark, next).
