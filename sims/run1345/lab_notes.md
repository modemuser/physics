# Run 1345: the tower in use (28 Nov)



Exploring. The candidate days are a guide, not a result. The machine's step is not known and
nothing here derives it. Nothing here comes from bits and ticks: E8, the order of its nodes, the
tower's readings, the electric charge, the names and the frame are put in (CRY-027, CRY-028).

## Searched first

- `registry.py find electron sixteen roof`, `find five slots chi cell`, `find coxeter thirty plane`;
  `seen.py coxeter thirty turn`, `seen.py plug dot E8 projection`, `seen.py electron neutrino names`.
- Found: MAT-049 to MAT-057 (five χ a cell, three alike and two apart, a kind is an even choice,
  light does not see the fifth, the charges of the five, carriers as moves), MAT-064 (the tower's
  five χ against χ as a quaternion), BOT-092 (light is a pair of χ), MAT-046 (storeys counted),
  CRY-027 to CRY-029 (the put-ins; gates parked), BOT-275 (the turn of A8 inside E8, order nine).
- Not found: any tool that takes a vector in at a storey and shows it at the roof; any flat
  picture of the 240; any run of a "day" on a named dot. `seen.py` had no line with the names.
- Read: all of Physics/Storeys (Ground, Latch, Triangle, Hub, Four, Sixteen, Roof, Space),
  Mixed/Bridge/RoofIsThePlace, Mixed/Bridge/EightWires (the matrix B), Physics/E8/RootsAsPieces (the turn),
  notes/storeys/roof-is-the-place.json. Names tower/, sims/run1345/, tower.html were free.

## Tested

1. `tower/checks.py`: 77 asserts. Each reproduces in exact Python a number that a Lean file states
   (73), or that the bridge's hand-back computed (1: 135 frames, 3 aligned), or is new here (3).
   "Against Lean" means: the statement was read and its numbers reproduced. Lean was not run.
2. Plug in: (a) the root of node 1 and its negative; (b) half that root, one wire of storey 2's
   own frame, one wire of the roof's frame; (c) the five wires of storey 5 and the sixteen.
3. Seven candidate days, 30 steps each, on the electron-like dot and on the root of node 1.
4. The flat picture: numerical (numpy), for drawing only.

## Predicted before

See `predicted.md` (saved before the first run of run.py).

## Results (computed unless said)

Plug in
- (a) The root of node 1 is a root at every storey from E1 up (slab 1; ceilings 1, 0, ..., 0).
  On the roof it is ONE of the 240, and it touches ALL EIGHT wires, each at +-1/2:
  (1/2, -1/2, -1/2, -1/2, -1/2, -1/2, -1/2, 1/2). Both fours. All charges nought except colour
  (pairings 2, -1). In storey 5's own five wires it is the plain pair e0 - e1.
- (b) Half the root of node 1: square 1/2, every roof wire at +-1/4, not in the lattice the roots
  span (twice it is). One wire of storey 2's own frame, (node 1 + node 2)/2: square 1, roof wires
  (3/4, 1/4, -1/4, ...), not in the lattice. One wire of the roof's frame: square 1, one wire at 1,
  not in the lattice; in node coordinates wire 1 is (0, 1/2, -1/2, 0, ...), wire 8 is
  (2, 5/2, 7/2, 5, 4, 3, 2, 1). So no reading of "half a root" is itself a dot on E8.
- (c) The five wires of storey 5 are not five of the roof's eight. On the roof, wire 0 of the five
  (a colour slot) lies wholly on the second four, (0,0,0,0,-1/2,-1/2,-1/2,1/2); wires 1 to 4 lie
  wholly on the first four, each as four halves.
- The sixteen at the roof: every one touches both fours. Eight are two wires (wire 5 at +1 and
  one wire of the first four at +-1): exactly those with slot 0 minus. Eight are eight halves,
  all with the same second four (+,-,-,+): exactly those with slot 0 plus.
- Names (put in) and charges in thirds, as Sixteen.up_even_charge: nu^c {} 0; e^c {3,4} +3;
  u {a,3} +2 (three); d {a,4} -1 (three); u^c {a,b} -2 (three); d^c (all but one colour) +1
  (three); e {0,1,2,4} -3; nu {0,1,2,3} 0.
- The electron-like dot: node coordinates (1,1,2,3,2,1,0,0), slab 6, roof wires
  (-1/2,-1/2,1/2,1/2 | 1/2,-1/2,-1/2,1/2), charge -1, weak -1/2, blind to colour.
- Smallest way to it: ONE root added to any of ten of the sixteen (two signs flipped): to the
  neutrino minus the root of node 2 (slots 3, 4); to a d^c a root of slab 4 (a colour slot and
  slot 3); to a d or a u^c a root of slab 5. From the empty choice four signs (the difference has
  square 4, not a root). From all five plus one sign, but all-plus is not in the sixteen (it is
  in the mirror sixteen) and the difference is not a root.
- The hub-only charge form (ceiling 1 - (4/3) ceiling 3, Hub.photon_mix) gives the sixteen the
  wrong values (the electron -3). The sixteen's form q3/3 adds ceiling 4; it is T3 plus the
  reading-A hypercharge. The two agree on storey 4 and differ on 208 roots. So above storey 4
  only reading A gives the table's charges.

Days (for each: electron-like dot; root of node 1)
- E8's own turn (8 mirrors): 8 orbits of 30 on the 240. Electron: 30; visits e, nu^c (day 3),
  minus d^c (6), minus e (15), minus nu^c (18), d^c (21); the rest in slabs 7 and 8. Charge not
  kept (-1, -2/3, -1/3, 0, ...). Root of node 1: 30; visits slabs 1, 3, 5, 7, 8, d^c twice, u,
  and their negatives. The sixteen sit on the eight rings as 3, 3, 3, 1, 3, 1, 1, 1.
- The place rule: 119 pairs and 2 fixed roots. Electron: 2, to minus itself (charge -1 to +1).
  Ten of the sixteen go to their own negative (those at right angles to the rule's root), six to roots of slab 8 (five pairing +1 with the rule's root, one pairing -1); results.json (days, place, sixteen_under_it) has it right. Corrected in the read of 28 Nov. Root of node 1: 2, to a
  root of slab 8 (charge 0 to -1/3). Charge not kept.
- Shift by the top root: never returns, off the 240 at day 1 (squares 4, 10, 20, 34, ...). Every
  charge of reading A is kept on every vector (the top root pairs to nought with nodes 1 to 7,
  Roof.closing_pairs). The hub-only form is not kept.
- All nine mirrors (added by this run): never returns; off the 240 at day 1; electron back among
  the sixteen at day 2 as a d. Turning part has order 30 and one fixed direction; thirty days are
  a pure shift by (1,0,0,3,0,2,0,1), square 30, electric charge -4. Charge not kept.
- The triangle's turn: 72 fixed roots and 56 orbits of 3. Electron: does not move. Root of node 1:
  3. Charge kept on all 240 (both forms).
- Minus the triangle's turn: 36 orbits of 2, 28 of 6. Electron: 2 (to minus itself). Root of
  node 1: 6. Charge turned round on all 240.
- The mass pairing: 24 fixed, 108 pairs. Electron: 2, to e^c. Root of node 1: 2, to its negative.
  Charge turned round on all 240.
- Flat picture: 8 rings of 30; the turn moves every dot by a thirtieth (checked to 1e-9).
- Frames: 135; 3 aligned; the map's frame is one of the three.

## Failed predictions

- D4: I said the turning part of the nine mirrors has order 6 and six days are a pure shift.
  False: order 30, and thirty days are the pure shift. (My textbook memory was wrong.)
- P7: I guessed all sixteen are eight halves at the roof. False: eight are two wires.
- D1 held as far as it went, but I did not foresee that the electron's orbit comes back into the
  sixteen at day 3 (nu^c) and day 21 (d^c).
- P6 held, but the neutrino is one of ten such neighbours, not the only one.
All other predictions held (P1 to P5, D2, D3, D5 to D8).

## Slips

- To look at the built page in the preview pane I overwrote `page_template.html` with the built
  page for a few minutes, then restored it from a copy (with four small layout fixes) and rebuilt.
  The template on disk is the template again (checked: it holds the data placeholder).
- results.json keeps a "6_steps" block for the nine mirrors from the failed guess; it says "not a
  pure shift". Left in as the record of the failed prediction.

## Limits

- No rule for a day: candidates only. No space, no time: the wires are a frame at the roof.
- Names are a table put in. One generation only; nothing about three.
- The flat picture is numerical and is one choice of turn (classes A then B); another order of the
  eight mirrors gives a turned copy.
- "Keeps charge" was checked on the 240 and on the two orbits of 30 steps, not beyond.
- The asserts reproduce Lean's numbers; they are not a proof and Lean was not run here.
- Of Space.S1 only the determinant step and the three explicit frames are reproduced.

## What it is and is not

It is a small exact tool and a page to look with. It is not a derivation of anything. Every
"what comes out" above is a fact about E8 with the tower's readings put on it.
