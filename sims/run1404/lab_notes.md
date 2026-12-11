# run 1404: what moves: the machine's step drawn on the stack and the web (28 Nov)

An atlas run (rules: the wave's brief, "the atlas of the stack and the web"). Exact Python with `tower/`
(whole numbers; sympy for one polynomial and for the stretching direction). One round. No Lean.
From the clean crystal only.

## Searched first
`scripts/registry.py find web tenth mirror`, `find hyperbolic level stretch`; `scripts/seen.py web tenth step`,
`seen.py Coxeter Lehmer Salem`. Found on the new map: CRY-035 (E10: one negative direction; ten mirrors),
CRY-241 (a place is a root one level up; the tenth mirror exchanges level and frame; frame one goes onto the
240 places of the roots), CRY-233, CRY-235, CRY-243 (composites as web vectors), CRY-260 (two alike things
under the half-steps, on the stack), CRY-252, CRY-257, CRY-258, CRY-259 (the step on the stack). Nothing
found on the step acting on the web's levels, and nothing with the tenth mirror in the step. `ls sims/run1404`:
free. `notes/atlas-stack-web/` was empty.

## Put in
- That the step is these mirrors (a picture, CRY-020); the uncut two half-steps as in `HalfSteps.lean`:
  F = mirrors of the closing node and nodes 7, 5, 2, 3; G = mirrors of nodes 8, 6, 4 (the hub), 1.
  F first. A double half-step is F then G.
- For all ten: the tenth node hangs on the closing node, which is in F; so the tenth joins G (forced by the
  two-colouring once the tenth is in the step at all; that it is in the step is put in).
- Coordinates (as `Ten.lean`, `tower/stack.py`): a web vector has an E8 part x (eight whole numbers on
  nodes 1 to 8), a level (its count on the tenth node) and a frame (count on the closing node less count on
  the tenth). Form: x squared less twice level times frame. A place is a root at level one (CRY-241).
- The day's vector T = (1,0,0,3,0,2,0,1), half the marks on the four (`HalfSteps.Tday`), square 30.
- Signs: as the files have them. Which way is forward is the files' sign.

## Tested, and why
What the step does off the stack: on the places (level one), on level two, and with the tenth mirror in.

## Predictions (written before the first run)
P1. Each of the nine mirrors keeps the level (by hand: the nine roots have level nought).
P2. On level l a double half-step is x -> W x + l t, with W the stack's own E8 part of the step and
    t = -(G's E8 part of the top root); thirty of them shift every x by l times T (or minus T), and the
    frame by (x.T) + 15 l, sign to be seen. So the places drift all together, one T a day.
P3. No place is fixed by a day or by a double half-step. Each single half-step fixes endlessly many places
    (F: a sheet of 3 directions; G: of 4).
P4. There is one straight line (an axis, along T) that the double half-step carries into itself; the
    distance from it is kept; no place lies on it; the nought place is among the nearest. (A guess.)
P5. The tenth mirror exchanges level and frame, E8 part kept. Frame nought stays; frame one goes onto the
    240 places of the roots; the 2160 places of square four stay.
P6. With all ten: the double half-step's polynomial is Lehmer's (textbook), stretch 1.17628 a double
    half-step, about 130 times in thirty; nothing but the nought vector ever comes back; the stretched
    direction has length nought and all its counts on the ten nodes have one sign.
P7. A thing of frame nought under all ten goes to positive levels and stays there. (A guess, weak.)
P8. Pairings are kept by all; for a thing of the frame and a place the E8 part and the frame part change
    against each other and add to the same number at every half-step.

## Results (one run, about four seconds; `results.json`; the atlas's tables in `notes/atlas-stack-web/what-moves.json`)
What is computed (exact unless said): everything below. Nothing is proven here; nothing is adopted.
- P1 held. Each of the nine keeps the level; all ten keep the form.
- P2 held, sign plus: on level l the double half-step is x -> W x + l t with t = (-2,-3,-4,-6,-5,-4,-3,-1)
  = -(G's E8 part of the top root), a root; frame -> frame + (count of x on node 8) + l. Thirty: x -> x + l T,
  frame -> frame + x.T + 15 l. W has order 30 and keeps T; t.T = 1.
- Centre line: the point p kept by G pairs to nought with nodes 8, 6, 4, 1 and to minus mark/60 with nodes
  2, 3, 5, 7 and the closing node. x.T -> -x.T under G, -x.T - level under F. W about the line: parts of
  1 + 2 + 4 directions (orders 2, 3, 5); r2, r3, r5 squared kept by F and by G. Nought place: 1/8, 2/9, 2/5.
- P3 FAILED in part: no place is fixed by a day or a double (held); G keeps a four-sheet (33 of the 2401:
  held); F keeps NO place (predicted a three-sheet): parity, 2c1 + 6c4 + 4c6 + 2c8 = -1 has no whole answer.
- P4 held: no whole vector on the line; the nought place at 269/360, tied nearest among the 2401 with 12
  places of roots and 8 of square four.
- P5 held: the tenth mirror swaps level and frame, x kept; frame nought stays; frame one <-> the 240 places
  of the roots; the 2160 places of square four stay.
- P6 held: polynomial x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1 (irreducible by sympy), stretch
  1.17628081825991750654407, 130.4 in thirty doubles; other roots on the circle at 0.17449, 0.29722,
  0.38128, 0.44615 of a turn; stretched direction = the mu-weights (mu = 2.0065936183) with G's nodes times
  the root of the stretch, length nought to 1e-39, all counts positive. In coordinates frame/level =
  1/stretch. It lies 5.6728 up the nine's centre line and 0.0090 (squared) off it.
- P7 FAILED: of the 240 things of frame nought 120 end on positive levels and 120 on negative (levels -92
  to 92 after sixty half-steps); by the signs of the stretched and shrunk parts: 48 up-up, 72 up-down,
  72 down-up, 48 down-down. Places (2401): 2293, 59, 49, 0.
- P8 held (400 pairs; three tables over a day; one table with the tenth on).
- Also: the 240 things by (frames a day, r2, r3, r5 squared): fifteen kinds; the 28 at rest are 20 + 6 + 2.

## Slips
- First table of the tenth mirror had a row "level two, frame -1" with count nought; removed.
- The brief asked which places the frame at nought is exchanged with: it is fixed; frame one is exchanged.

## Limits
- One round, not read hostile. Only the uncut run, F first; G first and the cut orders not run on the web.
- The tenth in every G is one way to have it in the step; no other tried.
- Counts of places above square four and of level-two roots are from the formula in `tower/stack.py`
  (run 1346), not recounted.
- "Nearest to the centre line" is among the 2401 places of square at most four only.
- The stretch and its direction are forty-digit numbers plus one exact polynomial; the direction is not
  written in exact form. "Never comes back" is textbook from the polynomial, with 600 doubles checked.
- a, b and the turning part are floating numbers. The five-fold part's finer split was not computed.
