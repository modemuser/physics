# Run 2272: many holons on the screen; the electron's mass loops across them

Explore mode, one round. The question (12 Dec): if it must be many E8s, the way the holons are connected is now known exactly
(the screen with the 5 rings and the 10 rings), so model it straight away.

## Searched first
`registry.py find` "screen holons connected rings", "ring of ten", "plate pixel neighbour", "how E8 pixels connect":
CRY-1872/1873 (the tick keeps one five-cycle of places; nucleon roots on two rings of ten, slots on two rings of
five), CRY-1893/1894 (nesting), CRY-1572 (node 9's reflection is the hop to the next pixel), CRY-1835 (chronons on
E8's lattice as the raster). the earlier runs 2247 (cut and project onto V_(5,1), window put in, R_perp = 1) and 2255
(the five chi project to a regular pentagon of radius sqrt(2/5) on V_(5,1)). Run 2271 (one E8: the electron's left
reaches its right in 1 meeting across places, 2 within one). New: the holons' rings read as the five chi and their
opposites, and the mass loops placed on many holons.

## The model (put in for this run)
- A holon is a point x of E8's lattice; its 240 chi are the edges to its 240 neighbours x + r. One E8 per holon.
- The screen shows the holons whose perpendicular part lies in the window (`screen.cut_and_project`, full E8,
  R_perp = 1.0 from config, put in; the canonical Voronoi window is not tried).
- A holon's ring: of its ten neighbours x + h_k and x - h_k (the day's five chi and their opposites), the ones on
  the screen. The five chi project to a pentagon, their opposites to the pentagon turned by 36 degrees: all ten
  make a ring of ten.
- The electron's mass loop at holon x (tick's frame, run 2271): x -> x + e_L -> (x + e_L + c_1) -> x - e^c -> x.
  It counts on the screen when every holon it passes is on the screen.

## Predictions (before running)
1. Ring sizes concentrate on 5 and 10; holons with a full ring of ten are a minority (about 20%).
2. About a third of a visible holon's 240 neighbours are visible.
3. Loop acceptance is order one (0.2 to 0.7) for both loop kinds: one layer of the screen makes no hierarchy.
4. The loops are carried mostly by holons with a full ring of ten.

## Slip, then the model as run
First pass (6D ball window, R_perp = 1 put in): 77% of shown holons showed none of their ten ring neighbours. The
window was wrong for the question: the V_4 part of a holon is where it sits in space-time (Pi_5), so the screen at a
place is the A4 cut, hidden part in V_(5,2) only. Redone with that and with the window the lattice forces.

## Results (exact geometry; areas by polygon cutting, rings by 200,000 points uniform in the window)
- The window A4's Voronoi cell casts on V_(5,2) is a regular decagon, circumradius 1.0233, area 3.0777 (no dial;
  the disk of radius 1 used in runs 2247-2255 was close to it).
- Rings (ends of the five chi shown, of their opposites shown), share of shown holons: (2,2) 0.237, (3,3) 0.180,
  (2,3) 0.147, (3,2) 0.144, (5,5) 0.145, (3,4)/(4,3) 0.056 each, (4,4) 0.034. Every shown holon shows at least
  two of each pentagon; one in seven shows the full ring of ten.
- Electron mass loops, share of shown holons at which every holon of the loop is shown:
  tick's frame: L = 1 (30 loops) 0.37 to 0.75; L = 2 (240) 0.17 to 0.75, median 0.37.
  old labels: L = 1 (12) 0.60 to 1.00; L = 2 (48) 0.27 to 1.00. Shown share x day-share weight, best loop per
  pair: 0.021 (copy 1 with itself) to 0.50.
- Up and down the golden nesting (hidden parts x (-1/phi)^n): mean shown share 0.78, 0.64, 0.45 (n = 2, 1, 0),
  then 0.20, 0.070, 0.013 at n = -1, -2, -3, and 225 of 270 loops at exactly zero at n = -3: a cutoff, not a
  geometric fall.

## Verdicts
1. Failed: rings do not sit on 5 and 10; every holon shows 2 to 5 of each pentagon, the full ten one in seven.
2. Withdrawn with the first pass (it was about the wrong window).
3. Confirmed: one layer of the screen gives order-one shares (0.17 to 1). Together with run 2271: one E8 and one
   layer of the screen make no hierarchy; the deeper nesting cuts loops off rather than thinning them by a power.
4. Not measured in the redone model.

## Reading
The many-holon model is built (`physics.holonnet`), with no number put in except which loop is asked about. What it
says: the screen does not make an electron rare. What is left for the rarity is time: whether the meetings of a
loop's holons fall on the same tick. Next: put the day's bits on every holon of a loop and count the ticks on which
the whole loop meets.
