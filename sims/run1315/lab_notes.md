# Run 1315: hidden count against what the outside can read, region by region

28 Nov 2026. Brief: WAL-194 (clash), WAL-201 (four counts).

## Searched first
registry find hidden/fillings/volume, holographic/area/bound; seen.py hidden/count/region, rank/boundary/record.
Found: WAL-022 (proven, TopDown/Region/RegionHidden: hidden = amounts adding to nothing at every place, as received and as sent),
WAL-023 (computed, runs 1200 lattice of 8 links, 1207 net of 12 links: hidden = 2(inner links - places)+c),
WAL-038 (open debt: a horizon cell has one way), WAL-050/051 (proven given W and R: area over four for a horizon of mass M),
WAL-009 (mass = rate of making bits, steady state), WAL-027 (a region as such has no weight). No readable-rank count found.
What "hidden" means in run 1200: state = two amounts per inner link; nothing comes in; step V_x = (1/4) sum of inner amounts
in at x, sent back to y: V_x - a(x,y); hidden = largest set of states for which V = 0 for ever at every place with an outer link
(what an outer link carries is V_x). That is exactly: no outside reading can tell it from the zero state.

## Tested
(a) rerun of the count, shapes: balls, cubes, slabs and rods of equal volume, on the 8-link lattice and the 12-link net.
Hidden computed here as m - rank of the readout over many ticks (unobservable subspace), not by run 1200's null-space iteration; compared with 2(inner-places)+c, c = connected pieces of the region plus pieces with two kinds of place (second read).
(b) The record: at each tick t the amount sent out along each outer link of place x is V_x(t) (nothing comes in). Independent numbers
readable in T ticks = rank of the map from the state (m = 2 x inner links numbers) to (V_x(t)), x boundary place, t < T.
Reported with A (outer links) and B (boundary places; all outer links of a place carry the same V_x, so B <= A is the true per-tick ceiling).

## Predicted before
1. hidden = 2(inner-places)+c in every shape (volume count), same as runs 1200/1207.
2. rank(T) grows as B*T (or A*T at most) at first, then saturates at m - hidden after about m/B ticks.
3. So a store (volume) against a flow (area per tick): different kinds; weight question stays open.

## Results (run.py, weigh.py; results.json, weigh.json; numpy SVD at 1e-9, exact rational ranks for two small cases agree)
Lattice of 8 links: balls of 9 to 229 places, cubes 9, 35, 91, slab 57, rod 29, thick rod 21. Net of 12 links: balls 13 to 201, cubes 13, 63, 171, slab 41, thick rod 41.
- (a) hidden = m - readable rank = 2(inner - places) + c in all 23 regions, with c read for each region's own links (the net slab's layer has two kinds of place, so c = 2 and the formula gives 48). Equal volume, different
  surface: lattice cube2 (35 places, A=152, hidden 60) and ball8 (27 places, A=104, hidden 60); slab 57 places A=200 hidden 144 against ball19 89 places
  A=248 hidden 288. Hidden follows places and inner links, not A. Computed, nothing fitted.
- (b) Readable numbers in T ticks: exactly B at T=1 and 2B at T=2 in these regions (in general at most 2 places - c; a 13-place net layer gives 13, 24) (B = boundary places, each outer link of a place carries the same V_x, so
  B <= A); then the rise per tick falls (ball27: 104, 208, 258, 308, 322, 336, 336) and stops. Saturation value = m - hidden = 2 places - c
  in every region; this is the rank of the place sums (each place's total received and total sent), so it is WAL-023 restated: the readable part is exactly those sums (ball35: 456 = 2*229 - 2; net ball20: 401 = 2*201 - 1). So the readable total over all time is a VOLUME count too (two numbers a place).
  Time to saturate: 2 to 7 ticks here, grows with the region's linear size (a lower bound is (2 places)/B). Computed.
- (d probe) hidden states have V_x = 0 at every place for 40 ticks (4 regions, to 1e-15). This follows from hidden = sums nothing at every place (V_x is 2/k times the sum received); the check confirms it. They make no field, but keep their sum of squares for ever (sent back with a minus sign each tick).

## Failed predictions
- "rank grows like A*T": only B*T for T = 1, 2; after that the rise per tick falls. Not a straight line to the volume.
- "saturates after about V/A ticks": it saturates sooner than that, in about the crossing time of the region (and not at V/A in general).
- "the readable rank saturates at the volume": held (2 places - c), but this means the readable capacity is itself a volume count, so a flow-against-store split does not remove volume scaling from what can be read.
## Slips
Withdrawn as a slip (second read): the z=0 layer of the twelve-link net keeps only the four in-layer links, a square net with two kinds of place, so c = 2 and 48 is the formula's value.
## Limits
Linear amounts, real numbers, rank not entropy; nothing comes in; regions of up to 229 places; only the two nets of runs 1200 and 1207; a horizon (nothing out) gives rank 0 by reading, not run. Regions are boxes that do not move.
## What it is and is not
It is a count of independent real directions, hidden and readable, on the map's rule. It is not a count of states, not an entropy, not a bound on anything, and says nothing about the holographic bound.
