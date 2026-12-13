# run2351: the links of run 2350 broken down by what carries them; can a weighting give 28 and 50?

## Searched first
registry find "vector scalar ratio switch", "r_v intruder", "spin-orbit carrier mover weight": 0 records. Read:
CRY-NEW-133 (run 2350: shell n's new place with its movers, 2n roots, has C(n,2) links to the filled, the fillers
C(n,2) + C(n-3,3); tie up to five places; with fewer links lower: 82, 126, 184, not 28, 50); CRY-1993/1994 (the switch
from oscillator to spin-orbit numbers on one dial r_v = g_v/g_s, needs [0.80, 0.85], scanned); CRY-2012 (candidates
for r_v from the framework: 1/3, sqrt2/4, 2/3, 8/9, 2sqrt2/3; none forced).

## Asked
For each new root a of shell n and each filled b with c = a + b a root, the type of the carrier c (place, six-filler,
three-filler, mover) and of the partner b. Then: for which weights w_t of the carrier types is the piece I (the new
place and its movers, 2n) lower than the fillers F in every shell n >= 4, and tied in shells 2 and 3 (closures 8, 20
kept, no 4 and no 14)? The answer is a set of exact linear inequalities in the w, not a fit.

## Predictions (before computing)
W1. The breakdown lifts the tie at four and five places (I and F carried by different kinds): 60 per cent.
W2. Some weighting meets all conditions (ties at 2, 3; I lower at 4..8): 40 per cent.
W3. If so, it weights links carried by movers differently from links carried by fillers, and the allowed ratio is a
    range; whether a CRY-2012 candidate lies in it is read as a guide only.

## Results (out.txt profiles, out2.txt inequalities, out3.txt all yes/no rules; exact; both sets of eight alike)
Every root of one type in a shell has the same breakdown (one profile per type), so the question is clean.
W1 HELD: the breakdown lifts the tie at four and five places.
One dial (CRY-1993's form: one type weighted r, the rest 1): NO r works, for any type, carriers or partners. At four
places movers and six-fillers score 4 + 2r together for every r.
W2 HELD: weights exist. Best with weights >= 0: count only links carried by fillers (six 1/2, three 1/2).
All 30 yes/no rules (which carrier types count, or which partner types), fewer links lower, shells by places:
exactly 3 of 30 give all eight measured closures 2, 8, 20, 28, 50, 82, 126, 184:
  carried by fillers (six, three): 2, 8, 14, 20, 28, 40, 50, 70, 82, 112, 126, 168, 184, 240
  carried by a place:              2, 6, 8, 14, 20, 28, 40, 50, 70, 82, 112, 126, 168, 184, 240
  partner a place or a mover:      2, 4, 8, 20, 28, 40, 50, 70, 82, 112, 126, 168, 184, 240
The ends of the oscillator shells (40, 70, 112, 168, 240) appear in every rule: they are built in by filling one place
at a time. Past those, the extras are 14 (fillers), 6 and 14 (place), 4 (partners).
W3: not as guessed: the rule is not a dial on movers; it is which kind of root carries the link.

## Reading and what was put in
- Selected, not forced: the three rules were found by asking which of 30 give the measured numbers. 3 of 30 is the
  selection rate. The sign (fewer links to the filled is lower) and the order (one place at a time from the
  deuteron's place) are put in.
- 'Carried by a place' is the deuteron's own relation: a + b = h, as p + n = h_k. Counted so, the closures are the
  union of both series of E8 (CRY-1883 oscillator 2, 8, 20, 40, 70, 112, 168, 240 and CRY-1868 spin-orbit 2, 6, 14,
  28, 50, 82, 126, 184); its extras 6 and 14 are subshell closures seen in light nuclei (a reading, not checked here).
- The one-dial form of the earlier walk (r_v, CRY-1993) has no counterpart here: no single ratio does it.
- 40, 70, 112, 168 always come out; in the measured table 40 is at most a subshell, 70, 112, 168 are not closures.
  Filling shell by shell cannot remove them: the next shell's lowered piece would have to sink below the rest of the
  shell before it, which needs levels across shells (a scale), not only an order within one.
