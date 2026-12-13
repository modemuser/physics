# run2350: shells by places added one at a time from the deuteron's place; what drops from the next shell

## Searched first
CRY-1883: on n of the eight places, the named roots with the movers number osc(n) = n(n+1)(n+2)/3 = 2, 8, 20, 40,
70, ... (the oscillator closures); CRY-1868: the names alone number 2[C(n,1)+C(n,2)+C(n,3)] = 2, 6, 14, 28, 50, 82,
126, 184; CRY-1883's second form: series(n) = osc(n-1) + 2n. CRY-1884 (closed fours 8, 14, 20, 28 of a kind),
CRY-1993 (the swap point needs r_v in [0.80, 0.85], scanned), runs 2348 and 2349 (CRY-NEW-131, 132: the ten slots of
the five places; the core's field gives 8 and 20). Nothing on which roots of the next shell drop down, or why from 28 on.

## The picture (13 Dec, in plain words)
Fill 2, then 8, then 20, as in chemistry; a full shell stays. The next piece must balance on both sides, so it is the
bigger one: 28 = 20 + 8, then 50 = 28 + 20 + 2. In the textbook this is the intruder: the largest piece of the next
oscillator shell (2N + 2 states) drops into the shell below from N = 3 on. On the places it reads: the measured
closures are osc(n) for n = 1, 2, 3 and osc(n-1) + 2n for n = 4..8 (28, 50, 82, 126, 184), so the piece that drops
from the shell of the n-th place has exactly 2n roots.

## What is put in, what is asked
Places are added one at a time, the core's place k first (the deuteron p + n = h_k as the 2), then the other four of
the five, then the three added places (order A), or the three added right after k (order B). The shell of the n-th
place is every root named within the first n places (with opposites, movers included) and not within n - 1: n(n+1)
roots. Its roots are of four types: the new place (2), six-fillers through it (2(n-1)), three-fillers through it
((n-1)(n-2)), movers to it (2(n-1)). The framework is asked, with no number put in: (i) links: for each new root a,
how many roots b already filled have a + b a root (a bracket link to the filled shells; the linear sum cancels on a set
closed under opposites); (ii) the deuteron core's field <a, h_k>.

## Predictions (before computing)
S1. Shell sizes 2, 6, 12, 20, 30, 42, 56, 72 (n(n+1)), the same in both orders.
S2. A set of exactly 2n roots in each shell is singled out by the links; I guess the new place with the six-fillers
    through it (2 + 2(n-1)), not the place with its movers. Probability 50 per cent.
S3. The switch (dropping only from n = 4) is NOT in the links: whatever set is singled out, its lead over the rest
    grows smoothly with n, with no turn at n = 4; what decides the switch is a ratio still open (CRY-1993).
    Probability 70 per cent.
S4. The core's field separates the roots through k from the others in every shell but singles out no 2n.

## Results (out.txt; exact; both sets of eight, both orders give the same)
S1 HELD: shells 2, 6, 12, 20, 30, 42, 56, 72.
Links of each new root to the filled shells (a + b a root):
  n:                1  2  3  4   5   6   7   8
  place and movers  0  1  3  6  10  15  21  28      = C(n,2)
  six/three-fillers -  0  3  6  10  16  25  38      = C(n,2) + C(n-3,3)   (n = 2: the two six-fillers have 0)
So up to n = 5 every root of a shell is tied to the filled equally; from n = 6 on the shell splits, and the part with
fewer links is exactly the new place with its movers, 2 + 2(n-1) = 2n roots, the size of the piece that drops in the
measured table. The gap C(n-3,3) = 1, 4, 10 grows with n.
S2 HALF: a set of exactly 2n is singled out, but it is the place with its movers, not with its six-fillers (guessed
  wrong), and only from n = 6.
S3 FAILED: there is a turn, and it is in the links: C(n-3,3) is zero up to n = 5 and not after. But it turns at
  n = 6, not at n = 4.
S4 HELD: the core's field takes the values -1, 0, +1 (+-2 on the core's place) inside every type; it singles out no 2n.

## Reading
Read with 'fewer links to the filled is lower' (a link to a filled root is a channel that is already taken; a sign put
in, the opposite sign would give 100, 168, 254, not measured), the closures are
  2, (4), 8, 20, 40, 70, 82, (112), 126, (168), 184
against the measured 2, 8, 20, 28, 50, 82, 126, 184. From 82 on, the piece that drops is the framework's: the new
place with its movers, 2n roots, split off by the links alone with no number put in. 28 and 50 are not given: at four
and five places the links tie the whole shell (C(1,3) = C(2,3) = 0), so something else must split those two shells;
the open ratio of CRY-1993 is the candidate. The 4 is a split the measured table does not show as a closure.
This is not the textbook's mechanism (a spin-orbit force); it is a count of brackets to what is already full.
