# Run 1820: is "a tick is empty or carries a bit" the tower's own tick, root by root?

Date: 3 Dec 2026. Folder sims/run1820/ (run.py, results.json, lab_notes.md). Exact integers and rationals.

## Searched first
registry.py find / seen.py with single words "empty" (63 records; BOT-105, BOT-126 the observer's angle = share of ticks x share of bits, adopted),
"increment" (5; CRY-263 atlas of the stack), "ninths" (9; BOT-119, BOT-125, BOT-135 spread = product of shares, BOT-343 share
product 2/9 only when one count is twice the other). Also known: CRY-708 (2/9 as share product), CRY-784 (2/9 no rotation angle of the tower),
run 1815 (tick = t_beta1 w, beta_1 = -theta, w of order 30), run 1817 (256 orders). New here: the per-tick frame increment of each root as an
"empty / carries a bit" word; nobody has computed this.

## Predictions (before computing)
1. phi is a root of E8 (norm 2) and phi = beta_1 = -theta up to the sign convention of the pairing (<alpha,phi> vs translation by beta_1). (0.8)
2. e_t takes values -2..2; +-2 only on the one cycle of W containing +-phi (a root visits phi once per its period). The tick-level counts (126, 56+56, 1+1) hold at every tick. (0.9)
3. N_0 is mostly 14 to 17 of 30 (about 126/240 x 30 = 15.75). 1/3 and 2/3 do NOT occur as per-root shares globally (a = 10/30 needs N_0=10): I guess a few roots have it. (0.4)
4. Cycles of length 3 exist (23 cycles: 2,3,5,6,10,15,30 lengths); their words over one period have no exact 1/3 pattern unless f is 1 in 3 ticks; a length-3 cycle has f multiple of 10. I expect pattern with sum over a period = f*3/30 -> maybe (+,0,0) is impossible. (0.5 for absence)
5. Average of a x o over roots is not 2/9 (a ~ 0.52, o ~ 0.47 -> about 0.249, near 1/4). Absent as exact. (0.85)
6. Per-tick shares 126/240 = 21/40 and 112/240 = 14/30 (+2: 2/240). Nothing a third. (0.9)
7. All of the tick-level counts and the multiset of cycle words are invariant over 256 orders (conjugacy of Coxeter elements); labels not. (0.85)

## Results (run.py, ~15 s; exact; hub order = orientation of [3,1,2,4,0,5,6,7,8], then all 256)
1. phi = (2,3,4,5,4,3,2,1) in coroot coordinates (hub order): a root of E8 (norm 2), NOT +-theta = (2,3,4,6,5,4,3,2). f(phi) = 1 = f(-theta) with b the day vector, so phi = -theta modulo the image of (1 - W) (W has a one-dimensional fixed space): the same translation seen from another base cut (exact on the invariant; a reading for the explicit coboundary). phi takes 11 distinct root values over the 256 orders, always a root.
   e_t takes -2..2. Per tick, at EVERY tick: 126 roots 0, 56 +1, 56 -1, 1 +2, 1 -2 (exact; all 256 orders). +-2 occur only in the two 30-cycles (one P or M each, 60 roots).
   (N0,N+,N-,N2): (0,15,15,0)x2; (10,10,10,0)x6; (14,8,8,1)x60; (15,5,10,0)x6; (15,6,9,0)x20; (15,9,6,0)x20; (15,10,5,0)x6; (16,6,8,0)x30; (16,8,6,0)x30; (18,4,8,0)x15; (18,6,6,0)x20; (18,8,4,0)x15; (24,0,6,0)x5; (24,6,0,0)x5. N+ - N- (+2 terms) = f (checked).
2. Shares a=N0/30 (hub): a=0:2 roots; 1/3:6; 7/15:60; 1/2:52; 8/15:60; 3/5:50; 4/5:10. a=2/3 never occurs. a=1/3, o=2/3 exactly for 6 roots: u^c[2], d^c[3] and negatives (4 matter) and 2 non-matter triplet roots; all have f=0 and N+=N-=10. a x o = 2/9 exactly for exactly these 6. Mean a x o over 240 roots = 289/1200 = 0.2408 (not 2/9, not 1/4). Mean a over all, matter, non-matter: 21/40 (=126/240). By class: gluon 5/9, W 1/2, leptoquark 101/180, other triplet 457/840, matter 21/40, Higgs 17/36, room carrier 89/180.
   Cycles (23): the 3-cycles (two) have words (+,-,0) and (+,0,-): one empty tick in three (a=1/3), two ticks carrying a bit (one +1, one -1; the signed bits cancel). 2-cycle (+,-): a=0. 5-cycles: a=3/5 (4), 4/5 (2). 6: a=1/2. 10: 1/2. 15: 8/15 (4), 3/5 (2). 30: 7/15 (2). Only the 3-cycles give a x o = 2/9. 22 distinct cyclic words in total (listed in results.json).
3. Whole frame: 126/240 = 21/40 empty; 112/240 = 7/15 moved one frame; 2/240 = 1/120 moved two; moved at all 114/240 = 19/40. Same at every tick. Matter 128 and non-matter 112 both have mean a = 21/40 over a day. The copy sets (32 each) are NOT uniform per tick except at ticks 27..29 (exactly 0 or 1 moved: 12 (copy,tick) pairs in all 256 orders) -- a lead. Eight simple roots: moved share by tick varies, 1/8 to 3/4 (not permuted set).
4. Copies (hub): f = -6,-5,-4,-3 for e[1..4]; 2,3,4,5 for e^c; -3,-2,-1,0 for nu; 1,2,3,4 for nu^c: consecutive copies differ by exactly 1 frame a day = 1/30 a tick (exact). Mean a by copy: 13/24, 61/120, 61/120, 13/24 (none 1/3 or 2/3). Electron words, ticks 0,1,2: e[1] (0,0,-1), e[2] (0,0,-1), e[3] (0,0,-1), e[4] (-1,0,-1). No generation-seat 1/3 or 2/3.
5. All 256: tick counts, multiset of cyclic words, (N0,N+,N-,N2) histogram, f histogram, 6 roots with a=1/3, matter mean a = 21/40: all invariant (confirmed). Labels vary: the six are always 4 matter + 2 "other triplet" kinds, but which roots changes with the order (counts same).
## Predictions scored
1 FAILED (phi a root, but not +-theta; same only modulo the image of 1-W). 2 held. 3 held. 4 FAILED (3-cycles do have exact 1/3 pattern). 5 held on absence; my number 0.249 was wrong (0.2408). 6 held (slip: 112/240 = 7/15, not 14/30 mis-stated nowhere important). 7 held.
## Limits
The 3-cycle roots' signed bits cancel: "carries a bit" counts +1 and -1 alike (anti-bits). Frame increment is one reading of "carries a bit"; shares 2/3 for a (empty) are absent. Which roots are the six, in terms of physics, is label-dependent. Not looked at: other tick readings (e.g. increments in E10 frame), weighting by marks. Nothing here is Lean.
