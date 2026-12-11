# Run 1762: what natural number of frames belongs together, up the ladder (windows for the place's count)

(2 Dec. Folder checked free by `ls`. Exact integers / sympy for the lattice work; mpmath only for run 1756's window formula. Not Lean. Nothing outside this folder touched.)

## Why
Run 1756 (CRY-767/768): a place counts its ticks over a window W; the gravitational clock's first coefficient is 2 + 8/W + ...; W = 30 (E8's day) is 21% off, W = 120 3.7%. We are sure of 30 (E8's Coxeter turn) and of four frames belonging together in E9 (4 x 30 = 120). Unknown: what number of frames/ticks belongs together at the rungs above E9.

## Searched first
`registry.py find frames stack period`: 74 records; the relevant ones: CRY-123 (four arm mirrors in turn carry the place to its opposite four frames on; proven, run 1357), CRY-128 (thirty nine-turns shift by a vector of length^2 30; run 1360), CRY-191 (pointer walk settles into 192 hops = 192 frames, run 1366), CRY-552 (day = Eichler transformation T9^30 x = x - (x.b) delta, delta = -n_1, b.b = 30; T9 charpoly (x-1)^2 (x+1)(x^2+x+1)(x^4+x^3+x^2+x+1), cyclotomic orders 1,1,2,3,5; run 1622, sympy, not Lean), CRY-626/CRY-080 (E8 Turn order 30; E9 step never returns on 212 of 240 roots; Lean), CRY-218 (storeys' clocks 2,2,6,5,8,12,18,30 side by side: lcm 360; run 1373), CRY-583/CRY-327 (E10 growth, Lehmer).
`registry.py find ladder island E13 E38 day`: 36 records; CRY-681 to CRY-685 (islands E9_Phi5, E13_Phi8, E18_Phi12, E25_Phi18, E38_Phi30; ladder N = h(E_m)+m for m = 4..8, chain SU(5), SO(10), E6, E7, E8; T^4 = -1 at E13, T^9 = -1 at E25, T^15 = -1 at E38), CRY-299/CRY-328 (5-rung Coxeter turning-pocket ladder; E38_Phi30 permanent top to N = infinity), CRY-711/716 (day volume law, E38 then E68), CRY-689.
`seen.py frames belong together`: nothing new beyond the above (CRY-257, CRY-247, CRY-191 mention frames a day). `seen.py Coxeter period E9 E10`: CRY-080, CRY-552, CRY-327, CRY-299.
Not found: a systematic table of ALL cyclotomic factors of the Coxeter polynomial of E_n by rung, nor the frame-return counts of a place in E9 beyond CRY-123's four. Code reused: the E_n Cartan matrix and bipartite turn T_N from sims/run1614/run.py (copied into run.py here, not imported); window formula from sims/run1756/windows.py.

## Predictions (before computing)
P1. E9 Coxeter element: finite part has order 30 (lcm of the cyclotomic orders 2, 3, 5), T^30 is the shift x -> x - (x.b) delta, b.b = 30. A root returns to itself exactly after 30 only for the 28 roots with a.b = 0; the others return up to k = a.b frames (k from -6 to 6). 4 days = 120 turns shifts by 4(a.b); at level one the translation by k days has delta-part 15 k^2 (guess, to be checked: 4 days = 240).
P2. The four arm mirrors, each a frame up, carry place h at frame n to -h at frame n+4; again for -h: h at n+8. So the place returns to ITSELF after 8 frames; with one arm up: -h at +1, itself at +2.
P3. E10: Coxeter polynomial is Lehmer's polynomial, irreducible, no turning part (lcm 1). E_n for n >= 10: product of cyclotomic factors times one Salem factor; Phi_m divides E_n iff n lies in a fixed residue class mod m, so the lcm of the turning periods jumps irregularly. The five pocket rungs carry Phi5 (E9), Phi8 (E13), Phi12 (E18), Phi18 (E25), Phi30 (E38) as largest turning factors; lcm of those five = 360 (CRY-218). lambda tends to the plastic number 1.3247 from below.
P4. Windows from lcm-type rules stay near 30 to 360 (error > 1%) unless they are products; only products or powers (4^k * 30, product of the five pocket orders = 259200, 192 x 30) can reach 1e5. For E9's four-frame return I expect nothing larger than 8 x 30 = 240.

## Results (run.py -> results.json; all exact unless marked)
Verified first: the closed form E_n(x) = (x^{n-2}(x^3-x-1) + x^3+x^2-1)/(x-1) equals the matrix charpoly of the bipartite turn (run 1614's T_N) for n = 3..14, 18, 25, 38; for E9 the plain-order Coxeter element has the same charpoly. Window formula reproduces run 1756 (c1 = 2.4272, 2.0730, 2.0090 at W = 30, 120, 900).

### (1) E9, the stack
- T9 charpoly (x-1)^2 (x+1)(x^2+x+1)(x^4+x^3+x^2+x+1): finite part of order lcm(2,3,5) = 30 (30 = h(E8) = 2*3*5), one Jordan block at 1 (the shift along delta).
- T9^30 x = x - (x.b) delta on every root. The frame shift over the 240 roots, value: count: 0:28; +-1:30 each; +-2:30; +-3:20; +-4:15; +-5:6; +-6:5 (mean square 7.5 = b.b/4, b.b = 30). After 4 days (120 turns) the shift is 4(x.b), -24 to 24.
- Return of a root to itself under single nine-turns, up to frames: k = 2 (2 roots), 3 (6), 5 (30), 6 (12), 10 (40), 15 (90), 30 (60), so every natural period in nine-turns is a divisor of 30 (2, 3, 5, 6, 10, 15, 30). The shift at that first return: only 0, +-1, +-2 frames (k=30: +-1 each 30; k=15: +-1 (30 each), +-2 (15 each); k=10: +-1 (20 each); k=6: +-1 (6 each); k=5: 0 (20), +-1 (5 each); k=3, 2: 0). EXACT return (shift 0) happens only for 2 + 6 + 20 = 28 roots, after 2, 3, 5 nine-turns: they are the 28 roots of A1 + A2 + A4 (the roots with x.b = 0). The other 212 never return exactly (agrees with CRY-626 / CRY-080).
- Level one (Lambda_0 with Gram [[C9, e9], [e9^T, 0]]): T^{30 j} Lambda_0 = Lambda_0 + j b - 15 j^2 delta for j = 1..8 (delta coefficients -15, -60, -135, -240, ...; b.b = 30 j^2 for j b). So 4 days = 120 turns shift the level-one vector by 240 frames (a coincidence with 240 roots until shown otherwise). Checks CRY-128 ("shift by a vector of length^2 30", j = 1) and CRY-552.
- The place and its four arms: 630 fours of arms for one place h (mutually at right angles, 2h + sum a_i = 0). The four arm mirrors s_{a_i + delta}, each a frame up, in any of the 24 orders and for all 630 fours (15120 cases): h -> -h + 4 delta, always. One arm a frame up (60480 cases): h -> -h + delta, always. So: opposite place after 4 frames (CRY-123 reproduced). Place returns to ITSELF at frame 8: -h + 4 delta -> h + 8 delta with the arms of -h (-a_i, each a frame up); with the SAME four arms a second round gives h back at frame 0 (the four-hop matrix has order 2, charpoly (x-1)^5 (x+1)^4), i.e. up four, down four.
- Natural periods in frames, with what returns: 2, 3, 5 nine-turns (28 roots exact); 4 frames (place -> opposite); 8 frames (place -> itself); 30 nine-turns (E8 turn; finite part of T9; every root back up to frames, shift -6..6); 120 turns = 4 days (4(x.b) shift; level-one 240 frames); 192 frames (pointer walk's round, CRY-191, from the registry, not recomputed); 360 (lcm of the ladder's clocks, below).

### (2) Coxeter polynomials of E_n (cyclotomic part = turns, Salem root = growth)
Only seven orders ever occur as cyclotomic factors: Phi_m divides E_n(x) iff n = r mod m for (m, r) = (2,1), (3,0), (5,4), (8,5), (12,6), (18,7), (30,8) (proved here only for n < 70 by factoring and for every m <= 120, n mod m by exact division; the closed form makes it a statement about x^{n-2} mod Phi_m). These m are the Coxeter numbers of A1, A2, A4, D5, E6, E7, E8, the chain of the ladder (N = h + m: 9 = 5+4, 13 = 8+5, 18 = 12+6, 25 = 18+7, 38 = 30+8, CRY-685). Phi_1 occurs only at n = 9 (double).
Rung: cyclotomic orders present | lcm | lambda | log lambda
- E8: 30 | 30 | none (finite)
- E9: 1 (x2), 2, 3, 5 | 30 | 1 (parabolic, Jordan block) | 0
- E10: none (Lehmer's polynomial, irreducible, degree 10) | 1 | 1.17628082 | 0.16235761
- E11: 2 | 2 | 1.23039143 | 0.20733236
- E12: 3 | 3 | 1.26123096 | 0.23208820
- E13: 2, 8 | 8 | 1.28063816 | 0.24735851
- E18: 3, 12 | 12 | 1.31591443 | 0.27453181
- E21: 2, 3, 8 | 24 | 1.32110185 | 0.27846612
- E25: 2, 18 | 18 | 1.32357620 | 0.28033732
- E38: 30 | 30 | 1.32468895 | 0.28117768
- E61: 2, 8, 18 | 72 | 1.32471791 | 0.28119954
- E68: 30 | 30 | 1.32471795 | 0.28119957
(lambda tends to the plastic number 1.3247180, root of x^3 - x - 1, from below; full table n = 5..69 in results.json.)
Cumulative lcm of turning periods from E9 up: 30 at E9, 120 at E13 (lcm(30, 8)), still 120 at E18, 360 at E25 (adds 9 from 18), then 360 for ever (checked n < 3000: no rung has more; a single rung with lcm 360 is first E349, then every 360: it needs Phi5, Phi8, Phi18 at once; Phi8 and Phi12 or Phi30 exclude each other by parity).

### (3) Candidate windows (all reported; none picked). Error = (c1 - 2)/2: leading 4/W, exact from run 1756's sum
| rule | W | leading | exact | > 1e5 | a return, or a count? |
| E8 day, Coxeter turn | 30 | 13.3% | 21.36% | no | return (every E8 root; Lean CRY-626) |
| 4 frames x day = E9 place->opposite times day; also lcm(30, 8) at E13 | 120 | 3.33% | 3.65% | no | return, two readings (four-frame opposite; lcm of E9 and E13 turns, which are different operators) |
| 8 frames x day (place -> itself) | 240 | 1.67% | 1.74% | no | return times a day, a combination |
| lcm of all turning periods E9..E38 (and for ever) | 360 | 1.11% | 1.14% | no | the five clocks side by side, as CRY-218; not one operator's return |
| 192 x 30 (pointer walk round x day) | 5760 | 0.069% | 0.070% | no | return of a walk (CRY-191) x day, combination |
| 192 x 120 | 23040 | 0.017% | 0.017% | no | combination |
| level one, 4 days: 240 frames x 30 | 7200 | 0.056% | 0.056% | no | count |
| 4^5 x 30 (four frames per rung, five rungs) | 30720 | 0.013% | 0.013% | no | count only |
| 8^5 x 30 | 983040 | 0.0004% | 0.0004% | yes | count only |
| product of pocket orders 5*8*12*18*30 | 259200 | 0.0015% | 0.0015% | yes | count only (joint return is 360, not the product) |
| product of per-rung turn lcms 30*8*12*18*30 | 1555200 | 0.0003% | - | yes | count only |
| product of the storeys' Coxeter numbers (nested clocks, CRY-218) | 6220800 | 0.0001% | - | yes | return of nested hands, but of storeys 1..8, not rungs above E9 |
Error 1% needs W about 400; 0.1% about 4000; 0.001% about 4e5 (leading order).

## Predictions against results
- P1: finite order 30 ok; T^30 = shift x -> x - (x.b) delta, b.b = 30 ok; frame shifts -6..6 ok; level-one 15 j^2, 4 days = 240 ok. MISSED: the 28 roots with x.b = 0 return exactly after 2, 3, 5 nine-turns (A1, A2, A4), not after 30.
- P2: opposite after 4 frames ok, itself after 8 ok, one arm -> -h + delta ok. NOT tested: "itself after 2 frames with one arm"; and unexpected: the same four arms a second time return to the same frame (up four, down four).
- P3: E10 Lehmer, no turning part ok; cyclotomic factors only in fixed residue classes ok (stronger: only seven orders ever occur, all Coxeter numbers of the chain); pocket orders 5, 8, 12, 18, 30 ok with lcm 360 ok; lambda -> plastic number from below ok.
- P4: lcm rules stay at 30 to 360 ok; products reach 1e5 ok; E9 returns nothing beyond 8 x 30 ok.

## Reading, limits
- The tower gives no new period above E9: every turn above E9 has order from {2, 3, 5, 8, 12, 18, 30}; the largest one a rung can hold is 360 (E349). Above E9 growth is exponential (lambda > 1) so there is no return of the whole turn, only of its small cyclotomic part, which at E10 is empty. So no return up the ladder gives a window of 1e5 ticks; windows above 1e5 in the table are products or powers of counts only.
- Unexpected, a lead only: lcm(30, 8) = 120 at E13 gives our 120 from the ladder; but it combines the turns of two different rungs (not one operator), and CRY-218 already has 120 as the clocks of storeys 1 to 5.
- Limits: frames are shifts along delta in E9 (level 0); how many frames belong to one tick of the observer is not tested. The ladder is read from Coxeter elements (bipartite and node-order give the same polynomial); the window formula is run 1756's (shares put in). The pointer round 192 is quoted, not recomputed. No Lean. The residue rule for all n is computed for n < 3000 (lcm) and m <= 120 (exact), not proved.
