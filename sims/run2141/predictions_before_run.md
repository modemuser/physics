# run2141: predictions written BEFORE run.py was written or run (7 Dec)

## Coordinator's (verbatim)
"Rays along the frame map's directions from a point source do not meet at one depth, no better than a shuffled
assignment. A test free of any put-in map: the displacement table p(alpha,t) is not of the form tau(alpha) Z(t). An E8
pixel alone does not fix depth. With the level (an E9 pixel), lattice time T = sum_t g_t is recovered exactly; the depth
y, proportional to sum_t (-1)^t g_t, is not."
Added after phase 1, before this run: "in layouts (ii) and (iii) the long-run table IS rank one along one diagonal with
five slopes proportional to <alpha,u2>; in layout (i) nothing."

## Mine (by hand, before any code)
1. Kernels of pi in (T; x, y, z) (space parts s_1..s_4 = (1/2)(+++), (+--), (-+-), (--+)):
   (i) ker = <n1+n3, n2+n4> = (T=2; 0,1,0), (T=2; 0,-1,0): drops T and y; keeps p = (x+z, x-z).
   (ii) ker = <n1+n2, n3+n4>: drops T and x; keeps p = (y+z, y-z).
   (iii) ker = <n1+n4, n2+n3>: drops T and z; keeps p = (x+y, x-y).
   So the drift axis y of run 2139 is the DROPPED axis in (i) and lies IN the plate in (ii), (iii).
2. T1(a): identical at all ticks, trivially (free streams; the hop reads only the root and the tick).
3. T1(b): a function of (current root, t): yes (alpha_0 = W^-t root). Of the current root alone: no, for all 240 roots.
   Of (current root, t mod 60): only for the 26 roots with D_60 = 0; not for 214.
4. T1(c): level change = -(change of T) exactly at every tick (the stack's increment is -g_(t+1), the hop's bit).
   The coordinator's "depth is not recovered" will hold in the sense of (a) (a source's own lost depth never shows) but
   FAIL for the flat start as a statement about functions: for the 212 roots with day sum f != 0, (current root, level)
   fixes the tick t (the root gives t mod the ring length, the level then the number of turns), and with t everything,
   depth included. For the 28 roots with f = 0 the level is periodic and I expect depth is not a function for most.
5. T2: variance explained by one depth per tick is at the level of the shuffles, |z| < 3, both ray rules, both
   conventions, each layout (shuffles that keep opposite roots opposite are the fair control, since both p and s are odd).
6. T3: both models are plain rank-one questions (Model B is Model A on the table re-indexed by the current root), so the
   singular values give the best fit exactly. Layouts (ii), (iii): top share > 0.99 at T = 960, about 0.9 at T = 240,
   between 0.5 and 0.8 at T = 60; tau proportional to <alpha_0, u2> (1, +-1), Z = t (Model A); Model B the same with
   Z = (-1)^t t, since <W alpha, u2> = -<alpha, u2>. Layout (i): top share below 0.3 at every T, Z not growing.
7. Two sources: the label that works for sources emitted at any ticks is sigma = (-1)^t <current root, u2> (kept along
   a path); the starting root's <alpha_0, u2> works only when all emission ticks have one parity. The two chronons with
   sigma = +-2 (u2 and -u2) move exactly one pixel a tick (L1) in opposite senses, so age = (L1 separation)/2 exactly and
   position = their midpoint exactly; both sources recovered; the older shifts more. In M this is motion along y at
   |sigma|/4 a tick (1/2 for u2: the y part of one link a tick), y lying in the plate: plain motion in the plate, a time
   of flight, not the dropped axis. In layout (i), where y is the dropped axis, no shift grows.
8. T4: every Mercator class is closed under alpha -> -alpha and displacements are odd, so every class centroid is
   exactly 0 at every tick: no shift at all.
