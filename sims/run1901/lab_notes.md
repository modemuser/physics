# run 1901: the dictionary between whole link counts and the observer's (T, x, v, own time)

**new:** the dictionary as an exact table (L_1..L_4, t) -> (T, x, interval, v, T/t) and an exhaustive S1 enumeration (24309 step patterns, period <= 8) of the pairs (T/t, v); the test of the hinge circle against a single thing's own time. Relative to CRY-531, CRY-541 (Gram, N = 1 - J), run 1679 / CRY-655 (two forms, the two cones), CRY-566 (T proper time of the walk, a reading), spine/the-hinge.md, batch 21 RapidityIsAHeight (velocities add as heights; the hinge for a velocity, not for step shares).
**reproduced:** Gram n_i.n_j = -1, null links; Q_E = sum a_i^2 - T^2 = |x|^2 - (3/4)T^2; a link is the path of speed sqrt3/2 (T = t); 1679's zigzag +e1+e2-e3-e4 gives 1/2 over 4 ticks.

## Searched first
registry find "two times", "run 1679", "rapidity height tick count"; seen "null for E12's form", "proper time links forward minus back" (0 lines). Read run 1679 notes, CRY-1022/994 not re-read in full (only grep hits).

## Predictions (written before running)
P1 v = omega - alpha for forward/back shares: holds only if every tick steps on ONE link (then T/t = u, v = (sqrt3/2)|u|).
P2 T/t = 2 sqrt(alpha omega): fails for generic patterns.
P3 light (T = 0) fastest pattern is 1/2 (1679). 
P4 (T/t, v) lie on no single curve (t is not the lattice's coordinate).

## Results
Units: cube side 1, tick t; s_i = eps_i/2, |s|^2 = 3/4.
| machine count | observer's quantity |
|---|---|
| a = (L_1..L_4) | |
| T = L_1+L_2+L_3+L_4 | lattice time (proper time coordinate) |
| T' = (sqrt3/2) T | time in E12's form |
| x = sum L_j s_j (x,y,z = (L1+L2-L3-L4)/2, (L1-L2+L3-L4)/2, (L1-L2-L3+L4)/2) | position |
| Q = sum L_j^2 - T^2 = 2*(-e_2(L))... = |x|^2 - T'^2 | interval, whole number; signature (3,1) space +, time - |
| -Q = T^2 - sum L^2 = 2 sum_{i<j} L_i L_j | squared own interval sigma^2 (integer) |
| |x|^2 = sum L^2 - T^2/4 | |x|^2 |
| x = 0 | all four L equal (rest) |
| Q = 0, a != 0 | null: sum_{i<j} L_i L_j = 0: 64 pure single links and 40 mixed (e.g. (2,2,-1,0)) at |a|<=2 |
| Q < 0 / Q > 0 | time-like / space-like |
| v = |x|/t | speed (cube sides per tick) |
| T/t | lattice time per tick |
Change of coordinates C (T',x,y,z <- L): rows (sqrt3/2)(1,1,1,1), (1,1,-1,-1)/2, (1,-1,1,-1)/2, (1,-1,-1,1)/2; C^T diag(-1,1,1,1) C = 1 - J exactly: the form is x^2+y^2+z^2 - T'^2, space +, time -.
Readings: S1 one link a tick: max |x|/t = sqrt3/2 (pure link, T = t, time-like body). S2 all four links each tick: max |x|/t = 2 (T = 0 reached, a = (1,1,-1,-1) per tick; space-like).
FAILED (P3): in S1 with T = 0 the fastest pattern is +e_j -e_k alternating: |x|/t = 1/sqrt2 = 0.707, not 1/2; and T = 0 with x != 0 is SPACE-LIKE (Q = |x|^2 > 0) in E12's form. 1679's "light at T = 0, speed 1/2" is the wave's group-velocity bound (1679 part 3), not a property of step counts: the zigzag over 4 ticks is a slow T = 0 pattern. E12-null patterns are the pure links (T' = |x|, v = sqrt3/2) and mixed integer solutions; the observer's "light" (T = 0, 1/2) is not null for E12's form. This is an open conflict with the coordinator's wording, not resolved.
Rest: x = 0 needs equal L: S1 period 4 (+e1+e2+e3+e4): T/t = 1. +e_j then -e_j: a = 0, T = 0, x = 0 (no own time, no displacement).
(T/t, v) in S1: -Q/t^2 = (3/4)(T/t)^2 - v^2 takes 0.031..0.75, not constant: no circle or hyperbola with t the tick (P4 confirmed). Occupied region boundary: v_max(tau)^2 about 1/2 + tau^2/4 (by hand, parity-limited at finite P), a hyperbola, not Lorentz dilation.
Dilation as identity: only on the lattice's own coordinate: sigma/T' = sqrt(1 - (|x|/T')^2), residual 4e-16. That is the form's identity (exact: sigma^2 = T'^2 - |x|^2); the tick enters nowhere.
Hinge for one thing: pairing A (empty vs stepping ticks) and pairing B (forward vs backward steps) tested on all 24309 patterns for T/t = 2 sqrt(alpha omega) (A: 1784 chance hits, B: 0), v = omega - alpha (a few hundred, trivial cases). Single-link patterns: T/t = (step share) * u exactly, v = (sqrt3/2)|T/t|: null. No exact joint hit of (T/t, v) = (2 sqrt(alpha omega), omega - alpha) under 5 unit scalings. So the hinge circle is NOT special relativity's (own time per tick, v) for one thing. The only circle is the form's identity per lattice time, whose shares (1 -+ v_T)/2 are light-cone coordinates and not whole counts (sqrt3 enters).
Slips: my by-hand boundary formula deviates 0.12 at some tau (finite P parity); the S2 "sqrt3" bound I wrote by hand was wrong (value is 2).
Limits: S1/S2 enumerated for periods <= 8 only; net displacement only; no dynamics; no Lean.
