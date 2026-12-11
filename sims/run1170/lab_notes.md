# Run 1170: entropy as a ratio; a wall that is moved



## By hand, before the run
ENTROPY. The ratio is in paper one already, as temperature: bits to ticks, omega/alpha, is how
the temperature of anything in balance goes (Thermo.tolman_balance). Its logarithm is minus
Newton's potential and the slope of Shannon's entropy. If heat is bits and temperature goes as
omega/alpha, then entropy made = heat over temperature = bits made times alpha/omega, the clock
where they are made. At a wall the clock is nothing, so the bits a wall makes add no entropy
that the far field sees: "you don't see it outside". That would also take the edge off paper
one's oddity (a body makes heat for ever and loses nothing).

MOTION. Drawing a membrane somewhere else is not motion: membranes are not real. The ladder says
what motion needs: the two shares of one cell cannot hold a flow (FlowWeight/no_circulation);
the flow sits on links and first appears with five cells, one of them a tick later. In counts a
flow is more arriving along a link than along the opposite one. So the first thing to see is
whether a wall that is MOVED across paper one's lattice shows that: more read at the front
than at the back.

## Set-up (run 1158's lattice, statics rule: hop, cells that mark every tick)
 A  Balls r <= 2, 4, 6 at rest: the share of the heat that counts as entropy far away,
    sum(heat x arriving clock)/sum(heat), arriving clock = arriving ticks over arriving bits.
 B  A ball r <= 3 moved along x by two cells every P steps (P = 20 and 40: speeds 0.1 and 0.05
    of a cell a tick), ten cells in all, after settling at rest. Over the last two moves: heat
    made in the front half against the back half; whole heat against the ball at rest; the
    field six cells ahead against six cells behind.

## Predictions
 Y1  A: the share falls as the ball grows, roughly as one over its radius (finer wall, clock
     nearer nothing where the heat is made): below 0.5 at r = 2, below 0.25 at r = 6.
 Y2  B: front makes more heat than back, by 10% to 100% at speed 0.1, and about half that
     excess at speed 0.05.
 Y3  B: the whole heat is above the ball at rest, more at the higher speed.
 Y4  B: the field six cells ahead is lower than six cells behind (the hop spreads slowly; a
     wake is left).

## Results
 Y1  HELD in its bounds (0.133 at r = 2, 0.0625 at r = 6); "roughly one over the radius" LOOSE:
     share x r = 0.265, 0.320, 0.375. The held edge at 14 cells steepens the slope for larger
     balls by 1/(1 - r/14): that predicts the ratio 1.50 between r = 6 and r = 2; measured 1.42.
 Y2  HELD. Front over back 1.354 at speed 0.1, 1.191 at 0.05 (at rest in the mirrored place the
     lattice's edge alone gives 1.039). Excess about half at half the speed.
 Y3  HELD. Whole heat over rest 1.061 and 1.013.
 Y4  HELD in the trend; absolute values confounded by the edge. Field 7 cells ahead 0.137, behind
     0.338 at speed 0.1; 0.153 and 0.290 at 0.05. (First version sampled a point that is not a
     cell and printed zeros; fixed, part B rerun: log_B.txt.)
 No cell ever made negative heat.
Limits: the wall is moved by hand; paper one's rule only (no rule in time, no flow); one lattice,
edge at 14 cells, a ball of radius 3.
