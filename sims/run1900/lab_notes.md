# Run 1900: who hops, who stays (machine side, whole counts)

new: per-ring bit counts through a day in both readings (relative to CRY-1106, CRY-1160 rings; CRY-1208 g^2 mean 1/2; CRY-1139 g = -(Q_em - w3)); the split no-bit / wander-and-return / drift by kind; the exact reason closed combinations stay (bit linear, 8-rank orbit of theta); where X^2 acts.
reproduced: g counts, 23 rings, mean g^2 = 1/2 (3600/7200), mean |g| = 29/60, X_tick^3 = 0, E = 1 + X + X^2/2, X_day^2 = 15 X_tick^2, T_j^30 effect (CRY-1239, CRY-1265).
Searched first: registry find "neutral things stay" (61 near hits, none on this), seen.py "hub is the charge". Strict split: machine side only, counts.

## Predictions (written before running)
1. Every label-neutral combination has zero net bit. 2. The second-order term moves everything alike per day along one combination of links (sum of four?).
## Results
- FAILED in part, 1: electric-neutral (Q=0) does NOT give net 0. Closed combinations (sum = 0 in E8) do. 46 roots have Q=0 in both readings; every one carries a bit on 6 to 20 of 30 ticks; none is bit-free. No root of the 240 is bit-free at all (no fixed points); 28 wander and return (net 0), 212 drift. The tick moves a root along its ring, so a Q=0 root's bit is its ring's sequence: ring-mates of other charge share it.
- Reading A, Q=0: nu^c/singlet 20 roots (4 rings) wander and return (6 hops +1, 6 back, net 0); gluons 6 wander and return (10 +1, 10 -1); L-neutrino and Lbar-neutrino 10+10 drift (net +-3 a day, ring-mates charged).
- Reading B, Q=0 (46): gluons 6 wander; nu^c 3 of 4 and -nu^c 3 of 4 wander; the other nu^c, -nu^c 1 each, all nu, -nu (8), Higgs-type 12, room carriers 6 of 12 drift. Mixed because B's rings mix kinds.
- Day totals over the 240 roots: 1710 forward hops, 1710 back, sum|g| 3480, sum g^2 3600; both readings identical (one function, relabelled).
- Closed combinations: root + opposite cancels tick by tick (240 roots, both readings); 2240 triples a+b+c=0: 0 of 134400 tick-readings non-zero; of 28920 pairs, bit-sum zero on all 30 ticks exactly for the 120 pairs {a,-a}. Reason: bit sum on tick t is <W^(t+1) s, theta>, a functional; the 30 functionals have rank 8, so zero on every tick iff s = 0 in E8. Colourless and Q=0 is not enough (2772 open pairs have day-net 0 yet move within the day).
- Non-linear candidates: g^2 per day takes 6,12,14,15,19,20,30 by ring (depends on ring), |g| likewise; mean 1/2 and 29/60. All >= 0.
- X_tick^2 x = -2<x,n_j>n_j (12x12 exact): zero on any root with zero levels, on all four links. It acts only on link content. With <n_j,n_k> = -1 (k != j), 0 (j = k): second-order step on link j is sum over the other links of their level, the same for every label. For levels (m,m,m,m): 3m on each link per tick (along the sum of the four links); one link only: it goes to the other three. X_day^2 = 15 X_tick^2. A single stack T_j from a root only fills link j (levels (0,..,f,..0), root back after 30): second order then vanishes.
## Slips and limits
- First build of E = 1+X+X^2/2 assert used X = E - 1 (wrong); X = log E fixed.
- Composing T_0..T_3 on one state grows without bound: not the machine, discarded.
- The 'universal 1 a tick, 15 a day' mark of CRY-1265 is in the (x,u,v) form; here in the 12x12 form it is the -2<x,n_j>n_j term, universal in the label but needing link content. Not reconciled here: open.
