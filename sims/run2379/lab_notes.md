# run2379: the ten-ball read as a rule: are other mass ratios balls too?

## Searched first
CRY-NEW-164 (6 pi^5 = 6! V_10, chance 1.7 per cent in the full alphabet), config m_p/m_e = 6 pi^5. Package counts with
ten: slots.all_slots() (ten slots, pairs of the five places), E10's rank, SO(10)'s vector (a family of sixteen is its
spinor).

## What is tested
The ball grammar, declared first: (a/b) V_d, V_d = pi^(d/2)/Gamma(d/2 + 1) the unit d-ball, d = 1..24, a, b in the
structure's integers and the factorials 6!, 7! (modem.numbers.ball_hits). For each mass ratio to the electron (measured,
from memory, passed in): the smallest ball hit within the tolerance and its chance (random targets as in run 2378).
## Predictions
B1. m_p/m_e: 720 V_10 (= 6 pi^5) is a hit of the ball grammar, chance below 5 per cent there.
B2. The ball reading is not general: of the other ratios (n, mu, tau, pi+-, pi0, K+-, W, Z, H) at most one has a ball
    hit with chance below 5 per cent. If two or more do, the ball is a rule of the modem's masses.

## Results (out.txt; modem.numbers ball_volume, ball_hits, ball_chance, proton_electron_ratio; test test_modem)
Ball grammar: 3768 expressions. p: 720 V_10 (size 1, -1.9e-5); its chance in this grammar (0.000) means nothing: the
grammar was built after seeing this hit. B1 HELD only trivially.
n, mu, tau, pi+-, pi0, K+-, W, Z, H: no ball hit at all. B2 HELD: the ball is the proton's alone.
Reading: the proton's mass is the one made by binding (confinement), not by the Higgs; the only ratio that is a
volume is the bound one. The ten is the number of slots where nucleons sit (C(5, 2)), and the whole expression is
    m_p/m_e = 6! V_10 = (5 + 1) pi^5:  one pi for each place of the ring of five, times the places plus one.
In code: modem.numbers.proton_electron_ratio(places = 5). A count match still (1.9e-5, 1 in 60 in the full alphabet).
The neutron is not a ball: in the package it is the proton plus the w seesaw (run 2364), so it should come as 6 pi^5
plus a w-step, not as a ball of its own; untested here.

- Driver removed from the package on 15 Dec, last in commit 1facc051: modem.numbers.ball_chance.
