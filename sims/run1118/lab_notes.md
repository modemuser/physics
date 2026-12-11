# Run 1118: is the flow's 4 forced? (2026-11-20)



Two routes.
(1) Lean, already there in other words: `PPN.ppn_eq_iff`: with a retarded potential and a flow that enters
    g_0j with weight vec, the preferred-frame parameter is alpha_1 = -8 - 2 vec. New corollary
    `flow_weight_forced`: alpha_1 = 0 exactly when vec = -4. So the 4 is forced by asking that no frame be
    singled out. (Bookkeeping algebra from the potentials; the potentials are read off by hand.)
(2) From the lattice's own law, by hand and numbers. Light in a field U goes at c = N/L. If the field moves
    past at speed v, light must be carried along by (1 - c^2) v, or the field's rest frame could be told
    from the lattice's (the rule for adding speeds, first order in v). On the lattice an offset F carries
    light along by -c^2 F (from E = law(p - E F): E = c p / (1 + c F)). A source moving at v lays
    F = (g_F/g) U v beside its U. So no frame is singled out iff
          g_F / g = -(1 - c^2) / (c^2 U).
    With (N/L)^2 = 1 - 4U + ... this is -4 at a weak field: the clock's 2 and the ruler's 2.

## Prediction
E1. -(1 - c^2)/(c^2 U) with the lattice's own N/L: -4 to 1% at U = 0.002, and approaching -4 in proportion
    to U; at U = 0.02 a few per cent away (that difference is of second order, field times flow: the
    pair's part of the flow, where paper III has g_0i = -4 F (1 + c U)).

## Results
Lean: `Physics/FlowWeight.lean` checks: `flow_weight_forced` (alpha_1 = 0 iff vec = -4) and
`flow_weight_only_alpha1` (the weight moves alpha_1 and nothing else among gamma, beta, alpha_2).
E1. Held. Weight wanted, from the lattice's N/L:
       U = 0.2: -5.94;  0.02: -4.154;  0.002: -4.0150;  0.0002: -4.00150;  0.00002: -4.00015.
    It tends to -4, the departure being -7.5 U. An offset carries light along by -c^2 F (checked from the
    law: -0.9224 at U = 0.02 against -c^2 = -0.9233, the difference from the finite F and p used).
    Read as the drag itself, weight x c^2 = -4 (1 - 2.1 U): beside paper III's g_0i = -4 F (1 + c U) with
    c = -2 for the pair term. Close; second order, and my argument is first order in v only. Not pursued.

## What it means
The 4 is forced, at a weak field, by asking that the lattice's frame cannot be told from a moving field's:
in Lean as the vanishing of alpha_1, and from the lattice's own clock and ruler as the amount a moving
field must carry light along. It is the clock's 2 and the ruler's 2, as (eq:rule) says. What is NOT forced
by the lattice itself: that no frame be singled out. That is asked for, as momentum was.
