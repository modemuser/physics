# Run 1049: the quaternion step joined to its own field (2026-11-18; boxes W39, W40)

Yes, the joined runs. These are the tests the adopted step had to pass (runs 1022 to 1024): momentum of
bodies and field together, a lone body, a fall with and without the body's own field, two bodies.

The step (run 1041): Q on the two amplitudes of every link, each four turned by itself, counted from the other
end. Joined (`joined1049.py`): the body reads the arriving field V = the mean of U over the eight neighbours;
the value on a link is the mean of V at its two ends; the amount of a link goes half to each end; the field
obeys U(t+1) + U(t-1) = 2 V + 2 g s. Grid 48^3, period 48; a uniform field of 0.02 under everything; packets
4 sites wide built from the travelling waves (7% of their weight in the mode k = 0); coupling g = 1; 50 steps.
Worked out before the run: Q is a product of turns of separate pairs, each depending on the field through its
link value only, and the other two parts of the step do not depend on place. So the body's momentum (mean
wave number) changes in one step by exactly the sum over links of (amount of the link) x (slope of its link
value), and the field's momentum, -(1/2g) sum of U(t+1) x slope of V(t), by minus the sum over sites of
(amount at the site) x (slope of V). With half of each link's amount at each end these cancel.

Predictions.
J1. Two bodies at rest, masses 0.3 and 0.6, 14 sites apart: the total momentum is constant to 1e-9 of the
    momentum that moves between them; each body gains momentum towards the other.
J2. A lone body (mass 0.3): what it writes per step, with its own field, over what the same step writes with
    no field of its own (g = 0): within 2% of one. (Adopted step: 0.985 in three dimensions.)
J3. Fall: a field from outside with a slope of 1e-4 per site. Gain of momentum over 50 steps with the body's
    own field over without: within 3% of one. And the gain without its own field equals the sum of
    (amount x slope) to 1e-12.
J4. Share of negative amounts at single sites in the lone run: about 0.1% (as in run 1041 at this field), and
    not growing over the 50 steps by more than a factor of 3.

Results (`joined1049.py`, `fall1049.py`, `self1049.py`).
J1 held: two bodies gain +5.66e-3 and -5.51e-3 in 50 steps, towards each other; the total with the field
   swings by 4.4e-14, 8e-12 of what moved; per step the gain equals the sum of amount x slope to 2e-14.
J2: as I phrased it (against the same step with no field of its own) it failed at late steps: 0.4737 against
   0.4890 at step 49, 3.1% less. That comparison is not fair: its own field raises the field the body reads
   from 0.020 to 0.030. Against the forced amount at the field it reads (the law, averaged over the packet):
   1.000, 1.001, 0.991, 0.988 at steps 0, 10, 25, 49. Within 1.3%.
J4 held: the share of negative amounts is 0.10% at step 0, 0.004% at step 10 and zero later, the same with
   and without its own field (the packet spreads).
J3: first version (50 steps) is void. Two mistakes of mine: (a) the packet spreads to the edge of the ramp,
   where the field from outside jumps (weight near the edge 2% by step 30): the mistake recorded in my notes on
   packets, made again; (b) I compared the gain with amount x 1e-4 instead of amount x the slope of the field
   read. With the right slope the step-by-step identity holds to 4e-11 (10 steps).
   And the packet "at rest" was not at rest: the reference vector I project from had a part along x, which
   gives it a momentum of -0.0089; a body that moves gains momentum from its own field (+2.5e-5 in 10 steps).
   With reference vectors that have no direction in them the momentum is zero to 1e-17 and a lone body gains
   nothing (1e-14). Fall over 10 steps, with its own field over without:
        packets with no direction: 0.9838, 0.9838;  packets with -+ 0.2 e_x, after taking off what the lone
        body gains: 0.9838, 0.9838.
   So: with its own field the body gains 1.6% less momentum. (The adopted step: 0.985 to 0.987, run 1022.)
   The same slanted packet was used in run 1041; its totals and site patterns were for a packet with a
   momentum of 0.009, not at rest. Not rerun.

Summary. Joined to its own field, the quaternion step passes what the adopted step passed: the momentum of
bodies and field is kept to rounding; a lone body writes the forced amount at the field it reads to about 1%;
with its own field it falls 1.6% less; single sites do not take back more once joined. It does this with the
same angle at every step. What it has not got: spin; the body's law (it has sqrt(ccc^2 + sss^2)); anything in
Lean for the step on the lattice (sizes, the momentum identity); a field with a slope over more than 10 steps;
a field flatter than 0.02 joined.
Predictions: J1, J4 held; J2 failed as phrased, holds against the right reference; J3 void, redone: 0.984,
inside the 3% I allowed.
