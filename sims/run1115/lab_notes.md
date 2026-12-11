# Run 1115: the flow with its own rule in time; the balance with what the body writes (2026-11-20; probing)



In the picture of complex time: a body's hand goes round at the rate of its energy E. An offset F of the step
count on a link means the hand arrives turned by E F: the phase of run 1114. A hop that arrives a step late
was held on the link for a step ("momentum is a held bit on a link").

Build (64^3): three offsets F_a(x), on the link from x to x + e_a, each obeying the field's rule in time
   F_a(t+1) + F_a(t-1) = 2 avg F_a(t) + 2 g_F s_a,
read by the body as the phase E0 F_a (forward hop +, backward -), E0 its nominal energy (0.545).
By hand, momentum of body plus flow is kept if
   s_a(x) = E0 x (weight hopping forward across the link at x, less weight hopping back), in that step:
the body's change of momentum is the sum over links of (slope of the phase) x (that net hopping), and the
flow's own momentum changes by minus the sum of s_a x (slope of F_a).
Reading and writing through the same box as in run 1090 (the body on both sublattices). g_F = 0.4, put in.
Bare body otherwise (no table), uniform field 0.02.

## Predictions
R1. Packet with momentum (0.2, 0.3, 0.25), flow growing from nothing, 40 steps: momentum of body plus the
    three offsets constant along y and z to 1e-12; the body's own momentum changes by much more than that.
R2. The net hopping summed over all links along an axis is the body's speed along it: against the law's
    speed averaged over the packet's momenta, within 2%. So what is written is energy x speed.
R3. The offsets laid down point along the body's motion: the three sums of F_a over space are in the
    ratio of the three speeds (within 2%) and grow as the square of the number of steps.

## Results
R1. Held: over 40 steps the body's own momentum changes by 5e-4, 1.1e-3, 9.6e-4 (x, y, z); body plus the three
    offsets is constant to 6e-15 along y and 4e-14 along z. Along x 3e-4: the special axis, as always.
    (The script's printout rounded the body's change to 0; the figures are from the saved results.)
R2. Held: net hopping across all links along x, y, z: 0.4139, 0.5338, 0.4693; the law's speed averaged over
    the packet 0.4134, 0.5356, 0.4693; ratios 1.001, 0.997, 1.000. The body writes energy x speed.
R3. Held: sums of the offsets after 40 steps in the ratio 1 : 1.289 : 1.134 (speeds 1 : 1.296 : 1.135);
    growth from 20 to 40 steps x3.90 (the square would be 4).

## What it means
The flow now has what the field and the count's table have: its own rule in time, a source fixed by the
balance of momentum (energy times the net hopping across the link), and a closed account with the body,
exact along y and z. A moving body lays down offsets along its motion.
Put in: the strength g_F and its sign; the nominal energy E0 in place of a true offset of the step count.
Open: a turning source and a second body dragged by it (the test of part 7); the field reading the
offsets; the weight 4 and the sign against (eq:rule); the flow's own energy (paper III: its free waves
carry negative energy); whole steps.
