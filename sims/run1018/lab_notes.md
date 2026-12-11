# Run 1018: what stops the ripple (2026-11-17)

Our hunch: there is a limit, related to the field, to what can be taken back or given.. A feedback
loop that regulates itself until it hits a limit.

Worked through before any run.

1. Why the ripple grows (run 1017): the swing part of the amount depends on the field at the site. A small
   change dU changes the amount by (-1)^t kappa dU, and that pumps the waves of period four. The sign of the
   dependence does not matter (the growth depends on kappa squared). So a limit that is itself a function of
   the field at the site would pump as well. A limit stops the ripple only by its size: the ripple grows until
   the limit is reached and can grow no further.

2. The hunch read literally, as two limits.
   - Taking back turns bits at the site into ticks. The site can give only what it has above flat: the amount
     taken is cut so that the field at the site does not go below flat.
   - What the body took at one step it carries to the next; it can give back only that, plus the clock part.
     ("the bag")
   Expected: the ripple grows as before until it reaches the first limit, and then stays, with a size of the
   order of the field itself. That bounds it; it does not remove it.

3. The hunch read through the model. In the rule of the papers a site has nothing but what arrives: its new
   value is twice the mean of its eight neighbours minus its old value, and a matter site converts a share of
   that mean. So what a site can give is a share of what arrives. Carried over to the body: let the body read
   the field that arrives at its site, the mean over the eight neighbours, V = avg U, in place of the field at
   the site, both for its flip angle and for its amount.
   - The waves of period four are exactly the waves whose mean over the eight neighbours is zero
     (cos omega = cos k_x cos k_y cos k_z = 0). A body that reads the arriving field does not see them, so it
     cannot pump them. For kappa the same at every site every wave then obeys
     a(t+1) + a(t-1) = 2 c (1 + kappa (-1)^t) a(t) with c the wave's factor under avg, and
     a(t+1)^2 / (1 + kappa s) + a(t)^2 / (1 - kappa s) - 2 c a(t+1) a(t)   (s = (-1)^t)
     is conserved and positive for |kappa| < 1: nothing grows.
   - Momentum: the flip changes the body's momentum by -sum theta'(V) o DV. The field's momentum counted as
     -(1/2g) sum U(t+1) D avg U(t) changes by -sum s D avg U(t) in a step. So with s = -theta'(V) o the sum is
     kept exactly again, with the field's part counted through the mean.
   - The body still takes back and gives in turn; that is not removed.

`reads1018.py`.
  cap        the body held fixed (as run 1017), lone, with the two limits of point 2; no seed, 150 steps
  arriving   the body held fixed, reading V = avg U; the ripple of run 1017 put in at step 92
  walk       the walk of run 1017 reading V; the same ripple
  momentum   two unequal bodies as in runs 1014/1015 (clock and ruler), reading V; both counts

Predictions, written before the run.
D1. cap (g = m = 0.3, sigma = 6 and 8): the ripple grows and then stops growing; from then on the field at the
    centre keeps a ripple of 0.3 to 1 times the smooth field. It does not die down.
D2. arriving, body held fixed (sigma = 6, 8, 12): the ripple does not grow; its rate is within 0.005 per step
    of the rate without any taking back (-0.013, -0.0065, -0.0014).
D3. arriving, the walk: the ripple does not grow (rate below +0.005; it was +0.046).
D4. arriving, momentum: with the field's part counted through the mean the total is constant to 1e-12 of a
    body's gain; with the count of run 1015 it is off by more than 1e-4.
D5. arriving: the mean amount of a lone body held fixed is still above its mass (the swing still acts back),
    within 20% of the values of run 1017 (2.60, 2.38, 2.05 at sigma = 6, 8, 12).

Results (`res_cap.json` is not kept: see below; `res_arriving.json`, `res_walk.json`, `res_momentum.json`).

cap (the two limits of point 2). D1 failed, and badly. The field at the centre did not settle into a bounded
ripple: by steps 92 to 110 it swung between -0.39 and +0.39 (smooth field before: 0.006), later between -400
and +240, and the amounts ran to thousands of times the mass. Two reasons, both of which I should have seen.
- A limit on the taking does not keep the field above flat. Once a ripple of period four is there it swings by
  itself: the rule gives a(t+2) = -a(t) for such a wave, with no taking at all. So the field at a site goes
  below flat through the rule, not through the body.
- Near flat the rule asks for an amount without bound (theta' goes as 1/sqrt(U)), so wherever the field read is
  close to flat the body takes everything the limit allows, at every such step. The limit then sets the size of
  the pumping, and that size is the whole of what is there.
This is one way of writing the two limits into the rule, with the body held fixed. It does not show that no
limit can work. It shows that a limit which acts only at flat comes too late.

arriving (the body reads V = avg U), the body held fixed, 192^3. Ripple per step:
  sigma    no taking back    reading the field at the site    reading the arriving field
   6        -0.0130            +0.0662                          -0.0115
   8        -0.0065            +0.0770                          -0.0063
  12        -0.0014            +0.0493                          -0.0029
D2 held: with the arriving field the ripple shrinks as fast as without any taking back (within 0.002).
Reading the field at the site, the sigma = 6 run reached flat at step 163; reading the arriving field it ran to
the end (step 174).
D5 held: mean amount over mass 2.60, 2.40, 2.15, the same as with the field at the site. The body still takes
back and gives in turn, and the swing still acts back on it.

walk (the walk of run 1017, one body). Ripple per step: reading the field at the site +0.0464 (as run 1017);
reading the arriving field -0.0069 (run 1017 without any taking back: -0.0073). D3 held.

momentum (two unequal bodies as in runs 1014 and 1015, the bodies reading the arriving field). Largest change
of the total over a body's gain:
  clock    field counted through the mean 3.2e-13      counted as in run 1015  2.5e-4
  ruler                                   2.6e-13                              6.9e-4
D4 held. The bodies gain the same as before (5.59e-3 and 7.12e-3 against 5.60e-3 and 7.15e-3).

Lean. `Momentum.field_mom_arriving`, `loop_momentum_arriving`: the sum of momenta is kept when the bodies read
avg U, with the field's part -(1/2g) I(U(t+1) d(avg U(t))). `Swing.arriving_energy`, `arriving_bounded`: for
kappa the same at every site and below one, every wave conserves a positive form and stays bounded; no wave
grows. (Not proven: the same for a kappa that differs from site to site, as under a body. The runs cover that.)

A remark for later. The rule in time keeps two halves of the lattice apart: the even sites at even steps with
the odd sites at odd steps, and the other half (`Tick.parity_closed`). A body that reads the field at its site
reads the other half than the one it writes into, so the two halves talk through matter. A body that reads the
arriving field reads and writes the same half: the joined system then falls into two that never meet.

Summary of run 1018.
- Our hunch in its literal form (take no more than the site has above flat; give no more than was taken) did
  not bound the ripple in my run: it blew up. A limit that acts only at flat comes too late.
- The hunch read through the model's own rule, a site has only what arrives, does stop it: if the body reads
  the mean of the field over its eight neighbours in place of the field at its site, the waves of period four
  are invisible to it (their mean over the eight neighbours is zero) and are not pumped. Measured with the body
  held fixed and with the walk; proven for a uniform swing strength.
- Momentum is still kept exactly (3e-13), with the field's part counted through the mean.
- Predictions: D2, D3, D4, D5 held; D1 failed.

We, after reading the above: put the arriving field into paper II. And: how can the ripple go below flat? Could flat be a floor, so that the field can only be at or above it?

What flat is, in the model: equal shares, half ticks and half bits (U = 2(omega - alpha) = 0). Below flat is
more ticks than bits, which the counts allow. "Broke" would be no bits at all (U = -2) or no ticks at all
(U = +2, the horizon of paper I). So the ripple going below flat is not a debt. What stops at flat is the
carrier of the ruler: below flat the clock over the ruler is above one, light faster than a site per step.
And the rule in time is linear: a wave in empty space swings to both sides of flat.

Still, as a test of the suggestion (`reads1018.py floor`): the body held fixed and reading the field at its
site, the two limits of the cap run, and in addition every new value of the field below flat is set to flat.
Prediction, before the run.
D6. The field at the centre stays bounded (between flat and ten times the smooth field before the ripple), and
    a ripple of 0.3 to 2 times the smooth field stays for good. It does not die down.

Result, floor. D6 failed: the field did not stay bounded. With every value below flat set to flat (and the two
limits), the field at the centre ran between 0 and 2800 in steps 92 to 110 (smooth field before: 0.006) and
to 1e12 by the end, at both widths. Worse than without the floor. Cutting off the troughs of a wave is not
neutral under a rule that takes "twice the mean minus the old value": what is cut off is added, and the rule
passes it on. So in these runs a floor at flat is not what limits the ripple; with the body reading the
arriving field no limit is needed.
Both limit runs (`cap`, `floor`) are one way each of writing the idea into the rule, with the body held fixed.
Their result files are not kept; the numbers are above.

Put the arriving field into paper II. Done: the rule for the body in section 7 is now that it
reads avg U; the runs with the field at the site stay, named as such.
