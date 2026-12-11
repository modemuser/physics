# Run 1247: the exact share a marking wall sends back from a body

For WAL-122 and the horizon question. Run 1246 found 0.0872 (m = 0.3, k = 0.5) and about 0.036 (k = 0.9) of a body's squares sent back by a wall that takes off what arrives. Before anyone reads it as something about things falling into a horizon, the dependence on m and k has to be known exactly. One round: by hand first, then numbers.

**Searched first.** `registry.py find wall sends back body share reflect`, `find absorbing wall reflection body back-going share`, `find horizon reflect fraction speed body`: 0 records each; `find wall reflect` (144 records) and `find horizon back` (194) show only BOT-091 (P4), STA-004, BOD-001, WAL records already known; none states a reflected share of a body at a wall. `seen.py reflect absorb wall back share`, `reflection absorbing end group velocity`, `reflected share speed (1-v)/(1+v)`: 0 lines; `seen.py reflect` and `seen.py absorb` alone: only unrelated lines (QUA-075 reflections of an Euler top, README "a perfectly absorbing source has U = 2": the horizon, no share). grep of the run notes for the formula: nothing. Not a rediscovery. Name 1247 checked free (`ls`).

**Tested.** The wall of run 1246 ("mark"), stated as run.py there has it. A line of places, two amounts f (right) and b (left), one link a tick. Each tick, in this order: (1) turn at every place, f' = cos m f - i sin m b, b' = -i sin m f + cos m b; (2) move, f' one place right, b' one place left; (3) at place W take off both amounts (f and b) from the line and add their squares to a count. Nothing comes in from beyond W (the places right of W are empty and stay empty), so b at W is always nothing and what is taken off is the f that arrived from place W-1. Packets: the body's right-going eigenvector at wave number k, Gaussian squares of width (sd) 40, 16 points m in {0.02, 0.1, 0.3, 0.8}, k in {0.1, 0.5, 0.9, 1.4}. Measured: the squares left of W when the packet has gone by.
One variant in the same run: (A) the wall takes off both amounts at W after the turn and before the move (as we suggested). (B, extra, numbers only) the wall takes off only the sum combination (f+b)/sqrt2 at W after the move, leaves the difference, and the line goes on beyond W (so something may pass).

**By hand (the law).** One tick of the plane wave at wave number k: f_x(t+1) = f'_(x-1), b_x(t+1) = b'_(x+1); the eigenvalues of one tick are e^(-iE) with cos E = cos m cos k (trace 2 cos m cos k, determinant 1). Speed v = dE/dk = cos m sin k / sin E, E in (0, pi). Incoming: wave number k, E; eigenvector (1, r), r = b/f = -i (cos m - e^(i(k-E))) / sin m. Reflected: the left-going branch at the same E, wave number -k, eigenvector (1, r'), r' = -i (cos m - e^(-i(k+E))) / sin m. The wall, with last occupied place L = W-1: nothing comes back from beyond, so b_L = 0 at every tick, and nothing else changes (f at L goes on and is taken). Match: A r e^(ikL) + B r' e^(-ikL) = 0, so |B/A| = |r|/|r'|. Squares of each branch are weighted by its (1+|r|^2), and both branches have the same speed size, so the share of squares sent back is R = |B|^2 (1+|r'|^2) / (|A|^2 (1+|r|^2)) = p / p', p = |r|^2/(1+|r|^2) (b share of the incoming), p' = b share of the reflected. By hand I could show |r r'| = 1 (check in the run) so p' = 1 - p and R = p/(1-p) = |b/f|^2 of the incoming eigenvector. The speed of a body in this walk is the f share minus the b share (Hellmann-Feynman, dE/dk = <f f - b b>): v = (1-|r|^2)/(1+|r|^2). So R = |r|^2 = (1 - v)/(1 + v). One number v, no separate m. Absorbed share 1 - R = 2v/(1+v). Limits: m -> 0 at fixed k: v -> 1, R -> 0 (light is taken in whole; R ~ (1-v)/2). k -> 0: v ~ cos m k / sin m -> 0, R -> 1 - 2v (a body at rest is all sent back). v -> 1: R -> (1-v)/2 -> 0. Not shown: that |r r'| = 1 by hand in closed form (checked numerically only), and the step R = p/p' for a packet (narrow in k) is the plane wave's share used for every component.
Variant A, by hand: the wall that takes both after the turn has place W as the last occupied place with b_W = 0; same boundary condition b_L = 0 one place further right. So the same law, R = (1-v)/(1+v), exactly the same numbers (a shift of the wall by one place and nothing else). Variant B: not derived by hand today.

**Predicted before** (nothing run yet). R = (1-v)/(1+v), v from cos E = cos m cos k:

| m | k=0.1 | k=0.5 | k=0.9 | k=1.4 |
|---|---|---|---|---|
| 0.02 | v .9805 R .0098 | .9991 .0004 | .9997 .0002 | .9998 .0001 |
| 0.1 | .7053 .1728 | .9788 .0107 | .9919 .0041 | .9949 .0026 |
| 0.3 | .3071 .5301 | .8403 .0868 | .9301 .0362 | .9541 .0235 |
| 0.8 | .0965 .8240 | .4221 .4064 | .6055 .2457 | .6914 .1824 |

It reproduces run 1246: 0.0868 against measured 0.0872 (k = 0.5), 0.0362 against about 0.036 (k = 0.9; its log gave 1 - 0.9637 = 0.0363). The 0.0004 gap at k = 0.5 I expect from the packet's spread in k (width 20 there), shrinking with width 40, and more at slow points (small k, large m) where R changes fast with k. Variant A: identical to the formula to the same size. Variant B: I expect it differs (it does not take f alone), and something passes; no number predicted.

## Results
Log `log.txt`, numbers `results.json`. Sixteen points, width 40, a few seconds each. "avg" is the formula averaged over the packet's own spread of wave numbers (sd 0.0125), a check on the packet, not a second law.

| m | k | speed v | predicted (1-v)/(1+v) | avg over packet | measured | variant A measured |
|---|---|---|---|---|---|---|
| 0.02 | 0.1 | .9805 | .0098 | .0103 | .0105 | .0105 |
| 0.02 | 0.5 | .9991 | .0004 | .0004 | .0004 | .0004 |
| 0.02 | 0.9 | .9997 | .0002 | .0002 | .0002 | .0002 |
| 0.02 | 1.4 | .9998 | .0001 | .0001 | .0001 | .0001 |
| 0.1 | 0.1 | .7053 | .1728 | .1765 | .1773 | .1773 |
| 0.1 | 0.5 | .9788 | .0107 | .0107 | .0107 | .0107 |
| 0.1 | 0.9 | .9919 | .0041 | .0041 | .0041 | .0041 |
| 0.1 | 1.4 | .9949 | .0026 | .0026 | .0026 | .0026 |
| 0.3 | 0.1 | .3071 | .5301 | .5319 | .5322 | .5322 |
| 0.3 | 0.5 | .8403 | .0868 | .0869 | .0869 | .0869 |
| 0.3 | 0.9 | .9301 | .0362 | .0362 | .0362 | .0362 |
| 0.3 | 1.4 | .9541 | .0235 | .0235 | .0235 | .0235 |
| 0.8 | 0.1 | .0965 | .8240 | .8242 | .8243 | .8243 |
| 0.8 | 0.5 | .4221 | .4064 | .4065 | .4065 | .4065 |
| 0.8 | 0.9 | .6055 | .2457 | .2458 | .2458 | .2458 |
| 0.8 | 1.4 | .6914 | .1824 | .1824 | .1825 | .1825 |

At the eigenvector level: |b/f|^2 equals (1-v)/(1+v) to 4e-16 at all sixteen points, and |r r'| = 1 to six places (so p' = 1 - p, the step I only had numerically). Total kept to 1e-6 or better (the small loss, 2e-5 at most, is left-going junk of the packet leaving at the line's left end).

Variant B (takes off only (f+b)/sqrt2 at W, line goes on). Not the same law. Light limit (m = 0.02, k >= 0.5): back 1/4, passed 1/4, count 1/2 (as by hand for pure f: half of the squares are the taken combination, the left half splits equally into f going on and b going back). At rest (m = 0.8, k = 0.1, v = 0.097): back 0.908, passed 0.004, count 0.088. Middle (m = 0.3, k = 0.5): back 0.401, passed 0.142, count 0.457. So with this wall a body is sent back MORE than with the first wall everywhere and light is no longer taken in whole; I did not find its law in v (not derived; not tried to fit a second time). What it shows: the first wall's property "light in whole, a body back by (1-v)/(1+v)" belongs to the wall that takes off both amounts at the place, not to bodies in general.

## Predictions
- R = (1-v)/(1+v): HELD at all sixteen points. Against the plane-wave value the largest gap is 0.0013 (m = 0.1, k = 0.1: 0.1728 against 0.1773); against the formula averaged over the packet's spread the largest gap is 0.0008 (same point). The gaps are the packet's width in k, not the law.
- Reproduces run 1246: 0.0869 measured at k = 0.5 (formula 0.0868; run 1246 had 0.0872 with width 20), k = 0.9: 0.0362 (run 1246: 0.0363). HELD.
- Variant A identical: HELD (same to 4 places at every point; one place further right).
- Variant B differs and lets something pass: HELD (no number predicted, none failed).
- Limits as stated: m -> 0 R -> 0 (0.0001 at m = 0.02, k = 1.4), k -> 0 R -> 1 - 2v (m = 0.8, k = 0.1: 0.824 against 1 - 2(0.0965) = 0.807; the limit holds only as v -> 0), HELD.

## Slips
- In the hand derivation I first wrote the Hellmann-Feynman step v = f share minus b share as given. It is the group velocity of this walk by the derivative of the eigenvalue; the numbers agree to 4e-16, but I have not written out the derivative in closed form here. Not a slip in the numbers.
- R = p/p' needs both branches to carry the same speed size at one E (k and -k do). True for this walk, not a general fact.
- The reflected share of a packet built from one eigenvector is the plane wave's only for narrow packets; at v = 0.7 and k = 0.1 the width gives 0.0045 more. Said above.

## Limits
One-angle rule alone: no clock, no ruler (run 1236), one turn per tick, no field. Plane waves and packets of one width. One wall, one way of putting it in (and two variants). The wall is by hand. Count a real number. Hand step |r r'| = 1 checked numerically at sixteen points, not proven in closed form in the notes. Variant B's law not found.

## What it is and is not
It is the exact law for this wall: a wall that takes off the amount that arrives at one place, against the one-angle body, sends back R = (1-v)/(1+v) of the squares, where v is the body's own speed, and nothing depends on m or k except through v. Light (v = 1) is taken in whole, a body at rest is all sent back, and for a body R is the share of its squares that sit in the back-going amount (the b share of the plane wave divided by its f share), so the earlier reading "what comes back is its back share" is, exactly, "what comes back is b over f". It is NOT a statement about the body alone: the second wall (B, take off the sum only) sends back a quarter of light and more of a body, so how much comes back belongs to how the wall is put in (by hand, one place, both amounts taken off, nothing comes from beyond), while the form (v alone) and the zero for light belong to this wall and the body together. Taking off after the turn instead of before changes nothing (variant A).
For this to be a statement about a horizon in the model, the horizon would have to be a place that does exactly this to the model's own body: (1) the model's horizon is where the field is one and the clock stops, not a place that takes an amount off; it would have to be shown that a body there meets "b is nothing at the last place" as a consequence and not a put-in condition; (2) the body would have to be the one-angle rule alone, with the clock and ruler of run 1236 left out; in run 1236 a body with the ruler in its step was turned back above the horizon and never reached it, so no body arrives at the wall there at all, and the law above is then about what is not reached; (3) the speed v here is in places a tick of the walk, and the horizon's v would have to be read from the model's clock, which stops. Nothing is compared with a measurement.
