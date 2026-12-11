# Run 1172: Fresnel's dragging from waiting at bits that move



## By hand, before the run
Run 1171 failed with paper one's hop, which spreads. Try it where things go at one cell a tick
(the adopted reading of light: an unbroken run), in one direction.
 - A thing goes one cell a tick. Where it meets what slows it, it waits w ticks. At rest its
   speed is c = 1/(1 + rho w), rho the share of cells that hold what slows it.
 - Let what slows it move at V (the pattern round a moving body moves with the body). Two things
   happen, and nothing else is put in: the thing meets fewer of them, by 1 - V; and while it
   waits it is carried at V.
 - By hand, exactly, for this rule:  speed = V + (1 - V) c / (c + (1 - c)(1 - V)).
   To first order in V that is c + V (1 - c^2): Fresnel's share, the same as Einstein's flow
   round a moving body (run 1171). No relativity is used; only "one cell a tick" and "it waits".
 - Far from a body 1 - (N/L)^2 = 8u = 4U: the flow's weight of four, which the papers had only
   from asking for no preferred frame, is this share for a weak field.

## Set-up
One line of 4000 cells closed on itself. A fixed random set of cells, share rho, is marked in a
pattern that shifts one cell with the chance V a tick. A thing steps one cell a tick; landing on
a marked cell it waits w = 4 ticks and is shifted with the pattern. 4e6 ticks, speeds c = 0.5
(rho = 0.25) and c = 0.8 (rho = 0.0625), V = 0, 0.02, 0.05, 0.1.

## Predictions
 F1  At V = 0 the speed is c to 1%.
 F2  The speed is the formula above to 1% of (speed - c) or the scatter, whichever is larger.
 F3  (speed - c)/V at V = 0.02 is 1 - c^2 within 5%: 0.75 and 0.36.

## Results (after two fixes of the set-up: one pattern with the exact share for all V; a thing
## that has just waited does not wait again on the cell it is still on when the pattern moves with it)
 F1  HELD. 0.50000, 0.80000.
 F2  HELD. Largest departure from the formula 6e-5.
 F3  HELD. 0.7492 (0.750) and 0.3553 (0.360) at V = 0.02; at V = 0.1 0.737 and 0.347 (the second order).
The first version gave speeds 2% off and shares of the wrong size; both were my set-up, not the rule.
Lean: waiting_gives_fresnel, four_is_fresnel.
Limits: one direction; first order; what is waited at is a marked pattern, not yet a cell's bits;
the wait is put in, not derived as N/L.
