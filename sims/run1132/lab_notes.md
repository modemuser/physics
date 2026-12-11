# Run 1132: the steady turning body again: mirror pairs, a lighter body, angular momentum read off the state (2026-11-20; probing)



Changes from run 1131: mass 0.3 (mass angle 0.4 at the bottom of the well); turning and spin about the x
axis (the lattice's doubling is along x only, so momentum along y and z, and with it the going-round about
x, can be read off the state through the box's waves); mirror pairs; the filter started on the branch of
positive energies, four rounds of 40 pairs of steps; a second well.
Read off each state: L = its going-round about x (sum over its four parts of y p_z - z p_y), S_P and S_M = half
the spin about x of its two halves, and J_w = the moment about x of what it writes (energy x net hopping),
also with 1/c^2 at each cell.
Wells: A: U = 0.02 + 0.3 exp(-r^2/2 w^2), w = 7;  B: 0.02 + 0.2 exp(...), w = 9.

## Predictions
R1. Mirror pairs come out equal and opposite in L, S and J_w (1%), with the same energy (1e-4).
R2. Steadier than run 1131: weight per cell moving by under 3% in 20 steps.
R3. (+1, up): L + S_P + S_M = 1.5 within 5%; (0, up): 0.5 within 5%. (If the spin of the M half counts with
    the other sign, S_P - S_M instead; I do not know which.)
R4. J_w is a fixed mix of going-round and spin, J_w = a L + b S over the states of one well; b/a, the number of
    times the spin is counted, is 2 within 15%. With 1/c^2 the same b/a (the weight changes a and b alike).
    Run 1131's 0.4997 says it may be otherwise; I keep 2 as the prediction.

## First pass (mirror1132.py): VOID but for R1
R1. Held: every mirror pair equal and opposite in L, S_P, S_M, J_w, with the same energy to all digits shown.
R2 to R4: void. Two faults of mine.
 (1) The filter was started at energy 0.5. Bound states of this body in well A lie between 0.213 (rest energy at
     the bottom) and 0.294 (outside); the states found have 0.299 to 0.307: not bound. Their weight moves by 9 to
     16% in 20 steps and their going-round is 0.33, 0.05, 0.31, not whole numbers.
 (2) About the x axis the spin is not clean: "(0, up)" came out with S_P + S_M = -0.02. The x axis is special for
     the spin as well as for the momentum.

## Second pass (prediction): about z again, filter started inside the bound range
About z the spin was clean in run 1131. The going-round about z needs the momentum along x, which the
lattice doubles (a state holds p and p + pi along x). Read by splitting each part of the state into the piece
that is smooth along x and the piece that alternates along x (made smooth by taking the alternation out),
and adding the going-round of the two pieces.
R5. Energies between 0.213 and 0.294 (bound); weight per cell moving by under 5% in 20 steps.
R6. (+1, up): L within 10% of 1 and S = S_P + S_M within 10% of 0.5; (0, up): L within 0.05 of 0, S within 10% of 0.5.
R7. J_w with 1/c^2 = a L + b S over the three states of a well, misfit under 10%; b/a = 2 within 20%.

## Second pass: results (bound1132.py). Bound range: well A 0.213 to 0.294; well B the same depth, wider.
   well A (+1, up)    E 0.3044  weight moves 15.1%   L 0.644  S 0.435   J_w 0.962   with 1/c^2 1.195    NOT bound
   well A (0, up)     E 0.2720  2.6%                 L 0.063  S 0.434   J_w 0.452   0.765               bound, steady
   well A (+1, down)  E 0.2845  12.7%                L 0.301  S 0.146   J_w 0.239   0.486               a mixture
   well B (+1, up)    E 0.2896  3.1%                 L 1.024  S 0.426   J_w 1.057   1.616               bound, steady
   well B (0, up)     E 0.2610  6.5%                 L 0.080  S 0.420   J_w 0.385   0.768               bound, nearly steady
   well B (+1, down)  E 0.2741  21.6%                L 0.431  S 0.064   J_w 0.207   0.521               a mixture
   (mirror partners equal and opposite to all digits; S = S_P + S_M)
R5. Half: three of the six kinds are bound and steady (2.6, 3.1, 6.5%); well A's (+1, up) is above the rim,
    and "(+1, down)" is a mixture in both wells (spin and going-round are coupled; it is not one state).
R6. Going-round: 1.024 for the turning state of well B (within 10% of 1: held); 0.06 and 0.08 for the
    states that do not go round (bound 0.05: narrowly failed). Spin read as P^+ sigma P + M^+ sigma M: 0.42 to 0.43,
    15% below one half (failed; the same shortfall as in run 1120, 0.80 of 1: this reading is not quite the spin).
R7. Held: J_w with 1/c^2 = a L + b S fits each well to 1.5%, with a = 0.76, 0.91 and b = 1.65, 1.64; b/a = 2.17
    (well A) and 1.81 (well B). From the two clean states of well B alone: a = 0.887, b = 1.661, b/a = 1.87.
    With the spin taken as a full half instead of the 0.42 read: 1.57.
    Without the 1/c^2 the fits are worse (11 to 13%), and with S_P - S_M they fail (30 to 50%): the two
    halves' spins count with the same sign.
Run 1131's 0.4997 was chance: here the same state gives 0.765 and 0.768.

## What it means
A body bound in a well and going round is steady, has one unit of going-round (1.02) read off the state
itself, and writes a closed circulation. The moment of what it writes, weighed by 1/c^2, is 0.89 times its
going-round plus its spin counted between 1.6 and 1.9 times. The 0.89 is the law's own factor between
energy x speed / c^2 and momentum at this mass angle (about 0.9 by hand). So:
going-round is written once, spin nearly twice, as runs 1119 and 1120 found for free bodies by other routes
(1.7 to 1.95). Three routes, one answer. It is not the once that `static_flow_moment` has.
Not clean: only three states are truly steady; my reading of the spin is 15% short.
