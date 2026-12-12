# Run 2327: why the observer reads the walk at a quarter turn
The aim: law_the_thread (borrowed): U(z) = exp(-zH), read by the machine at theta = 0 (the count settles) and by the
observer at theta = pi/2 (tau = i t, Schroedinger); to_find 'why the observer sits at a quarter turn'.
## Searched
registry 'quarter turn wick', 'unitary norm kept time', 'one i walkers', 'imaginary time real time observer' (none);
'one shared i': CRY-857 (put in: one i for all walkers), CRY-1043 (the lifted tick's own complex unit J = A(-A^2)^(-1/2)
is i sign(sin 2 pi k/60) on mode k, zero on 18 singular directions), CRY-875 (Lean: the quarter turn of time J is unique
on the light band); 'no complex structure': CRY-692 (no quarter turn commutes with the tick in the classes searched).
Code: quantum.thread (says it does not show why a quarter turn). New here: the angle asked of the framework.
## Put in
- The observer keeps the total: what is read sums to the same at every step (the first premise read on the observer's
  side), with the total the sum of squares (the Born rule, still borrowed; the next run).
## Predicted
Q1. d/dtau ||exp(-tau e^{i theta} H) psi||^2 = -2 cos(theta) <psi|H|psi> at tau = 0, so U keeps every total iff
    cos theta = 0: theta = +-pi/2, the quarter turn, and nothing else (theta = 0 settles, theta = pi blows up).
    Checked on the atom's own H (matter.atom / thread) on a grid of angles.
Q2. The machine's own step keeps the total too: the lifted tick S (240 x 240, order 30) is orthogonal, so on its
    modes it is exp(Omega) with Omega real and skew; Omega = J |Omega| with J^2 = -1 off the modes S fixes or reverses;
    with H = i Omega/(one tick) Hermitian, S = exp(-i H): the tick is read at the quarter turn, and J is CRY-1043's.
Q3. The two signs, +pi/2 and -pi/2, are the tick and its inverse (time's direction, the T flip of CRY-NEW-20).
## Results (quantum.thread: total_rate, angles_that_keep_the_total, tick_generator; tests in test_thread.py)
- Q1 HELD: on the atom's net (test_thread's own) of 24 angles only theta = pi/2 and 3 pi/2 keep the total of a random
  state (to 1e-9); the rate -2 cos(theta) <H> is -12604.6 at 0 (the count settles), 0 at pi/2, +12604.6 at pi.
- Q2 HELD: the lifted tick S is orthogonal (S S^T = 1, error 0); S = exp(-i H) with H Hermitian to 3e-15; every
  eigenvalue of H is a whole multiple of 2 pi/30 (from -15 to 15), to 6e-14.
- Q3 HELD: the inverse tick is exp(+i H) (3e-15): the two quarter turns are the two directions of time.
## The answer
The observer reads at a quarter turn because it is the only reading of the one complex time that keeps what is read
summing to the same: the machine's count (theta = 0) settles, the half turn grows; the machine's own step, an orthogonal
tick, is already of that kind, exp(-i H). The quarter turn is found given the total is the sum of squares, which is the
Born rule (still borrowed): the two are one question now.
- Ledger: law_the_thread from borrowed to found, resting on law_born_rule; borrowed 6 -> 5, found 4 -> 5.
## Open
- The Born rule (next). Which of the two quarter turns is ours: the direction of time (the tick or its inverse).
