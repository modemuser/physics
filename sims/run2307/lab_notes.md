# Run 2307: the march in the boost plane
Asked (12 Dec) to go on (after run 2306: depth must come from the march, F frames a day along the arrow).
Searched: runs 2303-2306; CRY-056 (a day sends (alpha, n) to (alpha, n - f) on E9's stack: the vector alpha + n delta
moves by -f delta); CRY-781 (from E10 up the turn is a boost).
Two pictures of a body's day, both built here:
 (A) E9's march carried into E_n: x_D = x_0 - F D delta (delta = a_9 + theta = -n_1, the first frame reversed);
     counts are linear, so Q(x_D) = Q(x_0) - F D Q(delta), E likewise.
 (B) E_n's own day: x_D = T_n^(30 D) x_0: Q -> lambda^(30D) Q, E -> lambda^(-30D) E.
An observer is a body carried by its four frames: x_0 = w + sum of its roots (w = n_1 + ... + n_4, time-like).
Predictions: (A) the depth tends to the depth of the frame -F delta points along: for F > 0 to depth(n_1) = y0 + (1/2)
ln lambda (0.557 at E12 standard order; 0.389 + 0.116 = 0.505 in the tick's order), shallow, and saturating; for F < 0
the counts turn negative (the march runs against the frame's arrow) after about Q(x_0)/(|F| Q(n_1)) days.
(B) the depth grows by 30 ln lambda a day (6.96 at E12) for every body alike while both counts stay positive.

## Results (`out.txt`; E12, tick order)
- Built (observer.embed, body_vector, march, day_turns).
- (A) held for F = 0 (frames, proton, the now: depth constant) and for F > 0: the positron-like root (F = +6) goes
  0.185, 0.377, 0.447, 0.485, 0.503, 0.505 over 0..1e4 days, to the depth of frame n_1 (0.5048): shallow and
  saturating. F < 0 (the e root as listed, hydrogen): both counts turn negative within one day: the march runs against
  the frames' arrow and the body's vector points into the past cone.
- (B) held: +30 ln lambda = 6.96 a day for every body alike (y0 + 30 D ln lambda exactly, run 2303); the day-3 numbers
  in out.txt are float loss under lambda^(+-90), not physics.
- Slip: the 'electron' of runs 2306-2307 is the root listed as -e at copy -1; the label e at copy 1 is used from run 2308
  on. Counts are the same, the sign of the drift is opposite.
## Reading the two together
E9's march gives each body its own drift but no depth beyond a frame's; E_n's day gives depth to all alike. The body-
dependent part is the drift F (noted after this run: heavier families cannot be held, they drift away; hydrogen's drift
like Brownian motion): run 2308.
