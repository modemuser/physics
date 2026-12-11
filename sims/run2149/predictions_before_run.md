# run2149: predictions, written before run.py was run (7 Dec)

Seen before writing this: the lab notes of runs 2139, 2145, 2148 (their tables), the records, `src/python/physics/engine.py`
(the 'pass' rule: exactly two on a pixel). No computation of this run has been made yet.

Coordinator's (verbatim): "What an observer's reading cannot tell apart is exactly the phase of the ripples: two machine
states give the same reading if and only if they differ in the periodic part. Given only what an observer sees (drift
classes and coarse positions), the outcome of a meeting is not determined. Given the phase as well, it is. The observer's
frequencies reproduce run 2145's firing shares. I do not predict whether those frequencies have the form of a square of an
amplitude."

Mine:
- P1. The drift class sigma IS the period-2 part of the bits (A - B = -15 sigma, run 2139), and f is the steady part. So
  R0 already reads two of the four parts; what R0 and R1 hide is the period-3 and period-5 parts only.
- P2. Fibres of R0 / R1 over roots = the roots with one (sigma, f): sizes 15, 10, 3 for movers (|f| = 1, 3, 5), 30, 15, 5
  for resting |f| = 2, 4, 6, 26 for resting f = 0, 1 for light. I expect several of these classes to hold MORE than one
  ring of the tick (resting f = 0: two rings of 3 and four of 5; resting |f| = 2: two rings; movers |f| = 3: two), so
  "differ only in the phase" will be exact for the single-ring classes and false for the others, where the fibre is
  (which ring) x (phase on it). Guess: the steady line's fractional offset (mean wobble) gives a little of the phase away.
- P3. Bits lost by R0/R1 = log2(class size): 3.9, 3.3, 1.6 (movers), 4.9, 3.9, 2.3, 4.7 (rest), 0 (light). Not log2 60.
  Equal to log2 of the root's own return time (among roots with the same sigma) only in single-ring classes.
- P4. A reading that follows the exact position tick by tick (and the finest radar track) loses nothing of the root: the
  thirty bits fix the root. R3 at one tick: fibre = roots of one kind x the link phase t mod 4.
- P5. Leg 2: at R0 the outcome is undetermined for every class pair with 0 < P(fire) < 1; determined only for
  light head-on (2, -2): always, and for pairs that can never fire. H(outcome | reading + hidden root) = 0. Run 2145's
  shares come back exactly. Whether it fires, and the outgoing (sigma, f), need only the present VALUE of the hidden
  period-3 + period-5 part of each bit; the outgoing kind needs the whole root.
- P6. Leg 3: the map on firing pairs is an involution, so a bijection. With pixels visible tick by tick the hidden root
  is learnt within about one day (30 ticks). With classes and firings only (no positions) I guess it is NOT learnt in
  full: a sizeable share of hidden states stay together for good. The visible record alone is not a deterministic
  process until then.
- P7. Leg 4: P(fire | classes) = p+_a p-_b + p-_a p+_b = (omega_a omega_b - m_a m_b)/2 with omega the share of ticks with
  a bit +-1 and m the mean bit: a sum of products of independent shares, a form of signature (1,1) and rank 2 in
  (omega, m); not a square of a sum; not cos^2 beyond trivial values. At class level only the steady and period-2 parts
  enter (through m); for one fixed pair at a common phase the period-3 and period-5 parts enter through
  <P_3 a, P_3 b> and <P_5 a, P_5 b>. Denominators: divisors of 15^2 or 30^2 at class level.
