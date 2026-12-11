# Run 1059: hop coins read from the box (19 Nov 2026)

Why: the bridge from paper I (the floor) to paper II (one node). Paper II puts in the hop: every axis is a fair
coin at every step. The wall of paper I supplies coins. At one time a coin read from a cell of a fair box is fair
(`uniform_stays`). Open: are the coins of one walker fair from step to step, so that the walker spreads like the
walk of paper II?

Setup: Critters box on an L x L torus (n = L^2 cells), fair start, 16384 boxes. A walker's coin at step t is one
cell read as +1 or -1. S_T is the sum of T coins. A fair walk has Var(S_T)/T = 1 and no covariance between steps.
Readings:
- F: the same cell at every step.
- FP: the same cell, with the sign turned over at odd steps (undoing the box's flip of all cells).
- M: a fresh cell at each step, cell (7t mod L, 11t mod L).
- MP: fresh cell, sign turned over at odd steps.

Predictions, written before the run:
- P1. Mean coin 0 within noise for all four (theorem).
- P2. F: neighbouring steps are tied, correlation of order -1/4 at lag 1; Var(S_T)/T clearly below 1.
- P3. FP: tied the other way; Var(S_T)/T clearly above 1.
- P4. M: no visible covariance beyond the conserved count, which gives +1/n at even lags and -1/n at odd lags
  (if the box mixes within each value of its count), so Var(S_T)/T = 1 - 1/n for large T.
- P5. MP: +1/n at every lag: a standing bias; Var(S_T)/T = 1 + (T-1)/n. The walker drifts.

## Results (first run: L = 8, 16, 32; T = 2048; 16384 boxes)

- P1 holds: means 0 within noise.
- P2 FAILED, my mistake. A fixed cell is NOT tied to itself at the next step: covariance at lags 1, 2, 3 is zero
  within 0.0003. The count I should have done: over the 16 block states, the cell keeps its value in the 6 states
  with s = 2, is turned over in the 6 states with s = 0, 1, 4, and in the 4 states with s = 3 it takes the turned
  value of the opposite cell, which agrees and disagrees equally often: 6 - 6 + 0 = 0. Var(S_T)/T for F is 1.00
  at L = 16.
- A fixed cell does remember itself from lag 4 on: +0.012, -0.008, +0.003, -0.007 at lags 4 to 7, the same at all
  three sizes, falling slowly and changing sign with the lag.
- P4 holds for the covariances: at long lags they are +1/n at even and -1/n at odd lags (n = 64: 0.0157 against
  0.0156; n = 256: 0.0040 against 0.0039; n = 1024: 0.0010 against 0.0010). That is the conserved count.
- P4 for the spread: L = 16 gives 1.007 to 1.012 (predicted 0.996), L = 32 gives 0.985 (predicted 0.999). L = 8 is
  void: my path (7t, 11t) mod L comes back to the same cell after L steps, so the cells were not fresh.
- P5 holds: with the sign turned over at odd steps Var(S_T)/T = 17.04, 5.01, 1.98 at T = 1024 against the predicted
  16.98, 5.00, 2.00. Undoing the box's flip gives every walker of a box the same standing bias.
- P3: above 1 as predicted, but for the reason of P5, not for the reason I gave.
- Unsettled: at L = 32 both F and M fall slowly with T (1.003, 0.996, 0.988, 0.979 and 0.998, 0.995, 0.989, 0.985),
  two standard errors at the end, and not at L = 16. A longer run (T = 16384, L = 32 and 64, cells drawn at random
  once) is started to see whether this is a trend.

## Long run (L = 32, 64; T = 16384; 8192 boxes; the fresh cell drawn at random once per step)

- M, fresh cells: the covariance is +1/n at even lags and -1/n at odd lags from lag 1 on, and nothing else
  (n = 1024: 0.0009 to 0.0011 at every lag against 0.00098; n = 4096: 0.0001 to 0.0004 against 0.00024, noise
  0.0001). Var(S_T)/T = 0.9987, 0.9991, 0.9995, 1.0000 at T = 16 to 1024 for n = 1024, against the predicted
  0.9990. P4 holds. The slow fall I saw in the first run at L = 32 came from my path returning to the same cell
  after 32 steps; it is gone with cells drawn at random. Not a trend.
- F, one fixed cell: its own memory from lag 4 on (+0.0118, -0.0079, +0.0030, -0.0066, +0.0052, ... the same
  numbers at n = 1024 and n = 4096) settles the spread at about 0.985: 1.5% below the fair walk, a constant, not
  a trend.
- So: a walker that reads a fresh cell at each step hops as the fair hop of paper II, and the only departure is
  the conserved count of the box, exactly 1/n in the covariance and 1 - 1/n in the spread. A walker that keeps
  reading one cell is 1.5% short. A walker whose coins are "corrected" for the box's flip drifts.
