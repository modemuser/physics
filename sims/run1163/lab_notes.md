# Run 1163: what keeps the matter's pair

Adopt the swap; probe too; "we're close to something good here".
Open: in a swap the matter's pair gives bits and takes ticks, yet in the rule it changes only by
the swelling. What keeps it?

## By hand, before the run
Two ways.
 (i)  Matter marks inside: it turns the ticks it took into bits. At rest that is paper one. In a
      world that swells it must mark exactly the heat it gave and no more (marking all its ticks
      is "marks every arriving tick", which fails: runs 1158, 1161). So it needs a rule of its own.
 (ii) Nothing keeps it. The matter's pair is a store of K things, large against the k it swaps,
      and the swap really changes it. It needs no marking and no rule; the swelling acts on it as
      on any cell. But then it runs down: its share of bits moves to the cell's at the rate k/K a
      step, and matter never makes a bit. Entropy is then made by the swelling alone.
By hand for (ii) at rest: the store's excess of bits over one half falls at 2 alpha_m k/K a step
(alpha_m the tick share on the matter cell in paper one's steady state; the cell's own share
follows the heat). And in the swelling world the store follows the boost up to terms of order
(steps k/K).

## Set-up
Run 1162's lattice. The matter's pair is (mu_tau, mu_eta), budget K at the start, all bits.
Each step: heat = (k/K)(a_tau mu_eta - a_eta mu_tau)/(tau + eta) at the matter cell; the store's
bits fall by the heat and its ticks rise by it; in the swelling runs cell and store are both boosted.
 A  at rest (no boost), K = 2000, 3000 steps: the rate at which the store's excess of bits falls.
 B  swelling (h = 0.005, 400 steps), K = 1e2, 1e4, 1e6: departure of eta^2 - tau^2 from kept.

## Predictions
 S1  At rest the store's excess of bits falls at 2 alpha_m k/K a step, within 5% (the lattice
     lags a store that changes).
 S2  Swelling: the departure of eta^2 - tau^2 falls as 1/K: a hundred times less for each
     hundred times in K, within a factor 1.5; at K = 1e6 below 1e-4 of its largest.
 S3  In B at K = 1e2 the body has lost more than 10% of its field by the end.

## Results
 S1  FAILED by a factor 2, through my slip: measured 2.1235e-4 against my 1.0622e-4. The share in
     the formula must be the tick share that ARRIVES at the matter cell, a_tau = alpha_m/(1-k) =
     0.4249, not the share after the step. With that: 2 a_tau k/K = 2.1244e-4, ratio 0.9996.
 S2  HELD. Departure 3.3e-1, 4.07e-3, 4.08e-5 at K = 1e2, 1e4, 1e6 (81.7 and 99.8 times less).
 S3  HELD. At K = 1e2 the field near the body ends at 0.760 of its start; store's size 0.812 K.
Lean: store_budget, no_bit_made, store_runs_down, store_size.
Limits: one lattice, one body; the store's K is put in; nothing here decides between the two ways.
