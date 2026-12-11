## Run 205: does gravity emerge from one local rule? (2026-11-08)

Code and full entry: a private sandbox (NOTEBOOK.md, "Lab run 205"). This run is a Holon Deck
Python block (`pyblocks/run205.py`, box `gravity205`), so its files live there; this note is its public record.

Walkers (ticks, heat) on a 49³ lattice with a reservoir at the walls, a 3×3×3 sink lump (tick → heat,
k = 0.035), node counts per cell and axis changed only by pair events (heat pair: +1 node; any pair:
−1 node with probability ∝ node count, q = 1/4). The brief's fixed merge probability has no steady
state (25³ probe: far ruler 3.9 and climbing), so the merge acts on an existing node (rate ∝ n).

Results (60,000 averaged steps; U = M/r, M fitted from clocks; pre-registered):
- (a) clock = (1 − U/2)/(1 + U/2): M = 0.693 ± 0.005, χ² 12.7/17 (with the box offset; pure M/r fails, 87.9/5).
- (b) ruler = (1 + U/2)²: M_ruler = 0.692 ± 0.002, χ² 13.6/19; cell by cell ruler = (2/(1 + c))² to 1e-4.
  The square is mass action: with this rule (b) is an identity of the local heat fraction.
- (c) bending: α(8) = 0.349 ± 0.027, α(12) = 0.226 ± 0.025 vs 4M/b × finite path 0.329, 0.207;
  ratio to clocks only 2.02 ± 0.19, 2.11 ± 0.33; 2M/b excluded at 6.8σ.
- Checks: ledger exact, far field flat, no matter flat, two lumps add to 3%. Heat at 0.5× speed does
  NOT break (c) (ratio 2.0) and breaks (b) only by a uniform 2% zero-point shift (fluctuation
  correlation f = 0.98), against the brief's expectation from run 162.
- Verdict by the pre-registered rule: not a PASS (the heat-speed check fails); (a), (b), (c) pass.

Next: directional counts for spin-2 waves (checklist item 3). Node counts here only relax locally,
so they need direction-dependent splits and a moving source to carry waves.
