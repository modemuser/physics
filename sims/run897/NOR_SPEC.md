# Run 897 stretch: what a NOR network must do to satisfy run 897's hypotheses

Write-up, not proof. This is the spec for the next run.

## Setting

The floor of the model is NOR gates. A *carrier* (chronon) is one signal, either coherent (tick) or
phase scrambled (heat). Known framework facts:
- a ring of three NORs ticks (an odd loop cannot settle);
- an even ring latches;
- a one-input NOR is a NOT and loses nothing, so heat appears only where two signals meet.

To use the theorems, the network is coarse-grained into **cells** (groups of gates or wires). Each
carrier has a cell at each step and a type. The hypotheses of
`schwarzschild_from_type_blind_walkers` then say the following in plain words.

## Required properties

N1. **Carriers are countable and keep their identity.** Each carrier can be followed from step to
    step: it has a cell (or "outside") and a type. Carriers are not created or destroyed inside the
    region studied, except by exchange with an outside reservoir (run 251: ticks + heat is conserved
    by every event). *Lean: finite set `W`, `pos`, `typ`.*

N2. **Type-blind hopping.** The chance that a carrier moves from cell x to cell x' is the same for a
    tick and for a heat carrier. It does not depend on the carrier's own type, on other carriers'
    types, or on node states. *Lean: the hop kernel `Q x x'` in `futureWeight_typeBlind` has no type
    argument. `speed_bias_example` shows what breaks when it does: heat at half speed turns the prior
    1/2 into 1/3.*

N3. **Local, own-carrier type changes.** A carrier's type changes only by a rule that depends on its
    own new cell and fresh randomness (`C x' y y'`, rows summing to 1). Example: "a tick entering
    matter becomes heat with probability k". The change must not depend on which other carriers are
    present. *Lean: `C` in `futureWeight_typeBlind`.*

N4. **Independent carriers.** Different carriers' (cell, type) histories are independent, or at
    least conditionally independent given all positions. Carriers do not interact in their motion.

N5. **Stationarity.** In each cell, the chance that a carrier present there is heat is the cell's
    steady heat fraction θ = η/(τ + η), the same for every carrier.

    Together N2–N5 give the **type coins**: given the present and future positions, the carriers
    in a cell are heat independently with probability θ. *Lean: `TypeCoins`, field `coins`.*

    Only *present and future* positions may be conditioned on. Given the past path, types are not
    coins: a carrier that just came out of matter is heat for sure. Example with two cells,
    matter m and free f, uniform type-blind hops, conversion on entering m: heat probability is 1
    given x₁ = m, x₂ = f, and 1/2 given x₁ = f, x₂ = f.

N6. **Passive nodes.** The node count (space) responds to carrier pairs but never feeds back on
    carrier motion or types. *Lean: `walkers_le_history`, i.e. the walker system is fixed before the
    node coins are drawn.*

N7. **Node coins.** Per step, each heat–heat pair in a cell adds a node on a given axis with
    probability 1/3, and each pair removes one with probability β·n (β = q/(3n₀), q = 1/4). The
    node floor and merge cap must never bind. *Lean: `NodeCoins.split_mean`, `merge_mean`, `step`.*

N8. **Lattice mean steady state** (Stage 6): equal hop rule for both types, reservoir density λ of
    each type, every cell drains to the reservoir, conversion probability k fixed per cell.

## Where this is doubtful for NOR networks

D1. **Heat is born where two signals meet (main doubt: type bias).** This breaks N3 and N4: the
    type change depends on another carrier being present. Expected consequences:
    - θ rises with occupancy. Busy cells hold more heat than quiet ones, so E[N_h | N] > θN for
      large N.
    - Heat is born in pairs at meeting points. Then E[h_w h_w' | positions] ≠ θ², so E[Z | positions]
      ≠ 0 and the merge factorization f ≠ 1.
    - The sink rate depends on carrier density, not on a fixed k (against N8). Stage 6 gives a
      uniform total density 2λ in the mean, which may rescue this on average but not in fluctuations.

D2. **Ticks may be ballistic and heat diffusive.** A coherent tick in a ring circulates at a fixed
    speed. A scrambled carrier may wander or stall. That is a speed bias (N2 fails); run 205's
    half-speed control gave f = 0.982.

D3. **Odd rings trap ticks.** A three-NOR ring holds a tick forever: motion depends on type, and
    those ticks never reach the reservoir (against N2 and Leaks).

D4. **Even rings latch.** A latch is memory. If latches are nodes, a latched NOR outputs a constant,
    which blocks or passes signals, so nodes steer carriers (N6 fails).

D5. **NOR gates are deterministic.** The coins must come from coarse-graining (phase scrambling).
    Needed: fast mixing, so that a heat carrier's type looks like a fresh coin at the cell scale.

D6. **One-input NORs are fine.** NOT gates pass a carrier without loss and without a type change.
    That matches type-blind hopping off matter (N2, N3). The network's "matter" is then exactly the
    set of two-input meeting points.

## Tests for the next run (measurable on a simulated NOR network)

T1. Hop kernels: estimate the cell-to-cell transition matrices separately for tick and heat
    carriers; test equality (N2).
T2. Future blindness: compare P(heat at s | x_s, x_{s+1..s+m}) with P(heat at s | x_s) (N2 + N3).
T3. Coin test per cell: E[N_h | N] = θN and E[H | N] = θ²·N(N−1)/2, i.e. E[Z | N] = 0 for every
    occupancy N. Report f = E[nP]/(E[n]E[P]) (N3, N4, N5; D1 shows up here first).
T4. Pair correlation of types: E[h_w h_w' | both in cell] − θ² for pairs born at the same meeting.
T5. Passive nodes: carrier hop rates conditioned on node count n (N6).
T6. Floor and cap: the fraction of steps where n hits its floor or βn > 1 (N7).
