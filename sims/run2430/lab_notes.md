# Run 2430: exchange between neighbouring places

**Searched first.** registry.py find (exchange neighbour; reflect edge holon; swap a-b; holon net meeting reflect;
proton held electron left): nothing on exchange between places. Relatives: the holon net's `reflect` meeting (run
2409, machine.holons.HolonNet, where='edge': chronons one root apart; (a, b) -> (-b, -a) at <a, b> = -1, (b, a) at
+1); CRY-NEW-222 (run 2429: nothing leaves a place; p pbar never meet; an electron beside a proton leaves).

**Checked first (exact, all 26880 pairs).** The holon net's exchanges are Weyl reflections: s_(a+b) (a, b) = (-b, -a)
at <a, b> = -1, s_(a-b) (a, b) = (b, a) at +1. A reflection in v keeps the pair's total only if <a + b, v> = 0
(s_v a + s_v b = a + b - <a + b, v> v): s_(a+b) turns the total to -(a + b), so the -1 exchange does NOT keep the
total root and is not built. The +1 swap does, and it is a hand-over: a -> a - r, b -> b + r with r = a - b, a root.

**The rule (modem.places with exchange=True; machine.world.exchange; physics.bus.NearFrame).** After a tick's merges,
two live places one link step apart (c' = c +- e_j) are neighbours. The modem hands the world their chronons (a
NearFrame). If exactly one pair (a from one, b from the other) has <a, b> = +1, the world swaps them (reflection in
a - b): the root a - b crosses one link. A chronon swaps at most once a tick. Kept as an event; undone exactly.
Put in: what a neighbour is (one link step). Forced given that: the swap (the only reflection that keeps the total).

**Predictions.**
1. A lone body is not disturbed (nothing near it).
2. Two positrons of one slot one step apart: <a, a> = 2, no swap: they behave as without exchange.
3. A proton and an electron one step apart: where a pair has <., .> = +1 they swap each tick they stay neighbours
   (<., .> is kept by the tick), so the hand-over repeats: a candidate for binding. Predict: some slot pairs stay
   within a few steps for a year; others part as before.
4. p and pbar one step apart: swaps can bring a quark and its antiquark into one place, but a place holding more than
   two meets nothing: annihilation stays rare.
5. Total root kept, running back exact.

**Results (probe.py; exact; exchange kept as exchange.patch, not in the package).**
1. A lone QQQ proton, five years, exchange on: no event, (-90, 60, -90, 60) as without. Held.
2. Two positrons one step apart: one slot, no swap, 1 apart after a year; slots K0 and 5: 12 swaps, still 1 apart
   (equal roots move alike). Nothing pushes them apart. Held as predicted for one slot; no repulsion.
3. A proton (18 QQQ) beside an electron (10 slots) one step in 8 directions, 1440 cases, a year: without exchange 72
   merge at once, 1008 end 36 apart, 360 end 37; with it 76 swaps in all, 72 merged, 48 end 32 to 35 apart, the rest
   as before. Prediction 3 (binding by repeated swaps) FAILED: they are neighbours for a tick or two, then part.
4. p and pbar one step apart (18 x 18 x 8 = 2592): 104 swaps, no annihilation, all six chronons left in every case.

**Verdict.** Thrown out: an exchange of range one link acts for a tick or two, then the bodies have parted. In the
places a bound thing is one place (hydrogen as one body sits at rest, CRY-NEW-221): binding is sharing a place, not a
force between neighbours. So what is missing is a way into one place other than landing on it exactly (12 of 60 at
tick 1) and a way out; a capture of two places at different points moves the places' sum, and something must carry
that difference away: the shape of p + e -> H + light. Binding and emission are one missing rule.
