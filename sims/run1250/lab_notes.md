# Run 1250: gathering in place of chance, at two places far apart reading one pair (Bell)

The question (WAL-141): our statement that a wall does not mark an arriving amount with a chance
equal to its square, but gathers the squares as shares and shows a one when the total passes one.
Means come out the same either way. Bell's test is where the two could differ. Does gathering give
Bell's value 2√2, and under which way of gathering?

## Searched first

`registry.py find` with "bell grid possibilities", "carry gather counter", "entanglement shared
pair correlation", "spread variance heisenberg scatter", "mean spread uncertainty count marks";
`seen.py` with "bell gather", "carry counter one link a tick correlation", "scatter square root
marks", "CHSH local hidden" (nothing for the last). A scan of every record for sqrt, draws, by
chance, variance, noise, Bernoulli. What bears on this:

* **QUA-028** (proven, `TopDown/Chi/ChiAlgebra.bell_correlation`, `bell_value`, `grid_det`): for the
  shared grid with cells ½cos²(b−a), ½sin²(b−a), ½sin²(b−a), ½cos²(b−a) the correlation is
  cos 2(b−a); Bell's four settings a = 0, π/4, b = π/8, 3π/8 give 2√2. An identity on cells
  written in (QUA-076, put-in; QUA-070 settled: the law list overstated it).
* **WAL-134** (proven, `TopDown/Horizon/OnesAndZeros.carry`, `counter`, `carry_within_one`,
  `carry_is_floor`, `total_const`): the carry rule. A counter gains a(t) each tick and sends a one
  when it reaches one; ones = ⌊c₀ + total⌋; with c₀ = 0 never ahead, never a whole one behind.
  Second read: bookkeeping that holds together, not a derivation.
* **QUA-022** (proven, `TopDown/Rule/SquaresForced`): a wire's share is its square.
* **QUA-023** (proven, `TopDown/Quantum/BornRace`): Born from two racing clocks (rates assumed squares).
* **WAL-131** (by hand, `TopDown/Quantum/RaceAndTape`): a tape that only records changes no chance; one
  that feeds back breaks Born; a heat counter that never resets gives click shares r_i/Σr with no
  randomness (`carried_heat_shares`).
* **WAL-084** (proven, `TopDown/Horizon/MarkFromReading`): the wall reads whole bounces.
* **QUA-035 / WAL-060** (proven, `TopDown/Horizon/HorizonShows`): what the outside sees is the sum over the
  inside's possibilities; each side turning only its own possibilities neither makes nor ends
  sharing. **QUA-037 / WAL-061** (proven, `TopDown/Horizon/ReadOrGrid`): a turn "as read" lets a neighbour
  tell at once how a far thing was read (breaks one link a tick); GRID adopted (QUA-038).
* **SameFromOutside** (`TopDown/Horizon/SameFromOutside.same_outside_iff_turned`): two insides look the
  same from outside exactly when one is the other turned inside.
* **RecordSendsWave** (`TopDown/Rule/RecordSendsWave.record_sends_wave`, `leftover_off_place`): a record
  that grows at one place sends a wave whose source is at that place only; it travels by the rule
  in time, one link a tick.
* `TopDown/Horizon/WallTape`, `WallTwoSides` (the wall only adds; one side alone is blind).
* notes/ENTANGLEMENT-PLAN.md (parked): lists Bell's correlation as from `ChiAlgebra`; nothing on
  how marks are made at two places.
* WAL-141 itself already says: "gathering by each place on its own is the kind of local
  bookkeeping Bell's argument rules out".

Nothing on the map yet says how a mark is made at each of two places reading one pair. No CHSH
inequality is in Lean (seen.py: nothing for "CHSH local hidden").

## The set-up, in the map's terms

* A **pair** is sent from one place. Its **shared grid** for settings (a, b) is the table of
  joint possibilities (grid = table, not a lattice) with cells P(+,+) = P(−,−) = ½cos²(b−a),
  P(+,−) = P(−,+) = ½sin²(b−a) (QUA-028, cells written in, QUA-076). Each side alone sees the grid
  summed over the other side: ½ and ½, whatever a and b (`HorizonShows.shows_is_sum`).
* Two places A and B, d links apart, each d/2 links from the sender. At each, a **setting** (a at
  A, b at B) and, per pair, a **mark** +1 or −1.
* **A run of many pairs**: pairs n = 0, 1, …, N−1, one sent a tick. In the plain version all N pairs
  of a run have the same settings (four runs for Bell's four settings). In the honest version the
  settings are chosen anew for each pair at the far ends, after sending, and the two readings of a
  pair are closer in time than d (no link can carry b to A before A's mark).
* **What is read**: E_N(a, b) = (1/N) Σ_n A_n·B_n, and Bell's sum
  S = E(a₀,b₀) − E(a₀,b₁) + E(a₁,b₀) + E(a₁,b₁) at a₀ = 0, a₁ = π/4, b₀ = π/8, b₁ = 3π/8
  (`bell_value`'s order and signs). For the honest version, E(x, y) is the sum over pairs with
  settings (x, y), averaged over all setting sequences with equal weight: an average over what is
  not known (which setting will be chosen), not a chance in the model.

No random draw anywhere. Where a spread of starting remainders is needed it is an explicit even
grid of starting values, averaged, and said to be an average over what is not known.

## Three ways of gathering (defined before running)

(i) **Each place on its own.** A has its own carry counter (`OnesAndZeros.counter`), fed each pair
the share of + that its own setting gives; B likewise. Mark + when the carry sends a one, else −.
 (i-a) the share as the map has it: the grid summed over the other side, ½ for every setting.
 (i-b) the most a place could be fed: a share depending on its own setting and on anything fixed
 at sending, e.g. a direction λ_n of the pair: cos²(a − λ_n) (λ_n evenly over a half turn, an even
 grid, n-th pair). This is not on the map; it is the widest class of type (i).
 (i-c) for reference, the standard best local rule: mark = sign cos 2(a − λ_n) (no counter).

(ii) **One total for the pair, at a place that knows both settings** (not the sending place: the settings are chosen after sending). A counter fed cos²(b − a) each pair, its
carry deciding "same" (one) or "different" (zero); A's mark from its own counter fed ½; B's mark is
A's times ±1. And (ii') four counters for the four cells, the fullest gets the pair (the carry rule
for four outcomes). Both need a and b at one place.

(iii) **One wall as a whole.** Counters at A and B may combine, but what is at B reaches A only by a
wave over the links (RecordSendsWave: a growing record sends a wave from its place; one link a
tick). So A's mark for pair n may use B's settings of pairs n − k and earlier, k ≥ 1 when the two
readings are closer in time than d; k = 0 only when A's mark waits until B's setting has arrived.
Concretely (run.py): A's marks are its own counter fed ½; B keeps (ii)'s "same" counter, fed cos²(b now − A's setting latest arrived, k pairs late).

## Predictions (written before running)

From the task (the caller's, copied): (i) gives at most 2 (Bell's bound), and I expect exactly the
"sawtooth" or straight-line correlation of a local rule, not cos 2(b−a); (ii) gives 2√2 but only if
the gathering place knows both settings, which one link a tick forbids when the ends are far apart,
unless the gathering happens where the two χ meet again; (iii) is (i) when the readings are closer
in time than their distance, and can reach above 2 only when there is time for a wave to pass
between them.

Mine, by hand, before running:
* (i-a) will NOT give the sawtooth. The feed is ½ for every setting, so each place's marks are the
  carry stream of ½ (−, +, −, +, …) whatever its setting: the marks do not depend on the settings
  at all. E is flat in b − a: +1 when the two counters start alike, −1 when half a one apart, 0
  averaged over an even grid of starting remainders. S = 2·E₀, so 2, −2 or 0. At most 2, with a
  flat curve. So the caller's "sawtooth" prediction fails for (i-a).
* (i-b): S ≤ 2 by the theorem; the curve flattened by the counter mixing pairs, |S| well below 2.
* (i-c): the straight line 1 − 4|b−a|/π on [0, π/2], S = 2 exactly at Bell's settings (in the
  limit of many λ).
* (ii): E_N within 2/N of cos 2(b − a) for every N (a theorem, from `carry_within_one`), S_N between
  2√2 − 6/N and 2√2 + 2/N; above 2 from N = 8.
* (ii'): the same within a few over N.
* (iii): with k ≥ 1 and settings chosen anew each pair, S ≤ 2 (averaged over all setting
  sequences), expected near 0 since the arrived setting is not the present one; with k = 0, 2√2.

## Tested

`run.py`: (i-a) with like starts, half-apart starts and an even grid of 16 × 16 starts;
(i-b) and (i-c) with an even grid of λ; E against b − a on 0..π/2 in 13 steps; S at Bell's
settings; N = 1000 pairs. (ii) and (ii') for N = 4, 8, 16, 100, 1000. (iii) honest version,
N = 8 pairs, all 4⁸ = 65 536 setting sequences, lag k = 0, 1, 2. Scatter: carry against the
square-root scatter of chance, by hand and the theorem.


## Results (one round; `results.json`)

| way | E against b − a (0 … π/2) | S at Bell's settings | status |
|---|---|---|---|
| (i-a) side share ½, like starts | +1 flat | 2 | computed; `side_feed_flat` proven |
| (i-a) starts half a one apart | −1 flat | −2 | computed |
| (i-a) even 16 × 16 grid of starts, averaged | 0 flat | 0 | computed |
| (i-b) feed cos²(x − λₙ), λ golden spread | 1, .76, .66, .50, .33, .17, 0, …, −1: close to the straight line 1 − 4(b−a)/π (0.76 against 0.83 at the first step) | 2.000 | computed; ≤ 2 proven (`each_place_gathers`) |
| (i-c) sign cos 2(x − λₙ) | the straight line | 2.000 | computed |
| (ii) pair counter fed cos²(b−a), N = 1000 | cos 2(b−a) to 0.002 | 2.826 | computed; `pair_corr_close`, `pair_bell_close` proven |
| (ii) N = 4, 8, 10, 16, 100 | | 2.50, 2.25, 2.60, 2.625, 2.82 (all inside (2√2 − 6/N, 2√2 + 2/N]) | computed, theorem holds |
| (ii') four cell counters, fullest takes the pair | cos 2(b−a) to 0.002 at N = 1000 | N = 4: 4.0; 8: 2.0; 16: 3.0; 100: 2.88; 1000: 2.832 | computed |
| (iii) settings anew each pair, N = 8, all 4⁸ sequences, lag 0 | | 2.14 | computed |
| (iii) lag 1 / lag 2 | E(x, b₀) = 0.48, E(x, b₁) = −0.06 for both x | 0.96 / 0.93 | computed; ≤ 2 by `bell_average`, applied by hand |

Signal check (added after the first pass): under (ii) B's own marks change with a (63 of 64 pairs
differ at b = 3π/8 between a = 0 and a = π/4); under (ii') A's own marks change with b (4 of 64
at a = 0). Both pair counters signal, each in its own way, if a place's marks are shown at once and the counters' starts are known. Second read: averaged over unknown starts of both counters, each pair's share at B is ½ for every a, and at Bell's four settings B's whole stream has the same spread for a = 0 and π/4 (p and 1 − p mirror); at other settings B reads a from its own pattern (a = 0 vs π/16, b = π/8: total variation 0.78 over 8 marks).

Scatter: the carry count of ones for p = cos²(π/8) is Np − 0.36 to Np − 0.55 at N = 10, 100, 1000,
10 000 (always within one, `carry_within_one`); the chance scale √(Np(1−p)) is 1.1, 3.5, 11, 35.

### Predictions against results

* Caller's (i): "at most 2" HELD (proven). "Exactly the sawtooth" FAILED for (i-a), the map's own
  feed: the curve is flat, because the grid summed over the other side is ½ for every setting and so
  a place's marks do not depend on its setting at all (`side_feed_flat`). It held for (i-b), which
  feeds a direction fixed at sending that is not on the map.
* Mine (i-b): "curve flattened by the counter, |S| well below 2" FAILED: the counter gave the
  straight line and S = 2.000, the same as the sign rule.
* (ii): HELD, to the theorem's bounds. (ii'), "within a few over N": partly FAILED: at N = 4 it gave
  S = 4 (the largest any marks can give) and at N = 8 exactly 2; it settles to 2√2 only by N ~ 100.
* (iii), lag ≥ 1: HELD (below 2; near 1, not near 0 as I guessed: the lagged setting still feeds
  the right share on the pairs where the setting did not change). Lag 0 with settings changed pair
  by pair: 2.14, above 2 but well below 2√2 at N = 8 (not predicted): the carry rule keeps the run's
  total within one, not each setting's share; with the shares changing pair to pair the counter
  passes the one to whichever pair crosses, biased at short runs. That it tends to 2√2 for long runs
  is by hand only (a remainder spread evenly, itself an average over what is not known); not chased.
* Caller's (ii) "2√2 but only if the gathering place knows both settings": HELD
  (`pair_not_each_place`). "Unless the gathering happens where the two χ meet again": see below.

## Proven (Lean, `TopDown/Quantum/GatherAndBell.lean`, `lake env lean` exits 0, no warnings)

`bellSum_le`, `bell_average` (CHSH for this set-up: any mark that is a function of its own setting
and of a history fixed before the pair's settings are chosen, four settings weighted equally, any
weights on histories), `bell_run` (four runs of N pairs, exact for every N), `each_place_gathers`
(the carry rule instance), `grid_side_share`, `side_feed_flat`, `sum_sgn`, `pair_corr_eq`,
`pair_corr_close` (cos 2(b−a) − 2/N < E_N ≤ cos 2(b−a)), `pair_bell_close`
(2√2 − 6/N < S_N ≤ 2√2 + 2/N, from `ChiAlgebra.bell_value`), `pair_bell_above_two` (N ≥ 8),
`pair_not_each_place`. Reused: `OnesAndZeros.carry`, `ones`, `ones_succ`, `carry_within_one`,
`total_const`, `ChiAlgebra.bell_value`.

## The way out, from the model's own words

Gathering is deterministic. For deterministic marks with every unknown held fixed, "a place's own marks do not change with the other side's present setting" is the class of `bell_average`: each mark a function of its own setting and of what was fixed before. No signal is weaker: it is about what a place sees averaged over what it does not know, and a rule with one fresh unknown per pair can depend on the far setting and still show no signal (a one-time pad); a carry counter, with at most N + 1 streams over its unknown start, cannot be such a pad. So with whole marks shown at each place at reading, gathering gives at most 2 for any way of gathering in which each place's mark is a function of its own setting and of what was fixed before (proven, `bell_average`). Chance escapes this only because a single mark under chance
is not a function of anything; gathering has no such room.

The only reading left in which the total belongs to the pair and Bell's value is 2√2: the counter
belongs to a joint possibility (a cell of the grid, way (ii')), and the marks of a pair become WHOLE
only where both ends' records are brought together, which takes links and ticks (way (iii) with the readings not closer in time than their distance; computed 2.14 at N = 8, below 2 for N ≤ 7, 2.21 at N = 11 (second read); the 2.83 is way (ii) at fixed settings, not way (iii)). Until then each place holds a part of a one inside, not a mark: what each place
alone shows is the grid summed over the other side, ½ (`HorizonShows.shows_is_sum`,
`grid_side_share`), and nothing it shows changes with the far setting.

* Is it what QUA-028 proves? No. `bell_correlation` and `bell_value` are an identity and an
  evaluation on the amounts' squares (the cells, written in); `grid_det` is "each side sees the grid
  taken twice". They say nothing about where or when a mark becomes whole. That each side alone
  sees the sum is QUA-035 (proven); that the pair's cells come from each side turning only its own
  possibilities (M → R_a M R_bᵀ) is standard and fits `own_turns_keep_sharing`, but is not on the
  map as a statement about the cells.
* Does it add a new concept? Partly. WAL-141 already records we: the gathering is the wall's as a whole, and bits fed at far parts of a wall are combined; WAL-061 leaves open the way out in which no reading settles anything; QUA-077 asks whether a reading settles a place. New is only a rule for where and when a pair's mark becomes whole, i.e. answering QUA-077 "no" for marks at a wall. A mark that is not whole at the place where it is read, and
  becomes whole only where two far records meet, is a counter belonging to a joint possibility
  and spread over two places: on the map a counter is at one place (`carryStep` keeps it inside
  one inside; WAL-134). "The gathering is the wall's as a whole" is our statement (WAL-141), not
  adopted. So this reading needs a new concept, and I stop here: it is for us.
* The pair of χ: light is a pair of χ meeting only where sent and where taken in. For two photons
  read at A and B, the meetings are at the source (before the settings) and at A and at B (each
  with its own setting only). No meeting of the model's words brings a and b together at reading.
  So "where the two χ meet again" is not available without a later meeting of the records, which
  is the reading above.

## The scatter (gathering: within one; chance: √N)

Records searched (registry scan for sqrt, draws, by chance, variance, noise, Bernoulli):
* QUA-015 Heisenberg (`Heisenberg.lattice_uncertainty`, `HeisenbergAboutMean`): spreads of a
  state's amounts. SAFE (amounts).
* BOT-064 the forgetting floor (`floorVar_eq`, `floorCov_eq`): variance over starting cells taken
  Binomial(n, ½), a deterministic rule after that. SAFE (an average over unknown starts, not a
  chance per mark).
* STA-012 the clock is a run (`Shares.run_mean`), WAL-008 heat and entropy (`Thermodynamics`):
  read a cell as draws. Means: SAFE (the carry stream has the same mean gap ω/α). The entropy of a
  draw as a count of ways: TOUCHED as a reading (a carry stream is regular; its entropy rate is
  nothing), the formula in the shares stands.
* QUA-023 Born race, QUA-027 which motion keeps the race, WAL-131 race and tape (draws): they ARE
  the chance reading; TOUCHED in their reading, not in their Lean.
* QUA-087 / run 1248, B2 "hops by chance, the things drift apart, spread √(t/N(1−1/N))": TOUCHED
  (counts of hops); under gathering the things would not drift apart.
* WAL-134 (Bernoulli race error √t, numbers only): the very difference; stated as such.
Nothing proven on the map rests on the √N scatter of counts of marks.

## Slips

* The signal check was added after the first pass (same run, same code, one more section), after
  writing the way-out section in thought; not a second round on any number.
* A dead loop line in the added section was removed before the final run.
* (i-b) and (i-c) use the golden-ratio sequence for λ, a fixed even spread, not a chance.

## Limits

* The grid's cells are written in (QUA-076); all of this is downstream of them.
* Gathering itself is not the model's rule yet (WAL-134 open, WAL-141 not adopted).
* (iii) is computed for N = 8 only (all 65 536 setting sequences); its long-run value is by hand.
* "The other side's setting has had time to arrive" is in the wording of the class of
  `bell_average`, not derived here from one link a tick (`RecordSendsWave` not used in Lean).
* No comparison with measurements.
