# Register of premises (first version, 24 Nov 2026)

What the Lean crystal proves, it proves FROM something. This file says from what, with one tag each:

- **PUT IN**: taken as given; not derived, not decided as a matter of the model's picture.
- **ADOPTED**: our decision, with its date. A picture or a rule of reading.
- **DERIVED**: was put in once, now follows; where.
- **READING**: an interpretation used in a result; not adopted.
- **STEP BY HAND**: a step of ordinary mathematics a Lean theorem takes as a hypothesis.
- **RUN ONLY**: a result that rests on a computation, with no proof.

Scope of this first version: the rules of `paper/overview.tex` and everything since 20 Nov. The older
files (papers I and II, the quantum side) are not yet walked through; that is part of the
consolidation pass.

## What is presupposed (25 Nov 2026; P2 owed since 26 Nov)

Three presuppositions and three words (26 Nov: P2 is no longer presupposed). They hang on the map's spine of five places: the distinction, the stream, the horizon from both sides, the angle, and back to the bits at a horizon. P1 hangs at the first two; P3 and P4 at the third. Everything else should follow, be a reading at the foot of a column, or be listed as borrowed and owed. The rows further down are the older, longer wordings; `MAP.md` shows how each is sorted.

- **P1 Two counts, budget one.** There are ticks and bits: a tick is a 0, and marked it is a 1, a bit. At a place their shares, α and ω, add to one. This is the One (25 Nov). Adopted 25 Nov: the total count is also the same at every place, and grows in time; a mark turns a 0 into a 1, one for one.
- **P2, owed, no longer presupposed (BOT-131): Amounts on links, one link a tick.** Amounts are the view from inside, not the bottom; P2 is the first thing the angle has to deliver. Until it is derived, everything that rests on it stands as before, read as resting on an owed step. Its text: Places are joined by links. What moves is an amount on a link, and it goes one link a tick. A place has four lines, each forward and backward.
- **P3 The event of two.** Two amounts meet. The event adds, takes as much of one as of the other, and done twice gives back what went in. The lines of a place are treated alike, and something happens.
- **P4 Counts are not below nothing and the wall only adds, said from one side of a wall.** Ticks and bits are counts, and neither is below nothing. A wall adds what is written to it and never takes back. Both are said in one side's own count: a mark made in one side's count is a taking back in the count of the other side. That a marked tick stays a bit (a mark is not undone) follows for what a body writes (`TopDown/Horizon/MarkFromReading.writings_never_negative`, `TopDown/Rule/RuleForms.record_only_grows`). Restated and adopted 25 Nov on `TopDown/Horizon/MirrorBehindHorizon`; reworded the same day.

**Words** (25 Nov; definitions, not assumptions). **Light** is a pair of χ, far apart, that meet only where it is sent out and where it is taken in; along the way it is a single χ that meets nothing: it travels and does not tick (reworded 25 Nov). Two or more χ that keep meeting are a **body**: it ticks, whether it stays or moves. The more rarely they meet, the lighter the body; light is the end where they meet only at the two ends (a reading, not derived). A **horizon** is where every tick that arrives is marked.

**Follows from these** (by hand in part): the event is sum and difference; the squares are kept and are the only power kept; so a wire's share is its square; the flip of the differences against the sum is the one choice in which something happens.

## The model

| Premise | Tag | Used for | Note |
|---|---|---|---|
| A net of meeting places with links (O1) | PUT IN | everything | any net; the lattice only for its own numbers. Cells may not be needed (a remark) |
| Two tables a cell (O2) | ADOPTED 20 Nov | charge, Maxwell, Einstein's ten | |
| Matter's two numbers (O3) | PUT IN | statics | |
| Amounts on links (O4) | PUT IN | scattering | |
| The three requirements of R1 | PUT IN | the rule in time (forced by them) | |
| A body's turn follows the clock inside each possibility of the grid | ADOPTED 24 Nov | gravity entangles two bodies (`TopDown/Quantum/GridAtRest`) | forced by one link a tick and momentum in every run, given readings that settle a place (`TopDown/Horizon/ReadOrGrid`); the rule for amounts that move is not written |
| The turn of a history is one count: what the bodies read in full, plus the field's own part, with the field's rule as its balance | ADOPTED 25 Nov (proposed 24 Nov) | the pair's part is half of each body's reading as it has arrived; no sharing before arrival (`TopDown/Quantum/GridInTime`) | near to "a body writes the field it reads" (`ReadMustWrite`, `ForcedSource`); that the model's rule in time is such a symmetric table over a whole history is not shown |
| The count is closed at the bodies: at a reading a possibility's turn is half of what each body has read, as arrived | ADOPTED 25 Nov | no sharing before the first amount arrives (`TopDown/Quantum/GridInTime`) | CORRECTED 25 Nov: it does have a premise of its own, the choice of how the field's part is shared among ticks; and run 1218 shows a turn per history does not keep the budget with the delay. Holds at rest. To be revisited with us (plan sections 28 to 30) |
| The field's amounts have possibilities, like a body's places; the bodies alone show the sum over them. Two histories of the bodies overlap as far as their fields do: turn (c/2)(J−J')·R·(J+J'), loss (c/4)(J−J')·C·(J−J') | ADOPTED 25 Nov; **NOT derived from bits and ticks** (form taken from the physics of waves and checked against the budget) | total probability kept with the delay (`FieldInGrid.budget_kept` for any joint step; the turn-and-loss form by run 1218, n = 5) | `HorizonShows.shows_is_sum` with the field as the inside; replaces, with delay, "one count per history" and "closed at the bodies", which stay as the form at rest |
| A body at rest bounces (forward and back swap) once every n ticks; inside, the bounce is n steps that are alike, add, and treat forward and back alike | ADOPTED 25 Nov (that it goes back and forth follows from amounts going one link a tick; added: how often, and equal steps) | that the amounts turn and that squares are kept are then DERIVED (`TopDown/Body/TurnFromBounce`); the body's coin with angle (π/2)/n | not shown: why a body bounces and what n is; where the pair behind an amount comes from |
| Four links a place. The tick at a place is events of two (sum and difference) in two rounds, a turn on each single wire, the two rounds again; the sum keeps its sign (a body: turned back by its angle), each difference flips (a body: turned forward and flipped) | ADOPTED 25 Nov | `TopDown/Rule/FourLinks.tick_is_rule`: it IS the scattering rule and the body's rule on four links; runs 1228 to 1230: wave, fall, lone body, two bodies at rest and passing as on eight links | CASCADE: 65 files rest on the eight-link lattice's own numbers (the Green sums, Watson's 1.39320, fourteen links for the ruler by direction) and 23 on spin along its axes; they stand as results for that net and are not redone. Not carried over: thirds (`tick_in_thirds` is eight links). The four-link net has places of two kinds that take turns: an amount is at one kind on even ticks, the other on odd |
| Fours joined in pairs: a place has the four lines forward and backward (eight links), the two fours joined by one event of two between their sums | ADOPTED 25 Nov | every place is alike again; a line is two opposite links and carries the static four numbers, two light-like parts one each way (`TopDown/Chi/ChiOnLinks`); four of them a place for one table, eight with two tables (`TopDown/Chi/LinesAndTables`); how many χ: open; the eight-link results stand (`FourLinks.tick8_is_rule`, `Bottom.corners_are_two_fours`) | Replaces "places of two kinds that take turns" in the row above: the four-link net alone is a net to calculate on. Why in pairs: put in (one thing is no event; a pair is the first event). Not reconciled: the matter outline's five χ counted as five tables |
| The total count, ticks plus bits, is the same at every place and grows in time; a mark turns a 0 into a 1, one for one | ADOPTED 25 Nov (the reason: everything near one place is of the same age) | at rest a theorem of the static rule (`STA-008`); fixes what a body writes at its own rate over the ruler (`TopDown/Body/TwoWritings.total_kept_own_rate_over_ruler`), with momentum exact | CASCADE: the two-field members of `TwoWritings` (where Einstein's four equations at rest hold as they stand) are not the model's; two bodies at rest are short from far by twice the half rule in the bodies' part, so the field's own stress must write too (`EIN-043`). Not built: the growth in time |
| Counts are not below nothing and the wall only adds, said from one side of a wall; a mark in one side's count is a taking back in the other's | ADOPTED 25 Nov (reworded the same day) | a mark is not undone for what a body writes (`MarkFromReading.writings_never_negative`, `RuleForms.record_only_grows`, WAL-083); behind a horizon the clock is minus the clock at the mirror point and the body's rule is the mirrored rule (`TopDown/Horizon/MirrorBehindHorizon`); a body's own branch never takes back (run 1233) | Rests on the static picture continued past the horizon; not in time. Not given any more: that marks made otherwise are not undone. The older narrowing (24 Nov: marks are behind a body's own horizon) stands beside it |
| An event of two, done twice, gives back what went in (forward and backward alike); it adds, and each output takes as much of one amount as of the other | ADOPTED 25 Nov | `TopDown/Rule/SquaresForced.event_forced_by_undoing`: the event is sum and difference with halves; `squares_follow`, `only_the_square_is_kept`: the squares are kept and are the only power kept. Takes the place of "squares are kept" as a starting point | Not derived: that what is SEEN is the square. Open: a simpler starting point still |
| Momentum of bodies and field together is kept | PUT IN (asked for since 17 Nov, never derived; recorded 25 Nov, BOT-095) | what a body writes: `ReadMustWrite`, `ForcedSource`, `TwoWritings`, `TwoBodiesOwnRate`, `MarkFromReading` | if dropped: nothing fixes what a body writes; to be derived from the bottom or kept openly |
| A χ is a quaternion, one half of the walk's octonion, with a phase; a pair of χ is an octonion; one χ's square is light-like; how a body's static four numbers come from a pair is open (BOT-104) **Loosened 28 Nov: the octonion half is now only a picture: a pair of χ has eight numbers; its product being the octonion's is not adopted. Cascade: nothing proven falls (no proof used the octonion's product; the proofs use Dirac's four-by-four complex tables); BOT-396 asks what would force the place's three turns to anticommute.** | ADOPTED 25 Nov (a long-standing presumption; BOT-103) | what light and a body are (`TopDown/Chi/ChiFromQuaternion`: one half is light-like and its square does not see its phase; a pair gives one square with a mass); why the static χ had no phase | cascade not redone: the static paper's wording, 'a χ of a place is a line', the Lean's 'hands'. If dropped: back to two readings (BOT-102) |
| The wall from both sides: waves in, bits out; bits in, waves out. One thing, two views: from inside looking out, waves; from outside looking in, bits | ADOPTED 25 Nov (WAL-122) | the link between quantum and classical; where smooth and whole meet (STA-073); what a region keeps (`RegionSettles`); bit, heat and entropy (WAL-120) | not derived. If dropped: smooth inside and whole at the wall have no place to meet. Not reconciled with the reading that the inside view is more Einstein and the horizon view more quantum |
| For a pair, the two far places only turn what passes and write nothing of the pair; the one reading is where the two meet | ADOPTED 26 Nov (first as "where records meet", then in this stronger form; QUA-089) | Bell with gathering and no chance (QUA-088, QUA-090): the sum above 2 becomes a statement about marks made at one meeting place; whether a reading settles a place (QUA-077, no for a pair); the carry rule and a wall that writes whole marks (WAL-134, BOT-091); what a record is (QUA-092 to QUA-095) | not derived. Passes one link a tick (BOT-113). Not reconciled with a wall that writes what arrives: what makes a place only turn for a pair is not said. If dropped: gathering at each place on its own gives at most 2, or chance comes back |
| A body's source is the count it writes in its own cells; nothing else is put at a body | ADOPTED 25 Nov | Einstein's four equations at rest at the bodies themselves (EIN-048, Lean owed) | Follows the word body (two or more χ); the Brill and Lindquist reading is dropped |
| No body has parts of both signs: every part of a body has one sign of energy | TAKEN BACK 25 Nov, the same day (what sits against the mirror "is probably wrong"); was ADOPTED 25 Nov | the amount at the tick's boundary and the ticks' amounts agree, so energy and momentum are kept at once (EIN-017, Lean owed); then EIN-011 and EIN-010's energy side | Reason given: counts are not below nothing (P4 as reworded, WAL-083). Not reconciled: the mirror branch (WAL-087) and a body fallen through a horizon (WAL-091) write with the other sign in our count |
| The net is regular: a crystal, locally very regular, one way, no loops | ADOPTED 25 Nov | the rule in time at every place (`TopDown/Rule/RuleInTime`, BOT-024); the budget the same everywhere (`RuleForms.budget_same_everywhere`) | The shape is not certain; fours in pairs stays adopted, its narrower confirmations (BOT-056, EIN-031, BOD-038) not answered. 'No loops' is BOT-061's graph without loops; from NOR to NAND is not adopted |
| Space against time is read from the tick's flips: after the two rounds the sum wire keeps its sign and the three difference wires flip | PUT IN (recorded 25 Nov, BOT-097); a READING | `BOT-055` and `EIN-034` (`TenOnWires`), which show only the sign pattern on the four wires | if dropped: the wires' signs stay a pattern; it is settled by showing that light and bodies on the wires move as that sign says |
| A body's turn depends on the flow and the six numbers of the tensor count as the rule for light says (a body follows the light cone of the ten numbers) | PUT IN (recorded 25 Nov, EIN-097); BORROWED: a textbook form only checked | `EIN-008` (`ForcedSource`), `EIN-015` (`ReadMustWrite`), `EIN-066`, `STA-063` | if dropped: how a body reads the flow is open; settled by a body's step built from what arrives on its links (EIN-066) |
| No preferred frame is asked for (α₁ = 0), which fixes the flow's weight −4 | PUT IN (asked for, not derived; recorded 25 Nov, EIN-098) | the flow's weight −4 in `EIN-068` (`TwoBodiesLetGo`), `EIN-076`, `EIN-077` (`FlowWeight`), `STA-060` (`HalfPotential`) | if dropped: the weight −4 is not fixed; settled if every place being alike or the flow's own rule on links gives it |
| What is read is decided by a race of clocks that forget: each fires with a chance depending only on its own present state | PUT IN (recorded 25 Nov, QUA-074) | Born by the race and the walker route to Schwarzschild: `QUA-023`, `QUA-024` (`BornRace`, `RaceManyOutcomes`), `QUA-025`, `STA-024` | if dropped: Born by the race and that route fall; settled by deriving a forgetting race from the event of two |
| Walkers steered by the signs of an Euler top keep the race: the top's law is kept by reflections and the heat coins of different walkers are independent | PUT IN (recorded 25 Nov, QUA-075) | `QUA-027` (`RaceSteering`: `sign_steered_race`) | if dropped: the steered race is not kept; settled by showing the model's own motion meets it, or that the top mixes |
| The four cells of Bell's shared grid, ½cos²(b − a), ½sin²(b − a), ½sin²(b − a), ½cos²(b − a), are written in | PUT IN (recorded 25 Nov, QUA-076); BORROWED: a textbook form only checked | `QUA-028` (`ChiAlgebra`: `bell_value`), `QUA-063`, `QUA-070` | if dropped: Bell's 2√2 has no grid to follow from; settled by getting the cells from two χ that met, angles as turns |
| A body writes once per pair of steps, its own tick rate, not at every step | PUT IN (adopted 19 Nov, run 1060; recorded 25 Nov, QUA-078) | `BOD-032` (`ForcedSource`), `BOD-045` (`TickTock`), `BOD-047` | if dropped: single sites take back again; settled by saying what a beat is in bits and ticks, or a rule that never takes back |
| dM = T dS holds for a horizon, with T the far temperature, for any c | PUT IN (recorded 25 Nov, WAL-114); BORROWED: a textbook form only checked | `WAL-032` (`HorizonEntropy`), `WAL-033` (`HorizonCells`), `WAL-035`, `WAL-049` (`AreaOverFour`), `WAL-050` (`HorizonWays`), `WAL-053` | if dropped: results for c other than 1/(2π) fall; for c = 1/(2π) it follows from W and R (WAL-050) |
| Near a horizon light's length to it grows by κℓ a tick, and a steady signal along that ray is ℓ^(iΩ/κ) | PUT IN (recorded 25 Nov, WAL-115); BORROWED: a textbook form only checked | `WAL-040` (`HorizonTurn`), `WAL-041`, `WAL-042` (`UnruhWeight`), `WAL-049` | if dropped: the carried signal and the weight lose their ground; settled if both follow from amounts going one link a tick |
| In a swelling world every tick is marked with chance h and every cell's budget grows by h, so nothing flows round a body at rest | PUT IN (recorded 25 Nov, WAL-116; WAL-062 says not adopted) | `WAL-007` (`MatterFrame`: `no_flow_first_law`), `WAL-062` (`SwellingWorld`: `swelling_rule`), `WAL-063` (`Membrane`), `WAL-069` | if dropped: nothing flows round a body at rest is unproven; settled by adopting or dropping it, or deriving it from the rule in time. Stays not adopted while h is free (25 Nov): every free number is a defect, though patterns among them may still be found; waits on h; the lead: h must be something obvious (one half, a ratio of α and ω, a ratio between two χ) |
| The energy and clock equations of a swelling world are Einstein's equations for the counts, with the lattice's second difference for the slope's change | PUT IN (recorded 25 Nov, WAL-117); BORROWED: a textbook form only checked | `WAL-064` (`ClosedWorld`), `WAL-066` (`TwoWorlds`), `WAL-062`, `EIN-046`, `WAL-069` | if dropped: the closed-world and two-world results lose their equations; settled if a step rule of the counts gives them (WAL-069) |
| A mark is not undone (R4) | PUT IN | heat, the second law | holds of what is behind a horizon; the field outside a body is an amount, not marks (adopted 24 Nov) |
| A wall writes every tick (k = 1) | PUT IN | the wall | the share k of a larger cell is a ratio of sizes (adopted 20 Nov) |
| Matter shows its whole record every tick (R5) | ADOPTED 20 Nov, for now | the rule at rest from scattering | to be leaned on |
| The boost and its rate (R9) | PUT IN | flow, dragging | |
| The body's step (R10) | PUT IN | motion, the oval, the wall's reader | along the line now DERIVED from the next row (`BodyTwoAmounts`) |
| A body's halves change by factors | DERIVED (`BodyTwoAmounts`) | the tanh, R10 along the line, the reader's gain for ever | forced by the body keeping the meeting of its halves; size from the far ticking kept |
| A body is a turn in the scattering of each cell it is in (`MassLaw.mass_law`, 17–18 Nov; found again in `MassOnNet`): sent back = (2 cos θ/q)·(sum) − e^{iθ}·(own), θ = m·N | PUT IN | the fall with no pull put in, along and across the lines (runs 1209, 1210) | at θ = 0 it is R1; on one line it is run 1209's walk; the only such rule that treats links alike and keeps squares (by hand). |
| The ruler: the turn angle is μ + θ at one tick and μ − θ at the next, cos θ = clock over ruler | PUT IN (`ForcedSource`, `DiracWalk`; any net: `RulerOnNet.two_angle_law`) | light at N/L; R10's rule for the place (run 1211) | no lattice needed |
| Handedness: a phase along each link, the opposite going back (`MassLaw.twist_law`; net-free reading `Handedness`) | PUT IN | the handed term of the law | needs FOUR LINES, not the lattice's axes: the phase round a skew loop of links; three axis lines carry none. It must follow the local clock for equal fall (run 1212) |
| Spin: two states that turn into each other when the body is turned; the move goes along each axis by the spin along it | PUT IN (`DiracWalk`) | Dirac's law | NEEDS the lattice (three axes, their order). Not obtained on a net |
| Dwell and direction flips with the sign of a site's parity | PUT IN (`DwellFlip`, `DirectionFlip`) | ruler by direction | NEEDS two kinds of site |
| In a field that stays the same, a ticking counted in far ticks is kept | STEP BY HAND (the given of `RedshiftAndDelay`) | redshift; the size of a body's factor | a theorem for the linear walk (run 1209 shows it), not in Lean |
| The six inputs of matter | PUT IN, from the tower | charges, kinds, carriers | |
| The smallest wall is the heaviest body | ADOPTED 20 Nov | the scale | |

## Premise names (the tags in the Lean files)

Every Lean file carries one line after its imports, `**Rests on:** …`, with names from this table. `python scripts/premises.py check` verifies that every file has one, that the names exist here, and that they agree with the table in `scripts/premises.py`. The tags are assigned by folder, with exceptions for the files of 20 to 24 Nov and a few older ones; a file-by-file review of the older folders is still owed.

| Name | What it stands for |
|---|---|
| `NET` | a net of meeting places with links |
| `LATTICE` | the body-centred lattice (its own numbers and sums). 25 Nov: it is two four-link nets through each other, joined at every place by one event of two (`TopDown/Rule/Bottom.corners_are_two_fours`, `FourLinks.tick8_is_rule`); the files that rest on it stand, not redone |
| `COUNTS` | two counts a cell, ticks and bits, with budget one |
| `RULE` | the one rule for the two counts at rest |
| `TABLES` | two tables a cell (adopted 20 Nov) |
| `LINKS` | amounts on links, going one link a tick |
| `SCATTER` | the three requirements of scattering (R1) |
| `MARK` | a mark is not undone |
| `WRITES` | a horizon writes every tick that arrives |
| `RECORD` | matter shows its whole record every tick (adopted for now) |
| `BOOST` | the boost and its rate |
| `STEP` | the body's step (R10); along a line it follows from TURN |
| `TURN` | a body is a turn in the scattering that follows the local clock |
| `TWOANGLES` | the ruler: two turn angles in turn |
| `AXES` | spin: the move goes along each lattice axis by the spin along it |
| `PARITY` | flips that take the sign of a site's parity |
| `FLOW` | the flow round a moving or turning body, put in |
| `STEADY` | in a field that stays the same, the phase per step is kept |
| `RACE` | the memoryless race; rates are intensities |
| `LIGHT` | light is the difference of the two tables (adopted) |
| `MEETINGS` | a reading is a count of meetings between the two tables (adopted) |
| `CHI` | a cell holds one to five of the static four-number objects (its lines); lines times tables; the word χ is now kept for a quaternion (BOT-103) |
| `TICKS` | only whole ticks count; what is written is the sum of the tick's readings (adopted) |
| `WAYS` | the weight is a ratio of ways (adopted) |
| `GRID` | a body's turn follows the clock inside each possibility of the grid (adopted 24 Nov) |
| `HEATMARK` | a gate hands on the bit and keeps the rest; the rest is heat written to the wall, and that is the mark (adopted 26 Nov, WAL-142) |
| `MEET` | for a pair, the two far places only turn what passes and write nothing of the pair; the one reading is at the meeting (adopted 26 Nov, QUA-089) |
| `ONECOUNT` | the turn of a history is one count that gives both the body's rule and the field's (adopted 25 Nov) |
| `FIELDGRID` | the field's amounts have possibilities; the bodies show the sum over them (adopted 25 Nov) |
| `BOUNCE` | a body bounces once every n ticks; inside, n alike steps that add and treat forward and back alike (adopted 25 Nov) |
| `FOURLINKS` | four lines a place, each forward and backward: two fours joined by one event of two; the tick there is events of two (sum and difference) with turns on single wires (adopted 25 Nov) |
| `UNDO` | an event of two adds, takes as much of one as of the other, and done twice gives back what went in (adopted 25 Nov) |
| `SHOWS` | what a horizon shows is what a reader at it finds (a READING, not adopted; the table of names lists whatever a file rests on, readings too) |
| `SIX` | the six inputs of matter, from the tower |
| `SCALE` | the smallest horizon is the heaviest body (adopted) |
| `MATH` | mathematics only: no premise of the model |
| `TOWER` | the tower's storeys (`E_8..E_{13}`); deriving the tower from the One (`1`, `0`, whole ticks) is one standing open step tracked once here and in `CRY-026`, not repeated per file |
| `OLD` | old work, kept building; nothing rests on it |

## Pictures adopted (readings we decided)

| Adopted | Date |
|---|---|
| Light is the difference of the two tables | 20 Nov |
| The crystal's weight is the ratio of ways | 20 Nov |
| A reading is a count of meetings between the two tables; things of one table do not meet | 23 Nov |
| A mark needs a meeting: one χ passing meets nothing and can only be turned; a reading is where two meet (QUA-096). Would make QUA-089 follow from the words for light and P3. Not tested; not said what makes a meeting a reading and not just an event of the tick | 26 Nov |
| The one input: a 1, with it a 0, and whole ticks; fractions come as means of tickings (the tower's founding assumption; BOT-114). Where the reals enter is open (BOT-115). Cascades to every number on the map that is not built from ones, zeros and whole ticks | 26 Nov |
| The observer's angle moves on each tick by the share of ticks times the share of bits at that place: 2/9 at a third and two thirds, nothing at all bits or all ticks (BOT-126). The machine counts along a line, the observer sees it round a circle whose radius is the one. Cascades to: BOD-014 (a body's angle), BOT-119, BOT-125, WAL-004, COS-004. Not derived, not tested; on the map empty space has the product a quarter, not 2/9 | 26 Nov |
| The three thirds of a tick come in a fixed order, the same every tick (BOT-339). With it comes a hand. Cascades to: QUA-127 (the body's first-order term belongs to this order), QUA-129, MAT-119 to MAT-122 (handed matter), EIN-119. Presumed, not derived; the alternating walk (QUA-128) is the road not taken | 28 Nov |
| The start is finite: a single NOR; the gate graph grows by design (BOT-118). With the one input and BOT-117 (no growth, no reals) the only way to a number that is not a fraction is the graph's own growth. Not adopted: a doubling a layer, 500 doublings, the return through NAND. Cascades to: BOT-100 (no loops, against a return), P1 (how the count grows), WAL-152 (what fixes the growth), COS-003 and COS-004. Not tested | 26 Nov |
| At the bottom a gate takes in ones and zeros only (WAL-147). An amount is not something a gate takes in. Cascades to: P2 and BOT-002 (amounts on links describe what is between gates), BOD-011, WAL-134 (the carry's remainder must itself be ones and zeros), QUA-092 and QUA-095 (what is kept at the meeting). Not tested | 26 Nov |
| The mark is the gate's heat: a gate hands on the bit and keeps the rest; the rest is heat, written to the wall, and that is the mark; with the heat handed back the gate runs backwards, without it it is a plain NOR and does not (WAL-142). A candidate for what reads where two meet (QUA-100). Cascades to: QUA-096 and QUA-089 (what makes a meeting a reading), WRITES and WAL-134 (what a wall writes), P4 (the wall only adds). Not tested; no bridge from gates to the amounts on links | 26 Nov |
| A link carries the meeting of the two tables' steps | 23 Nov |
| A table is one thing, a χ; a cell holds one to five χ, each with a ticking and a direction | 23 Nov. 25 Nov: since a χ is each half (BOT-103), the χ here is the older one, the static four numbers (t; x); how it comes from a pair of χ is open (BOT-104). |
| The χ of a cell are one object and travel together | 23 Nov. 25 Nov: since a χ is each half (BOT-103), the χ here is the older one, the static four numbers (t; x); how it comes from a pair of χ is open (BOT-104). |
| One χ passing: one table (neutrino-like), the difference (light), the sum (gravity's wave) | 23 Nov | 25 Nov: since a χ is each half (BOT-103), the χ here is the older one, the static four numbers (t; x); how it comes from a pair of χ is open (BOT-104).
| What is on a link is a χ of determinant nothing; a χ of a cell is two of them on a line | 23 Nov. 25 Nov: since a χ is each half (BOT-103), the χ here is the older one, the static four numbers (t; x); how it comes from a pair of χ is open (BOT-104). |
| The one to five χ of a cell are the lines through it | 23 Nov. 25 Nov: since a χ is each half (BOT-103), the χ here is the older one, the static four numbers (t; x); how it comes from a pair of χ is open (BOT-104). |
| The two tables' charge is the difference of their direction parts on one line | 24 Nov |
| The count of χ in a cell is lines times tables | 24 Nov. 25 Nov: since a χ is each half (BOT-103), the χ here is the older one, the static four numbers (t; x); how it comes from a pair of χ is open (BOT-104). |
| Only whole ticks count; between ticks one calculates, inside the box | 24 Nov |
| What is written at a tick is the sum of the tick's readings | 24 Nov; follows from linear + every reading alike (`TickTurn.written_is_sum`) |
| A body's marks are made behind its own horizon and say that it ticked, not where it is; what it shows outside is an amount that moves with it | 24 Nov (on the assistant's proposal; `ENTANGLEMENT-PLAN.md`, run 1214) |
| Two working rules (CRY-639, CRY-640): (1) the ruler: a link holds (2ω)² places, the pairs of bits there (the old map's STA-005, STA-006, used on the new crystal); (2) the clock on the hop: a walker advances one place per event and an event takes ω/α ticks, for light too. Together the crossing time is ω³/α and the speed N/ψ² with N = α/ω, ψ² = (2ω)²: the isotropic Schwarzschild form (light K = 2, bodies as Newton, 1 + v²). The counts live on the places where links join. Rewords QUA-096: a passing χ leaves no mark but advances only as fast as the field's ticks let it. Cascades to: STA-036, CRY-634, CRY-637, light bending and Shapiro (H-014). γ = 1 is reached with two rules put in, not derived; second order (β, the perihelion) open. Clarified 1 Dec (run 1672, CRY-646): places along a link pass a walker straight on, only joins scatter (if they scattered, β = 1/2 and the perihelion 7/6); pairs of bits are read in shares, not in absolute occupations (those would give K = 4) After run 1675 (CRY-649): transmission along a link and the reading in shares follow from the scattering rule at two links and from the first premise read as a flow; two put-ins remain: a place is a pair of bits on a link, and the clock is the quotient α/ω; the ladder with two ticks as a step is excluded by the perihelion (β = 3/4). After runs 1683 and 1686 (CRY-660, CRY-662): the two rules are one process: a link has one event of two a tick; two bits make a place; a tick with a bit is an advancing event, dealt to one of the link's places; places along a link have no events of their own; a body at rest is at one place: then the rate at a place is α/ω and light's time per link 4ω³/α; exact for many places per link; not derived from the premises. | 1 Dec |

- **One i for all walkers** (adopted 2 Dec 2026, CRY-857): the i of translations and of time is one scalar for the whole many-walker field; independent pairs combine over the complex numbers. Cascades to: the Bell section's agreement with the published test of real against complex quantum theory (CRY-854, diamond H-012); any statement about two or more walkers' states. Not derived; open against CRY-692 (no real J with J² = −1 commutes with the tick) and CRY-785 (the phase identified only inside one pair).
- **The labels in the tick's own frame** (tried 3 Dec 2026, CRY-976; NOT adopted): one of two open readings, with the old labels and two turns (CRY-981) the other; the mixed form is ruled out (CRY-979). Both are being probed (runs 1830, 1831).

## Readings used and NOT adopted

| Reading | Where |
|---|---|
| The halves on a line arrived from the two cells along it, bits from behind, ticks from ahead | `LinesFrame`; derived at a moment of rest in `HalvesAtRest` |
| Bits and ticks each scatter both ways on a line | `LinkDrift` (ticks against bits) |
| The wall's weight for a small signal is the reader's (premise R) | `AreaOverFour`, `AreaOverFour` |
| A box read tick by tick is the wall; read at rest it is space-time (our remark) | box list |
| A two-state amount on every link, turned about the link's direction as it goes (spin on a net; an exploration) | `SpinOnLinks`, run 1213: spin a half and a mass on nets of 3, 4, 6 lines, but top speed 1/√3 of the net's wave speed |

## Steps by hand that Lean theorems take as hypotheses

| Step | Where |
|---|---|
| From "the rule applied to the divergence is nothing" to "the divergence is nothing" | `RulerRepair`, `SixEquationsLeftover` |
| The textbook's two rates for a field that changes in time | Einstein in time |
| Two families of slopes agree (restriction of scalars timed out) | `TwoBodiesRepair.two_bodies_repair` |
| N·G/L is the field in components | `Twist` |
| The phase per step is kept in a steady field | `RedshiftAndDelay` |
| Moment expansions of the far field | radiation |

## Results that are runs only

| Result | Run |
|---|---|
| The all-orders identity (Landau and Lifshitz) | 1191 |
| The closed-form mismatch for two and three bodies | 1187, 1188 |
| Counts of free meetings | 1193 to 1195 |
| The hidden count of a box | 1200, 1207 |
| Below one on an inner link of a box, at every pitch | 1201, 1206 |
| The weight on whole ticks, and its floor | 1202 to 1205 |
| Even ten against Einstein's ten | 1196, 1197 |
| The oval's 36° | 1176 |
| The walk whose turning follows the clock falls by v² = 1 − sin²(mN)/sin²(mN₀) | 1209 |
| Scattering with a turn falls alike along and across the lines | 1210 |
| A mass from the hand angle falls like the other only if the angle follows the clock | 1212 |
| Spin on links: law, minus sign after a full circle, mass from two hands, speed 1/√3 | 1213 |
| The scale 1.31 / 1.34 | 1168, 1192 |

## Known overlaps in Lean (to merge in the consolidation pass)

- `HalvesAtRest` (24 Nov) against `InBetween`, `RestFromScatter` (20 Nov): link amounts growing and cancelling in pairs.
- `AreaOverFour.area_over_four_from_pull` superseded by `AreaOverFour.area_over_four_from_pull_ways`.
- `HorizonTurn`'s way round the wall superseded as a premise by `UnruhWeight.reading_small_one_way`.
- `LinkDrift` describes the field's own link amounts, not a body (`BodyTwoAmounts`).
- `LinkWeightsStress` (17 Nov) and `RulerByDirection` (23 Nov) are different things with like names.
- `MassOnNet` (24 Nov) rediscovers `MassLaw.mass_law` (17–18 Nov).
